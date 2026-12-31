"""Self-contained cold verifier for constant-weight and quaternary code reductions.

Uses Python 3 stdlib, g++ (C++20), Lean 4.36.0, and lake env leanchecker.
Run via: python3 -IB verify_all.py [--json-out <path>]
"""
from __future__ import annotations

import argparse
import json
import os
import re
import resource
import shutil
import subprocess
import sys
import tempfile
import time
from collections import Counter
from itertools import combinations, product
from math import comb
from pathlib import Path

ROOT = Path(__file__).resolve().parent

LEAN_MODULES = [
    ("Trade", "Trade.lean"),
    ("Trade.Gate", "Trade/Gate.lean"),
    ("Orbit", "Orbit.lean"),
    ("Profiles", "Profiles.lean"),
    ("Cuts", "Cuts.lean"),
    ("Section", "Section.lean"),
    ("Dual", "Dual.lean"),
]
ALLOWED_AXIOMS = {"Classical.choice", "Quot.sound", "propext"}
FORBIDDEN_EXTS = {".olean", ".o", ".pyc", ".so", ".a"}
FORBIDDEN_DIRS = {".lake", "__pycache__", ".venv", ".git"}
MAX_FILE_BYTES = 2 * 1024 * 1024
TEXT_EXTS = {".lean", ".cpp", ".py", ".sh", ".md", ".txt", ".json", ".toml", ""}

EMAIL_RE = re.compile(r"[A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,}")
PRIV_IP_RE = re.compile(
    r"\b(?:"
    r"100\.(?:6[4-9]|[7-9]\d|1[01]\d|12[0-7])\.\d{1,3}\.\d{1,3}|"
    r"192\.168\.\d{1,3}\.\d{1,3}|"
    r"10\.\d{1,3}\.\d{1,3}\.\d{1,3}|"
    r"172\.(?:1[6-9]|2\d|3[01])\.\d{1,3}\.\d{1,3}|"
    r"127\.0\.0\.1"
    r")\b"
)
# Build path regex dynamically so this file does not match itself.
ABS_PATH_RE = re.compile(
    r"(?:"
    + "/" + "home/"
    + "|" + "/" + "Users/"
    + "|" + "/" + "tmp/"
    + "|" + "/" + "private/" + "tmp/"
    + "|" + "file:" + "///"
    + r"|[A-Za-z]:\\Users\\"
    + r")"
)
FORBIDDEN_LEAN_RE = re.compile(
    r"\b(sorry|admit|native_decide|axiom|unsafe|implemented_by|run_tac|run_cmd|extern|meta|partial)\b"
)
STALE_VERSION_RE = re.compile("4\\.37" + "\\.1")

GF4_MUL = (
    (0, 0, 0, 0),
    (0, 1, 2, 3),
    (0, 2, 3, 1),
    (0, 3, 1, 2),
)


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def strip_lean_comments(text: str) -> str:
    text = re.sub(r"/-.*?-/", "", text, flags=re.S)
    text = re.sub(r"--[^\n]*", "", text)
    return text


def gf4_mul(x: int, y: int) -> int:
    v = (x if y & 1 else 0) ^ ((x << 1) if y & 2 else 0)
    return v ^ 7 if v & 4 else v


def pack_rows(rows: list[str]) -> bytes:
    return "".join(r + "\n" for r in rows).encode("ascii")


def gate1_hygiene() -> dict:
    file_count = 0
    total_bytes = 0
    max_file_bytes = 0
    max_file_rel = ""

    for dirpath, dirnames, filenames in os.walk(ROOT, followlinks=False):
        for d in dirnames:
            full_d = Path(dirpath) / d
            require(not full_d.is_symlink(), f"symlink dir: {full_d.relative_to(ROOT)}")
            require(d not in FORBIDDEN_DIRS, f"forbidden dir: {full_d.relative_to(ROOT)}")
        for fname in sorted(filenames):
            p = Path(dirpath) / fname
            rel = str(p.relative_to(ROOT))
            require(not p.is_symlink(), f"symlink file: {rel}")
            require(p.suffix not in FORBIDDEN_EXTS, f"forbidden ext: {rel}")
            data = p.read_bytes()
            require(not data.startswith(b"\x7fELF"), f"ELF binary: {rel}")
            size = len(data)
            require(size <= MAX_FILE_BYTES, f"file exceeds 2 MiB: {rel} ({size} B)")
            file_count += 1
            total_bytes += size
            if size > max_file_bytes:
                max_file_bytes = size
                max_file_rel = rel
            if p.suffix in TEXT_EXTS or p.name in {"LICENSE", "lean-toolchain"}:
                text = data.decode("utf-8")
                require(EMAIL_RE.search(text) is None, f"email hit in {rel}")
                require(PRIV_IP_RE.search(text) is None, f"private IP hit in {rel}")
                require(ABS_PATH_RE.search(text) is None, f"absolute path hit in {rel}")
                require(STALE_VERSION_RE.search(text) is None, f"stale version hit in {rel}")

    lean_dir = ROOT / "lean"
    actual_lean = {str(p.relative_to(lean_dir)) for p in lean_dir.rglob("*.lean")}
    expected_lean = {rel for _, rel in LEAN_MODULES}
    require(actual_lean == expected_lean, f"lean file mismatch: {sorted(actual_lean)}")

    import_graph: dict[str, list[str]] = {}
    for mod, rel in LEAN_MODULES:
        raw = (lean_dir / rel).read_text(encoding="utf-8")
        code = strip_lean_comments(raw)
        require(FORBIDDEN_LEAN_RE.search(code) is None, f"{mod}: forbidden Lean token")
        require(re.search(r"^set_option\b", code, re.M) is None, f"{mod}: unexpected set_option")
        imports = re.findall(r"^import (\S+)\s*$", code, re.M)
        if mod == "Trade.Gate":
            require(imports == ["Trade"], f"{mod}: expected ['Trade'], got {imports}")
        else:
            require(imports == ["Init"], f"{mod}: expected ['Init'], got {imports}")
        import_graph[mod] = imports

    # Verify Section.lean bitplane constants match witness44.txt and projective61.txt.
    sec_text = (lean_dir / "Section.lean").read_text(encoding="utf-8")
    constants = [tuple(map(int, v)) for v in re.findall(r"scale \((\d+),(\d+)\) \(i/(\d+)\)", sec_text)]
    w44 = (ROOT / "data" / "q4" / "witness44.txt").read_text(encoding="ascii").splitlines()
    p61 = (ROOT / "data" / "q4" / "projective61.txt").read_text(encoding="ascii").splitlines()
    expected_consts = [
        (
            sum(2**i for i, ch in enumerate(row) if int(ch) & 1),
            sum(2**i for i, ch in enumerate(row) if int(ch) & 2),
            4**idx,
        )
        for src in (w44, p61)
        for idx, row in enumerate(src)
    ]
    require(constants == expected_consts, "bit planes mismatch in Section.lean")

    return {
        "file_count": file_count,
        "total_bytes": total_bytes,
        "max_file_bytes": max_file_bytes,
        "max_file": max_file_rel,
        "lean_modules": len(LEAN_MODULES),
        "set_options": 0,
        "symlinks": 0,
        "binaries": 0,
        "email_hits": 0,
        "private_ip_hits": 0,
        "abs_path_hits": 0,
        "forbidden_lean_hits": 0,
        "section_bitplanes_matched": len(constants),
        "import_graph": import_graph,
    }


def check_cw(raw: bytes, n: int, d: int, w: int, count: int) -> dict:
    require(raw.endswith(b"\n"), "length")
    lines = raw[:-1].split(b"\n")
    require(len(lines) == count, "count")
    require(all(len(s) == n for s in lines), "length")
    require(all(set(s) <= set(b"01") for s in lines), "alphabet")
    require(all(s.count(b"1") == w for s in lines), "weight")
    require(len(set(lines)) == count, "duplicate")
    # Engine A: XOR bitmask Hamming distance.
    masks = [int(s[::-1], 2) for s in lines]
    dist_xor = Counter()
    for i in range(count):
        for j in range(i + 1, count):
            dist_xor[(masks[i] ^ masks[j]).bit_count()] += 1
    # Engine B: sorted-support intersection merge.
    supports = [tuple(k for k, ch in enumerate(s) if ch == 49) for s in lines]
    dist_sup = Counter()
    for i in range(count):
        si = set(supports[i])
        for j in range(i + 1, count):
            inter = len(si.intersection(supports[j]))
            dist_sup[2 * w - 2 * inter] += 1
    require(dist_xor == dist_sup, "distance engine mismatch")
    require(min(dist_xor) >= d, "distance")
    heights = Counter(sum(s[col] == 49 for s in lines) for col in range(n))
    return {
        "n": n,
        "words": count,
        "weight": w,
        "d_min": min(dist_xor),
        "distances": dict(sorted(dist_xor.items())),
        "heights": dict(sorted(heights.items())),
    }


def generate_frames() -> list[tuple[str, int, list[list[int]], list[list[int]]]]:
    out = []
    cols = [[5 * x + (a * x + b) % 5 for x in range(5)] for a in range(5) for b in range(5)]
    cols.extend([list(range(5 * i, 5 * i + 5)) for i in range(5)])
    cols[0][0], cols[1][1] = cols[1][1], cols[0][0]
    out.append(("AG", 25, [], cols))

    def fill(name: str, v: int, fixed: list[list[int]]) -> tuple[str, int, list[list[int]], list[list[int]]]:
        need: dict[int, list[int]] = {4: [], 5: []}
        for x in range(v):
            rows = [b for b in fixed if x in b]
            deg = 8 - sum(len(b) > 2 for b in rows)
            n5 = v - 1 - sum(len(b) - 1 for b in rows) - 3 * deg
            require(0 <= n5 <= deg, f"degree impossible: {name}")
            need[4].extend([x] * (deg - n5))
            need[5].extend([x] * n5)
        move: list[list[int]] = []
        for k, row in need.items():
            num, rem = divmod(len(row), k)
            require(rem == 0, f"slot divisibility: {name}")
            move.extend(row[i::num] for i in range(num))
        return name, v, fixed, move

    for a, b in ((2, 2), (2, 3), (3, 3), (2, 6), (3, 6)):
        for c in range(2):
            if b == 6 and c != a - 2:
                continue
            out.append(fill(f"52-{a}{b}-{c}", 28, [list(range(a)), list(range(a - c, a - c + b))]))
    for key, edges in [
        ("M0", []),
        ("M1", [(0, 2)]),
        ("M2a", [(0, 2), (0, 3)]),
        ("M2d", [(0, 2), (1, 3)]),
        ("M3", [(0, 2), (1, 3), (0, 3)]),
        ("M4", [(0, 2), (1, 3), (0, 3), (1, 2)]),
        ("V0", []),
        ("V1", [(1, 2)]),
    ]:
        holes = [[0, 1], [2, 3]] if key[0] == "M" else [[0, 1], [0, 2]]
        deg = Counter(x for edge in holes for x in edge)
        small = [list(e) for e in edges]
        for v_pt, d_cnt in sorted(deg.items()):
            for _ in range(1 + d_cnt - sum(v_pt in s for s in small)):
                small.append([v_pt])
        while len(small) < 9:
            small.append([])
        free = iter(range(len(deg), 32))
        for s in small:
            s.extend(next(free) for _ in range(4 - len(s)))
        out.append(fill("53-" + key, 32, holes + small))
    return out


def cut_cert(weights: list[int]) -> list[int]:
    matrix = ((1, 1, 1, 1, 1, 1, 8), (2, 2, 1, 1, 0, 0, 12), (0, 1, 0, 1, 0, 1, 3))
    row = [sum(w * a for w, a in zip(weights, col)) for col in zip(*matrix)]
    require(row == [0, -1, 1, 0, 2, 1, 1], "slice coefficients")
    return row


def budget_guard(n: int, v: int, objects: list[list[int]]) -> None:
    cost = sum(comb(len(c), 2) - 4 * len(c) + 10 for c in objects if len(c) != 2)
    loss = sum(len(c) == 2 for c in objects)
    require(cost + loss == comb(v, 2) - 32 * v + 10 * n, "incorrect gap")
    sizes = Counter(map(len, objects))
    if v == 32:
        require(not sizes[3] and not sizes[6], "53 height")
        require(sizes[4] == 9, "53 skeleton")
    else:
        a, b = sorted(map(len, objects))
        if b == 6:
            require(a != b, "double six")
            inside = sum(3 + (x in objects[0]) * (1 if a == 3 else -1) - 2 for x in objects[1])
            require(5 * (16 + sizes[3] - 2 * sizes[6] - inside) <= 2 * (v - 6), "exterior capacity")


def gate2_cw_and_skeletons() -> dict:
    c51 = check_cw((ROOT / "data" / "cw" / "a51_26.txt").read_bytes(), 51, 14, 8, 26)
    c52 = check_cw((ROOT / "data" / "cw" / "seed52_27.txt").read_bytes(), 52, 14, 8, 27)
    c53 = check_cw((ROOT / "data" / "cw" / "seed53_31.txt").read_bytes(), 53, 14, 8, 31)
    require(c51["distances"] == {14: 322, 16: 3} and c51["heights"] == {4: 47, 5: 4}, "a51 stats")
    require(c52["distances"] == {14: 351} and c52["heights"] == {3: 7, 4: 30, 5: 15}, "seed52 stats")
    require(c53["distances"] == {14: 465} and c53["heights"] == {4: 20, 5: 30, 6: 3}, "seed53 stats")

    frames = generate_frames()
    buf = []
    for key, v, fixed, move in frames:
        buf.append(f"{key} {v} {len(fixed)} {len(fixed) + len(move)}")
        for col in fixed + move:
            buf.append(f"{len(col)} " + " ".join(map(str, col)))
    expected_text = "\n".join(buf) + "\n"
    actual_text = (ROOT / "data" / "cw" / "frames_inputs.txt").read_text(encoding="ascii")
    require(expected_text == actual_text, "frames_inputs.txt regeneration mismatch")

    checked_frames = []
    for key, v, fixed, move in frames:
        if key == "AG":
            continue
        n = int(key[:2])
        objs = sorted(fixed + move, key=len) if n == 53 else sorted(fixed, key=len)
        if n == 53:
            objs = sorted([c for c in fixed if len(c) in (2, 4)], key=len)
        budget_guard(n, v, objs)
        checked_frames.append(key)
        capacity = Counter()
        for i in range(v):
            left = 8 - sum(i in c for c in fixed if len(c) > 2)
            demand = v - 1 - sum(len(c) - 1 for c in fixed if i in c)
            capacity[4] += 4 * left - demand
            capacity[5] += demand - 3 * left
            require(3 * left <= demand <= 4 * left, f"point capacity: {key}")
        sizes = [len(c) for c in move]
        require(all(capacity[k] == k * sizes.count(k) for k in (4, 5)), f"height capacity: {key}")
    cert = cut_cert([2, -1, -1])
    return {
        "baselines": {"51": c51, "52": c52, "53": c53},
        "canonical_skeletons": checked_frames,
        "slice_certificate": cert,
    }


def python_single_six(frames_text: str) -> list[str]:
    tokens = frames_text.split()
    it = iter(tokens)
    out = []
    for tag in it:
        v = int(next(it))
        f = int(next(it))
        n = int(next(it))
        a_set: set[int] = set()
        other: set[int] = set()
        need = [0] * v
        for b in range(n):
            k = int(next(it))
            col = {int(next(it)) for _ in range(k)}
            if k == 5:
                for x in col:
                    need[x] += 1
            if b < f:
                if k == 6:
                    a_set = col
                else:
                    other = col
        if not a_set:
            continue
        cross = sum(need[x] for x in a_set)
        ext = [x for x in range(v) if x not in a_set]
        legal = 0
        feasible = 0
        best = 10**9
        for quad in combinations(ext, 4):
            if len(other.intersection(quad)) > 1:
                continue
            legal += 1
            req = sum(need[x] for x in quad) - 4
            if req < best:
                best = req
            if req <= cross:
                feasible += 1
        out.append(f"{tag} {legal} {best} {cross} {feasible}")
    return out


def python_involution_counts() -> tuple[dict[int, list[int]], list[str]]:
    counts: dict[int, list[int]] = {}
    lines: list[str] = []
    for f in (2, 4, 6, 8):
        base = local = left = 0
        g = (32 - f) // 2
        for b in range(3):
            for q in range(3):
                for c in range(2):
                    for h in range(2):
                        if b + q + 2 * c + 2 * h != 2:
                            continue
                        for u in range(10):
                            if 6 * u > f * (f - 1) // 2:
                                break
                            for v in range(2):
                                for x in range(10 - u):
                                    for y in range(g - q - x + 1):
                                        if 6 * u + 10 * v + x + 3 * y + b != f * (f - 1) // 2:
                                            continue
                                        if (g - q - x - y) % 2:
                                            continue
                                        a_num = f + 2 * b + 2 * c - 4 * u - 2 * x
                                        if a_num % 2:
                                            continue
                                        a = a_num // 2
                                        if a < 0 or a > 2 * b + c:
                                            continue
                                        for w in range((g - q - x - y) // 2 + 1):
                                            z = (g - q - x - y) // 2 - w
                                            d = 9 - u - x - w
                                            e = 44 - v - y - z
                                            if d < 2 * a or d % 2 or e < 0 or e % 2:
                                                continue
                                            base += 1
                                            if f == 8:
                                                if w > 0 or (z > 0 and a + c < 2):
                                                    continue
                                                local += 1
                                                if c == 0 and a == 2 and v == 0:
                                                    continue
                                            else:
                                                if u + v > 1:
                                                    continue
                                                if f == 6 and (
                                                    (u and y > 1)
                                                    or (v and b < 2)
                                                    or (y == 4 and not c and z + 2 * b < 6)
                                                ):
                                                    continue
                                                local += 1
                                            left += 1
                                            lines.append(f"P {f} {b} {q} {c} {h} {u} {v} {x} {y} {w} {z} {a}")
        counts[f] = [base, local, left]
        lines.append(f"C {f} {base} {local} {left}")
    return counts, lines


def gate3_cpp_and_python_profiles() -> dict:
    frames_bytes = (ROOT / "data" / "cw" / "frames_inputs.txt").read_bytes()
    with tempfile.TemporaryDirectory(prefix="cwc_cpp_") as tmp:
        work = Path(tmp)
        for name in ("six", "involution"):
            src = work / f"{name}.cpp"
            exe = work / name
            src.write_bytes((ROOT / "checks" / f"{name}.cpp").read_bytes())
            cp = subprocess.run(
                ["g++", "-std=c++20", "-Wall", "-Wextra", "-Werror", "-O1", str(src), "-o", str(exe)],
                capture_output=True,
                text=True,
                timeout=60,
            )
            require(cp.returncode == 0, f"g++ failed on {name}: {cp.stderr}")
        six_res = subprocess.run([str(work / "six")], input=frames_bytes, capture_output=True, check=True, timeout=60)
        six_lines = six_res.stdout.decode("ascii").splitlines()
        py_six = python_single_six(frames_bytes.decode("ascii"))
        require(six_lines == py_six, "single-six C++ vs Python mismatch")
        require(six_lines == ["52-26-0 7125 7 6 0", "52-36-1 7125 8 7 0"], f"unexpected six output: {six_lines}")

        inv_res = subprocess.run([str(work / "involution")], capture_output=True, check=True, timeout=60)
        inv_lines = inv_res.stdout.decode("ascii").splitlines()
        py_counts, py_lines = python_involution_counts()
        require(inv_lines == py_lines, "involution C++ vs Python mismatch")
        require(
            py_counts == {2: [7, 7, 7], 4: [10, 10, 10], 6: [21, 3, 3], 8: [16, 2, 0]},
            f"unexpected involution counts: {py_counts}",
        )
    return {
        "single_six": {
            "52-26-0": {"legal_four_sets": 7125, "min_demand": 7, "capacity": 6, "survivors": 0},
            "52-36-1": {"legal_four_sets": 7125, "min_demand": 8, "capacity": 7, "survivors": 0},
        },
        "involution_counts_base_local_final": py_counts,
    }


def regenerate_mother65() -> list[str]:
    def modmul(a: list[int], b: list[int]) -> list[int]:
        c = [0] * 5
        for i, u in enumerate(a):
            for j, v in enumerate(b):
                c[i + j] ^= GF4_MUL[u][v]
        for k in (4, 3):
            c[k - 3] ^= c[k]
            c[k - 2] ^= GF4_MUL[2][c[k]]
        return c[:3]

    y = [0, 1, 0]
    earlier, current = [0] * 3, y
    for _ in range(12):
        earlier, current = current, [x ^ z for x, z in zip(earlier, modmul(current, y))]
    require(current[1:] == [0, 0] and current[0] in (2, 3), "conjugate polynomial")
    h = [0] * 9
    for i, a in enumerate([1, 0, 3, 1, 3, 0, 1]):
        for j, b in enumerate([1, current[0], 1]):
            h[i + j] ^= GF4_MUL[a][b]
    remainder = [1] + [0] * 64 + [1]
    g = [0] * 58
    for k in range(57, -1, -1):
        g[k] = remainder[k + 8]
        for j, b in enumerate(h):
            remainder[j + k] ^= GF4_MUL[g[k]][b]
    require(not any(remainder) and g[-1] == 1, "not a factor of X^65+1")
    return ["0" * i + "".join(map(str, g)) + "0" * (7 - i) for i in range(8)]


def elem_times_z(x: tuple[int, ...]) -> tuple[int, ...]:
    y = [0] + list(x[:-1])
    for j, k in enumerate((1, 0, 3, 1, 3, 0)):
        y[j] ^= gf4_mul(x[-1], k)
    return tuple(y)


def verify_bch_roots(rows: list[str]) -> dict:
    one = (1, 0, 0, 0, 0, 0)
    powers = [one]
    for _ in range(64):
        powers.append(elem_times_z(powers[-1]))
    require(elem_times_z(powers[-1]) == one and len(set(powers)) == 65, "root order")
    for i in range(44, 87):
        residue = [0] * 6
        for j, ch in enumerate(rows[0]):
            for k, r in enumerate(powers[(3 * i * j) % 65]):
                residue[k] ^= gf4_mul(int(ch), r)
        require(not any(residue), "BCH zeros")
    return {"order": 65, "consecutive_zeros_checked": 43}


def mother_bitplane_census(rows: list[str]) -> dict[int, int]:
    require(len(rows) == 8 and all(len(s) == 65 and set(s) <= set("0123") for s in rows), "parent shape")
    g = rows[0][:58]
    require(g[0] == g[-1] == "1" and all(s == "0" * i + g + "0" * (7 - i) for i, s in enumerate(rows)), "cyclic rows")

    def planes(row: str) -> list[tuple[int, int]]:
        a, b = (sum(1 << i for i, v in enumerate(row) if int(v) & mask) for mask in (1, 2))
        return [(0, 0), (a, b), (b, a ^ b), (a ^ b, a)]

    mult = [planes(r) for r in rows]

    def half(cells: list[list[tuple[int, int]]]) -> list[tuple[int, int]]:
        return [(a ^ c ^ e ^ g_, b ^ d ^ f ^ h_) for (a, b), (c, d), (e, f), (g_, h_) in product(*cells)]

    left, right = half(mult[:4]), half(mult[4:])
    counts = Counter()
    for a, b in left:
        for c, d in right:
            counts[((a ^ c) | (b ^ d)).bit_count()] += 1
    require(counts.pop(0) == 1 and sum(counts.values()) == 65535, "parent rank")
    require(min(counts) == 44, "parent minimum")
    return dict(sorted(counts.items()))


def mother_scalar_census(rows: list[str]) -> dict:
    require(len(rows) == 8 and all(len(s) == 65 for s in rows), "dimensions")
    scaled = [tuple(bytes(gf4_mul(int(x), s) for x in row) for s in range(4)) for row in rows]
    hist = Counter()
    for i in range(8):
        for coeffs in product(range(4), repeat=i):
            word = bytearray(scaled[i][1])
            for j, c in enumerate(coeffs):
                if c:
                    for t, v in enumerate(scaled[j][c]):
                        word[t] ^= v
            hist[65 - word.count(0)] += 3
    require(0 not in hist and sum(hist.values()) == 65535, "rank")
    require(set(hist) == {44, 48, 52, 64}, "spectrum support")
    mass = comb(65, 4) + sum(freq * comb(65 - wt, 4) for wt, freq in hist.items())
    require(mass == comb(65, 4) * 256, "four-column moment")
    return {"weights": dict(sorted(hist.items())), "four_sets": comb(65, 4), "zero_incidence": mass}


def shorten_matrix(rows: list[str], indices: tuple[int, ...], cut: int) -> list[str]:
    mat = [list(map(int, row)) for row in rows]
    for j in indices:
        k = next(k for k, row in enumerate(mat) if row[j])
        pivot = mat.pop(k)
        inv = gf4_mul(pivot[j], pivot[j])
        pivot = [gf4_mul(x, inv) for x in pivot]
        for i, row in enumerate(mat):
            mat[i] = [x ^ gf4_mul(row[j], y) for x, y in zip(row, pivot)]
    require(all(all(row[j] == 0 for j in indices) for row in mat), "shortening")
    return ["".join(str(x) for i, x in enumerate(row) if i not in (*indices, cut)) for row in mat]


def q4_verify(raw: bytes, n: int, d: int) -> dict:
    if len(raw.splitlines()) != 5 or not raw.endswith(b"\n"):
        raise ValueError("rows")
    rows = raw[:-1].split(b"\n")
    if any(len(row) != n for row in rows):
        raise ValueError("length")
    if set(raw) - set(b"0123\n"):
        raise ValueError("alphabet")
    multiples = [[bytes(GF4_MUL[a][x - 48] for x in row) for a in range(4)] for row in rows]
    counts = Counter()
    for a, b, c, e, f in product(*multiples):
        word = bytes(v ^ w ^ x ^ y ^ z for v, w, x, y, z in zip(a, b, c, e, f))
        counts[n - word.count(0)] += 1
    if counts[0] != 1:
        raise ValueError("dimension")
    del counts[0]
    if min(counts) != d:
        raise ValueError("distance")
    return {"length": n, "dimension": 5, "distance": d, "weights": dict(sorted(counts.items()))}


def pg_planes() -> list[tuple[int, ...]]:
    out = []
    for i in range(5):
        for p in product(range(4), repeat=i):
            out.append(p + (1,) + (0,) * (4 - i))
    return out


ALL_PLANES_5 = pg_planes()


def pg_incident(x: tuple[int, ...], y: tuple[int, ...]) -> bool:
    z = 0
    for xi, yi in zip(x, y):
        z ^= gf4_mul(xi, yi)
    return z == 0


def q4_certify(raw: bytes, n: int, d: int) -> dict:
    require(raw.endswith(b"\n") and raw.count(b"\n") == 5, "rows")
    lines = raw.splitlines()
    require(all(len(s) == n for s in lines), "length")
    require(all(re.fullmatch(rb"[0-3]+", s) for s in lines), "alphabet")
    columns = [tuple(int(c) for c in col) for col in zip(*(s.decode("ascii") for s in lines))]
    counts = Counter()
    for a in ALL_PLANES_5:
        counts[n - sum(pg_incident(a, p) for p in columns)] += 3
    require(sum(counts.values()) == 1023 and 0 not in counts, "dimension")
    require(min(counts) == d, "distance")
    return {"length": n, "dimension": 5, "distance": d, "weights": dict(sorted(counts.items()))}


def gate4_and_5_q4_codes() -> tuple[dict, dict, list[str], list[str]]:
    mother_rows = (ROOT / "data" / "q4" / "mother65.txt").read_text(encoding="ascii").splitlines()
    require(mother_rows == regenerate_mother65(), "mother regeneration")
    bch_info = verify_bch_roots(mother_rows)
    w_bits = mother_bitplane_census(mother_rows)
    w_scalar = mother_scalar_census(mother_rows)
    require(w_bits == w_scalar["weights"] == {44: 18720, 48: 16380, 52: 30240, 64: 195}, "mother comparison")
    mother_report = {**w_scalar, **bch_info}

    short = [r[:62] for r in mother_rows[:5]]
    require(all(row[62:] == "000" for row in mother_rows[:5]), "systematic shortening")
    cols = list(zip(*short))
    norm = lambda c: min(tuple(gf4_mul(a, int(v)) for v in c) for a in (1, 2, 3))
    uniq = list(map(norm, cols))
    require(uniq[28] == uniq[33] and len(set(uniq)) == 61 and (0,) * 5 not in uniq, "projective puncture")

    expected = {
        "code62": (short, 62, 44),
        "code61": ([r[:61] for r in short], 61, 43),
        "projective61": ([r[:33] + r[34:] for r in short], 61, 43),
        "alternative61": (shorten_matrix(mother_rows, (0, 1, 4), 7), 61, 43),
    }
    witness_report: dict[str, dict] = {}
    for tag, (arr, n, d) in expected.items():
        raw = (ROOT / "data" / "q4" / f"{tag}.txt").read_bytes()
        require(raw == pack_rows(arr), f"transcription: {tag}")
        r1 = q4_verify(raw, n, d)
        r2 = q4_certify(raw, n, d)
        require(r1 == r2, f"dual census mismatch: {tag}")
        witness_report[tag] = r1

    for tag, n, d in [("witness46", 46, 32), ("witness44", 44, 30)]:
        raw = (ROOT / "data" / "q4" / f"{tag}.txt").read_bytes()
        r1 = q4_verify(raw, n, d)
        r2 = q4_certify(raw, n, d)
        require(r1 == r2, f"dual census mismatch: {tag}")
        witness_report[tag] = r1

    return mother_report, witness_report, mother_rows, expected["projective61"][0]


def pg_rays(k: int) -> list[tuple[int, ...]]:
    return [p[:k] for p in ALL_PLANES_5 if not any(p[k:])]


def check_frame(points: list[tuple[int, ...]], expected: int = 7) -> dict:
    plane = pg_rays(3)
    mult = Counter(sum(pg_incident(u, v) for v in points) for u in plane)
    require(mult == {0: expected, 1: 8, 2: 6}, "four-line coverage")
    sides = [u for u in plane if sum(pg_incident(u, v) for v in points) == 2]
    weight = {u: sum(pg_incident(u, v) for v in sides) for u in plane}
    even = {u for u, w in weight.items() if w % 2 == 0}
    require(Counter(weight.values()) == {0: 2, 1: 12, 2: 3, 3: 4}, "quadrangle")
    require(any(even == {p for p in plane if pg_incident(p, v)} for v in plane), "diagonal line")
    return {"coverage": dict(mult), "side_degrees": dict(Counter(weight.values())), "even_on_line": len(even)}


def check_parity(grades: list[int]) -> None:
    require(
        grades == [sum(sum(bool(x) for x in row[:r]) % 2 for row in pg_rays(5)) for r in range(6)],
        "odd spectrum",
    )
    require(7 * 128 > 592 + 48 * 6 and 7 * 160 > 592 + 48 and 7 * 176 > 592 + 48 * 12, "radical thresholds")
    require(7 * 128 > 592 + 153 + 7, "single outlier")


def check_moments(s: dict[int, int], t: int) -> list[int]:
    require(all(v >= 0 for v in s.values()) and all(i in (1, 5, 9, 13, 17) for i in s), "spectrum sign")
    mass = [sum(num * comb(i, l) for i, num in s.items()) for l in range(4)]
    require(mass == [341, 61 * 85, comb(61, 2) * 21, comb(61, 3) * 5 + 16 * t], "unordered moments")
    return mass


def check_nine(v: int, first: int, pairs: int, triples: int, suggest: list[int]) -> list[int]:
    f = (v, first, pairs, triples)
    g = [sum((-1) ** j * comb(4 - j, k - j) * f[j] for j in range(k + 1)) for k in range(4)]
    require(g[1:] == suggest, "plane conversion")
    return g


def check_triple_hist(text: str) -> dict:
    rows = text.splitlines()
    require(rows[0] == "SIZE 10000000 9564", "work totals")
    totals: list[int] = []
    profiles: Counter = Counter()
    seen: set[tuple[int, tuple[int, ...]]] = set()
    for row in rows[1:]:
        tag, *values = row.split()
        vals = list(map(int, values))
        k = vals[0]
        if tag == "D":
            require(len(vals) == 2 and k == len(totals), "key range")
            totals.append(vals[1])
            continue
        require(tag == "H" and len(vals) == 9 and 0 <= k <= 7, "profile")
        h = tuple(vals[1:-1])
        n = vals[-1]
        require((k, h) not in seen and n > 0 and min(h) >= 0, "multiplicity")
        seen.add((k, h))
        require(sum(h) == 22 - 2 * k and sum(i * z for i, z in enumerate(h)) == 3 + k, "local incidence")
        profiles[k] += n
    require(totals == [profiles[i] for i in range(8)], "histogram")
    require(totals == [915, 2016, 1908, 1080, 594, 216, 24, 0] and len(seen) == 15, "triple split")
    return {"pairs": 10**7, "congruent": 9564, "passing": sum(totals), "by_k": totals, "profiles": len(seen)}


def gate6_structure_and_histogram() -> dict:
    require([len(pg_rays(k)) for k in range(1, 6)] == [1, 5, 21, 85, 341], "incidence dimensions")
    quad = check_frame([(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1)])
    require(quad == check_frame([(1, 0, 0), (1, 1, 0), (0, 0, 1), (2, 1, 1)]), "alternate frame")
    pg = pg_rays(3)
    for a in [(1, 0, 0), (1, 1, 0), (1, 2, 0), (1, 2, 3)]:
        require(sum(pg_incident(a, x) for x in pg) == 5, "pencil")
    require(85 * 15 * 15 - 29 * 59 * 21 + 59 * 58 * 5 == 304, "double column")
    odd_grades = [0, 256, 128, 192, 160, 176]
    check_parity(odd_grades)
    require(7 * 160 <= 592 + 48 * 11 and 7 * 160 > 592 + 48 * 10, "rank four check")
    require((37 - 2 * 3) > 5 * 6 and 37 - 2 * 4 <= 5 * 6, "cut boundary")

    spectra = []
    for d in range(4, 13):
        s = {17: 246 - d, 13: 37 + 3 * d, 9: 58 - 3 * d, 5: d}
        t = 174 - 4 * d
        check_moments(s, t)
        require(sum(num * (17 - i) ** 3 for i, num in s.items()) == 48768 - 96 * t, "third moment")
        spectra.append({"five_sections": d, "projective_weights": {61 - i: n for i, n in s.items()}, "triples": t})
    check_moments({17: 341 - 45 - 52 - 1, 13: 45, 9: 52, 1: 1}, 158)
    for r in (0, 1):
        check_nine(34, 117, 180 - r, 84, [19, 33 - r, 61 - 2 * r])
        check_nine(33, 104, 140 - r, 56, [28, 26 - r, 44 - 2 * r])
        check_nine(35, 108, 140 - r, 56, [32, 26 - r, 40 - 2 * r])
    check_nine(35, 130, 185, 120, [10, 5, 0])
    residual = [192 * n * (n - 1) - 99 * 256 * n + 341 * 48 * 52 for n in (65, 64, 63, 62)]
    require(residual == [2496, 3264, 4416, 5952], "parent residual")
    require((85 * 52 - 64 * 65) // 4 == 65 and (21 * 52 - 16 * 62) // 4 == 25, "shortened moments")

    triple_text = (ROOT / "data" / "q4" / "triple_lift_histogram.txt").read_text(encoding="ascii")
    triple_info = check_triple_hist(triple_text)
    return {
        "quadrangle": quad,
        "odd_by_rank": odd_grades,
        "subcode_residual": residual,
        "candidate_spectra_4_to_12": spectra,
        "triple_histogram": triple_info,
    }


def parse_axioms(log: str, expected: list[str]) -> tuple[dict[str, list[str]], list[str]]:
    found: dict[str, list[str]] = {}
    axiom_free: list[str] = []
    for line in log.splitlines():
        hit = re.fullmatch(
            r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",
            line,
        )
        if not hit:
            continue
        name = hit.group(1)
        deps = set(hit.group(2).split(", ")) if hit.group(2) else set()
        require(deps <= ALLOWED_AXIOMS and name not in found, f"unapproved/duplicate axiom on {name}: {deps}")
        found[name] = sorted(deps)
        if not deps:
            axiom_free.append(name)
    require(set(found) == set(expected), f"axiom coverage mismatch: {sorted(set(found) ^ set(expected))[:20]}")
    return found, sorted(axiom_free)


def gate7_lean_cold() -> dict:
    with tempfile.TemporaryDirectory(prefix="cwc_lean_") as tmp:
        cold = Path(tmp)
        (cold / "lean" / "Trade").mkdir(parents=True)
        lib = cold / ".lake" / "build" / "lib" / "lean"
        (lib / "Trade").mkdir(parents=True)
        (cold / "lean-toolchain").write_bytes((ROOT / "lean-toolchain").read_bytes())
        (cold / "lakefile.toml").write_bytes((ROOT / "lakefile.toml").read_bytes())

        base_env = dict(os.environ)
        base_env.pop("LEAN_NUM_THREADS", None)
        base_env.pop("LEAN_PATH", None)
        base_env["LAKE_NO_CACHE"] = "1"
        lean_env = dict(base_env, LEAN_PATH=str(lib))

        def run(cmd: list[str], env: dict[str, str], limit: int = 300) -> str:
            cp = subprocess.run(
                cmd,
                cwd=cold,
                env=env,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
                text=True,
                timeout=limit,
            )
            require(cp.returncode == 0, f"{cmd} exited {cp.returncode}: {cp.stdout[-400:]}")
            return cp.stdout

        lean_ver = run(["lean", "--version"], base_env, limit=60)
        lake_ver = run(["lake", "--version"], base_env, limit=60)
        require("version 4.36.0," in lean_ver, f"unexpected Lean version: {lean_ver.strip()}")
        require("4.36.0" in lake_ver, f"unexpected Lake version: {lake_ver.strip()}")

        compile_seconds: dict[str, float] = {}
        kernel_seconds: dict[str, float] = {}
        thm_counts: dict[str, int] = {}
        all_axioms: set[str] = set()
        all_free: list[str] = []

        for mod, rel in LEAN_MODULES:
            src_bytes = (ROOT / "lean" / rel).read_bytes()
            (cold / "lean" / rel).write_bytes(src_bytes)
            text = src_bytes.decode("utf-8")
            ns_list = re.findall(r"^namespace (\S+)$", text, re.M)
            require(len(ns_list) == 1, f"{mod}: expected 1 namespace, got {ns_list}")
            ns_name = ns_list[0]
            decls = re.findall(r"^(?:private )?theorem ([\w']+)\b", text, re.M)
            require(bool(decls) and len(set(decls)) == len(decls), f"{mod}: bad decl list")
            expected_names = [f"{ns_name}.{d}" for d in decls]

            olean = lib / rel.replace(".lean", ".olean")
            t0 = time.monotonic()
            log = run(
                ["lean", "-R", "lean", "-j1", "-DElab.async=false", "-o", str(olean), f"lean/{rel}"],
                lean_env,
            )
            compile_seconds[mod] = round(time.monotonic() - t0, 2)
            require("warning:" not in log and "error:" not in log, f"diagnostic in {mod}: {log[:400]}")
            mod_ax, mod_free = parse_axioms(log, expected_names)
            thm_counts[mod] = len(mod_ax)
            all_free.extend(mod_free)
            for deps in mod_ax.values():
                all_axioms.update(deps)

        for mod, _ in LEAN_MODULES:
            t0 = time.monotonic()
            log = run(["lake", "env", "leanchecker", "-v", mod], base_env, limit=300)
            kernel_seconds[mod] = round(time.monotonic() - t0, 2)
            require(f"replaying {mod}" in log.splitlines() and "error" not in log.lower(), f"leanchecker failed: {mod}")

    return {
        "version": "4.36.0",
        "imports": "Init only",
        "modules": [m for m, _ in LEAN_MODULES],
        "module_theorem_counts": thm_counts,
        "explicit_theorems": sum(thm_counts.values()),
        "standard_axioms": sorted(all_axioms),
        "axiom_free_theorems": sorted(all_free),
        "set_options": 0,
        "sorry": 0,
        "native_decide": 0,
        "leanchecker_replayed": len(LEAN_MODULES),
        "compile_seconds": compile_seconds,
        "kernel_seconds": kernel_seconds,
    }


def gate8_negative_controls(mother_rows: list[str], p61_rows: list[str]) -> list[dict]:
    controls: list[dict] = []

    def reject(tag: str, expected_err: str, fn, *args) -> None:
        try:
            fn(*args)
        except ValueError as exc:
            require(str(exc) == expected_err, f"{tag}: got {exc!r}, expected {expected_err!r}")
            controls.append({"name": tag, "diagnosis": str(exc)})
        else:
            raise RuntimeError(f"negative control accepted: {tag}")

    # 20 quaternary linear / structure / histogram negative controls.
    raw = pack_rows(p61_rows)
    corrupt_zero = ["0" + r[1:] for r in p61_rows]
    for fn in (q4_verify, q4_certify):
        fname = "verify" if fn is q4_verify else "certify"
        for name, err, bad, dist in [
            ("inflate", "distance", raw, 44),
            ("zero_column", "distance", pack_rows(corrupt_zero), 43),
            ("drop_row", "rows", pack_rows(p61_rows[1:]), 43),
            ("truncate", "length", raw[1:], 43),
            ("repeat_row", "dimension", pack_rows(p61_rows[1:] + [p61_rows[-1]]), 43),
            ("bad_digit", "alphabet", b"9" + raw[1:], 43),
        ]:
            reject(f"{fname}:{name}", err, fn, bad, 61, dist)

    bad_mother = ["0" + mother_rows[0][1:]] + mother_rows[1:]
    reject("parent shift", "cyclic rows", mother_bitplane_census, bad_mother)
    reject("root order convention", "BCH zeros", verify_bch_roots, bad_mother)
    reject("old three-hole error", "four-line coverage", check_frame, [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1)], 3)
    reject("omit rank four", "odd spectrum", check_parity, [0, 256, 128, 192, 176])
    reject("one extra triple", "unordered moments", check_moments, {17: 242, 13: 49, 9: 46, 5: 4}, 159)
    reject("lost r=19 term", "plane conversion", check_nine, 35, 108, 121, 56, [32, 7, 0])
    triple_text = (ROOT / "data" / "q4" / "triple_lift_histogram.txt").read_text(encoding="ascii")
    reject("fake k=7", "histogram", check_triple_hist, triple_text.replace("D 7 0", "D 7 1"))
    reject("lost k=6 row", "histogram", check_triple_hist, "\n".join(triple_text.splitlines()[:-1]))

    # 6 constant-weight structure negative controls.
    reject("double six", "double six", budget_guard, 52, 28, [list(range(6)), list(range(6, 12))])
    reject("exterior capacity (26-1)", "exterior capacity", budget_guard, 52, 28, [[5, 6], list(range(6))])
    reject("exterior capacity (36-0)", "exterior capacity", budget_guard, 52, 28, [list(range(3)), list(range(3, 9))])
    reject("53 height", "53 height", budget_guard, 53, 32, [[0, 1], [2, 3, 4]])
    reject("incorrect gap", "incorrect gap", budget_guard, 52, 28, [[0, 1]])
    reject("slice coefficients", "slice coefficients", cut_cert, [2, -1, 1])

    # 6 constant-weight code verifier negative controls on seed52_27.txt.
    s52_lines = (ROOT / "data" / "cw" / "seed52_27.txt").read_bytes().splitlines()
    bad_wt = b"0" + s52_lines[0][1:] if s52_lines[0][:1] == b"1" else b"1" + s52_lines[0][1:]
    bad_dist_line = s52_lines[0][:-2] + (b"00" if s52_lines[0][-2:] == b"11" else b"11")
    if bad_dist_line.count(b"1") != 8:
        ones = [i for i, ch in enumerate(s52_lines[0]) if ch == 49]
        zeros = [i for i, ch in enumerate(s52_lines[0]) if ch == 48]
        arr = bytearray(s52_lines[0])
        arr[ones[0]] = 48
        arr[zeros[0]] = 49
        bad_dist_line = bytes(arr)
    for tag, err, payload in [
        ("cw:alphabet", "alphabet", b"2" + s52_lines[0][1:] + b"\n" + b"\n".join(s52_lines[1:]) + b"\n"),
        ("cw:count", "count", b"\n".join(s52_lines[:-1]) + b"\n"),
        ("cw:length", "length", s52_lines[0][:-1] + b"\n" + b"\n".join(s52_lines[1:]) + b"\n"),
        ("cw:weight", "weight", bad_wt + b"\n" + b"\n".join(s52_lines[1:]) + b"\n"),
        ("cw:duplicate", "duplicate", s52_lines[0] + b"\n" + b"\n".join(s52_lines[:-1]) + b"\n"),
        ("cw:distance", "distance", bad_dist_line + b"\n" + b"\n".join(s52_lines[1:]) + b"\n"),
    ]:
        reject(tag, err, check_cw, payload, 52, 14, 8, 27)

    require(len(controls) == 32, f"expected 32 negative controls, got {len(controls)}")
    return controls


def main() -> int:
    parser = argparse.ArgumentParser(description="Cold verifier for constant-weight & quaternary code reductions")
    parser.add_argument("--json-out", type=Path, default=None, help="Optional JSON report path")
    args = parser.parse_args()

    t0 = time.monotonic()
    hygiene = gate1_hygiene()
    cw = gate2_cw_and_skeletons()
    cpp_profiles = gate3_cpp_and_python_profiles()
    mother, witnesses, mother_rows, p61_rows = gate4_and_5_q4_codes()
    structure = gate6_structure_and_histogram()
    lean = gate7_lean_cold()
    controls = gate8_negative_controls(mother_rows, p61_rows)
    wall_seconds = round(time.monotonic() - t0, 2)
    peak_rss_kib = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss

    report = {
        "package": "s03-codetables-cw-exclusions",
        "all_passed": True,
        "record_claim": False,
        "global_exclusion": False,
        "wall_seconds": wall_seconds,
        "child_peak_rss_KiB": peak_rss_kib,
        "hygiene": hygiene,
        "cw_baselines_and_skeletons": cw,
        "cpp_python_profiles": cpp_profiles,
        "mother_65_8_44": mother,
        "q4_witnesses": witnesses,
        "q4_structure": structure,
        "lean": lean,
        "negative_controls": controls,
        "negative_control_count": len(controls),
    }
    if args.json_out is not None:
        args.json_out.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")

    print(
        f"PASS: {lean['leanchecker_replayed']}/{len(LEAN_MODULES)} Lean 4.36.0 modules "
        f"({lean['explicit_theorems']} theorems, 0 set_option), "
        f"16 CW skeletons + 6 dual-checked Q4 witnesses + mother [65,8,44]_4, "
        f"{len(controls)}/32 negative controls rejected, "
        f"{wall_seconds}s wall, {peak_rss_kib} KiB peak child RSS"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
