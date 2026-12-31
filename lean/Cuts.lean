import Init

namespace Cuts

-- Eight fixed points. A fixed four containing two transpositions
-- leaves all four moved points short of a fixed neighbour.
theorem noDoubleFour (short missing : Nat)
    (need : 4 ≤ short) (charge : short ≤ missing) (holes : missing ≤ 2) :
    False := by omega

-- For a fixed five containing two transpositions, all but at most c
-- of those transpositions need a moving four anchored at a fixed point.
-- An anchored orbit can serve at most one of the two.
theorem doubleFiveDemand (c a served skipped : Nat)
    (need : served + skipped = 2) (crossHoles : skipped ≤ c)
    (separate : served ≤ a) : 2 ≤ a+c := by omega

-- b fixed holes, q holes within transpositions, 2c cross holes,
-- 2h holes between transpositions. u,v pure fixed fours and fives.
-- x,y,z fixed mixed blocks of types 2+2, 3+2 and 1+2+2.
-- a moving four orbits with a fixed point. k,m all moving orbits by size.
structure Counts where
  b : Nat
  q : Nat
  c : Nat
  h : Nat
  u : Nat
  v : Nat
  x : Nat
  y : Nat
  z : Nat
  a : Nat
  k : Nat
  m : Nat
  holes : b+q+2*c+2*h=2
  trans : x+y+2*z+q=12
  fixedPairs : 6*u+10*v+x+3*y+b=28
  four : u+x+2*k=9
  five : v+y+z+2*m=44
  fixedFour : 4*u+2*x+2*a=8+2*b+2*c
  anchors : a ≤ 2*b+c
  pureFive : v ≤ 1
  demand : 0 < z → 2 ≤ a+c

-- Zero double fives force both fixed endpoints to anchor.
theorem zeroDouble (p : Counts) (none : p.z=0) :
    p.b=1 ∧ p.q=1 ∧ p.c=0 ∧ p.a=2 ∧ p.v=0 := by
  have hh := p.holes
  have hi := p.fixedFour
  have ha := p.anchors
  have hv := p.pureFive
  have he : 6*p.z+3*p.q+p.b+2*p.c = 10*(p.u+p.v)+2*p.a := by
    have := p.trans
    have := p.fixedPairs
    omega
  have huv : p.u+p.v=0 := by omega
  have hf := p.four
  have hb : p.b=0 ∨ p.b=1 ∨ p.b=2 := by omega
  rcases hb with h|h|h
  · omega
  · omega
  · have := p.trans
    have := p.five
    omega

theorem narrowHoles (b c q h a : Nat) (holes : b+q+2*c+2*h=2)
    (cap : a≤2*b+c) (demand : 2≤a+c) :
    (b=0 ∧ c=1 ∧ q=0 ∧ a=1) ∨
    (b=1 ∧ c=0 ∧ q=1 ∧ a=2) ∨
    (b=2 ∧ c=0 ∧ q=0 ∧ 2≤a ∧ a≤4) := by omega

theorem fixedParity (u x k a : Nat)
    (degrees : 2*u+x+a=6) (cols : u+x+2*k=9)
    (low : 2≤a) (high : a≤4) :
    (a=2 ∧ u=1) ∨ (a=3 ∧ u=0) ∨ (a=4 ∧ u=1) := by
  have h : a=2 ∨ a=3 ∨ a=4 := by omega
  rcases h with h|h|h <;> omega

theorem smallMultiple (z v : Nat) (hz : 0<z) (hv : v≤1)
    (h : 6*z=10*(1+v) ∨ 6*z=10*v) : False := by
  have v01 : v=0 ∨ v=1 := by omega
  rcases v01 with h0|h1 <;> omega

theorem lastMultiple (z v a u : Nat) (hv : v≤1)
    (he : 6*z+2=10*(u+v)+2*a)
    (hc : (a=2 ∧ u=1) ∨ (a=3 ∧ u=0) ∨ (a=4 ∧ u=1)) :
    a=2 ∧ v=0 := by
  have v01 : v=0 ∨ v=1 := by omega
  rcases hc with ⟨ha,hu⟩|⟨ha,hu⟩|⟨ha,hu⟩ <;>
    rcases v01 with h0|h1 <;> omega

theorem profile (p : Counts) :
    (p.b=1 ∨ p.b=2) ∧ p.c=0 ∧ p.a=2 ∧ p.v=0 := by
  by_cases hn : p.z=0
  · obtain ⟨hb,_,hc,ha,hv⟩ := zeroDouble p hn
    exact ⟨Or.inl hb,hc,ha,hv⟩
  have hz : 0<p.z := by omega
  have he : 6*p.z+3*p.q+p.b+2*p.c = 10*(p.u+p.v)+2*p.a := by
    have := p.trans
    have := p.fixedPairs
    have := p.fixedFour
    omega
  have hi := p.fixedFour
  have hf := p.four
  rcases narrowHoles _ _ _ _ _ p.holes p.anchors (p.demand hz) with
    ⟨hb,hc,hq,ha⟩ | ⟨hb,hc,hq,ha⟩ | ⟨hb,hc,hq,lo,up⟩
  · have hu : p.u=1 := by omega
    exact False.elim (smallMultiple _ _ hz p.pureFive (Or.inl (by omega)))
  · have hu : p.u=0 := by omega
    exact False.elim (smallMultiple _ _ hz p.pureFive (Or.inr (by omega)))
  · have hp := fixedParity p.u p.x p.k p.a (by omega) hf lo up
    obtain ⟨a,v⟩ := lastMultiple p.z p.v p.a p.u p.pureFive (by omega) hp
    exact ⟨Or.inr hb,hc,a,v⟩

-- Two different anchors require two distinct fixed points with positive
-- hole degree. Two simple edges have at most one vertex of degree two.
theorem oneLeaf (l r both : Nat) (a : 1 ≤ l) (b : 1 ≤ r)
    (shared : both ≤ 1) (unionSize : l+r ≤ 2+both) :
    l=1 ∨ r=1 := by omega

-- Every anchored four orbit must serve a transposition in every double
-- five in this profile. Its anchor cannot itself belong to such a five.
theorem noAnchorOverlap (available served : Nat) (a : available=2)
    (b : 2 ≤ served) (overlap : served+1 ≤ available) : False := by omega

structure Anchor (p : Counts) where
  l : Nat
  t : Nat
  u : Nat
  v : Nat
  x : Nat
  y : Nat
  z : Nat
  half : Nat
  pure : v ≤ p.v
  leaf : l=1
  active : 1 ≤ t
  fours : u+x+2*t=1+l
  pairs : 3*u+4*v+x+2*y+l=7
  evenFixed : u+v+x+y+z=2*half
  separate : p.c=0 → p.a=2 → z=0

theorem excludeEight (p : Counts) (w : Anchor p) : False := by
  obtain ⟨_,hc,ha,hv⟩ := profile p
  have hz := w.separate hc ha
  have := w.pure
  have := w.leaf
  have := w.active
  have := w.fours
  have := w.pairs
  have := w.evenFixed
  omega

-- A moving orbit under an involution, projected to k transpositions.
-- z0,z1,z2 count other moving orbits sharing 0,1,2 transpositions.
-- extra counts additional moving incidences from uncovered transpositions.
theorem orbitMeet (k t z0 z1 z2 extra : Nat)
    (num : z0+z1+z2+1=t) (sum : z1+2*z2=6*k+extra)
    (capacity : (k=5 → z2≤10) ∧ (k=4 → z2≤6) ∧ (k=3 → z2≤3)) :
    (k=5 → 21+extra+z0 ≤ t) ∧ (k=4 → 19+extra+z0 ≤ t) ∧
    (k=3 → 16+extra+z0 ≤ t) := by omega

-- At a six-column in either 52 frame, the other 42 columns
-- through it are distinct. The nine disjoint columns have total size 44.
theorem residualGraph (f g : Nat) (number : f+g+42+1=52)
    (degree : 4*f+5*g=22*2) : f=1 ∧ g=8 := by omega


-- Remaining possible involutions. The flags use the same meanings as
-- Counts, with w fixed fours containing two transpositions.
structure Small (f : Nat) where
  b : Nat
  q : Nat
  c : Nat
  h : Nat
  u : Nat
  v : Nat
  x : Nat
  y : Nat
  z : Nat
  w : Nat
  a : Nat
  k : Nat
  m : Nat
  holes : b+q+2*c+2*h=2
  trans : 2*(x+y+2*z+2*w+q)+f=32
  four : u+x+w+2*k=9
  five : v+y+z+2*m=44
  fixedFour : 4*u+2*x+2*a=f+2*b+2*c
  anchors : a ≤ 2*b+c
  pure : u+v ≤ 1

theorem twoFixed (p : Small 2)
    (pairs : 6*p.u+10*p.v+p.x+3*p.y+p.b=1) : p.q=2 ∨ (p.b=1 ∧ p.q=1 ∧ p.a=2) := by
  have hh := p.holes
  have hi := p.fixedFour
  have ha := p.anchors
  have eq : 4*p.u+10*p.v+3*p.y+2*p.b+p.c=0+p.a := by omega
  have modEq : 90+4*p.u+8*p.v+2*p.y+p.b+p.q=4*(p.k+p.m) := by
    have := p.trans
    have := p.four
    have := p.five
    omega
  have hz : p.u+p.v+p.y=0 := by omega
  have he : p.b+p.q=2 := by omega
  omega

theorem fourFixed (p : Small 4)
    (pairs : 6*p.u+10*p.v+p.x+3*p.y+p.b=6) :
    p.q=2 ∨ p.c=1 ∨ (p.b=2 ∧ p.x=4 ∧ p.a=0 ∧ p.u=0 ∧ p.y=0) := by
  have hh := p.holes
  have hi := p.fixedFour
  have ha := p.anchors
  have eq : 4*p.u+10*p.v+3*p.y+2*p.b+p.c=4+p.a := by omega
  have modEq : 86+4*p.u+8*p.v+2*p.y+p.b+p.q=4*(p.k+p.m) := by
    have := p.trans
    have := p.four
    have := p.five
    omega
  have he : p.y=0 ∨ p.y=1 := by omega
  have hu : p.u=0 ∨ p.u=1 := by omega
  have hv : p.v=0 := by omega
  have hd : p.b+p.q+2*p.y=2 := by omega
  rcases hu with h|h <;> rcases he with g|g <;> omega

theorem paschPoint (x y z t : Nat) (one : x=1) (others : x+2*y=5)
    (even : x+y+z=2*t) : 1 ≤ z := by omega

theorem sixFixed (p : Small 6)
    (pairs : 6*p.u+10*p.v+p.x+3*p.y+p.b=15)
    (fourLimit : p.u=1 → p.y≤1)
    (fiveStar : p.v=1 → 5≤1+2*p.b)
    (pasch : p.y=4 → p.c=0 → 6 ≤ p.z+2*p.b) :
    p.b=2 ∧ ((p.v=1 ∧ p.x=3 ∧ p.a=2 ∧ p.y=0) ∨
      (p.v=0 ∧ p.x=1 ∧ p.a=4 ∧ p.y=4)) := by
  have hh := p.holes
  have hi := p.fixedFour
  have ha := p.anchors
  have eq : 4*p.u+10*p.v+3*p.y+2*p.b+p.c=12+p.a := by omega
  have modEq : 78+4*p.u+8*p.v+2*p.y+p.b+p.q=4*(p.k+p.m) := by
    have := p.trans
    have := p.four
    have := p.five
    omega
  have hpu := p.pure
  have hu : p.u=0 := by omega
  by_cases h : p.v=1
  · have := fiveStar h
    omega
  have hy : p.y=3 ∨ p.y=4 := by omega
  have he : p.b+p.q+8=2*p.y+2 := by
    rcases hy with e|e <;> omega
  have hy4 : p.y=4 := by omega
  have hc : p.c=0 := by omega
  have lim := pasch hy4 hc
  have ht := p.trans
  omega

theorem fixedMatching (incident missing : Nat)
    (meet : incident+missing=3) (deg : incident=1+missing) :
    missing=1 := by omega

-- With two holes each swapping internally, co-appearances of
-- the two transpositions on moving four-columns come in pairs.
theorem matchingLinks (orbits links : Nat)
    (moving : links=2*orbits) (crossPairs : links ≤ 4) :
    links=0 ∨ links=2 ∨ links=4 := by omega


-- One fixed point under an order-three automorphism in 52-33-0.
-- Its five four-columns and three five-columns split into fixed blocks
-- and orbits of length three. A fixed five cannot occur.
theorem oneFixed (mixed a b : Nat) (fours : mixed+3*a=5) (fives : 3*b=3) :
    (mixed=2 ∨ mixed=5) ∧ b=1 := by omega

-- In the five-mixed case, the four groups under the anchored five-orbit
-- have 26 residual incidences and twelve pairs BETWEEN groups.
-- Doubled groups contribute one extra internal pair each. The two
-- free groups necessarily double once each.
theorem fourGroups (n0 n1 n2 n3 n4 n5 : Nat)
    (num : n0+n1+n2+n3+n4+n5=14)
    (deg : n1+2*n2+3*n3+4*n4+5*n5=26)
    (pairs : n2+3*n3+6*n4+10*n5=12+2) :
    n0+n3+3*n4+6*n5=2 := by omega


-- A single six A in length 52. Every point outside A meets its
-- six points in six distinct columns. Both surviving deficit positions
-- put every other triple through A and every hole entirely outside A.
theorem exteriorSlots (touch miss : Nat)
    (partners : touch=6) (degree : touch+miss=8) : miss=2 := by omega

theorem crossingFives (t i : Nat) (atA : i+2*6=3*6+t) :
    i=6+t := by omega

-- Sum the point identity over the unique disjoint four B.
-- totalF counts five-incidences, not distinct columns. At most one
-- endpoint of the single possible missing pair can lie on B.
theorem fourShortfall (t l i totalF onTriple missing inside outside : Nat)
    (deficit : t+l=1) (crossing : i=6+t)
    (rowSum : totalF+missing=3*4+onTriple) (hole : missing≤l)
    (split : totalF=inside+outside) (linear : inside≤i)
    (second : outside≤4) : False := by omega

structure SixSlice (t l i : Nat) where
  totalF : Nat
  onTriple : Nat
  missing : Nat
  inside : Nat
  outside : Nat
  rowSum : totalF+missing=3*4+onTriple
  hole : missing≤l
  split : totalF=inside+outside
  linear : inside≤i
  second : outside≤4

theorem eliminateSingleSix (t l i f g : Nat)
    (deficit : t+l=1) (atA : i+2*6=3*6+t)
    (length : f+g+42+1=52) (exterior : 4*f+5*g=22*2)
    (selectFour : 0<f → Nonempty (SixSlice t l i)) : False := by
  have hi := crossingFives t i atA
  have hf := (residualGraph f g length exterior).1
  obtain ⟨s⟩ := selectFour (by omega)
  exact fourShortfall t l i s.totalF s.onTriple s.missing s.inside s.outside
    deficit hi s.rowSum s.hole s.split s.linear s.second


-- Sum a point-column incidence table in either order.
def mass {α : Type} : List α → (α → Nat) → Nat
  | [], _ => 0
  | x :: xs, f => f x + mass xs f

theorem massAdd {α : Type} (xs : List α) (f g : α → Nat) :
    mass xs (fun i => f i + g i) = mass xs f + mass xs g := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp only [mass, ih]; omega

theorem boundedMass {α : Type} (xs : List α) (f : α → Nat)
    (bound : ∀ i ∈ xs, f i ≤ 1) : mass xs f ≤ xs.length := by
  induction xs with
  | nil => simp [mass]
  | cons i is ih =>
    have h := bound i (by simp)
    have h' := ih (fun j hj => bound j (by simp [hj]))
    simp only [mass, List.length_cons]
    omega

theorem transposeMass {α β : Type} (xs : List α) (bs : List β) (M : α → β → Nat) :
    mass xs (fun i => mass bs (M i)) =
    mass bs (fun j => mass xs (fun i => M i j)) := by
  induction xs with
  | nil =>
    change 0 = mass bs (fun _ => 0)
    induction bs with
    | nil => rfl
    | cons _ _ ih => simp only [mass, ← ih, Nat.add_zero]
  | cons i is ih =>
    simp only [mass, massAdd, ih]

theorem rowFloor {α : Type} (xs : List α) (f : α → Nat)
    (bound : ∀ i ∈ xs, 3 ≤ f i) : 3*xs.length ≤ mass xs f := by
  induction xs with
  | nil => simp [mass]
  | cons i is ih =>
    have h := bound i (by simp)
    have h' := ih (fun j hj => bound j (by simp [hj]))
    simp only [mass, List.length_cons]
    omega

-- B is a disjoint four. Cross and rest are the five-columns meeting
-- and avoiding A respectively. The incidence table need not be square.
theorem disjointFourImpossible {α β : Type}
    (B : List α) (cross rest : List β) (M : α → β → Nat)
    (missing : α → Nat) (t l : Nat) (deficit : t+l=1)
    (size : B.length=4) (height : cross.length=6+t)
    (linear : ∀ j ∈ cross, mass B (fun i => M i j) ≤ 1)
    (outside : ∀ i ∈ B, mass rest (M i) ≤ 1)
    (holes : mass B missing ≤ l)
    (localFloor : ∀ i ∈ B, 3 ≤ mass cross (M i) + mass rest (M i) + missing i) :
    False := by
  have lo := rowFloor B (fun i => mass cross (M i) + mass rest (M i) + missing i) localFloor
  rw [massAdd, massAdd, transposeMass B cross M] at lo
  have h₁ := boundedMass cross (fun j => mass B (fun i => M i j)) linear
  have h₂ := boundedMass B (fun i => mass rest (M i)) outside
  omega


-- If both fixed triples lie under the anchored four-orbit, each
-- must occur in four of the other five five-orbits. Their overlap
-- exceeds the two remaining joint appearances.
theorem modeTwo (both first second unused : Nat)
    (one : both+first=4) (two : both+second=4)
    (total : both+first+second+unused=5)
    (pairLimit : both+1≤3) : False := by omega

end Cuts
#print axioms Cuts.noDoubleFour
#print axioms Cuts.doubleFiveDemand
#print axioms Cuts.zeroDouble
#print axioms Cuts.profile
#print axioms Cuts.oneLeaf
#print axioms Cuts.noAnchorOverlap
#print axioms Cuts.excludeEight
#print axioms Cuts.orbitMeet
#print axioms Cuts.residualGraph
#print axioms Cuts.twoFixed
#print axioms Cuts.fourFixed
#print axioms Cuts.paschPoint
#print axioms Cuts.sixFixed
#print axioms Cuts.fixedMatching
#print axioms Cuts.matchingLinks
#print axioms Cuts.oneFixed
#print axioms Cuts.fourGroups
#print axioms Cuts.exteriorSlots
#print axioms Cuts.crossingFives
#print axioms Cuts.fourShortfall
#print axioms Cuts.eliminateSingleSix
#print axioms Cuts.massAdd
#print axioms Cuts.boundedMass
#print axioms Cuts.transposeMass
#print axioms Cuts.rowFloor
#print axioms Cuts.disjointFourImpossible
#print axioms Cuts.modeTwo
#print axioms Cuts.narrowHoles
#print axioms Cuts.fixedParity
#print axioms Cuts.smallMultiple
#print axioms Cuts.lastMultiple
