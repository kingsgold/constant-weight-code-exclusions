from pathlib import Path
import json, sys
def snapshot():
    paths = [Path('..')/p for p in ('r00_phase0','r01','r02','r03_pi')]
    files = [p for d in paths for p in d.rglob('*') if p.is_file()]
    files += [p for p in Path('..').iterdir() if p.is_file()]
    return {str(p):[p.stat().st_size,p.stat().st_mtime_ns,p.stat().st_ino] for p in sorted(files)}
if __name__=='__main__':
    out=Path('protected.json')
    data=snapshot()
    if sys.argv[1:] == ['init']:
        with out.open('x') as f: json.dump(data,f,indent=1)
    if data!=json.loads(out.read_text()): sys.exit('baseline drift')
    print('protected files',len(data))
