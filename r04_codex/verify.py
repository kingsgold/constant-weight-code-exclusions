"""Independent integer checks. Accept neither a score in place of a witness nor a timeout as a proof."""
from itertools import combinations
from collections import Counter
from pathlib import Path
import sys,json
def check(ok,reason):
    if not ok: raise ValueError(reason)
def code(words,n,m,w,d):
    check(len(words)==m and len(set(words))==m,'word count / duplicate')
    for a in words: check(len(a)==n and set(a)<={'0','1'} and a.count('1')==w,'length / alphabet / weight')
    dist=min(sum(x!=y for x,y in zip(a,b)) for a,b in combinations(words,2))
    check(dist>=d,'distance')
    return dist
def classify(v,cols):
    h=[b for b in cols if len(b)==2]
    if v==25:
        check(set(map(len,cols))=={5},'control')
        return 'AG'
    if v==28:
        ex=sorted((b for b in cols if len(b) not in (4,5)),key=len)
        check(len(ex)==2,'deficits')
        a,b=ex
        return f'52-{len(a)}{len(b)}-{len(a&b)}'
    check(v==32 and Counter(map(len,cols))=={2:2,4:9,5:44},'profile')
    ends=h[0]|h[1]
    adj=Counter(x for pair in h for x in pair)
    fours=[b for b in cols if len(b)==4]
    check(all(sum(p in b for b in fours)==adj[p]+1 for p in range(32)),'endpoint multiplicities')
    links=[]
    for b in fours:
        check(len(b&ends)<=2,'endpoint clique')
        if len(b&ends)==2: links.append(b&ends)
    k=len(links)
    if len(ends)==3: return '53-V'+str(k)
    suffix=('a' if links[0]&links[1] else 'd') if k==2 else ''
    return '53-M'+str(k)+suffix

def verify(row):
    key,v,cost=row['name'],row['v'],row['cost']
    check(type(cost)==int and cost>=0 and type(v)==int and v in [25,28,32],'header')
    check(all(type(b)==list and 2<=len(b)<=6 and len(set(b))==len(b)
              and all(type(x)==int and 0<=x<v for x in b) for b in row['blocks']),'bad column')
    cols=list(map(set,row['blocks']))
    check(classify(v,cols)==key,'orbit')
    n,w,d={25:(30,6,10),28:(52,8,14),32:(53,8,14)}[v]
    real=[b for b in cols if len(b)>2]
    check(len(real)==n,'length')
    frozen=[b for b in cols if len(b) not in (4,5) or (v==32 and len(b)==4)]
    check(all(len(b&c)<=1 for b,c in combinations(frozen,2)),'bad fixed pair')
    for x in range(v):
        check(sum(x in b for b in real)==w,'weight')
        check(sum(len(b)-1 for b in cols if x in b)==v-1,'local capacity')
    inter=[len(b&c) for b,c in combinations(cols,2)]
    check(sum(k*(k-1)//2 for k in inter)==cost,'score')
    if cost==0:
        words=[''.join('1' if x in b else '0' for b in real) for x in range(v)]
        code(words,n,v,w,d)
    return cost
def baselines():
    return {n:code(Path(f'../r01/seeds/{n}.txt').read_text().splitlines(),n,m,8,14) for n,m in [(52,27),(53,31)]}
def read(path):
    return [json.loads(s) for s in Path(path).read_text().splitlines()]
def suite(rows):
    keys={'AG'}|{'52-'+tag for tag in '22-0 22-1 23-0 23-1 33-0 33-1 26-0 36-1'.split()}|{'53-'+tag for tag in 'M0 M1 M2a M2d M3 M4 V0 V1'.split()}
    check(len(rows)==17 and set(row['name'] for row in rows)==keys,'missing case')
    return {row['name']:verify(row) for row in rows}
if __name__=='__main__':
    if sys.argv[1]=='test':
        print(baselines())
        it=iter(Path('inputs').read_text().splitlines())
        rows=[]
        for s in it:
            key,v,_,n=s.split()
            b=[list(map(int,next(it).split()[1:])) for _ in range(int(n))]
            k=Counter(pair for col in b for pair in combinations(sorted(col),2))
            rows.append(dict(name=key,v=int(v),blocks=b,cost=sum(z*(z-1)//2 for z in k.values())))
        print(suite(rows))
    else:
        print(suite(read(sys.argv[1])))
