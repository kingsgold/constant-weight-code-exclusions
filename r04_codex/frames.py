"""Create inputs using degree equations only. Edges of size 2 are placeholders."""
from itertools import combinations
from collections import Counter

def cases():
    cols=[[5*x+(a*x+b)%5 for x in range(5)] for a in range(5) for b in range(5)]
    cols.extend([list(range(5*i,5*i+5)) for i in range(5)])
    cols[0][0],cols[1][1]=cols[1][1],cols[0][0]
    yield 'AG',25,[],cols
    for a,b in ((2,2),(2,3),(3,3),(2,6),(3,6)):
        for c in range(2):
            if b==6 and c!=a-2: continue
            yield fill(f'52-{a}{b}-{c}',28,[list(range(a)),list(range(a-c,a-c+b))])
    for key,edges in [('M0',[]),('M1',[(0,2)]),('M2a',[(0,2),(0,3)]),
                      ('M2d',[(0,2),(1,3)]),('M3',[(0,2),(1,3),(0,3)]),
                      ('M4',[(0,2),(1,3),(0,3),(1,2)]),('V0',[]),('V1',[(1,2)])]:
        holes=[[0,1],[2,3]] if key[0]=='M' else [[0,1],[0,2]]
        deg=Counter(x for edge in holes for x in edge)
        small=list(map(list,edges))
        for v,d in sorted(deg.items()):
            for _ in range(1+d-sum(v in s for s in small)): small.append([v])
        while len(small)<9: small.append([])
        free=iter(range(len(deg),32))
        for s in small: s.extend(next(free) for _ in range(4-len(s)))
        yield fill('53-'+key,32,holes+small)

def fill(name,v,fixed):
    need={4:[],5:[]}
    for x in range(v):
        rows=[b for b in fixed if x in b]
        deg=8-sum(len(b)>2 for b in rows)
        n5=v-1-sum(len(b)-1 for b in rows)-3*deg
        if not 0<=n5<=deg: raise ValueError(name)
        need[4].extend([x]*(deg-n5))
        need[5].extend([x]*n5)
    move=[]
    for k,row in need.items():
        n,r=divmod(len(row),k)
        if r: raise ValueError(name)
        move.extend(row[i::n] for i in range(n))
    return name,v,fixed,move

if __name__=='__main__':
    for key,v,f,m in cases():
        print(key,v,len(f),len(f)+len(m))
        for col in f+m: print(len(col),*col)
