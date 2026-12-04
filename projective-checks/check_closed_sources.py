"""Construct and audit the actual colours on directed two-in, two-out source cycles."""
from collections import Counter
from itertools import combinations, product
from random import Random

P=frozenset(range(4)); PAIRS=list(map(frozenset,combinations(sorted(P),2)))


def action(a,b,h,side,out):
    for x,y in product(a,b):
        if len({h,x,y})!=3:continue
        if out==next(iter((a if side==0 else b)-{(x,y)[side]})):
            return x,y
    return None


def gap(a,b,d,f):
    for x,y in product(a,d):
        p=action(a,b,y,0,x); q=action(d,f,x,0,y)
        if p and q:return x,y,p,q
    raise AssertionError((a,b,d,f))


def parallel(lists):
    n=len(lists);u=[a|b for a,b in lists]
    common=set.intersection(*map(set,u));desired=[None]*n
    if common:
        h=min(common);desired=[h]*n
    else:
        restricted=[i for i,v in enumerate(u) if v!=P]
        miss={i:next(iter(P-u[i])) for i in restricted}
        starts=[i for j,i in enumerate(restricted) if miss[i]!=miss[restricted[j-1]]]
        assert len(starts)>=2
        for j,i in enumerate(starts):
            nxt=starts[(j+1)%len(starts)];h=miss[nxt]
            k=i
            while True:
                desired[k]=h;k=(k+1)%n
                if k==nxt:break
    for i,(a,b) in enumerate(lists):
        h,out=desired[i-1],desired[i]
        assert any(action(a,b,h,side,out) for side in (0,1))


if __name__=='__main__':
    options=[(a,b) for a,b in product(PAIRS,repeat=2) if a!=b]
    counts=Counter()
    for (a,b),(d,f) in product(options,repeat=2):
        x,y,p,q=gap(a,b,d,f)
        assert len({y,*p})==len({x,*q})==3 and x!=p[0] and y!=q[0]
        counts['reciprocal pair']+=1
    for args in product(options,repeat=3):parallel(args);counts['three-vertex parallel cycle']+=1
    rng=Random(8351)
    for n in (4,5,7,11,32,65):
        for _ in range(170):
            parallel([rng.choice(options) for j in range(n)]);counts['longer parallel cycle']+=1
    print('Constructed closed-source edge assignments:',dict(counts))
