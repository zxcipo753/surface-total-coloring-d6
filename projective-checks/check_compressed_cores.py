"""Exact coefficient checks on the three local star types after simultaneous suppression."""
from collections import Counter, defaultdict
from itertools import combinations, product
from random import Random
import networkx as nx


def factors(ports, division):
    def difference(a,b):return {a:1,b:-1}
    if division is None:return [difference(a,b) for a,b in combinations(ports,2)]
    a,b=division
    return [difference(p,q) for s in (a,b) for p,q in combinations(s,2)] + [{**dict.fromkeys(a,1),**dict.fromkeys(b,-1)}]


def bounded(forms,core):
    keys=sorted(core);at={x:i for i,x in enumerate(keys)}
    forms=[{at[x]:a for x,a in f.items() if x in at} for f in forms if set(f)&core]
    degree=[sum(j in f for f in forms) for j in range(len(keys))]
    track={tuple(0 for _ in keys):1}
    for f in forms:
        new=defaultdict(int)
        for state,val in track.items():
            for j,a in f.items():
                if state[j]+1<degree[j]:
                    s=state[:j]+(state[j]+1,)+state[j+1:];new[s]+=val*a
        track={s:v for s,v in new.items() if v}
    return bool(track)


def check(g, visits, rng, counts):
    edges=list(g.edges());ids={tuple(sorted(e)):i for i,e in enumerate(edges)}
    rings=set()
    for ring in nx.simple_cycles(nx.DiGraph(g)):
        if len(ring)>2:rings.add(tuple(sorted(ids[tuple(sorted((ring[i-1],v)))] for i,v in enumerate(ring))))
    options=[]
    for v in g:
        es=[ids[tuple(sorted((u,v)))] for u in g[v]]
        if len(es)==2:options.append([factors(es,None)])
        if len(es)==3:options.append([factors(es,None)]+[factors(es,([a],set(es)-{a})) for a in es])
        if len(es)==4:options.append([factors(es,([es[0],a],set(es)-{es[0],a})) for a in es[1:]])
    lookup=(list(product(*options)) if visits is None else [tuple(rng.choice(opts) for opts in options) for _ in range(visits)])
    is_odd_cycle=len(edges)==len(g) and len(edges)%2
    for parts in lookup:
        forms=[f for site in parts for f in site]
        found=None
        for r in sorted(rings,key=lambda x:(len(x),x)):
            C=set(r)
            if bounded(forms,C):found='cycle';break
            vs=set(v for e in r for v in edges[e])
            for j,e in enumerate(edges):
                if len(vs&set(e))==1 and bounded(forms,C|{j}):found='cycle and one edge';break
            if found:break
        if is_odd_cycle:assert found is None;counts['odd-cycle controls']+=1
        else:assert found;counts[found]+=1


if __name__=='__main__':
    rng=Random(267);counts=Counter()
    for g in nx.graph_atlas_g():
        if not 3<=len(g)<=6 or not nx.is_connected(g):continue
        if not all(2<=d<=4 for _,d in g.degree()):continue
        check(g,None if len(g)<=5 else 4,rng,counts)
    # Explicit digons test the two allowed local turn multiplicities.
    for i,j in product((1,2),repeat=2):
        fs=[]
        for k in (i,j):fs.extend([{0:1,1:-1}]+([{0:1,1:1}] if k==2 else []))
        assert bounded(fs,{0,1});counts['digon controls']+=1
    print('Compressed polynomial witnesses:',dict(counts))
