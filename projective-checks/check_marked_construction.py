"""Reconstruct marked surface colourings in three separate stages.

The saved inputs specify only protected matchings, marks, a cut and a point
colouring off the roots. White edges are solved first. At that point the
inputs, the releases and every old incidence at a root are still unknown.
"""
from collections import Counter
from itertools import combinations, product
import json
from pathlib import Path

import pycosat
from check_colours import check_total, edge
from surface_graphs import graph


P = frozenset(range(4))


def components(neighbours):
    unseen = {v for v,ns in neighbours.items() if ns}
    while unseen:
        v = min(unseen)
        block, stack = {v}, [v]
        while stack:
            for w in neighbours[stack.pop()] - block:
                block.add(w)
                stack.append(w)
        ends = [v for v in block if len(neighbours[v]) == 1]
        assert len(ends) in (0,2) and max(len(neighbours[v]) for v in block) <= 2
        v = min(ends or block)
        order = [v]
        while len(order) < len(block):
            order.append(min(neighbours[order[-1]] - set(order)))
        unseen -= block
        yield order, not ends


def white_colouring(white, incident, forbidden, paths):
    domain = {e:P-forbidden[e[0]]-forbidden[e[1]] for e in sorted(white)}
    keys = {e:i for i,e in enumerate(domain)}
    def literal(e,h):
        return keys[e]*4+h+1
    clauses = []
    for e,allowed in domain.items():
        clauses.append([literal(e,h) for h in allowed])
        clauses.extend([-literal(e,h),-literal(e,k)] for h,k in combinations(allowed,2))
    for es in incident.values():
        for e,f in combinations(es,2):
            clauses.extend([-literal(e,h),-literal(f,h)] for h in domain[e]&domain[f])
    for y,w,signed in paths:
        es = sorted(incident[y]|incident[w])
        for values in product(*(domain[e] for e in es)):
            supply = dict(zip(es,values))
            blocked = [forbidden[v]|{supply[e] for e in incident[v]} for v in (y,w)]
            if len(blocked[0])!=2 or len(blocked[1])!=2:
                continue
            if blocked[0] == (P-blocked[1] if signed else blocked[1]):
                clauses.append([-literal(e,h) for e,h in supply.items()])
    answer = pycosat.solve(clauses)
    assert isinstance(answer,list)
    model = set(answer)
    return {e:next(h for h in allowed if literal(e,h) in model) for e,allowed in domain.items()}


def forest(roots,options,donors):
    def choose(left,used,steps):
        if not left:
            return steps
        for v in sorted(left):
            for hue,b in options[v]:
                if b in used or donors.get(b) in left:
                    continue
                solution=choose(left-{v},used|{b},steps+[(v,hue,b)])
                if solution is not None:
                    return solution
        return None
    result=choose(roots,set(),[])
    assert result is not None, "this set of test maps is specified with neutral-seeded forests"
    return result


def line_colouring(order,cycle,allowed):
    edges=[edge(u,v) for u,v in zip(order,order[1:])]
    if cycle:
        edges.append(edge(order[-1],order[0]))
    for first in sorted(allowed[edges[0]]):
        states={first:[first]}
        for e in edges[1:]:
            states={h:witness+[h] for old,witness in states.items()
                    for h in allowed[e] if h!=old}
        for last,witness in states.items():
            if not cycle or last!=first:
                return dict(zip(edges,witness))
    raise AssertionError(("old incidence component",order,cycle))


def reconstruct(data):
    stars, actual_edges, cycle = graph(data)
    n = len(stars)
    cycle = cycle[data["offset"]:] + cycle[:data["offset"]]
    w = len(cycle)
    roots = set(cycle[::2]) if w%2==0 else {cycle[0],*cycle[1::2]}
    kept = {e:int(h) for e,h in zip(actual_edges,data["kept"]) if h!="-"}
    assert len(data["kept"]) == len(actual_edges)
    marks = {int(v):h for v,h in data["marks"].items()}
    off = {v:int(h) for v,h in enumerate(data["points"]) if h!="-"}
    assert set(off)==set(range(n))-roots and len({off[v] for v in set(cycle)-roots})==1
    assert all(off[u]!=off[v] for u,v in actual_edges if u in off and v in off)
    old = set(actual_edges)-kept.keys()
    for v in range(n):
        retained = [kept[e] for b in stars[v] if (e:=edge(v,b)) in kept]
        assert len(retained)==len(set(retained)) and set(retained)<=P
        d=len(stars[v])-len(retained)
        assert d<=3 and (v in marks)==(d==3)
        if v in marks:
            assert marks[v] not in retained and all(marks.get(y)!=marks[v] for y in stars[v])
    assert roots.isdisjoint(marks)
    assert all(len(set(nb)&roots)<=2 for nb in stars)
    adj={v:set(nb)&roots for v,nb in enumerate(stars)}
    assert all(len(set().union(*(adj[y] for y in stars[v]-roots))-{v})<=2 for v in roots)
    forbidden={v:({off[v]} if v in off and v not in marks else set()) for v in range(n)}
    old_stars={v:{y for y in ns if edge(v,y) in old} for v,ns in enumerate(stars)}
    def private(v):
        y=len(old_stars)
        old_stars[y]={v}
        old_stars[v].add(y)
        forbidden[y]=set()
        old.add(edge(v,y))
        return y
    for v in sorted(roots):
        while len(old_stars[v]) < 2:
            private(private(v))
    for y,ns in list(old_stars.items()):
        if y not in roots and len(ns&roots)==1:
            while len(ns)+len(forbidden[y])<3:
                private(y)
    touched={v:(ns if v in roots else ns&roots) for v,ns in old_stars.items()}
    blocks=list(components(touched))
    paired = {}
    paths = []
    for order,closed in blocks:
        if closed:
            continue
        y,z=order[0],order[-1]
        signed=any(u in roots and v in roots for u,v in zip(order,order[1:]))
        paths.append((y,z,signed))
        paired[y]=(z,signed)
        paired[z]=(y,signed)
    whites={e for e in old if roots.isdisjoint(e)}
    white_at={v:{edge(v,y) for y in old_stars[v] if edge(v,y) in whites} for v in old_stars}
    white=white_colouring(whites,white_at,forbidden,paths)
    free={v:P-forbidden[v]-{white[e] for e in es} for v,es in white_at.items()}
    for y,w0,signed in paths:
        assert len(free[y])==len(free[w0])==2
        assert free[y]!=(P-free[w0] if signed else free[w0])
    options={}
    for x in roots:
        blocked={marks[y] for y in stars[x] if y in marks}
        ops=[]
        for hue in sorted(P-blocked):
            b=next((y for y in stars[x] if kept.get(edge(x,y))==hue),None)
            if b is None:
                b=-1-4*x-hue
            if b not in roots:
                ops.append((hue,b))
        options[x]=ops
    if data["mode"] in ("old-gap","retained-gap"):
        r,s=cycle[:2]
        assert (edge(r,s) in old)==(data["mode"]=="old-gap")
        assert len(options[s])>=3 and len(options[r])>=2
        options[r]=options[r][:1]
        options[s]=[(h,b) for h,b in options[s] if h!=options[r][0][0]]
    if data["mode"]=="both-flanks":
        r,s=cycle[:2]
        for x,b in [(r,cycle[-1]),(s,cycle[2])]:
            options[x]=[(h,v) for h,v in options[x] if v==b]
            assert len(options[x])==1 and not (roots & old_stars[b])
        assert options[r][0][0]!=options[s][0][0]
    donors={}
    for ops in options.values():
        for h,b in ops:
            previous=old_stars[b]&roots if b>=0 else set()
            assert len(previous)<=1
            if previous:
                donors[b],=previous
    steps=forest(roots,options,donors)
    inputs, fixed, releases, actual_points = {}, {}, {}, dict(off)
    actual_points.update({v:4+h for v,h in marks.items()})
    recorded={}
    stats=Counter()
    for x,h,b in steps:
        actual_points[x]=4+h
        if b in donors:
            assert donors[b] in inputs
            input_hue,=free[b]-{fixed[edge(donors[b],b)]}
            stats["dependent inputs"]+=1
        else:
            input_hue=min(free[b] if b>=0 else P)
        inputs[x]=input_hue
        if b>=0:
            releases[edge(x,b)]=input_hue
        terminal=sorted(old_stars[x]&paired.keys())
        if len(terminal)==2:
            y,z=terminal
            assert paired[y]==(z,False)
            a,d=next((a,d) for a in free[y]-{input_hue} for d in free[z]-{input_hue} if a!=d)
            fixed[edge(x,y)],fixed[edge(x,z)]=a,d
        elif terminal:
            y,=terminal
            z,signed=paired[y]
            other=recorded.get(z,free[z])
            compare=P-other if signed else other
            a=next(c for c in free[y]-{input_hue} if {c,input_hue}!=compare)
            fixed[edge(x,y)]=a
            recorded[y]={a,input_hue}
    incidence={}
    for order,closed in blocks:
        root_edges=[edge(u,v) for u,v in zip(order,order[1:])]
        if closed:
            root_edges.append(edge(order[-1],order[0]))
        domains={}
        for e in root_edges:
            allowed=P
            for v in e:
                if v in inputs:
                    allowed=allowed-{inputs[v]}
                else:
                    allowed=allowed&set(sorted(free[v])[:3])
            domains[e]={fixed[e]} & allowed if e in fixed else allowed
        incidence.update(line_colouring(order,closed,domains))
        signed=any(set(e)<=roots for e in root_edges)
        if signed:
            stats["signed cycles" if closed else "signed paths"]+=1
        if any(v in marks for v in order):
            stats["incidence components meeting cubic marks"]+=1
    final={e:4+h for e,h in kept.items()}|white|incidence|releases
    check_total(n,actual_edges,[actual_points[v] for v in range(n)]+[final[e] for e in actual_edges])
    stats["graphs"]+=1
    stats["roots"]+=len(roots)
    stats["cubic marks"]+=len(marks)
    return stats


if __name__=="__main__":
    data=Path(__file__).with_name("marked-cut-inputs.jsonl")
    counts=Counter()
    for line in data.read_text().splitlines():
        counts.update(reconstruct(json.loads(line)))
    print(dict(counts))
