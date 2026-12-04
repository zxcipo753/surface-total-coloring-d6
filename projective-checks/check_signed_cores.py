"""Check signed two- and three-edge reductions and tight cycles of actual lists."""
from collections import Counter
from itertools import combinations, permutations, product
from random import Random

import networkx as nx
from check_compressed_cores import bounded


P = frozenset((0, 1, 3, 7))


def local(ports, group=None, signed=False):
    def differences(variables):
        return [{x: 1, y: -1} for x,y in combinations(variables, 2)]
    if group is None:
        return differences(ports)
    other = [e for e in ports if e not in group]
    comparison = {e: (1 if signed or e in group else -1) for e in ports}
    return differences(group) + differences(other) + [comparison]


def core_cases():
    counts = Counter()
    rng = Random(61205)
    for graph in nx.graph_atlas_g():
        if not 3 <= len(graph) <= 6 or not nx.is_connected(graph):
            continue
        if not all(2 <= degree <= 4 for _,degree in graph.degree()):
            continue
        edges = list(graph.edges())
        ports = [[i for i,e in enumerate(edges) if v in e] for v in graph]
        options = []
        for es in ports:
            size = len(es)
            groups = list(combinations(es,1)) if size <= 3 else list(combinations(es,2))
            if size in (2,4):
                groups = [q for q in groups if es[0] in q]
            options.append(([None] if size <= 3 else []) + groups)
        rings = set()
        for order in nx.simple_cycles(nx.DiGraph(graph)):
            if len(order) < 3:
                continue
            pairs = {frozenset((v,order[i-1])) for i,v in enumerate(order)}
            rings.add(tuple(i for i,e in enumerate(edges) if frozenset(e) in pairs))
        candidates = []
        for ring in rings:
            vertices = {v for i in ring for v in edges[i]}
            candidates.append(set(ring))
            candidates.extend(set(ring)|{i} for i,e in enumerate(edges)
                              if len(vertices.intersection(e)) == 1)
        for signed_site in range(len(graph)):
            sides = [o if v!=signed_site else [g for g in o if g is not None]
                     for v,o in enumerate(options)]
            states = product(*sides) if len(graph) <= 4 else (
                tuple(rng.choice(o) for o in sides) for _ in range(6))
            for state in states:
                forms = [f for i,es in enumerate(ports)
                         for f in local(es,state[i],i == signed_site)]
                found = any(bounded(forms,c) for c in candidates)
                pure = len(graph)==len(edges)
                assert found == (not pure or len(edges)%2==1)
                counts["signed bounded cores" if found else "bare cycle parity controls"] += 1
    for left,right in product(("positive","negative","square"),repeat=2):
        if left == right == "negative":
            continue
        forms = []
        for turn in (left,right):
            if turn != "negative":
                forms.append({0:1,1:-1})
            if turn != "positive":
                forms.append({0:1,1:1})
        assert bounded(forms,{0,1}) == ({left,right} != {"positive","negative"})
        counts["digons"] += 1
    return counts


def joins():
    counts = Counter()
    # An oriented tight white edge with endpoint labels a,b carries
    # one of the two remaining hues. At a link with perfect forbidden
    # matching each incoming hue has exactly one allowed successor.
    edges = list(permutations(P,2))
    def allowed(g,h,x,y,signed):
        if signed:
            return g+x+h+y != sum(P)
        return g+x != h+y
    for start in edges:
        h0 = min(P-set(start))
        stack = [(start,h0,False)]
        seen = set()
        while stack:
            e,x,used = stack.pop()
            if (e,x,used) in seen:
                continue
            seen.add((e,x,used))
            for f in edges:
                for signed in ((False,) if used else (False,True)):
                    a,b=P-set(e),P-set(f)
                    rel={(i,j) for i in a for j in b if allowed(e[1],f[0],i,j,signed)}
                    if any(sum(v==t for v,w in rel)!=1 for t in a):
                        continue
                    if any(sum(w==t for v,w in rel)!=1 for t in b):
                        continue
                    y,=(j for i,j in rel if i==x)
                    if f==start:
                        assert y==h0
                        counts["closed perfect-list transitions"]+=1
                    stack.append((f,y,used or signed))
        counts["reachable tight states"] += len(seen)
    # Singleton loops: the white edge itself has both endpoint labels.
    for f,g in permutations(P,2):
        for signed in (True,False):
            assert any(allowed(f,g,x,x,signed) for x in P-{f,g})
            counts["singleton loops"]+=1
    return counts


if __name__=="__main__":
    print(dict(core_cases() + joins()))
