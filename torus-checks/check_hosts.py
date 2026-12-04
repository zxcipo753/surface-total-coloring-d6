"""Generate nonregular degree-six subgraphs and verify explicit colorings."""

import argparse
from collections import Counter
from itertools import combinations
import json
from pathlib import Path
from random import Random

from pysat.solvers import Solver
from check_five_clique import faces


def graph_from_map(line):
    order, code = line.split()
    stars = tuple(tuple(ord(c) - 97 for c in word) for word in code.split(","))
    assert len(stars) == int(order)
    for u, row in enumerate(stars):
        assert u not in row and len(set(row)) == len(row)
        assert all(u in stars[v] for v in row)
    edges = {(u, v) for u, row in enumerate(stars) for v in row if u < v}
    fs = faces(stars)
    assert all(len(f) == 3 for f in fs) and int(order) - len(edges) + len(fs) == 0
    reached = {0}
    for _ in stars:
        reached |= {v for u in reached for v in stars[u]}
    assert len(reached) == len(stars)
    return stars, edges


def shave(edges, n, rng):
    edges = set(edges)
    deg = [sum(v in e for e in edges) for v in range(n)]
    while max(deg) > 6:
        pool = [e for e in sorted(edges) if max(deg[v] for v in e) > 6]
        u, v = rng.choice(pool)
        edges.remove((u, v))
        deg[u] -= 1
        deg[v] -= 1
    if min(deg) == 6:
        edges.remove(rng.choice(sorted(edges)))
    return tuple(sorted(edges))


def neighbors(n, edges):
    out = [set() for _ in range(n)]
    for a, b in edges:
        out[a].add(b)
        out[b].add(a)
    return out


def color(n, edges, k, limited=False):
    def var(v, hue):
        return v*k + hue + 1

    clauses = []
    for v in range(n):
        clauses.append([var(v, h) for h in range(k)])
        for a, b in combinations(range(k), 2):
            clauses.append([-var(v, a), -var(v, b)])
    for u, v in edges:
        for h in range(k):
            clauses.append([-var(u, h), -var(v, h)])
    if limited:
        assert k == 5
        for row in neighbors(n, edges):
            for triple in combinations(sorted(row), 3):
                clauses.append([-var(u, 4) for u in triple])
    with Solver(name="cadical195", bootstrap_with=clauses) as sat:
        if not sat.solve():
            return None
        model = set(sat.get_model())
    result = [next(h for h in range(k) if var(v, h) in model) for v in range(n)]
    assert all(result[u] != result[v] for u, v in edges)
    if limited:
        assert all(sum(result[v] == 4 for v in row) <= 2 for row in neighbors(n, edges))
    return result


def total(n, edges):
    conflicts = set(edges)
    for v, row in enumerate(neighbors(n, edges)):
        star = [n + i for i, edge in enumerate(edges) if v in edge]
        conflicts.update((v, i) for i in star)
        conflicts.update(combinations(star, 2))
    return color(n + len(edges), conflicts, 8)


def validate(record):
    stars, surface_edges = graph_from_map(record["map"])
    n = len(stars)
    edges = tuple(map(tuple, record["edges"]))
    assert len(set(edges)) == len(edges) and set(edges) <= surface_edges
    adj = neighbors(n, edges)
    degrees = list(map(len, adj))
    assert min(degrees) < max(degrees) == 6
    # This second, direct search for a four-coloring only branches on actual
    # colors of points. It does not use the CNF or any total-graph indexing.
    pt = [-1]*n

    def four(used):
        remaining = [v for v in range(n) if pt[v] < 0]
        if not remaining:
            return True
        v = max(remaining, key=lambda u: (len({pt[w] for w in adj[u] if pt[w] >= 0}), degrees[u]))
        taken = {pt[w] for w in adj[v]}
        for h in range(min(4, used+1)):
            if h not in taken:
                pt[v] = h
                if four(max(used, h+1)):
                    return True
                pt[v] = -1
        return False

    assert not four(0)
    pc = record["point"]
    assert len(pc) == n and set(pc) == set(range(5))
    assert all(pc[u] != pc[v] for u, v in edges)
    assert all(sum(pc[v] == 4 for v in row) <= 2 for row in adj)
    tc = record["total"]
    assert len(tc) == n+len(edges) and all(0 <= h < 8 for h in tc)
    for u, v in edges:
        assert tc[u] != tc[v]
    for u in range(n):
        local = [tc[u]] + [tc[n+i] for i, e in enumerate(edges) if u in e]
        assert len(local) == len(set(local))
    return any(all(v in adj[u] for u, v in combinations(group, 2))
               for group in combinations(range(n), 5))


def generate(path):
    rng = Random(234917)
    records = []
    counts = Counter()
    seen = set()
    path = Path(path)
    maps = path.read_text().splitlines()
    for line in maps:
        stars, original = graph_from_map(line)
        n = len(stars)
        for _ in range(55):
            edges = shave(original, n, rng)
            if (n, edges) in seen:
                continue
            seen.add((n, edges))
            if color(n, edges, 4) is not None:
                counts["four-colorable"] += 1
                continue
            pc = color(n, edges, 5, limited=True)
            if pc is None:
                counts["five-colorable without witness" if color(n, edges, 5) is not None
                       else "above five"] += 1
                continue
            counts["five-colorable with limited fifth class"] += 1
            # Record witnesses for both clique profiles at each size.
            adj = neighbors(n, edges)
            k5 = any(all(v in adj[u] for u, v in combinations(group, 2))
                     for group in combinations(range(n), 5))
            subtype = (n, k5)
            if sum(tuple(x["type"]) == subtype for x in records) < 4:
                tc = total(n, edges)
                assert tc is not None
                record = {"type": subtype, "map": line, "edges": edges,
                          "point": pc, "total": tc}
                assert validate(record) == k5
                records.append(record)
    output = {"map_count": len(maps), "distinct_labeled_hosts": len(seen),
              "counts": dict(counts), "examples": records}
    Path(__file__).with_name("host-witnesses.json").write_text(
        json.dumps(output, separators=(",", ":")) + "\n")
    print(len(maps), len(seen), dict(counts), len(records))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--generate", type=Path)
    args = parser.parse_args()
    if args.generate:
        generate(args.generate)
    else:
        data = json.loads(Path(__file__).with_name("host-witnesses.json").read_text())
        profiles = Counter((len(graph_from_map(x["map"])[0]), validate(x)) for x in data["examples"])
        print("Verified stored nonregular five-chromatic toroidal hosts (order, contains K5):",
              dict(sorted(profiles.items())))
