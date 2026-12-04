"""Replay local certificates with the Python standard library."""
from itertools import combinations
import json
from pathlib import Path


def edge(u, v):
    assert u != v
    return (u, v) if u < v else (v, u)


def circulant(n, steps):
    return sorted({edge(u, (u + d) % n) for u in range(n) for d in steps})


def check_total(n, edges, colours, k=8):
    assert len(edges) == len(set(edges))
    assert len(colours) == n + len(edges)
    assert all(type(c) is int and 0 <= c < k for c in colours)
    stars = [{c} for c in colours[:n]]
    for (u, v), c in zip(edges, colours[n:]):
        assert 0 <= u < v < n and colours[u] != colours[v]
        assert c not in stars[u] and c not in stars[v]
        stars[u].add(c)
        stars[v].add(c)


EXCEPTIONS = ((3, 13), (3, 17), (3, 18), (3, 25), (4, 17), (6, 17),
              (6, 25), (6, 33), (7, 19), (7, 25), (7, 26), (9, 25),
              (10, 25), (10, 26), (10, 37), (14, 33))


def named_graphs():
    yield "T11", 11, circulant(11, [1, 2, 3])
    for t, n in EXCEPTIONS:
        yield f"T(1,{n},{t})", n, circulant(n, [1, t, t + 1])
    spokes = {(i, j) for i in range(5) for j in (5, 6)}
    yield "K2 join C5", 7, sorted(set(circulant(5, [1])) | spokes | {(5, 6)})


if __name__ == "__main__":
    data = json.loads(Path(__file__).with_name("named-witnesses.json").read_text())
    assert set(data) == {name for name, _, _ in named_graphs()}
    for name, n, edges in named_graphs():
        check_total(n, edges, data[name])
    edges = circulant(11, [1, 2, 3])
    assert all(any(edge(u, v) in edges for u, v in combinations(triple, 2))
               for triple in combinations(range(11), 3))
    print(f"Replayed all {len(data)} named total colourings. Independence number of T11 is at most two.")
