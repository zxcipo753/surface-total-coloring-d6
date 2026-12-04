"""Check the four-hue path transitions, using sets of actual edge colours."""
from collections import Counter
from itertools import combinations, product


P = frozenset(range(4))
PAIRS = [frozenset(q) for q in combinations(P, 2)]
TRIPLES = [P - {h} for h in P]


def next_edge(incoming, allowed):
    return frozenset(b for b in allowed if any(a != b for a in incoming))


def across_external(incoming, choices):
    return next_edge(incoming & choices, choices)


def across_root(incoming, hue):
    return next_edge(incoming - {hue}, P - {hue})


def check():
    counts = Counter()
    for left in PAIRS:
        # U is the domain on leaving the last root, before an external point.
        # A direct edge to the next root has no exterior point on it.
        seen = set()
        todo = [(P - left, False)]
        while todo:
            outgoing, crossed = todo.pop()
            if (outgoing, crossed) in seen:
                continue
            seen.add((outgoing, crossed))
            forbidden = (P - left) if crossed else left
            assert len(outgoing) >= 3 or outgoing == P - forbidden
            if not crossed:
                for right in PAIRS:
                    if right != P-left:
                        assert outgoing - right
                        counts["direct final edge"] += 1
                for hue in P:
                    todo.append((across_root(outgoing, hue), True))
                    counts["direct transitions"] += 1
            for choices in TRIPLES:
                incoming = across_external(outgoing, choices)
                for right in PAIRS:
                    if forbidden != right:
                        assert incoming - right
                        counts["ordinary final edge"] += 1
                for hue in P:
                    todo.append((across_root(incoming, hue), crossed))
                    counts["ordinary transitions"] += 1

    for sign, a, d in product((False, True), PAIRS, PAIRS):
        forbidden_d = P - d if sign else d
        if a == forbidden_d:
            continue
        for h, k in product(P, repeat=2):
            first = [x for x in a-{h} if {x,h} != forbidden_d]
            assert first
            for x in first:
                forbidden = P-{x,h} if sign else {x,h}
                assert any({y,k} != forbidden for y in d-{k})
                counts["asynchronous endpoint choices"] += 1
        if not sign:
            for h in P:
                assert any(x != y for x in a-{h} for y in d-{h})
                counts["single roots"] += 1
    # For an uncolourable odd incidence cycle every restricted list would
    # have the same two elements. Compute the transitive closure of the
    # possible neighbouring input hues under this necessary condition.
    for pair in PAIRS:
        reach = {(h,k) for h,k in product(P, repeat=2)
                 if any(l-{h} == pair == l-{k} for l in TRIPLES)}
        while True:
            longer = reach | {(h,k) for h,j in reach for m,k in reach if j == m}
            if longer == reach:
                break
            reach = longer
        assert all(P-{h,k} != pair for h,k in reach)
        counts["constant-list cycle checks"] += len(reach)
    print(dict(counts))


if __name__ == "__main__":
    check()
