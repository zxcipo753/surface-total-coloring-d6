"""Check all signed local cycle, loop, and old-pair offer rules on four hues."""
from itertools import combinations, product
from collections import Counter

P = frozenset(range(4))
pairs = tuple(map(frozenset, combinations(P, 2)))
triples = tuple(map(frozenset, combinations(P, 3)))


def check_cycles():
    counts = Counter()
    for negative, flip in product((False, True), repeat=2):
        for a, b, h, k in product(triples, triples, P, P):
            if not negative and h != k:
                continue
            def ok(x, y):
                local = len({x, h, y, k}) < 4 if negative else x != y
                right = b - {y}
                return local and a - {x} != (P - right if flip else right)
            assert any(ok(x, y) for x in a - {h} for y in b - {k})
            counts[negative, flip] += 1
    for avail, h, k in product((*triples, P), P, P):
        for pin in ([frozenset()] if avail != P else (frozenset(), *pairs)):
            assert any(x != y and len({h, x, k, y}) < 4 and
                       (not pin or x in pin or y in pin)
                       for x in avail - {h} for y in avail - {k})
    return dict(counts)


def transfer(d, a, b, g, cross):
    src = sorted(d)
    dst = sorted(b if cross else a)
    mask = 0
    for i, h in enumerate(src):
        for old_a, old_b in product(a - {h}, b - {g}):
            if len({h, old_a, g, old_b}) == 4:
                continue
            value, = (b - {old_b}) if cross else (a - {old_a})
            mask |= 1 << (2 * i + dst.index(value))
    return mask


def check_transfers():
    counts = Counter()
    for d, a, b, g, cross in product(pairs, pairs, pairs, P, (False, True)):
        if a == P - b:
            continue
        mask = transfer(d, a, b, g, cross)
        assert mask & 3 and mask & 12
        if cross or d.isdisjoint(a):
            assert mask not in (6, 9)
        if not cross:
            for h in d & a:
                assert mask & (1 << (2 * sorted(d).index(h) + sorted(a).index(h)))
        counts[cross, mask] += 1
    return sum(counts.values())


def cycle_outputs(rows):
    states = set()
    for h0 in rows[-1][0]:
        reachable = {h0}
        for a, b, g in rows:
            reachable = {next(iter(set(a) - {x}))
                         for h in reachable for x in set(a) - {h}
                         for y in set(b) - {g} if len({h, x, g, y}) < 4}
        states.update((h0, last) for last in reachable)
    return states


def fixed_flips():
    three = [((0, 2), (0, 3), 0), ((1, 2), (2, 3), 2),
             ((0, 1), (1, 3), 1)]
    four = [((0, 1), (1, 3), 1), ((0, 2), (0, 3), 0),
            ((0, 2), (0, 2), 0), ((1, 2), (2, 3), 2)]
    site_labels = (2, 1, 3, 0)
    for i, (a, b, _) in enumerate(four):
        label = site_labels[i]
        assert label not in a and label not in b
        assert label // 2 != site_labels[i-1] // 2
    assert cycle_outputs(three) == {(0, 1), (1, 0)}
    assert cycle_outputs(four) == {(1, 2), (2, 1)}
    return [sorted(cycle_outputs(rows)) for rows in (three, four)]


if __name__ == "__main__":
    print("Unicyclic boundary classes:", check_cycles())
    print("Old-pair offer tables:", check_transfers())
    print("Three fixed offers and four alternating-label offers:", fixed_flips())
