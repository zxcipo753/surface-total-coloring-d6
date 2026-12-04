"""Verify the missing-hue relations and reconstruct actual cycle colorings."""
from collections import Counter
from itertools import combinations, product
from random import Random

P = tuple(range(4))
PAIRS = tuple(combinations(P, 2))
TYPES = tuple((a, b) for a, b in product(PAIRS, repeat=2) if a != b)


def choices(hue, pair_a, pair_b, missing):
    for a, b in product(pair_a, pair_b):
        if len({hue, a, b}) != 3:
            continue
        if missing:
            output, = set(P) - {hue, a, b}
        else:
            output, = set(pair_a) - {a}
        yield output, a, b


def check_local():
    masks = Counter()
    for a, b in TYPES:
        side = set(a) if set(a).isdisjoint(b) else set(a + b)
        for hue in P:
            offered = {z for z, _, _ in choices(hue, a, b, True)}
            assert offered == {k for k in P if (k in side) != (hue in side)}
        for incoming, (c, spare) in product(PAIRS, TYPES):
            mask = 0
            for row, hue in enumerate(incoming):
                for k, _, _ in choices(hue, a, b, True):
                    for out, _, _ in choices(k, c, spare, False):
                        mask |= 1 << (2 * row + c.index(out))
            assert mask & 3 and mask & 12 and mask not in (6, 9)
            masks[mask] += 1
    return dict(sorted(masks.items()))


def check_cycle(stages):
    # Try actual edges and recover all witnesses by dynamic programming.
    n = len(stages)
    for start in stages[-1][1]:
        reachable = {start}
        parents = []
        for missing, a, b in stages:
            layer = {}
            for h in reachable:
                for out, first, second in choices(h, a, b, missing):
                    layer[out] = h, first, second
            parents.append(layer)
            reachable = layer.keys()
        if start not in reachable:
            continue
        out = start
        for i in reversed(range(n)):
            missing, a, b = stages[i]
            h, first, second = parents[i][out]
            assert first in a and second in b and len({h, first, second}) == 3
            if missing:
                assert {h, first, second, out} == set(P)
            else:
                assert {out, first} == set(a)
            out = h
        assert out == start
        return True
    return False


def check_actual_cycles():
    rng = Random(905341)
    counts = Counter()
    for length in range(1, 26):
        for trial in range(100):
            stages = []
            doubled = 0
            for i in range(length):
                if i == 0 or rng.randrange(3) == 0:
                    stages.append((True, *rng.choice(TYPES)))
                    doubled += 1
                stages.append((False, *rng.choice(TYPES)))
            assert check_cycle(stages)
            counts["multiple double releases" if doubled > 1 else "one double release"] += 1
    # A cycle of ordinary offers alone can interchange its two states.
    assert not check_cycle([(False, (0, 2), (1, 2)),
                            (False, (1, 2), (0, 1)),
                            (False, (0, 1), (0, 2))])
    return dict(counts)


if __name__ == "__main__":
    hist = check_local()
    print("Compressed two-edge relations:", sum(hist.values()), hist)
    print("Cycles with verified edge witnesses:", check_actual_cycles())
