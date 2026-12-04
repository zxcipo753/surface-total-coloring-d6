"""Check the five-clique rotation systems, the list lemma, and the cap example."""

from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product


def faces(rotation):
    seen = set()
    face_lengths = []
    for u in range(len(rotation)):
        for v in rotation[u]:
            if (u, v) in seen:
                continue
            start = u, v
            a, b = start
            boundary = []
            while (a, b) not in seen:
                seen.add((a, b))
                boundary.append(a)
                star = rotation[b]
                a, b = b, star[(star.index(a) + 1) % len(star)]
            assert (a, b) == start
            face_lengths.append(tuple(boundary))
    assert len(seen) == sum(map(len, rotation))
    return face_lengths


def check_embeddings():
    vertices = range(5)
    cyclic = []
    for u in vertices:
        a, *others = [v for v in vertices if u != v]
        cyclic.append([(a,) + rest for rest in permutations(others)])
    profiles = Counter()
    repeated = 0
    total = 0
    for rotations in product(*cyclic):
        fs = faces(rotations)
        total += 1
        euler = 5 - 10 + len(fs)
        if euler == 0:
            profiles[tuple(sorted(map(len, fs)))] += 1
            repeated += any(len(f) != len(set(f)) for f in fs)
        assert euler != 2
    assert total == 7776 and sum(profiles.values()) == 462 and repeated > 0
    return total, dict(sorted(profiles.items())), repeated


def check_lists():
    lists = [mask for mask in range(16) if bin(mask).count("1") >= 2]

    @lru_cache(None)
    def representatives(a, b, c):
        return any(a & (1 << x) and b & (1 << y) and c & (1 << z)
                   for x, y, z in permutations(range(4), 3))

    passed = failed = 0
    for sets in product(lists, repeat=5):
        possible = any(representatives(*triple) for triple in combinations(sets, 3))
        expected_failure = len(set(sets)) == 1 and bin(sets[0]).count("1") == 2
        assert possible != expected_failure
        if possible:
            passed += 1
        else:
            failed += 1
    return passed, failed


def check_caps():
    # P_n cubed is a stacked planar triangulation: the next vertex is
    # inserted in the exposed triangle on the last three vertices.
    counts = Counter()
    for n in range(8, 132):
        for coloring in permutations(range(4)):
            seq = list(coloring)
            while len(seq) < n:
                options = set(range(4)) - set(seq[-3:])
                assert len(options) == 1
                seq.append(options.pop())
            equal = seq[0] == seq[-1]
            assert equal == ((n - 1) % 4 == 0)
            counts["equal" if equal else "different"] += 1
    return dict(counts)


if __name__ == "__main__":
    print("Labeled rotations, toroidal face-length profiles, repeated-boundary rotations:",
          check_embeddings())
    print("Five-tuples of lists with / without three representatives:", check_lists())
    print("Stacked annulus cap colorings:", check_caps())
