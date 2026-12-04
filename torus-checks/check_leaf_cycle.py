"""Exhaust the leaf-cycle transfer for every length by closure of finite relations."""
from collections import defaultdict, deque
from itertools import combinations, product

HUES = frozenset(range(4))
PAIRS = tuple(map(frozenset, combinations(sorted(HUES), 2)))
IDENTITY = 9
FLIP = 6


def compose(before, after):
    return sum(1 << (2 * i + k) for i, k in product(range(2), repeat=2)
               if any(before & (1 << (2 * i + j)) and after & (1 << (2 * j + k))
                      for j in range(2)))


def witness_relation(incoming, active, passive, mate_input):
    """Choose colors on the two old ends and their shared original edge."""
    mask = 0
    for i, hue in enumerate(sorted(incoming)):
        for j, offer in enumerate(sorted(active)):
            old, = active - {offer}
            if old == hue:
                continue
            for other in passive - {mate_input}:
                if HUES - {hue, old, mate_input, other}:
                    mask |= 1 << (2 * i + j)
    return mask


def tables(labels):
    ordinary = defaultdict(set)
    connector = defaultdict(set)
    checks = 0
    for incoming, active, passive, mate_input in product(PAIRS, PAIRS, PAIRS, HUES):
        if active == HUES - passive:
            continue
        mask = witness_relation(incoming, active, passive, mate_input)
        assert mask & 3 and mask & 12
        if labels <= incoming or labels <= active:
            continue
        connector[incoming].add((active, mask))
        for label in labels - (active | passive):
            ordinary[incoming].add((active, mask))
            if mask in (FLIP, IDENTITY):
                assert incoming & active
                assert incoming - active <= {label}
        checks += 1
    return ordinary, connector, checks


def all_lengths():
    reached, closed, cases = 0, 0, 0
    for labels in PAIRS:
        ordinary, connector, n = tables(labels)
        cases += n
        for start in PAIRS:
            if labels <= start:
                continue
            seen = {(start, IDENTITY)}
            queue = deque(seen)
            while queue:
                incoming, before = queue.popleft()
                for active, mask in connector[incoming]:
                    if active == start:
                        assert compose(before, mask) & IDENTITY
                        closed += 1
                for active, mask in ordinary[incoming]:
                    state = (active, compose(before, mask))
                    if state not in seen:
                        seen.add(state)
                        queue.append(state)
            reached += len(seen)
    return cases, reached, closed


if __name__ == "__main__":
    print("Admissible local tables, reachable states, closed products:", all_lengths())
