"""Enumerate local request choices for common exterior labels and four old pairs."""
from collections import Counter
from itertools import combinations, product


# The common old exterior label is encoded by 3. A missing retained hue is 4.
OTHER = {0, 1, 2}
ROWS = [row for row in product(range(5), repeat=4) if OTHER <= set(row)]


def possible_predecessors(active, inactive, j):
    possible = set()
    for p in range(4):
        if inactive[p] != j:
            continue
        k = active[p]
        if k in OTHER and k != j:
            possible.update(OTHER - {j, k})
    return frozenset(possible)


def local():
    counts = Counter()
    for x, y in product(ROWS, repeat=2):
        families = [possible_predecessors(a, b, j)
                    for a, b in ((x, y), (y, x)) for j in OTHER]
        if not all(families):
            counts['safe'] += 1
        else:
            forceable = {next(iter(f)) for f in families if len(f) == 1}
            assert len(forceable) >= 2
            counts[len(forceable)] += 1
    return len(ROWS), dict(counts)


def unique_triggers():
    counts = Counter()
    for x, y in product(ROWS, repeat=2):
        choices = [(a, possible_predecessors(a, b, j))
                   for a, b in ((x, y), (y, x)) for j in OTHER]
        if any(not targets for _, targets in choices):
            counts["safe"] += 1
            continue
        if any(3 not in a and all(a.count(h) == 1 for h in targets)
               for a, targets in choices):
            counts["both sites unique"] += 1
            continue
        single = {next(iter(targets)) for a, targets in choices
                  if 3 in a and len(targets) == 1 and
                  all(a.count(h) == 1 for h in targets)}
        assert single == OTHER
        counts["all three predecessors forceable"] += 1
    return dict(counts)


def choices():
    labels = set(range(4))
    systems = 0
    for rows in product(*(list(combinations(labels - {i}, 2)) for i in range(4))):
        reciprocal = next((i, j) for i in labels for j in rows[i] if i in rows[j])
        i, j = reciprocal
        choose = {i:j, j:i}
        for k in labels - {i, j}:
            choose[k] = next(h for h in rows[k] if h in reciprocal)
        assert all(choose[choose[choose[k]]] == choose[k] for k in labels)
        systems += 1
    return systems


if __name__ == '__main__':
    print('Local rows and ordered row-pair outcomes:', local())
    print('Four-label two-choice systems:', choices())
    print('Menu choices preserving unique neighbors:', unique_triggers())
