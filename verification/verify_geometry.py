"""Check the embedded obstruction witnesses and interacting rotation choices."""
from itertools import permutations


def edge(a, b):
    return (min(a, b), max(a, b))


def cycle_edges(order, step=1):
    n = len(order)
    return {edge(x, order[(i + step) % n]) for i, x in enumerate(order)}


def subdivision(graph, left, right, paths):
    branches = set(left) | set(right)
    pairs = {edge(u, v) for u in left for v in right}
    if len(branches) != 6 or len(pairs) != 9 or len(paths) != 9:
        raise ValueError("Incorrect branch pattern")
    interior = set()
    for path in paths:
        ends = edge(path[0], path[-1])
        if ends not in pairs or len(set(path)) != len(path):
            raise ValueError("Repeated pair or nonsimple path")
        pairs.remove(ends)
        middle = set(path[1:-1])
        if middle & (branches | interior):
            raise ValueError("Overlapping subdivision paths")
        interior.update(middle)
        if any(edge(a, b) not in graph for a, b in zip(path, path[1:])):
            raise ValueError("Missing edge in a path")


def pentagons():
    outer = range(5)
    inner = range(5, 10)
    accepted = 0
    for image in permutations(inner):
        if any(edge(image[i], image[(i + 1) % 5]) in cycle_edges(inner)
               for i in outer):
            continue
        graph = cycle_edges(outer) | cycle_edges(inner) | set(zip(outer, image))
        # Index the inner vertices by their spokes. They now form a pentagram.
        if cycle_edges(image, 2) != cycle_edges(inner):
            raise ValueError("Unexpected inner order")
        b0, b1, b2, b3, b4 = image
        subdivision(graph, (2, b3, b4), (3, b1, b2),
                    [(2, 3), (2, 1, b1), (2, b2),
                     (b3, 3), (b3, b1), (b3, b0, b2),
                     (b4, 4, 3), (b4, b1), (b4, b2)])
        accepted += 1
    if accepted != 10:
        raise ValueError("Unexpected number of spoke bijections")
    print("All 120 spoke bijections checked. The 10 without aligned spokes contain the witness.")


def odd_squares():
    for n in range(7, 202, 2):
        k = n // 2
        order = tuple((2*i) % n for i in range(n))
        indices = (0, 1, 2, k, k + 1, k + 2)
        branch = tuple(order[i] for i in indices)
        arcs = []
        for a, b in zip(indices, indices[1:] + (n,)):
            arcs.append(tuple(order[i % n] for i in range(a, b + 1)))
        chords = [(branch[i], branch[i + 3]) for i in range(3)]
        subdivision(cycle_edges(range(n)) | cycle_edges(range(n), 2),
                    branch[::2], branch[1::2], arcs + chords)
    print("Explicit square-of-an-odd-cycle path formula replayed at odd orders 7 through 201.")


def exposed(order, i):
    n = len(order)
    return {edge(order[(i+j) % n], order[(i+j+1) % n])
            for j in range(1, n, 2)}


def preparations(order):
    n = len(order)
    return [(edge(order[i-1], order[(i+1) % n]), exposed(order, i))
            for i in range(n)]


def overlapping_cycles(n):
    # Both rims span the same sites, making their choices interact. Fix the
    # first rim and enumerate the second up to cyclic shift and reversal.
    first = tuple(range(n))
    edges = cycle_edges(first)
    first_choices = preparations(first)
    instances = 0
    smallest = n*n
    for tail in permutations(range(1, n)):
        if tail[0] > tail[-1]:
            continue
        other = (0,) + tail
        if edges & cycle_edges(other):
            continue
        second_choices = preparations(other)
        good = sum(c1 not in m2 and c2 not in m1
                   for c1, m1 in first_choices for c2, m2 in second_choices)
        # Each of the two sets of failures has at most n * floor(n/2) cells.
        if good < n:
            raise ValueError("No simultaneous clean placement")
        smallest = min(smallest, good)
        instances += 1
    if not instances:
        raise ValueError("Empty test family")
    print(f"Order {n}: {instances} edge-disjoint rim pairs, at least {smallest} clean choices observed.")


if __name__ == "__main__":
    pentagons()
    odd_squares()
    for order in (7, 9):
        overlapping_cycles(order)
