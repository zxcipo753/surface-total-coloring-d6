"""Look directly for an exchanged pair of color traces on a putative leaf."""

from itertools import combinations, permutations, product


def witness(hues, input_hue, mate_input, active, passive, offer):
    old = next(h for h in active if h != offer)
    if old == input_hue:
        return False
    return any(h != mate_input and hues - {input_hue, old, h, mate_input}
               for h in passive)


def audit():
    hues = frozenset(range(4))
    pairs = tuple(frozenset(c) for c in combinations(hues, 2))
    states = tuple(permutations(hues, 2))
    checked = searches = 0
    for labels in pairs:
        normal = {s: set() for s in states}
        join = {s: set() for s in states}
        for before, after in product(states, repeat=2):
            incoming, active = frozenset(before), frozenset(after)
            if incoming == labels or active == labels:
                continue
            for passive, mate_input in product(pairs, hues):
                if passive == hues-active:
                    continue
                checked += 1
                opts = [{a for a in active if witness(hues, h, mate_input, active, passive, a)}
                        for h in before]
                assert all(opts)
                # An obstruction needs a deterministic permutation at every step.
                if opts != [{after[0]}, {after[1]}]:
                    continue
                join[before].add(after)
                if labels - (active | passive):
                    normal[before].add(after)
        for start in states:
            if frozenset(start) == labels:
                continue
            reached = {start}
            todo = [start]
            while todo:
                old = todo.pop()
                for new in normal[old] - reached:
                    reached.add(new)
                    todo.append(new)
            # Cut the walk immediately after its one exceptional group.
            assert all(start[::-1] not in join[last] for last in reached)
            searches += 1
    return checked, searches


if __name__ == "__main__":
    print("Local ordered-trace tables and unbounded reachability tests:", audit())
