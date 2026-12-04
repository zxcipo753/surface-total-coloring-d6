"""Close all attainable-color/forbidden-pair states of tight subcubic trees."""
from itertools import combinations, product

P = frozenset(range(4))
pairs = tuple(frozenset(ab) for ab in combinations(P, 2))


def extend(label, children):
    # A color on the edge to the parent must admit pairwise distinct
    # colors on the child edges, all legal at this new root.
    available = frozenset(
        h for h in P-label
        if any(len(set((h,*chosen))) == 1+len(chosen)
               and not label.intersection(chosen)
               for chosen in product(*(state[0] for state in children)))
    )
    possible_sides = frozenset(
        s for s in pairs if label <= s
        and all(P-s in state[1] for state in children)
    )
    assert len(available) >= 2
    return available, possible_sides


def check():
    states = {extend(label, ()) for label in pairs}
    while True:
        before = set(states)
        states.update(extend({h},(s,)) for h in P for s in before)
        states.update(extend(set(),(a,b)) for a,b in product(before,repeat=2))
        if before == states:
            break
    for (a,u),(b,v) in product(states,repeat=2):
        # A common attainable color glues the halves to a coloring.
        # A globally compatible pair partition is precisely its obstruction.
        assert bool(a & b) != any(P-s in v for s in u)
    return len(states), len(states)**2


if __name__=="__main__":
    states,joins=check()
    print(f"Tight-tree recurrence: {states} reachable half-tree states, {joins} ordered joins.")
