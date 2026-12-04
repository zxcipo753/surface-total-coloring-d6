"""Exact finite portions of the marking proof, using the Python standard library.

The checker constructs witnesses directly. Five-site labels and six-site
occupancies are replayed independently of the witness search.
"""
from collections import Counter, deque
from functools import lru_cache
from itertools import combinations, permutations, product


def require(test, explanation):
    if not test:
        raise ValueError(explanation)


def rim(n):
    return tuple((i, (i + 1) % n) for i in range(n))


def near(sites, n):
    return tuple(sorted({(i + k) % n for i in sites for k in (-1, 0, 1)}))


@lru_cache(None)
def matchings(sites):
    if not sites:
        return ((),)
    out = list(matchings(sites[1:]))
    for j in range(1, len(sites)):
        rest = sites[1:j] + sites[j + 1:]
        out.extend(((sites[0], sites[j]),) + m for m in matchings(rest))
    return tuple(out)


def pentagon_witnesses():
    all_edges = rim(5)
    subsets = [s for k in range(6) for s in combinations(range(5), k)]
    label_mask = (1 << 32) - 1
    differences = {(i, j): sum(1 << b for b in range(32) if ((b >> i) ^ (b >> j)) & 1)
                   for i in range(5) for j in range(5)}

    @lru_cache(None)
    def consistent(matching):
        mask = label_mask
        for a, b in matching:
            mask &= differences[a, b]
        return mask

    @lru_cache(None)
    def fails(occupied):
        mask = label_mask
        for i, j in all_edges:
            if i not in occupied and j not in occupied:
                mask &= ~differences[i, j]
        return mask

    def witness(x, y):
        one = fails(())
        for a in x + y:
            one |= fails((a,))
        pairs = [(a, b, fails(tuple(sorted((a, b))))) for a in x for b in y if a != b]
        best = None
        for left, right in product(matchings(near(x, 5)), matchings(near(y, 5))):
            allowed = consistent(left) & consistent(right)
            if not allowed or allowed & one:
                continue
            excluded = tuple((a, b) for a, b, mask in pairs if allowed & mask)
            if len(excluded) <= 2 and (best is None or len(excluded) < len(best[2])):
                best = left, right, excluded
                if not excluded:
                    return best
        return best

    for x, y in product(subsets, repeat=2):
        if x or y:
            yield x, y, witness(x, y)


def five_sites():
    all_edges = rim(5)
    histogram = Counter()
    for x, y, found in pentagon_witnesses():
        require(found is not None, ("no pentagon witness", x, y))
        left, right, excluded = found
        for m, group in ((left, x), (right, y)):
            ends = [site for edge in m for site in edge]
            require(len(ends) == len(set(ends)) and set(ends) <= set(near(group, 5)), "matching")
        require(len(excluded) <= 2 and all(a in x and b in y and a != b for a, b in excluded),
                "illegal exclusions")
        allowed = 0
        for lab in product(range(2), repeat=5):
            if any(lab[a] == lab[b] for a, b in left + right):
                continue
            allowed += 1
            for a, b in product((-1,) + x, (-1,) + y):
                if (a, b) in excluded or (a >= 0 and a == b):
                    continue
                require(any(i not in (a, b) and j not in (a, b) and lab[i] != lab[j]
                            for i, j in all_edges), ("pentagon replay", x, y, lab, a, b))
        require(allowed > 0, "empty label family")
        histogram[len(excluded)] += 1
    print("Pentagon contact masks and minimum extra conflicts:", dict(sorted(histogram.items())))


def local_groups(word):
    # Each symbol is a set of the two complementary hues. A track groups
    # same-hue contacts at successive distances at most two inside the window.
    contacts = [[] for _ in word]
    groups = []
    for hue in (1, 2):
        previous = None
        for site, symbol in enumerate(word):
            if symbol & hue:
                if previous is None or site - previous > 2:
                    groups.append([])
                index = len(groups) - 1
                groups[index].append(site)
                contacts[site].append((index, site))
                previous = site
    return contacts, groups


def bounded_hitting_pairs(covers):
    if not covers:
        return ()
    for size in (1, 2):
        # A pair chosen from the first cover must be among any valid blockers.
        for first in combinations(sorted(covers[0]), 2):
            remaining = [cover for cover in covers if not set(first) <= cover]
            if not remaining:
                return (first,)
            if size == 2:
                shared = set.intersection(*remaining)
                if len(shared) >= 2:
                    return first, tuple(sorted(shared)[:2])
    return None


def window_witness(word, contacts):
    best = None
    for size in (1, 2, 3):
        for tails in combinations(range(5), size):
            if any(b == a + 1 for a, b in zip(tails, tails[1:])):
                continue
            covers = []
            for chosen in product(*(contacts[i] + contacts[i + 1] for i in tails)):
                if len({group for group, site in chosen}) == len(chosen):
                    covers.append(set(chosen))
            extra = bounded_hitting_pairs(covers)
            if extra is not None and (best is None or len(extra) < len(best[1])):
                best = tails, extra
                if not extra:
                    return best
    return best


def replay_window(word, groups, witness):
    tails, extra = witness
    ends = [site for tail in tails for site in (tail, tail + 1)]
    require(len(ends) == len(set(ends)), "rim edges meet")
    require(all(word[i] | word[i + 1] for i in tails), "no free hue")
    require(len(extra) <= 2, "too many direct conflicts")
    for ((a, x), (b, y)) in extra:
        require(a != b and x in groups[a] and y in groups[b], "invalid direct conflict")
    for chosen in product(*[(-1, *sites) for sites in groups]):
        if any(chosen[a] == x and chosen[b] == y for (a, x), (b, y) in extra):
            continue
        require(any(i not in chosen and i + 1 not in chosen for i in tails),
                ("failed occupancy replay", word, tails, chosen))


def dense_windows():
    hard = set()
    histogram = Counter()
    for word in product(range(4), repeat=6):
        if any(not (a or b) for a, b in zip(word, word[1:])):
            continue
        contacts, groups = local_groups(word)
        witness = window_witness(word, contacts)
        if witness is None:
            hard.add(word)
        else:
            replay_window(word, groups, witness)
            histogram[len(witness[1])] += 1

    sequences = hard
    counts = [len(sequences)]
    for _ in range(3):
        sequences = {w + (k,) for w in sequences for k in range(4) if w[-5:] + (k,) in hard}
        counts.append(len(sequences))
    require(not sequences, "four consecutive unhandled windows")
    print("Dense six-site words, by extra conflicts:", dict(sorted(histogram.items())))
    print("Runs of one to four consecutive unhandled windows:", counts)


def saturated_channel():
    # Symbol h,k records the ban at the site in each channel: 0 none, 1 or 2 a colour.
    # The state caps the length at five and the free/ban counts for k at two.
    # Failure of the adjacent option test is checked across the closing edge as well.
    def compatible(a, b):
        return bool((a & 1 and b & 2) or (a & 2 and b & 1))

    queue = deque([(0, 0, 0, 0, 0, 0, 0, 0)])
    seen = set(queue)
    while queue:
        n, first, last, hp, hq, kfree, kp, kq = queue.popleft()
        if n == 5 and (kfree == 2 or (kp <= 1 and kq <= 1)):
            require(compatible(last, first), "closed word defeats the insertion lemma")
        for h, k in product(range(3), repeat=2):
            new_hp, new_hq = hp + (h == 1), hq + (h == 2)
            if new_hp > 1 or new_hq > 1:
                continue
            allowed = 3 & ~(h | k)
            if n and compatible(last, allowed):
                continue
            nxt = (min(5, n + 1), first if n else allowed, allowed, new_hp, new_hq,
                   min(2, kfree + (k == 0)), min(2, kp + (k == 1)), min(2, kq + (k == 2)))
            if nxt not in seen:
                queue.append(nxt)
                seen.add(nxt)
    print("Saturated-channel automaton, reachable states:", len(seen), "closed failures: 0")


def five_link_orders():
    # In a crossed restriction the first rim has order 0123, the second 0213.
    # These nine paths run between the three branch vertices on either side.
    paths = ((1, 2), (1, 0, 4), (1, 5),
             (6, 2), (6, 4), (6, 5),
             (7, 3, 2), (7, 4), (7, 5))
    require({(p[0], p[-1]) for p in paths} == set(product((1, 6, 7), (2, 4, 5))),
            "incomplete K3,3 branch pairs")
    first = tuple(range(5))
    planar = crossed = 0

    def rim_edges(word):
        return {frozenset((a, b)) for a, b in zip(word, word[1:] + word[:1])}

    def subarc(word, picked, u, v):
        i = word.index(u)
        for step in (-1, 1):
            route = [u]
            while len(route) < len(word):
                site = word[(i + step * len(route)) % len(word)]
                route.append(site)
                if site == v:
                    return route
                if site in picked:
                    break
        raise ValueError(("nonconsecutive retained ends", word, u, v))

    for second in permutations(first):
        if rim_edges(first) == rim_edges(second):
            planar += 1
            continue
        for a, b, c, d in permutations(first, 4):
            picked = {a, b, c, d}
            if rim_edges(tuple(v for v in first if v in picked)) == rim_edges((a, b, c, d)) and \
               rim_edges(tuple(v for v in second if v in picked)) == rim_edges((a, c, b, d)):
                break
        else:
            raise ValueError(("missing crossed restriction", second))
        names = (a, b, c, d)
        original = {(0, i) for i in first} | {(1, i) for i in first}
        edges = {frozenset(((0, i), (1, i))) for i in first}
        for rim_id, order in enumerate((first, second)):
            edges.update(frozenset((rim_id, site) for site in pair) for pair in rim_edges(order))
        vertices = [(i // 4, names[i % 4]) for i in range(8)]
        branches = {vertices[i] for i in (1, 6, 7, 2, 4, 5)}
        interiors = set()
        for path in paths:
            route = [vertices[path[0]]]
            for i, j in zip(path, path[1:]):
                ri, u = vertices[i]
                rj, v = vertices[j]
                if ri == rj:
                    arc = subarc((first, second)[ri], picked, u, v)
                    route.extend((ri, site) for site in arc[1:])
                else:
                    route.append((rj, v))
            require(set(route) <= original and len(set(route)) == len(route), "path is simple")
            require(all(frozenset(edge) in edges for edge in zip(route, route[1:])), "missing edge")
            interior = set(route[1:-1])
            require(interior.isdisjoint(branches | interiors), "overlapping subdivision paths")
            interiors.update(interior)
        crossed += 1
    require((planar, crossed) == (10, 110), "cyclic order count")
    print("Five-link permutations, aligned and with a K3,3 subdivision:", planar, crossed)


if __name__ == "__main__":
    five_sites()
    dense_windows()
    saturated_channel()
    five_link_orders()
