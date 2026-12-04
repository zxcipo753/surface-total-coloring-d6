"""Reconstruct a closed projective triangulation and its shortest essential cycle."""
from collections import Counter, deque
from itertools import combinations

def triangulation(length, height, mark_hole=False):
    period = 3 * length + 2
    assert length >= 2 and length % 2 == height % 2 == 0 and height >= period // 2
    shift = (period - height) // 2
    vertex_ids = {}

    def number(key):
        return vertex_ids.setdefault(key, len(vertex_ids))

    def band(i, j):
        first = (i % period, j)
        second = ((i + j + shift) % period, height - j)
        return number(("band", min(first, second)))

    band_faces = set()
    for j in range(height):
        for i in range(period):
            for face in ((band(i, j), band(i + 1, j), band(i, j + 1)),
                         (band(i + 1, j + 1), band(i + 1, j), band(i, j + 1))):
                band_faces.add(tuple(sorted(face)))
    assert len(band_faces) == period * height
    rim = ([(i, 0) for i in range(length + 1)]
           + [(length + 1 - j, j) for j in range(length)]
           + [(1, length)] + [(0, j) for j in range(length, 0, -1)])
    assert len(rim) == len(set(rim)) == period
    cap_vertices = {point: band(i, 0) for i, point in enumerate(rim)}

    def cap(x, y):
        if (x, y) not in cap_vertices:
            cap_vertices[x, y] = number(("cap", x, y))
        return cap_vertices[x, y]

    faces = list(band_faces)
    for y in range(length):
        for x in range(length + 1 - y):
            faces.append(tuple(sorted((cap(x, y), cap(x + 1, y), cap(x, y + 1)))))
            if x < length - y:
                faces.append(tuple(sorted((cap(x + 1, y), cap(x + 1, y + 1), cap(x, y + 1)))))
    expected_odd = {cap(0, length), cap(1, length)}
    if mark_hole:
        return len(vertex_ids), faces, expected_odd, {cap(1, length - 1), cap(1, length - 2)}
    return len(vertex_ids), faces, expected_odd


def parse_faces(record):
    rows = [[ord(c.lower()) - ord("a") for c in word] for word in record.split()[1].split(",")]
    faces = {tuple(sorted((v, u, row[j - 1]))) for v, row in enumerate(rows) for j, u in enumerate(row)}
    return faces, rows


def facial_signature(n, edges, faces):
    edge_number = {tuple(sorted(e)): i for i, e in enumerate(edges)}
    stars = [[] for _ in range(n)]
    for u, v in edges:
        stars[u].append(v)
        stars[v].append(u)
    equations = [sum(1 << edge_number[e] for e in combinations(face, 2)) for face in faces]
    tree, reached = deque([0]), {0}
    while tree:
        u = tree.popleft()
        for v in stars[u]:
            if v not in reached:
                reached.add(v)
                tree.append(v)
                equations.append(1 << edge_number[tuple(sorted((u, v)))])
    assert len(reached) == n
    pivots = {}
    for row in equations:
        while row:
            i = row.bit_length() - 1
            if i not in pivots:
                pivots[i] = row
                break
            row ^= pivots[i]
    free, = set(range(len(edges))) - set(pivots)
    result = 1 << free
    for i, row in sorted(pivots.items()):
        if (row & result).bit_count() % 2:
            result |= 1 << i
    assert result and all((row & result).bit_count() % 2 == 0 for row in equations)
    return result


def shortest_cycle(n, edges, sign):
    adjacency = [[] for _ in range(n)]
    for i, (u, v) in enumerate(edges):
        bit = sign >> i & 1
        adjacency[u].append((v, bit))
        adjacency[v].append((u, bit))
    best = None
    for u in range(n):
        start, end = 2 * u, 2 * u + 1
        pred, queue = {start: None}, deque([start])
        while end not in pred:
            w = queue.popleft()
            for v, bit in adjacency[w // 2]:
                z = 2 * v + ((w & 1) ^ bit)
                if z not in pred:
                    queue.append(z)
                    pred[z] = w
        path, w = [], end
        while w != start:
            path.append(w // 2)
            w = pred[w]
        if best is None or len(path) < len(best):
            best = path
    assert len(set(best)) == len(best)
    return best


def graph(record):
    if "map" in record:
        faces, _ = parse_faces(record["map"])
    else:
        _, faces, _ = triangulation(*record["strip"])
    faces = sorted(faces)
    edges = sorted({e for f in faces for e in combinations(f, 2)})
    stars = [set() for _ in range(1 + max(max(e) for e in edges))]
    for u, v in edges:
        stars[u].add(v)
        stars[v].add(u)
    counts = Counter(e for face in faces for e in combinations(face,2))
    assert all(len(set(face)) == 3 for face in faces) and set(counts.values()) == {2}
    assert len(stars)-len(edges)+len(faces) == 1
    for v, star in enumerate(stars):
        link = {u:set() for u in star}
        for face in faces:
            if v in face:
                u,w = set(face)-{v}
                link[u].add(w)
                link[w].add(u)
        assert all(len(ns) == 2 for ns in link.values())
        reached, stack = {min(link)}, [min(link)]
        while stack:
            for y in link[stack.pop()]-reached:
                reached.add(y)
                stack.append(y)
        assert reached == star
    cycle = shortest_cycle(len(stars), edges, facial_signature(len(stars), edges, faces))
    return stars, edges, cycle
