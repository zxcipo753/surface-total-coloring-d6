"""Independently replay the nine-path subdivision witnesses in FiveLinks.lean."""

import ast
from itertools import combinations, permutations, product
from pathlib import Path

SOURCE = Path(__file__).with_name("FiveLinks.lean")


def table(source, name):
    declaration = f"private def {name} : Array (Array Nat) := "
    raw = source.split(declaration, 1)[1].split("\n\n", 1)[0]
    return ast.literal_eval(raw.replace("#[", "["))


def decode(number):
    word = []
    while number:
        number, digit = divmod(number, 16)
        if not digit:
            raise ValueError("A path word contains a zero digit")
        word.append(digit - 1)
    return word


def rim_edges(cycle):
    return {frozenset((x, y)) for x, y in zip(cycle, cycle[1:] + cycle[:1])}


def verify(n, permutation, record):
    if len(record) != 10:
        raise ValueError("Expected one branch sextuple and nine path tails")
    branch = decode(record[0])
    if len(set(branch)) != 6 or len(branch) != 6:
        raise ValueError("Branch vertices are not distinct")
    spokes = {frozenset((x, 5 + permutation[x])) for x in range(5)}
    edges = rim_edges(list(range(5))) | rim_edges(list(range(5, n + 5))) | spokes
    paths = {}
    for i, j in product(range(3), repeat=2):
        path = [branch[i], *decode(record[1 + 3 * i + j])]
        allowed = all(frozenset(edge) in edges for edge in zip(path, path[1:]))
        if not allowed or path[-1] != branch[3+j] or len(set(path)) != len(path):
            raise ValueError(f"Invalid path {(i, j)} on {permutation}")
        paths[i, j] = set(path)
    for ((i, j), a), ((k, l), b) in combinations(paths.items(), 2):
        common = ({branch[i]} if i == k else set()) | ({branch[3+j]} if j == l else set())
        if a & b != common:
            raise ValueError(f"Wrong path intersection on {permutation}")


def main():
    source = SOURCE.read_text(encoding="utf-8")
    certificates = table(source, "certificates")
    visited = set()
    for n, expected in ((5, 2), (7, 40), (9, 340)):
        index = [value for chunk in table(source, f"links{n}") for value in chunk]
        witnessed = total = 0
        for digits in permutations(range(1, n), 4):
            total += 1
            p = (0, *digits)
            if any((a-b) % n in (1, n-1) for a, b in zip(p, p[1:] + p[:1])):
                continue
            key = sum(value * n**i for i, value in enumerate(digits))
            row = index[key]
            if not 0 < row < len(certificates) or row in visited:
                raise ValueError(f"Missing or repeated certificate for {p}")
            verify(n, p, certificates[row])
            visited.add(row)
            witnessed += 1
        if witnessed != expected:
            raise ValueError(f"Unexpected count for rim length {n}")
        print(f"Rim length {n}: {total} rooted layouts, {witnessed} nine-path witnesses")
    if visited != set(range(1, len(certificates))):
        raise ValueError("Unused witness")
    print(f"Verified {len(visited)} subdivisions")


if __name__ == "__main__":
    main()
