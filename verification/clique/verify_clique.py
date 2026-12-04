"""Verify the K6 table by explicit colourings and symmetry, without a solver."""
from itertools import combinations, permutations, product
from pathlib import Path


def check(condition, message):
    if not condition:
        raise ValueError(message)


def verify():
    table = Path(__file__).with_name("k6-witnesses.txt")
    edges = list(combinations(range(6), 2))
    covered = set()
    representatives = 0
    for line in table.read_text().splitlines():
        if line.startswith("#"):
            continue
        ports, witness = (tuple(map(int, s)) for s in line.split())
        check(len(ports) == 6 and len(witness) == 15, "wrong row size")
        check(all(0 <= c < 8 for c in ports + witness), "bad colour")
        stars = [{i, port} for i, port in enumerate(ports)]
        check(all(len(star) == 2 for star in stars), "vertex/port conflict")
        for (i, j), c in zip(edges, witness):
            check(c not in stars[i] and c not in stars[j], "bad witness")
            stars[i].add(c)
            stars[j].add(c)
        check(ports not in covered, "duplicated orbit")
        for sigma in permutations(range(6)):
            for spare in [(6, 7), (7, 6)]:
                rename = sigma + spare
                image = [None] * 6
                for i, p in enumerate(ports):
                    image[sigma[i]] = rename[p]
                covered.add(tuple(image))
        representatives += 1
    obstructed = total = 0
    for ports in product(*(set(range(8)) - {i} for i in range(6))):
        # vertices on which c is permitted form the support of its matching
        capacity = sum(
            sum(c not in (i, ports[i]) for i in range(6)) // 2
            for c in range(8)
        )
        check((ports in covered) == (capacity >= 15), "unaccounted case")
        obstructed += capacity < 15
        total += 1
    print(f"{representatives} verified representatives; {len(covered)} extendible,"
          f" {obstructed} excluded by capacity, {total} labelled boundaries.")


if __name__ == "__main__":
    verify()
