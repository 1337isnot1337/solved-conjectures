"""Small independent checks for RADIUS_THREE.md, with no external packages."""

from fractions import Fraction
from itertools import combinations, product

from check_profiles import LINKS, PAIRS, VERTICES, canonical


def run():
    representatives = set()
    for mask in product((False, True), repeat=len(LINKS)):
        links = {e for e, used in zip(LINKS, mask) if used}
        if any(sum(v in e for e in links) > 2 for v in VERTICES):
            continue
        if any(links.isdisjoint(combinations(t, 2)) for t in product(*PAIRS)):
            continue
        representatives.add(canonical(links))

    rows = (
        "13 14 23 24", "13 14 23 25 46",
        "13 14 25 26", "13 14 25 26 35", "13 14 25 26 35 46",
        "13 14 25 36 46", "13 15 24 26 35 46",
    )
    expected = {
        canonical(tuple(tuple(int(i) - 1 for i in edge) for edge in row.split()))
        for row in rows
    }
    if not (expected == representatives and len(expected) == 7):
        raise ArithmeticError("unexpected neighborhood")
    print(f"{2**len(LINKS)} masks give {len(representatives)} cross graphs up to symmetry")

    # The endpoint value eta=1/1000 is worst for the upper bounds.
    a, c = 13 - Fraction(1, 1000), Fraction(25, 4)
    for paid, sizes in ((3, range(7, 10)), (4, [10]), (5, range(12, 15))):
        possible = []
        for edges in sizes:
            boundary = 3 * (edges - 2 * paid)
            for k in range(boundary + 1):
                for h in range(k + 1):
                    for isolates in range(boundary + 1):
                        if 2*k - h + isolates > boundary:
                            continue
                        margin = (60*paid - (2*paid + isolates)*a
                                  - 15*edges + c*(k - 1) - 20*h)
                        if margin > 0:
                            if margin > 60:
                                raise ArithmeticError("smaller drop possible")
                            possible.append((edges, k, h, isolates))
        target = [(12, 3, 0, 0)] if paid == 5 else []
        if possible != target:
            raise ArithmeticError((paid, possible))
        print(f"Pay {paid} for {2*paid} cubic points, possible counts {possible}")


if __name__ == "__main__":
    run()
