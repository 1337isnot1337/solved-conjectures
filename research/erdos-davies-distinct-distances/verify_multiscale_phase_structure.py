"""Compare pinned symmetrized laws with the period-coset characterization."""

from collections import Counter
from itertools import product


def verify(a, b):
    G = list(product(range(a), range(b)))
    uniform = 0
    for mask in range(1, 1 << len(G), 2):
        S = {x for j, x in enumerate(G) if mask >> j & 1}
        periods = [t for t in G
                   if {((x+t[0]) % a, (y+t[1]) % b) for x, y in S} == S]
        laws = []
        for x, y in S:
            law = Counter(((sign*(u-x)) % a, (sign*(v-y)) % b)
                          for u, v in S for sign in (-1, 1))
            laws.append(law)
        equal = all(law == laws[0] for law in laws)
        assert equal == (len(S) in (len(periods), 2*len(periods)))
        uniform += equal
    return 1 << (len(G)-1), uniform


def main():
    reps = [verify(a, b) for a, b in [(2,2),(2,3),(2,4),(2,5),(3,3),(3,4),(4,4)]]
    print(f"{sum(x for x, _ in reps)} exact anchored subsets; "
          f"{sum(y for _, y in reps)} common laws")


if __name__ == "__main__":
    main()
