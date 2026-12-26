"""Exact six-port identities for simultaneous cubic claw reconnections."""

from itertools import combinations, permutations, product

from verify_bipartite_six_cut import normalize, rank
from verify_connected_seven_port import indicator, partitions


ORIGINAL = ((0, 1), (2, 3), (4, 5))
CROSSED = ((0, 1), (2, 4), (3, 5))
# Four times the coefficient on each lexicographic orbit of full words.
WEIGHTS = (3, 12, 12, -3, 12, 12, -12, 12, 9,
           -12, 9, 12, 3, 12, 12, -3, 12, 12)


def passes(word, pairing):
    return all((word[i] + word[j]) % 5 for i, j in pairing)


def pairing_key(pairing):
    return frozenset(frozenset(pair) for pair in pairing)


def move(pairing, perm):
    return pairing_key((perm[i], perm[j]) for i, j in pairing)


def alternating_value(word):
    result = 0
    for flips in product((0, 1), repeat=3):
        a, b, c = flips
        triangle = ((a, 2 + b), (3 - b, 4 + c), (5 - c, 1 - a))
        result += (-1)**sum(flips) * indicator(word, triangle)
    return result


def check_coupled_claws():
    # Each middle pair is a wire. The first pair on each site returns with
    # opposite currents to the last pair on the other site. Thus the two
    # sites must share a common sum, and the optimal two missing spokes are
    # actual bridges. Enumerate exterior assignments without factorization.
    other = ((0, 1), (2, 5), (3, 4))
    alternatives = tuple(product((CROSSED, other), repeat=2))
    counts = [0]*len(alternatives)
    optimal = 0
    for a, b, c, d, x, y in product(range(1, 5), repeat=6):
        first = (a, b, x, -x, -c, -d)
        second = (c, d, y, -y, -a, -b)
        if sum(first) % 5 or not (a+b) % 5:
            continue
        optimal += 1
        for i, (p, q) in enumerate(alternatives):
            counts[i] += passes(first, p) and passes(second, q)
    assert optimal == 576 and counts == [144]*4


def main():
    words = [(1, *tail) for tail in product(range(1, 5), repeat=5)
             if (1 + sum(tail)) % 5 == 0]
    parts = partitions(6)
    values = {w: [indicator(w, p) for p in parts] for w in words}
    whole = [w for w in words if passes(w, ORIGINAL)]
    wire_columns = [i for i, part in enumerate(parts) if set(part).intersection(ORIGINAL)]
    kernel = [[*(row[j] for j in wire_columns), alternating_value(w)]
              for w, row in values.items()]
    assert len(parts) == 41 and len(words) == 205 and len(whole) == 81
    assert rank(values.values()) == 40 and rank(values[w] for w in whole) == 29
    assert len(wire_columns) == 10 and rank(kernel) == 11
    assert all(not any(r) for w, r in zip(words, kernel) if w in whole)

    symmetries = [p for p in permutations(range(6))
                  if all(move(m, p) == pairing_key(m) for m in (ORIGINAL, CROSSED))]

    def canonical(word):
        return min(normalize([word[i] for i in p]) for p in symmetries)

    full_orbits = sorted({canonical(w) for w in whole})
    assert len(symmetries) == 8 and len(full_orbits) == len(WEIGHTS)
    weight = dict(zip(full_orbits, WEIGHTS))
    lhs = [0]*len(parts)
    rhs = [0]*len(parts)
    for w, row in values.items():
        y = [(w[i] + w[j]) % 5 for i, j in ORIGINAL]
        private = bool(y[0]) and y.count(0) == 1
        discrepancy = 2*passes(w, CROSSED) - private
        for j, value in enumerate(row):
            lhs[j] += 4*discrepancy*value
            if passes(w, ORIGINAL):
                rhs[j] += weight[canonical(w)]*value
    assert lhs == rhs and max(map(abs, WEIGHTS)) == 12

    matchings = [part for part in parts if len(part) == 3]
    full_by_matching = {p: {w for w in words if passes(w, p)} for p in matchings}
    families = [family for family in combinations(matchings, 5)
                if len(set().union(*family)) == 15]
    assert len(families) == 6
    for family in families:
        all_full = set.union(*(full_by_matching[p] for p in family))
        allowed = set(words) - all_full
        assert len(allowed) == 40
        for four in combinations(family, 4):
            covered = set.union(*(full_by_matching[p] for p in four))
            assert rank(values[w] for w in covered) == 39
        for w in words:
            # Known factorization tensor equals twice the allowed-set indicator.
            factor_tensor = sum((-1 if p in family else 1)*indicator(w, p) for p in matchings)
            assert factor_tensor == 2*(w in allowed)
    print("Six-port ranks 40, 29, 11. The exact 18-orbit inequality passes all 41 columns.")
    print("All 30 four-factor restrictions have rank 39 and force the fifth failure.")
    check_coupled_claws()
    print("Two coupled physical claws give 576 optimum assignments and all four returns have 144.")


if __name__ == "__main__":
    main()
