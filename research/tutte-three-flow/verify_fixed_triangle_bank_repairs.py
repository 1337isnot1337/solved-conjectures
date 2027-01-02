"""Check binary corrections against currents on the actual quintic vertices."""

from random import Random


def solve(equations):
    pivots = {}
    for mask, rhs in equations:
        while mask:
            i = mask.bit_length() - 1
            if i not in pivots:
                pivots[i] = mask, rhs
                break
            row, target = pivots[i]
            mask ^= row
            rhs ^= target
        assert mask or not rhs, "inconsistent parity request"
    x = 0
    for i, (row, target) in sorted(pivots.items()):
        if (row & x).bit_count() % 2 != target:
            x |= 1 << i
    return x, len(pivots)


def system(q):
    sites = [(i, j) for i in range(q) for j in range(3)]
    triangles = [[(i, j) for j in range(3)] for i in range(q)]
    triangles.extend(
        [(i, j), ((i + 1) % q, (j + 1) % 3), ((i + 3) % q, (j + 2) % 3)]
        for i, j in sites
    )
    stars = {}
    for i, j in sites:
        anchors = [(i, j), ((i - 1) % q, (j - 1) % 3), ((i - 3) % q, (j - 2) % 3)]
        stars[i, j] = [i] + [q + 3 * k + h for k, h in anchors]
        assert set(stars[i, j]) == {t for t, tri in enumerate(triangles) if (i, j) in tri}
    return triangles, stars


def native_check(triangles, stars, signs, transverse, directions):
    def owner(site, triangle, enters):
        slot = stars[site].index(triangle)
        if slot in transverse[site]:
            return int(bool(signs[site] >> slot & 1) != enters)
        intact = sorted(set(range(4)) - set(transverse[site]))
        return intact.index(slot)

    balances = {v: [0, 0] for v in stars}
    for t, tri in enumerate(triangles):
        current = -1 if directions >> t & 1 else 1
        for a, b in zip(tri, tri[1:] + tri[:1]):
            balances[a][owner(a, t, False)] += current
            balances[b][owner(b, t, True)] -= current
    for first, second in balances.values():
        matching = -first % 3
        assert matching in (1, 2)
        assert (second - matching) % 3 == 0
    return 3 * len(triangles) + len(stars)


def relation_basis(stars):
    pivots = {}
    relations = []
    for index, star in enumerate(stars.values()):
        support = sum(1 << t for t in star)
        witness = 1 << index
        while support:
            pivot = support.bit_length() - 1
            if pivot not in pivots:
                pivots[pivot] = support, witness
                break
            row, old_witness = pivots[pivot]
            support ^= row
            witness ^= old_witness
        if not support:
            relations.append(witness)
    return relations


def separated_reserves(q, relations):
    if q % 15:
        return [(0, 0), (6, 1)]
    probes = []
    for k in range(len(relations)):
        for i in range(18 * k + 3, 18 * k + 18):
            for j in range(3):
                bit = 1 << (3 * i + j)
                vector = sum(1 << n for n, row in enumerate(relations) if bit & row)
                _, rank = solve([(r, 0) for _, r in probes] + [(vector, 0)])
                if rank > k:
                    probes.append(((i, j), vector))
                    break
            if len(probes) > k:
                break
        assert len(probes) == k + 1
    return [site for site, _ in probes]


def trial(q, triangles, stars, relations, reserves, random, mixed):
    signs = {v: random.randrange(16) for v in stars}
    active = {v: tuple(range(4)) for v in stars}
    if mixed:
        # Each even greater endpoint is a leaf. Odd endpoints can be shared.
        sites = [(i, i % 3) for i in range(4, q - 4, 2)]
        for v in sites:
            active[v] = random.choice([(1, 2), (1, 3), (0, 2), (0, 3)])
        reserves = [next(v for v in sites if v[1] == j) for j in (0, 1)]

    rhs = {v: 1 ^ (bits.bit_count() % 2) for v, bits in signs.items()}
    requests = sum(bit << (3 * i + j) for (i, j), bit in rhs.items())
    coordinates = [1 << (3 * i + j) for i, j in reserves]
    correction, rank = solve(
        (sum(1 << k for k, bit in enumerate(coordinates) if bit & rel),
         (requests & rel).bit_count() % 2)
        for rel in relations
    )
    assert rank == len(relations)
    defects = [v for k, v in enumerate(reserves) if correction >> k & 1]
    for v in defects:
        rhs[v] ^= 1
    directions, rank = solve((sum(1 << t for t in stars[v]), bit) for v, bit in rhs.items())
    assert rank == 3 * q - len(relations)

    corrections = []
    for v, star in stars.items():
        i, _ = v
        if mixed and len(active[v]) == 2:
            pairs = [active[v]]
        elif not mixed and v in defects:
            pairs = [(1, 2), (2, 3)]
        else:
            continue
        positions = [1 << (k % q) for k in (i, i - 1, i - 3)]
        masks = [positions[0] ^ positions[1] ^ positions[2]] + positions
        for a, b in pairs:
            mismatch = (signs[v] >> a) ^ (signs[v] >> b)
            mismatch ^= (directions >> star[a]) ^ (directions >> star[b])
            mask = masks[a] ^ masks[b]
            assert mask.bit_count() == 2
            corrections.append((mask, mismatch & 1))
    switches, repair_rank = solve(corrections)
    assert repair_rank == len(corrections)
    for i in range(q):
        triple = sum(1 << (k % q) for k in (i, i - 1, i - 3))
        if (switches & triple).bit_count() % 2:
            directions ^= 1 << i
        if switches >> i & 1:
            for j in range(3):
                directions ^= 1 << (q + 3 * i + j)
    return native_check(triangles, stars, signs, active, directions)


def main():
    random = Random(375)
    edges = trials = 0
    for q in (11, 67, 68, 73, 120, 135):
        triangles, stars = system(q)
        relations = relation_basis(stars)
        assert len(relations) == (2 if q % 15 else 6)
        reserves = separated_reserves(q, relations)
        counts = 0
        for mixed in (False, True):
            if mixed and (q % 15 == 0 or q < 20):
                continue
            for _ in range(50):
                edges += trial(q, triangles, stars, relations, reserves, random, mixed)
                counts += 1
        trials += counts
        print(f"q={q}: parity rank {3*q-len(relations)}, {counts} native reconstructions checked")
    print(f"{trials} flows, {edges} native edge currents checked")


if __name__ == "__main__":
    main()
