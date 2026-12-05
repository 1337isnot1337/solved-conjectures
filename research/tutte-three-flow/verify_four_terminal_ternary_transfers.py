"""Check binary subset sums of two ternary bases and a native four-terminal exchange."""

from itertools import combinations, product

from verify_ordered_quartet_regions import N, build_regions, flow_at_sites, projection, residue


def add(x, y):
    return tuple((a + b) % 3 for a, b in zip(x, y))


def scale(c, x):
    return tuple((c * a) % 3 for a in x)


def total(columns, coefficients):
    return tuple(sum(c * y for c, y in zip(coefficients, row)) % 3 for row in zip(*columns))


def check_bases(rank):
    zero = (0,) * rank
    space = set(product(range(3), repeat=rank))
    projective = sorted(v for v in space if any(v) and next(x for x in v if x) == 1)
    standard = [tuple(int(j == i) for j in range(rank)) for i in range(rank)]
    systems = sharp = 0
    for second in combinations(projective, rank):
        if len({total(second, c) for c in space}) != 3 ** rank:
            continue
        columns = standard + list(second)
        signs = list(product((-1, 1), repeat=2 * rank))
        signed = {total(columns, s) for s in signs}
        missing_signed = space - signed
        if rank == 3 and len(missing_signed) > 1:
            x, y, *_ = missing_signed
            direction = add(y, scale(-1, x))
            assert missing_signed <= {add(x, scale(j, direction)) for j in range(3)}
        if rank < 3:
            assert len(missing_signed) <= 1
        for s in signs:
            systems += 1
            # {0,v} is {-v,v} translated by -v, separately for each column.
            vector_sum = total(columns, s)
            missing = {add(w, scale(-1, vector_sum)) for w in missing_signed}
            assert zero not in missing
            blocked = {w for w in missing if scale(-1, w) in missing}
            if blocked:
                assert rank == 3 and len(blocked) == 2 and missing == blocked
                assert vector_sum == zero
                sharp += 1
                for extra in space - {zero}:
                    remaining = {w for w in missing if add(w, scale(-1, extra)) in missing}
                    assert not any(scale(-1, w) in remaining for w in remaining)
    return systems, sharp


def check_path_terminal():
    links = list(combinations(range(4), 2))
    target = {w for w in product(range(3), repeat=4) if sum(w) % 3 == 0}
    boundaries = set()
    for orientations in product((-1, 1), repeat=6):
        word = [0] * 4
        for (a, b), sign in zip(links, orientations):
            word[a] += sign
            word[b] -= sign
        boundaries.add(tuple(z % 3 for z in word))
    assert target - boundaries == {(0,) * 4}
    return len(boundaries)


def check_physical_exchange():
    marks, regions = build_regions()
    recipient, retained = 0, 1
    signs = (0, -1, 1, 1)
    assert projection(signs) == tuple(row[retained] for row in N)
    edges = set().union(*regions)
    row = {}
    for edge in edges:
        own = regions[recipient].get(edge, 0)
        if edge in marks and edge != marks[retained]:
            own = 0
        row[edge] = residue(own + sum(s * g.get(edge, 0) for s, g in zip(signs, regions)))
    assert all(row.values()) and not flow_at_sites(row)
    selected = {
        (10, 16), (13, 16), (16, 18), (0, 18), (11, 17), (12, 17),
        (1, 12), (17, 19), (1, 19), (4, 11), (5, 10), (6, 10),
        (7, 11), (0, 12), (1, 13), (12, 18), (14, 18), (18, 20),
        (6, 13), (7, 12), (0, 14), (14, 20),
    }
    assert selected <= edges - set(marks) - set(regions[recipient])
    assert sum(bool(selected.intersection(g)) for g in regions) == 3
    for edge in selected:
        row[edge] = residue(2 * row[edge])
    assert len(row) == 60 and all(row.values()) and flow_at_sites(row)
    return len(selected)


if __name__ == "__main__":
    for rank in range(1, 4):
        systems, sharp = check_bases(rank)
        print(f"Rank {rank}: {systems} oriented two-basis systems; {sharp} miss both signs")
    print(f"K4 realizes all {check_path_terminal()} nonzero balanced terminal boundaries")
    print(f"{check_physical_exchange()} physical donor edges across three regions restore all 60 currents")
