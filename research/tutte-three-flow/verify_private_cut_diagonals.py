"""Check the two cut obstructions at a punctured ternary flow."""

from itertools import combinations


def tetrahedron():
    return 4, list(combinations(range(4), 2))


def triangular_prism():
    return 6, [(i, (i + 1) % 3) for i in range(3)] + [
        (3 + i, 3 + (i + 1) % 3) for i in range(3)
    ] + [(i, 3 + i) for i in range(3)]


def petersen():
    return 10, [(i, (i + 1) % 5) for i in range(5)] + [
        (5 + i, 5 + (i + 2) % 5) for i in range(5)
    ] + [(i, 5 + i) for i in range(5)]


def private_signs(n, edges):
    # Complete each puncture orientation by giving its missing edge
    # the direction in the edge list. This counts each witness once.
    result = [dict() for _ in edges]
    for mask in range(1 << len(edges)):
        divergence = [0] * n
        for j, (a, b) in enumerate(edges):
            direction = 1 if mask & (1 << j) else -1
            divergence[a] += direction
            divergence[b] -= direction
        if sorted(abs(value) for value in divergence) != [1, 1] + [3] * (n - 2):
            continue
        plus = sum(1 << v for v, value in enumerate(divergence) if value == 3)
        for j, (a, b) in enumerate(edges):
            if mask & (1 << j) and divergence[a] == 1 and divergence[b] == -1:
                result[j][plus] = result[j].get(plus, 0) + 1
    return result


def check(n, edges, check_families=False):
    full = (1 << n) - 1
    # One representative from each complementary pair.
    cuts = list(range(1, full, 2))
    widths = {
        shore: sum(((shore >> a) ^ (shore >> b)) & 1 for a, b in edges)
        for shore in cuts
    }
    assert min(widths.values()) >= 3
    failures = {}
    for positive in combinations(range(n), n // 2):
        mask = sum(1 << v for v in positive)
        failures[mask] = {
            shore for shore in cuts
            if 3 * abs(2 * (mask & shore).bit_count() - shore.bit_count()) > widths[shore]
        }

    witnesses = private_signs(n, edges)
    orientations = sum(sum(signs.values()) for signs in witnesses)
    rejected = pairs = 0
    for j, (u, v) in enumerate(edges):
        for mask, multiplicity in witnesses[j].items():
            choices = [failures[mask | (1 << end)] for end in (u, v)]
            for sign, bad in zip((1, -1), choices):
                for cut in bad:
                    s = cut if cut & (1 << u) else full ^ cut
                    assert not s & (1 << v)
                    puncture_sum = 3 * (2 * (s & mask).bit_count() - s.bit_count() + 1)
                    assert puncture_sum == sign * (widths[cut] - 1)
                    assert widths[cut] % 3 == 1
                    rejected += multiplicity
            for cut in choices[0]:
                s = cut if cut & (1 << u) else full ^ cut
                for other in choices[1]:
                    r = other if other & (1 << u) else full ^ other
                    inside, outside = s & r, full ^ (s | r)
                    diagonal = [
                        i for i, (a, b) in enumerate(edges)
                        if (inside & (1 << a) and outside & (1 << b))
                        or (inside & (1 << b) and outside & (1 << a))
                    ]
                    assert diagonal == [j]
                    assert cut != other
                    pairs += multiplicity

    subfamilies = 0
    if check_families:
        private = sum(bool(choices) for choices in witnesses)
        assert private == len(edges)
        four = {shore for shore in cuts if widths[shore] == 4}
        assert len(four) * (len(four) - 1) == private
        for family_mask in range(1 << len(cuts)):
            family = {s for i, s in enumerate(cuts) if family_mask >> i & 1}
            refuting = all(family & bad for bad in failures.values())
            eligible = [s for s in family if widths[s] % 3 == 1]
            assert refuting == four.issubset(family)
            if refuting:
                assert len(eligible) * (len(eligible) - 1) >= private
                assert sum(widths[s] for s in eligible) >= 2 * private
            subfamilies += 1
    return orientations, rejected, pairs, subfamilies


def main():
    k4 = tetrahedron()
    # Repeated physical edges at a doubled matching make all degrees five.
    quintic_multi = 4, k4[1] + [(0, 1), (0, 1), (2, 3), (2, 3)]
    # Two disjoint two-vertex four-cut shores share only the edge 02.
    quintic_four_cuts = 6, (
        [(0, 1)] * 3 + [(2, 3)] * 3 + [(4, 5)] * 2
        + [(0, 2), (0, 4), (1, 4), (1, 5), (2, 5), (3, 5), (3, 4)]
    )
    fixtures = {
        "K4": k4,
        "prism": triangular_prism(),
        "K3,3": (6, [(a, b) for a in range(3) for b in range(3, 6)]),
        "Petersen": petersen(),
        "K6": (6, list(combinations(range(6), 2))),
        "quintic multigraph": quintic_multi,
        "quintic four-cuts": quintic_four_cuts,
    }
    total = [0, 0, 0, 0]
    for name, (n, edges) in fixtures.items():
        result = check(n, edges, check_families=name == "K4")
        assert (result[0] == 0) == (name in {"K3,3", "Petersen"})
        if name in {"K4", "prism", "quintic four-cuts"}:
            assert result[2] > 0
        print(name, *result)
        total = [a + b for a, b in zip(total, result)]
    print("Total puncture orientations, failed cuts, opposite failure pairs, subfamilies:", *total)


if __name__ == "__main__":
    main()
