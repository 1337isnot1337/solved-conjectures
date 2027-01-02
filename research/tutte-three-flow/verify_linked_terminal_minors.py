"""Small exact checks for the rooted-minor boundary and cut tables."""

from collections import Counter
from itertools import combinations, product


def powerset(values):
    for size in range(len(values) + 1):
        yield from combinations(values, size)


def profile(vertices, edges, boundary, limit, connectivity):
    """Enumerate all physical assignments and all cuts, independently of sewing."""
    vertices = tuple(sorted(vertices))
    ordinary = set(vertices).difference(boundary)
    flows = Counter()
    for signs in product((-1, 1), repeat=len(edges)):
        divergence = dict.fromkeys(vertices, 0)
        for (start, end), sign in zip(edges, signs):
            divergence[start] += sign
            divergence[end] -= sign
        if all(divergence[v] % 3 == 0 for v in ordinary):
            key = tuple(divergence[v] % 3 for v in boundary)
            flows[key] += 1
    flows = {key: min(limit, count) for key, count in flows.items()}

    cuts = {}
    for inside in powerset(vertices):
        shore = set(inside)
        side = tuple(v in shore for v in boundary)
        key = (side, bool(shore), len(shore) < len(vertices))
        width = sum((u in shore) != (v in shore) for u, v in edges)
        cuts[key] = min(cuts.get(key, connectivity), width)
    return flows, cuts


def sew(first, second, limit, connectivity):
    """Apply the two gluing operations directly to the interface tables."""
    flows = Counter()
    for left, left_count in first[0].items():
        for right, right_count in second[0].items():
            key = tuple((x + y) % 3 for x, y in zip(left, right))
            flows[key] = min(limit, flows[key] + left_count * right_count)
    cuts = {}
    for (side, inside, outside), width in first[1].items():
        for (other, other_in, other_out), cost in second[1].items():
            if side == other:
                key = (side, inside or other_in, outside or other_out)
                cuts[key] = min(cuts.get(key, connectivity), width + cost)
    return dict(flows), cuts


def forget(tables, keep):
    flows = {}
    for word, count in tables[0].items():
        if all(value == 0 for idx, value in enumerate(word) if idx not in keep):
            flows[tuple(word[idx] for idx in keep)] = count
    cuts = {}
    for (word, inside, outside), cost in tables[1].items():
        key = (tuple(word[idx] for idx in keep), inside, outside)
        cuts[key] = min(cuts.get(key, cost), cost)
    return flows, cuts


def check_all_joins():
    count = 0
    for limit, connectivity in ((1, 1), (2, 4), (7, 3)):
        family = {}
        for private in (2, 3):
            candidates = [(0, 1), (0, private), (1, private), (private, private)]
            family[private] = [
                (edges, profile((0, 1, private), edges, (0, 1), limit, connectivity))
                for edges in powerset(candidates)
            ]
        for left_edges, left in family[2]:
            for right_edges, right in family[3]:
                glued = sew(left, right, limit, connectivity)
                for keep in powerset((0, 1)):
                    actual = profile(
                        (0, 1, 2, 3), left_edges + right_edges, keep, limit, connectivity
                    )
                    assert forget(glued, keep) == actual
                    count += 1
    return count


def check_linkages():
    # The links join outer vertex 1 to inner 4, and outer 2 to inner 3.
    inner = (0, 3, 4, 5, 6, 7)
    old = ((3, 5), (5, 0), (0, 7), (7, 6), (6, 4))
    links = ((1, 4), (2, 3))
    outer = tuple(range(8))
    outer_boundary = (0, 7, 1, 2)
    transported = {4: 1, 3: 2}
    reduced = tuple((transported.get(u, u), transported.get(v, v)) for u, v in old)
    reduced_vertices = tuple(transported.get(u, u) for u in inner)
    tests = 0
    for limit, connectivity in ((1, 4), (5, 3), (9, 4)):
        before = profile(outer, links + old, outer_boundary, limit, connectivity)
        after = profile(inner, old, (0, 7, 4, 3), limit, connectivity)
        assert before == after
        assert before != profile(inner, old, (0, 7, 3, 4), limit, connectivity)
        for extension in powerset(((1, 0), (1, 2), (2, 7), (2, 2))):
            for keep in powerset(outer_boundary):
                assert profile(outer, links + old + extension, keep, limit, connectivity) == profile(
                    reduced_vertices, reduced + extension, keep, limit, connectivity
                )
                tests += 1
    # Here adhesion vertex 3 belongs to both ends of the region. Its linking
    # path is trivial; the only actual contraction identifies 1 and 4.
    shared_outer = tuple(sorted((*inner, 1)))
    shared_inner = tuple(1 if v == 4 else v for v in inner)
    shared_reduced = tuple((1 if u == 4 else u, 1 if v == 4 else v) for u, v in old)
    for extension in powerset(((1, 3), (3, 7), (0, 1))):
        for keep in powerset((0, 7, 1, 3)):
            assert profile(shared_outer, ((1, 4),) + old + extension, keep, 6, 4) == profile(
                shared_inner, shared_reduced + extension, keep, 6, 4
            )
            tests += 1
    return tests


def check_bundles():
    # Compute all three multiplicities by sign extension without their formulas.
    counts = (1, 0, 0)
    tests = 0
    for p in range(1, 31):
        counts = tuple(counts[(j - 1) % 3] + counts[(j + 1) % 3] for j in range(3))
        sign = (-1) ** p
        assert counts == ((2**p + 2 * sign) // 3,) + ((2**p - sign) // 3,) * 2
        for limit in range(1, 20):
            for connectivity in range(1, 7):
                bound = max(connectivity, (3 * limit + 1).bit_length())
                if p >= bound:
                    assert min(counts) >= limit and p >= connectivity
                    tests += 1
    return tests


if __name__ == "__main__":
    print(f"{check_all_joins():,} physical joins and boundary forget operations")
    print(f"{check_linkages():,} relabeled path contractions with arbitrary test exteriors")
    print(f"{check_bundles():,} saturated parallel-bundle checks")
