"""Finite regressions for the Borel VC supplement. Only the written proof uses forcing."""

from itertools import combinations, product


def subsets(items):
    items = tuple(items)
    for size in range(len(items) + 1):
        yield from combinations(items, size)


def project(name, points):
    return tuple(name[j] for j in points)


def shatters(names, points):
    return len({project(name, points) for name in names}) == 2 ** len(points)


def check_votes():
    """One set cannot support both bits on a sample of its own VC dimension."""
    points = (0, 1, 2)
    names = tuple(product((0, 1), repeat=3))
    checked = 0
    for family in subsets(names):
        if not family:
            continue
        for sample in subsets(points):
            if not sample:
                continue
            shattered = [s for s in subsets(sample) if shatters(family, s)]
            rank = max(map(len, shattered))
            if not rank:
                continue
            top = [s for s in shattered if len(s) == rank]
            for z in sample:
                votes = []
                for bit in (0, 1):
                    agreeing = [h for h in family if h[z] == bit]
                    votes.append({s for s in top if shatters(agreeing, s)})
                assert not votes[0] & votes[1]
                assert 2 * min(map(len, votes)) <= len(top)
                checked += 1
            for target in family:
                for fixed in subsets(sample):
                    survivors = [h for h in family if project(h, fixed) == project(target, fixed)]
                    lower = all(not shatters(survivors, s) for s in top)
                    # For each top set some pattern has all witnesses disagreeing
                    # with the target somewhere on the fixed positions.
                    transversal = all(
                        any(
                            all(project(h, fixed) != project(target, fixed)
                                for h in family if project(h, s) == pattern)
                            for pattern in product((0, 1), repeat=rank)
                        )
                        for s in top
                    )
                    assert lower == transversal
    return checked


def lift(names, features, bits):
    """Use the full cell and a one-feature list, then an unanchored fallback."""
    cell = tuple(i for i, h in enumerate(names) if project(h, features) == bits)
    assert cell
    for index in range(3):
        for position, point in enumerate(features):
            proposed = (point + index + len(cell)) % len(names)
            if proposed in cell:
                return cell, proposed, position
    return cell, cell[-1], None


def check_deletions():
    checked = 0
    # The two names for the zero trace are different outputs.
    names = ((0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1), (0, 0, 0))
    for features in product(range(3), repeat=4):
        traces = {project(h, features) for h in names}
        weights = {v: 1 + sum((i + 2) * b for i, b in enumerate(v)) for v in traces}
        lighter = 0
        for v in traces:
            full, name, anchor = lift(names, features, v)
            changes = 0
            for i in range(len(features)):
                short = features[:i] + features[i + 1:]
                bits = v[:i] + v[i + 1:]
                reduced, new_name, _ = lift(names, short, bits)
                other = v[:i] + (1 - v[i],) + v[i + 1:]
                assert (other not in traces) == (full == reduced)
                if other not in traces:
                    if name != new_name:
                        changes += 1
                        assert i == anchor
                elif not v[i]:
                    lighter += min(weights[v], weights[other])
                checked += 1
            assert changes <= 1
        # This family has VC dimension one.
        assert lighter <= sum(weights.values())
    return checked


def check_prefix():
    for t, k in product(range(1, 4), repeat=2):
        n = k * t
        # Test the sharpness example on the prefix and its one extra point.
        prefix = tuple(range(n + 1))
        blocks = [set(prefix[i:i + t]) for i in range(0, n, t)]
        assert set.union(*blocks) == set(prefix[:-1])
        assert all(len(block) <= t for block in blocks)
        for section in combinations(prefix, t):
            assert sum(i in section for i in prefix) <= t
        assert n + 1 > sum(map(len, blocks))


if __name__ == "__main__":
    votes = check_votes()
    deletions = check_deletions()
    check_prefix()
    print(f"Checked {votes} support tests, {deletions} deletions and 9 prefix examples.")
