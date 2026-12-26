"""Verify the projective rule test independently on physical edge currents."""

from itertools import combinations, product

from verify_matching_switch_wires import rank5
from verify_private_bisection_entropy import flows


def conservation(n, edges, currents):
    totals = [0] * n
    for (u, v), current in zip(edges, currents, strict=True):
        totals[u] += current
        totals[v] -= current
    return not any(value % 5 for value in totals)


def regions(n, edges, first, second):
    direction = []
    scale = []
    stars = [[] for _ in range(n)]
    for edge, ((u, v), x, y) in enumerate(zip(edges, first, second, strict=True)):
        assert x or y
        direction.append(y * pow(x, -1, 5) % 5 if x else 5)
        scale.append(x or y)
        stars[u].append((edge, scale[-1]))
        stars[v].append((edge, -scale[-1]))
    adjacency = [[] for _ in edges]
    mixed = []
    for star in stars:
        types = {direction[e] for e, a in star}
        if len(types) == 3:
            mixed.append(star)
        else:
            assert len(types) == 1 and sum(a for e, a in star) % 5 == 0
            for (a, _), (b, _) in combinations(star, 2):
                adjacency[a].append(b)
                adjacency[b].append(a)
    atoms = [-1] * len(edges)
    for e in range(len(edges)):
        if atoms[e] != -1:
            continue
        atoms[e] = e
        queue = [e]
        for a in queue:
            for b in adjacency[a]:
                if atoms[b] == -1:
                    atoms[b] = e
                    queue.append(b)
    return direction, scale, mixed, atoms


def region_flow(data, split):
    """Fix uniform directions. Propagate the affine binary rows in each component."""
    direction, scale, mixed, atoms = data
    uniform = sorted(set(direction) - split)
    assert uniform
    free_atoms = {a for e, a in enumerate(atoms) if direction[e] in split}
    for tail in product(range(1, 5), repeat=len(uniform) - 1):
        fixed = dict(zip(uniform, (1, *tail)))
        unary = {a: [] for a in free_atoms}
        links = {a: [] for a in free_atoms}
        for row in mixed:
            rhs = -sum(c * fixed[direction[e]] for e, c in row if direction[e] in fixed)
            terms = [(atoms[e], c) for e, c in row if direction[e] in split]
            if not terms and rhs % 5:
                break
            if len(terms) == 1:
                (a, c), = terms
                unary[a].append(rhs * pow(c, -1, 5) % 5)
            elif len(terms) == 2:
                for (a, c), (b, d) in (terms, terms[::-1]):
                    inv = pow(d, -1, 5)
                    links[a].append((b, -c * inv % 5, rhs * inv % 5))
            else:
                assert not terms
        else:
            values = {}
            for root in sorted(free_atoms):
                if root in values:
                    continue
                coord = {root: (1, 0)}
                queue = [root]
                for a in queue:
                    slope, offset = coord[a]
                    for b, m, h in links[a]:
                        if b not in coord:
                            coord[b] = (m * slope % 5, (m * offset + h) % 5)
                            queue.append(b)
                for t in range(1, 5):
                    trial = {v: (m * t + h) % 5 for v, (m, h) in coord.items()}
                    if (all(trial[v] and all(trial[v] == u for u in unary[v]) for v in queue)
                        and all(trial[b] == (m * trial[v] + h) % 5
                                for v in queue for b, m, h in links[v])):
                        values.update(trial)
                        break
                else:
                    break
            else:
                return [s * (values[a] if d in split else fixed[d]) % 5
                        for s, a, d in zip(scale, atoms, direction)]
    return None


def common_rank(data):
    direction, _, mixed, _ = data
    rows = []
    for star in mixed:
        row = [0] * 6
        for edge, coef in star:
            row[direction[edge]] = coef
        rows.append(row)
    return rank5(rows)


def physical_splits(data, sample, split):
    """Read scalar consistency directly from one unrestricted physical flow."""
    direction, scale, _, atoms = data
    seen = {}
    for d, s, a, value in zip(direction, scale, atoms, sample, strict=True):
        label = (d, a if d in split else -1)
        theta = value * pow(s, -1, 5) % 5
        if seen.setdefault(label, theta) != theta:
            return False
    return True


def check_cube():
    edges = [(v, v ^ bit) for v in range(8) for bit in (1, 2, 4) if v < (v ^ bit)]
    first = [0, 1, 4, 4, 1, 4, 2, 3, 3, 1, 4, 3]
    second = [1, 0, 4, 3, 3, 4, 1, 2, 1, 3, 4, 4]
    for i, witness in enumerate((first, second)):
        assert conservation(8, edges, witness)
        assert [e for e, value in enumerate(witness) if value == 0] == [i]
    data = regions(8, edges, first, second)
    assert set(data[0]) == set(range(6)) and common_rank(data) == 4
    physical = list(flows(8, edges))
    successes = []
    for k in range(3):
        for split in combinations(range(6), k):
            answer = region_flow(data, set(split))
            assert bool(answer) == any(physical_splits(data, w, split) for w in physical)
            if answer:
                assert all(answer) and conservation(8, edges, answer)
                assert physical_splits(data, answer, split)
                successes.append(split)
    assert successes == [(1, 2), (1, 3)]
    print(f"Cube: rank four; checked all 22 choices against {len(physical)} physical flows.")


def check_marked_blocking_sets():
    """Enumerate all eight-point candidates with three coordinate tangencies."""
    ordinary = [(1, a, b) for a, b in product(range(1, 5), repeat=2)]
    lines = [(1, a, b) for a, b in product(range(5), repeat=2)]
    lines += [(0, 1, b) for b in range(5)] + [(0, 0, 1)]
    def meets(p, line):
        return sum(a * b for a, b in zip(p, line)) % 5 == 0
    trials = 0
    equality_cases = 0
    for r in (1, 2, 3):
        marked = ((0, 1, 1), (1, 0, 1), (1, r, 0))
        # The determinant of these three rows is 1+r, nonzero for these r.
        unhit = [line for line in lines if not any(meets(p, line) for p in marked)]
        line_masks = [sum(1 << j for j, line in enumerate(unhit) if meets(p, line))
                      for p in ordinary]
        all_lines = (1 << len(unhit)) - 1
        for a, b, c, d, e in combinations(line_masks, 5):
            assert a | b | c | d | e != all_lines
            trials += 1
        for subset in combinations(range(len(ordinary)), 6):
            covered = 0
            for i in subset:
                covered |= line_masks[i]
            if covered != all_lines:
                continue
            points = (*marked, *(ordinary[i] for i in subset))
            intersections = [[p for p in points if meets(p, line)] for line in lines]
            assert all(intersections.count([p]) == 2 for p in points)
            equality_cases += 1
    print(f"Plane: all {trials} eight-point candidates miss a projective line.")
    assert equality_cases > 0
    print(f"Equality: every point has two tangents in all {equality_cases} normalized cases.")


if __name__ == "__main__":
    check_cube()
    check_marked_blocking_sets()
