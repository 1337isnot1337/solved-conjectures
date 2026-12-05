"""Verify physical cell parities by currents, colourings and cographic isolation."""

from itertools import combinations, permutations, product
from random import Random

from verify_quintic_three_label_realizations import STATES, UNITS, step


def count_square(demands):
    ways = 0
    for initial in STATES:
        counts = {initial: 1}
        for value in demands:
            following = {}
            for state, count in counts.items():
                for target in step(state, value % 3):
                    following[target] = following.get(target, 0) + count
            counts = following
        ways += counts.get(initial, 0)
    return ways


def check_cell():
    totals = []
    for minority, sign in product(range(5), (1, -1)):
        ways = 0
        for chords in product((1, -1), repeat=5):
            demands = [0] * 15
            for i, current in enumerate(chords):
                demands[i] -= current
                demands[i + 5] += current
                demands[i + 10] = sign if i == minority else -sign
            ways += count_square(demands)
        assert ways and ways % 2 == (minority != 2)
        totals.append(ways)
    return totals


def check_pair_selector():
    ports = (0, 1, 2, 4, 5)
    path = (5, 3, 6, 4)
    missing = {(0, 1), (0, 2), (1, 2), (3, 4), (4, 5), (5, 6)}
    edges = [e for e in combinations(range(7), 2) if e not in missing]
    direct = {}
    for row in product((1, -1), repeat=15):
        sums = [0] * 7
        for (u, v), value in zip(edges, row):
            sums[u] += value
            sums[v] -= value
        if not (sums[3] % 3 or sums[6] % 3):
            key = tuple(-sums[v] % 3 for v in ports)
            direct[key] = direct.get(key, 0) + 1
    for minority, sign in product(ports, (1, -1)):
        target = {v: (-sign if v == minority else sign) for v in ports}
        expected = 29 if minority in (4, 5) else 24
        choices = []
        for v in (0, 1, 2):
            x = target[v]
            choices.append([(-x,) * 4] + [tuple(-x if i == j else x for j in range(4))
                                         for i in range(4)])
        ways = 0
        for rows in product(*choices):
            partial = 0
            for j, v in enumerate(path[:3]):
                partial += sum(row[j] for row in rows) - target.get(v, 0)
                if not partial % 3:
                    break
            else:
                ways += 1
        assert ways == direct[tuple(target[v] % 3 for v in ports)] == expected

    other_ports = (0, 1, 2, 3, 6)
    chords = ((4, 8), (5, 12), (7, 11), (9, 13), (10, 14))
    for chosen in other_ports:
        ways = 0
        for currents in product((1, -1), repeat=5):
            demands = [0] * 15
            for (u, v), value in zip(chords, currents):
                assert min((u - v) % 15, (v - u) % 15) > 2 and u % 3 != v % 3
                demands[u] -= value
                demands[v] += value
            for v in other_ports:
                demands[v] = 1 if v == chosen else -1
            ways += count_square(demands)
        assert ways % 2 == (chosen in (1, 2))
    print('Seven-site exact counts: 24, 24, 24, 29, 29 at both signs; both selector cells checked.')


def star_lists(edges, n):
    stars = [[] for _ in range(n)]
    for index, (u, v) in enumerate(edges):
        stars[u].append(index)
        stars[v].append(index)
    assert all(len(star) == 5 for star in stars)
    return stars


def ordinary_profiles(edges, stars):
    profiles = []
    for rest in product((1, -1), repeat=len(edges) - 1):
        signs = (1,) + rest
        word = []
        for v, star in enumerate(stars):
            outward = [signs[e] if edges[e][0] == v else -signs[e] for e in star]
            total = sum(outward)
            if total % 3:
                break
            word.append(star[outward.index(-1 if total > 0 else 1)])
        else:
            profiles.append(tuple(word))
    assert len(profiles) == len(set(profiles))
    return profiles


def reduce_column(column, basis):
    for pivot in sorted(basis, reverse=True):
        if column & (1 << pivot):
            column ^= basis[pivot]
    return column


def extend(basis, column):
    reduced = reduce_column(column, basis)
    if not reduced:
        return None
    return {**basis, reduced.bit_length() - 1: reduced}


def separating_alternates(profile, stars):
    cuts = {}
    for star in stars:
        enlarged = extend(cuts, sum(1 << e for e in star))
        if enlarged is not None:
            cuts = enlarged

    def search(v, basis):
        if v == len(stars):
            return []
        for alternate in stars[v]:
            if alternate == profile[v]:
                continue
            enlarged = extend(basis, (1 << alternate) | (1 << profile[v]))
            if enlarged is not None:
                suffix = search(v + 1, enlarged)
                if suffix is not None:
                    return [alternate] + suffix
        return None

    return search(0, cuts)


def colour_orbit_count(edges, stars, designations):
    # A proper colouring on a cell is a permutation of its three index residues.
    # Fix the first cell's permutation to quotient global colour symmetries.
    labels = []
    for star, chosen in zip(stars, designations):
        order = iter((1, 2, 1, 2))
        labels.append({e: 0 if e == chosen else next(order) for e in star})
    constraints = [[] for _ in stars]
    for e, (u, v) in enumerate(edges):
        if u > v:
            u, v = v, u
        constraints[v].append((u, labels[u][e], labels[v][e]))
    perms = tuple(permutations(range(3)))

    def count(assignment):
        site = len(assignment)
        if site == len(stars):
            return 1
        return sum(count(assignment + [perm]) for perm in perms
                   if all(assignment[u][a] != perm[b] for u, a, b in constraints[site]))

    return count([perms[0]])


def check_graph(edges, n):
    stars = star_lists(edges, n)
    profiles = ordinary_profiles(edges, stars)
    assert profiles
    for profile in profiles:
        other = separating_alternates(profile, stars)
        assert other is not None
        assert sum(all(x in (a, b) for x, a, b in zip(test, profile, other))
                   for test in profiles) == 1
    choices = list(product(*stars))
    counts = {choice: sum(all(a != b for a, b in zip(profile, choice))
                          for profile in profiles) % 2 for choice in choices}
    assert sum(counts.values()) >= 2 ** n
    assert any(counts[choice] for choice in product(*(s[1:] for s in stars)))
    checked = choices if n <= 4 else Random(15).sample(choices, 60)
    for choice in checked:
        assert colour_orbit_count(edges, stars, choice) % 2 == counts[choice]
    return len(profiles), sum(counts.values()), len(choices), len(checked)


if __name__ == '__main__':
    print('Ten exact cell counts:', check_cell())
    check_pair_selector()
    graphs = [
        ([(0, 1)] * 5, 2),
        (list(combinations(range(4), 2)) + [(0, 1), (1, 2), (2, 3), (3, 0)], 4),
        (list(combinations(range(6), 2)), 6),
    ]
    for edges, n in graphs:
        print(n, 'sites: profiles, odd tests, all tests, native colour replays',
              check_graph(edges, n))
