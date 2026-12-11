"""Necessary conditions on the coloring supports at a separating pentagon."""

from itertools import combinations

POSITIONS = range(5)
PAIRS = list(combinations(POSITIONS, 2))


def word(pair):
    # Elements 1, 2, 3 of the Klein group under bitwise XOR.
    return [2 if v == pair[0] else 3 if v == pair[1] else 1 for v in POSITIONS]


def vertex_colors(pair):
    v = [0]
    for color in word(pair):
        v.append(v[-1] ^ color)
    assert v.pop() == 0
    return v


def caps():
    """Return the sets of boundary pairs extending over each disk."""
    colors = {p: vertex_colors(p) for p in PAIRS}
    yield {p for p, c in colors.items() if len(set(c)) < 4}
    for i in POSITIONS:
        yield {p for p, c in colors.items()
               if c[i] not in {c[(i + 2) % 5], c[(i + 3) % 5]}}
        yield {p for p, c in colors.items()
               if c[i] != c[(i + 2) % 5]
               and len({c[(i + j) % 5] for j in (0, 2, 3, 4)}) < 4}


def viable(s, tests):
    # Switching the path ending at either singleton moves it to a new position.
    return (all(sum(v in p for p in s) != 1 for v in POSITIONS)
            and all(s & test for test in tests))


def string(s, sign, delta):
    def name(pair):
        return ''.join(sorted(str((sign * x + delta) % 5) for x in pair))
    return ' '.join(sorted(map(name, s)))


def representative(s, t):
    return min(tuple(sorted((string(s, a, b), string(t, a, b)),
                            key=lambda x: (len(x), x)))
               for a in (1, -1) for b in POSITIONS)


def forced_crossing(s, pair):
    """Some two-color paths on four stubs must pair opposite endpoints."""
    for fixed in pair:
        start = sum(pair) - fixed
        outside = [x for x in POSITIONS if x != fixed]
        opposite = outside[(outside.index(start) + 2) % 4]
        options = {sum(p) - fixed for p in s if fixed in p and p != pair}
        if options == {opposite}:
            return True
    return False


def main():
    tests = list(caps())
    possible = [s for n in range(11) for c in combinations(PAIRS, n)
                if viable(s := set(c), tests)]
    disjoint = [(s, t) for s in possible for t in possible if not s & t]
    rows = {representative(s, t) for s, t in disjoint}
    print('supports, ordered disjoint pairs, orbits:',
          len(possible), len(disjoint), len(rows))
    for row in sorted(rows):
        out = []
        for name in row:
            s = {tuple(map(int, p)) for p in name.split()}
            free = {p for p in s if not forced_crossing(s, p)}
            out.append(name + ' [' + (string(free, 1, 0) or '-') + ']')
        print(' / '.join(out))


if __name__ == '__main__':
    main()
