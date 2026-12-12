"""Finite cyclic words and path choices for MIXED-LENGTH-SUBDIVISIONS.md."""

from itertools import combinations

# A path is listed from its tap to its incidence with the witness.
# Each tap has a length-four route, counting the two external edges.
# The first two taps can use a different pair of routes simultaneously.
ROUTES = {
    ".WW...W": ((0, 1, 2), (3, 2, 1), (4, 5, 6), (0, 1), (3, 4, 5, 6)),
    ".WW..WW": ((0, 1, 2), (3, 2, 1), (4, 5, 6), (0, 1), (3, 4, 5, 6)),
    ".WW..W..": ((0, 1, 2), (3, 2, 1), (7, 6, 5), (0, 1, 2), (3, 4, 5)),
}


def check_routes():
    for pattern, (a, b, c, x, y) in ROUTES.items():
        assert len({a[0], b[0], c[0]}) == 3
        assert (a[0], b[0]) == (x[0], y[0])
        for route in a, b, c, x, y:
            assert pattern[route[0]] == "." and pattern[route[-1]] == "W"
            assert len(route) == len(set(route))
            assert all(abs(i - j) == 1 for i, j in zip(route, route[1:]))
        assert len(a) == len(b) == len(c) == 3
        for first, second in (a, c), (b, c), (x, y):
            assert set(first).isdisjoint(second)
            assert len(first) + len(second) + 2 == 8


def legal_words(r):
    # Fix a witness attachment at 0, then allow every later legal choice.
    def extend(chosen):
        if len(chosen) >= 2:
            yield "".join("W" if i in chosen else "." for i in range(r))
        for j in range(chosen[-1] + 1, r):
            if all((d + 2) & (d + 1) for i in chosen for d in (j - i, r - j + i)):
                yield from extend(chosen + [j])

    yield from extend([0])


def triple_masks(r):
    # Choose all unused positions, and start at every possible first triple.
    for holes in combinations(range(r), r % 3):
        for start in range(r):
            i = 0
            mask = 0
            while i < r:
                if (start + i) % r in holes:
                    i += 1
                elif i + 3 <= r and all((start + i + j) % r not in holes for j in (1, 2)):
                    mask |= (1 << ((start + i) % r)) | (1 << ((start + i + 2) % r))
                    i += 3
                else:
                    break
            if i == r:
                yield mask


def check_cycles():
    print("r  words  routed  max-cost")
    for r in range(3, 27):
        k = r // 3
        if r & (r - 1) == 0 or 9 * r <= 29 * k:
            continue
        layouts = set(triple_masks(r))
        assert all(x.bit_count() == 2 * k for x in layouts)
        total = routed = worst = 0
        for word in legal_words(r):
            total += 1
            if any(len(p) <= r and 3 + (r - len(p)) // 3 > k
                   and (p in word * 2 or p[::-1] in word * 2) for p in ROUTES):
                routed += 1
                continue
            marked = sum(1 << i for i in range(r) if word[i] == "W")
            cost = min((marked & x).bit_count() for x in layouts)
            assert 9 * r - 29 * k <= 6 * (3 - cost), (r, word, cost)
            worst = max(worst, cost)
        print(r, total, routed, worst)


if __name__ == "__main__":
    check_routes()
    check_cycles()
