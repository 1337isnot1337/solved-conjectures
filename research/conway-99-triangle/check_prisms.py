"""Exact support test for recovering up to five missing prism coordinates.

Run with plain Python 3. No input, external packages, solver or random choices.
"""
from itertools import combinations, combinations_with_replacement, product


def triples(total):
    for a in range(total + 1):
        for b in range(total - a + 1):
            yield (a, b, total - a - b)


def norm(row):
    return sum(x*x for x in row)


def check_signs():
    # 15 times each nonzero absolute coefficient. Flip and order the axes.
    passed = []
    for r in range(1, 6):
        for k in combinations_with_replacement(range(1, 16), r):
            if norm(k) != 225:
                continue
            # Normalize the putative new sign to +1 separately at each point.
            rows = [s for s in product((-1, 1), repeat=r)
                    if sum(a*b for a, b in zip(k, s)) == 15]
            if rows and all({s[i]*s[j] for s in rows} == {-1, 1}
                            for i, j in combinations(range(r), 2)):
                passed.append(k)
    if passed != [(15,)]:
        raise ValueError(passed)


def unsigned_profiles(d):
    # Choose the other prisms in lexicographic order. The column totals
    # then give the first row. The two colors other than 0 can be exchanged.
    totals = (8 + 2*d, 4*d - 4, 4*d - 4)
    for rest in combinations_with_replacement(triples(10), d-1):
        head = tuple(t - sum(r[b] for r in rest) for b, t in enumerate(totals))
        if min(head) < 0 or head[1] < head[2]:
            continue
        n = (head,) + rest
        if sum(map(norm, n)) == 64 + 36*d:
            yield n


def signed_rows(row):
    # Two triples of sum five, with prescribed sum and unknown difference.
    for p in triples(5):
        if all(a <= b for a, b in zip(p, row)):
            yield tuple(2*a - b for a, b in zip(p, row))


def screen(d):
    pairs = list(combinations(range(d), 2))
    colors = [c for c in product(range(3), repeat=d)
              if all(c.count(b) <= 2 for b in range(3))]
    signs = [(1,) + s for s in product((-1, 1), repeat=d-1)]
    raw = unsigned = signed = covered = 0
    passed = []
    for n in unsigned_profiles(d):
        raw += 1
        words = []
        for c in colors:
            x = sum(r[b] for r, b in zip(n, c)) + 2*c.count(0) - 4*(d-1)
            if x in (0, 12):
                words.append((c, x//12))
        if any(len({(c[i], c[j]) for c, _ in words}) != 9 for i, j in pairs):
            continue
        unsigned += 1
        for rest in product(*(signed_rows(row) for row in n[1:])):
            m = (n[0],) + rest
            if sum(map(norm, m)) != 100:
                continue
            signed += 1
            seen = set()
            supply = [[0]*3 for _ in range(d)]
            for c, z in words:
                row = tuple(r[b] for r, b in zip(m, c))
                for s in signs:
                    if sum(x*y for x, y in zip(row, s)) != 10*z:
                        continue
                    seen.update((i, j, c[i], c[j], s[i]*s[j]) for i, j in pairs)
                    if z:
                        for j, b in enumerate(c):
                            supply[j][b] += 1
            if len(seen) != 18*len(pairs):
                continue
            covered += 1
            # Any repeated color gives at most two copies per normalized
            # signed word. Repetition is automatic for at least four prisms.
            if d >= 4 and any(supply[j][b] < n[j][b]
                              for j in range(d) for b in range(3)):
                continue
            passed.append((n, m))
    identity = (((10, 0, 0),) + ((2, 4, 4),)*(d-1),
                ((10, 0, 0),) + ((0, 0, 0),)*(d-1))
    if passed != [identity]:
        raise ValueError((d, passed))
    print(d, raw, unsigned, signed, covered, len(passed), flush=True)


if __name__ == "__main__":
    check_signs()
    print("d raw unsigned signed covered passed")
    for size in range(1, 6):
        screen(size)
