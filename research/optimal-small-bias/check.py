"""Exact small tests for the quadratic walk. Use python3 -I -O -B check.py."""

from collections import Counter, defaultdict
from itertools import product
from math import prod


def require(ok, data):
    if not ok:
        raise ArithmeticError(data)


def rank(rows):
    pivots = {}
    for a in rows:
        while a:
            i = a.bit_length()
            if i not in pivots:
                pivots[i] = a
                break
            a ^= pivots[i]
    return len(pivots)


def delays():
    count = 0
    boundary = 0
    # The coefficients here range over all lower bits as well as all last indices.
    for length, s in ((5, 4), (6, 3), (8, 2)):
        for word in product(range(1 << s), repeat=length - 1):
            a = (0,) + word + (0,)
            r = [v.bit_length() for v in a]
            v = sum(max(0, y - x) for x, y in zip(r, r[1:]))
            zeros = r[:-1].count(0)
            d = [t - x for t, x in enumerate(r)]
            suffix = d[:]
            for t in range(length - 1, -1, -1):
                suffix[t] = min(suffix[t], suffix[t + 1])
            good = [t for t in range(length)
                    if suffix[t + 1] > suffix[t] >= 0 and r[t] > 0]
            require(len(good) >= length - v - zeros, (a, suffix))
            boundary += int(min(suffix) < 0)
            # Independently check the indicated minor of the polar form.
            rows = [0] * length
            for t in range(length):
                for lag in range(1, min(s, t) + 1):
                    if a[t] & (1 << (lag - 1)):
                        rows[t] |= 1 << (t - lag)
                        rows[t - lag] |= 1 << t
            cols = sum(1 << d[t] for t in good)
            require(rank(rows[t] & cols for t in good) == len(good), (a, rows))
            count += 1
    return count, boundary


def pieces(p):
    # Edges are numbered 0,...,L-1. A slice (i,j) has states i through j.
    i = 0
    while i + 1 < len(p):
        j = i + 1
        if p[i] or p[j]:
            require(p[j] > p[i], p)
            while j + 1 < len(p) and p[j + 1] >= p[j]:
                j += 1
            require(j + 1 < len(p), p)
            while j + 1 < len(p) and p[j + 1] <= p[j] and p[j] > 0:
                j += 1
        yield i, j
        i = j


def paths():
    # Reduced group sizes deliberately allow a last-index change inside a group.
    sizes = (0, 1, 2, 2)
    g = tuple([0] + [j for j, k in enumerate(sizes) for _ in range(k)])
    length = 6
    seen = set()
    options = defaultdict(Counter)
    count = valleys = 0
    for middle in product(range(len(g)), repeat=length - 1):
        r = (0,) + middle + (0,)
        p = tuple(g[x] for x in r)
        letters = [range(1, len(sizes)) if r[t] == r[t + 1]
                   else (max(p[t], p[t + 1]),) for t in range(length)]
        for word in product(*letters):
            vtot = 0
            for i, j in pieces(p):
                if p[i] == p[j] == 0 and i + 1 == j:
                    continue
                rr, pp, cc = r[i:j + 1], p[i:j + 1], word[i:j]
                vtot += rr[0] - rr[-1]
                valleys += int(pp[-1] > 0)
                if (rr, cc) in seen:
                    continue
                seen.add((rr, cc))
                peak = max(pp)
                gaps = Counter()
                used = set()
                for left, c in enumerate(cc):
                    if c != max(pp[left], pp[left + 1]) or pp[left + 1] != c:
                        continue
                    for right in range(left + 1, len(cc)):
                        if pp[right] != c:
                            break
                        if cc[right] == c:
                            gaps[c] += 1
                            pay = {a for a in range(left + 1, right) if cc[a] > c}
                            require(not (pay & used), (pp, cc))
                            require(all(cc[a] > max(pp[a], pp[a + 1]) for a in pay),
                                    (pp, cc))
                            used |= pay
                            break
                require(gaps[peak] >= 1, (pp, cc, gaps))
                gaps[peak] -= 1
                inc = sum(max(0, b - a) for a, b in zip(rr, rr[1:]))
                ceiling = sum(sizes[:peak + 1]) + sum(sizes[c] * n
                                                       for c, n in gaps.items())
                require(inc + rr[0] - rr[-1] <= ceiling, (rr, cc, gaps))
                key = (rr[0], pp, cc)
                options[key][prod(sizes[c] ** (3 + gaps[c])
                                  for c in range(1, peak + 1))] += 1
            require(vtot == 0, (word, r))
            count += 1
    for key, bounds in options.items():
        require(len(bounds) == 1 and bounds.total() <= min(bounds), (key, bounds))
    return count, len(seen), valleys


def schedules():
    gaps = words = 0
    for power in (1, 2, 4):
        for h in (5, 9, 17, 33):
            k = [0] + [i ** power for i in range(1, h + 1)]
            # Small toy costs for testing the overshoot and insertion rules.
            b = [x - x // 8 for x in k]
            s = [sum(k[:i + 1]) for i in range(h + 1)]
            d = [s[i] + i for i in range(h + 1)]
            w = []
            for i in range(h, 0, -1):
                old, w, total = w, [i], 0
                for j in old:
                    w.append(j)
                    total += b[j]
                    if total >= d[i]:
                        w.append(i)
                        total = 0
            require(len(w) <= 2 * s[-1] ** 2, len(w))
            for i in range(1, h + 1):
                total, started = 0, False
                for letter in w:
                    if letter == i:
                        if started:
                            require(total >= d[i], (i, total, d[i]))
                            gaps += 1
                        started, total = True, 0
                    elif letter > i:
                        total += b[letter]
                for clip in (1, k[i], 2 * k[i], d[i]):
                    clipped = sum(min(clip, b[j]) for j in w if j > i)
                    require(clipped <= w.count(i) * (d[i] + clip), (w, i, clip))
            words += 1
    return words, gaps


if __name__ == "__main__":
    print("frequency paths, including left boundary", *delays())
    print("admissible colored paths, distinct pieces, internal endpoints", *paths())
    print("toy schedules, separated gaps", *schedules())
