"""Finite stages of the prime-field theorem, with explicit vector sums."""


def test(p, h, marks, steps):
    H = h - 1
    dim = marks + 1 + len(steps) * H
    axes = [tuple(int(i == j) for j in range(dim)) for i in range(dim)]
    y = axes[0]
    B = axes[1:marks + 1]
    zero = (0,) * dim
    E = B + [y]
    fresh = iter(axes[marks + 1:])

    def add(a, b):
        return tuple((x + z) % p for x, z in zip(a, b))

    def minus(a, b):
        return tuple((x - z) % p for x, z in zip(a, b))

    def total(rows):
        result = zero
        for row in rows:
            result = add(result, row)
        return result

    def words(limit, start=0, length=0, mask=0, value=zero):
        # Each reduced word occurs once, in order of increasing atom index.
        yield length, mask, value
        for i in range(start, len(E)):
            new = value
            for copies in range(1, min(p - 1, limit - length) + 1):
                new = add(new, E[i])
                yield from words(limit, i + 1, length + copies, mask | (1 << i), new)

    def covered(z):
        return any(val == z and (size < h or mask >> marks)
                   for size, mask, val in words(h))

    def verify():
        # Intersection of supports over all words of length <= H for each sum.
        required = {}
        shortest = {}
        free = {}
        targets = set(E) | {zero}
        max_t = max(0, (H - 2) // p) if p > 2 else 0
        for size, mask, val in words(H + max_t):
            if size <= H:
                if p > 2 and val in targets:
                    assert size == int(val != zero)
                required[val] = required.get(val, mask) & mask
            if p == 2:
                continue
            low, high = shortest.get(val, (2 * h, 2 * h))
            shortest[val] = min(low, size), min(high, max(low, size))
            cost = size + int(not mask >> marks)  # a zero if necessary
            free[val] = min(free.get(val, 2 * h), cost)

        for i, atom in enumerate(B if p == 2 else E):
            n = add(atom, y)
            for val, mask in required.items():
                if not (mask >> i) & 1:
                    other = required.get(minus(n, val))
                    assert other is None or (other >> i) & 1

        clashes = [0] * (max_t + 1)
        for val, (low, high) in shortest.items():
            for t in range(max_t + 1):
                if low <= H - (p - 1) * t and high <= H + t:
                    assert free.get(minus(y, val), 2 * h) <= H - 1 - t
                    clashes[t] += 1
        return len(required), clashes

    results = []
    for step in steps:
        if step is None:
            z = s = total(B)
            length = h
            if p > 2:
                for size, mask, value in words(H - 1):
                    assert all(mask & (1 << i) or add(z, value) != add(a, y)
                               for i, a in enumerate(E))
        else:
            # Any prescribed admissible old pair may be chosen.
            i, ids = step
            assert p > 2 and len(ids) <= H - 1 and i not in ids
            counts = [ids.count(j) % p for j in range(len(E))]
            moved = [a for a, m in zip(E, counts) if m == p - 1]
            rest = [a for a, m in zip(E, counts) if m < p - 1 for _ in range(m)]
            z = minus(add(E[i], y), total(E[j] for j in ids))
            length, s = H - len(moved), minus(y, total(rest))
            assert z == total([s, E[i]] + moved)
        if covered(z):
            print("covered",p,h,step,[(i,mask) for i,mask,v in words(h) if v==z][:4])
            for i in range(len(E)):
                for j in range(marks+1,len(E)):
                    for k in range(len(E)):
                        for l in range(k+1,len(E)):
                            ids=[j]*(p-1)+[k,l]
                            if i in ids or j==k or j==l:continue
                            if not covered(minus(add(E[i], y), total(E[m] for m in ids))):
                                print('alternative',i, ids)
                                return results
            return results
        entries = [next(fresh) for _ in range(length - 1)]
        E.extend(entries + [minus(s, total(entries))])
        assert len(set(E)) == len(E) and zero not in E and covered(z)
        results.append((length, *verify()))
    return results


if __name__ == "__main__":
    cases = [
        (2, 5, 5, [None]),
        (3, 2, 2, [None]),
        (3, 5, 3, [(0, [1, 2, 3]), (1, [4, 5, 0])]),
        (3, 6, 4, [(0, [1, 1, 2, 3]), (0, [5, 5, 2, 6])]),
        (5, 7, 3, [(0, [1, 2, 2, 2, 3])]),
        (5, 8, 4, [(0, [1, 1, 1, 1, 2, 3])]),
    ]
    for p, h, marks, steps in cases:
        print((p, h), test(p, h, marks, steps))
