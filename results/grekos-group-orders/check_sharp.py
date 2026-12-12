"""Finite stages of the common-term construction, using explicit vector sums."""

from itertools import combinations_with_replacement


def test(p, h, marks):
    H = h - 1
    dim = marks + 1 + 2 * H
    axes = [tuple(int(i == j) for j in range(dim)) for i in range(dim)]
    y = axes[0]
    B = axes[1:marks + 1]
    zero = (0,) * dim
    E = B + [y]
    fresh = iter(axes[marks + 1:])

    def total(rows):
        return tuple(sum(col) % p for col in zip(zero, *rows))

    def minus(a, b):
        return tuple((x - z) % p for x, z in zip(a, b))

    def words(size):
        for ids in combinations_with_replacement(range(len(E)), size):
            yield ids, total(E[i] for i in ids)

    def covered(z):
        return any(value == z and (size < h or ids[-1] >= marks)
                   for size in range(h + 1) for ids, value in words(size))

    def stage(z):
        assert not covered(z)
        demands = {(i, value) for size in range(H) for ids, value in words(size)
                   for i, b in enumerate(B)
                   if i not in ids and total([b, y]) == total([z, value])}
        if demands:
            i, _ = min(demands)
            length, s = H, minus(z, B[i])
        else:
            length, s = h, z
        entries = [next(fresh) for _ in range(length - 1)]
        E.extend(entries + [minus(s, total(entries))])
        assert len(set(E)) == len(E) and zero not in E and covered(z)
        return length

    def verify():
        reachable = [set() for _ in B]
        signatures = {}
        clashes = set()
        with_free = set()
        for size in range(H + 1):
            for ids, value in words(size):
                for i in range(marks):
                    if i not in ids:
                        reachable[i].add(value)
                if size < H:
                    if size < H - 1 or ids[-1] >= marks:
                        with_free.add(value)
                    if not any(value[marks + 1:]):
                        assert all(ids.count(i) % p == 0
                                   for i in range(marks + 1, len(E)))
                counts = tuple(ids.count(i) % p for i in range(marks))
                first_size, first_counts = signatures.setdefault(value, (size, counts))
                if counts != first_counts:
                    assert first_size == size == H
                    clashes.add(value)
        assert all(minus(y, c) in with_free for c in clashes)
        for b, sums in zip(B, reachable):
            n = total([b, y])
            assert not any(minus(n, a) in sums for a in sums)
        return len(clashes)

    if p == 2:
        assert stage(total(B)) == h
        return [verify()]

    # A forced extension with an old all-mark word of the same length.
    assert p == h - 2 and marks == 3
    assert stage(total([B[0]] + [B[1]] * (p - 1) + [B[2]] * 2)) == H
    first = verify()
    assert first > 0
    if p == 3:
        x1, x2, x3, x4 = E[-4:]
        c = total([x1, x2, B[1], B[2]])
        assert c == total([x3, x3, x4, x4])
        assert total([y, x3, x4]) == minus(y, c)
        # A remainder after p-1 copies, and the two-copy alternative.
        assert covered(minus(total([B[0], y]), total([B[1], B[1], x1])))
        assert covered(minus(total([B[0], y]), total([y, y, B[1]])))
        assert stage(minus(total([B[1], y]), total([x1, x2, B[0]]))) == H
        return [first, verify()]
    return [first]


if __name__ == "__main__":
    for params in [(2, 5, 5), (3, 5, 3), (5, 7, 3)]:
        print(params, "values with a mark discrepancy:", test(*params))
