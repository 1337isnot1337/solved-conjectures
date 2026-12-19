"""Cross-check Dukes 4.1(ii) on unrounded integers and on involutions."""

from collections import Counter


def involutions(n):
    p = list(range(n))

    def visit(rest):
        if not rest:
            yield tuple(p)
            return
        i, *others = rest
        yield from visit(others)
        for k, j in enumerate(others):
            p[i], p[j] = j, i
            yield from visit(others[:k] + others[k + 1 :])
            p[i], p[j] = i, j

    yield from visit(list(range(n)))


def inversions(p):
    return sum(x > y for i, x in enumerate(p) for y in p[i + 1 :])


def rows(limit):
    older = old = [1]
    yield old
    yield old
    for n in range(2, limit + 1):
        result = old + [0] * (n - 1)
        for r in range(2):
            window = 0
            for i in range(r, len(result), 2):
                if 0 <= i - 1 < len(older):
                    window += older[i - 1]
                if 0 <= i - 2 * n + 1 < len(older):
                    window -= older[i - 2 * n + 1]
                result[i] += window
        yield result
        older, old = old, result


def main():
    direct = checked = 0
    preceding = []
    ties = []
    for n, a in enumerate(rows(250)):
        if n <= 13:
            b = Counter(inversions(p) for p in involutions(n))
            if [b[k] for k in range(len(a))] != a or b.total() != sum(a):
                raise ArithmeticError(n)
            direct += b.total()
        for i in range(2, len(a) - 2):
            det = a[i] ** 2 - a[i - 2] * a[i + 2]
            if det < 0:
                raise ArithmeticError((n, i))
            if not det:
                ties.append((n, i))
            checked += 1
        if n == 100:
            cross = 0
            b = preceding + [0] * (n - 1)
            c = [x - y for x, y in zip(a, b)]
            for i in range(2, len(a) - 2):
                cross += 2 * b[i] * c[i] < b[i - 2] * c[i + 2] + b[i + 2] * c[i - 2]
            print("negative cross terms at n = 100", cross)
        preceding = a
    print("involutions through 13", direct)
    print("determinants through 250", checked)
    print("ties", ties)


if __name__ == "__main__":
    main()
