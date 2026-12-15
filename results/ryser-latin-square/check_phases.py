"""Finite checks for the inverse theorem. No external packages."""
from itertools import permutations, product


def require(value):
    if not value:
        raise ArithmeticError("failed identity")


def inverse(word):
    return tuple(-x for x in word[::-1])


def check_intervals():
    count = 0
    for p, q in product(range(7), range(1, 8)):
        c = tuple(range(1, 2*p+1))
        w = tuple(range(2*p+1, 2*(p+q)+1))
        u = (2*(p+q)+1, 2*(p+q)+2)
        word = c + w + u + inverse(w) + inverse(u) + inverse(c)
        for path in (word, inverse(word)):
            first = path[::2]
            second = path[1::2]
            expected = list(range(1, 2*(p+q)+3))
            for names in (first, second):
                require(sorted(map(abs, names)) == expected)
            for i in range(len(path)):
                interval = set()
                for j in range(i+1, len(path)+1):
                    interval.symmetric_difference_update((abs(path[j-1]),))
                    closed = i <= len(c) and i+j == len(path)
                    require((not interval) == closed)
                    if closed:
                        require(path[:i] == inverse(path[j:]))
                    count += 1
    return count


def inner(x, y):
    return sum(a.conjugate()*b for a, b in zip(x, y, strict=True))


def move(p, x):
    return tuple(x[i] for i in p)


def check_covariance():
    # Unnormalised Gaussian integers. All intermediates are exact in binary64.
    # The four W values retain neither, either or both future permutations.
    count = 0
    for g in ((1, 1j, -1-1j), (2-1j, -2j, 3+1j), (1, 1, 1)):
        r = inner(g, g)
        for u, p, q in product(tuple(permutations(range(3))), repeat=3):
            ws = (tuple(range(3)), p, q, move(q, p))
            ug = move(u, g)
            a = inner(g, ug)
            c = sum(inner(move(w, ug), move(u, move(w, g))) for w in ws)

            def trace(x):
                return sum(inner(move(w, x), move(u, move(w, x))) for w in ws)

            h = trace(g) + trace(ug)
            total = 0
            for z in (1, -1, 1j, -1j):
                plus, minus = (tuple(x+b*z*y for x, y in zip(g, ug, strict=True))
                               for b in (1, -1))
                fp, fm = trace(plus), trace(minus)
                pp, pm = inner(plus, plus), inner(minus, minus)
                require(pp+pm == 4*r and fp+fm == 2*h)
                total += z*(2*r*(fp-fm) - (pp-pm)*h)
            require(total == 16*r*c - 8*a.conjugate()*h)
            count += 1
    return count


if __name__ == "__main__":
    print("half-step intervals", check_intervals())
    print("phase-averaged covariances", check_covariance())
