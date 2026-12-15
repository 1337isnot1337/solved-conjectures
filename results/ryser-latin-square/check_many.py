"""Exact small-case checks for the integer reserve and the core counts."""
from itertools import product


def require(test):
    if not test:
        raise ArithmeticError("failed identity")


def check_reserve(k, add, neg):
    # Two spent vertices in each part, every ordered zero-sum labeling.
    count = 0
    for initial in product(range(k), repeat=5):
        total = 0
        for a in initial:
            total = add(total, a)
        values = initial + (neg(total),)
        z = [0]*(3*k)
        coeff = [0]*(k*k)

        def put(a, b, sign):
            coeff[a*k+b] += sign

        put(0, 0, 2)
        a = 0
        for i, b in enumerate(values):
            part = i//2
            z[part*k+b] += 1
            if part == 1:
                put(0, b, 1)
                put(b, 0, -1)
            if part == 2:
                put(0, neg(b), 1)
                put(b, neg(b), -1)
            put(a, b, 1)
            put(add(a, b), 0, -1)
            put(0, b, -1)
            put(b, 0, 1)
            a = add(a, b)
        require(a == 0 and sum(map(abs, coeff)) <= 34)
        for x, y in product(range(k), repeat=2):
            t = 35 - coeff[x*k+y]
            require(t > 0)
            z[x] += t
            z[k+y] += t
            z[2*k+neg(add(x, y))] += t
        require(z == [35*k]*(3*k))
        count += 1
    return count


def check_blocks(k):
    # A cyclic table with class size three. One exceptional vertex per part,
    # including an example with all three exceptional vertices on one cell.
    n = 3*k
    count = 0
    for special in product(range(k), repeat=3):
        label = [v % k for v in range(n)]
        size = [[3]*k for _ in range(3)]
        for p in range(3):
            size[p][special[p]] -= 1
        hits = [[[0]*k for _ in range(k)] for _ in range(3)]
        core = [[0]*k for _ in range(k)]
        for x, y in product(range(n), repeat=2):
            e = (x, y, (-x-y) % n)
            bad = [p for p in range(3) if e[p] == special[p]]
            if not bad:
                core[label[x]][label[y]] += 1
            elif len(bad) == 1:
                p = bad[0]
                hits[p][label[e[(p+1) % 3]]][label[e[(p+2) % 3]]] += 1
        for a, b in product(range(k), repeat=2):
            labels = (a, b, (-a-b) % k)
            for p in range(3):
                i, j = (p+1) % 3, (p+2) % 3
                x, y = labels[i], labels[j]
                require(size[i][x]*size[j][y] - hits[p][x][y] == core[a][b])
            count += 1
    return count


if __name__ == "__main__":
    for k in (2, 3, 4, 5):
        choices = check_reserve(k, lambda a, b: (a+b) % k, lambda a: -a % k)
        print("cyclic", k, "reserves", choices, "blocks", check_blocks(k))
    print("Klein four reserves", check_reserve(4, int.__xor__, lambda x: x))
