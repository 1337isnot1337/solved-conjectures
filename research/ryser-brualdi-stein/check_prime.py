"""Finite controls for ODD-PRIME.md. All arithmetic is over prime fields."""

from itertools import product
from random import Random


def close_walk(p, a, b, u):
    # Use the prescribed positive first sign. Check every returned triple.
    mu = pow(u, -1, p)
    if u not in {1, p-1}:
        eps = next(t for t in (1, -1) if (t*b+a) % p and (t*b+mu*a) % p)
        y = (a+eps*b)*pow(mu-1, -1, p) % p
    elif b in (a, p-a):
        mu, eps = 1, 1 if a+b == p else -1
        y = next(t for t in (1, 2) if (t+a) % p)
    else:
        mu, eps, y = -1, 1, -(a+b)*pow(2, -1, p) % p
    assert y and (y+a) % p and (y+a+eps*b-mu*y) % p == 0
    assert mu*u % p in (1, p-1)
    return y, eps


def join(circles, third):
    pair = {}
    for circle in circles:
        for a, b in zip(circle[::2], circle[1::2]):
            pair[a], pair[b] = b, a
    while True:
        seen = {}
        for w in pair:
            if w not in seen:
                x = w
                while x not in seen:
                    seen[x] = seen[pair[x]] = w
                    x = third[pair[x]]
                assert x == w
        if len(set(seen.values())) == 1:
            return pair
        a, b = next((x, y) for c in circles for x, y in zip(c, c[1:])
                    if seen[x] != seen[y])
        i, j = pair[a], pair[b]
        pair[a], pair[b], pair[i], pair[j] = b, a, j, i


def slopes(p, circles, third, coeff):
    pair = join(circles, third)
    weight, products = {}, []
    for c in circles:
        u = [1]
        for v in c:
            a, b, f = coeff[v]
            u.append(-u[-1]*a*pow(b, -1, p) % p)
            weight[v] = -f*pow(u[-1]*b, -1, p) % p
        products.append(u)
    z = {}
    x, step = circles[0][0], 1
    while x not in z:
        y = third[x]
        z[x] = z[y] = step
        x = pair[y]
        step = weight[y]*step*pow(weight[x], -1, p) % p
    assert x == circles[0][0] and len(z) == len(pair)

    answer = {}
    for c, u in zip(circles, products):
        b = [weight[v]*z[v] % p for v in c]
        j = c.index(pair[c[0]])
        start, last = close_walk(p, b[0], b[j], u[-1])
        signs = {0: 1, j: last}

        def nested(i, end, value):
            assert value
            if i == end:
                return
            mate = c.index(pair[c[i]])
            assert i < mate < end and b[i] == b[mate]
            signs[i] = 1 if (value+b[i]) % p else -1
            signs[mate] = -signs[i]
            nested(i+1, mate, (value+signs[i]*b[i]) % p)
            nested(mate+1, end, value)

        nested(1, j, (start+b[0]) % p)
        nested(j+1, len(c), (start+b[0]+last*b[j]) % p)
        y = start
        for i, v in enumerate(c):
            nxt = (y+signs[i]*b[i]) % p
            answer[v] = (y*u[i] % p, nxt*u[i+1] % p, signs[i]*z[v] % p)
            y = nxt
        for i, v in enumerate(c):
            assert (answer[v][0]**2-answer[c[i-1]][1]**2) % p == 0
    for x, triple in answer.items():
        assert all(triple) and sum(a*d for a, d in zip(coeff[x], triple)) % p == 0
        assert (triple[2]**2-answer[third[x]][2]**2) % p == 0


def test_slopes(p, rng):
    count = 0
    for sizes in ((4,), (6, 4), (6, 8, 10), (4,)*8):
        circles = [list(range(sum(sizes[:i]), sum(sizes[:i+1])))
                   for i in range(len(sizes))]
        for _ in range(60):
            third = {}
            # An edge to the next circle guarantees connectedness.
            for i, c in enumerate(circles):
                a, b = c[0], circles[i-1][-1]
                third[a], third[b] = b, a
            rest = [v for c in circles for v in c if v not in third]
            rng.shuffle(rest)
            for a, b in zip(rest[::2], rest[1::2]):
                third[a], third[b] = b, a
            coeff = {x: [rng.randrange(1, p) for i in range(3)] for x in third}
            slopes(p, circles, third, coeff)
            count += 1
    return count


def count_order_two(p, coeff, target):
    # Direct enumeration of the edge values in K4. One red vertex and three
    # blue vertices. A line has one endpoint at each incident block.
    edges = [(0, 1), (0, 2), (0, 3), (2, 3), (1, 3), (1, 2)]
    incident = [[i for i, e in enumerate(edges) if v in e] for v in range(4)]
    sides = {(v, i): coeff[v][j] for v in range(4)
             for j, i in enumerate(incident[v])}
    # At a blue vertex choose the selected singleton for p=3. For p=5,7
    # use the symmetric half interval along the supplied local direction.
    s = (p-1)//2
    mid = (s-1)*pow(2, -1, p) % p
    interval = {(i-mid) % p for i in range(s)}
    centers = [dict() for _ in edges]
    # All coefficients are signed unit gains times the inverse direction.
    for i, (a, b) in enumerate(edges):
        for x in range(p):
            for y in range(p):
                left, right = (x, y)
                occupied = []
                for v, value in ((a, left), (b, right)):
                    param = interval if v else set(range(p))-interval
                    d = (1, 1, -2)[i % 3]*pow(sides[v, i], -1, p) % p
                    occupied.append({(value+d*t) % p for t in param})
                if occupied[0].isdisjoint(occupied[1]):
                    centers[i].setdefault(x, []).append(y)
    # Enumerate the first endpoint in each edge and all legal opposite ends.
    ans = 0
    for x in product(range(p), repeat=6):
        if (sum(sides[0, i]*x[i] for i in incident[0])-target[0]) % p:
            continue
        for y in product(*(centers[i][x[i]] for i in (3, 4, 5))):
            alt = x[:3]+y
            if all((sum(sides[v, i]*(x[i] if edges[i][0] == v else alt[i])
                        for i in incident[v])-target[v]) % p == 0
                   for v in (1, 2, 3)):
                ans += 1
    return ans


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions for these checks.")
    rng = Random(2443)
    for p in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
        for u, a, b in product(range(1, p), repeat=3):
            close_walk(p, a, b, u)
        print("p =", p, "checked all closures and", test_slopes(p, rng), "graphs")
    # Opposite signs down every column give one left dependency.
    signed = [[1, 1, 1], [-1, 1, 1], [-1, 1, -1], [-1, -1, -1]]
    for p in (3, 5, 7):
        counts = [count_order_two(p, data, (h, 0, 0, 0))
                  for data, h in (([[1]*3]*4, 1), (signed, 0), (signed, p-1))]
        assert counts[0] == 8*p**2
        assert counts[1] == 2*p**3 and counts[2] >= 2*p**3
        print("p =", p, "order-two selections", counts)
