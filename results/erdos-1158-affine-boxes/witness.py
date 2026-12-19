"""Check the four-dimensional obstruction in a field of order 4^7."""

from collections import Counter, defaultdict
from itertools import product


def require(test, message):
    if not test:
        raise RuntimeError(message)


def example():
    # A primitive element of GF(2^14) modulo t^14 + t^5 + t^3 + t + 1.
    field = range(4**7)
    order = len(field) - 1
    powers = []
    x = 1
    for _ in range(order):
        powers.append(x)
        x <<= 1
        if x > order:
            x ^= 0x402B
    logs = {u: i for i, u in enumerate(powers)}
    require(x == 1 and len(logs) == order and 0 not in logs, "field cycle")

    def mul(u, v):
        return powers[(logs[u] + logs[v]) % order] if u and v else 0

    fourth = [mul(mul(u, u), mul(u, u)) for u in field]
    base = {u for u in field if fourth[u] == u}
    trace = []
    for u in field:
        s = 0
        for _ in range(7):
            s = fourth[s] ^ u
        trace.append(s)
    require(len(base) == 4 and set(trace) == base, "relative trace")

    def dot(u, v):
        return trace[mul(u, v)]

    f = [mul(u, fourth[u]) for u in field]
    inv = {v: u for u, v in enumerate(f)}
    require(len(inv) == len(field), "fifth power permutation")

    def polar(u, v):
        return f[u] ^ f[v] ^ f[u ^ v]

    # The two coefficient arrays are both inv[row + column].
    # Use Tr_4/2 Tr_K/4 as character, radical k, mixed difference c = 1.
    plane = [u for u in field if trace[u] == 0]
    y = next(u for u in plane if u)
    a = fourth[y] ^ powers[(4**6 * logs[y]) % order]
    require(all(dot(a, v) == trace[polar(y, v)] for v in field), "dual form")
    b = next(v for v in plane if dot(y, v) == 0 and trace[polar(a, v)] == 1)
    z = next(v for v in field if f[v] ^ f[v ^ 1] == polar(a, b))
    coeff = [z ^ a ^ b, z ^ b, z ^ a, z ^ 1]
    row, col = [0, f[coeff[0]] ^ f[coeff[1]]], [f[coeff[0]], f[coeff[2]]]
    require(row[0] != row[1] and col[0] != col[1], "left indices")
    require([inv[col[j] ^ row[i]] for j in range(2) for i in range(2)] == coeff,
            "left rectangle")

    cosets = defaultdict(list)
    for u in field:
        cosets[trace[u], dot(a, u), dot(b, u)].append(u)
    require(len(cosets) == 64 and all(len(v) == 256 for v in cosets.values()),
            "four-dimensional fibers")

    def character(u):
        t = trace[u]
        return 1 if t == mul(t, t) else -1

    squares = defaultdict(list)
    multiplicities = []
    corners = 0
    for (t, p, s), values in cosets.items():
        image = [f[v] for v in values]
        w = sum(map(character, image))
        squares[t].append(w * w)
        if not w:
            continue
        counts = Counter(i ^ j for i in image for j in image if i != j)
        h = max(counts, key=counts.get)
        require(counts[h] > 4, "excess common columns")
        multiplicities.append(counts[h])

        # The left offset is t in position 11, zero elsewhere.
        # Use the relative trace of the product for the right offset.
        last = {}
        for v in image:
            if (v ^ h) not in image:
                continue
            diff = dot(h, v) ^ dot(coeff[0], inv[v] ^ inv[v ^ h])
            if diff in last:
                break
            last[diff] = v
        else:
            raise RuntimeError("no equal offset differences")
        right = [last[diff], v]
        require(h != 0 and right[0] != right[1], "right indices")
        for i, j, k, l in product(range(2), repeat=4):
            left_symbol = inv[row[i] ^ col[j]]
            right_symbol = inv[(h * k) ^ right[l]]
            color = dot(left_symbol, right_symbol) ^ (t * i * j) ^ dot(h * k, right[l])
            scalars = (p * i) ^ (s * j) ^ (diff * k) ^ dot(coeff[0], inv[right[l]])
            require(color == scalars, "not a box")
            corners += 1
    require(all(sorted(squares[t]) == [0] * 15 + [4**6] for t in base),
            "character sums")
    print("Squared character sums by hyperplane: 15 zeros and one 4096 each")
    print("Common-column counts:", sorted(multiplicities), "corners checked:", corners)


if __name__ == "__main__":
    example()
