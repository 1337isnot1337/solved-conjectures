"""Exact checks of the exterior walk proof for Green 12.

Small examples test identities and normalizations, not the asymptotic claims.
Run with python3 and assertions enabled. Only the standard library is used.
"""

from fractions import Fraction as Q
from itertools import product


def constants():
    p = k = Q(1, 64)
    a = Q(1, 16)
    assert 2 * (1 - p - 6*p*k) >= Q(15, 8)
    assert Q(15, 8) + (1-p)**2/2 > 2 + Q(1, 3)
    assert 2 - a - p*(6 + 4*a + a*a) >= Q(9, 5)
    assert 3 + 3*a + a*a <= Q(13, 4)
    assert 1+(3*a+a*a)*(4+3*a+a*a)+2*k*(2+3*a)**2 <= 2
    assert 1-8*p == Q(7, 8)
    assert Q(8, 5) - Q(13, 2)*p - 1 >= Q(15, 32)
    assert (Q(13, 2)**2)*k == Q(13, 16)**2
    assert 4*Q(3, 8)*Q(15, 32) > Q(13, 16)**2
    assert 1+4*8+2*k*25+3 <= 37
    assert 2-1-11*p >= 0 and 37+14*p <= 38
    assert 14*14*k == Q(7, 4)**2
    assert Q(7, 8)-Q(38, 256)-Q(7, 64) > Q(1, 2)
    assert 4*Q(1, 3) >= 1
    # Puncturing a row and a column.
    assert 12*p/(1-p)**2 + 33*p*(1+k)*k/(2*(1-p)**4) <= Q(1, 5)
    assert 4-2*a+2-5*Q(33, 32) == Q(23, 32)
    assert 4*(Q(4, 5)-Q(1, 2))*Q(23, 32) >= Q(13, 16)**2
    assert 2*(1-p)**2 > Q(33, 32)**2
    assert Q(53, 100)*Q(9, 5)-1 == -Q(23, 500)


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def apply(matrix, vector):
    return [dot(row, vector) for row in matrix]


def walk(matrix, vector):
    for _ in range(3):
        vector = apply(matrix, vector)
    return vector


def check(n, aset, binary):
    """Use ordinary integer adjacency matrices, without any normalization."""
    points = range(n)
    m = len(aset)
    add = (lambda a, b: a ^ b) if binary else (lambda a, b: (a+b) % n)
    sub = (lambda a, b: a ^ b) if binary else (lambda a, b: (a-b) % n)
    one = [1] * m
    f = [int(i in aset) for i in points]
    # Directly count allowed columns. Translate the first row to zero.
    sets = [sum(f[add(i, j)] << j for j in points) for i in points]

    def triple(i, j, k):
        return (sets[i] & sets[j] & sets[k]).bit_count()

    direct = sum(triple(0, b, c)*triple(b, c, d)*triple(c, d, e)
                 * triple(d, e, 0)*triple(e, 0, b)
                 for b, c, d, e in product(points, repeat=4))
    paths = {}
    trimmed = {}
    first = {}
    centered_sum = 0
    for s in points:
        mat = [[f[sub(add(u, v), s)] for v in aset] for u in aset]
        centered_sum += sum((n*entry-m)**2 for row in mat for entry in row)
        starts = [[f[add(v, sub(t, s))] for v in aset] for t in points]
        for i, u in enumerate(aset):
            for j, v in enumerate(aset):
                assert dot(mat[i], mat[j]) == triple(s, u, v)
                assert sum(b[i]*b[j] for b in starts) == (sets[u] & sets[v]).bit_count()
        punctured = [[entry if u != s and v != s else 0
                      for v, entry in zip(aset, row)] for u, row in zip(aset, mat)]
        for t, b in enumerate(starts):
            assert apply(mat, b) == [triple(s, t, u) for u in aset]
            paths[s, t] = walk(mat, b)
            trimmed[s, t] = walk(punctured, b)
            first[s, t] = sum(apply(punctured, b))

    assert centered_sum == n*m**3*(n-m)
    inner = mixed = outer = remaining = 0
    for s in points:
        if not f[s]:
            mat = [[f[sub(add(u, v), s)] for v in aset] for u in aset]
            w = walk(mat, one)
            assert sum(dot(paths[s, t], paths[t, s]) for t in aset) >= dot(w, w)
            # Spectral tangent for the sixth power, with P_s = mat/d.
            d = Q(m*m, n)
            assert dot(w, w) >= 6*d**5 * sum(map(sum, mat)) - 5*m*d**6
        for t in points:
            x, y = paths[s, t], paths[t, s]
            z = dot(x, y)
            z0 = dot(trimmed[s, t], trimmed[t, s])
            assert 0 <= z0 <= z
            remaining += z0
            c = (sets[s] & sets[t]).bit_count()
            assert first[s, t] - first[t, s] == (f[t]-f[s])*c
            if f[s] and f[t]:
                inner += z
            elif f[s] or f[t]:
                mixed += z
            else:
                outer += z
                assert 4*z == sum((a+b)**2 - (a-b)**2 for a, b in zip(x, y))

    assert direct == inner+mixed+outer and inner >= m**5
    assert direct >= remaining + 2*m**5 - m
    r = [Q(n*(sets[0] & sets[h]).bit_count(), m*m) for h in points]
    x = sum((a-1)**2 for a in r)/n
    p, d = Q(m, n), Q(m*m, n)
    scale = Q(n**6, m**15)
    assert scale*inner >= (1/(p*d*d))**2
    assert scale*mixed >= 2/d*(1-p-6*p*x)
    return direct*n


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    constants()
    print("rational constants passed")
    for n, binary in [(n, False) for n in range(2, 8)] + [(4, True), (8, True)]:
        total = count = 0
        # Odd masks enumerate all translates represented by sets containing 0.
        for mask in range(1, 1 << n, 2):
            aset = [i for i in range(n) if mask >> i & 1]
            total += check(n, aset, binary)
            count += 1
        print("xor" if binary else "cyclic", n, "sets", count, "total L", total)


if __name__ == "__main__":
    main()
