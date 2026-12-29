#!/usr/bin/env python3
"""Exact controls and finite correction test for matrix-cusp-completion.md.

The test accepts periodic rational residue data. The quadratic controls check
their source isometries and cyclicity; the degree-ten source reuses its earlier
verification. Passing arbitrary residue data does not prove a Salem claim.
Uses the existing exact PSD and inertia routines, with standard library only.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from time import perf_counter

from verify_periodic_cusp_completion import determinant, integer, matmul, psd, transpose
from verify_tensor_geometry import signature


def matrix(a):
    return tuple(tuple(F(x) for x in row) for row in a)


def scalar_matrix(value, size):
    return tuple(tuple(F(value) if i == j else F(0) for j in range(size))
                 for i in range(size))


def add(a, b):
    return tuple(tuple(x + y for x, y in zip(ar, br)) for ar, br in zip(a, b))


def subtract(a, b):
    return tuple(tuple(x - y for x, y in zip(ar, br)) for ar, br in zip(a, b))


def scale(value, a):
    return tuple(tuple(value * x for x in row) for row in a)


def laplacian(sequence):
    n = len(sequence)
    return tuple(subtract(subtract(scale(2, sequence[j]), sequence[(j-1) % n]),
                          sequence[(j+1) % n]) for j in range(n))


def block_circulant(sequence):
    n, k = len(sequence), len(sequence[0])
    return [[sequence[(j-i) % n][a][b]
             for j in range(n) for b in range(k)]
            for i in range(n) for a in range(k)]


@dataclass(frozen=True)
class Correction:
    accepted: bool
    reason: str
    b: tuple = ()
    g: tuple = ()
    inertia: tuple = ()


def complete_matrix(residues, f0, displacement, negative_index):
    """Decide a frame correction; a scalar displacement denotes that times I.

    D=I-displacement must be PSD with every diagonal entry below 1/4.
    Supply a residue period at least two, doubling period one if necessary.
    """
    f0 = matrix(f0)
    r = tuple(matrix([[F(x) % 1 for x in row] for row in a]) for a in residues)
    n, k = len(r), len(f0)
    s = (matrix(displacement) if isinstance(displacement, (list, tuple))
         else scalar_matrix(F(displacement), k))
    assert n >= 2 and k > 0 and 0 <= negative_index <= k
    assert all(len(row) == k for a in (f0, s) + r for row in a)
    assert all(len(a) == k and a == matrix(transpose(a)) for a in (f0, s) + r)
    assert all(r[j] == r[-j % n] for j in range(n))
    d = subtract(scalar_matrix(1, k), s)
    if not psd(d) or any(d[a][a] >= F(1, 4) for a in range(k)):
        raise ValueError("Unique correction requires D PSD and D_aa < 1/4")
    zero = scalar_matrix(0, k)
    assert r[0] == zero and r[1] == matrix([[x % 1 for x in row] for row in s])
    lr = laplacian(r)
    # Exact nearest-integer residual; either tie violates a squared bound.
    b = tuple(matrix([[x - (x+F(1, 2)) // 1 for x in row] for row in a])
              for a in lr)
    if any(a[i][j]**2 > 4*d[i][i]*d[j][j]
           for a in b for i in range(k) for j in range(k)):
        return Correction(False, "entry bound", b)
    assert b[0] == scale(2, d)
    total = tuple(tuple(sum(a[i][j] for a in b) for j in range(k))
                  for i in range(k))
    if total != zero:
        return Correction(False, "zero Fourier mode", b)
    if not psd(block_circulant(b)):
        return Correction(False, "block positivity", b)
    kernel = tuple(F(-j*(n-j), 2*n) for j in range(n))
    g = tuple(tuple(tuple(sum(kernel[(j-t) % n]*b[t][a][v] for t in range(n))
                          for v in range(k)) for a in range(k)) for j in range(n))
    assert laplacian(g) == b and psd(block_circulant(g))
    assert all(sum(a[i][j] for a in g) == 0 for i in range(k) for j in range(k))
    assert subtract(g[0], g[1]) == d
    z = tuple(subtract(b[j], lr[j]) for j in range(n))
    assert z[0] == scale(2, add(d, r[1]))
    assert all(integer(x/2) for row in z[0] for x in row)
    assert all(integer(x) for a in z for row in a for x in row)
    assert all(integer(sum(j*z[j][a][v] for j in range(n))/n)
               for a in range(k) for v in range(k))
    assert all(integer(x) for j in range(n)
               for row in subtract(subtract(g[j], g[0]), r[j]) for x in row)
    inertia = signature(add(f0, g[0]))
    if inertia[0] != k-negative_index:
        return Correction(False, "signature", b, g, inertia)
    return Correction(True, "accepted", b, g, inertia)


def quadratic_sequence(trace, count, displacement=F(4, 5)):
    values = [F(2), F(trace)]
    while len(values) < count:
        values.append(trace*values[-1]-values[-2])
    return tuple(-F(displacement, trace-2)*x for x in values[:count])


def quadratic_source(trace, displacement=F(4, 5)):
    values = quadratic_sequence(trace, 2, displacement)
    c = [[0, -1], [1, trace]]
    j = [[values[0], values[1]], [values[1], values[0]]]
    assert trace >= 3 and determinant(c) == 1
    assert matmul(matmul(transpose(c), j), c) == j
    assert signature(j) == (1, 1, 0)
    assert values[0]-values[1] == displacement
    # v=(1,0) and Cv=(0,1) span this noncyclotomic quadratic source.
    return c, j


def scalar_residues(values, period):
    return tuple((((values[0]-values[j]) % 1,),) for j in range(period))


def check_general_displacements():
    """Actual sources for unequal, coupled, singular and zero corrections."""
    for label, d in (
            ("unequal", matrix([[F(1, 25), 0], [0, F(2, 25)]])),
            ("coupled", matrix([[F(2, 25), F(1, 25)], [F(1, 25), F(2, 25)]])),
            ("singular", matrix([[0, 0], [0, F(1, 25)]])),
            ("zero", scalar_matrix(0, 2))):
        s = subtract(scalar_matrix(1, 2), d)
        # Two quadratic copies, with a genuinely matrix-valued invariant form.
        trace = 23
        values = quadratic_sequence(trace, 24, F(1))
        moments = tuple(scale(x, s) for x in values)
        c = [[0, 0, -1, 0], [0, 0, 0, -1],
             [1, 0, trace, 0], [0, 1, 0, trace]]
        j = [[moments[0 if i//2 == k//2 else 1][i % 2][k % 2]
              for k in range(4)] for i in range(4)]
        v = [[1, 0], [0, 1], [0, 0], [0, 0]]
        cv = matmul(c, v)
        assert matmul(matmul(transpose(c), j), c) == j
        assert signature(j) == (2, 2, 0) and determinant(c) == 1
        assert determinant([v[i]+cv[i] for i in range(4)]) != 0
        assert subtract(moments[0], moments[1]) == s
        r = (scalar_matrix(0, 2), subtract(moments[0], moments[1]))
        result = complete_matrix(r, moments[0], s, 2)
        assert result.accepted and result.inertia == (0, 2, 0)
        assert result.g == (scale(F(1, 2), d), scale(F(-1, 2), d))
        for t in range(24):
            completed = add(subtract(moments[t], moments[0]),
                            subtract(result.g[t % 2], result.g[0]))
            assert all(integer(x) for row in completed for x in row)
        if label == "coupled":
            canonical_r = tuple(matrix([[x % 1 for x in row] for row in a]) for a in r)
            z0 = subtract(result.b[0], laplacian(canonical_r)[0])
            assert z0 == matrix([[2, 2], [2, 2]])  # Not necessarily 2I.
        print(label, "matrix displacement passed")
    # An off-diagonal bound must use both diagonal allowances, not their max.
    s = matrix([[F(4, 5), 0], [0, F(99, 100)]])
    r = (scalar_matrix(0, 2), s,
         matrix([[F(3, 5), F(9, 10)], [F(9, 10), F(49, 50)]]), s)
    assert complete_matrix(r, scalar_matrix(-1, 2), s, 2).reason == "entry bound"
    # These inputs fail the theorem's hypotheses, before any completion test.
    for invalid in (matrix([[F(3, 4), 0], [0, 1]]),
                    matrix([[F(9, 10), F(-1, 5)], [F(-1, 5), F(9, 10)]])):
        try:
            complete_matrix((scalar_matrix(0, 2), invalid), scalar_matrix(-1, 2),
                            invalid, 2)
        except ValueError:
            pass
        else:
            raise AssertionError("invalid correction allowance accepted")


def check_single_copy_frame():
    """Canonical quartic Salem source; only starting-frame hypotheses tested."""
    # p(y)=y^2-y-3. In the basis 1,lambda its displacement form is
    # [[8,-9],[-9,15]], and its halfspace form is [[2,-12],[-12,-6]].
    f0, f1 = matrix([[2, -12], [-12, -6]]), matrix([[-6, -3], [-3, -21]])
    c = [[0, 0, -1, 0], [0, 0, 0, -1], [1, 0, 0, 3], [0, 1, 1, 1]]
    j = [[(f0 if i//2 == k//2 else f1)[i % 2][k % 2]
          for k in range(4)] for i in range(4)]
    assert matmul(matmul(transpose(c), j), c) == j
    assert signature(j) == (3, 1, 0)
    for t in (-2, -1, 0, 1, 2):
        assert determinant([[(t if i == k else 0)-c[i][k] for k in range(4)]
                            for i in range(4)]) == t**4-t**3-t**2-t+1
    # Rational diagonalization and two different rational scaling factors.
    change = [[F(1, 3), F(9, 20)], [0, F(2, 5)]]
    v = change + [[F(0), F(0)], [F(0), F(0)]]
    cv = matmul(c, v)
    assert determinant([v[i]+cv[i] for i in range(4)]) != 0
    orbit, moments = v, []
    for _ in range(8):
        moments.append(matrix(matmul(matmul(transpose(v), j), orbit)))
        orbit = matmul(c, orbit)
    assert all(a == matrix(transpose(a)) for a in moments)
    s = subtract(moments[0], moments[1])
    assert s == matrix([[F(8, 9), 0], [0, F(39, 50)]])
    d = subtract(scalar_matrix(1, 2), s)
    assert psd(d) and all(0 < d[i][i] < F(1, 4) for i in range(2))
    print("single-copy quartic starting frame passed; completion not asserted")


def run_checks():
    start = perf_counter()
    # Two distinct auxiliary periods and the degenerate fixed-space boundary.
    for trace, period, expected in ((5, 4, (0, 1, 0)), (18, 2, (0, 0, 1))):
        quadratic_source(trace)
        values = quadratic_sequence(trace, 24)
        result = complete_matrix(scalar_residues(values, period), ((values[0],),),
                                 F(4, 5), 1)
        assert result.accepted and result.inertia == expected
        assert all(integer(values[j]-values[0] + result.g[j % period][0][0]
                           - result.g[0][0][0]) for j in range(len(values)))
        print("quadratic trace", trace, "auxiliary period", period,
              "A0 inertia", result.inertia)
    # The previously checked degree-ten Salem orbit is a strict acceptance.
    values = tuple(F(-x, 5) for x in (28, 32, 38, 47, 58, 72, 93, 122, 163, 217))
    result = complete_matrix(scalar_residues(values, 2), ((values[0],),), F(4, 5), 1)
    assert result.accepted and result.inertia == (0, 1, 0)
    assert result.g == (((F(1, 10),),), ((F(-1, 10),),))
    assert values[0] + result.g[0][0][0] == F(-11, 2)
    # A rational Hadamard change genuinely couples four source channels.
    h = [[1, 1, 1, 1], [1, -1, 1, -1], [1, 1, -1, -1], [1, -1, -1, 1]]
    q = [[F(x, 2) for x in row] for row in h]
    assert matmul(transpose(q), q) == [list(row) for row in scalar_matrix(1, 4)]
    source = [quadratic_sequence(a, 24) for a in (3, 8, 13, 18)]
    blocks = [quadratic_source(a) for a in (3, 8, 13, 18)]
    c_source = [[blocks[i//2][0][i % 2][j % 2] if i//2 == j//2 else F(0)
                 for j in range(8)] for i in range(8)]
    j_source = [[blocks[i//2][1][i % 2][j % 2] if i//2 == j//2 else F(0)
                 for j in range(8)] for i in range(8)]
    v_source = [[q[i//2][j] if i % 2 == 0 else F(0) for j in range(4)]
                for i in range(8)]
    cv = matmul(c_source, v_source)
    assert determinant([v_source[i]+cv[i] for i in range(8)]) != 0
    assert signature(j_source) == (4, 4, 0)
    moments = []
    for j in range(24):
        diagonal = [[source[i][j] if i == k else F(0) for k in range(4)]
                    for i in range(4)]
        moments.append(matrix(matmul(matmul(transpose(q), diagonal), q)))
    assert matrix(matmul(matmul(transpose(v_source), j_source), v_source)) == moments[0]
    assert subtract(moments[0], moments[1]) == scalar_matrix(F(4, 5), 4)
    assert any(moments[0][i][j] for i in range(4) for j in range(4) if i != j)
    r = tuple(subtract(moments[0], moments[j]) for j in range(2))
    result = complete_matrix(r, moments[0], F(4, 5), 4)
    assert result.accepted and result.inertia == (0, 3, 1)
    for j in range(24):
        completed = add(subtract(moments[j], moments[0]),
                        subtract(result.g[j % 2], result.g[0]))
        assert all(integer(x) for row in completed for x in row)
        if j == 0:
            assert completed == scalar_matrix(0, 4)
        if j == 1:
            assert completed == scalar_matrix(-1, 4)
    print("coupled four-channel boundary passed; A0 inertia", result.inertia)
    # Distinct rejecting gates; these are residue tests, not Salem examples.
    bad_entry = complete_matrix(tuple(((x,),) for x in (0, F(4, 5), F(1, 10), F(4, 5))),
                                ((-1,),), F(4, 5), 1)
    assert bad_entry.reason == "entry bound"
    bad_sum = complete_matrix(tuple(((x,),) for x in (0, F(4, 5), F(1, 5), F(4, 5))),
                              ((-1,),), F(4, 5), 1)
    assert bad_sum.reason == "zero Fourier mode"
    matrix_residues = (scalar_matrix(0, 2), scalar_matrix(F(4, 5), 2),
                       matrix([[F(3, 5), F(4, 5)], [F(4, 5), F(3, 5)]]),
                       scalar_matrix(F(4, 5), 2))
    bad_block = complete_matrix(matrix_residues, scalar_matrix(-1, 2), F(4, 5), 2)
    assert bad_block.reason == "block positivity"
    for a in range(2):
        diagonal = tuple(((x[a][a],),) for x in bad_block.b)
        assert psd(block_circulant(diagonal))
    witness = [F((-1)**j) for j in range(4) for _ in range(2)]
    gram = block_circulant(bad_block.b)
    assert sum(witness[i]*gram[i][j]*witness[j]
               for i in range(8) for j in range(8)) == F(-32, 5)
    values = quadratic_sequence(23, 8)
    bad_signature = complete_matrix(scalar_residues(values, 2), ((values[0],),), F(4, 5), 1)
    assert bad_signature.reason == "signature" and bad_signature.inertia == (1, 0, 0)
    check_general_displacements()
    check_single_copy_frame()
    print("exact rejection gates passed; seconds=", round(perf_counter()-start, 6))


if __name__ == "__main__":
    run_checks()
