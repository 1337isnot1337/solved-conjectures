"""Numerical checks for abelian.md. Run with Python 3 and NumPy."""
from itertools import product

import numpy as np


def check_cube(n, binary, directions):
    x = np.arange(n)
    if binary:
        table = (-1.0) ** np.array([[(i & j).bit_count() for j in x] for i in x])
        shifts = x[:, None] ^ x
    else:
        table = np.exp(2j * np.pi * np.outer(x, x) / n)
        shifts = (x[:, None] - x) % n
    indices = [n - 1]
    for h in directions:
        indices += [j ^ h if binary else (j + h) % n for j in indices]
    k = len(indices)
    assert len(set(indices)) == k
    projection = table[:, indices] @ table[:, indices].conj().T / n
    weights = (1 + (7 * x) % 13) ** 2
    best = np.inf
    for phases in product([1] if binary else [1, -1, 1j, -1j], repeat=len(directions)):
        v = table[:, -1] * np.prod(1 + table[:, directions] * phases, axis=1) / np.sqrt(n)
        factors = v[shifts] / np.sqrt(n)
        np.testing.assert_allclose(factors @ factors.conj().T, projection, atol=2e-12)
        cost = np.sum((np.sqrt(weights) @ np.abs(factors)) ** 2)
        ratio = np.sum(np.abs(v)) ** 2 / n
        assert cost <= weights.sum() * ratio * (1 + 1e-12)
        best = min(best, ratio)
    assert best <= (1 if binary else (4 / np.pi) ** (2 * len(directions))) + 1e-12


def split(m, x):
    # Integrate the finite Fourier series of the kernel against sign(sin).
    a = np.exp(-np.arange(m) / m)
    a = np.convolve(a, a)
    a = np.convolve(a, a)
    b = np.correlate(a, a, "full")[len(a) - 1:]
    j = np.arange(1, len(b), 2)
    theta = np.arcsin(np.sqrt(x) / 2)
    q = np.sin(np.outer(theta, j)) @ (4 * b[j] / (np.pi * j * b[0]))
    assert np.max(abs(q)) <= 1 + 2e-14
    return np.sqrt(x) * q, m * np.sqrt(x * np.maximum(0, 1 - q**2))


def check_split(m):
    # Recover p from polynomial interpolation away from the evaluation grid.
    grid = np.linspace(0, 1, 301)
    p, f = split(m, grid)
    approx = np.polynomial.Chebyshev.interpolate(
        lambda x: split(m, x)[0], 2 * (m - 1), domain=[0, 1])
    np.testing.assert_allclose(approx(grid), p, atol=2e-12)
    np.testing.assert_allclose(p**2 + (f / m)**2, grid, atol=2e-14)

    # A singular convolution and a noncommuting rank-one change.
    n = 17
    x = np.arange(n)
    U = np.exp(2j * np.pi * np.outer(x, x) / n) / np.sqrt(n)
    eig = (x % 4) / 6
    C = (U * eig) @ U.conj().T
    v = np.cos(0.17 * x**2)
    B = C + np.outer(v, v) / (3 * (v @ v))
    lam, V = np.linalg.eigh(B)
    assert lam.min() > -1e-14 and lam.max() <= 1
    p, f = split(m, np.maximum(lam, 0))
    P = (V * p) @ V.conj().T
    X = (V * f) @ V.conj().T
    Y = (U * split(m, eig)[1]) @ U.conj().T
    F = Y @ U
    W = U  # includes the orthonormal rows corresponding to zero eigenvalues
    Z = np.hstack((P, (F + (X - Y) @ W) / m))
    np.testing.assert_allclose(Z @ Z.conj().T, B, atol=2e-13)
    I = np.eye(n)
    diff = np.linalg.inv(I + m*m*B) - np.linalg.inv(I + m*m*C)
    assert np.linalg.matrix_rank(diff, tol=1e-11) == 1
    assert np.linalg.norm(diff, ord="nuc") <= 1 + 1e-11


if __name__ == "__main__":
    for order, binary in [(17, False), (30, False), (16, True)]:
        for t in range(5):
            check_cube(order, binary, [2**j for j in range(t)])
    for m in [2, 3, 4, 8, 16, 32]:
        check_split(m)
    print("15 Fourier cubes, 6 polynomial splits and 6 singular transfer examples passed.")
