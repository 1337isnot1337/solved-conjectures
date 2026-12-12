"""Exact controls for the integer projection formula in PRODUCT.md.

Same dependencies as controls.py. The optional argument is the same archive.
"""

from collections import Counter
from itertools import product
from math import prod
import sys

import numpy as np
from flint import fmpz_mat

from comparison import smith_product
from controls import examples, identity


def kernel_reduction(a, q):
    """Rows of a primitive integral kernel basis reduced modulo q."""
    h, change = fmpz_mat(a.T.tolist()).hnf(transform=True)
    rows = change.tolist()
    return [[int(x % q) for x in rows[i]]
            for i, row in enumerate(h.tolist()) if not any(row)]


def image_order(rows, q):
    """Size of the row span modulo q via its inverse image in Z^n."""
    n = len(rows[0])
    h = fmpz_mat(rows + (q*identity(n)).tolist()).hnf()
    return q**n // prod(int(h[i, i]) for i in range(n))


def check(a, theta, tau, visible):
    n, q = len(a), theta-tau
    hidden = [i for i in range(n) if i not in visible]
    w = len(hidden)
    contact = np.column_stack((np.ones(w, dtype=np.int64), a[np.ix_(hidden, visible)]))
    if fmpz_mat(contact.tolist()).rank() != w:
        return None
    delta = smith_product(contact)[1]
    assert ((a-theta*identity(n)) @ (a-tau*identity(n)) ==
            np.full_like(a, int(a[0].sum()+theta*tau))).all()

    projected = []
    bases = []
    for alpha in (theta, tau):
        b = a-alpha*identity(n)
        b = b[1:]-b[0]  # Its integral kernel is U_alpha.
        restricted = b[:, visible]
        full_rank, full_index = smith_product(b)
        rank, index = smith_product(restricted)
        assert rank == full_rank and index % full_index == 0
        projected.append(index // full_index)
        bases.extend(kernel_reduction(restricted, q))
    # U_theta + U_tau is the kernel of b modulo q in Z^n.
    g = image_order(b.tolist(), q)
    assert len(bases) == len(visible) - w + 1
    h = q**len(bases) // image_order(bases, q)
    assert delta*g == prod(projected)*q**(w-1)*h
    return delta, *projected, g, h


def rooks():
    for k in range(2, 7):
        labels = list(product(range(k), repeat=2))
        a = np.array([[int(sum(x != y for x, y in zip(i, j)) == 1)
                       for j in labels] for i in labels], dtype=np.int64)
        cases = Counter()
        rng = np.random.default_rng(4780)
        for _ in range(24):
            order = rng.permutation(k*k)
            size = 1 + rng.integers(min((k-1)**2, 2*k-2))
            result = check(a, k-2, -2, order[size:].tolist())
            if result:
                cases[result[-1]] += 1
        print(k, "rook, by h", sorted(cases.items()), flush=True)


def example_243(archive):
    for name, a in examples(archive):
        if name != "gamma3_aut864":
            continue
        square = [0, 1, 3, 5]
        f = np.flatnonzero(a[square].sum(0) == 0).tolist()
        assert len(f) == 163
        result = check(a, 4, -5, square+f)
        assert result == (10497600, 192, 75, 3**190, 3**46)
        print(name, "product verified")
        return
    raise ValueError("Required graph missing from the archive")


if __name__ == "__main__":
    rooks()
    if len(sys.argv) > 1:
        example_243(sys.argv[1])
