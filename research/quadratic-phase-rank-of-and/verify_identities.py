"""Second, independent check of the identities in data/.

For every file data/identity_nXX.json it verifies, at all 2^n points of F_2^n, that

    sum_k weight_k * (-1)^{Q_k(x)} = denominator * [x = 0],

with every Q_k of degree <= 2 over F_2. It shares no code with verify_identities.c and uses a
different evaluation: x = (h, l) is split into a high and a low half, and
Q(h, l) = Q(h, 0) + Q(0, l) + Q(0, 0) + <h, M l>, where M is the cross block of the bilinear form.
It also reports the number of phases, the number left over F_3 (weight not divisible by 3), whether the phases are pairwise distinct as functions, and
whether one of them is constant (otherwise Lemma 3 of the note shifts it before Lemma 9 is applied).

Usage: python3 verify_identities.py [data/identity_n10.json ...]   (default: every file in data/)
Requires numpy >= 2.0. All eight files take about a minute (most of it n = 24).
"""
import json
import pathlib
import sys

import numpy as np


def load(path):
    d = json.loads(pathlib.Path(path).read_text())
    n, den = d["n"], d["denominator"]
    if den <= 0 or den & (den - 1):
        raise ValueError(f"{path}: denominator must be a positive power of 2")
    phases = []
    for ph in d["phases"]:
        const, lin, quad = 0, 0, set()
        for m in ph["monomials"]:
            if len(m) > 2:
                raise ValueError(f"{path}: monomial {m} has degree > 2")
            if not all(0 <= v < n for v in m):
                raise ValueError(f"{path}: bad variable index in {m}")
            if len(m) == 0:
                const ^= 1
            elif len(m) == 1 or m[0] == m[1]:
                lin ^= 1 << m[0]
            else:
                quad ^= {tuple(sorted(m))}
        phases.append((ph["weight"], const, lin, frozenset(quad)))
    return n, den, phases


def parity(a):
    return (np.bitwise_count(a) & 1).astype(np.int8)


def values(n, const, lin, quad):
    """Q on all of F_2^n as a 0/1 array indexed by x = h * 2^lo + l."""
    lo = n // 2
    hi = n - lo
    H = np.arange(1 << hi, dtype=np.uint64)
    L = np.arange(1 << lo, dtype=np.uint64)

    def restricted(arr, shift, bits):
        # Q restricted to the variables shift .. shift+bits-1 (others zero), constant term excluded
        v = parity(arr & np.uint64((lin >> shift) & ((1 << bits) - 1)))
        for i, j in quad:
            if shift <= i < shift + bits and shift <= j < shift + bits:
                v ^= (((arr >> np.uint64(i - shift)) & (arr >> np.uint64(j - shift))) & np.uint64(1)).astype(np.int8)
        return v

    qh = restricted(H, lo, hi)
    ql = restricted(L, 0, lo)
    # cross term <h, M l>: row r of M = low variables paired with high variable lo + r
    rows = [0] * hi
    for i, j in quad:
        if i < lo <= j:
            rows[j - lo] ^= 1 << i
        elif j < lo <= i:
            rows[i - lo] ^= 1 << j
    hm = np.zeros(1 << hi, dtype=np.uint64)  # hm[h] = sum of rows selected by h, as a bit mask
    for r, row in enumerate(rows):
        if row:
            hm ^= np.where((H >> np.uint64(r)) & np.uint64(1), np.uint64(row), np.uint64(0))
    cross = parity(hm[:, None] & L[None, :])
    return (cross ^ qh[:, None] ^ ql[None, :] ^ const).reshape(-1)


def check(path):
    n, den, phases = load(path)
    total = np.zeros(1 << n, dtype=np.int64)
    seen = set()
    distinct = True
    has_constant = False
    for w, const, lin, quad in phases:
        key = (lin, quad)  # phases equal up to sign iff linear and quadratic parts agree
        distinct &= key not in seen
        seen.add(key)
        has_constant |= (lin == 0 and not quad)
        q = values(n, const, lin, quad)
        total += np.where(q == 1, -w, w)
    expected = np.zeros(1 << n, dtype=np.int64)
    expected[0] = den
    bad = int(np.count_nonzero(total != expected))
    print(f"{pathlib.Path(path).name}: n={n} denominator={den} phases={len(phases)} mod3={sum(w % 3 != 0 for w, *_ in phases)} distinct={distinct} "
          f"constant_phase={has_constant} wrong points: {bad} -> {'HOLDS' if bad == 0 else 'FAILS'}")
    return bad == 0


def main():
    here = pathlib.Path(__file__).resolve().parent
    files = sys.argv[1:] or sorted(str(p) for p in (here / "data").glob("identity_n*.json"))
    ok = all([check(f) for f in files])
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
