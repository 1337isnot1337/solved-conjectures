#!/usr/bin/env python3
"""Central-mass restriction using pinned finite matrices and direct offset-bin inequalities."""

import argparse
import hashlib
import json
import sys
from fractions import Fraction as Q
from math import factorial
from pathlib import Path


PINNED = {
    'cert_global_c1_rlt_tri_n380.json': '1f111c6c11e6a30f39d93424ece3de4f309e7f9c1f78040b1fb16459f763c26d',
    'verify_bundle_upstream.py': '8b46385fbe58d669011dde9f2c2736aa4eb1a28b680b02a665908724bc95319b',
    'verify_lower_c1_rlt_tri.py': '26969275ca2a850a02cf7cd66c561af79be5c95ed2aba1d65316f531463840d2',
}
CAP = Q(191, 500)
MASS = Q(9, 16)
BIN_CAP = Q(349, 1000)


def cosine_upper(x, pi_lower):
    # |x| <= 1. Cosine decreases on [0,pi], then the even Taylor truncation is an upper bound.
    arg = abs(x)*pi_lower
    return sum((-1)**k*arg**(2*k)/factorial(2*k) for k in range(9))


def offset_bounds(n, pi_lower):
    assert n % 4 == 0
    samples = [cosine_upper(Q(2*i+1-n, n), pi_lower) for i in range(n)]
    theta = Q(5, 8)
    bounds = []
    for shift in (0, 1):
        positive_parts = []
        for j in range(n):
            threshold = theta if n//4 <= j < 3*n//4 else -theta
            positive_parts.append(max(Q(0), samples[(j+shift) % n]-threshold))
        bounds.append(theta*(2*MASS-1) + Q(2, n)*sum(positive_parts))
    assert max(bounds) < BIN_CAP
    return bounds


def verify(directory):
    for name, digest in PINNED.items():
        data = (directory/name).read_bytes()
        if name.endswith('.py'):
            data = data.replace(b'\r\n', b'\n')
        assert hashlib.sha256(data).hexdigest() == digest, name
    sys.path.insert(0, str(directory))
    import verify_bundle_upstream as base
    import verify_lower_c1_rlt_tri as matrix

    pi_bounds = base.compute_certified_pi_bounds()
    pi_lower = Q(314159, 100000)
    assert pi_lower < pi_bounds[0]
    leaves = json.loads((directory/'cert_global_c1_rlt_tri_n380.json').read_text())['leaves']
    row = leaves[0]
    assert row['n'] == 120 and Q(row['h_lo']) == 0 and Q(row['c1_hi']) == Q(17, 50)
    upper = offset_bounds(row['n'], pi_lower)
    assert upper[0] < Q(347706, 10**6) and upper[1] < Q(348579, 10**6)
    print('Bounds for the two endpoint grids are below', *(str(Q(int(t*10**9)+1, 10**9)) for t in upper))

    # Reuse the verified finite numerical inequality only. The real profile's estimator is
    # bounded pointwise above and below, independently of any cosine quadrature variance claim.
    surrogate = matrix.verify_leaf_c1_rlt_tri(row, 0, pi_bounds=pi_bounds)['cert_exact_fr']
    mu = [Q(x) for x in row['mu']]
    mass = sum(max(x, 0)*(Q(1, 2) if i in (0, len(mu)-1) else 1) for i, x in enumerate(mu))
    alpha, beta, alpha_cos, beta_cos = [Q(row[k]) for k in ('alpha', 'beta', 'alpha_c1', 'beta_c1')]
    assert alpha >= 0 and alpha_cos >= 0 and beta >= 0 and mass > 0
    h_cut = Q(2, 125)
    old_cos = Q(row['c1_hi'])
    loss = alpha*h_cut**2 + alpha_cos*(BIN_CAP**2-old_cos**2) + abs(beta_cos)*(BIN_CAP+old_cos)
    lower = surrogate - loss/(4*mass)
    assert lower > Q(382068572, 10**9) > CAP
    print('For |h| <= 2/125 the corrected peak lower bound exceeds', Q(int(lower*10**9), 10**9))

    end = h_cut
    count = 0
    for i, row in enumerate(leaves):
        if Q(row['h_lo']) < h_cut:
            continue
        assert 'alpha_c1' not in row and Q(row['h_lo']) == end
        result = base.verify_leaf_exact_stdlib(row, i, pi_bounds=pi_bounds)
        assert result['cert_exact_fr'] > CAP
        end = Q(row['h_hi'])
        count += 1
    assert end == 1 and count == 12
    print(f'Checked {count} consecutive original linear-moment regions up to |h| = 1.')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Use ordinary Python so the exact assertions run.')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('upstream', type=Path, help='pinned c1b_lower_n380_idea4 directory (see central-mass.md)')
    verify(parser.parse_args().upstream.resolve())
