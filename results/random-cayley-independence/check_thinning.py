"""Exact finite checks for the thinning and threshold steps of PROOF.md."""

from fractions import Fraction as F
from math import comb


def clipped_mean(r, R):
    q = 1 / R
    return R * sum(min(2, j) * comb(r, j) * q**j * (1 - q)**(r-j)
                   for j in range(r+1))


def check():
    trials = 0
    for R in map(F, [1, '5/4', 2, '17/3', '123/5', 101]):
        phi = [clipped_mean(r, R) for r in range(65)]
        increments = [0]
        for i in range(1, 65):
            d = 1 - phi[i] + phi[i-1]
            q = 1 / R
            prob = 1 - (1-q)**(i-1)
            if i >= 2:
                prob -= (i-1) * q * (1-q)**(i-2)
            assert d == prob and 0 <= d <= min(1, i*i*q*q)
            increments.append(d)
        assert sum(d / (i*i) for i, d in enumerate(increments) if i) <= 3/R
        for tau in map(F, ['1/32', '1/81', '1/200']):
            for r in range(65):
                # Test both extremal errors in every signed prediction.
                for sign in (-1, 1):
                    total = sum(increments[i] for i in range(1, 65)
                                if r + sign*tau*i >= (1-tau)*i)
                    assert 0 <= total - r + phi[r] <= 4*tau*r
                    trials += 1
    print(f"Checked 384 increments and {trials} extremal threshold sums.")


if __name__ == "__main__":
    check()
