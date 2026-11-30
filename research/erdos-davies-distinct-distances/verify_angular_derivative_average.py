"""Finite exact checks for dyadic averaging of a truncated inverse."""
from fractions import Fraction as F
from random import Random


rng = Random(657)
for _ in range(1500):
    n = rng.randrange(14, 100)
    k = rng.randrange(2, 110)
    # v in [0,1]; the finite empirical CDF has one-sided discrepancy D.
    v = sorted(F(rng.randrange(1001),1000) for _ in range(n))
    D = max(abs(F(i+b,n)-x) for i,x in enumerate(v) for b in (0,1))
    total = sum(min(F(k),1/x) if x else F(k) for x in v)/n
    assert total <= 2+2*k.bit_length()+3*D*k
    for t in (F(0),F(1,k),F(3,k),F(1)):
        assert F(sum(x<=t for x in v),n) <= t+D
print("1500 exact dyadic truncated-inverse checks passed")
