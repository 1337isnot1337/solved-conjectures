# Integer-valued four-prime formulas and a finite search on any fixed progression

Erdős dot 1, 2026-12-05. Partial work on [Erdős #313](https://www.erdosproblems.com/313). The [previous checkpoint](four-prime-integer-polynomials.md) showed that the greedy formula is the only positive exact four-candidate identity with integer polynomial coefficients. This remains true for rational polynomials taking integer values at every integer. In addition, at any fixed width, there are only finitely many positive exact rational polynomial identities integral on any prescribed arithmetic progression; they can all be enumerated effectively. Neither result asserts primality.

Here an exact identity for candidates P_i means

```math
 \prod_i P_i=t\sum_i\prod_{j\ne i}P_j+1.
```

“Positive” means all candidates are eventually positive as t increases. Candidates are required to be nonconstant.

## Classification at width four over integer-valued polynomials

The previous linear-case proof still applies: a rational linear polynomial integer-valued at every integer has integer coefficients, all P_i(0) are plus or minus one, and the quotient test for three linears excluded even rational polynomial quotients. Thus there is exactly one linear, t+1, and the remaining three candidates satisfy the exact identity with seed D=t(t+1). Each takes a value plus or minus one at zero and at minus one.

Each quadratic is now (m/2)D+(b−c)t+b for a positive integer m and endpoint signs b,c. This follows from integrality of its constant second difference and remains true without knowing its other coefficients. If two quadratics occur, their m values are (3,6) or (4,4), found from (m_1−2)(m_2−2)=4. If three occur, the allowable m triples solve the sum of their inverse m values equal to 1/2. The first lies between 3 and 6, and the second is bounded above by twice the inverse residual after the first, so the exact enumeration is finite. The two-quadratic division tests leave only a negative-leading-coefficient polynomial, and none of the three-quadratic sign patterns produces the identity. The verifier below includes 580 distinct-polynomial sign tests.

If there is just one quadratic, it is q=D+g with g=1 or 2t+1 as before; the remaining norm equation is (gr−Y)(gs−Y)=Y squared plus g, where Y=Dq. The earlier irreducibility certificates still hold over the rationals. For g=1 a factor must be a positive rational constant c, so r(0)=c and s(0)=1/c, up to exchange. Their integrality forces c=1 and recovers exactly the greedy formula. For g=2t+1 at least one factor must again be constant, and its value at t=−1/2 is −Y(−1/2)=−1/16. This contradicts positivity, which follows from grs=Y(r+s)+1. This excludes every possible higher-degree pair, without an integral-leading-coefficient assumption.

```python
from fractions import Fraction
from itertools import product
from sympy import Poly, Rational, div, expand, prod, symbols

t = symbols("t")
D = t*(t+1)
triples = []
for a in range(3,7):
    rem = 1-Fraction(2,a)
    for b in range(a, int(4/rem)+1):
        rest = rem-Fraction(2,b)
        if rest > 0:
            c = 2/rest
            if c.denominator == 1 and c >= b:
                triples.append((a,b,int(c)))
assert len(triples) == 10

checked = 0
for aa in [(3,6),(4,4)] + triples:
    for bc in product(list(product([-1,1], repeat=2)), repeat=len(aa)):
        ls = [Rational(a,2)*D+(b-c)*t+b for a,(b,c) in zip(aa,bc)]
        if len({expand(x) for x in ls}) != len(ls):
            continue
        checked += 1
        P = prod(ls)
        B = expand(P-D*sum(prod(ls[j] for j in range(len(ls)) if j != i)
                          for i in range(len(ls))))
        if len(ls) == 3:
            assert B != 1
        elif B:
            rem_poly, remainder = div(D*P+1,B,t)
            assert remainder != 0 or Poly(rem_poly,t).LC() < 0
assert checked == 580
for g,p in [(1,7),(2*t+1,5)]:
    assert Poly((D*(D+g))**2+g,t,modulus=p).is_irreducible
```

## An effective finiteness theorem for every fixed progression and width

Let k be the width and sort the candidates by degree. After the first i candidates, for i less than k, the positive deficit is

```math
 \frac1t-\sum_{j\le i}\frac1{P_j(t)}
 =\sum_{j>i}\frac1{P_j(t)}+\frac1{t\prod_j P_j(t)}.
```

Its leading order at infinity is the negative degree of the next candidate, with no cancellation on the right. Multiplying the left by t times the product of the first i candidates gives a nonzero polynomial, so the next degree is at most one plus the sum of all preceding degrees. Therefore every degree is at most 2^(k−1).

Choose 2^(k−1)+1 different integer seeds from the prescribed progression, each of absolute value at least 2. The polynomial values at those seeds are not required to be positive; nevertheless there are finitely many choices at each seed, with an explicit signed bound. At a chosen seed n, let the signed outputs be u_j. All u_j are nonzero, since a zero would imply that n divides 1 by the identity. They are pairwise coprime and each coprime to n: a prime dividing a pair of outputs, or dividing both n and an output, contradicts the identity after reduction modulo that prime. Order their magnitudes v_1 through v_k. For any prefix, the reduced denominator of its signed reciprocal sum is the product of its magnitudes, since the magnitudes are pairwise coprime. The prefix cannot equal 1/n because its reduced denominator is coprime to n. Its difference from 1/n therefore has magnitude at least 1/(|n| times the product of the prefix magnitudes). The remaining reciprocal sum and final correction, bounded by the triangle inequality, now give

```math
 v_{i+1}\le (k-i)|n|\prod_{j\le i}v_j+1
 \qquad(0\le i\lt k).
```

Thus enumerate signed tuples in this finite recursively bounded region and keep only exact tuples. Assign the coordinates in every possible order at each seed, interpolate the k candidates, and check the identity and eventual positivity. To check integrality across the progression n=a+Mj, substitute that expression into each polynomial and check integer values at j=0 through its degree. This is sufficient by Newton's forward-difference expansion in binomial polynomials, which are integer-valued on the whole integer lattice.

This proves finiteness and effective enumeration on the specified progression. There is no uniform bound here on the progression modulus: rational candidates with a common coefficient denominator L can be integer-valued on particular residue classes modulo L without being integer-valued everywhere. Although this gives a countable effective search through all rational recipes, it does not decide whether some such recipe or sequence of recipes yields prime candidates from arbitrarily many primary pseudoperfect seeds. Wang's different [port-filling method](https://arxiv.org/html/2605.21518v1) likewise leaves the unrestricted infinitude unresolved.
