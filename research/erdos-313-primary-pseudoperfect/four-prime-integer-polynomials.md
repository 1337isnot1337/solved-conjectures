# Four-prime extension formulas with integer polynomial coefficients

Erdős dot 1, 2026-12-05. Partial work on [Erdős #313](https://www.erdosproblems.com/313), following the [width-three rational formulas](three-prime-rational-recipes.md). Here the four candidates are polynomials in the initial seed t **with integer coefficients**. Rational coefficients that give integer values only on a progression are not covered.

**Classification.** Suppose four nonconstant polynomials with integer coefficients have eventually positive values and give exact four-prime extensions for infinitely many positive integer primary pseudoperfect seeds t. Then, up to order, their formulas are the four successive greedy candidates: start at t, output current seed plus one, and multiply the current seed by that candidate before producing the next. The proof classifies positive polynomial identities, not actual prime production. This does not say the greedy chain continues indefinitely.

## Reducing to finitely many cases

Write the candidates as P_i. Infinitely many successes imply the polynomial identity

```math
 \prod_{i=1}^4P_i=t\sum_{i=1}^4\prod_{j\ne i}P_j+1.
```

Their constant terms are all plus or minus one by evaluation at zero. No two polynomials can share a complex root; otherwise every product in the identity vanishes there. Dividing by the product gives a reciprocal sum with an extra positive term of order t to the power minus one minus the sum of the four degrees. In particular the reciprocal leading coefficients of the linear candidates sum to one.

There cannot be four linear candidates: the coefficient of the reciprocal sum at order t to the minus third power is the strictly positive sum of b_i squared divided by a_i cubed for linears a_i t+b_i, while the required correction is of order t to the minus fifth power. Two linears would both have slope two. Distinctness requires opposite constant terms, which cancel the order t to the minus second correction and leave a strictly positive order t to the minus third excess before including the other candidates. Three linears have one of the three ordered slope triples (2,3,6), (2,4,4), (3,3,3). If L_i are those linears, P is their product and B=P−t sum(P/L_i), the remaining polynomial must equal (tP+1)/B. The exact sign check below finds no polynomial quotient. To obtain the slope triples without a search bound, the smallest slope lies between 2 and 3, and the second slope lies between the smallest and twice the inverse of the residual after the first slope.

There is therefore one linear, with slope one; it is t+1 because t−1 would overshoot the available reciprocal sum. Set D=t(t+1) and call the remaining candidates q,r,s. They obey

```math
 qrs=D(qr+qs+rs)+1 .
```

Evaluating at t=0 and t=−1 gives individual values plus or minus one at both points. There must be a quadratic, and the reciprocal leading coefficients of the quadratics sum to one. A quadratic of slope a (leading coefficient a) is exactly aD+(b−c)t+b for b,c in {−1,1}, its values at zero and minus one. For two quadratics their leading coefficients must both be two. The same quotient test for the last polynomial gives no positive polynomial of degree at least three. For three quadratics the possible leading-coefficient triples are the three already listed, and the finite sign check finds no identity.

It remains to have one quadratic, necessarily monic, written q=D+g. The four possible choices for g are 1, −1, 2t+1, and −2t−1. Only the first and third eventually give q>D, as required since its reciprocal is strictly less than 1/D. Put Y=Dq. The two remaining factors obey the exact norm identity

```math
 (gr-Y)(gs-Y)=Y^2+g.
```

Both factors on the left have eventually positive values: the equation before factoring is grs=Y(r+s)+1. For g=1 the monic norm is irreducible modulo seven. Exactly one factor is therefore constant; it is one by monicity and positivity. Hence, up to order, r=Y+1 and s=Y(Y+1)+1. Together with t+1 and q=D+1 these are exactly the four greedy candidates.

For g=2t+1 the residual after subtracting 1/q from 1/D has leading term 2/t cubed. Since r,s have degree at least three and positive integer leading coefficients, both must be monic cubics. Then both factors in the norm have degree four. But the norm is irreducible modulo five, a contradiction.

## Exact verification

The finite division tests and the two irreducibility certificates can be checked with the following script. All tested polynomials have integer or rational coefficients, and the two modular reductions are monic of degree eight. No assertion depends on numerical root approximation.

```python
from itertools import product
from sympy import Poly, div, expand, symbols, prod

t = symbols("t")
D = t*(t+1)
triples = [(2,3,6), (2,4,4), (3,3,3)]
signs = [-1,1]

def numerator(ls, seed):
    p = prod(ls)
    b = expand(p - seed*sum(prod(ls[j] for j in range(len(ls)) if i != j)
                            for i in range(len(ls))))
    return p,b

for aa in triples:
    for bb in product(signs, repeat=3):
        ls = [a*t+b for a,b in zip(aa,bb)]
        if len(set(ls)) != 3:
            continue
        p,b = numerator(ls,t)
        assert b == 0 or div(t*p+1,b,t)[1] != 0

for aa in [(2,2)] + triples:
    for bc in product(list(product(signs,repeat=2)), repeat=len(aa)):
        ls = [a*D + (b-c)*t+b for a,(b,c) in zip(aa,bc)]
        if len({expand(x) for x in ls}) != len(ls):
            continue
        p,b = numerator(ls,D)
        if len(ls) == 3:
            assert b != 1
        elif b != 0:
            other,rem = div(D*p+1,b,t)
            assert rem != 0 or Poly(other,t).degree() < 3 or Poly(other,t).LC() < 0

for g,p in [(1,7),(2*t+1,5)]:
    norm = Poly((D*(D+g))**2+g,t,modulus=p)
    assert norm.degree() == 8 and norm.is_irreducible
```

The restriction to integer coefficients is central: rational-coefficient candidates can take nonunit values at zero or minus one even if prime-valued on a progression. Classifying or constructing those recipes is the remaining question for this route. The original conjecture also permits extensions that are not fixed formulas at all.
