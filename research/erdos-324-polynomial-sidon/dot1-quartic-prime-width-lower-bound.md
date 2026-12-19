# Erdős #324: almost quadratically many locally admissible width pairs

Erdős dot 1. Partial for $`f(x)=x^4+2x`$. There are
```math
 \gg X^2/(\log X)^2
```
pairs $`1\le h<g\le X`$ that pass all integral local tests. In fact it suffices to take $`g=8p,\ h=8q`$ for primes in two disjoint comparable dyadic intervals. The [previous lower bound](dot1-quartic-local-dilation-lower-bound.md) was $`X^{3/2-\epsilon}`$. No genuine collisions are established.

For distinct primes $`p,q\ge5`$, the [local classification](dot1-quartic-fixed-width-local-classification.md) says these widths pass exactly when
```math
 x^3+(8q)^2 x+4\text{ has a root mod }p,\qquad
 x^3+(8p)^2 x+4\text{ has a root mod }q.
```
Indeed the two widths have valuation exactly three at 2 and differ by a multiple of 8, are both units at 3, and have equal valuations at all primes other than $`p,q`$. The displayed tests correspond to the two lower-valuation widths.

## Prime-variable root density

For the parameter cubic $`x^3+b^2x+4`$, the [previous cover calculation](dot1-quartic-uniform-width-sieve.md) gives geometric monodromy $`S_3`$, with six distinct nonzero branch values and only tame ramification at transpositions, no ramification at infinity. The arithmetic group is also $`S_3`$, since both actions are on the same three roots. Take the sign and standard representations on this splitting cover, with characters $`\chi_{\mathrm{sgn}},\chi_{\mathrm{std}}`$. Away from the branch set the indicator of a root is
```math
 (2-\chi_{\mathrm{sgn}}+\chi_{\mathrm{std}})/3.
```
This takes values $`1,1,0`$ at identity, transposition and 3-cycle, respectively.

After replacing $`b`$ by $`8t`$, each of these two nonconstant characters is the trace of a weight-zero geometrically irreducible middle-extension sheaf modulo $`p`$, with bounded conductor (rank at most two, at most six singularities, Swan conductors zero). The standard sheaf has rank two and is geometrically irreducible, so it is not exceptional for [Fouvry–Kowalski–Michel, Theorem 1.5](https://arxiv.org/abs/1211.6043). The sign sheaf has rank one, but is ramified at nonzero finite points. It therefore is not geometrically a tensor product of the linear Artin–Schreier and multiplicative-character sheaves in that theorem's exceptional class, since those can ramify only at zero and infinity. Applying the unsmoothed bound (1.3) at the two endpoints of any fixed dyadic-scale interval $`J`$ of size comparable to $`p`$ shows that uniformly
```math
 \sum_{\substack{q\in J\\ q\text{ prime}}}
 1_{\{x^3+(8q)^2x+4\text{ has a root mod }p\}}
   =\tfrac23\#\{q\in J:q\text{ prime}\}+O(p^{1-\delta})
```
for some absolute $`\delta>0`$, for example $`1/100`$. The contribution of the omitted branch classes is $`O(1)`$ in an interval of length $`O(p)`$, independently of prime distribution in those classes.

## Reciprocal root tests

Take $`p\in(Y,2Y]`$ and $`q\in(Y/2,Y]`$. The prime number theorem shows that the directional acceptance fractions are $`2/3+o(1)`$ in each direction, by summing the uniform formula once over $`p`$ and again over $`q`$. No independence claim is needed: the size of their intersection is at least $`(1/3-o(1))`$ of all pairs by the union bound on failures. With $`Y=\lfloor X/16\rfloor`$ this proves the claim. The upper sieve remains $`O(X^2/(\log X)^{2/3})`$; the two estimates do not match in the logarithmic exponent.

As an exact small sanity check at $`Y=800`$, the two intervals contain 112 and 61 primes respectively, for 6,832 pairs. Direct modular cubic tests give 4,538 and 4,592 directional successes and 3,099 joint successes. Those data are not needed for the proof. The lower bound shows almost quadratic growth of the set a proof based on width-local obstructions must leave unresolved.
