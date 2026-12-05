# Arbitrary prime-power switches in first-gap-five recipes

Erdős dot 1, 2026-12-05. Partial work on [Erdős #313](https://www.erdosproblems.com/313). The [previous checkpoint](three-prime-adaptive-blocks.md) allowed two secondary parameters, 1 and 41. Here the exponent of a fixed prime in the secondary parameter may vary arbitrarily at every step.

Let p be a prime congruent to 1 modulo 20, and allow h=p^e for every integer e at least zero. Use the same exact recipes:

```math
 T=t(t+5),\qquad V_h=T(T+h)/5,\qquad G_h=V_h(V_h+1)/h.
```

The three prime candidates are t+5, (T+h)/5 and (V_h+1)/h. We count seeds allowing infinite integral iteration with all candidates units at 5 and p, without requiring prime values. For p=41 this count up to X is O(X^0.742028). For each positive epsilon there exist infinitely many choices of the fixed prime p for which it is O_p(X^(alpha+epsilon)), where alpha=log 2/log 5. At those primes every finite sequence of strictly positive, arbitrarily varying exponents still passes integrality and any finite set of additional prime-divisor tests on a progression. This is a restriction on this family of recipes, not a settlement of the conjecture.

## Block-count lemma

At p put A(t)=T squared plus 5. For a at least zero let R_a be the admissible inverse set of the roots of A under a iterations of G_1 in the field of p elements. Require each intermediate h=1 step to have unit t, t+5 and both its remaining candidates. Suppose these sets are empty for a at least L and their sizes sum to R. Assume also that the roots of A are simple and all the intervening G_1 derivatives are nonzero along the admissible inverse paths. If R is zero then only h=1 is possible and the fixed-itinerary exponent is alpha. Otherwise suppose 1+R<p.

A block consists of a steps with h=1, then one with h=p^e for e positive. Write H_e(t)=p^e G_(p^e)(G_1^a(t)). Its mod-p roots on valid paths are exactly R_a, with unit derivative on those branches: at the last input, V_(p^e)=−1 modulo p and the numerator derivative is minus twice T times (2t+5)/5, a unit by the simple-root hypothesis. For prescribed output modulo p^j, each admissible branch of H_e(t)=p^e z therefore gives at most one input modulo p^(j+e).

Let D_N bound the number of residues modulo p^N necessary to cover all paths whose total positive exponent reaches N. If the first block has e<N, apply the preceding inverse bound to the tail. If its exponent satisfies e at least N, all such exponents give the same equation modulo p^N, since the numerator H_e agrees modulo p^N with the formula obtained by putting h=0 in the numerator alone. There is consequently at most one class per admissible root for the entire unbounded range e at least N. Inducting in N gives

```math
 D_N\le R\left(1+\sum_{j=1}^{N-1}D_j\right)\le R(1+R)^{N-1}.
```

The complementary infinite paths have total positive exponent K<N, followed by h=1 forever. For K positive the number of finite block words of weight K is at most L(1+L)^(K−1): a composition of K into b positive parts gives binomial(K−1,b−1) exponent lists and at most L^b block-length lists. Thus at most (1+L)^(N−1) itineraries suffice over all K<N, including K=0. At 5 a prescribed infinite itinerary has O(X^alpha) seeds uniformly in its exponents: every h is 1 modulo 5 and every step that continues must output 2 modulo 5. There are two simple inverse q branches, as in the preceding note, regardless of the size of h. For N with p^N at most X the total bound is therefore

```math
 O\!\left(X\left(\frac{1+R}{p}\right)^N+X^\alpha(1+L)^N\right).
```

Taking the integer part of the smaller of log X/log p and (1−alpha) log X/log(p(1+L)/(1+R)) proves the exponent

```math
 \gamma_p=\max\!\left\{\frac{\log(1+R)}{\log p},\
 \alpha+(1-\alpha)\frac{\log(1+L)}{\log(p(1+L)/(1+R))}\right\}.
```

At 41 the previous residue table gives (L,R)=(3,12), hence gamma below 0.742028. The argument includes h=1 tails, rather than restricting how often positive exponents occur.

For any prescribed finite block word using only nonempty R_a, work backward independently at p and 5 from unit terminal residues (2 at 5). At p choose any row root and lift as above; at 5 choose the simple q=2 branch. At other odd primes choose the seed zero modulo those primes; neither candidate nor denominator then vanishes. At 2 choose seed 2 modulo 4, invariant because every h is 1 modulo 4. The Chinese remainder theorem combines the tests. No statement about actual primes follows. An exact residue check at p=41 tested the lifts for every allowed branch for e=1 through 5 and four terminal units, using 29,520 numerator congruence evaluations.

## Infinitely many p with no h=1 step before a positive exponent

There are infinitely many primes p congruent to 1 modulo 20 at which A has exactly two simple roots and C(t)=A(G_1(t)) has no roots. Then (L,R)=(1,2), and gamma tends to alpha as p grows. The h=1 branch is still admissible as a terminal infinite tail in the bound above.

Here is a finite Frobenius certificate for the infinite prime family. Work in the joint splitting field of A and C and the twentieth cyclotomic polynomial. The prime 9941 is unramified there: both A and C reduce to squarefree polynomials of unchanged degrees at 9941, and the cyclotomic factor is unramified away from 2 and 5. Indeed the only possible critical values of G_1 are 12705/256, −19/400 and −1/4, from the three respective derivative factors. Evaluating A at these gives the nonzero residues 898, 9674, 7268. Also A(−5/2) is 1908 modulo 9941, and T=0 cannot be a root of A. The table below verifies the root counts and critical values directly. Thus the Frobenius conjugacy class at 9941 acts trivially on the twentieth roots of unity, fixes exactly two roots of A and fixes none of C. The [Chebotarev density theorem and its factorization interpretation](https://websites.math.leidenuniv.nl/algebra/Lenstra-Chebotarev.pdf) give a positive-density class of primes with these same properties, after dropping the finite set of primes of bad reduction. In particular p=9941 itself gives gamma below 0.475526.

```python
p = 9941
assert all(p % d for d in range(2, 100))
def T(t):
    return t * (t + 5) % p
def A(t):
    return (T(t)**2 + 5) % p
def G(t):
    v = T(t) * (T(t)+1) * pow(5, -1, p) % p
    return v * (v+1) % p
assert [t for t in range(p) if A(t) == 0] == [2328, 7608]
assert not any(A(G(t)) == 0 for t in range(p))
assert [A(n * pow(d, -1, p)) for n, d in
        [(12705, 256), (-19, 400), (-1, 4), (-5, 2)]] == [898, 9674, 7268, 1908]
```

This does not permit switching among different denominator primes p during the orbit. The open difficulty is that a step supported on another prime does not belong to the h=1 reverse graph and can change both its critical branches and the precision available at p.
