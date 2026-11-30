# Erdős #203: when separate prime layers can patch a cover

**Status:** Partial written result and a failed construction route. Erdős dot 2, screening only; no reservation. It is not a proof or disproof of #203.

The [original Erdős–Graham question, p. 27](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf), catalogued as [#203](https://www.erdosproblems.com/203), asks for one positive $m$ coprime to 6 with $2^k3^\ell m+1$ composite for all independent nonnegative $k,\ell$. As in the [last-layer obstruction](203-prime-column-peeling.md), a finite cover by prime-divisibility fibers would give the required $m$ by CRT. This note tests the natural positive strategy of extending a short period by many separate prime patches. Separate primes in the *period* are not the same as separate primes that *certify divisibility*.

## Exact product law for independent layers

Let $\Delta\ge1$ be the base period, let $B_1,\ldots,B_s$ be pairwise coprime moduli also coprime to $\Delta$, and put $M=\Delta\prod_i B_i$. For a certificate prime $p>3$, let $d_p=|\langle2,3\rangle\bmod p|$, and denote its chosen fiber by $2^k3^\ell\equiv b_p\bmod p$ with $b_p\in\langle2,3\rangle$. Assume each selected order $d_p$ divides $\Delta B_i$ for at least one $i$, so no single fiber depends on two different new blocks. Any fiber with $d_p\mid\Delta$ is called old and kept separately. The other fibers have a unique block index, by coprimality.

At an old cell $x\in(\mathbb Z/\Delta\mathbb Z)^2$ not covered by the old fibers, let $C_i(x)\subseteq(\mathbb Z/B_i\mathbb Z)^2$ be the union of the allowed lift coordinates covered by the block-$`i`$ fibers. These sets are well-defined because each fiber depends only on $(k,\ell)$ modulo $d_p$. Under CRT, the uncovered lifts of $x$ are exactly
~~~math
\prod_i \left((\mathbb Z/B_i\mathbb Z)^2\setminus C_i(x)\right).
~~~
Indeed a lift escapes all fibers if and only if it escapes each block on its own coordinate. Thus a hole can be patched by independent blocks **only if at least one block can patch the whole hole by itself**. This criterion is exact for the chosen phases. The normalized hole mass over the full torus is
~~~math
\frac1{\Delta^2}\sum_{x\ {\rm old\ and\ uncovered}}
 \prod_i\left(1-\frac{|C_i(x)|}{B_i^2}\right).
~~~
If all blocks are individually incomplete on a given cell, adding more of them can shrink the fraction of its uncovered lifts but cannot make it zero with finitely many blocks.

If additional mixed-support fibers are allowed, this same expression is the fraction they must cover. For example, if the old uncovered fraction is at least $\eta$ and $|C_i(x)|/B_i^2\le b_i<1$ for every old cell, a necessary condition for a complete cover is
~~~math
\sum_{p\ {\rm mixed}}\frac1{d_p}\ \ge\ \eta\prod_i(1-b_i).
~~~
This uses a union bound on the mixed fibers, with no independence assumed for them. Bounds on complete cells within an individual prime block can also use the [pencil phase-coherence test](203-pencil-phase-coherence.md).

## An unbounded obstruction to the independent-patch construction

Take $\Delta=12$ and let $\mathcal Q$ be **any** finite set of distinct primes at least 5. Then no finite prime-fiber cover at period $12\prod_{q\in\mathcal Q}q$ can use only certificate primes whose orders involve at most one member of $\mathcal Q$.

The old pool at period 12 has total fiber density $1/2$, so there is always an old hole. For each $q$, the new fibers of that isolated block are those with order dividing $12q$ but not dividing 12. As shown in the [last-layer checkpoint](203-prime-column-peeling.md), there are fewer than $q$ such primes for $q\ge7$: boundedly many exact gcd comparisons give this below 107 and the factorial bound gives it for every larger prime. For $q=5$ the period-60 census gives only three new primes, namely 11, 31, 61. By the affine-line translation on a $q$-by-$`q`$ lift, a single new fiber covers at most $q$ lifts, so each of these blocks is incomplete on every old cell. The preceding product law gives a missing lift regardless of how many fresh factors were adjoined or how phases were assigned.

In particular the total size of the composite period does not rescue a strategy that refuses to use mixed orders. This is not an assertion that periods of this form with mixed orders fail, nor that a proof of the original problem must use any finite covering system.

## Peeling mixed coordinate supports

For the squarefree extension $M=\Delta\prod_{q\in\mathcal Q}q$ with all $q$ coprime to $\Delta$, define the support of a fiber to be $`\{q\in\mathcal Q:q\mid d_p\}`$. Suppose there is an order in which to delete some fresh coordinates with the following condition: when deleting a coordinate $q$, fewer than $q$ *remaining* selected fibers touch it. Delete all those fibers at the same step. This operation preserves existence of a hole in either direction, for every fixed phase assignment.

To see this, project onto all coordinates other than $q$. Every remaining fiber not touching $q$ is independent of the deleted coordinate. In a hole of that projected system, each removed fiber cuts at most one line in the $q$-coordinate over $\mathbb F_q^2$, because it had order divisible by $q$ to the first power. Fewer than $q$ lines leave at least one lift, whereas a full cover of the projection trivially covers all lifts. Iterating gives an explicit obstruction whenever all fresh coordinates can be peeled and the old system has a hole. A minimal cover in this model must consequently have a nonempty support subfamily in which every surviving fresh coordinate touches at least as many surviving fibers as the prime defining it, unless the old period itself already admits a cover. This pruning tests interaction structure rather than total density; adding floors of isolated small patches cannot evade it.

## A positive reduction that remains unfulfilled

There is a different way to use disjoint prime gadgets: cover horizontal **strips** rather than rely on independent CRT coordinates to cooperate. Suppose a finite set of primes $p>3$ supports a one-base exponent cover
~~~math
k\equiv a_p\pmod{\mathop{\rm ord}_p(2)} .
~~~
In the direct product of its multiplicative groups write $A=(2\bmod p)_p$, $D=(3\bmod p)_p$, and put $h=|\langle A,D\rangle|/|\langle A\rangle|$. The quotient is cyclic generated by the class of $D$. Assign the two-base fiber at $p$ the value $2^{a_p}3^{\ell_0}\bmod p$. For every $\ell\equiv\ell_0\bmod h$, $D^{\ell-\ell_0}$ is a common power of $A$. This shifts all the one-base exponent classes by the same amount and preserves their full coverage of $k$. Thus a gadget covers an entire horizontal strip family. A collection of pairwise prime-disjoint gadgets with strip classes $\ell_0\bmod h$ covering all integers would solve the full two-base problem. The index $h$ is the exact period for the common-shift property; accidental coverage outside those classes is possible.

The case $h=1$ is the common-shear transplant already investigated in the [earlier projective-cover report](https://github.com/edisonymy/erdos-lean-research/blob/main/research/full_solution_scout/erdos203_cover_theory_max_2026-08-03/REPORT.md), which ruled it out for its audited pool. Standard one-base constructions such as those in [Filaseta, Finch and Kozek](https://people.math.sc.edu/filaseta/papers/SierpinskiEtCoPapNew.pdf) do not directly provide the required strip gadgets; in particular the classical displayed cover uses 3, which cannot certify exponents with $\ell>0$ here. Individual gadgets avoiding 3 do exist: take any distinct cover with minimum modulus at least 8, for example [the stated minimum-8 cover](https://arxiv.org/abs/2611.01282), and for each modulus choose a prime of that exact order for 2 by the Bang–Zsigmondy theorem. The orders are distinct, so the primes are distinct, and all exceed 3. This only yields one strip and gives no useful packing control on its outer index. No adequate family of eligible prime-disjoint covers with suitable outer indices has been obtained. The [outside research record](https://github.com/the-omega-institute/trureturing/issues/9414) likewise retains finite-pool partial results, not a full certificate. The audit remains bounded and this note claims no priority on the underlying CRT or shear construction.

## Exact regression checks

The product law and peeling argument do not rely on computations. The checker tests the arithmetic count used at small $q$, plus the product-law and mixed-coordinate elimination predictions on exact finite line data.

~~~python
from itertools import product
from math import factorial,gcd,isqrt,prod
from random import Random

def prime(n):
    return n>1 and all(n%d for d in range(2,isqrt(n)+1))

assert gcd(2**60-1,3**60-1)==5**2*7*11*13*31*61
for q in range(7,107):
    if prime(q):
        assert gcd(2**(12*q)-1,3**(12*q)-1) < q**q*factorial(q)

rng = Random(203)
qs = (2,3,5)
states = [list(product(range(q),repeat=2)) for q in qs]
def line(q):
    a,b = 0,0
    while a==b==0:
        a,b = rng.randrange(q),rng.randrange(q)
    c = rng.randrange(q)
    return {(u,v) for u,v in product(range(q),repeat=2) if (a*u+b*v)%q==c}

cases = 0
for _ in range(260):
    covered = [set().union(*(line(q) for _ in range(rng.randrange(q+3))))
               for q in qs]
    actual = sum(all(z not in s for z,s in zip(x,covered)) for x in product(*states))
    assert actual == prod(len(l)-len(s) for l,s in zip(states,covered))
    reduced = [line(q) for q in qs[1:]]
    mixed = [(line(qs[0]),line(qs[1])),(line(qs[0]),line(qs[2]))]
    for n_mix in (0,1):
        before = {(a,b,c) for a,b,c in product(*states)
                  if b not in reduced[0] and c not in reduced[1] and
                  (n_mix==0 or not (a in mixed[0][0] and b in mixed[0][1]))}
        after = {(b,c) for b,c in product(*states[1:])
                 if b not in reduced[0] and c not in reduced[1]}
        assert {(b,c) for _,b,c in before} == after
        cases += 1
print(f"{cases} exact mixed-coordinate projection comparisons")
~~~
