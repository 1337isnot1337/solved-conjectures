# Exact equivalence with consecutive runs in the governor set

**Scope.** An equivalent formulation of the full Erdős–Graham–Ruzsa–Straus conjecture. Elias’s proof of [Erdős 396](https://conjectures.io/results/ffdec10d-9647-4cb7-a69b-ace4ac5032b5) supplies arbitrarily long runs. [Tianyue Dai](https://github.com/Timony2008/erdos-727/blob/a5c2dfbca4469cabffe22538d72760ff7800abdf/README.md#result) explains the resulting solution of Erdős 727.

Let $`B(m)=\binom{2m}{m}`$ and let $`G=\{m\geq1:m\mid B(m)\}`$. This is the governor set in [Pomerance, §6](https://math.dartmouth.edu/~carlp/amm2015.pdf). [Ford and Konyagin, Theorem 1](https://doi.org/10.1090/tran/8183) prove that it has positive natural density. Pomerance's large-prime translation lemma handles shifts to the right, and [work on Erdős #396](https://github.com/jdehorty/erdos396) uses governor runs to locate and verify witnesses for the backward-product problem. Here the square in Erdős #727 gives an exact reduction to runs of unbounded length, in both directions.

**Theorem.** [Erdős problem 727](README.md) is equivalent to the existence of arbitrarily long intervals of consecutive integers contained in $`G`$. For each fixed $`k`$, the solution set of #727 differs by a set of natural density zero from the set of $`n`$ for which $`n+1,\ldots,n+k\in G`$.

## From a factorial witness to a run

Set $`A_k(n)=\prod_{i=1}^{k}(n+i)`$ and $`c_p(n)=v_p(B(n))`$. For $`m=n+j`$ with $`1\leq j\leq k`$ we have

```math
c_p(n)-c_p(m)\leq \max_{1\leq i\leq j}v_p(n+i)\leq v_p(A_k(n)).
```

Indeed the carry at level $`h`$ is the indicator of $`2(n\bmod p^h)\geq p^h`$, which is nondecreasing within each period modulo $`p^h`$. If the carry disappears between $`n`$ and $`m`$, the interval $`(n,m]`$ contains a multiple of $`p^h`$. Every contributing level $`h`$ is therefore bounded by the maximum in the inequality. If $`A_k(n)^2\mid B(n)`$, then $`c_p(m)\geq v_p(A_k(n))\geq v_p(m)`$ for every prime $`p`$. Hence all $`k`$ shifts lie in $`G`$.

## At large primes the shift identity is exact

Suppose $`p>2k`$ divides $`m=n+j`$, and write $`e=v_p(m)`$. No other shift in the block is divisible by $`p`$. For $`h\leq e`$, the carry at level $`h`$ for $`m`$ is zero, while $`n=m-j`$ has residue $`p^h-j`$ and therefore has a carry. For $`h>e`$, the residue of $`m`$ modulo $`p^h`$ is a positive multiple of $`p^e`$. Its distance from the midpoint $`p^h/2`$ is at least $`p^e/2>j`$, since $`p`$ is odd. Subtracting $`j`$ crosses neither that midpoint nor zero, so it preserves the carry. Thus

```math
c_p(n)=c_p(m)+e,
\qquad
c_p(n)\geq 2v_p(A_k(n))\ \Longleftrightarrow\ c_p(m)\geq v_p(m).
```

This holds for every shift valuation $`e`$, including prime powers.

## Putting a factorial witness inside a long run

Fix $`k`$. For each prime $`p\leq2k`$, choose $`L_p`$ with $`p^{L_p}>k`$ and put $`E_p=v_p(k!)`$. Require

```math
n\equiv p^{L_p}(p^{2E_p}-1)\pmod {p^{L_p+2E_p}}.
```

The first $`L_p`$ digits of $`n`$ are zero, so $`v_p(n+i)=v_p(i)`$ for every $`1\leq i\leq k`$. The next $`2E_p`$ digits are all $`p-1`$, and each supplies a carry. Therefore this class ensures $`c_p(n)\geq2v_p(A_k(n))`$, also when $`E_p=0`$. The Chinese remainder theorem gives one class modulo the product $`Q`$ of these moduli.

Any run of at least $`Q+k`$ consecutive positive integers in $`G`$ includes a starting point $`n`$ in that class with all $`k`$ successors still in the run. The prescribed class handles the small primes, and the exact shift identity handles every other prime. Arbitrarily long runs give arbitrarily many such starting points by taking as many disjoint subintervals of length $`Q+k`$ as desired. This proves the universal equivalence.

## Density and the role of consecutive runs

For fixed $`k`$ the first part shows that every factorial witness is a run. The second part shows that a run fails to be a factorial witness only if some prime $`p\leq2k`$ blocks the factorial inequality. For each such prime the blocked integers have natural density zero by the fixed-prime argument in [the carry count](prime-exponents.md). This proves the density statement.

Ordinary positive density gives long arithmetic progressions inside $`G`$ with a variable common difference. The reduction requires common difference one. The reduction asks for a joint configuration in the explicit set $`G`$, and one may work directly on that set without tracking the small-prime factorial constraints at every proposed starting point.
