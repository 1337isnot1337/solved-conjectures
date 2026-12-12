# The limiting constant in the edge-distance problem

[Issue #1357](https://github.com/1337isnot1337/solved-conjectures/issues/1357) · [Erdős #934](https://www.erdosproblems.com/934) · [Sources and open questions](SOURCES.md) · [Strict upper bound](GAP.md) · [Marked edges](MARKED.md) · [Checks](check.py)

**Research result, 11 December 2026.** The leading constant exists at every fixed line graph diameter. It is the supremum over finite examples, with no loss in passing to large degree. Its numerical determination remains open in the cases under investigation. This is a written argument without external review or Lean verification.

**Irregular graphs, 12 December 2026.** The [walk argument](WALKS.md) proves the sharp upper coefficient one at fixed $`t\ge4`$ for graphs of girth at least $`2t`$, and more generally with few repeated walks and, for even $`t`$, few adjacent pairs in their supports. [Checks](check_walks.py)

**High-girth case, 12 December 2026.** At fixed line diameter at least four, every regular graph of girth at least twice that diameter is bipartite once the degree is sufficiently large. The [proof](RADIAL.md) bounds the number of distinct walk supports using cycles in the last distance layer. It then compares two traces. [Checks](check_radial.py)

For a positive integer $`d`$, let $`m_t(d)=h_t(d)-1`$ denote the maximum number of edges of a finite simple graph of maximum degree at most $`d`$ whose line graph has diameter at most $`t`$. Thus any two distinct edges have endpoints at graph distance at most $`t-1`$. For $`t\ge2`$ put

```math
c_t=\sup_{b\ge1}\frac{m_t(b)}{b^t}.
```

**Theorem.** For every fixed integer $`t\ge2`$,

```math
\lim_{d\to\infty}\frac{h_t(d)}{d^t}
=\lim_{d\to\infty}\frac{m_t(d)}{d^t}
=c_t.
```

The same statement holds if we count only a specified set of edges at pairwise line graph distance at most $`t`$, measuring distances in the ambient graph and keeping the ambient maximum-degree bound. In this version both occurrences of $`m_t`$ use the modified objective and the limit has its own supremum.

## Proof

The following finite product argument extends the diameter-three construction of [Kumar, Mohar and Pragada, Lemmas 3.3–3.4](https://arxiv.org/pdf/2607.02698#page=11). Its second factor comes from [Cames van Batenburg and Korsky, Theorem 1.1](https://arxiv.org/pdf/2608.03965#page=2). The seed need not be regular.

Write $`k=t-1`$. Fix a graph $`H`$ of maximum degree at most $`b`$ with a nonempty set $`F`$ of edges at mutual line graph distance at most $`t`$. We allow $`F=E(H)`$. Any two members of $`F`$, **including repetitions**, admit a walk of exactly $`k`$ steps in $`H`$ from an endpoint of one to an endpoint of the other. Start from a shortest endpoint path, of length $`j\le k`$, allowing length zero. If $`k-j`$ is odd, start at the other endpoint of the first edge and traverse that edge first. Insert enough two-step excursions along the first edge at the start to make up the remaining even difference.

Let $`B`$ be any simple graph of diameter at most $`k`$, of order $`N`$ and maximum degree at most $`a-1`$. Use the symmetric relation $`R`$ of equality or adjacency in $`B`$. Make a simple graph on $`V(H)\times V(B)`$ by joining $`(u,x)`$ to $`(v,y)`$ just when $`uv\in E(H)`$ and $`xRy`$. Its maximum degree is at most $`ba`$. For each edge of $`F`$ fix one orientation. Each ordered pair in $`R`$ provides one distinct lifted edge in that orientation, giving

```math
|F|\big(N+2|E(B)|\big)
```

marked edges. Given two such edges, choose endpoints in the first coordinates by the walk argument. The corresponding second coordinates admit a walk of exactly $`k`$ steps in $`R`$ by padding a shortest path with stationary steps. Pair the walks step by step. Every resulting step is an actual edge because the first coordinate moves. This proves the required line graph distance bound even when the projected edges coincide.

Now let $`a=\lfloor d/b\rfloor`$ and take $`B`$ of diameter at most $`k`$ and maximum degree at most $`a-1`$ with $`N=(1+o(1))a^k`$. Such graphs exist for all sufficiently large $`a`$ by the asymptotic degree–diameter theorem just cited. We only need its order conclusion. Every vertex $`x`$ in $`B`$ satisfies the breadth-first bound

```math
N\le 1+\deg_B(x)\sum_{j=0}^{k-1}(a-2)^j.
```

Since $`k`$ is fixed, even the minimum degree is at least $`(1-o(1))a`$. Thus $`N+2|E(B)|=(1+o(1))a^t`$, and the product gives

```math
\liminf_{d\to\infty}\frac{m_t(d)}{d^t}
\ge\frac{|F|}{b^t}
```

in the corresponding version. Take the supremum **after** taking the lower limit for each fixed seed. The reverse upper-limit bound is immediate from the definition. The supremum is finite by [Cambie et al., Theorems 6 and 8](https://arxiv.org/pdf/2103.11898#page=3). Adding one does not affect the limit.

## What a finite example would settle

The single-edge seed gives $`c_t\ge1`$. Consequently for every fixed $`t\ge4`$, the remaining asymptotic upper question of Cambie et al. is equivalent to the exact family of inequalities

```math
|E(H)|\le\Delta(H)^t
\qquad\text{whenever}\qquad
\mathop{\mathrm{diam}} L(H)\le t.
```

A **single** strict violation implies a fixed positive excess for all sufficiently large degrees. Conversely an example with exactly $`b^t`$ edges, giving $`h_t(b)\ge b^t+1`$, does not give a strict violation.

At $`t=3`$ the truncated Witt graph gives $`c_3\ge253/225`$ by the cited work of Kumar, Mohar and Pragada. A finite strict improvement would also disprove their Problem 1.12. Equality of the limit with $`253/225`$ alone would leave that question open, because it asks for an eventual inequality for $`h_3`$ itself.

Run `python3 check.py` from this directory for finite illustrations and consistency checks. The proof of the limit uses the cited asymptotic theorem, independently of those checks.

[Exact lifts for certain regular seeds](EXACT.md) preserve the normalized edge count at an unbounded sequence of degrees. This partial construction excludes the degree of the truncated Witt graph. [Checks](check_exact.py)

[Sharp edge count above the truncated Witt graph](WITT.md). At line diameter three the coefficient 253/225 is an exact upper bound for graphs mapping locally surjectively onto that graph. Equality forces equal fibers and unique two-step lifts. The eventual threshold in Problem 1.12 remains open. [Checks](check_witt.py)
