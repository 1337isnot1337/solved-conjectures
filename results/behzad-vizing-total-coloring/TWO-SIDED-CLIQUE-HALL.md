# Behzad–Vizing Total Colouring Conjecture: two-sided clique palettes and two-axis Hall

**Status: finite Type 1 proof, directly self-audited.** The target is ordinary Behzad–Vizing, but this proves a specified structural class only, with no independent review or priority claim.

Suppose the two sides $`X,Y`$ of a partition each induce a disjoint union of $`K_q`$'s, with $`q`$ odd. Let $`F`$ be the bipartite crossing graph and $`D`$ the maximum degree of the dependency graph on $`Y`$-cliques, joined when they meet a common $`X`$-clique through $`F`$. Fix $`0<\eta<1/2`$ and an integer $`h\ge1`$. Assume each vertex of $`X`$ has at most $`h`$ neighbours in any one $`Y`$-clique. For each $`y\in Y`$, let $`k_i(y)=|N_F(y)\cap X_i|`$ for $`X`$-cliques $`X_i`$. Assume
```math
\prod_i(1-k_i(y)/q)\ge\tfrac12+\eta\quad(y\in Y),\qquad
e(D+1)\,2q\exp(-\eta^2q/(4h^2))\le1.
```
Then $`G`$ is Type 1. Fixed $`h,\eta`$ and polynomial $`\Delta(F)`$ imply the second condition for large $`q`$. The first allows crossing degree on $`Y`$ of linear order in $`q`$: if $`k_i(y)\le\rho q`$ and $`\sum_i k_i(y)\le(1-\rho)q\log(1/(\tfrac12+\eta))`$, it follows from $`-\log(1-x)\le x/(1-\rho)`$. The conditions are deliberately asymmetric and do not require a uniform maximum-degree bound on $`X`$ in terms of $`q`$ if the actual dependency degree is small.

## Proof

Assign independent uniform permutations of $`[q]`$ to the vertices of the $`X`$-cliques. For each $`Y`$-clique $`C`$ form an auxiliary bipartite graph with parts $`C,[q]`$, joining $`y,c`$ when $`c`$ is absent from the $`F`$-neighbours of $`y`$. A perfect matching here colours all vertices of $`C`$ distinctly while respecting crossing edges. It suffices for every row and column to have degree at least $`q/2`$. In fact a subset of at most $`q/2`$ rows has enough neighbours by its own minimum degree, and a subset of more than $`q/2`$ rows has every column as a neighbour by the column minimum degree.

A fixed row has expected degree at least $`(1/2+\eta)q`$. Its absence indicators over the colours are negatively associated: for each $`X_i`$ a uniform fixed-size sample of colours is excluded, and the independent union and disjoint-block products preserve negative association (Joag-Dev and Proschan). Consequently, for the row sum $`Z`$ and $`0\le\lambda\le1`$,
```math
\mathbb E e^{-\lambda(Z-\mathbb E Z)}\le e^{q\lambda^2}.
```
Indeed the decreasing factors satisfy the product inequality; a single Bernoulli centred variable lies in $`[-1,1]`$ and has mean zero, so $`e^z\le1+z+z^2`$ on $`[-1,1]`$ bounds each expected factor by $`e^{\lambda^2}`$. Taking $`\lambda=\eta/2`$ bounds the lower-tail probability at $`q/2`$ by $`\exp(-\eta^2q/4)`$.

For a fixed column $`c`$, the $`X`$ vertices receiving $`c`$, one per $`X_i`$, are independently uniform. Write $`U_i`$ for the set of neighbours in $`C`$ of that selected vertex; $`|U_i|\le h`$. Here $`Z=q-|\bigcup U_i|`$, and again $`\mathbb E Z\ge(1/2+\eta)q`$ by the row-by-row absence probabilities. Let $`p_i=\Pr(U_i\ne\varnothing)`$. We have
```math
\sum_i p_i\le\frac{e_F(C,X)}q\le q.
```
The first inequality holds because every eligible selected vertex with a neighbour is counted by at least one crossing edge. For the second, the product condition implies $`d_F(y)/q\le-\log(1/2+\eta)<1`$ for each $`y`$, by $`\log(1-x)\le-x`$.

Reveal the $`U_i`$ one by one. In the Doob martingale for $`Z`$, let $`g(U)`$ be the expected value after revealing $`U_i=U`$, with previous choices fixed and future choices averaged, and let $`D_i=g(U_i)-\mathbb E[g(U_i)\mid\text{past}]`$. Taking $`g(\varnothing)`$ as a reference (whether or not the empty outcome has positive probability), adding $`U`$ can only reduce the uncovered count and by at most $`h`$. Hence $`|D_i|\le h`$ and its conditional variance is at most $`\mathbb E[(g(U_i)-g(\varnothing))^2\mid\text{past}]\le h^2p_i`$. The same elementary exponential inequality and centering give
```math
\mathbb E[e^{-\lambda D_i}\mid\text{past}]\le e^{\lambda^2 h^2p_i}\quad(0\le\lambda h\le1).
```
Iterate and apply Markov with $`\lambda=\eta/(2h^2)`$. The probability that the column has degree less than $`q/2`$ is at most $`\exp(-\eta^2q/(4h^2))`$. This argument does not assume independent entries or negatively associated rows within the column.

For each $`Y`$-clique the union bound over its $`2q`$ rows and columns gives the stated probability. An event only uses permutations of the $`X`$-cliques it meets, so the symmetric Lovász Local Lemma applies to the stated dependency graph. If $`D=0`$ the events are independent; the probability bound is below one. For fixed $`h`$ and polynomial maximum degree one can bound $`D\le q^2\Delta(F)^2`$.

Choose the perfect matchings. Each original clique now has distinct vertex colours from $`[q]`$, and adjacent vertices across the crossing graph have different colours. The canonical modular total colouring of an odd $`K_q`$ can realize any prescribed bijection on its vertex colours by a label permutation; use it independently for each clique. Kőnig edge-colours $`F`$ in a disjoint palette of $`\Delta(F)`$ colours. All constraints are satisfied, and $`\Delta(G)=q-1+\Delta(F)`$, so the colour count is exactly $`\Delta(G)+1`$.

## Scope and source comparison

The auxiliary vertex assignment is a strong colouring of the bipartite crossing graph with the *specified* clique blocks. General strong-colouring and permutation-Local-Lemma methods are prior art, including [Haxell's strong-colouring theorem](https://www.cambridge.org/core/journals/combinatorics-probability-and-computing/article/abs/on-the-strong-chromatic-number/943BC5E191E2E3ED8624880CA2962604) and [Johansson–Johansson–Markström](https://doi.org/10.1002/jgt.20300). Those global maximum-degree theorems do not give the stated asymmetric row/column criterion. The present sufficient condition is asymmetric and uses both axes of a random Hall matrix, with a column exposure variance bound rather than independence across entries. It does not resolve strong colouring in general or ordinary total colouring in general. The earlier [permuted-palette proof](https://github.com/1337isnot1337/solved-conjectures/blob/76a4058bf11a5670d9354b7cb6c10f1091418dcf/research/behzad-vizing-permuted-palettes.md) needs only one available colour at each independent vertex and imposes no distinctness across a right clique. The broader Chen–Folz–Shan v66 large-degree claim concerns Delta+2 existence, not this Type 1 result. A bounded targeted search did not verify an earlier statement of the exact condition. Audit: exponent centring uses the row marginals and the column conditional variance separately, the union bound is local to a clique, and the final Hall argument checks both axes. No priority or independent review.
