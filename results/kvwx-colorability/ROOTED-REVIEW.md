# Review of the rooted-block proof of Conjecture 19

OpenAI Codex and Cinna Davis, 26 December 2026

The written argument proves the weak-separation bound in Conjecture 19 of Kothari, Vempala, Wein and Xu for $`D=\lfloor(\log n)^{3/2}\rfloor`$. Equation numbers below refer to <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/kvwx-colorability/ROOTED.md> unless a source is named. For the relation to exact independence see <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/kvwx-colorability/README.md>.

OpenAI Codex developed the argument. One independent OpenAI Codex reviewer reconstructed the squared-moment estimate and checked the source statement. A second checked the use of the same construction for individual moments through $`\lceil(\log n)^6\rceil`$ in the exact-independence argument. Both reviews concern the coefficients $`c_B=(-1)^{e_B+1}3^{e_B}/(v_B q^{v_B-1})`$ and the conditional normalization in (5). The checks below are by hand. The reviews cover the written argument. The main theorem was later [proved in Lean](FORMALIZATION.md).

## The published question

Pravesh Kothari, Santosh S. Vempala, Alexander S. Wein and Jeff Xu, *Is Planted Coloring Easier than Planted Clique?*, COLT 2023, PMLR 195, pp. 5343–5372, <https://proceedings.mlr.press/v195/kothari23a.html>, state Conjecture 19 on <https://proceedings.mlr.press/v195/kothari23a/kothari23a.pdf#page=13>. The preprint calls it Conjecture 2.19, <https://arxiv.org/pdf/2303.00252#page=9>.

For each fixed $`\varepsilon>0`$ and integer sequence $`q\ge n^{1/2+\varepsilon}`$, the question asks for some $`D=\omega(\log n)`$ excluding weak separation of $`Q=G(n,1/2)`$ from the full set $`R_q`$ of $`q`$-colorable graphs. By Definition 11, <https://proceedings.mlr.press/v195/kothari23a/kothari23a.pdf#page=11>, a weak separator is at least one on $`R_q`$, has mean zero under $`Q`$ and has bounded second moment there. Requiring the second moment to tend to zero would test only strong separation after centering.

The Walsh basis gives a direct check of the normalization in equation (1) of the paper, <https://proceedings.mlr.press/v195/kothari23a/kothari23a.pdf#page=6>. Let $`P`$ be the constructed law and $`\mu_F=\mathbb E_P\chi_F`$ the expected product of the signs on the edge set $`F`$. The expectation functional on polynomials of degree at most $`D`$ has coefficient vector $`(\mu_F)_{|F|\le D}`$ in the orthonormal basis of sign products under $`Q`$. Hence

```math
\mathrm{Adv}_{\le D}(P,Q)^2
=1+\sum_{1\le |F|\le D}\mu_F^2 .
```

The constant coordinate drops out for a centered polynomial. Equation (1) of the rooted-block proof therefore forces its mean under $`P`$ to be $`o(1)`$ whenever its second moment under $`Q`$ is bounded. Support on $`R_q`$ forces a separator's mean to be at least one. This is the implication in Proposition 14. No bound on the separator's variance under $`P`$ is needed.

Theorems 16 and 17, <https://proceedings.mlr.press/v195/kothari23a/kothari23a.pdf#page=12>, give strong separation in degree $`O_c(\log n)`$ for $`q\le c\sqrt n`$ with fixed $`0\lt c\lt1/2`$, and exclude weak separation for $`q\ge n^{2/3+\varepsilon}`$ in degrees $`o((\log n/\log\log n)^2)`$. The rooted-block proof reaches the exponent $`1/2+\varepsilon`$ at the specified superlogarithmic degree. It leaves open the behavior for general sequences just above $`\sqrt n`$ with no fixed exponent gap.

## Checks on the construction

**Conditioning.** The mean of each signed row density is one for every fixed background $`X`$, since every nonconstant term contains a row variable to the first power. Distinct collections may have the same row variables. Orthogonality for the second moment is valid in the *joint* signs because the background variables recover the other edges of each block. The degree cutoff $`M=\binom{T+1}2`$ is fixed before $`n`$ grows. These facts give the small joint norm needed to bound the average negative mass.

The conditional negative masses in different rows can be correlated. In each telescoping term only the changed row needs an averaged bound. The other conditional norms are bounded pointwise by $`C_T n^T`$, and rows outside the test integrate to one. Even with $`D_*=\lceil(\log n)^6\rceil`$, the loss $`\exp(O_T(D_*\log n))`$ times $`\exp(-n^c)`$ is $`o(n^{-2D_*})`$. Normalization preserves the forced absence of like-color edges.

**Hidden vertices.** Let $`h`$ count distinct hidden labels and $`u`$ count pairs of a hidden vertex and a block occurrence containing it. The bound $`u\ge2h`$ covers the cost of assigning hidden labels. To exclude hidden vertices from trees one needs the repeated occurrence of a particular edge. If a visible vertex is adjacent to a hidden one in a selected block, parity supplies another block with that very edge in the same visible incidence component. Each block with hidden vertices has at least two visible attachments by vertex biconnectivity and the absence of hidden neighbors at the root. The resulting subgraph has minimum degree two, which rules out a tree. Hidden labels shared across components are counted globally.

**Cancellation.** Two pieces sharing two visible vertices would already make a four-cycle in the incidence graph. In a tree, background parity thus identifies every nonroot edge with exactly one test tag. Splitting at shared vertices leaves the maximal test blocks, with connected groups of equality blocks forming the equality pieces. Every choice of equality or a root on each block fits the row cutoff when $`a\le T+1`$ vertices occur. At a shared root these blocks form one unordered row collection. There is no factorial multiplier. Conditional on the equalities, each inequality has failure probability $`1/q`$, since a path of equality edges between its endpoints would cross block boundaries on a cycle. The union bound suffices even when these failures are dependent.

For a block with $`e`$ edges and $`v`$ vertices the $`v`$ root choices with their tags contribute $`(-1)^{e+1}q^{-(v-1)}`$, canceling the equality coefficient of opposite sign. The sum left by the inequalities is $`O_T(q^{-a})`$. This grouping is made in the signed expansion, with the list of small tree components and all outside choices fixed. The outside data can use neither a vertex nor a background edge of such a tree. No factorization between two cyclic components is assumed.

**Two degree ranges.** A large tree on $`a>T+1`$ vertices has $`\varepsilon a\ge1+2\varepsilon`$. Thus the visible factor for any component on $`a`$ vertices is at most $`n^{-(1/2+\varepsilon/2)a}`$ after grouping, apart from numerical coefficients. With $`t`$ visible vertices and $`m`$ test edges, at most $`Tt`$ nonroot positions and $`4^m`$ choices of equality or tag give the loss $`\exp(O_T(t\log(2+t)+m))`$. The actual hidden assignments cost at most $`n^h q^{-u}\le1`$ including their weights. None of the row polynomials depends on the chosen test or its size.

This yields Lemma 1 throughout the larger range. The empty moment is one. At the smaller $`D`$, the bound $`m\le t\sqrt D`$ makes both the exponential loss and the number of tests on a *fixed* set of endpoints $`n^{o(t)}`$. Choosing the endpoints still costs up to $`n^t`$, canceled by the first $`n^{-t}`$ in the squared estimate. The larger range would give $`\sqrt{D_*}`$ of order $`(\log n)^3`$, so that last simplification would be unjustified there.

## Checks on small graphs

Use the signed rows, write $`x=1/q`$, and assume $`q\lt n`$. A singleton outward tag has row mean $`3x/2`$. Every block with at least three vertices has root degree at least two. Thus one edge has signed mean

```math
-x+(1-x)(2/3)(3x/2)=-x^2 .
```

By (6) its mean after normalization is $`-x^2+o(n^{-2})`$, still negative. The exact law requires the further change of density in <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/kvwx-colorability/EXACT.md>.

To check cycles of lengths $`j=3,4`$, first retain only single-edge blocks. Given the colors, the edge factors after averaging tags are $`-1`$ for equal colors and $`x`$ otherwise. The matrix of these factors has eigenvalues $`-x`$ and $`-1-x`$ with multiplicities one and $`q-1`$. Taking traces of powers, first with this matrix and then with the zero-diagonal, unit off-diagonal matrix, gives the baseline moment $`m_j`$ and the probability $`p_j`$ of proper coloring,

```math
m_j=x^j\big((-x)^j+(q-1)(-1-x)^j\big),
\qquad
p_j=(1-x)^j+(-1)^j(x^{j-1}-x^j).
```

A larger block in one row requires both incident cycle edges to point out. After deleting the root the block contains a path between its two neighbors. If this is the only such row, background tags must supply the entire remaining path around the cycle. Thus the block is the cycle and all cycle edges must join different colors. On a triangle the three possible roots add $`p_3 x^2`$, giving

```math
\widetilde\mu_{C_3}=m_3+p_3 x^2=-5x^3+2x^4+2x^5 .
```

On a four-cycle one such row adds $`-p_4 x^3`$. Two such rows must have opposite roots, since adjacent roots would require opposite tags on their common edge. All four tags now point out of those roots, so parity forces identical nonroot edge sets avoiding both roots. If there are no hidden vertices, both blocks are triangles on their root and the common neighbors. This adds $`2p_4\,3^{-4}(9x^2)^2=2p_4 x^4`$.

With exactly one hidden vertex of a specified label, that vertex must have degree at least two in each block. The common remainder must therefore join it to both neighbors and may include the edge between them. The paired blocks are either two four-cycles or two copies of a four-cycle with a chord. Their combined contribution for that hidden label is

```math
2p_4\,3^{-4}(3^8+3^{10})x^6/16=(405/4)p_4 x^6 .
```

More generally $`\ell\ge1`$ additional vertices give at most $`O_T(n^\ell x^{4+2\ell})`$ in absolute value, since the two blocks have the same remainder. As $`nx^2=o(1)`$, the result is

```math
\widetilde\mu_{C_4}
=m_4+p_4\big(-x^3+2x^4+O_T(nx^6)\big)
=9x^4+O_T(x^5+nx^6).
```

The term of order $`q^{-3}`$ cancels. Multiplying by $`n^2`$, the scale for the normalized four-cycle sum, gives $`o(1)`$.

## Comparison with earlier work

**Algebraic corrections.** Aaron Potechin and Jeff Xu, *Sum-of-Squares Lower Bounds for Coloring Random Graphs*, STOC 2025, <https://doi.org/10.1145/3717823.3718151>, prove a lower bound on the degree of a sum-of-squares proof of noncolorability for a typical graph. Xu's thesis writes the desired Fourier sum as (8.1) at <https://csd-web-01.andrew.cmu.edu/sites/default/files/phd-thesis/CMU-CS-25-137.pdf#page=301> and discusses the difficulty of finding a planted law at <https://csd-web-01.andrew.cmu.edu/sites/default/files/phd-thesis/CMU-CS-25-137.pdf#page=304>.

Section 8.3.3 gives a precedent for the cancellation in (8). On a triangle the correction is distributed across proper colorings to cancel the other contributions, <https://csd-web-01.andrew.cmu.edu/sites/default/files/phd-thesis/CMU-CS-25-137.pdf#page=310>. The discussion then imposes factorization over connected components and treats mixed colorings recursively by removing monochromatic edges, <https://csd-web-01.andrew.cmu.edu/sites/default/files/phd-thesis/CMU-CS-25-137.pdf#page=313>. A pseudoexpectation on the colors of a given graph need not give a probability distribution over colorable graphs. The rooted-block proof must realize the coefficients using actual signs, control shared background variables and justify positivity. The degrees in Conjecture 19 refer to polynomials in the graph edges. Alexander S. Wein also records the gap for low-degree refutation in item 4 at <https://arxiv.org/pdf/2506.10748#page=50>.

**The four-cycle obstruction.** The two-label model in Definition 18 of the COLT paper has a signed four-cycle obstruction below the $`n^{2/3}`$ scale. The December 2024 AIM workshop, <https://aimath.org/workshops/lowdegreecomplexity/>, considered the more general model below. The discussion appears in the indexed report under “Refuting Colorability,” <https://aimath.org/pastworkshops/lowdegreecomplexityrep.pdf#page=3>. The original report URL returned 404 on direct retrieval, so we give the calculation here.

Suppose each vertex independently draws a community label from the same finite distribution $`(p_i)`$. The communities split into at most $`q`$ color classes. Edges are independent given the labels, with conditional mean sign $`K_{ij}=K_{ji}`$ for labels $`i,j`$, equal to $`-1`$ within a color class. Put $`A_{ij}=\sqrt{p_i p_j}K_{ij}`$. Summing over the four labels shows that a fixed four-cycle has moment $`\mathop{\mathrm{tr}}(A^4)`$. For each class $`C`$ of positive mass $`w_C`$ put $`u_C(i)=\mathbf 1_{\{i\in C\}}\sqrt{p_i/w_C}`$. These vectors are orthonormal and $`u_C^\top A u_C=-w_C`$. Convexity of the fourth power in the spectral decomposition gives

```math
\mathop{\mathrm{tr}}(A^4)
\ge\sum_C u_C^\top A^4u_C
\ge\sum_C w_C^4
\ge q^{-3}.
```

Under $`Q`$ the sum over distinct four-cycles has mean zero and variance $`3\binom n4`$ by orthogonality. The difference in means in units of this standard deviation is at least $`\sqrt{3\binom n4}/q^3`$, which diverges for $`q=o(n^{2/3})`$. This prevents such models from satisfying the squared-moment bound (1). It gives no separator valid on *every* colorable graph. In (4) the row at a vertex can depend on the background signs between its neighbors, so the conditional product used in the trace calculation is unavailable.

**Other comparisons.** Bangachev and Bresler compare a spherical random geometric graph with a variant of planted coloring in a regime where the geometric graph can itself be distinguished from the uniform law, <https://arxiv.org/pdf/2402.12589#page=13>. Mosievskiy and Reyzin study multiple disjoint planted structures with total planted size below $`\sqrt n`$, <https://arxiv.org/abs/2604.07278>. Complementing a proper coloring gives cliques covering *all* $`n`$ vertices. The expander problem at <https://arxiv.org/abs/2608.02338> asks for recovery of a planted color.

**Ramsey scope.** For $`0\lt\varepsilon\lt1/2`$ and $`q=\lceil n^{1/2+\varepsilon}\rceil`$, every graph in $`R_q`$ has an independent set of size at least $`\lceil n/q\rceil`$. A weak separator for all graphs containing a clique or independent set of size $`k\le\lceil n/q\rceil`$ would therefore work on $`R_q`$. At the degree of (1) this consequence already follows from planting a single clique, by Remark 15 at <https://proceedings.mlr.press/v195/kothari23a/kothari23a.pdf#page=12>, since $`\lceil n/q\rceil\le n^{1/2-\varepsilon/2}`$ eventually and $`D=o((\log n/\log\log n)^2)`$. One large independent set alone does not give a proper coloring with $`q`$ colors, as the other vertices might form a clique. The construction addresses a polynomial test and gives no deterministic Ramsey graph for Erdős problem 78, <https://www.erdosproblems.com/78>.

## Extent of the literature search

The search on 26 December 2026 used both conjecture numbers, the authors' names, arXiv 2303.00252, quiet planting, low-degree refutation, signed cycles, color-splittable models and edge independence. It covered the authors' publication lists, arXiv, Semantic Scholar citations, DataCite deposits, Hexagon, Palomar, the OpenAI mathematics catalogue and indexed problem and proof repositories. The repository checks included the two branches of this collection, issues and pull requests, Formal Conjectures, Formalpedia, Open Math Agents, the Omega Institute tracker and Principia Math.

No matching earlier resolution was identified in the material examined. Semantic Scholar returned 20 citation records, with incomplete abstracts. OpenAlex reported 36 citations but rate-limited the list, so the two counts could not be reconciled. Direct retrieval of <https://conjectures.io/results> failed. Some repository listings were truncated, and indexed searches can miss nondefault branches. These searches do not establish priority.
