# A lower bound for Property B on a prescribed number of vertices

OpenAI Codex and Cinna Davis · 27 December 2026 · <https://github.com/1337isnot1337/solved-conjectures/issues/1607>

Write $`m(n,N)`$ for the smallest number of edges in an $`n`$-uniform hypergraph without a proper two-coloring on $`N`$ vertices. Allow isolated vertices. The same parameter occurs for list colorings with a palette of $`N`$ colors, see Section 2 of <https://arxiv.org/pdf/1507.03495#page=5> . Put

```math
 D(n,N)=\binom{N}{n}\bigg/\binom{\lceil N/2\rceil}{n},
 \qquad k=\min\{n,N/n\}.
```

**Theorem.** There is an absolute $`c>0`$ such that for $`n\ge2`$ and $`N\ge2n-1`$,

```math
 m(n,N)\ge c\sqrt{k}\,D(n,N).                                         \tag{1}
```

A balanced random coloring alone gives $`D(n,N)/2`$. We keep this dependence on $`N`$ by balancing just part of the coloring. We leave about $`k`$ vertices free per edge. On the remaining vertices the forbidden sets have different sizes, and each has just one forbidden color. We extend the argument of <https://github.com/1337isnot1337/solved-conjectures/blob/e27443ab956ecdcfd5eef8e22b917834d36c2bf2/results/erdos-901-property-b/ROUNDS.md> (called *Rounds* below) to these constraints.

For another proof of the uniform square-root bound see Harsha Antham’s manuscript at <https://github.com/SoloSquader/property-b-square-root-bound-lean/blob/v1.0.0/paper/main.tex> and his report at <https://github.com/1337isnot1337/solved-conjectures/issues/1607#issuecomment-8109560762> . That proof uses a minimum-cost choice between two destinations for each active edge. The extension here uses the query tree from *Rounds*.

For example, fix $`A>0`$ and take $`N=\lfloor n^2/(A\log n)\rfloor`$. Then (1) gives

```math
 m(n,N)\gg_A 2^n n^{(1+A)/2}/\sqrt{\log n}.
```

Indeed $`\log D(n,N)=n\log 2+\binom n2/N+O(n/N+n^3/N^2)`$ in this range by expanding the falling factorials. Also $`m(n,N)\le C2^n\sqrt n`$ for fixed $`C`$ requires $`N=\Omega_C(n^2)`$. To see this, use

```math
 \log(D(n,N)/2^n)\ge \frac{\binom n2-n}{N}
```

by comparing the $`j`$th factor $`(N-j)/(2\lceil N/2\rceil-2j)`$ with one, using $`-\log(1-z)\ge z`$ on $`z=(j-1)/(N-j)`$ for $`j\ge1`$ and $`\log(N/(N+1))\ge-1/N`$ for $`j=0`$. If $`n^2/N`$ diverges the exponential gain dominates the factor $`\sqrt{k/n}`$.

For $`N\ge n^2`$ the order of this lower bound is still $`2^n\sqrt n`$. The unrestricted order in <https://www.erdosproblems.com/901> and the suggestion $`n2^n`$ on page 610 of <https://users.renyi.hu/~p_erdos/1975-34.pdf#page=2> remain open here.

## 1. A signed estimate for a narrow range of sizes

Let $`s`$ be a large integer, $`L=\log s`$, $`b=\log L`$, and let $`0\le\Delta\le s/L`$. On a finite set take indexed families $`\mathcal A,\mathcal B`$ of rows of sizes between $`s`$ and $`s+\Delta`$. A row in $`\mathcal A`$ forbids all positive, one in $`\mathcal B`$ forbids all negative. Denote the two sums of $`2^{-|E|}`$ by $`M_A,M_B`$. Put

```math
 l=1/2-L/(4s),\qquad h=1-l,\qquad
 m_A=2^s M_A,\qquad m_B=2^s M_B .
```

**Lemma.** If $`M_A,M_B\le c_0\sqrt s`$ with $`c_0=10^{-30}`$, the following procedure satisfies the rows with probability at least $`0.9`$. Give the vertices independent uniform ranks in $`[0,1]`$. Put positive signs below $`l`$ and negative signs above $`h`$. Process the middle in increasing order, using a positive sign unless it completes an all-positive row of $`\mathcal A`$.

In particular an extra row of size $`f`$ with a single forbidden sign can be violated with probability at most $`h^f`$, whether or not it belongs to the two indexed families. This last bound uses only the two outer intervals. It allows even an empty extra row.

### 1.1. The cut and the test weights

We give the changes to *Rounds* by section. For either family and $`l\le y\le h`$ we have, using its corresponding subscript,

```math
 \sum_E y^{|E|}\le 2m_A y^s
 \quad\text{or}\quad
 \sum_E y^{|E|}\le 2m_B y^s ,
```

since $`(2h)^\Delta\le e^{1/2}`$. Rows from $`\mathcal A`$ entirely below $`l`$ cost at most $`m_A l^s\le c_0`$. Otherwise these rows are all satisfied by the procedure. We can assume both families are nonempty, since the case without $`\mathcal A`$ costs at most $`m_B l^s`$ for the other family.

For $`F\in\mathcal B`$, $`f=|F|`$, take the links from $`\mathcal A`$ meeting $`F`$ just at one point. Use the thresholds $`b_x`$ of Section 1 of *Rounds*, with $`h`$ for an absent link and values clamped to $`[l,h]`$. A violation still requires $`T_x\ge b_x`$ at every point, since a high point automatically satisfies the inequality. Use

```math
 P_F=\prod_{x\in F}(1-b_x),\qquad
 R_F=\frac1f\sum_{x\in F}(1-b_x)^f .
```

Integrating the active-link bound $`\sum_{E\in\mathcal A} y^{|E|-1}`$ for the expected number of active vertices in $`F`$, and writing $`p=1-y`$, gives

```math
 \sum_F\mathbb E R_F\le m_B l^s+
 4m_A m_B\int_l^h(yp)^{s-1}\,dy\le c_0+8c_0^2 L .
```

Discard $`P_F\lt R_F/L`$ with the corresponding cost divided by $`L`$. Order the thresholds increasingly. The Jensen argument of Section 1 of *Rounds* with $`f`$ terms now gives some $`k\ge\lceil f/(4b)\rceil`$ with

```math
 f\log(1-b_k)\ge\log P_F+4\log(f/k)-6 .
```

Here and until the end of the lemma $`k`$ is a row index. The initial sum of deviations is at most $`(1/4+o(1))f`$ uniformly, since its logarithmic factor is at most $`\log(4bL)`$. Choose the first such index. Round its threshold up on an independently shifted grid of spacing $`1/s`$ as in *Rounds*, and use $`a=2^{-j}`$ with $`af/2\lt k\le af`$. The cost of rounding in the logarithm is at most $`4`$ for large $`s`$. At the resulting point $`y`$,

```math
 P_F\le e^{10}a^4(1-y)^f .                                            \tag{3}
```

For each scale discard $`y\ge h_a=1/2+(L+4\log a)/(4s)`$ at cost at most $`e^{10} c_0 a^2`$ since $`h_a>1/2`$. Also discard samples with more than $`as/256`$ early rows of $`\mathcal A`$ at $`h_a`$, at cost at most $`512 c_0 a`$. Here early means entirely below the indicated cut. For every retained test there are at least $`k`$ active vertices and at most $`as/256`$ early rows disjoint from $`F`$. As in *Rounds*, retain only these local necessities along with the choice of the cut and the box.

### 1.2. Query histories and terminal families

In Sections 2 and 3 of *Rounds* replace the initial weight $`1/m`$ per test by

```math
 \mu_F=2^{s-f}/m_B .
```

These weights sum to one. Use $`s`$ for the size parameter in the tree, $`a`$ as above, and keep the same likelihood $`Y_F=h^{-j_F}`$ if all queries of members of $`F`$ have ranks above $`l`$, zero otherwise. Here $`j_F`$ is the number queried in $`F`$. A family has weight $`\sum_F\mu_FY_F`$. In particular in the notation of those sections the terminal expression for $`S`$ is $`1+\sum_{F\in\mathcal G}\mu_FY_F/w`$ for starting weight $`w`$.

We use the covering and simultaneous estimates there. To check the dependence on the changes, the bound on the number queried in a counted test is the sum of the round allowances, at most $`as/64\le k/32`$. The branching rule, predictable spacing of squared weights and count of labels use only the round parameters. The conditional multiplier of $`S`$ is unchanged, with $`W_x`$ the current incident weight divided by $`wS`$. For each tilt by the individual likelihood ratio the factor $`\mu_F`$ cancels, and the estimate for a child is summed with the starting weights $`\mu_FY_F`$. Thus except on an event of probability at most $`0.01`$ the same coverage holds and the starting weight of a reached label satisfies $`w\le e^{-400r}`$ where $`r`$ is the sum of the positive refinement indices along its path. At each scale there are at most $`4^r`$ such labels. At a leaf the conditional expected number of remaining tests entirely above $`l`$ is at most

```math
 \sum_{F\in\mathcal G} h^f Y_F\le 2m_B h^s w\le2c_0s w .
```

Hence the leaf estimate there is still $`o(1)`$.

At a terminal history and a grid point $`l\le y\lt h_a`$, the bound corresponding to (5) of *Rounds* for an individual test is

```math
 P_F Y_F\le 2e^{10}a^4 p^s\,m_B\mu_FY_F.                               \tag{4}
```

As in that proof, the choice of the cut for each test depends only on its exterior and the grid. Redraw on $`F`$ from the ordinary conditional laws. With probability at least a half, at least $`k/8`$ active unqueried points are early, giving distinct early witnesses.

For a row $`E\in\mathcal A`$ the expected product in (6) of *Rounds* is now bounded by $`y^{|E|}\rho`$ with $`\rho=(y-l)/(yh)`$. Its likelihood up to a query is $`y^{-j_E}`$ on all answers being early, zero otherwise. Up to the first common query the product with $`Y_F`$ is a martingale and at that step its mean multiplier is $`\rho`$. Later it is a supermartingale. This gives the same discard of redraws with more than $`as/256`$ early rows meeting queried members of the test. Indeed after summing (4) and the product bound and allowing the factor two for a redraw, the cost per label and cut is

```math
 O\left(\frac{m_A m_B(yp)^s\rho}{as}\right)=O\left(\frac{M_A M_B\rho}{as}\right).
```

There are $`O(L)`$ cuts, $`O(s^{1/20})`$ expanded labels, $`a\ge1/(4b)`$ and $`\rho=O(L/s)`$, so this is $`o(1)`$ in total.

For an early set $`A`$, let $`U`$ count contained rows of $`\mathcal A`$ and $`m_x`$ count those through $`x`$. Take

```math
 \gamma_x(A)=\frac{s m_x(U-m_x)}{(s+U)(s+U-m_x)},\qquad
 \Gamma(A)=\sum_x\gamma_x(A) .
```

The retained redraws have $`U\ge k/8`$, $`U-m_x\ge k/16`$ for $`x\in F`$, and $`\sum_{x\in F\text{ unqueried}}m_x\ge U/2`$ by the two discard thresholds. Therefore

```math
 \sum_{x\in F\text{ unqueried}}\gamma_x(A)
 \ge\frac{sU}{2(s+U)}\frac{k}{16s+k}
 \ge\frac{k^2}{360s}\ge\frac{a^2s}{1440}.
```

Here $`as/2\lt k\le 2s`$. Each unqueried point has terminal incident weight at most $`wS d`$ with $`d=10^{16}(1+j+r)2^i/(as)`$ at depth $`i\le r`$. Multiplying (4) by the bound from the redraw and summing over tests yields at most

```math
 6000 e^{10}m_B p^s\frac{a^2d}{s}
 \mathbb E[\mathbf1_{\{\text{reached},\ w\le e^{-400r}\}} wS\Gamma(A)] .  \tag{5}
```

The expectation uses ordinary ranks. As in *Rounds* we keep only the local starting weight bound before conditioning.

### 1.3. Where unequal sizes affect the integral

For $`A\subseteq A'`$ we have

```math
 \Gamma(A)\le 2\Gamma(A')+\Delta U(A') .                               \tag{6}
```

Indeed set $`g_x=s(U-m_x)/(s+U-m_x)`$ and take any row $`C`$ of the first family. In $`(s+U)\Gamma(A)=\sum_x m_xg_x`$ the sum on $`C`$ is at most $`U\sum_{x\in C}g_x`$. For the rest use

```math
 \sum_{x\notin C}m_x
 \le\sum_{x\in C}(U-m_x)+\Delta U .
```

Multiplying by $`sU/(s+U)`$ bounds the sum outside $`C`$ by $`U\sum_{x\in C}g_x+\Delta U^2`$. Divide by $`s+U`$, use monotonicity of $`U/(s+U)`$ and $`g_x`$, and average over the rows contained in $`A'`$ to get (6). An empty larger family is immediate.

At a starting history the term $`S-1`$ is a convex combination of the terminal-to-starting likelihood ratios. Each tilt replaces the fresh rank $`t`$ at queries in its test by $`l+ht`$. Under this coupling the early set can only shrink. Thus the expectation in (5) is at most

```math
 e^{-400r}\mathbb E[3\Gamma(A)+\Delta U(A)] .
```

This uses (6) for the tilted contribution before averaging the ordinary conditional expectations over the starting histories.

Now $`A=A_y`$ includes each point independently with probability $`y`$. Write $`\Phi(u)=u^2/(s+u)`$ and $`f(y)=\mathbb E\Phi(U)`$. Differentiating the finite product expectation gives

```math
 y f'(y)-s f(y)=\mathbb E\left[
 \Gamma(A_y)+\left(\frac{\sum_xm_x}{U}-s\right)\Phi(U)\right]
 \ge\mathbb E\Gamma(A_y).
```

Use zero for the second term at $`U=0`$. In fact $`y f'`$ sums the expected losses on deleting present points, and subtracting $`m_x\Phi(U)/U`$ from each loss gives $`\gamma_x`$. The inequality uses the **minimum** row length. Consequently

```math
 \int_l^h y^{-s}\mathbb E\Gamma(A_y)\,\frac{dy}{y}\le h^{-s}f(h)\le2m_A,\qquad
 \int_l^h y^{-s}\Delta\mathbb E U(A_y)\,\frac{dy}{y}\le 2m_A\Delta\log(h/l)\le6m_A .
```

The second bound uses $`\Delta L/s\le1`$. Averaging the shifted grid gives $`s`$ times the integral in $`dy`$. Use $`(yp)^s\le4^{-s}`$ in (5). Summing as in Section 5 of *Rounds* gives a remaining probability bounded by

```math
 10^{26}\frac{M_A M_B}{s}
 \sum_{j,r\ge0}2^{-j}(1+j+r)8^r e^{-400r}\le 5\cdot10^{26}c_0^2 .
```

Together with the stated discards this proves the lemma.

## 2. A balanced restriction

Return to $`k=\min\{n,N/n\}`$. It suffices to consider $`k`$ sufficiently large. For bounded $`k`$, the elementary bound $`D(n,N)/2`$ suffices after adjusting the absolute constant. Assume therefore $`N\ge4n`$.

Choose an integer $`u`$ of the same parity as $`N`$ in $`[0,N]`$, within one of $`kN/n`$. Take $`u`$ uniformly chosen free vertices. Split the others uniformly into equal parts of the two signs. Keep one constraint for each edge and each forbidden sign for which all fixed vertices in that edge have the forbidden sign. Its row is the set of free vertices in the edge. Write

```math
 s=\lfloor k-2k^{2/3}\rfloor,\qquad
 \Delta=\lceil 5k^{2/3}\rceil,\qquad h=1/2+(\log s)/(4s).
```

A retained row is regular if its size belongs to $`[s,s+\Delta]`$. The size range satisfies the lemma for large $`k`$.

For a given edge and sign let $`I`$ indicate retention and $`R`$ be the number of free points in the edge. We claim, uniformly as $`k\to\infty`$, that

```math
 \mathbb E[I2^{-R}]\le \frac{C_1}{D(n,N)},\qquad
 \mathbb E[I h^R\mathbf1_{\{R\notin[s,s+\Delta]\}}]
 =o\left(\frac1{\sqrt k\,D(n,N)}\right).                              \tag{7}
```

For this calculation only, complete the free vertices with independent fair signs. The total number of vertices of the given sign is $`N/2+X`$ where $`X`$ is a centered binomial with parameters $`u,1/2`$. Put

```math
 w(X)=\binom{N/2+X}{n}\bigg/\binom{\lceil N/2\rceil}{n}.
```

When the numerator vanishes set $`w=0`$. Conditional on $`X`$ and the entire edge having the given sign, $`R`$ has the hypergeometric law of the number of hits in $`n`$ draws without replacement out of $`N/2+X`$ objects with $`u/2+X`$ marked. Indeed the marked points are the free vertices of that sign. Write $`\mathbb E_X`$ for integration against this hypergeometric law where $`w>0`$, defining any product with zero weight to be zero. For any nonnegative function $`g`$,

```math
 D(n,N)\mathbb E[I2^{-R}g(R)]=\mathbb E[w(X)\mathbb E_X g(R)].            \tag{8}
```

Both sides count the completed monochromatic event with a factor depending on $`R`$.

We have $`u(n/N)^2\le2`$. By comparing falling factorials and using $`N\ge4n`$,

```math
 w(X)\le \exp(4n|X|/N),\qquad
 \mathbb E\exp(C n|X|/N)=O_C(1)
```

for each fixed $`C`$, the latter by the binomial moment generating function. This proves the first assertion of (7).

Also $`|un/N-k|\le1`$. On $`|X|\le\sqrt u\, k^{1/8}`$ the hypergeometric mean

```math
 \lambda_X=n\frac{u+2X}{N+2X}
```

differs from $`k`$ by $`O(k^{1/8})`$, since $`|X|=o(N)`$ there. Thus

```math
 \mathbb E\Pr_X\{|R-k|>k^{2/3}\}\le \exp(-\Omega(k^{1/4})),
```

where the conditional probability is taken as zero for $`w=0`$. Use binomial tails for the discarded $`X`$ and the hypergeometric Chernoff bound for the retained means. For clarity, the moment generating function of a hypergeometric variable of mean $`\lambda`$ is at most $`\exp(\lambda(e^t-1))`$ for all real $`t`$. The average product of $`n`$ positive population entries drawn without replacement is at most the $`n`$th power of their average, by Maclaurin's inequality. Use entries $`e^t`$ and one for marked and unmarked objects. Taking $`t`$ of either sign and magnitude a small constant times $`k^{-1/3}`$ gives the required conditional bound.

For all $`X`$ of positive weight, $`\lambda_X\le k+1+2n|X|/N`$ by monotonicity for negative $`X`$ and direct comparison for nonnegative $`X`$. Applying the same moment bound now with $`t=2\log(2h)=O((\log k)/k)`$ gives

```math
 \mathbb E[w(X)^2\mathbb E_X(2h)^{2R}]\le k^{O(1)} .
```

Use (8) with $`g(R)=(2h)^R\mathbf1_{\{R\notin[s,s+\Delta]\}}`$ and apply Cauchy–Schwarz with the preceding two estimates. This proves (7).

## 3. Finishing the coloring

Suppose the number of edges is less than $`c\sqrt k\,D(n,N)`$ for a sufficiently small absolute $`c`$. By (7) the expected sum of both regular weights is at most $`2c C_1\sqrt k`$, and the expected sum of $`h^R`$ over the other retained rows is $`o(1)`$. By Markov's inequality there is a restriction with total regular weight at most $`c_0\sqrt s`$ and the latter sum at most $`1/4`$. Apply the lemma to the regular rows. Its two outer colors and the union bound exclude any violation of an exceptional row with probability at least $`3/4`$. Thus there is a signing satisfying every retained row, a contradiction. This proves (1).

## Scope of the extension

The signed lemma uses a range of sizes of width at most $`s/\log s`$. It does not give the square-root bound for arbitrary nonuniform families. On the latter problem see <https://arxiv.org/pdf/2303.03803#page=2> . The lower bound in (1) concerns the finite palette. For a complementary upper bound in terms of the unrestricted minimum see <https://github.com/1337isnot1337/solved-conjectures/blob/13ea11dbe08b9fd80cc9267bc2d3cf54426eb685/research/erdos-901-property-b/QUADRATIC.md> .

## Review and checks

On 27 December 2026 an independent OpenAI Codex session checked draft SHA-256 `ac2ba66deb291d1557274604304b67882b4dc712f89aa7dc72b1032f0c18b61d`. The review took the tree and martingale lemmas from *Rounds* as given and checked the changed weights, redraw, unequal-size comparison, integral, hypergeometric conditioning, tail estimates and finite-palette consequences. There is no formal verification.

The companion `check_finite_palette.py` compares the two sides of (8) for each residual size separately. For families with two row lengths it also checks (6), the exact loss identity underlying differentiation and the derivative by summing over early sets. The asymptotic bounds use the proof above.
