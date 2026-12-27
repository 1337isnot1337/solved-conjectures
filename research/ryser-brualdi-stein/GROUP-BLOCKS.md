# Prescribing block counts for a near-transversal

For [the Latin square problem](https://github.com/1337isnot1337/solved-conjectures/issues/2443), this note treats large blocks over a fixed base. The first result lets us prescribe the number of chosen cells in every block. The second puts a near-transversal inside a 2-plex. Both have an asymptotic size condition. They leave the all-orders conjecture open.

## The results

Fix a Latin square $L$ of order $`n\ge2`$. Its lines are rows, columns and symbol classes. Give every line $e$ a set $F_e$ of $q$ labels. At each cell $v$ of $L$, independently choose a group $G_v$ of order $q$ and bijections $`f_{ve}:F_e\to G_v`$ for its three lines. The points in that block are given in row, column, symbol order by

```math
f_{vr}(x)f_{vc}(y)f_{vs}(z)=1.
```

Any two labels determine the third. This gives a Latin square of order $nq$. The groups can be nonabelian and a line can have unrelated bijections in different blocks.

**Theorem 1.** Fix $`\rho\gt 0`$. For all sufficiently large $q$ depending only on $n,\rho$, let $m_v$ be integers at least $`\rho q`$, with sum $q$ on each line of $L$ except for one row, one column and one symbol class, where the sum is $q-1$. There is a near-transversal with exactly $m_v$ points in every block $v$. We may prescribe the omitted label in the exceptional symbol class.

In particular, for any prescribed exceptional base row and column, some choice of exceptional base symbol admits such a near-transversal with

```math
m_v=q/n+O_n(1)
```

simultaneously in all blocks.

**Theorem 2.** Let $`V=\mathbb F_p^d`$ for a prime $p$, with $`q=p^d`$ and $`d\ge2`$. Label each $F_e$ by $V$, and now take the blocks

```math
\sum_{e\ni v} A_{ve}x_e=t_v,
```

where the $A_{ve}$ are invertible linear maps on $V$. The maps and constants $t_v$ can vary independently. For all sufficiently large $q$ depending only on $n$, the extension has a near-transversal contained in a 2-plex, a set of cells meeting every line twice. The base order may be even and $p$ may be odd. We may prescribe the exceptional base row and column and the omitted label on each of those two lines. The near-transversal uses $`q/n+O_n(1)`$ points from every block, and the containing 2-plex uses $`2q/n+O_n(p)`$.

The distinction between a near-transversal and a full one matters here. For an even cyclic base the projection of a full transversal would have line sum $q$. Summing its addition rule modulo $n$ would give $`q\sum_{j=0}^{n-1}j=0`$ modulo $n$, impossible for odd $q$.

## Local matching and the effect of swaps

We use [Müyesser and Pokrovskiy, Theorem 4.4 in the preprint](https://arxiv.org/pdf/2204.09666#page=23) on independent random subsets of three copies of a group of order $q$. Here is the consequence we need. Sample three sets independently with the same inclusion probability $`a\ge\rho`$, independently for each element. With probability tending to one, **all** triples of equal-sized sets within total symmetric difference $`q^{3/4}`$ of the samples have a perfect matching by triples with product one, provided the sum of their elements in the abelianization is zero. For $a$ bounded below, the theorem's allowable error, a constant times $q$ divided by a fixed power of $`\log q`$, eventually exceeds $`q^{3/4}`$. There is no exclusion of the identity for the independent samples in this version.

An assignment at a line puts each available label in a box indexed by an incident cell $v$. The image of that box under $f_{ve}$ is the corresponding set for the local matching theorem. Making assignments independently across the lines gives the needed independence at each block. Only boundedly many blocks and layers are involved, so we may intersect their high probability events without requiring independence between blocks or layers.

We also use the following elementary supply of swaps. At a line with independent random assignments for distinct labels, suppose two disjoint assignment categories have probabilities bounded below by a positive constant. Fix a bijection $f$ of the labels to a group of order $q$. With probability tending to one, for every nonidentity $g$ there are at least $`c q`$ disjoint pairs $x,y$ in the two respective categories satisfying $`f(y)=g f(x)`$, for some constant $`c\gt0`$. Indeed the permutation $`x\mapsto f^{-1}(g f(x))`$ has no fixed point, so its cycles give at least $q/3$ vertex-disjoint directed pairs. For these pairs the category tests are independent with constant positive success probability. A binomial tail bound, then a union bound over at most $q$ choices of $g$, proves the claim. Deleting or changing $o(q)$ labels still leaves a pair for each $g$. A swap can therefore add any requested element of the abelianization to the sum in the first box, by choosing a representative $g$ and interchanging the two labels. A zero change needs no swap.

## Realizing the quotas

Write $v_0$ for the intersection of the exceptional row and column. Set $`a_v=m_v/q`$. For each line and label choose box $v$ with probability $a_v$ for each incident $v$. On the three exceptional lines there is leftover probability $1/q$ for a temporary unassigned category. Make all choices independently.

The local matching and swap properties hold simultaneously with probability tending to one. In the swap property use the bijection of the box being corrected. Every box size differs from its expectation by at most $`q^{3/5}`$ with high probability, by a variance bound. The same estimate applies to the unassigned category. We use one more high probability property at $v_0$. For every target in the abelianization we can delete a row label and a column label in its two boxes with that combined image in the abelianization. Indeed for a representative $g$ of the target, pair each row label $x$ to the column label $y$ given by

```math
f_{v_0c}(y)=f_{v_0r}(x)^{-1}g.
```

These are $q$ disjoint pairs between independent samples, each retained with probability $`a_{v_0}^2`$. A binomial tail bound and a union bound leave linearly many choices for every $g$, even after $o(q)$ edits. Fix an outcome with all the stated properties.

Reassign labels to get the exact box sizes $m_v$, with two exceptions. Give the row and column boxes at $v_0$ one extra label each. Leave just the prescribed symbol label out on its exceptional line. These sizes sum correctly on every line and take only $`O_n(q^{3/5})`$ edits, by moving excess labels to deficient boxes.

Join base cells sharing a line and choose a spanning tree rooted at $v_0$. This graph is connected already using rows and columns. Work from the leaves inward. At each nonroot cell, use a swap between its box and its parent's box on their common line to make its total in its own abelianization zero. The parent can incur an arbitrary change. No previously settled cell is affected. At $v_0$ delete the two labels whose combined image is its remaining total. Every block now has three sets of size $m_v$ and zero total in its abelianization. The changes from the initial samples are $`O_n(q^{3/5})`$ in total, within the allowed error. Use the local matchings and take their union. Each line label is used once except for the three omissions. This proves the quota assertion.

## Choosing nearly equal block counts

Here are explicit signed weights for the input to both theorems. [Pula, Theorem 3](https://arxiv.org/pdf/1008.0176#page=4) gives the signed 2-weight below. The existence of signed near 1-weights for prescribed rows and columns is also in [Ivers](https://doi.org/10.5281/zenodo.25130596). We include a direct construction to keep track of bounded errors.

Let $E_v$ be the unit array at $v$, $J$ the all-ones array and $`\mathbf 1_e`$ the indicator of a line. Fix any base cell $w$. The array

```math
W=\sum_{e\ni w}\mathbf 1_e-nE_w
```

has sum two on every line. On a line through $w$ the sum is $n+2-n$, and any other line meets two of the indicated lines once each. For an even nonnegative integer $t$, put

```math
b=2\lfloor t/(2n)\rfloor,\qquad
\Phi(t)=bJ+\frac{t-bn}{2}W.
```

It has line sums $t$ and entries $`t/n+O_n(1)`$. For even $q$ take $`m=\Phi(q)-E_{v_0}`$.

For odd $q$, relabel the square so that the prescribed row and column are both indexed by zero and $`L(0,i)=L(i,0)=i`$. This is done by labeling rows and columns by their symbols in the prescribed column and row, calling the common entry zero. List the nonzero symbols as $`s_1,\ldots,s_{n-1}`$. Write $`b_0=0`$ and $`b_i=L(s_i,b_{i-1})`$. Let $P$ be the indicator of the symbol zero. Put

```math
R_i=E_{s_i,b_{i-1}}+E_{0,0}-E_{s_i,0}-E_{0,b_{i-1}},
\qquad H=P-\sum_i R_i-E_{0,0}.
```

Every $R_i$ has zero row and column sums. Its vector of symbol sums is $`e_{b_i}+e_0-e_{s_i}-e_{b_{i-1}}`$ in unit-vector notation. Telescoping gives symbol sums $`\mathbf1-e_{b_{n-1}}`$ for $H$. Its row and column sums are one except for zeros at the two prescribed lines. Thus $`m=\Phi(q-1)+H`$ works for odd $q$. In both cases the entries of $m$ differ from $q/n$ by a bounded amount depending only on $n$, proving the last assertion of Theorem 1.

## Two disjoint selections in affine blocks

We now prove Theorem 2. Take the counts $m$ just constructed and put

```math
D=p\Phi(2q/p),\qquad m'=D-m.
```

Then $D$ has line sums $2q$ and all entries divisible by $p$. The second array $m'$ has line sums $q$ except for $q+1$ on the three exceptional lines. Since $`p\le\sqrt q`$, the entries of both $m$ and $m'$ are $`q/n+O_n(\sqrt q)`$, positive for large $q$.

We seek two layers of assignments. The first uses each line label once, with one omitted label $h_e$ on each exceptional line. The second uses each label once and those three labels twice each. The two occurrences in a layer must go to different boxes. On every line and at every box the two layers will use disjoint sets of labels.

### Prescribe the sums first

The sum of the elements of $V$ is zero since $`d\ge2`$. For a box at line $e$ and cell $v$, write $u_{ve}$ for its desired sum of labels in the first layer. We require

```math
\sum_{e\ni v} A_{ve}u_{ve}=m_v t_v,\qquad
\sum_{v\in e}u_{ve}=
\begin{cases}
-h_e&\text{on exceptional lines},
\\ 0&\text{otherwise}.
\end{cases}
```

Prescribe $h_e$ on the exceptional row and column. Use the connected incidence graph between cells and lines, with a spanning tree rooted at the exceptional symbol class. Set all nontree variables to zero and solve from the leaves inward. The coefficient on the last variable at each nonroot vertex is invertible. At the root choose its $h_e$ to satisfy the equation.

For the second layer prescribe $-u_{ve}$ in each box. This works because the three omitted labels now appear twice and because $`m_v+m'_v=D_v`$ is divisible by $p$. Consequently the two prescribed systems supply exactly the local group sum conditions. Indeed one may take images $A_{ve}x$ on rows and columns and $A_{ve}x-t_v$ on symbols.

### Make the assignments when $`n\ge3`$

At every line and label independently sample a uniformly random ordered pair of **distinct** incident cells. The first and second entries are its two boxes. Each layer separately samples each box at probability $1/n$. At each cell the three lines are independent. Apply the local matching theorem simultaneously to both layers in all blocks.

With high probability every ordered pair category at each line has size $`q/(n(n-1))+O(q^{3/5})`$. Also impose the swap property for the identity bijection of $V$ for each two distinct categories on a line. This simultaneous event has probability tending to one. Fix such an outcome. At an exceptional line remove the assignments of $h_e$, then assign this label to two distinct boxes in the second layer alone. Keep it out of all further changes.

To correct sizes in the first layer, move a label from a surplus box $i$ to a deficient box $j$, keeping it in a second-layer box $k$ different from both. Such $k$ exists, and category $`(i,k)`$ has linearly many available labels. Correct the second-layer sizes in the same manner, holding the first entries fixed. This uses $`O_n(q^{3/5})`$ changes. Neither stage alters the other layer's box sizes.

To impose the prescribed sums at a line, fix one box $j$ as a reserve in the first layer. For every other box $i$, choose $k$ distinct from $i,j$ and swap between categories $`(i,k),(j,k)`$ by changing just the first entries. The swap property gives any required difference in $V$. The reserve box is correct at the end by the total equation. Do the same for the second layer, interchanging the two roles. These swaps leave the opposite layer unchanged. All changes are within the local matching theorem's allowed error for large $q$.

### The case $n=2$

Each line has two boxes. The only array with constant line sum $2q$ on a Latin square of order two is the constant array $q$, as follows by comparing rows, columns and symbols. Thus $`m'_v=q-m_v`$ in this case.

Sample the first box assignment for each label uniformly from the two choices. At every box take the complement in $V$ for the second layer, so both layers have the independent samples needed at each individual block. Fix the local matching, size and swap properties as above. Remove each exceptional label from its first-layer box, adjust the two box sizes on each line and then swap to achieve the first prescribed sum. The other box is correct by the line equation. Maintain the complementary sets in the second layer throughout. They automatically have the prescribed sizes and sums, with each omitted label duplicated. The changes in both layers are again $`O_n(q^{3/5})`$.

### Assembly

Apply the local matching theorem to both layers at every block. No cell of the extension occurs in both layers since even their row sets within a block are disjoint. In their union every line label occurs precisely twice. The first layer alone is the required near-transversal. This proves Theorem 2.
