# Arranging the components of every three-edge cut

OpenAI Codex and Cinna Davis

**Theorem.** For any finite tree whose vertex degrees are all odd, the ordinary chromatic symmetric function determines the multiset of vertex-weighted quotient trees from deleting three edges. The vertices of a quotient represent the four remaining components, weighted by their orders. Its edges indicate which pairs of components were joined by the deleted edges. This also holds with “all odd” replaced by “all congruent to one modulo a fixed integer $`r\ge 2`$.”

Thus for a path quotient we recover the order of the four parts up to reversal. For a star we recover which part is central. We allow arbitrary repetitions, unbounded degrees and unbounded diameter. We also recover the first two joint moments of the numbers of smaller branches inside a branch of specified order.

## Preliminary counts

Use the ordinary spanning-forest polynomial $`U`$ counting cut sets by the unordered list of component orders. It is equivalent on trees to the chromatic symmetric function by Stanley's power-sum expansion (<https://doi.org/10.1006/aima.1995.1020>). Write $`N`$ for the tree order. The degree histogram follows by differentiating in the singleton variable and setting $`X_j=z(1-z)^{j-1}`$. A marked vertex contributes $`z`$ per component of its complement, by the binomial theorem on each complementary tree. Thus competitors have the same degree condition.

For a connected set $`W`$ of order $`s`$ with $`k`$ boundary edges,

```math
 s\equiv \sum_{v\in W}\deg(v)=2s-2+k\pmod r,
 \qquad s\equiv 2-k\pmod r .
```

In particular $`N\equiv2`$ and each **side**, a component of a one-edge cut, has order congruent to one. Use both sides of every edge, treating them as vertex sets. They come in complementary pairs. Two sides are disjoint, nested, or have union the whole tree. This follows by cutting their defining edges.

One-edge counts give the numbers $`n_a`$ of sides of each order. Two-edge counts give the number of ordered disjoint pairs of sides of orders $`a,b`$ with $`a+b\lt N`$. Indeed the middle part has residue zero, the other two have residue one, and equal ends allow two assignments. Complementing one side gives all strict-containment counts as well.

We compare two trees with equal ordinary invariant. All counts below are differences, first tree minus second, unless otherwise indicated. For side orders $`a,b,c`$ with $`a\lt c\lt N-b`$, let

```math
 H_{a,b}(c)=\Delta\#\{(A,C,B): |A|=a,\ |C|=c,\ |B|=b,\
                    A\subsetneq C,\ B\subsetneq \overline C\}.
```

A bar means the complementary side. Thus $`H`$ counts oriented path quotients with parts $`a,c-a,N-b-c,b`$ in order. Set it to zero at $`c=a,N-b`$. The two middle parts have residue zero and the two ends have residue one. Star quotients have no part of residue zero. Consequently

```math
 H_{a,b}(c)=H_{b,a}(N-c),\qquad
 H_{a,b}(c)=-H_{a,b}(N+a-b-c). \tag{1}
```

The second identity exchanges the two gaps, using the unordered four-part counts. For equal gaps there is just one ordering and its difference vanishes. For equal ends the two orientations give equal counts after exchanging the gaps, so $`H_{a,a}=0`$.

Let $`S(a,b,c)`$ denote the difference in the number of ordered, pairwise disjoint triples of sides of these orders. It is zero if their sum is at least $`N`$. Otherwise these are star quotients with three specified leaves. When $`a\le b,c`$ and the sum is less than $`N`$,

```math
 S(a,b,c)=-H_{a,b}(c)-H_{a,c}(b). \tag{2}
```

Indeed choose disjoint sides of orders $`b,c`$ and any side of order $`a`$. It is either disjoint from both, properly inside one of them, or equal to one of them. The total and the possible equalities have zero difference by the preliminary counts.

## The three relative sizes

Put $`m=N/2`$. Fix $`a\lt b\le m`$ and $`a\lt c\lt b`$. For each containment of an order-$`a`$ side in an order-$`c`$ side, count the sides of order $`b`$. Each is disjoint from the latter or contains it. Thus

```math
 H_{a,b}(c)=-H_{a,N-b}(c). \tag{3}
```

This also gives zero for $`b=m`$. When $`b\lt m`$, $`H_{a,b}(b)=0`$, since for each containment into an order-$`b`$ side there are exactly $`n_b-1`$ other sides of order $`b`$, all disjoint.

For $`b\lt c\lt N-b`$ we have

```math
 H_{a,b}(c)=H_{a,b}(N-c). \tag{4}
```

In fact, for a side $`C`$ of order $`c`$, let $`A_C,B_C`$ be the numbers of sides of orders $`a,b`$ inside it. Every such side is inside $`C`$ or its complement. The difference of the two oriented counts for this $`C`$ is $`A_C n_b-B_C n_a`$, whose sum is already known.

Here is a further identity for $`a\lt c\lt b\le m`$. Write $`X=-H_{a,b}(c)`$, the difference in chains of orders $`a,c,b`$, and $`Y=H_{a,c}(b)`$. We have

```math
 S(a,c,b)=X-Y,\qquad S(a,c,N-b)=-X-Y. \tag{5}
```

To check this even when a star is impossible, fix a side $`B`$ of order $`b`$. The difference in the total of $`A_B C_B`$ is $`-Y`$, where $`C_B`$ counts order-$`c`$ sides in $`B`$. This follows by counting the order-$`c`$ sides outside $`B`$ against the order-$`a`$ sides in $`B`$. The total of $`A_{\overline B} C_{\overline B}`$ has the same difference by the preliminary counts. Of the pairs counted inside $`B`$, the nested ones have difference $`X`$. Of those inside $`\overline B`$, the nested ones have difference $`-X`$ by (3). Removing nested pairs proves (5). In particular

```math
 a+c\ge b\quad\Longrightarrow\quad Y=-X. \tag{6}
```

For $`r\gt2`$ the star center has residue $`-1`$, distinct from one. Thus all $`S`$ vanish. Equation (5) gives $`X=Y=0`$. This covers the interval in (3). For $`a\lt b\lt m`$ and $`b\lt c\le m`$, take the triple of distinct sizes $`a,b,c`$ in (5) to get $`H_{a,b}(c)=0`$, including $`c=m`$. Equation (1) allows ordering the ends and (3) treats an end larger than $`m`$. This proves the theorem in this case.

## Odd degrees and a periodic extension

It remains to work modulo two. A star now has four odd parts. For any positive odd $`a,x,y,z`$ of sum $`N`$,

```math
 S(a,x,y)+S(a,x,z)+S(a,y,z)+S(x,y,z)=0. \tag{7}
```

In fact the left side counts assignments of the four listed positions to a star's parts, with one chosen as center. Even with repetitions this is a fixed multiplicity, the product of the factorials of the multiplicities of the orders.

Assume some $`H`$ does not vanish. Order the ends by (1) and choose $`a`$ as large as possible among the smaller ends giving a nonzero $`H`$. We can restrict the larger end to $`b\lt m`$ by (3). Set $`L=N-2a`$ and for even $`0\lt t\lt L`$ put

```math
 F_t(u)=H_{a,a+t}(a+u),\qquad 0\le u\le L-t,\quad u\text{ even}.
```

We extend each row to the even integers. For $`t\lt L/2`$, its initial segment satisfies

```math
 F_t(0)=F_t(t)=0,\qquad F_t(t-u)=-F_t(u)\quad(0\le u\le t).
```

Indeed apply (3) and then (1) to the pair with larger end $`N-a-t`$. Thus the initial segment extends uniquely to an even function with $`F_t(u+t)=-F_t(u)`$. This extension agrees with all the given values. For $`t\lt u\lt L-t`$, (4) and (1) give $`F_t(u)=F_t(L-u)=-F_t(u-t)`$. At $`u=L-t`$ the reflection (1) gives zero. To justify the endpoint as well, if $`L-t\gt t`$ apply the same recurrence there using $`F_t(t)=0`$. The reflection $`F_t(L-t-u)=-F_t(u)`$ now holds on $`[0,L-t]`$, hence everywhere by the sign change at a shift by $`t`$. Evenness gives period $`L`$.

Set $`F_{L-t}=-F_t`$ for $`t\lt L/2`$, as required on the shorter interval by (3). The row at $`L/2`$ if present is zero by (3). Thus all rows are even, have period $`L`$, and change sign at a shift by their index $`t`$. Call a nonzero row active. For such a row put

```math
 g_t=\gcd(t,L/2).
```

It has period $`2g_t`$ since it has periods $`2t,L`$. The quotient $`t/g_t`$ must be odd or the sign change would make the row zero. Hence $`g_t`$ is even and a shift by $`g_t`$ changes the sign.

For every row,

```math
 F_t(u)=0\qquad (0\le u\le a,\quad u\text{ even}). \tag{8}
```

It suffices to take $`t\lt L/2`$. Use induction on $`t+u`$. Zero and $`u=t`$ are settled. When $`u\gt t`$ reduce $`u`$ by the sign change. For $`0\lt u\lt t`$ take $`b=a+t`$, $`c=b-u`$ in (6). It gives

```math
 F_t(t-u)=H_{a,b}(c)=H_{a,c}(b)=F_{t-u}(t).
```

The sign changes and evenness give $`F_t(u)=F_{t-u}(u)`$, as needed. Thus every active row has $`g_t\gt 2a`$, since every even integer is within $`g_t/2`$ of a multiple of $`g_t`$.

## The star equations force all rows to vanish

Let $`G`$ be the least $`g_t`$ over active rows. We have $`G\gt 2a`$ and $`L/2\ge 2G`$, since an active row cannot be indexed by the midpoint. All rows whose indices have distance less than $`G`$ from $`L/2`$ vanish, as do the rows with $`0\lt t\lt G`$.

Fix even $`0\le u\lt G`$, and put $`d=u+2a\lt 2G`$. For every even $`0\lt t\lt L-d`$ put $`v=L-d-t`$. The four positive odd orders $`a,a+t,a+u,a+v`$ sum to $`N`$. For $`u\gt0`$ apply (7). The term with no $`a`$ vanishes by (2) and maximality of $`a`$. Expanding the other three terms by (2) and using that the row at $`u`$ is zero gives

```math
 F_t(u)+F_t(v)+F_v(t)+F_v(u)=0.
```

When $`u=0`$, the two terms in (7) involving two copies of $`a`$ vanish individually by (2) and $`H_{a,a}=0`$. The remaining two are identical. This gives the same displayed equation since $`F_t(0)=F_v(0)=0`$.

Using period $`L`$, evenness and the sign changes gives $`F_t(v)=-F_t(d)`$ and $`F_v(t)=-F_v(d)`$. Since $`F_v=-F_{t+d}`$,

```math
 F_t(u)-F_t(d)=F_{t+d}(u)-F_{t+d}(d). \tag{9}
```

Thus this difference is constant along each progression of row indices of step $`d`$ in $`(0,L)`$. Each maximal such progression has a term at distance at most $`d/2\lt G`$ from $`L/2`$, in the interval since $`L/2\ge 2G`$. That row vanishes. We conclude

```math
 F_t(u)=F_t(u+2a)\qquad(0\le u\lt G,\quad u\text{ even})
```

for every row. Take an active row with $`g_t=G`$. For $`a\lt j\lt 2a`$ even, use $`u=G-j`$ in this last equality. The sign change at $`G`$ and evenness give $`F_t(j)=F_t(2a-j)=0`$ by (8). This covers the full initial interval $`0\le j\lt 2a`$. The shift by $`2a`$ propagates the zeros through $`G`$, and the sign change at $`G`$ finishes the contradiction.

All path differences therefore vanish, and (2) gives every star difference. This proves the theorem.

## What the three-edge data give inside one side

For each side $`A`$ define $`n_i(A)`$ to be the number of sides of order $`i`$ strictly inside it. For any fixed $`s`$ we know

```math
 \sum_{|A|=s} n_i(A),\qquad \sum_{|A|=s} n_i(A)n_j(A)
```

for every $`i,j`$. The first sum comes from containments. In the second sum identical sides contribute the first moment when $`i=j`$. Nested pairs give the two possible chains ending at $`A`$, and disjoint pairs give the star with third arm $`\overline A`$. In particular the data test whether all sides of a given order have the same vector of descendant counts, by summing their coordinate variances.

## Comparison and checks

Stanley's question concerns all trees, see page 170 of <https://sites.math.washington.edu/~billey/classes/Hopf.algebra/bulletins/stanley.1995.pdf#page=5>. Orellana and Scott reconstruct a tree with one centroid from data indexed by individual edge pairs in Theorem 5.8 of <https://arxiv.org/pdf/1308.6005#page=15>. Here we start with the ordinary invariant and obtain aggregate counts of the arrangements within a three-edge cut. We do not assign persistent labels to edges across different cuts. A resulting sufficient condition for full reconstruction within the degree regime is at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/stanley-tree-isomorphism/BRANCH-ADDRESSES.md>. The priority search described at <https://github.com/1337isnot1337/solved-conjectures/issues/315#issuecomment-8107786572> and the comparison above are bounded.

On 27 December 2026 a separate OpenAI Codex session checked the proof at Git blob `4807d131d0df94936d3b37732ef0b7074fc4cd66` before formatting and this section. It rechecked the multiplicities in (1), (2) and (7), the orientation and signs in (3)–(6), the endpoints of the periodic extension, the minimum gcd argument and the two joint moments. It found no mathematical gap. The review excluded code and priority. No Lean verification is claimed.

The independent algebraic test in <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/stanley-tree-isomorphism/check_arranged_cuts.py> uses one column per possible weighted quotient and two sets of rows. The first count the unordered partitions. The second contract one of the three edges while recording its split size before contraction. The right side for each such row is the two-edge quotient count times the number of edges of the specified split size still available. These are precisely marginal observations obtainable from the one- and two-edge counts. The program tests full column rank over the rationals for small orders. It also generates trees by centroid decomposition, tests the marginal identities against their cuts and checks the reconstruction application. The runs are recorded at <https://github.com/1337isnot1337/solved-conjectures/issues/315>.
