# Counting blocked endpoints at order 43

This is the bound $`C\ge\mathbb E[1_Z B]`$ used in the [proof](README.md). Write $`A_i`$ for the [upper avoidance cap](components.md) in a region of $`3i`$ ordinary points. Put

```math
W_i=\frac{(3i)!}{6^i i!},\qquad
R(i,d)=\prod_{u=i-d+1}^{i}\min\left(1,\frac{3}{3u-2}\right).
```

Here $`W_i`$ counts partitions into triples. Say that a block is marked if it lies outside $`H`$ and is closed together with $`x`$ by some colour. Let $`S`$ be the set of marked blocks. For fixed $`x`$ the family of marked triples has pair degree at most three, by the root argument with $`x`$ in place of $`z`$. On $`3u`$ points it has at most $`\binom{3u}2`$ members. In a uniform partition of $`3i`$ points, the probability that the first $`d`$ blocks in random order are all marked is therefore at most $`R(i,d)`$ by successive exposure.

## Splitting up the penalty

Enlarge the easy singleton sources to all of $`S`$. Call the easy sources of two and three blocks large. In a penalized layout, first use $`S`$ and then take a minimal list of large sources covering the remaining required blocks. The required blocks are all 14 when $`\Delta=0`$, and just $`F`$ when $`\Delta=1`$.

1. Charge one unit per unordered pair of **incomparable** large sources, meaning neither block set contains the other. This pays for any unit penalty needing at least two large sources and any double penalty needing at least three. Minimality makes each pair incomparable. Even if two sources have the same support they cannot both be in a minimal list.
2. A double penalty needing at most two large sources requires at least eight marked blocks. Charge $`2\binom{14}8 R(14,8)`$ in expectation.
3. Only unit penalties needing zero or one large source remain. For a far side of $`j`$ blocks, take a uniform sample of $`d`$ of these blocks and charge the probability that all sampled blocks are marked. If no large source is needed, this is one. If a single large source of size $`r`$ covers the unmarked part and meets $`F`$ in $`l`$ blocks, the remaining $`j-l`$ blocks must be marked. Add a charge

```math
w(j,d,l)=1-\frac{\binom{j-l}d}{\binom jd}
```

for that event. Indeed a sample missing the large source is already charged by the first term. For $`l=1`$ the one common block must be unmarked. Sum the charges over all eligible closed sides and source witnesses, dropping requirements that can only reduce a nonnegative contribution. The pair charge in step 1 is global, used only once per layout.

The sample sizes for $`j=2,\ldots,10`$ are respectively $`1,2,2,3,4,5,6,6,7`$. The indicator of $`Z`$ is retained wherever an avoidance cap is applied.

## Marked triples and alternating squares

For two distinct colours the union is a disjoint collection of alternating even cycles. Let $`K`$ be the mean number of four-cycles avoiding $`z`$ over the $`W=903`$ unordered pairs of colours. For uniform $`x`$ let $`L`$ be the mean number of labels of marked triples, and $`V_0`$ their mean distinct count.

Before removing triples in $`H`$, each $`x`$ has $`42\cdot20=840`$ labels. Each triple in $`H`$ with $`f`$ root labels removes $`3-f`$ labels over all $`x`$, one for each remaining internal edge colour. Hence $`L=840-(3m-W)/43`$. Also an ordinary alternating square contributes one pair of labels for each of its four choices of $`x`$. A multiplicity $`f\le3`$ loses $`f-1\ge(2/3)\binom f2`$ labels when deduplicating. Before even removing $`H`$, the distinct mean is at most $`840-8WK/(3\cdot43)`$. Using this and $`V_0\le L`$ gives the affine bound

```math
V_0\le V(K)=\frac{2L+840-8WK/(3\cdot43)}{3}.
```

This tradeoff is important. Some colour pairs with many ordinary squares are expensive in the calculation below, but the same squares force a discount in the singleton term.

Fix $`x`$ and a nonspecial colour $`c`$. A closed far side of $`j`$ blocks excludes $`x,c(x)`$ and uses $`z,c(z)`$ exactly if $`\alpha=j\bmod 2`$ is one. It selects $`b=\lfloor3j/2\rfloor`$ of 20 remaining matching edges. For $`i=2,3`$ put $`p_i=\binom bi/\binom{20}i`$.

For each marked triple at least three of the 42 colours are ineligible, since $`c(x)`$ cannot lie in the far side. A triple in a uniform such side normally needs three selected edges. It needs only two if it has an internal edge of $`c`$ or contains the forced $`c(z)`$. It cannot have both because it lies outside $`H`$. Of the three internal edge colours, every label closing it with $`x`$ is ineligible. There are at most $`3\alpha`$ further incidences from $`c(z)`$. Consequently, averaging over $`x`$ and summing over nonspecial colours, the expected number of marked triples in the selected supports is at most

```math
E_j(K)=39V(K)p_3+\big((3+3\alpha)V(K)-L\big)(p_2-p_3).
```

A uniform inside block is uniform among its support's triples. Define

```math
\psi_j(K)=E_j(K)\binom{20}{b}\frac{W_j W_{14-j}}{\binom{3j}3 W_{14}}.
```

This bounds the expected sum, over closed sides, of the fraction of blocks marked. The first charge of step 3 is at most $`\psi_j(K) R(j-1,d-1) A_{14-j}`$, by exposing the other sampled blocks inside and independently partitioning the exterior.

## One common block

Suppose $`l=1`$ in step 3. After specifying the inside partition the exceptional block $`U`$ is unmarked and lies outside $`H`$. For $`k=14-j`$, put $`q=3k`$. We bound the probability of finding a closed source containing $`x,U`$ and $`r-1`$ exterior blocks. Here $`q\ge12`$.

* For $`r=2`$ the source also contains $`z`$. Among the five points $`x,z,U`$ there must be at least one internal matching edge. The edge $`xz`$ is excluded. There are nine other edges. Two internal edges must pair $`x`$ and $`z`$ separately into $`U`$, since otherwise $`U`$ closes with one of them. At most three colours do this. A colour with one internal edge forces the exterior triple. One with two internal edges forces one point and allows at most $`\lfloor(q-1)/2\rfloor`$ choices of the other edge. Thus at most $`3+3\lfloor(q-1)/2\rfloor`$ exterior triples need be considered, counting witnesses.
* For $`r=3`$ the source excludes $`z`$. At most 39 colours avoid matching $`z`$ into the four points $`x,U`$. At most six of those have one internal edge, and none has two. With one internal edge two exterior points are forced, and with zero internal edges four are forced. The former case gives at least as large a counting allowance as the latter. The number of possible exterior six-sets is at most $`33\lfloor(q-4)/2\rfloor+6\binom{\lfloor(q-2)/2\rfloor}{2}`$.

Write $`N_r`$ for these bounds and $`Y(k,r)=\min(1,N_r W_{r-1}W_{k-r+1}/W_k)`$. There are $`j`$ ways to designate the exceptional block, and $`w(j,d,1)=d/j`$. Requiring all other inside blocks marked and the remaining exterior clean gives the additional upper charge

```math
d\,\psi_j(K) R(j-1,j-2)Y(k,r) A_{k-r+1}.
```

For clarity, the $`j`$ factor comes from looking at a uniform ordering of the inside blocks. If exactly one is unmarked then with probability $`1/j`$ that block is last. No independence of the marked events is needed.

## A common count for the two-colour charges

It remains to pay the pair charge and the $`l\ge2`$ terms of step 3. Use ordered distinct colours $`c,d'`$ and ordinary supports $`A,B'`$ for their two closed sets. We omit the root from the supports, keeping separate inclusion flags. For the pair charge put $`e=1`$, so both sets are sources and include $`x`$. For the other charge put $`e=0`$, so $`A`$ is the far side and $`B'`$ is a source. Write

```math
a=3j+e,\qquad b=3r+1,\qquad
\alpha=a\bmod 2,\qquad\beta=b\bmod 2 .
```

Here $`a,b`$ are the ordinary sizes and $`\alpha,\beta`$ are the root flags. The ordinary intersection must have size $`3l+e`$. For $`e=1`$ keep $`j,r\in\{2,3\}`$ and $`0\le l\lt\min(j,r)`$. For $`e=0`$ keep $`2\le j\le10`$, $`r\in\{2,3\}`$ and $`2\le l\le\min(j,r)`$.

Group the alternating cycles by their half-lengths, marking the one through $`z`$. The [rooted partition enumeration](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/two-triple-cuts/cut_transfer.py) gives 627 types, one distinguished part and the remaining unordered parts summing with it to 22, all parts at least two. For each type first select $`s=(a+\alpha)/2`$ edges of $`c`$. The [cyclic string count](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/two-triple-cuts/joint_transfers.py) represents each selected edge by a one, in cyclic order around its component. Start the root cycle at the edge containing $`z`$ and proceed across the edge of $`d'`$ through $`z`$. Let $`h`$ be the total number of adjacent selected pairs counted cyclically, including the closing adjacency of each cycle. A cycle with two bits has two adjacencies. The first, second and last root bits are $`\alpha`$, $`u`$ and $`v`$ respectively. In particular $`u`$ records membership of $`d'(z)`$ in $`A`$.

This determines the numbers of ordinary $`d'`$-edges inside $`A`$, crossing $`A`$, and outside $`A`$. Subtract the root edge from its category to obtain

```math
I=h-[\alpha+u=2],\qquad
J=2(s-h)-[\alpha+u=1],\qquad
O=22-2s+h-[\alpha+u=0].
```

Choose $`i,y,o`$ ordinary edges in those three classes to form the second side, so $`i+y+o=\lfloor b/2\rfloor`$. There are $`\binom Ii\binom Jy\binom Oo`$ choices. The ordinary intersection has size $`p=2i+y+\beta u`$. The edge through $`c(z)`$ has $`\alpha+v`$ endpoints in $`A`$. Split the choices according to whether that edge is selected, with indicator $`g`$. The selected fraction is the number taken in its category divided by that category's size.

The initial numbers of choices of $`x`$, excluding both root mates, are

```math
\begin{cases}
p-\beta u-\alpha g & e=1,
\\ b-p-\beta(1-u)-(1-\alpha)g & e=0 .
\end{cases}
```

There are two connectivity restrictions in `placements`. The source of $`d'`$ must be connected. The root is a leaf, and no triple crosses the cells, so there must be an ordinary crossing edge ($`y\ge1`$). Indeed, on each side of this separation in $`B'`$ there are blocks or the point $`x`$. If $`y=1`$ and the cell containing $`x`$ also has a block, then $`x`$ cannot be the endpoint of the unique crossing edge. Otherwise the remaining blocks of its cell are disconnected. Subtract this one choice unless already excluded as $`c(z)`$, precisely when $`g=1`$, $`\alpha+v=1`$ and $`\alpha=e`$. The other root mate is never on an ordinary $`d'`$-edge. Finally when $`e=0`$ and $`j-l=1`$, the sole triple of $`A\setminus B'`$ has to be marked. It is fixed before choosing $`x`$ and has just three internal edges, so cap the number of choices of $`x`$ at three.

After setting aside $`x`$, the four cells have block counts $`l,j-l,r-l,14-j-r+l`$. Sum the resulting counts over the two side selections and $`x`$ in the given cycle type. Multiply each by

```math
\frac{42}{W_{14}}\prod_{i\in(l,j-l,r-l,14-j-r+l)} W_i
```

with repeated factors retained. This is the normalization for a mean over ordered colour pairs, since the sum over $`43\cdot42`$ pairs cancels the factor 43 for the uniform singleton. Independently partitioning the four cells permits multiplication by the four $`A_i`$ for the event $`Z`$. In the $`e=0`$ case all blocks of $`A\setminus B'`$ must be marked as well. This cell's avoidance and marking events need not be independent, so we replace its avoidance cap by the marking bound $`R(j-l,j-l)`$. Multiply also by $`w(j,d,l)`$. In the $`e=1`$ case multiply by $`1/2`$ to undo the order of the two sources.

## Combining the bounds

The terms involving $`\psi_j(K)`$ are affine in the mean $`K`$. Thus we can include them in each type's cost evaluated at its own number of ordinary squares. Take the largest total separately for each root-square flag. If $`n_i`$ counts the members of $`H`$ with $`i`$ labels, the fraction of pairs with a root square is

```math
\frac{n_2+3n_3}{W}=\frac{W-m+n_3}{W},\qquad
\max(0,W-2m)\le n_3\le\lfloor(W-m)/2\rfloor .
```

Use the endpoint giving the larger combined bound. Add the term from step 2. The [checker](verify_43.py) uses exact fractions, rounding the cycle coefficients, products of caps and affine charges upward on a $`10^{-12}`$ grid. These operations give the claimed upper bound $`C`$.
