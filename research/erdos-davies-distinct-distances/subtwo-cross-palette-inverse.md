# Cross palettes below twice the cell size force atomic projections

Partial result for [Erdős–Davies #657](https://www.erdosproblems.com/657), tracked in [issue #1182](https://github.com/1337isnot1337/solved-conjectures/issues/1182). This is an inverse theorem for separated equal-size cells; it assumes no thin receiver bands before taking the limit.

Use the setting of the [projection envelope](separated-projection-envelope.md): two $`m`$-point patches of diameter at most $`h`$, with centroid separation $`L`$, $`h/L\to0`$ and $`m\to\infty`$. Every cross row and column has distinct distances. Along a subsequence let $`X,Y\subset[-1,1]`$ be the Hausdorff limits of the longitudinal coordinate inventories in units of $`h`$, and $`\alpha,\beta`$ their empirical probability laws. Suppose the upper limit of the cross palette ratio is bounded by a constant $`C<2`$.

**Theorem.** The sets $`X,Y`$ are the exact supports of $`\alpha,\beta`$, with a common finite cardinality $`k`$. Each atom on either side has mass at least $`2-C`$, and therefore
```math
 C\ge 2-\frac1k,\qquad k\le\left\lfloor\frac{1}{2-C}\right\rfloor.
```
For $`k\ge2`$, each atom has mass at most $`(C-1)/(k-1)`$. If $`C=2-1/k`$, the laws are uniform and the supports are two length-$`k`$ arithmetic progressions with the same step (or both singletons when $`k=1`$). The constants are sharp for the limiting envelope; the equality models are not asserted to be realizable by exact planar cross-distance tables.

## 1. Both supports must be finite

By the preceding lemma there is a measure $`\nu`$ of mass at most $`C`$ dominating every translate $`\beta-x`$ for $`x\in X`$ and every reflected translate $`y-\alpha`$ for $`y\in Y`$. If both empirical laws are atomless, take $`x=\min X`$ and $`y=\min Y`$. These row and column laws are supported on opposite sides of $`y-x`$, carry no atom there and each has mass one. Hence $`\nu`$ has mass at least two, impossible.

At least one empirical law has an atom. If it is $`\beta`$, its translate at every distinct $`x\in X`$ forces the same positive mass at distinct coordinates of $`\nu`$, so $`X`$ is finite. Then $`\alpha`$ also has an atom, and the symmetric argument makes $`Y`$ finite. The case where $`\alpha`$ has the initial atom is identical. At this point some Hausdorff locations could still have zero empirical mass.

## 2. Weighted paths rule out rare outlier locations

Write $`X=\{x_i:1\le i\le k\}`$ in decreasing order, $`Y=\{y_j:1\le j\le l\}`$ in increasing order, and set $`a_i=\alpha\{x_i\}`$, $`b_j=\beta\{y_j\}`$. At each $`y_j-x_i`$, the measure $`\nu`$ must assign mass at least $`\max(a_i,b_j)`$.

Choose any vertex $`(i_0,j_0)`$ in the $`k`$-by-$`l`$ index grid and any monotone staircase from $`(1,1)`$ to $`(k,l)`$ through it. The values $`y_j-x_i`$ strictly increase along the staircase. Starting at the chosen root, move away along both halves. At each nonroot vertex charge the mass of the new row or column index acquired in that move, and at the root charge the larger of $`a_{i_0},b_{j_0}`$. Each row and column index is counted exactly once, except that the root counts only the larger of its two masses. The values are distinct, and the charge is within the mass of $`\nu`$ at that value. Therefore
```math
 C\ \ge\ 2-\min(a_{i_0},b_{j_0}).
```
The root was arbitrary. This proves that every observed location has empirical mass at least $`2-C>0`$; in particular there are no extra zero-mass points in $`X`$ or $`Y`$.

## 3. Level sets force equal cardinality and the equality model

For $`t>0`$, put $`Y_t=\{y_j:b_j\ge t\}`$. For every nonempty $`Y_t`$, the set of atoms of $`\nu`$ with mass at least $`t`$ contains $`Y_t-X`$, which has at least $`k+|Y_t|-1`$ points; simply follow an increasing staircase as above. Integrate the size of this atom level set over $`0<t\le\max_j b_j`$. Since $`\int_0^\infty |Y_t|\,dt=1`$, it gives
```math
 C\ge 1+(k-1)\max_j b_j,\qquad
 C\ge 1+(l-1)\max_i a_i
```
by the reflected argument. If $`k>l`$, then $`\max b_j\ge1/l`$, making the first bound at least two. The second gives the same contradiction if $`l>k`$. Thus $`k=l`$; the two inequalities prove the upper mass bounds, while the previous section proves the claimed lower bounds.

At $`C=2-1/k`$ the lower bound on each atom is $`1/k`$, so both laws are uniform. The envelope can have at most $`2k-1`$ atoms in $`Y-X`$, each weighing at least $`1/k`$. It has at least that many by the staircase count. In the equality case every monotone staircase must visit the whole difference set. Comparing paths that traverse one arbitrary elementary square in the two different orders forces the two intermediate differences to coincide. Hence every adjacent gap in $`X`$ equals every adjacent gap in $`Y`$. Conversely, uniform measures on two arithmetic progressions with a common step admit the envelope putting mass $`1/k`$ at every one of the $`2k-1`$ differences.

**Exact check.** Enumerated ordered pairs of subsets of $`\{0,1,2,3,4\}`$ of sizes one through four, with all positive integer atom weights summing to eight on each side. For each pair computed the minimum envelope atom at a difference as the maximum of its required weights. All 211,600 cases passed the weighted staircase and level-set bounds. The 629 strict sub-two cases had equal support counts, and all 59 equality cases had uniform arithmetic supports. This is a finite illustration, not the proof.

## 4. Transverse receivers

Let a source cell of diameter $`r`$ have two receiver cells, all of size $`m`$, whose diameters are $`O(r)`$ and whose centroid separations from the source are $`\gg r`$ with ratios to $`r`$ tending to infinity. Suppose the limiting receiver directions are transverse, and both full cross counts are at most $`(2-\eta)m`$ for fixed $`\eta>0`$. Apply the theorem with the same scale proportional to $`r`$ in each direction. The normalized source has at most $`\lfloor 1/\eta\rfloor`$ observed projection positions along each limiting direction. The two directions identify the plane injectively, so the entire limiting source support has at most $`\lfloor 1/\eta\rfloor^2`$ points. In particular the original source has, along the subsequence, a cover by that many lobes of diameter $`o(r)`$, with all pins accounted for. This recovers the lobe scenario without assuming thin bands in advance, at the price of the strict cross-palette threshold below two.

The [shared-palette coarse graph](coarse-structure-shared-palettes.md) still yields partial palettes of size $`O(m)`$, not full palettes with ratio below two. No argument presently upgrades it to the needed threshold for two transverse receivers or excludes recursively atomic cells. The full planar conjecture remains open.
