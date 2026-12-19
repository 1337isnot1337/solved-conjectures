# Rainbow four-cycles in a random Latin square

*Written research result by Cinna Davis and GPT-6.3 Astra, 12 December 2026. [Issue 879](https://github.com/1337isnot1337/solved-conjectures/issues/879). This is a partial result on [Erdős 810](https://www.erdosproblems.com/810).*

Color the edges of a complete bipartite graph by the entries of a Latin square. A rectangle is a choice of two rows and two columns. It is bad if two of its four entries agree. Such entries must be opposite. For a set $`S`$ of cells write $`B(S)`$ for the number of bad rectangles with all four cells in $`S`$.

**Theorem.** There are absolute constants $`C,c>0`$ such that a uniformly random Latin square of order $`n`$, with probability at least $`1-\exp(-c n^{9/5})`$ for all sufficiently large $`n`$, satisfies the following **simultaneously for all sets of cells**. If $`m=|S|\ge Cn^{9/5}`$, then

```math
 B(S)\ \ge\ c\,\frac{m^6}{n^9}.
```

In particular, the largest selection with every rectangle rainbow is $`O(n^{9/5})`$ with high probability. Every selection of density bounded below has $`\Omega(n^3)`$ bad rectangles, which is the right order since each equal-symbol pair determines at most one rectangle. The choice of cells can depend on the entire square.

The proof counts possible assignments of symbols on a smaller set of cells. It uses neither a spectral hypothesis nor independence of the entries of the Latin square. The [comparison below](#a-lower-bound-for-every-square) gives a rainbow selection of size $`\Omega(n^{5/3}(\log n)^{1/3})`$ in **every** Latin square. The [block construction](LATIN-DEVIATIONS.md) improves this to $`n^{7/4-o(1)}`$ for a typical square. There is still a gap between the exponents.

## 1. Encoding one set of cells

For a fixed support $`U\subseteq[n]^2`$, put a graph $`G_U`$ on the cells of $`U`$. Join two opposite cells when the two other corners of their rectangle both belong to $`U`$. There is no adjacency along a row or a column. Every symbol class in a rainbow selection is independent in the graph on that selection.

**Lemma 1.** Uniformly in $`U`$, for $`1\le k\le n`$ the number of ordered lists of $`k`$ distinct cells forming an independent set in $`G_U`$ is at most

```math
 \left(\frac{C_1 n^2}{\sqrt{k}}\right)^k
```

for an absolute constant $`C_1`$.

**Proof.** A set $`W\subseteq U`$ of $`s\ge4 n^{3/2}`$ cells contains at least $`c_1s^4/n^4`$ rectangles. Indeed, for each pair of rows count its common columns in $`W`$. The sum $`P`$ of the counts is the sum of $`\binom{d}{2}`$ over column sizes $`d`$, hence at least $`s^2/(4n)`$. With $`N=\binom n2`$, summing the binomial coefficients of the row-pair counts gives at least $`(P^2/N-P)/2`$ rectangles. The lower bound on $`s`$ gives $`P\ge2N`$. Each such rectangle supplies two different edges in $`G_U[W]`$, and no edge is supplied twice. The maximum degree in this induced graph is therefore at least $`c_2 s^3/n^4`$.

Fix a deterministic way of breaking ties. Encode an **unordered** independent set by repeatedly examining a maximum-degree vertex in the remaining graph. If it does not belong to the set, discard it. If it belongs, record the number of vertices examined since the last recording, including this vertex, and discard it together with its neighbors. Stop when all $`k`$ vertices have been recorded. No vertex of the set is lost, and the positive recorded integers determine the set by replay.

After $`i`$ recordings the number of remaining vertices is at most $`C_2 n^2/\sqrt i`$ for $`1\le i\le k`$. Once the number is below $`4n^{3/2}`$ this follows from $`i\le n`$. Otherwise, at a recording with $`s`$ vertices just before discarding the selected vertex and its neighbors, the number $`s'`$ just afterwards satisfies

```math
 \frac{1}{(s')^2}-\frac{1}{s^2}
 \ \ge\ \frac{s-s'}{s^3}\ \ge\ \frac{c_2}{n^4}
```

if $`s'>0`$. Other discards only increase the inverse square. Summing gives the bound.

Group the record indices into intervals $`h\le i\lt 2h`$ for powers of two $`h\le k`$, stopping at $`k`$. In a group of length $`b`$ the sum of the entries is at most $`C_3 n^2/\sqrt h`$, using the preceding bound at $`h-1`$ or the original size at $`h=1`$. Positive integer lists of length $`b`$ with sum at most $`M`$ are counted by $`\binom{\lfloor M\rfloor}{b}`$ via partial sums. Thus the logarithm of the number of possible lists in this group is at most

```math
 b\log\frac{e C_3 n^2}{k^{3/2}}
 +\frac32 b\log\frac{k}{h}
 +b\log\frac{h}{b}.
```

The last two terms sum to $`O(k)`$. For the middle term use $`b\le h`$ and sum the geometric series with a linear factor back from the largest power of two. For the last use $`b\log(h/b)\le h/e`$. This bounds the number of independent $`k`$-sets by $`(C_4 n^2/k^{3/2})^k`$. Multiplying by $`k!\le k^k`$ proves the lemma.

## 2. Cost of prescribing entries

**Lemma 2.** For any $`b`$ distinct prescribed cells and a prescribed symbol in each, the probability that a uniform Latin square meets all prescriptions is at most

```math
 \exp\big(O(n\log^2 n)\big)\left(\frac{e^2}{n}\right)^b.
```

**Proof.** We use the [van der Waerden and Brégman permanent bounds, Theorems 4 and 5](https://people.maths.ox.ac.uk/drutu/workshopGG/linial_lille1.pdf#page=2). Fill rows in decreasing order of their number of prescriptions. When $`i`$ rows remain, the available column-symbol graph is $`i`$-regular on both sides, since every completed row uses all symbols once. Let $`b_i`$ be the number of prescriptions in the next row. After fixing these entries, there are at most $`(i!)^{(n-b_i)/i}`$ completions of this row by Brégman, since every remaining column has at most $`i`$ choices and $`(r!)^{1/r}`$ is increasing. Incompatible prescriptions give zero completions.

Without prescriptions each row has at least $`n!(i/n)^n`$ choices by the doubly stochastic permanent bound. The resulting lower bound for the total number of Latin squares is $`(n!)^{2n}/n^{n^2}`$. The logarithm of the unrestricted upper product $`\prod_{i=1}^n(i!)^{n/i}`$ exceeds that of this lower bound by $`O(n\log^2 n)`$, by summing $`\log(i!)=i\log i-i+O(\log(2i))`$.

The prescription factors cost at most $`\prod_i(e/i)^{b_i}`$. Indeed $`(i!)^{1/i}\ge i/e`$. Since $`b_i`$ is nondecreasing in $`i`$, the sum $`\sum_i b_i\log i`$ is at least $`(b/n)\log(n!)\ge b(\log n-1)`$ by the rearrangement inequality. The stated probability follows.

## 3. Many orderings survive a small number of bad rectangles

Let $`p=m/n^2`$, fix a sufficiently large absolute $`K\ge1`$, and put

```math
 k=\lceil K p^{-4}\rceil,\qquad r=\frac{m}{4n}.
```

We take $`m\ge C n^{9/5}`$, with $`C`$ large enough in terms of $`K`$ that $`r\ge4k`$. This is possible since $`m^5\ge C^5 n^9`$. In particular $`k\le n`$.

Suppose $`B(S)\le m^2/(512 n k)`$. In $`G_S`$ keep only edges whose endpoints have the same symbol. There are at most $`2B(S)`$ such edges, even if both diagonals of some rectangles repeat. Discard every cell of degree exceeding $`r/(8k)`$ in this graph. At most $`32kB(S)/r\le m/4`$ cells are discarded. Discard also any remaining symbol classes of size less than $`r`$, losing at most $`nr=m/4`$ cells.

For each surviving class of size $`s\ge r`$ let $`t=k\lfloor s/(2k)\rfloor`$, so $`s/4\le t\le s/2`$. Form ordered lists of $`t`$ distinct cells in that class, requiring that within every successive group of $`k`$ cells there be no adjacency in $`G_S`$. At each step at most $`s/2`$ cells have been used and at most $`k r/(8k)\le s/8`$ are excluded by adjacency to earlier cells of the current group. Thus there are at least $`(s/4)^t`$ such lists. They have at most $`2^s\le16^t`$ underlying sets. Choose one $`t`$-set admitting at least $`(s/64)^t`$ good orderings.

Take the union $`U`$ of these chosen sets over the symbols. Then $`b=|U|\ge m/8`$. For the assignment of symbols on $`U`$, the product of the numbers of allowed orderings of the classes is at least $`(r/64)^b`$ even when the graph used for the test is $`G_U`$, since going from $`S`$ to $`U`$ cannot create an adjacency. This last fact makes the encoding depend only on the smaller witness.

## 4. Counting the witnesses

Fix $`m,b`$, the support $`U`$ and the size of each symbol class there. Sizes are multiples of $`k`$ and may be zero. Consider the assignments on this support admitting the number of orderings just established. By Lemma 1 there are at most $`(C_1 n^2/\sqrt k)^b`$ ordered descriptions, choosing one independent ordered list per group and even allowing overlap when bounding their number. A valid description recovers its assignment because the symbol and size of each group are fixed. Each assignment counted has at least $`(r/64)^b`$ distinct descriptions.

There are at most $`\binom{n^2}{b}`$ supports and $`(n+1)^n`$ size vectors, since a symbol occurs at most $`n`$ times. Lemma 2 and the union bound give a probability at most

```math
 \begin{aligned}
 &\exp\big(O(n\log^2 n)\big)
 \left(\frac{e n^2}{b}
       \frac{64 C_1 n^2}{r\sqrt k}
       \frac{e^2}{n}\right)^b
 \\ &\qquad\le \exp\big(O(n\log^2 n)\big)
 \left(\frac{C_5}{p^2\sqrt{k}}\right)^b .
 \end{aligned}
```

Here $`b\ge m/8`$ and $`r=m/(4n)`$. Choose $`K`$ so that $`C_5/\sqrt K\le 1/4`$. As $`b\ge C n^{9/5}/8`$, the exponential prefactor and the at most $`n^4`$ possible positive pairs $`m,b`$ are absorbed. With the claimed probability there is no exceptional set $`S`$. Finally $`k\le2Kp^{-4}`$ gives

```math
 \frac{m^2}{512nk}\ \ge\ \frac{m^6}{1024K n^9}.
```

This proves the theorem. The same proof gives an exceptional probability at most $`\exp(-cM)`$ if one asks only about sizes at least $`M\ge Cn^{9/5}`$.

## A lower bound for every square

Make a four-uniform hypergraph on the $`n^2`$ cells whose edges are the bad rectangles. There are at most $`n\binom n2`$ edges. A pair in distinct rows and columns determines its rectangle. A pair in the same row allows at most two bad rectangles, since either of the two given symbols prescribes the other row by its occurrence in the opposite column. The same holds in a column. Thus the maximum pair degree is two. Distinct rectangles share at most two cells, so there are $`O(n^3)`$ pairs of edges meeting in two cells.

Retain cells independently with probability $`n^{-1/4}`$. With positive probability there are at least $`n^{7/4}/2`$ retained cells, $`O(n^2)`$ surviving edges and $`O(n^{3/2})`$ surviving pairs meeting in two cells. Use concentration for the first count and Markov's inequality with large constants for the other two, noting that the union of an overlapping pair has six cells. Delete one cell per such pair. The induced hypergraph on the remaining cells is linear, with $`\Omega(n^{7/4})`$ vertices and average degree $`O(n^{1/4})`$.

By the Duke–Lefmann–Rödl independence bound for linear hypergraphs, as stated [after Theorem 1.1 in Rödl, Sales and Zhao](https://arxiv.org/pdf/2205.02877v2#page=2), it has an independent set of size

```math
 \Omega\left(n^{7/4}\left(\frac{\log n}{n^{1/4}}\right)^{1/3}\right)
 =\Omega\left(n^{5/3}(\log n)^{1/3}\right).
```

For bounded average degree the elementary independent-set estimate suffices, and otherwise $`\log d/d`$ is decreasing for $`d\ge3`$. This independent set is a rainbow selection in the original square.

## Scope

[Burr, Erdős, Graham and Sós, p. 273](https://users.renyi.hu/~p_erdos/1989-10.pdf#page=11) ask about an arbitrary coloring. This result applies to all selections from a typical Latin square, including selections adapted to the square. A specially chosen square is still possible. The argument does not establish the unrestricted density conjecture, a spectral gap for the coupled walk, or the linear hypergraph $`(7,4)`$ conjecture. See the [audit and checks](RANDOM-LATIN-AUDIT.md).
