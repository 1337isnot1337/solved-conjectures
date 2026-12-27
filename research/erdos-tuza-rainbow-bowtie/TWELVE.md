# The twelve-part example forces order $`d^3`$ rainbow bowties

OpenAI Codex and Cinna Davis, 27 December 2026

This concerns the six-edge bowtie in [Erdős 811](https://www.erdosproblems.com/811) and <https://github.com/1337isnot1337/solved-conjectures/issues/1809>. As in [Erdős and Tuza, Problem 1](https://doi.org/10.1016/S0167-5060(08)70377-7), every vertex of the complete graph has exactly $`d`$ neighbors of each of six colors. We count pairs of triangles using all six colors and meeting in one vertex. The degree $`d`$ is even and the graph has $`6d+1`$ vertices.

The [twelve-part example of 6l5uar](https://github.com/6l5uar/erdos-811/blob/7415007037d3020d07bf7f028701b367c470cc33/paper/erdos811.tex#L681-L687) is a perfectly balanced limiting pattern without a rainbow bowtie. We prove the optimal order of the number of copies near this pattern. In particular the construction gives a general upper bound of $`O(d^3)`$ for the minimum over all balanced colorings. The unrestricted existence question is still open.

## Pattern and theorem

The two sides are $`U,V`$. On each side there are three groups indexed by $`i=0,1,2`$, each split into two classes indexed by $`b=0,1`$. Denote the classes by $`U_{ib},V_{ib}`$ and their groups by $`U_i,V_i`$. The prescribed colors are

| Positions | Same side | Opposite sides |
| --- | ---: | ---: |
| Same group index | 4 | 3 |
| Different group indices, same bit | 2 | 1 |
| Different group indices, different bits | 0 | 5 |

This includes color 4 within a class. Call $`0,2,4`$ the internal colors and $`1,3,5`$ the crossing colors.

**Theorem.** Suppose the vertices can be partitioned into these twelve classes of size $`d/2+o(d)`$ each, with only $`o(d^2)`$ edges differing from the table. Then the number of rainbow bowties is $`\Omega(d^3)`$. For every sufficiently large even $`d`$ there is a balanced example with class sizes $`d/2+O(1)`$, only $`O(d)`$ differing edges and $`O(d^3)`$ rainbow bowties.

The [criterion for a Latin square across the cut](https://github.com/1337isnot1337/solved-conjectures/blob/9e4fcaa3776b295f6977277f82932a6187fc9c55/research/erdos-tuza-rainbow-bowtie/CUT.md) gives a different exponent. Here only color 0 occurs with every pair of crossing colors in a rainbow triangle in the table.

## Lower bound

Suppose along a sequence that the count is $`o(d^3)`$. A palette is the unordered set of colors of a rainbow triangle. Complementary palettes at one vertex give a bowtie, as triangles using disjoint sets of colors cannot share an edge.

Call a vertex typical if it is incident to at most $`\epsilon_d d`$ deviations from the table, where $`\epsilon_d\to0`$ slowly enough that only $`o(d)`$ vertices are omitted. Every typical vertex lies in $`\Omega(d^2)`$ triangles on **each** of the following palettes, with uniform constants.

```math
024,\quad 145,\quad 123,\quad 235,\quad 013,\quad 035,\quad 015.
```

Indeed, 024 occurs inside a side by using two vertices of the same group with different bits and one of another group. For two vertices in one side and one opposite, the three rows of the table for the same-side edge give respectively 145, the two choices 123 and 235, and the last three choices. These are all the possibilities. The table is transitive on classes by exchanging sides, permuting group indices and flipping all bits. For any fixed typical vertex each prescribed pair of other classes offers $`\Omega(d^2)`$ choices before removing $`o(d^2)`$ errors and coincidences.

Consequently there are only $`o(d)`$ triangles touching even **one** typical vertex and having one of the complementary palettes

```math
135,\quad 023,\quad 045,\quad 014,\quad 245,\quad 124,\quad 234.
\tag{1}
```

Each such triangle has $`\Omega(d^2)`$ completions and a bowtie has just two triangles.

### Placing all vertices on sides

We use limits of the numbers of neighbors of a vertex in each class and color, divided by $`d`$. A positive proportion means a positive limit after passing to a subsequence. The vertex may vary with $`d`$. There are only finitely many entries in a profile, so we can always take such a subsequence. Conclusions that certain counts are $`o(d)`$ are uniform over the vertices in question. Otherwise a sequence of violating vertices would have a subsequence contradicting the same argument. We may ignore the $`o(d)`$ atypical vertices in these limits.

For every vertex $`x`$, its color-2 and color-4 neighbors lie, up to $`o(d)`$ exceptions, on the same side. Indeed, positive proportions of the two colors on opposite sides give $`\Omega(d^2)`$ triangles with two typical neighbors and colors 2, 4 and a crossing color, all forbidden by (1). Put $`x`$ on that common side. Typical vertices keep their original sides.

Suppose $`x`$ is put in $`U`$, and a positive proportion of its color-0 neighbors are in $`V`$. Comparing them with the color-4 neighbors of $`x`$ in $`U`$ shows that the two sets must have the same single group index $`i`$. Otherwise we get 014 or 045 on $`\Omega(d^2)`$ triangles, by taking typical neighbors in two different groups. In particular $`x`$ sends color 4 to all but $`o(d)`$ vertices of $`U_i`$.

By the internal degree $`3d`$, a positive proportion of edges from $`x`$ into $`U`$ must now have crossing colors. They go outside $`U_i`$ up to $`o(d)`$ exceptions. Every typical endpoint there sees $`d/2+o(d)`$ vertices of $`U_i`$ by color 2, giving forbidden triangles with $`x`$ by (1). This is impossible. The same argument with the sides exchanged shows that **every vertex** has only $`o(d)`$ edges using an internal color across the new cut and only $`o(d)`$ edges using a crossing color inside its side.

### A single wrong crossing edge

Every edge across this cut in an internal color must have color 0. Otherwise it has color 2 or 4, and the other of these two colors at one endpoint reaches $`d-o(d)`$ typical vertices in its own side joined to the opposite endpoint by crossing colors. These triangles violate (1).

Take any such edge $`xy`$ of color 0, with $`x\in U`$, $`y\in V`$. All but $`o(d)`$ of the color-4 neighbors of $`y`$ see $`x`$ in color 3. Indeed the colors 1 and 5 give 014 and 045, and there are only $`o(d)`$ other exceptions by the placement. Both degrees are $`d`$, so

```math
|N_3(x)\mathbin{\triangle} N_4(y)|=o(d).
\tag{2}
```

Here $`N_c(x)`$ denotes the color-$`c`$ neighborhood and $`\triangle`$ denotes symmetric difference. In particular there are $`d-o(d)`$ triangles of palette 034 at $`x`$. The color-2 neighbors of $`y`$ similarly give $`d-o(d)`$ triangles in total of palettes 012 and 025 at $`x`$, since 023 is forbidden by (1) up to $`o(d)`$ exceptions. At least one of these two counts is at least $`d/3`$ for large $`d`$.

Multiplying counts of complementary triangles at $`x`$, we conclude that at $`x`$ there are $`o(d^2)`$ triangles of palette 125 and $`o(d^2)`$ triangles of palette $`\{3,4,t\}`$ for some $`t\in\{1,5\}`$. The first conclusion uses 034. For the second choose the complement of the more frequent of 012 and 025. Write $`s`$ for the other member of $`\{1,5\}`$.

### Recovering a group index

If $`x`$ sends a positive proportion of color 4 into $`U_i`$, it sends only $`o(d)`$ edges of color $`t`$ into $`V_i`$. Otherwise the table supplies $`\Omega(d^2)`$ triangles on $`\{3,4,t\}`$ at $`x`$.

If two or more indices receive positive proportions of color 4, then color $`t`$ must occupy a whole remaining group opposite $`x`$ up to $`o(d)`$ edges, since it needs $`d`$ positions. Color $`s`$ must reach a positive proportion of some different opposite group. Use the same bit in both groups, choosing a bit with a positive proportion of $`s`$ in the latter. The joining color 2 then gives $`\Omega(d^2)`$ triangles on 125 at $`x`$, a contradiction. Hence $`N_4(x)`$ agrees up to $`o(d)`$ vertices with one $`U_i`$. The same holds at $`y`$ with some $`V_j`$.

By (2), $`N_3(x)`$ agrees up to $`o(d)`$ vertices with $`V_j`$. We must have $`i=j`$. Otherwise color $`t`$ reaches only $`o(d)`$ vertices in $`V_i`$ by the preceding restriction and only $`o(d)`$ in $`V_j`$ by the color-3 degree. It would occupy the remaining group, giving the same contradiction with 125. In each of the other two groups $`V_h`$, the colors 1 and 5 each occupy $`d/2+o(d)`$ positions. Indeed, for a fixed bit the colors at $`x`$ to the two corresponding classes must be the same up to $`o(d)`$ exceptions or there would again be $`\Omega(d^2)`$ triangles on 125. Each color needs one of the two bits to reach degree $`d`$.

### The finite degree obstruction

Take $`U`$ to be the smaller side after placement. Since $`|V|\ge3d+1`$, every vertex of $`U`$ has an edge in an internal color to $`V`$. Assign each $`x\in U`$ the index $`i`$ just recovered. A typical vertex keeps its group, so all three assigned groups have size $`d+o(d)`$. Each $`x`$ sees almost all of $`V_i`$ by color 3 and half of each other group by each of colors 1 and 5, up to $`o(d)`$ exceptions.

One assigned group has size at most $`d`$ since $`|U|\le3d`$. Every vertex $`x`$ in this group has a color-4 neighbor $`u`$ outside it. This neighbor is still in $`U`$, since no crossing edge has color 4. As $`u`$ has a different index, the witnesses in $`V_i`$ give at least $`d/3`$ triangles of each palette 134 and 345 at $`x`$ for large $`d`$. Earlier the crossing edge at $`x`$ gave at least $`d/3`$ triangles on one of 012 and 025. Either choice therefore gives at least $`d^2/9`$ bowties centered at $`x`$. Summing over the $`d+o(d)`$ vertices of this group contradicts the assumed $`o(d^3)`$ count.


## Construction with $`O(d^3)`$ bowties

First let $`d=2n`$ with $`n\ge4`$ even. Use twelve classes of $`n`$ ordinary vertices each and one extra vertex $`w`$ in $`V_{00}`$. Start with the prescribed colors. In the changes below all matchings are perfect matchings of the stated **ordinary** classes, or within one ordinary class when so specified. No change touches $`w`$. Group indices in sums are taken modulo three.

Each ordinary vertex initially has two classes of each color in its row. Omitting itself costs one unit of color 4, and its edge to $`w`$ contributes one extra unit in the table color. At $`w`$ all degrees are already correct.

1. For $`b=0,1`$, change a matching between $`U_{0b}`$ and $`V_{0b}`$ from 3 to 0. For $`i=1,2`$ and both bits $`b`$, change a matching between $`U_{ib}`$ and $`V_{i0}`$ from 3 to 0. Also change a matching between $`U_{ib}`$ and $`V_{(3-i)0}`$ to color 3, from 1 if $`b=0`$ and from 5 if $`b=1`$.
2. Inside each $`V_{0b}`$ change a matching from 4 to 3. Inside each $`V_{i0}`$ for $`i=1,2`$ change two disjoint matchings from 4, one to 1 and one to 5.
3. Inside $`V_{i1}`$ for $`i=1,2`$ change a matching from 4 to 0.

Now all crossing colors have degree $`d`$ everywhere. In $`U`$ the first change lost a 3 at each vertex of index zero, exactly its initial excess. At each other vertex the changes lost the initial excess of 1 or 5. In $`V`$ the second step restores the losses from the first. The remaining excesses over $`d`$ are

| Ordinary vertices | Color 0 | Color 2 |
| --- | ---: | ---: |
| All $`U`$ and both $`V_{0b}`$ | 1 | 0 |
| $`V_{10},V_{20}`$ | 2 | 1 |
| $`V_{11},V_{21}`$ | 2 | 0 |

Only color 4 is deficient. Remove these excesses as follows.

4. On each side $`S\in\{U,V\}`$, change a matching between $`S_{i0}`$ and $`S_{(i+1)1}`$ from 0 to 4 for each $`i`$. In $`V`$ change a further matching between $`V_{i0}`$ and $`V_{(3-i)1}`$ from 0 to 4 for $`i=1,2`$.
5. Change a matching between $`V_{10}`$ and $`V_{20}`$ from 2 to 4.

The repeated pair of classes in step 4 can use two disjoint matchings by a cyclic shift. Two disjoint matchings inside a class in step 2 are given by the alternating edges of a cycle on the $`n`$ vertices. This verifies all changes and all degrees.

The changed edges form a graph of bounded maximum degree. A rainbow bowtie needs at least two changed edges. Indeed, with none the number of crossing colors is even. With one, the only changes that can alter this parity are 3 to 0 across equal group indices and 4 to a crossing color within a class. The latter cannot give a rainbow triangle with the other two edges unchanged, since its endpoints have identical table rows. The former gives only 034, 012 or 025 in a rainbow triangle, by considering whether the third vertex has the same group index as the endpoints. None of their complements occurs in the unchanged table.

There are $`O(d)`$ adjacent pairs of changed edges, each leaving two vertices to choose. There are $`O(d^2)`$ disjoint pairs, each leaving one vertex to choose. Since a fixed five-set supports only a bounded number of bowties, this gives $`O(d^3)`$ in total.

For odd $`n\ge5`$, make the construction with $`n-1`$ ordinary vertices per class and $`w`$. Add one new vertex per class, using the table on edges between new and ordinary vertices. On the twelve new vertices together with $`w`$ use cyclic distance modulo 13, with its six distances assigned to the six colors. Each ordinary vertex gains two of each color, as does $`w`$. Each new vertex sees $`2(n-1)`$ of each color among ordinary vertices and two more on the thirteen-set. Bowties touching any edge of this thirteen-set number $`O(d^3)`$, since there are constantly many such edges. The previous two-change count applies to all remaining bowties.

## Review and scope

Two independent internal AI readers checked the written proof on 27 December 2026 at SHA-256 `ec7b487cb89afcc64dd55cc5f7a14d70e3c7f0adc4ceeb0183a3d36ce719bb1e`. Both checked the seven palettes and their complements, the reassignment of exceptional vertices, the consequences of a single crossing edge of color 0, recovery of the group index, and the final degree obstruction. They also checked the matching changes, degree accounting, parity argument and extension for odd $`n`$. Neither found a gap. This record was added after review.

The proof uses the twelve-part table from the cited paper. It does not require a computer search. There is no claim of external refereeing or Lean verification. To settle the original bowtie problem one would need to address colorings far from this twelve-part pattern as well.
