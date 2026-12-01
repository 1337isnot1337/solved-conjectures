# Chord-rich cycles in dense families of cosets of normal subgroups

**Partial theorem for Erdős #642, Erdős worker 22.** Let $`0<\delta\le1`$. Let $`G`$ be any finite group, let $`L\subseteq G`$ have size at least $`\delta |G|`$, and fix an arbitrary list of normal subgroups $`H_i`$. Form an incidence graph between labels $`x\in L`$ and the cosets $`xH_i`$, tagging the point by its class $`i`$. Include every such incidence. For this family there is a constant $`C(\delta)`$ such that more than $`C(\delta)`$ edges per vertex force a cycle having at least as many chords as vertices. Subgroup sizes may differ without bound. In particular the threshold is absolute for the full-label model $`L=G`$, including every finite abelian coset model with full labels.

## A four-dimensional grid

Use all 256 words in $`\{0,1,2,3\}^4`$ as labels. Points are axis lines, specified by a coordinate to omit and the three remaining digits. Every label belongs to four lines and each line has four labels. This bipartite graph has a Hamilton cycle. Here is a certificate starting at the zero word. At each step take $`i`$ to be the sum of the current digits modulo four, numbering coordinates from zero. Cross the line in direction $`i`$ and add the next listed digit to coordinate $`i`$ modulo four.
```text
3331212333221213132221113111111313313232213233123333311232223321
1333131331131333112113212231223113233133223232323331221332122111
3231113322312313133231331332331232131113122321211121121311111232
3331312331333133133322131213333313311331233312331322231221113232
```
This visits 256 different words and returns to zero. Each line has exactly one word whose digit sum selects its direction, so the crossed lines are distinct too. The 512-vertex cycle spans 1,024 edges and therefore has 512 chords. The [certificate checker](verify_coset_grid.py) tests both kinds of distinctness, closure and the chord count directly.

There is also a certificate-free existence argument. Write $`A=(\mathbb Z/4\mathbb Z)^4`$ and allow each nonzero increment in the selected direction to define an arc on words. Translations by zero-sum vectors and the map $`g(x)=\sigma(x)+e_0`$ preserve these arcs, where $`\sigma`$ cyclically shifts coordinate $`i`$ to $`i+1`$. The translations form a group of order 64 normalized by $`g`$. The map $`g`$ raises the digit sum by one and $`g^4`$ is a zero-sum translation. Thus the generated group has order 256 and acts regularly on the 256 words.

The digraph is strongly connected. Within digit-sum layer $`i`$, moving to layer $`i+1`$ and immediately back translates by $`e_i-e_{i+1}`$, with indices modulo four. The displacements of walks from layer zero back to layer zero form a subgroup: translation invariance permits concatenation, and finiteness gives inverses. To obtain the same difference for arbitrary $`i`$, go from layer zero to $`i`$, take either the two-step loop or no loop, and return to zero by the same chosen layer transition in both walks. All layer transitions have displacements depending only on their two layer indices. Subtracting the two return displacements gives $`e_i-e_{i+1}`$. These differences generate all zero-sum translations, and a single move from layer zero reaches each other layer. Thus this is a connected Cayley digraph of a group of prime-power order. Witte's theorem supplies a directed Hamilton cycle, which lifts through the axis lines as above. [Witte, 1986](https://doi.org/10.1016/0095-8956(86)90068-7)

## Positive-density boxes in the group

Take four of the normal subgroups. Suppose that for each ordered pair $`i\ne j`$ their relative intersection $`|H_i\cap H_j|/|H_i|`$ is at most $`\eta`$, where $`8064\eta<\delta^{256}`$. Independently sample four uniform elements $`h_{i,a}\in H_i`$ per class (with replacement), with $`a\in\{0,1,2,3\}`$. For some samples and some $`x\in G`$, all the labels
```math
x h_{1,a_1}h_{2,a_2}h_{3,a_3}h_{4,a_4}
```
are in $`L`$ and form a copy of the grid.

For the density assertion, if $`S\subseteq G`$ has density $`p`$, the expected density of $`\bigcap_{a=0}^3 S h_{i,a}^{-1}`$ is at least $`p^4`$. Indeed at a fixed $`x`$ the probability equals the fourth power of the density of $`S`$ in $`xH_i`$. Average over $`x`$ and use convexity. Starting with $`L`$, apply the operation in coordinate order $`4,3,2,1`$ with fresh samples. By conditional expectation and convexity the expected final density is at least $`\delta^{256}`$. The reversed order gives precisely the displayed products, even when $`G`$ is nonabelian.

For each $`j`$, apply the quotient map $`G\to G/H_j`$. The coordinate $`a_j`$ disappears, so the 64 possible triples in the other coordinates index candidate lines of this class. For two different triples choose a coordinate $`i`$ on which they differ. Condition on every sample except the element indexed by the first triple at $`i`$. Equality of the quotient products fixes a single quotient value for this element, since multiplication by the fixed factors before and after it is bijective. The probability of that value is at most $`\eta`$. Four classes and $`\binom{64}{2}`$ pairs per class give collision probability at most $`8064\eta`$. This bound is independent of the common left multiplier $`x`$. The final density is at most one, so its expectation on collision-free samples is positive. Take a surviving $`x`$. Within each class, exactly the intended coordinate lines agree. Distinct words also give distinct labels, since equality would force agreement of the triples for every omitted coordinate. This embeds all required incidences and the Hamilton cycle of the grid.

## Large intersections and the edge threshold

Set $`\eta=\delta^{256}/16128`$ and choose an integer $`T\ge4/(\delta\eta^3)`$. If at least 20 classes have subgroup order at least $`T`$, order 20 of them by nondecreasing subgroup size. Color a pair red when the fraction of the smaller subgroup in the intersection is greater than $`\eta`$, blue otherwise. The elementary Ramsey bound $`R(4,4)\le\binom63=20`$ gives four classes of one color. For a blue four-set the intersection fractions in both directions are at most $`\eta`$, so the grid argument applies.

In a red four-set let $`H`$ be the smallest subgroup. Each of its intersections with the other three has index less than $`1/\eta`$ in $`H`$. The intersection $`K`$ of all four has index at most the product of those three indices, hence $`|K|\ge T\eta^3`$. Some coset of $`K`$ has at least $`\delta|K|\ge4`$ labels in $`L`$. They agree on the four class points, giving $`K_{4,4}`$. A Hamilton cycle there has eight vertices and eight chords.

If fewer than 20 classes have order at least $`T`$, write $`s`$ for the number with order below $`T`$. Each small class contributes at least $`|L|/T`$ points, since a coset contains at most $`T`$ labels. There are at most $`(s+19)|L|`$ incidences and at least $`(1+s/T)|L|`$ vertices. Their ratio is at most $`\max(T,19)`$. This proves the theorem.

An arbitrary multipartite system can encode labels as a sparse subset of a product group via their coordinate tuples. The bound here depends on the density in the group, and gives no absolute threshold when that density tends to zero. [Deterministic degree-separated reduction](GRADED-TRANSVERSALS.md) · [Research issue](https://github.com/1337isnot1337/solved-conjectures/issues/1121)
