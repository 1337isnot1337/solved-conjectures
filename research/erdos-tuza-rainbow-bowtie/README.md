# A local palette restriction for the six-color bowtie

For all sufficiently large $`d`$, either there are $`\Omega(d^3)`$ rainbow bowties or [every partition of the colors into three groups gives $`\Omega(d^3)`$ triangles using all three groups](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-tuza-rainbow-bowtie/GROUPS.md). In particular, in a counterexample the palettes occurring on a positive fraction of triangles must have connected links at every color. The [sparse pair theorem](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-tuza-rainbow-bowtie/PAIR.md) proves the first grouping case, where two groups are singletons. The order of the bowtie threshold is sharp.

**New, 27 December 2026, read by an independent Codex reviewer.** For all sufficiently large $`d`$, [a coloring without a rainbow bowtie has $`\Omega(d^6)`$ pairs of vertex-disjoint triangles with complementary palettes](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-tuza-rainbow-bowtie/DISJOINT.md). The proof determines all limits with fewer such pairs and excludes them with exact degrees. In a large counterexample the palettes must therefore vary between vertices.

For some absolute $`c>0`$ and all sufficiently large $`d`$, [either every vertex lies on at least $`cd^2`$ rainbow triangles using each prescribed color, or there are at least $`cd^4`$ rainbow bowties](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-tuza-rainbow-bowtie/SPARSE.md). The order in the second alternative is sharp. In particular a counterexample would need quadratic incidence in all colors at every vertex.

The [total-error cut theorem](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-tuza-rainbow-bowtie/TOTAL.md) gives the sharp lower bound $`\Omega(d^3)`$ for $`o(d^2)`$ errors in total when three colors are prescribed within the two sides of a cut and the other three across. Both results use a finite support check for exceptional vertices.

In a coloring with no rainbow bowtie, [every vertex must see every color on a rainbow triangle](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-tuza-rainbow-bowtie/EVERY.md). This rules out the entire ten-palette case in the table below.

For [six nearly equal classes](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-tuza-rainbow-bowtie/SIX.md) with one color per class pair and within each class up to $`o(d^2)`$ exceptions, the sharp bound is $`\Omega(d^4)`$. This covers the six-part pattern of 6l5uar as well as all other such tables.

For [any prescribed color](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-tuza-rainbow-bowtie/ACTIVE.md), at least $`4d+2`$ vertices belong to a rainbow triangle using it. Thus if there is no rainbow bowtie, at most $`2d-1`$ vertices can realize the ten palettes omitting that color.

The [uniform cut theorem](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-tuza-rainbow-bowtie/NEARCUT.md) proves the sharp lower bound $`\Omega(d^3)`$ if three colors are used inside the two parts and the other three across, with $`o(d)`$ errors at each vertex uniformly. No pattern of individual colors is required.

The [twelve-part theorem](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-tuza-rainbow-bowtie/TWELVE.md) gives a sharp order of $`d^3`$ near the balanced twelve-part pattern of 6l5uar. The matching construction also gives a general upper bound of $`O(d^3)`$ on the minimum number of rainbow bowties.

The [cut criterion and construction](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-tuza-rainbow-bowtie/CUT.md) give a sharp lower bound in order near a three-color Latin square between two parts, with no additional pattern required inside the parts.

**27 December 2026.** A [further argument](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-tuza-rainbow-bowtie/FOUR.md) rules out a vertex with only four palettes in a coloring with no rainbow bowtie. The heavy triples can still be the first row below when additional lighter triples occur.

**Partial result for [issue 1809](https://github.com/1337isnot1337/solved-conjectures/issues/1809).** Give every vertex of a complete graph exactly $d$ neighbors in each of six colors, where $d$ is a positive integer. The graph has $6d+1$ vertices. A rainbow bowtie consists of two triangles sharing exactly one vertex and using all six colors once. This is one case of [Erdős and Tuza, Problem 1](https://doi.org/10.1016/S0167-5060(08)70377-7) and [Erdős 811](https://www.erdosproblems.com/811). The [December 2026 open regimes](https://github.com/6l5uar/erdos-811/blob/e11092399de5a6ebe5d1db57aa4ef1a9587b1af2/paper/erdos811.tex#L734-L741) separate it from the case of disjoint triangles.

**Lemma.** Fix a vertex $v$. Write $t(P)$ for the number of rainbow triangles through $v$ with unordered color triple $P$. Call a triple **heavy** when $t(P)\ge6d/5$. If $v$ is not the center of a rainbow bowtie, then, after a permutation of the colors depending on $v$, the heavy triples include all members of at least one row below.

| Size | Required triples |
| ---: | --- |
| 4 | 012 034 135 245 |
| 6 | 012 013 023 135 235 045 |
| 7 | 012 013 124 234 135 235 145 |
| 10 | 012 013 023 123 014 024 124 034 134 234 |

For example, if some color belongs to no heavy triple through $v$, all ten triples avoiding that color are heavy. Each of the first three rows uses every color. This implication also holds at small degrees whenever its hypotheses hold.

## Proof

The triples occurring at $v$ contain no complementary pair. Triangles on complementary palettes cannot share an edge, so if both contain $v$ they give the required bowtie. Extend the occurring triples arbitrarily to a family $X$ choosing exactly one triple from each complementary pair. Write $H$ for the heavy triples, a subset of $X$.

Let $A_a$ be the $d$ neighbors joined to $v$ in color $a$. A test consists of a nonnegative integer matrix $W$ of order six and a set $F$ of triples. For the edge $xy$ with $x\in A_a$, $y\in A_b$ and color $c$, assign cost $W_{ac}+W_{bc}$. Count each unordered edge outside $v$ once. Each $x\in A_a$ sees $d$ edges of each color except for only $d-1$ edges of color $a$ after deleting $v$. Thus total cost is

```math
d^2\sum_{a,c}W_{ac}-dT,\qquad T=\sum_a W_{aa}.
```

For $a\ne b$ define a symmetric lower bound for the repeated-color and free cases

```math
m_{ab}=\min\{W_{ac}+W_{bc}: c\in\{a,b\}\text{ or }\{a,b,c\}\in F\}.
```

For each triple $P$ let $L(P)$ be the maximum of zero and the six values $m_{ab}-W_{ac}-W_{bc}$ over orderings $(a,b,c)$ of $P$. An edge between different sets costs at least $m_{ab}$ except for a possible loss at most $L(P)$ if it makes a rainbow triangle with $v$ on palette $P$. Edges within a set have nonnegative cost. Each test used below satisfies

```math
T>0,\qquad \sum_{a\lt b}m_{ab}=\sum_{a,c}W_{ac}.
```

There are $d^2$ edges between each two sets. Comparing the two counts of total cost gives

```math
dT\le\sum_{P\in X}L(P)t(P).
```

Consequently the following two conditions together are impossible.

1. Every member of $H$ has loss zero.
2. The sum of the losses on $X$ is at most $5T/6$.

Indeed, if every loss on $X$ is zero we already have a contradiction. Otherwise the right side is strictly less than $6d/5$ times the sum of those losses, since every positive loss on $X$ belongs to a triple outside $H$.

## Finite check

The [standard-library checker](check_local.py) contains the six tests, with each matrix written as six strings of digits. It checks the trace and sum identities, computes all losses and allows every permutation of the colors. It enumerates the $2^{10}$ choices of $X$ by pairing each triple containing zero with its complement. The property being tested is invariant under color permutations, so it skips a family only if obtained by a permutation of one already checked.

For each representative, the checker enumerates every subset $H$ of its ten triples. It accepts a subset if it includes a relabeling of a row of the table. In every other case it finds a test satisfying both impossible conditions. This proves the lemma. The search that suggested the six matrices used linear programming. The proof uses only the supplied small integers.

From the repository root run `python3 research/erdos-tuza-rainbow-bowtie/check_local.py` with assertions enabled. The count is 756 labeled row patterns, 13 orbits of completions, 1,024 completions and 11,809 subsets requiring exclusion over the 13 representatives.

## Remaining question

The row and permutation can vary from vertex to vertex. The [disjoint-triangles theorem](https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af/research/erdos-tuza-rainbow-triangles/proof.md) gives two complementary palettes somewhere for $d\ge104$. To answer the bowtie question affirmatively one must still force complementary palettes at the same vertex for all sufficiently large admissible orders. The local tests alone do not do this.

Cinna Davis and GPT-6.3 Astra, 12 December 2026. Computer-assisted partial result. No independent mathematical review or Lean verification.
