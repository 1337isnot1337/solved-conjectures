# A shorter threshold and smaller search at seven colors

**Computer-assisted partial theorem for [Erdős 1011](https://www.erdosproblems.com/1011).** With $`T(a)=\lfloor a^2/4\rfloor`$ and $`M_7(n)`$ the maximum edge count in a triangle-free graph requiring at least seven colors, there is an integer $`C_7`$ such that

```math
 M_7(n)=T(n-23)+C_7 \quad(n\ge12675),
 \qquad -191\le C_7\le276 .
```

The forcing threshold is one greater. The [43-vertex base](SMALL-LIFT.md) supplies the lower bound. The exact value of $`C_7`$ and the least sufficient order are still undetermined. The check below needs the order-23 census and only 88 explicit colorings.

## 1. Deletion graphs

The [order-22 certificates](SEVEN.md) and construction give $`g(7)=23`$. Consider a triangle-free graph requiring at least seven colors in which deleting a set $`S`$ of size 23 leaves independent parts $`P,Q`$. Let $`F`$ be the subgraph on $`S`$. Its chromatic number is at least five since two new colors suffice on the parts. It is exactly five by [Goedgebeur, Theorem 2](https://arxiv.org/pdf/1707.07581#page=2), since a triangle-free graph requiring six colors has at least 32 vertices.

Every proper five-coloring of $`F`$ must have an independent set seeing all five colors. Otherwise each vertex in $`P`$ can take a color missing on its independent neighborhood in $`S`$, and a sixth color suffices on $`Q`$.

Let $`i(F)`$ count independent subsets, including the empty set. Let $`w(F)`$ be the sum of the 23 largest sizes among **distinct** independent subsets. We claim that every possible $`F`$ satisfies

```math
 i(F)\le6326,\qquad e(F)+w(F)\le276 .
```

The [journal paper](https://doi.org/10.1002/jgt.22467) and [preprint, Tables 1 and 2](https://arxiv.org/pdf/1707.07581#page=7) give 315,457 triangle-free five-chromatic graphs on 23 vertices up to isomorphism. The [checker](deletions.cpp) computes both quantities on every graph in the [House of Graphs file](https://houseofgraphs.org/data/kchromatic/5chromatic/tf_graphs_23v_5chrom.g6.gz). Exactly 88 records violate at least one bound. For each, the [certificate](exceptions23.txt) supplies a proper five-coloring with no independent set seeing all five colors. This eliminates all 88 and proves the claim, subject to the published census.

## 2. Applying both bounds

Use the [records and neighborhood inequalities](SUPPORT.md#1-records-with-expansion-on-independent-sets) at deletion size 23. Labels within a part are distinct independent sets of $`F`$ and include the empty label. Thus each part has at most $`6326`$ vertices. For the correction take endpoints $`P_0`$ of a maximum matching from $`S`$ into $`P`$. The [matching argument](PROOF.md#3-sharp-vertex-stability) gives

```math
 c\le e(F)+e(S,P_0)\le e(F)+w(F)\le276 .
```

Indeed the missing pairs in $`P_0\times Q`$ pay for the edges from $`Q`$ to $`S`$ by matching each label of $`Q`$ separately into $`P_0`$. Every vertex of $`P`$ outside $`P_0`$ misses at least its own label size in $`Q`$. Distinctness bounds the sum for the at most 23 matched vertices by $`w(F)`$. The same estimate applies to the matched restriction $`c_0`$ of the [cost algorithm](COVERS.md#3-describing-a-full-record), since the retained parts still satisfy the neighborhood inequalities and have the same $`F`$. Thus the optimum can be described by listing at most $`24+276+191=491`$ labels per side before the completion rule.

Let $`C_7`$ be the largest correction over these records. A record exists by the [construction](SMALL-LIFT.md), whose deletion is minimum. At $`n\ge23+2\cdot6326=12675`$ every record fits with balanced parts. Duplicating empty labels realizes $`T(n-23)+C_7`$. Conversely the [extremal reduction](PROOF.md#proof-of-the-formula) gives the corresponding upper bound for a maximizer with minimum deletion 23.

If the minimum deletion is at least 24, [vertex stability](PROOF.md#3-sharp-vertex-stability) bounds the edge count by $`T(n-24)+24^2`$ since $`n\ge5\cdot24`$. This is below $`T(n-23)-191`$, as $`\lfloor(n-23)/2\rfloor>24^2+191`$. This proves the formula.

## 3. Reproduction

Run here on a system with a C++20 compiler, gzip and SHA-256 utilities. The digest applies to the decompressed graph6 file.

```sh
set -eu
tmp=$(mktemp -d)
curl -fsSL https://houseofgraphs.org/data/kchromatic/5chromatic/tf_graphs_23v_5chrom.g6.gz -o "$tmp/graphs.gz"
gzip -dc "$tmp/graphs.gz" > "$tmp/graphs.g6"
printf '%s  %s\n' 478d4a2390b93abf7832a289d46f991c7cb1afb56c64139809a8734f33dc16bb "$tmp/graphs.g6" | sha256sum -c -
c++ -std=c++20 -O3 -Wall -Wextra -Wpedantic deletions.cpp -o "$tmp/check"
"$tmp/check" "$tmp/graphs.g6" exceptions23.txt
```

The run gave `315457 graphs, 88 exclusions, bounds 6326 and 276`. Graph6 bits are read from high to low, in columns of the upper triangle. The recursion visits every independent set once by choosing its vertices in increasing order and deleting neighbors of each choice from the remaining candidates. The resulting size counts give both bounds by summation, taking only the largest 23 entries for the second.

Each certificate line starts with the one-based graph index and gives five vertex masks with bit zero for vertex zero. The check requires these to partition the vertices into independent sets. It tries every choice of one vertex from each mask, removing neighbors of prior choices. Reaching the end would exhibit an independent rainbow set and fail the check. The bounds do not require a classification of which of the other graphs work as deletions.

A second check on a fresh download decoded all 88 exceptional rows in NetworkX and enumerated maximal cliques of their complements. Each missed at least one certificate color. The order-23 data and its completeness are external computational inputs. See also the [source audit](PRIOR.md) for the underlying extremal question and the earlier algorithmic work. Cinna Davis and GPT-6.3 Astra, 12 December 2026. No independent mathematical review or Lean verification.
