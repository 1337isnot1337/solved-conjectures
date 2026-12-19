# A power bound for matchings with few possible triangle labels

[One-sail problem](README.md) · [Admissible matchings](matchings.md) · [Comparison with common abelian labels](common-labels.md) · [Checks](check_products.py)

Fix a number $t$ of colors and $`0\lt\eta\le1`$. There is a number $`\delta=\delta(t,\eta)>0`$ with the following property for large $n$.

**Difference theorem.** Label the vertices of an $n$-vertex graph by distinct elements of one group. The group can be infinite or noncommutative. Suppose at most $`n^{2-\eta}`$ unordered pairs are missing. Color the edges with $t$ colors and partition them into monochromatic matchings. Suppose that

- no matched edge lies in a triangle of its color on the endpoints of its matching, and
- all the edges in each matching have the same group difference $`x^{-1}y`$ up to inversion.

Then the number of matchings is greater than $`n^{1+\delta}`$. The colors can depend on both endpoints.

For example, this gives a polynomial loss for an XOR construction, even if the labels form a sparse subset of the ambient vector space. The [common-label theorem](common-labels.md) covers arbitrary mixtures of fixed sums and differences in an abelian group at linear cost. The present proof gets a power saving on the multiplicity side in exchange for a polynomial saving on the missing pairs. Arbitrary sums in odd-order groups need not meet its hypotheses.

## 1. A more general test

Write $m(x,y)$ for the matching containing the edge $xy$. Give each **ordered** edge a value $d(x,y)$ in a finite set $D$ of used values. Require that each value occurs on at most $n$ ordered edges. For $u$ in $D$ write

```math
 k(u)=\big|\{m(x,y):d(x,y)=u\}\big|.
```

The order of the endpoints affects the value but not the matching. Take $R$ to be the multicolor Ramsey number for a triangle in $t$ colors. Put $`B=16R^2`$ and choose

```math
 \theta=\frac{\eta}{4B^{R+1}} .
```

**Theorem.** In a $t$-colored graph with at most $`n^{2-\eta}`$ missing pairs, a partition into admissible matchings cannot satisfy both of the following conditions for large $n$.

1. The cost $`\sum_{u\in D}k(u)`$ is at most $`n^{1+\theta}`$.
2. For each pair of values $u,v$ one can give a list of at most $`n^\theta`$ values. On every ordered triangle $`(x,y,z)`$, with at most $`n^{3-\eta}`$ exceptions in total, $d(y,z)$ is on the list for $`(d(x,y),d(x,z))`$.

In the difference case fixing the first vertex and the value fixes the second vertex, and the third value is $`u^{-1}v`$. Each matching uses at most two values across orientations, proving the difference theorem with $`\delta=\theta/2`$. In an abelian group one can also use a mixture of sums and differences if the set of doubles of the vertex labels has size $`n^{o(1)}`$. Here too a value and a first vertex determine the second vertex. Record the sign in $`d(x,y)=(\sigma,x+\sigma y)`$. For two values out of $x$, the two other vertices are $`\sigma(u'-x)`$ and $`\tau(v'-x)`$, where primes denote the group components. For either possible sign on their joining edge, its value depends on $x$ only through $2x$. Each matching of a fixed type and value up to orientation contributes at most two to the cost.

## 2. Two tuples with the same matching labels

Call an ordered tuple of distinct vertices **good** if it spans a clique and for all $`i\lt l\lt h`$, its vertex at position $h$ is an endpoint of the matching on positions $i,l$. A good tuple of length $R$ is impossible. In a monochromatic triangle on the tuple the last vertex sees both endpoints of the first edge and belongs to its matching's endpoint set.

Suppose both conditions of Section 1 hold. Let $`\alpha_j=B^j\theta`$. For $`1\le j\le R`$ we claim there are at least $`n^{j-\alpha_j}`$ good tuples $`(x_1,\ldots,x_j)`$ avoiding every exceptional ordered triangle and satisfying

```math
 k(d(x_i,x_l))\le n^{\alpha_j}\qquad (1\le i\lt l\le j).
 \tag{1}
```

Length one is immediate. Given the family at level $`j\lt R`$, record all its matching labels in position order. There are at most

```math
 n^{j-1+\binom j2(\theta+\alpha_j)}
```

different records. Indeed the $j-1$ values from the first vertex have at most $`|D|^{j-1}\le n^{(j-1)(1+\theta)}`$ choices. The remaining $`\binom{j-1}{2}`$ values have at most $`n^\theta`$ options apiece by the second condition. Now apply (1) for each position pair.

By Cauchy–Schwarz there are at least

```math
 n^{j+1-2\alpha_j-\binom j2(\theta+\alpha_j)}
 \ge n^{j+1-\alpha_{j+1}/4}
 \tag{2}
```

ordered pairs of tuples with identical matching records. Append the last vertex of the second tuple to the whole first tuple. This map is injective. Given the appended vertex, its partners in the specified matchings recover every other vertex of the second tuple. For $j=1$ nothing needs to be recovered.

The new vertex belongs to the endpoint set of **every** matching in the record. For a matching on the last position of the second tuple this is immediate. For a matching on two earlier positions it follows from goodness of that tuple. Therefore the extension is good provided the new vertex is distinct and joined to all the others.

Repeated vertices spoil at most $`j n^j`$ possible outputs. Missing pairs spoil at most $`2j n^{j+1-\eta}`$. Exceptional ordered triangles involving the new vertex spoil at most $`3j(j-1)n^{j+1-\eta}`$ more, by fixing the three positions and filling in the other vertices freely. By the first condition there are at most $`n^{1+\theta-\alpha_{j+1}}`$ values with cost exceeding the new threshold. Each such value occurs on at most $n$ ordered edges. Thus at most $`j n^{j+1+\theta-\alpha_{j+1}}`$ outputs violate (1) on a new edge. The old edges already meet the increased threshold.

All these losses are of smaller order than (2), since $`\theta\lt\alpha_{j+1}/2`$ and $`\alpha_{j+1}\lt\eta`$. This proves the induction for all large $n$. The contradiction at $R$ completes the proof.

## 3. Consequences for Steiner systems

Label the points of a Steiner triple system by distinct elements of a single group. For each point $z$, count the number of different group differences up to inversion among pairs completing $z$ to a block. Let $W$ be the sum of these counts over all points. For example the standard systems on the nonzero elements of binary vector spaces with blocks $`\{x,y,x+y\}`$ have $W=n$.

**Corollary.** Fix $t$ and $`0\lt\epsilon\lt1`$. For some $`\rho>0`$, if $`W\le n^{1+\rho}`$ and $n$ is large, every $t$-coloring of the blocks has more than $`n^{2-\epsilon}`$ monochromatic sails and more than $`n^{1-\epsilon}`$ vertex-disjoint sails in one color. The hypothesis can use just the blocks left after initially discarding at most $`n^{2-\epsilon}`$ blocks.

Take $`\eta=\epsilon/2`$ and $`\rho=\delta(t,\eta)/2`$. Suppose there are at most $`n^{2-\epsilon}`$ monochromatic sails. Remove one block from each. Alternatively, if every color has at most $`n^{1-\epsilon}`$ disjoint sails, take a maximal vertex-disjoint family over all colors. Its at most $`7tn^{1-\epsilon}`$ points meet every monochromatic sail. Delete every block through these points. In either case, also make the permitted initial deletions. At most $`O_t(n^{2-\epsilon})`$ pairs are now missing, at most $`n^{2-\eta}`$ for large $n$.

Color each remaining pair by its block, grouping it by the opposite point, color and difference up to inversion. This gives at most $tW$ matchings. If one fails admissibility, a triangle of its color on its endpoints gives a monochromatic sail with transversal the block on the matched edge, by the [forward matching argument](matchings.md#from-a-system-to-matchings). This is impossible after deletion. Now $`tW\lt n^{1+\delta(t,\eta)}`$ for large $n$, contradicting the difference theorem.

## Scope and checks

This is an obstruction for [Sárközy's Problem 1.3](https://real.mtak.hu/162638/1/98.pdf#page=2). No such labeling of arbitrary systems is known here. The [multiple-label construction](large-modulus.md) does not impose one group difference on every matching. This proof requires neither a density Hales–Jewett bound nor commutativity.

In the [finite checks](check_products.py) the tuple extension is tested directly using matching records. They also exercise the triangle-value law in a nonabelian group and the difference hypothesis for the binary examples. Run `python3 -I -B check_products.py` in this directory.

Written by Cinna Davis with OpenAI Codex, astra25 codex8-2, 12 December 2026. Author checks only. No independent mathematical review, external refereeing or Lean verification claimed.
