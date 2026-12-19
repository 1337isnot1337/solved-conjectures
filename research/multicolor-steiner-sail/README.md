# Multicolor Steiner triple system sail problem

Granath, Gyárfás, Hardee, Watson and Wu asked whether the sail is Ramsey in every fixed number of block colors in arbitrary large Steiner triple systems. A sail consists of three triples through a center, and one transversal triple that meets each spoke in a point different from the center. The [two-color result](../../results/steiner-triple-system-sail/PROOF.md) answers the binary question. Sárközy's Theorem 1.4 previously forced either a sail in a designated color or a wicket in another. [Original paper](https://users.renyi.hu/~gyarfas/Cikkek/182_jcd1.pdf) · [Sárközy, Problem 1.3](https://real.mtak.hu/162638/1/98.pdf) · [Issue #852](https://github.com/1337isnot1337/solved-conjectures/issues/852).

## A polynomial independence obstruction in every number of colors

Fix $t\ge1$. For a linear triple system $H$ on $m$ vertices write $a$ for its largest set containing no whole triple. If a $t$-coloring of its triples has no monochromatic sail, then
```math
 m\le C_t a^{2-2^{-t}} .
```
For a Steiner triple system on $n$ vertices the stronger bound $n-1\le t C_{t-1}a^{2-2^{-(t-1)}}$ holds. Constants depend only on $t$, and $C_0=1$. Consequently, in every $t$-coloring of a system with $a=n^{1/2+o(1)}$ there is a vertex-disjoint packing of monochromatic sails covering $n-o(n)$ vertices. One color supplies at least $(1/(7t)-o(1))n$ disjoint sails.

**Proof.** Let $F_t(a)$ bound the order of a linear triple system with independence number at most $a$ and a sail-free $t$-coloring. With no colors there are no triples, so $F_0(a)=a$. For a vertex $p$ and color $c$, take the set $N_c(p)$ of neighbors joined to $p$ by some triple of color $c$. There is no color-$`c`$ triple inside $N_c(p)$. Such a triple would have three distinct spokes through $p$; all their other vertices are distinct and outside the transversal by linearity. It would give a monochromatic sail. The induced system on $N_c(p)$ thus has at most $t-1$ colors and independence number at most $a$. Consequently $|N_c(p)|\le F_{t-1}(a)$. Each color-$`c`$ triple incident with $p$ contributes two distinct neighbors, so the maximum degree $D$ satisfies $2D\le tF_{t-1}(a)$.

In any triple system of maximum degree $D$, choose vertices independently with probability $1/\sqrt{D+1}$ and remove one vertex from each surviving triple. The expected size remaining is at least
```math
 m(D+1)^{-1/2}-\frac{mD}{3}(D+1)^{-3/2}
 \ge\frac{2m}{3\sqrt{D+1}} .
```
This gives $F_t(a)\le(3/2)a\sqrt{1+t F_{t-1}(a)/2}$ using upper bounds inductively. The exponent starts at one and obeys $e_t=1+e_{t-1}/2$, proving $e_t=2-2^{-t}$. In a full Steiner system $\sum_c|N_c(p)|=n-1$, yielding the stronger bound. Finally take a maximal vertex-disjoint packing. Its uncovered induced system is sail-free in the given coloring and still has independence number at most $a$. Thus at most $C_ta^{2-2^{-t}}$ vertices are uncovered. This is $o(n)$ when $a=n^{1/2+o(1)}$.

Small-independence Steiner systems are known to exist. This argument applies to every system with the indicated independence bound. Arbitrary Steiner systems can have much larger independent sets, so the all-host multicolor question remains open. [Grable, Phelps and Rödl, *The minimum independence number for designs*](https://doi.org/10.1007/BF01200754).

In the uniform random host model there is also a [positive multicolor sail density inside every linear-sized vertex subset](random-systems.md). This holds simultaneously for all block colorings and yields nearly spanning disjoint packings.

For arbitrary hosts, the [complete graph criterion](matchings.md) shows that the all-color question is equivalent to a superlinear lower bound on the number of monochromatic matchings needed to partition a complete graph under a local triangle restriction.

## Sparse monochromatic sails in arbitrary hosts

For every sufficiently large admissible order, [a 45-color construction](mixed-fields.md) gives a system and a small set of points meeting every monochromatic sail in at least three points. The relative size of the set is smaller than every fixed inverse power of the logarithm of the order for sufficiently large orders. Thus neither a uniform positive density nor a linear packing extends to all hosts at every fixed palette size. The construction leaves the single-sail question open. [Finite checks](check_mixed.py)

The [rank bound](obstruction.md) shows that a fixed number of logarithmic-dimensional tests of this form must leave many pairs uncovered, even if the field characteristics differ. It uses the biased submatrix lemma of Bhowmick, Dvir and Lovett.

The [growing-modulus construction](large-modulus.md) improves the bound on the relative size of the exceptional set to $`\exp(-c\log N/\log\log N)`$ at the same 45 colors. It also raises the threshold for a complete admissible partition that would refute the one-copy conjecture. [Finite checks](check_modulus.py)

The [quantitative equivalences](thresholds.md) show what would suffice for a counterexample. A polynomial saving in the number of uncovered pairs would do, as would a complete partition whose excess factor over linear cost is at most the exponential of a fixed power of the iterated logarithm. In the other direction, an affirmative answer for every fixed palette would force almost linear disjoint packings in a single color and at least $n^{2-o(1)}$ copies in total.

The [common-label obstruction](common-labels.md) rules out a linear number of admissible matchings defined by fixed sums or differences under one abelian labeling, even on a graph missing a vanishing proportion of the pairs. The two types can coexist. [Finite checks](check_common_labels.py)

The [tuple argument](tuple-records.md) gives a polynomial excess over linear cost for differences in one group, even a noncommutative group, when the missing fraction is polynomially small. More generally it tests whether two values on a triangle predict the third up to a short list.

The [product of link matchings](induced-products.md) bounds the sail count in terms of the number of induced matchings of linear size in a Ruzsa–Szemerédi graph. The degree restrictions on this implication matter. [Finite checks for both arguments](check_products.py)
