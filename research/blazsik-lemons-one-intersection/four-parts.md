# Matching reduction on four parts

## Matching theorem

Let a finite hypergraph have edges of size at least two. Suppose its vertex set is partitioned into at most four parts, every edge uses at most one point per part, and no two edges meet in exactly one point. Then a matching of pairs of points can be chosen so that every edge contains a chosen pair.

Discard nonminimal edges. Induct on the vertex count. Any edge of size two can be chosen and its endpoints deleted. In a clutter no other edge meets those endpoints. Isolated points have no effect.

If there is a triple abc in parts A, B, C, all other edges meeting it meet exactly two points of the triple. Group them by that pair. If at most one group is represented, choose its pair, or any pair in the triple if none. Delete all three points and proceed by induction. If there are at least two groups, say for ab and ac, every edge from either group meets every edge from the other again besides a. This must be at a common fourth-part point d, identical throughout both groups. The same applies to a third group if present. Thus all edges meeting the triple include at least three of a,b,c,d, and any pairing of those four points hits them.

From remaining edges delete d if present. Any such edge through d must meet every ab-group edge in one point besides d, necessarily a C-point outside the original triple. Fix one ab-group edge. Its extra C-point must therefore exist if any such remaining edge exists, and lies in all those remaining edges through d. The ac-group likewise forces a common B-point. Hence shrinking by d leaves no new one-point intersection and no edge shorter than two. Apply induction.

It remains to handle quadruples. Write an edge as a four-letter word in the four parts. Distinct words cannot agree in exactly one position. Fix a word e. Look at all sets of two positions in which some other word differs from e, agreeing at the other two positions. If the distinct two-element sets are pairwise disjoint, pair the four points of e according to these sets, completing arbitrarily. All words meeting e agree in at least three positions or in the complement of one of the specified position-pairs, so they are hit. Delete the four points and proceed by induction.

Otherwise two words differ from e on overlapping but distinct position-pairs. They agree outside the three involved positions, so must agree on the new symbol in the shared position as well. Permute parts and rename symbols independently in each part. These three words can then be written as 100d, 010d and 001d. The binary symbols in different parts stand for distinct points.

Each further word ending in d must agree with all three unit triples somewhere in the first three positions. It has at least two zeros or is 111d. Each word ending in a point different from d either uses no binary point or has one of the four initial triples 000,110,101,011. Indeed one binary point would give exactly one agreement with some unit triple. With two binary points the unit triples project to 00,01,10 on the specified positions, so one projection agrees exactly once. With all three symbols binary, the allowed triples are precisely those of even parity.

Call the words ending in d and the words with a binary initial triple the core. Every other word is disjoint from every core word. In fact, sharing any nonbinary point with a core word gives just one agreement, since each core word has at most one point outside the six binary points and d. Thus it suffices to match the core and apply induction off it.

Suppose first that 111d is present or that at least two distinct nonzero even initial triples occur with last point different from d. In either case all core words ending in d have odd binary initial triples. For 111d this follows because no word with two zeros and a fresh third symbol or three zeros can meet it just in d. In the second case 000d agrees once with every nonzero even initial triple. A d-word with two zeros and a fresh symbol would agree once with a nonzero even triple unless that triple's only zero is in the fresh position, which cannot happen for two distinct triples.

Pair the A and B binary points in two pairs, either equal symbols or opposite symbols. If the words outside d in the core have only one initial triple, choose the pairing to cover that triple, regardless of which last points occur. Otherwise use equal symbols. The remaining d-words have a common C-symbol by odd parity, so pair this symbol with d. If two or more distinct even initial triples occur outside d, all have the same last point d' because two different such triples agree exactly once. Those still unhit use the other C-symbol by even parity. Pair it with d'.

In the remaining case 111d is absent and at most one nonzero even triple occurs outside d. Pair d with the A-zero, and the B-zero with the C-zero. These cover all d-words and every triple 000. If a nonzero even triple occurs, pair its two ones. These pairs are disjoint. This proves the claim.

## Application to [Blázsik–Lemons Conjecture 3.1](https://arxiv.org/pdf/2406.12118#page=5)

For a fixed assignment of at most k types to the edges with no one-point intersections in a type, suppose each type's nonpair subhypergraph can itself be partitioned into four parts as above, even with different parts for different types. Reduce to a clutter and replace each nonpair subhypergraph by its matching, chosen on its support. An original two-edge of that type cannot touch this support. The union of matchings and original pairs is a graph of maximum degree at most k with a k-edge coloring after duplicate pairs are suppressed. For even k the order-(k+1) clique requires more than k matchings by counting, and for k=2 an odd cycle does too. Brooks' theorem gives a k-coloring of the graph, hence a proper weak coloring of the original hypergraph.

## Finite checks and limitation

Run `python3 research/blazsik-lemons-one-intersection/check_four.py` from the repository root. The [script](check_four.py) tests 623 compatible normalized cores with four symbols in each of the first three parts and three in the last part. This is a finite check of the construction. The induction above handles arbitrary part sizes.

For six parts there is an obstruction to this matching argument. Use the singleton parts a, b, c, d, e and the part consisting of f, g, h. Take the seven edges `abch abdg abef acde bcdf bceg bdeh`. None meet in exactly one point. The script enumerates all 105 perfect matchings on the eight vertices and checks that each hits at most six edges. Any matching extends to a perfect matching. This example rules out the matching conclusion in general and leaves the coloring conjecture open.
