# An involution at a shortest separating hexagon

**Theorem (finite check).** Suppose a shortest simple cycle separating the handles of a simplicial double torus has length six. Cut there and label the boundary edges on both sides with the same six labels. Suppose the coloring supports of the two pieces are taken to one another by a permutation of the labels consisting of three disjoint transpositions. Then the surface admits a Grünbaum coloring.

One instance is when the two sides are copies of the same cubic graph with six dangling edges, joined by such an involution. This is the cut arising in a two-sheeted graph cover when three edges go between sheets and the other edges lift separately within the sheets. Here the three edges counted are edges of the base graph. The theorem requires that the six lifted edges correspond to a shortest separating cycle in the triangulation. The theorem also applies when only the supports have the specified relation.

## Proof

Take the support S of the first piece, ignoring global permutations of colors. It is nonempty by capping with a fresh center and applying the torus theorem. Write p for the given permutation of positions. It suffices to show S and p(S) intersect. A common word allows the colors on the two pieces to be matched globally.

Suppose instead that these supports are disjoint. Relabel so p interchanges 0 with 1, 2 with 3, and 4 with 5. This relabeling need not preserve the circular order. By the Klein sum rule each color occurs evenly often. There are 31 words up to global permutations. Exactly 11 are fixed by p, and the other 20 form ten pairs. A disjoint support contains no fixed word and at most one member of each pair. It is therefore a subset of one of 1,024 choices.

For each choice U, delete words by the following rule. Given a word and a pair of colors, list the ends with these colors and try every perfect matching on that list, including the empty matching for no ends. A matching is allowed if interchanging the colors at both ends of **any subset** of its pairs always yields a word in U, after renaming colors in order of first appearance. Delete the word if some pair of colors has no allowed matching. Repeat to stability.

These deletions cannot remove a word of S if S was contained in U. Indeed a realizing coloring gives the required matching by following two-color paths in the cubic dual, and their colors can be interchanged independently. No planarity restriction on the matching is used.

Run `python3 involution.py` to check the finite part. The [script](involution.py) produces 832 empty reductions and twelve distinct nonempty reductions, each obtained sixteen times. Each nonempty reduction has six words and some two distinct positions equal throughout. For example, the reduction

```text
111212 111221 121112 121121 121323 121332
```

has positions 0 and 2 equal. The script also checks that deleting any one word from any nonempty reduction leaves a set that reduces to the empty set, though the equality alone suffices.

Thus two boundary edges of the first piece have equal colors in every coloring. The [folding theorem](FOLDING.md) permits these two edges to be distinguished, a contradiction.
