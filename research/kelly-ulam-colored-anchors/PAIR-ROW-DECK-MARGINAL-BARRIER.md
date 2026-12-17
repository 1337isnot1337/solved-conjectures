# Kelly–Ulam: two aligned rows still lose deck information

**2026-12-17 · Issue #1643 · Restricted research note.** The [single-row screen](ORDERED-FEATURE-PRIOR-ART-SCREEN.md) showed a loss from independently permuting individual adjacency rows. Preserving a common ordering for two rows at a time still cannot recover a graph from the resulting marginal deck: every pair of strongly regular graphs with the same parameters has identical two-row marginal decks. This is not a claim about the complete vertex-deleted deck or an audit of the unavailable ordered-feature manuscript.

## Definition and exact collapse

In a graph X, for each ordered pair of distinct roots x,y, record the multiset of the two adjacency rows of x,y under all **common** column permutations of V(X). Mark both root positions, and keep whether the roots are adjacent. Forget the identities between separate ordered pairs, retaining the multiset of their profiles. Apply this operation separately to each full vertex-deleted card and take the multiset of resulting card profiles.

A two-row profile depends only on the root adjacency bit e, the two degrees d_x,d_y, their common-neighbor count c, and the order m of X. The two marked column types are (0,e) and (e,0). On the other m−2 columns the counts for types 11,10,01 are respectively c, d_x−e−c, d_y−e−c, and the 00 count is what remains. All simultaneous orderings therefore produce exactly the same word multiset for any pair with these data: the multiplicity of a given allowed column word is the product of the factorials of the four unmarked type counts. Root marking does not restore identities across pairs.

## Strongly regular parents

Let G be strongly regular with parameters (n,k,λ,μ): all degrees k, adjacent pairs have λ common neighbors, and distinct nonadjacent pairs have μ. In a card deleting v, let a and b indicate whether each of the ordered roots x,y was adjacent to v in the parent. The triple (a,b,e) determines the pair profile of that card:

    d_x=k−a,    d_y=k−b,
    c=(λ if e=1, otherwise μ)−ab.

The multiplicity of every (a,b,e) is determined by the parameters. Partition the card vertices into the k neighbors U of v and the n−1−k other vertices V. For e=1, the counts of ordered root pairs are:

- U to U: kλ. Each neighbor of v has λ neighbors among U.
- U to V: k(k−1−λ). Exclude v and the λ inner neighbors from each neighbor's k edges.
- V to U: the same count by reversal (equivalently (n−1−k)μ).
- V to V: (n−1−k)(k−μ). Each nonneighbor of v has μ neighbors in U and none at v.

The e=0 counts subtract these from the corresponding numbers of distinct ordered pairs, using size times size minus one on the diagonal blocks and the product of sizes off the diagonal. Thus every card gives the same marginal profile for the fixed parameters, independently of the actual neighborhood graph, and the whole marginal deck is n copies of it. This proves the result without any regularity or automorphism assumption on the cards themselves.

## Example and remaining joint information

The rook and Shrikhande graphs are nonisomorphic with parameters (16,6,2,2), as in [Shrikhande's original lattice-scheme paper](https://doi.org/10.1214/aoms/1177706207). Their complete decks differ: any card of a 6-regular graph restores the parent by adjoining a vertex adjacent precisely to the degree-5 vertices. Nevertheless the two-row marginal decks agree by the calculation above. This is a parameter-general obstruction and not a search at a particular graph order.

The result does not apply to an encoding that aligns rows across different root pairs, keeps which pairs share vertices, or retains all rows in a common permutation. Those are joint data excluded by the definition. It also does not determine whether the full ordered-feature manuscript uses such stronger data. Written self-audit only, no priority claim and no ordinary Kelly–Ulam resolution.
