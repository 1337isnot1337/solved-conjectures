# Assertion reading

`Prove2MeErdosHajnalFiniteColoringNumber.sharp_finite_coloring_number` asserts the following.

For **every natural number k with k ≥ 2**, there exist a type V in universe 0 and a simple graph G on V for which all four conditions below hold simultaneously. Both V and G may depend on k. Write κ = ℵ_{ω+1}, where ω + 1 is the successor of the first infinite ordinal. Put m = 2k − 2, calculated in the natural numbers. In cardinal bounds, k and m denote their finite cardinals.

For a graph H on W and a strict well-order r of W, write

> B(H,r,v) = {u ∈ W ∣ u precedes v in r and u is adjacent to v in H}.

For S ⊆ V, G[S] is the graph with vertex type the elements of S and adjacency inherited from G. In particular, B(G[S],r,v) counts only vertices of S. All quantified cardinals below range over `Cardinal.{0}`.

1. **Size.** |V| = κ.

2. **The coloring number of G is exactly m.** There exists a strict well-order r of V such that for every v ∈ V, |B(G,r,v)| < m. Furthermore, for every cardinal q, if there exists a strict well-order t of V such that for every v ∈ V, |B(G,t,v)| < q, then m ≤ q.

3. **Every induced graph on fewer than κ vertices admits the bound k.** For every subset S ⊆ V with |S| < κ, there exists a strict well-order r of S such that for every v ∈ S, |B(G[S],r,v)| < k. The order may depend on S. This clause requires only that the bound k be attained, with no minimality requirement. The size hypothesis uses strict cardinal inequality.

4. **Some finite induced graph has coloring number exactly k.** There exists a finite subset F ⊆ V such that both of the following hold for that same F.
   - There exists a strict well-order r of F such that for every v ∈ F, |B(G[F],r,v)| < k.
   - For every cardinal q, if there exists a strict well-order t of F such that for every v ∈ F, |B(G[F],t,v)| < q, then k ≤ q.

The finite witness F is quantified separately from the universal S in condition 3. No condition requires the orders on subsets to be restrictions of an order on V.
