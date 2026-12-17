# Vizing's domination conjecture: one-sided saturation under arbitrary quotients

14 December 2026. Exact restricted product theorem and weighted projection bound, not a resolution of unrestricted [Vizing's conjecture](https://doi.org/10.1070/RM1968v023n06ABEH001252). Direct written self-audit only; no independent review, formal certification, or priority claim.

Let G' and H be finite nonempty simple graphs, and let A:V(G')→V(G) be onto with every edge mapping to an edge or an equality. Write m_g=|A⁻¹(g)|, h=|V(H)|, and w(g)=min(m_g,h). For a positive vertex weight w on G, let γ_w(G) be the minimum total weight of a dominating set. Then

```
γ(G' □ H) ≥ γ_w(G).
```

In particular it is at least min(h, min_g m_g) γ(G). If the quotient preserves domination and every fiber has size at least γ(H), the ordinary Vizing inequality holds at the exact factor one for G',H. This needs only one expanded factor and does not use any prior approximate bound on the universal conjecture. For example, expand each vertex of any G to a clique or to any graph having one universal vertex, joining all pairs across base edges. The quotient preserves γ, so the exact bound holds as soon as every such module has size at least γ(H), regardless of its other structure.

**Saturation and proof.** Fix a dominating set D of G'□H. A macro vertex g is saturated if every x in A⁻¹(g) occurs as the first coordinate of some member of D (at any H-coordinate). Let F be the set of saturated vertices. The points of D in fibers over F contribute at least sum_(g in F) m_g entries, one for each of those first-coordinate vertices. For each unsaturated g, choose a representative x_g not appearing anywhere in D.

For each h₀∈V(H) define P_(h₀) to be the set of unsaturated macro vertices that occur in the projection of D restricted to column h₀. Then F∪P_(h₀) dominates G. Indeed saturated macro vertices are already in this union. For any unsaturated g, consider (x_g,h₀). A witness in D cannot use the first coordinate x_g, anywhere, so in the Cartesian product it must be at H-coordinate h₀ and adjacent to x_g in G'. Its projection is a neighbor of g or g itself, and lies in F∪P_(h₀).

Consequently for each h₀ the weighted cost of F∪P_(h₀) is at least γ_w(G). Average these costs over all h columns. Their F contribution is at most the number of D entries in saturated fibers because w(g)≤m_g. The total weight of the P sets divided by h is at most the number of D entries in unsaturated fibers, since w(g)≤h and each projected macro occurrence at column h₀ needs a distinct D entry in that column. These are disjoint parts of D. Therefore |D|≥γ_w(G), proving the statement.

An alternate form retains geometric information about F. Let δ(F) be the minimum number of vertices outside F whose closed neighborhoods cover G−N_G[F], allowing the covering vertices outside that target. Then for this D,
```
|D| ≥ sum_(g in F) m_g + h δ(F).
```
Every P_(h₀) must cover the portion not already covered by F, and is disjoint from F. Taking a minimum over F gives a valid graph-dependent lower bound, not an assertion that every F or bound is attained.

**Sharpness of the basic bound.** If G is edgeless, G' is the disjoint union of cliques of orders m_g, and H=K_h, then γ_w(G)=sum_g min(m_g,h), and this equals the product domination number. For K_a□K_b a dominating set must use every coordinate on at least one side, since otherwise the pair of an absent first and absent second coordinate is uncovered. A single row or column realizes min(a,b). Domination is additive over the disjoint components in this example.

**Attribution and limits.** The [Vizing survey, §6](https://users.fmf.uni-lj.si/klavzar/preprints/VizingJGT.pdf#page=18) uses the standard unweighted projection reduction for γ-preserving identifications. [Clark–Suen](https://www.combinatorics.org/Volume_7/PDF/v7i1n4.pdf) initiate the classical layer double-counting approach. The [representative-cross result](PROOF.md) instead retains a randomly chosen coordinate on either side to obtain a two-sided gain. Here a representative absent from the entire placement forces a witness in each partner column, and saturated fibers are charged from a disjoint part of the placement. No universal resolution or claim of priority is made. If the quotient lowers domination, the weighted bound still holds, but the factor-one corollary cannot simply substitute γ(G') for γ(G). No computation is used.

[Immutable research proof](https://github.com/1337isnot1337/solved-conjectures/blob/390758f4922f20ce02d79bdced1222c0314c44b5/research/vizing-one-sided-saturation.md).
