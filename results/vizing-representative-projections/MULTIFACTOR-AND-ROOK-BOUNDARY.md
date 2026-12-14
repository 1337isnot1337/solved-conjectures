# Vizing projection: multifactor transfer and an exact rook-graph boundary

14 December 2026. Structural follow-ups to [Vizing’s domination conjecture](https://doi.org/10.1070/RM1968v023n06ABEH001252). The multifactor statement is an additional consequence of the representative method; the rook calculation delimits the block method. Neither asserts unrestricted Vizing. Direct written self-audit only; no independent review, formal certification, or priority claim.

## Representative crosses in any Cartesian product

Let t≥2 and let X_i→Q_i be onto maps taking edges to edges or equality, with minimum fiber size m_i≥1. Independently choose one representative of every fiber in each factor. If D dominates the Cartesian product of the X_i, retain an entry of D when at least t−1 coordinates equal their fiber representatives, then project. For a tuple of quotient vertices, a witness for their tuple of chosen representatives differs in at most one coordinate. It is retained, and its projected tuple dominates the quotient tuple. Thus the projected set dominates the quotient product for every choice of sections.

For a fixed D entry with probabilities p_i of matching the representative, the retention probability is
```
product_i p_i + sum_j (1−p_j) product_{i≠j} p_i.
```
The event is increasing in each matching indicator, so using p_i≤1/m_i gives the upper bound
```
P = (1 + sum_i(m_i−1)) / product_i m_i .
```
Therefore γ(product X_i) ≥ γ(product Q_i)/P. If all quotient maps preserve domination, iterating the primary [Aliabadi–Krop 2/3 theorem](https://arxiv.org/abs/2607.01109v3) proves the exact multifactor product inequality whenever P≤(2/3)^(t−1). For instance min fiber size three throughout suffices for every t≥2. Min fiber size two throughout suffices for every t≥5, because P≤(t+1)/2^t and t+1≤2(4/3)^(t−1) starts at t=5 and persists. These are illustrations of the general fiber-size condition, not assertions about every unexpanded product of t factors. Iteration uses associativity of the Cartesian product and nonempty factors; the binary universal input is credited.

## An exact obstruction to the block threshold at width three

Take H=K_q □ K_q, the rook graph on q by q cells, for q≥5. Its domination number is q: any set with fewer points leaves a completely unused row and column whose intersection is undominated; a full row dominates. It is vertex-transitive, so the [block LP](NEIGHBORHOOD-BLOCK-PACKING.md) is exactly q² times the largest ratio |A|/|N[A]| over target sets of size at most the allowed width.

If A uses r rows and c columns then |N[A]|=q(r+c)−rc. One target has envelope 2q−1. For two targets the minimum envelope is 3q−2, realized by sharing a row or column; otherwise the value is 4q−4. For three targets the minimum is 4q−4, realized by three cells of a 2-by-2 rectangle: they cannot occupy fewer than four total rows-plus-columns, and the alternatives (1,3), (2,3), and (3,3), up to transpose, give no smaller value. The largest ratio at width three is therefore 3/(4q−4), so the LP value 3q²/(4q−4) is strictly below γ(H)=q. At width four, a full 2-by-2 rectangle still has the same envelope and supplies value at least q²/(q−1)>q. Thus for this infinite family the smallest positive integer width reaching the conjectured threshold by this particular block criterion is exactly four. In fact the rook graph is already known to satisfy Vizing by its partition into q row cliques and domination number q (the classical decomposable case, see the [Vizing survey](https://users.fmf.uni-lj.si/klavzar/preprints/VizingJGT.pdf)). This is a limitation of the block proof, not a counterexample to Vizing, including against twofold expansions.

**Audit and prior art.** The representative condition is equality in actual source coordinates, not just equality of quotient labels. A Cartesian witness can differ in at most one coordinate even if some quotient edges collapse. Events are evaluated on D entries before removing duplicate images, which can only improve the inequality. The rook example's exact threshold follows from three explicit envelope shapes and the transitive formula, not numerical experiments. The [survey](https://users.fmf.uni-lj.si/klavzar/preprints/VizingJGT.pdf) and [Choudhary–Margulies–Hicks’s product-domination work](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v20i3p25) supply context for known multifactor Vizing-type inequalities; the precise fiber-amplified assertion is confined to the maps stated here. No priority claim.

[Immutable research proof](https://github.com/1337isnot1337/solved-conjectures/blob/ed25cd419641652937223535fb4407bb9040a3af/research/vizing-multifactor-and-block-boundary.md).
