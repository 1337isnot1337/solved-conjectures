# Vizing’s conjecture: weighted neighborhood-block packing for fiber expansions

14 December 2026. Exact restricted Cartesian domination theorem, not a resolution of Vizing. Direct written self-audit only; no independent review, formal certification, or priority claim.

Let A:G'→G be an onto weak quotient (edges map to edges or equality), let m_g=|A⁻¹(g)|, and let H be a nonempty partner graph. For A₀⊆V(H) nonempty write N_H[A₀] for its closed-neighborhood envelope. Let γ_w(G) denote minimum weighted domination on G. For each block A₀ define weights w_A₀(g)=min(m_g,|A₀|).

**Local envelope lemma.** If D is any dominating set of G'□H, then the number of D entries in columns N_H[A₀] is at least γ_(w_A₀)(G). This strengthens the use of only the whole partner in the [one-sided saturation theorem](ONE-SIDED-SATURATION.md). 

**Proof.** Restrict the entries of D to H-columns in N_H[A₀], obtaining E. These entries still dominate every vertex whose H-coordinate is in A₀, because a Cartesian neighbor of such a vertex stays in the envelope. Call a macro row g saturated if every first-coordinate vertex in its fiber occurs somewhere in E; choose an absent representative x_g for each unsaturated row. For each a in A₀, the macro set formed by all saturated rows F plus projected unsaturated rows meeting column a in E dominates G. For an unsaturated g, a witness of (x_g,a) cannot share its first coordinate anywhere in E and so must lie in the same column a. Its macro projection is in the stated set. Average the weights of these macro dominating sets over a in A₀. The contribution from saturated rows is at most the entries of E in their disjoint fibers since w_A₀(g)≤m_g. For the other rows, w_A₀(g)≤|A₀| cancels the averaging denominator, and distinct projected rows in a column require distinct D entries. These contributions come from disjoint parts of E. Thus |E|≥γ_(w_A₀)(G).

**Weighted packing and Vizing corollary.** Take nonnegative real coefficients λ_A for nonempty target blocks A in H such that
```
sum_{A : h belongs to N_H[A]} λ_A ≤ 1   for every h in V(H).
```
Summing the local lemma shows γ(G'□H)≥sum_A λ_A γ_(w_A)(G). If every fiber has size at least m, define the partner parameter
```
σ_m^f(H) = max sum_A λ_A min(m,|A|) under these envelope constraints.
```
The lower bound becomes γ(G'□H)≥γ(G) σ_m^f(H). In particular a domination-preserving quotient proves factor one against every partner with σ_m^f(H)≥γ(H). This gives an exact criterion at fixed fiber floor m without requiring m≥γ(H). The unweighted special case takes target blocks with pairwise disjoint envelopes. Its maximizing value can be described as the largest size of a set U⊆V(H) whose induced graph in H² has no component of order more than m: trim each block to m if necessary and split it into the components of H² on its selected vertices. Different components have disjoint envelopes, and conversely such components provide blocks.

**Evaluation and examples.** In the fractional program it suffices to keep blocks of size at most m: larger blocks may be replaced by an m-subset, preserving the objective and weakening every envelope constraint. Such a block may be split into the components of H² on it, preserving its reward and its contribution to every column's envelope use. Thus one may restrict to connected blocks of size at most m, a polynomial list for fixed m. The LP dual gives the minimum of sum_h y_h over nonnegative prices satisfying sum_(h in N_H[A]) y_h≥min(|A|,m) for each block. At m=1 the dual is fractional domination of H. At m≥h=|H| the optimum is h, witnessed by the one entire block; the total envelope constraints cap the objective by h. For an example where the new criterion is stronger than ordinary 2-packing, C₅ has a maximum 2-packing of one and domination number two. Its five consecutive vertex pairs have envelopes of size four, with each h in four envelopes. Giving each pair weight 1/4 yields σ₂^f≥5/2. Many disjoint separated target blocks can be combined in one connected graph as well. The C₅ example illustrates the criterion only, not a new Vizing result for that cycle.

**An exact isoperimetric form for vertex-transitive partners.** If H is vertex-transitive of order h, then
```
σ_m^f(H) = h max_{1≤|A|≤m} |A|/|N_H[A]|.
```
The upper bound follows by summing the envelope constraints, which gives sum λ_A |N_H[A]|≤h. For the reverse inequality choose a maximizing block and average it uniformly over all automorphisms of H. Each H vertex is in its envelope with probability |N_H[A]|/h, so scaling the total block weight to h/|N_H[A]| makes every constraint tight. The same reasoning gives the exact optimum h max_A γ_(w_A)(G)/|N_H[A]| in the heterogeneous weighted bound, because w_A depends only on |A| and is invariant under automorphisms of the partner. Thus the factor-one condition for these partners becomes a concrete small-set expansion inequality, without solving the entire block LP.

**An application with unbounded partner domination.** Let d≥2 and let H be a Cartesian product of d cycles. The lengths of the first d−1 cycles are positive multiples of 2d+1; the last length r can be any integer at least 4d. For this whole class, every twofold domination-preserving expansion of an arbitrary first quotient satisfies Vizing against H. There are d independent coordinate directions and H is vertex-transitive of degree 2d. Using two adjacent target vertices whose neighborhoods share at least those endpoints, the isoperimetric formula gives σ₂^f(H)≥|H|/(2d).

For the needed upper bound on γ(H), treat the last coordinate j as an infinite line temporarily. Write M for the product of the first d−1 cycle lengths and use the standard radius-one [Lee code](https://epubs.siam.org/doi/abs/10.1137/0118025) defined by the congruence
```
x_1 + 2x_2 + ... + (d−1)x_(d−1) + d j = 0 mod (2d+1).
```
The closed neighborhood changes this residue by exactly 0,±1,…,±d. In every last-coordinate layer each residue is equally frequent because the first length is a multiple of 2d+1. Truncate to the r layers and use the resulting vertices on H. The interior layers are dominated. At either boundary layer only the residue whose missing code neighbor was outside the truncation can need repair, so add at most M/(2d+1) vertices at each end; the added torus wrap edges cannot hurt. Thus γ(H)≤M(r+2)/(2d+1)≤Mr/(2d)=|H|/(2d), where the middle inequality is r≥4d. It follows that the block criterion applies with m=2. This is an application of the projection theorem, not a new Lee code or a general assertion about all torus partners.

**Attribution and audit.** The [Vizing survey](https://users.fmf.uni-lj.si/klavzar/preprints/VizingJGT.pdf) discusses the classical disjoint closed-neighborhood packing bound; singleton envelopes give that argument on taking an integral selection. [Aliabadi–Krop](https://arxiv.org/abs/2607.01109v3) use 2-packing blocks and 2-limited packing in their universal 2/3 route. Here blocks contain multiple target vertices, they are charged through the saturation lemma, and the dual constraints weight the envelopes rather than bound the number of target vertices in each individual neighborhood. Neither universal constant input nor finite computations are required for this exact structural corollary. The clipping and component-splitting steps only weaken constraints; they do not assume blocks form a partition. No claim that σ_m^f(H)≥γ(H) universally for fixed m; that inequality is the stated partner condition. No priority claim.

[Immutable research proof](https://github.com/1337isnot1337/solved-conjectures/blob/b74fa0e35fb48ce96b2366468405d7a604e3dba5/research/vizing-neighborhood-block-packing.md).
