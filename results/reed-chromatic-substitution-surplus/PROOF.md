# Reed’s conjecture: substitution via module surplus

14 December 2026. Reed's ω, Δ, χ conjecture is the exact rounded chromatic bound for finite simple graphs, not Reed’s disproved domination conjecture. This is a structural theorem, not a resolution. The original written self-audit predates the [partial Lean formalization](FORMALIZATION.md) of colour reduction and uniform replacement. No independent review of the formalization or priority claim.

Let Q be a finite simple quotient graph and replace each vertex i by a nonempty graph H_i. Across a quotient edge put all edges between its two modules; off quotient edges put none. Call the resulting graph G. Write n_i, k_i, w_i for order, chromatic number and clique number of H_i, and d_i for its maximum degree. Let J be the clique replacement of Q with clique sizes k_i.

**Color reduction.** χ(G)=χ(J). A proper coloring of G uses at least k_i different colors in H_i, and the color sets of adjacent modules are disjoint; choose k_i from each to color J. Conversely, use the k_i colors assigned to clique i in J on a k_i-coloring of H_i. Also, for every graph H,
```
2χ(H) ≤ |V(H)|+ω(H).
```
Take a maximal matching in the complement, use each matched pair as one independent color class, and use singleton classes for unmatched vertices. The unmatched vertices induce a clique in H, so their count is at most ω(H). In particular n_i−k_i≥ k_i−w_i≥0.

## Uniform replacements: arbitrary inner graphs

Suppose every clique blow-up of Q satisfies Reed’s bound. If Δ(Q)≥ω(Q), then G=Q[H] satisfies Reed's bound for **every** nonempty graph H, with no assumption on H. Put k=χ(H), n=|V(H)|, w=ω(H), d=Δ(H), D=Δ(Q), W=ω(Q). The clique proxy J=Q[K_k] has Reed numerator k(D+1+W). The numerator for G minus that for J is exactly
```
D(n−k)+(d+1−k)−W(k−w).
```
It is nonnegative since n−k≥k−w, d+1≥k, and D≥W. The color reduction and the ceiling give the result. If Q is connected and not complete then D≥W: equality D=W−1 would make a maximum clique an entire connected component. Thus the theorem applies to **every connected noncomplete claw-free Q and arbitrary H**, because clique blow-ups of a claw-free graph are claw-free and Reed’s bound is known for claw-free graphs [King–Reed](https://arxiv.org/abs/1212.3036). For the closure fact, a three-leaf induced claw in a clique blow-up would require the leaves in distinct modules, and none could be in the center’s module because any such leaf would itself meet the other leaves. It would project to a claw in Q. The output need not be claw-free: choose any H with three independent vertices and any quotient edge; a vertex in one end module can be the center using the three as leaves in the other.

**Polynomial coloring for quasi-line quotients.** The uniform proof never needs the exact value of χ(H). Color H both by greedy maximum-degree coloring and by pairs of a maximal complement matching, then retain the smaller count k. It obeys k≤d+1 and 2k≤n+w. Build Q[K_k]. Clique replication preserves the quasi-line property, because each original covering neighborhood of two cliques lifts to two cliques, and the remaining vertices of the center module can be added to either. Apply the [Chudnovsky–King–Plumettaz–Seymour polynomial coloring algorithm](https://web.math.princeton.edu/~pds/papers/quasireed/paper.pdf) to the proxy and lift its palette to the chosen H-coloring. The proxy has at most |V(G)| vertices. When Q is connected, quasi-line and not complete, this yields a polynomial-time coloring within ordinary Reed's bound even for arbitrary inner graphs.

For comparison, [Rabern, Proposition 6](https://arxiv.org/pdf/math/0604499#page=2), already proves the join property: if Q is complete and at least one module obeys ordinary Reed, the same conclusion holds even with nonuniform modules. Write G as the join of that module H and the rest K, for which no Reed hypothesis is needed. Then 2χ(G)≤Δ(H)+1+ω(H)+1+|K|+ω(K)≤Δ(G)+1+ω(G)+1. The final +1 is exactly the allowed integral rounding. This also handles uniform replacement of a connected complete Q by any H satisfying Reed.

**All sufficiently large complete joins of any fixed module.** For the join of t identical copies of an arbitrary H, the Reed inequality is in fact equivalent to
```
(t−1)(n+w−2k) ≥ 2k−d−w−2.
```
This uses the exact chromatic, clique and maximum-degree formulas of the join and the integer ceiling. If n+w−2k=0, then H has independence number at most two: deleting an independent set of size at least three, coloring it with one new color, and applying the complement-pairing bound to the remainder would give 2k≤n+w−1. Reed is known for independence number at most two, so the right side is nonpositive in this case. Otherwise n+w−2k≥1, and the displayed inequality gives an explicit finite number of copies after which every complete join satisfies Reed, without assuming it for the module.

## Nonuniform replacements: a comparison for the local bound

For a vertex x in a graph write ω(x) for the largest clique through x. The local Reed numerator is max_x(d(x)+1+ω(x)). Let
```
M_i = max_{x∈H_i}(degree inside H_i at x + 1 + largest clique in H_i through x),
W_i^w = max over quotient cliques K containing i of sum_{j∈K minus i} w_j,
W_i^k = the same maximum using k_j,
E_i = sum_{j∈N_Q(i)} (n_j−k_j) − (W_i^k−W_i^w).
```
All E_i are nonnegative. Indeed choose a quotient clique attaining W_i^k; compare its value under the w weights to W_i^w and use n_j−k_j ≥ k_j−w_j for its other vertices. More precisely, its upper bound on the clique surplus leaves at least
```
sum_{j∈N_Q(i)} (n_j+w_j−2k_j)
+ sum_{j∈N_Q(i) outside that clique} (k_j−w_j)
```
in E_i.

The maximum local numerator in module i of G is exactly M_i+sum_{N_Q(i)}n_j+W_i^w. In J, the corresponding numerator is 2k_i+sum_{N_Q(i)}k_j+W_i^k. Thus their difference is exactly M_i−2k_i+E_i. If J satisfies local Reed, then so does G whenever this is nonnegative at every i; more generally it is enough to compare their actual ceiling-divided-by-two bounds. In particular any module satisfying the **unrounded** local bound 2k_i≤M_i is automatically safe; if it satisfies only the rounded local bound, the deficit is at most one and one unit of E_i pays it.

Example: if Q is quasi-line (or has independence number at most two), then J stays in the same class and satisfies local Reed [Edwards–King](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v21i4p48). If Q has no simplicial vertex, an identical module H which satisfies local Reed in the rounded sense yields a graph G satisfying local Reed. Indeed for H with k>w, every quotient clique through i omits at least one neighbor, so E_i≥k−w≥1. If k=w, a largest clique in H supplies M_i≥2k, so no slack is needed. More generally the displayed E_i formula handles nonuniform modules.

**A consequence for inclusion-minimal counterexamples to the local version.** In a smallest counterexample to the local conjecture, every proper nonclique homogeneous module H has 2χ(H)=M(H)+1, where M is its maximum local numerator. For a single such module, take the other vertices as singleton modules and replace H by K_(χ(H)). This proxy is strictly smaller because a nonclique can reuse a color, so it satisfies local Reed by minimality. If H met the unrounded local bound, the transfer above (all other modules singletons) would contradict the counterexample. H itself is smaller and hence satisfies the rounded local bound, proving equality. Moreover H is vertex-critical: deleting a vertex of H while preserving its chromatic number would preserve the chromatic number of the substituted whole graph, while removing vertices cannot increase its local Reed bound. This would contradict minimality again. Thus any such module of chromatic number three is a chordless odd cycle, since a 3-vertex-critical graph is a minimal nonbipartite graph. This concerns hypothetical counterexamples to the stronger local conjecture only; it does not impose a false locality requirement on counterexamples to ordinary Reed.

**Audit and references.** [Reed’s 1998 original paper](https://onlinelibrary.wiley.com/doi/10.1002/%28SICI%291097-0118%28199804%2927%3A4%3C177%3A%3AAID-JGT1%3E3.0.CO%3B2-K) supplies the general target. The [recent claimed bound above two thirds of the order](https://zenodo.org/records/24991036) is confined to dense graphs and does not give a general resolution. Known [exact results with independence number two](https://www.sciencedirect.com/science/article/pii/S0012365X09002842) are on the proxy, not automatically on an arbitrary graph built by substitution. The contribution here is the exact comparison of the proxy and true local numerators, and its consequences for arbitrary uniform modules over the covered quotient classes. The elementary color reduction, complement pairing, and graph-substitution identities are not priority claims. Vertexwise maxima are correctly taken inside the same module in M_i; one must not independently combine a maximum degree and a largest clique through a different vertex to claim the local bound. Rabern also records the order bound and its independence-number strengthening (Corollaries 4–5); the short complement-matching derivation is included for use in the inequalities. No finite search is a premise.


[Immutable research proof](https://github.com/1337isnot1337/solved-conjectures/blob/f08435796f17cc133bc1b9fda11199e27180f60d/research/reed-chromatic-substitution-surplus.md).
