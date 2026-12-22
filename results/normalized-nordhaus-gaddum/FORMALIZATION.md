# Lean formalization of the normalized Nordhaus–Gaddum gap

The target is the theorem in [PROOF.md](PROOF.md), which answers the question in [§4.2 of Kempton–Zaitzeff–Muthuprakash, arXiv v1](https://arxiv.org/html/2606.12751v1#S4.SS2). The final Lean statement is `NormalizedNordhausGaddum.normalized_nordhaus_gaddum`. It is fully proved: the module has no `sorry` and no custom axioms, and `#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound`.

**Lean excerpt**

```lean
theorem normalized_nordhaus_gaddum :
    ∃ c : ℝ, 0 < c ∧ ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
      3 ≤ Fintype.card V → lambda2 G + lambda2 Gᶜ ≤ 2 - c / √(Fintype.card V : ℝ)
```

In words, there is one constant $c>0$ such that every simple graph $G$ on a finite vertex type, in any universe `u`, with $n\ge 3$ vertices satisfies $\lambda_2(\mathcal L(G))+\lambda_2(\mathcal L(\overline G))\le 2-c/\sqrt n$. The graph and its complement are Mathlib's `SimpleGraph` and `Gᶜ`.

## Definitions

- `normLap G` is $D^{-1/2}(D-A)D^{-1/2}$. It is the product `invSqrtDeg G * G.lapMatrix ℝ * invSqrtDeg G`, where `invSqrtDeg G` is the diagonal matrix with entries `(√(G.degree i))⁻¹`. Lean's convention $0^{-1}=0$ sends an isolated vertex to $0$, as the source requires.
- `lambda2 G` is the second-smallest eigenvalue of `normLap G`. Mathlib's `Matrix.IsHermitian.eigenvalues₀` lists the eigenvalues with multiplicity in decreasing order, so `lambda2 G` is its entry of index `Fintype.card V - 2`. The value $0$ is used when there are fewer than two vertices, a case the theorem excludes.
- `Spectral.lean` proves the Courant–Fischer facts used: `lam2_le_quad_of_orth` and the two-vector test `lam2_le_of_test`.

## Proof route

The Lean proof follows the written argument but replaces its compactness steps with explicit constants for large $n$ and a finite minimum for small $n$.

- **Test vectors.** `Cut.lean` proves the cut test `lambda2_le_cut` and the pair test `lambda2_le_pair`. `Basic.lean` proves `lambda2_le_zero_of_isolated` and the quadratic-form inequality `adj_form_le`, the form of estimate (1) of the proof.
- **Row estimate.** `Rows.lean` proves `row_bound`. It bounds the part of each neighbourhood indicator orthogonal to $\mathbf 1$ and to the centred degree vector, using both graphs at once. `Setting.lean` packages the hypotheses of a putative counterexample as `Hyp`. `Parallel.lean` proves the near-parallel lemma `near_parallel`.
- **Vanishing density.** `sparse_false` (`Sparse.lean`) handles $\sum_i d_i\lt n^2/10^7$. It finds a sparse cut of $\overline G$ inside the neighbourhood of a vertex of minimum degree.
- **Positive density.** `dense_false` (`Dense.lean`, with lemmas in `DenseAux.lean`) handles the case $n^2/10^7\le\sum_i d_i\le\sum_i\bar d_i$. It proceeds in three steps:
  - `exists_mid` finds a vertex of intermediate degree, and `deg_lower` bounds every degree in both graphs from below.
  - `vertex_ham` brings each neighbourhood close in Hamming distance to $N(i_0)$ or to its complement.
  - `count_bound` is a symmetry count. It leads to a sparse cut of $N(i_0)$ in $G$ or in $\overline G$ (`cut_boundG`, `cut_boundGc`).
- **Large $n$.** `gap_large` proves the bound with $c=10^{-30}$ for every graph with $n\ge 10^{60}$. Graphs with an isolated vertex in $G$ or $\overline G$ go through `isolated_case`, which gives a sum of at most $5/3$. The remaining graphs go through `asymp`, which turns a smaller deficit into `Hyp` and derives a contradiction from `sparse_false` or `dense_false`.
- **Small $n$.** `gap_pos` proves the strict inequality $\lambda_2(G)+\lambda_2(\overline G)<2$ for every graph with $n\ge 3$; `kernel` supplies the kernel argument for $\lambda_2=1$. For each $n<10^{60}$, `finite_pos` takes the minimum over the finitely many graphs on `Fin n`, and `uniform_small` combines these minima. `lambda2_comap` (`Transport.lean`) shows that $\lambda_2$ is invariant under relabelling. It uses `charpoly_reindex` and `sort_roots_charpoly_eq_eigenvalues₀`, so an arbitrary vertex type reduces to `Fin n`.

## Scope

The formalization covers the existence of an absolute constant with the stated $1/\sqrt n$ rate for all finite simple graphs on at least three vertices. The constant it produces is not explicit for $n<10^{60}$, since it is a minimum over finitely many graphs. The sharpness of the rate (the focus-graph construction), the order-two equality case and any optimal constant are not formalized.

[Lean source](../../lean/Conjectures/NormalizedNordhausGaddum.lean) · [supporting modules](../../lean/Conjectures/NormalizedNordhausGaddum)

From `lean/`, check the module with `lake build Conjectures.NormalizedNordhausGaddum`. Each of the 11 files also compiles with `lake env lean -DwarningAsError=true` and no linter disabled; the only `set_option` lines raise `maxHeartbeats` for two arithmetic lemmas.
