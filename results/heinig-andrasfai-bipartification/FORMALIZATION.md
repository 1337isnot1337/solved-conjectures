# Lean formalization of Heinig’s Andrásfai bipartification theorem

The target is the [main theorem of the written proof](PROOF.md), the mathematical assertion of [Heinig’s Conjecture 6, arXiv:0907.3928v3, p. 7](https://arxiv.org/pdf/0907.3928#page=7). The Lean source is [`HeinigAndrasfaiBipartification.lean`](../../lean/Conjectures/HeinigAndrasfaiBipartification.lean). It has no `sorry`, no custom axiom and no `native_decide`. Each main theorem depends only on `propext`, `Classical.choice` and `Quot.sound`.

**Status: partial (conditional) formalization.** The repository’s own argument is formalized in full: the circle model, the three rotated cuts, the six-mass inequality, the blow-up transfer, rational weights and the passage to real weights. The one external input is the published dense-tail theorem of [Balogh, Clemen and Lidický, Theorem 1.2(b)](https://arxiv.org/html/2103.14179). It is a flag-algebra result and is not formalized here. The final theorems take it as an explicit hypothesis, `BCLDenseTail`.

## Definitions

- `andrasfai k` is the Cayley graph on `ZMod (3 * k - 1)` with connection set the residues $`r\in\{0,\dots,3k-2\}`$ with $r\equiv 1 \pmod 3$. It is built with `SimpleGraph.fromRel`. `andrasfai_adj_iff` proves that for $k\ge 1$ the symmetrization changes nothing. `andrasfai_two_adj` checks that $\mathrm{And}_2$ is the pentagon.
- `BipartizableWithin G D` says that there is a set `s` of edges of `G` with `s.card ≤ D` such that `G.deleteEdges s` is 2-colorable.
- `WeightedBipartizableWithin G p D` is the same with $\sum_{uv\in s} p_u p_v \le D$ in place of the cardinality bound.
- `BCLDenseTail` faithfully restates Balogh–Clemen–Lidický Theorem 1.2(b), with the same quantifiers and threshold. The paper writes the conclusion as $D_2(G)\le n^2/25$ for the minimum number of edges whose deletion makes $G$ bipartite; the Lean conclusion `BipartizableWithin G (n^2/25)` is equivalent. There is an $n_0$ such that every triangle-free graph on $n\ge n_0$ vertices with at least $0.3197\binom n2$ edges can be made bipartite by deleting at most $n^2/25$ edges. Graphs are on `Fin n`, triangle-free means `CliqueFree 3`, and the conclusion is `BipartizableWithin G (n^2/25)`.

**Lean excerpt**

```lean
def andrasfai (k : ℕ) : SimpleGraph (ZMod (3 * k - 1)) :=
  SimpleGraph.fromRel fun i j => (j - i).val % 3 = 1

def BCLDenseTail : Prop :=
  ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.CliqueFree 3 → (0.3197 : ℝ) * (n.choose 2 : ℕ) ≤ (G.edgeFinset.card : ℝ) →
      BipartizableWithin G ((n : ℝ) ^ 2 / 25)
```

## Main theorems

**Lean excerpt**

```lean
theorem heinig_conjecture6_of_BCL (hBCL : BCLDenseTail) {V : Type*} [Fintype V]
    (G : SimpleGraph V) (k : ℕ) (hk : 1 ≤ k) (f : G →g andrasfai k) :
    BipartizableWithin G ((Fintype.card V : ℝ) ^ 2 / 25)

theorem heinig_conjecture6_weighted_of_BCL (hBCL : BCLDenseTail) {V : Type*} [Fintype V]
    (G : SimpleGraph V) (k : ℕ) (hk : 1 ≤ k) (f : G →g andrasfai k) (p : V → ℝ)
    (hp : ∀ v, 0 ≤ p v) :
    WeightedBipartizableWithin G p ((∑ v, p v) ^ 2 / 25)

theorem heinig_three_cut_alternative {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (hk : 1 ≤ k) (f : G →g andrasfai k) (h : ℕ) (hn : Fintype.card V = 2 * h) :
    BipartizableWithin G ((Fintype.card V : ℝ) ^ 2 / 25) ∨
      ∃ H : SimpleGraph V, G ≤ H ∧ H.CliqueFree 3 ∧
        (4 * (Fintype.card V : ℝ) ^ 2 / 25) < Nat.card H.edgeSet
```

In words:

1. `heinig_conjecture6_of_BCL`: assume the Balogh–Clemen–Lidický theorem. Let $G$ be any finite simple graph on $n$ vertices with a homomorphism to some Andrásfai graph $\mathrm{And}_k$, $k\ge1$. Then deleting at most $n^2/25$ edges of $G$ makes it bipartite.
2. `heinig_conjecture6_weighted_of_BCL`: under the same assumption, take arbitrary nonnegative real vertex weights $p$ with total $N$. Then deleting a set of edges of total weight $\sum p_u p_v\le N^2/25$ makes $G$ bipartite.
3. `heinig_three_cut_alternative` is **unconditional**. Let $n$ be even and $G$ Andrásfai-homomorphic. Either $G$ can be made bipartite by deleting at most $n^2/25$ edges, or $G$ lies in a triangle-free graph on the same vertex set with more than $4n^2/25$ edges. This is the repository’s new combinatorial step. It uses no external theorem.

## How the proof is organized

- **Circle model.** Multiplying Heinig’s labels by $k$ moves each connection residue to $[k,2k-1]$ (`kr_mod`, `disp_of_adj`). Each position $P\in[0,3k-1)$ gets a sector $\lfloor 3P/(3k-1)\rfloor$ and an integer key $3P-\text{sector}\cdot(3k-1)$ (`sec`, `key`). An Andrásfai edge becomes the sector rule: the key increases from sector $i$ to sector $i+1$ (`secAdj_of_andrasfai`). Points in different sectors never share a key (`key_ne`), so the perturbation in the written proof is not needed. The completed graph `secGraph` is triangle-free (`secGraph_cliqueFree`).
- **Six-mass inequality.** `sixMass` proves the inequality of the written proof over the reals, and `sixMassNat` gives its homogeneous natural-number form. The median-difference choice reduces the proof to $(d_i-d_k)(d_j-d_k)\le0$.
- **Three cuts.** In `core`, the early half is a set of $n/2$ vertices with the smallest keys (`exists_lowerSet`). Two pointwise inequalities over finitely many Boolean and `Fin 3` patterns are checked by `decide` (`P1gen`, `P2gen`). Summing them gives the cut bounds and the lower bound on the edge count.
- **Blow-ups and dense tail.** `secGraph_cut` blows the completed graph up by $T=2(n_0+1)$, moves it to `Fin N` and applies `core`. In the dense case it applies `BCLDenseTail`, using $8N^2/25<2e$ and $0.3197\binom N2<0.16N^2$. The cut is then brought back by rounding a fractional cut, coordinate by coordinate, along the affine directions (`exists_round`, `cut_of_blowup_cut`). This replaces the random-representative argument of the written proof with the equivalent multilinear rounding.
- **Weights.** Natural weights use the sigma-type blow-up (`blowupW`, `secGraph_natWeight_cut`). Rational weights reduce to natural weights by clearing denominators and using homogeneity (`fcost_smul`). Real weights follow from density of rational points and continuity of the finitely many cut costs (`real_of_rat`, `secGraph_realWeight_cut`).

## What is and is not covered

- Covered: every finite simple graph, every rank $k\ge1$ and every homomorphism to $\mathrm{And}_k$. The unweighted and real-weighted conclusions follow from Theorem 1.2(b) of Balogh–Clemen–Lidický. The unconditional three-cut alternative for even order is also proved.
- Not covered: Balogh–Clemen–Lidický Theorem 1.2(b) itself, a computer-assisted flag-algebra theorem. Its absence makes the full theorem conditional in Lean. The written proof uses the same published theorem. Heinig’s separate Conjecture 5 and the fixed-rank rotation obstruction in [FIXED-ROTATIONS.md](FIXED-ROTATIONS.md) are not formalized.

Check: `lake build Conjectures.HeinigAndrasfaiBipartification` under the pinned toolchain (Lean 4.35.0, Mathlib v4.35.0).
