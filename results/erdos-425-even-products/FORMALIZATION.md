# Lean formalization of the even-product bound

The final statement is `Erdos425EvenProducts.erdos425_even_products`. Fix an even $`r\ge 4`$. There is a real constant $`C`$, depending only on $`r`$, such that for every $`n\ge 2`$ and every finite set $`A\subseteq\{1,\dots,n\}`$ with no two disjoint $`r`$-element subsets of equal product,

```math
|A|\le \pi(n)+C\,\frac{n^{1/2+2/(3r)}}{(\log n)^{3/2+2/r}}.
```

Here $`\pi`$ is Mathlib's `Nat.primeCounting` and $`\log`$ is `Real.log`. The constant is chosen before $`n`$, so the statement is the written $`O_r`$ bound with an explicit uniform range $`n\ge 2`$.

**Lean excerpt**

```lean
theorem erdos425_even_products (r : ℕ) (hr : Even r) (hr4 : 4 ≤ r)
    (hJ : JanzerRainbowCycleBound r) (hNV : NaorVerstraeteBound r) :
    ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 n →
      DisjointProductFree r A →
      (A.card : ℝ) ≤ Nat.primeCounting n +
        C * (n : ℝ) ^ ((1 : ℝ) / 2 + 2 / (3 * (r : ℝ))) / Real.log n ^ ((3 : ℝ) / 2 + 2 / (r : ℝ))
```

`DisjointProductFree r A` says that for all subsets $`B,D\subseteq A`$ that are disjoint and have exactly $`r`$ elements each, the products of their elements differ.

## External theorems used as hypotheses

The proof cites two published extremal-graph theorems that are not in Mathlib. They enter only as explicit hypotheses of the main theorem. Neither is proved in the module, and no axiom is added.

- `JanzerRainbowCycleBound r` is [Janzer, Theorem 1.4](https://arxiv.org/pdf/2006.01062#page=2) with $`k=r/2`$. It asserts a constant $`K`$ such that every finite simple graph on $`m`$ vertices, with a colouring of pairs that is proper on edges and no rainbow $`r`$-cycle, has at most $`Km^{1+2/r}`$ edges. A rainbow $`r`$-cycle is an injective map from `Fin r` to the vertices whose consecutive images, including the last and first, are adjacent and whose $`r`$ edge colours are distinct.
- `NaorVerstraeteBound r` is the even case $`k=r`$ of [Naor and Verstraëte, A Note on Bipartite Graphs Without 2k-Cycles](https://doi.org/10.1017/S0963548305007029). It asserts a constant $`K`$ such that every bipartite relation between finite types of sizes $`s\le t`$ with no $`2r`$-cycle has at most $`K(s+t+s^{1/2+1/r}t^{1/2})`$ edges. A $`2r`$-cycle is given by injective maps $`f`$ and $`g`$ from `Fin r` to the two sides, with $`f(i)`$ joined to $`g(i)`$ and $`f(i+1)`$ joined to $`g(i)`$, indices modulo $`r`$.

**Lean excerpt**

```lean
def JanzerProp (r : ℕ) (K : ℝ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (κ : Type) (c : Sym2 V → κ),
    ProperEdgeColoring G c → (∀ f : Fin r → V, ¬ IsRainbowCycle G c r f) →
    (G.edgeFinset.card : ℝ) ≤ K * (Fintype.card V : ℝ) ^ (1 + 2 / (r : ℝ))

def JanzerRainbowCycleBound (r : ℕ) : Prop := ∃ K : ℝ, JanzerProp r K

def NVProp (r : ℕ) (K : ℝ) : Prop :=
  ∀ (L R : Type) [Fintype L] [Fintype R] (E : L → R → Prop) [∀ a b, Decidable (E a b)],
    Fintype.card L ≤ Fintype.card R →
    (¬ ∃ f : Fin r → L, ∃ g : Fin r → R, Function.Injective f ∧ Function.Injective g ∧
        ∀ i, E (f i) (g i) ∧ E (f (finRotate r i)) (g i)) →
    ((univ.filter (fun p : L × R => E p.1 p.2)).card : ℝ) ≤
      K * ((Fintype.card L : ℝ) + Fintype.card R +
        (Fintype.card L : ℝ) ^ ((1 : ℝ) / 2 + 1 / (r : ℝ)) * (Fintype.card R : ℝ) ^ ((1 : ℝ) / 2))

def NaorVerstraeteBound (r : ℕ) : Prop := ∃ K : ℝ, NVProp r K
```

The vertex types in both hypotheses belong to the lowest universe. This includes every finite graph up to relabelling. Janzer’s bound allows an arbitrary colour type in that universe.

## What the module proves

Everything else in the written proof is checked. The module removes the disjoint four-term equalities at a cost of at most $`2r`$ elements (`exists_no4eq`) and splits the remainder at $`N=n^{1/2+1/(2r)}`$ into three classes.

- `L_bound` handles the elements with a prime factor above $`N`$. It uses the pairing construction and the Janzer hypothesis to give $`\pi(n)+2K(n/N)^{1+2/r}`$.
- `T_bound` handles the elements with a factorization $`a=uv`$ where $`u\le v\le N`$. It applies the Naor–Verstraëte hypothesis on dyadic scales to give $`3KN(\log_2 n+1)`$.
- `H_bound` handles the remaining elements. It covers the three shared-pair deletions, the crossed-coordinate bound obtained from Janzer and Cauchy–Schwarz over dyadic boxes, the high boxes, and the low boxes. The low-box count uses primality of the two smaller factors, Chebyshev-type prime counts from Mathlib's primorial bound, a harmonic-sum bound, and a geometric summation.

The main theorem absorbs all secondary terms into the stated main error term (`absorb`). It treats $`n\lt 4^r`$ separately with a constant depending only on $`r`$.

## Not covered

The module does not prove the two external theorems, so the result is conditional on them. It does not formalize the square-product corollary or the odd-order remark from the written note.

Lean status: partial (conditional). The Lean proof covers every step of the written argument for the even-order bound, but Janzer's rainbow-cycle theorem and the Naor–Verstraëte bipartite cycle bound remain hypotheses of the main theorem. This is not a full Lean verification of the result.

## Checks

`lake build Conjectures.Erdos425EvenProducts` succeeds under the repository lakefile. `lake env lean -DwarningAsError=true Conjectures/Erdos425EvenProducts.lean` also succeeds. The module contains no `sorry`, no custom axiom and no `native_decide`. [`ProofAudit.lean`](../../lean/ProofAudit.lean) lists `erdos425_even_products` for the axiom check.

[Lean source](../../lean/Conjectures/Erdos425EvenProducts.lean)
