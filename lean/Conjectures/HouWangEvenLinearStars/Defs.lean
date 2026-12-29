import Conjectures.HouWangSharedNeighbors.Rich
import Conjectures.HouWangSharedNeighbors.Defs

/-!
# Even linear stars: definitions

The construction `𝒞_r(n)` for even `k`, its size `c_r(n)`, and the forbidden configurations. Linear
stars are `HasLinStar` of `Conjectures.HouWangSharedNeighbors.Rich`, the core graph `H` is
`Core k false` and the expansion of a tree is avoided by `Free`, both from
`Conjectures.HouWangSharedNeighbors.Defs`.
-/

open Finset

namespace HouWangEvenLinearStars

open scoped Classical
open HouWangSharedNeighbors

/-- The family `𝓡` of permitted traces, on the vertices `0, …, 2k - 2` of the core graph `H`
(so `h = 2k - 1` in use). With `d = k - 1` and `l = d / 2 = k / 2 - 1`, the side `U` is
`0, …, d - 1`, the side `V` is `d, …, 2d - 1`, and `x = 2d`. The vertices of `U` and `V` that are not
joined to `x` are `U₀ = {l, …, d - 1}` and `V₀ = {d + l, …, 2d - 1}`, and `v_* = 2d - 1`.
Either `Q` is nonempty and induces a graph without isolated vertices, or `Q = {x} ∪ P` where
`P ⊆ U₀ ∪ V₀` meets both sides and contains `v_*` or all of `U₀`. -/
def Allowed (k : ℕ) {h : ℕ} (Q : Finset (Fin h)) : Prop :=
  let d := k - 1
  let l := d / 2
  (Q.Nonempty ∧ ∀ i ∈ Q, ∃ j ∈ Q, Core k false i.val j.val) ∨
  ((∃ i ∈ Q, i.val = 2 * d) ∧
    (∀ i ∈ Q, i.val = 2 * d ∨ (l ≤ i.val ∧ i.val < d) ∨ (d + l ≤ i.val ∧ i.val < 2 * d)) ∧
    (∃ i ∈ Q, l ≤ i.val ∧ i.val < d) ∧ (∃ i ∈ Q, d + l ≤ i.val ∧ i.val < 2 * d) ∧
    ((∃ i ∈ Q, i.val = 2 * d - 1) ∨ ∀ i : Fin h, l ≤ i.val → i.val < d → i ∈ Q))

/-- `c_r(N) = ∑_{Q ∈ 𝓡} C(N - 2k + 1, r - |Q|)`, summed over the traces with `|Q| ≤ r`. -/
noncomputable def coreSize (r k N : ℕ) : ℕ :=
  ∑ Q ∈ (univ : Finset (Finset (Fin (2 * k - 1)))).filter (fun Q => Allowed k Q ∧ Q.card ≤ r),
    (N - (2 * k - 1)).choose (r - Q.card)

/-- `F` is a copy of `𝒞_r(n)`: the `r`-sets whose trace on the image of the core is permitted. -/
def StarFamily {n : ℕ} (r k : ℕ) (F : Family n) : Prop :=
  ∃ u : Fin (2 * k - 1) ↪ Fin n, ∀ X : Finset (Fin n),
    X ∈ F ↔ X.card = r ∧ Allowed k (univ.filter fun i => u i ∈ X)

/-- `F` consists of all `r`-sets meeting a `q`-set `W` and a copy of `𝒞_r(n - q)` off `W`. -/
def TreeFamily {n : ℕ} (r q k : ℕ) (F : Family n) : Prop :=
  ∃ (W : Finset (Fin n)) (u : Fin (2 * k - 1) ↪ Fin n),
    W.card = q ∧ Disjoint W (univ.image u) ∧ ∀ X : Finset (Fin n),
      X ∈ F ↔ X.card = r ∧ (¬ Disjoint X W ∨ Allowed k (univ.filter fun i => u i ∈ X))

/-- Two vertex-disjoint linear stars, each with `j` petals. -/
def HasTwoLinStars {n : ℕ} (F : Family n) (j : ℕ) : Prop :=
  ∃ (c c' : Fin n) (E E' : Fin j → Finset (Fin n)),
    ((∀ i, E i ∈ F ∧ c ∈ E i) ∧ ∀ i i', i ≠ i' → E i ∩ E i' = {c}) ∧
    ((∀ i, E' i ∈ F ∧ c' ∈ E' i) ∧ ∀ i i', i ≠ i' → E' i ∩ E' i' = {c'}) ∧
    ∀ i i', Disjoint (E i) (E' i')

/-- `F` is `r`-uniform and has no linear star with `k` petals. -/
def StarFree {n : ℕ} (r k : ℕ) (F : Family n) : Prop :=
  (∀ X ∈ F, X.card = r) ∧ ¬ HasLinStar F k

/-- `F` is `r`-uniform and has neither a linear star with `k` petals nor two disjoint linear stars
with `k - 1` petals. -/
def StarPairFree {n : ℕ} (r k : ℕ) (F : Family n) : Prop :=
  StarFree r k F ∧ ¬ HasTwoLinStars F (k - 1)

end HouWangEvenLinearStars
