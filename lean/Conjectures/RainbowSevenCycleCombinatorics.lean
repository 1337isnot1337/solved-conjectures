import Conjectures.RainbowSevenCycleDefs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algebraic, charge, variance, matching (Kőnig), and path-gluing lemmas

Provides self-contained proofs of the combinatorial and algebraic tools shared across
`PROOF.md`, `WALKS.md`, `CLEANING.md`, and `EXACT.md`:
1. Bipartite cut gap inequality (`PROOF.md` §1).
2. Charge inequalities (`PROOF.md` §5).
3. Degree-variance reweighting bound (`PROOF.md` §2).
4. Four-label-set bound under cycle implication (5) (`EXACT.md` §4).
5. Kőnig's matching theorem for finite bipartite relations (from Mathlib's Hall's theorem)
   and the incompatible-edge matching bound (`PROOF.md` §4, `EXACT.md` §3).
6. Simple-path builders in dense cores and cycle gluing lemmas for disjoint / adjacent edges.
-/

namespace RainbowSevenCycle

open Finset
open scoped Classical

/-! ## 1. Bipartite cut gap inequality (`PROOF.md` §1) -/

/-- For `σ, ρ` with `1/2 ≤ σ + ρ ≤ 1`, we have `(σ + ρ)/2 - σ * ρ ≥ 3/16`. -/
theorem bipartite_cut_gap_ineq {σ ρ : ℝ} (hlo : (1 : ℝ) / 2 ≤ σ + ρ) (hhi : σ + ρ ≤ 1) :
    (3 : ℝ) / 16 ≤ (σ + ρ) / 2 - σ * ρ := by
  have h1 : 4 * σ * ρ ≤ (σ + ρ) ^ 2 := by nlinarith [sq_nonneg (σ - ρ)]
  have h2 : (σ + ρ - 1 / 2) * (1 - (σ + ρ)) ≥ 0 := by nlinarith
  nlinarith

/-! ## 2. Charge inequalities (`PROOF.md` §5) -/

/-- Excess-edit measure `Δ(a, b) = 1/2 - max(a, b) + min(a, b)` for `0 ≤ a, b ≤ 1/2`. -/
noncomputable def chargeDelta (a b : ℝ) : ℝ :=
  (1 : ℝ) / 2 - max a b + min a b

lemma chargeDelta_nonneg {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 2)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 2) : 0 ≤ chargeDelta a b := by
  unfold chargeDelta
  rcases le_total a b with h | h
  · rw [max_eq_right h, min_eq_left h]; linarith
  · rw [max_eq_left h, min_eq_right h]; linarith

/-- Key charge inequality of `PROOF.md` §5: `4ab - a - b + 1/2 ≥ (1/2) Δ(a, b)`. -/
theorem charge_quadratic_ge_half_delta {a b : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 2) (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 2) :
    (1 / 2 : ℝ) * chargeDelta a b ≤ 4 * a * b - a - b + 1 / 2 := by
  unfold chargeDelta
  rcases le_total b a with h | h
  · rw [max_eq_left h, min_eq_right h]
    by_cases ha : a = 0
    · have hb : b = 0 := by linarith
      subst ha; subst hb; norm_num
    · have ha_pos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha)
      have hid : a * (4 * a * b - a - b + 1 / 2 - (1 / 2) * (1 / 2 - a + b)) =
          (a - b) * (1 / 4 - a / 2) + b * (2 * a - 1 / 2) ^ 2 := by ring
      have hnn : 0 ≤ (a - b) * (1 / 4 - a / 2) + b * (2 * a - 1 / 2) ^ 2 := by
        nlinarith [sq_nonneg (2 * a - 1 / 2)]
      nlinarith
  · rw [max_eq_right h, min_eq_left h]
    by_cases hb : b = 0
    · have ha : a = 0 := by linarith
      subst ha; subst hb; norm_num
    · have hb_pos : 0 < b := lt_of_le_of_ne hb0 (Ne.symm hb)
      have hid : b * (4 * a * b - a - b + 1 / 2 - (1 / 2) * (1 / 2 - b + a)) =
          (b - a) * (1 / 4 - b / 2) + a * (2 * b - 1 / 2) ^ 2 := by ring
      have hnn : 0 ≤ (b - a) * (1 / 4 - b / 2) + a * (2 * b - 1 / 2) ^ 2 := by
        nlinarith [sq_nonneg (2 * b - 1 / 2)]
      nlinarith

/-- `|1/2 - a - b| ≤ Δ(a, b)` for `0 ≤ a, b ≤ 1/2` (`PROOF.md` §5). -/
theorem abs_half_sub_add_le_chargeDelta {a b : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 2) (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 2) :
    |1 / 2 - a - b| ≤ chargeDelta a b := by
  unfold chargeDelta
  rw [abs_le]
  rcases le_total a b with h | h
  · rw [max_eq_right h, min_eq_left h]; constructor <;> linarith
  · rw [max_eq_left h, min_eq_right h]; constructor <;> linarith

/-- Weak-side charge identity (`PROOF.md` §5): `1/2 - b - b(1 - 2b) = 2(1/2 - b)²`. -/
theorem weak_charge_identity (b : ℝ) :
    1 / 2 - b - b * (1 - 2 * b) = 2 * (1 / 2 - b) ^ 2 := by ring

/-! ## 3. Degree-variance reweighting bound (`PROOF.md` §2) -/

/-- Reweighting vertices by `w_i = (1 + λ z_i) / n` (where `z_i = d_i/n - 2q`, `∑ z_i = 0`,
`V = (∑ z_i²) / n`) increases the edge weight `Q = ∑_{ij ∈ E} w_i w_j` to at least
`q + (λ - λ²/2) V` for any `λ ≥ 0`. -/
theorem variance_reweight_bound {V_t : Type*} [Fintype V_t] (H : SimpleGraph V_t)
    (hn : 0 < Fintype.card V_t) {lam : ℝ} (_hlam : 0 ≤ lam) :
    let n : ℝ := Fintype.card V_t
    let q : ℝ := (H.edgeFinset.card : ℝ) / n ^ 2
    let z : V_t → ℝ := fun i => (H.degree i : ℝ) / n - 2 * q
    let Vvar : ℝ := (∑ i : V_t, (z i) ^ 2) / n
    let w : V_t → ℝ := fun i => (1 + lam * z i) / n
    q + (lam - lam ^ 2 / 2) * Vvar ≤
      (1 / 2 : ℝ) * ∑ i : V_t, ∑ j ∈ H.neighborFinset i, w i * w j := by
  intro n q z Vvar w
  have hn_pos : 0 < n := Nat.cast_pos.mpr hn
  have hn_ne : n ≠ 0 := ne_of_gt hn_pos
  have hshake : (∑ i : V_t, (H.degree i : ℝ)) = 2 * (H.edgeFinset.card : ℝ) := by
    exact_mod_cast H.sum_degrees_eq_twice_card_edges
  have hsum_z : ∑ i : V_t, z i = 0 := by
    simp only [z, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, hshake, q]
    field_simp
    ring
  have hlin : ∑ i : V_t, z i * ((H.degree i : ℝ) / n) = n * Vvar := by
    have h1 : ∀ i : V_t, z i * ((H.degree i : ℝ) / n) = (z i) ^ 2 + 2 * q * z i := by
      intro i; dsimp only [z]; ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_z, mul_zero, add_zero]
    dsimp only [Vvar]
    field_simp
  have hquad : -(n ^ 2 * Vvar) ≤ ∑ i : V_t, ∑ j ∈ H.neighborFinset i, z i * z j := by
    have hcs : (∑ i : V_t, |z i|) ^ 2 ≤ n * ∑ i : V_t, (z i) ^ 2 := by
      have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset V_t)) (f := fun i => |z i|)
      simpa [sq_abs, n] using h
    have habs : |∑ i : V_t, ∑ j ∈ H.neighborFinset i, z i * z j| ≤ (∑ i : V_t, |z i|) ^ 2 := by
      calc
        |∑ i : V_t, ∑ j ∈ H.neighborFinset i, z i * z j|
            ≤ ∑ i : V_t, |∑ j ∈ H.neighborFinset i, z i * z j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : V_t, ∑ j ∈ H.neighborFinset i, |z i * z j| :=
            Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : V_t, ∑ j : V_t, |z i| * |z j| := by
            apply Finset.sum_le_sum; intro i _
            simp_rw [abs_mul]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun j _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
        _ = (∑ i : V_t, |z i|) ^ 2 := by
            rw [sq, Finset.sum_mul_sum]
    have hV : n * ∑ i : V_t, (z i) ^ 2 = n ^ 2 * Vvar := by
      dsimp only [Vvar]; field_simp
    linarith [(abs_le.mp habs).1]
  have hexp :
      ∑ i : V_t, ∑ j ∈ H.neighborFinset i, w i * w j =
      (2 * (H.edgeFinset.card : ℝ)
        + 2 * lam * (∑ i : V_t, z i * (H.degree i : ℝ))
        + lam ^ 2 * (∑ i : V_t, ∑ j ∈ H.neighborFinset i, z i * z j)) / n ^ 2 := by
    have hsym : ∑ i : V_t, ∑ j ∈ H.neighborFinset i, z j =
        ∑ i : V_t, ∑ j ∈ H.neighborFinset i, z i := by
      have h1 : ∀ f : V_t → V_t → ℝ,
          ∑ i : V_t, ∑ j ∈ H.neighborFinset i, f i j =
          ∑ i : V_t, ∑ j ∈ H.neighborFinset i, f j i := by
        intro f
        have hfilt : ∀ (g : V_t → V_t → ℝ) (i : V_t),
            ∑ j ∈ H.neighborFinset i, g i j = ∑ j : V_t, if H.Adj i j then g i j else 0 := by
          intro g i; rw [← Finset.sum_filter]; congr 1; ext j; simp [SimpleGraph.mem_neighborFinset]
        simp_rw [hfilt f, hfilt (fun i j => f j i)]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro j _
        apply Finset.sum_congr rfl; intro i _
        simp [SimpleGraph.adj_comm]
      exact (h1 (fun i j => z i)).symm
    have hdeg_sum : ∀ f : V_t → ℝ,
        ∑ i : V_t, ∑ _j ∈ H.neighborFinset i, f i = ∑ i : V_t, f i * (H.degree i : ℝ) := by
      intro f
      congr 1; ext i
      simp [SimpleGraph.card_neighborFinset_eq_degree, mul_comm]
    calc
      ∑ i : V_t, ∑ j ∈ H.neighborFinset i, w i * w j
          = (∑ i : V_t, ∑ j ∈ H.neighborFinset i,
              (1 + lam * z i + lam * z j + lam ^ 2 * (z i * z j))) / n ^ 2 := by
            rw [Finset.sum_div]
            apply Finset.sum_congr rfl; intro i _
            rw [Finset.sum_div]
            apply Finset.sum_congr rfl; intro j _
            dsimp only [w]; ring
      _ = ((∑ i : V_t, ∑ _j ∈ H.neighborFinset i, (1 : ℝ))
            + lam * (∑ i : V_t, ∑ _j ∈ H.neighborFinset i, z i)
            + lam * (∑ i : V_t, ∑ j ∈ H.neighborFinset i, z j)
            + lam ^ 2 * (∑ i : V_t, ∑ j ∈ H.neighborFinset i, z i * z j)) / n ^ 2 := by
            congr 1
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = (2 * (H.edgeFinset.card : ℝ)
            + 2 * lam * (∑ i : V_t, z i * (H.degree i : ℝ))
            + lam ^ 2 * (∑ i : V_t, ∑ j ∈ H.neighborFinset i, z i * z j)) / n ^ 2 := by
            rw [hsym, hdeg_sum (fun _ => (1 : ℝ)), hdeg_sum z]
            simp only [one_mul, hshake]
            ring
  rw [hexp]
  have hlin' : ∑ i : V_t, z i * (H.degree i : ℝ) = n ^ 2 * Vvar := by
    have : ∑ i : V_t, z i * (H.degree i : ℝ) = n * ∑ i : V_t, z i * ((H.degree i : ℝ) / n) := by
      rw [Finset.mul_sum]
      congr 1; ext i; field_simp
    rw [this, hlin]; ring
  rw [hlin']
  have hmul : lam ^ 2 * (-(n ^ 2 * Vvar)) ≤ lam ^ 2 * ∑ i : V_t, ∑ j ∈ H.neighborFinset i, z i * z j :=
    mul_le_mul_of_nonneg_left hquad (sq_nonneg lam)
  have hpos2 : 0 < n ^ 2 := sq_pos_of_pos hn_pos
  have hstep : 2 * (H.edgeFinset.card : ℝ) + 2 * lam * (n ^ 2 * Vvar) - lam ^ 2 * (n ^ 2 * Vvar) ≤
      2 * (H.edgeFinset.card : ℝ) + 2 * lam * (n ^ 2 * Vvar) +
      lam ^ 2 * ∑ i : V_t, ∑ j ∈ H.neighborFinset i, z i * z j := by linarith
  have hdiv : (2 * (H.edgeFinset.card : ℝ) + 2 * lam * (n ^ 2 * Vvar) - lam ^ 2 * (n ^ 2 * Vvar)) / n ^ 2 ≤
      (2 * (H.edgeFinset.card : ℝ) + 2 * lam * (n ^ 2 * Vvar) +
      lam ^ 2 * ∑ i : V_t, ∑ j ∈ H.neighborFinset i, z i * z j) / n ^ 2 :=
    div_le_div_of_nonneg_right hstep (le_of_lt hpos2)
  have heq : (1 / 2 : ℝ) * ((2 * (H.edgeFinset.card : ℝ) + 2 * lam * (n ^ 2 * Vvar) -
      lam ^ 2 * (n ^ 2 * Vvar)) / n ^ 2) = (H.edgeFinset.card : ℝ) / n ^ 2 + (lam - lam ^ 2 / 2) * Vvar := by
    field_simp; ring
  have hq : q = (H.edgeFinset.card : ℝ) / n ^ 2 := rfl
  linarith

/-! ## 4. Four-label-set bound (`EXACT.md` §4, implication (5)) -/

/-- The oriented cycle implication (5) from `EXACT.md` §4:
whenever a label `x` appears in both `A` and `B`, the two opposite sets `A'` and `B'`
are subsets of `{x}`. -/
def LabelCond {α : Type*} (Sa Sa' Sb Sb' : Finset α) : Prop :=
  (∀ x, x ∈ Sa → x ∈ Sb → Sa' ∪ Sb' ⊆ {x}) ∧
  (∀ x, x ∈ Sa → x ∈ Sb' → Sa' ∪ Sb ⊆ {x}) ∧
  (∀ x, x ∈ Sa' → x ∈ Sb → Sa ∪ Sb' ⊆ {x}) ∧
  (∀ x, x ∈ Sa' → x ∈ Sb' → Sa ∪ Sb ⊆ {x})

/-- `EXACT.md` §4: Under implication (5), four subsets of a `u`-element set `U` have total
cardinality at most `2u + max(0, 3 - u)` (in `ℕ`: `2 * U.card + (3 - U.card)`). -/
theorem label_four_set_bound {α : Type*} {U Sa Sa' Sb Sb' : Finset α}
    (hSa : Sa ⊆ U) (hSa' : Sa' ⊆ U) (hSb : Sb ⊆ U) (hSb' : Sb' ⊆ U)
    (hcond : LabelCond Sa Sa' Sb Sb') :
    Sa.card + Sa'.card + Sb.card + Sb'.card ≤ 2 * U.card + (3 - U.card) := by
  have hpair : ∀ {X Y X' Y' : Finset α},
      X ⊆ U → Y ⊆ U → X' ⊆ U → Y' ⊆ U →
      (∀ x, x ∈ X → x ∈ Y → X' ∪ Y' ⊆ {x}) →
      (X.card + Y.card ≥ U.card + 2 → X'.card + Y'.card = 0) ∧
      (X.card + Y.card = U.card + 1 → X'.card + Y'.card ≤ 2) := by
    intro X Y X' Y' hX hY _ _ himp
    have hinter : X.card + Y.card ≤ U.card + (X ∩ Y).card := by
      have := Finset.card_union_add_card_inter X Y
      have hu : (X ∪ Y).card ≤ U.card := Finset.card_le_card (Finset.union_subset hX hY)
      omega
    constructor
    · intro hge
      have h2 : 2 ≤ (X ∩ Y).card := by omega
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (X ∩ Y).card)
      rw [Finset.mem_inter] at hx hy
      have subx := himp x hx.1 hx.2
      have suby := himp y hy.1 hy.2
      have hEmpty : X' ∪ Y' = ∅ := by
        ext z
        simp only [Finset.notMem_empty, iff_false]
        intro hz
        have hzx : z = x := Finset.mem_singleton.mp (subx hz)
        have hzy : z = y := Finset.mem_singleton.mp (suby hz)
        exact hxy (hzx.symm.trans hzy)
      have hX' : X' = ∅ := Finset.subset_empty.mp (hEmpty ▸ Finset.subset_union_left)
      have hY' : Y' = ∅ := Finset.subset_empty.mp (hEmpty ▸ Finset.subset_union_right)
      simp [hX', hY']
    · intro heq
      have h1 : 1 ≤ (X ∩ Y).card := by omega
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (X ∩ Y).card)
      rw [Finset.mem_inter] at hx
      have subx := himp x hx.1 hx.2
      have hX' : X'.card ≤ 1 :=
        (Finset.card_le_card (Finset.subset_union_left.trans subx)).trans (by simp)
      have hY' : Y'.card ≤ 1 :=
        (Finset.card_le_card (Finset.subset_union_right.trans subx)).trans (by simp)
      omega
  have hp1 := hpair hSa hSb hSa' hSb' hcond.1
  have hp2 := hpair hSa' hSb' hSa hSb hcond.2.2.2
  have hca : Sa.card ≤ U.card := Finset.card_le_card hSa
  have hcb : Sb.card ≤ U.card := Finset.card_le_card hSb
  have hca' : Sa'.card ≤ U.card := Finset.card_le_card hSa'
  have hcb' : Sb'.card ≤ U.card := Finset.card_le_card hSb'
  by_cases h1 : Sa.card + Sb.card ≥ U.card + 2
  · have := hp1.1 h1; omega
  · by_cases h2 : Sa'.card + Sb'.card ≥ U.card + 2
    · have := hp2.1 h2; omega
    · by_cases h3 : Sa.card + Sb.card = U.card + 1
      · have := hp1.2 h3; omega
      · by_cases h4 : Sa'.card + Sb'.card = U.card + 1
        · have := hp2.2 h4; omega
        · omega

/-! ## 5. Kőnig's Matching Theorem for finite bipartite relations -/

/-- A bipartite matching between `A : Finset α` and `B : Finset β` under relation `R`:
a finite set of pairs `(a, b) ∈ A × B` satisfying `R a b` with pairwise distinct first
coordinates and pairwise distinct second coordinates. -/
def IsBipartiteMatching {α β : Type*} (A : Finset α) (B : Finset β)
    (R : α → β → Prop) (M : Finset (α × β)) : Prop :=
  (∀ p ∈ M, p.1 ∈ A ∧ p.2 ∈ B ∧ R p.1 p.2) ∧
  Set.InjOn Prod.fst (M : Set (α × β)) ∧
  Set.InjOn Prod.snd (M : Set (α × β))

/-- A bipartite vertex cover `(CA, CB)` of `(A, B, R)`. -/
def IsBipartiteCover {α β : Type*} (A : Finset α) (B : Finset β)
    (R : α → β → Prop) (CA : Finset α) (CB : Finset β) : Prop :=
  CA ⊆ A ∧ CB ⊆ B ∧ ∀ a ∈ A, ∀ b ∈ B, R a b → a ∈ CA ∨ b ∈ CB

/-- **Kőnig's Matching Theorem** (proved via Hall's deficiency theorem):
for any finite bipartite relation `(A, B, R)`, there exist a matching `M` and a vertex cover
`(CA, CB)` with `CA.card + CB.card ≤ M.card`. -/
theorem konig_bipartite_matching {α β : Type*} (A : Finset α) (B : Finset β)
    (R : α → β → Prop) :
    ∃ (M : Finset (α × β)) (CA : Finset α) (CB : Finset β),
      IsBipartiteMatching A B R M ∧
      IsBipartiteCover A B R CA CB ∧
      CA.card + CB.card ≤ M.card := by
  let nbr : α → Finset β := fun a => B.filter (R a)
  let defic : Finset α → ℕ := fun S => S.card - (S.biUnion nbr).card
  have hne : A.powerset.Nonempty := ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
  obtain ⟨S₀, hS₀mem, hS₀max⟩ := Finset.exists_max_image A.powerset defic hne
  have hS₀sub : S₀ ⊆ A := Finset.mem_powerset.mp hS₀mem
  let d : ℕ := defic S₀
  let augNbr : {a : α // a ∈ A} → Finset (β ⊕ Fin d) := fun a =>
    (nbr a.1).image Sum.inl ∪ Finset.univ.image Sum.inr
  have hHall : ∀ S : Finset {a : α // a ∈ A}, S.card ≤ (S.biUnion augNbr).card := by
    intro S
    by_cases hS : S = ∅
    · simp [hS]
    · have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS
      let T : Finset α := S.image Subtype.val
      have hTsub : T ⊆ A := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
        exact a.2
      have hTcard : T.card = S.card :=
        Finset.card_image_of_injective S Subtype.val_injective
      have hTd : defic T ≤ d := hS₀max T (Finset.mem_powerset.mpr hTsub)
      have hunion : S.biUnion augNbr =
          (T.biUnion nbr).image Sum.inl ∪ Finset.univ.image Sum.inr := by
        ext z
        simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
          true_and, augNbr, T]
        constructor
        · rintro ⟨a, haS, ⟨b, hb, rfl⟩ | ⟨k, rfl⟩⟩
          · exact Or.inl ⟨b, ⟨a.1, ⟨a, haS, rfl⟩, hb⟩, rfl⟩
          · exact Or.inr ⟨k, rfl⟩
        · rintro (⟨b, ⟨x, ⟨a, haS, rfl⟩, hb⟩, rfl⟩ | ⟨k, rfl⟩)
          · exact ⟨a, haS, Or.inl ⟨b, hb, rfl⟩⟩
          · obtain ⟨a, haS⟩ := hSne
            exact ⟨a, haS, Or.inr ⟨k, rfl⟩⟩
      rw [hunion]
      have hdisj : Disjoint ((T.biUnion nbr).image Sum.inl)
          ((Finset.univ : Finset (Fin d)).image Sum.inr) := by
        rw [Finset.disjoint_left]
        intro z h1 h2
        rcases Finset.mem_image.mp h1 with ⟨b, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨k, _, hk⟩
        cases hk
      rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ Sum.inl_injective,
        Finset.card_image_of_injective _ Sum.inr_injective,
        Finset.card_univ, Fintype.card_fin]
      dsimp only [d, defic] at hTd ⊢
      omega
  obtain ⟨f, hf_inj, hf_mem⟩ :=
    Finset.all_card_le_biUnion_card_iff_exists_injective augNbr |>.mp hHall
  let L : Finset {a : α // a ∈ A} := Finset.univ.filter (fun a => (f a).isLeft)
  let Rset : Finset {a : α // a ∈ A} := Finset.univ.filter (fun a => !(f a).isLeft)
  have hRcard : Rset.card ≤ d := by
    have hsub : Rset.image f ⊆ (Finset.univ : Finset (Fin d)).image Sum.inr := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨a, haR, rfl⟩
      rw [Finset.mem_filter] at haR
      cases hfa : f a with
      | inl b => simp [hfa] at haR
      | inr k => exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩
    calc
      Rset.card = (Rset.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
      _ ≤ ((Finset.univ : Finset (Fin d)).image Sum.inr).card := Finset.card_le_card hsub
      _ = d := by rw [Finset.card_image_of_injective _ Sum.inr_injective]; simp
  have hLR : L.card + Rset.card = A.card := by
    have hdisj : Disjoint L Rset := by
      rw [Finset.disjoint_left]; intro a h1 h2
      rw [Finset.mem_filter] at h1 h2; simp [h1.2] at h2
    have hunion : L ∪ Rset = Finset.univ := by
      ext a; simp only [L, Rset, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases (f a).isLeft <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_coe]
  have hL_ex : ∀ a ∈ L, ∃ b ∈ nbr a.1, f a = Sum.inl b := by
    intro a haL
    have hm := hf_mem a
    simp only [augNbr, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hm
    rcases hm with ⟨b, hb, hfab⟩ | ⟨k, hfak⟩
    · exact ⟨b, hb, hfab.symm⟩
    · rw [Finset.mem_filter] at haL
      simp [← hfak] at haL
  let M : Finset (α × β) := L.attach.image fun a => (a.1.1, (hL_ex a.1 a.2).choose)
  have hM_inj : Function.Injective (fun a : {x // x ∈ L} => (a.1.1, (hL_ex a.1 a.2).choose)) := by
    intro a₁ a₂ heq
    exact Subtype.ext (Subtype.ext (congrArg Prod.fst heq))
  have hM_card : M.card = L.card := by
    rw [Finset.card_image_of_injective _ hM_inj, Finset.card_attach]
  have hM_match : IsBipartiteMatching A B R M := by
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      rcases Finset.mem_image.mp hp with ⟨a, _, rfl⟩
      have hspec := (hL_ex a.1 a.2).choose_spec.1
      rw [Finset.mem_filter] at hspec
      exact ⟨a.1.2, hspec.1, hspec.2⟩
    · intro p₁ hp₁ p₂ hp₂ hfst
      rcases Finset.mem_image.mp hp₁ with ⟨a₁, _, rfl⟩
      rcases Finset.mem_image.mp hp₂ with ⟨a₂, _, rfl⟩
      have ha : a₁ = a₂ := Subtype.ext (Subtype.ext hfst)
      subst ha; rfl
    · intro p₁ hp₁ p₂ hp₂ hsnd
      rcases Finset.mem_image.mp hp₁ with ⟨a₁, _, rfl⟩
      rcases Finset.mem_image.mp hp₂ with ⟨a₂, _, rfl⟩
      have hf1 : f a₁.1 = Sum.inl (hL_ex a₁.1 a₁.2).choose := (hL_ex a₁.1 a₁.2).choose_spec.2
      have hf2 : f a₂.1 = Sum.inl (hL_ex a₂.1 a₂.2).choose := (hL_ex a₂.1 a₂.2).choose_spec.2
      dsimp only at hsnd
      have ha : a₁ = a₂ := Subtype.ext (hf_inj (by rw [hf1, hf2, hsnd]))
      subst ha; rfl
  by_cases hd0 : d = 0
  · refine ⟨M, A, ∅, hM_match, ⟨subset_rfl, Finset.empty_subset _, fun a ha _ _ _ => Or.inl ha⟩, ?_⟩
    simp only [Finset.card_empty, add_zero]
    omega
  · let CA : Finset α := A \ S₀
    let CB : Finset β := S₀.biUnion nbr
    have hCover : IsBipartiteCover A B R CA CB := by
      refine ⟨Finset.sdiff_subset, ?_, ?_⟩
      · intro b hb
        rcases Finset.mem_biUnion.mp hb with ⟨a, _, hab⟩
        exact (Finset.mem_filter.mp hab).1
      · intro a ha b hb hR
        by_cases haS : a ∈ S₀
        · exact Or.inr (Finset.mem_biUnion.mpr ⟨a, haS, Finset.mem_filter.mpr ⟨hb, hR⟩⟩)
        · exact Or.inl (Finset.mem_sdiff.mpr ⟨ha, haS⟩)
    refine ⟨M, CA, CB, hM_match, hCover, ?_⟩
    have hCA : CA.card = A.card - S₀.card := Finset.card_sdiff_of_subset hS₀sub
    have hS₀le : S₀.card ≤ A.card := Finset.card_le_card hS₀sub
    have hd_def : d = S₀.card - CB.card := rfl
    omega

/-- Application of Kőnig's theorem (`PROOF.md` §4 and `EXACT.md` §3):
given pairwise disjoint edge families `FA, FB, T ⊆ G.edgeFinset` such that `FA`, `FB`, `T` are
each `ℓ`-compatible and every edge of `T` is `ℓ`-compatible with every edge of `FA ∪ FB`,
there exists a matching `M` of pairwise `ℓ`-incompatible pairs `(eA, eB) ∈ FA × FB` such that
`FA.card + FB.card + T.card - M.card ≤ maxCompatible G ℓ`. -/
theorem exists_incompat_matching_bound {V : Type*} [Fintype V]
    (G : SimpleGraph V) (ℓ : ℕ)
    (FA FB T : Finset (Sym2 V))
    (hFA : IsCompatibleFamily G ℓ FA)
    (hFB : IsCompatibleFamily G ℓ FB)
    (hT : IsCompatibleFamily G ℓ T)
    (hAB : Disjoint FA FB) (hAT : Disjoint FA T) (hBT : Disjoint FB T)
    (hTA : ∀ t ∈ T, ∀ a ∈ FA, Compatible G ℓ t a)
    (hTB : ∀ t ∈ T, ∀ b ∈ FB, Compatible G ℓ t b) :
    ∃ M : Finset (Sym2 V × Sym2 V),
      IsBipartiteMatching FA FB (fun a b => ¬ Compatible G ℓ a b) M ∧
      FA.card + FB.card + T.card ≤ maxCompatible G ℓ + M.card := by
  obtain ⟨M, CA, CB, hM, ⟨hCA, hCB, hcov⟩, hCcard⟩ :=
    konig_bipartite_matching FA FB (fun a b => ¬ Compatible G ℓ a b)
  refine ⟨M, hM, ?_⟩
  let F : Finset (Sym2 V) := (FA \ CA) ∪ (FB \ CB) ∪ T
  have hFcompat : IsCompatibleFamily G ℓ F := by
    refine ⟨?_, ?_⟩
    · refine Finset.union_subset (Finset.union_subset ?_ ?_) hT.1
      · exact Finset.sdiff_subset.trans hFA.1
      · exact Finset.sdiff_subset.trans hFB.1
    · intro e₁ h1 e₂ h2 hne
      simp only [F, Finset.mem_union, Finset.mem_sdiff] at h1 h2
      rcases h1 with (⟨h1A, h1CA⟩ | ⟨h1B, h1CB⟩) | h1T <;>
      rcases h2 with (⟨h2A, h2CA⟩ | ⟨h2B, h2CB⟩) | h2T
      · exact hFA.2 e₁ h1A e₂ h2A hne
      · by_contra hnc
        rcases hcov e₁ h1A e₂ h2B hnc with h | h
        · exact h1CA h
        · exact h2CB h
      · exact (hTA e₂ h2T e₁ h1A).symm
      · by_contra hnc
        rcases hcov e₂ h2A e₁ h1B (fun hc => hnc hc.symm) with h | h
        · exact h2CA h
        · exact h1CB h
      · exact hFB.2 e₁ h1B e₂ h2B hne
      · exact (hTB e₂ h2T e₁ h1B).symm
      · exact hTA e₁ h1T e₂ h2A
      · exact hTB e₁ h1T e₂ h2B
      · exact hT.2 e₁ h1T e₂ h2T hne
  have hFk : F.card ≤ maxCompatible G ℓ := card_le_maxCompatible hFcompat
  have hd1 : Disjoint (FA \ CA) (FB \ CB) :=
    hAB.mono Finset.sdiff_subset Finset.sdiff_subset
  have hd2 : Disjoint ((FA \ CA) ∪ (FB \ CB)) T :=
    Finset.disjoint_union_left.mpr
      ⟨hAT.mono_left Finset.sdiff_subset, hBT.mono_left Finset.sdiff_subset⟩
  have hFcard : F.card = (FA.card - CA.card) + (FB.card - CB.card) + T.card := by
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
      Finset.card_sdiff_of_subset hCA, Finset.card_sdiff_of_subset hCB]
  have hCAle : CA.card ≤ FA.card := Finset.card_le_card hCA
  have hCBle : CB.card ≤ FB.card := Finset.card_le_card hCB
  omega

/-! ## 6. Simple-path builders in dense cores and cycle gluing lemmas -/

section PathBuilders

variable {V : Type*}

/-- A simple path of length `k` from `u` to `v` in `G`, represented as an injective
map `p : Fin (k + 1) → V`. -/
def IsSimplePath (G : SimpleGraph V) (k : ℕ) (u v : V) (p : Fin (k + 1) → V) : Prop :=
  Function.Injective p ∧
  p 0 = u ∧
  p (Fin.last k) = v ∧
  ∀ i : Fin k, G.Adj (p i.castSucc) (p i.succ)

/-- Common neighbor lemma avoiding a forbidden set `F`. -/
lemma exists_common_neighbor_avoiding (G : SimpleGraph V) (S F : Finset V) (u v : V)
    (hcard : S.card + F.card < (S.filter (G.Adj u)).card + (S.filter (G.Adj v)).card) :
    ∃ w ∈ S \ F, G.Adj u w ∧ G.Adj v w := by
  let Su := S.filter (G.Adj u)
  let Sv := S.filter (G.Adj v)
  have hU : (Su ∪ Sv).card ≤ S.card :=
    Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have hI := Finset.card_union_add_card_inter Su Sv
  dsimp only [Su, Sv] at hI hU
  have hlt : F.card < (Su ∩ Sv).card := by dsimp only [Su, Sv]; omega
  have hne : ((Su ∩ Sv) \ F).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : Su ∩ Sv ⊆ F := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have := Finset.card_le_card hsub
    omega
  obtain ⟨w, hw⟩ := hne
  simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_filter, Su, Sv] at hw
  exact ⟨w, Finset.mem_sdiff.mpr ⟨hw.1.1.1, hw.2⟩, hw.1.1.2, hw.1.2.2⟩

/-- In a dense vertex set `C` where every `x ∈ C` misses at most `Δ` vertices of `C`
(meaning `C.card ≤ (C.filter (G.Adj x)).card + Δ + 1`), any two distinct `x, y ∈ C`
can be joined by a simple path of any length `k ≥ 2` whose internal vertices lie in `C \ Forb`
provided `2 * Δ + Forb.card + k + 2 < C.card`. -/
theorem exists_simple_path_in_core (G : SimpleGraph V) (C Forb : Finset V) (Δ : ℕ)
    (hdense : ∀ z ∈ C, C.card ≤ (C.filter (G.Adj z)).card + Δ + 1)
    {k : ℕ} (hk : 2 ≤ k)
    (hsize : 2 * Δ + Forb.card + k + 2 < C.card)
    {x y : V} (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y) :
    ∃ p : Fin (k + 1) → V,
      IsSimplePath G k x y p ∧
      ∀ i : Fin (k + 1), i ≠ 0 → i ≠ Fin.last k → p i ∈ C \ Forb := by
  induction k generalizing x Forb with
  | zero => omega
  | succ m ih =>
      by_cases hm : m = 1
      · subst hm
        -- Length 2: find a common neighbor of `x` and `y` in `C \ (Forb ∪ {x, y})`
        let F' := insert x (insert y Forb)
        have hF' : F'.card ≤ Forb.card + 2 := by
          calc
            F'.card ≤ (insert y Forb).card + 1 := Finset.card_insert_le _ _
            _ ≤ Forb.card + 1 + 1 := by linarith [Finset.card_insert_le y Forb]
            _ = Forb.card + 2 := by omega
        have hdx := hdense x hx
        have hdy := hdense y hy
        obtain ⟨w, hw, hxw, hyw⟩ := exists_common_neighbor_avoiding G C F' x y (by omega)
        rw [Finset.mem_sdiff] at hw
        have hwC : w ∈ C := hw.1
        have hwF' : w ∉ F' := hw.2
        have hwx : w ≠ x := fun h => hwF' (by simp [F', h])
        have hwy : w ≠ y := fun h => hwF' (by simp [F', h])
        have hwF : w ∉ Forb := fun h => hwF' (by simp [F', h])
        let p : Fin 3 → V := ![x, w, y]
        refine ⟨p, ⟨?_, rfl, rfl, ?_⟩, ?_⟩
        · intro i j hij
          fin_cases i <;> fin_cases j <;> simp [p] at hij ⊢
          · exact absurd hij.symm hwx
          · exact absurd hij hxy
          · exact absurd hij hwx
          · exact absurd hij hwy
          · exact absurd hij.symm hxy
          · exact absurd hij.symm hwy
        · intro i
          fin_cases i
          · exact hxw
          · exact hyw.symm
        · intro i hi0 hi2
          fin_cases i
          · exact absurd rfl hi0
          · exact Finset.mem_sdiff.mpr ⟨hwC, hwF⟩
          · exact absurd rfl hi2
      · -- Length `m + 1 ≥ 3`: pick a fresh neighbor `x'` of `x` in `C \ (Forb ∪ {x, y})`
        -- and apply the induction hypothesis from `x'` to `y` avoiding `insert x Forb`.
        have hm2 : 2 ≤ m := by omega
        let F' := insert x (insert y Forb)
        have hF' : F'.card ≤ Forb.card + 2 := by
          calc
            F'.card ≤ (insert y Forb).card + 1 := Finset.card_insert_le _ _
            _ ≤ Forb.card + 1 + 1 := by linarith [Finset.card_insert_le y Forb]
            _ = Forb.card + 2 := by omega
        have hdx := hdense x hx
        have hne : ((C.filter (G.Adj x)) \ F').Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hemp
          have hsub := Finset.sdiff_eq_empty_iff_subset.mp hemp
          have := Finset.card_le_card hsub
          omega
        obtain ⟨x', hx'⟩ := hne
        rw [Finset.mem_sdiff, Finset.mem_filter] at hx'
        have hx'C : x' ∈ C := hx'.1.1
        have hxx' : G.Adj x x' := hx'.1.2
        have hx'F' : x' ∉ F' := hx'.2
        have hx'x : x' ≠ x := fun h => hx'F' (by simp [F', h])
        have hx'y : x' ≠ y := fun h => hx'F' (by simp [F', h])
        have hx'F : x' ∉ Forb := fun h => hx'F' (by simp [F', h])
        let Forb' := insert x Forb
        have hForb' : Forb'.card ≤ Forb.card + 1 := Finset.card_insert_le _ _
        obtain ⟨q, ⟨hq_inj, hq0, hqlast, hqadj⟩, hqint⟩ :=
          ih Forb' hm2 (by omega) hx'C hx'y
        let p : Fin (m + 2) → V := Fin.cons x q
        refine ⟨p, ⟨?_, rfl, ?_, ?_⟩, ?_⟩
        · intro i j
          refine Fin.cases ?_ (fun i' => ?_) i
          · refine Fin.cases (fun _ => rfl) (fun j' hij' => ?_) j
            simp only [p, Fin.cons_zero, Fin.cons_succ] at hij'
            by_cases hj0 : j' = 0
            · subst hj0; rw [hq0] at hij'; exact absurd hij'.symm hx'x
            · by_cases hjl : j' = Fin.last m
              · subst hjl; rw [hqlast] at hij'; exact absurd hij' hxy
              · have hmem := hqint j' hj0 hjl
                rw [Finset.mem_sdiff] at hmem
                exact absurd (hij' ▸ Finset.mem_insert_self x Forb) hmem.2
          · refine Fin.cases (fun hij' => ?_) (fun j' hij' => ?_) j
            · simp only [p, Fin.cons_zero, Fin.cons_succ] at hij'
              by_cases hi0 : i' = 0
              · subst hi0; rw [hq0] at hij'; exact absurd hij' hx'x
              · by_cases hil : i' = Fin.last m
                · subst hil; rw [hqlast] at hij'; exact absurd hij'.symm hxy
                · have hmem := hqint i' hi0 hil
                  rw [Finset.mem_sdiff] at hmem
                  exact absurd (hij' ▸ Finset.mem_insert_self x Forb) hmem.2
            · simp only [p, Fin.cons_succ] at hij'
              exact congrArg Fin.succ (hq_inj hij')
        · change q (Fin.last m) = y; exact hqlast
        · intro i
          refine Fin.cases ?_ (fun i' => ?_) i
          · simpa [p, hq0] using hxx'
          · simpa [p] using hqadj i'
        · intro i
          refine Fin.cases (fun h _ => absurd rfl h) (fun i' _ hil' => ?_) i
          simp only [p, Fin.cons_succ]
          by_cases hi'0 : i' = 0
          · subst hi'0; rw [hq0]; exact Finset.mem_sdiff.mpr ⟨hx'C, hx'F⟩
          · have hi'l : i' ≠ Fin.last m := fun h => hil' (by subst h; rfl)
            have hmem := hqint i' hi'0 hi'l
            rw [Finset.mem_sdiff] at hmem ⊢
            exact ⟨hmem.1, fun h => hmem.2 (Finset.mem_insert_of_mem h)⟩

/-- Gluing two internally vertex-disjoint simple paths (of lengths `L₁ ≥ 1` from `a` to `b` and
`L₂ ≥ 1` from `b` to `a`, with `L₁ + L₂ = ℓ ≥ 3`) produces a simple `ℓ`-cycle containing every
edge of both paths. -/
theorem isSimpleCycle_of_two_paths {G : SimpleGraph V} {L₁ L₂ ℓ : ℕ}
    (hL₁ : 1 ≤ L₁) (hL₂ : 1 ≤ L₂) (hsum : L₁ + L₂ = ℓ) (hℓ : 3 ≤ ℓ)
    {a b : V} (_hab : a ≠ b)
    {p₁ : Fin (L₁ + 1) → V} (hp₁ : IsSimplePath G L₁ a b p₁)
    {p₂ : Fin (L₂ + 1) → V} (hp₂ : IsSimplePath G L₂ b a p₂)
    (hdisj : ∀ (i : Fin (L₁ + 1)) (j : Fin (L₂ + 1)),
      i ≠ 0 → i ≠ Fin.last L₁ → j ≠ 0 → j ≠ Fin.last L₂ → p₁ i ≠ p₂ j) :
    ∃ c : Fin ℓ → V, IsSimpleCycle G ℓ c ∧
      (∀ i : Fin L₁, ∃ k : Fin ℓ, cycleEdge c k = s(p₁ i.castSucc, p₁ i.succ)) ∧
      (∀ j : Fin L₂, ∃ k : Fin ℓ, cycleEdge c k = s(p₂ j.castSucc, p₂ j.succ)) := by
  let c : Fin ℓ → V := fun k =>
    if h : k.val < L₁ then p₁ ⟨k.val, by omega⟩
    else p₂ ⟨k.val - L₁, by omega⟩
  have hc_inj : Function.Injective c := by
    intro k₁ k₂ heq
    by_cases h1 : k₁.val < L₁ <;> by_cases h2 : k₂.val < L₁
    · simp only [c, dite_eq_left h1, dite_eq_left h2] at heq
      have hidx : (⟨k₁.val, by omega⟩ : Fin (L₁ + 1)) = ⟨k₂.val, by omega⟩ := hp₁.1 heq
      exact Fin.ext (by simpa using congrArg Fin.val hidx)
    · simp only [c, dite_eq_left h1, dite_eq_right h2] at heq
      by_cases hk1 : k₁.val = 0
      · have h0 : (⟨k₁.val, by omega⟩ : Fin (L₁ + 1)) = 0 := Fin.ext (by dsimp; omega)
        rw [h0, hp₁.2.1] at heq
        have hjlast : (⟨k₂.val - L₁, by omega⟩ : Fin (L₂ + 1)) = Fin.last L₂ :=
          hp₂.1 (heq.symm.trans hp₂.2.2.1.symm)
        have : k₂.val - L₁ = L₂ := by simpa using congrArg Fin.val hjlast
        omega
      · by_cases hk2 : k₂.val = L₁
        · have h0 : (⟨k₂.val - L₁, by omega⟩ : Fin (L₂ + 1)) = 0 := Fin.ext (by dsimp; omega)
          rw [h0, hp₂.2.1] at heq
          have hilast : (⟨k₁.val, by omega⟩ : Fin (L₁ + 1)) = Fin.last L₁ :=
            hp₁.1 (heq.trans hp₁.2.2.1.symm)
          have : k₁.val = L₁ := by simpa using congrArg Fin.val hilast
          omega
        · exfalso
          exact hdisj ⟨k₁.val, by omega⟩ ⟨k₂.val - L₁, by omega⟩
            (fun h => hk1 (by simpa using congrArg Fin.val h))
            (fun h => by have := congrArg Fin.val h; simp at this; omega)
            (fun h => by have := congrArg Fin.val h; simp at this; omega)
            (fun h => by have := congrArg Fin.val h; simp at this; omega)
            heq
    · simp only [c, dite_eq_right h1, dite_eq_left h2] at heq
      by_cases hk2 : k₂.val = 0
      · have h0 : (⟨k₂.val, by omega⟩ : Fin (L₁ + 1)) = 0 := Fin.ext (by dsimp; omega)
        rw [h0, hp₁.2.1] at heq
        have hjlast : (⟨k₁.val - L₁, by omega⟩ : Fin (L₂ + 1)) = Fin.last L₂ :=
          hp₂.1 (heq.trans hp₂.2.2.1.symm)
        have : k₁.val - L₁ = L₂ := by simpa using congrArg Fin.val hjlast
        omega
      · by_cases hk1 : k₁.val = L₁
        · have h0 : (⟨k₁.val - L₁, by omega⟩ : Fin (L₂ + 1)) = 0 := Fin.ext (by dsimp; omega)
          rw [h0, hp₂.2.1] at heq
          have hilast : (⟨k₂.val, by omega⟩ : Fin (L₁ + 1)) = Fin.last L₁ :=
            hp₁.1 (heq.symm.trans hp₁.2.2.1.symm)
          have : k₂.val = L₁ := by simpa using congrArg Fin.val hilast
          omega
        · exfalso
          exact hdisj ⟨k₂.val, by omega⟩ ⟨k₁.val - L₁, by omega⟩
            (fun h => hk2 (by simpa using congrArg Fin.val h))
            (fun h => by have := congrArg Fin.val h; simp at this; omega)
            (fun h => by have := congrArg Fin.val h; simp at this; omega)
            (fun h => by have := congrArg Fin.val h; simp at this; omega)
            heq.symm
    · simp only [c, dite_eq_right h1, dite_eq_right h2] at heq
      have hidx : (⟨k₁.val - L₁, by omega⟩ : Fin (L₂ + 1)) = ⟨k₂.val - L₁, by omega⟩ := hp₂.1 heq
      have hval : k₁.val - L₁ = k₂.val - L₁ := congrArg Fin.val hidx
      exact Fin.ext (by omega)
  have hc_step1 : ∀ i : Fin L₁,
      c ⟨i.val, by omega⟩ = p₁ i.castSucc ∧
      c (finNext ⟨i.val, by omega⟩) = p₁ i.succ := by
    intro i
    constructor
    · simp only [c, dite_eq_left i.isLt]
      rfl
    · have hnext_val : (finNext (⟨i.val, by omega⟩ : Fin ℓ)).val = i.val + 1 := by
        simp only [finNext]
        exact Nat.mod_eq_of_lt (by omega)
      by_cases hlt : i.val + 1 < L₁
      · have hpos : (finNext (⟨i.val, by omega⟩ : Fin ℓ)).val < L₁ := by omega
        simp only [c, dite_eq_left hpos]
        congr 1; exact Fin.ext (by simpa using hnext_val)
      · have heq : i.val + 1 = L₁ := by omega
        have hneg : ¬ (finNext (⟨i.val, by omega⟩ : Fin ℓ)).val < L₁ := by omega
        simp only [c, dite_eq_right hneg]
        have h0 : (⟨(finNext (⟨i.val, by omega⟩ : Fin ℓ)).val - L₁, by omega⟩ : Fin (L₂ + 1)) = 0 :=
          Fin.ext (by dsimp; omega)
        have hlast : i.succ = Fin.last L₁ := Fin.ext (by simpa using heq)
        rw [h0, hlast, hp₂.2.1, hp₁.2.2.1]
  have hc_step2 : ∀ j : Fin L₂,
      c ⟨L₁ + j.val, by omega⟩ = p₂ j.castSucc ∧
      c (finNext ⟨L₁ + j.val, by omega⟩) = p₂ j.succ := by
    intro j
    constructor
    · have hneg : ¬ L₁ + j.val < L₁ := by omega
      simp only [c, dite_eq_right hneg]
      congr 1; exact Fin.ext (by dsimp; omega)
    · by_cases hlt : j.val + 1 < L₂
      · have hnext_val : (finNext (⟨L₁ + j.val, by omega⟩ : Fin ℓ)).val = L₁ + j.val + 1 := by
          simp only [finNext]
          exact Nat.mod_eq_of_lt (by omega)
        have hneg : ¬ (finNext (⟨L₁ + j.val, by omega⟩ : Fin ℓ)).val < L₁ := by omega
        simp only [c, dite_eq_right hneg]
        congr 1; exact Fin.ext (by dsimp; omega)
      · have heq : j.val + 1 = L₂ := by omega
        have hnext_val : (finNext (⟨L₁ + j.val, by omega⟩ : Fin ℓ)).val = 0 := by
          simp only [finNext]
          rw [show L₁ + j.val + 1 = ℓ by omega, Nat.mod_self]
        have hpos : (finNext (⟨L₁ + j.val, by omega⟩ : Fin ℓ)).val < L₁ := by omega
        simp only [c, dite_eq_left hpos]
        have h0 : (⟨(finNext (⟨L₁ + j.val, by omega⟩ : Fin ℓ)).val, by omega⟩ : Fin (L₁ + 1)) = 0 :=
          Fin.ext (by dsimp; exact hnext_val)
        have hlast : j.succ = Fin.last L₂ := Fin.ext (by simpa using heq)
        rw [h0, hlast, hp₁.2.1, hp₂.2.2.1]
  refine ⟨c, ⟨hℓ, hc_inj, ?_⟩, ?_, ?_⟩
  · intro k
    by_cases hk : k.val < L₁
    · let i : Fin L₁ := ⟨k.val, hk⟩
      have hk_eq : k = ⟨i.val, by omega⟩ := Fin.ext rfl
      rw [hk_eq, (hc_step1 i).1, (hc_step1 i).2]
      exact hp₁.2.2.2 i
    · let j : Fin L₂ := ⟨k.val - L₁, by omega⟩
      have hk_eq : k = ⟨L₁ + j.val, by omega⟩ := Fin.ext (by simp [j]; omega)
      rw [hk_eq, (hc_step2 j).1, (hc_step2 j).2]
      exact hp₂.2.2.2 j
  · intro i
    exact ⟨⟨i.val, by omega⟩, by simp only [cycleEdge, (hc_step1 i).1, (hc_step1 i).2]⟩
  · intro j
    exact ⟨⟨L₁ + j.val, by omega⟩, by simp only [cycleEdge, (hc_step2 j).1, (hc_step2 j).2]⟩

/-- Two adjacent edges `s(u, v)` and `s(v, w)` (`u ≠ w`) are `ℓ`-compatible whenever there is a
simple path of length `ℓ - 2` from `w` to `u` avoiding `v` (`ℓ ≥ 3`). -/
theorem compatible_of_adjacent_edges_path {G : SimpleGraph V} {ℓ : ℕ} (hℓ : 3 ≤ ℓ)
    {u v w : V} (huv : G.Adj u v) (hvw : G.Adj v w) (huw : u ≠ w)
    {p : Fin (ℓ - 2 + 1) → V} (hp : IsSimplePath G (ℓ - 2) w u p)
    (hv_avoid : ∀ j : Fin (ℓ - 2 + 1), p j ≠ v) :
    Compatible G ℓ s(u, v) s(v, w) := by
  let p₁ : Fin 3 → V := ![u, v, w]
  have hp₁ : IsSimplePath G 2 u w p₁ := by
    refine ⟨?_, rfl, rfl, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp [p₁] at hij ⊢
      · exact absurd hij huv.ne
      · exact absurd hij huw
      · exact absurd hij.symm huv.ne
      · exact absurd hij hvw.ne
      · exact absurd hij.symm huw
      · exact absurd hij.symm hvw.ne
    · intro i
      fin_cases i
      · exact huv
      · exact hvw
  have hdisj : ∀ (i : Fin 3) (j : Fin (ℓ - 2 + 1)),
      i ≠ 0 → i ≠ Fin.last 2 → j ≠ 0 → j ≠ Fin.last (ℓ - 2) → p₁ i ≠ p j := by
    intro i j hi0 hi2 _ _
    fin_cases i
    · exact absurd rfl hi0
    · exact (hv_avoid j).symm
    · exact absurd rfl hi2
  obtain ⟨c, hc, h1, _⟩ := isSimpleCycle_of_two_paths (L₁ := 2) (L₂ := ℓ - 2)
    (by omega) (by omega) (by omega) hℓ huw hp₁ hp hdisj
  have he1 : s(p₁ (0 : Fin 2).castSucc, p₁ (0 : Fin 2).succ) = s(u, v) := rfl
  have he2 : s(p₁ (1 : Fin 2).castSucc, p₁ (1 : Fin 2).succ) = s(v, w) := rfl
  obtain ⟨k₁, hk₁⟩ := h1 0
  obtain ⟨k₂, hk₂⟩ := h1 1
  exact ⟨c, hc, ⟨k₁, hk₁.trans he1⟩, ⟨k₂, hk₂.trans he2⟩⟩

/-- Prepending a single edge `a - b` to a simple path from `b` to `c` avoiding `a`. -/
lemma isSimplePath_cons {G : SimpleGraph V} {k : ℕ} {a b c : V}
    (hab : G.Adj a b) {p : Fin (k + 1) → V} (hp : IsSimplePath G k b c p)
    (ha_avoid : ∀ i : Fin (k + 1), p i ≠ a) :
    IsSimplePath G (k + 1) a c (Fin.cons a p) := by
  refine ⟨?_, rfl, ?_, ?_⟩
  · intro i j
    refine Fin.cases ?_ (fun i' => ?_) i
    · refine Fin.cases (fun _ => rfl) (fun j' hij' => ?_) j
      simp only [Fin.cons_zero, Fin.cons_succ] at hij'
      exact absurd hij'.symm (ha_avoid j')
    · refine Fin.cases (fun hij' => ?_) (fun j' hij' => ?_) j
      · simp only [Fin.cons_zero, Fin.cons_succ] at hij'
        exact absurd hij' (ha_avoid i')
      · simp only [Fin.cons_succ] at hij'
        exact congrArg Fin.succ (hp.1 hij')
  · change p (Fin.last k) = c; exact hp.2.2.1
  · intro i
    refine Fin.cases ?_ (fun i' => ?_) i
    · simpa [hp.2.1] using hab
    · simpa using hp.2.2.2 i'

/-- Two vertex-disjoint edges `s(u₁, v₁)` and `s(u₂, v₂)` are `ℓ`-compatible whenever
`v₁` connects to `u₂` by a simple path `p₁` of length `L₁ ≥ 1` avoiding `{u₁, v₂}`,
and `v₂` connects to `u₁` by a simple path `p₂` of length `L₂ ≥ 1` avoiding `{v₁, u₂}`
and all internal vertices of `p₁`, with `L₁ + L₂ + 2 = ℓ`. -/
theorem compatible_of_disjoint_edges_paths {G : SimpleGraph V} {L₁ L₂ ℓ : ℕ}
    (hL₁ : 1 ≤ L₁) (hL₂ : 1 ≤ L₂) (hsum : L₁ + L₂ + 2 = ℓ)
    {u₁ v₁ u₂ v₂ : V}
    (he₁ : G.Adj u₁ v₁) (he₂ : G.Adj u₂ v₂)
    (hu₁u₂ : u₁ ≠ u₂)
    {p₁ : Fin (L₁ + 1) → V} (hp₁ : IsSimplePath G L₁ v₁ u₂ p₁)
    (hp₁_u₁ : ∀ i, p₁ i ≠ u₁)
    {p₂ : Fin (L₂ + 1) → V} (hp₂ : IsSimplePath G L₂ v₂ u₁ p₂)
    (hp₂_u₂ : ∀ j, p₂ j ≠ u₂)
    (hdisj : ∀ (i : Fin (L₁ + 1)) (j : Fin (L₂ + 1)), p₁ i ≠ p₂ j) :
    Compatible G ℓ s(u₁, v₁) s(u₂, v₂) := by
  let q₁ : Fin (L₁ + 2) → V := Fin.cons u₁ p₁
  let q₂ : Fin (L₂ + 2) → V := Fin.cons u₂ p₂
  have hq₁ : IsSimplePath G (L₁ + 1) u₁ u₂ q₁ := isSimplePath_cons he₁ hp₁ hp₁_u₁
  have hq₂ : IsSimplePath G (L₂ + 1) u₂ u₁ q₂ := isSimplePath_cons he₂ hp₂ hp₂_u₂
  have hq_disj : ∀ (i : Fin (L₁ + 2)) (j : Fin (L₂ + 2)),
      i ≠ 0 → i ≠ Fin.last (L₁ + 1) → j ≠ 0 → j ≠ Fin.last (L₂ + 1) → q₁ i ≠ q₂ j := by
    intro i j
    refine Fin.cases (fun h _ _ _ => absurd rfl h) (fun i' _ _ => ?_) i
    refine Fin.cases (fun h _ => absurd rfl h) (fun j' _ _ => ?_) j
    exact hdisj i' j'
  have h3 : 3 ≤ ℓ := by omega
  obtain ⟨c, hc, h1, h2⟩ := isSimpleCycle_of_two_paths (L₁ := L₁ + 1) (L₂ := L₂ + 1)
    (by omega) (by omega) (by omega) h3 hu₁u₂ hq₁ hq₂ hq_disj
  have he1_eq : s(q₁ (0 : Fin (L₁ + 1)).castSucc, q₁ (0 : Fin (L₁ + 1)).succ) = s(u₁, v₁) := by
    simp [q₁, hp₁.2.1]
  have he2_eq : s(q₂ (0 : Fin (L₂ + 1)).castSucc, q₂ (0 : Fin (L₂ + 1)).succ) = s(u₂, v₂) := by
    simp [q₂, hp₂.2.1]
  have ⟨k₁, hk₁⟩ := h1 0
  have ⟨k₂, hk₂⟩ := h2 0
  exact ⟨c, hc, ⟨k₁, hk₁.trans he1_eq⟩, ⟨k₂, hk₂.trans he2_eq⟩⟩

end PathBuilders

end RainbowSevenCycle
