import Conjectures.MubayiInitialInterval.Reader

/-!
# The fixed list of components

The list has `Q = (153 * 10^6 + 31) * 2^16 + 1` entries: many copies of each control, copies of the
two tree components, and one root component. For coefficients within `10^{-4}` of one the maximum
of the weighted sum is an explicit function of the coefficients and of the root coefficient of
the word.
-/

set_option linter.unusedSectionVars false

open Finset
open Erdos1075UniformityFour (Pg)

namespace MubayiInitialInterval

def N1 : ℕ := 10 ^ 6 * 2 ^ 16
def N2 : ℕ := 30 * 2 ^ 16
def N3 : ℕ := 2 ^ 16

/-- Labels of the list entries. -/
abbrev JJ := ((Lab × Fin 3) × Fin N1) ⊕ (Fin N2 ⊕ (Fin N3 ⊕ Unit))

/-- The length of the list. -/
def QQ : ℕ := (153 * 10 ^ 6 + 31) * 2 ^ 16 + 1

theorem card_JJ : Fintype.card JJ = QQ := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  norm_num [N1, N2, N3, QQ]

/-- The leaf count of the path vertex `i`; the last path vertex has none. -/
def dg (p : List ℕ) (i : ℕ) : ℕ := p.getD i 0

/-- The list of 3-graphs of a word. -/
def DL (p : List ℕ) : JJ → Finset (Finset (Fin 3 × Idx p.length))
  | .inl ((l, τ), _) => HG (fm l) τ
  | .inr (.inl _) => tri SM
  | .inr (.inr (.inl _)) => tri (ST (par (dg p)))
  | .inr (.inr (.inr _)) => tri (SR0 (nd 0))

theorem DL_unif (p : List ℕ) (j : JJ) : Unif 3 (DL p j) := by
  rcases j with ⟨⟨l, τ⟩, i⟩ | i | i | i
  · exact pivotG_unif (okH _ _)
  all_goals exact tri_unif _

theorem DL_le (p : List ℕ) (j : JJ) {y : Fin 3 × Idx p.length → ℝ} (hy : ∀ v, 0 ≤ y v) :
    Pg (DL p j) y ≤ ((∑ v, y v) / 3) ^ 3 := by
  rcases j with ⟨⟨l, τ⟩, i⟩ | i | i | i
  · exact HG_le _ _ hy
  all_goals exact tri_le _ hy

/-! ## Aggregated coefficients -/

def muC (θ : JJ → ℝ) (l : Lab) (τ : Fin 3) : ℝ := ∑ i : Fin N1, θ (.inl ((l, τ), i))
def gaC (θ : JJ → ℝ) : ℝ := ∑ i : Fin N2, θ (.inr (.inl i))
def nuC (θ : JJ → ℝ) : ℝ := ∑ i : Fin N3, θ (.inr (.inr (.inl i)))
def beC (θ : JJ → ℝ) : ℝ := θ (.inr (.inr (.inr ())))

theorem sum_JJ (F : JJ → ℝ) : ∑ j, F j = (∑ l, ∑ τ, ∑ i, F (.inl ((l, τ), i)))
    + ∑ i, F (.inr (.inl i)) + ∑ i, F (.inr (.inr (.inl i))) + F (.inr (.inr (.inr ()))) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Fintype.sum_prod_type]
  simp only [univ_unique, sum_singleton]
  ring

theorem sum_coef (θ : JJ → ℝ) :
    ∑ j, θ j = (∑ l, ∑ τ, muC θ l τ) + gaC θ + nuC θ + beC θ := sum_JJ θ

theorem sum_DL (p : List ℕ) (θ : JJ → ℝ) (y : Fin 3 × Idx p.length → ℝ) :
    ∑ j, θ j * Pg (DL p j) y
      = (∑ l, ∑ τ, muC θ l τ * Hval (fm l) τ fun τ i => y (τ, i))
        + Npol (dg p) (gaC θ) (nuC θ) (beC θ) fun τ i => y (τ, i) := by
  rw [sum_JJ]
  simp only [DL, Pg_HG, Pg_SM, Pg_ST _ (par_asymm (dg p)), Pg_SR0, ← sum_mul]
  unfold Npol muC gaC nuC beC
  ring

/-- The coefficient box. -/
def Box (θ : JJ → ℝ) : Prop := ∀ j, |θ j - 1| ≤ 1 / 10 ^ 4

/-- The ratio which enters the recursion. -/
noncomputable def sC (θ : JJ → ℝ) : ℝ := gaC θ / (3 * nuC θ)

/-- The explicit maximum of the weighted sum for root coefficient `e`. -/
noncomputable def Bf (θ : JJ → ℝ) (e : ℝ) : ℝ :=
  (∑ j, θ j) - nuC θ - beC θ + rootT (nuC θ) (beC θ) e

theorem sum_near {m : ℕ} {f : Fin m → ℝ} {δ : ℝ} (hf : ∀ i, |f i - 1| ≤ δ) :
    m * (1 - δ) ≤ ∑ i, f i ∧ ∑ i, f i ≤ m * (1 + δ) := by
  constructor
  · calc (m:ℝ) * (1 - δ) = ∑ _i : Fin m, (1 - δ) := by simp [mul_sub]
      _ ≤ _ := sum_le_sum fun i _ => by have := (abs_le.1 (hf i)).1; linarith
  · calc ∑ i, f i ≤ ∑ _i : Fin m, (1 + δ) :=
          sum_le_sum fun i _ => by have := (abs_le.1 (hf i)).2; linarith
      _ = _ := by simp [mul_add]

/-- The coefficient conditions of Li and Liu's theorem hold throughout the box. -/
theorem box_facts {θ : JJ → ℝ} (hθ : Box θ) :
    0 < nuC θ ∧ 0 < beC θ ∧ SR (sC θ) ∧ gaC θ = 3 * nuC θ * sC θ ∧
      (∀ l τ, 2500 * (100 * nuC θ + beC θ) ≤ muC θ l τ) ∧
      1750 * beC θ / (9 * nuC θ) < 1 ∧ nuC θ ≤ 2 ^ 17 ∧ beC θ ≤ 2 := by
  have h1 := fun l τ => sum_near (f := fun i : Fin N1 => θ (.inl ((l, τ), i))) fun i => hθ _
  have h2 := sum_near (f := fun i : Fin N2 => θ (.inr (.inl i))) fun i => hθ _
  have h3 := sum_near (f := fun i : Fin N3 => θ (.inr (.inr (.inl i)))) fun i => hθ _
  have h4 := abs_le.1 (hθ (.inr (.inr (.inr ()))))
  change (∀ l τ, _ ≤ muC θ l τ ∧ muC θ l τ ≤ _) at h1
  change _ ≤ gaC θ ∧ gaC θ ≤ _ at h2
  change _ ≤ nuC θ ∧ nuC θ ≤ _ at h3
  change _ ≤ beC θ - 1 ∧ beC θ - 1 ≤ _ at h4
  have c1 : (N1 : ℝ) = 65536000000 := by norm_num [N1]
  have c2 : (N2 : ℝ) = 1966080 := by norm_num [N2]
  have c3 : (N3 : ℝ) = 65536 := by norm_num [N3]
  rw [c1] at h1
  rw [c2] at h2
  rw [c3] at h3
  norm_num at h2 h3 h4
  have hν : 0 < nuC θ := by linarith
  refine ⟨hν, by linarith, ⟨?_, ?_⟩, ?_, fun l τ => ?_, ?_, by linarith, by linarith⟩
  · unfold sC; rw [le_div_iff₀ (by positivity)]; linarith
  · unfold sC; rw [div_le_iff₀ (by positivity)]; linarith
  · unfold sC; field_simp
  · have := (h1 l τ).1
    norm_num at this
    linarith
  · rw [div_lt_one (by positivity)]; linarith

theorem getD_lt {p : List ℕ} {i : ℕ} (h : i < p.length) : p.getD i 0 = p[i] := by simp [h]

theorem dg_rec {p : List ℕ} (hp : Digits p) {s : ℝ} (hs : SR s) :
    EffRec p.length (dg p) s fun i => eff (p.drop i) s s where
  last := by simp [eff]
  dlast := by simp [dg]
  le := fun i => by
    unfold dg
    rcases lt_or_ge i p.length with h | h
    · rw [getD_lt h]; exact (hp _ (List.getElem_mem h)).2
    · simp [h]
  step := fun i => by
    have h : i.val < p.length := i.isLt
    simp only [Fin.val_castSucc, Fin.val_succ]
    rw [List.drop_eq_getElem_cons h, eff, dg, getD_lt h]
  er := fun i => eff_ER hs hs.er fun x hx => hp x (List.mem_of_mem_drop hx)
  sr := hs

theorem Bf_eq (θ : JJ → ℝ) (e : ℝ) :
    Bf θ e = (∑ l, ∑ τ, muC θ l τ) + gaC θ + rootT (nuC θ) (beC θ) e := by
  unfold Bf; rw [sum_coef]; ring

/-- **Maximum formula, upper bound**, in homogeneous form. -/
theorem list_upper {p : List ℕ} (hp : Digits p) {θ : JJ → ℝ} (hθ : Box θ)
    {y : Fin 3 × Idx p.length → ℝ} (hy : ∀ v, 0 ≤ y v) :
    ∑ j, θ j * Pg (DL p j) y ≤ Bf θ (eff p (sC θ) (sC θ)) * ((∑ v, y v) / 3) ^ 3 := by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := box_facts hθ
  rcases (sum_nonneg fun v (_ : v ∈ univ) => hy v).eq_or_lt with h0 | h0
  · have : ∀ j, Pg (DL p j) y = 0 := fun j => by
      have := DL_le p j hy
      rw [← h0] at this; norm_num at this
      exact le_antisymm this (Pg_nonneg _ hy)
    simp [this, ← h0]
  · set t := (∑ v, y v) / 3 with ht
    have ht0 : 0 < t := by positivity
    have e1 : y = fun v => t * (y v / t) := by funext v; field_simp
    have hz : ∀ v, 0 ≤ y v / t := fun v => div_nonneg (hy v) ht0.le
    have h6 := reader_upper (X := fun τ i => y (τ, i) / t) (dg_rec hp h3) (fun τ i => hz _) (by
      have := sum_y fun v => y v / t
      rw [← sum_div, ht] at this
      rw [Fin.sum_univ_three, ← this]; field_simp) h1 h2 h4 h5 le_rfl
    rw [← sum_DL p θ fun v => y v / t] at h6
    rw [Bf_eq]
    have e2 : ∑ j, θ j * Pg (DL p j) y = t ^ 3 * ∑ j, θ j * Pg (DL p j) fun v => y v / t := by
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      conv_lhs => rw [e1, Pg_smul (DL_unif p j)]
      ring
    rw [e2, mul_comm]
    exact mul_le_mul_of_nonneg_right h6 (by positivity)

/-- **Maximum formula, attainment.** -/
theorem list_attain {p : List ℕ} (hp : Digits p) {θ : JJ → ℝ} (hθ : Box θ) :
    ∃ y : Fin 3 × Idx p.length → ℝ, (∀ v, 0 ≤ y v) ∧ ∑ v, y v = 3 ∧
      ∑ j, θ j * Pg (DL p j) y = Bf θ (eff p (sC θ) (sC θ)) := by
  obtain ⟨h1, h2, h3, h4, -, h6, -⟩ := box_facts hθ
  obtain ⟨X, hX, hs, he⟩ := reader_attain (μ := muC θ) (dg_rec hp h3) h1 h2 h4 h6
  refine ⟨fun v => X v.1 v.2, fun v => hX _ _, ?_, ?_⟩
  · rw [sum_y, ← hs, Fin.sum_univ_three]
  · rw [sum_DL, Bf_eq]; exact he

end MubayiInitialInterval
