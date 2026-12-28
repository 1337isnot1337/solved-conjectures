import Conjectures.FullStarMatching.Vertex
import Conjectures.FullStarMatching.Clone
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The linear coefficient

The optimization (4): a letter for every ordered pair of centers, the graphs `R_v` of (3), and the
largest value `rho s q` of the linear program over distributions on words with uniform marginals.
-/

namespace FullStarMatching

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

/-- Words: a part for every center. -/
abbrev Word (s q : ℕ) := Fin s → Fin q

/-- The graph `R_v` of (3). -/
def wordGraph {s q : ℕ} (b : Fin s → Fin s → Fin q) (v : Word s q) : SimpleGraph (Fin s) where
  Adj a c := a ≠ c ∧ v a ≠ b a c ∧ v c ≠ b c a
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- `g_v`: the largest number of edges in a `K_q`-free subgraph of `R_v`. -/
noncomputable def gVal {s q : ℕ} (b : Fin s → Fin s → Fin q) (v : Word s q) : ℕ :=
  ((univ : Finset (SimpleGraph (Fin s))).filter
    fun T => T ≤ wordGraph b v ∧ T.CliqueFree q).sup ne

/-- Distributions on words with uniform marginals. -/
def IsDist {s q : ℕ} (p : Word s q → ℝ) : Prop :=
  (∀ v, 0 ≤ p v) ∧ ∀ a j, ∑ v ∈ univ.filter (fun v => v a = j), p v = 1 / q

/-- `ρ`: the largest optimum of (4) over all choices of letters. -/
noncomputable def rho (s q : ℕ) : ℝ :=
  sSup {r | ∃ (b : Fin s → Fin s → Fin q) (p : Word s q → ℝ),
    IsDist p ∧ r = ∑ v, p v * gVal b v}

variable {s q : ℕ}

/-- The graph `T` may be used at the word `v`. -/
def Allowed (b : Fin s → Fin s → Fin q) (v : Word s q) (T : SimpleGraph (Fin s)) : Prop :=
  T ≤ wordGraph b v ∧ T.CliqueFree q

theorem ne_le_gVal {b : Fin s → Fin s → Fin q} {v : Word s q} {T : SimpleGraph (Fin s)}
    (h : Allowed b v T) : ne T ≤ gVal b v :=
  le_sup (f := ne) (mem_filter.2 ⟨mem_univ _, h⟩)

theorem allowed_bot (hq : 2 ≤ q) (b : Fin s → Fin s → Fin q) (v : Word s q) : Allowed b v ⊥ :=
  ⟨bot_le, SimpleGraph.cliqueFree_bot hq⟩

theorem exists_gVal (hq : 2 ≤ q) (b : Fin s → Fin s → Fin q) (v : Word s q) :
    ∃ T, Allowed b v T ∧ ne T = gVal b v := by
  obtain ⟨T, hT, h⟩ := exists_mem_eq_sup ((univ : Finset (SimpleGraph (Fin s))).filter
    fun T => T ≤ wordGraph b v ∧ T.CliqueFree q)
    ⟨⊥, mem_filter.2 ⟨mem_univ _, allowed_bot hq b v⟩⟩ ne
  exact ⟨T, (mem_filter.1 hT).2, h.symm⟩

theorem gVal_le_half (hq : 2 ≤ q) (b : Fin s → Fin s → Fin q) (v : Word s q) :
    (gVal b v : ℝ) ≤ s * (s - 1) / 2 := by
  obtain ⟨T, -, h⟩ := exists_gVal hq b v
  rw [← h]; exact ne_le_half T

theorem sum_dist (hs : 1 ≤ s) (hq : 1 ≤ q) {p : Word s q → ℝ} (hp : IsDist p) : ∑ v, p v = 1 := by
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := fun v : Word s q => v ⟨0, hs⟩)
    (fun _ _ => mem_univ _)]
  rw [sum_congr rfl fun j _ => hp.2 ⟨0, hs⟩ j]
  simp [hq0]

theorem dist_value_le (hs : 1 ≤ s) (hq : 2 ≤ q) {p : Word s q → ℝ} (hp : IsDist p)
    (f : Word s q → ℝ) {M : ℝ} (hf : ∀ v, f v ≤ M) : ∑ v, p v * f v ≤ M := by
  calc ∑ v, p v * f v ≤ ∑ v, p v * M := sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hf v) (hp.1 v)
    _ = M := by rw [← sum_mul, sum_dist hs (by omega) hp, one_mul]

theorem rho_bdd (hs : 1 ≤ s) (hq : 2 ≤ q) : BddAbove {r | ∃ (b : Fin s → Fin s → Fin q)
    (p : Word s q → ℝ), IsDist p ∧ r = ∑ v, p v * gVal b v} := by
  refine ⟨s * (s - 1) / 2, ?_⟩
  rintro r ⟨b, p, hp, rfl⟩
  exact dist_value_le hs hq hp _ fun v => gVal_le_half hq b v

theorem le_rho (hs : 1 ≤ s) (hq : 2 ≤ q) (b : Fin s → Fin s → Fin q) {p : Word s q → ℝ}
    (hp : IsDist p) : ∑ v, p v * gVal b v ≤ rho s q :=
  le_csSup (rho_bdd hs hq) ⟨b, p, hp, rfl⟩

/-- The uniform distribution on constant words. -/
theorem exists_dist (hq : 2 ≤ q) : ∃ p : Word s q → ℝ, IsDist p := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · exact ⟨0, fun _ => le_rfl, fun a => a.elim0⟩
  refine ⟨fun v => ∑ j : Fin q, if v = fun _ => j then 1 / (q : ℝ) else 0, fun v => ?_, ?_⟩
  · exact sum_nonneg fun j _ => by split_ifs <;> positivity
  · intro a j
    rw [sum_comm, sum_eq_single j]
    · rw [sum_ite_eq' ]; simp
    · intro i _ hij
      refine sum_eq_zero fun v hv => ite_eq_right ?_
      rintro rfl
      exact hij (mem_filter.1 hv).2
    · simp

theorem rho_nonneg (hs : 1 ≤ s) (hq : 2 ≤ q) : 0 ≤ rho s q := by
  obtain ⟨p, hp⟩ := exists_dist (s := s) hq
  refine le_trans ?_ (le_rho hs hq (fun _ _ => ⟨0, by omega⟩) hp)
  exact sum_nonneg fun v _ => mul_nonneg (hp.1 v) (Nat.cast_nonneg _)

theorem rho_le {M : ℝ} (hq : 2 ≤ q) (h : ∀ (b : Fin s → Fin s → Fin q) (p : Word s q → ℝ),
    IsDist p → ∑ v, p v * gVal b v ≤ M) : rho s q ≤ M := by
  obtain ⟨p, hp⟩ := exists_dist (s := s) hq
  refine csSup_le ⟨_, fun _ _ => ⟨0, by omega⟩, p, hp, rfl⟩ ?_
  rintro r ⟨b, p, hp, rfl⟩
  exact h b p hp

/-- First half of (5). -/
theorem rho_le_turan (hs : 1 ≤ s) (hq : 2 ≤ q) :
    rho s q ≤ SimpleGraph.turanNumber s (q - 1) := by
  refine rho_le hq fun b p hp => dist_value_le hs hq hp _ fun v => ?_
  obtain ⟨T, hT, h⟩ := exists_gVal hq b v
  have h2 : T.CliqueFree (q - 1 + 1) := by rw [Nat.sub_add_cancel (by omega)]; exact hT.2
  have := ne_le_turan h2
  rw [Fintype.card_fin] at this
  rw [← h]; exact_mod_cast this

theorem sum_dist_ne (hs : 1 ≤ s) (hq : 1 ≤ q) {p : Word s q → ℝ} (hp : IsDist p) (a : Fin s)
    (j : Fin q) : ∑ v, p v * (if v a ≠ j then 1 else 0) = lam q := by
  have h1 := sum_dist hs hq hp
  have h2 := hp.2 a j
  rw [sum_filter] at h2
  have : ∀ v, p v * (if v a ≠ j then (1 : ℝ) else 0) = p v - if v a = j then p v else 0 := by
    intro v; by_cases h : v a = j <;> simp [h]
  simp_rw [this]
  rw [sum_sub_distrib, h1, h2, lam]

/-- Counting absences pair by pair. -/
theorem two_mul_gVal_le (hq : 2 ≤ q) (b : Fin s → Fin s → Fin q) (v : Word s q) :
    2 * (gVal b v : ℝ) ≤ ∑ a, ∑ c, if a = c then 0 else if v a ≠ b a c then 1 else 0 := by
  obtain ⟨T, hT, h⟩ := exists_gVal hq b v
  rw [← h]
  have h1 : (2 * ne T : ℝ) = ∑ a, ∑ c, if T.Adj a c then 1 else 0 := by
    exact_mod_cast two_mul_ne T
  rw [h1]
  refine sum_le_sum fun a _ => sum_le_sum fun c _ => ?_
  by_cases hac : T.Adj a c
  · have := hT.1 hac
    simp [hac, this.1, this.2.1]
  · rw [ite_eq_right hac]; split_ifs <;> norm_num

/-- Second half of (5). -/
theorem rho_le_pairs (hs : 1 ≤ s) (hq : 2 ≤ q) : rho s q ≤ lam q * (s.choose 2 : ℕ) := by
  refine rho_le hq fun b p hp => ?_
  have h1 : 2 * ∑ v, p v * gVal b v ≤
      ∑ v, p v * ∑ a, ∑ c, if a = c then (0 : ℝ) else if v a ≠ b a c then 1 else 0 := by
    rw [mul_sum]
    refine sum_le_sum fun v _ => ?_
    have := mul_le_mul_of_nonneg_left (two_mul_gVal_le hq b v) (hp.1 v)
    linarith
  have h2 : (∑ v, p v * ∑ a, ∑ c, if a = c then (0 : ℝ) else if v a ≠ b a c then 1 else 0) =
      ∑ a : Fin s, ∑ c : Fin s, if a = c then 0 else lam q := by
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun c _ => ?_
    by_cases hac : a = c
    · simp [hac]
    · simp only [hac, ite_false]
      exact sum_dist_ne hs (by omega) hp a (b a c)
  have h3 : (∑ a : Fin s, ∑ c : Fin s, if a = c then 0 else lam q) = s * (s - 1) * lam q := by
    have : ∀ a c : Fin s, (if a = c then 0 else lam q) = lam q - if a = c then lam q else 0 := by
      intro a c; split_ifs <;> ring
    simp_rw [this, sum_sub_distrib, sum_ite_eq]
    simp; ring
  rw [h2, h3] at h1
  rw [Nat.cast_choose_two]
  linarith

theorem sum_prod_marginal {ι : Type*} [Fintype ι] [DecidableEq ι] (β : ι → Fin q → ℝ) (a : ι) (j : Fin q) :
    ∑ v ∈ univ.filter (fun v : ι → Fin q => v a = j), ∏ c, β c (v c) =
      β a j * ∏ c ∈ univ.erase a, ∑ i, β c i := by
  let β' : ι → Fin q → ℝ := fun c i => if c = a then (if i = j then β a j else 0) else β c i
  have h1 : ∏ c, ∑ i, β' c i = ∑ v : ι → Fin q, ∏ c, β' c (v c) := by
    rw [prod_univ_sum, Fintype.piFinset_univ]
  rw [← mul_prod_erase _ _ (mem_univ a)] at h1
  have h2 : ∑ i, β' a i = β a j := by simp [β']
  have h3 : ∏ c ∈ univ.erase a, ∑ i, β' c i = ∏ c ∈ univ.erase a, ∑ i, β c i := by
    refine prod_congr rfl fun c hc => ?_
    simp [β', ne_of_mem_erase hc]
  rw [h2, h3] at h1
  rw [h1, sum_filter]
  refine sum_congr rfl fun v _ => ?_
  rw [← mul_prod_erase univ (fun c => β' c (v c)) (mem_univ a),
    ← mul_prod_erase univ (fun c => β c (v c)) (mem_univ a)]
  have h4 : ∏ c ∈ univ.erase a, β' c (v c) = ∏ c ∈ univ.erase a, β c (v c) := by
    refine prod_congr rfl fun c hc => ?_
    simp [β', ne_of_mem_erase hc]
  rw [h4]
  by_cases h : v a = j <;> simp [β', h]

/-- A weight on words with small marginals extends to one with constant marginals. -/
theorem exists_extension (p : Word s q → ℝ) (κ : ℝ)
    (hm : ∀ a j, ∑ v ∈ univ.filter (fun v => v a = j), p v ≤ κ) :
    ∃ p' : Word s q → ℝ, (∀ v, p v ≤ p' v) ∧
      ∀ a j, ∑ v ∈ univ.filter (fun v => v a = j), p' v = κ := by
  let β : Fin s → Fin q → ℝ := fun a j => κ - ∑ v ∈ univ.filter (fun v => v a = j), p v
  have hβ : ∀ a j, 0 ≤ β a j := fun a j => sub_nonneg.2 (hm a j)
  set M := q * κ - ∑ v, p v with hM
  have hβM : ∀ a, ∑ j, β a j = M := by
    intro a
    simp only [β, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := fun v : Word s q => v a)
      (fun _ _ => mem_univ _)]
  by_cases hM0 : M ≤ 0
  · refine ⟨p, fun _ => le_rfl, fun a j => ?_⟩
    have h1 : β a j ≤ 0 := (single_le_sum (fun j _ => hβ a j) (mem_univ j)).trans
      ((hβM a).le.trans hM0)
    have := hβ a j
    simp only [β] at h1 this
    linarith
  · have hM1 : 0 < M := not_le.1 hM0
    refine ⟨fun v => p v + M * ∏ a, (β a (v a) / M), fun v => ?_, fun a j => ?_⟩
    · have : 0 ≤ M * ∏ a, (β a (v a) / M) :=
        mul_nonneg hM1.le (prod_nonneg fun a _ => div_nonneg (hβ _ _) hM1.le)
      linarith
    · have h0 := sum_prod_marginal (fun (c : Fin s) (i : Fin q) => β c i / M) a j
      rw [sum_add_distrib, ← mul_sum, h0]
      have h1 : ∀ c, ∑ i, β c i / M = 1 := by
        intro c
        rw [← sum_div, hβM, div_self hM1.ne']
      simp only [h1, prod_const_one, mul_one]
      rw [mul_div_cancel₀ _ hM1.ne']
      simp only [β]; ring

/-- Pushing weights forward to words. -/
theorem sum_push {ι : Type*} [Fintype ι] (z : ι → ℝ) (w : ι → Word s q) (f : Word s q → ℝ) :
    ∑ v, (∑ i ∈ univ.filter (fun i => w i = v), z i) * f v = ∑ i, z i * f (w i) := by
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := w) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.1 hi).2]

theorem sum_push_marginal {ι : Type*} [Fintype ι] (z : ι → ℝ) (w : ι → Word s q) (a : Fin s)
    (j : Fin q) : ∑ v ∈ univ.filter (fun v : Word s q => v a = j),
      (∑ i ∈ univ.filter (fun i => w i = v), z i) =
      ∑ i ∈ univ.filter (fun i => w i a = j), z i := by
  have := sum_push z w fun v => if v a = j then 1 else 0
  simp only [mul_ite, mul_one, mul_zero] at this
  rw [sum_filter, this, sum_filter]

/-- Weighted families of allowed graphs with marginals at most `κ` have value at most `ρ q κ`. -/
theorem family_le_rho (hs : 1 ≤ s) (hq : 2 ≤ q) (b : Fin s → Fin s → Fin q) {ι : Type*} [Fintype ι]
    (z : ι → ℝ) (hz : ∀ i, 0 ≤ z i) (w : ι → Word s q) (T : ι → SimpleGraph (Fin s))
    (hT : ∀ i, z i ≠ 0 → Allowed b (w i) (T i)) {κ : ℝ} (hκ : 0 < κ)
    (hm : ∀ a j, ∑ i ∈ univ.filter (fun i => w i a = j), z i ≤ κ) :
    ∑ i, z i * ne (T i) ≤ rho s q * (q * κ) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hqκ : 0 < q * κ := mul_pos hq0 hκ
  obtain ⟨p, hp⟩ : ∃ p : Word s q → ℝ, p = fun v => ∑ i ∈ univ.filter (fun i => w i = v), z i :=
    ⟨_, rfl⟩
  have hp0 : ∀ v, 0 ≤ p v := fun v => by rw [hp]; exact sum_nonneg fun i _ => hz i
  have hpush : ∀ f : Word s q → ℝ, ∑ v, p v * f v = ∑ i, z i * f (w i) := by
    rw [hp]; exact sum_push z w
  have hpm : ∀ a j, ∑ v ∈ univ.filter (fun v : Word s q => v a = j), p v ≤ κ :=
    fun a j => by rw [hp]; exact (sum_push_marginal z w a j).le.trans (hm a j)
  obtain ⟨p', h1, h2⟩ := exists_extension p κ hpm
  have hd : IsDist fun v => p' v / (q * κ) := by
    refine ⟨fun v => div_nonneg ((hp0 v).trans (h1 v)) hqκ.le, fun a j => ?_⟩
    have e := h2 a j
    rw [← sum_div, e]
    field_simp
  have h3 := le_rho hs hq b hd
  have h4 : ∑ v, p' v / (q * κ) * gVal b v = (∑ v, p' v * gVal b v) / (q * κ) := by
    rw [sum_div]; exact sum_congr rfl fun v _ => by ring
  rw [h4, div_le_iff₀ hqκ] at h3
  refine le_trans ?_ h3
  calc ∑ i, z i * ne (T i) ≤ ∑ i, z i * gVal b (w i) := by
        refine sum_le_sum fun i _ => ?_
        by_cases h : z i = 0
        · simp [h]
        · have h5 : (ne (T i) : ℝ) ≤ gVal b (w i) := Nat.cast_le.2 (ne_le_gVal (hT i h))
          exact mul_le_mul_of_nonneg_left h5 (hz i)
    _ = ∑ v, p v * gVal b v := (hpush fun v => (gVal b v : ℝ)).symm
    _ ≤ _ := sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (h1 v) (Nat.cast_nonneg _)

/-! ### Word columns -/

/-- The column of a word: membership in the parts at every center. -/
def col (v : Word s q) (r : Fin s × Fin q) : ℤ := if v r.1 = r.2 then 1 else 0

theorem col_sq (v : Word s q) : ∑ r, col v r ^ 2 = s := by
  rw [Fintype.sum_prod_type]
  have : ∀ a, ∑ j, col v (a, j) ^ 2 = 1 := by
    intro a
    simp [col]
  simp [this]

theorem sum_col {ι : Type*} [Fintype ι] (w : ι → Word s q) (z : ι → ℝ) (r : Fin s × Fin q) :
    ∑ i, z i * (col (w i) r : ℝ) = ∑ i ∈ univ.filter (fun i => w i r.1 = r.2), z i := by
  rw [sum_filter]
  exact sum_congr rfl fun i _ => by unfold col; split_ifs <;> simp

/-- Word columns span at most `1 + s (q - 1)` dimensions. -/
theorem card_word_support_le (hq : 1 ≤ q) {ι : Type*} [Fintype ι] (w : ι → Word s q)
    {u : ι → ℝ} (hI : Indep (fun i r => (col (w i) r : ℝ)) u) :
    (univ.filter fun i => u i ≠ 0).card ≤ 1 + s * (q - 1) := by
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  have hc : Fintype.card (Unit ⊕ Fin s × Fin r) = 1 + s * (r + 1 - 1) := by simp
  rw [← hc]
  refine card_support_le hI
    (fun i => Sum.elim (fun _ => 1) (fun x => (col (w i) (x.1, x.2.castSucc) : ℝ))) ?_
  intro y hy
  have h0 : ∑ i, y i = 0 := by simpa using hy (.inl ())
  have h1 : ∀ a (j : Fin r), ∑ i, y i * (col (w i) (a, j.castSucc) : ℝ) = 0 :=
    fun a j => hy (.inr (a, j))
  rintro ⟨a, j⟩
  refine Fin.lastCases ?_ (fun j => h1 a j) j
  have h2 : ∑ j, ∑ i, y i * (col (w i) (a, j) : ℝ) = 0 := by
    rw [sum_comm, ← h0]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_sum]
    have : ∑ j, (col (w i) (a, j) : ℝ) = 1 := by simp [col]
    rw [this, mul_one]
  rw [Fin.sum_univ_castSucc, sum_eq_zero fun j _ => h1 a j, zero_add] at h2
  exact h2

theorem word_pos (hs : 1 ≤ s) {ι : Type*} [Fintype ι] (w : ι → Word s q) (y : ι → ℝ)
    (h0 : ∀ i, 0 ≤ y i) (h : ∀ r, ∑ i, y i * (col (w i) r : ℝ) = 0) : y = 0 := by
  funext i
  have h1 := h (⟨0, hs⟩, w i ⟨0, hs⟩)
  rw [sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (h0 i) (by unfold col; split_ifs <;> simp))]
    at h1
  have := h1 i (mem_univ i)
  simpa [col] using this

/-- An optimal distribution whose weights have a small common denominator. -/
theorem exists_rho (hs : 1 ≤ s) (hq : 2 ≤ q) : ∃ (b : Fin s → Fin s → Fin q) (p : Word s q → ℝ)
    (g : ℕ), IsDist p ∧ rho s q = ∑ v, p v * gVal b v ∧ 1 ≤ g ∧ g ≤ s ^ (1 + s * (q - 1)) ∧
      (∀ v, ∃ z : ℕ, (q * g : ℝ) * p v = z) ∧
      (univ.filter fun v => p v ≠ 0).card ≤ 1 + s * (q - 1) := by
  -- basic distributions have finitely many values, so the supremum is attained at one of them
  let Basic : Set ℝ := {r | ∃ (b : Fin s → Fin s → Fin q) (p : Word s q → ℝ) (g : ℕ), IsDist p ∧
    r = ∑ v, p v * gVal b v ∧ 1 ≤ g ∧ g ≤ s ^ (1 + s * (q - 1)) ∧
    (∀ v, ∃ z : ℕ, (q * g : ℝ) * p v = z) ∧
    (univ.filter fun v => p v ≠ 0).card ≤ 1 + s * (q - 1)}
  have hdom : ∀ (b : Fin s → Fin s → Fin q) (p : Word s q → ℝ), IsDist p →
      ∃ r ∈ Basic, ∑ v, p v * gVal b v ≤ r := by
    intro b p hp
    obtain ⟨u, h1, h2, h3, h4, h5⟩ := exists_vertex (fun (v : Word s q) r => (col v r : ℝ))
      (fun y => word_pos hs (fun v : Word s q => v) y) (fun v => (gVal b v : ℝ)) p hp.1
    have hm : ∀ r : Fin s × Fin q, ∑ v, u v * (col v r : ℝ) = 1 / q := by
      intro r; rw [h2, sum_col (fun v : Word s q => v), hp.2]
    have hcard := card_word_support_le (by omega : 1 ≤ q) (fun v : Word s q => v) h5
    obtain ⟨g, hg1, hg2, hg3⟩ := denominator (fun (v : Word s q) r => col v r) (S := s) hs
      (fun v => (col_sq v).le) h5 (by omega : 1 ≤ q) hm
    refine ⟨_, ⟨b, u, g, ⟨h1, fun a j => ?_⟩, rfl, hg1,
      hg2.trans (Nat.pow_le_pow_right hs hcard), fun v => ?_, hcard⟩, h4⟩
    · rw [← sum_col (fun v : Word s q => v) u (a, j)]; exact hm (a, j)
    · obtain ⟨z, hz⟩ := hg3 v
      have : 0 ≤ (z : ℝ) := by rw [← hz]; exact mul_nonneg (by positivity) (h1 v)
      have hz0 : 0 ≤ z := by exact_mod_cast this
      refine ⟨z.toNat, by rw [hz]; exact_mod_cast (Int.toNat_of_nonneg hz0).symm⟩
  have hfin : Basic.Finite := by
    let D := q * s ^ (1 + s * (q - 1))
    refine (Set.Finite.subset (Set.finite_range fun x : (Fin s → Fin s → Fin q) ×
      (Fin (s ^ (1 + s * (q - 1)) + 1)) × (Word s q → Fin (D + 1)) =>
        ∑ v, ((x.2.2 v : ℕ) : ℝ) / (q * (x.2.1 : ℕ)) * gVal x.1 v)) ?_
    rintro r ⟨b, p, g, hp, rfl, hg1, hg2, hz, -⟩
    choose z hz using hz
    have hqg : (0 : ℝ) < q * g := by positivity
    have hzD : ∀ v, z v ≤ D := by
      intro v
      have h1 : p v ≤ 1 := by
        rw [← sum_dist hs (by omega) hp]
        exact single_le_sum (fun v _ => hp.1 v) (mem_univ v)
      have h2 : (z v : ℝ) ≤ q * g := by rw [← hz]; nlinarith
      have h3 : z v ≤ q * g := by exact_mod_cast h2
      exact h3.trans (Nat.mul_le_mul_left _ hg2)
    refine ⟨(b, ⟨g, by omega⟩, fun v => ⟨z v, by have := hzD v; omega⟩), ?_⟩
    refine sum_congr rfl fun v _ => ?_
    simp only
    rw [← hz v, mul_div_cancel_left₀ _ hqg.ne']
  obtain ⟨p0, hp0⟩ := exists_dist (s := s) hq
  obtain ⟨r0, hr0, -⟩ := hdom (fun _ _ => ⟨0, by omega⟩) p0 hp0
  obtain ⟨r, hr, hmax⟩ := hfin.exists_maximal ⟨r0, hr0⟩
  have hmax' : ∀ r' ∈ Basic, r' ≤ r := fun r' hr' => by
    rcases le_total r' r with h | h
    · exact h
    · exact hmax hr' h
  obtain ⟨b, p, g, hp, hrv, h1, h2, h3, h4⟩ := hr
  refine ⟨b, p, g, hp, le_antisymm ?_ (le_rho hs hq b hp), h1, h2, h3, h4⟩
  refine rho_le hq fun b' p' hp' => ?_
  obtain ⟨r', hr', hle⟩ := hdom b' p' hp'
  rw [← hrv]; exact hle.trans (hmax' r' hr')

end FullStarMatching
