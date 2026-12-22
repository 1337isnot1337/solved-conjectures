import Conjectures.YanPengDisjointUnions.Sums
import Conjectures.YanPengDisjointUnions.Rounding

/-!
# The contribution of the missing edges at an optimal weighting
-/

open Finset

set_option linter.unusedSectionVars false

namespace YanPengDisjointUnions

variable {V : Type} [Fintype V] [DecidableEq V]

/-- An optimal weighting, scaled to total weight `N`; `E` is the set of missing edges and `P`
the common value of the edge and link probabilities. -/
structure Cfg (r : ℕ) (N P : ℝ) (w : V → ℝ) (E : Finset (Finset V)) : Prop where
  w0 : ∀ i, 0 ≤ w i
  wW : ∀ i, w i ≤ CC r
  sum : ss univ w = N
  card : ∀ e ∈ E, e.card = r
  edge : II r univ w - r.factorial * ∑ e ∈ E, ∏ i ∈ e, w i = N ^ r * P
  link : ∀ i, 0 < w i → II (r - 1) (univ.erase i) w -
    (r - 1).factorial * ∑ e ∈ E.filter (fun e => i ∈ e), ∏ k ∈ e.erase i, w k = N ^ (r - 1) * P
  dP : Dp r (1 / N) ≤ P

/-- Weight of a missing edge. -/
noncomputable def ell (r : ℕ) (N : ℝ) (w : V → ℝ) (e : Finset V) : ℝ :=
  r.factorial * (∏ i ∈ e, w i) / (CC r * N ^ (r - 2))

/-- Total weight of the missing edges inside `X`. -/
noncomputable def QQ (r : ℕ) (N : ℝ) (w : V → ℝ) (E : Finset (Finset V)) (X : Finset V) : ℝ :=
  pol E id (ell r N w) (ind X)

/-- Total weight of the missing edges through `i`. -/
noncomputable def DD (r : ℕ) (N : ℝ) (w : V → ℝ) (E : Finset (Finset V)) (i : V) : ℝ :=
  coefAt E id (ell r N w) i

noncomputable def GG (r : ℕ) (N P : ℝ) : ℝ := N ^ 2 * (P - Dp r (1 / N)) / CC r

theorem Dp_bounds (k : ℕ) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : k * δ ≤ 1) :
    0 ≤ Dp k δ ∧ Dp k δ ≤ 1 ∧ 1 - (k * (k - 1) / 2 : ℝ) * δ ≤ Dp k δ := by
  induction k with
  | zero => simp [Dp]
  | succ k ih =>
    push_cast at h1 ⊢
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hkδ : 0 ≤ k * δ := by positivity
    obtain ⟨a, b, c⟩ := ih (by linarith)
    rw [Dp_succ]
    refine ⟨mul_nonneg a (by linarith), ?_, ?_⟩
    · nlinarith
    · nlinarith

theorem ell_nonneg {r : ℕ} (hr : 3 ≤ r) {N : ℝ} (hN : 0 < N) {w : V → ℝ} (hw : ∀ i, 0 ≤ w i)
    (e : Finset V) : 0 ≤ ell r N w e := by
  have := CC_ge hr
  have : 0 ≤ ∏ i ∈ e, w i := prod_nonneg fun i _ => hw i
  unfold ell; positivity

theorem QQ_nonneg {r : ℕ} (hr : 3 ≤ r) {N : ℝ} (hN : 0 < N) {w : V → ℝ} (hw : ∀ i, 0 ≤ w i)
    (E : Finset (Finset V)) (X : Finset V) : 0 ≤ QQ r N w E X :=
  pol_nonneg (fun e _ => ell_nonneg hr hN hw e) (fun i => by unfold ind; split_ifs <;> norm_num)

theorem DD_nonneg {r : ℕ} (hr : 3 ≤ r) {N : ℝ} (hN : 0 < N) {w : V → ℝ} (hw : ∀ i, 0 ≤ w i)
    (E : Finset (Finset V)) (i : V) : 0 ≤ DD r N w E i :=
  sum_nonneg fun e _ => ell_nonneg hr hN hw e

theorem QQ_eq (r : ℕ) (N : ℝ) (w : V → ℝ) (E : Finset (Finset V)) (X : Finset V) :
    QQ r N w E X = r.factorial * (∑ e ∈ E.filter (fun e => e ⊆ X), ∏ i ∈ e, w i) /
      (CC r * N ^ (r - 2)) := by
  unfold QQ; rw [pol_ind, mul_sum, sum_div]; rfl

/-- `∑_i D_i = r Q`. -/
theorem sum_DD {r : ℕ} {N P : ℝ} {w : V → ℝ} {E : Finset (Finset V)} (h : Cfg r N P w E) :
    ∑ i, DD r N w E i = r * QQ r N w E univ := by
  unfold DD coefAt QQ
  rw [pol_ind, filter_true_of_mem (fun e _ => subset_univ _)]
  simp_rw [sum_filter]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun e he => ?_
  rw [← sum_filter]
  have : univ.filter (fun l => l ∈ id e) = e := by ext; simp
  rw [this, sum_const, h.card e he, nsmul_eq_mul]

theorem ell_split {r : ℕ} (hr : 3 ≤ r) {N : ℝ} (hN : 0 < N) (w : V → ℝ) {e : Finset V} {i : V}
    (hi : i ∈ e) : ell r N w e =
      r * w i * N / CC r * ((r - 1).factorial * (∏ k ∈ e.erase i, w k) / N ^ (r - 1)) := by
  have hC := CC_ge hr
  have h1 : (r.factorial : ℝ) = r * (r - 1).factorial := by
    exact_mod_cast (Nat.mul_factorial_pred (by omega : r ≠ 0)).symm
  have h2 : N ^ (r - 1) = N * N ^ (r - 2) := by rw [← pow_succ']; congr 1; omega
  unfold ell
  rw [h1, h2, ← mul_prod_erase e w hi]
  field_simp

/-- The estimates on a scaled optimal weighting. -/
theorem estimates {r : ℕ} (hr : 3 ≤ r) : ∃ c N₀ : ℝ, 1 ≤ c ∧ 2 ≤ N₀ ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] (N P : ℝ) (w : V → ℝ) (E : Finset (Finset V)),
      Cfg r N P w E → N₀ ≤ N →
      GG r N P = MM univ w - QQ r N w E univ + Ex r univ w ∧
      (((∀ i, w i = 0 ∨ w i = 1) ∧ QQ r N w E univ = 0) ∨
        (0 < MM univ w ∧ UU univ w ≤ c * MM univ w ∧ |Ex r univ w| ≤ c * MM univ w / N ∧
          QQ r N w E univ ≤ 2 * MM univ w ∧
          ∀ i, DD r N w E i ≤ c * w i ∧
            2 * mm w i + w i / N * ((r - 2) * MM univ w - r * GG r N P) -
              c * (|mm w i| / N + w i * MM univ w / N ^ 2) ≤ DD r N w E i)) := by
  have hC := CC_ge hr
  have hC0 : 0 < CC r := by linarith
  have hrR : (3 : ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨c1, hc1, hgg⟩ := gg_expand (κ := 1 + CC r) (R := 1 + CC r) (W := CC r) (by positivity)
    (by positivity) hC0.le (r - 1)
  obtain ⟨c2, hc2, hEx, -⟩ := Ex_bounds hC0.le hr
  have hr1 : ((r - 1 : ℕ) : ℝ) = r - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hrr : r - 1 + 1 = r := by omega
  set b : ℝ := (r - 1) * (r - 2) / 2 with hb
  have hb0 : 0 ≤ b := by rw [hb]; nlinarith
  set cU : ℝ := 2 * (1 + 2 * b) with hcU
  have hcU1 : 1 ≤ cU := by rw [hcU]; linarith
  refine ⟨cU + c2 * cU + r + r * c1 / CC r * cU + r * c1 / CC r,
    4 * c1 + r + 2 + c2 * cU, ?_, ?_, ?_⟩
  · have : 0 ≤ c2 * cU := by positivity
    have : 0 ≤ r * c1 / CC r * cU := by positivity
    have : 0 ≤ r * c1 / CC r := by positivity
    linarith
  · have : 0 ≤ c2 * cU := by positivity
    linarith
  intro V _ _ N P w E h hN0
  have hc2U : 0 ≤ c2 * cU := by positivity
  have hN : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  have hs0 : ss univ w ≠ 0 := by rw [h.sum]; exact hN.ne'
  set M := MM univ w with hM
  set U := UU univ w with hU
  set Q := QQ r N w E univ with hQ
  have hU0 : 0 ≤ U := UU_nonneg _ _
  have hQ0 : 0 ≤ Q := QQ_nonneg hr hN h.w0 E univ
  have hG0 : 0 ≤ GG r N P := by
    unfold GG; have := h.dP
    exact div_nonneg (mul_nonneg (by positivity) (by linarith)) hC0.le
  -- the identity for `G`
  have hNr : N ^ r = N ^ 2 * N ^ (r - 2) := by rw [← pow_add]; congr 1; omega
  have hG : GG r N P = M - Q + Ex r univ w := by
    have hP : P = II r univ w / N ^ r - CC r * Q / N ^ 2 := by
      have e1 := h.edge
      have e2 : r.factorial * ∑ e ∈ E, ∏ i ∈ e, w i = CC r * N ^ (r - 2) * Q := by
        rw [hQ, QQ_eq, filter_true_of_mem (fun e _ => subset_univ _)]; field_simp
      rw [e2] at e1
      have : II r univ w = N ^ r * P + CC r * N ^ (r - 2) * Q := by linarith
      rw [this, hNr]; field_simp; ring
    unfold GG Ex
    rw [h.sum, ← hM, hP]; field_simp; ring
  refine ⟨hG, ?_⟩
  -- the link expansion
  have hUN : U / N ≤ 1 + CC r := by
    rw [div_le_iff₀ hN, ← h.sum]; exact UU_le (fun i _ => h.w0 i) (fun i _ => h.wW i)
  have hvb : ∀ j, |vv univ w j| ≤ (1 + CC r) ^ j * (U / N) := by
    intro j
    have := vv_bound (X := univ) (fun i _ => h.w0 i) (fun i _ => h.wW i)
      (by rw [h.sum]; exact hN) j
    rwa [h.sum] at this
  set L : V → ℝ := fun i => II (r - 1) (univ.erase i) w / N ^ (r - 1) with hL
  have hLe : ∀ i, |L i - Dp r (1 / N) - (r - 1) * (1 - w i) / N - b * M / N ^ 2| ≤
      c1 / N ^ 2 * (|1 - w i| + U / N) := by
    intro i
    have h1 := hgg (1 / N) (vv univ w) (w i) (U / N) (by positivity)
      (by rw [div_le_one hN]; exact hN1) (vv_zero _ _)
      (by rw [abs_of_nonneg (h.w0 i)]; exact h.wW i) (by positivity) hUN hvb
    have h2 := II_erase_eq_gg univ w hs0 (mem_univ i) (r - 1)
    rw [h.sum] at h2
    rw [← h2, hrr, vv_one, h.sum, hr1] at h1
    have e : L i - Dp r (1 / N) - (r - 1) * (1 - w i) / N - b * M / N ^ 2 =
        II (r - 1) (univ.erase i) w / N ^ (r - 1) - Dp r (1 / N) -
          (r - 1) * (1 / N) * (1 - w i) +
          ((r - 1) * (r - 1 - 1) / 2 : ℝ) * (1 / N) * (-MM univ w / N) := by
      rw [hL, hb, ← hM]; field_simp; ring
    rw [e]
    refine h1.trans (le_of_eq ?_)
    field_simp
  -- the missing weight at a vertex
  have hDz : ∀ i, w i = 0 → DD r N w E i = 0 := by
    intro i hi
    refine sum_eq_zero fun e he => ?_
    have : ∏ k ∈ e, w k = 0 := prod_eq_zero (mem_filter.1 he).2 hi
    unfold ell; rw [this]; simp
  have hD : ∀ i, 0 < w i → DD r N w E i = r * w i * N / CC r * (L i - P) := by
    intro i hi
    have e1 := h.link i hi
    have e2 : L i - P =
        (r - 1).factorial * (∑ e ∈ E.filter (fun e => i ∈ e), ∏ k ∈ e.erase i, w k) /
          N ^ (r - 1) := by
      have : II (r - 1) (univ.erase i) w = N ^ (r - 1) * P +
          (r - 1).factorial * ∑ e ∈ E.filter (fun e => i ∈ e), ∏ k ∈ e.erase i, w k := by linarith
      simp only [hL]
      rw [this]; field_simp; ring
    rw [e2, mul_sum, sum_div, mul_sum]
    exact sum_congr rfl fun e he => ell_split hr hN w (mem_filter.1 he).2
  have hLP : ∀ i, 0 < w i → 0 ≤ L i - P := by
    intro i hi
    have h1 := DD_nonneg hr hN h.w0 E i
    rw [hD i hi] at h1
    exact nonneg_of_mul_nonneg_right h1 (by positivity)
  -- weights are barely above one
  set K := b * max M 0 / N + c1 * U / N ^ 2 with hK
  have hK0 : 0 ≤ K := by
    have : 0 ≤ max M 0 := le_max_right _ _
    positivity
  have hwK : ∀ i, w i * max (w i - 1) 0 ≤ w i * K := by
    intro i
    refine mul_le_mul_of_nonneg_left (max_le ?_ hK0) (h.w0 i)
    by_cases h1 : w i ≤ 1
    · linarith
    push Not at h1
    have h2 := (abs_le.1 (hLe i)).2
    have h3 := hLP i (by linarith)
    have h4 := h.dP
    rw [abs_of_neg (by linarith : 1 - w i < 0)] at h2
    have h5 : (r - 1) * (w i - 1) / N ≤
        b * M / N ^ 2 + c1 / N ^ 2 * (-(1 - w i) + U / N) := by
      have : (r - 1) * (1 - w i) / N = -((r - 1) * (w i - 1) / N) := by ring
      linarith
    have h6 : (r - 1) * (w i - 1) ≤ b * M / N + c1 / N * (w i - 1) + c1 * U / N ^ 2 := by
      have := mul_le_mul_of_nonneg_right h5 hN.le
      have e1 : (r - 1) * (w i - 1) / N * N = (r - 1) * (w i - 1) := by field_simp
      have e2 : (b * M / N ^ 2 + c1 / N ^ 2 * (-(1 - w i) + U / N)) * N =
        b * M / N + c1 / N * (w i - 1) + c1 * U / N ^ 2 := by field_simp; ring
      rwa [e1, e2] at this
    have h7 : c1 / N ≤ 1 := by rw [div_le_one hN]; linarith
    have h8 : c1 / N * (w i - 1) ≤ 1 * (w i - 1) :=
      mul_le_mul_of_nonneg_right h7 (by linarith)
    have h9 : b * M / N ≤ b * max M 0 / N := by gcongr; exact le_max_left _ _
    have h10 : 2 * (w i - 1) ≤ (r - 1) * (w i - 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    rw [hK]; linarith
  have hUM : U ≤ M + 2 * (N * K) := by
    have e1 : ∀ i, |mm w i| = mm w i + 2 * (w i * max (w i - 1) 0) := by
      intro i
      unfold mm
      have := h.w0 i
      rcases le_total (w i) 1 with h1 | h1
      · rw [max_eq_right (by linarith), abs_of_nonneg (mul_nonneg this (by linarith))]; ring
      · rw [max_eq_left (by linarith), abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos this (by linarith))]
        ring
    have e2 : U = M + 2 * ∑ i, w i * max (w i - 1) 0 := by
      rw [hU, hM]; unfold UU MM; rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => e1 i
    have e3 : ∑ i, w i * max (w i - 1) 0 ≤ N * K := by
      rw [← h.sum]; unfold ss; rw [sum_mul]; exact sum_le_sum fun i _ => hwK i
    linarith
  have hUM2 : U ≤ 2 * (M + 2 * b * max M 0) := by
    have e1 : N * K = b * max M 0 + c1 * U / N := by rw [hK]; field_simp
    have e2 : c1 * U / N ≤ U / 4 := by
      rw [div_le_div_iff₀ hN (by norm_num)]; nlinarith
    rw [e1] at hUM; linarith
  have hExb := hEx univ w (fun i _ => h.w0 i) (fun i _ => h.wW i) (by rw [h.sum]; exact hN1)
  rw [h.sum, ← hU] at hExb
  rcases le_or_gt M 0 with hM0 | hM0
  · left
    rw [max_eq_right hM0] at hUM2
    have hU1 : U = 0 := by linarith
    have hU2 : ∑ i, |mm w i| = 0 := hU1
    have hmm : ∀ i, |mm w i| = 0 := fun i =>
      (sum_eq_zero_iff_of_nonneg (fun i _ => abs_nonneg (mm w i))).1 hU2 i (mem_univ i)
    refine ⟨fun i => ?_, ?_⟩
    · have := abs_eq_zero.1 (hmm i)
      unfold mm at this
      rcases mul_eq_zero.1 this with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (by linarith)
    · rw [hU1, zero_div, mul_zero] at hExb
      have := abs_eq_zero.1 (le_antisymm hExb (abs_nonneg _))
      linarith
  right
  rw [max_eq_left hM0.le] at hUM2
  have hUc : U ≤ cU * M := by rw [hcU]; linarith
  have hExM : |Ex r univ w| ≤ c2 * cU * M / N := by
    refine hExb.trans ?_
    calc c2 * (U / N) ≤ c2 * (cU * M / N) := by gcongr
      _ = _ := by ring
  have hrc : 0 ≤ r * c1 / CC r := by positivity
  have hrcU : 0 ≤ r * c1 / CC r * cU := by positivity
  refine ⟨hM0, hUc.trans ?_, hExM.trans ?_, ?_, ?_⟩
  · refine mul_le_mul_of_nonneg_right ?_ hM0.le; linarith
  · gcongr; linarith
  · have h1 := (abs_le.1 hExM).2
    have h2 : c2 * cU * M / N ≤ M := by
      rw [div_le_iff₀ hN]; nlinarith
    linarith
  intro i
  rcases (h.w0 i).eq_or_lt with hi | hi
  · rw [hDz i hi.symm]
    unfold mm
    rw [← hi]; simp
  constructor
  · -- crude upper bound
    rw [hD i hi]
    have h1 : L i ≤ 1 := by
      simp only [hL]
      rw [div_le_one (by positivity)]
      refine (II_le_pow (r - 1) _ (fun i _ => h.w0 i)).trans ?_
      refine pow_le_pow_left₀ (sum_nonneg fun i _ => h.w0 i) ?_ _
      rw [← h.sum]
      exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun i _ _ => h.w0 i
    have h2 := (Dp_bounds r (δ := 1 / N) (by positivity)
      (by rw [mul_one_div, div_le_one hN]; linarith)).2.2
    have h3 : L i - P ≤ CC r * (1 / N) := by
      have := h.dP; unfold CC; linarith
    calc r * w i * N / CC r * (L i - P) ≤ r * w i * N / CC r * (CC r * (1 / N)) := by gcongr
      _ = r * w i := by field_simp
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ hi.le; linarith
  · rw [hD i hi]
    have hPG : P = Dp r (1 / N) + CC r * GG r N P / N ^ 2 := by unfold GG; field_simp; ring
    have h1 := (abs_le.1 (hLe i)).1
    have h2 : (r - 1) * (1 - w i) / N + b * M / N ^ 2 - c1 / N ^ 2 * (|1 - w i| + U / N) -
        CC r * GG r N P / N ^ 2 ≤ L i - P := by linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ r * w i * N / CC r)
    refine le_trans ?_ h3
    have e1 : r * w i * N / CC r * ((r - 1) * (1 - w i) / N + b * M / N ^ 2 -
        c1 / N ^ 2 * (|1 - w i| + U / N) - CC r * GG r N P / N ^ 2) =
        2 * mm w i + w i / N * ((r - 2) * M - r * GG r N P) -
          r * c1 / CC r * (|mm w i| / N + w i * U / N ^ 2) := by
      have : |mm w i| = w i * |1 - w i| := by unfold mm; rw [abs_mul, abs_of_pos hi]
      rw [this]
      have hr0 : (r : ℝ) ≠ 0 := by positivity
      have hr10 : (r : ℝ) - 1 ≠ 0 := by linarith
      unfold mm
      rw [hb]; unfold CC; field_simp; ring
    rw [e1]
    have h4 : w i * U / N ^ 2 ≤ w i * (cU * M) / N ^ 2 := by gcongr
    have h5 : r * c1 / CC r * (|mm w i| / N + w i * U / N ^ 2) ≤
        r * c1 / CC r * (|mm w i| / N + w i * (cU * M) / N ^ 2) := by gcongr
    have h6 : r * c1 / CC r * (|mm w i| / N + w i * (cU * M) / N ^ 2) =
        r * c1 / CC r * (|mm w i| / N) + r * c1 / CC r * cU * (w i * M / N ^ 2) := by ring
    have h7 : 0 ≤ |mm w i| / N := by positivity
    have h8 : 0 ≤ w i * M / N ^ 2 := by positivity
    have h9 : (r * c1 / CC r) * (|mm w i| / N) ≤
      (cU + c2 * cU + r + r * c1 / CC r * cU + r * c1 / CC r) * (|mm w i| / N) :=
        mul_le_mul_of_nonneg_right (by linarith) h7
    have h10 : (r * c1 / CC r * cU) * (w i * M / N ^ 2) ≤
      (cU + c2 * cU + r + r * c1 / CC r * cU + r * c1 / CC r) * (w i * M / N ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith) h8
    linarith

/-- The estimates (2) of the written proof, in the nondegenerate case. -/
structure Est (c : ℝ) (r : ℕ) (N P : ℝ) (w : V → ℝ) (E : Finset (Finset V)) : Prop where
  g : GG r N P = MM univ w - QQ r N w E univ + Ex r univ w
  g0 : 0 ≤ GG r N P
  M0 : 0 < MM univ w
  U : UU univ w ≤ c * MM univ w
  ex : |Ex r univ w| ≤ c * MM univ w / N
  q : QQ r N w E univ ≤ 2 * MM univ w
  d1 : ∀ i, DD r N w E i ≤ c * w i
  d2 : ∀ i, 2 * mm w i + w i / N * ((r - 2) * MM univ w - r * GG r N P) -
              c * (|mm w i| / N + w i * MM univ w / N ^ 2) ≤ DD r N w E i

theorem estimates' {r : ℕ} (hr : 3 ≤ r) : ∃ c N₀ : ℝ, 1 ≤ c ∧ 2 ≤ N₀ ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] (N P : ℝ) (w : V → ℝ) (E : Finset (Finset V)),
      Cfg r N P w E → N₀ ≤ N →
      ((∀ i, w i = 0 ∨ w i = 1) ∧ QQ r N w E univ = 0) ∨ Est c r N P w E := by
  obtain ⟨c, N₀, hc, hN₀, h⟩ := estimates hr
  refine ⟨c, N₀, hc, hN₀, fun N P w E hcfg hN => ?_⟩
  obtain ⟨h1, h2 | ⟨a, b, d, e, f⟩⟩ := h N P w E hcfg hN
  · exact Or.inl h2
  · refine Or.inr ⟨h1, ?_, a, b, d, e, fun i => (f i).1, fun i => (f i).2⟩
    have := CC_ge hr
    have := hcfg.dP
    unfold GG
    exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)

theorem QQ_mono {r : ℕ} (hr : 3 ≤ r) {N : ℝ} (hN : 0 < N) {w : V → ℝ} (hw : ∀ i, 0 ≤ w i)
    (E : Finset (Finset V)) {X Y : Finset V} (h : X ⊆ Y) : QQ r N w E X ≤ QQ r N w E Y := by
  unfold QQ; rw [pol_ind, pol_ind]
  refine sum_le_sum_of_subset_of_nonneg ?_ fun e _ _ => ell_nonneg hr hN hw e
  intro e he
  rw [mem_filter] at he ⊢
  exact ⟨he.1, he.2.trans h⟩

/-- Some weighting supported on `A` gives an edge probability above the clique value at `u`. -/
def Dense (r : ℕ) (E : Finset (Finset V)) (A : Finset V) (u : ℝ) : Prop :=
  ∃ y : V → ℝ, (∀ i, 0 ≤ y i) ∧ 0 < ss A y ∧ Dp r (1 / u) <
    (II r A y - r.factorial * ∑ e ∈ E.filter (fun e => e ⊆ A), ∏ i ∈ e, y i) / ss A y ^ r

/-- A lower bound for the scaled gain ensures a dense part. -/
theorem dense_of_gain {r : ℕ} (hr : 3 ≤ r) : ∃ c : ℝ, 0 ≤ c ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] (N : ℝ) (w : V → ℝ) (E : Finset (Finset V))
      (X : Finset V) (u : ℝ), 0 < N → (∀ i, 0 ≤ w i) → (∀ i, w i ≤ CC r) → 1 ≤ ss X w → 1 ≤ u →
      0 < ss X w / u * (ss X w - u) - c * |ss X w - u| * (1 / u + ss X w / u ^ 2) + MM X w
        - c * (UU X w / ss X w) - (N / ss X w) ^ (r - 2) * QQ r N w E X → Dense r E X u := by
  obtain ⟨c, hc, h⟩ := density_lower hr
  have hC := CC_ge hr
  obtain ⟨c2, hc2, hEx, -⟩ := Ex_bounds (by linarith : 0 ≤ CC r) hr
  refine ⟨c + c2, by positivity, ?_⟩
  intro V _ _ N w E X u hN h0 hW hs hu hpos
  have hs0 : 0 < ss X w := by linarith
  refine ⟨w, h0, hs0, ?_⟩
  set m := (r.factorial : ℝ) * ∑ e ∈ E.filter (fun e => e ⊆ X), ∏ i ∈ e, w i
  have h1 := h X w u m hs hu
  have h2 : m / (CC r * ss X w ^ (r - 2)) = (N / ss X w) ^ (r - 2) * QQ r N w E X := by
    rw [QQ_eq, div_pow]; field_simp; rfl
  rw [h2] at h1
  have h3 := (abs_le.1 (hEx X w (fun i _ => h0 i) (fun i _ => hW i) hs)).1
  have h4 : 0 ≤ UU X w / ss X w := div_nonneg (UU_nonneg _ _) hs0.le
  have h5 : 0 ≤ |ss X w - u| * (1 / u + ss X w / u ^ 2) := by positivity
  have h6 : 0 < ss X w ^ 2 * ((II r X w - m) / ss X w ^ r - Dp r (1 / u)) / CC r := by
    nlinarith [mul_nonneg hc h4, mul_nonneg hc2 h5]
  by_contra hcon
  push Not at hcon
  have h7 : ss X w ^ 2 * ((II r X w - m) / ss X w ^ r - Dp r (1 / u)) / CC r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)) (by linarith)
  linarith

end YanPengDisjointUnions
