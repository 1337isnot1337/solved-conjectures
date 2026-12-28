import Conjectures.ErdosMoserBilevelSubgraphs.Lower

/-!
# The lower bound of Theorem 1

`sharp_core` is the summation of Section 5, and the resulting statement for
all finite graphs with `m` edges is `lower_of_large`.
-/

namespace ErdosMoserBilevelSubgraphs

open Finset Real Filter
open scoped Classical

section Sub

variable {V : Type*} (G : SimpleGraph V)

theorem adjCount_union_le (A A' B : Finset V) :
    adjCount G (A ∪ A') B ≤ adjCount G A B + adjCount G A' B := by
  unfold adjCount
  have := sum_union_inter (s₁ := A) (s₂ := A') (f := fun a => (B.filter (G.Adj a)).card)
  omega

theorem adjCount_union_le' (A A' B : Finset V) :
    adjCount G B (A ∪ A') ≤ adjCount G B A + adjCount G B A' := by
  rw [adjCount_comm, adjCount_comm G B A, adjCount_comm G B A']
  exact adjCount_union_le G _ _ _

end Sub

/-- The pairs between the unused vertices and the other non-roots. -/
private theorem unused_pairs {V : Type*} [Fintype V] {G : SimpleGraph V} {h : ℝ} (hl : Large h)
    (hn : (Fintype.card V : ℝ) ≤ 10 * exp h * h) {Res : Finset V} {β : Blocks V}
    (hsp : ∀ i, rp h - 1 ≤ i → i < Tp h → Sparse G Res (Lp h) β i)
    {N : Finset V} (hUsub : unused Res β ⊆ N) (hNelig : N ⊆ elig Res β) :
    (adjCount G (unused Res β) N : ℝ) ≤ 200 * exp h ^ 2 / h ^ 3 := by
  set X := exp h with hX
  set T := Tp h with hTdef
  set L := Lp h with hLdef
  set r := rp h with hrdef
  set U := unused Res β with hUdef
  set n := Fintype.card V with hndef
  have h0 := hl.pos
  have hbig := hl.big
  have h1h : (1 : ℝ) ≤ h := le_trans (by norm_num) hl.big
  have hlog := hl.log_le
  have hX0 : 0 < X := exp_pos h
  have hr := hl.r_bounds
  have hr1 : 1 ≤ r := le_trans (by norm_num) hr.1
  have hrT : r ≤ T := hl.r_le_T
  have hLb := hl.L_bounds
  have hXpow : ∀ (k : ℕ) (C : ℝ), k ≤ 12 → C ≤ 10 ^ 12 → C * h ^ k ≤ X :=
    fun k C hk hC => hl.pow_le hk hC
  have hNn : (N.card : ℝ) ≤ n := by exact_mod_cast card_le_univ N
  by_cases hsmall : (U.card : ℝ) < X / h ^ 5
  · have h1 : (adjCount G U N : ℝ) ≤ U.card * N.card := by exact_mod_cast adjCount_le G U N
    have h2 : (U.card : ℝ) * N.card ≤ X / h ^ 5 * (10 * X * h) :=
      mul_le_mul hsmall.le (hNn.trans hn) (Nat.cast_nonneg _) (by positivity)
    have h3 : X / h ^ 5 * (10 * X * h) ≤ 200 * X ^ 2 / h ^ 3 := by
      have e : X / h ^ 5 * (10 * X * h) = 10 * X ^ 2 / h ^ 4 := by field_simp
      rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
      have h4 : h ^ 3 ≤ h ^ 4 := pow_le_pow_right₀ h1h (by norm_num)
      nlinarith [mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ X ^ 2),
        (by positivity : (0 : ℝ) ≤ X ^ 2 * h ^ 4)]
    linarith
  push Not at hsmall
  have hUpos : (0 : ℝ) < U.card := lt_of_lt_of_le (by positivity) hsmall
  have hUN' : U.card ≤ N.card := card_le_card hUsub
  have hrU : (r : ℝ) ≤ U.card := by
    refine le_trans ?_ hsmall
    rw [le_div_iff₀ (by positivity)]
    have h1 : (r : ℝ) ≤ h := by linarith [hr.2.2]
    refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans ?_
    refine le_trans (le_of_eq ?_) (hXpow 6 1 (by norm_num) (by norm_num))
    ring
  have hrN : r - 1 + 1 ≤ N.card := by
    have : r ≤ U.card := by exact_mod_cast hrU
    omega
  have hsp' := adjCount_le_of_sparse (hsp (r - 1) le_rfl (by omega)) (A := U) (B := N)
    subset_union_left hNelig
    (card_pos.1 (by exact_mod_cast hUpos)) hrN
  have e1 : (((r - 1 : ℕ) : ℝ) + 1) = r := by
    rw [Nat.cast_sub hr1]; ring
  rw [e1] at hsp'
  have hNpos : (0 : ℝ) < N.card := lt_of_lt_of_le hUpos (by exact_mod_cast hUN')
  have hr0 : (0 : ℝ) < r := by linarith
  have hpow : ((L : ℝ) / U.card) ^ ((r : ℝ)⁻¹) ≤ (h ^ 5)⁻¹ := by
    have hL0 : (0 : ℝ) < L := lt_of_lt_of_le (by positivity) hLb.1
    have h1 : (L : ℝ) / U.card ≤ exp (log L + 5 * log h - h) := by
      have e : exp (log L + 5 * log h - h) = L / (X / h ^ 5) := by
        rw [exp_sub, exp_add, exp_log hL0, ← hX, show (5 : ℝ) * log h = ((5 : ℕ) : ℝ) * log h by
          norm_num, exp_nat_mul, exp_log h0, div_div_eq_mul_div]
      rw [e]
      have h2 : (0 : ℝ) < X / h ^ 5 := div_pos hX0 (pow_pos h0 5)
      exact div_le_div_of_nonneg_left hL0.le h2 hsmall
    refine (rpow_le_rpow (by positivity) h1 (by positivity)).trans ?_
    have e : (h ^ 5)⁻¹ = exp (-(5 * log h)) := by
      rw [exp_neg, show (5 : ℝ) * log h = ((5 : ℕ) : ℝ) * log h by norm_num, exp_nat_mul,
        exp_log h0]
    rw [e, ← exp_mul]
    refine exp_le_exp.2 ?_
    rw [← div_eq_mul_inv, div_le_iff₀ hr0]
    have h2 := hl.log_L
    have h3 := hr.2.1
    rw [← hLdef] at h2
    nlinarith [h2.2.1, h2.2.2]
  have hfrac : ((r - 1 : ℕ) : ℝ) / N.card ≤ (h ^ 5)⁻¹ := by
    rw [inv_eq_one_div, div_le_div_iff₀ hNpos (by positivity), one_mul]
    have h1 : ((r - 1 : ℕ) : ℝ) ≤ h := by
      have : ((r - 1 : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.sub_le r 1
      linarith [hr.2.2]
    have h2 : X / h ^ 5 ≤ N.card := hsmall.trans (by exact_mod_cast hUN')
    refine le_trans ?_ h2
    rw [le_div_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h1 (by positivity)) (by positivity)).trans ?_
    refine le_trans (le_of_eq ?_) (hXpow 11 1 (by norm_num) (by norm_num))
    ring
  refine hsp'.trans ?_
  have h1 : (U.card : ℝ) * N.card ≤ (10 * X * h) * (10 * X * h) :=
    mul_le_mul (le_trans (by exact_mod_cast hUN') (hNn.trans hn)) (hNn.trans hn)
      (Nat.cast_nonneg _) (by positivity)
  refine (mul_le_mul (add_le_add hpow hfrac) h1 (by positivity) (by positivity)).trans_eq ?_
  field_simp
  ring

/-- The estimate (6) for two retained classes. -/
private theorem pair_bound {V : Type*} [Fintype V] {G : SimpleGraph V} {h : ℝ} (hl : Large h)
    {Res : Finset V} {β : Blocks V}
    (hv : Valid G Res (Lp h) (Tp h) (rp h) β)
    (hsp : ∀ i, rp h - 1 ≤ i → i < Tp h → Sparse G Res (Lp h) β i)
    {i j : ℕ} (hri : rp h ≤ i) (hij : i ≤ j) (hjT : j ≤ Tp h)
    (hvi : exp h / h ^ 5 ≤ ((cls Res β i).card : ℝ))
    (hvj : exp h / h ^ 5 ≤ ((cls Res β j).card : ℝ)) :
    (adjCount G (cls Res β i) (cls Res β j) : ℝ)
      ≤ (alpha * i * j / Dp h ^ 2
            * Phi h (fun k => max 0 (log (exp h / (cls Res β k).card))) i j + h ^ 7 / exp h)
          * ((cls Res β i).card * (cls Res β j).card) := by
  set X := exp h with hX
  set D := Dp h with hDdef
  set T := Tp h with hTdef
  set L := Lp h with hLdef
  set r := rp h with hrdef
  let v : ℕ → ℝ := fun i => ((cls Res β i).card : ℝ)
  let l : ℕ → ℝ := fun i => max 0 (log (X / v i))
  change (adjCount G (cls Res β i) (cls Res β j) : ℝ)
      ≤ (alpha * i * j / D ^ 2 * Phi h l i j + h ^ 7 / X) * (v i * v j)
  change X / h ^ 5 ≤ v i at hvi
  change X / h ^ 5 ≤ v j at hvj
  have h0 := hl.pos
  have hbig := hl.big
  have h1h : (1 : ℝ) ≤ h := le_trans (by norm_num) hl.big
  have hlog1 := hl.one_le_log
  have hX0 : 0 < X := exp_pos h
  have hD := hl.D_bounds
  have hD0 : 0 < D := lt_of_lt_of_le (by positivity) hD.1
  have hr1 : 1 ≤ r := le_trans (by norm_num) hl.r_bounds.1
  have hrT : r ≤ T := hl.r_le_T
  have hTb := hl.T_bounds
  have hT3 := hl.T_le
  have hLb := hl.L_bounds
  have hαb := alpha_bounds
  have hXpow : ∀ (k : ℕ) (C : ℝ), k ≤ 12 → C ≤ 10 ^ 12 → C * h ^ k ≤ X :=
    fun k C hk hC => hl.pow_le hk hC
  have hv0i : 0 < v i := lt_of_lt_of_le (by positivity) hvi
  have hv0j : 0 < v j := lt_of_lt_of_le (by positivity) hvj
  have hine : (cls Res β i).Nonempty := card_pos.1 (Nat.cast_pos.1 hv0i)
  have hiT : i ≤ T := hij.trans hjT
  have hl0 : ∀ k, 0 ≤ l k := fun k => le_max_left _ _
  have hl5 : l i ≤ 5 * log h := by
    refine max_le (by positivity) ?_
    have h1 : X / v i ≤ h ^ 5 := by
      rw [div_le_iff₀ hv0i]
      have := hvi
      rw [div_le_iff₀ (by positivity)] at this
      linarith
    refine (log_le_log (div_pos hX0 hv0i) h1).trans_eq ?_
    rw [log_pow]; norm_num
  have herr : 0 ≤ h ^ 7 / X := by positivity
  have hvv : 0 ≤ v i * v j := mul_nonneg hv0i.le hv0j.le
  rcases lt_or_ge i T with hlt | hge
  swap
  · have hi' : i = T := le_antisymm hiT hge
    have hj' : j = T := le_antisymm hjT (hi' ▸ hij)
    have hTh : ¬ ((T : ℝ) ≤ h / 10) := by push Not; linarith [hTb.1]
    have hPhi : 1 ≤ Phi h l i j := by
      rw [hi', hj']
      unfold Phi
      rw [ite_eq_right hTh, ite_eq_right hTh, sub_self, zero_div, sub_zero, sub_zero]
      have := hl0 T
      have : 0 ≤ 50 * (1 + l T) / h := by positivity
      linarith
    have hco : 1 ≤ alpha * i * j / D ^ 2 := by
      rw [hi', hj', le_div_iff₀ (by positivity), one_mul]
      have h1 : D ≤ T / 2 := by linarith [hD.2, hTb.1]
      have h2 := pow_le_pow_left₀ hD0.le h1 2
      have h3 := mul_le_mul_of_nonneg_right hαb.1 (by positivity : (0 : ℝ) ≤ (T : ℝ) * T)
      nlinarith
    have h1 : (adjCount G (cls Res β i) (cls Res β j) : ℝ) ≤ v i * v j := by
      simp only [v]; exact_mod_cast adjCount_le G _ _
    refine h1.trans (le_mul_of_one_le_left hvv ?_)
    have := one_le_mul_of_one_le_of_one_le hco hPhi
    linarith
  have hTvj : (T : ℝ) + 1 ≤ v j := by
    refine le_trans ?_ hvj
    rw [le_div_iff₀ (by positivity)]
    have : (T : ℝ) + 1 ≤ 4 * h := by linarith
    refine (mul_le_mul_of_nonneg_right this (by positivity)).trans ?_
    refine le_trans (le_of_eq ?_) (hXpow 6 4 (by norm_num) (by norm_num))
    ring
  have hcard : i + 1 ≤ (cls Res β j).card := by
    have h1 : T + 1 ≤ (cls Res β j).card := by
      simp only [v] at hTvj; exact_mod_cast hTvj
    omega
  have hsp' := adjCount_le_of_sparse (hsp i (by omega) hlt) (A := cls Res β i)
    (B := cls Res β j) (cls_subset_below le_rfl) (cls_subset_elig hv.toPacking j) hine hcard
  refine hsp'.trans (mul_le_mul_of_nonneg_right (add_le_add ?_ ?_) hvv)
  swap
  · change (i : ℝ) / v j ≤ h ^ 7 / X
    rw [div_le_div_iff₀ hv0j hX0]
    have h1 : (i : ℝ) ≤ h ^ 2 := by
      have : (i : ℝ) ≤ T := by exact_mod_cast hiT
      nlinarith
    have h2 : X ≤ v j * h ^ 5 := by rwa [div_le_iff₀ (by positivity)] at hvj
    refine (mul_le_mul h1 h2 hX0.le (by positivity)).trans_eq ?_
    ring
  change ((L : ℝ) / v i) ^ (((i : ℝ) + 1)⁻¹) ≤ _
  have hL0 : (0 : ℝ) < L := lt_of_lt_of_le (by positivity) hLb.1
  have h1 : (L : ℝ) / v i ≤ exp (-(D - l i)) := by
    have h2 : log (X / v i) ≤ l i := le_max_right _ _
    rw [log_div hX0.ne' hv0i.ne', hX, log_exp] at h2
    have h3 : (L : ℝ) / v i = exp (log L - log (v i)) := by
      rw [exp_sub, exp_log hL0, exp_log hv0i]
    rw [h3]
    refine exp_le_exp.2 ?_
    have h4 : D = h - log L := rfl
    linarith
  refine (rpow_le_rpow (div_nonneg hL0.le hv0i.le) h1 (by positivity)).trans ?_
  rw [← exp_mul, ← div_eq_mul_inv]
  exact exp_le_Phi hl hri hij hjT (hl0 i) hl5

/-- Summing (6): the averaging over two independent indices. -/
private theorem phi_sum {h : ℝ} (h0 : 0 < h) (I : Finset ℕ) (w l : ℕ → ℝ)
    (hw0 : ∀ i ∈ I, 0 ≤ w i) (hl0 : ∀ i, 0 ≤ l i)
    (hJensen : ∀ j ∈ I, ∑ i ∈ I, w i * (l i - 1 / 600 * |(i : ℝ) - j|)
      ≤ (∑ i ∈ I, w i) * Klam) :
    ∑ i ∈ I, ∑ j ∈ I, w i * w j * Phi h l (min i j) (max i j)
      ≤ (∑ i ∈ I, w i) * (∑ i ∈ I, w i) * (1 + (50 + 100 * Klam) / h)
        - (∑ i ∈ I, w i) * (∑ i ∈ I.filter (fun i : ℕ => (i : ℝ) ≤ h / 10), w i) / 4 := by
  set B0 := ∑ i ∈ I, w i with hB0def
  set Q := ∑ i ∈ I.filter (fun i : ℕ => (i : ℝ) ≤ h / 10), w i with hQdef
  let Φ : ℕ → ℕ → ℝ := fun i j => Phi h l (min i j) (max i j)
  change ∑ i ∈ I, ∑ j ∈ I, w i * w j * Φ i j ≤ _
  let d : ℕ → ℕ → ℝ := fun i j => |(i : ℝ) - j|
  let e : ℕ → ℝ := fun i => if (i : ℝ) ≤ h / 10 then 1 else 0
  have hpt : ∀ i ∈ I, ∀ j ∈ I, Φ i j ≤ 1 - d i j / (6 * h) - e i / 4
      + 50 * (1 + l i + l j) / h := by
    intro i _ j _
    have hd : ((max i j : ℕ) : ℝ) - (min i j : ℕ) = d i j := by
      rcases le_total i j with hij | hij
      · have : (i : ℝ) ≤ j := by exact_mod_cast hij
        simp only [d, max_eq_right hij, min_eq_left hij]
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      · have : (j : ℝ) ≤ i := by exact_mod_cast hij
        simp only [d, max_eq_left hij, min_eq_right hij]
        rw [abs_of_nonneg (by linarith)]
    have he1 : e i ≤ 1 := by simp only [e]; split_ifs <;> norm_num
    have hsum0 : 0 ≤ 50 * (1 + l i + l j) / h := by
      have := hl0 i; have := hl0 j; positivity
    have hlm : l (min i j) ≤ l i + l j := by
      have := hl0 i; have := hl0 j
      rcases min_choice i j with e' | e' <;> rw [e'] <;> linarith
    simp only [Φ, Phi, hd]
    split_ifs with hm'
    · linarith
    · have hie : e i = 0 := by
        refine ite_eq_right fun hi' => hm' (le_trans ?_ hi')
        exact_mod_cast min_le_left i j
      have : 50 * (1 + l (min i j)) / h ≤ 50 * (1 + l i + l j) / h :=
        div_le_div_of_nonneg_right (by linarith) h0.le
      rw [hie]
      linarith
  have h1 : ∑ i ∈ I, ∑ j ∈ I, w i * w j * Φ i j
      ≤ ∑ i ∈ I, ∑ j ∈ I, w i * w j * (1 - d i j / (6 * h) - e i / 4
        + 50 * (1 + l i + l j) / h) :=
    sum_le_sum fun i hi => sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_left (hpt i hi j hj) (mul_nonneg (hw0 i hi) (hw0 j hj))
  set D1 := ∑ i ∈ I, ∑ j ∈ I, w i * w j * d i j with hD1
  set M := ∑ i ∈ I, w i * l i with hM
  have h2 : ∑ i ∈ I, ∑ j ∈ I, w i * w j * (1 - d i j / (6 * h) - e i / 4
        + 50 * (1 + l i + l j) / h)
      = B0 * B0 * (1 + 50 / h) - D1 / (6 * h) - (∑ i ∈ I, w i * e i) * B0 / 4
        + 50 / h * (M * B0 + B0 * M) := by
    have : ∀ i j : ℕ, w i * w j * (1 - d i j / (6 * h) - e i / 4 + 50 * (1 + l i + l j) / h)
        = (w i * w j) * (1 + 50 / h) - (w i * w j * d i j) / (6 * h)
          - (w i * e i) * w j / 4
          + 50 / h * ((w i * l i) * w j + w i * (w j * l j)) := by
      intro i j; ring
    simp only [this, sum_add_distrib, sum_sub_distrib, ← sum_div, ← mul_sum, ← sum_mul]
    rw [← hB0def, ← hM, hD1]
  have h3 : ∑ i ∈ I, w i * e i = Q := by
    rw [hQdef, sum_filter]
    refine sum_congr rfl fun i _ => ?_
    simp only [e, mul_ite, mul_one, mul_zero]
  have h4 : B0 * M - D1 / 600 ≤ Klam * (B0 * B0) := by
    have h5 : ∑ j ∈ I, w j * (∑ i ∈ I, w i * (l i - 1 / 600 * d i j))
        ≤ ∑ j ∈ I, w j * (B0 * Klam) :=
      sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hJensen j hj) (hw0 j hj)
    have h6 : ∀ j ∈ I, w j * (∑ i ∈ I, w i * (l i - 1 / 600 * d i j))
        = w j * M - (∑ i ∈ I, w i * w j * d i j) / 600 := by
      intro j _
      have : ∀ i, w i * (l i - 1 / 600 * d i j) = w i * l i - (w i * d i j) / 600 :=
        fun i => by ring
      simp only [this, sum_sub_distrib, ← sum_div]
      have e : w j * ∑ i ∈ I, w i * d i j = ∑ i ∈ I, w i * w j * d i j := by
        rw [mul_sum]
        exact sum_congr rfl fun i _ => by ring
      rw [← hM, mul_sub, mul_div_assoc', e]
    rw [sum_congr rfl h6, sum_sub_distrib, ← sum_mul, ← hB0def, ← sum_div, sum_comm,
      ← hD1, ← sum_mul, ← hB0def] at h5
    linarith
  have h7 : 50 / h * (M * B0 + B0 * M) ≤ 100 * Klam / h * (B0 * B0) + D1 / (6 * h) := by
    have h8 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 100 / h)
    have e1 : 50 / h * (M * B0 + B0 * M) = 100 / h * (B0 * M - D1 / 600) + D1 / (6 * h) := by
      field_simp
      ring
    have e2 : 100 / h * (Klam * (B0 * B0)) = 100 * Klam / h * (B0 * B0) := by ring
    linarith
  refine h1.trans ?_
  rw [h2, h3]
  have e : B0 * B0 * (1 + (50 + 100 * Klam) / h)
      = B0 * B0 * (1 + 50 / h) + 100 * Klam / h * (B0 * B0) := by ring
  linarith

/-- Solving the quadratic inequality at the end of Section 5. -/
private theorem final_step {h X D P : ℝ} (hl : Large h) (hX : 0 ≤ X) (hD0 : 0 ≤ D)
    (hDh : D ≤ h) (hP : 0 ≤ P)
    (hmain : 2 * X ^ 2 ≤ alpha * P ^ 2 / D ^ 2 + E0 * (X ^ 2 / h)) (hD : 0 < D) :
    cst * X * (D - E0) ≤ P := by
  have h0 := hl.pos
  have hα := alpha_pos
  have hE0 : 0 ≤ E0 := by
    have := Klam_nonneg
    unfold E0; positivity
  set t := E0 / (2 * h) with ht
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := by
    rw [ht, div_le_one (by positivity)]
    linarith [hl.E]
  have hP2 : (cst * X * D) ^ 2 * (1 - t) ≤ (P : ℝ) ^ 2 := by
    have h1 : 2 * X ^ 2 - E0 * (X ^ 2 / h) ≤ alpha * P ^ 2 / D ^ 2 := by linarith
    rw [le_div_iff₀ (by positivity)] at h1
    have e : (2 * X ^ 2 - E0 * (X ^ 2 / h)) * D ^ 2
        = alpha * ((cst * X * D) ^ 2 * (1 - t)) := by
      have h2 := alpha_mul_cst_sq
      rw [ht]
      have e3 : alpha * ((cst * X * D) ^ 2 * (1 - E0 / (2 * h)))
          = (alpha * cst ^ 2) * ((X * D) ^ 2 * (1 - E0 / (2 * h))) := by ring
      rw [e3, h2]
      field_simp
    rw [e] at h1
    exact le_of_mul_le_mul_left h1 hα
  have hfin : cst * X * D * (1 - t) ≤ P := by
    refine (sq_le_sq₀ (mul_nonneg (mul_nonneg (mul_nonneg cst_pos.le hX) hD0)
      (by linarith)) hP).1 (le_trans ?_ hP2)
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [sq]
    exact mul_le_of_le_one_left (by linarith) (by linarith)
  have hlast : cst * X * (D - E0) ≤ cst * X * D * (1 - t) := by
    have h1 : D * t ≤ E0 := by
      have h2 := mul_le_mul_of_nonneg_right hDh ht0
      have e : h * t = E0 / 2 := by rw [ht]; field_simp
      linarith
    have e : cst * X * D * (1 - t) = cst * X * (D - D * t) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg cst_pos.le hX)
  linarith

/-- The arithmetic which combines the estimates of Section 5. -/
private theorem assemble {h X D B0 B P Rc Q r L T ERU ERW EWW : ℝ} (hl : Large h)
    (hX : X = exp h) (hD1 : 0.98 * h ≤ D) (hD2 : D ≤ h) (hr100 : 100 ≤ r) (hB00 : 0 ≤ B0)
    (hB0low : X * h / 2 ≤ B0) (hB0B : B0 ≤ B) (hBP' : B ≤ P) (hP3 : P ≤ 3 * X * h)
    (hR0 : 0 ≤ Rc) (hRc : Rc ≤ X / (300 * h)) (hQ0 : 0 ≤ Q) (hLb : L ≤ 1001 * h ^ 2)
    (hL0 : 0 ≤ L) (hcount : (L - T) * Rc ≤ B) (hTL : 900 * h ^ 2 ≤ L - T)
    (hmain : 2 * X ^ 2 ≤ X ^ 2 / h + 2 * ERU + 2 * ERW + EWW)
    (hERU : ERU ≤ Rc * (2 * L + 2 * (P - B)))
    (hERW : ERW ≤ Rc * (Q / r + 10 * B0 / h))
    (hEWW : EWW ≤ alpha / D ^ 2 * (B0 * B0 * (1 + (50 + 100 * Klam) / h) - B0 * Q / 4)
      + X ^ 2 / h) :
    2 * X ^ 2 ≤ alpha * P ^ 2 / D ^ 2 + E0 * (X ^ 2 / h) := by
  have h0 := hl.pos
  have hbig := hl.big
  have hα := alpha_pos
  have hαb := alpha_bounds
  have hK := Klam_nonneg
  have hX0 : 0 < X := hX ▸ exp_pos h
  have hD0 : 0 < D := lt_of_lt_of_le (by positivity) hD1
  have hD : 0.98 * h ≤ D ∧ D ≤ h := ⟨hD1, hD2⟩
  have hBB : 0 ≤ B := hB00.trans hB0B
  have hXpow : ∀ (k : ℕ) (C : ℝ), k ≤ 12 → C ≤ 10 ^ 12 → C * h ^ k ≤ X :=
    fun k C hk hC => hX ▸ hl.pow_le hk hC
  have hRW' : 2 * ERW ≤ alpha / D ^ 2 * (B0 * Q / 4) + X ^ 2 / h := by
    have h1 := hERW
    have h2 : 2 * (Rc * (Q / r)) ≤ alpha / D ^ 2 * (B0 * Q / 4) := by
      have h3 : 8 * Rc * D ^ 2 ≤ alpha * r * B0 := by
        have h4 : Rc * D ^ 2 ≤ X / (300 * h) * h ^ 2 :=
          mul_le_mul hRc (pow_le_pow_left₀ hD0.le hD.2 2) (sq_nonneg _) (by positivity)
        have e : X / (300 * h) * h ^ 2 = X * h / 300 := by field_simp
        have h5 : 1 / 2 * 100 ≤ alpha * r := mul_le_mul hαb.1 hr100 (by norm_num) hα.le
        have h6 : 1 / 2 * 100 * (X * h / 2) ≤ alpha * r * B0 :=
          mul_le_mul h5 hB0low (by positivity) (by positivity)
        have : 0 ≤ X * h := by positivity
        linarith
      have h7 := mul_le_mul_of_nonneg_right h3 hQ0
      have hr0 : (0 : ℝ) < r := by linarith
      have e1 : 2 * (Rc * (Q / r))
          = (8 * Rc * D ^ 2 * Q) / (4 * D ^ 2 * r) := by field_simp; ring
      have e2 : alpha / D ^ 2 * (B0 * Q / 4) = (alpha * r * B0 * Q) / (4 * D ^ 2 * r) := by
        field_simp
      rw [e1, e2]
      exact div_le_div_of_nonneg_right h7 (by positivity)
    have h8 : 2 * (Rc * (10 * B0 / h)) ≤ X ^ 2 / h := by
      have h9 : B0 ≤ 3 * X * h := hB0B.trans (hBP'.trans hP3)
      have := mul_le_mul hRc h9 hB00 (by positivity : 0 ≤ X / (300 * h))
      have e : X / (300 * h) * (3 * X * h) = X ^ 2 / 100 := by field_simp; ring
      have e2 : 2 * (Rc * (10 * B0 / h)) = 20 * (Rc * B0) / h := by ring
      rw [e2]
      refine div_le_div_of_nonneg_right ?_ h0.le
      have : 0 ≤ X ^ 2 := by positivity
      linarith
    have e3 : Rc * (Q / r + 10 * B0 / h)
        = Rc * (Q / r) + Rc * (10 * B0 / h) := by ring
    linarith
  have hRU' : 2 * ERU ≤ X ^ 2 / h + 4 * Rc * (P - B) := by
    have h1 := hERU
    have h2 : 4 * (Rc * L) ≤ X ^ 2 / h := by
      have h3 : Rc * L ≤ X / (300 * h) * (1001 * h ^ 2) :=
        mul_le_mul hRc hLb hL0 (by positivity)
      have e : X / (300 * h) * (1001 * h ^ 2) = 1001 / 300 * (X * h) := by field_simp
      rw [le_div_iff₀ h0]
      have h4 := mul_le_mul_of_nonneg_left (hXpow 2 16 (by norm_num) (by norm_num)) hX0.le
      have h5 := mul_le_mul_of_nonneg_right h3 h0.le
      rw [e] at h5
      nlinarith [(by positivity : (0 : ℝ) ≤ X * h ^ 2)]
    linarith
  have hfinal : 2 * X ^ 2 ≤ alpha * B0 ^ 2 / D ^ 2 + 4 * Rc * (P - B)
      + E0 * (X ^ 2 / h) := by
    have h2 : alpha / D ^ 2 * (B0 * B0 * ((50 + 100 * Klam) / h))
        ≤ 6 * (50 + 100 * Klam) * (X ^ 2 / h) := by
      have h3 : alpha / D ^ 2 * (B0 * B0) ≤ 6 * X ^ 2 := by
        have h4 : B0 ≤ 3 * X * h := hB0B.trans (hBP'.trans hP3)
        have h5 : B0 * B0 ≤ 3 * X * h * (3 * X * h) := mul_le_mul h4 h4 hB00 (by positivity)
        have h6 : (0.98 * h) ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (by positivity) hD.1 2
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        have h7 : alpha * (B0 * B0) ≤ 11 / 20 * (3 * X * h * (3 * X * h)) :=
          mul_le_mul hαb.2 h5 (mul_nonneg hB00 hB00) (by norm_num)
        have h8 := mul_le_mul_of_nonneg_left h6 (by positivity : (0 : ℝ) ≤ 6 * X ^ 2)
        nlinarith [(by positivity : (0 : ℝ) ≤ X ^ 2 * h ^ 2)]
      have h9 := mul_le_mul_of_nonneg_right h3
        (by positivity : 0 ≤ (50 + 100 * Klam) / h)
      refine le_trans (le_of_eq (by ring)) (h9.trans_eq (by ring))
    have e1 : alpha / D ^ 2 * (B0 * B0 * (1 + (50 + 100 * Klam) / h) - B0 * Q / 4)
        = alpha * B0 ^ 2 / D ^ 2 + alpha / D ^ 2 * (B0 * B0 * ((50 + 100 * Klam) / h))
          - alpha / D ^ 2 * (B0 * Q / 4) := by ring
    have e2 : E0 * (X ^ 2 / h) = 6 * (X ^ 2 / h) + 6 * (50 + 100 * Klam) * (X ^ 2 / h) := by
      unfold E0; ring
    have : 0 ≤ X ^ 2 / h := by positivity
    linarith
  have hsq : alpha * B0 ^ 2 / D ^ 2 + 4 * Rc * (P - B) ≤ alpha * P ^ 2 / D ^ 2 := by
    have h1 : 4 * Rc ≤ 2 * alpha * B / D ^ 2 := by
      have h2 := hcount
      have h3 : 900 * h ^ 2 * Rc ≤ B :=
        le_trans (mul_le_mul_of_nonneg_right hTL hR0) h2
      have h4 : Rc * D ^ 2 ≤ Rc * h ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hD0.le hD.2 2) hR0
      have h5 := mul_le_mul_of_nonneg_right hαb.1 hBB
      rw [le_div_iff₀ (by positivity)]
      have : (0 : ℝ) ≤ Rc * h ^ 2 := by positivity
      linarith
    have h6 := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ P - B)
    have h7 : B0 ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ hB00 hB0B 2
    have h8 : alpha * B0 ^ 2 / D ^ 2 ≤ alpha * B ^ 2 / D ^ 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h7 hα.le) (by positivity)
    have h9 : alpha * B ^ 2 / D ^ 2 + 2 * alpha * B / D ^ 2 * (P - B)
        = alpha * P ^ 2 / D ^ 2 - alpha * (P - B) ^ 2 / D ^ 2 := by ring
    have h10 : 0 ≤ alpha * (P - B) ^ 2 / D ^ 2 := by positivity
    linarith
  have := hfinal.trans (add_le_add hsq le_rfl)
  exact this

set_option maxHeartbeats 1000000 in
-- the whole summation of Section 5 is one long chain of estimates
/-- The summation of Section 5: either way some threshold `P ≥ cX(D - E0)` is attained. -/
theorem sharp_core {V : Type*} [Fintype V] {G : SimpleGraph V} {h : ℝ} (hl : Large h)
    (hm : (G.edgeFinset.card : ℝ) = exp h ^ 2)
    (hn : (Fintype.card V : ℝ) ≤ 10 * exp h * h)
    {x : V} {Y : Finset V} (hY : Y.card = Tp h * Lp h) (hxY : ∀ y ∈ Y, G.Adj x y)
    {Res : Finset V} (hRes : Res = insert x Y)
    {β : Blocks V} (hv : Valid G Res (Lp h) (Tp h) (rp h) β)
    (hsp : ∀ i, rp h - 1 ≤ i → i < Tp h → Sparse G Res (Lp h) β i) :
    ∃ P : ℕ, (∀ k ≤ P, HasBilevelSize G k) ∧ cst * exp h * (Dp h - E0) ≤ P := by
  obtain ⟨P, hfill, hBP, hRU⟩ := exists_after_moves hv hRes hY.ge hxY
  refine ⟨P, hfill, ?_⟩
  by_contra hcon
  push Not at hcon
  set X := exp h with hX
  set D := Dp h with hDdef
  set T := Tp h with hTdef
  set L := Lp h with hLdef
  set r := rp h with hrdef
  set R := roots β with hRdef
  set U := unused Res β with hUdef
  set n := Fintype.card V with hndef
  have h0 := hl.pos
  have hbig := hl.big
  have h1h : (1 : ℝ) ≤ h := le_trans (by norm_num) hbig
  have hlog := hl.log_le
  have hlog1 := hl.one_le_log
  have hX0 : 0 < X := exp_pos h
  have hD := hl.D_bounds
  have hD0 : 0 < D := lt_of_lt_of_le (by positivity) hD.1
  have hr := hl.r_bounds
  have hr100 : (100 : ℝ) ≤ r := by exact_mod_cast hr.1
  have hrT : r ≤ T := hl.r_le_T
  have hTb := hl.T_bounds
  have hT3 := hl.T_le
  have hLb := hl.L_bounds
  have hTL := hl.T_lt_L
  have hα := alpha_pos
  have hαb := alpha_bounds
  have hc := cst_bounds
  have hK := Klam_nonneg
  have hE0 : 0 ≤ E0 := by unfold E0; positivity
  have hXpow : ∀ (k : ℕ) (C : ℝ), k ≤ 12 → C ≤ 10 ^ 12 → C * h ^ k ≤ X :=
    fun k C hk hC => hl.pow_le hk hC
  have hP3 : (P : ℝ) ≤ 3 * X * h := by
    have h1 : cst * X * (D - E0) ≤ cst * X * h :=
      mul_le_mul_of_nonneg_left (by linarith [hD.2]) (mul_nonneg cst_pos.le hX0.le)
    have h2 : cst * X * h ≤ 2 * X * h := by
      have := mul_le_mul_of_nonneg_right hc.2 (by positivity : 0 ≤ X * h)
      linarith
    have : 0 ≤ X * h := by positivity
    linarith
  set B := total β with hBdef
  have hBP' : (B : ℝ) ≤ P := by exact_mod_cast hBP
  -- the retained classes
  let v : ℕ → ℝ := fun i => ((cls Res β i).card : ℝ)
  set I := (Icc r T).filter (fun i => X / h ^ 5 ≤ v i) with hIdef
  have hIr : ∀ i ∈ I, r ≤ i ∧ i ≤ T ∧ X / h ^ 5 ≤ v i := by
    intro i hi
    rw [hIdef, mem_filter, mem_Icc] at hi
    exact ⟨hi.1.1, hi.1.2, hi.2⟩
  have hr1 : 1 ≤ r := le_trans (by norm_num) hr.1
  have hv0 : ∀ i ∈ I, 0 < v i := fun i hi =>
    lt_of_lt_of_le (by positivity) (hIr i hi).2.2
  have hine : ∀ i ∈ I, (cls Res β i).Nonempty := fun i hi =>
    card_pos.1 (Nat.cast_pos.1 (hv0 i hi))
  set S := (range (T + 1)).filter (fun i => i ∉ I ∧ i ≠ 0) with hSdef
  set Z := Res ∪ S.biUnion (cls Res β) with hZdef
  set W := I.biUnion (cls Res β) with hWdef
  set N := U ∪ W with hNdef
  have hcover : (univ : Finset V) ⊆ Z ∪ (R ∪ N) := by
    intro y _
    by_cases h1 : y ∈ Res
    · exact mem_union_left _ (mem_union_left _ h1)
    by_cases h2 : y ∈ R
    · exact mem_union_right _ (mem_union_left _ h2)
    have h3 : y ∈ elig Res β := by
      rw [elig, Finset.mem_sdiff, mem_union]
      exact ⟨mem_univ _, not_or.2 ⟨h1, h2⟩⟩
    rw [← biUnion_cls hv.toPacking hr1, mem_biUnion] at h3
    obtain ⟨i, hi, hyi⟩ := h3
    by_cases hi0 : i = 0
    · subst hi0
      refine mem_union_right _ (mem_union_right _ (mem_union_left _ ?_))
      simpa [cls, ← hUdef] using hyi
    by_cases hiI : i ∈ I
    · exact mem_union_right _ (mem_union_right _ (mem_union_right _
        (mem_biUnion.2 ⟨i, hiI, hyi⟩)))
    exact mem_union_left _ (mem_union_right _ (mem_biUnion.2
      ⟨i, mem_filter.2 ⟨hi, hiI, hi0⟩, hyi⟩))
  -- decomposition of the ordered adjacent pairs
  have hdec : adjCount G univ univ ≤ 2 * (Z.card * n) + R.card * R.card + 2 * adjCount G R U
      + 2 * adjCount G R W + 2 * adjCount G U N + adjCount G W W := by
    have h1 := adjCount_mono G hcover hcover
    have h2 := adjCount_union_le G Z (R ∪ N) (Z ∪ (R ∪ N))
    have h3 := adjCount_union_le' G Z (R ∪ N) (R ∪ N)
    have h4 : adjCount G Z (Z ∪ (R ∪ N)) ≤ Z.card * n :=
      (adjCount_le G _ _).trans (Nat.mul_le_mul_left _ (card_le_univ _))
    have h5 : adjCount G (R ∪ N) Z ≤ Z.card * n := by
      rw [adjCount_comm]
      exact (adjCount_le G _ _).trans (Nat.mul_le_mul_left _ (card_le_univ _))
    have h6 := adjCount_union_le G R N (R ∪ N)
    have h7 := adjCount_union_le' G R N R
    have h8 := adjCount_union_le' G R N N
    have h9 : adjCount G N R = adjCount G R N := adjCount_comm G _ _
    have h10 : adjCount G R N ≤ adjCount G R U + adjCount G R W := adjCount_union_le' G _ _ _
    have h11 : adjCount G N N ≤ adjCount G U N + adjCount G W N := adjCount_union_le G _ _ _
    have h12 : adjCount G W N ≤ adjCount G W U + adjCount G W W := adjCount_union_le' G _ _ _
    have h13 : adjCount G W U ≤ adjCount G U N := by
      rw [adjCount_comm]; exact adjCount_mono G Subset.rfl subset_union_right
    have h14 : adjCount G R R ≤ R.card * R.card := adjCount_le G _ _
    omega
  have hall : (adjCount G univ univ : ℝ) = 2 * X ^ 2 := by
    rw [adjCount_univ, ← hm]; push_cast; ring
  -- the reserve and the small classes
  have hZc : (Z.card : ℝ) ≤ 5 * X / h ^ 4 := by
    have h1 : Z.card ≤ Res.card + ∑ i ∈ S, (cls Res β i).card :=
      (card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _)
    have h2 : (Res.card : ℝ) ≤ T * L + 1 := by
      have := card_insert_le x Y
      rw [← hRes, hY] at this
      exact_mod_cast this
    have h3 : ∀ i ∈ S, v i ≤ X / h ^ 5 := by
      intro i hi
      rw [hSdef, mem_filter, mem_range] at hi
      obtain ⟨hiT, hiI, hi0⟩ := hi
      by_cases hir : r ≤ i
      · by_contra hcon'
        exact hiI (mem_filter.2 ⟨mem_Icc.2 ⟨hir, by omega⟩, (not_le.1 hcon').le⟩)
      · have : cls Res β i = ∅ := by
          have e : β.filter (fun b => b.1.card = i) = ∅ :=
            filter_eq_empty_iff.2 fun b hb e => hir (e ▸ hv.low b hb)
          rw [cls, ite_eq_right hi0, e, biUnion_empty]
        simp only [v, this, card_empty, Nat.cast_zero]
        positivity
    have h4 : ∑ i ∈ S, v i ≤ (T + 1) * (X / h ^ 5) := by
      refine (sum_le_card_nsmul _ _ _ h3).trans ?_
      rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have : S.card ≤ T + 1 := (card_filter_le _ _).trans (card_range _).le
      exact_mod_cast this
    have h5 : (T : ℝ) * L + 1 ≤ X / h ^ 4 := by
      rw [le_div_iff₀ (by positivity)]
      have h6 := hl.TL_le
      have h7 : (1 : ℝ) ≤ h ^ 3 := one_le_pow₀ h1h
      have h8 : (T : ℝ) * L + 1 ≤ 3004 * h ^ 3 := by linarith
      refine (mul_le_mul_of_nonneg_right h8 (by positivity)).trans ?_
      refine le_trans (le_of_eq ?_) (hXpow 7 3004 (by norm_num) (by norm_num))
      ring
    have h9 : ((T : ℝ) + 1) * (X / h ^ 5) ≤ 4 * X / h ^ 4 := by
      have : (T : ℝ) + 1 ≤ 4 * h := by linarith
      refine (mul_le_mul_of_nonneg_right this (by positivity)).trans_eq ?_
      field_simp
    have h10 : (Z.card : ℝ) ≤ Res.card + ∑ i ∈ S, v i := by
      simp only [v]; exact_mod_cast h1
    have e : 5 * X / h ^ 4 = X / h ^ 4 + 4 * X / h ^ 4 := by ring
    linarith
  have hRc : (R.card : ℝ) ≤ X / (300 * h) := by
    have h1 : ((L : ℝ) - T) * R.card ≤ B := by
      have := hv.count
      rw [← Nat.cast_sub hTL.1.le]
      exact_mod_cast this
    have h2 : 900 * h ^ 2 * R.card ≤ 3 * X * h :=
      le_trans (mul_le_mul_of_nonneg_right hTL.2 (Nat.cast_nonneg _))
        (h1.trans (hBP'.trans hP3))
    rw [le_div_iff₀ (by positivity)]
    have h3 : (R.card : ℝ) * (300 * h) * (3 * h) ≤ X * (3 * h) := by nlinarith
    exact le_of_mul_le_mul_right h3 (by positivity)
  have hNn : (N.card : ℝ) ≤ n := by exact_mod_cast card_le_univ N
  -- pairs between the unused vertices and the other non-roots
  have hUN : (adjCount G U N : ℝ) ≤ 200 * X ^ 2 / h ^ 3 :=
    unused_pairs hl hn hsp subset_union_left
      (union_subset (by
          have := cls_subset_elig hv.toPacking 0
          simpa [cls, ← hUdef] using this)
        (biUnion_subset.2 fun i _ => cls_subset_elig hv.toPacking i))
  have hjunk : 2 * ((Z.card : ℝ) * n) + (R.card : ℝ) * R.card + 2 * adjCount G U N
      ≤ X ^ 2 / h := by
    have h1 : (Z.card : ℝ) * n ≤ 5 * X / h ^ 4 * (10 * X * h) :=
      mul_le_mul hZc hn (Nat.cast_nonneg _) (by positivity)
    have h2 : (R.card : ℝ) * R.card ≤ X / (300 * h) * (X / (300 * h)) :=
      mul_le_mul hRc hRc (Nat.cast_nonneg _) (by positivity)
    have h3 : 2 * (5 * X / h ^ 4 * (10 * X * h)) + X / (300 * h) * (X / (300 * h))
        + 2 * (200 * X ^ 2 / h ^ 3)
        = X ^ 2 / h * (500 / h ^ 2 + 1 / (90000 * h)) := by field_simp; ring
    have h4 : 500 / h ^ 2 + 1 / (90000 * h) ≤ 1 := by
      have h5 : 500 / h ^ 2 ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      have h6 : 1 / (90000 * h) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      linarith
    have h7 := mul_le_of_le_one_right (by positivity : 0 ≤ X ^ 2 / h) h4
    linarith
  -- main terms
  let w : ℕ → ℝ := fun i => i * v i
  set B0 := ∑ i ∈ I, w i with hB0def
  have hw0 : ∀ i ∈ I, 0 < w i := fun i hi =>
    mul_pos (by exact_mod_cast lt_of_lt_of_le hr1 (hIr i hi).1) (hv0 i hi)
  have hB0B : B0 ≤ B := by
    have h1 := total_eq_sum_cls hv.toPacking hr1
    have h2 : B0 ≤ ∑ i ∈ range (T + 1), w i := by
      refine sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun i _ _ =>
        mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have := (hIr i hi).2.1
      exact mem_range.2 (by omega)
    refine h2.trans (le_of_eq ?_)
    have h3 : B = ∑ i ∈ range (T + 1), i * (cls Res β i).card := h1
    rw [h3]
    simp only [w, v, Nat.cast_sum, Nat.cast_mul]
  have hB00 : 0 ≤ B0 := sum_nonneg fun i hi => (hw0 i hi).le
  let l : ℕ → ℝ := fun i => max 0 (log (X / v i))
  have hl0 : ∀ i, 0 ≤ l i := fun i => le_max_left _ _
  have hl5 : ∀ i ∈ I, l i ≤ 5 * log h := by
    intro i hi
    refine max_le (by positivity) ?_
    have h1 : X / v i ≤ h ^ 5 := by
      rw [div_le_iff₀ (hv0 i hi)]
      have := (hIr i hi).2.2
      rw [div_le_iff₀ (by positivity)] at this
      linarith
    refine (log_le_log (div_pos hX0 (hv0 i hi)) h1).trans_eq ?_
    rw [log_pow]; norm_num
  have hsumv : ∑ i ∈ I, v i ≤ n := by
    have h1 : (∑ i ∈ I, (cls Res β i).card) = W.card := by
      rw [hWdef, card_biUnion]
      exact fun i _ j _ hij => disjoint_cls hv.toPacking hij
    have h2 : W.card ≤ n := card_le_univ W
    simp only [v]
    exact_mod_cast h1 ▸ h2
  have hpairle : ∀ i ∈ I, ∀ j ∈ I, i ≤ j →
      (adjCount G (cls Res β i) (cls Res β j) : ℝ)
        ≤ (alpha * i * j / D ^ 2 * Phi h l i j + h ^ 7 / X) * (v i * v j) := by
    intro i hi j hj hij
    exact pair_bound hl hv hsp (hIr i hi).1 hij (hIr j hj).2.1 (hIr i hi).2.2 (hIr j hj).2.2
  let Φ : ℕ → ℕ → ℝ := fun i j => Phi h l (min i j) (max i j)
  have hpair : ∀ i ∈ I, ∀ j ∈ I, (adjCount G (cls Res β i) (cls Res β j) : ℝ)
      ≤ alpha / D ^ 2 * (w i * w j * Φ i j) + h ^ 7 / X * (v i * v j) := by
    intro i hi j hj
    rcases le_total i j with hij | hij
    · refine (hpairle i hi j hj hij).trans_eq ?_
      simp only [Φ, w, min_eq_left hij, max_eq_right hij]
      ring
    · rw [adjCount_comm]
      refine (hpairle j hj i hi hij).trans_eq ?_
      simp only [Φ, w, min_eq_right hij, max_eq_left hij]
      ring
  have hWW : (adjCount G W W : ℝ)
      ≤ alpha / D ^ 2 * (∑ i ∈ I, ∑ j ∈ I, w i * w j * Φ i j) + X ^ 2 / h := by
    have h1 : adjCount G W W
        = ∑ i ∈ I, ∑ j ∈ I, adjCount G (cls Res β i) (cls Res β j) := by
      have hd : (I : Set ℕ).PairwiseDisjoint (cls Res β) :=
        fun i _ j _ hij => disjoint_cls hv.toPacking hij
      rw [hWdef, adjCount_biUnion_left G _ _ _ hd]
      exact sum_congr rfl fun i _ => adjCount_biUnion_right G _ _ _ hd
    have h2 : (adjCount G W W : ℝ) ≤ ∑ i ∈ I, ∑ j ∈ I,
        (alpha / D ^ 2 * (w i * w j * Φ i j) + h ^ 7 / X * (v i * v j)) := by
      rw [h1]
      push_cast
      exact sum_le_sum fun i hi => sum_le_sum fun j hj => hpair i hi j hj
    have h3 : ∑ i ∈ I, ∑ j ∈ I,
        (alpha / D ^ 2 * (w i * w j * Φ i j) + h ^ 7 / X * (v i * v j))
        = alpha / D ^ 2 * (∑ i ∈ I, ∑ j ∈ I, w i * w j * Φ i j)
          + h ^ 7 / X * ((∑ i ∈ I, v i) * (∑ j ∈ I, v j)) := by
      simp only [sum_add_distrib, ← mul_sum, sum_mul]
    have h4 : h ^ 7 / X * ((∑ i ∈ I, v i) * (∑ j ∈ I, v j)) ≤ X ^ 2 / h := by
      have h5 : 0 ≤ ∑ i ∈ I, v i := sum_nonneg fun i hi => (hv0 i hi).le
      have h6 := hsumv.trans hn
      refine (mul_le_mul_of_nonneg_left (mul_le_mul h6 h6 h5 (by positivity))
        (by positivity)).trans ?_
      have e : h ^ 7 / X * (10 * X * h * (10 * X * h)) = X * (100 * h ^ 10) / h := by
        field_simp
        ring
      rw [e, sq]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hXpow 10 100 (by norm_num) (by norm_num)) hX0.le) h0.le
    linarith
  have hRW : (adjCount G R W : ℝ) ≤ R.card * ∑ i ∈ I, v i := by
    have h1 : adjCount G R W ≤ R.card * W.card := adjCount_le G _ _
    have h2 : W.card = ∑ i ∈ I, (cls Res β i).card := by
      rw [hWdef, card_biUnion]
      exact fun i _ j _ hij => disjoint_cls hv.toPacking hij
    rw [h2] at h1
    simp only [v]
    exact_mod_cast h1
  have hmain : 2 * X ^ 2 ≤ X ^ 2 / h + 2 * adjCount G R U + 2 * adjCount G R W
      + adjCount G W W := by
    have h1 : (adjCount G univ univ : ℝ) ≤ 2 * ((Z.card : ℝ) * n) + (R.card : ℝ) * R.card
        + 2 * adjCount G R U + 2 * adjCount G R W + 2 * adjCount G U N + adjCount G W W := by
      exact_mod_cast hdec
    linarith
  -- first, the retained weight is large
  have hB0low : X * h / 2 ≤ B0 := by
    by_contra hlow
    push Not at hlow
    have hPhi2 : ∀ i ∈ I, ∀ j ∈ I, Φ i j ≤ 2 := by
      intro i hi j hj
      have hmin : min i j ∈ I := by rcases min_choice i j with e | e <;> rw [e] <;> assumption
      have h1 : ((min i j : ℕ) : ℝ) ≤ (max i j : ℕ) := by exact_mod_cast min_le_max
      have h2 : 0 ≤ (((max i j : ℕ) : ℝ) - (min i j : ℕ)) / (6 * h) :=
        div_nonneg (by linarith) (by positivity)
      have h3 : 50 * (1 + l (min i j)) / h ≤ 1 := by
        rw [div_le_one h0]
        have := hl5 _ hmin
        linarith
      simp only [Φ, Phi]
      split_ifs <;> linarith
    have h1 : ∑ i ∈ I, ∑ j ∈ I, w i * w j * Φ i j ≤ 2 * (B0 * B0) := by
      have : ∑ i ∈ I, ∑ j ∈ I, w i * w j * Φ i j ≤ ∑ i ∈ I, ∑ j ∈ I, w i * w j * 2 :=
        sum_le_sum fun i hi => sum_le_sum fun j hj =>
          mul_le_mul_of_nonneg_left (hPhi2 i hi j hj) (mul_nonneg (hw0 i hi).le (hw0 j hj).le)
      refine this.trans_eq ?_
      simp only [← sum_mul, ← mul_sum]
      rw [← hB0def]; ring
    have h2 : alpha / D ^ 2 * (2 * (B0 * B0)) ≤ 3 / 10 * X ^ 2 := by
      have h3 : B0 * B0 ≤ X * h / 2 * (X * h / 2) :=
        mul_le_mul hlow.le hlow.le hB00 (by positivity)
      have h4 : (0.98 * h) ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (by positivity) hD.1 2
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have h5 : alpha * (2 * (B0 * B0)) ≤ 11 / 20 * (2 * (X * h / 2 * (X * h / 2))) :=
        mul_le_mul hαb.2 (by linarith) (mul_nonneg (by norm_num) (mul_nonneg hB00 hB00))
          (by norm_num)
      have h6 := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 3 / 10 * X ^ 2)
      nlinarith [(by positivity : (0 : ℝ) ≤ X ^ 2 * h ^ 2)]
    have hRn : (R.card : ℝ) * n ≤ X ^ 2 / 30 := by
      have := mul_le_mul hRc hn (Nat.cast_nonneg _) (by positivity)
      refine this.trans_eq ?_
      field_simp
      ring
    have h3 : (adjCount G R U : ℝ) ≤ R.card * n := by
      exact_mod_cast (adjCount_le G R U).trans (Nat.mul_le_mul_left _ (card_le_univ U))
    have h4 : (adjCount G R W : ℝ) ≤ R.card * n :=
      hRW.trans (mul_le_mul_of_nonneg_left hsumv (Nat.cast_nonneg _))
    have h5 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ alpha / D ^ 2)
    have h6 : X ^ 2 / h ≤ X ^ 2 / 100 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) (le_trans (by norm_num) hbig)
    have : 0 < X ^ 2 := by positivity
    linarith
  -- the averaging argument
  have hIne : I.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro he
    rw [hB0def, he, sum_empty] at hB0low
    have : 0 < X * h := by positivity
    linarith
  have hB0pos : 0 < B0 := lt_of_lt_of_le (by positivity) hB0low
  set Q := ∑ i ∈ I.filter (fun i : ℕ => (i : ℝ) ≤ h / 10), w i with hQdef
  have hQ0 : 0 ≤ Q := sum_nonneg fun i hi => (hw0 i (mem_filter.1 hi).1).le
  have hlw : ∀ i ∈ I, l i ≤ log (6 * B0 / w i) := by
    intro i hi
    have hwi := hw0 i hi
    have hwB : w i ≤ B0 := single_le_sum (fun j hj => (hw0 j hj).le) hi
    have h1 : X / v i ≤ 6 * B0 / w i := by
      rw [div_le_div_iff₀ (hv0 i hi) hwi]
      have h2 : w i ≤ 3 * h * v i := by
        refine mul_le_mul_of_nonneg_right ?_ (hv0 i hi).le
        have : (i : ℝ) ≤ T := by exact_mod_cast (hIr i hi).2.1
        linarith
      have h3 := mul_le_mul_of_nonneg_left h2 hX0.le
      have h4 := mul_le_mul_of_nonneg_right hB0low (hv0 i hi).le
      nlinarith
    refine max_le (log_nonneg ?_) (log_le_log (div_pos hX0 (hv0 i hi)) h1)
    rw [le_div_iff₀ hwi]; linarith
  have hJensen : ∀ j ∈ I, ∑ i ∈ I, w i * (l i - 1 / 600 * |(i : ℝ) - j|) ≤ B0 * Klam := by
    intro j _
    set q := 1 - exp (-(1 / 600 : ℝ)) with hq
    have hq0 : 0 < q := by
      have : exp (-(1 / 600 : ℝ)) < 1 := exp_lt_one_iff.2 (by norm_num)
      linarith
    have h1 := sum_mul_log_le I hIne w (fun i => exp (-(1 / 600) * |(i : ℝ) - j|)) hw0
      (fun _ _ => exp_pos _) (M := 2 / q) (sum_exp_dist_le (by norm_num) I j)
    rw [← hB0def] at h1
    have h2 : ∀ i ∈ I, w i * (l i - 1 / 600 * |(i : ℝ) - j|)
        ≤ w i * log 6 + w i * log (B0 * exp (-(1 / 600) * |(i : ℝ) - j|) / w i) := by
      intro i hi
      have hwi := hw0 i hi
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ hwi.le
      have h3 := hlw i hi
      have h4 : log (6 * B0 / w i) = log 6 + log (B0 / w i) := by
        rw [mul_div_assoc, log_mul (by norm_num) (div_pos hB0pos hwi).ne']
      have h5 : log (B0 * exp (-(1 / 600) * |(i : ℝ) - j|) / w i)
          = log (B0 / w i) + -(1 / 600) * |(i : ℝ) - j| := by
        rw [mul_div_right_comm, log_mul (div_pos hB0pos hwi).ne' (exp_pos _).ne', log_exp]
      linarith
    have h6 := sum_le_sum h2
    rw [sum_add_distrib, ← sum_mul, ← hB0def] at h6
    have h7 : Klam = log 6 + log (2 / q) := by
      rw [← log_mul (by norm_num) (div_pos two_pos hq0).ne']
      unfold Klam
      rw [← hq]
      congr 1
      ring
    rw [h7, mul_add]
    linarith
  have hPhiSum : ∑ i ∈ I, ∑ j ∈ I, w i * w j * Φ i j
      ≤ B0 * B0 * (1 + (50 + 100 * Klam) / h) - B0 * Q / 4 :=
    phi_sum h0 I w l (fun i hi => (hw0 i hi).le) hl0 hJensen
  have hsplit : ∑ i ∈ I, v i ≤ Q / r + 10 * B0 / h := by
    rw [← sum_filter_add_sum_filter_not I (fun i : ℕ => (i : ℝ) ≤ h / 10)]
    refine add_le_add ?_ ?_
    · rw [hQdef, sum_div]
      refine sum_le_sum fun i hi => ?_
      have hiI := (mem_filter.1 hi).1
      rw [le_div_iff₀ (by linarith), mul_comm]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (hIr i hiI).1) (hv0 i hiI).le
    · have h1 : ∑ i ∈ I.filter (fun i : ℕ => ¬ (i : ℝ) ≤ h / 10), v i
          ≤ ∑ i ∈ I.filter (fun i : ℕ => ¬ (i : ℝ) ≤ h / 10), 10 * w i / h := by
        refine sum_le_sum fun i hi => ?_
        obtain ⟨hiI, hih⟩ := mem_filter.1 hi
        rw [le_div_iff₀ h0]
        have := mul_le_mul_of_nonneg_right (by push Not at hih; linarith : h ≤ 10 * (i : ℝ))
          (hv0 i hiI).le
        simp only [w]
        linarith
      refine h1.trans ?_
      rw [← sum_div, ← mul_sum]
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) h0.le
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i hi _ => (hw0 i hi).le
  -- assemble
  have hcount : ((L : ℝ) - T) * R.card ≤ B := by
    have := hv.count
    rw [← Nat.cast_sub hTL.1.le]
    exact_mod_cast this
  have hERU : (adjCount G R U : ℝ) ≤ R.card * (2 * L + 2 * ((P : ℝ) - B)) := by
    rw [← Nat.cast_sub hBP]
    exact_mod_cast hRU
  have hERW : (adjCount G R W : ℝ) ≤ R.card * (Q / r + 10 * B0 / h) :=
    hRW.trans (mul_le_mul_of_nonneg_left hsplit (Nat.cast_nonneg _))
  have hEWW : (adjCount G W W : ℝ)
      ≤ alpha / D ^ 2 * (B0 * B0 * (1 + (50 + 100 * Klam) / h) - B0 * Q / 4) + X ^ 2 / h :=
    hWW.trans (add_le_add (mul_le_mul_of_nonneg_left hPhiSum
      (div_nonneg hα.le (sq_nonneg _))) le_rfl)
  have hquad : 2 * X ^ 2 ≤ alpha * P ^ 2 / D ^ 2 + E0 * (X ^ 2 / h) :=
    assemble hl hX hD.1 hD.2 hr100 hB00 hB0low hB0B hBP' hP3 (Nat.cast_nonneg _) hRc hQ0
      hLb.2 (Nat.cast_nonneg _) hcount hTL.2 hmain hERU hERW hEWW
  have := final_step hl hX0.le hD0.le hD.2 (Nat.cast_nonneg P) hquad hD0
  linarith

/-- All sizes up to `cX(D - E0)` occur, `X = e^h = √m`. -/
theorem lower_of_large {V : Type*} [Finite V] (G : SimpleGraph V) {h : ℝ} (hl : Large h)
    (hm : (Nat.card G.edgeSet : ℝ) = exp h ^ 2) {k : ℕ}
    (hk : (k : ℝ) ≤ cst * exp h * (Dp h - E0)) : HasBilevelSize G k := by
  have := Fintype.ofFinite V
  let W : Set V := {v | ∃ u, G.Adj v u}
  let H := G.induce W
  have hiso : ∀ v : W, ∃ u : W, H.Adj v u := by
    rintro ⟨v, u, hu⟩
    exact ⟨⟨u, v, hu.symm⟩, hu⟩
  have hE : (H.edgeFinset.card : ℝ) = exp h ^ 2 := by
    rw [← hm, SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card,
      ← card_edgeSet_induce_nonisolated G]
  refine HasBilevelSize.map (G := H) ⟨Subtype.val, fun h => h⟩ Subtype.val_injective ?_
  have h0 := hl.pos
  have hbig := hl.big
  have hX0 : 0 < exp h := exp_pos h
  have hD := hl.D_bounds
  have hE0 : 0 ≤ E0 := by
    have := Klam_nonneg
    unfold E0; positivity
  have hk' : (k : ℝ) ≤ 2 * exp h * h := by
    have h1 : cst * exp h * (Dp h - E0) ≤ cst * exp h * h :=
      mul_le_mul_of_nonneg_left (by linarith [hD.2]) (mul_nonneg cst_pos.le hX0.le)
    have h2 := mul_le_mul_of_nonneg_right cst_bounds.2 (by positivity : 0 ≤ exp h * h)
    linarith
  by_cases hn : (Fintype.card W : ℝ) ≤ 10 * exp h * h
  swap
  · push Not at hn
    refine hasBilevelSize_of_two_mul_le H hiso ?_
    have : (2 : ℝ) * k ≤ Fintype.card W := by
      have : 0 ≤ exp h * h := by positivity
      linarith
    exact_mod_cast this
  have hWne : Nonempty W := by
    rcases isEmpty_or_nonempty W with hW | hW
    swap
    · exact hW
    exfalso
    have : H.edgeFinset = ∅ := by
      ext e
      induction e using Sym2.ind with
      | _ a b => exact (hW.false a).elim
    rw [this, card_empty, Nat.cast_zero] at hE
    exact (pow_pos hX0 2).ne hE
  have hstar : Fintype.card W * (Tp h * Lp h) ≤ 2 * H.edgeFinset.card := by
    have h1 : (Fintype.card W : ℝ) * (Tp h * Lp h) ≤ (10 * exp h * h) * (3003 * h ^ 3) :=
      mul_le_mul hn hl.TL_le (by positivity) (by positivity)
    have h2 : 15015 * h ^ 4 ≤ exp h := hl.pow_le (by norm_num) (by norm_num)
    have h3 := mul_le_mul_of_nonneg_left h2 hX0.le
    have h4 : (Fintype.card W : ℝ) * (Tp h * Lp h) ≤ 2 * H.edgeFinset.card := by
      rw [hE]
      nlinarith
    exact_mod_cast h4
  obtain ⟨x, Y, hY, hxY⟩ := exists_star H hstar
  have hTL := hl.T_lt_L.1
  have hr1 : 1 ≤ rp h := le_trans (by norm_num) hl.r_bounds.1
  obtain ⟨Res, hRes⟩ : ∃ R : Finset W, R = insert x Y := ⟨_, rfl⟩
  obtain ⟨β, hv, hsp⟩ := exists_descent H Res (Lp h) (Tp h) (rp h) hr1 hl.r_le_T hTL
  obtain ⟨P, hfill, hP⟩ := sharp_core hl hE hn hY hxY (by convert hRes) hv hsp
  exact hfill k (by exact_mod_cast hk.trans hP)

end ErdosMoserBilevelSubgraphs
