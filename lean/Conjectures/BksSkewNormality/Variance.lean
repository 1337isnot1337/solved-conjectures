import Conjectures.BksSkewNormality.Moments
import Mathlib.LinearAlgebra.Vandermonde

/-!
# The variance bound for the content sum of the random shape
-/

open scoped Classical
open Finset Matrix

namespace BksSkewNormality

variable {h : ℕ}

/-! ## Signs of the determinant at unsorted coordinates -/

/-- The product of the differences `u a - u b` over `a < b`. -/
def Wd (u : Fin h → ℤ) : ℤ := ∏ a, ∏ b ∈ Ioi a, (u a - u b)

theorem Wd_perm (u : Fin h → ℤ) (σ : Equiv.Perm (Fin h)) :
    Wd (u ∘ σ) = (Equiv.Perm.sign σ : ℤ) * Wd u := by
  have key : ∀ u : Fin h → ℤ, Wd u = (Matrix.vandermonde fun i => -u i).det := fun u => by
    rw [Matrix.det_vandermonde, Wd]
    exact prod_congr rfl fun a _ => prod_congr rfl fun b _ => by ring
  rw [key, key]
  have := Matrix.det_permute σ (Matrix.vandermonde fun i => -u i)
  simp only [Int.cast_id] at this
  rw [← this]; rfl

theorem exists_of_le {m l : ℕ → ℕ} (hm : Antitone m) (hl : Antitone l) (hle : ∀ i, m i ≤ l i)
    (hh : ∀ i, h ≤ i → l i = 0) : ∃ s, Prof s m l := by
  refine ⟨(range h ×ˢ range (l 0)).filter fun p => m p.1 ≤ p.2 ∧ p.2 < l p.1, hm, hl, hle,
    fun i j => ?_⟩
  simp only [mem_filter, mem_product, mem_range, and_iff_right_iff_imp]
  rintro ⟨_, h2⟩
  have := hl (Nat.zero_le i)
  refine ⟨?_, by omega⟩
  by_contra hc
  have := hh i (by omega); omega

theorem Fd_nonneg {l : ℕ → ℕ} (hl : Antitone l) (hh : ∀ i, h ≤ i → l i = 0) {u : Fin h → ℤ}
    (hu : StrictAnti u) (hb : ∀ j, 1 - (h : ℤ) ≤ u j) : 0 ≤ Fd l u := by
  have h1 : ∀ d (i j : Fin h), j.val = i.val + d → u j + d ≤ u i := by
    intro d
    induction d with
    | zero => intro i j hij; have : j = i := Fin.ext (by omega); subst this; simp
    | succ d ih =>
      intro i j hij
      have h2 := ih i ⟨i.val + d, by omega⟩ rfl
      have h3 : u j < u ⟨i.val + d, by omega⟩ := hu (Fin.lt_def.2 (by simp; omega))
      push_cast; omega
  have h2 : ∀ i j : Fin h, i ≤ j → u j + j ≤ u i + i := fun i j hij => by
    have hij' : i.val ≤ j.val := hij
    have := h1 (j.val - i.val) i j (by omega); omega
  have h3 : ∀ i : Fin h, 0 ≤ u i + i := fun i => by
    have hi := i.isLt
    have h4 := h2 i ⟨h - 1, by omega⟩ (Fin.le_def.2 (by simp; omega))
    have h5 := hb ⟨h - 1, by omega⟩
    simp only at h4; omega
  let m : ℕ → ℕ := fun i => if hi : i < h then (u ⟨i, hi⟩ + i).toNat else 0
  have hmv : ∀ i : Fin h, (m i : ℤ) = u i + i := fun i => by
    simp only [m, i.isLt, dite_true]; exact Int.toNat_of_nonneg (h3 i)
  have hm : Antitone m := fun i j hij => by
    show m j ≤ m i
    by_cases hj : j < h
    · have h4 := h2 ⟨i, by omega⟩ ⟨j, hj⟩ (Fin.le_def.2 hij)
      have h5 : (m i : ℤ) = u ⟨i, by omega⟩ + i := hmv ⟨i, by omega⟩
      have h6 : (m j : ℤ) = u ⟨j, hj⟩ + j := hmv ⟨j, hj⟩
      simp only at h4; omega
    · have : m j = 0 := by simp only [m, hj, dite_false]
      omega
  have htv : tv h m = u := by funext i; simp only [tv, hmv]; ring
  by_cases hle : ∀ i, m i ≤ l i
  · obtain ⟨s, hs⟩ := exists_of_le hm hl hle hh
    rw [← htv]; exact (hs.Fd_pos hh).le
  · push Not at hle
    obtain ⟨a, ha⟩ := hle
    have hah : a < h := by
      by_contra hc; simp [m, hc] at ha
    rw [Fd_block l ⟨a, hah⟩ fun i j hi hj => ?_]
    have h4 : a ≤ i.val := hi
    have h5 := hl h4
    have h6 := hu.antitone hj
    have h7 := hmv ⟨a, hah⟩
    simp only at h7; omega

theorem Fd_mul_Wd {l : ℕ → ℕ} (hl : Antitone l) (hh : ∀ i, h ≤ i → l i = 0) (u : Fin h → ℤ)
    (hb : ∀ j, 1 - (h : ℤ) ≤ u j) : 0 ≤ Fd l u * Wd u := by
  by_cases hu : Function.Injective u
  · let σ := Tuple.sort fun i => -u i
    have h1 : StrictAnti (u ∘ σ) := by
      have h2 : Monotone ((fun i => -u i) ∘ σ) := Tuple.monotone_sort _
      refine Antitone.strictAnti_of_injective (fun a b hab => ?_) (hu.comp σ.injective)
      have := h2 hab; simp only [Function.comp] at this ⊢; omega
    have h3 := Fd_nonneg hl hh h1 fun j => hb _
    have h4 : 0 ≤ Wd (u ∘ σ) := prod_nonneg fun a _ => prod_nonneg fun b hb => by
      have := h1 (mem_Ioi.1 hb); omega
    have h5 : (0 : ℝ) ≤ Fd l (u ∘ σ) * Wd (u ∘ σ) := mul_nonneg h3 (by exact_mod_cast h4)
    rw [Fd_perm, Wd_perm] at h5
    have h6 : (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℝ) * ((Equiv.Perm.sign σ : ℤˣ) : ℤ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    push_cast at h5
    calc (0 : ℝ) ≤ _ := h5
      _ = (((Equiv.Perm.sign σ : ℤˣ) : ℤ) * ((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℝ) *
          (Fd l u * Wd u) := by ring
      _ = _ := by rw [h6, one_mul]
  · simp only [Function.Injective, not_forall] at hu
    obtain ⟨a, b, e, hab⟩ := hu
    rw [Fd_tie l hab e, zero_mul]

/-- The two replacements that exchange `i` and `j` have opposite signs. -/
theorem Fd_replace {l : ℕ → ℕ} (hl : Antitone l) (hh : ∀ i, h ≤ i → l i = 0) {v : Fin h → ℤ}
    (hv : StrictAnti v) (hb : ∀ j, 1 - (h : ℤ) ≤ v j) {i j : Fin h} (hij : i < j) :
    Fd l (Function.update v i (v j + 1)) * Fd l (Function.update v j (v i + 1)) ≤ 0 := by
  set u := Function.update v i (v j + 1) with hu
  set w := Function.update v j (v i + 1) with hw
  have u1 : u i = v j + 1 := Function.update_self ..
  have u2 : ∀ a, a ≠ i → u a = v a := fun a ha => Function.update_of_ne ha ..
  have w1 : w j = v i + 1 := Function.update_self ..
  have w2 : ∀ a, a ≠ j → w a = v a := fun a ha => Function.update_of_ne ha ..
  have hu0 := Fd_mul_Wd hl hh u fun a => by
    by_cases ha : a = i
    · subst ha; have := hb j; omega
    · rw [u2 a ha]; exact hb a
  have hw0 := Fd_mul_Wd hl hh w fun a => by
    by_cases ha : a = j
    · subst ha; have := hb i; omega
    · rw [w2 a ha]; exact hb a
  have su : 0 ≤ Wd u * (-1) ^ (Ioo i j).card := by
    have h1 : ((-1 : ℤ)) ^ (Ioo i j).card = ∏ a, ∏ b ∈ Ioi a, if a = i ∧ b < j then (-1 : ℤ) else 1 := by
      rw [prod_eq_single i]
      · simp only [true_and]
        rw [prod_ite, prod_const, prod_const_one, mul_one]
        congr 2; ext b; simp
      · intro a _ ha; exact prod_eq_one fun b _ => by simp [ha]
      · simp
    rw [h1, Wd, ← prod_mul_distrib]
    refine prod_nonneg fun a _ => ?_
    rw [← prod_mul_distrib]
    refine prod_nonneg fun b hab => ?_
    have hab := mem_Ioi.1 hab
    by_cases ha : a = i
    · subst ha
      rw [u1, u2 b hab.ne']
      rcases lt_trichotomy b j with h2 | h2 | h2
      · have := hv h2; simp only [h2, and_self, ite_true]; omega
      · subst h2; simp
      · have := hv h2; simp only [h2.not_gt, and_false, ite_false]; omega
    · simp only [ha, false_and, ite_false, mul_one]
      rw [u2 a ha]
      by_cases hbi : b = i
      · subst hbi; rw [u1]; have := hv (hab.trans hij); omega
      · rw [u2 b hbi]; have := hv hab; omega
  have sw : 0 ≤ Wd w * (-1) ^ (Ico i j).card := by
    have h1 : ((-1 : ℤ)) ^ (Ico i j).card = ∏ a, ∏ b ∈ Ioi a, if b = j ∧ i ≤ a then (-1 : ℤ) else 1 := by
      have h2 : ∀ a, (∏ b ∈ Ioi a, if b = j ∧ i ≤ a then (-1 : ℤ) else 1) =
          if a ∈ Ico i j then -1 else 1 := by
        intro a
        by_cases ha : a < j
        · rw [prod_eq_single j]
          · simp [ha]
          · intro b _ hb; simp [hb]
          · intro h; exact absurd (mem_Ioi.2 ha) h
        · rw [prod_eq_one]
          · simp [ha]
          · intro b hb
            have : b ≠ j := by rintro rfl; exact ha (mem_Ioi.1 hb)
            simp [this]
      rw [prod_congr rfl fun a _ => h2 a, prod_ite, prod_const, prod_const_one, mul_one]
      congr 2; ext b; simp
    rw [h1, Wd, ← prod_mul_distrib]
    refine prod_nonneg fun a _ => ?_
    rw [← prod_mul_distrib]
    refine prod_nonneg fun b hab => ?_
    have hab := mem_Ioi.1 hab
    by_cases hbj : b = j
    · subst hbj
      rw [w1, w2 a hab.ne]
      rcases lt_trichotomy a i with h2 | h2 | h2
      · have := hv h2; simp only [h2.not_ge, and_false, ite_false]; omega
      · subst h2; simp
      · have := hv h2; simp only [h2.le, and_self, ite_true]; omega
    · simp only [hbj, false_and, ite_false, mul_one]
      rw [w2 b hbj]
      by_cases haj : a = j
      · subst haj; rw [w1]; have := hv (hij.trans hab); omega
      · rw [w2 a haj]; have := hv hab; omega
  have hc : (Ico i j).card = (Ioo i j).card + 1 := by
    have : i.val < j.val := hij
    rw [Fin.card_Ico, Fin.card_Ioo]; omega
  rw [hc, pow_succ] at sw
  have sg2 : ((-1 : ℤ) ^ (Ioo i j).card) * (-1) ^ (Ioo i j).card = 1 := by
    rw [← mul_pow]; simp
  have hneg : Wd u * Wd w ≤ 0 := by nlinarith [mul_nonneg su sw]
  have hneg' : (Wd u : ℝ) * Wd w ≤ 0 := by exact_mod_cast hneg
  by_contra hcon
  push Not at hcon
  have hfu : Fd l u ≠ 0 := left_ne_zero_of_mul hcon.ne'
  have hfw : Fd l w ≠ 0 := right_ne_zero_of_mul hcon.ne'
  have inj : ∀ x : Fin h → ℤ, Fd l x ≠ 0 → (Wd x : ℝ) ≠ 0 := fun x hx => by
    norm_cast
    refine prod_ne_zero_iff.2 fun a _ => prod_ne_zero_iff.2 fun b hab => sub_ne_zero.2 fun e => hx ?_
    exact Fd_tie l (mem_Ioi.1 hab).ne e
  have h1 := mul_pos (hu0.lt_of_ne' (mul_ne_zero hfu (inj u hfu)))
    (hw0.lt_of_ne' (mul_ne_zero hfw (inj w hfw)))
  nlinarith

theorem Prof.trace_B_nonneg {s : Diagram} {m l : ℕ → ℕ} (hp : Prof s m l)
    (hh : ∀ i, h ≤ i → l i = 0) : 0 ≤ (Bd l (tv h m) * Bd l (tv h m)).trace := by
  have hF := hp.Fd_pos hh
  have hv : StrictAnti (tv h m) := fun i j hij => by
    have h1 : i.val < j.val := hij
    have := hp.am h1.le
    simp only [tv]; omega
  have hb : ∀ j, 1 - (h : ℤ) ≤ tv h m j := fun j => by simp only [tv]; omega
  rw [Matrix.trace]
  refine sum_nonneg fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine sum_nonneg fun j _ => ?_
  have h7 : ∀ i j : Fin h, Bd l (tv h m) i j = (tv h m i - tv h m j : ℝ) * TT l (tv h m) 1 i j :=
    fun i j => by rw [Bd, Matrix.sub_apply, Sd, Matrix.diagonal_mul, Matrix.mul_diagonal]; ring
  have key : ∀ i j : Fin h, i < j → TT l (tv h m) 1 i j * TT l (tv h m) 1 j i ≤ 0 := by
    intro i j hij
    have h1 := Fd_replace hp.al hh hv hb hij
    rw [Fd_update hF.ne', Fd_update hF.ne'] at h1
    have h2 : 0 < Fd l (tv h m) * Fd l (tv h m) := mul_pos hF hF
    by_contra hc
    push Not at hc
    nlinarith [mul_pos h2 hc]
  have h8 : i ≠ j → TT l (tv h m) 1 i j * TT l (tv h m) 1 j i ≤ 0 := fun hij => by
    rcases lt_or_gt_of_ne hij with h | h
    · exact key i j h
    · rw [mul_comm]; exact key j i h
  rw [h7, h7]
  by_cases hij : i = j
  · subst hij; simp
  · nlinarith [mul_nonneg (sq_nonneg (tv h m i - tv h m j : ℝ)) (neg_nonneg.2 (h8 hij))]

/-! ## Transfer to the random shape -/

theorem straight.prof_bdd {ν : Diagram} (hν : straight ν) :
    ∃ h, ∀ i, h ≤ i → rowSize ν i = 0 := by
  obtain ⟨m, l, h, hp, hh⟩ := hν.skew.exists_prof_bdd
  exact ⟨h, fun i hi => by rw [hp.rowSize, hh i hi, Nat.zero_sub]⟩

theorem Ex_const_mul (s : Diagram) (c : ℝ) (g : Filling s → ℝ) :
    Ex s (fun f => c * g f) = c * Ex s g := by
  rw [Ex, Ex, ← mul_sum, mul_div_assoc]

theorem Ex_add (s : Diagram) (g g' : Filling s → ℝ) :
    Ex s (fun f => g f + g' f) = Ex s g + Ex s g' := by
  rw [Ex, Ex, Ex, sum_add_distrib, add_div]

theorem Ex_const (s : Diagram) (c : ℝ) : Ex s (fun _ => c) = c := by
  have : ((tabs s).card : ℝ) ≠ 0 := by exact_mod_cast (card_tabs_pos s).ne'
  rw [Ex, sum_const, nsmul_eq_mul]; field_simp

theorem Ex_mono (s : Diagram) {g g' : Filling s → ℝ} (H : ∀ f ∈ tabs s, g f ≤ g' f) :
    Ex s g ≤ Ex s g' :=
  div_le_div_of_nonneg_right (sum_le_sum H) (Nat.cast_nonneg _)

/-- Averages over the random shape. -/
theorem Ex_V {s : Diagram} (hs : skew s) (G : Diagram → List Bool → ℝ) :
    Ex s (fun f => G (V f) (des f)) = Ex s fun f => Ex (V f) fun q => G (V f) (des q) := by
  rw [Ex, sum_V hs]; rfl

/-- For a straight shape the content sum is the scalar of the class of transpositions. -/
theorem straight.content_sg {ν : Diagram} (hν : straight ν) :
    content ν = (ν.card * (ν.card - 1) / 2) * Ex ν fun f => sg (des f) := by
  obtain ⟨h, hh⟩ := hν.prof_bdd
  have h1 := hν.prof.first_moment hh
  have h2 := hν.prof.content_eq hh
  obtain ⟨_, _, h3, _⟩ := traces (hν.prof.Fd_pos hh).ne'
  rw [hν.prof.trace_one hh] at h3
  linarith [h2.1]

/-- The weight whose average is the square of the content sum. -/
noncomputable def sqw (n : ℕ) (d : List Bool) : ℝ := n * (n - 1) / 2 +
  (n * (n - 1) * (n - 2) * rib d + n * (n - 1) * (n - 2) * (n - 3) / 4 * (sg d * sg (d.drop 2)))

theorem Prof.Ex_sqw {s : Diagram} {m l : ℕ → ℕ} (hp : Prof s m l) (hh : ∀ i, h ≤ i → l i = 0) :
    Ex s (fun f => sqw s.card (des f)) =
      ((Ex s fun f => s.card * (s.card - 1) / 2 * sg (des f))) ^ 2 +
        ((s.card : ℝ) ^ 2 - (TT l (tv h m) 1 * TT l (tv h m) 1).trace -
          (Bd l (tv h m) * Bd l (tv h m)).trace) / 2 := by
  obtain ⟨m3, m4, h2, h3, h22, h4⟩ := traces (hp.Fd_pos hh).ne'
  have e1 := hp.first_moment hh
  have e2 := hp.third_move hh
  have e3 := hp.fourth_move hh
  simp only [sqw]
  rw [Ex_add, Ex_const, Ex_add, Ex_const_mul, Ex_const_mul, Ex_const_mul]
  rw [hp.trace_one hh] at h2 h3 h4
  have e4 : (s.card * (s.card - 1) / 2 * Ex s fun f => sg (des f)) =
      (TT l (tv h m) 2).trace / 2 := by linarith
  rw [e4]
  linear_combination e2 + e3 / 4 + h3 - h22 / 4 + h4 / 4

theorem straight.content_sq {ν : Diagram} (hν : straight ν) :
    content ν ^ 2 = Ex ν fun f => sqw ν.card (des f) := by
  obtain ⟨h, hh⟩ := hν.prof_bdd
  rw [hν.prof.Ex_sqw hh, (hν.prof.content_eq hh).2, Ex_const_mul, ← hν.content_sg]
  ring

/-- The mean of the content sum of the random shape. -/
theorem Prof.mean_content {s : Diagram} {m l : ℕ → ℕ} (hp : Prof s m l)
    (hh : ∀ i, h ≤ i → l i = 0) : 2 * (Ex s fun f => content (V f)) =
      (TT l (tv h m) 1 * TT l (tv h m) 1).trace - s.card ∧
    2 * (Ex s fun f => (content (V f) - Ex s fun f => content (V f)) ^ 2) =
      (s.card : ℝ) ^ 2 - (TT l (tv h m) 1 * TT l (tv h m) 1).trace -
        (Bd l (tv h m) * Bd l (tv h m)).trace := by
  have h1 : (Ex s fun f => content (V f)) = Ex s fun f => s.card * (s.card - 1) / 2 * sg (des f) := by
    rw [Ex_V hp.skew fun _ d => s.card * (s.card - 1) / 2 * sg d]
    congr 1; funext f
    rw [(V_straight f).content_sg, V_card, Ex_const_mul]
  have h2 : (Ex s fun f => content (V f) ^ 2) = Ex s fun f => sqw s.card (des f) := by
    rw [Ex_V hp.skew fun _ d => sqw s.card d]
    congr 1; funext f
    rw [(V_straight f).content_sq, V_card]
  have h3 : (Ex s fun f => (content (V f) - Ex s fun f => content (V f)) ^ 2) =
      (Ex s fun f => content (V f) ^ 2) - (Ex s fun f => content (V f)) ^ 2 := by
    generalize hc : (Ex s fun f => content (V f)) = c
    have : (fun f : Filling s => (content (V f) - c) ^ 2) =
        fun f => content (V f) ^ 2 + ((-2 * c) * content (V f) + c ^ 2) := by funext f; ring
    rw [this, Ex_add, Ex_add, Ex_const, Ex_const_mul, hc]; ring
  constructor
  · obtain ⟨_, _, h4, _⟩ := traces (hp.Fd_pos hh).ne'
    have h5 := hp.first_moment hh
    rw [hp.trace_one hh] at h4
    rw [h1, Ex_const_mul]; linarith
  · rw [h3, h2, hp.Ex_sqw hh, h1]; ring

theorem sg_bounds (d : List Bool) : -1 ≤ sg d ∧ sg d ≤ 1 := by
  unfold sg; split <;> [split_ifs; skip] <;> norm_num

theorem straight.content_abs {ν : Diagram} (hν : straight ν) :
    |content ν| ≤ ν.card * (ν.card - 1) / 2 := by
  have h0 : (0 : ℝ) ≤ ν.card * (ν.card - 1) / 2 := by
    rcases Nat.eq_zero_or_pos ν.card with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ ν.card := by exact_mod_cast h
      nlinarith
  have h1 := Ex_mono ν (g := fun _ => -1) (g' := fun f => sg (des f)) fun f _ => (sg_bounds _).1
  have h2 := Ex_mono ν (g := fun f => sg (des f)) (g' := fun _ => 1) fun f _ => (sg_bounds _).2
  rw [Ex_const] at h1 h2
  rw [hν.content_sg, abs_le]; constructor <;> nlinarith

/-- The variance of the content sum of the random shape of a skew diagram. -/
theorem variance_content {s : Diagram} (hs : skew s) :
    (Ex s fun f => (content (V f) - Ex s fun f => content (V f)) ^ 2) ≤
      s.card * (s.card - 1) / 2 - (Ex s fun f => content (V f)) ∧
    s.card * (s.card - 1) / 2 - (Ex s fun f => content (V f)) ≤ s.card * (s.card - 1) := by
  obtain ⟨m, l, h, hp, hh⟩ := hs.exists_prof_bdd
  obtain ⟨h1, h2⟩ := hp.mean_content hh
  have h3 := hp.trace_B_nonneg hh
  refine ⟨by nlinarith, ?_⟩
  have h4 := Ex_mono s (g := fun _ => -(s.card * (s.card - 1) / 2 : ℝ))
    (g' := fun f => content (V f)) fun f _ => by
      have := (abs_le.1 (V_straight f).content_abs).1
      rwa [V_card] at this
  rw [Ex_const] at h4; linarith

end BksSkewNormality
