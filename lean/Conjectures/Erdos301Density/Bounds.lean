import Mathlib.Tactic
import Conjectures.Erdos301Density.Basic
import Conjectures.Erdos301Density.Divisors
import Conjectures.Erdos301Density.Mertens

/-!
# Erdős 301 density: the finite divisor bounds and the comparison inequality
-/

namespace Erdos301Density

open Finset Filter Topology

open Classical in
/-- `f(x)`: the largest size of an admissible subset of `[1,x]`. -/
noncomputable def fmax (P : Finset ℕ → Prop) (x : ℕ) : ℕ :=
  (((Finset.Icc 1 x).powerset).filter P).sup Finset.card

theorem fmax_eq_G (P : Finset ℕ → Prop) (x : ℕ) : fmax P x = G P (fun _ => True) x := by
  classical
  unfold fmax G
  congr 2
  simp

/-- `g_M^*(t)`: the largest admissible size among divisors of `M` up to `t`. -/
noncomputable def gM (P : Finset ℕ → Prop) (M t : ℕ) : ℕ := G P (· ∣ M) t

/-- The finite divisor bound `B_M = D_M ∑_{a ∣ M} Δg_M^*(a) / a` of equation (1). -/
noncomputable def Bbound (P : Finset ℕ → Prop) (M : ℕ) : ℝ :=
  Dfac M * ∑ a ∈ M.divisors, ((gM P M a : ℝ) - gM P M (a - 1)) / a

/-- `C`: the infimum of the finite divisor bounds over all positive integers `M`. -/
noncomputable def Cinf (P : Finset ℕ → Prop) : ℝ :=
  ⨅ M : {M : ℕ // 0 < M}, Bbound P M

/-- `Φ(M) = ∑_{a ∣ M} Δg_M^*(a) / a`. -/
noncomputable def PhiM (P : Finset ℕ → Prop) (M : ℕ) : ℝ :=
  ∑ a ∈ M.divisors, ((gM P M a : ℝ) - gM P M (a - 1)) / a

variable {P : Finset ℕ → Prop} (hP : Hereditary P)

include hP in
theorem gM_sub_nonneg (M a : ℕ) : 0 ≤ (gM P M a : ℝ) - gM P M (a - 1) := by
  have : gM P M (a - 1) ≤ gM P M a := G_mono hP _ (Nat.sub_le a 1)
  have : (gM P M (a - 1) : ℝ) ≤ gM P M a := by exact_mod_cast this
  linarith

include hP in
theorem PhiM_nonneg (M : ℕ) : 0 ≤ PhiM P M := by
  apply Finset.sum_nonneg
  intro a _
  exact div_nonneg (gM_sub_nonneg hP M a) (Nat.cast_nonneg _)

include hP in
theorem Bbound_nonneg (M : ℕ) : 0 ≤ Bbound P M :=
  mul_nonneg (Dfac_pos M).le (PhiM_nonneg hP M)

include hP in
theorem Cinf_le (M : ℕ) (hM : 0 < M) : Cinf P ≤ Bbound P M := by
  unfold Cinf
  exact ciInf_le (f := fun M : {M : ℕ // 0 < M} => Bbound P M)
    ⟨0, by rintro _ ⟨M, rfl⟩; exact Bbound_nonneg hP M⟩ ⟨M, hM⟩

include hP in
theorem Cinf_nonneg : 0 ≤ Cinf P := by
  unfold Cinf
  have : Nonempty {M : ℕ // 0 < M} := ⟨⟨1, one_pos⟩⟩
  exact le_ciInf (fun M => Bbound_nonneg hP M)

theorem exists_Bbound_lt {ε : ℝ} (hε : 0 < ε) : ∃ M, 0 < M ∧ Bbound P M < Cinf P + ε := by
  have : Nonempty {M : ℕ // 0 < M} := ⟨⟨1, one_pos⟩⟩
  obtain ⟨⟨M, hM⟩, h⟩ := exists_lt_of_ciInf_lt (f := fun M : {M : ℕ // 0 < M} => Bbound P M)
    (b := Cinf P + ε) (by unfold Cinf; linarith)
  exact ⟨M, hM, h⟩

include hP in
theorem Psi_gM (M : ℕ) (hM : 0 < M) {X : ℕ} (hX : M ≤ X) :
    Psi X (fun t => (gM P M t : ℝ)) = PhiM P M := by
  unfold Psi PhiM
  symm
  apply Finset.sum_subset
  · intro a ha
    have := Nat.mem_divisors.1 ha
    simp only [Finset.mem_Icc]
    exact ⟨Nat.pos_of_dvd_of_pos this.1 hM, (Nat.le_of_dvd hM this.1).trans hX⟩
  · intro a ha hna
    simp only [Finset.mem_Icc] at ha
    have hnd : ¬ a ∣ M := fun h => hna (Nat.mem_divisors.2 ⟨h, hM.ne'⟩)
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    have := G_succ_of_not hP (· ∣ M) b hnd
    simp only [gM, Nat.add_sub_cancel, this, sub_self, zero_div]

/-- Abel form: `g_M^*(s) = ∑_{a ∣ M, a ≤ s} Δg_M^*(a)`. -/
theorem gM_eq_sum (hP : Hereditary P) (M : ℕ) (hM : 0 < M) (s : ℕ) :
    (gM P M s : ℝ) = ∑ a ∈ M.divisors.filter (· ≤ s), ((gM P M a : ℝ) - gM P M (a - 1)) := by
  induction s with
  | zero =>
    rw [gM, G_zero, Nat.cast_zero]
    symm
    apply Finset.sum_eq_zero
    intro a ha
    simp only [Finset.mem_filter, Nat.mem_divisors] at ha
    have := Nat.pos_of_dvd_of_pos ha.1.1 hM
    omega
  | succ s ih =>
    by_cases hd : (s + 1) ∣ M
    · have e : M.divisors.filter (· ≤ s + 1) = insert (s + 1) (M.divisors.filter (· ≤ s)) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_insert, Nat.mem_divisors]
        constructor
        · rintro ⟨h1, h2⟩
          rcases Nat.lt_or_ge a (s + 1) with h | h
          · right; exact ⟨h1, by omega⟩
          · left; omega
        · rintro (h | h)
          · subst h; exact ⟨⟨hd, hM.ne'⟩, le_rfl⟩
          · exact ⟨h.1, by omega⟩
      rw [e, Finset.sum_insert (by simp), ← ih]
      simp
    · have e : M.divisors.filter (· ≤ s + 1) = M.divisors.filter (· ≤ s) := by
        ext a
        simp only [Finset.mem_filter, Nat.mem_divisors]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨h1, ?_⟩
          rcases Nat.lt_or_ge a (s + 1) with h | h
          · omega
          · exfalso; have : a = s + 1 := by omega
            exact hd (this ▸ h1.1)
        · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
      rw [e, ← ih, gM, G_succ_of_not hP _ s hd]
      rfl

open Classical in
/-- `F_M(x) = ∑_{b ≤ x base} g_M^*(x / b)`. -/
noncomputable def FM (P : Finset ℕ → Prop) (M x : ℕ) : ℝ :=
  ∑ b ∈ (Finset.Icc 1 x).filter (IsBase M), (gM P M (x / b) : ℝ)

include hP in
theorem fmax_le_FM (M : ℕ) (hM : 0 < M) (x : ℕ) : (fmax P x : ℝ) ≤ FM P M x := by
  classical
  have h1 : fmax P x = G P (· ≤ x) x := by
    rw [fmax_eq_G]; exact G_congr (fun n _ hn => by simp [hn])
  have h2 := G_le_sum hP (· ∣ M) (· ≤ x) ((Finset.Icc 1 x).filter (IsBase M))
    (fun b hb => by simp only [Finset.mem_filter, Finset.mem_Icc] at hb; omega)
    (by
      intro n hn hnx
      obtain ⟨a, haM, han, hb⟩ := decomp_exists M n hM.ne' (by omega)
      have ha0 : 0 < a := Nat.pos_of_dvd_of_pos haM hM
      refine ⟨n / a, ?_, Nat.div_dvd_of_dvd han, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨Nat.div_pos (Nat.le_of_dvd (by omega) han) ha0, ?_⟩, hb⟩
        exact (Nat.div_le_self n a).trans hnx
      · rw [Nat.div_div_self han (by omega)]
        exact haM) x
  rw [h1, FM]
  exact_mod_cast h2

include hP in
theorem FM_eq (M : ℕ) (hM : 0 < M) (x : ℕ) :
    FM P M x = ∑ a ∈ M.divisors, ((gM P M a : ℝ) - gM P M (a - 1)) * (cnt (IsBase M) (x / a)) := by
  classical
  unfold FM
  rw [Finset.sum_congr rfl (fun b _ => gM_eq_sum hP M hM (x / b))]
  rw [Finset.sum_comm' (t' := M.divisors)
    (s' := fun a => (Finset.Icc 1 (x / a)).filter (IsBase M))]
  · apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    unfold cnt
    rfl
  · intro b a
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨⟨hb1, hbx⟩, hbase⟩, ⟨haM, -⟩, hax⟩
      have ha0 : 0 < a := Nat.pos_of_dvd_of_pos haM hM
      refine ⟨⟨⟨hb1, ?_⟩, hbase⟩, haM, hM.ne'⟩
      rw [Nat.le_div_iff_mul_le hb1] at hax
      rw [Nat.le_div_iff_mul_le ha0]; linarith [mul_comm a b]
    · rintro ⟨⟨⟨hb1, hbx⟩, hbase⟩, haM, -⟩
      have ha0 : 0 < a := Nat.pos_of_dvd_of_pos haM hM
      refine ⟨⟨⟨hb1, (hbx.trans (Nat.div_le_self x a))⟩, hbase⟩, ⟨haM, hM.ne'⟩, ?_⟩
      rw [Nat.le_div_iff_mul_le ha0] at hbx
      rw [Nat.le_div_iff_mul_le hb1]; linarith [mul_comm a b]

include hP in
theorem FM_tendsto (M : ℕ) (hM : 0 < M) :
    Tendsto (fun x : ℕ => FM P M x / x) atTop (𝓝 (Bbound P M)) := by
  have h : ∀ a ∈ M.divisors, Tendsto (fun x : ℕ =>
      ((gM P M a : ℝ) - gM P M (a - 1)) * ((cnt (IsBase M) (x / a) : ℝ) / x)) atTop
      (𝓝 (((gM P M a : ℝ) - gM P M (a - 1)) * (Dfac M / a))) := by
    intro a ha
    have ha0 : 0 < a := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.1 ha).1 hM
    exact (tendsto_comp_div (hasDens_base M) a ha0).const_mul _
  have h2 := tendsto_finsetSum M.divisors h
  have e : ∑ a ∈ M.divisors, ((gM P M a : ℝ) - gM P M (a - 1)) * (Dfac M / a) = Bbound P M := by
    unfold Bbound
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [e] at h2
  apply h2.congr'
  filter_upwards with x
  rw [FM_eq hP M hM, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a _
  ring

include hP in
/-- Section 1: every finite divisor bound is an asymptotic upper bound. -/
theorem eventually_fmax_le (M : ℕ) (hM : 0 < M) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, (fmax P x : ℝ) / x ≤ Bbound P M + ε := by
  have h := FM_tendsto hP M hM
  filter_upwards [(h.eventually (gt_mem_nhds (by linarith : Bbound P M < Bbound P M + ε))),
    eventually_gt_atTop 0] with x hx hx0
  have hx0' : (0 : ℝ) < x := by exact_mod_cast hx0
  have := fmax_le_FM hP M hM x
  calc (fmax P x : ℝ) / x ≤ FM P M x / x := div_le_div_of_nonneg_right this hx0'.le
    _ ≤ _ := hx.le

end Erdos301Density
