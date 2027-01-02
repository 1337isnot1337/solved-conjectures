import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# An energy decrement for approximation by exponentials

Given a bounded function on a union of blocks, `bad_blocks` bounds the number of fine blocks on
which the residual of a nearly optimal approximation by `j` exponentials on each coarse block still
correlates with an exponential.
-/

namespace AckelsbergRichterStability

open Finset

/-- A sum of `p` exponentials with unit frequencies and coefficients of absolute value at most
one. -/
def IsExpo (p : ℕ) (P : ℕ → ℂ) : Prop :=
  ∃ c z : Fin p → ℂ, (∀ i, ‖c i‖ ≤ 1) ∧ (∀ i, ‖z i‖ = 1) ∧ ∀ x, P x = ∑ i, c i * z i ^ x

theorem isExpo_zero (p : ℕ) : IsExpo p 0 :=
  ⟨fun _ => 0, fun _ => 1, by simp, by simp, by simp⟩

theorem IsExpo.add {p : ℕ} {P : ℕ → ℂ} (h : IsExpo p P) {c z : ℂ} (hc : ‖c‖ ≤ 1) (hz : ‖z‖ = 1) :
    IsExpo (p + 1) fun x => P x + c * z ^ x := by
  obtain ⟨c', z', h1, h2, h3⟩ := h
  refine ⟨Fin.snoc c' c, Fin.snoc z' z, ?_, ?_, ?_⟩
  · intro i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [hc, h1]
  · intro i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [hz, h2]
  · intro x; rw [Fin.sum_univ_castSucc]; simp [h3]

theorem IsExpo.mono {p q : ℕ} {P : ℕ → ℂ} (h : IsExpo p P) (hpq : p ≤ q) : IsExpo q P := by
  induction q, hpq using Nat.le_induction with
  | base => exact h
  | succ q _ ih =>
    have := ih.add (c := 0) (z := 1) (by simp) (by simp)
    simpa using this

theorem IsExpo.norm_le {p : ℕ} {P : ℕ → ℂ} (h : IsExpo p P) (x : ℕ) : ‖P x‖ ≤ p := by
  obtain ⟨c, z, h1, h2, h3⟩ := h
  rw [h3]
  refine (norm_sum_le _ _).trans ?_
  have : ∀ i ∈ (univ : Finset (Fin p)), ‖c i * z i ^ x‖ ≤ 1 := fun i _ => by
    rw [norm_mul, norm_pow, h2, one_pow, mul_one]; exact h1 i
  simpa using sum_le_card_nsmul _ _ _ this

/-- The least squared error on `[a, a + T)` in an approximation of `f` by `p` exponentials. -/
noncomputable def energy (f : ℕ → ℂ) (p a T : ℕ) : ℝ :=
  ⨅ P : {P : ℕ → ℂ // IsExpo p P}, ∑ x ∈ Ico a (a + T), ‖f x - P.1 x‖ ^ 2

instance (p : ℕ) : Nonempty {P : ℕ → ℂ // IsExpo p P} := ⟨⟨0, isExpo_zero p⟩⟩

theorem energy_bdd (f : ℕ → ℂ) (p a T : ℕ) :
    BddBelow (Set.range fun P : {P : ℕ → ℂ // IsExpo p P} =>
      ∑ x ∈ Ico a (a + T), ‖f x - P.1 x‖ ^ 2) :=
  ⟨0, by rintro _ ⟨P, rfl⟩; exact sum_nonneg fun _ _ => by positivity⟩

theorem energy_nonneg (f : ℕ → ℂ) (p a T : ℕ) : 0 ≤ energy f p a T :=
  Real.iInf_nonneg fun _ => sum_nonneg fun _ _ => by positivity

theorem energy_le {f : ℕ → ℂ} {p : ℕ} {P : ℕ → ℂ} (hP : IsExpo p P) (a T : ℕ) :
    energy f p a T ≤ ∑ x ∈ Ico a (a + T), ‖f x - P x‖ ^ 2 :=
  ciInf_le (energy_bdd f p a T) ⟨P, hP⟩

theorem exists_near (f : ℕ → ℂ) (p a T : ℕ) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ P, IsExpo p P ∧ ∑ x ∈ Ico a (a + T), ‖f x - P x‖ ^ 2 ≤ energy f p a T + ζ := by
  obtain ⟨P, hP⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (energy f p a T) hζ)
  exact ⟨P.1, P.2, hP.le⟩

/-- One more exponential reduces the squared error on a block with a large correlation. -/
theorem energy_improve {f P : ℕ → ℂ} {p : ℕ} (hP : IsExpo p P) (a t : ℕ) {τ : ℝ} (hτ : 0 < τ)
    (hτ1 : τ ≤ 1) {z : ℂ} (hz : ‖z‖ = 1)
    (h : τ * t < ‖∑ x ∈ Ico a (a + t), (f x - P x) * z ^ x‖) :
    energy f (p + 1) a t ≤ ∑ x ∈ Ico a (a + t), ‖f x - P x‖ ^ 2 - τ ^ 2 * t := by
  set S := ∑ x ∈ Ico a (a + t), (f x - P x) * z ^ x
  have hS : 0 < ‖S‖ := lt_of_le_of_lt (by positivity) h
  set c : ℂ := (τ / ‖S‖ : ℝ) * S
  have hc : ‖c‖ = τ := by
    simp only [c, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_pos (by positivity)]
    field_simp
  have h1 := energy_le (f := f) (hP.add (c := c) (z := starRingEnd ℂ z) (hc.le.trans hτ1)
    (by rw [RCLike.norm_conj, hz])) a t
  refine h1.trans ?_
  have h2 : ∀ x, ‖f x - (P x + c * starRingEnd ℂ z ^ x)‖ ^ 2
      = ‖f x - P x‖ ^ 2 + τ ^ 2 - 2 * (starRingEnd ℂ c * ((f x - P x) * z ^ x)).re := by
    intro x
    have e : f x - (P x + c * starRingEnd ℂ z ^ x) = (f x - P x) - c * starRingEnd ℂ z ^ x := by
      ring
    have e1 : ‖c * starRingEnd ℂ z ^ x‖ = τ := by
      rw [norm_mul, norm_pow, RCLike.norm_conj, hz, hc]; simp
    rw [e, ← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq, e1]
    congr 3
    simp only [map_mul, map_pow, Complex.conj_conj]
    ring
  simp_rw [h2]
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← Complex.re_sum, ← mul_sum]
  have h3 : (starRingEnd ℂ c * S).re = τ * ‖S‖ := by
    have : starRingEnd ℂ c * S = ((τ * ‖S‖ : ℝ) : ℂ) := by
      simp only [c, map_mul, Complex.conj_ofReal]
      rw [mul_assoc, mul_comm (starRingEnd ℂ S), Complex.mul_conj, Complex.normSq_eq_norm_sq,
        ← Complex.ofReal_mul]
      congr 1
      field_simp
    rw [this, Complex.ofReal_re]
  rw [h3]
  simp only [sum_const, Nat.card_Ico, add_tsub_cancel_left, nsmul_eq_mul]
  have h4 : τ * (τ * t) < τ * ‖S‖ := by gcongr
  nlinarith

theorem sum_range_blocks {M : Type*} [AddCommMonoid M] (g : ℕ → M) (n R : ℕ) :
    ∑ x ∈ range (n * R), g x = ∑ b ∈ range n, ∑ i ∈ range R, g (b * R + i) := by
  induction n with
  | zero => simp
  | succ n ih => rw [add_mul, one_mul, sum_range_add, ih, sum_range_succ]

theorem sum_Ico_block {M : Type*} [AddCommMonoid M] (g : ℕ → M) (a T : ℕ) :
    ∑ x ∈ Ico a (a + T), g x = ∑ i ∈ range T, g (a + i) := by
  rw [sum_Ico_eq_sum_range, add_tsub_cancel_left]

theorem sum_Ico_fine {M : Type*} [AddCommMonoid M] (g : ℕ → M) (b R t : ℕ) :
    ∑ x ∈ Ico (b * (R * t)) (b * (R * t) + R * t), g x
      = ∑ i ∈ range R, ∑ x ∈ Ico ((b * R + i) * t) ((b * R + i) * t + t), g x := by
  rw [sum_Ico_block, sum_range_blocks]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_Ico_block]
  exact sum_congr rfl fun j _ => by congr 1; ring

/-- The total squared error over `M` blocks of length `T`. -/
noncomputable def totalEnergy (f : Fin 2 → ℕ → ℂ) (p M T : ℕ) : ℝ :=
  ∑ i, ∑ b ∈ range M, energy (f i) p (b * T) T

/-- The fine blocks on which a residual correlates with an exponential. -/
noncomputable def badBlocks (f : Fin 2 → ℕ → ℂ) (P : Fin 2 → ℕ → ℕ → ℂ) (τ : ℝ) (M R t : ℕ) :
    Finset ℕ :=
  open Classical in (range (M * R)).filter fun v => ∃ i, ∃ z : ℂ, ‖z‖ = 1 ∧
    τ * t < ‖∑ x ∈ Ico (v * t) (v * t + t), (f i x - P i (v / R) x) * z ^ x‖

theorem bad_blocks {f : Fin 2 → ℕ → ℂ} {P : Fin 2 → ℕ → ℕ → ℂ} {p M R t : ℕ} (hR : 0 < R)
    {τ ζ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hP : ∀ i b, IsExpo p (P i b))
    (hn : ∀ i b, ∑ x ∈ Ico (b * (R * t)) (b * (R * t) + R * t), ‖f i x - P i b x‖ ^ 2
      ≤ energy (f i) p (b * (R * t)) (R * t) + ζ) :
    #(badBlocks f P τ M R t) * (τ ^ 2 * t) + totalEnergy f (p + 1) (M * R) t
      ≤ totalEnergy f p M (R * t) + 2 * M * ζ := by
  classical
  set Bd := badBlocks f P τ M R t
  set s : Fin 2 → ℕ → ℝ := fun i v =>
    ∑ x ∈ Ico (v * t) (v * t + t), ‖f i x - P i (v / R) x‖ ^ 2
  have h1 : ∀ v ∈ range (M * R), (if v ∈ Bd then τ ^ 2 * (t : ℝ) else 0)
      + ∑ i, energy (f i) (p + 1) (v * t) t ≤ ∑ i, s i v := by
    intro v hv
    have h0 : ∀ i, energy (f i) (p + 1) (v * t) t ≤ s i v := fun i =>
      energy_le ((hP i _).mono (Nat.le_succ p)) _ _
    split_ifs with h
    · obtain ⟨-, i, z, hz, hlt⟩ := mem_filter.1 h
      have h2 := energy_improve (hP i (v / R)) _ _ hτ hτ1 hz hlt
      have h3 : ∑ j ∈ univ.erase i, energy (f j) (p + 1) (v * t) t ≤ ∑ j ∈ univ.erase i, s j v :=
        sum_le_sum fun j _ => h0 j
      rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase univ (fun i => s i v) (mem_univ i)]
      linarith
    · rw [zero_add]; exact sum_le_sum fun i _ => h0 i
  have h2 := sum_le_sum h1
  rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul] at h2
  have h3 : (range (M * R)).filter (· ∈ Bd) = Bd := by
    ext v; simp only [mem_filter, Bd, badBlocks]; tauto
  rw [h3, sum_comm] at h2
  refine h2.trans ?_
  rw [sum_comm, totalEnergy]
  have h4 : ∀ i, ∑ v ∈ range (M * R), s i v
      ≤ ∑ b ∈ range M, energy (f i) p (b * (R * t)) (R * t) + M * ζ := by
    intro i
    rw [sum_range_blocks]
    have : ∀ b ∈ range M, ∑ j ∈ range R, s i (b * R + j)
        ≤ energy (f i) p (b * (R * t)) (R * t) + ζ := by
      intro b _
      refine le_trans (le_of_eq ?_) (hn i b)
      rw [sum_Ico_fine]
      refine sum_congr rfl fun j hj => ?_
      have : (b * R + j) / R = b := by
        rw [mul_comm, Nat.mul_add_div hR, Nat.div_eq_of_lt (mem_range.1 hj), add_zero]
      simp only [s, this]
    refine (sum_le_sum this).trans (le_of_eq ?_)
    rw [sum_add_distrib]; simp
  refine (sum_le_sum fun i _ => h4 i).trans (le_of_eq ?_)
  rw [sum_add_distrib]; simp; ring

/-- A sum over an interval is controlled by the sums over the blocks that it contains. -/
theorem norm_sum_interval_le {u : ℕ → ℂ} {g : ℕ → ℝ} {C c : ℝ} {n t : ℕ} (ht : 0 < t)
    (hC : 0 ≤ C) (hc : 0 ≤ c) (hu : ∀ x, ‖u x‖ ≤ C) (hg : ∀ x, 0 ≤ g x)
    (h : ∀ v < n, ‖∑ x ∈ Ico (v * t) (v * t + t), u x‖ ≤ c * t + ∑ x ∈ Ico (v * t) (v * t + t), g x)
    {a H : ℕ} (hH : a + H ≤ n * t) :
    ‖∑ x ∈ Ico a (a + H), u x‖ ≤ c * H + ∑ x ∈ Ico a (a + H), g x + 2 * C * t := by
  have triv : ∀ a b : ℕ, a ≤ b → ‖∑ x ∈ Ico a b, u x‖ ≤ C * (b - a) := by
    intro a b hab
    refine (norm_sum_le _ _).trans ?_
    have := sum_le_card_nsmul (Ico a b) _ _ fun x _ => hu x
    rw [Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hab] at this
    linarith
  set v₀ := (a + t - 1) / t
  set v₁ := (a + H) / t
  have e0 : a ≤ v₀ * t := by
    have := Nat.div_add_mod (a + t - 1) t
    have h2 := Nat.mod_lt (a + t - 1) ht
    rw [mul_comm] at this
    simp only [v₀]; omega
  have e1 : v₀ * t < a + t := by
    have := Nat.div_mul_le_self (a + t - 1) t
    simp only [v₀]; omega
  have e2 : v₁ * t ≤ a + H := Nat.div_mul_le_self _ _
  have e3 : a + H < v₁ * t + t := by
    have := Nat.lt_div_mul_add ht (a := a + H)
    exact this
  have hgs : 0 ≤ ∑ x ∈ Ico a (a + H), g x := sum_nonneg fun _ _ => hg _
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  rcases le_or_gt v₀ v₁ with hv | hv
  · have hv' : v₀ * t ≤ v₁ * t := Nat.mul_le_mul_right _ hv
    rw [← sum_Ico_consecutive u e0 (hv'.trans e2), ← sum_Ico_consecutive u hv' e2]
    have b1 := triv _ _ e0
    have b3 := triv _ _ e2
    have b2 : ‖∑ x ∈ Ico (v₀ * t) (v₁ * t), u x‖
        ≤ c * ((v₁ * t : ℕ) - (v₀ * t : ℕ)) + ∑ x ∈ Ico (v₀ * t) (v₁ * t), g x := by
      have : ∀ k, v₀ + k ≤ n → ‖∑ x ∈ Ico (v₀ * t) ((v₀ + k) * t), u x‖
          ≤ c * (((v₀ + k) * t : ℕ) - (v₀ * t : ℕ)) + ∑ x ∈ Ico (v₀ * t) ((v₀ + k) * t), g x := by
        intro k
        induction k with
        | zero => intro _; simp
        | succ k ih =>
          intro hk
          have h1 : v₀ * t ≤ (v₀ + k) * t := Nat.mul_le_mul_right _ (by omega)
          have h2 : (v₀ + (k + 1)) * t = (v₀ + k) * t + t := by ring
          have h3 := ih (by omega)
          have h4 := h (v₀ + k) (by omega)
          rw [h2, ← sum_Ico_consecutive u h1 (Nat.le_add_right _ t),
            ← sum_Ico_consecutive g h1 (Nat.le_add_right _ t)]
          refine (norm_add_le _ _).trans ?_
          push_cast at h3 h4 ⊢
          linarith
      have h5 : v₁ ≤ n := Nat.le_of_mul_le_mul_right (e2.trans hH) ht
      have := this (v₁ - v₀) (by omega)
      rwa [Nat.add_sub_cancel' hv] at this
    have b4 : ∑ x ∈ Ico (v₀ * t) (v₁ * t), g x ≤ ∑ x ∈ Ico a (a + H), g x :=
      sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico e0 e2) fun _ _ _ => hg _
    have c0 : (a : ℝ) ≤ (v₀ * t : ℕ) := by exact_mod_cast e0
    have c1 : ((v₀ * t : ℕ) : ℝ) ≤ a + t := by exact_mod_cast e1.le
    have c2 : ((v₁ * t : ℕ) : ℝ) ≤ (a + H : ℕ) := by exact_mod_cast e2
    have c3 : ((a + H : ℕ) : ℝ) ≤ (v₁ * t : ℕ) + t := by exact_mod_cast e3.le
    have b5 : c * (((v₁ * t : ℕ) : ℝ) - (v₀ * t : ℕ)) ≤ c * H := by
      refine mul_le_mul_of_nonneg_left ?_ hc
      push_cast at c0 c2 ⊢
      linarith
    have b6 : C * (((v₀ * t : ℕ) : ℝ) - a) ≤ C * t := mul_le_mul_of_nonneg_left (by linarith) hC
    have b7 : C * (((a + H : ℕ) : ℝ) - (v₁ * t : ℕ)) ≤ C * t :=
      mul_le_mul_of_nonneg_left (by linarith) hC
    refine (norm_add_le _ _).trans ((add_le_add_right (norm_add_le _ _) _).trans ?_)
    linarith
  · have h1 : v₁ * t + t ≤ v₀ * t := by
      have := Nat.mul_le_mul_right t (Nat.succ_le_of_lt hv)
      rw [Nat.succ_mul] at this; exact this
    have h2 : H ≤ t := by omega
    have h3 := triv a (a + H) (Nat.le_add_right _ _)
    have h4 : (H : ℝ) ≤ t := by exact_mod_cast h2
    have h5 : C * (((a + H : ℕ) : ℝ) - a) ≤ C * t :=
      mul_le_mul_of_nonneg_left (by push_cast; linarith) hC
    have h6 : 0 ≤ c * H := by positivity
    have h7 : 0 ≤ C * t := by positivity
    linarith

end AckelsbergRichterStability
