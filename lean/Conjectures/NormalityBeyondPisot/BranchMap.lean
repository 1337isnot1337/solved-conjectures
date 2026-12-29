import Conjectures.PisotRajchmanNormality.Parry
import Conjectures.BugeaudCantorSelfNormal.Words

/-!
# Branches of the iterated greedy map

On each branch the `k`-th iterate of `T_b u = b u - ⌊b u⌋` is `b ^ k u` minus a constant. The
constant labels the branch and is a nondecreasing step function of `u`.
-/

open Filter Topology Set
open PisotRajchmanNormality

namespace NormalityBeyondPisot

/-- The label of the branch of the `k`-th iterate which contains `u`. -/
noncomputable def br (b : ℝ) (k : ℕ) (u : ℝ) : ℝ := b ^ k * u - (greedy b)^[k] u

lemma br_zero (b u : ℝ) : br b 0 u = 0 := by simp [br]

lemma br_succ (b : ℝ) (k : ℕ) (u : ℝ) : br b (k + 1) u = b ^ k * ⌊b * u⌋ + br b k (greedy b u) := by
  rw [br, br, Function.iterate_succ_apply]
  linear_combination (-(b ^ k)) * floor_add_greedy b u

lemma br_add (b : ℝ) (k L : ℕ) (u : ℝ) :
    br b (k + L) u = b ^ L * br b k u + br b L ((greedy b)^[k] u) := by
  rw [br, br, br, add_comm k L, Function.iterate_add_apply]; ring

lemma measurable_br (b : ℝ) (k : ℕ) : Measurable (br b k) :=
  (measurable_id.const_mul _).sub (measurable_iterate_greedy k)

variable {b : ℝ} (hb : 1 < b)
include hb

lemma br_monotone (k : ℕ) : Monotone (br b k) := by
  have hb0 : 0 < b := by linarith
  induction k with
  | zero => intro u v _; simp [br_zero]
  | succ k ih =>
    intro u v huv
    rw [br_succ, br_succ]
    have hf : ⌊b * u⌋ ≤ ⌊b * v⌋ := Int.floor_mono (by gcongr)
    rcases hf.eq_or_lt with h | h
    · rw [h]
      have h1 := floor_add_greedy b u
      have h2 := floor_add_greedy b v
      rw [h] at h1
      have : greedy b u ≤ greedy b v := by
        have : b * u ≤ b * v := by gcongr
        linarith
      linarith [ih this]
    · have h1 : (⌊b * u⌋ : ℝ) + 1 ≤ ⌊b * v⌋ := by exact_mod_cast h
      have h2 : 0 ≤ br b k (greedy b v) := by
        have h3 := ih (greedy_nonneg b v)
        have h4 : br b k 0 = 0 := by
          have : ∀ n : ℕ, (greedy b)^[n] 0 = 0 := fun n => by
            induction n with
            | zero => rfl
            | succ n ih => rw [Function.iterate_succ_apply', ih]; simp [greedy]
          rw [br, this]; ring
        rwa [h4] at h3
      have h3 : br b k (greedy b u) ≤ b ^ k := by
        rw [br]
        have h4 := (iterate_greedy_mem b ⟨greedy_nonneg b u, (greedy_lt_one b u).le⟩ k).1
        have h5 : b ^ k * greedy b u ≤ b ^ k :=
          mul_le_of_le_one_right (by positivity) (greedy_lt_one b u).le
        linarith
      have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ b ^ k)
      linarith

lemma br_finite_unit (k : ℕ) : (br b k '' Ico (0 : ℝ) 1).Finite := by
  have hb0 : 0 < b := by linarith
  induction k with
  | zero => exact (finite_singleton 0).subset (by rintro _ ⟨u, -, rfl⟩; simp [br_zero])
  | succ k ih =>
    refine (((Set.finite_Icc (0 : ℤ) ⌊b⌋).prod ih).image fun q => b ^ k * (q.1 : ℝ) + q.2).subset ?_
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨(⌊b * u⌋, br b k (greedy b u)), ⟨⟨Int.floor_nonneg.2 (mul_nonneg hb0.le hu.1),
      Int.floor_mono (by nlinarith [hu.2])⟩, _, ⟨greedy_nonneg b u, greedy_lt_one b u⟩, rfl⟩, ?_⟩
    rw [br_succ]

/-- Only finitely many branches meet a bounded set. -/
lemma br_finite (k : ℕ) (M : ℝ) : (br b k '' Icc (-M) M).Finite := by
  have hb0 : 0 < b := by linarith
  cases k with
  | zero => exact (finite_singleton 0).subset (by rintro _ ⟨u, -, rfl⟩; simp [br_zero])
  | succ k =>
    refine (((Set.finite_Icc ⌊b * -M⌋ ⌊b * M⌋).prod (br_finite_unit hb k)).image
      fun q => b ^ k * (q.1 : ℝ) + q.2).subset ?_
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨(⌊b * u⌋, br b k (greedy b u)), ⟨⟨Int.floor_mono (by nlinarith [hu.1]),
      Int.floor_mono (by nlinarith [hu.2])⟩, _, ⟨greedy_nonneg b u, greedy_lt_one b u⟩, rfl⟩, ?_⟩
    rw [br_succ]

/-- The label is constant to the right of every point. -/
lemma br_right_const (k : ℕ) : ∀ u : ℝ, ∃ δ > 0, ∀ v, u ≤ v → v < u + δ → br b k v = br b k u := by
  have hb0 : 0 < b := by linarith
  induction k with
  | zero => intro u; exact ⟨1, one_pos, fun v _ _ => by simp [br_zero]⟩
  | succ k ih =>
    intro u
    obtain ⟨δ, hδ, h⟩ := ih (greedy b u)
    have h0 : 0 < 1 - greedy b u := by linarith [greedy_lt_one b u]
    refine ⟨min δ (1 - greedy b u) / b, div_pos (lt_min hδ h0) hb0, fun v h1 h2 => ?_⟩
    have h3 : b * (v - u) < min δ (1 - greedy b u) := by
      rw [mul_comm, ← lt_div_iff₀ hb0]; linarith
    have h4 := floor_add_greedy b u
    have h5 : ⌊b * v⌋ = ⌊b * u⌋ := by
      rw [Int.floor_eq_iff]
      have h6 := h3.trans_le (min_le_right _ _)
      have h7 : 0 ≤ b * (v - u) := mul_nonneg hb0.le (by linarith)
      have h8 := greedy_nonneg b u
      constructor <;> linarith
    have h6 := floor_add_greedy b v
    rw [h5] at h6
    have h7 : 0 ≤ b * (v - u) := mul_nonneg hb0.le (by linarith)
    have h8 := h3.trans_le (min_le_left _ _)
    rw [br_succ, br_succ, h5, h _ (by linarith) (by linarith)]

/-- Three points of the unit interval on distinct branches are not close together. -/
lemma br_spacing (L : ℕ) : ∃ δ > 0, ∀ u₁ ∈ Ico (0 : ℝ) 1, ∀ u₂ ∈ Ico (0 : ℝ) 1, ∀ u₃ ∈ Ico (0 : ℝ) 1,
    br b L u₁ < br b L u₂ → br b L u₂ < br b L u₃ → δ ≤ u₃ - u₁ := by
  classical
  have hfin := br_finite_unit hb L
  have hmono := br_monotone hb L
  choose p hp using fun w : br b L '' Ico (0 : ℝ) 1 => w.2
  choose δ hδ hδ2 using fun u => br_right_const hb L u
  have : Fintype (br b L '' Ico (0 : ℝ) 1) := hfin.fintype
  have hne : (Finset.univ : Finset (br b L '' Ico (0 : ℝ) 1)).Nonempty :=
    ⟨⟨_, 0, by simp, rfl⟩, Finset.mem_univ _⟩
  refine ⟨Finset.univ.inf' hne fun w => δ (p w), (Finset.lt_inf'_iff _).2 fun w _ => hδ _,
    fun u₁ _ u₂ h₂ u₃ _ h12 h23 => ?_⟩
  refine (Finset.inf'_le _ (Finset.mem_univ ⟨_, u₂, h₂, rfl⟩)).trans ?_
  set w : br b L '' Ico (0 : ℝ) 1 := ⟨_, u₂, h₂, rfl⟩ with hw
  have hpw : br b L (p w) = br b L u₂ := (hp w).2
  have h1 : u₁ < p w := by
    by_contra h; have := hmono (not_lt.1 h); linarith
  have h3 : p w + δ (p w) ≤ u₃ := by
    by_contra h
    have h4 : p w ≤ u₃ := by by_contra h'; have := hmono (not_le.1 h').le; linarith
    have := hδ2 (p w) u₃ h4 (not_le.1 h); linarith
  linarith

/-- A set of small diameter in the unit interval meets at most two branches. -/
lemma br_split (L : ℕ) : ∃ δ > 0, ∀ A : Set ℝ, A ⊆ Ico 0 1 → (∀ u ∈ A, ∀ v ∈ A, v - u < δ) →
    (br b L '' A).ncard ≤ 2 := by
  obtain ⟨δ, hδ, h⟩ := br_spacing hb L
  refine ⟨δ, hδ, fun A hA hd => ?_⟩
  have hfin : (br b L '' A).Finite := (br_finite_unit hb L).subset (image_mono hA)
  by_contra hc
  rw [not_le, Set.two_lt_ncard_iff hfin] at hc
  obtain ⟨w₁, w₂, w₃, ⟨u₁, h1, rfl⟩, ⟨u₂, h2, rfl⟩, ⟨u₃, h3, rfl⟩, h12, h13, h23⟩ := hc
  have key : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, br b L x < br b L y → br b L y < br b L z → False :=
    fun x hx y hy z hz hxy hyz => absurd (h x (hA hx) y (hA hy) z (hA hz) hxy hyz)
      (not_le.2 (hd x hx z hz))
  rcases lt_or_gt_of_ne h12 with a | a <;> rcases lt_or_gt_of_ne h13 with c | c <;>
    rcases lt_or_gt_of_ne h23 with e | e
  · exact key _ h1 _ h2 _ h3 a e
  · exact key _ h1 _ h3 _ h2 c e
  · linarith
  · exact key _ h3 _ h1 _ h2 c a
  · exact key _ h2 _ h1 _ h3 a c
  · linarith
  · exact key _ h2 _ h3 _ h1 e c
  · exact key _ h3 _ h2 _ h1 e a

end NormalityBeyondPisot
