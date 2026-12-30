import Conjectures.NonElementaryGroupWithoutUrs.SLTwo
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Topology.Algebra.Group.Matrix

/-!
# Serre's lemma

For a prime `p ≥ 5`, a closed subgroup of `SL₂(ℤ_p)` that maps onto `SL₂(𝔽_p)` is equal to `SL₂(ℤ_p)`
(Serre, *Abelian l-adic representations and elliptic curves*, Chapter IV, 3.4, Lemma 3).
-/

namespace NonElementaryGroupWithoutUrs

open Matrix Set Filter Topology
open scoped MatrixGroups

/-- If `m` is divisible by powers of `p` as stated, then `(x + 1) ^ p` is congruent to `1 + p x`. -/
theorem dvd_add_one_pow {R : Type*} [Ring R] {p : ℕ} (hp : p.Prime) {x m : R}
    (h1 : m ∣ (p : R) * x ^ 2) (h2 : m ∣ x ^ p) : m ∣ (x + 1) ^ p - (1 + p * x) := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by have := hp.two_le; omega⟩
  rw [(Commute.one_right x).add_pow, Finset.sum_range_succ', Finset.sum_range_succ']
  have h3 : ∀ S : R, S + x ^ (0 + 1) * 1 ^ (q + 2 - (0 + 1)) * ((q + 2).choose (0 + 1) : R) +
      x ^ 0 * 1 ^ (q + 2 - 0) * ((q + 2).choose 0 : R) - (1 + ((q + 2 : ℕ) : R) * x) = S := by
    intro S
    rw [Nat.zero_add, Nat.choose_one_right, Nat.choose_zero_right, pow_one, pow_zero, one_pow, one_pow,
      mul_one, ← Nat.cast_comm, Nat.cast_one, mul_one, mul_one]
    abel
  rw [h3]
  refine Finset.dvd_sum fun k hk => ?_
  rw [Finset.mem_range] at hk
  rw [one_pow, mul_one]
  rcases Nat.lt_or_ge k q with hkq | hkq
  · obtain ⟨c, hc⟩ := Nat.Prime.dvd_choose_self hp (k := k + 1 + 1) (by omega) (by omega)
    have h4 : x ^ (k + 1 + 1) * (((q + 2 : ℕ) : R) * (c : R)) =
        ((q + 2 : ℕ) : R) * x ^ 2 * (x ^ k * c) := by
      rw [show k + 1 + 1 = 2 + k by omega, pow_add, ← mul_assoc, ← Nat.cast_comm (q + 2)]
      simp only [mul_assoc]
    rw [hc, Nat.cast_mul, h4]
    exact h1.mul_right _
  · obtain rfl : k = q := by omega
    exact h2.mul_right _

section

variable {p : ℕ} [Fact p.Prime]

local notation "M₂" => Matrix (Fin 2) (Fin 2) ℤ_[p]

theorem natCast_dvd {m : M₂} (h : ∀ i j, (p : ℤ_[p]) ∣ m i j) : (p : M₂) ∣ m := by
  choose z hz using h
  refine ⟨of z, ?_⟩
  ext i j
  rw [← nsmul_eq_mul, hz]
  simp

theorem dvd_mul_left' {m x : M₂} (k : ℕ) (h : (p : M₂) ^ k ∣ x) : (p : M₂) ^ k ∣ m * x := by
  obtain ⟨z, rfl⟩ := h
  exact ⟨m * z, by rw [← mul_assoc, ← mul_assoc, ((Nat.cast_commute p m).pow_left k).eq]⟩

/-- The subgroup `C` contains an element that is congruent to `1 + p ^ n s` modulo `p ^ (n + 1)`. -/
def Near (C : Subgroup SL(2, ℤ_[p])) (n : ℕ) (s : M₂) : Prop :=
  ∃ y ∈ C, (p : M₂) ^ (n + 1) ∣ (y : M₂) - (1 + (p : M₂) ^ n * s)

variable {C : Subgroup SL(2, ℤ_[p])}

theorem Near.zero (n : ℕ) : Near C n 0 := ⟨1, C.one_mem, by simp⟩

theorem Near.add {n : ℕ} (hn : 1 ≤ n) {s t : M₂} (hs : Near C n s) (ht : Near C n t) :
    Near C n (s + t) := by
  obtain ⟨y, hy, h⟩ := hs
  obtain ⟨z, hz, h'⟩ := ht
  refine ⟨y * z, C.mul_mem hy hz, ?_⟩
  have h1 : ((y * z : SL(2, ℤ_[p])) : M₂) - (1 + (p : M₂) ^ n * (s + t)) =
      ((y : M₂) - (1 + (p : M₂) ^ n * s)) * z + (1 + (p : M₂) ^ n * s) * ((z : M₂) -
        (1 + (p : M₂) ^ n * t)) + (p : M₂) ^ n * (s * ((p : M₂) ^ n * t)) := by
    rw [SpecialLinearGroup.coe_mul]; noncomm_ring
  rw [h1]
  refine dvd_add (dvd_add (h.mul_right _) (dvd_mul_left' _ h')) ?_
  rw [pow_succ]
  refine mul_dvd_mul_left _ ?_
  have h2 := dvd_mul_left' (m := s) 1 (x := (p : M₂) ^ n * t)
    (Dvd.dvd.mul_right (pow_dvd_pow _ hn) _)
  rwa [pow_one] at h2

theorem Near.nsmul {n : ℕ} (hn : 1 ≤ n) {s : M₂} (hs : Near C n s) (k : ℕ) : Near C n (k • s) := by
  induction k with
  | zero => rw [zero_smul]; exact .zero n
  | succ k ih => rw [succ_nsmul]; exact ih.add hn hs

theorem Near.congr {n : ℕ} {s t : M₂} (hs : Near C n s) (h : (p : M₂) ∣ s - t) : Near C n t := by
  obtain ⟨y, hy, h1⟩ := hs
  refine ⟨y, hy, ?_⟩
  have h2 : (y : M₂) - (1 + (p : M₂) ^ n * t) =
      ((y : M₂) - (1 + (p : M₂) ^ n * s)) + (p : M₂) ^ n * (s - t) := by noncomm_ring
  rw [h2, pow_succ]
  exact dvd_add (by rwa [← pow_succ]) (mul_dvd_mul_left _ h)

theorem natCast_mul_pow (m : M₂) (n k : ℕ) : ((p : M₂) ^ n * m) ^ k = (p : M₂) ^ (n * k) * m ^ k := by
  rw [((Nat.cast_commute p m).pow_left n).mul_pow, pow_mul]

/-- The `p`-th power of an element that is congruent to `1 + p ^ n s` is congruent to
`1 + p ^ (n + 1) s`, if `n ≥ 1` or `s ^ 2 = 0`. -/
theorem Near.succ (hp : 4 ≤ p) {n : ℕ} {s : M₂} (hs : Near C n s) (h : 1 ≤ n ∨ s ^ 2 = 0) :
    Near C (n + 1) s := by
  obtain ⟨y, hy, z, hz⟩ := hs
  let x : M₂ := (p : M₂) ^ n * (s + p * z)
  have hyx : (y : M₂) = x + 1 := by
    rw [sub_eq_iff_eq_add] at hz
    rw [hz, pow_succ]; simp only [x]; noncomm_ring
  have key : (p : M₂) ^ (n + 2) ∣ p * x ^ 2 ∧ (p : M₂) ^ (n + 2) ∣ x ^ p := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hs2 : s ^ 2 = 0 := by simpa using h
      obtain ⟨w, hw⟩ : ∃ w, x ^ 2 = p * w := by
        refine ⟨s * z + z * s + p * z ^ 2, ?_⟩
        have h1 : x ^ 2 = s ^ 2 + s * (p * z) + p * z * s + p * z * (p * z) := by
          simp only [x, pow_zero, one_mul]; noncomm_ring
        have h2 : s * ((p : M₂) * z) = p * (s * z) := by
          rw [← mul_assoc, ← Nat.cast_comm, mul_assoc]
        have h3 : (p : M₂) * z * (p * z) = p * (p * z ^ 2) := by
          rw [mul_assoc, ← mul_assoc z, ← Nat.cast_comm p z, mul_assoc, ← pow_two]
        rw [h1, hs2, h2, h3]; noncomm_ring
      constructor
      · rw [hw, ← mul_assoc, ← pow_two, Nat.zero_add]
        exact dvd_mul_right _ _
      · have h5 : x ^ p = (x ^ 2) ^ 2 * x ^ (p - 4) := by
          rw [← pow_mul, ← pow_add]; congr 1; omega
        rw [h5, hw]
        have h4 := natCast_mul_pow (p := p) w 1 2
        rw [pow_one, one_mul] at h4
        rw [h4, Nat.zero_add]
        exact Dvd.dvd.mul_right (dvd_mul_right _ _) _
    · constructor
      · rw [natCast_mul_pow, ← mul_assoc, ← pow_succ']
        exact Dvd.dvd.mul_right (pow_dvd_pow _ (by omega)) _
      · rw [natCast_mul_pow]
        refine Dvd.dvd.mul_right (pow_dvd_pow _ ?_) _
        have : n * 4 ≤ n * p := Nat.mul_le_mul_left n hp
        omega
  have h1 := dvd_add_one_pow (Fact.out : p.Prime) key.1 key.2
  refine ⟨y ^ p, C.pow_mem hy p, ?_⟩
  have h2 : ((y ^ p : SL(2, ℤ_[p])) : M₂) - (1 + (p : M₂) ^ (n + 1) * s) =
      ((x + 1) ^ p - (1 + p * x)) + (p : M₂) ^ (n + 2) * z := by
    rw [SpecialLinearGroup.coe_pow, hyx, show (p : M₂) * x = (p : M₂) ^ (n + 1) * s + p ^ (n + 2) * z by
      simp only [x]
      rw [← mul_assoc, ← pow_succ', mul_add, ← mul_assoc _ (p : M₂) z, ← pow_succ]]
    abel
  rw [h2]
  exact dvd_add h1 (dvd_mul_right _ _)

/-- Every matrix of trace 0 modulo `p` occurs. -/
theorem near_of_trace (hp : 4 ≤ p) (hC : ∀ g : SL(2, ℤ_[p]), ∃ c ∈ C, (p : M₂) ∣ (g : M₂) - c) {n : ℕ}
    (hn : 1 ≤ n) {m : M₂} (hm : (p : ℤ_[p]) ∣ m 0 0 + m 1 1) : Near C n m := by
  have base : ∀ s : M₂, s ^ 2 = 0 → det (1 + s) = 1 → ∀ n, Near C n s := by
    intro s hs hd n
    induction n with
    | zero =>
      obtain ⟨c, hc, h⟩ := hC ⟨1 + s, hd⟩
      refine ⟨c, hc, ?_⟩
      rw [Nat.zero_add, pow_one, pow_zero, one_mul, ← neg_sub]
      exact h.neg_right
    | succ n ih => exact ih.succ hp (.inr hs)
  have hE := base !![0, 1; 0, 0] (by ext i j; fin_cases i <;> fin_cases j <;> simp [pow_two])
    (by simp [one_fin_two, det_fin_two]) n
  have hF := base !![0, 0; 1, 0] (by ext i j; fin_cases i <;> fin_cases j <;> simp [pow_two])
    (by simp [one_fin_two, det_fin_two]) n
  have hN := base !![1, -1; 1, -1] (by ext i j; fin_cases i <;> fin_cases j <;> simp [pow_two])
    (by simp [one_fin_two, det_fin_two]) n
  have hrep : ∀ x : ℤ_[p], (p : ℤ_[p]) ∣ x.zmodRepr - x := fun x => by
    have h := PadicInt.sub_zmodRepr_mem x
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at h
    rw [← neg_sub]; exact h.neg_right
  refine ((hN.nsmul hn (m 0 0).zmodRepr).add hn ((hE.nsmul hn (m 0 1 + m 0 0).zmodRepr).add hn
    (hF.nsmul hn (m 1 0 - m 0 0).zmodRepr))).congr (natCast_dvd fun i j => ?_)
  have h1 := hrep (m 0 0)
  have h2 := hrep (m 0 1 + m 0 0)
  have h3 := hrep (m 1 0 - m 0 0)
  fin_cases i <;> fin_cases j <;> simp
  · exact h1
  · convert dvd_sub h2 h1 using 1; ring
  · convert dvd_add h3 h1 using 1; ring
  · convert dvd_neg.2 (dvd_add h1 hm) using 1; ring

/-- The subgroup `C` maps onto `SL₂(ℤ/pⁿ)` for all `n`. -/
theorem exists_dvd_pow (hp : 4 ≤ p) (hC : ∀ g : SL(2, ℤ_[p]), ∃ c ∈ C, (p : M₂) ∣ (g : M₂) - c) (n : ℕ)
    (g : SL(2, ℤ_[p])) : ∃ c ∈ C, (p : M₂) ^ (n + 1) ∣ (g : M₂) - c := by
  induction n with
  | zero => simpa using hC g
  | succ n ih =>
    obtain ⟨c, hc, m, hm⟩ := ih
    let m' : M₂ := (c⁻¹ : SL(2, ℤ_[p])) * m
    have hcm : (c : M₂) * m' = m := by
      simp only [m']
      rw [← mul_assoc, ← SpecialLinearGroup.coe_mul, mul_inv_cancel, SpecialLinearGroup.coe_one, one_mul]
    have hg : (g : M₂) = c * (1 + (p : M₂) ^ (n + 1) * m') := by
      rw [mul_add, mul_one, ← mul_assoc, ← ((Nat.cast_commute p (c : M₂)).pow_left (n + 1)).eq,
        mul_assoc, hcm, ← hm]
      abel
    have htr : (p : ℤ_[p]) ∣ m' 0 0 + m' 1 1 := by
      have h1 : det (1 + (p : M₂) ^ (n + 1) * m') = 1 := by
        have h2 := congrArg det hg
        rwa [det_mul, SpecialLinearGroup.det_coe, SpecialLinearGroup.det_coe, one_mul, eq_comm] at h2
      have h3 : (p : M₂) ^ (n + 1) * m' = (p : ℤ_[p]) ^ (n + 1) • m' := by
        rw [← Nat.cast_pow, ← nsmul_eq_mul, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
      rw [h3, det_fin_two] at h1
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, one_apply_eq, ne_eq, zero_ne_one, not_false_eq_true,
        one_apply_ne, one_ne_zero, zero_add] at h1
      have hp0 : (p : ℤ_[p]) ^ (n + 1) ≠ 0 :=
        pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
      refine ⟨-((p : ℤ_[p]) ^ n * (m' 0 0 * m' 1 1 - m' 0 1 * m' 1 0)), mul_left_cancel₀ hp0 ?_⟩
      linear_combination h1
    obtain ⟨y, hy, h⟩ := near_of_trace hp hC (Nat.succ_le_succ (Nat.zero_le n)) htr
    refine ⟨c * y, C.mul_mem hc hy, ?_⟩
    rw [hg, SpecialLinearGroup.coe_mul, ← mul_sub, ← neg_sub, mul_neg]
    exact (dvd_mul_left' _ h).neg_right

/-- **Serre's lemma.** For `p ≥ 5` a closed subgroup of `SL₂(ℤ_p)` that maps onto the quotient modulo `p` is
the whole group. -/
theorem serre (hp : 5 ≤ p) (hCc : IsClosed (C : Set SL(2, ℤ_[p])))
    (hC : ∀ g : SL(2, ℤ_[p]), ∃ c ∈ C, (p : M₂) ∣ (g : M₂) - c) : C = ⊤ := by
  refine eq_top_iff.2 fun g _ => ?_
  choose c hc h using fun n => exists_dvd_pow (by omega : 4 ≤ p) hC n g
  refine hCc.mem_of_tendsto (f := c) (b := atTop) ?_ (.of_forall hc)
  refine SpecialLinearGroup.isClosedEmbedding_val.isInducing.tendsto_nhds_iff.2 ?_
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  refine squeeze_zero (fun _ => norm_nonneg _) (g := fun n : ℕ => ((p : ℝ)⁻¹) ^ n) (fun n => ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp1))
  obtain ⟨z, hz⟩ := h n
  have h1 : (g : M₂) i j - (c n : M₂) i j = (p : ℤ_[p]) ^ (n + 1) * z i j := by
    rw [← Matrix.sub_apply, hz, ← Nat.cast_pow, ← nsmul_eq_mul, Matrix.smul_apply, nsmul_eq_mul, Nat.cast_pow]
  change ‖(c n : M₂) i j - (g : M₂) i j‖ ≤ _
  rw [norm_sub_rev, h1, norm_mul, norm_pow, PadicInt.norm_p]
  calc _ ≤ (p : ℝ)⁻¹ ^ (n + 1) * 1 := by gcongr; exact PadicInt.norm_le_one _
    _ ≤ (p : ℝ)⁻¹ ^ n := by
      rw [mul_one]
      exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hp1.le) (Nat.le_succ n)

end

end NonElementaryGroupWithoutUrs
