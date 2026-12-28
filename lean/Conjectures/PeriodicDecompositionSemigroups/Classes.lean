import Conjectures.PeriodicDecompositionSemigroups.Scalar
import Mathlib.Data.Fintype.Quotient

/-!
# Commensurability classes and Lemma 3

Positive numbers `t_1, ..., t_n` are grouped into classes of numbers with rational quotients, and
each class gets a common multiple. `lemma_3` is Lemma 3 of the written proof.
-/

open Filter Topology Set
open scoped NNReal

namespace PeriodicDecompositionSemigroups

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The commensurability classes of `t_1, ..., t_n`, indexed by `κ`, together with a positive
common multiple `P c` of the elements of each class `c`. -/
structure CommensurableClasses {n : ℕ} (t : Fin n → ℝ≥0) (κ : Type*) where
  /-- The class of `t j`. -/
  cls : Fin n → κ
  /-- Every class is nonempty. -/
  cls_surjective : Function.Surjective cls
  /-- Two numbers are in the same class exactly if their quotient is rational. -/
  cls_eq_iff : ∀ i j, cls i = cls j ↔ ∃ q : ℚ, (t i : ℝ) / t j = q
  /-- The common multiple. -/
  P : κ → ℝ≥0
  /-- `P c` is a positive integer multiple of each element of the class `c`. -/
  multiple : ∀ j, ∃ k : ℕ, 0 < k ∧ P (cls j) = k * t j

lemma CommensurableClasses.P_pos {n : ℕ} {t : Fin n → ℝ≥0} (ht : ∀ j, 0 < t j) {κ : Type*}
    (C : CommensurableClasses t κ) (c : κ) : 0 < C.P c := by
  obtain ⟨j, rfl⟩ := C.cls_surjective c
  obtain ⟨k, hk, h⟩ := C.multiple j
  rw [h]
  exact mul_pos (by exact_mod_cast hk) (ht j)

/-- Common multiples of different classes have irrational quotient. -/
lemma CommensurableClasses.irrational {n : ℕ} {t : Fin n → ℝ≥0} (ht : ∀ j, 0 < t j) {κ : Type*}
    (C : CommensurableClasses t κ) {c d : κ} (hcd : c ≠ d) :
    Irrational ((C.P c : ℝ) / C.P d) := by
  obtain ⟨i, rfl⟩ := C.cls_surjective c
  obtain ⟨j, rfl⟩ := C.cls_surjective d
  rintro ⟨q, hq⟩
  apply hcd
  rw [C.cls_eq_iff]
  obtain ⟨k, hk, h⟩ := C.multiple i
  obtain ⟨l, hl, h'⟩ := C.multiple j
  have hi : (0 : ℝ) < t i := ht i
  have hj : (0 : ℝ) < t j := ht j
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  refine ⟨q * l / k, ?_⟩
  rw [h, h'] at hq
  push_cast at hq ⊢
  rw [hq]
  field_simp

/-- Commensurability classes with common multiples exist, for finitely many classes. -/
lemma exists_commensurableClasses {n : ℕ} (t : Fin n → ℝ≥0) (ht : ∀ j, 0 < t j) :
    ∃ (κ : Type) (_ : Fintype κ), Nonempty (CommensurableClasses t κ) := by
  classical
  have ht' : ∀ j, (0 : ℝ) < t j := ht
  let S : Setoid (Fin n) :=
    { r := fun i j => ∃ q : ℚ, (t i : ℝ) / t j = q
      iseqv :=
        { refl := fun i => ⟨1, by rw [div_self (ht' i).ne']; simp⟩
          symm := by
            rintro i j ⟨q, hq⟩
            exact ⟨q⁻¹, by rw [Rat.cast_inv, ← hq, inv_div]⟩
          trans := by
            rintro i j k ⟨q, hq⟩ ⟨r, hr⟩
            refine ⟨q * r, ?_⟩
            rw [Rat.cast_mul, ← hq, ← hr, div_mul_div_cancel₀ (ht' j).ne'] } }
  have key : ∀ c : Quotient S, ∃ P : ℝ≥0, ∀ j, Quotient.mk S j = c →
      ∃ k : ℕ, 0 < k ∧ P = k * t j := by
    intro c
    obtain ⟨r, rfl⟩ := Quotient.exists_rep c
    have h1 : ∀ j, ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
        (Quotient.mk S j = Quotient.mk S r → t r * a = t j * b) := by
      intro j
      by_cases hj : Quotient.mk S j = Quotient.mk S r
      · obtain ⟨q, hq⟩ : ∃ q : ℚ, (t j : ℝ) / t r = q := Quotient.exact hj
        have hq0 : 0 < q := by
          have : (0 : ℝ) < q := hq ▸ div_pos (ht' j) (ht' r)
          exact_mod_cast this
        refine ⟨q.num.toNat, q.den, ?_, q.den_pos, fun _ => ?_⟩
        · have := Rat.num_pos.2 hq0
          omega
        · have h2 : ((q.num.toNat : ℕ) : ℝ) = q * q.den := by
            have h3 : ((q.num.toNat : ℕ) : ℤ) = q.num :=
              Int.toNat_of_nonneg (Rat.num_pos.2 hq0).le
            have h4 : ((q.num.toNat : ℕ) : ℝ) = (q.num : ℝ) := by exact_mod_cast h3
            rw [h4]
            exact_mod_cast (Rat.mul_den_eq_num q).symm
          ext
          push_cast
          rw [h2, ← hq]
          field_simp [(ht' r).ne']
      · exact ⟨1, 1, one_pos, one_pos, fun h => absurd h hj⟩
    choose a b ha hb hab using h1
    refine ⟨t r * (∏ j, a j : ℕ), fun j hj => ?_⟩
    obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem a (Finset.mem_univ j)
    have hm0 : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · rw [h, mul_zero] at hm
        exact absurd hm (Finset.prod_pos fun i _ => ha i).ne'
      · exact h
    refine ⟨b j * m, Nat.mul_pos (hb j) hm0, ?_⟩
    rw [hm, Nat.cast_mul, ← mul_assoc, hab j hj]
    push_cast
    ring
  choose P hP using key
  exact ⟨Quotient S, inferInstance, ⟨{
    cls := Quotient.mk S
    cls_surjective := Quotient.exists_rep
    cls_eq_iff := fun i j => ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩
    P := P
    multiple := fun j => hP _ j rfl }⟩⟩

/-- `C_0(P)`: the continuous functions on the line with period `P` and mean value zero. -/
def IsC0 (P : ℝ) (G : ℝ → 𝕜) : Prop :=
  Continuous G ∧ Function.Periodic G P ∧ ∫ x in (0 : ℝ)..P, G x = 0

lemma norm_le_supNorm {g : ℝ≥0 → 𝕜} (hg : IsBUC g) (t : ℝ≥0) : ‖g t‖ ≤ supNorm g := by
  obtain ⟨-, C, hC⟩ := hg
  exact le_ciSup (f := fun t => ‖g t‖) ⟨C, by rintro _ ⟨s, rfl⟩; exact hC s⟩ t

lemma norm_diff_le_omega {g : ℝ≥0 → 𝕜} (hg : IsBUC g) (s t : ℝ≥0) :
    ‖g (t + s) - g t‖ ≤ omega g s := by
  obtain ⟨-, C, hC⟩ := hg
  exact le_ciSup (f := fun t => ‖diff 𝕜 s g t‖) ⟨C + C, by
    rintro _ ⟨r, rfl⟩
    exact (norm_sub_le _ _).trans (add_le_add (hC _) (hC _))⟩ t

lemma uniformContinuous_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → 𝕜}
    (hf : ∀ i, UniformContinuous (f i)) : UniformContinuous fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using uniformContinuous_const
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i).add ih

/-- **Lemma 3.** A bounded uniformly continuous function on the half-line that is annihilated by
the product of the difference operators is a constant plus one mean-zero periodic function for
each commensurability class, and these are controlled by the supremum norm and by the modulus
`ω(g, s)`. The bounds for `G c` hold on the whole line. -/
theorem lemma_3 {n : ℕ} (t : Fin n → ℝ≥0) (ht : ∀ j, 0 < t j) {κ : Type*} [Fintype κ]
    (C : CommensurableClasses t κ) {g : ℝ≥0 → 𝕜} (hg : IsBUC g)
    (h : (List.ofFn fun j => diff 𝕜 (t j)).prod g = 0) :
    ∃ (μ : 𝕜) (G : κ → ℝ → 𝕜), (∀ c, IsC0 (C.P c) (G c)) ∧
      (∀ s : ℝ≥0, g s = μ + ∑ c, G c s) ∧
      ‖μ‖ ≤ supNorm g ∧
      (∀ c x, ‖G c x‖ ≤ 2 * supNorm g) ∧
      ∀ c (s : ℝ≥0) (x : ℝ), ‖G c (x + s) - G c x‖ ≤ omega g s := by
  classical
  obtain ⟨g', hg', hsum⟩ := lemma_2 t hg h
  have hext := fun j => exists_periodic_extension (hg' j).1.1 (ht j) fun s =>
    sub_eq_zero.1 (congrFun (hg' j).2 s)
  choose e heu hep hee using hext
  have hP : ∀ c, (0 : ℝ) < C.P c := C.P_pos ht
  -- the sum over a class, its mean value, and the mean-zero part
  let H : κ → ℝ → 𝕜 := fun c x => ∑ j with C.cls j = c, e j x
  have hHu : ∀ c, UniformContinuous (H c) := fun c =>
    uniformContinuous_sum _ heu
  have hHp : ∀ c, Function.Periodic (H c) (C.P c) := by
    intro c x
    refine Finset.sum_congr rfl fun j hj => ?_
    obtain ⟨k, -, hk⟩ := C.multiple j
    rw [(Finset.mem_filter.1 hj).2] at hk
    rw [hk]
    simpa using (hep j).nat_mul k x
  let m : κ → 𝕜 := fun c => ((C.P c : ℝ)⁻¹ : ℝ) • ∫ x in (0 : ℝ)..C.P c, H c x
  let G : κ → ℝ → 𝕜 := fun c x => H c x - m c
  have hGu : ∀ c, UniformContinuous (G c) := fun c => (hHu c).sub uniformContinuous_const
  have hGp : ∀ c, Function.Periodic (G c) (C.P c) := fun c x => by simp only [G, hHp c x]
  have hG0 : ∀ c, ∫ x in (0 : ℝ)..C.P c, G c x = 0 := by
    intro c
    simp only [G]
    rw [intervalIntegral.integral_sub ((hHu c).continuous.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const, sub_zero]
    simp only [m]
    rw [smul_smul, mul_inv_cancel₀ (hP c).ne', one_smul, sub_self]
  have hgs : ∀ s : ℝ≥0, g s = ∑ c, m c + ∑ c, G c s := by
    intro s
    rw [← Finset.sum_add_distrib]
    simp only [G, H, add_sub_cancel]
    rw [Finset.sum_fiberwise Finset.univ C.cls (fun j => e j s), hsum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => (hee j s).symm
  have hGb : ∀ c, ∃ D, ∀ x, ‖G c x‖ ≤ D := by
    intro c
    obtain ⟨D, hD⟩ :=
      ((hGp c).isBounded_of_continuous (hP c).ne' (hGu c).continuous).exists_norm_le
    exact ⟨D, fun x => hD _ ⟨x, rfl⟩⟩
  -- averaging along `P c` recovers `μ + G c`
  have hmean : ∀ c (s : ℝ≥0), uMean (fun k : ℕ => g (s + k * C.P c)) = ∑ c, m c + G c s := by
    intro c s
    let a : Option κ → ℕ → 𝕜 := fun o k =>
      o.elim (∑ c, m c) fun d => G d (s + k * C.P c)
    have ha : ∀ o, TotallyBounded (range (a o)) := by
      rintro (_ | d)
      · exact totallyBounded_range_of_norm_le (C := ‖∑ c, m c‖) fun k => le_rfl
      · obtain ⟨D, hD⟩ := hGb d
        exact totallyBounded_range_of_norm_le fun k => hD _
    have h1 : (fun k : ℕ => g (s + k * C.P c)) = fun k => ∑ o, a o k := by
      funext k
      rw [hgs, Fintype.sum_option]
      simp [a]
    rw [h1, uMean_sum _ ha, Fintype.sum_option]
    congr 1
    · exact uMean_const _
    · rw [Finset.sum_eq_single c]
      · have h2 : a (some c) = fun _ => G c s := by
          funext k
          simpa [a] using (hGp c).nat_mul k (s : ℝ)
        rw [h2, uMean_const]
      · intro d _ hd
        exact uMean_eq_zero_of_irrational (hGu d) (hP d) (hGp d)
          (C.irrational ht (Ne.symm hd)) (hG0 d) s
      · simp
  -- by periodicity every point of the line can be moved to the half-line
  have hmove : ∀ c (x : ℝ), ∃ s : ℝ≥0, ∀ r : ℝ, G c (x + r) = G c (s + r) := by
    intro c x
    obtain ⟨k, hk⟩ := exists_nat_ge (-x / C.P c)
    have hk' : 0 ≤ x + k * C.P c := by
      have := (div_le_iff₀ (hP c)).1 hk
      linarith
    refine ⟨⟨_, hk'⟩, fun r => ?_⟩
    have := (hGp c).nat_mul k (x + r)
    rw [← this]
    congr 1
    change x + r + k * C.P c = x + k * C.P c + r
    ring
  have hgtb : ∀ c (s : ℝ≥0), ∀ k : ℕ, ‖g (s + k * C.P c)‖ ≤ supNorm g := fun c s k =>
    norm_le_supNorm hg _
  have hbd : ∀ c (x : ℝ), ‖∑ c, m c + G c x‖ ≤ supNorm g := by
    intro c x
    obtain ⟨s, hs⟩ := hmove c x
    have := hs 0
    rw [add_zero, add_zero] at this
    rw [this, ← hmean]
    exact norm_uMean_le (totallyBounded_range_of_norm_le (hgtb c s)) (hgtb c s)
  have hμ : ‖∑ c, m c‖ ≤ supNorm g := by
    rcases isEmpty_or_nonempty κ with hκ | ⟨⟨c⟩⟩
    · simpa using (norm_nonneg _).trans (norm_le_supNorm hg 0)
    · have h1 : ∫ x in (0 : ℝ)..C.P c, (∑ c, m c + G c x) = ((C.P c : ℝ)) • ∑ c, m c := by
        rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
          ((hGu c).continuous.intervalIntegrable _ _), hG0 c, add_zero,
          intervalIntegral.integral_const, sub_zero]
      have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := C.P c)
        (f := fun x => ∑ c, m c + G c x) (C := supNorm g) fun x _ => hbd c x
      rw [h1, norm_smul, sub_zero, abs_of_pos (hP c), Real.norm_of_nonneg (hP c).le,
        mul_comm] at h2
      exact le_of_mul_le_mul_right h2 (hP c)
  refine ⟨∑ c, m c, G, fun c => ⟨(hGu c).continuous, hGp c, hG0 c⟩, hgs, hμ, ?_, ?_⟩
  · intro c x
    calc ‖G c x‖ = ‖(∑ c, m c + G c x) - ∑ c, m c‖ := by rw [add_sub_cancel_left]
      _ ≤ supNorm g + supNorm g := (norm_sub_le _ _).trans (add_le_add (hbd c x) hμ)
      _ = 2 * supNorm g := (two_mul _).symm
  · intro c s x
    obtain ⟨y, hy⟩ := hmove c x
    have hy0 := hy 0
    rw [add_zero, add_zero] at hy0
    have h1 : G c (x + s) - G c x
        = uMean (fun k : ℕ => g (y + s + k * C.P c)) - uMean fun k : ℕ => g (y + k * C.P c) := by
      rw [hmean, hmean, hy, hy0, NNReal.coe_add]
      abel
    rw [h1]
    refine norm_uMean_sub_le (hgtb c _) (hgtb c _) fun k => ?_
    rw [add_right_comm]
    exact norm_diff_le_omega hg s _

end PeriodicDecompositionSemigroups
