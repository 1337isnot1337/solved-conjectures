import Conjectures.Erdos84CycleSets.KatzTaoStep
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The Katz–Tao sums-differences theorem

Let `α` be the root of `x ^ 3 - 4 x + 2` in `(1, 2)`. For every `β > α` there are finitely many
slopes, all different from `-1`, such that the number of differences on a finite set of pairs is at
most the `β`-th power of the largest number of values of the corresponding projections. This is the
bound of Katz and Tao, *New bounds for Kakeya problems*, Section 4, for rational slopes. The proof
iterates `corner_step`. The independence losses telescope, so no uniformization is needed.
-/

set_option linter.style.header false

open Finset

namespace Erdos84CycleSets

/-! ## Nonnegative combinations of projection entropies -/

/-- `φ` is a nonnegative combination of evaluations with total weight `B`. -/
def Comb (B : ℝ) (φ : (ℚ → ℝ) → ℝ) : Prop :=
  ∃ w : ℚ →₀ ℝ, (∀ t, 0 ≤ w t) ∧ ∑ t ∈ w.support, w t = B ∧
    ∀ e, φ e = ∑ t ∈ w.support, w t * e t

lemma Comb.single (t : ℚ) : Comb 1 fun e => e t := by
  refine ⟨Finsupp.single t 1, fun s => ?_, ?_, fun e => ?_⟩
  · rw [Finsupp.single_apply]; split_ifs <;> norm_num
  · rw [Finsupp.support_single _ one_ne_zero]; simp
  · rw [Finsupp.support_single _ one_ne_zero]; simp

lemma Comb.add {B C : ℝ} {φ ψ : (ℚ → ℝ) → ℝ} (h : Comb B φ) (h' : Comb C ψ) :
    Comb (B + C) fun e => φ e + ψ e := by
  obtain ⟨w, h0, h1, h2⟩ := h
  obtain ⟨w', h0', h1', h2'⟩ := h'
  refine ⟨w + w', fun t => add_nonneg (h0 t) (h0' t), ?_, fun e => ?_⟩
  · rw [← h1, ← h1']
    exact Finsupp.sum_add_index' (h := fun _ c => c) (fun _ => rfl) fun _ _ _ => rfl
  · simp only [h2, h2']
    exact (Finsupp.sum_add_index' (h := fun t c => c * e t) (fun _ => zero_mul _)
      fun _ _ _ => add_mul _ _ _).symm

lemma Comb.congr {B C : ℝ} {φ : (ℚ → ℝ) → ℝ} (h : Comb B φ) (hB : B = C) : Comb C φ := hB ▸ h

lemma Comb.zero : Comb 0 fun _ => 0 := ⟨0, fun _ => le_rfl, by simp, by simp⟩

lemma Comb.mul {B c : ℝ} {φ : (ℚ → ℝ) → ℝ} (h : Comb B φ) (hc : 0 ≤ c) :
    Comb (c * B) fun e => c * φ e := by
  rcases hc.eq_or_lt with rfl | hc'
  · simpa using Comb.zero
  obtain ⟨w, h0, h1, h2⟩ := h
  refine ⟨c • w, fun t => mul_nonneg hc (h0 t), ?_, fun e => ?_⟩
  · rw [Finsupp.support_smul_eq hc'.ne', ← h1, mul_sum]; rfl
  · simp only [Finsupp.support_smul_eq hc'.ne', h2, mul_sum]
    exact sum_congr rfl fun t _ => by simp [mul_assoc]

lemma Comb.sum {ι : Type*} (s : Finset ι) {B : ι → ℝ} {φ : ι → (ℚ → ℝ) → ℝ}
    (h : ∀ i ∈ s, Comb (B i) (φ i)) : Comb (∑ i ∈ s, B i) fun e => ∑ i ∈ s, φ i e := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Comb.zero
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

/-- The linear sum-difference inequality holds with total weight `β`. -/
def SumDiff (β : ℝ) : Prop :=
  ∃ φ, Comb β φ ∧ ∀ (Ω : Type) [Fintype Ω] (p : Ω → ℝ), (∀ ω, 0 ≤ p ω) → ∀ X f : Ω → ℚ,
    Det p X f → entropy p X ≤ φ fun t => entropy p (proj X f t)

lemma SumDiff.mono {β β' : ℝ} (h : SumDiff β) (hb : β ≤ β') : SumDiff β' := by
  obtain ⟨φ, h1, h2⟩ := h
  refine ⟨_, by simpa using h1.add ((Comb.single 0).mul (sub_nonneg.2 hb)),
    fun Ω _ p hp X f hX => (h2 Ω p hp X f hX).trans ?_⟩
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.2 hb) (entropy_nonneg hp))

/-- Replacing `f` by `f + d X` moves the slopes away from any given finite set. -/
lemma SumDiff.exists_good {β : ℝ} (h : SumDiff β) (b : ℚ) :
    ∃ w : ℚ →₀ ℝ, (∀ t, 0 ≤ w t) ∧ ∑ t ∈ w.support, w t = β ∧ Good w ∧ ∀ t ∈ w.support, b < t := by
  obtain ⟨φ, ⟨w, h0, h1, h2⟩, h3⟩ := h
  obtain ⟨a, ha⟩ : ∃ a : ℚ, ∀ t ∈ w.support, a ≤ t := w.support.bddBelow.imp fun a h t ht => h ht
  set d : ℚ := b - a + 1 with hd
  refine ⟨w.embDomain (addRightEmbedding d), fun t => ?_, ?_, fun Ω _ p hp X f hX => ?_, ?_⟩
  · by_cases h : t ∈ Set.range (addRightEmbedding d)
    · obtain ⟨s, rfl⟩ := h
      rw [Finsupp.embDomain_apply_self]; exact h0 s
    · rw [Finsupp.embDomain_of_notMem_range _ _ _ h]
  · rw [Finsupp.support_embDomain, sum_map, ← h1]
    exact sum_congr rfl fun t _ => Finsupp.embDomain_apply_self _ _ _
  · have hX' : Det p X fun ω => f ω + d * X ω := fun ω ω' k1 k2 k3 => by
      simp only [hX _ _ k1 k2 k3, k3]
    have := h3 Ω p hp X _ hX'
    rw [h2] at this
    refine this.trans (le_of_eq ?_)
    rw [Finsupp.support_embDomain, sum_map]
    refine sum_congr rfl fun t _ => ?_
    rw [Finsupp.embDomain_apply_self]
    congr 2
    funext ω
    simp only [proj, addRightEmbedding_apply]; ring
  · intro t ht
    rw [Finsupp.support_embDomain, mem_map] at ht
    obtain ⟨s, hs, rfl⟩ := ht
    have := ha s hs
    simp only [addRightEmbedding_apply, hd]; linarith

lemma sumDiff_two : SumDiff 2 := by
  refine ⟨_, by simpa [one_add_one_eq_two] using (Comb.single 0).add (Comb.single 1),
    fun Ω _ p hp X f _ => ?_⟩
  refine le_trans (entropy_mono hp ?_) (entropy_pair_le hp)
  intro ω ω' _ _ h
  simp only [proj, Prod.mk.injEq] at h
  linarith [h.1, h.2]

/-! ## The iteration -/

private lemma dual_ne {r₁ r₂ r₃ u t : ℚ} (h1 : u ≠ r₁) (h2 : u ≠ r₃) (h3 : t ≠ r₁) (h4 : t ≠ r₂) :
    dual r₁ r₂ r₃ u t ≠ r₂ := by
  have h1 := sub_ne_zero.2 h1
  have h2 := sub_ne_zero.2 h2
  have h3 := sub_ne_zero.2 h3
  have h4 := sub_ne_zero.2 h4
  have : (t - r₂) * (u - r₁) / ((u - r₃) * (t - r₁)) ≠ 0 := by positivity
  simpa [dual] using this

/-- The step iterated `M` times. The weight of the loss stays bounded while the multiple of the
entropy grows. -/
lemma iterate_step {β : ℝ} (h : SumDiff β) (hβ : 1 < β) (M : ℕ) :
    ∃ a : ℝ, M ≤ a ∧ ∀ r₁ r₂ r₃ : ℚ, r₂ ≠ r₁ → ∃ φ,
      Comb (a * (3 * β ^ 2 + 2 * β - 2)) φ ∧
      ∀ (Ω : Type) [Fintype Ω] (p : Ω → ℝ), (∀ ω, 0 ≤ p ω) → ∀ X f : Ω → ℚ, Det p X f →
        a * ((β ^ 2 + 3 * β - 2) * entropy p X) ≤
          φ (fun t => entropy p (proj X f t)) + (β - 1) ^ 2 * loss p X f r₁ r₂ r₃ := by
  have hc : 0 < (β - 1) ^ 2 := by have : 0 < β - 1 := by linarith
                                  positivity
  induction M with
  | zero =>
    refine ⟨0, by simp, fun r₁ r₂ r₃ _ => ⟨_, by simpa using Comb.zero, fun Ω _ p hp X f hX => ?_⟩⟩
    have := loss_nonneg (X := X) (f := f) hp r₁ r₂ r₃
    simp only [zero_mul, zero_add]; positivity
  | succ M ih =>
    obtain ⟨a, ha, ih⟩ := ih
    have ha0 : 0 ≤ a := (Nat.cast_nonneg M).trans ha
    refine ⟨1 + β ^ 2 / (β - 1) ^ 2 * a, ?_, fun r₁ r₂ r₃ h21 => ?_⟩
    · have : 1 ≤ β ^ 2 / (β - 1) ^ 2 := by
        rw [one_le_div hc]; nlinarith
      push_cast; nlinarith
    obtain ⟨w, hw0, hw1, hw, hwb⟩ := h.exists_good (max r₁ (max r₂ r₃))
    have hs : ∀ t ∈ w.support, t ≠ r₁ ∧ t ≠ r₂ ∧ t ≠ r₃ := fun t ht => by
      have := hwb t ht
      simp only [max_lt_iff] at this
      exact ⟨this.1.ne', this.2.1.ne', this.2.2.ne'⟩
    have ih' : ∀ x : ℚ × ℚ, ∃ φ, x.1 ∈ w.support → x.2 ∈ w.support →
        Comb (a * (3 * β ^ 2 + 2 * β - 2)) φ ∧
        ∀ (Ω : Type) [Fintype Ω] (p : Ω → ℝ), (∀ ω, 0 ≤ p ω) → ∀ X f : Ω → ℚ, Det p X f →
        a * ((β ^ 2 + 3 * β - 2) * entropy p X) ≤ φ (fun t => entropy p (proj X f t)) +
          (β - 1) ^ 2 * loss p X f r₂ (dual r₁ r₂ r₃ x.1 x.2) x.2 := by
      intro x
      by_cases hx : x.1 ∈ w.support ∧ x.2 ∈ w.support
      · obtain ⟨φ, h⟩ := ih r₂ (dual r₁ r₂ r₃ x.1 x.2) x.2
          (dual_ne (hs _ hx.1).1 (hs _ hx.1).2.2 (hs _ hx.2).1 (hs _ hx.2).2.1)
        exact ⟨φ, fun _ _ => h⟩
      · exact ⟨fun _ => 0, fun h1 h2 => absurd ⟨h1, h2⟩ hx⟩
    choose φ hφ using ih'
    have c1 := (Comb.single r₁).mul (show 0 ≤ β - 1 by linarith)
    have c2 := (Comb.single r₂).mul (show 0 ≤ 2 * β - 1 by linarith)
    have c3 : Comb ((β - 1) * β) fun e => (β - 1) * ∑ t ∈ w.support, w t * e t := by
      rw [← hw1]
      refine Comb.mul (Comb.sum _ fun t _ => ?_) (by rw [hw1]; linarith)
      simpa using (Comb.single t).mul (hw0 t)
    have c4 : Comb (β * (β * 2)) fun e => ∑ u ∈ w.support, w u * ∑ t ∈ w.support,
        w t * (e t + e (dual r₁ r₂ r₃ u t)) := by
      have : β * (β * 2) = ∑ u ∈ w.support, w u * ∑ t ∈ w.support, w t * (1 + 1) := by
        rw [← sum_mul, ← sum_mul, hw1]; ring
      rw [this]
      exact Comb.sum _ fun u _ => (Comb.sum _ fun t _ =>
        ((Comb.single t).add (Comb.single _)).mul (hw0 t)).mul (hw0 u)
    have c5 : Comb (β * (β * (a * (3 * β ^ 2 + 2 * β - 2)))) fun e =>
        ∑ u ∈ w.support, w u * ∑ t ∈ w.support, w t * φ (u, t) e := by
      have : β * (β * (a * (3 * β ^ 2 + 2 * β - 2))) = ∑ u ∈ w.support, w u *
          ∑ t ∈ w.support, w t * (a * (3 * β ^ 2 + 2 * β - 2)) := by
        rw [← sum_mul, ← sum_mul, hw1]
      rw [this]
      exact Comb.sum _ fun u hu => (Comb.sum _ fun t ht =>
        (hφ (u, t) hu ht).1.mul (hw0 t)).mul (hw0 u)
    refine ⟨_, ((((c1.add c2).add c3).add c4).add (c5.mul (inv_nonneg.2 hc.le))).congr ?_,
      fun Ω _ p hp X f hX => ?_⟩
    · field_simp; ring
    · have h1 := corner_step (w := w) hw0 hw hw1 hβ.le h21 hs hp hX (r₃ := r₃)
      have h2 : β * (β * (a * ((β ^ 2 + 3 * β - 2) * entropy p X))) ≤
          ∑ u ∈ w.support, w u * ∑ t ∈ w.support, w t * φ (u, t) (fun t => entropy p (proj X f t)) +
          (β - 1) ^ 2 * ∑ u ∈ w.support, w u * ∑ t ∈ w.support,
            w t * loss p X f r₂ (dual r₁ r₂ r₃ u t) t := by
        calc _ = ∑ u ∈ w.support, w u * ∑ t ∈ w.support,
              w t * (a * ((β ^ 2 + 3 * β - 2) * entropy p X)) := by
              rw [← sum_mul, ← sum_mul, hw1]
          _ ≤ ∑ u ∈ w.support, w u * ∑ t ∈ w.support, w t *
              (φ (u, t) (fun t => entropy p (proj X f t)) +
                (β - 1) ^ 2 * loss p X f r₂ (dual r₁ r₂ r₃ u t) t) := by
              gcongr with u hu t ht
              · exact hw0 u
              · exact hw0 t
              · exact (hφ (u, t) hu ht).2 Ω p hp X f hX
          _ = _ := by
              simp only [mul_add, sum_add_distrib]
              congr 1
              simp only [mul_sum]
              exact sum_congr rfl fun u _ => sum_congr rfl fun t _ => by ring
      have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hc.le)
      rw [mul_add, ← mul_assoc ((β - 1) ^ 2)⁻¹ ((β - 1) ^ 2), inv_mul_cancel₀ hc.ne', one_mul] at h3
      have h4 : (1 + β ^ 2 / (β - 1) ^ 2 * a) * ((β ^ 2 + 3 * β - 2) * entropy p X) =
          (β ^ 2 + 3 * β - 2) * entropy p X +
          ((β - 1) ^ 2)⁻¹ * (β * (β * (a * ((β ^ 2 + 3 * β - 2) * entropy p X)))) := by
        rw [div_eq_mul_inv]; ring
      rw [h4]
      linarith

/-- Theorem 4.1 of Katz and Tao in linear form. -/
theorem SumDiff.step {β ε : ℝ} (h : SumDiff β) (hβ : 1 < β) (hε : 0 < ε) :
    SumDiff ((3 * β ^ 2 + 2 * β - 2) / (β ^ 2 + 3 * β - 2) + ε) := by
  have hA : 0 < β ^ 2 + 3 * β - 2 := by nlinarith
  have hc : 0 ≤ (β - 1) ^ 2 := sq_nonneg _
  obtain ⟨M, hM⟩ := exists_nat_gt (max 1 (2 * (β - 1) ^ 2 / ((β ^ 2 + 3 * β - 2) * ε)))
  obtain ⟨a, ha, H⟩ := iterate_step h hβ M
  have ha1 : 1 < a := (le_max_left _ _).trans_lt (hM.trans_le ha)
  have ha2 : 2 * (β - 1) ^ 2 / ((β ^ 2 + 3 * β - 2) * ε) < a :=
    (le_max_right _ _).trans_lt (hM.trans_le ha)
  have ha0 : 0 < a := by linarith
  obtain ⟨φ, hφ, H⟩ := H 0 1 2 one_ne_zero
  have key : SumDiff ((a * (β ^ 2 + 3 * β - 2))⁻¹ * (a * (3 * β ^ 2 + 2 * β - 2) +
      (β - 1) ^ 2 * (1 + 1))) := by
    refine ⟨_, (hφ.add (((Comb.single 2).add (Comb.single 1)).mul hc)).mul (by positivity),
      fun Ω _ p hp X f hX => ?_⟩
    have h1 := H Ω p hp X f hX
    have h2 := mul_le_mul_of_nonneg_left (loss_le (X := X) (f := f) hp 0 1 2) hc
    rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    linarith
  refine key.mono ?_
  rw [div_lt_iff₀ (by positivity)] at ha2
  rw [← div_eq_inv_mul, div_add' _ _ _ hA.ne', div_le_div_iff₀ (by positivity) hA]
  nlinarith [mul_pos ha0 hA]

/-- The linear inequality holds above the root of the cubic. -/
theorem sumDiff_of_root_lt {α : ℝ} (h1 : 1 < α) (hroot : α ^ 3 - 4 * α + 2 = 0)
    {β : ℝ} (hβ : α < β) : SumDiff β := by
  have hα : 6 / 5 < α := by
    by_contra h
    push Not at h
    nlinarith [mul_nonneg (sub_nonneg.2 h1.le) (sub_nonneg.2 h)]
  let T : Set ℝ := {b | 1 < b ∧ SumDiff b}
  have hT2 : (2 : ℝ) ∈ T := ⟨by norm_num, sumDiff_two⟩
  have hbdd : BddBelow T := ⟨1, fun b hb => hb.1.le⟩
  set s := sInf T with hs
  have hs1 : 1 ≤ s := le_csInf ⟨2, hT2⟩ fun b hb => hb.1.le
  suffices hsα : s ≤ α by
    obtain ⟨b, hb, hb'⟩ := exists_lt_of_csInf_lt ⟨2, hT2⟩ (hsα.trans_lt hβ)
    exact hb.2.mono hb'.le
  by_contra hlt
  push Not at hlt
  let F : ℝ → ℝ := fun b => (3 * b ^ 2 + 2 * b - 2) / (b ^ 2 + 3 * b - 2)
  have hden : 0 < s ^ 2 + 3 * s - 2 := by nlinarith
  have hFs : F s < s := by
    simp only [F]
    rw [div_lt_iff₀ hden]
    have : 0 < (s - α) * (s ^ 2 + s * α + α ^ 2 - 4) :=
      mul_pos (by linarith) (by nlinarith)
    nlinarith
  have hcont : ContinuousAt F s := by
    refine ContinuousAt.div (by fun_prop) (by fun_prop) hden.ne'
  have hev := hcont.eventually (gt_mem_nhds hFs)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨b, hb, hb'⟩ := exists_lt_of_csInf_lt ⟨2, hT2⟩ (show sInf T < s + δ by linarith)
  have hbs : s ≤ b := csInf_le hbdd hb
  have hFb : F b < s := hball (by rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith)
  have h3 := hb.2.step hb.1 (show 0 < (s - F b) / 2 by linarith)
  have hb1 := hb.1
  have hdb : 0 < b ^ 2 + 3 * b - 2 := by nlinarith
  have hF1 : 1 < F b := by
    simp only [F]; rw [one_lt_div hdb]; nlinarith
  have h4 : F b + (s - F b) / 2 ∈ T := ⟨by linarith, h3⟩
  have := csInf_le hbdd h4
  linarith

/-! ## The cardinality form -/

/-- A usable form. There are finitely many positive rational `t` such that, for every finite set `R`
of rationals and every map `f` on it, the size of `R` is at most `N ^ β` once all the maps `f + t x`
have at most `N` values on `R`. -/
theorem card_le_of_projections {α : ℝ} (h1 : 1 < α) (hroot : α ^ 3 - 4 * α + 2 = 0)
    {β : ℝ} (hβ : α < β) : ∃ T : Finset ℚ, (∀ t ∈ T, 0 < t) ∧ ∀ (R : Finset ℚ) (f : ℚ → ℚ) (N : ℕ),
      0 < N → (∀ t ∈ T, (R.image fun x => f x + t * x).card ≤ N) → (R.card : ℝ) ≤ (N : ℝ) ^ β := by
  obtain ⟨w, hw0, hw1, hw, hwb⟩ := (sumDiff_of_root_lt h1 hroot hβ).exists_good 0
  refine ⟨w.support, hwb, fun R f N hN h => ?_⟩
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rcases R.eq_empty_or_nonempty with rfl | hR
  · simpa using Real.rpow_nonneg hN'.le β
  have hR' : (0 : ℝ) < R.card := by exact_mod_cast hR.card_pos
  have h2 := hw R (fun _ => 1) (fun _ => zero_le_one) (fun x => x.1) (fun x => f x.1)
    fun ω ω' _ _ h => congrArg f h
  rw [entropy_one_of_injective Subtype.val_injective] at h2
  have h3 : ∀ t ∈ w.support, entropy (fun _ : R => (1 : ℝ)) (proj (fun x => x.1)
      (fun x => f x.1) t) ≤ R.card * Real.log N := by
    intro t ht
    have h4 := entropy_le_card (p := fun _ : R => (1 : ℝ)) (fun _ => zero_le_one)
      (X := proj (fun x => x.1) (fun x => f x.1) t) hN ?_
    · simpa using h4
    · refine le_trans (card_le_card ?_) (h t ht)
      intro y hy
      obtain ⟨x, -, rfl⟩ := mem_image.1 hy
      exact mem_image.2 ⟨x.1, x.2, rfl⟩
  have h5 : (R.card : ℝ) * Real.log R.card ≤ β * (R.card * Real.log N) := by
    calc _ ≤ _ := by simpa using h2
      _ ≤ ∑ t ∈ w.support, w t * (R.card * Real.log N) :=
          sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (h3 t ht) (hw0 t)
      _ = _ := by rw [← sum_mul, hw1]
  have h6 : Real.log R.card ≤ β * Real.log N := by
    have : (R.card : ℝ) * Real.log R.card ≤ R.card * (β * Real.log N) := by linarith
    exact le_of_mul_le_mul_left this hR'
  rw [← Real.log_rpow hN'] at h6
  exact (Real.log_le_log_iff hR' (Real.rpow_pos_of_pos hN' _)).1 h6

/-- The projection of slope `z`; the slope at infinity is `none`. -/
def slopeProj : Option ℚ → ℚ × ℚ → ℚ
  | some z, x => x.1 + z * x.2
  | none, x => x.2

/-- **The Katz–Tao theorem for rational slopes** (equation (2) of `POWER.md`). Let `α` be the root of
`x ^ 3 - 4 x + 2` in `(1, 2)`. For every `β > α` there is a finite nonempty set of slopes in
`ℚ ∪ {∞}` other than `-1` such that every finite nonempty set `E ⊆ ℚ²` satisfies
`|π₋₁(E)| ≤ (max |π_z(E)|) ^ β`. -/
theorem katz_tao {α : ℝ} (h1 : 1 < α) (hroot : α ^ 3 - 4 * α + 2 = 0) {β : ℝ} (hβ : α < β) :
    ∃ (Z : Finset (Option ℚ)) (hZ : Z.Nonempty), some (-1) ∉ Z ∧ ∀ E : Finset (ℚ × ℚ), E.Nonempty →
      ((E.image (slopeProj (some (-1)))).card : ℝ) ≤
        ((Z.sup' hZ fun z => (E.image (slopeProj z)).card : ℕ) : ℝ) ^ β := by
  classical
  obtain ⟨T, hT, H⟩ := card_le_of_projections h1 hroot hβ
  refine ⟨insert none (T.image fun t => some ((1 - t) / t)), insert_nonempty _ _, ?_,
    fun E hE => ?_⟩
  · simp only [mem_insert, mem_image, Option.some.injEq, reduceCtorEq, false_or, not_exists, not_and]
    intro t ht h
    have := (hT t ht).ne'
    rw [div_eq_iff this] at h
    linarith
  set N := (insert none (T.image fun t => some ((1 - t) / t))).sup' (insert_nonempty _ _)
    fun z => (E.image (slopeProj z)).card with hN
  have hmem : ∀ x ∈ E.image (slopeProj (some (-1))), ∃ g ∈ E, slopeProj (some (-1)) g = x :=
    fun x hx => mem_image.1 hx
  choose! g hg hg' using hmem
  have hN0 : 0 < N := by
    refine lt_of_lt_of_le (hE.image (slopeProj none)).card_pos ?_
    exact le_sup' (fun z => (E.image (slopeProj z)).card) (mem_insert_self _ _)
  refine H _ (fun x => (g x).2) N hN0 fun t ht => ?_
  have ht0 := (hT t ht).ne'
  refine le_trans ?_ (le_sup' (fun z => (E.image (slopeProj z)).card)
    (mem_insert_of_mem (mem_image_of_mem _ ht)))
  have hsub : (E.image (slopeProj (some (-1)))).image (fun x => (g x).2 + t * x) ⊆
      (E.image (slopeProj (some ((1 - t) / t)))).image fun y => t * y := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    refine mem_image.2 ⟨_, mem_image_of_mem _ (hg x hx), ?_⟩
    have := hg' x hx
    simp only [slopeProj] at this ⊢
    generalize g x = y at this ⊢
    rw [← this]
    field_simp; ring
  exact (card_le_card hsub).trans card_image_le

/-- The cubic `x ^ 3 - 4 x + 2` has exactly one root in `(1, 2)`, and the root lies between
`1.67513` and `1.67514`. -/
theorem existsUnique_root :
    ∃ α : ℝ, (1 < α ∧ α < 2 ∧ α ^ 3 - 4 * α + 2 = 0) ∧ (1.67513 < α ∧ α < 1.67514) ∧
      ∀ x : ℝ, 1 < x → x < 2 → x ^ 3 - 4 * x + 2 = 0 → x = α := by
  have hc : ContinuousOn (fun x : ℝ => x ^ 3 - 4 * x + 2) (Set.Icc 1.67513 1.67514) := by fun_prop
  obtain ⟨α, hα, h0⟩ := intermediate_value_Ioo (by norm_num) hc
    (show (0 : ℝ) ∈ Set.Ioo _ _ by constructor <;> norm_num)
  simp only at h0
  refine ⟨α, ⟨by linarith [hα.1], by linarith [hα.2], h0⟩, hα, fun x h1 h2 hx => ?_⟩
  have h3 : (x - α) * (x ^ 2 + x * α + α ^ 2 - 4) = 0 := by linear_combination hx - h0
  rcases mul_eq_zero.1 h3 with h | h
  · linarith
  · nlinarith [hα.1]

end Erdos84CycleSets
