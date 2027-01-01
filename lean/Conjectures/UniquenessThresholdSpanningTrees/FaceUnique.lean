import Conjectures.MinimalSpanningForests.Animals
import Conjectures.UniquenessThresholdSpanningTrees.Perc
import Conjectures.UniquenessThresholdSpanningTrees.Const
import Conjectures.UniquenessThresholdSpanningTrees.TwoSets
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Uniqueness of the infinite open cluster in a face

This file proves the uniqueness statement in Lemma 1. Let `X` be a set of vertices of a face such
that all `A`-edges between `X` and its complement are closed. An element `k` is bad for `X` if in
some ball of radius about `R / 2` close to `k` at least one half of the elements are on the other
side. At each step between `X` and its complement one endpoint is bad. The probability that all
elements of a given finite set are bad for some `X` is exponentially small, so the components of bad
elements are finite, and `false_of_two` gives the uniqueness.
-/

open MeasureTheory Set
open scoped ENNReal
open WiredMinimalSpanningForestEnds (Labels law openGraph DegreeLE)
open MinimalSpanningForests (law_closed openGraph_adj an exists_animal an_mono tsum_an_le)

namespace UniquenessThresholdSpanningTrees

noncomputable section

open scoped Classical

variable {R : ℕ} {p : ℝ}

lemma Ball_split {m n : ℕ} {s : A} (h : s ∈ Ball (m + n)) :
    ∃ a ∈ Ball m, ∃ b ∈ Ball n, s = a * b := by
  induction n generalizing s with
  | zero => exact ⟨s, h, 1, one_mem_Ball 0, (mul_one s).symm⟩
  | succ n ih =>
    obtain ⟨c, hc, t, ht, rfl⟩ := mem_Ball_succ.1 h
    obtain ⟨a, ha, b, hb, rfl⟩ := ih hc
    exact ⟨a, ha, b * t, mem_Ball_succ.2 ⟨b, hb, t, ht, rfl⟩, mul_assoc _ _ _⟩

/-- The smaller radius. -/
def r1 (R : ℕ) : ℕ := R / 2

/-- The larger radius. -/
def r2 (R : ℕ) : ℕ := R - R / 2

lemma r_add (R : ℕ) : r2 R + r1 R = R := by unfold r1 r2; omega

lemma r1_le (R : ℕ) : r1 R ≤ r2 R := by unfold r1 r2; omega

/-- The ball of radius `r1 R` around `m`. -/
def Qb (R : ℕ) (m : A) : Finset A := (Ball (r1 R)).image (m * ·)

lemma card_Qb (R : ℕ) (m : A) : (Qb R m).card = (Ball (r1 R)).card :=
  Finset.card_image_of_injective _ (mul_right_injective m)

lemma Qb_near {m z w : A} (hz : z ∈ Qb R m) (hw : w ∈ Qb R m) : z⁻¹ * w ∈ Ball R := by
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hz
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hw
  have := Ball_mul (Ball_mono (r1_le R) (Ball_inv ha)) hb
  rw [r_add] at this
  rwa [mul_inv_rev, mul_assoc, inv_mul_cancel_left]

lemma near_Qb {k h w : A} (hh : h ∈ Ball (r2 R)) (hw : w ∈ Qb R (k * h)) : k⁻¹ * w ∈ Ball R := by
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hw
  have := Ball_mul hh hb
  rw [r_add] at this
  rwa [mul_assoc, inv_mul_cancel_left]

/-- The elements of a ball that are on the other side of `X` than `k`. -/
def opp (R : ℕ) (X : Set A) (k h : A) : Finset A := (Qb R (k * h)).filter fun w ↦ ¬ (w ∈ X ↔ k ∈ X)

/-- The bad elements for `X`. -/
def BdX (R : ℕ) (X : Set A) (k : A) : Prop :=
  ∃ h ∈ Ball (r2 R), (Ball (r1 R)).card ≤ 2 * (opp R X k h).card

/-- Each step between `X` and its complement has a bad endpoint. -/
lemma bad_of_step {X : Set A} {k s : A} (hs : s ∈ Ball R) (h : ¬ (k ∈ X ↔ k * s ∈ X)) :
    BdX R X k ∨ BdX R X (k * s) := by
  rw [← r_add R] at hs
  obtain ⟨a, ha, b, hb, rfl⟩ := Ball_split hs
  have e : k * (a * b) * b⁻¹ = k * a := by rw [← mul_assoc, mul_inv_cancel_right]
  have h1 := Finset.card_filter_add_card_filter_not (s := Qb R (k * a)) fun w ↦ (w ∈ X ↔ k ∈ X)
  have h2 : opp R X (k * (a * b)) b⁻¹ = (Qb R (k * a)).filter fun w ↦ (w ∈ X ↔ k ∈ X) := by
    rw [opp, e]
    refine Finset.filter_congr fun w _ ↦ ?_
    tauto
  rw [card_Qb] at h1
  by_cases h3 : (Ball (r1 R)).card ≤ 2 * (opp R X k a).card
  · exact Or.inl ⟨a, ha, h3⟩
  · refine Or.inr ⟨b⁻¹, Ball_mono (r1_le R) (Ball_inv hb), ?_⟩
    rw [h2]
    unfold opp at h3
    omega

/-- All `A`-edges between `X` and its complement in the face of `x` are closed. -/
def Ct (x : G) (ω : Om R) (p : ℝ) (X : Set A) : Prop :=
  ∀ z w, z⁻¹ * w ∈ Ball R → ¬ (z ∈ X ↔ w ∈ X) → ¬ (openGraph ω p).Adj (x * gA z) (x * gA w)

/-! ## The union bound -/

section Data

variable (x : G) (W : Finset A)

/-- The elements that occur in the union bound. -/
def Tt (R : ℕ) (h : A → A) : Finset A := W ∪ W.biUnion fun k ↦ Qb R (k * h k)

/-- The elements with the colour of `k`. -/
def col (Z₀ Z₁ : Finset A) (k : A) : Finset A := if k ∈ Z₁ then Z₁ else Z₀

/-- The pairs with closed edges. -/
def Dd (R : ℕ) (h : A → A) (Z₀ Z₁ : Finset A) : Finset (A × A) :=
  (Tt W R h ×ˢ Tt W R h).filter fun q ↦ ∃ k ∈ W, (q.1 = k ∨ q.1 ∈ Qb R (k * h k)) ∧
    q.1 ∈ col Z₀ Z₁ k ∧ q.2 ∈ Qb R (k * h k) ∧ q.2 ∉ col Z₀ Z₁ k

/-- The closed edges. -/
def Ee (R : ℕ) (h : A → A) (Z₀ Z₁ : Finset A) : Finset (Gr R).edgeSet :=
  ((Dd W R h Z₀ Z₁).image fun q ↦ s(x * gA q.1, x * gA q.2)).subtype (· ∈ (Gr R).edgeSet)

lemma exists_data {ω : Om R} {X : Set A} (hX : Ct x ω p X) (hW : ∀ k ∈ W, BdX R X k) :
    ∃ h ∈ Fintype.piFinset fun _ : W ↦ Ball (r2 R), ∃ Z₀ Z₁ : Finset A,
      let h' : A → A := fun k ↦ if hk : k ∈ W then h ⟨k, hk⟩ else 1
      Z₀ ⊆ Tt W R h' ∧ Z₁ ⊆ Tt W R h' ∧
      (W.card + Z₀.card + Z₁.card) * ((Ball (r1 R)).card / 8) ≤ (Ee x W R h' Z₀ Z₁).card ∧
      ∀ e ∈ Ee x W R h' Z₀ Z₁, p < (ω e : ℝ) := by
  choose! h hh hc using hW
  let h' : A → A := fun k ↦ if hk : k ∈ W then h k else 1
  have hh' : ∀ k ∈ W, h' k = h k := fun k hk ↦ dite_eq_left hk
  refine ⟨fun k ↦ h k, Fintype.mem_piFinset.2 fun k ↦ hh k k.2, ?_⟩
  -- the vertices of a ball that are on the same side as its centre
  let Z : Finset A := W ∪ W.biUnion fun k ↦ (Qb R (k * h' k)).filter fun w ↦ (w ∈ X ↔ k ∈ X)
  have hZT : Z ⊆ Tt W R h' := Finset.union_subset_union subset_rfl
    (Finset.biUnion_mono fun k _ ↦ Finset.filter_subset _ _)
  let Z₁ := Z.filter (· ∈ X)
  let Z₀ := Z.filter (· ∉ X)
  have hZ01 : Z₁.card + Z₀.card = Z.card := Finset.card_filter_add_card_filter_not _
  have hWZ : W ⊆ Z := Finset.subset_union_left
  have hcol : ∀ k ∈ W, ∀ z, z ∈ col Z₀ Z₁ k ↔ z ∈ Z ∧ (z ∈ X ↔ k ∈ X) := by
    intro k hk z
    by_cases hkX : k ∈ X
    · rw [col, ite_eq_left (Finset.mem_filter.2 ⟨hWZ hk, hkX⟩), Finset.mem_filter]; simp only [hkX, iff_true]
    · rw [col, ite_eq_right fun h ↦ hkX (Finset.mem_filter.1 h).2, Finset.mem_filter]
      simp only [hkX, iff_false]
  have hout : ∀ k ∈ W, ∀ w ∈ Qb R (k * h' k), w ∉ col Z₀ Z₁ k ↔ ¬ (w ∈ X ↔ k ∈ X) := by
    intro k hk w hw
    rw [hcol k hk, not_and]
    refine ⟨fun h1 h2 ↦ h1 (Finset.mem_union_right _ ?_) h2, fun h1 _ ↦ h1⟩
    exact Finset.mem_biUnion.2 ⟨k, hk, Finset.mem_filter.2 ⟨hw, h2⟩⟩
  have hD : ∀ q ∈ Dd W R h' Z₀ Z₁, ¬ (q.1 ∈ X ↔ q.2 ∈ X) ∧ q.1⁻¹ * q.2 ∈ Ball R := by
    intro q hq
    obtain ⟨-, k, hk, h1, h2, h3, h4⟩ := Finset.mem_filter.1 hq
    have h5 := ((hcol k hk _).1 h2).2
    have h6 := (hout k hk _ h3).1 h4
    refine ⟨by tauto, ?_⟩
    rcases h1 with h1 | h1
    · rw [h1]; exact near_Qb (by rw [hh' k hk]; exact hh k hk) h3
    · exact Qb_near h1 h3
  have hadj : ∀ q ∈ Dd W R h' Z₀ Z₁, (Gr R).Adj (x * gA q.1) (x * gA q.2) := fun q hq ↦ by
    obtain ⟨h1, h2⟩ := hD q hq
    refine ad_adj ⟨_, h2, fun h ↦ h1 ?_, by rw [map_mul, map_inv, mul_assoc, mul_inv_cancel_left]⟩
    rw [inv_mul_eq_one.1 h]
  -- the number of pairs
  have hcard : Z.card * (Ball (r1 R)).card ≤ 2 * (Dd W R h' Z₀ Z₁).card := by
    have h1 : ∀ z ∈ Z, (Ball (r1 R)).card ≤
        2 * ((Dd W R h' Z₀ Z₁).filter fun q ↦ q.1 = z).card := by
      intro z hz
      obtain ⟨k, hk, h2, h3⟩ : ∃ k ∈ W, (z = k ∨ z ∈ Qb R (k * h' k)) ∧ (z ∈ X ↔ k ∈ X) := by
        rcases Finset.mem_union.1 hz with hz | hz
        · exact ⟨z, hz, Or.inl rfl, Iff.rfl⟩
        · obtain ⟨k, hk, h2⟩ := Finset.mem_biUnion.1 hz
          exact ⟨k, hk, Or.inr (Finset.mem_filter.1 h2).1, (Finset.mem_filter.1 h2).2⟩
      refine (hc k hk).trans (Nat.mul_le_mul_left _ ?_)
      refine Finset.card_le_card_of_injOn (fun w ↦ (z, w)) (fun w hw ↦ ?_)
        fun _ _ _ _ h ↦ congrArg Prod.snd h
      obtain ⟨h4, h5⟩ := Finset.mem_filter.1 hw
      rw [← hh' k hk] at h4
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_filter.2
        ⟨Finset.mem_product.2 ⟨hZT hz, Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨k, hk, h4⟩)⟩,
          k, hk, h2, (hcol k hk z).2 ⟨hz, h3⟩, h4, (hout k hk w h4).2 h5⟩, rfl⟩)
    have h2 := Finset.card_nsmul_le_sum Z _ _ h1
    rw [smul_eq_mul, ← Finset.mul_sum] at h2
    refine h2.trans (Nat.mul_le_mul_left _ ?_)
    rw [← Finset.card_biUnion]
    · exact Finset.card_le_card (Finset.biUnion_subset.2 fun z _ ↦ Finset.filter_subset _ _)
    · intro a _ b _ hab
      refine Finset.disjoint_left.2 fun q h3 h4 ↦ hab ?_
      rw [← (Finset.mem_filter.1 h3).2, (Finset.mem_filter.1 h4).2]
  have hE : (Dd W R h' Z₀ Z₁).card ≤ 2 * (Ee x W R h' Z₀ Z₁).card := by
    have e : (Ee x W R h' Z₀ Z₁).card =
        ((Dd W R h' Z₀ Z₁).image fun q ↦ s(x * gA q.1, x * gA q.2)).card := by
      rw [Ee, Finset.card_subtype, Finset.filter_true_of_mem]
      intro e he
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 he
      exact hadj q hq
    rw [e]
    refine Finset.card_le_mul_card_image _ _ fun e he ↦ ?_
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 he
    refine (Finset.card_le_card (t := {q, (q.2, q.1)}) fun q' hq' ↦ ?_).trans Finset.card_le_two
    have h1 := (Finset.mem_filter.1 hq').2
    rw [Finset.mem_insert, Finset.mem_singleton]
    rcases Sym2.eq_iff.1 h1 with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · exact Or.inl (Prod.ext (gA_injective (mul_left_cancel h2)) (gA_injective (mul_left_cancel h3)))
    · exact Or.inr (Prod.ext (gA_injective (mul_left_cancel h2)) (gA_injective (mul_left_cancel h3)))
  refine ⟨Z₀, Z₁, (Finset.filter_subset _ _).trans hZT, (Finset.filter_subset _ _).trans hZT, ?_, ?_⟩
  · have h1 := Finset.card_le_card hWZ
    have h2 : W.card + Z₀.card + Z₁.card ≤ 2 * Z.card := by omega
    have h3 := Nat.mul_le_mul_right ((Ball (r1 R)).card / 8) h2
    have h4 := Nat.mul_le_mul_left Z.card (Nat.div_mul_le_self (Ball (r1 R)).card 8)
    change _ ≤ (Ee x W R h' Z₀ Z₁).card
    nlinarith
  · intro e he
    obtain ⟨q, hq, h1⟩ := Finset.mem_image.1 (Finset.mem_subtype.1 he)
    by_contra hcon
    refine hX q.1 q.2 (hD q hq).2 (hD q hq).1 ⟨hadj q hq, ?_⟩
    have : e = ⟨s(x * gA q.1, x * gA q.2), hadj q hq⟩ := Subtype.ext h1.symm
    rw [← this]; exact not_lt.1 hcon

/-- The weight in the union bound. -/
def w0 (R : ℕ) : ℝ≥0∞ := 2⁻¹ ^ ((Ball (r1 R)).card / 8)

/-- The bound for one bad element. -/
def bet (R : ℕ) : ℝ≥0∞ :=
  (Ball (r2 R)).card * (w0 R * ((w0 R + 1) ^ ((Ball (r1 R)).card + 1)) ^ 2)

lemma card_Tt (h : A → A) : (Tt W R h).card ≤ ((Ball (r1 R)).card + 1) * W.card := by
  refine (Finset.card_union_le _ _).trans ?_
  have := Finset.card_biUnion_le_card_mul W (fun k ↦ Qb R (k * h k)) _ fun k _ ↦ (card_Qb R _).le
  rw [add_mul, one_mul, add_comm, mul_comm]
  exact Nat.add_le_add_right this _

/-- The probability that all elements of `W` are bad. -/
lemma law_BdX_le (h0 : 1 / 2 ≤ p) (h1 : p ≤ 1) :
    law (Gr R) {ω | ∃ X, Ct x ω p X ∧ ∀ k ∈ W, BdX R X k} ≤ bet R ^ W.card := by
  let H := Fintype.piFinset fun _ : W ↦ Ball (r2 R)
  let h' : (W → A) → A → A := fun h k ↦ if hk : k ∈ W then h ⟨k, hk⟩ else 1
  let N := (Ball (r1 R)).card / 8
  let P : (W → A) → Finset A → Finset A → Prop := fun h Z₀ Z₁ ↦
    (W.card + Z₀.card + Z₁.card) * N ≤ (Ee x W R (h' h) Z₀ Z₁).card
  have hsub : {ω : Om R | ∃ X, Ct x ω p X ∧ ∀ k ∈ W, BdX R X k} ⊆
      ⋃ h ∈ H, ⋃ Z₀ ∈ (Tt W R (h' h)).powerset, ⋃ Z₁ ∈ (Tt W R (h' h)).powerset,
        {ω | P h Z₀ Z₁ ∧ ∀ e ∈ Ee x W R (h' h) Z₀ Z₁, p < (ω e : ℝ)} := by
    rintro ω ⟨X, hX, hW⟩
    obtain ⟨h, hh, Z₀, Z₁, a1, a2, a3, a4⟩ := exists_data x W hX hW
    exact mem_iUnion₂.2 ⟨h, hh, mem_iUnion₂.2 ⟨Z₀, Finset.mem_powerset.2 a1,
      mem_iUnion₂.2 ⟨Z₁, Finset.mem_powerset.2 a2, a3, a4⟩⟩⟩
  have hterm : ∀ h Z₀ Z₁, law (Gr R) {ω | P h Z₀ Z₁ ∧ ∀ e ∈ Ee x W R (h' h) Z₀ Z₁, p < (ω e : ℝ)} ≤
      w0 R ^ W.card * (w0 R ^ Z₀.card * w0 R ^ Z₁.card) := by
    intro h Z₀ Z₁
    by_cases hP : P h Z₀ Z₁
    · simp only [hP, true_and]
      rw [law_closed (by linarith) h1, ← mul_assoc, ← pow_add, ← pow_add, w0, ← pow_mul, mul_comm]
      have hq : ENNReal.ofReal (1 - p) ≤ 2⁻¹ := by
        rw [half_eq]; exact ENNReal.ofReal_le_ofReal (by linarith)
      refine (pow_le_pow_left' hq _).trans ?_
      exact pow_le_pow_right_of_le_one' (ENNReal.inv_le_one.2 (by norm_num)) hP
    · simp [hP]
  have hsum : ∀ T : Finset A, ∑ Z ∈ T.powerset, w0 R ^ Z.card = (w0 R + 1) ^ T.card := fun T ↦ by
    rw [← Finset.sum_pow_mul_eq_add_pow]
    exact Finset.sum_congr rfl fun Z _ ↦ by rw [one_pow, mul_one]
  have h2 : ∀ h ∈ H, law (Gr R) (⋃ Z₀ ∈ (Tt W R (h' h)).powerset,
      ⋃ Z₁ ∈ (Tt W R (h' h)).powerset, {ω | P h Z₀ Z₁ ∧ ∀ e ∈ Ee x W R (h' h) Z₀ Z₁,
        p < (ω e : ℝ)}) ≤ (w0 R * ((w0 R + 1) ^ ((Ball (r1 R)).card + 1)) ^ 2) ^ W.card := by
    intro h _
    calc _ ≤ ∑ Z₀ ∈ (Tt W R (h' h)).powerset, ∑ Z₁ ∈ (Tt W R (h' h)).powerset,
          w0 R ^ W.card * (w0 R ^ Z₀.card * w0 R ^ Z₁.card) := by
          refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun Z₀ _ ↦ ?_)
          exact (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun Z₁ _ ↦ hterm h Z₀ Z₁)
      _ = w0 R ^ W.card * ((w0 R + 1) ^ (Tt W R (h' h)).card) ^ 2 := by
          simp only [← Finset.mul_sum]
          rw [← Finset.sum_mul, hsum, sq]
      _ ≤ w0 R ^ W.card * ((w0 R + 1) ^ (((Ball (r1 R)).card + 1) * W.card)) ^ 2 := by
          gcongr
          · exact le_add_self
          · exact card_Tt W _
      _ = _ := by rw [mul_pow, pow_mul, pow_right_comm]
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ _ h2).trans ?_
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
    Nat.cast_pow, ← mul_pow, bet]

end Data

/-! ## The constant -/

lemma card_Ball_mul (m n : ℕ) : (Ball (m + n)).card ≤ (Ball m).card * (Ball n).card := by
  rw [← Finset.card_product]
  refine (Finset.card_le_card (t := (Ball m ×ˢ Ball n).image fun q ↦ q.1 * q.2) fun s hs ↦ ?_).trans
    Finset.card_image_le
  obtain ⟨a, ha, b, hb, rfl⟩ := Ball_split hs
  exact Finset.mem_image.2 ⟨(a, b), Finset.mem_product.2 ⟨ha, hb⟩, rfl⟩

lemma card_r2_le (R : ℕ) : (Ball (r2 R)).card ≤ 9 * (Ball (r1 R)).card := by
  have h : r2 R ≤ r1 R + 1 := by unfold r1 r2; omega
  exact (Finset.card_le_card (Ball_mono h)).trans (card_Ball_succ_le _)

lemma Big.large' (hM : Big R) : 1200000 ≤ bb R := by
  by_contra hcon
  have h1 : bb R / 10000 ≤ 119 := by omega
  have h2 := hM.2.trans (Nat.pow_le_pow_right (by norm_num) h1)
  have h4 : 10 ^ 100 * 1 ≤ 10 ^ 100 * bb R ^ 40 := Nat.mul_le_mul_left _ (Nat.pow_pos (bb_pos R))
  have h5 := h4.trans h2
  norm_num at h5

lemma Big.two_le (hM : Big R) : 2 ≤ R := by
  by_contra hcon
  have h1 : R = 1 := by have := hM.1; omega
  have h2 := hM.large'
  have h3 := card_Ball_succ_le 0
  rw [h1, bb] at h2
  have h4 : (Ball 0).card = 1 := rfl
  rw [zero_add] at h3
  omega

lemma cube_le_two_pow (u : ℕ) (hu : 45 ≤ u) : 3000000 * (u : ℝ) ^ 3 ≤ 2 ^ u := by
  induction u, hu using Nat.le_induction with
  | base => norm_num
  | succ u hu ih =>
    have h1 : (45 : ℝ) ≤ u := by exact_mod_cast hu
    rw [pow_succ 2]; push_cast
    nlinarith [sq_nonneg (u : ℝ), mul_nonneg (sub_nonneg.2 h1) (sq_nonneg (u : ℝ))]

lemma bet_small (hM : Big R) : grow R * bet R ≤ 2⁻¹ := by
  set m := (Ball (r1 R)).card with hm
  set n := (Ball (r2 R)).card with hn
  have h1 : bb R ≤ n * m := by
    have := card_Ball_mul (r2 R) (r1 R)
    rwa [r_add] at this
  have h2 : n ≤ 9 * m := card_r2_le R
  have h3 := hM.large'
  have h4 : 360 ≤ m := by nlinarith
  obtain ⟨u, hu⟩ : ∃ u, u = m / 8 := ⟨_, rfl⟩
  have h5 : 45 ≤ u := by omega
  have h6 : m ≤ 9 * u := by omega
  have h7 := cube_le_two_pow u h5
  have hu0 : (0 : ℝ) < 2 ^ u := by positivity
  have hw : w0 R = ENNReal.ofReal (1 / 2 ^ u) := by
    rw [w0, ← hm, ← hu, half_eq, ← ENNReal.ofReal_pow (by norm_num)]
    congr 1; rw [one_div, one_div, inv_pow]
  have e : bet R = ENNReal.ofReal (n * (1 / 2 ^ u * ((1 / 2 ^ u + 1) ^ (m + 1)) ^ 2)) := by
    rw [bet, hw, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by positivity) zero_le_one,
      ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity)]
  rw [e]
  refine (grow_mul (by positivity)).trans ?_
  rw [half_eq]
  refine ENNReal.ofReal_le_ofReal ?_
  have h6' : (m : ℝ) ≤ 9 * u := by exact_mod_cast h6
  have h1' : (bb R : ℝ) ≤ n * m := by exact_mod_cast h1
  have h2' : (n : ℝ) ≤ 9 * m := by exact_mod_cast h2
  have h5' : (45 : ℝ) ≤ u := by exact_mod_cast h5
  have h8 : ((1 / 2 ^ u + 1 : ℝ) ^ (m + 1)) ^ 2 ≤ 3 := by
    have a1 : (1 / 2 ^ u + 1 : ℝ) ≤ Real.exp (1 / 2 ^ u) := Real.add_one_le_exp _
    calc ((1 / 2 ^ u + 1 : ℝ) ^ (m + 1)) ^ 2 ≤ (Real.exp (1 / 2 ^ u) ^ (m + 1)) ^ 2 := by gcongr
      _ = Real.exp (((m + 1) * 2 : ℕ) * (1 / 2 ^ u)) := by rw [← pow_mul, ← Real.exp_nat_mul]
      _ ≤ Real.exp 1 := by
          refine Real.exp_le_exp.2 ?_
          rw [mul_one_div, div_le_one hu0]
          push_cast
          nlinarith [sq_nonneg (u : ℝ), mul_nonneg (sub_nonneg.2 h5') (sq_nonneg (u : ℝ))]
      _ ≤ 3 := by linarith [Real.exp_one_lt_d9]
  calc 6 * (bb R : ℝ) * (n * (1 / 2 ^ u * ((1 / 2 ^ u + 1) ^ (m + 1)) ^ 2))
      ≤ 6 * (n * m) * (n * (1 / 2 ^ u * 3)) := by gcongr
    _ ≤ 6 * (9 * (9 * u) * (9 * u)) * (9 * (9 * u) * (1 / 2 ^ u * 3)) := by
        have : (n : ℝ) ≤ 9 * (9 * u) := by linarith
        gcongr
    _ = 1062882 * u ^ 3 / 2 ^ u := by ring
    _ ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hu0 (by norm_num)]
        have : (0 : ℝ) ≤ u ^ 3 := by positivity
        linarith

/-! ## Finite components of bad elements and uniqueness -/

lemma bg_degree (Bad : A → Prop) : DegreeLE (bg R Bad) (bb R + 1) := by
  intro k
  have hsub : (bg R Bad).neighborSet k ⊆ ((Ball R).image (k * ·) : Finset A) := fun l hl ↦
    Finset.mem_coe.2 (Finset.mem_image.2 ⟨_, hl.2.2.2, mul_inv_cancel_left _ _⟩)
  refine ⟨(Finset.finite_toSet _).subset hsub, ?_⟩
  refine (ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
  rw [ncard_coe_finset]
  exact Finset.card_image_le.trans (Nat.le_succ _)

/-- Almost surely all components of bad elements are finite. -/
lemma ae_finite (hM : Big R) (h0 : 1 / 2 ≤ p) (h1 : p ≤ 1) (x : G) :
    ∀ᵐ ω ∂law (Gr R), ∀ k, ∀ X, Ct x ω p X → BdX R X k →
      {l | (bg R (BdX R X)).Reachable k l}.Finite := by
  refine ae_all_iff.2 fun k ↦ ?_
  have hn : ∀ n : ℕ, law (Gr R) {ω | ¬ ∀ X, Ct x ω p X → BdX R X k →
      {l | (bg R (BdX R X)).Reachable k l}.Finite} ≤ 2⁻¹ ^ (n + 1) := by
    intro n
    have hsub : {ω : Om R | ¬ ∀ X, Ct x ω p X → BdX R X k →
        {l | (bg R (BdX R X)).Reachable k l}.Finite} ⊆
        ⋃ W : an (bg R fun _ ↦ True) k, {ω | (W : Finset A).card = n + 1 ∧
          ∃ X, Ct x ω p X ∧ ∀ y ∈ (W : Finset A), BdX R X y} := by
      intro ω hω
      rw [mem_ofPred] at hω
      push Not at hω
      obtain ⟨X, hX, hk, hinf⟩ := hω
      obtain ⟨W, hW, hc, hr⟩ := exists_animal hinf n
      have hle : bg R (BdX R X) ≤ bg R fun _ ↦ True := fun _ _ h ↦
        ⟨h.1, trivial, trivial, h.2.2.2⟩
      refine mem_iUnion.2 ⟨⟨W, an_mono hle k hW⟩, hc, X, hX, fun y hy ↦ ?_⟩
      obtain ⟨q⟩ := (hr y hy).symm
      cases q with
      | nil => exact hk
      | cons h _ => exact h.2.1
    refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ?_)
    have hterm : ∀ W : an (bg R fun _ ↦ True) k, law (Gr R) {ω | (W : Finset A).card = n + 1 ∧
        ∃ X, Ct x ω p X ∧ ∀ y ∈ (W : Finset A), BdX R X y} ≤
        (fun m ↦ if m = n + 1 then bet R ^ m else 0) (W : Finset A).card := by
      intro W
      dsimp only
      split_ifs with h
      · simp only [h, true_and]
        rw [← h]; exact law_BdX_le x W h0 h1
      · simp [h]
    refine (ENNReal.tsum_le_tsum hterm).trans ((tsum_an_le (bg_degree _)
      (by have := bb_pos R; omega) k (fun m ↦ if m = n + 1 then bet R ^ m else 0)).trans ?_)
    rw [tsum_eq_single n (fun m hm ↦ by
      rw [ite_eq_right (by omega), mul_zero]), ite_eq_left rfl, ← mul_pow]
    exact pow_le_pow_left' (bet_small hM) _
  have hlim := (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
    (ENNReal.inv_lt_one.2 ENNReal.one_lt_two)).comp (Filter.tendsto_add_atTop_nat 1)
  exact ae_iff.2 (le_antisymm (ge_of_tendsto' hlim hn) zero_le)

/-- **Lemma 1**, uniqueness: almost surely each face has at most one infinite open `A`-cluster. -/
theorem ae_Un (hM : Big R) (h0 : 1 / 2 ≤ p) (h1 : p ≤ 1) : ∀ᵐ ω ∂law (Gr R), Un ω p := by
  filter_upwards [ae_all_iff.2 fun x ↦ ae_finite hM h0 h1 x] with ω hω u v huv gu gv
  by_contra hr
  let X : G → Set A := fun w ↦ {a | (hb ∅ ω p).Reachable w (u * gA a)}
  have hinf : ∀ w, fc u = fc w → good ω p w → (X w).Infinite := by
    intro w hw gw hfin
    refine gw ((hfin.image fun a ↦ u * gA a).subset fun y hy ↦ ?_)
    obtain ⟨a, rfl⟩ := fc_eq.1 (hw.trans (reachable_fc hy))
    exact ⟨a, hy, rfl⟩
  have hconn : ∀ w, fc u = fc w → ∀ ψ : A → ZMod 2, (∀ k, ∀ s ∈ Ball R, k ∈ X w → k * s ∈ X w →
      ψ (k * s) = ψ k) → ∀ k ∈ X w, ∀ l ∈ X w, ψ k = ψ l := by
    intro w hw ψ hψ k hk l hl
    have key : ∀ {y z} (q : (hb ∅ ω p).Walk y z), (hb ∅ ω p).Reachable w y →
        ∀ k l, y = u * gA k → z = u * gA l → ψ k = ψ l := by
      intro y z q
      induction q with
      | nil =>
        rintro - k l rfl h
        rw [gA_injective (mul_left_cancel h)]
      | @cons y y' z hyy' q ih =>
        rintro hy k l rfl rfl
        obtain ⟨-, a, ha, -, rfl⟩ := hb_empty_adj.1 hyy'
        have h2 := hy.trans hyy'.reachable
        rw [mul_assoc, ← map_mul] at h2
        rw [← ih (hy.trans hyy'.reachable) (k * a) l (by rw [map_mul, mul_assoc]) rfl]
        exact (hψ k a ha hy h2).symm
    obtain ⟨q⟩ := SimpleGraph.Reachable.trans (SimpleGraph.Reachable.symm hk) hl
    exact key q hk k l rfl rfl
  have hcut : Ct u ω p (X u) := by
    intro z w hzw h hadj
    have hzw' : (hb ∅ ω p).Adj (u * gA z) (u * gA w) := by
      refine hb_empty_adj.2 ⟨hadj, _, hzw, fun e ↦ h (by rw [inv_mul_eq_one.1 e]), ?_⟩
      rw [map_mul, map_inv, mul_assoc, mul_inv_cancel_left]
    exact h ⟨fun h ↦ h.trans hzw'.reachable, fun h ↦ h.trans hzw'.reachable.symm⟩
  have hdisj : Disjoint (X u) (X v) := disjoint_left.2 fun a h2 h3 ↦ hr (h2.trans h3.symm)
  exact false_of_two (Bad := BdX R (X u)) hM.two_le (hinf u rfl gu) (hinf v huv gv) hdisj
    (hconn u rfl) (hconn v huv) (fun k s hs h ↦ bad_of_step hs h) fun k hk ↦ hω u k (X u) hcut hk

end

end UniquenessThresholdSpanningTrees
