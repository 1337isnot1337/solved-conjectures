import Conjectures.RelayInitialSlope.Primitive

/-!
# Product laws, Chebyshev's inequality and a one-shot relay code

The one-shot code uses an independent random codebook and random bins for the relay decision.
-/

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace RelayInitialSlope

section pi
variable {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S]

/-- The product law. -/
noncomputable def piLaw (w : ι → S → ℝ) (s : ι → S) : ℝ := ∏ i, w i (s i)

lemma sum_pi_prod (f : ι → S → ℝ) : ∑ s : ι → S, ∏ i, f i (s i) = ∏ i, ∑ a, f i a := by
  rw [prod_univ_sum, Fintype.piFinset_univ]

variable {w : ι → S → ℝ}

lemma piLaw_isLaw (hw : ∀ i, IsLaw (w i)) : IsLaw (piLaw w) where
  nonneg s := prod_nonneg fun i _ => (hw i).nonneg _
  sum_one := by
    unfold piLaw
    rw [sum_pi_prod]
    exact prod_eq_one fun i _ => (hw i).sum_one

lemma piLaw_mul (hw : ∀ i, IsLaw (w i)) {i j : ι} (hij : i ≠ j) (f g : S → ℝ) :
    ∑ s, piLaw w s * (f (s i) * g (s j)) = (∑ a, w i a * f a) * ∑ a, w j a * g a := by
  let F : ι → S → ℝ := fun l a => w l a * ((if l = i then f a else 1) * if l = j then g a else 1)
  have h1 : ∀ s, piLaw w s * (f (s i) * g (s j)) = ∏ l, F l (s l) := fun s => by
    simp only [F, prod_mul_distrib, piLaw]
    congr 2
    · rw [prod_ite_eq' univ i fun l => f (s l)]; simp
    · rw [prod_ite_eq' univ j fun l => g (s l)]; simp
  rw [sum_congr rfl fun s _ => h1 s, sum_pi_prod, prod_eq_mul i j hij]
  · simp [F, hij, hij.symm]
  · intro l _ hl
    simp only [F, hl.1, hl.2, ite_false, mul_one]
    exact (hw l).sum_one
  · simp
  · simp

lemma piLaw_two (hw : ∀ i, IsLaw (w i)) {i j : ι} (hij : i ≠ j) (F : S → S → ℝ) :
    ∑ s, piLaw w s * F (s i) (s j) = ∑ a, w i a * ∑ b, w j b * F a b := by
  have h1 : ∀ s : ι → S, F (s i) (s j) = ∑ a, (if s i = a then 1 else 0) * F a (s j) := fun s => by
    simp
  simp only [h1, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [piLaw_mul hw hij (fun b => if b = a then 1 else 0) (F a)]
  simp [mul_sum]

lemma piLaw_one (hw : ∀ i, IsLaw (w i)) (i : ι) (f : S → ℝ) :
    ∑ s, piLaw w s * f (s i) = ∑ a, w i a * f a := by
  let F : ι → S → ℝ := fun l a => w l a * (if l = i then f a else 1)
  have h1 : ∀ s, piLaw w s * f (s i) = ∏ l, F l (s l) := fun s => by
    simp only [F, prod_mul_distrib, piLaw]
    congr 1
    rw [prod_ite_eq' univ i fun l => f (s l)]; simp
  rw [sum_congr rfl fun s _ => h1 s, sum_pi_prod, prod_eq_single i]
  · simp [F]
  · intro l _ hl
    simp only [F, hl, ite_false, mul_one]
    exact (hw l).sum_one
  · simp

end pi

/-- The second moment of a sum of independent centered variables. -/
lemma sum_sq {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} (hp : IsLaw p) {f : Ω → ℝ} (h0 : ∑ a, p a * f a = 0)
    (N : ℕ) : ∑ ω : Fin N → Ω, piLaw (fun _ => p) ω * (∑ t, f (ω t)) ^ 2 =
      N * ∑ a, p a * f a ^ 2 := by
  have hw : ∀ _ : Fin N, IsLaw p := fun _ => hp
  have h3 : ∀ ω : Fin N → Ω, piLaw (fun _ => p) ω * (∑ t, f (ω t)) ^ 2 =
      ∑ t, ∑ t', piLaw (fun _ => p) ω * (f (ω t) * f (ω t')) := fun ω => by
    rw [sq, sum_mul_sum]; simp only [mul_sum]
  rw [sum_congr rfl fun ω _ => h3 ω, sum_comm]
  have h2 : ∀ t : Fin N, ∑ ω : Fin N → Ω, ∑ t', piLaw (fun _ => p) ω *
      (f (ω t) * f (ω t')) = ∑ a, p a * (f a * f a) := fun t => by
    rw [sum_comm, sum_eq_single t]
    · exact piLaw_one hw t fun a => f a * f a
    · intro t' _ h
      rw [piLaw_mul hw h.symm (f) f, h0, zero_mul]
    · simp
  simp only [h2, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sq]

/-- Chebyshev's inequality for independent and identically distributed variables. -/
theorem chebyshev {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} (hp : IsLaw p) (f : Ω → ℝ) (N : ℕ) {c : ℝ}
    (hc : 0 < c) :
    ∑ ω : Fin N → Ω, (if c ≤ |∑ t, (f (ω t) - ∑ a, p a * f a)| then piLaw (fun _ => p) ω else 0) ≤
      N * (∑ a, p a * (f a - ∑ a, p a * f a) ^ 2) / c ^ 2 := by
  set μ := ∑ a, p a * f a with hμ
  have hl := piLaw_isLaw fun _ : Fin N => hp
  have h0 : ∑ a, p a * (f a - μ) = 0 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hp.sum_one, one_mul, ← hμ, sub_self]
  have h1 : ∑ ω : Fin N → Ω, piLaw (fun _ => p) ω * (∑ t, (f (ω t) - μ)) ^ 2 =
      N * ∑ a, p a * (f a - μ) ^ 2 := sum_sq hp h0 N
  rw [le_div_iff₀ (by positivity), ← h1, sum_mul]
  refine sum_le_sum fun ω _ => ?_
  split_ifs with h
  · refine mul_le_mul_of_nonneg_left ?_ (hl.nonneg ω)
    rw [← sq_abs (∑ t, (f (ω t) - μ))]
    exact pow_le_pow_left₀ hc.le h 2
  · rw [zero_mul]; exact mul_nonneg (hl.nonneg ω) (sq_nonneg _)

/-- Some value is at most the average. -/
lemma exists_le_avg {S : Type*} [Fintype S] {p : S → ℝ} (hp : IsLaw p) (f : S → ℝ) :
    ∃ s, f s ≤ ∑ s, p s * f s := by
  by_contra h
  push Not at h
  have h1 : ∑ s, p s * (∑ s, p s * f s) ≤ ∑ s, p s * f s :=
    sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h s).le (hp.nonneg s)
  have h2 : ∑ s, p s * (f s - ∑ s, p s * f s) = 0 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hp.sum_one, one_mul, sub_self]
  have h3 := (sum_eq_zero_iff_of_nonneg fun s _ =>
    mul_nonneg (hp.nonneg s) (sub_nonneg.2 (h s).le)).1 h2
  obtain ⟨s, -, hs⟩ := exists_ne_zero_of_sum_ne_zero (s := univ) (f := p)
    (by rw [hp.sum_one]; exact one_ne_zero)
  exact (mul_pos ((hp.nonneg s).lt_of_ne hs.symm) (sub_pos.2 (h s))).ne' (h3 s (mem_univ s))

section oneshot
variable {𝒳 𝒴 𝒵 𝒥 : Type*} [Fintype 𝒳] [Fintype 𝒴] [Fintype 𝒵] [Fintype 𝒥]

/-- **The one-shot relay code.** The weight `G` replaces the exponential of the information density
and `h` the conditional law of the relay decision. -/
theorem oneshot {W : 𝒳 → 𝒴 → ℝ} {V : 𝒳 → 𝒵 → ℝ} (hW : IsChannel W) (hV : IsChannel V) {P : 𝒳 → ℝ}
    (hP : IsLaw P) (J : 𝒵 → 𝒥) (G : 𝒳 → 𝒴 → 𝒥 → ℝ) (h : 𝒴 → 𝒥 → ℝ) (G0 : ∀ x y j, 0 ≤ G x y j)
    (G1 : ∀ y j, ∑ x, P x * G x y j ≤ 1) (h0 : ∀ y j, 0 ≤ h y j) (h1 : ∀ y, ∑ j, h y j ≤ 1)
    {M B : ℕ} (hM : 0 < M) (hB : 0 < B) {a b : ℝ} (ha : 0 < a) (hb1 : 1 ≤ b) :
    ∃ (enc : Fin M → 𝒳) (bin : 𝒥 → Fin B) (dec : 𝒴 → Fin B → Fin M),
      ∑ m, (M : ℝ)⁻¹ * ∑ y, ∑ z, (if dec y (bin (J z)) = m then 0 else W (enc m) y * V (enc m) z) ≤
      ∑ x, ∑ y, ∑ z, (if G x y (J z) < a ∨ h y (J z) < 1 / b then P x * (W x y * V x z) else 0) +
      M / a + (b - 1) / B := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  have : Nonempty (Fin B) := ⟨⟨0, hB⟩⟩
  have : Nonempty 𝒥 := by
    obtain ⟨x, -, -⟩ := exists_ne_zero_of_sum_ne_zero (s := univ) (f := P)
      (by rw [hP.sum_one]; exact one_ne_zero)
    obtain ⟨z, -, -⟩ := exists_ne_zero_of_sum_ne_zero (s := univ) (f := V x)
      (by rw [(hV x).sum_one]; exact one_ne_zero)
    exact ⟨J z⟩
  have hb : 0 < b := by linarith
  have M0 : (0 : ℝ) < M := by exact_mod_cast hM
  have B0 : (0 : ℝ) < B := by exact_mod_cast hB
  let good : 𝒳 → 𝒴 → 𝒥 → Prop := fun x y j => a ≤ G x y j ∧ 1 / b ≤ h y j
  -- the decoder first finds the relay decision in the bin and then the message
  let jd : (𝒥 → Fin B) → 𝒴 → Fin B → 𝒥 := fun bin y β =>
    Classical.epsilon fun j => bin j = β ∧ 1 / b ≤ h y j
  let dec : (Fin M → 𝒳) → (𝒥 → Fin B) → 𝒴 → Fin B → Fin M := fun enc bin y β =>
    Classical.epsilon fun m => a ≤ G (enc m) y (jd bin y β)
  let bad : 𝒳 → 𝒴 → 𝒥 → ℝ := fun x y j => if G x y j < a ∨ h y j < 1 / b then 1 else 0
  let coll : (𝒥 → Fin B) → 𝒴 → 𝒥 → ℝ := fun bin y j =>
    if 1 / b ≤ h y j then ∑ j' ∈ univ.erase j, (if 1 / b ≤ h y j' then (if bin j' = bin j then 1 else 0)
      else 0) else 0
  have hdec : ∀ enc bin y j m, (if dec enc bin y (bin j) = m then (0 : ℝ) else 1) ≤
      bad (enc m) y j + coll bin y j + ∑ m' ∈ univ.erase m, if a ≤ G (enc m') y j then 1 else 0 := by
    intro enc bin y j m
    have c0 : 0 ≤ coll bin y j := by
      simp only [coll]; split_ifs
      · exact sum_nonneg fun _ _ => by split_ifs <;> norm_num
      · exact le_rfl
    have d0 : (0 : ℝ) ≤ ∑ m' ∈ univ.erase m, if a ≤ G (enc m') y j then 1 else 0 :=
      sum_nonneg fun _ _ => by split_ifs <;> norm_num
    have b0 : 0 ≤ bad (enc m) y j := by simp only [bad]; split_ifs <;> norm_num
    split_ifs with hd
    · linarith
    by_cases hbad : G (enc m) y j < a ∨ h y j < 1 / b
    · have : bad (enc m) y j = 1 := ite_eq_left hbad
      linarith
    push Not at hbad
    by_cases hj : ∃ j' ≠ j, bin j' = bin j ∧ 1 / b ≤ h y j'
    · obtain ⟨j', h3, h4, h5⟩ := hj
      have : 1 ≤ coll bin y j := by
        simp only [coll]
        rw [ite_eq_left hbad.2]
        have := single_le_sum (f := fun j' => if 1 / b ≤ h y j' then
          (if bin j' = bin j then (1 : ℝ) else 0) else 0)
          (fun i _ => by split_ifs <;> norm_num) (mem_erase.2 ⟨h3, mem_univ j'⟩)
        refine le_trans (le_of_eq ?_) this
        rw [ite_eq_left h5, ite_eq_left h4]
      linarith
    push Not at hj
    have hjd : jd bin y (bin j) = j := by
      have h3 := Classical.epsilon_spec (p := fun j' => bin j' = bin j ∧ 1 / b ≤ h y j')
        ⟨j, rfl, hbad.2⟩
      by_contra h4
      exact absurd h3.2 (not_le.2 (hj _ h4 h3.1))
    have h3 := Classical.epsilon_spec (p := fun m => a ≤ G (enc m) y (jd bin y (bin j)))
      ⟨m, by rw [hjd]; exact hbad.1⟩
    have h4 : dec enc bin y (bin j) ∈ univ.erase m := mem_erase.2 ⟨hd, mem_univ _⟩
    have h5 := single_le_sum (f := fun m' => if a ≤ G (enc m') y j then (1 : ℝ) else 0)
      (fun i _ => by split_ifs <;> norm_num) h4
    have h6 : a ≤ G (enc (dec enc bin y (bin j))) y j := by
      have h7 := h3
      simp only [hjd] at h7
      change a ≤ G (enc (Classical.epsilon fun m => a ≤ G (enc m) y (jd bin y (bin j)))) y j
      simp only [hjd]; exact h7
    simp only [h6, ite_true] at h5
    linarith
  -- the average over the codebook and the bins
  let E : (Fin M → 𝒳) → (𝒥 → Fin B) → ℝ := fun enc bin => ∑ m, (M : ℝ)⁻¹ * ∑ y, ∑ z,
    W (enc m) y * V (enc m) z * (bad (enc m) y (J z) + coll bin y (J z) +
      ∑ m' ∈ univ.erase m, if a ≤ G (enc m') y (J z) then 1 else 0)
  have hPi := piLaw_isLaw fun _ : Fin M => hP
  have hBi := piLaw_isLaw fun _ : 𝒥 => unif_isLaw (S := Fin B)
  have wv : ∀ x y z, 0 ≤ W x y * V x z := fun x y z =>
    mul_nonneg ((hW x).nonneg y) ((hV x).nonneg z)
  have hcoll : ∀ y j, ∑ bin, piLaw (fun _ => unif (Fin B)) bin * coll bin y j ≤ (b - 1) / B := by
    intro y j
    by_cases hj : 1 / b ≤ h y j
    · simp only [coll, hj, ite_true, mul_sum]
      rw [sum_comm]
      have e : ∀ j' ∈ univ.erase j, ∑ bin : 𝒥 → Fin B, piLaw (fun _ => unif (Fin B)) bin *
          (if 1 / b ≤ h y j' then (if bin j' = bin j then 1 else 0) else 0) =
          if 1 / b ≤ h y j' then 1 / (B : ℝ) else 0 := fun j' hj' => by
        split_ifs with h3
        · have := piLaw_two (fun _ : 𝒥 => unif_isLaw (S := Fin B)) (mem_erase.1 hj').1
            fun β β' => if β = β' then 1 else 0
          rw [this]
          simp [unif]; field_simp
        · simp
      rw [sum_congr rfl e, ← sum_filter, sum_const, nsmul_eq_mul, mul_one_div]
      refine div_le_div_of_nonneg_right ?_ B0.le
      have h3 : ((univ.erase j).filter fun j' => 1 / b ≤ h y j').card • (1 / b) + 1 / b ≤ 1 := by
        refine le_trans ?_ (h1 y)
        rw [← sum_erase_add _ _ (mem_univ j)]
        refine add_le_add ?_ hj
        refine (card_nsmul_le_sum _ _ _ fun j' hj' => (mem_filter.1 hj').2).trans ?_
        exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun j' _ _ => h0 y j'
      rw [nsmul_eq_mul, mul_one_div, ← add_div, div_le_one hb] at h3
      linarith
    · simp only [coll, hj, ite_false, mul_zero, sum_const_zero]
      exact div_nonneg (by linarith) B0.le
  let f : (𝒥 → Fin B) → 𝒳 → ℝ := fun bin x => ∑ y, ∑ z, W x y * V x z *
    (bad x y (J z) + coll bin y (J z))
  let F : 𝒳 → 𝒳 → ℝ := fun x x' => ∑ y, ∑ z, W x y * V x z * if a ≤ G x' y (J z) then 1 else 0
  have hE : ∀ enc bin, E enc bin =
      ∑ m, (M : ℝ)⁻¹ * (f bin (enc m) + ∑ m' ∈ univ.erase m, F (enc m) (enc m')) := by
    intro enc bin
    refine sum_congr rfl fun m _ => ?_
    congr 1
    simp only [f, F]
    rw [sum_comm (s := univ.erase m), ← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_comm (s := univ.erase m), ← sum_add_distrib]
    refine sum_congr rfl fun z _ => ?_
    rw [mul_add, mul_sum]
  have hout : ∀ x, ∑ y, ∑ z, W x y * V x z = 1 := fun x => by
    simp only [← mul_sum, (hV x).sum_one, mul_one, (hW x).sum_one]
  have hF : ∑ x, P x * ∑ x', P x' * F x x' ≤ 1 / a := by
    have h3 : ∀ x, ∑ x', P x' * F x x' ≤ 1 / a := fun x => by
      have e : ∑ x', P x' * F x x' = ∑ y, ∑ z, W x y * V x z *
          ∑ x', P x' * (if a ≤ G x' y (J z) then 1 else 0) := by
        simp only [F, mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun y _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun z _ => sum_congr rfl fun x' _ => by ring
      have e1 : 1 / a = ∑ y, ∑ z, W x y * V x z * (1 / a) := by
        simp only [← sum_mul, hout, one_mul]
      rw [e, e1]
      refine sum_le_sum fun y _ => ?_
      refine sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ (wv x y z)
      rw [le_div_iff₀ ha, sum_mul]
      refine (sum_le_sum fun x' _ => ?_).trans (G1 y (J z))
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (hP.nonneg x')
      split_ifs with h4
      · rw [one_mul]; exact h4
      · rw [zero_mul]; exact G0 _ _ _
    calc _ ≤ ∑ x, P x * (1 / a) := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h3 x) (hP.nonneg x)
      _ = 1 / a := by rw [← sum_mul, hP.sum_one, one_mul]
  have havg : ∀ bin, ∑ enc, piLaw (fun _ : Fin M => P) enc * E enc bin ≤
      ∑ x, P x * f bin x + M / a := by
    intro bin
    have e0 : ∀ enc, piLaw (fun _ : Fin M => P) enc * E enc bin = ∑ m, piLaw (fun _ : Fin M => P) enc *
        ((M : ℝ)⁻¹ * (f bin (enc m) + ∑ m' ∈ univ.erase m, F (enc m) (enc m'))) := fun enc => by
      rw [hE, mul_sum]
    rw [sum_congr rfl fun enc _ => e0 enc, sum_comm]
    have h3 : ∀ m : Fin M, ∑ enc, piLaw (fun _ : Fin M => P) enc *
        ((M : ℝ)⁻¹ * (f bin (enc m) + ∑ m' ∈ univ.erase m, F (enc m) (enc m'))) ≤
        (M : ℝ)⁻¹ * (∑ x, P x * f bin x + M / a) := by
      intro m
      have e : ∑ enc, piLaw (fun _ : Fin M => P) enc *
          ((M : ℝ)⁻¹ * (f bin (enc m) + ∑ m' ∈ univ.erase m, F (enc m) (enc m'))) =
          (M : ℝ)⁻¹ * (∑ x, P x * f bin x + ∑ m' ∈ univ.erase m, ∑ x, P x * ∑ x', P x' * F x x') := by
        rw [← piLaw_one (fun _ : Fin M => hP) m (f bin)]
        have e1 : ∑ m' ∈ univ.erase m, ∑ x, P x * ∑ x', P x' * F x x' =
            ∑ enc, piLaw (fun _ : Fin M => P) enc * ∑ m' ∈ univ.erase m, F (enc m) (enc m') := by
          have e2 : ∀ enc, piLaw (fun _ : Fin M => P) enc * ∑ m' ∈ univ.erase m, F (enc m) (enc m') =
              ∑ m' ∈ univ.erase m, piLaw (fun _ : Fin M => P) enc * F (enc m) (enc m') :=
            fun enc => mul_sum _ _ _
          rw [sum_congr rfl fun enc _ => e2 enc]
          refine Eq.trans ?_ sum_comm
          exact sum_congr rfl fun m' hm' =>
            (piLaw_two (fun _ : Fin M => hP) (mem_erase.1 hm').1.symm F).symm
        rw [e1, ← sum_add_distrib, mul_sum]
        exact sum_congr rfl fun enc _ => by ring
      rw [e, sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity)
      have h4 : ((univ.erase m).card : ℝ) ≤ M := by
        exact_mod_cast (card_le_univ _).trans_eq (Fintype.card_fin M)
      calc _ ≤ ((univ.erase m).card : ℝ) * (1 / a) := mul_le_mul_of_nonneg_left hF (by positivity)
        _ ≤ M * (1 / a) := mul_le_mul_of_nonneg_right h4 (by positivity)
        _ = M / a := by ring
    refine (sum_le_sum fun m _ => h3 m).trans_eq ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ M0.ne', one_mul]
  have hbin : ∑ bin, piLaw (fun _ => unif (Fin B)) bin * (∑ x, P x * f bin x + M / a) ≤
      ∑ x, ∑ y, ∑ z, (if G x y (J z) < a ∨ h y (J z) < 1 / b then P x * (W x y * V x z) else 0) +
      M / a + (b - 1) / B := by
    have e : ∀ bin, ∑ x, P x * f bin x = ∑ x, ∑ y, ∑ z, (if G x y (J z) < a ∨ h y (J z) < 1 / b then
        P x * (W x y * V x z) else 0) + ∑ x, ∑ y, ∑ z, P x * (W x y * V x z) * coll bin y (J z) := by
      intro bin
      rw [← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      simp only [f, mul_sum]
      rw [← sum_add_distrib]
      refine sum_congr rfl fun y _ => ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun z _ => ?_
      simp only [bad]
      split_ifs <;> ring
    have h3 : ∑ bin, piLaw (fun _ => unif (Fin B)) bin *
        ∑ x, ∑ y, ∑ z, P x * (W x y * V x z) * coll bin y (J z) ≤ (b - 1) / B := by
      have e1 : ∑ bin, piLaw (fun _ => unif (Fin B)) bin *
          ∑ x, ∑ y, ∑ z, P x * (W x y * V x z) * coll bin y (J z) = ∑ x, ∑ y, ∑ z,
            P x * (W x y * V x z) * ∑ bin, piLaw (fun _ => unif (Fin B)) bin * coll bin y (J z) := by
        simp only [mul_sum]
        rw [sum_comm]; refine sum_congr rfl fun x _ => ?_
        rw [sum_comm]; refine sum_congr rfl fun y _ => ?_
        rw [sum_comm]; refine sum_congr rfl fun z _ => ?_
        exact sum_congr rfl fun bin _ => by ring
      rw [e1]
      calc _ ≤ ∑ x, ∑ y, ∑ z, P x * (W x y * V x z) * ((b - 1) / B) :=
            sum_le_sum fun x _ => sum_le_sum fun y _ => sum_le_sum fun z _ =>
              mul_le_mul_of_nonneg_left (hcoll y (J z)) (mul_nonneg (hP.nonneg x) (wv x y z))
        _ = (b - 1) / B := by
          simp only [← sum_mul, ← mul_sum, (hV _).sum_one, mul_one, (hW _).sum_one, hP.sum_one,
            one_mul]
    simp only [e, mul_add, sum_add_distrib, ← sum_mul, hBi.sum_one, one_mul]
    linarith
  obtain ⟨bin, hb2⟩ := exists_le_avg hBi fun bin => ∑ enc, piLaw (fun _ : Fin M => P) enc * E enc bin
  obtain ⟨enc, he⟩ := exists_le_avg hPi fun enc => E enc bin
  refine ⟨enc, bin, dec enc bin, le_trans ?_ (he.trans (hb2.trans (le_trans ?_ hbin)))⟩
  · refine sum_le_sum fun m _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine sum_le_sum fun y _ => sum_le_sum fun z _ => ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hdec enc bin y (J z) m) (wv _ y z))
    split_ifs <;> simp
  · exact sum_le_sum fun bin _ => mul_le_mul_of_nonneg_left (havg bin) (hBi.nonneg bin)

end oneshot

end RelayInitialSlope
