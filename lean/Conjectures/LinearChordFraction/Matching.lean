import Conjectures.LinearChordFraction.Components
import Conjectures.LinearChordFraction.Perm
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Bounds

/-!
# The matching lemma (Section 1 of PROOF.md)

A uniformly random bijection between two designated sets creates, on average, only a bounded
number of small dense sets; deleting one designated vertex from each of them restores local
sparsity.  The probabilistic argument is carried out as a counting argument over all
permutations of `Fin b`.
-/

namespace LinearChordFraction

open Finset
open scoped Classical

noncomputable section

/-- The matching graph `{x, f x}` for `x ∈ SG`. -/
def Mt (SG : Finset ℕ) (f : ℕ → ℕ) : SimpleGraph ℕ :=
  SimpleGraph.fromRel (fun x y => x ∈ SG ∧ y = f x)

/-- Number of matching edges inside `W`. -/
def tc (SG : Finset ℕ) (f : ℕ → ℕ) (W : Finset ℕ) : ℕ :=
  ((SG ∩ W).filter (fun x => f x ∈ W)).card

lemma Mt_adj {SG : Finset ℕ} {f : ℕ → ℕ} {x y : ℕ} :
    (Mt SG f).Adj x y ↔ x ≠ y ∧ ((x ∈ SG ∧ y = f x) ∨ (y ∈ SG ∧ x = f y)) := by
  simp [Mt, SimpleGraph.fromRel_adj]

lemma ep_sup_Mt_le (O : SimpleGraph ℕ) (SG : Finset ℕ) (f : ℕ → ℕ) (W : Finset ℕ) :
    ep (O ⊔ Mt SG f) W ≤ ep O W + 2 * tc SG f W := by
  have h1 : ep (O ⊔ Mt SG f) W ≤ ep O W +
      (((W ×ˢ W).filter (fun q => q.1 ∈ SG ∧ q.2 = f q.1)) ∪
        ((W ×ˢ W).filter (fun q => q.2 ∈ SG ∧ q.1 = f q.2))).card := by
    unfold ep
    refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
    intro q hq
    simp only [Finset.mem_filter, SimpleGraph.sup_adj, Mt_adj, Finset.mem_union] at hq ⊢
    rcases hq with ⟨hW, h | ⟨_, h | h⟩⟩
    · exact Or.inl ⟨hW, h⟩
    · exact Or.inr (Or.inl ⟨hW, h⟩)
    · exact Or.inr (Or.inr ⟨hW, h⟩)
  have h2 : ((W ×ˢ W).filter (fun q => q.1 ∈ SG ∧ q.2 = f q.1)).card ≤ tc SG f W := by
    apply Finset.card_le_card_of_injOn (fun q => q.1)
    · intro q hq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_inter]
      exact ⟨⟨hq.2.1, hq.1.1⟩, hq.2.2 ▸ hq.1.2⟩
    · intro q1 hq1 q2 hq2 h
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hq1 hq2
      simp only at h
      ext
      · exact h
      · rw [hq1.2.2, hq2.2.2, h]
  have h3 : ((W ×ˢ W).filter (fun q => q.2 ∈ SG ∧ q.1 = f q.2)).card ≤ tc SG f W := by
    apply Finset.card_le_card_of_injOn (fun q => q.2)
    · intro q hq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_inter]
      exact ⟨⟨hq.2.1, hq.1.2⟩, hq.2.2 ▸ hq.1.1⟩
    · intro q1 hq1 q2 hq2 h
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hq1 hq2
      simp only at h
      ext
      · rw [hq1.2.2, hq2.2.2, h]
      · exact h
  have := Finset.card_union_le ((W ×ˢ W).filter (fun q => q.1 ∈ SG ∧ q.2 = f q.1))
        ((W ×ˢ W).filter (fun q => q.2 ∈ SG ∧ q.1 = f q.2))
  omega

/-! ### The matching attached to a permutation -/

/-- The matching `SG → SH` given by a permutation of `Fin b` (with `b = |SG| = |SH|`). -/
def fP (SG SH : Finset ℕ) (h : SH.card = SG.card) (π : Equiv.Perm (Fin SG.card)) (x : ℕ) : ℕ :=
  if hx : x ∈ SG then (SH.orderIsoOfFin h (π ((SG.orderIsoOfFin rfl).symm ⟨x, hx⟩)) : ℕ) else x

lemma fP_mem {SG SH : Finset ℕ} (h : SH.card = SG.card) (π : Equiv.Perm (Fin SG.card)) {x : ℕ}
    (hx : x ∈ SG) : fP SG SH h π x ∈ SH := by
  simp only [fP, hx, ↓reduceDIte]
  exact (SH.orderIsoOfFin h _).2

lemma fP_injOn {SG SH : Finset ℕ} (h : SH.card = SG.card) (π : Equiv.Perm (Fin SG.card)) :
    Set.InjOn (fP SG SH h π) SG := by
  intro x hx y hy hxy
  simp only [Finset.mem_coe] at hx hy
  simp only [fP, hx, hy, ↓reduceDIte] at hxy
  have := (SH.orderIsoOfFin h).injective (Subtype.ext hxy)
  have := π.injective this
  have := (SG.orderIsoOfFin rfl).symm.injective this
  exact congrArg Subtype.val this

lemma tc_fP (SG SH : Finset ℕ) (h : SH.card = SG.card) (π : Equiv.Perm (Fin SG.card))
    (W : Finset ℕ) :
    tc SG (fP SG SH h π) W = ((Finset.univ.filter
      (fun i : Fin SG.card => ((SG.orderIsoOfFin rfl i : ℕ) ∈ W))).filter
      (fun i => π i ∈ Finset.univ.filter (fun j => ((SH.orderIsoOfFin h j : ℕ) ∈ W)))).card := by
  symm
  unfold tc
  apply Finset.card_bij (fun i _ => (SG.orderIsoOfFin rfl i : ℕ))
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hm := (SG.orderIsoOfFin rfl i).2
    simp only [Finset.mem_filter, Finset.mem_inter]
    refine ⟨⟨hm, hi.1⟩, ?_⟩
    have e : (SG.orderIsoOfFin rfl).symm ⟨(SG.orderIsoOfFin rfl i : ℕ), hm⟩ = i := by
      rw [OrderIso.symm_apply_eq]
    simp only [fP, hm, ↓reduceDIte, e]
    exact hi.2
  · intro i _ j _ hij
    exact (SG.orderIsoOfFin rfl).injective (Subtype.ext hij)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_inter] at hx
    refine ⟨(SG.orderIsoOfFin rfl).symm ⟨x, hx.1.1⟩, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨by simpa using hx.1.2, ?_⟩
    have := hx.2
    simp only [fP, hx.1.1, ↓reduceDIte] at this
    exact this

/-- For a fixed set `W` of size `w ≤ b/2`, few permutations put `T` matching edges inside `W`. -/
lemma card_perm_tc_ge (SG SH : Finset ℕ) (h : SH.card = SG.card) (W : Finset ℕ) (T : ℕ)
    (hw : 2 * W.card ≤ SG.card) (hw1 : 1 ≤ W.card) :
    ((Finset.univ.filter (fun π : Equiv.Perm (Fin SG.card) =>
        T ≤ tc SG (fP SG SH h π) W)).card : ℝ) ≤
      2 ^ W.card * (2 * W.card / SG.card) ^ T * (SG.card.factorial : ℝ) := by
  set b := SG.card with hb
  set X := Finset.univ.filter (fun i : Fin b => ((SG.orderIsoOfFin rfl i : ℕ) ∈ W)) with hX
  set J := Finset.univ.filter (fun j : Fin b => ((SH.orderIsoOfFin h j : ℕ) ∈ W)) with hJ
  have hXc : X.card ≤ W.card := by
    apply Finset.card_le_card_of_injOn (fun i => (SG.orderIsoOfFin rfl i : ℕ))
    · intro i hi
      simp only [hX, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact hi
    · intro i _ j _ hij
      exact (SG.orderIsoOfFin rfl).injective (Subtype.ext hij)
  have hJc : J.card ≤ W.card := by
    apply Finset.card_le_card_of_injOn (fun i => (SH.orderIsoOfFin h i : ℕ))
    · intro i hi
      simp only [hJ, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact hi
    · intro i _ j _ hij
      exact (SH.orderIsoOfFin h).injective (Subtype.ext hij)
  have hsub : Finset.univ.filter (fun π : Equiv.Perm (Fin b) => T ≤ tc SG (fP SG SH h π) W) ⊆
      (X.powersetCard T).biUnion
        (fun Y => Finset.univ.filter (fun π : Equiv.Perm (Fin b) => ∀ x ∈ Y, π x ∈ J)) := by
    intro π hπ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ
    rw [tc_fP] at hπ
    obtain ⟨Y, hY, hYc⟩ := Finset.exists_subset_card_eq hπ
    simp only [Finset.mem_biUnion, Finset.mem_powersetCard, Finset.mem_filter, Finset.mem_univ,
      true_and]
    refine ⟨Y, ⟨hY.trans (Finset.filter_subset _ _), hYc⟩, fun x hx => (Finset.mem_filter.mp (hY hx)).2⟩
  have hb0 : (0 : ℝ) < b := by
    have : 0 < b := by omega
    exact_mod_cast this
  set w := W.card with hwdef
  have hN : ∀ Y ∈ X.powersetCard T,
      ((Finset.univ.filter (fun π : Equiv.Perm (Fin b) => ∀ x ∈ Y, π x ∈ J)).card : ℝ) ≤
        (2 * w / b) ^ T * (b.factorial : ℝ) := by
    intro Y hY
    have hYc := (Finset.mem_powersetCard.mp hY).2
    have key := perm_count b J Y
    rw [hYc] at key
    set N := (Finset.univ.filter (fun π : Equiv.Perm (Fin b) => ∀ x ∈ Y, π x ∈ J)).card
    have key' : ((b - J.card + 1 : ℕ) : ℝ) ^ T * N ≤ (J.card : ℝ) ^ T * b.factorial := by
      exact_mod_cast key
    have hJb : J.card ≤ b := le_trans hJc (by omega)
    have hJw : (J.card : ℝ) ≤ w := by exact_mod_cast hJc
    have hw2 : (2 * w : ℝ) ≤ b := by exact_mod_cast hw
    have e1 : (b : ℝ) / 2 ≤ ((b - J.card + 1 : ℕ) : ℝ) := by
      push_cast [Nat.cast_sub hJb]
      linarith
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    have hf0 : (0 : ℝ) ≤ b.factorial := Nat.cast_nonneg _
    have e2 : ((b : ℝ) / 2) ^ T * N ≤ (w : ℝ) ^ T * b.factorial := by
      calc ((b : ℝ) / 2) ^ T * N ≤ ((b - J.card + 1 : ℕ) : ℝ) ^ T * N :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) e1 T) hN0
        _ ≤ (J.card : ℝ) ^ T * b.factorial := key'
        _ ≤ (w : ℝ) ^ T * b.factorial :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hJw T) hf0
    have hpos : (0 : ℝ) < ((b : ℝ) / 2) ^ T := by positivity
    have e3 : (2 * w / b : ℝ) ^ T = (w : ℝ) ^ T / ((b : ℝ) / 2) ^ T := by
      rw [← div_pow]
      congr 1
      field_simp
    rw [e3, div_mul_eq_mul_div, le_div_iff₀ hpos]
    linarith
  calc ((Finset.univ.filter (fun π : Equiv.Perm (Fin b) =>
        T ≤ tc SG (fP SG SH h π) W)).card : ℝ)
      ≤ (((X.powersetCard T).biUnion
          (fun Y => Finset.univ.filter (fun π : Equiv.Perm (Fin b) => ∀ x ∈ Y, π x ∈ J))).card :
          ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ Y ∈ X.powersetCard T,
          ((Finset.univ.filter (fun π : Equiv.Perm (Fin b) => ∀ x ∈ Y, π x ∈ J)).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _Y ∈ X.powersetCard T, (2 * w / b : ℝ) ^ T * (b.factorial : ℝ) :=
        Finset.sum_le_sum hN
    _ = ((X.card.choose T : ℕ) : ℝ) * ((2 * w / b : ℝ) ^ T * (b.factorial : ℝ)) := by
        rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ w * ((2 * w / b : ℝ) ^ T * (b.factorial : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have h1 := Nat.choose_le_two_pow X.card T
        have h2 : 2 ^ X.card ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hXc
        exact_mod_cast le_trans h1 h2
    _ = _ := by ring

/-! ### The matching lemma -/

lemma rho_key (A0 δ : ℝ) (hA0 : 1 ≤ A0) (hδ : 0 < δ) (n w : ℕ) (hnw : δ * w ≤ n + 1) :
    A0 ^ w * ((2 * A0) ^ (-(1 / δ))) ^ n ≤ (1 / 2) ^ w / (2 * A0) ^ (-(1 / δ)) := by
  set ρ0 := (2 * A0) ^ (-(1 / δ)) with hρ0
  have h2A : (0 : ℝ) < 2 * A0 := by linarith
  have hρpos : 0 < ρ0 := Real.rpow_pos_of_pos h2A _
  have hρ1 : ρ0 ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith)
    (by rw [neg_nonpos]; positivity)
  have e1 : ρ0 ^ (n + 1) ≤ ((2 * A0) ^ w)⁻¹ := by
    calc ρ0 ^ (n + 1) = ρ0 ^ (((n + 1 : ℕ) : ℝ)) := (Real.rpow_natCast _ _).symm
      _ ≤ ρ0 ^ (δ * w) := Real.rpow_le_rpow_of_exponent_ge hρpos hρ1 (by push_cast; linarith)
      _ = (2 * A0) ^ (-(1 / δ) * (δ * w)) := by rw [hρ0, ← Real.rpow_mul h2A.le]
      _ = (2 * A0) ^ (-(w : ℝ)) := by congr 1; field_simp
      _ = ((2 * A0) ^ w)⁻¹ := by rw [Real.rpow_neg h2A.le, Real.rpow_natCast]
  have hApos : (0 : ℝ) < A0 ^ w := by positivity
  have e2 : A0 ^ w * ρ0 ^ (n + 1) ≤ (1 / 2) ^ w := by
    calc A0 ^ w * ρ0 ^ (n + 1) ≤ A0 ^ w * ((2 * A0) ^ w)⁻¹ :=
          mul_le_mul_of_nonneg_left e1 hApos.le
      _ = (1 / 2) ^ w := by
          rw [mul_pow, mul_inv, ← mul_assoc, mul_comm (A0 ^ w), mul_assoc,
            mul_inv_cancel₀ hApos.ne', mul_one, ← inv_pow, one_div]
  rw [le_div_iff₀ hρpos, mul_assoc, ← pow_succ]
  exact e2

/-- **Matching lemma.**  Join `SG` to `SH` by a suitable perfect matching `f` and delete a bounded
set `Del ⊆ SG`; the result is locally sparse with radius `β m` and excess `σ'`. -/
theorem matching_lemma (L Δ : ℕ) (α θ σ σ' : ℝ) (hα : 0 < α) (hθ : 0 < θ) (hσ : 0 ≤ σ)
    (hσσ : σ < σ') :
    ∃ β > 0, ∃ del : ℕ, ∀ (m : ℕ) (O : SimpleGraph ℕ) (V SG SH : Finset ℕ),
      (V.card : ℝ) ≤ L * m → (∀ v, (nb O V v).card ≤ Δ) → LS O (α * m) σ →
      SG ⊆ V → SH.card = SG.card → θ * m ≤ SG.card →
      ∃ f : ℕ → ℕ, Set.InjOn f SG ∧ Set.MapsTo f SG SH ∧ ∃ Del ⊆ SG, Del.card ≤ del ∧
        LS (ind (O ⊔ Mt SG f) (V \ Del)) (β * m) σ' := by
  set δ := σ' - σ with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  set E : ℝ := Real.exp (2 * L / θ) with hE
  have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
  set A0 : ℝ := 4 * ((Δ : ℝ) + 1) ^ 2 * E with hA0
  have hA01 : 1 ≤ A0 := by
    have : (1 : ℝ) ≤ ((Δ : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith [(Nat.cast_nonneg Δ : (0:ℝ) ≤ Δ)])
    rw [hA0]; nlinarith
  set ρ0 : ℝ := (2 * A0) ^ (-(1 / δ)) with hρ0
  have hρpos : 0 < ρ0 := Real.rpow_pos_of_pos (by linarith) _
  have hρ1 : ρ0 ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith)
    (by rw [neg_nonpos]; positivity)
  refine ⟨min α (θ * ρ0 / 2), lt_min hα (by positivity), ⌊1 / ρ0⌋₊, ?_⟩
  intro m O V SG SH hV hΔ hLS hSGV hc hθb
  set β := min α (θ * ρ0 / 2) with hβ
  set b := SG.card with hbdef
  set 𝒲 := V.powerset.filter (fun W => W.Nonempty ∧ (W.card : ℝ) ≤ β * m) with h𝒲
  set y : ℝ := 1 / (2 * ((Δ : ℝ) + 1) ^ 2) with hy
  have hy0 : 0 < y := by positivity
  have hyy : y * (2 * ((Δ : ℝ) + 1) ^ 2) = 1 := by rw [hy]; field_simp
  have hWf : ∀ W ∈ 𝒲, 1 ≤ W.card ∧ 2 * W.card ≤ b ∧ (2 * W.card / b : ℝ) ≤ ρ0 ∧
      (W.card : ℝ) ≤ α * m ∧ (0 : ℝ) < b := by
    intro W hW
    obtain ⟨_, hne, hle⟩ := Finset.mem_filter.mp hW
    have h1 : 1 ≤ W.card := Finset.card_pos.mpr hne
    have h1r : (1 : ℝ) ≤ W.card := by exact_mod_cast h1
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    have hb1 : (W.card : ℝ) ≤ θ * ρ0 / 2 * m := le_trans hle
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hm0)
    have hb2 : (W.card : ℝ) ≤ α * m := le_trans hle
      (mul_le_mul_of_nonneg_right (min_le_left _ _) hm0)
    have hθm : θ * ρ0 / 2 * m ≤ b / 2 := by
      have : θ * ρ0 * m ≤ θ * m := by
        have := mul_le_mul_of_nonneg_left hρ1 (by positivity : (0:ℝ) ≤ θ * m)
        nlinarith
      linarith
    have h2 : (2 * W.card : ℝ) ≤ b := by linarith
    have hbpos : (0 : ℝ) < b := by linarith
    refine ⟨h1, by exact_mod_cast h2, ?_, hb2, hbpos⟩
    rw [div_le_iff₀ hbpos]
    have : θ * m ≤ b := hθb
    nlinarith
  -- badness
  let bad : Equiv.Perm (Fin b) → Finset ℕ → Prop := fun π W =>
    ¬ ((ep (O ⊔ Mt SG (fP SG SH hc π)) W : ℝ) ≤ 2 * (1 + σ') * W.card - 2)
  have hbad_tc : ∀ π, ∀ W ∈ 𝒲, bad π W →
      (rt O W).card + ⌊δ * W.card⌋₊ ≤ tc SG (fP SG SH hc π) W := by
    intro π W hW hb
    have hf := hWf W hW
    have h1 : (ep (O ⊔ Mt SG (fP SG SH hc π)) W : ℝ) ≤ ep O W + 2 * tc SG (fP SG SH hc π) W := by
      exact_mod_cast ep_sup_Mt_le O SG _ W
    have h2 := hLS.comp_bound W hf.2.2.2.1
    have h3 : ((⌊δ * W.card⌋₊ : ℕ) : ℝ) ≤ δ * W.card := Nat.floor_le (by positivity)
    simp only [bad, not_le] at hb
    have h4 : (((rt O W).card + ⌊δ * W.card⌋₊ : ℕ) : ℝ) < tc SG (fP SG SH hc π) W + 1 := by
      push_cast
      rw [hδ] at h3
      nlinarith
    have : (rt O W).card + ⌊δ * W.card⌋₊ < tc SG (fP SG SH hc π) W + 1 := by exact_mod_cast h4
    omega
  -- the averaged count
  have hsum : ∑ π : Equiv.Perm (Fin b), ((𝒲.filter (bad π)).card : ℝ) ≤
      (b.factorial : ℝ) * (1 / ρ0) := by
    have e : ∑ π : Equiv.Perm (Fin b), (𝒲.filter (bad π)).card =
        ∑ W ∈ 𝒲, (Finset.univ.filter (fun π => bad π W)).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    have e' : ∑ π : Equiv.Perm (Fin b), ((𝒲.filter (bad π)).card : ℝ) =
        ∑ W ∈ 𝒲, ((Finset.univ.filter (fun π => bad π W)).card : ℝ) := by
      exact_mod_cast e
    rw [e']
    obtain ⟨F, hF⟩ : ∃ F : Finset ℕ → ℝ, ∀ W, F W =
      2 ^ W.card * (2 * W.card / b : ℝ) ^ ((rt O W).card + ⌊δ * W.card⌋₊) * (b.factorial : ℝ) :=
      ⟨_, fun _ => rfl⟩
    have hstep1 : ∀ W ∈ 𝒲, ((Finset.univ.filter (fun π => bad π W)).card : ℝ) ≤ F W := by
      intro W hW
      have hf := hWf W hW
      calc ((Finset.univ.filter (fun π => bad π W)).card : ℝ)
          ≤ ((Finset.univ.filter (fun π : Equiv.Perm (Fin b) =>
              (rt O W).card + ⌊δ * W.card⌋₊ ≤ tc SG (fP SG SH hc π) W)).card : ℝ) := by
            exact_mod_cast Finset.card_le_card (fun π hπ => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
              exact hbad_tc π W hW hπ)
        _ ≤ F W := by rw [hF]; exact card_perm_tc_ge SG SH hc W _ hf.2.1 hf.1
    refine le_trans (Finset.sum_le_sum hstep1) ?_
    have hmaps : ∀ W ∈ 𝒲, W.card - 1 ∈ Finset.range V.card := by
      intro W hW
      have hf := hWf W hW
      have : W.card ≤ V.card :=
        Finset.card_le_card (Finset.mem_powerset.mp (Finset.mem_filter.mp hW).1)
      rw [Finset.mem_range]; omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hgroup : ∀ j ∈ Finset.range V.card,
        ∑ W ∈ 𝒲.filter (fun W => W.card - 1 = j), F W ≤
          (1 / 2) ^ (j + 1) * ((b.factorial : ℝ) * (1 / ρ0)) := by
      intro j _
      rcases (𝒲.filter (fun W => W.card - 1 = j)).eq_empty_or_nonempty with h0 | ⟨W0, hW0⟩
      · rw [h0, Finset.sum_empty]; positivity
      obtain ⟨hW0𝒲, hW0j⟩ := Finset.mem_filter.mp hW0
      have hf0 := hWf W0 hW0𝒲
      have hw0 : W0.card = j + 1 := by omega
      obtain ⟨x, hx⟩ : ∃ x : ℝ, x = 2 * (j + 1 : ℕ) / b := ⟨_, rfl⟩
      have hx0 : 0 ≤ x := hx ▸ div_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
      have hxρ : x ≤ ρ0 := by
        have := hf0.2.2.1
        rw [hw0] at this
        rw [hx]
        exact_mod_cast this
      obtain ⟨n0, hn0⟩ : ∃ n0 : ℕ, n0 = ⌊δ * (j + 1 : ℕ)⌋₊ := ⟨_, rfl⟩
      have hfib : ∀ W ∈ 𝒲.filter (fun W => W.card - 1 = j),
          F W = 2 ^ (j + 1) * x ^ n0 * (b.factorial : ℝ) *
            ((2 * ((Δ : ℝ) + 1) ^ 2) ^ (j + 1) * (y ^ W.card * x ^ (rt O W).card)) := by
        intro W hW
        obtain ⟨hW𝒲, hWj⟩ := Finset.mem_filter.mp hW
        have := (hWf W hW𝒲).1
        have hw : W.card = j + 1 := by omega
        rw [hF, hw, ← hx, ← hn0, pow_add x]
        have : (2 * ((Δ : ℝ) + 1) ^ 2) ^ (j + 1) * y ^ (j + 1) = 1 := by
          rw [← mul_pow, mul_comm, hyy, one_pow]
        calc (2 : ℝ) ^ (j + 1) * (x ^ (rt O W).card * x ^ n0) * (b.factorial : ℝ)
            = 2 ^ (j + 1) * (x ^ (rt O W).card * x ^ n0) * (b.factorial : ℝ) *
              ((2 * ((Δ : ℝ) + 1) ^ 2) ^ (j + 1) * y ^ (j + 1)) := by rw [this, mul_one]
          _ = _ := by ring
      rw [Finset.sum_congr rfl hfib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hsub : 𝒲.filter (fun W => W.card - 1 = j) ⊆ V.powerset :=
        (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
      have hgen : ∑ W ∈ 𝒲.filter (fun W => W.card - 1 = j), y ^ W.card * x ^ (rt O W).card
          ≤ (1 + x) ^ V.card :=
        le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => mul_nonneg (pow_nonneg hy0.le _) (pow_nonneg hx0 _)))
          (sum_powerset_rt_le V Δ hΔ y x hy0.le hyy.le hx0)
      have hexp : (1 + x) ^ V.card ≤ E ^ (j + 1) := by
        calc (1 + x) ^ V.card ≤ (Real.exp x) ^ V.card :=
              pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp x]) _
          _ = Real.exp (x * V.card) := by rw [← Real.exp_nat_mul, mul_comm]
          _ ≤ Real.exp (2 * L / θ * (j + 1 : ℕ)) := by
              apply Real.exp_le_exp.mpr
              have hbpos := hf0.2.2.2.2
              have hmb : (m : ℝ) ≤ b / θ := by rw [le_div_iff₀ hθ]; linarith [hθb]
              have hVb : (V.card : ℝ) ≤ L * (b / θ) :=
                le_trans hV (mul_le_mul_of_nonneg_left hmb (Nat.cast_nonneg _))
              rw [hx, div_mul_eq_mul_div, div_le_iff₀ hbpos]
              have hj : (0 : ℝ) ≤ (j + 1 : ℕ) := Nat.cast_nonneg _
              calc 2 * ((j + 1 : ℕ) : ℝ) * V.card ≤ 2 * ((j + 1 : ℕ) : ℝ) * (L * (b / θ)) :=
                    mul_le_mul_of_nonneg_left hVb (by positivity)
                _ = 2 * L / θ * ((j + 1 : ℕ) : ℝ) * b := by field_simp
          _ = E ^ (j + 1) := by rw [hE, ← Real.exp_nat_mul]; ring_nf
      have hkey := rho_key A0 δ hA01 hδ0 n0 (j + 1) (by rw [hn0]; exact (Nat.lt_floor_add_one _).le)
      have hxn : x ^ n0 ≤ ρ0 ^ n0 := pow_le_pow_left₀ hx0 hxρ n0
      have hA0eq : A0 ^ (j + 1) = 2 ^ (j + 1) * (2 * ((Δ : ℝ) + 1) ^ 2) ^ (j + 1) * E ^ (j + 1) := by
        rw [← mul_pow, ← mul_pow, hA0]; ring_nf
      have hfact : (0 : ℝ) ≤ b.factorial := Nat.cast_nonneg _
      calc 2 ^ (j + 1) * x ^ n0 * (b.factorial : ℝ) * ((2 * ((Δ : ℝ) + 1) ^ 2) ^ (j + 1) *
            ∑ W ∈ 𝒲.filter (fun W => W.card - 1 = j), y ^ W.card * x ^ (rt O W).card)
          ≤ 2 ^ (j + 1) * ρ0 ^ n0 * (b.factorial : ℝ) * ((2 * ((Δ : ℝ) + 1) ^ 2) ^ (j + 1) *
              E ^ (j + 1)) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hxn (by positivity)) hfact)
              (mul_le_mul_of_nonneg_left (le_trans hgen hexp) (by positivity))
              (mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ =>
                mul_nonneg (pow_nonneg hy0.le _) (pow_nonneg hx0 _))))
              (by positivity)
        _ = (A0 ^ (j + 1) * ρ0 ^ n0) * (b.factorial : ℝ) := by rw [hA0eq]; ring
        _ ≤ ((1 / 2) ^ (j + 1) / ρ0) * (b.factorial : ℝ) :=
            mul_le_mul_of_nonneg_right hkey hfact
        _ = _ := by ring
    refine le_trans (Finset.sum_le_sum hgroup) ?_
    rw [← Finset.sum_mul]
    have hg : ∑ j ∈ Finset.range V.card, (1 / 2 : ℝ) ^ (j + 1) ≤ 1 := by
      have := sum_geometric_two_le V.card
      have e : ∑ j ∈ Finset.range V.card, (1 / 2 : ℝ) ^ (j + 1) =
          (1 / 2) * ∑ j ∈ Finset.range V.card, (1 / 2 : ℝ) ^ j := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
      rw [e]; linarith
    have : (0 : ℝ) ≤ (b.factorial : ℝ) * (1 / ρ0) := by positivity
    nlinarith
  -- a good permutation
  obtain ⟨π, hπ⟩ : ∃ π : Equiv.Perm (Fin b), ((𝒲.filter (bad π)).card : ℝ) ≤ 1 / ρ0 := by
    by_contra hcon
    push Not at hcon
    have := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun π _ => hcon π)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul] at this
    linarith
  set f := fP SG SH hc π with hfdef
  have hex : ∀ W ∈ 𝒲.filter (bad π), ∃ x, x ∈ SG ∧ x ∈ W ∧ f x ∈ W := by
    intro W hW
    obtain ⟨hW𝒲, hb⟩ := Finset.mem_filter.mp hW
    have h1 := hbad_tc π W hW𝒲 hb
    have hne := (Finset.mem_filter.mp hW𝒲).2.1
    obtain ⟨v, hv⟩ := hne
    obtain ⟨ρ, hρ, _⟩ := exists_root (O := O) hv
    have h2 : 1 ≤ (rt O W).card := Finset.card_pos.mpr ⟨ρ, hρ⟩
    have h3 : 0 < tc SG (fP SG SH hc π) W := by omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp h3
    simp only [Finset.mem_filter, Finset.mem_inter] at hx
    exact ⟨x, hx.1.1, hx.1.2, hx.2⟩
  let ch : Finset ℕ → ℕ := fun W =>
    if h : ∃ x, x ∈ SG ∧ x ∈ W ∧ f x ∈ W then h.choose else 0
  have hch : ∀ W ∈ 𝒲.filter (bad π), ch W ∈ SG ∧ ch W ∈ W := by
    intro W hW
    have h := hex W hW
    simp only [ch, h, ↓reduceDIte]
    exact ⟨h.choose_spec.1, h.choose_spec.2.1⟩
  refine ⟨f, fP_injOn hc π, fun x hx => fP_mem hc π hx, (𝒲.filter (bad π)).image ch, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨W, hW, rfl⟩ := Finset.mem_image.mp hx
    exact (hch W hW).1
  · refine le_trans Finset.card_image_le (Nat.le_floor hπ)
  · intro W hWne hcW
    rw [ep_ind]
    set W' := W ∩ (V \ (𝒲.filter (bad π)).image ch) with hW'
    have hW1 : (1 : ℝ) ≤ W.card := by exact_mod_cast Finset.card_pos.mpr hWne
    have hσ'0 : 0 < σ' := by linarith
    rcases W'.eq_empty_or_nonempty with h0 | hne'
    · rw [h0]
      simp only [ep, Finset.empty_product, Finset.filter_empty, Finset.card_empty, Nat.cast_zero]
      nlinarith
    · have hW'W : W'.card ≤ W.card := Finset.card_le_card Finset.inter_subset_left
      have hW'Wr : (W'.card : ℝ) ≤ W.card := by exact_mod_cast hW'W
      have hW'𝒲 : W' ∈ 𝒲 := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hne', le_trans hW'Wr hcW⟩
        exact Finset.inter_subset_right.trans Finset.sdiff_subset
      have hgood : ¬ bad π W' := by
        intro hb
        have hmem : W' ∈ 𝒲.filter (bad π) := Finset.mem_filter.mpr ⟨hW'𝒲, hb⟩
        have h1 := (hch W' hmem).2
        have h2 : ch W' ∈ (𝒲.filter (bad π)).image ch := Finset.mem_image_of_mem ch hmem
        have h3 := (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).2).2
        exact h3 h2
      simp only [bad, not_not] at hgood
      have : 2 * (1 + σ') * (W'.card : ℝ) ≤ 2 * (1 + σ') * W.card :=
        mul_le_mul_of_nonneg_left hW'Wr (by linarith)
      linarith

end

end LinearChordFraction
