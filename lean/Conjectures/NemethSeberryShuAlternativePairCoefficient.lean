import Conjectures.NemethSeberryShuAlternativePairContraction
import Conjectures.NemethSeberryShuAlternativePairCounting
import Conjectures.NemethSeberryShuAlternativePairing
import Conjectures.NemethSeberryShuProfile
import Mathlib.GroupTheory.Perm.Centralizer

/-! The pairing contribution to a labeled rook coefficient. -/

open Finset Classical
open scoped BigOperators ComplexConjugate

namespace NemethSeberryShu

noncomputable section

private theorem rookPairing_cycleType (m r : ℕ) (hr : m = 2 * r) (σ : Equiv.Perm (Fin m)) :
    (Function.Involutive σ ∧ ∀ i, σ i ≠ i) ↔ σ.cycleType = Multiset.replicate r 2 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  constructor
  · rintro ⟨hσ, hfix⟩
    have hp : σ ^ 2 = 1 := by
      apply Equiv.ext
      intro i
      simpa only [pow_two, Equiv.Perm.mul_apply, Equiv.Perm.one_apply] using hσ i
    have hct := Equiv.Perm.cycleType_of_pow_prime_eq_one hp
    have hs : σ.support = univ := by ext i; simp [hfix]
    have hc : σ.cycleType.card = r := by
      have hsum : 2 * σ.cycleType.card = m := calc
        _ = (Multiset.replicate σ.cycleType.card (2 : ℕ)).sum := by simp [Nat.mul_comm]
        _ = #σ.support := hct ▸ (Equiv.Perm.sum_cycleType σ)
        _ = m := by simp [hs]
      omega
    rwa [hc] at hct
  · intro hct
    have hp : σ ^ 2 = 1 := Equiv.Perm.pow_prime_eq_one_iff.mpr (by
      rw [hct]
      exact fun _ => Multiset.eq_of_mem_replicate)
    have hs : σ.support = univ := by
      apply eq_univ_of_card
      rw [← Equiv.Perm.sum_cycleType, hct, Fintype.card_fin, hr]
      simp [Nat.mul_comm]
    refine ⟨fun i => ?_, fun i => Equiv.Perm.mem_support.mp (hs ▸ mem_univ i)⟩
    simpa only [pow_two, Equiv.Perm.mul_apply, Equiv.Perm.one_apply] using Equiv.congr_fun hp i

/-- Number of pairings multiplied by the choices of ordering and orientation. -/
theorem card_rookPairing_mul (r : ℕ) :
    Fintype.card (RookPairing (Fin (2 * r))) * (2 ^ r * r.factorial) = (2 * r).factorial := by
  let P : Finset (Equiv.Perm (Fin (2 * r))) := univ.filter (fun σ => σ.cycleType = Multiset.replicate r 2)
  have hcard : Fintype.card (RookPairing (Fin (2 * r))) = P.card := by
    let E : RookPairing (Fin (2 * r)) ≃ P := Equiv.subtypeEquivRight fun σ =>
      (rookPairing_cycleType _ _ rfl σ).trans (by simp [P])
    rw [Fintype.card_congr E, Fintype.card_coe]
  have h := Equiv.Perm.card_of_cycleType_mul_eq (Fin (2 * r)) (Multiset.replicate r 2)
  have hr : (Multiset.replicate r (2 : ℕ)).sum = 2 * r := by simp [Nat.mul_comm]
  have hf : (∏ n ∈ (Multiset.replicate r (2 : ℕ)).toFinset,
      ((Multiset.replicate r (2 : ℕ)).count n).factorial) = r.factorial := by
    by_cases hr : r = 0 <;> simp [Multiset.toFinset_replicate, hr]
  have h2 (n : ℕ) (hn : n ∈ Multiset.replicate r (2 : ℕ)) : 2 ≤ n := by
    rw [Multiset.eq_of_mem_replicate hn]
  have hp : 2 * r ≤ 2 * r ∧ ∀ a ∈ Multiset.replicate r 2, 2 ≤ a := ⟨le_rfl, h2⟩
  rw [hcard]
  simpa only [P, hr, hf, Fintype.card_fin, Nat.sub_self, Nat.factorial_zero, one_mul,
    Multiset.prod_replicate, ite_eq_left hp] using h

/-- An odd number of labeled edges has no pairing contribution. -/
theorem pairingRookCoefficient_odd {α : Type*} [Fintype α] [DecidableEq α]
    (B : Matrix α α ℝ) (r : ℕ) : pairingRookCoefficient B (2 * r + 1) = 0 := by
  have H : IsEmpty (RookPairing (Fin (2 * r + 1))) := ⟨fun σ => by
    let e := pairingChart σ.1 σ.2.1 σ.2.2
    have h := Fintype.card_congr e
    simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at h
    omega⟩
  simp [pairingRookCoefficient]

variable {p : ℕ} [Fact p.Prime]

/-- The weight of one pair of opposite Fourier frequencies. -/
def pairFrequencyWeight (S : Finset (ZMod p)) (c : FrequencyPairs p) : ℝ :=
  ‖centeredFourier S c.1.1‖ ^ 2

/-- The complete homogeneous polynomial in the squared frequency moduli. -/
def frequencyPairCoefficient (S : Finset (ZMod p)) (r : ℕ) : ℝ :=
  ∑ m : WordMultiplicities (FrequencyPairs p) r, ∏ c : FrequencyPairs p,
    pairFrequencyWeight S c ^ (m.1 c : ℕ)

variable {η : Type*} [Fintype η] [DecidableEq η]

private def evalFrequencyWord (hp : 2 < p) (f : η → FrequencyPairs p × Bool) (t : η) : ZMod p :=
  (signedFrequencyEquiv hp (f t)).1

private theorem sum_frequency_words_nonzero {R : Type*} [AddCommMonoid R] (hp : 2 < p)
    (F : (η → ZMod p) → R) (hF : ∀ l i, l i = 0 → F l = 0) :
    (∑ l : η → ZMod p, F l) = ∑ w : η → FrequencyPairs p × Bool, F (evalFrequencyWord hp w) := by
  let E : (η → FrequencyPairs p × Bool) ≃ {l : η → ZMod p // ∀ i, l i ≠ 0} :=
    (Equiv.piCongrRight fun _ => signedFrequencyEquiv hp).trans Equiv.subtypePiEquivPi.symm
  rw [show (∑ w : η → FrequencyPairs p × Bool, F (evalFrequencyWord hp w)) =
      ∑ l : {l : η → ZMod p // ∀ i, l i ≠ 0}, F l.1 from E.sum_comp (fun l => F l.1)]
  rw [← sum_subtype (univ.filter fun l : η → ZMod p => ∀ i, l i ≠ 0) (by simp), sum_filter]
  apply sum_congr rfl
  intro l _
  split
  · rfl
  · rename_i h
    obtain ⟨i, hi⟩ : ∃ i, l i = 0 := by simpa [not_forall] using h
    exact hF l i hi

omit [Fintype η] [DecidableEq η] in
private theorem evalFrequencyWord_opposite (hp : 2 < p) (f : η → FrequencyPairs p × Bool)
    (i j : η) : evalFrequencyWord hp f i = -evalFrequencyWord hp f j ↔
      f i = ((f j).1, !(f j).2) := by
  change (signedFrequencyEquiv hp (f i)).1 = -(signedFrequencyEquiv hp ((f j).1, (f j).2)).1 ↔ _
  rw [← signedFrequencyEquiv_true hp (f j).1 (f j).2]
  exact Subtype.ext_iff.symm.trans (signedFrequencyEquiv hp).injective.eq_iff

private theorem sum_ite_subtype {A R : Type*} [Fintype A] [AddCommMonoid R]
    (P : A → Prop) [DecidablePred P] (W : A → R) :
    (∑ a : A, if P a then W a else 0) = ∑ a : Subtype P, W a.1 := by
  rw [← sum_subtype (univ.filter P) (by simp), sum_filter]

private def compatibleWord (f : η → FrequencyPairs p × Bool) (σ : Equiv.Perm η) : Prop :=
  ∀ i, f (σ i) = ((f i).1, !(f i).2)

private def compatibleMatchingEquiv (f : η → FrequencyPairs p × Bool) :
    {τ : RookPairing η // compatibleWord f τ.1} ≃ OppositeMatching f where
  toFun τ := ⟨τ.1.1, τ.1.2.1, τ.2⟩
  invFun τ := ⟨⟨τ.1, τ.2.1, fun i h => by
    have hh := τ.2.2 i
    rw [h] at hh
    have hsign := congrArg Prod.snd hh
    cases hs : (f i).2 <;> simp [hs] at hsign⟩, τ.2.2⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

omit [DecidableEq η] in
private theorem signedPairWord_weight {α : Type*} [Fintype α] (hp : 2 < p)
    (S : Finset (ZMod p)) (e : α × Bool ≃ η) (f : α → FrequencyPairs p × Bool) :
    (∏ t : η, centeredFourier S (evalFrequencyWord hp (signedPairWord e f) t)) =
      ∏ a : α, (pairFrequencyWeight S (f a).1 : ℂ) := by
  rw [← e.prod_comp, Fintype.prod_prod_type]
  apply prod_congr rfl
  intro a _
  rw [Fintype.prod_bool]
  have htrue := signedFrequencyEquiv_true hp (f a).1 false
  simp only [Bool.not_false, signedFrequencyEquiv_false] at htrue
  cases h : (f a).2 <;>
    simp [evalFrequencyWord, h, htrue, centeredFourier_neg, pairFrequencyWeight,
      RCLike.mul_conj, mul_comm]

omit [Fact p.Prime] [Fintype η] [DecidableEq η] in
private theorem compatibleWord_iff {α : Type*} (σ : Equiv.Perm η) (e : α × Bool ≃ η)
    (he : ∀ a b, e (a, !b) = σ (e (a, b))) (f : η → FrequencyPairs p × Bool) :
    compatibleWord f σ ↔
      ∀ a, f (e (a, true)) = ((f (e (a, false))).1, !(f (e (a, false))).2) := by
  constructor
  · intro h a
    exact (congrArg f (he a false)).trans (h (e (a, false)))
  · intro h i
    obtain ⟨⟨a, b⟩, rfl⟩ := e.surjective i
    rw [← he]
    cases b
    · exact h a
    · have hx := congrArg (fun z : FrequencyPairs p × Bool => (z.1, !z.2)) (h a)
      simpa using hx.symm

private theorem sum_rookContraction_pairing_modes (hp : 2 < p)
    (S : Finset (ZMod p)) (hS : S.Nonempty) (r : ℕ) (σ : RookPairing (Fin (2 * r))) :
    (∑ τ : RookPairing (Fin (2 * r)), (rookContraction (centeredCirculant S) σ.1 τ.1 : ℂ)) =
      (2 ^ r * r.factorial) • (frequencyPairCoefficient S r : ℂ) := by
  let ι := Fin (2 * r)
  let _ : DecidableEq ι := inferInstanceAs (DecidableEq (Fin (2 * r)))
  let α := {i : ι // i < σ.1 i}
  let F := FrequencyPairs p
  let e : α × Bool ≃ ι := pairingChart σ.1 σ.2.1 σ.2.2
  let W (f : ι → F × Bool) : ℂ := ∏ i, centeredFourier S (evalFrequencyWord hp f i)
  let X (f : ι → F × Bool) : Prop := compatibleWord f σ.1
  let V (f : ι → F × Bool) : ℂ := ∑ τ : RookPairing ι,
    if compatibleWord f τ.1 then W f else 0
  let E : (α → F × Bool) ≃ {f : ι → F × Bool // X f} :=
    (signedPairWordEquiv e).trans (Equiv.subtypeEquivRight fun f =>
      (compatibleWord_iff σ.1 e (pairingChart_opposite σ.1 σ.2.1 σ.2.2) f).symm)
  have hr : Fintype.card α = r := by
    have h := Fintype.card_congr e
    rw [Fintype.card_prod, Fintype.card_bool] at h
    change Fintype.card α * 2 = Fintype.card (Fin (2 * r)) at h
    rw [Fintype.card_fin] at h
    omega
  have hterm (τ : RookPairing ι) :
      (rookContraction (centeredCirculant S) σ.1 τ.1 : ℂ) =
        ∑ f : ι → F × Bool, if X f ∧ compatibleWord f τ.1 then W f else 0 := by
    rw [rookContraction_pairing_fourier S hS σ.1 τ.1 σ.2.1 τ.2.1 σ.2.2 τ.2.2]
    let T (l : ι → ZMod p) : ℂ :=
      if (∀ i, l (σ.1 i) = -l i) ∧ (∀ i, l (τ.1 i) = -l i) then
        ∏ i, centeredFourier S (l i) else 0
    have hzero (l : ι → ZMod p) (i : ι) (hi : l i = 0) : T l = 0 := by
      unfold T
      split
      · apply prod_eq_zero (mem_univ i)
        simp [hi, centeredFourier]
      · rfl
    calc
      _ = ∑ l : ι → ZMod p, T l := by
        apply sum_congr
        · ext l; simp
        · intro l _
          unfold T
          split_ifs <;> rfl
      _ = ∑ f : ι → F × Bool, T (evalFrequencyWord hp f) :=
        sum_frequency_words_nonzero hp T hzero
      _ = _ := by
        simp only [T, X, compatibleWord, W, evalFrequencyWord_opposite]
        apply sum_congr (by ext g; simp)
        intro f _
        let P := (∀ i : Fin (2 * r), f (σ.1 i) = ((f i).1, !(f i).2)) ∧
          (∀ i : ι, f (τ.1 i) = ((f i).1, !(f i).2))
        let Q := (∀ i : ι, f (σ.1 i) = ((f i).1, !(f i).2)) ∧
          (∀ i : ι, f (τ.1 i) = ((f i).1, !(f i).2))
        by_cases h : P
        · have hP : P := h
          have hQ : Q := h
          simp only [P, Q] at hP hQ
          rw [ite_eq_left hP]
          exact (ite_eq_left hQ).symm
        · have hP : ¬ P := h
          have hQ : ¬ Q := h
          simp only [P, Q] at hP hQ
          rw [ite_eq_right hP]
          exact (ite_eq_right hQ).symm
  have hV (f : α → F × Bool) :
      V (E f).1 = ∑ _ : OppositeMatching (signedPairWord e f),
        ∏ a : α, (pairFrequencyWeight S (f a).1 : ℂ) := by
    change (∑ τ : RookPairing ι, if compatibleWord (signedPairWord e f) τ.1 then
      W (signedPairWord e f) else 0) = _
    rw [sum_ite_subtype]
    exact Fintype.sum_equiv (compatibleMatchingEquiv (signedPairWord e f)) _ _
      (fun _ => signedPairWord_weight hp S e f)
  calc
    _ = ∑ f : ι → F × Bool, ∑ τ : RookPairing ι,
          if X f ∧ compatibleWord f τ.1 then W f else 0 := by
        simp_rw [hterm]
        exact sum_comm
    _ = ∑ f : ι → F × Bool, if X f then V f else 0 := by
        apply sum_congr rfl
        intro f _
        by_cases h : X f <;> simp [h, V]
    _ = ∑ f : {f : ι → F × Bool // X f}, V f.1 := sum_ite_subtype _ _
    _ = ∑ f : α → F × Bool, V (E f).1 := (E.sum_comp fun f => V f.1).symm
    _ = ∑ f : α → F × Bool, ∑ _ : OppositeMatching (signedPairWord e f),
          ∏ a : α, (pairFrequencyWeight S (f a).1 : ℂ) := by
        apply sum_congr rfl
        exact fun f _ => hV f
    _ = _ := by
        refine (sum_matching_signedPairWord e (fun c => (pairFrequencyWeight S c : ℂ))).trans ?_
        rw [hr]
        rw [← smul_sum, smul_smul]
        simp [frequencyPairCoefficient, Complex.ofReal_sum]

/-- Exact even pairing coefficient, expressed as a homogeneous Fourier sum. -/
theorem pairingRookCoefficient_even (hp : 2 < p) (S : Finset (ZMod p)) (hS : S.Nonempty) (r : ℕ) :
    pairingRookCoefficient (centeredCirculant S) (2 * r) = frequencyPairCoefficient S r := by
  apply Complex.ofReal_injective
  simp only [pairingRookCoefficient, Complex.ofReal_div, Complex.ofReal_sum]
  simp_rw [sum_rookContraction_pairing_modes hp S hS r]
  rw [sum_const, card_univ, smul_smul, card_rookPairing_mul]
  have h : (((2 * r).factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  simpa [nsmul_eq_mul, mul_div_cancel_left₀ _ h, mul_comm] using
    (mul_div_cancel_left₀ (frequencyPairCoefficient S r : ℂ) h)

end

end NemethSeberryShu
