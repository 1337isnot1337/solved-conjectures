import Conjectures.NemethSeberryShuDeterminant
import Conjectures.NemethSeberryShuRookInclusionExclusion

/-! Fourier evaluation of the terms indexed by two partitions into pairs. -/

open Finset Classical
open scoped BigOperators

namespace NemethSeberryShu

noncomputable section

variable {p : ℕ} [NeZero p]

/-- Inverse Fourier transform for the centered normalized circulant. -/
theorem centeredCirculant_fourier_entry (S : Finset (ZMod p)) (hS : S.Nonempty)
    (i j : ZMod p) :
    (centeredCirculant S i j : ℂ) = (p : ℂ)⁻¹ *
      ∑ l : ZMod p, centeredFourier S l * ZMod.stdAddChar (l * i) *
        ZMod.stdAddChar (-(l * j)) := by
  classical
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have hk : (S.card : ℂ) ≠ 0 := by exact_mod_cast Finset.card_ne_zero.mpr hS
  have hf (l : ZMod p) : centeredFourier S l =
      (S.card : ℂ)⁻¹ * supportFourier S l - if l = 0 then 1 else 0 := by
    by_cases hl : l = 0
    · subst l
      simp [centeredFourier, supportFourier, hk]
    · simp [centeredFourier, hl]
  simp_rw [hf, sub_mul, sum_sub_distrib]
  have hzero : (∑ l : ZMod p, (if l = 0 then (1 : ℂ) else 0) *
      ZMod.stdAddChar (l * i) * ZMod.stdAddChar (-(l * j))) = 1 := by
    simp [ite_mul]
  rw [hzero, mul_sub, mul_one]
  have hterm (s : ZMod p) :
      (∑ l : ZMod p, ZMod.stdAddChar (l * s) * ZMod.stdAddChar (l * i) *
        ZMod.stdAddChar (-(l * j))) = if s = j - i then (p : ℂ) else 0 := by
    simp_rw [← AddChar.map_add_eq_mul, ← sub_eq_add_neg, ← mul_add, ← mul_sub]
    simp_rw [mul_comm _ (s + i - j)]
    rw [standardCharacter_sum]
    have heq : s + i - j = 0 ↔ s = j - i := by
      rw [sub_eq_zero, eq_sub_iff_add_eq]
    simp only [heq]
  have hs : (∑ x ∈ S, if x = j - i then (p : ℂ) else 0) =
      if j - i ∈ S then (p : ℂ) else 0 := by simp
  have hsum : (∑ l : ZMod p, (S.card : ℂ)⁻¹ * supportFourier S l *
      ZMod.stdAddChar (l * i) * ZMod.stdAddChar (-(l * j))) =
      (S.card : ℂ)⁻¹ * (if j - i ∈ S then (p : ℂ) else 0) := by
    simp only [supportFourier, mul_assoc]
    rw [← mul_sum]
    simp_rw [sum_mul, ← mul_assoc]
    rw [sum_comm]
    simp_rw [hterm]
    rw [hs]
  rw [hsum]
  simp only [centeredCirculant, Matrix.sub_apply, normalizedCirculant,
    Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply, smul_eq_mul, binaryCirculant]
  push_cast
  split <;> simp_all [mul_assoc, mul_comm, mul_left_comm]

variable {α β η : Type*} [Fintype α] [Fintype β] [Fintype η]

/-- A frequency assignment contributes to a pairing when paired labels sum to zero. -/
def PairFrequenciesCancel (e : α × Bool ≃ η) (l : η → ZMod p) : Prop :=
  ∀ a, l (e (a, false)) + l (e (a, true)) = 0

/-- A fixed-point-free involution is charted by the smaller point of each pair
and a Boolean choice of endpoint. -/
def pairingChart [LinearOrder η] (σ : Equiv.Perm η) (hs : Function.Involutive σ)
    (hn : ∀ i, σ i ≠ i) : {i // i < σ i} × Bool ≃ η where
  toFun ib := if ib.2 then σ ib.1 else ib.1
  invFun i := if hi : i < σ i then (⟨i, hi⟩, false) else
    (⟨σ i, by rw [hs]; exact lt_of_le_of_ne (le_of_not_gt hi) (hn i)⟩, true)
  left_inv := by
    rintro ⟨⟨i, hi⟩, b⟩
    cases b
    · simp [hi]
    · have h : ¬ σ i < σ (σ i) := by rw [hs]; exact not_lt_of_gt hi
      simpa [h] using hs i
  right_inv i := by
    by_cases hi : i < σ i <;> simp [hi, hs i]

omit [Fintype η] in
theorem pairingChart_opposite [LinearOrder η] (σ : Equiv.Perm η)
    (hs : Function.Involutive σ) (hn : ∀ i, σ i ≠ i)
    (a : {i // i < σ i}) (b : Bool) :
    pairingChart σ hs hn (a, !b) = σ (pairingChart σ hs hn (a, b)) := by
  cases b <;> simp [pairingChart, hs a.1]

/-- A function invariant under a pairing is uniquely determined by its value
on one endpoint of each pair. -/
def invariantLabelsEquiv {γ : Type*} (σ : Equiv.Perm η) (e : α × Bool ≃ η)
    (he : ∀ a b, e (a, !b) = σ (e (a, b))) :
    (α → γ) ≃ {x : η → γ // ∀ t, x (σ t) = x t} where
  toFun x := ⟨fun t => x (e.symm t).1, by
    intro t
    obtain ⟨⟨a, b⟩, rfl⟩ := e.surjective t
    change x (e.symm (σ (e (a, b)))).1 = x (e.symm (e (a, b))).1
    rw [← he, e.symm_apply_apply, e.symm_apply_apply]⟩
  invFun x a := x.1 (e (a, false))
  left_inv x := by funext a; simp
  right_inv x := by
    apply Subtype.ext
    funext t
    obtain ⟨⟨a, b⟩, rfl⟩ := e.surjective t
    change x.1 (e ((e.symm (e (a, b))).1, false)) = x.1 (e (a, b))
    rw [e.symm_apply_apply]
    cases b
    · rfl
    · exact ((x.2 (e (a, false))).symm).trans (congrArg x.1 (he a false).symm)

omit [NeZero p] [Fintype α] [Fintype η] in
/-- The endpoint cancellation condition can also be expressed directly in
terms of the underlying involution. -/
theorem pairFrequenciesCancel_iff (σ : Equiv.Perm η) (e : α × Bool ≃ η)
    (he : ∀ a b, e (a, !b) = σ (e (a, b))) (l : η → ZMod p) :
    PairFrequenciesCancel e l ↔ ∀ t, l (σ t) = -l t := by
  constructor
  · intro h t
    obtain ⟨⟨a, b⟩, rfl⟩ := e.surjective t
    rw [← he]
    have ha := h a
    cases b <;> simp only [Bool.not_false, Bool.not_true]
    · exact eq_neg_of_add_eq_zero_right ha
    · exact eq_neg_of_add_eq_zero_left ha
  · intro h a
    have ha := h (e (a, false))
    rw [← he] at ha
    change l (e (a, true)) = -l (e (a, false)) at ha
    rw [ha, add_neg_cancel]

private theorem prod_pair_character (e : α × Bool ≃ η)
    (l : η → ZMod p) (x : α → ZMod p) :
    (∏ t : η, ZMod.stdAddChar (l t * x (e.symm t).1)) =
      ∏ a : α, ZMod.stdAddChar ((l (e (a, false)) + l (e (a, true))) * x a) := by
  rw [← Equiv.prod_comp e, Fintype.prod_prod_type]
  apply prod_congr rfl
  intro a _
  rw [Fintype.prod_bool, add_mul, AddChar.map_add_eq_mul]
  simp [mul_comm]

/-- Pairwise character orthogonality for the independent labels of the blocks. -/
theorem sum_pair_characters [DecidableEq α] (e : α × Bool ≃ η) (l : η → ZMod p) :
    (∑ x : α → ZMod p, ∏ t : η,
      ZMod.stdAddChar (l t * x (e.symm t).1)) =
      if PairFrequenciesCancel e l then (p : ℂ) ^ Fintype.card α else 0 := by
  classical
  simp_rw [prod_pair_character]
  rw [← Fintype.prod_sum (fun a i =>
    ZMod.stdAddChar ((l (e (a, false)) + l (e (a, true))) * i))]
  simp_rw [standardCharacter_sum]
  by_cases h : PairFrequenciesCancel e l
  · have h' : ∀ a, l (e (a, false)) + l (e (a, true)) = 0 := h
    simp [h, h']
  · simp only [PairFrequenciesCancel, not_forall] at h
    obtain ⟨a, ha⟩ := h
    have hz : (∏ a' : α, if l (e (a', false)) + l (e (a', true)) = 0 then
        (p : ℂ) else 0) = 0 := by
      apply prod_eq_zero (mem_univ a)
      simp [ha]
    rw [hz, ite_eq_right]
    exact fun hc => ha (hc a)

/-- The double paired contraction is a sum over frequency assignments with
opposite labels on both sets of pairs. -/
theorem sum_paired_centeredCirculant [DecidableEq α] [DecidableEq β] [DecidableEq η]
    (S : Finset (ZMod p)) (hS : S.Nonempty)
    (e : α × Bool ≃ η) (f : β × Bool ≃ η) :
    (∑ x : α → ZMod p, ∑ y : β → ZMod p, ∏ t : η,
      (centeredCirculant S (x (e.symm t).1) (y (f.symm t).1) : ℂ)) =
      ∑ l : η → ZMod p, if PairFrequenciesCancel e l ∧ PairFrequenciesCancel f l then
        ∏ t : η, centeredFourier S (l t) else 0 := by
  let w (l : η → ZMod p) := ∏ t : η, centeredFourier S (l t)
  let a (l : η → ZMod p) (x : α → ZMod p) :=
    ∏ t : η, ZMod.stdAddChar (l t * x (e.symm t).1)
  let b (l : η → ZMod p) (y : β → ZMod p) :=
    ∏ t : η, ZMod.stdAddChar (-(l t) * y (f.symm t).1)
  have hprod (x : α → ZMod p) (y : β → ZMod p) :
      (∏ t : η, (centeredCirculant S (x (e.symm t).1) (y (f.symm t).1) : ℂ)) =
        (p : ℂ)⁻¹ ^ Fintype.card η * (∑ l : η → ZMod p, w l * a l x * b l y) := by
    simp_rw [centeredCirculant_fourier_entry S hS, ← neg_mul]
    rw [Finset.prod_mul_distrib, Finset.prod_const, card_univ, Fintype.prod_sum]
    simp_rw [Finset.prod_mul_distrib]
    rfl
  have hcomm : (∑ x : α → ZMod p, ∑ y : β → ZMod p, ∑ l : η → ZMod p,
      w l * a l x * b l y) = ∑ l : η → ZMod p, ∑ x : α → ZMod p,
        ∑ y : β → ZMod p, w l * a l x * b l y := by
    calc
      _ = ∑ x : α → ZMod p, ∑ l : η → ZMod p, ∑ y : β → ZMod p,
          w l * a l x * b l y := by
        apply sum_congr rfl
        exact fun _ _ => sum_comm
      _ = _ := sum_comm
  simp_rw [hprod, ← mul_sum]
  rw [hcomm, mul_sum]
  apply sum_congr rfl
  intro l _
  have ha := sum_pair_characters e l
  have hb := sum_pair_characters f (fun t => -l t)
  have hneg : PairFrequenciesCancel f (fun t => -l t) ↔ PairFrequenciesCancel f l := by
    simp only [PairFrequenciesCancel, ← neg_add, neg_eq_zero]
  rw [show (∑ x : α → ZMod p, ∑ y : β → ZMod p, w l * a l x * b l y) =
      w l * (∑ x : α → ZMod p, a l x) * (∑ y : β → ZMod p, b l y) by
    calc
      _ = ∑ x : α → ZMod p, w l * a l x * (∑ y : β → ZMod p, b l y) := by
        simp only [mul_sum]
      _ = _ := by rw [← sum_mul, ← mul_sum]]
  rw [show (∑ x : α → ZMod p, a l x) = _ from ha,
    show (∑ y : β → ZMod p, b l y) = _ from hb]
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have he : Fintype.card η = Fintype.card α * 2 := by
    simpa using (Fintype.card_congr e).symm
  have hf : Fintype.card η = Fintype.card β * 2 := by
    simpa using (Fintype.card_congr f).symm
  have hc : Fintype.card α + Fintype.card β = Fintype.card η := by omega
  by_cases h₁ : PairFrequenciesCancel e l <;> by_cases h₂ : PairFrequenciesCancel f l
  · rw [ite_eq_left h₁, ite_eq_left (hneg.mpr h₂), ite_eq_left ⟨h₁, h₂⟩]
    rw [show (p : ℂ)⁻¹ ^ Fintype.card η *
      (w l * (p : ℂ) ^ Fintype.card α * (p : ℂ) ^ Fintype.card β) =
      w l * ((p : ℂ)⁻¹ ^ Fintype.card η * (p : ℂ) ^
        (Fintype.card α + Fintype.card β)) by rw [pow_add]; ring]
    rw [hc, ← mul_pow, inv_mul_cancel₀ hp, one_pow, mul_one]
  · simp [h₁, h₂, hneg]
  · simp [h₁]
  · simp [h₁]

/-- For pairings, the rook contraction counts frequency assignments with
opposite labels across both matching permutations. -/
theorem rookContraction_pairing_fourier [LinearOrder η] (S : Finset (ZMod p))
    (hS : S.Nonempty) (σ τ : Equiv.Perm η)
    (hs : Function.Involutive σ) (ht : Function.Involutive τ)
    (hsn : ∀ i, σ i ≠ i) (htn : ∀ i, τ i ≠ i) :
    (rookContraction (centeredCirculant S) σ τ : ℂ) =
      ∑ l : η → ZMod p,
        if (∀ i, l (σ i) = -l i) ∧ (∀ i, l (τ i) = -l i) then
          ∏ i, centeredFourier S (l i) else 0 := by
  let e := pairingChart σ hs hsn
  let f := pairingChart τ ht htn
  let E := invariantLabelsEquiv σ e (pairingChart_opposite σ hs hsn) (γ := ZMod p)
  let F := invariantLabelsEquiv τ f (pairingChart_opposite τ ht htn) (γ := ZMod p)
  let Q := {v : (η → ZMod p) × (η → ZMod p) //
    (∀ t, v.1 (σ t) = v.1 t) ∧ (∀ t, v.2 (τ t) = v.2 t)}
  let G : (∀ a : {i // i < σ i}, ZMod p) × (∀ b : {i // i < τ i}, ZMod p) ≃ Q :=
    (E.prodCongr F).trans {
      toFun v := ⟨(v.1.1, v.2.1), v.1.2, v.2.2⟩
      invFun v := (⟨v.1.1, v.2.1⟩, ⟨v.1.2, v.2.2⟩)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let H (v : (η → ZMod p) × (η → ZMod p)) : ℂ :=
    if (∀ t, v.1 (σ t) = v.1 t) ∧ (∀ t, v.2 (τ t) = v.2 t) then
      ∏ t, (centeredCirculant S (v.1 t) (v.2 t) : ℂ) else 0
  unfold rookContraction
  push_cast
  have hc (x y : η → ZMod p) :
      (↑(if (∀ t, x (σ t) = x t) ∧ (∀ t, y (τ t) = y t) then
        ∏ t, centeredCirculant S (x t) (y t) else 0) : ℂ) = H (x, y) := by
    unfold H
    split <;> simp_all
  simp_rw [hc]
  rw [← Fintype.sum_prod_type H]
  unfold H
  rw [← sum_filter, ← sum_subtype_eq_sum_filter]
  have hU : Finset.subtype (fun v : (η → ZMod p) × (η → ZMod p) =>
      (∀ t, v.1 (σ t) = v.1 t) ∧ (∀ t, v.2 (τ t) = v.2 t)) univ =
      (univ : Finset Q) := by
    ext v
    simp
  rw [hU]
  rw [← G.sum_comp, Fintype.sum_prod_type]
  change (∑ x : {i // i < σ i} → ZMod p, ∑ y : {i // i < τ i} → ZMod p, ∏ t : η,
    (centeredCirculant S (x (e.symm t).1) (y (f.symm t).1) : ℂ)) = _
  refine (sum_paired_centeredCirculant S hS e f).trans ?_
  simp only [pairFrequenciesCancel_iff σ e (pairingChart_opposite σ hs hsn),
    pairFrequenciesCancel_iff τ f (pairingChart_opposite τ ht htn)]

/-- The two possible signs of a nonzero frequency are paired by negation. -/
def negateFrequency : Equiv.Perm {l : ZMod p // l ≠ 0} :=
  (Equiv.neg (ZMod p)).subtypeEquiv fun l => by simp

@[instance_reducible] private def frequencyOrder : LinearOrder {l : ZMod p // l ≠ 0} :=
  LinearOrder.lift' (fun l => l.1.val) fun _ _ h =>
    Subtype.ext (ZMod.val_injective p h)

/-- One representative for each opposite pair of nonzero frequencies. -/
def FrequencyPairs (p : ℕ) := {l : {l : ZMod p // l ≠ 0} // l.1.val < (-l.1).val}

instance : Fintype (FrequencyPairs p) := inferInstanceAs (Fintype (Subtype _))

omit [NeZero p] in
private theorem negateFrequency_involutive : Function.Involutive (negateFrequency (p := p)) := by
  intro l
  apply Subtype.ext
  exact neg_neg l.1

omit [NeZero p] in
private theorem negateFrequency_ne_self [Fact p.Prime] (hp : 2 < p)
    (l : {l : ZMod p // l ≠ 0}) : negateFrequency l ≠ l := by
  intro h
  have hz : (-l.1 : ZMod p) = l.1 := congrArg Subtype.val h
  have hm : (2 : ZMod p) * l.1 = 0 := by
    rw [two_mul]
    exact (congrArg (fun u => u + l.1) hz.symm).trans (neg_add_cancel _)
  have h2 : (2 : ZMod p) ≠ 0 := by
    rw [← Nat.cast_ofNat, Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => (not_le_of_gt hp) (Nat.le_of_dvd (by decide) h)
  exact l.2 ((mul_eq_zero.mp hm).resolve_left h2)

/-- Signed frequency representatives parametrizing all nonzero frequencies. -/
def signedFrequencyEquiv [Fact p.Prime] (hp : 2 < p) :
    FrequencyPairs p × Bool ≃ {l : ZMod p // l ≠ 0} := by
  letI := frequencyOrder (p := p)
  exact pairingChart negateFrequency negateFrequency_involutive (negateFrequency_ne_self hp)

@[simp] theorem signedFrequencyEquiv_false [Fact p.Prime] (hp : 2 < p) (c : FrequencyPairs p) :
    signedFrequencyEquiv hp (c, false) = c.1 := rfl

theorem signedFrequencyEquiv_true [Fact p.Prime] (hp : 2 < p) (c : FrequencyPairs p) (b : Bool) :
    (signedFrequencyEquiv hp (c, !b)).1 = -(signedFrequencyEquiv hp (c, b)).1 := by
  exact congrArg Subtype.val
    (@pairingChart_opposite _ (frequencyOrder (p := p)) _ _ (negateFrequency_ne_self hp) c b)

end

end NemethSeberryShu
