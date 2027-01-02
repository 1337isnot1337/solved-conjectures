import Conjectures.RelayInitialSlope.Linear
import Conjectures.RelayInitialSlope.Slope

/-!
# The block inequality (7)

The one-coordinate comparison, applied at a random time with the auxiliary made of the report, the
relay past and the destination future, telescopes to a bound for the cost of any block report.
-/

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace RelayInitialSlope

variable {X Y Z 𝒥 κ : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype 𝒥] [Fintype κ]
  {W : X → Y → ℝ} {V : X → Z → ℝ} {T : Y → Z → ℝ} {Ps : X → ℝ} {n : ℕ} {P : (Fin n → X) → ℝ}

section coordinates
variable (hW : IsChannel W) (hV : IsChannel V) (hn : 0 < n) (hP : IsLaw P) (J : (Fin n → Z) → 𝒥)

/-- The input at time `i` of a block. -/
def bX (i : Fin n) (ω : (Fin n → X) × (Fin n → Y) × (Fin n → Z)) : X := ω.1 i
/-- The direct output at time `i` of a block. -/
def bY (i : Fin n) (ω : (Fin n → X) × (Fin n → Y) × (Fin n → Z)) : Y := ω.2.1 i
/-- The relay output at time `i` of a block. -/
def bZ (i : Fin n) (ω : (Fin n → X) × (Fin n → Y) × (Fin n → Z)) : Z := ω.2.2 i
/-- The report of a block. -/
def bJ (J : (Fin n → Z) → 𝒥) (ω : (Fin n → X) × (Fin n → Y) × (Fin n → Z)) : 𝒥 := J ω.2.2

include hW hV

omit hW hV in
lemma push_timed {Ω α : Type*} [Fintype Ω] (p : Ω → ℝ) (g : Fin n × Ω → α) (b : α) :
    push (timed n p) g b = (∑ i, push p (fun ω => g (i, ω)) b) / n := by
  unfold push timed
  rw [Fintype.sum_prod_type, sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_div]
  exact sum_congr rfl fun ω _ => by split_ifs <;> simp

/-- One coordinate of the block experiment given the whole input. -/
lemma blk_coord (x : Fin n → X) (i : Fin n) (y₀ : Y) (z₀ : Z) :
    ∑ y, ∑ z, (if y i = y₀ ∧ z i = z₀ then blk W x y * blk V x z else 0) = W (x i) y₀ * V (x i) z₀ := by
  have e : ∀ y z, (if y i = y₀ ∧ z i = z₀ then blk W x y * blk V x z else 0) =
      (piLaw (fun j => W (x j)) y * if y i = y₀ then 1 else 0) *
        (piLaw (fun j => V (x j)) z * if z i = z₀ then 1 else 0) := fun y z => by
    by_cases h1 : y i = y₀ <;> by_cases h2 : z i = z₀ <;> simp [h1, h2, piLaw, blk]
  simp only [e, ← mul_sum, ← sum_mul]
  rw [piLaw_one (fun j => hW (x j)) i fun a => if a = y₀ then 1 else 0,
    piLaw_one (fun j => hV (x j)) i fun a => if a = z₀ then 1 else 0]
  simp

include hn hP

lemma block_letter : Letter W V (timed n (triLaw P (blk W) (blk V))) (at_ bX) (at_ bY) (at_ bZ)
      (taux (bJ J) bY bZ) ∧
    n * Hc (timed n (triLaw P (blk W) (blk V))) (at_ bY) (at_ bX) =
      Hc (triLaw P (blk W) (blk V)) (all bY) Prod.fst ∧
    n * Hc (timed n (triLaw P (blk W) (blk V))) (at_ bZ) (at_ bX) =
      Hc (triLaw P (blk W) (blk V)) (all bZ) Prod.fst := by
  have bW := blk_isChannel (ι := Fin n) hW
  have bV := blk_isChannel (ι := Fin n) hV
  set p := triLaw P (blk W) (blk V) with hpd
  have hp : IsLaw p := triLaw_isLaw hP bW bV
  have ht := timed_isLaw hp hn
  have hn' : (n : ℝ) ≠ 0 := by positivity
  let a : Fin n → (Fin n → X) × (Fin n → Y) × (Fin n → Z) → Unit := fun _ _ => ()
  have hj : HasChannel (prim W V) (timed n p) (at_ bX) (at_ a) (at_ bY) (at_ bZ) := by
    intro x₀ _ y₀ z₀
    rw [push_timed, push_timed, div_mul_eq_mul_div, sum_mul]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    unfold push
    simp only [Fintype.sum_prod_type, hpd, triLaw, at_, bX, bY, bZ, pr_apply, Prod.mk.injEq, a]
    rw [sum_mul]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : x i = x₀
    · simp only [hx, true_and, ite_true, ← mul_sum, (bV x).sum_one, mul_one, (bW x).sum_one]
      have := blk_coord hW hV x i y₀ z₀
      rw [hx] at this
      rw [prim, ← this, mul_sum]
      refine sum_congr rfl fun y _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun z _ => by split_ifs <;> simp
    · simp [hx]
  have L0 : Letter W V (timed n p) (at_ bX) (at_ bY) (at_ bZ) fun _ => () := by
    refine Letter.ofChannel hW hV (a := at_ a) ht hj ?_
    unfold Lq MIc Hc
    have e1 : H (timed n p) ((fun _ => ()) ⋈ at_ bX ⋈ at_ a ⋈ at_ bZ) =
        H (timed n p) (at_ bX ⋈ at_ a ⋈ at_ bZ) := by hc
    have e2 : H (timed n p) ((fun _ => ()) ⋈ at_ bY ⋈ at_ bX ⋈ at_ a ⋈ at_ bZ) =
        H (timed n p) (at_ bY ⋈ at_ bX ⋈ at_ a ⋈ at_ bZ) := by hc
    rw [e1, e2]; ring
  have B := tri_letter bW bV hP fun z => z
  have sY : n * Hc (timed n p) (at_ bY) (at_ bX) = Hc p (all bY) Prod.fst := by
    have h1 := B.y_given bW bV
    change Hc p (all bY) Prod.fst = _ at h1
    rw [h1, L0.y_given hW hV, sum_timed, mul_neg, mul_div_cancel₀ _ hn', sum_comm]
    congr 1
    refine sum_congr rfl fun ω _ => ?_
    rcases (hp.nonneg ω).eq_or_lt with h0 | h0
    · have h3 : p ω = 0 := h0.symm
      simp only [hpd ▸ h3, h3, zero_mul, sum_const_zero]
    · have h2 := (B.pos h0).1
      rw [← mul_sum]; unfold blk
      rw [Real.logb_prod _ _ fun i hi => prod_ne_zero_iff.1 h2 i hi]; rfl
  have sZ : n * Hc (timed n p) (at_ bZ) (at_ bX) = Hc p (all bZ) Prod.fst := by
    have h1 := B.z_given bW bV
    change Hc p (all bZ) Prod.fst = _ at h1
    rw [h1, L0.z_given hW hV, sum_timed, mul_neg, mul_div_cancel₀ _ hn', sum_comm]
    congr 1
    refine sum_congr rfl fun ω _ => ?_
    rcases (hp.nonneg ω).eq_or_lt with h0 | h0
    · have h3 : p ω = 0 := h0.symm
      simp only [hpd ▸ h3, h3, zero_mul, sum_const_zero]
    · have h2 := (B.pos h0).2
      rw [← mul_sum]; unfold blk
      rw [Real.logb_prod _ _ fun i hi => prod_ne_zero_iff.1 h2 i hi]; rfl
  refine ⟨⟨ht, L0.joint, le_antisymm (Hc_anti ht _ fun _ _ e => (Prod.ext_iff.1 e).1) ?_⟩, sY, sZ⟩
  have h2 := exp_b2 (msg := Prod.fst) (Xs := bX) (As := a) (Ys := bY) (Zs := bZ) (Js := bJ J) hp hn
    (fun i _ _ h => congrFun h i) (fun _ _ _ _ => rfl) fun _ _ h => congrArg J h
  have h3 : Hc p (all bY) (all bZ ⋈ Prod.fst) = Hc p (all bY) Prod.fst := by
    have h4 : Hc p (all bY) (Prod.fst ⋈ all bZ ⋈ all bZ) = Hc p (all bY) Prod.fst := B.markov
    rw [← h4]; unfold Hc
    have e1 : H p (all bY ⋈ all bZ ⋈ Prod.fst) = H p (all bY ⋈ Prod.fst ⋈ all bZ ⋈ all bZ) := by hc
    have e2 : H p (all bZ ⋈ Prod.fst) = H p (Prod.fst ⋈ all bZ ⋈ all bZ) := by hc
    rw [e1, e2]
  rw [h3, ← sY] at h2
  have h5 := le_of_mul_le_mul_left h2 (by positivity)
  refine h5.trans_eq ?_
  unfold Hc
  have e1 : H (timed n p) (at_ bY ⋈ at_ bX ⋈ at_ a ⋈ at_ bZ ⋈ taux (bJ J) bY bZ) =
      H (timed n p) (at_ bY ⋈ at_ bX ⋈ at_ bZ ⋈ taux (bJ J) bY bZ) := by hc
  have e2 : H (timed n p) (at_ bX ⋈ at_ a ⋈ at_ bZ ⋈ taux (bJ J) bY bZ) =
      H (timed n p) (at_ bX ⋈ at_ bZ ⋈ taux (bJ J) bY bZ) := by hc
  rw [e1, e2]

variable (hT : DegradedBy W V T) (hPs : CapacityAchieving W Ps) {cl : X → κ} {L : ℝ}
include hT hPs

/-- **The block inequality (7).** The cost of a block report is at most the loss of the input law plus
`L` times its noise. -/
theorem block_converse (hc : Compares W V Ps cl L) (L0 : 0 ≤ L) {cY : Y → κ} {cZ : Z → κ}
    (hY : ∀ x y, W x y ≠ 0 → cY y = cl x) (hZ : ∀ x z, V x z ≠ 0 → cZ z = cl x) :
    reportCost P (blk W) (blk V) J ≤
      n * mutInfo Ps W - mutInfo P (blk W) + L * reportNoise P (blk W) (blk V) J := by
  have bW := blk_isChannel (ι := Fin n) hW
  have bV := blk_isChannel (ι := Fin n) hV
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨hl, sY, sZ⟩ := block_letter hW hV hn hP J
  have B := (tri_letter bW bV hP J).mutInfo_eq bW bV
  rw [push_tri_fst bW bV] at B
  rw [← B]
  unfold reportCost reportNoise
  set p := triLaw P (blk W) (blk V) with hpd
  have hp : IsLaw p := triLaw_isLaw hP bW bV
  have ht := timed_isLaw hp hn
  let a : Fin n → (Fin n → X) × (Fin n → Y) × (Fin n → Z) → Unit := fun _ _ => ()
  have h1 := mul_le_mul_of_nonneg_left (hl.dq_le hW hV hT hPs hc L0 hY hZ) n0.le
  have h2 := block_le_H hp hn bZ
  have h3 := exp_tele (As := a) (Ys := bY) (Zs := bZ) (Js := bJ J) hp hn fun _ _ _ _ _ => rfl
  have h4 := exp_b3 (msg := Prod.fst) (Xs := bX) (As := a) (Ys := bY) (Zs := bZ) (Js := bJ J) hp hn
    (fun i _ _ h => congrFun h i) fun _ _ _ _ => rfl
  have h5 : Hc (timed n p) (at_ bZ) (at_ bX ⋈ at_ a ⋈ at_ bY ⋈ taux (bJ J) bY bZ) ≤
      Hc (timed n p) (at_ bZ) (taux (bJ J) bY bZ ⋈ at_ bX) := Hc_anti ht _ fun _ _ e => by
    simp only [pr_apply, Prod.mk.injEq] at e ⊢; tauto
  have h6 := mul_le_mul_of_nonneg_left h5 n0.le
  have C := (tri_letter bW bV hP fun z => z)
  have h7 : Hc p (all bZ) (all bY ⋈ Prod.fst) = Hc p (all bZ) Prod.fst := by
    have h8 : Hc p (all bY) (Prod.fst ⋈ all bZ ⋈ all bZ) = Hc p (all bY) Prod.fst := C.markov
    unfold Hc at h8 ⊢
    have e1 : H p (all bY ⋈ Prod.fst ⋈ all bZ ⋈ all bZ) = H p (all bZ ⋈ all bY ⋈ Prod.fst) := by hc
    have e2 : H p (Prod.fst ⋈ all bZ ⋈ all bZ) = H p (all bZ ⋈ Prod.fst) := by hc
    rw [e1, e2] at h8; linarith
  have h8 : Hc p (bJ J) (all bY ⋈ Prod.fst) ≤ Hc p (bJ J) Prod.fst :=
    Hc_anti hp _ fun _ _ e => (Prod.ext_iff.1 e).2
  have h9 : n * MIc (timed n p) (taux (bJ J) bY bZ) (at_ bZ) (at_ bX) ≤ Hc p (bJ J) Prod.fst := by
    have e0 : MIc (timed n p) (taux (bJ J) bY bZ) (at_ bZ) (at_ bX) =
        Hc (timed n p) (at_ bZ) (at_ bX) -
          Hc (timed n p) (at_ bZ) (taux (bJ J) bY bZ ⋈ at_ bX) := by
      unfold MIc Hc
      have e1 : H (timed n p) (taux (bJ J) bY bZ ⋈ at_ bZ ⋈ at_ bX) =
          H (timed n p) (at_ bZ ⋈ taux (bJ J) bY bZ ⋈ at_ bX) := by hc
      rw [e1]; ring
    rw [e0, mul_sub, sZ]
    have e1 : Hc p (all bZ) (Prod.fst ⋈ all bY ⋈ bJ J) + Hc p (bJ J) (all bY ⋈ Prod.fst) =
        Hc p (all bZ) (all bY ⋈ Prod.fst) := by
      unfold Hc
      have e2 : H p (all bZ ⋈ Prod.fst ⋈ all bY ⋈ bJ J) = H p (all bZ ⋈ all bY ⋈ Prod.fst) :=
        H_congr _ fun ω ω' => by
          simp only [pr_apply, Prod.mk.injEq]
          exact ⟨by tauto, fun h => ⟨h.1, h.2.2, h.2.1, congrArg J h.1⟩⟩
      have e3 : H p (Prod.fst ⋈ all bY ⋈ bJ J) = H p (bJ J ⋈ all bY ⋈ Prod.fst) := by hc
      rw [e2, e3]; ring
    linarith
  have h10 := mul_le_mul_of_nonneg_left h9 L0
  have e1 : H p (all bZ ⋈ bJ J) = H p (all bZ) := H_congr _ fun ω ω' => by
    simp only [pr_apply, Prod.mk.injEq]
    exact ⟨fun h => h.1, fun h => ⟨h, congrArg J h⟩⟩
  have e2 : Hc p (fun ω => J ω.2.2) (fun ω => ω.2.1) = H p (all bY ⋈ bJ J) - H p (all bY) := by
    unfold Hc
    have : H p ((fun ω => J ω.2.2) ⋈ fun ω => ω.2.1) = H p (all bY ⋈ bJ J) := H_congr _ fun ω ω' => by
      simp only [pr_apply, Prod.mk.injEq]
      exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
    rw [this]; rfl
  have e3 : Hc (timed n p) (at_ bZ) (taux (bJ J) bY bZ ⋈ at_ a) -
      Hc (timed n p) (at_ bY) (taux (bJ J) bY bZ ⋈ at_ a) =
      H (timed n p) (at_ bZ) - H (timed n p) (at_ bY) -
        dq (timed n p) (at_ bY) (at_ bZ) (taux (bJ J) bY bZ) := by
    unfold dq MI Hc
    have i1 : H (timed n p) (at_ bZ ⋈ taux (bJ J) bY bZ ⋈ at_ a) =
        H (timed n p) (taux (bJ J) bY bZ ⋈ at_ bZ) := by hc
    have i2 : H (timed n p) (at_ bY ⋈ taux (bJ J) bY bZ ⋈ at_ a) =
        H (timed n p) (taux (bJ J) bY bZ ⋈ at_ bY) := by hc
    rw [i1, i2]; ring
  have e4 : MI (timed n p) (at_ bX) (at_ bY) = H (timed n p) (at_ bY) -
      Hc (timed n p) (at_ bY) (at_ bX) := by
    unfold MI Hc
    have : H (timed n p) (at_ bX ⋈ at_ bY) = H (timed n p) (at_ bY ⋈ at_ bX) := by hc
    rw [this]; ring
  have e5 : MI p Prod.fst (fun ω => ω.2.1) = H p (all bY) - Hc p (all bY) Prod.fst := by
    change MI p Prod.fst (all bY) = _
    unfold MI Hc
    have : H p (Prod.fst ⋈ all bY) = H p (all bY ⋈ Prod.fst) := by hc
    rw [this]; ring
  rw [e1, e3] at h3
  rw [e4] at h1
  rw [e2, e5]
  change _ ≤ _ - _ + L * Hc p (bJ J) Prod.fst
  linarith

end coordinates

/-- **The strict block converse.** When the test fails, some `s < 1` bounds the gain of every block
report by `s` times its cost. -/
theorem exists_block_converse [Nonempty X] (hW : IsChannel W) (hV : IsChannel V) (hT : DegradedBy W V T)
    (hPs : CapacityAchieving W Ps) (ht : ¬ UnitSlopeTest W V Ps) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ (n : ℕ) (P : (Fin n → X) → ℝ) (𝒥 : Type) (_ : Fintype 𝒥) (J : (Fin n → Z) → 𝒥),
      0 < n → IsLaw P →
      reportCost P (blk W) (blk V) J ≤
        n * mutInfo Ps W - mutInfo P (blk W) + L * reportNoise P (blk W) (blk V) J ∧
      reportInfo P (blk W) (blk V) J - n * mutInfo Ps W ≤
        (1 - 1 / L) * reportCost P (blk W) (blk V) J := by
  obtain ⟨L, cl, cY, cZ, L1, hc, hY, hZ⟩ := exists_compares hW hV hT hPs ht
  refine ⟨L, L1, fun n P 𝒥 _ J hn hP => ?_⟩
  have h1 := block_converse hW hV hn hP J hT hPs hc (by linarith) hY hZ
  refine ⟨h1, ?_⟩
  have L0 : 0 < L := by linarith
  have h2 := reportInfo_eq (blk_isChannel (ι := Fin n) hW) (blk_isChannel (ι := Fin n) hV) hP J
  have h3 : 0 ≤ n * mutInfo Ps W - mutInfo P (blk W) := by
    rw [block_loss hW hPs hP]
    have bW := blk_isChannel (ι := Fin n) hW
    refine add_nonneg (dv_nonneg (out_isLaw hP bW) (piLaw_isLaw fun _ => out_isLaw hPs.1 hW)
      fun y hy => ?_) (sum_nonneg fun x _ => mul_nonneg (hP.nonneg x)
        (sum_nonneg fun i _ => gapAt_nonneg hW hPs _))
    obtain ⟨x, -, hx⟩ := exists_ne_zero_of_sum_ne_zero hy.ne'
    exact prod_pos fun i _ => out_pos_of_row hW hPs
      (prod_ne_zero_iff.1 (right_ne_zero_of_mul hx) i (mem_univ i))
  have h4 : 1 / L * reportCost P (blk W) (blk V) J ≤
      n * mutInfo Ps W - mutInfo P (blk W) + reportNoise P (blk W) (blk V) J := by
    rw [one_div, inv_mul_le_iff₀ L0]
    have := mul_le_mul_of_nonneg_right L1 h3
    linarith
  rw [h2, sub_mul, one_mul]
  linarith

end RelayInitialSlope
