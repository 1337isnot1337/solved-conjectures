module

public import Conjectures.MajorityTournament.Dynamic
public import Conjectures.MajorityTournament.LaneProof
public import Conjectures.MajorityTournament.Budget

/-!
# Envelopes for incomplete profiles

An external win outside the 28 weighted triples can increase the degree
and the statistic. The early table already decreases in the statistic.
After adding the degree-dependent transfer, take a maximum over all larger
possible numbers of wins. The final row covers 81 or more external wins,
by which point every transfer is constant.
-/

@[expose] public section

namespace MajorityTournament.Charge
open Lane Finset

variable {W : ℕ → ℕ → ℕ} {T : ℕ → ℕ → ℕ → ℕ}
variable {x c g q q' t n a v i : ℕ} {tie : Bool}

private theorem early_tidy (hc : c ≤ 2) (hg : g ≤ 81) :
    tidy (early c g) 136 = true :=
  all_ok (Bool.and_eq_true_iff.mp (all_ok safe_tables c (by omega))).2 g (by omega)

private theorem early_bound (hc : c ≤ 2) (hg : g ≤ 81) :
    bound 136 (early c g) 2000000 := by
  obtain ⟨lt,h⟩ := Bool.and_eq_true_iff.mp (early_tidy hc hg)
  exact ⟨of_decide_eq_true lt,
    fun j hj => of_decide_eq_true (Bool.and_eq_true_iff.mp (all_ok h j hj)).1⟩

private theorem early_anti (hc : c ≤ 2) (hg : g ≤ 81) (h : q ≤ q') (hq : q' < 136) :
    digit (early c g) q' ≤ digit (early c g) q := by
  induction q' with
  | zero => rw [show q = 0 by omega]
  | succ k ih =>
    by_cases e : q = k+1
    · rw [e]
    have r := all_ok (Bool.and_eq_true_iff.mp (early_tidy hc hg)).2 k (by omega)
    exact le_trans (of_decide_eq_true (Bool.and_eq_true_iff.mp r).2) (ih (by omega) (by omega))

private theorem offset_lt (hw : WeightsOK W T) (hx : x < 84) (d : ℕ) (b : Bool) :
    offsetCharge T x d b < 2000000 := by
  have a := hw.limit (x+1) (by omega) 1 (by simp) (min d 43) (by omega)
  have z := hw.limit (x+2) (by omega) 2 (by simp) (min d 43) (by omega)
  unfold offsetCharge credits
  omega

private theorem cons_eq (v a : ℕ) : cons v a = v + a * modulus 136 := by
  have aux (k : ℕ) : a <<< k = a * (1 <<< k) := by
    rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq,Nat.one_mul]
  exact congrArg (v + ·) (aux (32*136))

private theorem cons_parts (a : ℕ) (hv : v < modulus 136) :
    drop (cons v a) 136 = a ∧ lower (cons v a) 136 = v := by
  rw [drop_eq, lower]
  apply (Nat.div_mod_unique (modulus_pos 136)).mpr
  exact ⟨by rw [cons_eq,Nat.mul_comm a],hv⟩

private theorem cons_lo (a : ℕ) (hv : v < modulus 136) (hi : i < 136) :
    digit (cons v a) i = digit v i := by
  rw [← lower_digit _ hi, (cons_parts a hv).2]

private theorem cons_hi (a : ℕ) (hv : v < modulus 136) (hi : 136 ≤ i) :
    digit (cons v a) i = digit a (i-136) := by
  have h := drop_digit (cons v a) 136 (i-136)
  rw [(cons_parts a hv).1,Nat.add_sub_of_le hi] at h
  exact h.symm

private theorem cons_bound (hv : bound 136 v 4000000) (ha : bound n a 4000000) :
    bound (n+136) (cons v a) 4000000 := by
  constructor
  · have e : modulus (n+136) = modulus n * modulus 136 := by
      rw [modulus_eq, modulus_eq, modulus_eq, Nat.pow_add]
    rw [e,cons_eq]
    apply lt_of_lt_of_le _ (Nat.mul_le_mul_right _ ha.1)
    rw [Nat.succ_mul]
    have := hv.1
    omega
  intro j hj
  by_cases h : j < 136
  · rw [cons_lo _ hv.1 h]
    exact hv.2 _ h
  rw [cons_hi _ hv.1 (by omega)]
  exact ha.2 _ (by omega)

private theorem lower136 (ha : bound n a 4000000) : bound 136 (lower a 136) 4000000 := by
  refine ⟨Nat.mod_lt _ (modulus_pos 136),?_⟩
  intro j hj
  rw [lower_digit _ hj]
  by_cases h : j < n
  · exact ha.2 j h
  rw [no_high_digit ha.1 (by omega : n ≤ j)]
  decide

private theorem adjusted (hw : WeightsOK W T) (hx : x < 84) (hc : c ≤ 2)
    (hg : g ≤ 81) (b : Bool) :
    bound 136 (early c g + rep 136 (offsetCharge T x (g+c) b)) 4000000 :=
  add_bound (early_bound hc hg) (rep_bound _ (offset_lt hw hx _ b) (by decide)) (by decide)

theorem stack_bound (hw : WeightsOK W T) (hx : x < 84) (hc : c ≤ 2)
    (tie : Bool) (t : ℕ) : bound (136*t) (stack T x c tie t) 4000000 := by
  induction t with
  | zero => exact zero_bound 0 (by decide)
  | succ t ih =>
    rw [stack, Nat.mul_succ]
    exact cons_bound (vmax_bound (adjusted hw hx hc (by omega) tie)
      (lower136 ih) (by decide)) ih

private theorem stack_at (hw : WeightsOK W T) (hx : x < 84) (hc : c ≤ 2)
    (ht : t ≤ 82) (hi : i < t) (hgi : 82-t+i ≤ g) (hg : g ≤ 81) (hq : q < 136) :
    digit (early c g) q + offsetCharge T x (g+c) tie ≤
      digit (stack T x c tie t) (ix i q) := by
  induction t generalizing i with
  | zero => omega
  | succ t ih =>
    have hv := adjusted hw hx hc (by omega : 81-t ≤ 81) tie
    have ha := lower136 (stack_bound hw hx hc tie t)
    have hb := vmax_bound hv ha (by decide)
    rw [stack]
    cases i with
    | zero =>
      rw [show ix 0 q = q by simp [ix], cons_lo _ hb.1 hq, vmax_digit hv ha (by decide) hq]
      by_cases e : g = 81-t
      · apply le_trans _ (le_max_left _ _)
        rw [e, add_digit (early_bound hc (by omega : 81-t ≤ 81))
            (rep_bound _ (offset_lt hw hx _ tie) (by decide)) (by decide) hq,
          rep_digit (lt_trans (offset_lt hw hx _ tie) (by decide)) hq]
      · apply le_trans _ (le_max_right _ _)
        rw [lower_digit _ hq]
        have h := ih (i := 0) (by omega) (by omega) (by omega)
        simpa only [ix,Nat.mul_zero,Nat.zero_add] using h
    | succ i =>
      rw [cons_hi _ hb.1 (by unfold ix; omega : 136 ≤ ix (i+1) q),
        show ix (i+1) q - 136 = ix i q by unfold ix; omega]
      exact ih (by omega) (by omega) (by omega)

theorem stack_cost {m : ℕ} {G : ℕ → ℕ → Prop}
    (hw : WeightsOK W T) (hx : x < 84) (hm : x < 3*m)
    (hc : internal G x ≤ 2) (hg : g ≤ 81) (hq : q ≤ 135)
    (hg' : g ≤ deg (range (3*m)) G x - internal G x)
    (hq' : q ≤ 2*freq m G x 2 + 5*freq m G x 3) (b : Bool) :
    earlyCost m G x + offsetCharge T x (deg (range (3*m)) G x) b ≤
      digit (stack T x (internal G x) b 82) (ix g q) := by
  let d := deg (range (3*m)) G x
  let e := min (d - internal G x) 81
  have h : internal G x ≤ d := by
    unfold internal d
    rw [degree_freq G hm]
    omega
  have he : min (e + internal G x) 43 = min d 43 := by unfold e; omega
  have hs : offsetCharge T x d b = offsetCharge T x (e + internal G x) b := by
    unfold offsetCharge credits debits
    rw [he]
  have hge : g ≤ e := le_min hg' hg
  have hqf : q ≤ min (2 * freq m G x 2 + 5 * freq m G x 3) 135 := le_min hq' hq
  have he' : e ≤ 81 := min_le_right _ _
  apply le_trans _ (stack_at hw hx hc (t := 82) (i := g) (g := e)
    (by decide) (by omega) (by omega) he' (by omega))
  rw [hs]
  exact Nat.add_le_add_right (early_anti hc he' hqf (by omega)) _

end MajorityTournament.Charge
