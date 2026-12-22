import Conjectures.CliqueFreePackingSharpMultiplier

/-! Replace a failed multiplier by one. At high load all surviving
multipliers are at most one, so use one deterministically. This keeps
the draws independent and avoids conditioning on simultaneous success. -/

namespace CliqueFreePacking.Sharp.Dyadic
open Finset Drift
noncomputable section

variable {α β L U ε R p h : ℝ} {m : ℕ}

def capped (L R h : ℝ) (m : ℕ) (s : State m) :=
  if h*L ≤ R ∧ h*mult L m s ≤ R then mult L m s else 1

theorem dominates (a : Cutoff α L U ε m) (hh : 0 ≤ h)
    (s : State m) (ht : h*mult L m s ≤ R) : mult L m s ≤ capped L R h m s := by
  unfold capped
  split
  · exact le_rfl
  next hn =>
    have hl := zero_lt_one.trans_le a.low
    cases s with
    | none => exact le_rfl
    | some i =>
      cases i with
      | none => exact zero_le_one
      | some j =>
        have he : L ≤ mult L m (some (some j)) := by
          change L ≤ amount L m j
          linarith only [hl,(amount_bounds hl m j).1]
        exact (hn ⟨(mul_le_mul_of_nonneg_left he hh).trans ht,ht⟩).elim

theorem capped_mean (a : Cutoff α L U ε m) (hb : 0 ≤ β) (hs : β ≤ 1)
    (h0 : 0 ≤ h) (hh : h ≤ R) :
    mean (mix α β L m) (capped L R h m) ≤ 1 := by
  by_cases hl : h*L ≤ R
  · apply le_trans _ (first a β).le
    unfold mean
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (mix_nn a hb hs i)
    unfold capped
    split
    · exact le_rfl
    next hc =>
      by_contra! ht
      exact hc ⟨hl,(mul_le_of_le_one_right h0 ht.le).trans hh⟩
  simp only [capped,hl,false_and,ite_false,mean,mul_one,mix_sum,le_refl]

private theorem capped_distance (a : Cutoff α L U ε m) (hb : 0 ≤ β) (h : ℝ) :
    mean (mix α β L m) (fun s => (capped L R h m s - 1)^2) ≤
      β * (1+survive α L R m h) := by
  rw [mix_eq]
  have ht : capped L R h m none = 1 := by simp [capped,mult]
  rw [ht,sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add]
  refine mul_le_mul_of_nonneg_left ?_ hb
  rw [← second_eq a]
  conv_rhs => lhs; rw [← prob_sum α L m]
  unfold mean
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have hv := (value_bounds a i).1
  have ht' : 0 ≤ value L m i^2 * gate R h (value L m i) := by
    unfold gate
    split <;> positivity
  have hw : (capped L R h m (some i) - 1)^2 ≤
      1 + value L m i^2 * gate R h (value L m i) := by
    unfold capped
    split
    next he =>
      change h*L ≤ R ∧ h*value L m i ≤ R at he
      simp only [mult,gate,he.2,ite_true,mul_one]
      linarith
    simp only [sub_self,zero_pow (by decide : 2 ≠ 0)]
    linarith
  simpa only [mul_add,mul_one,mul_assoc] using mul_le_mul_of_nonneg_left hw (prob_nn a i)

private theorem cap_budget (a : Cutoff α L U ε m) (hr : 0 < R)
    (h0 : 0 ≤ h) (hl : h*L ≤ R) :
    h*(1+survive α L R m h) ≤ 10*R*(α*psi α L R m h+ε) := by
  have hL := zero_lt_one.trans_le a.low
  obtain ⟨hu,hv⟩ := (estimates a.alpha a.small hL h0 hr m).2 hl
  have ha := a.alpha
  have he : 0 ≤ ε := (pow_nonneg (by linarith only [a.small] : 0 ≤ 1-α/4) m).trans a.atom
  have hp := (psi_bounds a.alpha a.small L R m h).1
  have hh : h ≤ α*(R*(psi α L R m h+ε)) := by
    have hi : 1 ≤ α*L := (div_le_iff₀ hL).mp a.reciprocal
    calc
      _ ≤ α*(h*L) := by linarith only [mul_le_mul_of_nonneg_left hi h0]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hu.trans (by gcongr; exact a.atom)) ha.le
  linarith only [hh,hv,mul_le_mul_of_nonneg_left a.atom hr.le,
    mul_le_mul_of_nonneg_right a.small.le (mul_nonneg hr.le he),mul_nonneg hr.le he,
    mul_nonneg hr.le (mul_nonneg ha.le hp),mul_nonneg h0 (mul_nonneg ha.le hL.le)]

theorem spread (a : Cutoff α L U ε m) (hb : 0 ≤ β) (hr : 0 < R)
    (h0 : 0 ≤ h) (_hh : h ≤ R) :
    h^2 * mean (mix α β L m) (fun s => (capped L R h m s - 1)^2) ≤
      10*β*R*h*(α*psi α L R m h+ε) := by
  by_cases hl : h*L ≤ R
  · apply (mul_le_mul_of_nonneg_left (capped_distance a hb h) (sq_nonneg h)).trans
    linarith only [mul_le_mul_of_nonneg_left (cap_budget a hr h0 hl) (mul_nonneg hb h0)]
  have he : 0 ≤ ε := (pow_nonneg (by linarith only [a.small] : 0 ≤ 1-α/4) m).trans a.atom
  have hp := (psi_bounds a.alpha a.small L R m h).1
  have ha := a.alpha
  simp only [capped,hl,false_and,ite_false,sub_self,zero_pow (by decide : 2 ≠ 0),
    mean,mul_zero,sum_const_zero]
  positivity

def law (a : Cutoff α L U ε m) (hr : 0 < R) (hp : R ≤ p*L)
    (hb : 0 ≤ β) (hs : β ≤ 1) (hu : β*U ≤ 1) : Multiplier (State m) R p α β ε U where
  prob := mix α β L m
  value := mult L m
  mark := mark
  psi := psi α L R m
  cap h := capped L R h m
  nn := mix_nn a hb hs
  total := mix_sum _ _ _ _
  bounds := mult_bounds a
  marks s := by cases s <;> simp [mark]
  steady s := by cases s <;> simp [mark,mult]
  first := first a β
  update := update a β
  second := second a hb hu
  losses := psi_bounds a.alpha a.small L R m
  heavy h hh := by
    have hL := zero_lt_one.trans_le a.low
    have h1 := hp.trans (mul_le_mul_of_nonneg_right hh hL.le)
    have h2 : 0 ≤ h := nonneg_of_mul_nonneg_left (hr.le.trans h1) hL
    exact (full a.alpha a.small hL h2 (by linarith only [h1,hr]) m).1
  pass h _ hh := pass a β h hh
  fail _ h0 hh := fail a hb hr h0 hh
  dominates _ hh _ s := dominates a hh s
  cap_mean _ h0 hh := capped_mean a hb hs h0 hh
  spread _ h0 hh := spread a hb hr h0 hh

end
end CliqueFreePacking.Sharp.Dyadic
