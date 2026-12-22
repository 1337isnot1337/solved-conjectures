import Conjectures.UlamPartial
import Conjectures.UlamStep
import Conjectures.UlamForest
import Conjectures.UlamEmbedDefs

/-! Extension at a high-degree centre. A large support gives a greedy embedding. A smaller support falls in the labelled embedding lemma with empty labels. -/

namespace Ulam.Duo
open Finset Filter
open scoped Classical
noncomputable section

open Function Real
variable {n m s h j : ℕ} {A B F : System (Fin n)} {C S T : Finset (Fin n)}
  {x y : Fin n} {p : Equiv.Perm (Fin n)} {t c u z : ℝ}


def Budget (n : ℕ) (t c z : ℝ) := c*t*log n/(denom n t + 2*log z)

def Short (n : ℕ) (c : ℝ) :=
  ∀ (t z : ℝ), Middle n t → 1 ≤ z → z ≤ (log n)^4 →
    ∀ Q R : System (Fin n), Pairs Q → ((supp Q).card:ℝ) ≤ 4*t*log n → t^2/2 ≤ Q.card →
      Pairs R → n*t^2/(16*z^2) ≤ R.card → Hit Q R (Budget n t c z)

theorem short_available (emb : EmbeddingLemma) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ᶠ n : ℕ in atTop, Short n c := by
  obtain ⟨c,pc,e⟩ := emb (by norm_num : (0:ℝ)<1/16) (by norm_num : (0:ℝ)<4)
  refine ⟨min c 1,by positivity,min_le_right _ _,?_⟩
  filter_upwards [e] with n hn
  intro t z mid one upper Q R q support many r dense
  have left : (1/16:ℝ)*t^2 ≤ Q.card := by linarith [sq_nonneg t]
  have right : (1/16:ℝ)*n*t^2/z^2 ≤ R.card := by
    rw [show (1/16:ℝ)*n*t^2/z^2 = n*t^2/(16*z^2) by
      have pz : 0 < z := by linarith
      field_simp]
    exact dense
  obtain ⟨F,fs,p,into,_,large⟩ := hn t z mid one upper Q R (fun _ => ∅)
    q support left r right (fun _ _ => by rw [card_empty,Nat.cast_zero]; positivity)
    (fun x l => by
      have empty : (R.filter fun e => x ∈ e ∧ l ∈ (∅ : Finset (Fin n))) = ∅ := by simp
      rw [empty,card_empty,Nat.cast_zero]
      positivity)
  refine ⟨F,fs,p,into,le_trans ?_ large⟩
  have tp : 0 ≤ t := (rpow_nonneg (Nat.cast_nonneg _) _).trans mid.1
  have lp : 0 ≤ log n := by
    by_cases eq : n = 0
    · simp [eq]
    exact log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr eq)
  have d : 0 ≤ denom n t + 2*log z := by linarith [denom_one n t,log_nonneg one]
  unfold Budget
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (min_le_left _ _) tp) lp) d

theorem Short.long {Q R : System (Fin n)} (sh : Short n c) (u : Big n m t)
    (mid : Middle n t) (one : 1 ≤ z) (upper : z ≤ (log n)^2) (le : c ≤ 1)
    (q : Pairs Q) (many : t^2/2 ≤ Q.card) (r : Pairs R)
    (dense : (m:ℝ)/(16*z^2) ≤ R.card)
    (room : 2*⌈t*log n⌉₊*Fintype.card (Fin n) < R.card) :
    Hit R Q (Budget n t c z) := by
  have pt := u.pt
  have pl := u.pl
  have dp : 1 ≤ denom n t + 2*log z := by linarith [denom_one n t,log_nonneg one]
  by_cases big : 2*⌈t*log n⌉₊ ≤ (supp Q).card
  · refine (forest q r big room).symm.mono (le_trans ?_ (Nat.le_ceil _))
    rw [Budget,div_le_iff₀ (by linarith)]
    linarith only [mul_le_mul_of_nonneg_right le (show 0 ≤ t*log n by positivity),
      mul_le_mul_of_nonneg_left dp (show 0 ≤ t*log n by positivity)]
  have size : ((supp Q).card:ℝ) ≤ 4*t*log n := by
    have h : ((supp Q).card:ℝ) ≤ 2*(⌈t*log n⌉₊:ℝ) := by exact_mod_cast (lt_of_not_ge big).le
    linarith only [h,Nat.ceil_lt_add_one (show 0 ≤ t*log n by positivity),u.unit]
  have zmax := upper.trans (pow_le_pow_right₀ (by linarith [u.two] : 1 ≤ log n) (by decide : 2 ≤ 4))
  rw [u.mass] at dense
  exact (sh t z mid one zmax Q R q size many r dense).symm

theorem full_budget (u : Big n m t) (one : 1 ≤ z) (pc : 0 < c) :
    c*t*log n/denom n t/3 ≤ Budget n t c z*z := by
  have l := log_le_self (show 0 ≤ z by linarith)
  have p := u.pt
  have pl := u.pl
  have d := denom_one n t
  have cap : denom n t + 2*log z ≤ 3*z*denom n t := by
    nlinarith [mul_le_mul_of_nonneg_left d (show 0 ≤ z by linarith)]
  have hd : 0 < denom n t := by linarith
  have hz : 0 < denom n t + 2*log z := by linarith [log_nonneg one]
  rw [Budget,div_mul_eq_mul_div,div_div,div_le_div_iff₀ (by positivity) hz]
  linarith only [mul_le_mul_of_nonneg_left cap (show 0 ≤ c*t*log n by positivity)]

end
end Ulam.Duo
