import Conjectures.CageMassLarge
import Conjectures.CageMassTrace

namespace MooreGap.Cage.Mass
open Finset Roots Real Filter Topology
noncomputable section

variable {t D r s E : ℝ} {V : Type} [Fintype V] [DecidableEq V]

theorem errors {ε : ℝ} (e : V → ℝ) (a : V) (he : 0 ≤ ε)
    (off : ∀ v, v ≠ a → |e v| ≤ ε) (on : |e a| ≤ ε * Fintype.card V) :
    |∑ v, e v| ≤ 2*ε*Fintype.card V := by
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ v, (ε + if v = a then ε*Fintype.card V else 0) := by
      refine sum_le_sum fun v _ => ?_
      by_cases h : v = a
      · subst v
        rw [ite_eq_left rfl]
        exact on.trans (le_add_of_nonneg_left he)
      rw [ite_eq_right h,add_zero]
      exact off v h
    _ = _ := by simp [sum_add_distrib]; ring

theorem estimate (ht : 1 < t) (le : t⁻¹ ≤ 3/4) (hd : 2 < D) (hD : t*D = t^2+1)
    (hs : 0 ≤ s) (sr : s < r) (hr : r < 1) (i : Fin 256) (E : ℝ) :
    ∀ᶠ m : ℕ in atTop, 257 ∣ m+1 →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (x : V → ℝ) (a : V),
        x a = D → (t^2)^m ≤ Fintype.card V →
        (∀ v, v ≠ a → |(D+x v)*p m (x v)| ≤ E*s^m) →
        (∀ j ≤ m, ∑ v, p j (x v) = Fintype.card V * term t⁻¹ j) →
        |((m:ℝ)+1)*((univ.filter fun v => |x v - alpha i| ≤ r^m).card:ℝ) -
          Fintype.card V*total t⁻¹ m i| ≤ (Fintype.card V:ℝ)/1000000 := by
  let ε : ℝ := 1/3000000
  have ep : 0 < ε := by unfold ε; norm_num
  have tp := zero_lt_one.trans ht
  have rp := hs.trans_lt sr
  filter_upwards [near hd rp hr i ep,outside (E:=E) hd rp hs sr i ep,
    principal ht hd hD i ep,distant hd rp.le hr i,small hd (by positivity) le i ep]
    with m near_m far_m princ dist rem
  intro dv V ft de x a xa big ex tr
  let e (v : V) := test D m i (x v) -
    if |x v-alpha i| ≤ r^m then (m:ℝ)+1 else 0
  have off (v : V) (hv : v ≠ a) : |e v| ≤ ε := by
    unfold e
    split
    · exact near_m dv _ ‹_›
    · rw [sub_zero]
      exact far_m dv _ (le_of_not_ge ‹_›) (ex v hv)
  have on : |e a| ≤ ε * Fintype.card V := by
    unfold e
    rw [xa,ite_eq_right (not_le.mpr dist),sub_zero]
    exact princ dv _ big
  have q := errors e a ep.le off on
  simp only [e,sum_sub_distrib,trace hd dv tr i,← sum_filter,sum_const,nsmul_eq_mul] at q
  have k := mul_le_mul_of_nonneg_left (rem dv) (Nat.cast_nonneg (Fintype.card V))
  unfold ε at q k
  obtain ⟨l,u⟩ := abs_le.mp q
  rw [← abs_of_nonneg (Nat.cast_nonneg (Fintype.card V) : (0:ℝ) ≤ Fintype.card V) , ← abs_mul,abs_of_nonneg (Nat.cast_nonneg (Fintype.card V) : (0:ℝ) ≤ Fintype.card V)] at k
  obtain ⟨l',u'⟩ := abs_le.mp k
  exact abs_le.mpr (by constructor <;> linarith only [l,u,l',u'])

end
end MooreGap.Cage.Mass
