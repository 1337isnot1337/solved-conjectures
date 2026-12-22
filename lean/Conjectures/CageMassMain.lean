import Conjectures.CageMassCount
import Conjectures.CagePrimeMain
import Conjectures.CagePrimeBound
import Conjectures.CageGraphScale
import Conjectures.CageLogMain

/-! The same contradiction applies to girth and bipartite diameter.
The three exponents are separated to absorb constants and the last
term of the geometric expansion of each cluster. -/

namespace MooreGap.Cage
open Filter Finset Real Roots
noncomputable section

theorem exclude {d : ℕ} (hd : 3 ≤ d) :
    ∀ᶠ m : ℕ in atTop, 257 ∣ m+1 →
      ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {G : SimpleGraph V}
        [DecidableRel G.Adj], Graph.Data G d m → False := by
  let z := (d:ℝ)-1
  let t := √z
  let D := (d:ℝ)/t
  let s := z^((1/2048:ℝ)-1/2)
  let r := z^(-(4995/10000:ℝ))
  have hz : 2 ≤ z := by unfold z; linarith [show (3:ℝ) ≤ d by exact_mod_cast hd]
  have z1 : 1 < z := by linarith
  have z0 := zero_lt_one.trans z1
  have tp : 0 < t := sqrt_pos.mpr z0
  have sq : t^2 = z := sq_sqrt z0.le
  have ht : 1 < t := by nlinarith
  have coord : t*D = t^2+1 := by
    rw [show D = (d:ℝ)/t by rfl,mul_div_cancel₀ _ tp.ne',sq]
    exact (sub_add_cancel _ _).symm
  have gt : 2 < D := by
    apply lt_of_mul_lt_mul_left _ tp.le
    rw [coord]
    nlinarith [sq_pos_of_pos (sub_pos.mpr ht)]
  have hs : 0 ≤ s := (rpow_pos_of_pos z0 _).le
  have sr : s < r := rpow_lt_rpow_of_exponent_lt z1 (by norm_num)
  have hr : r < 1 := rpow_lt_one_of_one_lt_of_neg z1 (by norm_num)
  filter_upwards [Mass.many ht (hz.trans sq.ge) gt coord hs sr hr (d*s),
    Log.impossible hz gt,Graph.size_lower hd,Prime.near_bound hz]
    with m many bad size narrow
  intro dv V ft de nv G adj data
  obtain ⟨x,a,xa,ab,ex,tr,sym,prod⟩ := Prime.spectrum hd data
  have big : (t^2)^m ≤ Fintype.card V := by rw [sq];exact size data
  have close (v : V) (hv : v ≠ a) : |(D+x v)*p m (x v)| ≤ d*s*s^m := by
    apply (ex v hv).trans
    rw [div_eq_mul_inv, mul_assoc (d:ℝ),← div_eq_mul_inv, Graph.slack_ratio hd]
    change (d:ℝ)*s^(m+1) ≤ _
    rw [pow_succ']
    exact le_of_eq (mul_assoc _ _ _).symm
  obtain ⟨zeros,B,large,near⟩ := many dv x a xa big close tr sym
  apply bad x B ab _ prod large _ (by rw [mul_comm];exact zeros)
  · intro j hj
    rw [tr _ hj,ite_eq_left (even_two_mul _),pow_mul,inv_pow]
    rw [show (√((d:ℝ)-1))^2 = z from sq]
  · intro v hv
    obtain ⟨ne,i,hi⟩ := near v hv
    exact ⟨ne,narrow _ i hi⟩

end
end MooreGap.Cage
