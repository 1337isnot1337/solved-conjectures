import Conjectures.CageMassEstimate
import Conjectures.CageGraphMain

/-! Accumulate the local trace tests, then discard every exact root
using the paired multiplicities. -/

namespace MooreGap.Cage.Mass
open Filter Finset Real Roots Topology
noncomputable section

theorem many {t D s r : ℝ} (ht : 1 < t) (sq : 2 ≤ t^2) (hd : 2 < D)
    (hD : t*D = t^2+1) (hs : 0 ≤ s) (sr : s < r) (hr : r < 1) (E : ℝ) :
    ∀ᶠ m : ℕ in atTop, 257 ∣ m+1 →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (x : V → ℝ) (a : V),
        x a = D → (t^2)^m ≤ Fintype.card V →
        (∀ v, v ≠ a → |(D+x v)*p m (x v)| ≤ E*s^m) →
        (∀ j ≤ m, ∑ v, p j (x v) = Fintype.card V * term t⁻¹ j) →
        (∀ i j : Fin 256,
          (univ.filter fun v => x v = alpha i).card +
          (univ.filter fun v => x v = -alpha i).card =
          (univ.filter fun v => x v = alpha j).card +
          (univ.filter fun v => x v = -alpha j).card) →
        ((m:ℝ)+1) * (univ.filter fun v => p 256 (x v) = 0).card ≤ Fintype.card V ∧
        ∃ B : Finset V, 256.5 * Fintype.card V ≤ ((m:ℝ)+1)*B.card ∧
          ∀ v ∈ B, p 256 (x v) ≠ 0 ∧ ∃ i : Fin 256, |x v-alpha i| ≤ r^m := by
  have tp := zero_lt_one.trans ht
  have isq : (t⁻¹)^2 ≤ 1/2 := by
    rw [inv_pow,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) sq
  have le : t⁻¹ ≤ 3/4 := by nlinarith
  obtain ⟨δ,pos,count⟩ := Graph.cluster_count
  have ev := eventually_all.mpr (fun i => estimate ht le hd hD hs sr hr i E)
  have rp := hs.trans sr.le
  filter_upwards [ev,eventually_ge_atTop 256,
    (tendsto_pow_atTop_nhds_zero_of_lt_one rp hr).eventually (gt_mem_nhds pos)]
    with m h hm small
  intro dv V ft de x a xa big ex tr sym
  obtain ⟨l,u⟩ := end_mass (inv_nonneg.mpr tp.le) isq m
  exact count _ (pow_nonneg rp _) small x _ (by positivity) sym (total t⁻¹ m)
    (all_lower (by positivity) le hm) l u (fun i => h i dv x a xa big ex tr)

end
end MooreGap.Cage.Mass
