import Conjectures.ErdosFaudreeOrdmanCliqueRatio
import Mathlib.Order.Filter.Finite
import Mathlib.Topology.MetricSpace.Pseudo.Real

/-! The upper limit reduces to 26 fixed cover numbers. One edge per
clique suffices from 28 on, and a single covering clique needs no
partition argument. The finite maximum of thresholds gives uniformity. -/

namespace ErdosFaudreeOrdmanCliqueRatio
open Filter Finset
open scoped Classical
noncomputable section

def rate {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ := (cp G : ℝ) / ((n:ℝ)^2 * cc G)

def FixedUpper (q : ℕ) := ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
  ∀ G : SimpleGraph (Fin n), G.edgeSet.Nonempty → cc G = q → rate G ≤ 1/56 + ε

theorem outside_range {n : ℕ} (hn : 8 ≤ n) (G : SimpleGraph (Fin n))
    (edge : G.edgeSet.Nonempty) (h : cc G ∉ Icc 2 27) : rate G ≤ 1/56 := by
  by_cases one : cc G = 1
  · unfold rate
    rw [cp_eq_one_of_cc_eq_one G one,one,Nat.cast_one,mul_one]
    have eight : (8 : ℝ) ≤ n := by exact_mod_cast hn
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have pos := cc_pos edge
  rw [mem_Icc] at h
  have many : (28 : ℝ) ≤ cc G := by exact_mod_cast (show 28 ≤ cc G by omega)
  exact (cp_div_le_inv_two_cc G edge).trans
    (one_div_le_one_div_of_le (by norm_num) (by linarith))

theorem upper_of_fixed (fixed : ∀ q ∈ Icc 2 27, FixedUpper q)
    (ε : ℝ) (pos : 0 < ε) : ∀ᶠ n in atTop, R n ≤ 1/56 + ε := by
  have all : ∀ᶠ n in atTop, ∀ q ∈ Icc 2 27, ∀ G : SimpleGraph (Fin n),
      G.edgeSet.Nonempty → cc G = q → rate G ≤ 1/56 + ε :=
    (eventually_all_finset _).mpr fun q hq => fixed q hq ε pos
  filter_upwards [all,eventually_ge_atTop 8] with n every hn
  let G : SimpleGraph (Fin n) := ⊤
  let x : Fin n := ⟨0,by omega⟩
  let y : Fin n := ⟨1,by omega⟩
  have xy : x ≠ y := fun e => Nat.zero_ne_one (congrArg Fin.val e)
  have edge : G.edgeSet.Nonempty := ⟨s(x,y),show G.Adj x y from xy⟩
  apply csSup_le
  · exact ⟨_,G,edge,rfl⟩
  rintro _ ⟨H,he,rfl⟩
  by_cases h : cc H ∈ Icc 2 27
  · exact every _ h H he rfl
  exact (outside_range hn H he h).trans (le_add_of_nonneg_right pos.le)

theorem ratio_iff : Tendsto R atTop (nhds (1/56)) ↔ ∀ q ∈ Icc 2 27, FixedUpper q := by
  constructor
  · intro lim q _ ε pos
    filter_upwards [Metric.tendsto_nhds.mp lim ε pos] with n hn
    intro G edge _
    rw [Real.dist_eq,abs_lt] at hn
    exact (le_R G edge).trans (by linarith)
  intro fixed
  apply Metric.tendsto_nhds.mpr
  intro ε pos
  filter_upwards [R_eventually_ge (ε/2) (by positivity),upper_of_fixed fixed (ε/2)
    (by positivity)] with n lo hi
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

end
end ErdosFaudreeOrdmanCliqueRatio
