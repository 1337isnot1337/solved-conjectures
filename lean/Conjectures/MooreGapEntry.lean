import Conjectures.MooreGapTrace
import Conjectures.MooreGapPair

namespace MooreGap.EvenWalk
open Finset SimpleGraph Walk
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d m : ℕ}

omit [DecidableEq V] in
theorem commute (reg : G.IsRegularOfDegree d) (c : G.Coloring (Fin 2)) (m : ℕ) :
    G.adjMatrix ℝ * J c m = J c m * G.adjMatrix ℝ := by
  ext u v
  rw [adjMatrix_mul_apply,mul_adjMatrix_apply]
  let t : ℝ := if Even m ↔ c u ≠ c v then 1 else 0
  calc
    _ = ∑ _w ∈ G.neighborFinset u, t := by
      apply sum_congr rfl
      intro w hw
      simp only [J,Matrix.of_apply,t,toggle c ((G.mem_neighborFinset _ _).mp hw)]
    _ = ∑ _w ∈ G.neighborFinset v, t := by
      rw [sum_const,sum_const,card_neighborFinset_eq_degree,card_neighborFinset_eq_degree,
        reg u,reg v]
    _ = _ := by
      apply sum_congr rfl
      intro w hw
      have h : c u = c w ↔ c u ≠ c v :=
        eq_comm.trans ((toggle c ((G.mem_neighborFinset _ _).mp hw) _).trans ne_comm)
      simp only [J,Matrix.of_apply,t,h]

omit [DecidableEq V] in
theorem sum_J (hd : 1 ≤ d) (reg : G.IsRegularOfDegree d) (c : G.Coloring (Fin 2))
    (m : ℕ) (u : V) : ∑ v, J c m u v = (Fintype.card V:ℝ)/2 := by
  have h : ∑ v, J c m u v = ((sector c m u).card : ℝ) := by
    simp [J,sector]
  rw [h,eq_div_iff (by norm_num),mul_comm]
  exact_mod_cast sector_card hd reg c m u

theorem sum_E (hd : 1 ≤ d) (reg : G.IsRegularOfDegree d) (c : G.Coloring (Fin 2))
    (m : ℕ) (σ : ℝ) (u : V) :
    ∑ v, E G d m c σ u v = σ * ((Fintype.card V:ℝ) - 2*T d m)/2 := by
  have sum : ∑ v, ((row G m u v).card:ℝ) = T d m := by
    rw [← Nat.cast_sum]
    exact congrArg Nat.cast (regular_volume hd reg m u)
  simp only [E,Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul,row_poly hd reg]
  rw [← mul_sum,sum_sub_distrib,sum_J hd reg,sum]
  ring

theorem E_girth (hd : 1 ≤ d) (reg : G.IsRegularOfDegree d) (c : G.Coloring (Fin 2))
    (girth : ↑(2*(m+1):ℕ) ≤ G.egirth) (u v : V) : 0 ≤ E G d m c 1 u v := by
  simp only [E,one_smul,Matrix.sub_apply,J,Matrix.of_apply,row_poly hd reg,sub_nonneg]
  split
  · exact Nat.cast_le_one.mpr (single girth u v m le_rfl)
  next h =>
    have eq := Nat.eq_zero_of_not_pos fun pos => h (row_color (u:=u) (v:=v) (m:=m) c pos)
    simp [eq]

theorem E_diam (hd : 1 ≤ d) (reg : G.IsRegularOfDegree d) (c : G.Coloring (Fin 2))
    (diam : G.ediam ≤ ↑(m+1:ℕ)) (u v : V) : 0 ≤ E G d m c (-1) u v := by
  simp only [E,Matrix.smul_apply,smul_eq_mul,neg_one_mul,Matrix.sub_apply,J,Matrix.of_apply,
    row_poly hd reg,neg_sub,sub_nonneg]
  split
  · exact Nat.one_le_cast.mpr (cover c diam ‹_›)
  · exact Nat.cast_nonneg _

end
end MooreGap.EvenWalk
