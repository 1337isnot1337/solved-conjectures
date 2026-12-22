import Conjectures.CageGraphBasic

namespace MooreGap.Cage.Graph
open Finset SimpleGraph EvenWalk
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d m : ℕ}

def Q (G : SimpleGraph V) [DecidableRel G.Adj] (d m : ℕ) : Matrix V V ℝ :=
  ((d:ℝ) • (1 : Matrix V V ℝ) + G.adjMatrix ℝ) *
    Walk.P ((d:ℝ)-1) (G.adjMatrix ℝ) m

theorem entry (hd : 1 ≤ d) (reg : G.IsRegularOfDegree d) (m : ℕ) (u v : V) :
    Q G d m u v = ∑ w ∈ G.neighborFinset u,
      (((row G m u v).card:ℝ) + (row G m w v).card) := by
  rw [Q, add_mul, Matrix.smul_mul, one_mul, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, adjMatrix_mul_apply, sum_add_distrib, sum_const,
    card_neighborFinset_eq_degree, reg u, nsmul_eq_mul]
  simp only [row_poly hd reg]

theorem sum_Q (hd : 1 ≤ d) (reg : G.IsRegularOfDegree d) (m : ℕ) (u : V) :
    ∑ v, Q G d m u v = (d:ℝ) * (2*T d m) := by
  have vol (w : V) : ∑ v, ((row G m w v).card:ℝ) = T d m := by
    rw [← Nat.cast_sum]
    exact congrArg Nat.cast (regular_volume hd reg m w)
  simp only [entry hd reg]
  rw [sum_comm]
  simp only [sum_add_distrib,vol,sum_const,card_neighborFinset_eq_degree,reg u,nsmul_eq_mul,
    two_mul,mul_add]

theorem le_girth (hd : 1 ≤ d) (reg : G.IsRegularOfDegree d)
    (girth : ↑(2*(m+1):ℕ) ≤ G.egirth) (u v : V) : Q G d m u v ≤ d := by
  rw [entry hd reg]
  calc
    _ ≤ ∑ _w ∈ G.neighborFinset u, (1:ℝ) := by
      apply sum_le_sum
      intro w hw
      have h := disjoint_reach girth ((G.mem_neighborFinset _ _).mp hw)
      have a := single girth u v m le_rfl
      have b := single girth w v m le_rfl
      have e : (row G m u v).card + (row G m w v).card ≤ 1 := by
        by_contra! many
        exact disjoint_left.mp h (mem_reach.mpr (card_pos.mp (by omega : 0 < (row G m u v).card)))
          (mem_reach.mpr (card_pos.mp (by omega : 0 < (row G m w v).card)))
      exact_mod_cast e
    _ = _ := by simp [reg u]

theorem ge_diam (hd : 1 ≤ d) (reg : G.IsRegularOfDegree d)
    (c : G.Coloring (Fin 2)) (diam : G.ediam ≤ ↑(m+1:ℕ)) (u v : V) : (d:ℝ) ≤ Q G d m u v := by
  rw [entry hd reg]
  calc
    _ = ∑ _w ∈ G.neighborFinset u, (1:ℝ) := by simp [reg u]
    _ ≤ _ := by
      apply sum_le_sum
      intro w hw
      have e : 1 ≤ (row G m u v).card + (row G m w v).card := by
        by_cases h : Even m ↔ c u = c v
        · exact (cover c diam h).trans (Nat.le_add_right _ _)
        · have alt : Even m ↔ c w = c v := by
            rw [toggle c ((G.mem_neighborFinset _ _).mp hw)]
            tauto
          exact (cover c diam alt).trans (Nat.le_add_left _ _)
      exact_mod_cast e

theorem row_error (hd : 1 ≤ d) (reg : G.IsRegularOfDegree d)
    (sz : |(Fintype.card V:ℝ)-2*T d m| ≤ slack d m)
    (u : V) (sign : (∀ v, Q G d m u v ≤ d) ∨ (∀ v, (d:ℝ) ≤ Q G d m u v)) :
    ∑ v, |(d:ℝ) - Q G d m u v| ≤ d * slack d m := by
  calc
    _ = |∑ v, ((d:ℝ) - Q G d m u v)| := by
      rcases sign with a|a
      · rw [abs_of_nonneg (sum_nonneg fun v _ => sub_nonneg.mpr (a v))]
        exact sum_congr rfl fun v _ => abs_of_nonneg (sub_nonneg.mpr (a v))
      · rw [abs_of_nonpos (sum_nonpos fun v _ => sub_nonpos.mpr (a v)),← sum_neg_distrib]
        exact sum_congr rfl fun v _ => abs_of_nonpos (sub_nonpos.mpr (a v))
    _ = d * |(Fintype.card V:ℝ) - 2*T d m| := by
      rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, sum_Q hd reg,
        mul_comm (Fintype.card V:ℝ), ← mul_sub, abs_mul, Nat.abs_cast]
    _ ≤ _ := mul_le_mul_of_nonneg_left sz (Nat.cast_nonneg _)

end
end MooreGap.Cage.Graph
