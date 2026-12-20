import Conjectures.UlamPrepareDefs
import Conjectures.UlamManyAlgebra

namespace Ulam.Moment
open Finset Function Filter Real Ulam.Many UnavoidablePartite UnavoidableBranching
open scoped Classical
noncomputable section

variable {n m k K : ℕ} {S T : Finset (Fin 3 → Fin n)} {Q : System (Fin n)}
    {z d : ℝ} {x y w : Fin n}

def highSet (Q : System (Fin n)) (m : ℕ) :=
  univ.filter fun x => 12*(s m)^2 < (degree Q x:ℝ)

theorem highSet_bound (hm : 0 < m) (tr : Triple Q) (small : Q.card ≤ m) :
    ((highSet Q m).card:ℝ) ≤ s m / 4 := by
  have hs := s_pos hm
  have l : ((highSet Q m).card:ℝ)*(12*(s m)^2) ≤ 3*m := by
    rw [← nsmul_eq_mul,← sum_const]
    refine (sum_le_sum fun x hx => (mem_filter.mp hx).2.le).trans ?_
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ =>
      Nat.cast_nonneg _)).trans ?_
    rw [← Nat.cast_sum,triple_degrees tr]
    exact_mod_cast Nat.mul_le_mul_left 3 small
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 12*(s m)^2)
  exact l.trans_eq (by rw [← cube m]; ring)

theorem exceptional_bad (hm : 0 < m) (tr : Triple Q) (small : Q.card ≤ m) :
    8*(Q.filter (fun e => e ⊆ highSet Q m)).card ≤ m := by
  have sub : Q.filter (fun e => e ⊆ highSet Q m) ⊆ powersetCard 3 (highSet Q m) :=
    fun e he => mem_powersetCard.mpr ⟨(mem_filter.mp he).2,tr e (mem_filter.mp he).1⟩
  have l := card_le_card sub
  rw [card_powersetCard] at l
  have t := l.trans (Nat.choose_le_pow _ _)
  have b : ((highSet Q m).card:ℝ)^3 ≤ (s m/4)^3 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (highSet_bound hm tr small) _
  rw [div_pow,cube] at b
  refine (Nat.mul_le_mul_left 8 t).trans ?_
  have z : (8:ℝ)*((highSet Q m).card:ℝ)^3 ≤ m := by linarith
  exact_mod_cast z

theorem orient_source {e : Finset (Fin n)} (tr : e.card = 3)
    (ok : ¬ e ⊆ highSet Q m) :
    ∃ t : Fin 3 → Fin n, edge t = e ∧ (degree Q (t 1):ℝ) ≤ 12*(s m)^2 := by
  obtain ⟨y,hy,low⟩ := not_subset.mp ok
  have d : (degree Q y:ℝ) ≤ 12*(s m)^2 :=
    le_of_not_gt fun h => low (mem_filter.mpr ⟨mem_univ _,h⟩)
  obtain ⟨x,w,_,eq⟩ := card_eq_two.mp (show (e.erase y).card = 2 by rw [card_erase_of_mem hy,tr])
  refine ⟨![x,y,w],?_,d⟩
  rw [vec_edge,insert_comm x y,← eq,insert_erase hy]

end
end Ulam.Moment
