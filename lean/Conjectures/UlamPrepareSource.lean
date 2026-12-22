import Conjectures.UlamPrepareBase
import Conjectures.UlamPrepareSupport
import Conjectures.UlamPrepareRow
import Conjectures.UlamPreparePairs

namespace Ulam.Moment
open Finset Function Filter Real Ulam.Many UnavoidablePartite UnavoidableBranching
open scoped Classical
noncomputable section

variable {n m k K : ℕ} {S T : Finset (Fin 3 → Fin n)} {Q : System (Fin n)}
    {z d : ℝ} {x y w : Fin n}

structure Source (S : Finset (Fin 3 → Fin n)) (m : ℕ) : Prop where
  mass : c*m ≤ (S.card:ℝ)
  count : ((rows (row S)).card:ℝ) ≤ 3*s m*log n
  upper : ∀ y ∈ rows (row S), ((row S y).card:ℝ) ≤ 12*(s m)^2
  lower : ∀ y ∈ rows (row S), c*(s m)^2/log n ≤ ((row S y).card:ℝ)
  max : ∀ y, MaxRow (row S y) (3*s m*log n)

private theorem price_source (hn : 1 < (n:ℝ)) (m : ℕ)
    (h : ((rows (row T)).card:ℝ) ≤ 3*s m*log n) :
    ((rows (row T)).card:ℝ)*(c*(s m)^2/log n) ≤ 3*c*m := by
  have lp := log_pos hn
  refine (mul_le_mul_of_nonneg_right h (by have := c_pos; positivity)).trans_eq ?_
  rw [← cube m]
  field_simp

private theorem source_upper (hs : InHost S Q) (p : ∀ e ∈ S, (degree Q (e 1):ℝ) ≤ z)
    (y : Fin n) (hy : y ∈ rows (row S)) : ((row S y).card:ℝ) ≤ z := by
  obtain ⟨a,ha⟩ := (mem_filter.mp hy).2
  have le := p ![a.1,y,a.2] (mem_row.mp ha)
  change (degree Q y:ℝ) ≤ z at le
  exact (Nat.cast_le.mpr (hs.row_degree y)).trans le

theorem prepare_source (hn : 1 < (n:ℝ)) (hm : 0 < m) (tr : Triple Q)
    (mass : m ≤ 2*Q.card) (small : Q.card ≤ m)
    (size : ((Duo.supp Q).card:ℝ) ≤ 3*s m*log n) :
    ∃ S : Finset (Fin 3 → Fin n), InHost S Q ∧ Source S m := by
  have lp := log_pos hn
  have cp := c_pos
  obtain ⟨T,h,top,p⟩ := orient tr mass (exceptional_bad hm tr small)
    (fun e => (degree Q (e 1):ℝ) ≤ 12*(s m)^2)
    (fun e he => orient_source (tr e he))
  let z := c*(s m)^2/log n
  let S := trim T z
  have sub : S ⊆ T := trim_sub _ _
  have hs := h.sub sub
  have q : 0 ≤ z := by unfold z; positivity
  have rs : ((rows (row T)).card:ℝ) ≤ 3*s m*log n :=
    (Nat.cast_le.mpr (card_le_card h.row_support)).trans size
  have loss : ((rows (row T)).card:ℝ)*z ≤ 3*c*m := price_source hn m rs
  have upper := source_upper hs (fun e he => p e (sub he))
  exact ⟨S,hs,trim_keeps top q loss,
    (Nat.cast_le.mpr (card_le_card (rows_sub sub))).trans rs,upper,trim_low T z,
    fun y => (hs.support_max y).increase size⟩

end
end Ulam.Moment
