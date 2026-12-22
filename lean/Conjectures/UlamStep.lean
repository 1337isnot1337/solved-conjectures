import Conjectures.UlamTwoSetup
import Conjectures.UlamCenter

/-! Excluding the other selected centres and all previously used vertices costs at most n pairs per excluded vertex in a fixed link. -/

namespace Ulam.Duo
open Finset Filter
open scoped Classical
noncomputable section

open Function Real
variable {n m s h j : ℕ} {A B F : System (Fin n)} {C S T : Finset (Fin n)}
  {x y : Fin n} {p : Equiv.Perm (Fin n)} {t c u z : ℝ}


theorem erase_link (a : Triple A) (out : x ∉ T) :
    degree A x ≤ (link (avoid A T) x).card + T.card*n := by
  have eq : avoid (link A x) T ⊆ link (avoid A T) x := by
    intro e he
    obtain ⟨key,sep⟩ := mem_avoid.mp he
    obtain ⟨nx,hx⟩ := mem_link.mp key
    exact mem_link.mpr ⟨nx,mem_avoid.mpr ⟨hx,disjoint_insert_left.mpr ⟨out,sep⟩⟩⟩
  rw [degree_link]
  have many := sum_le_sum (s:=T) (fun v _ => (link_pairs a x).cap v)
  rw [sum_const,smul_eq_mul,Fintype.card_fin] at many
  exact (avoid_loss _ T).trans (Nat.add_le_add (card_le_card eq) many)

theorem available (u : Big n m t) (a : Triple A) (pos : 0 < C.card)
    (few : (C.card:ℝ) ≤ (log n)^2) (exposed : ((supp F).card:ℝ) ≤ 3*t*log n)
    (out : x ∉ supp F) (strong : (m:ℝ)/(8*(C.card:ℝ)^2) ≤ degree A x) :
    (m:ℝ)/(16*(C.card:ℝ)^2) ≤ (link (free A C F x) x).card ∧
    2*⌈t*log n⌉₊*Fintype.card (Fin n) < (link (free A C F x) x).card := by
  have pn := u.pn
  have pl := u.pl
  have pt := u.pt
  have lt : log n ≤ t := by
    have s := u.saving (d:=1) (by decide)
    rw [pow_one] at s
    linarith
  have lhs : (log n)^2 ≤ t*log n := by nlinarith
  let T := supp F ∪ C.erase x
  have size : (T.card:ℝ) ≤ 4*t*log n := by
    have k : T.card ≤ (supp F).card + C.card :=
      (card_union_le _ _).trans (Nat.add_le_add_left (card_le_card (erase_subset _ _)) _)
    have k' : (T.card:ℝ) ≤ (supp F).card + (C.card:ℝ) := by exact_mod_cast k
    linarith only [k',few,exposed,lhs]
  have avoid : x ∉ T := fun hx => (mem_union.mp hx).elim out (notMem_erase _ _)
  have lost : (degree A x:ℝ) ≤ (link (free A C F x) x).card + (T.card:ℝ)*n := by
    exact_mod_cast erase_link a avoid
  have saving : 4*n*t*log n < (m:ℝ)/(16*(C.card:ℝ)^2) := by
    rw [u.mass,lt_div_iff₀ (by positivity)]
    calc
      _ ≤ 4*n*t*log n*(16*((log n)^2)^2) := by gcongr
      _ < _ := by
        linarith only [mul_le_mul_of_nonneg_left (u.saving (d:=5) (by decide))
          (show 0 ≤ n*t by positivity),show 0 < n*t^2 by positivity]
  have high : (m:ℝ)/(16*(C.card:ℝ)^2) ≤ (link (free A C F x) x).card := by
    rw [show (m:ℝ)/(8*(C.card:ℝ)^2) = 2*((m:ℝ)/(16*(C.card:ℝ)^2)) by
      field_simp; ring] at strong
    linarith only [strong,lost,saving,mul_le_mul_of_nonneg_right size (Nat.cast_nonneg (α:=ℝ) n)]
  refine ⟨high,?_⟩
  rw [Fintype.card_fin]
  have ce : (⌈t*log n⌉₊:ℝ) ≤ 2*t*log n := by
    linarith only [Nat.ceil_lt_add_one (show 0 ≤ t*log n by positivity),u.unit]
  have final : 2*(⌈t*log n⌉₊:ℝ)*n < (link (free A C F x) x).card := by
    linarith only [mul_le_mul_of_nonneg_right ce (Nat.cast_nonneg (α:=ℝ) n),high,saving]
  exact_mod_cast final

end
end Ulam.Duo
