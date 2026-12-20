import Conjectures.UlamManyAlgebra
import Conjectures.UlamManyHigh
import Conjectures.UlamTwoLinks

/-! A vertex with many marked triples gives a large link supported on its high-codegree partners. -/

namespace Ulam.Many
open Finset Filter
open scoped Classical
noncomputable section

open Function Real Examples
variable {k n m : ℕ} {H : Fin k → System (Fin n)}
  {A B' F : System (Fin n)} {x t z : ℝ}


open Duo

def partners (A : System (Fin n)) (z : ℝ) (x : Fin n) :=
  univ.filter fun y => x ≠ y ∧ z ≤ (codegree A {x,y}:ℝ)

def tied (A : System (Fin n)) (z : ℝ) (x : Fin n) :=
  (link A x).filter (fun e => e ⊆ partners A z x)

theorem tied_cover (A : System (Fin n)) (z : ℝ) :
    (A.filter (corner A z)).card ≤ ∑ x, (tied A z x).card := by
  let U := fun x => (tied A z x).image (insert x)
  have sub : A.filter (corner A z) ⊆ univ.biUnion U := by
    intro e he
    obtain ⟨ha,x,y,w,xy,xw,_,rfl,l,r⟩ := mem_filter.mp he
    refine mem_biUnion.mpr ⟨x,mem_univ _,mem_image.mpr ⟨{y,w},?_,rfl⟩⟩
    apply mem_filter.mpr
    refine ⟨mem_link.mpr ⟨by simp [xy,xw],ha⟩,?_⟩
    exact insert_subset (mem_filter.mpr ⟨mem_univ _,xy,l⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _,xw,r⟩))
  exact (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le))

theorem many_tied (hn : 0 < n)
    (many : m ≤ 8*(A.filter (corner A z)).card) :
    ∃ x : Fin n, m ≤ 8*(n*(tied A z x).card) ∧
      supp (tied A z x) ⊆ partners A z x := by
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨x,_,best⟩ := exists_max_image univ (fun x => (tied A z x).card) univ_nonempty
  have lim := sum_le_sum (s:=univ) (fun y _ => best y (mem_univ _))
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at lim
  refine ⟨x,many.trans (Nat.mul_le_mul_left _ ((tied_cover A z).trans lim)),?_⟩
  intro y hy
  obtain ⟨e,he,ye⟩ := mem_biUnion.mp hy
  exact (mem_filter.mp he).2 ye

theorem exceptional (tr : Triple A) (hn : 0 < n) (hm : 0 < m) (hl : 1 ≤ log n)
    (many : m ≤ 2*A.card) (small : ((supp A).card:ℝ) ≤ 3*s m*log n) :
    ∃ x : Fin n, s m^2/(6*log n) ≤ (link A x).card ∧
      ((supp (link A x)).card:ℝ) ≤ 3*s m*log n := by
  have covers : Covers A (supp A) := by
    intro e he
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < e.card by rw [tr _ he]; decide)
    exact ⟨v,hv,cover he hv⟩
  obtain ⟨x,large⟩ := peak hn covers
  have ps := s_pos hm
  have pl : 0 < log n := by linarith
  refine ⟨x,?_,?_⟩
  · have cnt : (m:ℝ) ≤ 2*A.card := by exact_mod_cast many
    rw [div_le_iff₀ (by positivity)]
    apply (mul_le_mul_iff_right₀ ps).mp
    linarith only [cnt,cube m,large,mul_le_mul_of_nonneg_right small
      (Nat.cast_nonneg (α:=ℝ) (link A x).card)]
  have subset : supp (link A x) ⊆ supp A := by
    intro y hy
    obtain ⟨e,he,ye⟩ := mem_biUnion.mp hy
    exact cover (mem_link.mp he).2 (mem_insert_of_mem ye)
  exact (Nat.cast_le.mpr (card_le_card subset)).trans small

end
end Ulam.Many
