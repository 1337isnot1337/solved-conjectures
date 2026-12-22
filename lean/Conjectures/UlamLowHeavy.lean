import Conjectures.UlamLowPartners

/-! A triple which admits no choice of its outside pair has two large-codegree partners at each vertex. -/

namespace Ulam.Low
open Finset Filter
open scoped Classical
noncomputable section

open Function Real Many UnavoidablePartite UnavoidableBranching
variable {n m k : ℕ} {i j : Fin k} {A : System (Fin n)}
  {S : Side n} {x y z : Fin n} {u v w : ℝ}


def selectable (A : System (Fin n)) (u : ℝ) (e : Finset (Fin n)) :=
  ∃ f : Fin 3 → Fin n, edge f = e ∧ (codegree A {f 0,f 2}:ℝ) ≤ u

theorem arr (x y z : Fin n) : edge ![x,y,z] = insert x {y,z} := by
  ext w
  simp [edge,Fin.exists_fin_succ,eq_comm]

theorem partners_of_failure {e : Finset (Fin n)} (size : e.card = 3) (x : Fin n) (xe : x ∈ e)
    (miss : ¬selectable A u e) :
    e.erase x ∈ powersetCard 2 (partners A u x) := by
  have two : (e.erase x).card = 2 := by rw [card_erase_of_mem xe,size]
  refine mem_powersetCard.mpr ⟨?_,two⟩
  intro z ze
  have cnt : ((e.erase x).erase z).card = 1 := by rw [card_erase_of_mem ze,two]
  obtain ⟨y,eq⟩ := card_eq_one.mp cnt
  have back : edge ![x,y,z] = e := by
    rw [arr,pair_comm y z,← eq,insert_erase ze,insert_erase xe]
  refine mem_filter.mpr ⟨mem_univ _,(mem_erase.mp ze).1.symm,le_of_not_ge ?_⟩
  exact fun small => miss ⟨![x,y,z],back,small⟩

theorem failure_bound (tr : Triple A) (cap : ∀ x, ((partners A u x).card:ℝ) ≤ v) :
    ((A.filter fun e => ¬selectable A u e).card:ℝ) ≤ n*v^2 := by
  let D (x) := (powersetCard 2 (partners A u x)).image (insert x)
  have sub : A.filter (fun e => ¬selectable A u e) ⊆ univ.biUnion D := by
    intro e he
    obtain ⟨ea,miss⟩ := mem_filter.mp he
    obtain ⟨x,xe⟩ := card_pos.mp (show 0 < e.card by rw [tr _ ea]; decide)
    exact mem_biUnion.mpr ⟨x,mem_univ _,mem_image.mpr
      ⟨_,partners_of_failure (tr e ea) x xe miss,insert_erase xe⟩⟩
  have bound (x : Fin n) : ((D x).card:ℝ) ≤ v^2 := by
    have cnt : (D x).card ≤ (partners A u x).card^2 :=
      card_image_le.trans (by rw [card_powersetCard]; exact Nat.choose_le_pow _ _)
    exact le_trans (by exact_mod_cast cnt : ((D x).card:ℝ) ≤ ((partners A u x).card:ℝ)^2)
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (cap x) 2)
  refine (Nat.cast_le.mpr ((card_le_card sub).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  exact (sum_le_sum fun x _ => bound x).trans_eq
    (by rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin])

end
end Ulam.Low
