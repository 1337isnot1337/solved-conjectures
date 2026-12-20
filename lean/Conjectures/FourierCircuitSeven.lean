import Conjectures.FourierCircuitCount

namespace FourierDim.Circuits
open Finset
open scoped Classical

variable {G : Type} [AddCommGroup G] [DecidableEq G] {L : Finset G} {a : ℝ}

/-- At most six uses of the hitting set are needed: the last label is determined. -/
theorem Rare.count (r : Rare L a) (ha : 1 ≤ a) (k : ℕ) (hk : k ≤ 6) (b : G) :
    ((reps L b (k+1)).card:ℝ) ≤ (7*a)^k := by
  have h : 1 ≤ 7*a := by linarith
  induction k generalizing b with
  | zero =>
    rw [pow_zero]
    exact_mod_cast reps_one L b
  | succ k ih =>
    by_cases n : b = 0
    · subst b
      exact (show ((reps L 0 (k+1+1)).card:ℝ) ≤ 1 by exact_mod_cast reps_zero L _).trans
        (one_le_pow₀ h)
    obtain ⟨X,_,size,hit⟩ := r.cover n
    let F := fun x => (reps L (b-x) (k+1)).image (insert x)
    rw [pow_succ']
    refine le_trans (family_bound X F (C:=(7*a)^k) ?_ ?_) ?_
    · intro T t
      obtain ⟨len,m⟩ := mem_reps.mp t
      obtain ⟨x,u,v⟩ := hit T ⟨m.1,by omega,m.2.1⟩
      refine mem_biUnion.mpr ⟨x,v,mem_image.mpr ⟨T.erase x,?_,insert_erase u⟩⟩
      exact mem_reps.mpr ⟨by rw [card_erase_of_mem u]; omega,m.erase u⟩
    · intro x _
      exact (Nat.cast_le.mpr card_image_le).trans (ih (by omega) (b-x))
    exact mul_le_mul_of_nonneg_right size.le (pow_nonneg (zero_le_one.trans h) _)

/-- Possible partners of a distinguished label in a minimal zero sum. -/
noncomputable def partners (L : Finset G) (x : G) : Finset G :=
  (reps L x 7).biUnion id

theorem Rare.partners_bound (r : Rare L a) (ha : 1 ≤ a) (x : G) :
    ((partners L x).card:ℝ) ≤ (7*a)^6 * 7 := by
  refine (family_bound (reps L x 7) id (C:=7) (Y:=partners L x) (Subset.refl _) ?_).trans
    (mul_le_mul_of_nonneg_right (r.count ha 6 le_rfl x) (by norm_num))
  intro T ht
  exact_mod_cast (mem_reps.mp ht).1

end FourierDim.Circuits
