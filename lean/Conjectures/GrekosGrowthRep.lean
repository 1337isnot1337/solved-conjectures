import Conjectures.GrekosGrowthRows

/-! Representations use nonnegative terms, so agreement up to a cutoff
suffices for every target below that cutoff. -/

namespace GrekosOrderGrowth
open Finset
noncomputable section

namespace Rep
variable {A B : Set ℕ} {k l n : ℕ}

theorem restrict (h : Rep A k n) (hs : ∀ x ≤ n, x ∈ A → x ∈ B) : Rep B k n := by
  obtain ⟨x,hx,rfl⟩ := h
  exact ⟨x,fun i => hs _ (single_le_sum (f:=x) (fun _ _ => Nat.zero_le _) (mem_univ i))
    (hx i),rfl⟩

theorem map_set (h : Rep A k n) (hs : A ⊆ B) : Rep B k n :=
  h.restrict fun _ _ hx => hs hx

theorem longer (h : Rep A k n) (hz : 0 ∈ A) (le : k ≤ l) : Rep A l n := by
  induction le with
  | refl => exact h
  | step _ ih =>
    obtain ⟨v,hv,rfl⟩ := ih
    refine ⟨Fin.cons 0 v,?_,?_⟩
    · intro j
      cases j using Fin.cases with
      | zero => simpa using hz
      | succ i => simpa using hv i
    simp [Fin.sum_univ_succ]

theorem one_univ (hk : 0 < k) (n : ℕ) : Rep Set.univ k n := by
  have h : Rep Set.univ 1 n := ⟨fun _ => n,fun _ => Set.mem_univ _,by simp⟩
  exact h.longer (Set.mem_univ _) hk

end Rep

theorem Separated.shrink {P Q : Set ℕ} {h m m' b : ℕ} (sep : Separated P h m b)
    (sub : Q ⊆ P) (div : m ∣ m') : Separated Q h m' b := by
  intro x y hx hy e
  exact sep x y (fun j => sub (hx j)) (fun j => sub (hy j)) (e.of_dvd div)

end
end GrekosOrderGrowth
