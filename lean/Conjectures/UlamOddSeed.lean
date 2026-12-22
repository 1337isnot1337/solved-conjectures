import Conjectures.UlamOddRule
import Conjectures.UlamOddTrace

namespace Ulam.Odd
open Finset Function Real Filter
open scoped Classical
noncomputable section

variable {n m d r q h : ℕ} {V : Type} {H : Fin 2 → System V} {A B F : System V}

namespace Rule
variable {f : Rule r} {M I : Finset (Fin r)}

theorem irred (f : Rule r) :
    ∃ M, cl f M = univ ∧ ∀ x ∈ M, x ∉ cl f (M.erase x) := by
  let G := univ.filter fun S => cl f S = univ
  have mem : univ ∈ G := mem_filter.mpr
    ⟨mem_univ _,Subset.antisymm (subset_univ _) (extend f _)⟩
  obtain ⟨M,hM,leastCard⟩ := exists_min_image G card ⟨univ,mem⟩
  have gen := (mem_filter.mp hM).2
  refine ⟨M,gen,?_⟩
  intro x hx inside
  have sub : M ⊆ cl f (M.erase x) := by
    intro y hy
    by_cases eq : y = x
    · exact eq.symm ▸ inside
    exact extend f _ (mem_erase.mpr ⟨eq,hy⟩)
  have eq : cl f (M.erase x) = univ := by
    have h := mono f sub
    rw [fixed,gen] at h
    exact Subset.antisymm (subset_univ _) h
  exact (card_erase_lt_of_mem hx).not_ge (leastCard _ (mem_filter.mpr ⟨mem_univ _,eq⟩))

def meet (f : Rule r) (M I J : Finset (Fin r)) :=
  Incidence.common (cl f I) (fun x y => y ∈ cl f (M.erase x)) J

theorem meet_mem {J : Finset (Fin r)} {x} :
    x ∈ meet f M I J ↔ x ∈ cl f I ∧ ∀ j ∈ J, x ∈ cl f (M.erase j) := by simp [meet,Incidence.common]

theorem meet_closed (f : Rule r) (M I J : Finset (Fin r)) : Closed f (meet f M I J) := by
  intro T t x eq
  exact meet_mem.mpr ⟨closed _ _ T (fun _ hy => (meet_mem.mp (t hy)).1) x eq,
    fun j hj => closed _ _ T (fun _ hy => (meet_mem.mp (t hy)).2 j hj) x eq⟩

theorem inside {J : Finset (Fin r)} (free : ∀ x ∈ M, x ∉ cl f (M.erase x))
    (sub : I ⊆ M) : meet f M I J ∩ M = I \ J := by
  ext x
  simp only [mem_inter,meet_mem,Finset.mem_sdiff]
  constructor
  · rintro ⟨⟨h,g⟩,m⟩
    refine ⟨?_,fun xj => free x m (g _ xj)⟩
    by_contra miss
    exact free x m (mono f (show I ⊆ M.erase x from fun y hy => mem_erase.mpr ⟨fun e => miss (e ▸ hy),sub hy⟩) h)
  rintro ⟨i,j⟩
  exact ⟨⟨extend _ _ i,fun y hy => extend _ _ (mem_erase.mpr
    ⟨fun eq => j (eq.symm ▸ hy),sub i⟩)⟩,sub i⟩

end Rule

end
end Ulam.Odd
