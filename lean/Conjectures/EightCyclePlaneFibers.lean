import Conjectures.EightCyclePlaneField

/-! A path value lies in a prescribed fiber. A quadratic
constraint leaves at most two paths per value. -/

namespace EightCycle.Plane
open Finset Filter
open scoped Classical
noncomputable section

variable {F T I : Type}

theorem at_most_two {S : Finset I}
    (h : ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p ≠ q → p ≠ r → q = r) : S.card ≤ 2 := by
  rcases S.eq_empty_or_nonempty with eq|⟨p,hp⟩
  · simp [eq]
  by_cases diff : ∃ q ∈ S, p ≠ q
  · obtain ⟨q,hq,ne⟩ := diff
    refine (card_le_card (show S ⊆ {p,q} from ?_)).trans card_le_two
    intro r hr
    by_cases same : p = r
    · rw [← same]
      exact mem_insert_self _ _
    rw [← h p hp q hq r hr ne same]
    simp
  have sub : S ⊆ {p} := fun r hr =>
    mem_singleton.mpr (by by_contra hn; exact diff ⟨r,hr,Ne.symm hn⟩)
  exact (card_le_card sub).trans (by simp)

theorem fiber_count [Fintype F] {π : F → T} {h : ℕ} (bound : smallFibers π h)
    (S : Finset I) (code : I → F) (z : T) (fixed : ∀ p ∈ S, π (code p) = z)
    (few : ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, code p = code q → code p = code r →
       p ≠ q → p ≠ r → q = r) : S.card ≤ 2*h := by
  let D := univ.filter fun x => π x = z
  have map : Set.MapsTo code ↑S ↑D := fun p hp => mem_filter.mpr ⟨mem_univ _,fixed _ hp⟩
  rw [card_eq_sum_card_fiberwise map]
  refine le_trans (sum_le_sum (g := fun _ => 2) ?_) ?_
  · intro i _
    apply at_most_two
    intro p hp q hq r hr
    obtain ⟨a,d⟩ := mem_filter.mp hp
    obtain ⟨b,e⟩ := mem_filter.mp hq
    obtain ⟨c,f⟩ := mem_filter.mp hr
    exact few p a q b r c (d.trans e.symm) (d.trans f.symm)
  rw [sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left _ (bound z)

end
end EightCycle.Plane
