import Conjectures.PathPairHall

namespace PathPair
open Finset Function
open scoped Classical
noncomputable section

variable {I X Y Z : Type} [Fintype I] {b d n : ℕ} {f : I → X} {g : I → Y}

omit [Fintype I] in
theorem Regular.remove {E M : Finset I} {p : I → Z}
    (h : Regular E p (b+1)) (m : Regular M p 1) (sub : M ⊆ E) :
    Regular (E \ M) p b := by
  intro z
  have eq : ((E \ M).filter fun i => p i = z) =
      (E.filter fun i => p i = z) \ (M.filter fun i => p i = z) := by
    ext i
    simp only [mem_filter, mem_sdiff]
    tauto
  rw [eq, card_sdiff_of_subset (filter_subset_filter _ sub), h z, m z]
  omega

omit [Fintype I] in
theorem Regular.one {M : Finset I} {p : I → Z} (h : Regular M p 1)
    {i j : I} (hi : i ∈ M) (hj : j ∈ M) (he : p i = p j) : i = j := by
  obtain ⟨x,hx⟩ := card_eq_one.mp (h (p j))
  have a : i ∈ ({x} : Finset I) := hx ▸ mem_filter.mpr ⟨hi,he⟩
  have b : j ∈ ({x} : Finset I) := hx ▸ mem_filter.mpr ⟨hj,rfl⟩
  exact (mem_singleton.mp a).trans (mem_singleton.mp b).symm

omit [Fintype I] in
private theorem paint {E M : Finset I} {p : I → Z} (hm : Regular M p 1)
    {c : I → ℕ} (lc : ∀ i ∈ E \ M, c i < b)
    (hc : Set.InjOn (fun i => (p i,c i)) (↑(E \ M) : Set I)) :
    Set.InjOn (fun i => (p i, if i ∈ M then b else c i)) (↑E : Set I) := by
  intro i hi j hj eq
  obtain ⟨e,h⟩ := Prod.mk.inj eq
  by_cases a : i ∈ M
  · by_cases u : j ∈ M
    · exact hm.one a u e
    · exact False.elim ((lc j (mem_sdiff.mpr ⟨hj,u⟩)).ne' (by simpa [a,u] using h))
  · have i' : i ∈ E \ M := mem_sdiff.mpr ⟨hi,a⟩
    by_cases u : j ∈ M
    · exact False.elim ((lc i i').ne (by simpa [a,u] using h))
    · exact hc i' (mem_sdiff.mpr ⟨hj,u⟩) (Prod.ext e (by simpa [a,u] using h))

omit [Fintype I] in
theorem decompose [Fintype Z] {E : Finset I} {p q : I → Z}
    (hp : Regular E p b) (hq : Regular E q b) :
    ∃ c : I → ℕ, (∀ i ∈ E, c i < b) ∧
      Set.InjOn (fun i => (p i,c i)) (↑E : Set I) ∧
      Set.InjOn (fun i => (q i,c i)) (↑E : Set I) := by
  induction b generalizing E with
  | zero =>
    have e : E = ∅ := eq_empty_iff_forall_notMem.mpr fun i hi =>
      (card_eq_zero.mp (hp (p i)) ▸ mem_filter.mpr ⟨hi,rfl⟩ : i ∈ (∅ : Finset I)) |>
        notMem_empty _
    subst E
    exact ⟨fun _ => 0,by simp,by simp,by simp⟩
  | succ b ih =>
    obtain ⟨M,sub,h,r⟩ := perfect hp hq
    obtain ⟨c,lc,a,u⟩ := ih (hp.remove h sub) (hq.remove r sub)
    refine ⟨fun i => if i ∈ M then b else c i,?_,paint h lc a,paint r lc u⟩
    intro i hi
    dsimp only
    split
    · exact Nat.lt_succ_self _
    · next n => exact Nat.lt_succ_of_lt (lc i (mem_sdiff.mpr ⟨hi,n⟩))
end
end PathPair
