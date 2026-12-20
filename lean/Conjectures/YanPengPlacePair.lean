import Conjectures.YanPengPlaceFixed

namespace YanPengSparsePerfection.Turan
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {r t n m q : ℕ} {G P : Graph V} {U W e : Finset V}
  {F : Graph (Fin t)} {a b : Fin t} {x y : V} {c : V → Fin q}

namespace Place
variable {A : Box V a b m} {i j : Fin t} {T : Finset (Fin t)}

theorem strong_comm : Strong r t n G x y ↔ Strong r t n G y x := by
  have eq : pairStar G x y = pairStar G y x := by
    ext; simp [and_right_comm]
  unfold Strong; rw [eq]

namespace Ready
variable {δ : ℝ} (h : Ready r n G W e c x y A δ)

include h in
theorem bad_pair (ω : Draw (slots a b) m) (ne : i ≠ j) (si : i ∈ slots a b)
    (sj : j ∈ slots a b)
    (bad : ¬ Strong r t n G (place A x y ω i) (place A x y ω j)) :
    ({i,j} : Finset _).image (place A x y ω) ∈ weakPairs r t n c W G := by
  have hi : place A x y ω i ∈ W := by rw [place_slot ω si]; exact h.inside _
  have hj : place A x y ω j ∈ W := by rw [place_slot ω sj]; exact h.inside _
  have cf : c (place A x y ω j) ≠ c (place A x y ω i) :=
    fun eq => ne (h.colors ω si sj eq.symm)
  exact mem_biUnion.mpr ⟨_,hi,mem_image.mpr ⟨_,mem_filter.mpr ⟨hj,cf,bad⟩,by simp⟩⟩

include h in
theorem pair_cost [Nonempty (Draw (slots a b) m)] (ne : i ≠ j) (si : i ∈ slots a b)
    (sj : j ∈ slots a b) :
    freq (fun ω => ¬ Strong r t n G (place A x y ω i) (place A x y ω j)) ≤ δ * rate r := by
  have sub : ({i,j} : Finset _) ⊆ slots a b := insert_subset si (singleton_subset_iff.mpr sj)
  have hr := h.rank
  refine h.bound sub (by rw [card_pair ne]; omega) (M := weakPairs r t n c W G)
    (fun _ hs => (weakPairs_size hs).trans (by omega)) ?_ ?_
  · rw [card_pair ne]; exact weakPairs_card h.few
  · intro ω miss
    exact ⟨_,h.bad_pair ω ne si sj miss,Subset.rfl⟩

include h in
theorem all_strong (ω : Draw (slots a b) m)
    (hgood : ∀ p ∈ (slots a b).offDiag,
      Strong r t n G (place A x y ω p.1) (place A x y ω p.2))
    (i j : Fin t) (ne : i ≠ j) (np : ({i,j} : Finset _) ≠ {a,b}) :
    Strong r t n G (place A x y ω i) (place A x y ω j) := by
  rcases cases_slot i a b with ki|ki|si <;> rcases cases_slot j a b with kj|kj|sj
  all_goals try subst i
  all_goals try subst j
  · exact (ne rfl).elim
  · exact (np rfl).elim
  · rw [place_a,place_slot ω sj]; exact h.left _
  · exact (np (by rw [pair_comm])).elim
  · exact (ne rfl).elim
  · rw [place_b h.ne,place_slot ω sj]; exact h.right _
  · rw [place_a,place_slot ω si,strong_comm]; exact h.left _
  · rw [place_b h.ne,place_slot ω si,strong_comm]; exact h.right _
  · exact hgood (i,j) (mem_offDiag.mpr ⟨si,sj,ne⟩)

end Ready
end Place

end
end YanPengSparsePerfection.Turan
