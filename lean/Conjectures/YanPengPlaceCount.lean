import Conjectures.YanPengPlaceDefs

namespace YanPengSparsePerfection.Turan
open Finset
open scoped Classical
noncomputable section

namespace Place
variable {Ω I : Type} [Fintype Ω]

def event (E : Ω → Prop) := univ.filter E

theorem mem_event {E : Ω → Prop} {ω : Ω} : ω ∈ event E ↔ E ω := by simp [event]

def freq (E : Ω → Prop) : ℝ :=
  ((event E).card:ℝ) / (Fintype.card Ω:ℝ)

theorem freq_mono {A B : Ω → Prop} (h : ∀ ω, A ω → B ω) : freq A ≤ freq B := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast card_le_card (monotone_filter_right _ (fun i _ => h i))

theorem freq_union (T : Finset I) (E : I → Ω → Prop) :
    freq (fun ω => ∃ i ∈ T, E i ω) ≤ ∑ i ∈ T, freq (E i) := by
  let F (i : I) := univ.filter (E i)
  let H : Ω → Prop := fun ω => ∃ i ∈ T, E i ω
  have sub : event H ⊆ T.biUnion F := by
    intro ω h
    obtain ⟨i,hi,e⟩ := mem_event.mp h
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,e⟩⟩
  unfold freq
  rw [← sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← Nat.cast_sum]
  exact Nat.cast_le.mpr ((card_le_card sub).trans card_biUnion_le)

theorem freq_pair (A B : Ω → Prop) :
    freq (fun ω => A ω ∨ B ω) ≤ freq A + freq B := by
  let H : Ω → Prop := fun ω => A ω ∨ B ω
  have sub : event H ⊆ univ.filter A ∪ univ.filter B := by
    simp [H, subset_iff,mem_event]
  unfold freq
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← Nat.cast_add]
  exact Nat.cast_le.mpr ((card_le_card sub).trans (card_union_le _ _))

theorem exists_avoid [Nonempty Ω] {A : Ω → Prop} (h : freq A < 1) : ∃ ω, ¬ A ω := by
  by_contra! e
  have : event A = univ := by ext; simp [mem_event,e]
  have hp : 0 < (Fintype.card Ω:ℝ) := by exact_mod_cast Fintype.card_pos
  simp [freq,this,hp.ne'] at h

end Place

end
end YanPengSparsePerfection.Turan
