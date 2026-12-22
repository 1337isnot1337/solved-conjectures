import Conjectures.UlamDefs

namespace Ulam
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type}

def Matching (M : System V) := (↑M : Set (Finset V)).PairwiseDisjoint id

variable [DecidableEq V] {A B M : System V} {x : V} {p : Finset V}

def link (A : System V) (x : V) :=
  (A.filter fun e => x ∈ e).image fun e => e.erase x

def degree (A : System V) (x : V) := (A.filter fun e => x ∈ e).card

def codegree (A : System V) (p : Finset V) := (A.filter fun e => p ⊆ e).card

theorem mem_link : p ∈ link A x ↔ x ∉ p ∧ insert x p ∈ A := by
  constructor
  · intro h
    obtain ⟨e,he,rfl⟩ := mem_image.mp h
    obtain ⟨a,b⟩ := mem_filter.mp he
    exact ⟨notMem_erase _ _,by rwa [insert_erase b]⟩
  · rintro ⟨hx,h⟩
    exact mem_image.mpr ⟨_,mem_filter.mpr ⟨h,mem_insert_self _ _⟩,erase_insert hx⟩

theorem link_mono (ab : A ⊆ B) (x : V) : link A x ⊆ link B x := by
  intro p hp
  obtain ⟨a,b⟩ := mem_link.mp hp
  exact mem_link.mpr ⟨a,ab b⟩

theorem codegree_mono (ab : A ⊆ B) (p : Finset V) : codegree A p ≤ codegree B p :=
  card_le_card (filter_subset_filter _ ab)

theorem Triple.pair (h : Triple A) (hp : p ∈ link A x) : p.card = 2 := by
  obtain ⟨a,b⟩ := mem_link.mp hp
  have e := h _ b
  rw [card_insert_of_notMem a] at e
  omega

theorem degree_link (A : System V) (x : V) : degree A x = (link A x).card := by
  symm
  apply card_image_of_injOn
  intro e he f hf eq
  change e.erase x = f.erase x at eq
  rw [← insert_erase (mem_filter.mp he).2, ← insert_erase (mem_filter.mp hf).2, eq]

def StarBound (A : System V) (s : ℕ) : Prop :=
  ∀ (x : V) (M : System V), M ⊆ link A x → Matching M → M.card ≤ s

theorem StarBound.mono {s : ℕ} (h : StarBound B s) (ab : A ⊆ B) : StarBound A s :=
  fun x M sub hm => h x M (sub.trans (link_mono ab x)) hm

end
end Ulam
