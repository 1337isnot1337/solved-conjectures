import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

/-!
# Graph packing: definitions, partial packings and their completion

Two graphs `G` and `H` with vertex types of the same size pack when a bijection of the vertices
sends every edge of `G` to a non-edge of `H`. Partial packings are finite sets of pairs.
-/

open Finset

namespace ZakGraphPacking

open SimpleGraph
open scoped Classical

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

variable {α β : Type*} [Fintype α] [Fintype β]

/-- The graphs `G` and `H` pack: a bijection of the vertices takes edges of `G` to non-edges of
`H`. -/
def Packs {α β : Type*} (G : SimpleGraph α) (H : SimpleGraph β) : Prop :=
  ∃ f : α ≃ β, ∀ x y, G.Adj x y → ¬ H.Adj (f x) (f y)

lemma Packs.symm {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β} (h : Packs G H) :
    Packs H G := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f.symm, fun x y hxy hadj => hf _ _ hadj (by simpa using hxy)⟩

lemma Packs.of_iso {α β α' β' : Type*} {G : SimpleGraph α} {H : SimpleGraph β}
    {G' : SimpleGraph α'} {H' : SimpleGraph β'} (e : G ≃g G') (e' : H ≃g H')
    (h : Packs G' H') : Packs G H := by
  obtain ⟨f, hf⟩ := h
  refine ⟨(e.toEquiv.trans f).trans e'.toEquiv.symm, fun x y hxy hadj => ?_⟩
  refine hf (e x) (e y) (e.map_adj_iff.mpr hxy) ?_
  have := e'.map_adj_iff.mpr hadj
  have h1 : ∀ z, e' (e'.toEquiv.symm z) = z := fun z => e'.toEquiv.apply_symm_apply z
  change H'.Adj (e' (e'.toEquiv.symm (f (e x)))) (e' (e'.toEquiv.symm (f (e y)))) at this
  rwa [h1, h1] at this

/-- A set of pairs which is injective on both sides and has no edge clash. -/
structure IsPP (G : SimpleGraph α) (H : SimpleGraph β) (P : Finset (α × β)) : Prop where
  fst_inj : ∀ p ∈ P, ∀ q ∈ P, p.1 = q.1 → p = q
  snd_inj : ∀ p ∈ P, ∀ q ∈ P, p.2 = q.2 → p = q
  no_clash : ∀ p ∈ P, ∀ q ∈ P, G.Adj p.1 q.1 → ¬ H.Adj p.2 q.2

/-- Vertices of the first graph not yet paired. -/
def freeL (P : Finset (α × β)) : Finset α := univ.filter fun x => ∀ p ∈ P, p.1 ≠ x

/-- Vertices of the second graph not yet paired. -/
def freeR (P : Finset (α × β)) : Finset β := univ.filter fun y => ∀ p ∈ P, p.2 ≠ y

variable {G : SimpleGraph α} {H : SimpleGraph β} {P : Finset (α × β)}

lemma mem_freeL {x : α} : x ∈ freeL P ↔ ∀ p ∈ P, p.1 ≠ x := by simp [freeL]
lemma mem_freeR {y : β} : y ∈ freeR P ↔ ∀ p ∈ P, p.2 ≠ y := by simp [freeR]

lemma not_mem_freeL {x : α} : x ∉ freeL P ↔ ∃ y, (x, y) ∈ P := by
  rw [mem_freeL]; push Not
  exact ⟨fun ⟨p, hp, h⟩ => ⟨p.2, by rw [← h]; exact hp⟩, fun ⟨y, h⟩ => ⟨_, h, rfl⟩⟩

lemma IsPP.empty : IsPP G H ∅ := ⟨by simp, by simp, by simp⟩

lemma IsPP.card_freeL (h : IsPP G H P) : (freeL P).card + P.card = Fintype.card α := by
  have h1 : (P.image Prod.fst).card = P.card := card_image_of_injOn fun p hp q hq e =>
    h.fst_inj p hp q hq e
  have h2 : freeL P = (P.image Prod.fst)ᶜ := by ext x; simp [mem_freeL]; grind
  rw [h2, ← h1, card_compl]
  have := card_le_univ (P.image Prod.fst)
  omega

lemma IsPP.card_freeR (h : IsPP G H P) : (freeR P).card + P.card = Fintype.card β := by
  have h1 : (P.image Prod.snd).card = P.card := card_image_of_injOn fun p hp q hq e =>
    h.snd_inj p hp q hq e
  have h2 : freeR P = (P.image Prod.snd)ᶜ := by ext x; simp [mem_freeR]; grind
  rw [h2, ← h1, card_compl]
  have := card_le_univ (P.image Prod.snd)
  omega

lemma IsPP.insert (h : IsPP G H P) {x : α} {y : β} (hx : x ∈ freeL P) (hy : y ∈ freeR P)
    (hc : ∀ p ∈ P, G.Adj p.1 x → ¬ H.Adj p.2 y) : IsPP G H (insert (x, y) P) := by
  rw [mem_freeL] at hx
  rw [mem_freeR] at hy
  refine ⟨?_, ?_, ?_⟩
  · intro p hp q hq e
    rcases mem_insert.mp hp with rfl | hp <;> rcases mem_insert.mp hq with rfl | hq
    · rfl
    · exact absurd e.symm (hx q hq)
    · exact absurd e (hx p hp)
    · exact h.fst_inj p hp q hq e
  · intro p hp q hq e
    rcases mem_insert.mp hp with rfl | hp <;> rcases mem_insert.mp hq with rfl | hq
    · rfl
    · exact absurd e.symm (hy q hq)
    · exact absurd e (hy p hp)
    · exact h.snd_inj p hp q hq e
  · intro p hp q hq e
    rcases mem_insert.mp hp with rfl | hp <;> rcases mem_insert.mp hq with rfl | hq
    · exact absurd e G.irrefl
    · exact fun e' => hc q hq e.symm e'.symm
    · exact hc p hp e
    · exact h.no_clash p hp q hq e

/-- Exchange the two sides of a set of pairs. -/
def flip (P : Finset (α × β)) : Finset (β × α) := P.map (Equiv.prodComm α β).toEmbedding

@[simp] lemma mem_flip {p : β × α} : p ∈ flip P ↔ (p.2, p.1) ∈ P := by
  constructor
  · intro h
    obtain ⟨q, hq, rfl⟩ := mem_map.mp h
    exact hq
  · intro h
    exact mem_map.mpr ⟨_, h, rfl⟩

@[simp] lemma card_flip : (flip P).card = P.card := card_map _

@[simp] lemma flip_flip : flip (flip P) = P := by ext; simp

@[simp] lemma freeL_flip : freeL (flip P) = freeR P := by
  ext x; simp only [mem_freeL, mem_freeR, mem_flip]
  exact ⟨fun h p hp => h (p.2, p.1) hp, fun h p hp => h (p.2, p.1) hp⟩

@[simp] lemma freeR_flip : freeR (flip P) = freeL P := by
  ext x; simp only [mem_freeL, mem_freeR, mem_flip]
  exact ⟨fun h p hp => h (p.2, p.1) hp, fun h p hp => h (p.2, p.1) hp⟩

lemma IsPP.flip (h : IsPP G H P) : IsPP H G (flip P) := by
  refine ⟨fun p hp q hq e => ?_, fun p hp q hq e => ?_, fun p hp q hq e e' => ?_⟩
  · rw [mem_flip] at hp hq
    have := h.snd_inj _ hp _ hq e
    simp only [Prod.mk.injEq] at this
    exact Prod.ext this.2 this.1
  · rw [mem_flip] at hp hq
    have := h.fst_inj _ hp _ hq e
    simp only [Prod.mk.injEq] at this
    exact Prod.ext this.2 this.1
  · rw [mem_flip] at hp hq
    exact h.no_clash _ hp _ hq e' e

/-- A set of pairs, injective on both sides, extends to a bijection which in addition maps a set
`A` of free vertices into a set `B` of free vertices of at least the same size. -/
lemma exists_equiv (h : IsPP G H P) (hc : Fintype.card α = Fintype.card β) {A : Finset α}
    {B : Finset β} (hA : A ⊆ freeL P) (hB : B ⊆ freeR P) (hAB : A.card ≤ B.card) :
    ∃ f : α ≃ β, (∀ p ∈ P, f p.1 = p.2) ∧ ∀ a ∈ A, f a ∈ B := by
  rcases isEmpty_or_nonempty β with hβ | hβ
  · have : IsEmpty α := Fintype.card_eq_zero_iff.mp (by rw [hc]; exact Fintype.card_eq_zero)
    exact ⟨Equiv.equivOfIsEmpty _ _, fun p => isEmptyElim p.1, fun a => isEmptyElim a⟩
  obtain ⟨g, hg⟩ : ∃ g : α → β, (∀ a ∈ A, g a ∈ B) ∧ Set.InjOn g A := by
    obtain ⟨e⟩ : Nonempty (A ↪ B) := Function.Embedding.nonempty_of_card_le (by simpa using hAB)
    refine ⟨fun a => if ha : a ∈ A then (e ⟨a, ha⟩).1 else Classical.arbitrary β,
      fun a ha => ?_, fun a ha b hb hab => ?_⟩
    · simp only [dite_eq_left ha]; exact (e ⟨a, ha⟩).2
    · rw [mem_coe] at ha hb
      simp only [dite_eq_left ha, dite_eq_left hb] at hab
      exact congrArg Subtype.val (e.injective (Subtype.ext hab))
  let F : α → β := fun x => if h : ∃ y, (x, y) ∈ P then h.choose else g x
  have F1 : ∀ p ∈ P, F p.1 = p.2 := fun p hp => by
    have hex : ∃ y, (p.1, y) ∈ P := ⟨p.2, hp⟩
    have : F p.1 = hex.choose := dite_eq_left hex
    rw [this]
    have := h.fst_inj _ hex.choose_spec _ hp rfl
    exact congrArg Prod.snd this
  have F2 : ∀ a ∈ A, F a = g a := fun a ha => dite_eq_right fun hex => not_mem_freeL.mpr hex (hA ha)
  have hinj : Set.InjOn F ↑(P.image Prod.fst ∪ A) := by
    intro x hx y hy e
    rw [mem_coe, mem_union, mem_image] at hx hy
    rcases hx with ⟨p, hp, rfl⟩ | hx <;> rcases hy with ⟨q, hq, rfl⟩ | hy
    · rw [F1 p hp, F1 q hq] at e
      rw [h.snd_inj p hp q hq e]
    · rw [F1 p hp, F2 y hy] at e
      exact absurd e (mem_freeR.mp (hB (hg.1 y hy)) p hp)
    · rw [F1 q hq, F2 x hx] at e
      exact absurd e.symm (mem_freeR.mp (hB (hg.1 x hx)) q hq)
    · rw [F2 x hx, F2 y hy] at e
      exact hg.2 hx hy e
  obtain ⟨f, hf⟩ := Set.MapsTo.exists_equiv_extend_of_card_eq (t := (univ : Finset β))
    (by rw [card_univ]; exact hc) (s := ↑(P.image Prod.fst ∪ A)) (f := F)
    (fun x _ => by simp) hinj
  let u : (univ : Finset β) ≃ β := ⟨fun x => x.1, fun x => ⟨x, mem_univ _⟩, fun _ => rfl,
    fun _ => rfl⟩
  refine ⟨f.trans u, fun p hp => ?_, fun a ha => ?_⟩
  · have := hf p.1 (by
      rw [mem_coe, mem_union]; exact Or.inl (mem_image_of_mem _ hp))
    exact this.trans (F1 p hp)
  · have : (f.trans u) a = F a := hf a (by rw [mem_coe, mem_union]; exact Or.inr ha)
    rw [this, F2 a ha]
    exact hg.1 a ha

end

end ZakGraphPacking
