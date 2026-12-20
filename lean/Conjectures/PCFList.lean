import Conjectures.PCFApplyOrdinary

/-! Restricting the ambient color type to the union of the input lists.
This removes any finiteness assumption on the universe of colors. -/

namespace PCF

open Finset

def AnyLists (b γ K : ℝ) (d : ℕ) : Prop :=
  ∀ Δ : ℕ, d ≤ Δ →
    ∀ {V : Type} [Fintype V] [DecidableEq V] (N : V → Finset V), Simple N →
      (∀ x, (N x).card ≤ Δ) →
    ∀ {C : Type} [DecidableEq C] (A : V → Finset C),
      (∀ h : ℕ, 1 ≤ h → (h:ℝ) ≤ b*Δ → (∀ x, h*Δ < (A x).card) →
        ∃ c, PCFColor N A h c) ∧
      ((∀ x, Δ < (A x).card) → ∃ c, Coloring N A c ∧
        ∀ v, K * Real.log Δ ≤ ((N v).card:ℝ) → γ*(N v).card ≤ ((witnesses c (N v)).card:ℝ))

theorem Lists.any {b γ K : ℝ} {d : ℕ} (h : Lists b γ K d) :
    AnyLists b γ K d := by
  intro Δ hd V _ _ N sn deg C _ A
  let U := univ.biUnion A
  let D (x : V) : Finset ↥U := univ.filter fun c => c.val ∈ A x
  have img (x : V) : (D x).image Subtype.val = A x := by
    ext c
    constructor
    · intro hc
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hc
      exact (mem_filter.mp hy).2
    intro hc
    have hu : c ∈ U := mem_biUnion.mpr ⟨x,mem_univ _,hc⟩
    exact mem_image.mpr ⟨⟨c,hu⟩,mem_filter.mpr ⟨mem_univ _,hc⟩,rfl⟩
  have size (x : V) : (D x).card = (A x).card :=
    (card_image_of_injective (D x) Subtype.val_injective).symm.trans (congrArg card (img x))
  have proper (f : V → ↥U) (ok : Coloring N D f) :
      Coloring N A (fun x => (f x).val) :=
    ⟨fun x => (mem_filter.mp (ok.1 x)).2,
      fun x y adj eq => ok.2 x y adj (Subtype.ext eq)⟩
  have witness (f : V → ↥U) (v : V) :
      witnesses (fun x => (f x).val) (N v) = witnesses f (N v) := by
    ext i
    rw [mem_witnesses,mem_witnesses]
    refine and_congr_right fun _ => ⟨?_,?_⟩
    · exact fun u j hj e => u j hj (congrArg Subtype.val e)
    exact fun u j hj e => u j hj (Subtype.ext e)
  obtain ⟨small,big⟩ := h Δ hd N sn deg D
  constructor
  · intro t ht cap lists
    obtain ⟨f,hf,ok⟩ := small t ht cap (fun x => by rw [size]; exact lists x)
    exact ⟨_,proper f hf,fun x => by rw [witness]; exact ok x⟩
  intro lists
  obtain ⟨f,hf,ok⟩ := big (fun x => by rw [size]; exact lists x)
  exact ⟨_,proper f hf,fun x => by rw [witness]; exact ok x⟩

end PCF
