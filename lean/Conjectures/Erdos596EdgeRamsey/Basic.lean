import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Pigeonhole
import Mathlib.SetTheory.Cardinal.Regular

/-!
# Edge Ramsey relations with arbitrary palettes: definitions and tools

Definitions for the finite-pair form of Erdős Problem 596, a principle of choice along a
well-founded relation, and a few facts about cardinals.
-/

namespace Erdos596EdgeRamsey

open SimpleGraph Cardinal

universe u v w

/-- `G` arrows `H` for the palette `L`: every coloring of the edges of `G` with colors in `L` is
constant on the edges of some copy of `H` in `G`. A copy is an injective homomorphism. -/
def Arrows {V : Type*} {W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) (L : Type*) : Prop :=
  ∀ c : G.edgeSet → L, ∃ (f : Copy H G) (d : L), ∀ e : H.edgeSet, c (f.mapEdgeSet e) = d

/-- The premise of Problem 596: for every positive number `n` of colors there is an `F`-free graph
that arrows `H` for `n` colors. Hosts have their vertices in `Type u`. -/
def FinitePremise {W : Type v} {W' : Type w} (F : SimpleGraph W) (H : SimpleGraph W') : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ (V : Type u) (G : SimpleGraph V), F.Free G ∧ Arrows G H (Fin n)

/-- The conclusion of Problem 596: there is an `F`-free graph that arrows `H` for countably many
colors. -/
def CountableConclusion {W : Type v} {W' : Type w} (F : SimpleGraph W) (H : SimpleGraph W') :
    Prop :=
  ∃ (V : Type u) (G : SimpleGraph V), F.Free G ∧ Arrows G H ℕ

/-- The pair `(F, H)` is exceptional if the finite premise holds and the countable conclusion
fails. -/
def Exceptional {W : Type v} {W' : Type w} (F : SimpleGraph W) (H : SimpleGraph W') : Prop :=
  FinitePremise.{u} F H ∧ ¬ CountableConclusion.{u} F H

lemma Arrows.of_embedding {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {L L' : Type*}
    [Nonempty L'] (h : Arrows G H L) (i : L' ↪ L) : Arrows G H L' := by
  intro c
  obtain ⟨f, d, hd⟩ := h fun e => i (c e)
  refine ⟨f, Function.invFun i d, fun e => ?_⟩
  rw [← hd e, Function.leftInverse_invFun i.injective]

lemma Arrows.of_contained {V W W' : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {H' : SimpleGraph W'} {L : Type*} (h : Arrows G H L) (hH : H' ⊑ H) : Arrows G H' L := by
  intro c
  obtain ⟨g⟩ := hH
  obtain ⟨f, d, hd⟩ := h c
  refine ⟨f.comp g, d, fun e => ?_⟩
  rw [← hd (g.mapEdgeSet e)]
  congr 1
  apply Subtype.ext
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind
  rfl

/-- A graph that arrows a target for some nonempty palette contains it. -/
lemma Arrows.contained {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {L : Type*}
    [Nonempty L] (h : Arrows G H L) : H ⊑ G :=
  let ⟨f, _⟩ := h fun _ => Classical.arbitrary L
  ⟨f⟩

/-- To show that the graph of a relation without loops arrows `H`, color the related pairs. -/
lemma arrows_fromRel {V W : Type*} {L : Type*} [Nonempty L] {E : V → V → Prop}
    (hE : ∀ x y, E x y → ¬ E y x) {H : SimpleGraph W}
    (h : ∀ c : V → V → L, ∃ (f : W → V) (d : L), Function.Injective f ∧ ∀ u v, H.Adj u v →
      (E (f u) (f v) ∧ c (f u) (f v) = d) ∨ (E (f v) (f u) ∧ c (f v) (f u) = d)) :
    Arrows (fromRel E) H L := by
  classical
  intro c
  have hne : ∀ x y, E x y → x ≠ y := fun x y hxy e => hE x y hxy (by subst e; exact hxy)
  have hadj : ∀ x y, E x y → (fromRel E).Adj x y := fun x y hxy =>
    (fromRel_adj _ _ _).2 ⟨hne x y hxy, Or.inl hxy⟩
  obtain ⟨f, d, hf, hd⟩ := h fun x y =>
    if hxy : E x y then c ⟨s(x, y), hadj x y hxy⟩ else Classical.arbitrary L
  refine ⟨⟨⟨f, fun {u v} huv => ?_⟩, hf⟩, d, ?_⟩
  · rcases hd u v huv with h | h
    · exact hadj _ _ h.1
    · exact (hadj _ _ h.1).symm
  · rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      rcases hd u v he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [dite_eq_left h1] at h2
        exact h2
      · rw [dite_eq_left h1] at h2
        exact (congrArg c (Subtype.ext Sym2.eq_swap)).trans h2

/-- The coloring of ordered pairs given by a coloring of the edges. -/
noncomputable def pairColor {V L : Type*} [Nonempty L] {G : SimpleGraph V} (c : G.edgeSet → L)
    (x y : V) : L :=
  open scoped Classical in
  if h : G.Adj x y then c ⟨s(x, y), h⟩ else Classical.arbitrary L

lemma pairColor_eq {V L : Type*} [Nonempty L] {G : SimpleGraph V} (c : G.edgeSet → L) {x y : V}
    (h : G.Adj x y) : pairColor c x y = c ⟨s(x, y), h⟩ := dite_eq_left h

lemma pairColor_comm {V L : Type*} [Nonempty L] {G : SimpleGraph V} (c : G.edgeSet → L) (x y : V) :
    pairColor c x y = pairColor c y x := by
  by_cases h : G.Adj x y
  · rw [pairColor_eq c h, pairColor_eq c h.symm]
    congr 1
    exact Subtype.ext Sym2.eq_swap
  · rw [pairColor, pairColor, dite_eq_right h, dite_eq_right fun h' => h h'.symm]

/-- Arrowing for colorings of ordered pairs that do not depend on the order. -/
lemma Arrows.exists_pair {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {L : Type*}
    (h : Arrows G H L) (c : V → V → L) (hc : ∀ x y, c x y = c y x) :
    ∃ (f : Copy H G) (d : L), ∀ x y, H.Adj x y → c (f x) (f y) = d := by
  obtain ⟨f, d, hd⟩ := h fun e => Sym2.lift ⟨c, hc⟩ e.1
  exact ⟨f, d, fun x y hxy => hd ⟨s(x, y), hxy⟩⟩

lemma arrows_of_pair {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {L : Type*} [Nonempty L]
    (h : ∀ c : V → V → L, (∀ x y, c x y = c y x) →
      ∃ (f : Copy H G) (d : L), ∀ x y, H.Adj x y → c (f x) (f y) = d) : Arrows G H L := by
  intro c
  obtain ⟨f, d, hd⟩ := h (pairColor c) (pairColor_comm c)
  refine ⟨f, d, ?_⟩
  rintro ⟨e, he⟩
  induction e using Sym2.ind with
  | _ x y =>
    exact (pairColor_eq c (f.toHom.map_adj he)).symm.trans (hd x y he)

/-! ## Choice along a well-founded relation -/

/-- The family `s` before stage `k`. -/
noncomputable def before {I S : Type*} (r : I → I → Prop) (s₀ : S) (s : I → S) (k j : I) : S :=
  open scoped Classical in if r j k then s j else s₀

lemma before_of {I S : Type*} {r : I → I → Prop} {s₀ : S} {s : I → S} {k j : I} (h : r j k) :
    before r s₀ s k j = s j := ite_eq_left h

/-- If at every stage some datum is good for the data of the earlier stages, then there is a
family that is good at every stage. -/
lemma exists_stages {I S : Type*} {r : I → I → Prop} (hr : WellFounded r) (s₀ : S)
    (P : I → (I → S) → S → Prop) (h : ∀ k s, ∃ x, P k s x) :
    ∃ s : I → S, ∀ k, P k (before r s₀ s k) (s k) := by
  classical
  choose g hg using h
  let F : ∀ k, (∀ j, r j k → S) → S := fun k f => g k fun j => if h : r j k then f j h else s₀
  refine ⟨hr.fix F, fun k => ?_⟩
  have h1 : hr.fix F k = g k (before r s₀ (hr.fix F) k) := by
    rw [hr.fix_eq]
    rfl
  rw [h1]
  exact hg _ _

/-! ## Cardinals -/

/-- A well-ordered type whose initial segments have smaller cardinality than `κ`. -/
abbrev Ini (κ : Cardinal.{u}) : Type u := κ.ord.ToType

lemma mk_ini (κ : Cardinal.{u}) : #(Ini κ) = κ := by simp

lemma mk_Iio_ini {κ : Cardinal.{u}} (a : Ini κ) : #(Set.Iio a) < κ := by
  simpa using Cardinal.mk_Iio_lt a

/-- Every type carries a well-order all of whose proper initial segments are smaller. -/
lemma exists_short_order (α : Type u) : ∃ (κ : Cardinal.{u}) (_ : α ≃ Ini κ), κ = #α := by
  obtain ⟨e⟩ := Cardinal.eq.1 (mk_ini #α).symm
  exact ⟨#α, e, rfl⟩

/-- A map from a set of regular infinite cardinality to a smaller set has a fiber of full
cardinality. -/
lemma exists_big_fiber {α β : Type u} {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hα : #α = κ)
    (hβ : #β < κ) (f : α → β) : ∃ b, #(f ⁻¹' {b}) = κ := by
  obtain ⟨b, hb⟩ := Cardinal.infinite_pigeonhole f (hα ▸ hκ.aleph0_le) (by rwa [hα, hκ.cof_ord])
  exact ⟨b, hb.trans hα⟩

end Erdos596EdgeRamsey
