import Conjectures.KrillMinorClass.Stationary

/-!
# Disjoint stationary sets

A short case of Solovay's theorem: a regular uncountable cardinal `κ` has `κ` pairwise disjoint
stationary subsets that consist of points of cofinality `ω`.
-/

universe u

open Cardinal Order Set

namespace KrillTreeErdosPosa

open KrillMinorClass

theorem isRegularCardinalOrder_ord {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    IsRegularCardinalOrder κ.ord.ToType :=
  ⟨by rw [Ordinal.type_toType, Ordinal.cof_toType, hκ.cof_ord]⟩

variable {M : Type u} [LinearOrder M] [WellFoundedLT M] [IsRegularCardinalOrder M]

theorem exists_disjoint_stationary (hM : ℵ₀ < #M) :
    ∃ S : M → Set M, (∀ x, IsStationary (S x)) ∧ (∀ x, ∀ d ∈ S x, CofOmega d) ∧
      ∀ x y, x ≠ y → Disjoint (S x) (S y) := by
  classical
  have hη : ∀ d : M, ∃ f : ℕ → M, CofOmega d → StrictMono f ∧ IsLUB (range f) d := fun d => by
    by_cases h : CofOmega d
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨fun _ => d, fun h' => absurd h' h⟩
  choose η hη using hη
  obtain ⟨n, hn⟩ : ∃ n, ∀ b, IsStationary {d | CofOmega d ∧ b ≤ η d n} := by
    by_contra hcon
    push Not at hcon
    choose b hb using hcon
    obtain ⟨c, hc⟩ := exists_upper (range b) ((countable_range b).le_aleph0.trans_lt hM)
    have h1 : ¬ IsStationary (⋃ n : ULift.{u} ℕ, {d | CofOmega d ∧ b n.down ≤ η d n.down}) := by
      rw [isStationary_iUnion_iff (cof_ne hM) (by simpa [cof_eq_cardinalMk] using hM)]
      rintro ⟨n, hn⟩
      exact hb _ hn
    refine h1 ((stationary_inter_club hM (stationary_cofOmega hM) (isClub_Ioi hM c)).mono ?_)
    rintro d ⟨hd, hcd⟩
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ := (lt_isLUB_iff (hη d hd).2).1 hcd
    exact mem_iUnion.2 ⟨⟨n⟩, hd, ((hc _ ⟨n, rfl⟩).trans hn).le⟩
  let A : Set M := {a | IsStationary {d | CofOmega d ∧ η d n = a}}
  have hA : ∀ b, ∃ a ∈ A, b ≤ a := by
    intro b
    obtain ⟨a, ha⟩ := exists_isStationary_preimage_singleton (f := fun d => η d n) (cof_ne hM)
      (hn b) fun d hd => ((hη d hd.1).1 n.lt_succ_self).trans_le ((hη d hd.1).2.1 ⟨n + 1, rfl⟩)
    obtain ⟨d, hd⟩ := ha.nonempty
    refine ⟨a, ha.mono ?_, ?_⟩
    · rintro d ⟨h1, h2⟩; exact ⟨h1.1, h2⟩
    · have h2 : η d n = a := hd.2
      exact h2 ▸ hd.1.2
  have hA' : #M ≤ #A := by
    by_contra h
    obtain ⟨b, hb⟩ := exists_upper A (not_le.1 h)
    obtain ⟨a, ha, hba⟩ := hA b
    exact (hb a ha).not_ge hba
  obtain ⟨j⟩ := hA'
  refine ⟨fun x => {d | CofOmega d ∧ η d n = j x}, fun x => (j x).2, fun x d hd => hd.1,
    fun x y hxy => Set.disjoint_left.2 ?_⟩
  rintro d ⟨-, h1⟩ ⟨-, h2⟩
  exact hxy (j.injective (Subtype.ext (h1.symm.trans h2)))

end KrillTreeErdosPosa
