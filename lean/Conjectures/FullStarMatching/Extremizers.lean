import Conjectures.FullStarMatching.Templates

/-!
# The structure of extremal triple systems

Every extremal system has a cover by `s` centers. Off the centers the link of each center is
`q`-partite, with few missing cross pairs.
-/

namespace FullStarMatching

open Finset
open scoped Classical

variable {V : Type*} [Fintype V] {s q m : ℕ}

/-- At each center `a` in `T` the map `c a` colors the points off `T` with `q` colors so that no
triple `{a, x, y}` of `H` has two points `x`, `y` of the same color. -/
def IsPartition (H : Finset (Finset V)) (T : Finset V) (c : V → V → Fin q) : Prop :=
  ∀ a ∈ T, ∀ x ∉ T, ∀ y ∉ T, ({a, x, y} : Finset V) ∈ H → c a x ≠ c a y

/-- The cross pairs of all links which are not in the links, as ordered pairs. -/
noncomputable def missingPairs (H : Finset (Finset V)) (T : Finset V) (c : V → V → Fin q) :
    Finset (V × V × V) :=
  univ.filter fun p => p.1 ∈ T ∧ p.2.1 ∉ T ∧ p.2.2 ∉ T ∧ c p.1 p.2.1 ≠ c p.1 p.2.2 ∧
    ({p.1, p.2.1, p.2.2} : Finset V) ∉ H

/-- Section 1: an extremal system is covered by `s` points. -/
theorem extremal_cover (hs : 1 ≤ s) (hq : 2 ≤ q) (hm : 100 * s ^ 2 ≤ m)
    (hV : Fintype.card V = m + s) {H : Finset (Finset V)} (hH : Admissible s q H)
    (hE : H.card = E s q m) : ∃ T : Finset V, T.card = s ∧ ∀ e ∈ H, ∃ a ∈ T, a ∈ e :=
  exists_cover hs hq hm hV hH (by rw [hE]; exact turan_le_E s m hq)

/-- The links of the centers of an extremal system. -/
theorem extremal_links (hs : 1 ≤ s) (hq : 2 ≤ q) (hm : 400 * s ^ 3 * q ^ 4 ≤ m)
    (hV : Fintype.card V = m + s) {H : Finset (Finset V)} (hH : Admissible s q H)
    (hE : H.card = E s q m) {T : Finset V} (hT : T.card = s) (hc : ∀ e ∈ H, ∃ a ∈ T, a ∈ e) :
    (∃ c : V → V → Fin q, IsPartition H T c) ∧
      ∀ c : V → V → Fin q, IsPartition H T c →
        (missingPairs H T c).card ≤ 2 * (16 * s ^ 5 * q ^ 4) := by
  obtain ⟨φ, S, h1, h2, h3, h4⟩ := exists_sys_of_cover (by omega : 1 ≤ q) hV hH.1 hH.2.1 T hT hc
  have hS : S.Ext q := ⟨h2, h3.trans hE⟩
  have hTφ : ∀ v, v ∈ T ↔ ∃ a, φ (.inl a) = v := by
    have h5 : univ.image (fun a : Fin s => φ (.inl a)) = T := by
      refine eq_of_subset_of_card_le (fun v hv => ?_) ?_
      · obtain ⟨a, -, rfl⟩ := mem_image.1 hv; exact h1 a
      · have hinj : Function.Injective fun a : Fin s => φ (.inl a) :=
          φ.injective.comp Sum.inl_injective
        rw [card_image_of_injective _ hinj, hT]; simp
    intro v; rw [← h5]; simp
  have hTφ' : ∀ v, v ∉ T → ∃ x, φ (.inr x) = v := by
    intro v hv
    obtain ⟨u, rfl⟩ := φ.surjective v
    rcases u with a | x
    · exact absurd (h1 a) hv
    · exact ⟨x, rfl⟩
  have hTr : ∀ x, φ (.inr x) ∉ T := by
    intro x hx
    obtain ⟨a, ha⟩ := (hTφ _).1 hx
    exact absurd (φ.injective ha) (by simp)
  have hG : ∀ a x y, ({φ (.inl a), φ (.inr x), φ (.inr y)} : Finset V) ∈ H ↔ (S.G a).Adj x y :=
    fun a x y => h4 _ _ _
  constructor
  · obtain ⟨c, hc⟩ := hS.partite hs hq hm
    refine ⟨fun v w => if h : ∃ a x, φ (.inl a) = v ∧ φ (.inr x) = w then
      c h.choose h.choose_spec.choose else ⟨0, by omega⟩, ?_⟩
    have key : ∀ a x, (if h : ∃ a' x', φ (.inl a') = φ (.inl a) ∧ φ (.inr x') = φ (.inr x) then
        c h.choose h.choose_spec.choose else ⟨0, by omega⟩) = c a x := by
      intro a x
      have h : ∃ a' x', φ (.inl a') = φ (.inl a) ∧ φ (.inr x') = φ (.inr x) := ⟨a, x, rfl, rfl⟩
      rw [dite_eq_left h]
      obtain ⟨k1, k2⟩ := h.choose_spec.choose_spec
      exact congrArg₂ c (Sum.inl_injective (φ.injective k1)) (Sum.inr_injective (φ.injective k2))
    intro a ha x hx y hy h
    obtain ⟨a, rfl⟩ := (hTφ a).1 ha
    obtain ⟨x, rfl⟩ := hTφ' x hx
    obtain ⟨y, rfl⟩ := hTφ' y hy
    simp only [key]
    exact hc a x y ((hG a x y).1 h)
  · intro c hc
    let c' : Fin s → Fin m → Fin q := fun a x => c (φ (.inl a)) (φ (.inr x))
    have hc' : S.Proper c' := fun a x y h =>
      hc _ (h1 a) _ (hTr x) _ (hTr y) ((hG a x y).2 h)
    have k1 := Sys.sum_wx_le (by omega) hc'
    have k2 := hS.W_bound hs hq hm
    have k3 : (missingPairs H T c).card ≤ ∑ x, S.wx c' x := by
      have e1 : ∑ x, S.wx c' x = (univ.filter fun p : Fin s × Fin m × Fin m =>
          c' p.1 p.2.1 ≠ c' p.1 p.2.2 ∧ ¬ (S.G p.1).Adj p.2.1 p.2.2).card := by
        simp only [Sys.wx, miss]
        rw [sum_comm, card_filter, Fintype.sum_prod_type]
        refine sum_congr rfl fun a _ => ?_
        rw [Fintype.sum_prod_type]
        exact sum_congr rfl fun x _ => card_filter _ _
      rw [e1]
      refine card_le_card_of_surjOn
        (fun p : Fin s × Fin m × Fin m => (φ (.inl p.1), φ (.inr p.2.1), φ (.inr p.2.2))) ?_
      rintro ⟨a, x, y⟩ hp
      obtain ⟨p1, p2, p3, p4, p5⟩ := (mem_filter.1 hp).2
      obtain ⟨a, rfl⟩ := (hTφ a).1 p1
      obtain ⟨x, rfl⟩ := hTφ' x p2
      obtain ⟨y, rfl⟩ := hTφ' y p3
      exact ⟨(a, x, y), mem_filter.2 ⟨mem_univ _, p4, fun h => p5 ((hG a x y).2 h)⟩, rfl⟩
    have k4 : ((missingPairs H T c).card : ℝ) ≤ ∑ x, (S.wx c' x : ℝ) := by exact_mod_cast k3
    have k5 : ((missingPairs H T c).card : ℝ) ≤ ((2 * (16 * s ^ 5 * q ^ 4) : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast k5

end FullStarMatching
