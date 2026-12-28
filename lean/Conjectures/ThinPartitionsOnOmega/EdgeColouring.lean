import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Set.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.BigOperators

/-!
# Kőnig's edge colouring theorem

A finite bipartite multigraph is given by its type `E` of edges and the two maps to the end points.
If all degrees are at most `m`, then the edges have a proper colouring with `m` colours
(`exists_edgeColouring`). The regular case is by induction on `m`, with a perfect matching from
Hall's theorem, and the general case is reduced to it by doubling the graph.
-/

open Finset

namespace ThinPartitionsOnOmega

theorem card_filter_mem_eq {E V : Type*} [DecidableEq V] (l : E → V) (A : Finset V) (m : ℕ)
    (S : Finset E) (hl : ∀ v, #{e ∈ S | l e = v} = m) : #{e ∈ S | l e ∈ A} = #A * m := by
  have h : (({e ∈ S | l e ∈ A} : Finset E) : Set E).MapsTo l A := fun e he =>
    (mem_filter.mp (mem_coe.mp he)).2
  rw [card_eq_sum_card_fiberwise h, sum_const_nat]
  intro v hv
  rw [filter_filter, ← hl v]
  congr 1
  ext e
  simp only [mem_filter]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h.2 ▸ hv, h.2⟩⟩

/-- The regular case: `S` is a set of edges in which all degrees on both sides are `m`. -/
theorem exists_edgeColouring_regular {E V : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]
    (l r : E → V) (m : ℕ) (S : Finset E) (hl : ∀ v, #{e ∈ S | l e = v} = m)
    (hr : ∀ v, #{e ∈ S | r e = v} = m) :
    ∃ d : E → ℕ, (∀ e ∈ S, d e < m) ∧
      ∀ e ∈ S, ∀ e' ∈ S, e ≠ e' → l e = l e' ∨ r e = r e' → d e ≠ d e' := by
  induction m generalizing S with
  | zero =>
    have h : ∀ e, e ∉ S := fun e he => by
      have := card_eq_zero.mp (hl (l e))
      exact (this.le (mem_filter.mpr ⟨he, rfl⟩) : e ∈ (∅ : Finset E)) |> notMem_empty e
    exact ⟨fun _ => 0, fun e he => (h e he).elim, fun e he => (h e he).elim⟩
  | succ m ih =>
    -- a perfect matching
    obtain ⟨f, hf, hfr⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective
      fun v => {e ∈ S | l e = v}.image r).mp (by
        intro A
        have h1 : #{e ∈ S | l e ∈ A} = #A * (m + 1) :=
          card_filter_mem_eq l A (m + 1) S hl
        have h2 : #{e ∈ S | r e ∈ A.biUnion fun v => {e ∈ S | l e = v}.image r} =
            #(A.biUnion fun v => {e ∈ S | l e = v}.image r) * (m + 1) :=
          card_filter_mem_eq r _ (m + 1) S hr
        have h3 : #{e ∈ S | l e ∈ A} ≤
            #{e ∈ S | r e ∈ A.biUnion fun v => {e ∈ S | l e = v}.image r} := by
          refine card_le_card fun e he => ?_
          obtain ⟨h4, h5⟩ := mem_filter.mp he
          exact mem_filter.mpr ⟨h4, mem_biUnion.mpr ⟨l e, h5, mem_image_of_mem r
            (mem_filter.mpr ⟨h4, rfl⟩)⟩⟩
        rw [h1, h2] at h3
        exact Nat.le_of_mul_le_mul_right h3 m.succ_pos)
    choose e he hre using fun v => mem_image.mp (hfr v)
    have heS : ∀ v, e v ∈ S := fun v => (mem_filter.mp (he v)).1
    have hle : ∀ v, l (e v) = v := fun v => (mem_filter.mp (he v)).2
    have hfs : Function.Surjective f := Finite.injective_iff_surjective.mp hf
    have hei : Function.Injective e := fun v w h => by rw [← hle v, h, hle]
    -- the other edges
    let S' := S \ univ.image e
    have hS' : ∀ x, x ∈ S' ↔ x ∈ S ∧ ∀ v, e v ≠ x := fun x => by simp [S']
    have hl' : ∀ v, #{x ∈ S' | l x = v} = m := fun v => by
      have : {x ∈ S' | l x = v} = {x ∈ S | l x = v}.erase (e v) := by
        ext x
        simp only [mem_filter, hS', mem_erase]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          exact ⟨(h2 v).symm, h1, h3⟩
        · rintro ⟨h1, h2, h3⟩
          refine ⟨⟨h2, fun w hw => h1 ?_⟩, h3⟩
          rw [← hw, hle] at h3
          rw [← hw, h3]
      rw [this, card_erase_of_mem (he v), hl, Nat.add_sub_cancel]
    have hr' : ∀ v, #{x ∈ S' | r x = v} = m := fun v => by
      obtain ⟨w, rfl⟩ := hfs v
      have : {x ∈ S' | r x = f w} = {x ∈ S | r x = f w}.erase (e w) := by
        ext x
        simp only [mem_filter, hS', mem_erase]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          exact ⟨(h2 w).symm, h1, h3⟩
        · rintro ⟨h1, h2, h3⟩
          refine ⟨⟨h2, fun u hu => h1 ?_⟩, h3⟩
          rw [← hu, hre] at h3
          rw [← hu, hf h3]
      rw [this, card_erase_of_mem (mem_filter.mpr ⟨heS w, hre w⟩), hr, Nat.add_sub_cancel]
    obtain ⟨d, hd, hdp⟩ := ih S' hl' hr'
    classical
    refine ⟨fun x => if x ∈ S' then d x else m, fun x _ => ?_, fun x hx y hy hxy h => ?_⟩
    · dsimp only
      split_ifs with h
      · exact (hd x h).trans m.lt_succ_self
      · exact m.lt_succ_self
    · have hm : ∀ x ∈ S, x ∉ S' → ∃ v, e v = x := fun x hx h => by
        by_contra h'
        exact h ((hS' x).mpr ⟨hx, fun v hv => h' ⟨v, hv⟩⟩)
      dsimp only
      split_ifs with h1 h2 h2
      · exact hdp x h1 y h2 hxy h
      · exact (hd x h1).ne
      · exact (hd y h2).ne'
      · obtain ⟨v, rfl⟩ := hm x hx h1
        obtain ⟨w, rfl⟩ := hm y hy h2
        refine (hxy ?_).elim
        rcases h with h | h
        · rw [hle, hle] at h; rw [h]
        · rw [hre, hre] at h; rw [hf h]

theorem card_filter_sum {E F G V : Type*} [Fintype E] [Fintype F] [Fintype G] [DecidableEq V]
    (x : E → V) (y : F → V) (z : G → V) (v : V) :
    #{e | Sum.elim (Sum.elim x y) z e = v} = #{e | x e = v} + #{e | y e = v} + #{e | z e = v} := by
  simp only [card_filter, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rfl

/-- **Kőnig's edge colouring theorem.** If all degrees of a finite bipartite multigraph with edge
set `E` and end point maps `a` and `b` are at most `m`, then its edges have a proper colouring with
`m` colours. -/
theorem exists_edgeColouring {E A B : Type*} [Finite E] [Finite A] [Finite B] (a : E → A)
    (b : E → B) (m : ℕ) (ha : ∀ v, {e | a e = v}.ncard ≤ m) (hb : ∀ v, {e | b e = v}.ncard ≤ m) :
    ∃ d : E → ℕ, (∀ e, d e < m) ∧ ∀ e e', e ≠ e' → a e = a e' ∨ b e = b e' → d e ≠ d e' := by
  classical
  have := Fintype.ofFinite E
  have := Fintype.ofFinite A
  have := Fintype.ofFinite B
  let deg : A ⊕ B → ℕ := Sum.elim (fun v => #{e | a e = v}) (fun v => #{e | b e = v})
  have hdeg : ∀ v, deg v ≤ m := by
    rintro (v | v)
    · simpa [deg, Set.ncard_eq_toFinset_card'] using ha v
    · simpa [deg, Set.ncard_eq_toFinset_card'] using hb v
  let l : (E ⊕ E) ⊕ (Σ v : A ⊕ B, Fin (m - deg v)) → A ⊕ B :=
    Sum.elim (Sum.elim (fun e => .inl (a e)) (fun e => .inr (b e))) Sigma.fst
  let r : (E ⊕ E) ⊕ (Σ v : A ⊕ B, Fin (m - deg v)) → A ⊕ B :=
    Sum.elim (Sum.elim (fun e => .inr (b e)) (fun e => .inl (a e))) Sigma.fst
  have hs : ∀ v : A ⊕ B, #{x : Σ v : A ⊕ B, Fin (m - deg v) | x.1 = v} = m - deg v := fun v => by
    rw [← Fintype.card_subtype, Fintype.card_congr (Equiv.sigmaSubtype v), Fintype.card_fin]
  have hl : ∀ v, #{e | l e = v} = m := by
    intro v
    have hv := hdeg v
    rw [card_filter_sum, hs]
    rcases v with v | v <;> simp [deg] at hv ⊢ <;> omega
  have hr : ∀ v, #{e | r e = v} = m := by
    intro v
    have hv := hdeg v
    rw [card_filter_sum, hs]
    rcases v with v | v <;> simp [deg] at hv ⊢ <;> omega
  obtain ⟨d, h1, h2⟩ := exists_edgeColouring_regular l r m univ hl hr
  refine ⟨fun e => d (.inl (.inl e)), fun e => h1 _ (mem_univ _), fun e e' hne h => ?_⟩
  refine h2 _ (mem_univ _) _ (mem_univ _) (by simpa using hne) ?_
  simpa [l, r] using h

end ThinPartitionsOnOmega
