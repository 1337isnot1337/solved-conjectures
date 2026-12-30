import Conjectures.LeastPlanarUniversal.Drawing
import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Finset.Sum

/-!
# Universal graphs, and removing an edge or a vertex (Section 6)

* `Universal U`: `U` contains every planar graph that is finite or countably infinite.
* `planar_sum`: the disjoint union of two planar graphs is planar.
* `Universal.induce_compl`, `Universal.deleteEdges`: a universal graph stays universal if a vertex or an
  edge is removed. So no universal graph is minimal in this sense.
-/

namespace LeastPlanarUniversal

open SimpleGraph PlanarFanBlowups

/-- `U` contains every finite or countably infinite planar graph as a subgraph, not necessarily induced.
The vertex types of the planar graphs are in `Type`, see `Universal.isContained` for other universes. -/
def Universal {α : Type*} (U : SimpleGraph α) : Prop :=
  ∀ (β : Type) [Countable β] (G : SimpleGraph β), Planar G → G ⊑ U

/-- Subgraphs of planar graphs are planar. -/
lemma Planar.of_isContained {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β} (h : Planar H)
    (hG : G ⊑ H) : Planar G := by
  classical
  obtain ⟨f⟩ := hG
  exact fun t => (h (t.image f)).of_isContained
    ⟨⟨⟨fun x => ⟨f x.1, Finset.mem_image_of_mem _ x.2⟩, fun hxy => f.toHom.map_adj hxy⟩,
      fun _ _ hxy => Subtype.ext (f.injective (congrArg Subtype.val hxy))⟩⟩

/-- The definition of `Universal` does not depend on the universe of the vertex types. -/
theorem Universal.isContained {α β : Type*} {U : SimpleGraph α} (hU : Universal U) [Countable β]
    {G : SimpleGraph β} (hG : Planar G) : G ⊑ U := by
  obtain ⟨e, he⟩ := Countable.exists_injective_nat β
  let i := Equiv.ofInjective e he
  let j : G.comap i.symm ≃g G := Iso.comap i.symm G
  exact j.symm.isContained.trans (hU _ _ (hG.of_isContained j.isContained))

/-! ## Disjoint unions -/

lemma isPlanar_sum {α β : Type*} [Finite α] [Finite β] {G : SimpleGraph α} {H : SimpleGraph β}
    (hG : IsPlanar G) (hH : IsPlanar H) : IsPlanar (G ⊕g H) := by
  obtain ⟨p, p1, p2, p3⟩ := hG
  obtain ⟨q, q1, q2, q3⟩ := hH
  -- a strip that contains both drawings
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ x : α ⊕ β, |Sum.elim (fun a => (p a).1) (fun b => (q b).1) x| ≤ M := by
    obtain ⟨M, hM⟩ := (Set.finite_range fun x : α ⊕ β =>
      |Sum.elim (fun a => (p a).1) (fun b => (q b).1) x|).bddAbove
    exact ⟨M, fun x => hM ⟨x, rfl⟩⟩
  have hp : ∀ a, (p a).1 ≤ M := fun a => (abs_le.1 (hM (.inl a))).2
  have hq : ∀ b, -M ≤ (q b).1 := fun b => (abs_le.1 (hM (.inr b))).1
  -- the second drawing is moved to the right
  let c : ℝ × ℝ := (2 * M + 1, 0)
  let r : α ⊕ β → ℝ × ℝ := Sum.elim p fun b => c + q b
  have left : ∀ {a a' z}, z ∈ segment ℝ (p a) (p a') → z.1 ≤ M := by
    intro a a' z hz
    obtain ⟨t, h0, h1, e1, -⟩ := mem_seg hz
    rw [e1]
    nlinarith [hp a, hp a']
  have right : ∀ {b b' z}, z ∈ segment ℝ (c + q b) (c + q b') → M + 1 ≤ z.1 := by
    intro b b' z hz
    obtain ⟨t, h0, h1, e1, -⟩ := mem_seg hz
    rw [e1]
    have h2 : (c + q b).1 = 2 * M + 1 + (q b).1 := rfl
    have h3 : (c + q b').1 = 2 * M + 1 + (q b').1 := rfl
    rw [h2, h3]
    nlinarith [hq b, hq b']
  have vl : ∀ a, (p a).1 ≤ M := hp
  have vr : ∀ b, M + 1 ≤ (c + q b).1 := fun b => right (left_mem_segment ℝ _ (c + q b))
  have shift : ∀ {b b' z}, z ∈ segment ℝ (c + q b) (c + q b') → z - c ∈ segment ℝ (q b) (q b') := by
    intro b b' z hz
    rw [← mem_segment_translate ℝ c]
    simpa using hz
  refine ⟨r, ?_, ?_, ?_⟩
  · rintro (a | b) (a' | b') h
    · exact congrArg _ (p1 h)
    · have h : p a = c + q b' := h
      have := vl a; have := vr b'; rw [h] at *; linarith
    · have h : c + q b = p a' := h
      have := vl a'; have := vr b; rw [h] at *; linarith
    · exact congrArg _ (q1 (add_left_cancel h))
  · rintro (u | u) (v | v) (w | w) huv hw
    · exact (p2 u v w huv hw).imp (congrArg _) (congrArg _)
    · have h : (c + q w).1 ≤ M := left hw
      have := vr w; linarith
    · exact absurd huv (by simp)
    · exact absurd huv (by simp)
    · exact absurd huv (by simp)
    · exact absurd huv (by simp)
    · have h : M + 1 ≤ (p w).1 := right hw
      have := vl w; linarith
    · have h : (c + q w) - c ∈ segment ℝ (q u) (q v) := shift hw
      rw [add_sub_cancel_left] at h
      exact (q2 u v w huv h).imp (congrArg _) (congrArg _)
  · rintro (u | u) (v | v) (x | x) (y | y) huv hxy hne z hz hz' <;>
      try first
      | (exfalso; simp at huv; done)
      | (exfalso; simp at hxy; done)
    · obtain ⟨w, h1, h2, h3⟩ := p3 u v x y huv hxy (fun h => hne (by
        rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Sym2.eq_swap])) z hz hz'
      exact ⟨.inl w, h1.imp (congrArg _) (congrArg _), h2.imp (congrArg _) (congrArg _), h3⟩
    · have := left hz; have := right hz'; linarith
    · have := right hz; have := left hz'; linarith
    · obtain ⟨w, h1, h2, h3⟩ := q3 u v x y huv hxy (fun h => hne (by
        rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Sym2.eq_swap])) _
        (shift hz) (shift hz')
      refine ⟨.inr w, h1.imp (congrArg _) (congrArg _), h2.imp (congrArg _) (congrArg _), ?_⟩
      change z = c + q w
      rw [← h3, add_sub_cancel]

/-- The disjoint union of two planar graphs is planar. -/
theorem planar_sum {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β} (hG : Planar G)
    (hH : Planar H) : Planar (G ⊕g H) := by
  classical
  intro t
  refine (isPlanar_sum (hG t.toLeft) (hH t.toRight)).of_isContained ⟨⟨⟨fun x => match x with
    | ⟨.inl a, h⟩ => .inl ⟨a, Finset.mem_toLeft.2 h⟩
    | ⟨.inr b, h⟩ => .inr ⟨b, Finset.mem_toRight.2 h⟩, ?_⟩, ?_⟩⟩
  · rintro ⟨a | a, ha⟩ ⟨b | b, hb⟩ h
    · exact h
    · exact absurd h (by simp)
    · exact absurd h (by simp)
    · exact h
  · rintro ⟨a | a, ha⟩ ⟨b | b, hb⟩ h
    · have := congrArg Subtype.val (Sum.inl.inj h)
      exact Subtype.ext (congrArg Sum.inl this)
    · cases h
    · cases h
    · have := congrArg Subtype.val (Sum.inr.inj h)
      exact Subtype.ext (congrArg Sum.inr this)

/-! ## Removing a vertex or an edge -/

/-- A universal graph without one vertex is universal. -/
theorem Universal.induce_compl {α : Type*} {U : SimpleGraph α} (hU : Universal U) (v : α) :
    Universal (U.induce {v}ᶜ) := by
  intro β _ G hG
  obtain ⟨f⟩ := hU _ _ (planar_sum hG hG)
  by_cases h : ∃ x, f (.inl x) = v
  · obtain ⟨x, hx⟩ := h
    exact ⟨⟨⟨fun y => ⟨f (.inr y), fun hy => by
      have := f.injective (hx.trans (Set.mem_singleton_iff.1 hy).symm)
      cases this⟩, fun {y z} hyz => f.toHom.map_adj (show (G ⊕g G).Adj (.inr y) (.inr z) from hyz)⟩,
      fun y z hyz => Sum.inr.inj (f.injective (congrArg Subtype.val hyz))⟩⟩
  · exact ⟨⟨⟨fun y => ⟨f (.inl y), fun hy => h ⟨y, hy⟩⟩,
      fun {y z} hyz => f.toHom.map_adj (show (G ⊕g G).Adj (.inl y) (.inl z) from hyz)⟩,
      fun y z hyz => Sum.inl.inj (f.injective (congrArg Subtype.val hyz))⟩⟩

/-- A universal graph without one edge is universal. -/
theorem Universal.deleteEdges {α : Type*} {U : SimpleGraph α} (hU : Universal U) (e : Sym2 α) :
    Universal (U.deleteEdges {e}) := by
  induction e using Sym2.ind with | _ u v
  intro β _ G hG
  refine (hU.induce_compl u β G hG).trans ⟨⟨⟨Subtype.val, fun {x y} hxy => ?_⟩, Subtype.val_injective⟩⟩
  rw [deleteEdges_adj]
  refine ⟨hxy, fun h => ?_⟩
  rcases Sym2.eq_iff.1 (Set.mem_singleton_iff.1 h) with ⟨h, -⟩ | ⟨-, h⟩
  exacts [x.2 h, y.2 h]

end LeastPlanarUniversal
