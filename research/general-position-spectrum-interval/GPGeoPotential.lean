import GPTwinForce

/-!
# Keeping selected vertices off geodesics from a fixed root

At radius k record all ordered pairs inside the directed ball, together with
its outgoing arcs. If x lies internally on a shortest path from the root,
making x a sink strictly shrinks this set at the distance of x, and creates
no new pair at that radius or any larger one.
-/

namespace GPInterval.Rank.Pair
open Finset

/-- Minimize at large indices first. The improvement relation is transitive,
so on a finite family it suffices to maximize the number of items improved on. -/
private theorem min_suffix {α : Type*} [Fintype α] (P : α → Prop) (has : ∃ a, P a)
    (f : α → ℕ → ℕ) :
    ∃ a, P a ∧ ∀ b, P b → ∀ i, (∀ j ≥ i, f b j ≤ f a j) → f a i ≤ f b i := by
  classical
  let better (a b : α) := ∃ i, f a i < f b i ∧ ∀ j ≥ i, f a j ≤ f b j
  have trans (a b c : α) (h : better a b) (g : better b c) : better a c := by
    obtain ⟨i, hi, le⟩ := h
    obtain ⟨j, hj, le'⟩ := g
    rcases le_total i j with ij | ji
    · exact ⟨j, lt_of_le_of_lt (le _ ij) hj,
        fun k hk => (le k (ij.trans hk)).trans (le' k hk)⟩
    exact ⟨i, lt_of_lt_of_le hi (le' _ ji),
      fun k hk => (le k hk).trans (le' k (ji.trans hk))⟩
  let down (a : α) := univ.filter (better a)
  obtain ⟨z, hz⟩ := has
  obtain ⟨a, ha, best⟩ := exists_max_image (univ.filter P) (fun a => (down a).card)
    ⟨z, mem_filter.mpr ⟨mem_univ _, hz⟩⟩
  refine ⟨a, (mem_filter.mp ha).2, ?_⟩
  intro b hb i le
  by_contra! h
  have ba : better b a := ⟨i, h, le⟩
  apply (best b (mem_filter.mpr ⟨mem_univ _, hb⟩)).not_gt
  apply card_lt_card
  refine ⟨?_, ?_⟩
  · intro c hc
    exact mem_filter.mpr ⟨mem_univ _, trans _ _ _ ba (mem_filter.mp hc).2⟩
  intro sub
  have aa : a ∈ down a := sub (show a ∈ down b from mem_filter.mpr ⟨mem_univ _, ba⟩)
  obtain ⟨j, lt, _⟩ := (mem_filter.mp aa).2
  exact (lt_irrefl _) lt

variable {V : Type*} {D E : Arcs V} {v x y : V}

private theorem sink_return {n : ℕ} (out : Outside D E x) (sink : ∀ a, ¬ E x a)
    (yx : y ≠ x) (path : Walk E n v y) : Walk D n v y := by
  induction n generalizing v with
  | zero => exact (show v = y from path)
  | succ n ih =>
    obtain ⟨z, vz, zy⟩ := path
    have vx : v ≠ x := fun h => sink z (h ▸ vz)
    have zx : z ≠ x := by
      intro h
      subst z
      cases n with
      | zero => exact yx (show x = y from zy).symm
      | succ n =>
        obtain ⟨a, xa, _⟩ := zy
        exact sink a xa
    exact ⟨z, (out v z vx zx).mpr vz, ih zy⟩

private def reachedBy (D : Arcs V) (v : V) (k : ℕ) (a : V) : Prop :=
  ∃ n ≤ k, Walk D n v a

variable [Fintype V]

private noncomputable def seenPairs (D : Arcs V) (v : V) (k : ℕ) : Finset (V × V) := by
  classical
  exact (univ ×ˢ univ).filter fun p =>
    reachedBy D v k p.1 ∧ (reachedBy D v k p.2 ∨ D p.1 p.2)

private theorem seenPairs_sub {k : ℕ} (out : Outside D E x) (sink : ∀ a, ¬ E x a)
    (hit : reachedBy D v k x) : seenPairs E v k ⊆ seenPairs D v k := by
  classical
  have keep (a : V) (h : reachedBy E v k a) : reachedBy D v k a := by
    by_cases ax : a = x
    · exact ax.symm ▸ hit
    obtain ⟨n, le, path⟩ := h
    exact ⟨n, le, sink_return out sink ax path⟩
  rintro ⟨a, b⟩ h
  obtain ⟨base, ha, hb⟩ := mem_filter.mp h
  refine mem_filter.mpr ⟨base, keep a ha, ?_⟩
  rcases hb with hb | ab
  · exact .inl (keep b hb)
  by_cases bx : b = x
  · exact .inl (bx.symm ▸ hit : reachedBy D v k b)
  have ax : a ≠ x := fun eq => sink b (eq ▸ (ab : E a b))
  exact .inr ((out a b ax bx).mpr ab)

private theorem geo_shrink (out : Outside D E x) (sink : ∀ a, ¬ E x a)
    (xy : x ≠ y) (b : Between D v x y) :
    ∃ m, (seenPairs E v m).card < (seenPairs D v m).card ∧
      ∀ k ≥ m, (seenPairs E v k).card ≤ (seenPairs D v k).card := by
  classical
  obtain ⟨m, n, vx, path, short⟩ := b
  have sub (k : ℕ) (h : m ≤ k) : seenPairs E v k ⊆ seenPairs D v k :=
    seenPairs_sub out sink ⟨m, h, vx⟩
  refine ⟨m, card_lt_card ⟨sub m le_rfl, ?_⟩, fun k h => card_le_card (sub k h)⟩
  intro rev
  cases n with
  | zero => exact xy (show x = y from path)
  | succ n =>
    obtain ⟨z, xz, zy⟩ := path
    have old : (x, z) ∈ seenPairs D v m :=
      mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, ⟨m, le_rfl, vx⟩, .inr xz⟩
    have new : reachedBy E v m z ∨ E x z := (mem_filter.mp (rev old)).2.2
    obtain ⟨k, le, p⟩ := new.resolve_right (sink z)
    have zx : z ≠ x := by
      rintro rfl
      exact short (m + n) (by omega) (Two.append vx zy)
    exact short (k + n) (by omega) (Two.append (sink_return out sink zx p) zy)

/-- Among the orientations satisfying P, choose D so that no vertex in W
which can be made a sink while preserving P occurs internally on a
shortest path from v in the restriction to W. -/
theorem geo_potential (W : Finset V) (v : V) (P : Arcs V → Prop) (has : ∃ D, P D) :
    ∃ D, P D ∧ ∀ x ∈ W, ∀ E, P E → Outside D E x → (∀ a, ¬ E x a) →
      ∀ y ∈ W, v ≠ x → x ≠ y → v ≠ y → ¬ Between (restricted D W) v x y := by
  classical
  obtain ⟨D, pd, best⟩ := min_suffix P has
    (fun D k => (seenPairs (restricted D W) v k).card)
  refine ⟨D, pd, ?_⟩
  intro x _ E pe out sink y _ _ xy _ b
  have same : Outside (restricted D W) (restricted E W) x :=
    fun a b ax bx => and_congr_left' (out a b ax bx)
  obtain ⟨m, strict, le⟩ := geo_shrink same (fun a e => sink a e.1) xy b
  exact strict.not_ge (best E pe m le)

end GPInterval.Rank.Pair
