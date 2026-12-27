import GPTopEntry

/-!
# Entry labels for the pivot order

Direct entry uses the first neighbour on the exterior path, with a common
value above all distances for vertices missing the path. An omitted
neighbour of the start can also supply an entry of length two.
-/

namespace GPInterval.Rank.Pair.Top
open Finset

variable {V : Type*} {U D : Arcs V} {J B A W : Finset V}
  {r L : V → ℕ} {e x a : V} {t : ℕ}

/-- The distance of the best direct entry from the exterior path. -/
structure Direct (U : Arcs V) (B : Finset V) (r L : V → ℕ) : Prop where
  pos : ∀ x, 1 ≤ L x
  bound : ∀ x, L x ≤ B.card + 3
  via : ∀ x, ∀ y ∈ B, U y x → L x ≤ r y + 1
  hit : ∀ x, L x < B.card + 3 → ∃ y ∈ B, U y x ∧ r y + 1 = L x

theorem direct_exists (U : Arcs V) (B : Finset V) (r : V → ℕ) :
    ∃ L, Direct U B r L := by
  classical
  let choices (x : V) :=
    insert (B.card + 3) ((B.filter fun b => U b x).image fun b => r b + 1)
  have top (x : V) : B.card + 3 ∈ choices x := mem_insert_self _ _
  let L (x : V) := (choices x).min' ⟨_, top x⟩
  have reach (x : V) : L x = B.card + 3 ∨ ∃ y ∈ B, U y x ∧ r y + 1 = L x := by
    rcases mem_insert.mp (show L x ∈ choices x from min'_mem _ _) with high | low
    · exact .inl high
    obtain ⟨y, hy, eq⟩ := mem_image.mp low
    exact .inr ⟨y, (mem_filter.mp hy).1, (mem_filter.mp hy).2, eq⟩
  refine ⟨L, ?_, fun x => min'_le _ _ (top x), ?_,
    fun x lt => (reach x).resolve_left lt.ne⟩
  · intro x
    rcases reach x with high | ⟨y, _, _, eq⟩ <;> omega
  · intro x y hy yx
    apply min'_le
    exact mem_insert_of_mem (mem_image.mpr ⟨y, mem_filter.mpr ⟨hy, yx⟩, rfl⟩)

theorem direct_one (h : Direct U B r L) (he : e ∈ B) (first : r e = 0)
    (ex : U e x) : L x = 1 := by
  have := h.via x e he ex
  exact le_antisymm (by omega) (h.pos x)

theorem direct_two (h : Direct U B r L) (ord : PathOrder U B r)
    (he : e ∈ B) (first : r e = 0) (ex : ¬ U e x) : 2 ≤ L x := by
  by_contra! small
  obtain ⟨y, hy, yx, eq⟩ := h.hit x (by omega)
  exact ex ((ord.inj y hy e he (by omega)) ▸ yx)

/-- Entry from an auxiliary neighbour of the start costs two. -/
noncomputable def effective (U : Arcs V) (A : Finset V) (L : V → ℕ) (x : V) : ℕ := by
  classical
  exact if ∃ a ∈ A, U a x then min (L x) 2 else L x

theorem effective_direct (U : Arcs V) (A : Finset V) (L : V → ℕ) (x : V) :
    effective U A L x ≤ L x := by
  unfold effective
  split
  · exact min_le_left _ _
  · exact le_rfl

theorem effective_pos (h : Direct U B r L) (A : Finset V) (x : V) :
    1 ≤ effective U A L x := by
  unfold effective
  split
  · exact le_min (h.pos x) (by decide)
  · exact h.pos x

theorem effective_one (h : Direct U B r L) (he : e ∈ B) (first : r e = 0)
    (ex : U e x) (A : Finset V) : effective U A L x = 1 :=
  le_antisymm ((effective_direct U A L x).trans (direct_one h he first ex).le)
    (effective_pos h A x)

theorem effective_two (h : Direct U B r L) (ord : PathOrder U B r)
    (he : e ∈ B) (first : r e = 0) (ex : ¬ U e x) (A : Finset V) :
    2 ≤ effective U A L x := by
  have two := direct_two h ord he first ex
  unfold effective
  split
  · exact le_min two le_rfl
  · exact two

theorem effective_le (L : V → ℕ) (ha : a ∈ A) (ax : U a x) :
    effective U A L x ≤ 2 := by
  unfold effective
  rw [ite_eq_left (show ∃ y ∈ A, U y x from ⟨a, ha, ax⟩)]
  exact min_le_right _ _

theorem effective_eq (L : V → ℕ) (no : ∀ a ∈ A, ¬ U a x) :
    effective U A L x = L x := by
  unfold effective
  exact ite_eq_right fun ⟨a, ha, ax⟩ => no a ha ax

variable [Fintype V] [DecidableEq V]

/-- Entry after allocating omitted neighbours of the start to rank one. -/
theorem entry_aux (ctx : Exterior U t J B) (ord : PathOrder U B r)
    (he : e ∈ B) (first : r e = 0) (inc : W ⊆ J) (large : t ≤ W.card + 1)
    (o : Orients U D) (tr : TransitiveOn D W) (h : Direct U B r L)
    (aux : ∀ a ∈ A, a ∈ J ∧ a ∉ W ∧ U e a)
    (mono : ∀ x ∈ W, ∀ y ∈ W, D x y → effective U A L y ≤ effective U A L x) :
    False := by
  refine entry ctx ord he first inc large o tr (A := A) (δ := 1)
    (infinity := B.card + 3) ?_ mono
  refine ⟨disjoint_left.mpr fun a ha => disjoint_left.mp ctx.dis (aux a ha).1,
    disjoint_left.mpr fun a ha => (aux a ha).2.1, by omega, by omega, le_rfl,
    fun a ha => ⟨e, he, (aux a ha).2.2, by omega⟩,
    fun x _ b hb bx => (effective_direct U A L x).trans (h.via x b hb bx),
    fun _ _ _ ha ax => effective_le L ha ax, ?_⟩
  intro x _ finite
  unfold effective at finite ⊢
  by_cases yes : ∃ a ∈ A, U a x
  · rw [ite_eq_left yes] at finite ⊢
    by_cases low : L x ≤ 2
    · rw [min_eq_left low] at finite ⊢
      exact .inl (h.hit x finite)
    obtain ⟨a, ha, ax⟩ := yes
    exact .inr ⟨a, ha, ax, by omega⟩
  · rw [ite_eq_right yes] at finite ⊢
    exact .inl (h.hit x finite)

/-- Entry from the exterior path alone. -/
theorem entry_direct (ctx : Exterior U t J B) (ord : PathOrder U B r)
    (he : e ∈ B) (first : r e = 0) (inc : W ⊆ J) (large : t ≤ W.card + 1)
    (o : Orients U D) (tr : TransitiveOn D W) (h : Direct U B r L)
    (mono : ∀ x ∈ W, ∀ y ∈ W, D x y → L y ≤ L x) : False := by
  refine entry_aux ctx ord he first inc large o tr h (A := ∅) (by simp) ?_
  simpa [effective] using mono

end GPInterval.Rank.Pair.Top
