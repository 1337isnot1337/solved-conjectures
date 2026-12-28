import Conjectures.BallTouchingBlowups.Split
import Conjectures.BallTouchingBlowups.Schedule

/-!
# Regions with their fronts and slabs

The construction in Section 3 of the written proof uses global fronts and slabs. Here every region
carries the part of them that it needs:

* `U`, the vertices of the region;
* `F`, the front of the current round, as far as it can be adjacent to `U`;
* `X`, the deleted vertices that can be adjacent to `U`;
* `Φ j` and `Λ j`, which contain the front and the slab of each later round `j` inside `U`.

`Good` is the invariant. It takes the place of the depths with respect to all earlier cuts in
Lemmas 5 and 6. `Good.start` and `Good.child` show that it is kept by step 1 of a round and by a cut.
-/

namespace BallTouchingBlowups

open Real
open scoped Classical

variable {V : Type*}

/-- A region of the construction together with its fronts and slabs. -/
structure Region (V : Type*) where
  /-- the vertices of the region -/
  U : Finset V
  /-- the front of the current round -/
  F : Finset V
  /-- the deleted vertices near the region -/
  X : Finset V
  /-- the fronts of the later rounds -/
  Φ : ℕ → Finset V
  /-- the slabs of the later rounds -/
  Λ : ℕ → Finset V

/-- The invariant for a region of round `i`. The function `τ` gives the degree thresholds. -/
structure Good (G : SimpleGraph V) (d : V → ℕ) (m : ℝ) (τ : ℕ → ℕ) (s i : ℕ) (R : Region V) :
    Prop where
  front : ∀ u ∈ R.U, ∀ v ∈ R.U, G.Adj u v → ∀ k, i < k → v ∈ R.Φ k →
    ∃ l, i < l ∧ l ≤ k + 1 ∧ (u ∈ R.Φ l ∨ u ∈ R.Λ l)
  slab : ∀ u ∈ R.U, ∀ v ∈ R.U, G.Adj u v → ∀ k, i < k → v ∈ R.Λ k →
    ∃ l, i < l ∧ l ≤ k ∧ (u ∈ R.Φ l ∨ u ∈ R.Λ l)
  outside : ∀ u ∈ R.U, ∀ v, v ∉ R.U → G.Adj u v → v ∈ R.F ∨ v ∈ R.X
  next : ∀ u ∈ R.U, ∀ v ∈ R.F, G.Adj u v → u ∈ R.Φ (i + 1) ∨ u ∈ R.Λ (i + 1)
  low : ∀ j, i < j → j ≤ s → ∀ v ∈ R.U, v ∈ R.Φ j → d v < τ j
  deg : ∀ v ∈ R.U, (d v : ℝ) ≤ m

/-- Step 1 of a round: the front and the slab of the new round are removed. -/
noncomputable def Region.start (R : Region V) (i : ℕ) : Region V where
  U := R.U.filter fun v => v ∉ R.Φ (i + 1) ∧ v ∉ R.Λ (i + 1)
  F := R.U.filter fun v => v ∈ R.Φ (i + 1)
  X := R.X
  Φ := R.Φ
  Λ := R.Λ

variable {G : SimpleGraph V} {d : V → ℕ} {m : ℝ} {τ : ℕ → ℕ} {s i : ℕ} {R : Region V}

/-- The invariant holds at the beginning of the next round. -/
lemma Good.start (h : Good G d m τ s i R) : Good G d m τ s (i + 1) (R.start i) := by
  have hU : ∀ {v}, v ∈ (R.start i).U → v ∈ R.U ∧ v ∉ R.Φ (i + 1) ∧ v ∉ R.Λ (i + 1) :=
    fun hv => Finset.mem_filter.1 hv
  have hlt : ∀ {u l}, u ∈ (R.start i).U → i < l → (u ∈ R.Φ l ∨ u ∈ R.Λ l) → i + 1 < l := by
    intro u l hu hl h1
    rcases Nat.lt_or_ge (i + 1) l with h2 | h2
    · exact h2
    · have h3 : l = i + 1 := by omega
      subst h3
      exact absurd h1 (not_or.2 (hU hu).2)
  constructor
  · intro u hu v hv huv k hk hvk
    obtain ⟨l, h1, h2, h3⟩ := h.front u (hU hu).1 v (hU hv).1 huv k (by omega) hvk
    exact ⟨l, hlt hu h1 h3, h2, h3⟩
  · intro u hu v hv huv k hk hvk
    obtain ⟨l, h1, h2, h3⟩ := h.slab u (hU hu).1 v (hU hv).1 huv k (by omega) hvk
    exact ⟨l, hlt hu h1 h3, h2, h3⟩
  · intro u hu v hv huv
    by_cases hvU : v ∈ R.U
    · by_cases hvΦ : v ∈ R.Φ (i + 1)
      · exact .inl (Finset.mem_filter.2 ⟨hvU, hvΦ⟩)
      · have hvΛ : v ∈ R.Λ (i + 1) := by
          by_contra hcon
          exact hv (Finset.mem_filter.2 ⟨hvU, hvΦ, hcon⟩)
        obtain ⟨l, h1, h2, h3⟩ := h.slab u (hU hu).1 v hvU huv _ (by omega) hvΛ
        exact absurd (hlt hu h1 h3) (by omega)
    · rcases h.outside u (hU hu).1 v hvU huv with h1 | h1
      · exact absurd (h.next u (hU hu).1 v h1 huv) (not_or.2 (hU hu).2)
      · exact .inr h1
  · intro u hu v hv huv
    obtain ⟨hvU, hvΦ⟩ := Finset.mem_filter.1 hv
    obtain ⟨l, h1, h2, h3⟩ := h.front u (hU hu).1 v hvU huv _ (by omega) hvΦ
    have : l = i + 1 + 1 := by have := hlt hu h1 h3; omega
    subst this; exact h3
  · intro j hj hjs v hv hvj
    exact h.low j (by omega) hjs v (hU hv).1 hvj
  · exact fun v hv => h.deg v (hU hv).1

/-- One of the two sides of a cut in round `i`. The set `Y` is deleted and `D` gives the depths. -/
noncomputable def Region.child (R : Region V) (i : ℕ) (Y : Finset V) (D : V → ℕ) (side : V → Bool)
    (b : Bool) : Region V where
  U := (R.U \ Y).filter fun v => 1 ≤ D v ∧ side v = b
  F := R.F ∪ (R.U \ Y).filter fun v => D v = 0
  X := R.X ∪ Y
  Φ j := R.Φ j ∪ (R.U \ Y).filter fun v => i < j ∧ D v = 2 * (j - i)
  Λ j := R.Λ j ∪ (R.U \ Y).filter fun v => i < j ∧ D v = 2 * (j - i) - 1

/-- The invariant is kept by a cut. -/
lemma Good.child (h : Good G d m τ s i R) {Y : Finset V} {D : V → ℕ} {side : V → Bool}
    (hdep : ∀ u ∈ R.U \ Y, ∀ v ∈ R.U \ Y, G.Adj u v → (D u + 1) / 2 ≤ D v / 2 + 1)
    (hside : ∀ u ∈ R.U \ Y, ∀ v ∈ R.U \ Y, G.Adj u v → 1 ≤ D u → 1 ≤ D v → side u = side v)
    (hlow : ∀ j, i < j → j ≤ s → ∀ v ∈ R.U \ Y, D v = 2 * (j - i) → d v < τ j) (b : Bool) :
    Good G d m τ s i (R.child i Y D side b) := by
  have hU : ∀ {v}, v ∈ (R.child i Y D side b).U → v ∈ R.U \ Y ∧ 1 ≤ D v ∧ side v = b :=
    fun hv => Finset.mem_filter.1 hv
  have hU' : ∀ {v}, v ∈ (R.child i Y D side b).U → v ∈ R.U :=
    fun hv => (Finset.mem_sdiff.1 (hU hv).1).1
  have hΦ : ∀ {v l}, v ∈ R.Φ l → v ∈ (R.child i Y D side b).Φ l :=
    fun hv => Finset.mem_union_left _ hv
  have hΛ : ∀ {v l}, v ∈ R.Λ l → v ∈ (R.child i Y D side b).Λ l :=
    fun hv => Finset.mem_union_left _ hv
  -- a vertex of small depth is in one of the new fronts and slabs
  have key : ∀ {u q}, u ∈ (R.child i Y D side b).U → (D u + 1) / 2 ≤ q →
      ∃ l, i < l ∧ l ≤ i + q ∧
        (u ∈ (R.child i Y D side b).Φ l ∨ u ∈ (R.child i Y D side b).Λ l) := by
    intro u q hu hq
    obtain ⟨h1, h2, -⟩ := hU hu
    refine ⟨i + (D u + 1) / 2, by omega, by omega, ?_⟩
    rcases Nat.even_or_odd' (D u) with ⟨c, hc | hc⟩
    · exact .inl (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨h1, by omega, by omega⟩))
    · exact .inr (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨h1, by omega, by omega⟩))
  constructor
  · intro u hu v hv huv k hk hvk
    rcases Finset.mem_union.1 hvk with hvk | hvk
    · obtain ⟨l, h1, h2, h3⟩ := h.front u (hU' hu) v (hU' hv) huv k hk hvk
      exact ⟨l, h1, h2, h3.imp hΦ hΛ⟩
    · obtain ⟨h1, -, h2⟩ := Finset.mem_filter.1 hvk
      have h3 := hdep u (hU hu).1 v h1 huv
      obtain ⟨l, h4, h5, h6⟩ := key (q := k - i + 1) hu (by omega)
      exact ⟨l, h4, by omega, h6⟩
  · intro u hu v hv huv k hk hvk
    rcases Finset.mem_union.1 hvk with hvk | hvk
    · obtain ⟨l, h1, h2, h3⟩ := h.slab u (hU' hu) v (hU' hv) huv k hk hvk
      exact ⟨l, h1, h2, h3.imp hΦ hΛ⟩
    · obtain ⟨h1, -, h2⟩ := Finset.mem_filter.1 hvk
      have h3 := hdep u (hU hu).1 v h1 huv
      obtain ⟨l, h4, h5, h6⟩ := key (q := k - i) hu (by omega)
      exact ⟨l, h4, by omega, h6⟩
  · intro u hu v hv huv
    by_cases hvU : v ∈ R.U
    · by_cases hvY : v ∈ Y
      · exact .inr (Finset.mem_union_right _ hvY)
      have hv' : v ∈ R.U \ Y := Finset.mem_sdiff.2 ⟨hvU, hvY⟩
      rcases Nat.eq_zero_or_pos (D v) with h0 | h0
      · exact .inl (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hv', h0⟩))
      · have h1 := hside u (hU hu).1 v hv' huv (hU hu).2.1 h0
        exact absurd (Finset.mem_filter.2 ⟨hv', h0, h1 ▸ (hU hu).2.2⟩) hv
    · exact (h.outside u (hU' hu) v hvU huv).imp (Finset.mem_union_left _)
        (Finset.mem_union_left _)
  · intro u hu v hv huv
    rcases Finset.mem_union.1 hv with hv | hv
    · exact (h.next u (hU' hu) v hv huv).imp hΦ hΛ
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hv
      have h3 := hdep u (hU hu).1 v h1 huv
      obtain ⟨l, h4, h5, h6⟩ := key (q := 1) hu (by omega)
      have : l = i + 1 := by omega
      subst this; exact h6
  · intro j hj hjs v hv hvj
    rcases Finset.mem_union.1 hvj with hvj | hvj
    · exact h.low j hj hjs v (hU' hv) hvj
    · obtain ⟨h1, -, h2⟩ := Finset.mem_filter.1 hvj
      exact hlow j hj hjs v h1 h2
  · exact fun v hv => h.deg v (hU' hv)

end BallTouchingBlowups
