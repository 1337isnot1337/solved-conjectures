import Conjectures.WiredMinimalSpanningForestEnds.Forest

/-!
# Vertices behind a given vertex

In a locally finite tree with one end every vertex is the start of exactly one one-sided infinite
simple path, its path to infinity. For every vertex `x` there are only finitely many vertices whose
path to infinity goes through `x`. This is the consequence that Remark 3 of the written proof draws
from the theorems.
-/

open MeasureTheory Set

namespace WiredMinimalSpanningForestEnds

variable {V : Type*} {T : SimpleGraph V}

private lemma IsRay.reachable {H : SimpleGraph V} {r : ℕ → V} (hr : IsRay H r) (n : ℕ) :
    H.Reachable (r 0) (r n) := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih.trans (hr.adj n).reachable

private lemma IsRay.shift {r : ℕ → V} (hr : IsRay T r) (n : ℕ) : IsRay T fun k ↦ r (n + k) :=
  ⟨fun a b h ↦ by have := hr.inj h; omega, fun k ↦ hr.adj (n + k)⟩

/-- The part of a one-sided path before the vertex `r n` and its step after `r n`. -/
private lemma IsRay.deleteEdges_adj {r : ℕ → V} (hr : IsRay T r) {n k : ℕ} (hk : k ≠ n) :
    (T.deleteEdges {s(r n, r (n + 1))}).Adj (r k) (r (k + 1)) := by
  rw [SimpleGraph.deleteEdges_adj]
  refine ⟨hr.adj k, fun h ↦ ?_⟩
  rcases Sym2.eq_iff.1 h with ⟨h, -⟩ | ⟨h1, h2⟩
  · exact hk (hr.inj h)
  · have := hr.inj h1
    have := hr.inj h2
    omega

/-- Two one-sided paths of a forest with the same start and different first steps form a two-sided
path. The first one is only assumed to avoid the first edge of the second one. -/
private lemma exists_line (hT : T.IsAcyclic) {r s : ℕ → V} (hs : IsRay T s)
    (hr : IsRay (T.deleteEdges {s(s 0, s 1)}) r) (h0 : r 0 = s 0) :
    ∃ γ : ℤ → V, IsLine T γ ∧ ∀ n, T.Reachable (s 0) (γ n) := by
  have hrT : IsRay T r := ⟨hr.inj, fun n ↦ T.deleteEdges_le _ (hr.adj n)⟩
  have hbridge : ¬ (T.deleteEdges {s(s 0, s 1)}).Reachable (s 0) (s 1) :=
    SimpleGraph.isBridge_iff.1 (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.1 hT (hs.adj 0))
  have hs' : ∀ k, (T.deleteEdges {s(s 0, s 1)}).Reachable (s 1) (s (k + 1)) := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => exact ih.trans (hs.deleteEdges_adj (n := 0) (Nat.succ_ne_zero k)).reachable
  have hdisj : ∀ a b, r a ≠ s (b + 1) := fun a b h ↦
    hbridge ((h0 ▸ hr.reachable a).trans (h ▸ (hs' b).symm))
  refine ⟨fun n ↦ if 0 ≤ n then r n.toNat else s (-n).toNat, ⟨fun a b h ↦ ?_, fun n ↦ ?_⟩,
    fun n ↦ ?_⟩
  · split_ifs at h with ha hb hb
    · have := hr.inj h
      omega
    · obtain ⟨k, hk⟩ : ∃ k, (-b).toNat = k + 1 := ⟨(-b).toNat - 1, by omega⟩
      rw [hk] at h
      exact (hdisj _ _ h).elim
    · obtain ⟨k, hk⟩ : ∃ k, (-a).toNat = k + 1 := ⟨(-a).toNat - 1, by omega⟩
      rw [hk] at h
      exact (hdisj _ _ h.symm).elim
    · have := hs.inj h
      omega
  · rcases lt_trichotomy n (-1) with h | rfl | h
    · rw [ite_eq_right (by omega), ite_eq_right (by omega),
        show (-n).toNat = (-(n + 1)).toNat + 1 by omega]
      exact (hs.adj _).symm
    · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      change T.Adj (s 1) (r 0)
      rw [h0]
      exact (hs.adj 0).symm
    · rw [ite_eq_left (by omega), ite_eq_left (by omega), show (n + 1).toNat = n.toNat + 1 by omega]
      exact hrT.adj _
  · dsimp only
    split_ifs
    · rw [← h0]
      exact hrT.reachable _
    · exact hs.reachable _

/-- If a component of a forest contains no two-sided path, then two one-sided paths from the same
vertex have the same first step. -/
private lemma step_eq (hT : T.IsAcyclic) {x : V} (hx : OneEnd (T.connectedComponentMk x))
    {r s : ℕ → V} (hr : IsRay T r) (hs : IsRay T s) (hr0 : r 0 = x) (hs0 : s 0 = x) :
    r 1 = s 1 := by
  by_contra hne
  have hr' : IsRay (T.deleteEdges {s(s 0, s 1)}) r := by
    refine ⟨hr.inj, fun k ↦ ?_⟩
    rw [SimpleGraph.deleteEdges_adj]
    refine ⟨hr.adj k, fun h ↦ ?_⟩
    rw [hs0, ← hr0] at h
    rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hr.inj h1] at h2
      exact hne h2
    · exact absurd (hr.inj h2) (Nat.succ_ne_zero k)
  obtain ⟨γ, hγ, hreach⟩ := exists_line hT hs hr' (hr0.trans hs0.symm)
  refine hx.2 ⟨γ, hγ, fun n ↦ ?_⟩
  have := hreach n
  rw [hs0] at this
  exact SimpleGraph.ConnectedComponent.sound this.symm

private lemma oneEnd_of_reachable {x y : V} (h : T.Reachable x y)
    (hx : OneEnd (T.connectedComponentMk x)) : OneEnd (T.connectedComponentMk y) := by
  rwa [← SimpleGraph.ConnectedComponent.sound h]

/-- In a locally finite tree with one end every vertex is the start of exactly one one-sided
infinite simple path. -/
theorem existsUnique_ray (hT : T.IsAcyclic) (hfin : LocallyFinite T) {x : V}
    (hx : OneEnd (T.connectedComponentMk x)) : ∃! r : ℕ → V, IsRay T r ∧ r 0 = x := by
  obtain ⟨r, hr, hr0⟩ := exists_ray hfin (x := x) (hx.1.mono fun y hy ↦
    (SimpleGraph.ConnectedComponent.exact hy).symm)
  refine ⟨r, ⟨hr, hr0⟩, fun s ⟨hs, hs0⟩ ↦ funext fun n ↦ ?_⟩
  induction n with
  | zero => rw [hr0, hs0]
  | succ n ih =>
    have hone := oneEnd_of_reachable (hr0 ▸ hr.reachable n) hx
    exact step_eq hT hone (hs.shift n) (hr.shift n) ih rfl

/-- The vertices behind `x`: those with a one-sided infinite simple path that goes through `x`. -/
def behind (T : SimpleGraph V) (x : V) : Set V := {v | ∃ r, IsRay T r ∧ r 0 = v ∧ x ∈ range r}

/-- In a locally finite tree with one end there are only finitely many vertices behind each
vertex. -/
theorem finite_behind (hT : T.IsAcyclic) (hfin : LocallyFinite T) {x : V}
    (hx : OneEnd (T.connectedComponentMk x)) : (behind T x).Finite := by
  by_contra hinf
  obtain ⟨s, ⟨hs, hs0⟩, -⟩ := existsUnique_ray hT hfin hx
  have hsub : behind T x ⊆ {v | (T.deleteEdges {s(s 0, s 1)}).Reachable (s 0) v} := by
    rintro _ ⟨r, hr, rfl, n, hn⟩
    have h1 : r (n + 1) = s 1 := step_eq hT hx (hr.shift n) hs hn hs0
    have h2 : ∀ k ≤ n, (T.deleteEdges {s(s 0, s 1)}).Reachable (r 0) (r k) := fun k hk ↦ by
      induction k with
      | zero => rfl
      | succ k ih =>
        have := hr.deleteEdges_adj (n := n) (k := k) (by omega)
        rw [h1, hn, ← hs0] at this
        exact (ih (by omega)).trans this.reachable
    have h3 := h2 n le_rfl
    rw [hn] at h3
    change (T.deleteEdges {s(s 0, s 1)}).Reachable (s 0) (r 0)
    rw [hs0] at h3 ⊢
    exact h3.symm
  have hfin' : LocallyFinite (T.deleteEdges {s(s 0, s 1)}) := fun v ↦
    (hfin v).subset fun _ h ↦ T.deleteEdges_le _ h
  obtain ⟨r, hr, hr0⟩ := exists_ray hfin' (Set.Infinite.mono hsub hinf)
  obtain ⟨γ, hγ, hreach⟩ := exists_line hT hs hr hr0
  refine hx.2 ⟨γ, hγ, fun n ↦ ?_⟩
  have := hreach n
  rw [hs0] at this
  exact SimpleGraph.ConnectedComponent.sound this.symm

/-- **Remark 3, last statement.** If almost surely every tree of the wired minimal spanning forest
has one end, then almost surely every vertex has finitely many vertices behind it. -/
theorem ae_finite_behind {G : SimpleGraph V} (hG : LocallyFinite G)
    (h : ∀ᵐ U ∂law G, ∀ c : (wmsf G U).ConnectedComponent, OneEnd c) :
    ∀ᵐ U ∂law G, ∀ x, (behind (wmsf G U) x).Finite :=
  h.mono fun U hU _ ↦ finite_behind (wmsf_isAcyclic U)
    (fun v ↦ (hG v).subset fun _ h ↦ h.1) (hU _)

end WiredMinimalSpanningForestEnds
