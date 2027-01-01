import Conjectures.WiredMinimalSpanningForestEnds.Counting
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Sums over finite connected sets
-/

open Set
open WiredMinimalSpanningForestEnds (DegreeLE card_connected_sets_le)

namespace MinimalSpanningForests

variable {V : Type*} {G : SimpleGraph V}

/-- The finite connected sets of vertices that contain `x`. -/
def an (G : SimpleGraph V) (x : V) : Set (Finset V) :=
  {W | x ∈ W ∧ (G.induce (W : Set V)).Connected}

/-- The bound `(e d) ^ n` for the number of connected sets, applied to a sum. -/
lemma tsum_an_le {d : ℕ} (hG : DegreeLE G d) (hd : 2 ≤ d) (x : V) (f : ℕ → ENNReal) :
    ∑' W : an G x, f (W : Finset V).card ≤
      ∑' n, ENNReal.ofReal (Real.exp 1 * d) ^ (n + 1) * f (n + 1) := by
  rw [← (Equiv.sigmaFiberEquiv fun W : an G x ↦ (W : Finset V).card - 1).tsum_eq,
    ENNReal.tsum_sigma']
  refine ENNReal.tsum_le_tsum fun n ↦ ?_
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  have hcard : ∀ W : {W : an G x // (W : Finset V).card - 1 = n}, (W.1 : Finset V).card = n + 1 :=
    fun W ↦ by
      have := Finset.card_pos.2 ⟨x, W.1.2.1⟩
      have := W.2
      omega
  have h1 : ∑ W ∈ s, f ((Equiv.sigmaFiberEquiv fun W : an G x ↦ (W : Finset V).card - 1)
      ⟨n, W⟩ : Finset V).card = s.card * f (n + 1) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun W _ ↦ congrArg f (hcard W)
  rw [h1]
  gcongr
  have h2 := card_connected_sets_le (m := n + 1) hG hd x
    (s.map ⟨fun W ↦ (W.1 : Finset V), fun a b h ↦ Subtype.ext (Subtype.ext h)⟩) fun W hW ↦ by
      obtain ⟨W, -, rfl⟩ := Finset.mem_map.1 hW
      exact ⟨W.1.2.1, hcard W, W.1.2.2⟩
  rw [Finset.card_map] at h2
  rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal h2

/-- Connected sets of every size exist in an infinite component. -/
lemma exists_animal {H : SimpleGraph V} {x : V} (h : {y | H.Reachable x y}.Infinite) (n : ℕ) :
    ∃ W ∈ an H x, W.card = n + 1 ∧ ∀ y ∈ W, H.Reachable x y := by
  classical
  induction n with
  | zero =>
    refine ⟨{x}, ⟨Finset.mem_singleton_self x, ?_⟩, rfl, fun y hy ↦ ?_⟩
    · rw [SimpleGraph.connected_iff_exists_forall_reachable]
      refine ⟨⟨x, by simp⟩, fun ⟨y, hy⟩ ↦ ?_⟩
      have : y = x := by simpa using hy
      subst this; rfl
    · rw [Finset.mem_singleton.1 hy]
  | succ n ih =>
    obtain ⟨W, ⟨hx, hW⟩, hn, hr⟩ := ih
    obtain ⟨y, hy, hyW⟩ := h.exists_notMem_finset W
    obtain ⟨q⟩ : H.Reachable x y := hy
    obtain ⟨d, hd, h1, h2⟩ := q.exists_boundary_dart (W : Set V) hx hyW
    have h1 : d.fst ∈ W := h1
    have h2 : d.snd ∉ W := h2
    refine ⟨insert d.snd W, ⟨Finset.mem_insert_of_mem hx, ?_⟩, by
      rw [Finset.card_insert_of_notMem h2, hn], fun z hz ↦ ?_⟩
    · rw [SimpleGraph.connected_iff_exists_forall_reachable]
      refine ⟨⟨x, by simp [hx]⟩, ?_⟩
      have key : ∀ z (hz : z ∈ W), (H.induce ((insert d.snd W : Finset V) : Set V)).Reachable
          ⟨x, by simp [hx]⟩ ⟨z, by simp [hz]⟩ := fun z hz ↦ by
        have := hW.preconnected ⟨x, hx⟩ ⟨z, hz⟩
        exact this.map (SimpleGraph.induceHomOfLE H (s := (W : Set V))
          (by intro a ha; simp [Finset.mem_coe.1 ha])).toHom
      rintro ⟨z, hz⟩
      rcases Finset.mem_insert.1 (Finset.mem_coe.1 hz) with rfl | hz'
      · refine (key _ h1).trans (SimpleGraph.Adj.reachable ?_)
        exact d.adj
      · exact key z hz'
    · rcases Finset.mem_insert.1 hz with rfl | hz
      · exact (hr _ h1).trans d.adj.reachable
      · exact hr z hz

/-- A finite component is a connected set. -/
lemma mem_an_of_component {H : SimpleGraph V} (hH : H ≤ G) {x : V} {W : Finset V}
    (h : ∀ y, y ∈ W ↔ H.Reachable x y) : W ∈ an G x := by
  have hx : x ∈ W := (h x).2 .rfl
  refine ⟨hx, ?_⟩
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨x, hx⟩, fun ⟨y, hy⟩ ↦ ?_⟩
  obtain ⟨p⟩ := (h y).1 hy
  suffices ∀ {a b : V} (p : H.Walk a b) (ha : a ∈ W) (hb : b ∈ W),
      (G.induce (W : Set V)).Reachable ⟨a, ha⟩ ⟨b, hb⟩ from this p _ _
  intro a b p ha hb
  induction p with
  | nil => rfl
  | @cons a c b hac p ih =>
    have hc : c ∈ W := (h c).2 (((h a).1 ha).trans hac.reachable)
    exact (SimpleGraph.Adj.reachable (G := G.induce (W : Set V)) (u := ⟨a, ha⟩) (v := ⟨c, hc⟩)
      (hH hac)).trans (ih hc hb)

lemma an_mono {H : SimpleGraph V} (hH : H ≤ G) (x : V) : an H x ⊆ an G x := fun _ h ↦
  ⟨h.1, h.2.mono fun _ _ h ↦ hH h⟩

end MinimalSpanningForests
