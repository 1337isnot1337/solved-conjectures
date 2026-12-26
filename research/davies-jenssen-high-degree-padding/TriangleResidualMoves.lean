import TriangleFreeCounts
import TriangleEdgeBase

/-!
# Degree changes when inserting a set of neighbours

If v and u are adjacent available vertices, insert a nonempty set of
available neighbours of u other than v. The vertex v remains available
but loses u. Keeping u as a mark makes the insertion reversible.
-/

open Finset SimpleGraph
open scoped Classical

namespace TriangleFreeIndependenceRatio.Moves
open Edge Thinning
noncomputable section

universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

def branches (i : ℕ) : ℕ := 2 ^ (i - 1) - 1

private abbrev Source (V : Type u) := Σ _ : Finset V, Σ _ : V, Σ _ : V, Finset V
private abbrev Target (V : Type u) := Σ _ : Finset V, Σ _ : V, V

private def source (G : SimpleGraph V) : Finset (Source V) :=
  (indepSets G).sigma fun I => (avail G I).sigma fun v =>
    (nbr G I v).sigma fun u => ((nbr G I u).erase v).powerset.erase ∅

private def target (G : SimpleGraph V) : Finset (Target V) :=
  (indepSets G).sigma fun J => (avail G J).sigma fun v => adjList G v \ nbr G J v

private def send (p : Source V) : Target V :=
  ⟨p.1 ∪ p.2.2.2, p.2.1, p.2.2.1⟩

private def undo (G : SimpleGraph V) (q : Target V) : Source V :=
  ⟨q.1 \ adjList G q.2.2, q.2.1, q.2.2, q.1 ∩ adjList G q.2.2⟩

private lemma recover (p : Source V) (hp : p ∈ source G) : undo G (send p) = p := by
  rcases p with ⟨I, v, u, B⟩
  simp only [source, mem_sigma, mem_erase, mem_powerset] at hp
  obtain ⟨_, _, hu, _, hb⟩ := hp
  have hI := (mem_avail.mp (mem_nbr.mp hu).1).2
  have hB (x) (hx : x ∈ B) := (mem_nbr.mp (mem_of_mem_erase (hb hx))).2
  simp only [send, undo, Sigma.mk.injEq, heq_eq_eq, true_and]
  constructor
  · ext x
    simp only [mem_sdiff, mem_union, adj_mem]
    exact ⟨fun h => h.1.resolve_right (mt (hB x) h.2), fun h => ⟨Or.inl h, hI x h⟩⟩
  · ext x
    simp only [mem_inter, mem_union, adj_mem]
    exact ⟨fun h => h.1.resolve_left (fun hx => hI x hx h.2), fun h => ⟨Or.inr h, hB x h⟩⟩

private lemma move (ht : G.CliqueFree 3) (p : Source V) (hp : p ∈ source G) :
    send p ∈ target G ∧
    (nbr G (send p).1 (send p).2.1).card < (nbr G p.1 p.2.1).card := by
  rcases p with ⟨I, v, u, B⟩
  simp only [source, mem_sigma, mem_erase, mem_powerset] at hp
  obtain ⟨hi, hv, hu, ne, hb⟩ := hp
  have hB (x) (hx : x ∈ B) := mem_nbr.mp (mem_of_mem_erase (hb hx))
  have vu := (mem_nbr.mp hu).2
  have hj : I ∪ B ∈ indepSets G := by
    rw [mem_indepSets] at hi ⊢
    intro x hx y hy
    rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
    · exact hi x hx y hy
    · exact fun h => (mem_avail.mp (hB y hy).1).2 x hx h.symm
    · exact (mem_avail.mp (hB x hx).1).2 y hy
    · exact no_tri ht (hB x hx).2 (hB y hy).2
  have hV : v ∈ avail G (I ∪ B) := by
    apply mem_avail.mpr
    rw [mem_avail] at hv
    refine ⟨fun h => (mem_union.mp h).elim hv.1
      (fun hvB => notMem_erase _ _ (hb hvB)), ?_⟩
    intro x hx
    exact (mem_union.mp hx).elim (hv.2 x) (fun h => no_tri ht vu.symm (hB x h).2)
  have hU : u ∉ nbr G (I ∪ B) v := by
    obtain ⟨b, bB⟩ := nonempty_iff_ne_empty.mpr ne
    exact fun h => (mem_avail.mp (mem_nbr.mp h).1).2 b (mem_union_right _ bB) (hB b bB).2
  constructor
  · simp only [target, send, mem_sigma, mem_sdiff, adj_mem]
    exact ⟨hj, hV, vu, hU⟩
  · apply card_lt_card
    refine ⟨?_, fun h => hU (h hu)⟩
    intro x hx
    obtain ⟨a, vx⟩ := mem_nbr.mp hx
    obtain ⟨b, c⟩ := mem_avail.mp a
    exact mem_nbr.mpr ⟨mem_avail.mpr
      ⟨fun h => b (mem_union_left _ h), fun y h => c y (mem_union_left _ h)⟩, vx⟩

private lemma insertion (ht : G.CliqueFree 3) (w : ℕ → ℕ) (hw : Antitone w) :
    (∑ I ∈ indepSets G, ∑ v ∈ avail G I, ∑ u ∈ nbr G I v,
      branches (nbr G I u).card * w ((nbr G I v).card - 1)) ≤
    ∑ J ∈ indepSets G, ∑ v ∈ avail G J,
      ((adjList G v).card - (nbr G J v).card) * w (nbr G J v).card := by
  have inj : Set.InjOn (send (V := V)) (source G : Set (Source V)) := by
    intro p hp q hq e
    exact (recover p hp).symm.trans ((congrArg (undo G) e).trans (recover q hq))
  have h : (∑ p ∈ source G, w ((nbr G p.1 p.2.1).card - 1)) ≤
      ∑ q ∈ target G, w (nbr G q.1 q.2.1).card := by
    refine sum_le_sum_of_injOn send inj ?_ ?_ (fun _ _ _ => Nat.zero_le _)
    · rintro _ h
      obtain ⟨p, hp, rfl⟩ := mem_image.mp h
      exact (move ht p hp).1
    · intro p hp
      exact hw (Nat.le_sub_one_of_lt (move ht p hp).2)
  simp only [source, target, sum_sigma, sum_const, smul_eq_mul] at h
  have sz (I : Finset V) (v : V) : #(adjList G v \ nbr G I v) =
      (adjList G v).card - (nbr G I v).card :=
    card_sdiff_of_subset fun _ hx => adj_mem.mpr (mem_nbr.mp hx).2
  simp_rw [sz] at h
  refine le_trans (le_of_eq ?_) h
  refine sum_congr rfl fun I _ => sum_congr rfl fun v hv => ?_
  rw [card_sigma, sum_mul]
  refine sum_congr rfl fun u hu => ?_
  have mem : v ∈ nbr G I u := mem_nbr.mpr ⟨hv, (mem_nbr.mp hu).2.symm⟩
  rw [card_erase_of_mem (empty_mem_powerset _), card_powerset, card_erase_of_mem mem]
  rfl

private lemma pair (w : ℕ → ℕ) (hw : Antitone w) (i j : ℕ) :
    branches i * w (i - 1) + branches j * w (j - 1) ≤
      branches j * w (i - 1) + branches i * w (j - 1) := by
  have m : Monotone branches := by
    intro a b h
    apply Nat.sub_le_sub_right
    exact Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right h 1)
  have rect (a b c d : ℕ) (ab : a ≤ b) (dc : d ≤ c) :
      a * c + b * d ≤ b * c + a * d := by
    obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le ab
    simpa only [add_mul, add_comm, add_left_comm, add_assoc] using
      Nat.add_le_add_left (Nat.mul_le_mul_left x dc) (a * c + a * d)
  rcases le_total i j with h|h
  · exact rect _ _ _ _ (m h) (hw (Nat.sub_le_sub_right h 1))
  · rw [add_comm, add_comm (branches j * w (i - 1))]
    exact rect _ _ _ _ (m h) (hw (Nat.sub_le_sub_right h 1))

private lemma compare (G : SimpleGraph V) (I : Finset V) (w : ℕ → ℕ) (hw : Antitone w) :
    (∑ v ∈ avail G I, (nbr G I v).card * branches (nbr G I v).card *
      w ((nbr G I v).card - 1)) ≤
      ∑ v ∈ avail G I, ∑ u ∈ nbr G I v, branches (nbr G I u).card * w ((nbr G I v).card - 1) := by
  let P := fun v _u : V => branches (nbr G I v).card * w ((nbr G I v).card - 1)
  let Q := fun v u : V => branches (nbr G I u).card * w ((nbr G I v).card - 1)
  have flip (F : V → V → ℕ) :
      (∑ v ∈ avail G I, ∑ u ∈ nbr G I v, F v u) =
        ∑ u ∈ avail G I, ∑ v ∈ nbr G I u, F v u :=
    sum_comm' (by intro v u; simp only [mem_nbr, adj_comm (v := v)]; tauto)
  have a : (∑ v ∈ avail G I, ∑ u ∈ nbr G I v, (P v u + P u v)) ≤
      ∑ v ∈ avail G I, ∑ u ∈ nbr G I v, (Q v u + Q u v) :=
    sum_le_sum fun _ _ => sum_le_sum fun _ _ => pair w hw _ _
  simp only [sum_add_distrib] at a
  rw [← flip P, ← flip Q] at a
  have h : (∑ v ∈ avail G I, ∑ u ∈ nbr G I v, P v u) ≤
      ∑ v ∈ avail G I, ∑ u ∈ nbr G I v, Q v u := by omega
  simpa only [P, Q, sum_const, smul_eq_mul, mul_assoc] using h

/-- A family of inequalities for the residual degree distribution. -/
theorem transport (ht : G.CliqueFree 3) (w : ℕ → ℕ) (hw : Antitone w) :
    (∑ I ∈ indepSets G, ∑ v ∈ avail G I, (nbr G I v).card * branches (nbr G I v).card *
      w ((nbr G I v).card - 1)) ≤
    ∑ J ∈ indepSets G, ∑ v ∈ avail G J,
      ((adjList G v).card - (nbr G J v).card) * w (nbr G J v).card :=
  (sum_le_sum fun I _ => compare G I w hw).trans (insertion ht w hw)

end
end TriangleFreeIndependenceRatio.Moves
