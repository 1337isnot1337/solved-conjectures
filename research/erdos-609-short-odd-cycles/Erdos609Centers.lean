import Conjectures.Erdos609ShortOddCycles.Graph

/-!
# Sparse centres with reusable weight indices

A maximal family separated by more than 128 steps covers the graph at
radius 128. Each centre that can reach a different centre accounts for
64 distinct vertices in a private ball. The remaining centres can all
use one index since no vertex can see two of them.
-/

namespace Erdos609ShortOddCycles
open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

structure Centers (G : SimpleGraph V) (n : ℕ) where
  points : Finset V
  idx : V → Fin (n + 1)
  near : ∀ x, ∃ z ∈ points, ∃ w : G.Walk x z, w.length ≤ 128
  unique : ∀ x y z, y ∈ points → z ∈ points → G.Walk x y → G.Walk x z →
    idx y = idx z → y = z

private def Separated (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∀ w : G.Walk a b, 128 < w.length

private lemma maximal_centers (G : SimpleGraph V) :
    ∃ S, Separated G S ∧ ∀ x, ∃ z ∈ S, ∃ w : G.Walk x z, w.length ≤ 128 := by
  classical
  let F := (univ : Finset (Finset V)).filter (Separated G)
  have h0 : (∅ : Finset V) ∈ F := by simp [F, Separated]
  obtain ⟨S, hS, hmax⟩ := exists_max_image F Finset.card ⟨∅, h0⟩
  have hs := (mem_filter.mp hS).2
  refine ⟨S, hs, ?_⟩
  intro x
  by_contra hn
  have hx : x ∉ S := fun h => hn ⟨x, h, .nil, by simp⟩
  have hfar (z) (hz : z ∈ S) (w : G.Walk x z) : 128 < w.length :=
    lt_of_not_ge fun h => hn ⟨z, hz, w, h⟩
  have hi : insert x S ∈ F := by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    intro a ha b hb hab w
    rcases mem_insert.mp ha with rfl | haS
    · rcases mem_insert.mp hb with rfl | hb
      · exact (hab rfl).elim
      · exact hfar b hb w
    · rcases mem_insert.mp hb with rfl | hb
      · simpa using hfar a haS w.reverse
      · exact hs a haS b hb hab w
  have := hmax _ hi
  rw [card_insert_of_notMem hx] at this
  omega

/-- The first 64 vertices of one path from each non-isolated centre
to a different centre give an injection into the vertex set. -/
private lemma pack_centers {G : SimpleGraph V} {S T : Finset V} (hs : Separated G S)
    (hT : ∀ x ∈ T, x ∈ S ∧ ∃ y ∈ S, x ≠ y ∧ Nonempty (G.Walk x y)) :
    T.card * 64 ≤ Fintype.card V := by
  classical
  have paths (x : T) : ∃ y, ∃ w : G.Walk x.val y, w.IsPath ∧ 128 < w.length := by
    obtain ⟨hx, y, hy, hne, ⟨w⟩⟩ := hT _ x.property
    exact ⟨y, w.toPath.val, w.toPath.property, hs _ hx _ hy hne _⟩
  choose y w hp hl using paths
  let f (u : T × Fin 64) : V := (w u.1).getVert u.2.val
  have inj : Function.Injective f := by
    rintro ⟨x, i⟩ ⟨z, j⟩ h
    change (w x).getVert i.val = (w z).getVert j.val at h
    have hxz : x = z := by
      by_contra hne
      let a := ((w x).take i.val).copy rfl h
      let b := (w z).take j.val
      have hlen := hs _ (hT _ x.property).1 _ (hT _ z.property).1
        (fun e => hne (Subtype.ext e)) (a.append b.reverse)
      simp only [a, b, Walk.length_append, Walk.length_reverse, Walk.length_copy,
        Walk.take_length] at hlen
      omega
    subst z
    have hi : i.val ≤ (w x).length := by have := hl x; omega
    have hj : j.val ≤ (w x).length := by have := hl x; omega
    have : i = j := Fin.ext ((hp x).getVert_injOn hi hj h)
    rw [this]
  simpa using Fintype.card_le_of_injective f inj

theorem sparse_centers (G : SimpleGraph V) {n : ℕ} (hV : Fintype.card V = 64 * n + 1) :
    Nonempty (Centers G n) := by
  classical
  obtain ⟨S, hs, hn⟩ := maximal_centers G
  let T := S.filter (fun x => ∃ y ∈ S, x ≠ y ∧ Nonempty (G.Walk x y))
  have hcard := pack_centers (T := T) hs (fun _ h => mem_filter.mp h)
  have hle : Fintype.card T ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_fin, Fintype.card_coe]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hle
  let idx (z : V) : Fin (n + 1) := if h : z ∈ T then (e ⟨z, h⟩).succ else 0
  refine ⟨⟨S, idx, hn, ?_⟩⟩
  intro x y z hy hz u v he
  by_contra hne
  have hy' : y ∈ T := mem_filter.mpr ⟨hy, z, hz, hne, ⟨u.reverse.append v⟩⟩
  have hz' : z ∈ T := mem_filter.mpr ⟨hz, y, hy, Ne.symm hne, ⟨v.reverse.append u⟩⟩
  simp only [idx, dite_eq_left hy', dite_eq_left hz', Fin.succ_inj] at he
  exact hne (congrArg Subtype.val (e.injective he))

end Erdos609ShortOddCycles
