import Conjectures.HomomorphismThresholdPositivity.Basic

/-!
# Bounded homomorphic images without short odd cycles

The theorem of Gishboliner, Hurley and Wigderson behind the "only if" part of Theorem 2: for
`α > 0` every `𝒞_{g+4}`-free graph `G` with minimum degree at least `α |G|` has a homomorphism to a
`𝒞_g`-free graph on a set that depends only on `α` and `g`.

Take a maximal set of vertices with pairwise disjoint neighbourhoods. It has at most `1/α`
members, and every vertex is the end of a walk of length two from one of them. The type of a vertex
records from which members there are walks of which lengths at most `g + 4`. The target is the
graph of types. A walk of length `n` from the type of `v` can be followed in `G` up to vertices
of the same type, so an odd closed walk of length `n ≤ g` in the target gives one of length `n + 4`
in `G`.
-/

namespace HomomorphismThresholdPositivity

open Finset SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- The type of a vertex `v`: the pairs `(i, n)` such that there is a walk of length `n` from the
vertex `c i` to `v`. -/
def walkType {I : Type*} (G : SimpleGraph V) (c : I → V) (L : ℕ) (v : V) : Set (I × Fin (L + 1)) :=
  {q | ∃ w : G.Walk (c q.1) v, w.length = q.2}

/-- Two types are adjacent if they are different and belong to adjacent vertices. -/
def typeGraph {I : Type*} (G : SimpleGraph V) (c : I → V) (L : ℕ) :
    SimpleGraph (Set (I × Fin (L + 1))) where
  Adj s t := s ≠ t ∧ ∃ u v, G.Adj u v ∧ walkType G c L u = s ∧ walkType G c L v = t
  symm := ⟨fun _ _ ⟨h, u, v, huv, hu, hv⟩ => ⟨h.symm, v, u, huv.symm, hv, hu⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable {I : Type*} {c : I → V} {L : ℕ}

/-- A walk of types can be followed by walks from a fixed vertex `c i`. -/
theorem follow {i : I} {s t : Set (I × Fin (L + 1))} (w : (typeGraph G c L).Walk s t) :
    ∀ (n : ℕ) (v : V), walkType G c L v = s → (∃ p : G.Walk (c i) v, p.length = n) →
      n + w.length ≤ L → ∀ v', walkType G c L v' = t →
        ∃ p : G.Walk (c i) v', p.length = n + w.length := by
  have same : ∀ (n : ℕ) (u v : V), walkType G c L u = walkType G c L v → n ≤ L →
      (∃ p : G.Walk (c i) u, p.length = n) → ∃ p : G.Walk (c i) v, p.length = n := by
    intro n u v h hn hu
    have h1 : (i, (⟨n, by omega⟩ : Fin (L + 1))) ∈ walkType G c L u := hu
    rw [h] at h1
    exact h1
  induction w with
  | nil =>
    intro n v hv hp hn v' hv'
    exact same n v v' (hv.trans hv'.symm) (by omega) hp
  | cons h w ih =>
    intro n v hv hp hn v' hv'
    rw [Walk.length_cons] at hn ⊢
    obtain ⟨-, x, y, hxy, hx, hy⟩ := h
    obtain ⟨p, hp⟩ := same n v x (hv.trans hx.symm) (by omega) hp
    obtain ⟨q, hq⟩ := ih (n + 1) y hy ⟨p.concat hxy, by simp [hp]⟩ (by omega) v' hv'
    exact ⟨q, by omega⟩

/-- If every vertex is the end of a walk of length two from some `c i`, the graph of types has no
short odd closed walks, and types are a homomorphism. -/
theorem typeGraph_spec {g : ℕ} (hg : Odd g) (hG : NoOdd G (g + 4))
    (hc : ∀ v, ∃ i, ∃ p : G.Walk (c i) v, p.length = 2) :
    NoOdd (typeGraph G c (g + 4)) g ∧ Nonempty (G →g typeGraph G c (g + 4)) := by
  have hg1 : 1 ≤ g := hg.pos
  constructor
  · intro s w hw
    by_contra hlen
    obtain ⟨v, hv⟩ : ∃ v, walkType G c (g + 4) v = s := by
      cases w with
      | nil => simp at hw
      | cons h _ =>
        obtain ⟨-, u, _, -, hu, -⟩ := h
        exact ⟨u, hu⟩
    obtain ⟨i, p, hp⟩ := hc v
    obtain ⟨q, hq⟩ := follow w 2 v hv ⟨p, hp⟩ (by omega) v hv
    have := hG _ (q.append p.reverse) (by
      rw [Walk.length_append, Walk.length_reverse]
      grind)
    rw [Walk.length_append, Walk.length_reverse] at this
    omega
  · refine ⟨⟨walkType G c (g + 4), fun {u v} huv => ⟨fun he => ?_, u, v, huv, rfl, rfl⟩⟩⟩
    obtain ⟨i, p, hp⟩ := hc u
    have h1 : (i, (⟨2, by omega⟩ : Fin (g + 4 + 1))) ∈ walkType G c (g + 4) u := ⟨p, hp⟩
    rw [he] at h1
    obtain ⟨q, hq⟩ := h1
    simp only at hq
    have := hG _ ((p.concat huv).append q.reverse) (by
      rw [Walk.length_append, Walk.length_reverse, Walk.length_concat]
      rw [hp, hq]
      decide)
    rw [Walk.length_append, Walk.length_reverse, Walk.length_concat] at this
    omega

/-- In a graph of minimum degree at least `α |G|` every vertex is the end of a walk of length two
from one of `k` vertices, if `k + 1 > 1 / α`. -/
theorem exists_centres [Fintype V] [DecidableRel G.Adj] {α : ℝ} {k : ℕ} (hk : 1 < α * (k + 1))
    (hα : 0 < α) (hG : α * Fintype.card V ≤ G.minDegree) (hV : Nonempty V) :
    ∃ c : Fin k → V, ∀ v, ∃ i, ∃ p : G.Walk (c i) v, p.length = 2 := by
  classical
  -- a maximal set of vertices with disjoint neighbourhoods
  let good : Finset (Finset V) := univ.filter fun A =>
    (A : Set V).PairwiseDisjoint fun v => G.neighborFinset v
  obtain ⟨A, hA, hmax⟩ := good.exists_max_image card ⟨∅, by simp [good]⟩
  have hdis := (mem_filter.1 hA).2
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hdeg : ∀ v, α * Fintype.card V ≤ G.degree v := fun v =>
    hG.trans (by exact_mod_cast G.minDegree_le_degree v)
  have hcard : A.card ≤ k := by
    by_contra hlt
    have h1 : ((k + 1 : ℕ) : ℝ) ≤ A.card := by exact_mod_cast not_le.1 hlt
    have h2 : ∑ v ∈ A, G.degree v ≤ Fintype.card V := by
      simp only [← card_neighborFinset_eq_degree]
      rw [← card_biUnion hdis]
      exact card_le_univ _
    have h3 : (A.card : ℝ) * (α * Fintype.card V) ≤ Fintype.card V := by
      have : (A.card : ℝ) * (α * Fintype.card V) ≤ ∑ v ∈ A, (G.degree v : ℝ) := by
        rw [← nsmul_eq_mul]
        exact card_nsmul_le_sum _ _ _ fun v _ => hdeg v
      exact this.trans (by exact_mod_cast h2)
    push_cast at h1
    nlinarith [mul_le_mul_of_nonneg_right h1 (mul_pos hα hn).le, mul_lt_mul_of_pos_right hk hn]
  have hnb : ∀ v, ∃ u ∈ A, ∃ w, G.Adj u w ∧ G.Adj w v := by
    intro v
    by_cases hv : v ∈ A
    · have h1 : 0 < G.degree v := by
        have := (mul_pos hα hn).trans_le (hdeg v)
        exact_mod_cast this
      obtain ⟨w, hw⟩ := (G.degree_pos_iff_exists_adj v).1 h1
      exact ⟨v, hv, w, hw, hw.symm⟩
    · by_contra hno
      push Not at hno
      have h1 : insert v A ∈ good := by
        refine mem_filter.2 ⟨mem_univ _, ?_⟩
        rw [coe_insert]
        refine hdis.insert fun u hu _ => ?_
        refine disjoint_left.2 fun w hw hw' => ?_
        rw [mem_neighborFinset] at hw hw'
        exact hno u hu w hw' hw.symm
      have := hmax _ h1
      rw [card_insert_of_notMem hv] at this
      omega
  obtain ⟨c, hc⟩ : ∃ c : Fin k → V, ∀ u ∈ A, ∃ i, c i = u := by
    obtain ⟨v₀⟩ := hV
    let e := A.equivFin
    refine ⟨fun i => if h : (i : ℕ) < A.card then (e.symm ⟨i, h⟩).1 else v₀, fun u hu => ?_⟩
    have h3 := (e ⟨u, hu⟩).2
    refine ⟨⟨e ⟨u, hu⟩, by omega⟩, ?_⟩
    simp
  refine ⟨c, fun v => ?_⟩
  obtain ⟨u, hu, w, h1, h2⟩ := hnb v
  obtain ⟨i, rfl⟩ := hc u hu
  refine ⟨i, ?_⟩
  exact ⟨.cons h1 (.cons h2 .nil), rfl⟩

/-- The disjoint union of all `𝒞_g`-free graphs on the set `B`. -/
def unionGraph (B : Type*) (g : ℕ) : SimpleGraph (Σ _ : {F : SimpleGraph B // NoOdd F g}, B) where
  Adj x y := x.1 = y.1 ∧ x.1.1.Adj x.2 y.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.1 ▸ h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.ne rfl⟩

theorem unionGraph_noOdd (B : Type*) (g : ℕ) : NoOdd (unionGraph B g) g := by
  have key : ∀ (x y : Σ _ : {F : SimpleGraph B // NoOdd F g}, B) (w : (unionGraph B g).Walk x y),
      ∃ p : x.1.1.Walk x.2 y.2, p.length = w.length := by
    intro x y w
    induction w with
    | nil => exact ⟨.nil, rfl⟩
    | @cons u v _ h w ih =>
      obtain ⟨F, a⟩ := u
      obtain ⟨F', b⟩ := v
      obtain ⟨rfl, h2⟩ : F = F' ∧ F.1.Adj a b := h
      obtain ⟨p, hp⟩ := ih
      exact ⟨.cons h2 p, congrArg (· + 1) hp⟩
  intro x w hw
  obtain ⟨p, hp⟩ := key x x w
  rw [← hp] at hw ⊢
  exact x.1.2 _ p hw

/-- **Theorem of Gishboliner, Hurley and Wigderson.** For odd `g` and `α > 0` one finite
`𝒞_g`-free graph receives a homomorphism from every `𝒞_{g+4}`-free graph `G` of minimum degree at
least `α |G|`. -/
theorem exists_target {g : ℕ} (hg : Odd g) {α : ℝ} (hα : 0 < α) :
    ∃ (X : Type) (_ : Fintype X) (F : SimpleGraph X), NoOdd F g ∧
      ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj], NoOdd G (g + 4) →
        α * Fintype.card V ≤ G.minDegree → Nonempty (G →g F) := by
  classical
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / α)
  have hk' : 1 < α * (k + 1) := by
    rw [div_lt_iff₀ hα] at hk
    nlinarith
  have : Finite (SimpleGraph (Set (Fin k × Fin (g + 4 + 1)))) :=
    Finite.of_injective (fun F => F.Adj) fun F F' h => SimpleGraph.ext h
  refine ⟨_, Fintype.ofFinite _, unionGraph (Set (Fin k × Fin (g + 4 + 1))) g,
    unionGraph_noOdd _ _, fun V _ G _ hG hd => ?_⟩
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨⟨hV.elim, fun {v} => hV.elim v⟩⟩
  obtain ⟨c, hc⟩ := exists_centres hk' hα hd hV
  obtain ⟨h1, ⟨f⟩⟩ := typeGraph_spec hg hG hc
  exact ⟨⟨fun v => ⟨⟨_, h1⟩, f v⟩, fun h => ⟨rfl, f.map_adj h⟩⟩⟩

end HomomorphismThresholdPositivity
