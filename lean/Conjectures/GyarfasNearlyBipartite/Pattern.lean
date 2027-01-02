import Conjectures.GyarfasNearlyBipartite.Routing

/-!
# Signed graphs and path patterns

A signature `σ` gives each edge a label modulo two, and the label of a path is the sum of its edge
labels. `HasOddK4 G σ` is the signed version of `HasTotallyOddK4 G`. For a finite pattern with
labelled edges the property is checked from six lists of vertices, where the labels may be changed by
bits at the vertices. Routings carry the property from a pattern to a signed graph.
-/

namespace GyarfasNearlyBipartite

open SimpleGraph

variable {V W : Type*}

/-- A subdivision of the complete graph on four vertices all six of whose branch paths have label
one. -/
def HasOddK4 (G : SimpleGraph V) (σ : V → V → ZMod 2) : Prop :=
  ∃ (b : Fin 4 → V) (p : ∀ i j : Fin 4, G.Walk (b i) (b j)), Function.Injective b ∧
    ∀ i j, i < j → (p i j).IsPath ∧ Routing.weight σ (p i j).support = 1 ∧
      (∀ m, b m ∈ (p i j).support → m = i ∨ m = j) ∧
      ∀ k l, k < l → (i, j) ≠ (k, l) →
        ∀ x, x ∈ (p i j).support → x ∈ (p k l).support → ∃ m, x = b m

theorem weight_cons (σ : V → V → ZMod 2) {G : SimpleGraph V} {u v w : V} (h : G.Adj u v)
    (p : G.Walk v w) : Routing.weight σ (Walk.cons h p).support =
      σ u v + Routing.weight σ p.support := by
  rw [Walk.support_cons, ← Walk.cons_tail_support p]; rfl

theorem weight_append (σ : V → V → ZMod 2) {G : SimpleGraph V} {u v w : V} (p : G.Walk u v)
    (q : G.Walk v w) : Routing.weight σ (p.append q).support =
      Routing.weight σ p.support + Routing.weight σ q.support := by
  induction p with
  | nil => simp [Routing.weight]
  | cons h p ih => rw [Walk.cons_append, weight_cons, ih, weight_cons, add_assoc]

/-- With all labels equal to one, this is the unsigned property. -/
theorem hasTotallyOddK4_iff {G : SimpleGraph V} : HasTotallyOddK4 G ↔ HasOddK4 G fun _ _ => 1 := by
  have h : ∀ {u v : V} (p : G.Walk u v),
      Routing.weight (fun _ _ => 1) p.support = (p.length : ZMod 2) := by
    intro u v p
    induction p with
    | nil => simp [Routing.weight]
    | cons h p ih => rw [weight_cons, ih, Walk.length_cons, Nat.cast_succ, add_comm]
  simp only [HasTotallyOddK4, HasOddK4, h, ZMod.natCast_eq_one_iff_odd]

/-- A pattern routed through a signed graph with the right labels gives a subdivision there. -/
theorem Routing.hasOddK4 {H : SimpleGraph W} {G : SimpleGraph V} (R : Routing H G)
    {σ : V → V → ZMod 2} {τ : W → W → ZMod 2}
    (hR : ∀ {u v : W} (h : H.Adj u v), Routing.weight σ (R.path h).support = τ u v)
    (hH : HasOddK4 H τ) : HasOddK4 G σ := by
  obtain ⟨t, p, ht, hp⟩ := hH
  have h := R.lift_system t p fun i j hij =>
    ⟨(hp i j hij).1, (hp i j hij).2.2.1, (hp i j hij).2.2.2⟩
  have hw : ∀ {u v : W} (q : H.Walk u v),
      Routing.weight σ (R.lift q).support = Routing.weight τ q.support := by
    intro u v q
    induction q with
    | nil => rfl
    | cons h q ih => rw [Routing.lift, weight_append, hR, ih, weight_cons]
  exact ⟨R.branch ∘ t, fun i j => R.lift (p i j), R.branch_injective.comp ht, fun i j hij =>
    ⟨(h i j hij).1, (hw _).trans (hp i j hij).2.1, (h i j hij).2.1, (h i j hij).2.2⟩⟩

/-! ### Finite patterns -/

/-- The graph with the listed edges, given by their ends and a label. -/
def edgeGraph (E : List (W × W × Bool)) : SimpleGraph W :=
  SimpleGraph.fromRel fun u v => ∃ e ∈ E, e.1 = u ∧ e.2.1 = v

instance [DecidableEq W] (E : List (W × W × Bool)) : DecidableRel (edgeGraph E).Adj := by
  unfold edgeGraph; infer_instance

/-- The label of a pair of vertices in the list, and zero if it does not occur with label one. -/
def edgeLabel [DecidableEq W] (E : List (W × W × Bool)) (u v : W) : ZMod 2 :=
  if (u, v, true) ∈ E ∨ (v, u, true) ∈ E then 1 else 0

/-- The labels changed by the bits `c` at the vertices. -/
def switched [DecidableEq W] (E : List (W × W × Bool)) (c : W → ZMod 2) (u v : W) : ZMod 2 :=
  c u + c v + edgeLabel E u v

/-- The place of the path `ij` in the order `01 02 03 12 13 23`. -/
def pathPlace (i j : Fin 4) : ℕ := if i.val = 0 then j.val - 1 else i.val + j.val

/-- The lists form a subdivision of the complete graph on four vertices with branch vertices `t`. -/
def PatternValid [DecidableEq W] (E : List (W × W × Bool)) (t : Fin 4 → W) (L : List (List W)) :
    Prop :=
  (∀ i j : Fin 4, i < j → t i ≠ t j) ∧
  (∀ i j : Fin 4, i < j → (L.getD (pathPlace i j) []).head? = some (t i) ∧
    (L.getD (pathPlace i j) []).getLast? = some (t j) ∧ (L.getD (pathPlace i j) []).Nodup) ∧
  (∀ i j : Fin 4, i < j → (L.getD (pathPlace i j) []).IsChain (edgeGraph E).Adj) ∧
  (∀ i j : Fin 4, i < j → ∀ m, t m ∈ L.getD (pathPlace i j) [] → m = i ∨ m = j) ∧
  ∀ i j k l : Fin 4, i < j → k < l → (i, j) ≠ (k, l) →
    ∀ x ∈ L.getD (pathPlace i j) [], x ∈ L.getD (pathPlace k l) [] → ∃ m, x = t m

set_option synthInstance.maxSize 2000 in
instance [DecidableEq W] (E : List (W × W × Bool)) (t : Fin 4 → W) (L : List (List W)) :
    Decidable (PatternValid E t L) := by
  unfold PatternValid
  exact @instDecidableAnd _ _ _ (@instDecidableAnd _ _ _ (@instDecidableAnd _ _ _
    (@instDecidableAnd _ _ _ inferInstance)))

theorem weight_switched (c : W → ZMod 2) (τ : W → W → ZMod 2) {H : SimpleGraph W} {u v : W}
    (p : H.Walk u v) : Routing.weight (fun u v => c u + c v + τ u v) p.support =
      c u + c v + Routing.weight τ p.support := by
  induction p with
  | nil => simp [Routing.weight, CharTwo.add_self_eq_zero]
  | cons h p ih =>
    rw [weight_cons, ih, weight_cons]
    have key : ∀ a b c d e : ZMod 2, a + b + d + (b + c + e) = a + c + (d + e) := by decide
    exact key _ _ _ _ _

/-- A valid pattern whose six paths have label one after switching. -/
theorem PatternValid.hasOddK4 [DecidableEq W] {E : List (W × W × Bool)} {t : Fin 4 → W}
    {L : List (List W)} (h : PatternValid E t L) (c : W → ZMod 2)
    (hodd : ∀ i j : Fin 4, i < j →
      c (t i) + c (t j) + Routing.weight (edgeLabel E) (L.getD (pathPlace i j) []) = 1) :
    HasOddK4 (edgeGraph E) (switched E c) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hex : ∀ i j : Fin 4, ∃ p : (edgeGraph E).Walk (t i) (t j),
      i < j → p.support = L.getD (pathPlace i j) [] := by
    intro i j
    by_cases hij : i < j
    · obtain ⟨p, hp⟩ := exists_walk_of_list _ _ _ (h2 i j hij).1 (h2 i j hij).2.1 (h3 i j hij)
      exact ⟨p, fun _ => hp⟩
    · have hconn : ∀ i : Fin 4, (edgeGraph E).Reachable (t 0) (t i) := by
        intro i
        by_cases hi : i = 0
        · subst hi; exact Reachable.refl _
        · have hi := Fin.pos_of_ne_zero hi
          obtain ⟨p, -⟩ := exists_walk_of_list _ _ _ (h2 0 i hi).1 (h2 0 i hi).2.1 (h3 0 i hi)
          exact ⟨p⟩
      obtain ⟨p⟩ := (hconn i).symm.trans (hconn j)
      exact ⟨p, fun h => absurd h hij⟩
  choose p hp using hex
  refine ⟨t, p, fun i j hij => ?_, fun i j hij => ⟨?_, ?_, ?_, ?_⟩⟩
  · rcases lt_trichotomy i j with h | h | h
    · exact absurd hij (h1 i j h)
    · exact h
    · exact absurd hij.symm (h1 j i h)
  · rw [Walk.isPath_def, hp i j hij]; exact (h2 i j hij).2.2
  · exact (weight_switched c (edgeLabel E) (p i j)).trans (by rw [hp i j hij]; exact hodd i j hij)
  · intro m hm
    rw [hp i j hij] at hm
    exact h4 i j hij m hm
  · intro k l hkl hne x hx hx'
    rw [hp i j hij] at hx
    rw [hp k l hkl] at hx'
    exact h5 i j k l hij hkl hne x hx hx'

end GyarfasNearlyBipartite
