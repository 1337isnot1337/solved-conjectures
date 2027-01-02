import Conjectures.ChenPrescribedParityMarker.Statement
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Sym.Card

/-!
# Signed edges and shared terminals

Every edge has a bit, and a demand prescribes the sum of the bits on its path modulo two.  Different
demands may share terminals.  Subdividing the edges with bit zero and giving every demand two private
leaves, attached by paths of length two, turns this into the problem for prescribed length parities.
-/

namespace ChenPrescribedParityMarker

open SimpleGraph

variable {V ι : Type}

/-- The sum modulo two of the bits of the edges of a walk. -/
def bitSum {G : SimpleGraph V} (bit : Sym2 V → Bool) {a b : V} (p : G.Walk a b) : Bool :=
  (p.edges.map bit).foldr xor false

/-- The vertices of the auxiliary graph: old vertices, one vertex for each pair of old vertices, and
an inner vertex and a leaf for each terminal. -/
inductive GV (V ι : Type) : Type
  | old (v : V)
  | sub (e : Sym2 V)
  | inner (s : ι × Bool)
  | leaf (s : ι × Bool)

/-- One direction of the edges of the auxiliary graph. -/
inductive GAdj (G : SimpleGraph V) (bit : Sym2 V → Bool) (T : ι × Bool → V) : GV V ι → GV V ι → Prop
  | keep {u v : V} (h : G.Adj u v) (hb : bit s(u, v) = true) : GAdj G bit T (.old u) (.old v)
  | half {u v : V} (h : G.Adj u v) (hb : bit s(u, v) = false) : GAdj G bit T (.old u) (.sub s(u, v))
  | arm (s : ι × Bool) : GAdj G bit T (.old (T s)) (.inner s)
  | tip (s : ι × Bool) : GAdj G bit T (.inner s) (.leaf s)

/-- The auxiliary graph: edges with bit zero are subdivided once, edges with bit one are kept, and
for every `s` there is a path of length two from `T s` to a new leaf. -/
def gadget (G : SimpleGraph V) (bit : Sym2 V → Bool) (T : ι × Bool → V) : SimpleGraph (GV V ι) where
  Adj x y := GAdj G bit T x y ∨ GAdj G bit T y x
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun x h => by
    rcases h with h | h <;> cases h with
      | keep h _ => exact h.ne rfl⟩

noncomputable instance [Fintype V] [Fintype ι] : Fintype (GV V ι) := by
  classical
  refine Fintype.ofSurjective (α := (V ⊕ Sym2 V) ⊕ ((ι × Bool) ⊕ (ι × Bool)))
    (fun x => match x with
      | .inl (.inl v) => .old v
      | .inl (.inr e) => .sub e
      | .inr (.inl s) => .inner s
      | .inr (.inr s) => .leaf s) ?_
  rintro (v | e | s | s)
  · exact ⟨.inl (.inl v), rfl⟩
  · exact ⟨.inl (.inr e), rfl⟩
  · exact ⟨.inr (.inl s), rfl⟩
  · exact ⟨.inr (.inr s), rfl⟩

section

variable {G : SimpleGraph V} {bit : Sym2 V → Bool} {T : ι × Bool → V}

lemma gadget_adj {x y : GV V ι} (h : GAdj G bit T x y ∨ GAdj G bit T y x) :
    (gadget G bit T).Adj x y := h

lemma gadget_cases {x y : GV V ι} (h : (gadget G bit T).Adj x y) :
    GAdj G bit T x y ∨ GAdj G bit T y x := h

/-- A path between old vertices lifts to the auxiliary graph. -/
lemma lift_path {a b : V} (p : G.Walk a b) (hp : p.IsPath) :
    ∃ P : (gadget G bit T).Walk (.old a) (.old b), P.IsPath ∧
      (Odd P.length ↔ bitSum bit p = true) ∧ (∀ v, .old v ∈ P.support → v ∈ p.support) ∧
      (∀ e, .sub e ∈ P.support → e ∈ p.edges) ∧ (∀ s, .inner s ∉ P.support) ∧
      ∀ s, .leaf s ∉ P.support := by
  induction p with
  | nil => exact ⟨.nil, by simp, by simp [bitSum], by simp, by simp, by simp, by simp⟩
  | @cons a c b h p ih =>
    obtain ⟨hp1, ha⟩ := (Walk.cons_isPath_iff h p).mp hp
    obtain ⟨P, h1, h2, h3, h4, h5, h6⟩ := ih hp1
    have haP : (GV.old a : GV V ι) ∉ P.support := fun h => ha (h3 a h)
    cases hb : bit s(a, c) with
    | true =>
      refine ⟨.cons (gadget_adj (Or.inl (GAdj.keep h hb))) P, (Walk.cons_isPath_iff _ P).mpr ⟨h1, haP⟩, ?_, ?_, ?_,
        by simpa using h5, by simpa using h6⟩
      · rw [Walk.length_cons, Nat.odd_add_one, h2]
        simp [bitSum, hb]
      · intro v hv
        simp only [Walk.support_cons, List.mem_cons, GV.old.injEq] at hv ⊢
        exact hv.imp id (h3 v)
      · intro e he
        simp only [Walk.support_cons, List.mem_cons, Walk.edges_cons, reduceCtorEq, false_or] at he ⊢
        exact Or.inr (h4 e he)
    | false =>
      have hs : (GV.sub s(a, c) : GV V ι) ∉ P.support := fun h =>
        ha (p.fst_mem_support_of_mem_edges (h4 _ h))
      refine ⟨.cons (gadget_adj (Or.inl (GAdj.half h hb))) (.cons (gadget_adj (Or.inr (by
        rw [Sym2.eq_swap] at hb ⊢; exact GAdj.half h.symm hb))) P), ?_, ?_, ?_, ?_,
        by simpa using h5, by simpa using h6⟩
      · rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff]
        exact ⟨⟨h1, hs⟩, by simpa using haP⟩
      · rw [Walk.length_cons, Walk.length_cons, Nat.odd_add_one, Nat.odd_add_one, not_not, h2]
        simp [bitSum, hb]
      · intro v hv
        simp only [Walk.support_cons, List.mem_cons, GV.old.injEq, reduceCtorEq, false_or] at hv ⊢
        exact hv.imp id (h3 v)
      · intro e he
        simp only [Walk.support_cons, List.mem_cons, Walk.edges_cons, reduceCtorEq, false_or,
          GV.sub.injEq] at he ⊢
        exact he.imp id (h4 e)

/-- A path of the auxiliary graph between old vertices projects to a path. -/
lemma project_path (n : ℕ) : ∀ {a b : V} (P : (gadget G bit T).Walk (.old a) (.old b)),
    P.length ≤ n → P.IsPath → ∃ p : G.Walk a b, p.IsPath ∧ (Odd P.length ↔ bitSum bit p = true) ∧
      (∀ v, v ∈ p.support ↔ .old v ∈ P.support) ∧ ∀ e, .sub e ∈ P.support → e ∈ p.edges := by
  induction n with
  | zero =>
    intro a b P hn _
    cases P with
    | nil => exact ⟨.nil, by simp, by simp [bitSum], by simp, by simp⟩
    | cons h Q => simp at hn
  | succ n ih =>
    intro a b P hn hP
    cases P with
    | nil => exact ⟨.nil, by simp, by simp [bitSum], by simp, by simp⟩
    | @cons _ x _ k Q =>
      obtain ⟨hQ, haQ⟩ := (Walk.cons_isPath_iff k Q).mp hP
      rw [Walk.length_cons] at hn
      rcases gadget_cases k with h | h
      · cases h with
        | @keep _ c h hb =>
          obtain ⟨p, h1, h2, h3, h4⟩ := ih Q (by omega) hQ
          refine ⟨.cons h p, (Walk.cons_isPath_iff h p).mpr ⟨h1, fun h' => haQ ((h3 a).mp h')⟩,
            ?_, fun v => ?_, fun e he => ?_⟩
          · rw [Walk.length_cons, Nat.odd_add_one, h2]
            simp [bitSum, hb]
          · simp [h3]
          · simp only [Walk.support_cons, List.mem_cons, Walk.edges_cons, reduceCtorEq,
              false_or] at he ⊢
            exact Or.inr (h4 e he)
        | @half _ c h hb =>
          cases Q with
          | @cons _ y _ k' R =>
            obtain ⟨hR, hsR⟩ := (Walk.cons_isPath_iff k' R).mp hQ
            obtain ⟨z, rfl, hz⟩ : ∃ z, y = .old z ∧ z ∈ s(a, c) := by
              rcases gadget_cases k' with h' | h'
              · cases h'
              · generalize he : s(a, c) = e at h' ⊢
                clear hP hQ haQ hsR hn k k'
                cases h' with
                | @half u v _ _ => exact ⟨u, rfl, Sym2.mem_mk_left _ _⟩
            have hza : z = c := by
              rcases Sym2.mem_iff.mp hz with rfl | rfl
              · exact absurd (by simp : (GV.old z : GV V ι) ∈ (Walk.cons k' R).support) haQ
              · rfl
            subst hza
            rw [Walk.length_cons] at hn
            obtain ⟨p, h1, h2, h3, h4⟩ := ih R (by omega) hR
            have haR : (GV.old a : GV V ι) ∉ R.support := fun h => haQ (by simp [h])
            refine ⟨.cons h p, (Walk.cons_isPath_iff h p).mpr ⟨h1, fun h' => haR ((h3 a).mp h')⟩,
              ?_, fun v => ?_, fun e he => ?_⟩
            · rw [Walk.length_cons, Walk.length_cons, Nat.odd_add_one, Nat.odd_add_one, not_not, h2]
              simp [bitSum, hb]
            · simp [h3]
            · simp only [Walk.support_cons, List.mem_cons, Walk.edges_cons, reduceCtorEq, false_or,
                GV.sub.injEq] at he ⊢
              exact he.imp id (h4 e)
        | arm s =>
          exfalso
          cases Q with
          | @cons _ y _ k' R =>
            rcases gadget_cases k' with h' | h'
            · cases h'
              cases R with
              | @cons _ w _ k'' R' =>
                rcases gadget_cases k'' with h'' | h''
                · cases h''
                · cases h''
                  have := ((Walk.cons_isPath_iff _ _).mp hQ).2
                  exact this (by simp)
            · cases h'
              exact haQ (by simp)
      · cases h with
        | @keep c _ h hb =>
          obtain ⟨p, h1, h2, h3, h4⟩ := ih Q (by omega) hQ
          rw [Sym2.eq_swap] at hb
          refine ⟨.cons h.symm p, (Walk.cons_isPath_iff _ p).mpr ⟨h1, fun h' => haQ ((h3 a).mp h')⟩,
            ?_, fun v => ?_, fun e he => ?_⟩
          · rw [Walk.length_cons, Nat.odd_add_one, h2]
            simp [bitSum, hb]
          · simp [h3]
          · simp only [Walk.support_cons, List.mem_cons, Walk.edges_cons, reduceCtorEq,
              false_or] at he ⊢
            exact Or.inr (h4 e he)

/-- A path that starts at a leaf goes through the inner vertex to the terminal. -/
lemma strip_leaf {s : ι × Bool} {w : GV V ι} (P : (gadget G bit T).Walk (.leaf s) w) (hP : P.IsPath)
    (h1 : w ≠ .leaf s) (h2 : w ≠ .inner s) : ∃ R : (gadget G bit T).Walk (.old (T s)) w,
      R.IsPath ∧ P.length = R.length + 2 ∧ P.support = .leaf s :: .inner s :: R.support := by
  cases P with
  | nil => exact absurd rfl h1
  | cons k Q =>
    obtain ⟨hQ, hlQ⟩ := (Walk.cons_isPath_iff k Q).mp hP
    rcases gadget_cases k with h | h
    · cases h
    · cases h
      cases Q with
      | nil => exact absurd rfl h2
      | cons k' R =>
        rcases gadget_cases k' with h' | h'
        · cases h'
          exact absurd (by simp) hlQ
        · cases h'
          exact ⟨R, ((Walk.cons_isPath_iff _ R).mp hQ).1, by simp, by simp⟩

lemma add_leaf {s : ι × Bool} {w : GV V ι} (R : (gadget G bit T).Walk (.old (T s)) w)
    (hR : R.IsPath) (h1 : .leaf s ∉ R.support) (h2 : .inner s ∉ R.support) :
    ∃ P : (gadget G bit T).Walk (.leaf s) w, P.IsPath ∧ P.length = R.length + 2 ∧
      P.support = .leaf s :: .inner s :: R.support := by
  refine ⟨.cons (gadget_adj (Or.inr (GAdj.tip s))) (.cons (gadget_adj (Or.inr (GAdj.arm s))) R), ?_, by simp, by simp⟩
  rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff]
  exact ⟨⟨hR, h2⟩, by simpa using h1⟩

/-- Paths between two leaves project to paths between the terminals. -/
lemma project_leaves {s s' : ι × Bool} (hs : s' ≠ s)
    (P : (gadget G bit T).Walk (.leaf s) (.leaf s')) (hP : P.IsPath) :
    ∃ p : G.Walk (T s) (T s'), p.IsPath ∧ (Odd P.length ↔ bitSum bit p = true) ∧
      ∀ v, v ∈ p.support → .old v ∈ P.support := by
  obtain ⟨R, r1, r2, r3⟩ := strip_leaf P hP (by simpa using hs) (by simp)
  obtain ⟨Q, q1, q2, q3⟩ := strip_leaf R.reverse r1.reverse (by simp) (by simp)
  obtain ⟨p, p1, p2, p3, _⟩ := project_path _ Q.reverse le_rfl q1.reverse
  rw [Walk.length_reverse] at p2 q2
  refine ⟨p, p1, ?_, fun v hv => ?_⟩
  · rw [← p2, r2, q2, Nat.odd_iff, Nat.odd_iff]; omega
  · have h1 := (p3 v).mp hv
    rw [Walk.support_reverse, List.mem_reverse] at h1
    have h2 : (.old v : GV V ι) ∈ R.reverse.support := by
      rw [q3]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h1)
    rw [Walk.support_reverse, List.mem_reverse] at h2
    rw [r3]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h2)

/-- Paths between the terminals lift to paths between the leaves. -/
lemma lift_leaves {s s' : ι × Bool} (hs : s' ≠ s) (p : G.Walk (T s) (T s')) (hp : p.IsPath) :
    ∃ P : (gadget G bit T).Walk (.leaf s) (.leaf s'), P.IsPath ∧
      (Odd P.length ↔ bitSum bit p = true) ∧ (∀ v, .old v ∈ P.support → v ∈ p.support) ∧
      (∀ e, .sub e ∈ P.support → e ∈ p.edges) ∧ (∀ r, .inner r ∈ P.support → r = s ∨ r = s') ∧
      ∀ r, .leaf r ∈ P.support → r = s ∨ r = s' := by
  obtain ⟨Q, q1, q2, q3, q4, q5, q6⟩ := lift_path (bit := bit) (T := T) p hp
  obtain ⟨R, r1, r2, r3⟩ := add_leaf Q q1 (q6 _) (q5 _)
  obtain ⟨P, p1, p2, p3⟩ := add_leaf (s := s') R.reverse r1.reverse
    (by rw [Walk.support_reverse, List.mem_reverse, r3]; simp [q6, hs])
    (by rw [Walk.support_reverse, List.mem_reverse, r3]; simp [q5, hs])
  have hmem : ∀ x, x ∈ P.reverse.support ↔
      x = .leaf s' ∨ x = .inner s' ∨ x = .leaf s ∨ x = .inner s ∨ x ∈ Q.support := by
    intro x
    rw [Walk.support_reverse, List.mem_reverse, p3, List.mem_cons, List.mem_cons,
      Walk.support_reverse, List.mem_reverse, r3, List.mem_cons, List.mem_cons]
  refine ⟨P.reverse, p1.reverse, ?_, fun v hv => ?_, fun e he => ?_, fun r hr => ?_, fun r hr => ?_⟩
  · rw [← q2, Walk.length_reverse, p2, Walk.length_reverse, r2, Nat.odd_iff, Nat.odd_iff]; omega
  · exact q3 v (by simpa using (hmem _).mp hv)
  · exact q4 e (by simpa using (hmem _).mp he)
  · have := (hmem _).mp hr
    simp only [reduceCtorEq, GV.inner.injEq, q5, false_or, or_false] at this
    exact this.symm
  · have := (hmem _).mp hr
    simp only [reduceCtorEq, GV.leaf.injEq, q6, false_or, or_false] at this
    exact this.symm

end

/-- The pairs of leaves. -/
def leafPairs (V ι : Type) : ι × Bool ↪ GV V ι := ⟨.leaf, fun _ _ h => GV.leaf.inj h⟩

/-- **Signed edges and shared terminals.**  For every `t` there is a bound such that the following
holds for every finite graph `G`, all bits on its edges, all finite families of demands `i` between
`T (i, false)` and `T (i, true)`, and all prescribed bits `target i`.  Either `t` different demands
have simple paths with the prescribed bit sums and at most two paths through each vertex, or at most
`bound` vertices meet all simple paths with the prescribed bit sums. -/
theorem signed_packing_or_cover (t : ℕ) : ∃ bound : ℕ, ∀ (V ι : Type) [Fintype V] [Fintype ι]
    (G : SimpleGraph V) (bit : Sym2 V → Bool) (T : ι × Bool → V) (target : ι → Bool),
    (∃ (I : Fin t ↪ ι) (P : ∀ j, G.Walk (T (I j, false)) (T (I j, true))),
      (∀ j, (P j).IsPath ∧ bitSum bit (P j) = target (I j)) ∧
        ∀ v, Set.ncard {j | v ∈ (P j).support} ≤ 2) ∨
    ∃ S : Finset V, S.card ≤ bound ∧
      ∀ (i : ι) (p : G.Walk (T (i, false)) (T (i, true))), p.IsPath → bitSum bit p = target i →
        ∃ v ∈ S, v ∈ p.support := by
  classical
  obtain ⟨f, hf⟩ := parity_packing_or_cover t
  refine ⟨f, fun V ι _ _ G bit T target => ?_⟩
  rcases hf (GV V ι) ι (gadget G bit T) (leafPairs V ι) (fun i => !target i) with
    ⟨I, P, hP, hc⟩ | ⟨S, hS, hh⟩
  · left
    have hex : ∀ j, ∃ p : G.Walk (T (I j, false)) (T (I j, true)),
        (p.IsPath ∧ bitSum bit p = target (I j)) ∧ ∀ v, v ∈ p.support → .old v ∈ (P j).support := by
      intro j
      obtain ⟨p, p1, p2, p3⟩ := project_leaves (by simp) (P j) (hP j).1
      have h1 : Even (P j).length ↔ (!target (I j)) = true := (hP j).2
      have h2 : ¬ (!target (I j)) = true ↔ bitSum bit p = true :=
        ((not_congr h1).symm.trans Nat.not_even_iff_odd).trans p2
      refine ⟨p, ⟨p1, ?_⟩, p3⟩
      cases h3 : bitSum bit p <;> cases h4 : target (I j) <;> simp_all
    choose p hp hpP using hex
    refine ⟨I, p, hp, fun v => ?_⟩
    exact (Set.ncard_le_ncard (fun j hj => hpP j v hj) (Set.toFinite _)).trans (hc (.old v))
  · right
    let π : GV V ι → V := fun x => match x with
      | .old v => v
      | .sub e => e.out.1
      | .inner s => T s
      | .leaf s => T s
    refine ⟨S.image π, Finset.card_image_le.trans hS, fun i p hp hb => ?_⟩
    obtain ⟨P, p1, p2, p3, p4, p5, p6⟩ := lift_leaves (bit := bit) (by simp) p hp
    have he : Even P.length ↔ (!target i) = true := by
      rw [← Nat.not_odd_iff_even, p2, hb]; cases target i <;> simp
    obtain ⟨x, hx, hxP⟩ := hh i P ⟨p1, he⟩
    refine ⟨π x, Finset.mem_image_of_mem π hx, ?_⟩
    cases x with
    | old v => exact p3 v hxP
    | sub e =>
      have h1 := p4 e hxP
      have h2 : e = s(e.out.1, e.out.2) := (Quot.out_eq e).symm
      rw [h2] at h1
      exact p.fst_mem_support_of_mem_edges h1
    | inner s =>
      rcases p5 s hxP with rfl | rfl
      · exact p.start_mem_support
      · exact p.end_mem_support
    | leaf s =>
      rcases p6 s hxP with rfl | rfl
      · exact p.start_mem_support
      · exact p.end_mem_support

end ChenPrescribedParityMarker
