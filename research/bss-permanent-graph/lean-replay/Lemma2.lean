import Lean

/- Polynomialized computation trees. Guards represent defined divisions;
   tests carry cleared equality numerators. No permanent-specific theorem
   or approximation bound is imported. -/
namespace Nous.BSS

attribute [local instance] Classical.propDecidable

inductive Tree (P : Type) where
  | leaf (accept : Bool)
  | guard (p : P) (next : Tree P)
  | test (p : P) (zero nonzero : Tree P)

noncomputable def Tree.run {P X K : Type} [Zero K] (eval : P → X → K)
    (x : X) : Tree P → Option Bool
  | .leaf b => some b
  | .guard p t => if eval p x = 0 then none else t.run eval x
  | .test p t u => if eval p x = 0 then t.run eval x else u.run eval x

-- Reachability retains guards and branch choices; reaching the current test
-- does not require taking that test's successor.
def Tree.Reaches {P X K : Type} [Zero K] (eval : P → X → K)
    (x : X) (e : P) : Tree P → Prop
  | .leaf _ => False
  | .guard p t => eval p x ≠ 0 ∧ t.Reaches eval x e
  | .test p t u => e = p ∨ (eval p x = 0 ∧ t.Reaches eval x e) ∨
      (eval p x ≠ 0 ∧ u.Reaches eval x e)

-- Explicit premises reflect the two polynomial nonvanishing facts.
theorem Tree.extract
    {P X K : Type} [Zero P] [Zero K] (eval : P → X → K)
    (g : P) (G : X → Prop)
    (eval_zero : ∀ x, eval 0 x = 0)
    (g_nonzero : g ≠ 0)
    (graph_eq : ∀ x, G x ↔ eval g x = 0)
    (ambient_avoid : ∀ ps : List P, (∀ p ∈ ps, p ≠ 0) →
      ∃ x, ∀ p ∈ ps, eval p x ≠ 0)
    (graph_avoid : ∀ ps : List P, (∀ p ∈ ps, ∃ x, G x ∧ eval p x ≠ 0) →
      ∃ x, G x ∧ ∀ p ∈ ps, eval p x ≠ 0)
    (t : Tree P)
    (correct : ∀ x, t.run eval x = some (if G x then true else false)) :
    ∃ e, e ≠ 0 ∧ (∀ x, G x → eval e x = 0) ∧
      ∃ x, G x ∧ t.Reaches eval x e := by
  classical
  let Good := fun (ps : List P) => ∀ p ∈ ps, ∃ x, G x ∧ eval p x ≠ 0
  let Avoid := fun (ps : List P) x => ∀ p ∈ ps, eval p x ≠ 0
  have addGood (p : P) (ps : List P) (hg : Good ps)
      (hp : ∃ x, G x ∧ eval p x ≠ 0) : Good (p :: ps) := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hp
    · exact hg q hq
  have go (u : Tree P) (ps : List P) (hg : Good ps)
      (hc : ∀ x, Avoid ps x →
        u.run eval x = some (if G x then true else false)) :
      ∃ e, e ≠ 0 ∧ (∀ x, G x → eval e x = 0) ∧
        ∃ x, G x ∧ Avoid ps x ∧ u.Reaches eval x e := by
    induction u generalizing ps with
    | leaf b =>
      cases b with
      | false =>
        obtain ⟨x, hx, ha⟩ := graph_avoid ps hg
        have h := hc x ha
        simp [Tree.run, hx] at h
      | true =>
        have nz : ∀ p ∈ g :: ps, p ≠ 0 := by
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hp
          · exact g_nonzero
          · obtain ⟨x, _, hpx⟩ := hg p hp
            intro he
            exact hpx (he ▸ eval_zero x)
        obtain ⟨x, ha⟩ := ambient_avoid (g :: ps) nz
        have hx : ¬G x := fun h => ha g (by simp) ((graph_eq x).mp h)
        have h := hc x (fun p hp => ha p (List.mem_cons_of_mem _ hp))
        simp [Tree.run, hx] at h
    | guard p u ih =>
      by_cases he : ∀ x, G x → eval p x = 0
      · obtain ⟨x, hx, ha⟩ := graph_avoid ps hg
        have h := hc x ha
        simp [Tree.run, he x hx, hx] at h
      · have hp : ∃ x, G x ∧ eval p x ≠ 0 := by
          apply Classical.byContradiction
          intro hn
          apply he
          intro x hx
          apply Classical.byContradiction
          intro hz
          exact hn ⟨x, hx, hz⟩
        obtain ⟨e, hne, hv, x, hx, ha, hr⟩ :=
          ih (p :: ps) (addGood p ps hg hp) (by
            intro x ha
            simpa [Tree.run, ha p (by simp)] using
              hc x (fun q hq => ha q (List.mem_cons_of_mem _ hq)))
        exact ⟨e, hne, hv, x, hx, fun q hq => ha q (List.mem_cons_of_mem _ hq),
          ha p (by simp), hr⟩
    | test p u v ihu ihv =>
      by_cases he : ∀ x, G x → eval p x = 0
      · by_cases hz : p = 0
        · obtain ⟨e, hne, hv, x, hx, ha, hr⟩ := ihu ps hg (by
            intro x ha
            simpa [Tree.run, hz, eval_zero] using hc x ha)
          exact ⟨e, hne, hv, x, hx, ha, Or.inr (Or.inl ⟨he x hx, hr⟩)⟩
        · obtain ⟨x, hx, ha⟩ := graph_avoid ps hg
          exact ⟨p, hz, he, x, hx, ha, Or.inl rfl⟩
      · have hp : ∃ x, G x ∧ eval p x ≠ 0 := by
          apply Classical.byContradiction
          intro hn
          apply he
          intro x hx
          apply Classical.byContradiction
          intro hz
          exact hn ⟨x, hx, hz⟩
        obtain ⟨e, hne, hv, x, hx, ha, hr⟩ :=
          ihv (p :: ps) (addGood p ps hg hp) (by
            intro x ha
            simpa [Tree.run, ha p (by simp)] using
              hc x (fun q hq => ha q (List.mem_cons_of_mem _ hq)))
        exact ⟨e, hne, hv, x, hx, fun q hq => ha q (List.mem_cons_of_mem _ hq),
          Or.inr (Or.inr ⟨ha p (by simp), hr⟩)⟩
  obtain ⟨e, hn, hv, x, hx, _, hr⟩ :=
    go t [] (by simp [Good]) (fun x _ => correct x)
  exact ⟨e, hn, hv, x, hx, hr⟩

-- Reduces each finite avoidance premise to the one-polynomial density
-- property and closure of the relevant nonzero polynomials under product.
theorem finite_avoid_of_product
    {P X K : Type} [One P] [Mul P] [Zero K]
    (eval : P → X → K) (D : X → Prop) (good : P → Prop)
    (one_good : good 1)
    (mul_good : ∀ p q, good p → good q → good (p * q))
    (nonzero_factors : ∀ p q x, eval (p * q) x ≠ 0 →
      eval p x ≠ 0 ∧ eval q x ≠ 0)
    (single : ∀ p, good p → ∃ x, D x ∧ eval p x ≠ 0)
    (ps : List P) (h : ∀ p ∈ ps, good p) :
    ∃ x, D x ∧ ∀ p ∈ ps, eval p x ≠ 0 := by
  let prod := List.foldr (· * ·) (1 : P)
  have good_prod (qs : List P) (hq : ∀ p ∈ qs, good p) : good (prod qs) := by
    induction qs with
    | nil => exact one_good
    | cons a as ih =>
      exact mul_good a (prod as) (hq a (by simp))
        (ih (fun p hp => hq p (List.mem_cons_of_mem _ hp)))
  have avoid (qs : List P) (x : X) (hn : eval (prod qs) x ≠ 0) :
      ∀ p ∈ qs, eval p x ≠ 0 := by
    induction qs with
    | nil => simp
    | cons a as ih =>
      obtain ⟨ha, hs⟩ := nonzero_factors a (prod as) x hn
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ha
      · exact ih hs p hp
  obtain ⟨x, hx, hn⟩ := single (prod ps) (good_prod ps h)
  exact ⟨x, hx, avoid ps x hn⟩

theorem masked_test (a g : Int) (guard : a ≠ 0) :
    a * a * g = 0 ↔ g = 0 := by
  simp [Int.mul_eq_zero, guard]

theorem paired_cost_bound (T a m b : Nat)
    (h₁ : a + m + b ≤ T) (h₂ : 1 ≤ b) :
    4 * a + 2 * m + 3 ≤ 4 * T - 1 := by omega

#print axioms Tree.extract
#print axioms finite_avoid_of_product
#print axioms masked_test
#print axioms paired_cost_bound

end Nous.BSS
