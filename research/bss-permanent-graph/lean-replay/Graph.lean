import GateBudget
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Div

namespace Nous.BSS
namespace Graph

attribute [local instance] Classical.propDecidable
variable {I K : Type} [Field K]

abbrev Ambient (I K : Type) [Field K] := MvPolynomial (Option I) K
abbrev Base (I K : Type) [Field K] := MvPolynomial I K
abbrev Point (I K : Type) := (I → K) × K

noncomputable def ptEval (x : Point I K) : Ambient I K →+* K :=
  MvPolynomial.eval (fun j => Option.elim j x.2 x.1)

noncomputable def normal (f : Base I K) : Ambient I K :=
  (MvPolynomial.optionEquivLeft K I).symm (Polynomial.X - Polynomial.C f)

noncomputable def restrict (f : Base I K) : Ambient I K →+* Base I K :=
  (Polynomial.evalRingHom f).comp (MvPolynomial.optionEquivLeft K I).toRingHom

theorem eval_at {x : Point I K} {p : Ambient I K} :
    ptEval x p =
      Polynomial.eval₂ (MvPolynomial.eval x.1) x.2
        (MvPolynomial.optionEquivLeft K I p) := by
  rw [ptEval, MvPolynomial.optionEquivLeft_elim_eval, Polynomial.eval_map]

theorem restrict_at (f : Base I K) (x : I → K) (p : Ambient I K) :
    MvPolynomial.eval x (restrict f p) = ptEval (x, MvPolynomial.eval x f) p := by
  rw [eval_at]
  exact (Polynomial.eval₂_hom (MvPolynomial.eval x) f).symm

theorem graph_eq (f : Base I K) (x : Point I K) :
    x.2 = MvPolynomial.eval x.1 f ↔ ptEval x (normal f) = 0 := by
  rw [eval_at]
  simp [normal, sub_eq_zero]

theorem normal_ne_zero (f : Base I K) : normal f ≠ 0 := by
  intro h
  have he := congrArg (ptEval ((fun _ : I => 0), MvPolynomial.eval (fun _ => 0) f + 1)) h
  rw [map_zero, ← graph_eq] at he
  have he' : MvPolynomial.eval (fun _ : I => 0) f + 1 =
      MvPolynomial.eval (fun _ : I => 0) f + 0 := by rw [add_zero]; exact he
  exact one_ne_zero (add_left_cancel he')

private theorem at_nonzero [Infinite K] (p : Ambient I K) (h : p ≠ 0) :
    ∃ x : Point I K, ptEval x p ≠ 0 := by
  apply Classical.byContradiction
  intro hn
  apply h
  apply MvPolynomial.funext
  intro z
  have hz : (fun j => Option.elim j (z none) (fun i => z (some i))) = z := by
    funext i; cases i <;> rfl
  have he : ptEval ((fun i => z (some i)), z none) p = 0 := by
    apply Classical.byContradiction
    intro he
    exact hn ⟨_, he⟩
  simpa [ptEval, hz] using he

theorem ambient_avoid [Infinite K] (ps : List (Ambient I K)) (h : ∀ p ∈ ps, p ≠ 0) :
    ∃ x : Point I K, ∀ p ∈ ps, ptEval x p ≠ 0 := by
  obtain ⟨x, _, hx⟩ := finite_avoid_of_product
    (fun p x => ptEval x p) (fun _ => True) (fun p => p ≠ 0)
    one_ne_zero (fun _ _ => mul_ne_zero)
    (by
      intro p q x hpq
      rw [map_mul] at hpq
      exact ⟨fun hp => hpq (by simp [hp]), fun hq => hpq (by simp [hq])⟩)
    (fun p hp => by obtain ⟨x,hx⟩ := at_nonzero p hp; exact ⟨x,trivial,hx⟩)
    ps h
  exact ⟨x,hx⟩

theorem graph_avoid [Infinite K] (f : Base I K) (ps : List (Ambient I K))
    (h : ∀ p ∈ ps, ∃ x : Point I K, x.2 = MvPolynomial.eval x.1 f ∧ ptEval x p ≠ 0) :
    ∃ x : Point I K, x.2 = MvPolynomial.eval x.1 f ∧ ∀ p ∈ ps, ptEval x p ≠ 0 := by
  have h' : ∀ p ∈ ps, restrict f p ≠ 0 := by
    intro p hp hz
    obtain ⟨⟨a,b⟩, he, hn⟩ := h p hp
    change b = MvPolynomial.eval a f at he
    subst b
    exact hn (by rw [← restrict_at, hz, map_zero])
  apply finite_avoid_of_product (fun p x => ptEval x p)
    (fun x : Point I K => x.2 = MvPolynomial.eval x.1 f)
    (fun p => restrict f p ≠ 0) (by simp)
    (by intro p q hp hq; rw [map_mul]; exact mul_ne_zero hp hq)
    (by
      intro p q x hpq
      rw [map_mul] at hpq
      exact ⟨fun hp => hpq (by simp [hp]), fun hq => hpq (by simp [hq])⟩)
    ?_ ps h'
  intro p hp
  have he : ∃ a : I → K, (MvPolynomial.eval a) (restrict f p) ≠ 0 := by
    apply Classical.byContradiction
    intro hn
    apply hp
    apply MvPolynomial.funext
    intro a
    simp only [map_zero]
    apply Classical.byContradiction
    intro hz
    exact hn ⟨a,hz⟩
  obtain ⟨a,ha⟩ := he
  exact ⟨(a,MvPolynomial.eval a f), rfl, by rw [← restrict_at]; exact ha⟩

theorem normal_dvd [Infinite K] (f : Base I K) {p : Ambient I K}
    (h : ∀ x : Point I K, x.2 = MvPolynomial.eval x.1 f → ptEval x p = 0) :
    normal f ∣ p := by
  have hz : restrict f p = 0 := by
    apply MvPolynomial.funext
    intro a
    rw [map_zero, restrict_at]
    exact h (a,MvPolynomial.eval a f) rfl
  let m := MvPolynomial.optionEquivLeft K I
  have hd : Polynomial.X - Polynomial.C f ∣ m p :=
    Polynomial.dvd_iff_isRoot.mpr hz
  obtain ⟨q,hq⟩ := hd
  refine ⟨m.symm q, m.injective ?_⟩
  simpa [m, normal, map_mul] using hq

def primitive (p : Ambient I K) : Prop :=
  (∃ i, p = MvPolynomial.X i) ∨ (∃ c, p = MvPolynomial.C c)

noncomputable def initial (names : Reg (Sum (Option I) K)) : Reg (Ambient I K × Ambient I K) :=
  fun i => (Sum.elim MvPolynomial.X MvPolynomial.C (names i), 1)

def input (names : Reg (Sum (Option I) K)) (x : Point I K) : Reg K :=
  fun i => Sum.elim (fun j => Option.elim j x.2 x.1) id (names i)

theorem init_value (names : Reg (Sum (Option I) K)) (x : Point I K) :
    (fun i => value (ptEval x) (initial names i)) = input names x := by
  funext i
  cases hn : names i <;> simp [value, ptEval, initial, input, hn]

theorem init_defined (names : Reg (Sum (Option I) K)) (x : Point I K) :
    ∀ i, defined (ptEval x) (initial names i) := by
  intro i; simp [defined, initial]

theorem init_primitive (names : Reg (Sum (Option I) K)) :
    ∀ i, pairIn primitive (initial names i) := by
  intro i
  refine ⟨?_, Or.inr ⟨1, by simp [initial]⟩⟩
  cases hn : names i with
  | inl j => exact Or.inl ⟨j, by simp [initial, hn]⟩
  | inr c => exact Or.inr ⟨c, by simp [initial, hn]⟩

/-- End-to-end Lemma 2 for polynomial graphs over any infinite field.
The source starts with only coordinate names and field constants; the
certificate uses a shared binary division-free straight-line trace.
The run bound applies only to actually executed paths. -/
theorem lemma2 [Infinite K] (f : Base I K) (t : Src)
    (names : Reg (Sum (Option I) K)) (T : Nat)
    (correct : ∀ x : Point I K, ∃ n ≤ T,
      t.run (input names x) =
        some ((if x.2 = MvPolynomial.eval x.1 f then true else false), n)) :
    ∃ e : Ambient I K, e ≠ 0 ∧ normal f ∣ e ∧
      ∃ seen c, Script primitive seen c ∧ seen e ∧ c ≤ 4*T-1 := by
  have hs : ∀ x : Point I K, (t.compile (initial names)).run (fun p y => ptEval y p) x =
      some (if x.2 = MvPolynomial.eval x.1 f then true else false) := by
    intro x
    obtain ⟨n, _, hn⟩ := correct x
    rw [t.compile_sound ptEval x (initial names) (init_defined names x),
      init_value, hn]
    rfl
  obtain ⟨e, hne, hv, x, _, reach⟩ := Tree.extract (fun p y => ptEval y p)
    (normal f) (fun x => x.2 = MvPolynomial.eval x.1 f)
    (fun x => map_zero (ptEval x)) (normal_ne_zero f) (graph_eq f)
    ambient_avoid (graph_avoid f) (t.compile (initial names)) hs
  obtain ⟨n, hn, hrun⟩ := correct x
  have hrun' : t.run (fun i => value (ptEval x) (initial names i)) =
      some ((if x.2 = MvPolynomial.eval x.1 f then true else false), n) := by
    rwa [init_value]
  obtain ⟨w,c,hc,he,hbound⟩ := t.reach_budget ptEval x e (initial names)
    Script.init (init_primitive names) (init_defined names x) hrun' reach
  exact ⟨e, hne, normal_dvd f hv, w, c, hc, he, by omega⟩

#print axioms lemma2

end Graph
end Nous.BSS
