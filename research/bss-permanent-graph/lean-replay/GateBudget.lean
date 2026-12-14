import FieldCompiler

namespace Nous.BSS
attribute [local instance] Classical.propDecidable

inductive Gate where | add | sub | mul

def Gate.act {P : Type} [Ring P] : Gate → P → P → P
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)

def insert {P : Type} (s : P → Prop) (p : P) (q : P) := s q ∨ q = p

-- Every insertion is one binary gate with operands already available.
-- This is a shared straight-line trace, not an expression tree.
inductive Script {P : Type} [Ring P] (basis : P → Prop) : (P → Prop) → Nat → Prop
  | init : Script basis basis 0
  | gate {s n a b} (pre : Script basis s n) (ha : s a) (hb : s b) (o : Gate) :
      Script basis (insert s (o.act a b)) (n+1)

def pairIn {P : Type} (s : P → Prop) (p : P × P) := s p.1 ∧ s p.2

theorem opBudget {P : Type} [Ring P] {basis s : P → Prop} {n : Nat}
    (h : Script basis s n) (o : Op) (l r : P × P) (hl : pairIn s l) (hr : pairIn s r) :
    ∃ s' n', Script basis s' n' ∧ n' ≤ n+4 ∧ (∀ p, s p → s' p) ∧
      pairIn s' (o.lower l r) := by
  cases o with
  | add =>
    let h1 := h.gate hl.1 hr.2 .mul
    let h2 := h1.gate (Or.inl hr.1) (Or.inl hl.2) .mul
    let h3 := h2.gate (Or.inl (Or.inr rfl)) (Or.inr rfl) .add
    let h4 := h3.gate (Or.inl (Or.inl (Or.inl hl.2))) (Or.inl (Or.inl (Or.inl hr.2))) .mul
    exact ⟨_, _, h4, by omega, fun _ hp => Or.inl (Or.inl (Or.inl (Or.inl hp))),
      Or.inl (Or.inr rfl), Or.inr rfl⟩
  | sub =>
    let h1 := h.gate hl.1 hr.2 .mul
    let h2 := h1.gate (Or.inl hr.1) (Or.inl hl.2) .mul
    let h3 := h2.gate (Or.inl (Or.inr rfl)) (Or.inr rfl) .sub
    let h4 := h3.gate (Or.inl (Or.inl (Or.inl hl.2))) (Or.inl (Or.inl (Or.inl hr.2))) .mul
    exact ⟨_, _, h4, by omega, fun _ hp => Or.inl (Or.inl (Or.inl (Or.inl hp))),
      Or.inl (Or.inr rfl), Or.inr rfl⟩
  | mul =>
    let h1 := h.gate hl.1 hr.1 .mul
    let h2 := h1.gate (Or.inl hl.2) (Or.inl hr.2) .mul
    exact ⟨_, _, h2, by omega, fun _ hp => Or.inl (Or.inl hp), Or.inl (Or.inr rfl), Or.inr rfl⟩
  | div =>
    let h1 := h.gate hl.1 hr.2 .mul
    let h2 := h1.gate (Or.inl hl.2) (Or.inl hr.1) .mul
    exact ⟨_, _, h2, by omega, fun _ hp => Or.inl (Or.inl hp), Or.inl (Or.inr rfl), Or.inr rfl⟩

theorem crossBudget {P : Type} [Ring P] {basis s : P → Prop} {n : Nat}
    (h : Script basis s n) (l r : P × P) (hl : pairIn s l) (hr : pairIn s r) :
    ∃ s', Script basis s' (n+3) ∧ s' (cross l r) := by
  let h1 := h.gate hl.1 hr.2 .mul
  let h2 := h1.gate (Or.inl hr.1) (Or.inl hl.2) .mul
  let h3 := h2.gate (Or.inl (Or.inr rfl)) (Or.inr rfl) .sub
  exact ⟨_, h3, Or.inr rfl⟩

theorem Src.reach_budget {P K X : Type} [CommRing P] [Field K]
    (ev : X → P →+* K) (t : Src) (x : X) (e : P)
    {basis s : P → Prop} {k n : Nat} {b : Bool} (r : Reg (P × P))
    (sc : Script basis s k) (hr : ∀ i, pairIn s (r i))
    (hd : ∀ i, defined (ev x) (r i))
    (h : t.run (fun i => value (ev x) (r i)) = some (b,n))
    (reach : (t.compile r).Reaches (fun p y => ev y p) x e) :
    ∃ u c, Script basis u c ∧ u e ∧ c+1 ≤ k+4*n := by
  induction t generalizing r s k n b with
  | leaf b => exact False.elim reach
  | step o i j t ih =>
    have good : ¬ (o = .div ∧ value (ev x) (r j) = 0) := by
      intro bad
      simp [Src.run, bad] at h
    have hn : o = .div → ev x (r j).1 ≠ 0 := by
      intro ho hz
      exact good ⟨ho, by simp [value, hz]⟩
    let r' := push (o.lower (r i) (r j)) r
    have hd' : ∀ i, defined (ev x) (r' i) := by
      intro a; cases a with
      | zero => exact lower_defined _ _ _ _ (hd i) (hd j) hn
      | succ a => exact hd a
    have eqr : (fun a => value (ev x) (r' a)) =
        push (o.act (value (ev x) (r i)) (value (ev x) (r j)))
          (fun a => value (ev x) (r a)) := by
      funext a; cases a with
      | zero => exact lower_value _ _ _ _ (hd i) (hd j) hn
      | succ a => rfl
    have hrun : bump (t.run (fun a => value (ev x) (r' a))) = some (b,n) := by
      rw [eqr]
      simpa [Src.run, good] using h
    have reach' : (t.compile r').Reaches (fun p y => ev y p) x e := by
      by_cases ho : o = .div
      · exact (show ev x (r j).1 ≠ 0 ∧
          (t.compile r').Reaches (fun p y => ev y p) x e by
          simpa [Src.compile, Tree.Reaches, ho, r'] using reach).2
      · simpa [Src.compile, ho, r'] using reach
    obtain ⟨s', k', sc', hk', hs', hv⟩ := opBudget sc o (r i) (r j) (hr i) (hr j)
    have hr' : ∀ i, pairIn s' (r' i) := by
      intro a; cases a with
      | zero => exact hv
      | succ a => exact ⟨hs' _ (hr a).1, hs' _ (hr a).2⟩
    cases ht : t.run (fun a => value (ev x) (r' a)) with
    | none => simp [ht, bump] at hrun
    | some z =>
      obtain ⟨b', n'⟩ := z
      have hlen : n = n'+1 := by simpa [ht, bump] using (congrArg (Option.map Prod.snd) hrun).symm
      obtain ⟨w,c,hsc,he,hc⟩ := ih r' sc' hr' hd' ht reach'
      exact ⟨w,c,hsc,he,by omega⟩
  | test i j t u iht ihu =>
    have rch : e = cross (r i) (r j) ∨
        (ev x (cross (r i) (r j)) = 0 ∧ (t.compile r).Reaches (fun p y => ev y p) x e) ∨
        (ev x (cross (r i) (r j)) ≠ 0 ∧ (u.compile r).Reaches (fun p y => ev y p) x e) := reach
    rcases rch with rfl | ⟨hz,ht⟩ | ⟨hn,hu⟩
    · have hn : n ≥ 1 := by
        have hbump : ∃ q, bump q = some (b,n) := ⟨_, h⟩
        obtain ⟨q,hq⟩ := hbump
        cases q with
        | none => simp [bump] at hq
        | some q =>
          have eq := congrArg (Option.map Prod.snd) hq
          simp [bump] at eq
          omega
      obtain ⟨w,hsc,he⟩ := crossBudget sc (r i) (r j) (hr i) (hr j)
      exact ⟨w,k+3,hsc,he,by omega⟩
    · have he := (cross_zero _ _ _ (hd i) (hd j)).mp hz
      have hh : bump (t.run (fun i => value (ev x) (r i))) = some (b,n) := by
        simpa [Src.run, he] using h
      cases hq : t.run (fun i => value (ev x) (r i)) with
      | none => simp [hq, bump] at hh
      | some q =>
        obtain ⟨z,m⟩ := q
        have hm : n = m+1 := by simpa [hq, bump] using (congrArg (Option.map Prod.snd) hh).symm
        obtain ⟨w,c,hsc,hwe,hc⟩ := iht r sc hr hd hq ht
        exact ⟨w,c,hsc,hwe,by omega⟩
    · have he := mt (cross_zero _ _ _ (hd i) (hd j)).mpr hn
      have hh : bump (u.run (fun i => value (ev x) (r i))) = some (b,n) := by
        simpa [Src.run, he] using h
      cases hq : u.run (fun i => value (ev x) (r i)) with
      | none => simp [hq, bump] at hh
      | some q =>
        obtain ⟨z,m⟩ := q
        have hm : n = m+1 := by simpa [hq, bump] using (congrArg (Option.map Prod.snd) hh).symm
        obtain ⟨w,c,hsc,hwe,hc⟩ := ihu r sc hr hd hq hu
        exact ⟨w,c,hsc,hwe,by omega⟩

#print axioms Src.reach_budget
end Nous.BSS
