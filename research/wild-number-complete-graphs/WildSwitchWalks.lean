import WildExchangeCuts

/-!
# Exhausting the choices in a union of two perfect matchings

On each alternating cycle a new perfect matching must take all the
edges of one old colour. It suffices to cover the vertices by walks
on which this choice is constant. The numerical certificate checks
coverage. Repetition of a walk or of a matching is harmless.
-/

namespace WildExchange.Bundle
open Finset WildFour

abbrev Partner := Vertex → Vertex

def within (m f g : Partner) : Prop := ∀ x, m x = f x ∨ m x = g x

private def walk (f g : Partner) : ℕ → Vertex → ℕ
  | 0, _ => 0
  | n+1, x => 2^x.val ||| 2^(f x).val ||| walk f g n (g (f x))

private def scan (f g : Partner) : ℕ → ℕ → List Vertex
  | 0, _ => []
  | n+1, seen =>
    match (List.finRange 34).find? (fun x => !seen.testBit x.val) with
    | none => []
    | some x => x :: scan f g n (seen ||| walk f g 17 x)

def pieces (f g : Partner) := (scan f g 5 0).map (walk f g 17)

def covers (masks : List ℕ) : Bool :=
  masks.foldr (· ||| ·) 0 == 2^34 - 1

def unions : List ℕ → List ℕ
  | [] => [0]
  | s :: ss => let u := unions ss
               u ++ u.map (fun t => s ||| t)

def splice (f g : Partner) (s : ℕ) (x : Vertex) :=
  if s.testBit x.val then f x else g x

variable {m f g : Partner}

/-- Propagate a choice even when the two old matchings coincide. -/
private theorem same (inv : Function.Involutive m) (fi : Function.Involutive f)
    (gi : Function.Involutive g) (uses : within m f g) (x : Vertex) :
    (m (f x) = f (f x) ↔ m x = f x) ∧ (m (g x) = f (g x) ↔ m x = f x) := by
  have agree {h : Partner} (hi : Function.Involutive h) :
      m (h x) = h (h x) ↔ m x = h x := by
    rw [hi x]
    exact ⟨fun e => (congrArg m e).symm.trans (inv _),fun e => by rw [← e,inv]⟩
  refine ⟨agree fi,?_⟩
  by_cases e : m x = g x
  · rw [show m (g x) = x by rw [← e,inv],e]
    exact ⟨fun h => ((congrArg f h).trans (fi _)).symm,fun h => by rw [h,fi]⟩
  exact iff_of_true ((uses _).resolve_right (mt (agree gi).mp e)) ((uses _).resolve_right e)

private def constantOn (p : Vertex → Prop) (s : ℕ) :=
  ∃ b, ∀ x : Vertex, s.testBit x.val = true → (p x ↔ p b)

private theorem walks (inv : Function.Involutive m) (fi : Function.Involutive f)
    (gi : Function.Involutive g) (uses : within m f g) (n : ℕ) (v x : Vertex)
    (hx : (walk f g n v).testBit x.val = true) : m x = f x ↔ m v = f v := by
  induction n generalizing v with
  | zero => simp [walk] at hx
  | succ n ih =>
    rw [walk,Nat.testBit_or,Nat.testBit_or,Bool.or_eq_true,Bool.or_eq_true,
      Nat.testBit_two_pow,Nat.testBit_two_pow,decide_eq_true_eq,decide_eq_true_eq] at hx
    rcases hx with (h|h)|h
    · rw [Fin.ext h]
    · rw [← Fin.ext h]
      exact (same inv fi gi uses _).1
    exact (ih _ h).trans (((same inv fi gi uses _).2).trans (same inv fi gi uses _).1)

private theorem choose (p : Vertex → Prop) (ss : List ℕ)
    (flat : ∀ s ∈ ss, constantOn p s) :
    ∃ t ∈ unions ss, ∀ x : Vertex, t.testBit x.val = true ↔
      p x ∧ (ss.foldr (· ||| ·) 0).testBit x.val = true := by
  classical
  induction ss with
  | nil => exact ⟨0,by simp [unions],by simp⟩
  | cons s ss ih =>
    obtain ⟨b,hb⟩ := flat s List.mem_cons_self
    obtain ⟨t,ht,hit⟩ := ih fun a ha => flat a (List.mem_cons_of_mem _ ha)
    by_cases pos : p b
    · refine ⟨s ||| t,List.mem_append_right _
        (List.mem_map.mpr ⟨t,ht,rfl⟩),?_⟩
      intro x
      simp only [List.foldr_cons,Nat.testBit_or,Bool.or_eq_true,hit]
      by_cases bit : s.testBit x.val = true
      · exact iff_of_true (Or.inl bit) ⟨(hb x bit).mpr pos,Or.inl bit⟩
      simp [bit]
    refine ⟨t,List.mem_append_left _ ht,?_⟩
    intro x
    simp only [hit,List.foldr_cons,Nat.testBit_or,Bool.or_eq_true]
    by_cases bit : s.testBit x.val = true
    · simp [mt (hb x bit).mp pos]
    simp [bit]

/-- The checked coverage of the walks implies exhaustive generation
of every perfect matching inside the two old matchings. -/
theorem represented (inv : Function.Involutive m) (fi : Function.Involutive f)
    (gi : Function.Involutive g) (uses : within m f g)
    (all : covers (pieces f g) = true) :
    ∃ t ∈ unions (pieces f g), m = splice f g t := by
  have flat : ∀ s ∈ pieces f g, constantOn (fun x => m x = f x) s := by
    intro s hs
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hs
    exact ⟨v,walks inv fi gi uses _ v⟩
  obtain ⟨t,ht,yes⟩ := choose _ _ flat
  rw [covers,beq_iff_eq] at all
  refine ⟨t,ht,?_⟩
  funext x
  have e := yes x
  rw [all,Nat.testBit_two_pow_sub_one,decide_eq_true x.isLt,eq_self,and_true] at e
  unfold splice
  split
  · exact e.mp ‹_›
  exact (uses x).resolve_left (mt e.mpr ‹_›)

end WildExchange.Bundle
