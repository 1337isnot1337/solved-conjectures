import WildSectorBits

/-!
# A finite list with no two failures of the same colour

Each recipe encodes a permutation from the eleven triples of
ports to the points, and the inverse permutation. The check on
one origin forbids any common bad word for two entries.
-/

namespace WildExchange.Sectors
open Finset WildFour Cyclic Pairs

private def entry (w i : ℕ) : ℕ := (w >>> (6*i)) % 64

abbrev Recipe := ℕ × ℕ

def forward (r : Recipe) : Point → Point
  | none => none
  | some (i,j) =>
    let n := entry r.1 (3*i.val+j.val)
    some (⟨n%11,Nat.mod_lt _ (by decide)⟩,⟨n/11%3,Nat.mod_lt _ (by decide)⟩)

def inverse (r : Recipe) : Point → Point
  | none => none
  | some (i,j) =>
    let n := entry r.2 (11*j.val+i.val)
    some (⟨n/3%11,Nat.mod_lt _ (by decide)⟩,⟨n%3,Nat.mod_lt _ (by decide)⟩)

def valid (r : Recipe) : Bool :=
  decide (∀ x, inverse r (forward r x) = x ∧ forward r (inverse r x) = x)

def view (r : Recipe) (h : valid r = true) : Line where
  toFun := forward r
  invFun := inverse r
  left_inv x := ((of_decide_eq_true h) x).1
  right_inv x := ((of_decide_eq_true h) x).2

def lay (r : Recipe) (v : Vector3) : ℕ :=
  losses (fun x => panel ((inverse r x).map Prod.fst)) v

private def check : List ℕ → Bool × ℕ
  | [] => (true,0)
  | a::l =>
    let (ok,u) := check l
    (ok && (a &&& u == 0),a ||| u)

private theorem hit {l : List ℕ} {x : ℕ} (h : x ∈ l)
    (a : ℕ) (v : x.testBit a = true) : (check l).2.testBit a = true := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    rw [check]
    simp only [Nat.testBit_or,Bool.or_eq_true]
    rcases List.mem_cons.mp h with rfl|g
    · exact Or.inl v
    exact Or.inr (ih g)

private theorem separate {l : List ℕ} (ok : (check l).1 = true) :
    l.Pairwise (fun x y => ∀ a, x.testBit a = true → y.testBit a ≠ true) := by
  induction l with
  | nil => exact .nil
  | cons x l ih =>
    simp only [check,Bool.and_eq_true,beq_iff_eq] at ok
    refine .cons (fun y hy a vx vy => ?_) (ih ok.1)
    have bit := congrArg (fun m : ℕ => m.testBit a) ok.2
    simp only [Nat.testBit_and,vx,hit hy a vy] at bit
    simp at bit

def spread (R : List Recipe) := match R with
  | [r] => List.replicate 34 r
  | _ => R

def sized (R : List Recipe) : Bool :=
  (spread R).length == 34 && (spread R).all valid

def test (R : List Recipe) (v : Vector3) : Bool :=
  (check ((spread R).map fun r => lay r v)).1

def Works (R : List Recipe) (V : List Vector3) := sized R = true ∧ ∀ v ∈ V, test R v = true

def Uses {C : Type*} (F : Factorization Point C) (V : List Vector3) :=
  ∀ c, ∃ v ∈ V, ∃ f, F.mate c = column v f

variable {C : Type*} [Fintype C] (F : Factorization Point C)

attribute [local irreducible] losses

omit [Fintype C] in
private theorem bit (c : C) (p : Recipe) (ok : valid p = true)
    (v : Vector3) (f : Choices) (eq : F.mate c = column v f) (hc : Fails F (view p ok) c) :
    (lay p v).testBit (word f) = true :=
  fails F c (view p ok) v f eq hc

theorem win (nc : Fintype.card C = 33) (R : List Recipe) (V : List Vector3)
    (h : Works R V) (u : Uses F V) :
    ∃ P : Line, P none = none ∧ bad F P = ∅ := by
  classical
  have ok := h.1
  rw [sized,Bool.and_eq_true] at ok
  obtain ⟨size,all⟩ := ok
  have count := beq_iff_eq.mp size
  let L := spread R
  have val (i : Fin L.length) : valid (L.get i) = true :=
    List.all_eq_true.mp all _ (List.get_mem _ _)
  let P := fun i : Fin L.length => view (L.get i) (val i)
  by_contra! n
  have loss (i) : ∃ c, Fails F (P i) c := by
    obtain ⟨c,hc⟩ := n (P i) rfl
    exact ⟨c,(mem_bad _ _ _).mp hc⟩
  choose f hf using loss
  have inj (i j : Fin L.length) (lt : i < j) : f i ≠ f j := by
    intro e
    obtain ⟨v,hv,a,eq⟩ := u (f i)
    have sep : L.Pairwise (fun r s =>
        ∀ k, (lay r v).testBit k = true → (lay s v).testBit k ≠ true) :=
      List.pairwise_map.mp (separate (h.2 v hv))
    have fire := List.pairwise_iff_get.mp sep i j lt (word a)
    have eq' : F.mate (f j) = column v a := by rwa [← e]
    exact fire (bit F (f i) (L.get i) (val i) v a eq (hf i))
      (bit F (f j) (L.get j) (val j) v a eq' (hf j))
  have one : Function.Injective f := by
    intro i j g
    exact le_antisymm (le_of_not_gt (fun z => inj j i z g.symm))
      (le_of_not_gt (fun z => inj i j z g))
  have le := Fintype.card_le_of_injective _ one
  simp [L,count,nc] at le

end WildExchange.Sectors
