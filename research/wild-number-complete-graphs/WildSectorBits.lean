import WildSectorShape

/-!
# One integer for all 729 words

Each node retains the cuts with no crossing edge in the sectors
processed so far. A zero mask ends the search below that node.
Leaves with a surviving cut contribute a one. We only need the
implication from a failure to a one in the returned integer.
-/

namespace WildExchange.Sectors
open Finset WildFour Cyclic Pairs

abbrev Three := ℕ × ℕ × ℕ

private def triple (g : Marks) (v : Vector3) (d : Radius) : Three :=
  (sector g v d 0,sector g v d 1,sector g v d 2)

private def search (s : ℕ) : List Three → ℕ
  | [] => if s = 0 then 0 else 1
  | t::ts =>
    if s = 0 then 0 else
      let w := 3^ts.length
      search (s &&& t.1) ts ||| (search (s &&& t.2.1) ts <<< w) |||
        (search (s &&& t.2.2) ts <<< (2*w))

private def rank (f : Choices) : List Radius → ℕ
  | [] => 0
  | d::ds => (f d).val * 3^ds.length + rank f ds

private def radii : List Radius := [1,2,3,4,5,0]
private def start := width ^^^ 1

def word (f : Choices) := rank f radii
def losses (g : Marks) (v : Vector3) : ℕ :=
  search start (radii.map (triple g v))

private theorem loop (g : Marks) (v : Vector3) (f : Choices) (i : Fin 2048)
    (h : ∀ d, (sector g v d (f d)).testBit i.val = true)
    (l : List Radius) (s : ℕ) (hs : s.testBit i.val = true) :
    (search s (l.map (triple g v))).testBit (rank f l) = true := by
  have nz : s ≠ 0 := by intro e; simp [e] at hs
  induction l generalizing s with
  | nil => simp [search,rank,nz]
  | cons d ds ih =>
    have ok : (s &&& sector g v d (f d)).testBit i.val = true := by
      rw [Nat.testBit_and,hs,h]
      rfl
    have hyp := ih _ ok (fun e => by simp [e] at ok)
    rw [List.map_cons,search,ite_eq_right nz,List.length_map,rank,
      Nat.testBit_or,Nat.testBit_or,Bool.or_eq_true,Bool.or_eq_true]
    have tri : f d = 0 ∨ f d = 1 ∨ f d = 2 := by
      generalize f d = j
      revert j
      decide
    rcases tri with u|u|u
    · left; left
      rw [u] at hyp ⊢
      simpa only [Fin.val_zero,Nat.zero_mul,Nat.zero_add,triple] using hyp
    · left; right
      rw [u] at hyp ⊢
      simp only [show (1 : Layer).val = 1 from rfl,Nat.one_mul,Nat.testBit_shiftLeft,
        Nat.add_sub_cancel_left,decide_eq_true (Nat.le_add_right _ _),Bool.true_and]
      exact hyp
    right
    rw [u] at hyp ⊢
    simp only [show (2 : Layer).val = 2 from rfl,Nat.testBit_shiftLeft,
        Nat.add_sub_cancel_left,decide_eq_true (Nat.le_add_right _ _),Bool.true_and]
    exact hyp

theorem fails {C : Type*} (F : Factorization Point C) (c : C)
    (P : Line) (v : Vector3) (f : Choices) (eq : F.mate c = column v f)
    (bad : Fails F P c) : (losses (flags P) v).testBit (word f) = true := by
  obtain ⟨i,ne,e⟩ := witness F c P bad
  rw [eq] at e
  apply loop _ _ _ i (sector_bit _ v f _ e)
  have one : (1 : ℕ).testBit i.val = false := by
    rw [← Bool.not_eq_true,Nat.testBit_one_eq_true_iff_self_eq_zero]
    exact ne
  rw [start,Nat.testBit_xor,width_bit,decide_eq_true i.isLt,one]
  rfl

end WildExchange.Sectors
