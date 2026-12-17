import Conjectures.JointWordEndpoints

/-! Connect the signed walk identity and its endpoint colors to the ordered
transposition operator used in the original cycle comparison. -/

namespace FerayNonpower.Joint

open Finset Equiv
open scoped Classical Fin.NatCast
noncomputable section

namespace Circuits

variable {I A V : Type*} [Fintype I] {c : Circuits I A}
    {target : A → Bool} {len : I → ℕ} {s : c.Starts}

omit [Fintype I] in
theorem base_walk {i : I} (hi : s.base i = i) (k : ℕ) : s.base ((c.next ^ k) i) = i := by
  induction k with
  | zero => exact hi
  | succ k ih => rw [pow_succ',Perm.mul_apply,s.fixed,ih]

theorem Roots.offset_walk (h : c.Roots len) {i : I} (hi : s.base i = i)
    {k : ℕ} (hk : k < len i) : offset s ((c.next ^ k) i) = k := by
  induction k with
  | zero => exact Nat.eq_zero_of_le_zero (first s i 0 hi)
  | succ k ih =>
    rw [pow_succ',Perm.mul_apply,h.offset_next s,base_walk hi,ih (by omega),ite_eq_right hk.ne]

variable (ht : ∀ a, target (c.flip a) = !target a)
    (g : {a // target a = true} → Perm V) (b : {a // target a = true}) [DecidableEq V]

theorem Roots.cut_mark (h : c.Roots len) {i : I} (hi : s.base i = i) (u v : V)
    {k : ℕ} (hk : k < len i) :
    cut ht g b u v i k =
      if c.hit b ((c.next ^ k) i) then
        swap (mark b ht g s u ((c.next ^ k) i)) (mark b ht g s v ((c.next ^ k) i)) else 1 := by
  unfold cut hit forward mark
  rw [base_walk hi,h.offset_walk hi hk]
  by_cases he : c.name ((c.next ^ k) i) = b.val
  · simp [he]
  · simp [he]

variable {n : ℕ} [NeZero n]

/-- The Boolean mask selects both signs of b in this one circuit. -/
def mask (c : Circuits I A) (b : {a // target a = true}) (i : I) (k : Fin n) : Bool :=
  decide (c.hit b ((c.next ^ k.val) i))

def marks (s : c.Starts) (i : I) (u : V) (k : Fin n) : V :=
  mark b ht g s u ((c.next ^ k.val) i)

theorem Roots.ordered (h : c.Roots len) {i : I} (hi : s.base i = i) (hn : len i = n)
    (u v : V) {k : ℕ} (hk : k ≤ n) :
    insertions ht g b u v i k = switches (n := n) (c.mask b i) true
      (marks ht g b s i u) (marks ht g b s i v) k := by
  induction k with
  | zero => simp [insertions,switches]
  | succ k ih =>
    rw [insertions,switches,ih (Nat.le_of_succ_le hk),h.cut_mark ht g b hi u v (by omega)]
    have he : ((k : Fin n).val) = k := by rw [Fin.val_natCast,Nat.mod_eq_of_lt hk]
    simp only [mask,marks,he,decide_eq_true_eq]

theorem Roots.switched_word (h : c.Roots len) {i : I} (hi : s.base i = i) (hn : len i = n)
    (u v : V) :
    walk ht (change g b u v) i n = walk ht g i n * switches (n := n) (c.mask b i) true
      (marks ht g b s i u) (marks ht g b s i v) n := by
  rw [changed_walk,h.ordered ht g b hi hn u v le_rfl]

end Circuits

end
end FerayNonpower.Joint
