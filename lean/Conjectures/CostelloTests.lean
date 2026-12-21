import Conjectures.CostelloExtrapolate

namespace Costello
open Finset
noncomputable section

variable {h m q p : ℕ} {I : Type}

abbrev Pair (h m : ℕ) := Word h m × Word h m
abbrev Tests (I : Type) (h m : ℕ) :=
  (Bool × Pair h m) ⊕ (I × I × Pair h m × Pair h m)

def vector (u : Pair h m) (k : Fin h) := ((u.1 k).val:ℤ) - (u.2 k).val
def tests (a : I → ℤ) : Tests I h m → Aff h
  | .inl (b,u) => (if b then -1 else 0,vector u)
  | .inr (i,j,u,v) => (0,fun l => a i * vector u l - a j * vector v l)

def diff (α : Fin h → ZMod q) (u : Pair h m) := lin α u.1 - lin α u.2

theorem vec_diff (α : Fin h → ZMod q) (u : Pair h m) :
    ∑ k, (vector u k:ZMod q)*α k = diff α u := by
  simp [vector,diff,lin,sub_mul,sum_sub_distrib]

theorem test_basic (a : I → ℤ) (α : Fin h → ZMod q) (b : Bool) (u : Pair h m) :
    evaluate (tests a (.inl (b,u))) α = 0 ↔ diff α u = if b then 1 else 0 := by
  cases b <;> simp [tests,evaluate,vec_diff,neg_add_eq_zero]
  exact eq_comm

theorem test_pair (a : I → ℤ) (α : Fin h → ZMod q) (i j : I) (u v : Pair h m) :
    evaluate (tests a (.inr (i,j,u,v))) α = 0 ↔
      (a i:ZMod q)*diff α u = (a j:ZMod q)*diff α v := by
  rw [← vec_diff,← vec_diff]
  simp only [tests,evaluate,Int.cast_zero,zero_add,Int.cast_sub,Int.cast_mul,
    sub_mul,mul_assoc,sum_sub_distrib,← mul_sum,sub_eq_zero]

structure Preserves (a : I → ℤ) (s : Finset (ZMod q)) (F : s → ZMod p) : Prop where
  injective : Function.Injective F
  one : ∀ u v : s, u.val-v.val = 1 → F u-F v = 1
  compatible : ∀ (i j : I) (u v w z : s),
    (a i:ZMod p)*(F u - F v) = (a j:ZMod p)*(F w - F z) ↔
    (a i:ZMod q)*(u.val-v.val) = (a j:ZMod q)*(w.val-z.val)

theorem preserves_of_tests (a : I → ℤ) {α : Fin h → ZMod q} {β : Fin h → ZMod p}
    (he : ∀ u : Tests I h m, evaluate (tests a u) β = 0 ↔ evaluate (tests a u) α = 0)
    {s : Finset (ZMod q)} (hs : s ⊆ cube α m) : ∃ F : s → ZMod p, Preserves a s F := by
  have hh (x : s) : ∃ u : Word h m, lin α u = x.val := by
    obtain ⟨u,_,hu⟩ := mem_image.mp (hs x.property)
    exact ⟨u,hu⟩
  choose w hw using hh
  have hd (u v : s) : diff α (w u,w v) = u.val - v.val := by simp [diff,hw]
  refine ⟨fun u => lin β (w u),⟨?_,?_,?_⟩⟩
  · intro u v huv
    have h := he (.inl (false,w u,w v))
    rw [test_basic,test_basic,hd] at h
    apply Subtype.ext
    exact sub_eq_zero.mp (h.mp (sub_eq_zero.mpr huv))
  · intro u v huv
    have h := he (.inl (true,w u,w v))
    rw [test_basic,test_basic,hd] at h
    exact h.mpr huv
  · intro i j u v r t
    have h := he (.inr (i,j,(w u,w v),(w r,w t)))
    rw [test_pair,test_pair,hd,hd] at h
    exact h

end
end Costello
