import Conjectures.ErdosFaudreeOrdmanFiveGrid

/-!
# Binary subdivision of a closed rectangle

A verified tree covers every real point of its root rectangle
by at least one accepted leaf. Each split has closed children
meeting at an integer grid coordinate.
-/

namespace ErdosFaudreeOrdmanRectangle.Five.Grid

inductive Tree (α : Type) where
  | leaf (data : α)
  | vertical (left right : Tree α)
  | horizontal (lo hi : Tree α)

namespace Tree
variable {α : Type}

def check (accept : α → ℕ → ℕ → ℕ → ℕ → Bool) : Tree α → ℕ → ℕ → ℕ → ℕ → Bool
  | .leaf data, a, b, c, d => accept data a b c d
  | .vertical l r, a, b, c, d =>
    check accept l a ((a+b)/2) c d && check accept r ((a+b)/2) b c d
  | .horizontal l r, a, b, c, d =>
    check accept l a b c ((c+d)/2) && check accept r a b ((c+d)/2) d

theorem cover (tree : Tree α) {accept : α → ℕ → ℕ → ℕ → ℕ → Bool}
    {a b c d : ℕ} {x y : ℝ} (ok : check accept tree a b c d = true)
    (hx : (a:ℝ) ≤ x) (hx' : x ≤ b) (hy : (c:ℝ) ≤ y) (hy' : y ≤ d) :
    ∃ data i j k m, accept data i j k m = true ∧
      a ≤ i ∧ j ≤ b ∧ c ≤ k ∧ m ≤ d ∧ (i:ℝ) ≤ x ∧ x ≤ j ∧ (k:ℝ) ≤ y ∧ y ≤ m := by
  induction tree generalizing a b c d with
  | leaf data => exact ⟨data,a,b,c,d,ok,le_rfl,le_rfl,le_rfl,le_rfl,hx,hx',hy,hy'⟩
  | vertical l r left right =>
    rw [check,Bool.and_eq_true] at ok
    have ab : a ≤ b := by exact_mod_cast hx.trans hx'
    rcases le_total x (((a+b)/2:ℕ):ℝ) with before|after
    · obtain ⟨u,i,j,k,m,h,ai,jb,rest⟩ := left ok.1 hx before hy hy'
      exact ⟨u,i,j,k,m,h,ai,by omega,rest⟩
    obtain ⟨u,i,j,k,m,h,ai,jb,rest⟩ := right ok.2 after hx' hy hy'
    exact ⟨u,i,j,k,m,h,by omega,jb,rest⟩
  | horizontal l r left right =>
    rw [check,Bool.and_eq_true] at ok
    have cd : c ≤ d := by exact_mod_cast hy.trans hy'
    rcases le_total y (((c+d)/2:ℕ):ℝ) with before|after
    · obtain ⟨u,i,j,k,m,h,ai,jb,ck,md,rest⟩ := left ok.1 hx hx' hy before
      exact ⟨u,i,j,k,m,h,ai,jb,ck,by omega,rest⟩
    obtain ⟨u,i,j,k,m,h,ai,jb,ck,md,rest⟩ := right ok.2 hx hx' after hy'
    exact ⟨u,i,j,k,m,h,ai,jb,by omega,md,rest⟩

end Tree

end ErdosFaudreeOrdmanRectangle.Five.Grid
