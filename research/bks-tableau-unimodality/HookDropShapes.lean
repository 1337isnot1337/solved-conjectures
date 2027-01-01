import HookDrops

/-! # The classification with the four lists of row lengths written out -/

namespace HookAudit
open Cells Sporadic Formula Gaps

variable {a : Shape} {n k : ℕ}

private theorem size_of_positive (pos : ∀ x ∈ a, 0 < x) :
    a.length ≤ a.sum ∧ (a.sum = a.length → a = List.replicate a.length 1) := by
  induction a with
  | nil => simp
  | cons x a ih =>
    have hx := pos _ List.mem_cons_self
    obtain ⟨le,e⟩ := ih (fun _ m => pos _ (List.mem_cons_of_mem _ m))
    rw [List.length_cons,List.sum_cons]
    refine ⟨by omega,fun h => ?_⟩
    rw [List.replicate_succ]
    exact congrArg₂ List.cons (by omega) (e (by omega))

private theorem small_sum (bound : ∀ x ∈ a, x ≤ 1) : a.sum ≤ a.length := by
  induction a with
  | nil => simp
  | cons x a ih =>
    have := bound _ List.mem_cons_self
    specialize ih (fun _ m => bound _ (List.mem_cons_of_mem _ m))
    rw [List.length_cons,List.sum_cons]
    omega

private theorem one_extra (shape : a.Pairwise (· ≥ ·)) (pos : ∀ x ∈ a, 0 < x)
    (eq : a.sum = a.length+1) : a = 2 :: List.replicate (a.length-1) 1 := by
  cases a with
  | nil => simp at eq
  | cons x a =>
    have hx : 2 ≤ x := by
      by_contra! small
      have le := (List.pairwise_cons.mp shape).1
      have h := small_sum (a := a) (fun i hi => (le i hi).trans (by omega))
      simp only [List.length_cons,List.sum_cons] at eq
      omega
    obtain ⟨l,t⟩ := size_of_positive (a := a) (fun _ m => pos _ (List.mem_cons_of_mem _ m))
    simp only [List.length_cons,List.sum_cons] at eq
    rw [List.length_cons,Nat.add_sub_cancel]
    exact congrArg₂ List.cons (by omega) (t (by omega))

private theorem explicit_lists (shape : a.Pairwise (· ≥ ·)) (pos : ∀ x ∈ a, 0 < x)
    (size : a.sum = n) (seven : 7 ≤ n) :
    drops a k ↔
      (n%2 = 0 ∧ k = n-3 ∧ (a = [n-2,2] ∨ a = 2 :: 2 :: List.replicate (n-4) 1)) ∨
      (n%2 = 1 ∧ k = n-2 ∧ (a = [n-2,1,1] ∨ a = 3 :: List.replicate (n-3) 1)) := by
  rw [drops,size]
  constructor
  · cases a with
    | nil => simp at size; omega
    | cons x t =>
      simp only [List.sum_cons] at size
      have ht : ∀ i ∈ t, 0 < i := fun _ m => pos _ (List.mem_cons_of_mem _ m)
      rw [show width (x :: t) 0 = x by simp [width],List.length_cons]
      rintro (⟨even,eq,s,small⟩|⟨odd,eq,s,small⟩)
      · refine Or.inl ⟨even,eq,?_⟩
        have h := one_extra (List.pairwise_cons.mp shape).2 ht (by omega)
        rcases small with rfl|two
        · exact Or.inr (congrArg (List.cons 2) (h.trans (by rw [show t.length-1 = n-4 by omega])))
        rw [show t.length-1 = 0 by omega] at h
        exact Or.inl (congrArg₂ List.cons (by omega) h)
      refine Or.inr ⟨odd,eq,?_⟩
      have h := (size_of_positive ht).2 (by omega)
      rcases small with rfl|three
      · exact Or.inr (congrArg (List.cons 3) (h.trans (by rw [show t.length = n-3 by omega])))
      rw [show t.length = 2 by omega] at h
      exact Or.inl (congrArg₂ List.cons (by omega) h)
  rintro (⟨even,eq,h|h⟩|⟨odd,eq,h|h⟩) <;> rw [h] <;> simp [width] <;> omega

theorem early_drops_explicit (shape : a.Pairwise (· ≥ ·)) (pos : ∀ x ∈ a, 0 < x)
    (u : Unequal a) (size : a.sum = n) (seven : 7 ≤ n) (l : 1 ≤ k) (hi : k ≤ n-2) :
    let down := (n%2 = 0 ∧ k = n-3 ∧ (a = [n-2,2] ∨ a = 2 :: 2 :: List.replicate (n-4) 1)) ∨
      (n%2 = 1 ∧ k = n-2 ∧ (a = [n-2,1,1] ∨ a = 3 :: List.replicate (n-3) 1))
    (distribution (diagram a) (shift a+k) < distribution (diagram a) (shift a+(k-1)) ↔ down) ∧
    (down → distribution (diagram a) (shift a+k) + 1 = distribution (diagram a) (shift a+(k-1))) := by
  have h := early_drops shape pos u (by omega) l (by omega)
  rwa [explicit_lists shape pos size seven] at h

end HookAudit
