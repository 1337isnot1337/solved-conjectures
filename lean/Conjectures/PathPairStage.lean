import Conjectures.PathPairSwitch

namespace PathPair
open Finset Function
open scoped Classical
noncomputable section

variable {I X Y Z : Type} [Fintype I] {b d n : ℕ} {f : I → X} {g : I → Y}

variable {q : Fin d → ℕ}

/-- Sweep the coordinate changes simultaneously from the two ends. -/
theorem sweep (x y : I → Word q) (hx : Injective x) (hy : Injective y) (hn : n ≤ d) :
    ∃ u v : ℕ → I → Word q, u 0 = x ∧ v 0 = y ∧
      (∀ j ≤ n, Injective (u j) ∧ Injective (v j)) ∧
      (∀ j < n, ∀ i k, k.val ≠ j → u j i k = u (j+1) i k ∧ v j i k = v (j+1) i k) ∧
      ∀ i k, k.val < n → u n i k = v n i k := by
  induction n with
  | zero => exact ⟨fun _ => x,fun _ => y,rfl,rfl,fun _ _ => ⟨hx,hy⟩,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨u,v,r,s,h,g,t⟩ := ih (by omega)
    obtain ⟨a,c,h1,h2,w,l,o⟩ := switch (h n le_rfl).1 (h n le_rfl).2 ⟨n,hn⟩ t
    let u' (j : ℕ) := if j ≤ n then u j else a
    let v' (j : ℕ) := if j ≤ n then v j else c
    have pre (j : ℕ) (hj : j ≤ n) : u' j = u j ∧ v' j = v j :=
      ⟨ite_eq_left hj,ite_eq_left hj⟩
    have end1 : u' (n+1) = a := ite_eq_right (by omega)
    have end2 : v' (n+1) = c := ite_eq_right (by omega)
    refine ⟨u',v',(pre _ (by omega)).1.trans r,(pre _ (by omega)).2.trans s,?_,?_,?_⟩
    · intro j hj
      by_cases e : j = n+1
      · subst j
        rw [end1,end2]
        exact ⟨h1,h2⟩
      obtain ⟨h',h''⟩ := pre j (by omega)
      rw [h',h'']
      exact h j (by omega)
    · intro j hj i k hk
      obtain ⟨h',h''⟩ := pre j (by omega)
      rw [h',h'']
      by_cases e : j = n
      · subst j
        rw [end1,end2]
        have ne : k ≠ ⟨n,hn⟩ := fun eq => hk (congrArg Fin.val eq)
        exact ⟨l i k ne,o i k ne⟩
      obtain ⟨a',c'⟩ := pre (j+1) (by omega)
      rw [a',c']
      exact g j (by omega) i k hk
    · intro i k hk
      rw [end1,end2]
      exact w i k (Nat.le_of_lt_succ hk)
end
end PathPair
