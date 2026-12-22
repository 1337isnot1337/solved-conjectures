import Conjectures.JointWordRotation
import Conjectures.JointWordBlockPeriod

/-! Rotation and inversion of repeated strings act on the block itself.
Thus the shortest length, exponent and class are intrinsic to the word. -/

namespace FerayNonpower.Joint

open FreeGroup
open scoped Classical
noncomputable section

variable {α : Type} {a b : List (α × Bool)} {d e : ℕ}

theorem rotate_replication (w : List (α × Bool)) (n k : ℕ) :
    (List.replicate n w).flatten.rotate k = (List.replicate n (w.rotate k)).flatten := by
  have step (x : α × Bool) (l : List (α × Bool)) (m : ℕ) :
      (List.replicate m (x :: l)).flatten ++ [x] =
        x :: (List.replicate m (l ++ [x])).flatten := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.replicate_succ,List.replicate_succ,List.flatten_cons,List.flatten_cons]
      simp only [List.append_assoc,List.cons_append,ih,List.nil_append]
  induction k generalizing w with
  | zero => simp
  | succ k ih =>
    cases n with
    | zero => simp
    | succ m =>
      cases w with
      | nil => simp
      | cons x l =>
        rw [List.replicate_succ,List.flatten_cons,List.cons_append,List.rotate_cons_succ,
          List.append_assoc,step,List.rotate_cons_succ,← ih]
        rw [List.replicate_succ,List.flatten_cons]
        simp

theorem inverse_replication (w : List (α × Bool)) (n : ℕ) :
    invRev (List.replicate n w).flatten = (List.replicate n (invRev w)).flatten := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,List.flatten_cons,invRev_append,ih,List.replicate_succ',
      List.flatten_concat]

theorem root_length_le (ha : IsCyclicallyReduced a) (hb : IsCyclicallyReduced b)
    (hp : 0 < a.length) (hd : 0 < d)
    (hm : ∀ (v : List (α × Bool)) (n : ℕ), 0 < n → SameRoot (mk a) (mk v ^ n) →
      a.length ≤ v.length)
    (h : SameRoot (mk a ^ d) (mk b ^ e)) : a.length ≤ b.length := by
  rw [pow_mk,pow_mk,sameRoot_iff_rotation (ha.flatten_replicate d) (hb.flatten_replicate e)] at h
  rcases h with h | h
  · obtain ⟨k,hk⟩ := h.symm
    rw [rotate_replication] at hk
    simpa only [List.length_rotate] using shortest_replication hp hm hd hk.symm
  · obtain ⟨k,hk⟩ := h.symm
    rw [inverse_replication,rotate_replication] at hk
    simpa only [List.length_rotate,invRev_length] using shortest_replication hp hm hd hk.symm

theorem root_unique (ha : IsCyclicallyReduced a) (hb : IsCyclicallyReduced b)
    (hp : 0 < a.length) (hq : 0 < b.length) (hd : 0 < d) (he : 0 < e)
    (hm : ∀ (v : List (α × Bool)) (n : ℕ), 0 < n → SameRoot (mk a) (mk v ^ n) →
      a.length ≤ v.length)
    (hm' : ∀ (v : List (α × Bool)) (n : ℕ), 0 < n → SameRoot (mk b) (mk v ^ n) →
      b.length ≤ v.length)
    (h : SameRoot (mk a ^ d) (mk b ^ e)) : SameRoot (mk a) (mk b) ∧ d = e := by
  have hl := le_antisymm (root_length_le ha hb hp hd hm h) (root_length_le hb ha hq he hm' h.symm)
  have hde : d = e := by
    rw [pow_mk,pow_mk,sameRoot_iff_rotation (ha.flatten_replicate d) (hb.flatten_replicate e)] at h
    apply mul_right_cancel₀ hp.ne'
    rcases h with h | h <;> simpa [List.length_flatten,hl] using h.perm.length_eq
  subst e
  have aux {x y : FreeGroup α} (hc : IsConj (x^d) (y^d)) : IsConj x y := by
    obtain ⟨z,hz⟩ := isConj_iff.mp hc
    exact isConj_iff.mpr ⟨z,pow_left_injective hd.ne' (by simpa only [conj_pow] using hz)⟩
  refine ⟨?_,rfl⟩
  rcases h with h | h
  · exact Or.inl (aux h)
  · exact Or.inr (aux (by rw [inv_pow]; exact h))

end
end FerayNonpower.Joint
