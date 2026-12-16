import Conjectures.Asides.Xkcd2529Diameter
import Mathlib.Data.Fintype.Card

/-! # Vertical runs force a high score -/

namespace MarbleWalk

def Tall (r : ℕ) (x : ℤ) (w : Path) : Prop :=
  ∃ t : Path, t <:+: w ∧ r ≤ t.length ∧ ∀ p ∈ t, p.1 = x

theorem Tall.lift {w w' : Path} {r : ℕ} {x : ℤ} (h : Tall r x w) (e : w <:+: w') :
    Tall r x w' := by
  obtain ⟨t,ht,hl,hx⟩ := h
  exact ⟨t,ht.trans e,hl,hx⟩

private theorem in_segment {w pre t post : Path} (e : w = pre ++ t ++ post)
    {i : ℕ} (hi : i < w.length) (lo : pre.length ≤ i) (hi' : i < pre.length + t.length) :
    w[i] ∈ t := by
  subst w
  rw [List.getElem_append_left (by simpa), List.getElem_append_right lo]
  exact List.getElem_mem _

/-- An interval with Nm + 1 vertices contains m positive marking times.
The extra vertex also covers an interval containing the unmarked origin. -/
theorem Tall.score {N k m : ℕ} {w : Path} {x : ℤ} (hN : 0 < N) (hw : SAW (N*k) w)
    (h : Tall (N*m+1) x w) : m ≤ maximum N k w := by
  obtain ⟨t,⟨pre,post,e⟩,len,hx⟩ := h
  have total : pre.length + t.length + post.length = N*k+1 := by
    simpa only [← List.length_append, e] using hw.1
  let lo := (pre.length + N - 1) / N
  have lo_bounds : pre.length ≤ N*lo ∧ N*lo < pre.length + N := by
    have h₁ := Nat.mod_add_div (pre.length + N - 1) N
    have h₂ := Nat.mod_lt (pre.length + N - 1) hN
    unfold lo
    omega
  have span (j : Fin m) : pre.length ≤ N * (lo+j.val) ∧
      N * (lo+j.val) < pre.length + N*m := by
    have hj : N * j.val + N ≤ N*m := by
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ j.isLt
    rw [Nat.mul_add]
    omega
  have inside (j : Fin m) : lo+j.val < k :=
    Nat.lt_of_mul_lt_mul_left (by have := span j; omega : N * (lo+j.val) < N*k)
  let index (j : Fin m) : Fin (marks N k w).length :=
    ⟨lo + j.val, by rw [marks_length]; exact inside j⟩
  let f (j : Fin m) := (marks N k w).get (index j)
  have inj : Function.Injective f := by
    intro i j e'
    have nd := hw.2.2.sublist (marks_sublist hN hw.1)
    have ei := List.nodup_iff_injective_get.mp nd (a₁ := index i) (a₂ := index j) e'
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val ei))
  have subset : Finset.univ.image f ⊆ (Line.vertical x).trace (beads N k w) := by
    intro p hp
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hp
    refine Line.mem_trace.mpr ⟨List.mem_toFinset.mpr (List.get_mem _ _), ?_⟩
    have hft : f j ∈ t := by
      rw [show f j = (marks N k w)[lo+j.val]'(by rw [marks_length]; exact inside j) by rfl,
        marks_index (inside j) hw.1]
      exact in_segment e.symm _ (span j).1 (by have := span j; omega)
    simpa [Line.On, Line.vertical] using hx _ hft
  have bound := (Finset.card_le_card subset).trans ((Line.vertical x).trace_le_score _)
  rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin] at bound
  exact bound

private theorem avoid_infix {t a b c : Path} (hb : b ≠ [])
    (h : t <:+: a ++ b ++ c) (d : ∀ x ∈ t, x ∉ b) : t <:+: a ∨ t <:+: c := by
  rw [List.append_assoc, List.infix_append_iff] at h
  rcases h with h | h | ⟨u,v,rfl,hu,hv⟩
  · exact Or.inl h
  · right
    rcases List.infix_append_iff.mp h with h | h | ⟨u,v,rfl,hu,hv⟩
    · cases t with
      | nil => simp
      | cons x t => exact (d x List.mem_cons_self (h.subset List.mem_cons_self)).elim
    · exact h
    · cases u with
      | nil => exact hv.isInfix
      | cons x u => exact (d x List.mem_cons_self (hu.subset List.mem_cons_self)).elim
  · left
    cases v with
    | nil => simpa using hu.isInfix
    | cons x v =>
      obtain ⟨s,hs⟩ := hv
      cases b with
      | nil => contradiction
      | cons y b =>
        have e : x = y := (List.cons.inj hs).1
        exact (d x (List.mem_append_right _ List.mem_cons_self) (by simp [e])).elim

/-- Any new long run must use at least one of the inserted vertices. -/
theorem Tall.touches {a b c old : Path} {r : ℕ} {x : ℤ} (hb : b ≠ [])
    (h : Tall r x (a ++ b ++ c)) (h₀ : ¬ Tall r x (a ++ old ++ c)) :
    ∃ p ∈ b, p.1 = x := by
  obtain ⟨t,ht,len,hx⟩ := h
  by_contra! he
  have hdis : ∀ p ∈ t, p ∉ b := fun p hp hpb => he p hpb (hx p hp)
  apply h₀
  refine ⟨t,?_,len,hx⟩
  rcases avoid_infix hb ht hdis with ha|hc
  · exact (ha.trans List.infix_append_left).trans List.infix_append_left
  · exact hc.trans List.infix_append_right

end MarbleWalk
