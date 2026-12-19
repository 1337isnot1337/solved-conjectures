import Conjectures.OddEquationRational

/-! Finite avoidance with rational points on relatively open affine sets. -/
namespace OddEquation
open Finset
noncomputable section

def Near (P : ℝ → Prop) : Prop := ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ → P t

namespace Near
variable {P R : ℝ → Prop}

theorem choose (h : Near P) : ∃ t, Q t ∧ 0 < t ∧ P t := by
  obtain ⟨δ,hδ,h⟩ := h
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hδ
  exact ⟨q,⟨q,rfl⟩,hq,h _ hq hq'⟩

theorem mono (h : Near P) (f : ∀ t, P t → R t) : Near R := by
  obtain ⟨δ,hδ,h⟩ := h
  exact ⟨δ,hδ,fun t u v => f t (h t u v)⟩

theorem always (h : ∀ t : ℝ, 0 < t → P t) : Near P :=
  ⟨1,one_pos,fun t ht _ => h t ht⟩

theorem and (h : Near P) (k : Near R) : Near (fun t => P t ∧ R t) := by
  obtain ⟨δ,hδ,h⟩ := h;obtain ⟨ε,hε,k⟩ := k
  exact ⟨_,lt_min hδ hε,fun t u v => ⟨h _ u (lt_min_iff.mp v).1,k _ u (lt_min_iff.mp v).2⟩⟩

theorem finset {I : Type} {F : I → ℝ → Prop} {s : Finset I}
    (h : ∀ i ∈ s, Near (F i)) : Near (fun t => ∀ i ∈ s, F i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact always fun _ _ => by simp
  | @insert i s hi ih =>
    have h' := ih fun j hj => h j (mem_insert_of_mem hj)
    exact ((h i (mem_insert_self _ _)).and h').mono fun _ q => by
      rw [forall_mem_insert]; exact q

theorem all {I : Type} [Fintype I] {F : I → ℝ → Prop}
    (h : ∀ i, Near (F i)) : Near (fun t => ∀ i, F i t) :=
  (finset (s:=univ) (F:=F) (fun i _ => h i)).mono fun _ q i => q i (mem_univ i)

theorem pos {x : ℝ} (hx : 0 < x) (y : ℝ) : Near fun t => 0 < x+t*y := by
  refine ⟨x/(|y|+1),by positivity,fun t ht h => ?_⟩
  have := (lt_div_iff₀ (by positivity : 0 < |y|+1)).mp h
  linarith [mul_le_mul_of_nonneg_left (neg_le_abs y) ht.le]

theorem ne {x : ℝ} (hx : x ≠ 0) (y : ℝ) : Near fun t => x+t*y ≠ 0 := by
  rcases lt_or_gt_of_ne hx with h|h
  · exact (pos (neg_pos.mpr h) (-y)).mono fun _ hp => by linarith
  · exact (pos h y).mono fun _ hp => hp.ne'

theorem interior {x : ℝ} (hx : 0 < x) (hx' : x < 1) (y : ℝ) :
    Near fun t => 0 < x+t*y ∧ x+t*y < 1 :=
  ((pos hx y).and (pos (sub_pos.mpr hx') (-y))).mono fun _ h => ⟨h.1,by linarith [h.2]⟩

end Near

def blend {I : Type} (x y : I → ℝ) (t : ℝ) (i : I) := x i + t * (y i-x i)

theorem avoid {I J : Type} [Fintype J] (aff good : (I → ℝ) → Prop)
    (D : J → (I → ℝ) → ℝ)
    (ha : ∀ x y t, aff x → aff y → Q t → aff (blend x y t))
    (hg : ∀ x y, good x → Near (good ∘ blend x y))
    (hf : ∀ j x y t, D j (blend x y t) = D j x+t*(D j y-D j x))
    (h0 : ∃ x, aff x ∧ good x) :
    ∃ x, aff x ∧ good x ∧ ∀ j, D j x = 0 → ∀ y, aff y → D j y = 0 := by
  classical
  let bad := univ.filter fun j => ∃ y, aff y ∧ D j y ≠ 0
  suffices h : ∀ s : Finset J, s ⊆ bad → ∃ x, aff x ∧ good x ∧ ∀ j ∈ s, D j x ≠ 0 by
    obtain ⟨x,hx,hg',hz⟩ := h bad (fun _ t => t)
    refine ⟨x,hx,hg',fun j hj y hy => ?_⟩
    by_contra hd
    exact hz j (mem_filter.mpr ⟨mem_univ _,y,hy,hd⟩) hj
  intro s
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨x,hx,hg'⟩ := h0
    exact fun _ => ⟨x,hx,hg',by simp⟩
  | @insert i s _ ih =>
    intro hs
    obtain ⟨x,hx,hg',hz⟩ := ih (fun _ h => hs (mem_insert_of_mem h))
    by_cases h : D i x = 0
    · obtain ⟨y,hy,hd⟩ := (mem_filter.mp (hs (mem_insert_self _ _))).2
      have he : Near (fun t => ∀ j ∈ s, D j (blend x y t) ≠ 0) := by
        apply Near.finset
        intro j hj
        simp_rw [hf]
        exact Near.ne (hz j hj) _
      obtain ⟨t,ht,ht',hu,hv⟩ := ((hg x y hg').and he).choose
      refine ⟨_,ha x y t hx hy ht,hu,?_⟩
      rw [forall_mem_insert]
      exact ⟨by rw [hf,h,sub_zero,zero_add];exact mul_ne_zero ht'.ne' hd,hv⟩
    · exact ⟨x,hx,hg',by rw [forall_mem_insert];exact ⟨h,hz⟩⟩

end
end OddEquation
