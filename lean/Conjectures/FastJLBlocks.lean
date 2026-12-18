import Conjectures.FastJLProcess

/-! A random block sum and its two-sided tail, with all constants explicit. -/
namespace FastJL
open Finset Real
open scoped Classical
noncomputable section

variable {A I : Type} [Fintype A] [Fintype I] {v ε c : ℝ}
variable {Z : A → Rotation I} {m : ℕ}

def blocks (Z : A → Rotation I) (w : Fin m → A) (x : V (Fin m × I)) : V I :=
  combine (par (fun i => (Z (w i)).act) x)

omit [Fintype A] in
theorem blocks_ops (w : Fin m → A) (h : ∀ a, (Z a).cost ≤ c) :
    Ops (blocks Z w) (m * (c + Fintype.card I)) := by
  have hb : Ops (par (fun i => (Z (w i)).act)) (Fintype.card (Fin m) * c) :=
    Ops.par (fun i => (Z (w i)).forward.mono (h _))
  exact (hb.thenDo Ops.combine).mono (by rw [Fintype.card_fin,mul_add])

omit [Fintype A] in
theorem blocks_equal (Z : A → Rotation I) (w : Fin m → A) (x : V (Fin m × I)) :
    accum Z (fun i j => x (i,j)) 0 w = blocks Z w x := by
  rw [accum,zero_add]
  funext i
  rw [Finset.sum_apply]
  rfl

lemma decay {T : ℝ} (hT : 0 < T) (hv : 0 < v) (ε : ℝ) :
    let t := ε/(16*v*T)
    8*v*t^2*T*(T-0) = -(ε^2/(32*v)) + t*(ε*T) := by
  dsimp only
  field_simp
  ring

theorem Proxy.tail [Nonempty A] (hz : Proxy Z v) (hv : 0 < v)
    (he : 0 < ε) (he₁ : ε ≤ 1) (x : V (Fin m × I)) :
    avg (fun w => hit (misses ε (en x) (blocks Z w x))) ≤ 2 * exp (-(ε^2/(32*v))) := by
  rcases (en_nn x).eq_or_lt with hT|hT
  · have hx := en_eq_zero.mp hT.symm
    subst x
    apply avg_le
    intro w
    have ho := blocks_ops (Z:=Z) w (c:=(univ.image (fun a => (Z a).cost)).max'
      (univ_nonempty.image _)) (fun a => le_max' _ _ (mem_image_of_mem (fun i => (Z i).cost) (mem_univ a)))
    have hn : ¬ misses ε (en (0 : V (Fin m × I))) (blocks Z w 0) := by
      simp [ho.map_zero,misses]
    rw [hit_false hn]
    positivity
  let t := ε/(16*v*en x)
  have ht : 0 ≤ t := by unfold t; positivity
  have h := hz.stopped hv.le he₁ ht hT.le (fun i j => x (i,j)) 0 0
    (by rw [zero_add,en_prod])
  simp only [blocks_equal,en_zero,sub_zero,pot,mul_zero,exp_zero] at h
  rw [avg_mul] at h
  apply le_of_mul_le_mul_right _ (exp_pos (t*(ε*en x)))
  refine h.trans (le_of_eq ?_)
  have hh := decay hT hv ε
  rw [sub_zero] at hh
  rw [mul_assoc (2:ℝ),← exp_add,← hh]
  norm_num [t]

def Preserves {J : Type} [Fintype J] (ε : ℝ) (x : V J) (y : V I) : Prop :=
  (1-ε)*en x ≤ en y ∧ en y ≤ (1+ε)*en x

lemma preserves_iff {J : Type} [Fintype J] (ε : ℝ) (x : V J) (y : V I) :
    Preserves ε x y ↔ ¬ misses ε (en x) y := by
  simp only [Preserves,misses,not_lt,abs_le]
  constructor <;> rintro ⟨h,h'⟩ <;> constructor <;> linarith

theorem Preserves.distance {J : Type} [Fintype J] {x : V J} {y : V I}
    (h : Preserves ε x y) (he : 0 ≤ ε) (he₁ : ε ≤ 1) :
    (1-ε)*len x ≤ len y ∧ len y ≤ (1+ε)*len x := by
  have h₀ := len_nn x
  have h₁ := len_nn y
  constructor
  · have ht : (1-ε)^2 ≤ (1-ε) := by nlinarith
    have hh : ((1-ε)*len x)^2 ≤ len y^2 := by
      rw [mul_pow,len_sq,len_sq]
      exact (mul_le_mul_of_nonneg_right ht (en_nn _)).trans h.1
    nlinarith
  have ht : 1+ε ≤ (1+ε)^2 := by nlinarith
  have hh : len y^2 ≤ ((1+ε)*len x)^2 := by
    rw [mul_pow,len_sq,len_sq]
    exact h.2.trans (mul_le_mul_of_nonneg_right ht (en_nn _))
  nlinarith [show 0 ≤ (1+ε)*len x by positivity]

end
end FastJL
