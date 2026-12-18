module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/RemoteLinear.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66RemotePlanes
public import Conjectures.Erdos66RemoteUniform
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.Algebra.Module.LinearMap.End

/-! Fibers in the weighted projection lemma. The sample space for the
first draw is the full space of linear maps. The singular ones will be
excluded together with the exceptional variance and triple events. -/

@[expose] public section

open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Remote

abbrev Row (F : Type*) (l : ℕ) := Fin l → F × F

variable {F : Type*} {l : ℕ}

theorem row_card (F : Type*) [Fintype F] (l : ℕ) :
    Fintype.card (Row F l) = Fintype.card F ^ (2*l) := by
  unfold Row
  rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, pow_mul, sq]

theorem plane_card (F : Type*) [Fintype F] :
    Fintype.card (Planes F) = Fintype.card F ^ 32 := row_card F 16

variable [Field F]

abbrev Endo (F : Type*) [Field F] := Planes F →ₗ[F] Planes F

def trunc (hl : l ≤ 16) : Planes F →ₗ[F] Row F l :=
  LinearMap.pi (fun i : Fin l ↦ LinearMap.proj (i.castLE hl))

theorem trunc_apply (hl : l ≤ 16) (x : Planes F) (i : Fin l) :
    trunc hl x i = x (i.castLE hl) := rfl

theorem trunc_eq_iff (hl : l ≤ 16) (x y : Planes F) : trunc hl x = trunc hl y ↔ Prefix l x y := by
  constructor
  · intro h i hi
    exact congrFun h ⟨i.val,hi⟩
  · intro h
    exact funext fun i ↦ h (i.castLE hl) i.isLt

theorem trunc_surjective (hl : l ≤ 16) :
    Function.Surjective (trunc (F := F) hl) := by
  intro y
  refine ⟨fun i ↦ if h : i.val < l then y ⟨i.val,h⟩ else 0, ?_⟩
  exact funext fun i ↦ by simp [trunc_apply,i.isLt]

theorem exists_functional {x : Planes F} (hx : x ≠ 0) :
    ∃ f : Planes F →ₗ[F] F, f x = 1 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  have h : ∃ f : Planes F →ₗ[F] F, f x ≠ 0 := by
    let g : Planes F →ₗ[F] F × F := LinearMap.proj i
    by_cases h1 : (x i).1 = 0
    · refine ⟨(LinearMap.snd F F F).comp g, fun h2 ↦ hi ?_⟩
      exact Prod.ext h1 h2
    · exact ⟨(LinearMap.fst F F F).comp g,h1⟩
  obtain ⟨f,hf⟩ := h
  exact ⟨(f x)⁻¹ • f,inv_mul_cancel₀ hf⟩

theorem interpolate_one {x : Planes F} (hx : x ≠ 0) (a : Planes F) :
    ∃ U : Endo F, U x = a := by
  obtain ⟨f,hf⟩ := exists_functional hx
  exact ⟨f.smulRight a, by rw [LinearMap.smulRight_apply,hf,one_smul]⟩

theorem interpolate_two {x y : Planes F} (hx : x ≠ 0) (hy : ∀ t : F, y ≠ t • x)
    (a b : Planes F) : ∃ U : Endo F, U x = a ∧ U y = b := by
  obtain ⟨f,hf⟩ := exists_functional hx
  let r : Endo F := LinearMap.id - f.smulRight x
  have hr : r x = 0 := by simp [r,hf]
  have hry : r y ≠ 0 := sub_ne_zero.mpr (hy (f y))
  obtain ⟨g,hg⟩ := exists_functional hry
  refine ⟨f.smulRight a + (g.comp r).smulRight (b - f y • a),?_,?_⟩
  · simp [hf,hr]
  · simp [hg]

theorem uniform_fiber {Ω X : Type*} [Fintype Ω] [Nonempty Ω] [Fintype X] [Nonempty X]
    [DecidableEq X] [AddCommGroup Ω] [AddCommGroup X] (f : Ω → X) (hs : Function.Surjective f)
    (ha : ∀ x y, f (x+y) = f x + f y) (a : X) :
    (∑ z, if f z = a then uniform Ω z else 0) = 1 / Fintype.card X := by
  let m := fun b ↦ ∑ z, if f z = b then uniform Ω z else 0
  have he (b : X) : m a = m b := by
    obtain ⟨z,hz⟩ := hs (b-a)
    refine Fintype.sum_equiv (Equiv.addRight z) _ _ fun t ↦ ?_
    have h : f (t+z) = b ↔ f t = a := by rw [ha,hz,← eq_sub_iff_add_eq,sub_sub_cancel]
    change (if f t = a then uniform Ω t else 0) = if f (t+z) = b then uniform Ω (t+z) else 0
    simp only [h,uniform]
  rw [eq_div_iff (by positivity), mul_comm, ← nsmul_eq_mul, ← card_univ, ← sum_const]
  change (∑ _b : X, m a) = 1
  rw [sum_congr rfl (fun b _ ↦ he b)]
  unfold m
  rw [sum_comm]
  simp [uniform_sum]

section
variable [Fintype F] [Fintype (Endo F)]

theorem uniform_value {x : Planes F} (hx : x ≠ 0) (a : Planes F) :
    (∑ U : Endo F, if U x = a then uniform (Endo F) U else 0) =
      1 / (Fintype.card F : ℝ)^32 := by
  simpa only [plane_card, Nat.cast_pow] using
    uniform_fiber (fun U : Endo F ↦ U x) (interpolate_one hx) (fun _ _ ↦ rfl) a

theorem uniform_row (hl : l ≤ 16) {x : Planes F} (hx : x ≠ 0) (a : Row F l) :
    (∑ U : Endo F, if trunc hl (U x) = a then uniform (Endo F) U else 0) =
      1 / (Fintype.card F : ℝ)^(2*l) := by
  have hs : Function.Surjective (fun U : Endo F ↦ trunc hl (U x)) := by
    intro a
    obtain ⟨z,rfl⟩ := trunc_surjective hl a
    obtain ⟨U,hU⟩ := interpolate_one hx z
    exact ⟨U,congrArg (trunc hl) hU⟩
  simpa only [row_card, Nat.cast_pow] using
    uniform_fiber _ hs (fun U V ↦ map_add (trunc hl) (U x) (V x)) a

theorem uniform_two_rows (hl : l ≤ 16) {x y : Planes F}
    (hx : x ≠ 0) (hy : ∀ t : F, y ≠ t • x) (a b : Row F l) :
    (∑ U : Endo F, if trunc hl (U x) = a ∧ trunc hl (U y) = b then uniform (Endo F) U else 0) =
      1 / (Fintype.card F : ℝ)^(4*l) := by
  let f := fun U : Endo F ↦ (trunc hl (U x), trunc hl (U y))
  have hs : Function.Surjective f := by
    rintro ⟨a,b⟩
    obtain ⟨v,rfl⟩ := trunc_surjective hl a
    obtain ⟨w,rfl⟩ := trunc_surjective hl b
    obtain ⟨U,hx',hy'⟩ := interpolate_two hx hy v w
    exact ⟨U, by simp [f,hx',hy']⟩
  have ha (U V : Endo F) : f (U+V) = f U + f V :=
    Prod.ext (map_add (trunc hl) (U x) (V x)) (map_add (trunc hl) (U y) (V y))
  have h := uniform_fiber f hs ha (a,b)
  rw [Fintype.card_prod,row_card,Nat.cast_mul,Nat.cast_pow,← pow_add,
    show 2*l+2*l=4*l by omega] at h
  simpa only [f,Prod.mk.injEq] using h

end
end Erdos66.Remote
