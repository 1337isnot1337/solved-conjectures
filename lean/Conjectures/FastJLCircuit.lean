import Conjectures.FastJLCore

/-!
# Arithmetic cost

A circuit may copy, reorder or zero wires for free. Scaling or adding
a row costs one operation. Disjoint copies pay for every copy, and
summing a nonempty column costs at most its length. All wiring and
coefficients are fixed before seeing the input. The following rules
also give a proof of linearity for each certified circuit.
-/
namespace FastJL
open Finset
noncomputable section

def wires {I J : Type} (p : J → Option I) (x : V I) : V J :=
  fun j => (p j).elim 0 x
def scale {I : Type} (a x : V I) : V I := fun i => a i * x i
def par {I J A : Type} (f : A → V I → V J) (x : V (A × I)) : V (A × J) :=
  fun q => f q.1 (fun i => x (q.1,i)) q.2
def combine {I A : Type} [Fintype A] (x : V (A × I)) : V I := fun i => ∑ a, x (a,i)

inductive Ops : {I J : Type} → (V I → V J) → ℝ → Prop where
  | wires {I J : Type} (p : J → Option I) : Ops (FastJL.wires p) 0
  | scale {I : Type} [Fintype I] (a : V I) : Ops (FastJL.scale a) (Fintype.card I)
  | add {I J : Type} [Fintype J] {f g : V I → V J} {c d : ℝ} :
      Ops f c → Ops g d → Ops (fun x => f x + g x) (c+d+Fintype.card J)
  | thenDo {I J K : Type} {f : V I → V J} {g : V J → V K} {c d : ℝ} :
      Ops f c → Ops g d → Ops (fun x => g (f x)) (c+d)
  | par {I J A : Type} [Fintype A] {f : A → V I → V J} {c : ℝ} :
      (∀ a, Ops (f a) c) → Ops (FastJL.par f) (Fintype.card A * c)
  | combine {I A : Type} [Fintype I] [Fintype A] :
      Ops (FastJL.combine (A:=A) (I:=I)) ((Fintype.card A:ℝ)*Fintype.card I)
  | mono {I J : Type} {f : V I → V J} {c d : ℝ} : Ops f c → c ≤ d → Ops f d

namespace Ops
variable {I J : Type} {f : V I → V J} {c : ℝ}

theorem id (I : Type) : Ops (fun x : V I => x) 0 := wires some

theorem reindex (p : J → I) : Ops (fun x : V I => fun j => x (p j)) 0 :=
  wires (fun j => some (p j))

theorem map_add (h : Ops f c) (x y : V I) : f (x+y) = f x + f y := by
  induction h with
  | wires p =>
    funext j
    simp only [Pi.add_apply,FastJL.wires]
    cases p j <;> simp
  | scale a => funext j; simp [FastJL.scale,mul_add]
  | add _ _ ih ig => dsimp only; rw [ih,ig,add_add_add_comm]
  | thenDo _ _ ih ig => dsimp only; rw [ih,ig]
  | par _ ih =>
    funext q
    exact congrFun (ih q.1 (fun i => x (q.1,i)) (fun i => y (q.1,i))) q.2
  | combine => funext j; simp [FastJL.combine,sum_add_distrib]
  | mono _ _ ih => exact ih x y

theorem map_smul (h : Ops f c) (t : ℝ) (x : V I) : f (t • x) = t • f x := by
  induction h with
  | wires p =>
    funext j
    simp only [Pi.smul_apply,FastJL.wires]
    cases p j <;> simp
  | scale a => funext j; simp [FastJL.scale,mul_left_comm]
  | add _ _ ih ig => dsimp only; rw [ih,ig,smul_add]
  | thenDo _ _ ih ig => dsimp only; rw [ih,ig]
  | par _ ih =>
    funext q
    exact congrFun (ih q.1 (fun i => x (q.1,i))) q.2
  | combine => funext j; simp [FastJL.combine,mul_sum]
  | mono _ _ ih => exact ih x

def linear (h : Ops f c) : Lin I J where
  toFun := f
  map_add' := h.map_add
  map_smul' := h.map_smul

theorem map_sub (h : Ops f c) (x y : V I) : f (x-y) = f x - f y := _root_.map_sub h.linear x y
theorem map_zero (h : Ops f c) : f 0 = 0 := _root_.map_zero h.linear

lemma after {K : Type} {g : V J → V K} (h : Ops f c) (hg : Ops g 0) :
    Ops (fun x => g (f x)) c := by simpa using h.thenDo hg
lemma before {K : Type} {g : V K → V I} (h : Ops f c) (hg : Ops g 0) :
    Ops (fun x => f (g x)) c := by simpa using hg.thenDo h

end Ops

structure Rotation (I : Type) [Fintype I] where
  act : V I → V I
  rev : V I → V I
  cost : ℝ
  forward : Ops act cost
  backward : Ops rev cost
  adj : ∀ x y, ip (act x) y = ip x (rev y)
  keep : ∀ x, en (act x) = en x
  back : ∀ x, en (rev x) = en x

namespace Rotation
variable {I : Type} [Fintype I]

def ident (I : Type) [Fintype I] : Rotation I :=
  ⟨fun x => x,fun x => x,0,Ops.id _,Ops.id _,fun _ _ => rfl,fun _ => rfl,fun _ => rfl⟩

def tr (A : Rotation I) : Rotation I where
  act := A.rev
  rev := A.act
  cost := A.cost
  forward := A.backward
  backward := A.forward
  adj x y := by rw [ip_comm,← A.adj,ip_comm]
  keep := A.back
  back := A.keep

def seq (A B : Rotation I) : Rotation I where
  act x := B.act (A.act x)
  rev y := A.rev (B.rev y)
  cost := A.cost + B.cost
  forward := A.forward.thenDo B.forward
  backward := (B.backward.thenDo A.backward).mono (add_comm _ _).le
  adj x y := by rw [B.adj,A.adj]
  keep x := by rw [B.keep,A.keep]
  back x := by rw [A.back,B.back]

@[simp] theorem lengths (A : Rotation I) (x : V I) : len (A.act x) = len x :=
  congrArg Real.sqrt (A.keep x)

end Rotation
end
end FastJL
