import Conjectures.EightCycleBoundaryPick

namespace EightCycle.Boundary
open Finset Quad
open scoped Classical
noncomputable section

variable {A B : Type} [Fintype A] [Fintype B] {R S : A → B → Prop}
  {a x y z : A} {b c d : B} {h k n t C D : ℕ}

open PCF

variable {U : Finset A} {V : Finset B}

def target (f : U → V → B) (i l : Fin t) (y : V) (X : Fin t → U) : B :=
  if i = l then (y:B) else f (X i) y

def spoiled (R : A → B → Prop) (f : U → V → B)
    (w : (Fin t → V) × (Fin t → U)) : Prop :=
  ∃ p : Fin t × Fin t × Fin t, R (w.2 p.2.2)
    (target f p.1 p.2.2 (w.1 p.2.1) w.2)

omit [Fintype B] in
theorem few_spoiled [Nonempty U] [Nonempty V]
    (deg : Degrees (flip R) t D) (size : t^68 ≤ U.card)
    (ht : 100*(D+1) ≤ t) (f : U → V → B) :
    prob (fun w : (Fin t → V) × (Fin t → U) => spoiled R f w) ≤ 1/4 := by
  have tp : (0:ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  rw [prob_bind]
  refine le_trans ?_ (avg_const (S:=Fin t → V) (1/4)).le
  apply avg_mono
  intro Y
  let E (p : Fin t × Fin t × Fin t) (X : Fin t → U) :=
    R (X p.2.2) (target f p.1 p.2.2 (Y p.2.1) X)
  have probE (p : Fin t × Fin t × Fin t) : prob (E p) ≤ 1/(4*(t:ℝ)^3) := by
    rcases p with ⟨i,j,l⟩
    refine fresh_coord l (target f i l (Y j)) (fun x b => R x b) ?_
      (by positivity) (pick_bound deg U size ht)
    intro u v agree
    by_cases h : i = l
    · simp [target,h]
    simp [target,h,agree i h]
  refine (prob_mono (F:=fun X => ∃ p ∈ univ, E p X)
    (fun _ h => by obtain ⟨p,hp⟩ := h; exact ⟨p,mem_univ _,hp⟩)).trans ?_
  refine (prob_exists univ E).trans ((sum_le_sum (fun p _ => probE p)).trans ?_)
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,
    Nat.cast_mul,Nat.cast_mul]
  apply le_of_eq
  field_simp

theorem clean_pair [Nonempty U] [Nonempty V] (deg : Degrees R t D)
    (deg' : Degrees (flip R) t D) (size : t^68 ≤ U.card) (size' : t^68 ≤ V.card)
    (ht : 100*(D+1) ≤ t) (f : U → V → B) (g : V → U → A) :
    ∃ (X : Fin t → U) (Y : Fin t → V), ¬spoiled R f (Y,X) ∧ ¬spoiled (flip R) g (X,Y) := by
  have a := few_spoiled deg' size ht f
  have b := few_spoiled (R:=flip R) (U:=V) deg size' ht g
  let E (p : (Fin t → V) × (Fin t → U)) := spoiled R f p ∨ spoiled (flip R) g p.swap
  have h : prob E ≤ 1/4 + 1/4 := by
    refine (prob_or _ _).trans (add_le_add a ?_)
    exact (prob_equiv (Equiv.prodComm _ _) (spoiled (flip R) g)).trans_le b
  by_contra! n
  have all (p : (Fin t → V) × (Fin t → U)) : E p := or_iff_not_imp_left.mpr (n p.2 p.1)
  have eq : prob E = 1 := by simp [prob,all,avg_const]
  linarith

end
end EightCycle.Boundary
