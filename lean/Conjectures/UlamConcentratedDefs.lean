import Conjectures.UlamEmbedBase

/-! For a fixed landing edge f, each other endpoint forbids its own
value and the images that could reuse a label of f. -/

namespace Ulam.Embed
open Finset Filter
open scoped Classical
noncomputable section

open Function Real PCF
variable {V : Type} [DecidableEq V] {Q R : System V}
  {H U e f : Finset V} {l : Finset V → Finset V} {N : ℝ}

def blocked (R : System V) (l : Finset V → Finset V) (f : Finset V) (x : V) :=
  insert x ((l f).biUnion fun a => (R.filter fun g => x ∈ g ∧ a ∈ l g).biUnion id)

def safe (U e f : Finset V) (R : System V) (l : Finset V → Finset V) (g : V → V) :=
  e.image g = f ∧ ∀ z ∈ U, z ∉ e → ∀ w ∈ U, z ≠ w → g z ∉ blocked R l f (g w)

theorem blocked_size (r : Pairs R) (lab : Labels R l N) (hf : f ∈ R)
    (hn : 1 ≤ N) (x : V) : ((blocked R l f x).card:ℝ) ≤ 3*N^2 := by
  rename_i dV
  have de : dV = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  subst dV
  let C := fun a => R.filter fun g => x ∈ g ∧ a ∈ l g
  have count (a : V) : ((C a).biUnion id).card ≤ (C a).card * 2 := by
    refine card_biUnion_le.trans ?_
    rw [sum_congr rfl (show ∀ g ∈ C a, (id g).card = 2 from
      fun g hg => r g (mem_filter.mp hg).1),sum_const,smul_eq_mul]
  have bound (a : V) : (((C a).biUnion id).card:ℝ) ≤ N*2 := by
    have c : (((C a).biUnion id).card:ℝ) ≤ (C a).card*(2:ℝ) := by exact_mod_cast count a
    exact c.trans (mul_le_mul_of_nonneg_right (lab.bound x a) (by norm_num))
  have size : (blocked R l f x).card ≤ (∑ a ∈ l f, ((C a).biUnion id).card) + 1 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right card_biUnion_le _)
  refine (Nat.cast_le.mpr size).trans ?_
  push_cast
  have total := sum_le_sum (s:=l f) (fun a _ => bound a)
  rw [sum_const,nsmul_eq_mul] at total
  linarith only [total,one_le_pow₀ hn (n:=2),
    mul_le_mul_of_nonneg_right (lab.size f hf) (by positivity : 0 ≤ N)]

theorem blocked_label {x y a : V} {P : Finset V} (hp : P ∈ R) (hx : x ∈ P)
    (hy : y ∈ P) (ha : a ∈ l f) (hb : a ∈ l P) : y ∈ blocked R l f x :=
  mem_insert_of_mem (mem_biUnion.mpr ⟨a,ha,mem_biUnion.mpr
    ⟨P,mem_filter.mpr ⟨hp,hx,hb⟩,hy⟩⟩)

end
end Ulam.Embed
