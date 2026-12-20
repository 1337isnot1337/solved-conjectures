import Conjectures.ABSSFlowCharge
import Conjectures.ABSSFlowSample

/-! A conflict is witnessed by a guest edge, a forbidden label pair and two independent assignments. -/

namespace ABSS.Flow
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {b K : ℝ}
  {X I : V → Finset V} {R L : V → V → Prop}
variable {p : V → (V → V) → ℝ} {w : V → V → ℝ}

def cells (R : V → V → Prop) (X Y : Finset V) :=
  (X ×ˢ Y).filter fun p => R p.1 p.2

omit [Fintype V] [DecidableEq V] in
theorem mem_cells {Y Z : Finset V} {a : V × V} :
    a ∈ cells R Y Z ↔ (a.1 ∈ Y ∧ a.2 ∈ Z) ∧ R a.1 a.2 :=
  mem_filter.trans (and_congr_left' mem_product)

def witnesses (X I : V → Finset V) (R L : V → V → Prop) (e : V × V) :=
  cells R (X e.1) (X e.2) ×ˢ cells L (I e.1) (I e.2)

def conflict (X I : V → Finset V) (R L : V → V → Prop)
    (e : V × V) (ω : V → V → V) : Prop :=
  ∃ a ∈ witnesses X I R L e, e.1 ≠ e.2 ∧
    ω e.1 a.1.1 = a.2.1 ∧ ω e.2 a.1.2 = a.2.2

omit [Fintype V] [DecidableEq V] in
theorem conflict_reads (e : V × V) (x y : V → V → V)
    (h : x e.1 = y e.1) (k : x e.2 = y e.2) :
    conflict X I R L e x ↔ conflict X I R L e y := by
  simp only [conflict,h,k]

private theorem hits (s : ∀ z, Sample (X z) (I z) w b K (p z))
    {u v x y i j : V} (ne : u ≠ v) (hx : x ∈ X u) (hy : y ∈ X v)
    (hi : i ∈ I u) (hj : j ∈ I v) :
    chance (law p) (fun ω => ω u x = i ∧ ω v y = j) ≤ (16*K/b)^2 := by
  have one := fun z => (s z).one
  have h := law_independent one {u} (fun ω => ω u x = i) (fun ω => ω v y = j)
    (fun a c eq => by rw [eq u (mem_singleton_self _)])
    (fun a c eq => by rw [eq v (by simp [ne.symm])])
  rw [h,law_coord one u (fun f => f x = i),law_coord one v (fun f => f y = j),pow_two]
  have l := (s u).cap x hx i hi
  have r := (s v).cap y hy j hj
  exact mul_le_mul l r (chance_nonneg (s v).nn _) ((chance_nonneg (s u).nn _).trans l)

theorem chance_conflict (R L : V → V → Prop)
    (s : ∀ z, Sample (X z) (I z) w b K (p z)) (e : V × V) :
    chance (law p) (conflict X I R L e) ≤ charge X I R L b K e := by
  let bad (a : (V × V) × V × V) (ω : V → V → V) :=
    e.1 ≠ e.2 ∧ ω e.1 a.1.1 = a.2.1 ∧ ω e.2 a.1.2 = a.2.2
  have nn := law_nonneg (fun z => (s z).nn)
  have each (a) (ha : a ∈ witnesses X I R L e) :
      chance (law p) (bad a) ≤ (16*K/b)^2 := by
    by_cases ne : e.1 = e.2
    · simp [bad,ne,chance_eq,avg,sq_nonneg]
    obtain ⟨row,label⟩ := mem_product.mp ha
    obtain ⟨⟨hx,hy⟩,_⟩ := mem_cells.mp row
    obtain ⟨⟨hi,hj⟩,_⟩ := mem_cells.mp label
    exact (chance_mono nn (fun _ h => h.2)).trans (hits s ne hx hy hi hj)
  refine ((chance_exists nn (witnesses X I R L e) bad).trans (sum_le_sum each)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,witnesses,card_product,Nat.cast_mul,mul_comm]
  rfl

end
end ABSS.Flow
