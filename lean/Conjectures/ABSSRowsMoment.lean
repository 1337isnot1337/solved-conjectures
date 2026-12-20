import Conjectures.ABSSRowsEvent

namespace ABSS.Rows
open ABSS.Part Finset Function Equiv
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
    {g : V → V} {R : V → V → Prop} {b d K : ℝ} {x y z : V}
    {C : Type} {I : Finset C} {w : V → C → ℝ} {e : C → C → ℝ}

open Real

def tiny (b K : ℝ) := exp (-(b/(8000000*K^4)))

def fail {I : Type} (g : V → V) (P : Finset V → I → Prop) (i : V × I) :=
  univ.filter fun σ : Perm V => ¬ P ((tile g i.1).image σ) i.2

theorem moment_price (l : Layout g b) (I : Finset C) (P : Finset V → C → Prop)
    {r : ℝ} (mass : Fintype.card V * vol I * tiny b K ≤ r)
    (cost : ∀ z ∈ names g, ∀ i ∈ I, vol (fail g P (z,i)) ≤
      tiny b K * Fintype.card (Perm V)) :
    Priced (4*b) r (fun σ => ∀ z ∈ names g, ∀ i ∈ I, P ((tile g z).image σ) i) := by
  refine Priced.of_total (names g ×ˢ I) (fun p => tile g p.1) (fail g P) ?_ ?_ ?_ ?_
  · rintro ⟨z,i⟩ _ σ m τ h
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    have eq := agrees (mem_block.mp h)
    rw [eq]
    exact (mem_filter.mp m).2
  · exact fun p m => ⟨active.mp (mem_product.mp m).1,by linarith [l.high p.1,l.positive]⟩
  · refine charge_by_count (δ:=tiny b K) ?_ (fun i m =>
      cost _ (mem_product.mp m).1 _ (mem_product.mp m).2)
    rw [vol,card_product,Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (card_le_univ _)) (Nat.cast_nonneg _)) (exp_pos _).le).trans mass
  exact fun σ h z m i k => of_not_not fun a =>
    h (z,i) (mem_product.mpr ⟨m,k⟩) (mem_filter.mpr ⟨mem_univ _,a⟩)

def column (w : V → C → ℝ) (S : Finset V) (i : C) :=
  9/10 * vol S ≤ ∑ x ∈ S, w x i

def correlation (w : V → C → ℝ) (e : C → C → ℝ) (S : Finset V) (p : C × C) :=
  (∑ x ∈ S, w x p.1 * w x p.2) ≤ vol S * (1 + e p.1 p.2 + 1/1000)

structure Input (I : Finset C) (w : V → C → ℝ) (e : C → C → ℝ) (K : ℝ) : Prop where
  size : I.card = Fintype.card V
  k1 : 1 ≤ K
  bounds : ∀ x, ∀ i ∈ I, 0 ≤ w x i ∧ w x i ≤ K
  col : ∀ i ∈ I, 98/100 * Fintype.card V ≤ ∑ x, w x i
  pair : ∀ i ∈ I, ∀ j ∈ I,
    (∑ x, w x i * w x j) ≤ (Fintype.card V:ℝ) * (1 + e i j)
end
end ABSS.Rows
