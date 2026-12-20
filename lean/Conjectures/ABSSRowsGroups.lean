import Conjectures.ABSSRowsConvert
import Conjectures.ABSSLabelDefs
import Conjectures.ABSSPartRows

namespace ABSS.Rows
open ABSS.Part Finset Function Equiv
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V} {S : State G} {e : V → V → ℝ}
    {B d Q p K : ℝ} {b : ℕ} {i z x y t : V} {X Z : Finset V} {g : V → V}

structure StateInput (S : State G) (B d Q p K : ℝ) (e : V → V → ℝ) : Prop
    extends Label.Ready S B d Q p K e where
  col : ∀ i ∈ S.I, 98/100*((S.line true i).card:ℝ) ≤
    ∑ x ∈ S.line true i, S.w (x,i)
  correlation : ∀ i ∈ S.I, ∀ j ∈ S.part true (G.g i),
    (∑ x ∈ S.line true i, S.w (x,i)*S.w (x,j)) ≤ ((S.line true i).card:ℝ)*(1+e i j)

theorem StateInput.input (h : StateInput S B d Q p K e) (hk : 1 ≤ K)
    (z : V) :
    Input (S.part true z) (fun x : S.part false z => fun i => S.w (x.val,i)) e K := by
  refine ⟨?_,hk,?_,?_,?_⟩
  · rw [Fintype.card_coe,h.balanced]
  · intro x i m
    have a : x.val ∈ S.X ∧ G.g x.val = z := G.mem_pool.mp x.property
    have v : i ∈ S.I ∧ G.g i = z := G.mem_pool.mp m
    exact h.entry _ ⟨a.1,v.1,a.2.trans v.2.symm⟩
  · intro i m
    have v : i ∈ S.I ∧ G.g i = z := G.mem_pool.mp m
    have u := h.col i v.1
    rw [State.line,v.2] at u
    rw [Fintype.card_coe]
    exact u.trans_eq (sum_attach (S.part false z) (fun x => S.w (x,i))).symm
  intro i m j n
  have v : i ∈ S.I ∧ G.g i = z := G.mem_pool.mp m
  have u := h.correlation i v.1 j (by rwa [v.2])
  rw [State.line,v.2] at u
  rw [Fintype.card_coe]
  exact (sum_attach (S.part false z) (fun x => S.w (x,i)*S.w (x,j))).trans_le u

theorem local_sparse (shape : Shape G B d Q) (budget : Budget B d p K b)
    (X : Finset V) (lo : p*B/2 ≤ vol X) : Sparse (inside X G.R) d := by
  have b1 := budget.pb
  have q1 : (1:ℝ) ≤ b := by exact_mod_cast b1
  have f := budget.short.trans lo
  rw [vol] at f
  have five : (5:ℝ) ≤ X.card := by linarith
  refine ⟨fun a => G.rs a,fun x => G.ri _,?_,budget.hd,
    by rw [Fintype.card_coe]; exact budget.few.trans lo,?_⟩
  · intro x
    have sub : nbr (inside X G.R) x ⊆ pulled X (nbr G.R x.val) := by
      intro y m
      exact mem_pulled.mpr (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp m).2⟩)
    exact (vol_mono sub).trans ((pulled_size _ _).trans (shape.degree _))
  rw [Fintype.card_coe]
  exact_mod_cast five
end
end ABSS.Rows
