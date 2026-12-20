import Conjectures.ABSSCell

namespace ABSS
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V}

def atIndex (b : Bool) (x : V) (a : Cell V) := side b a = x

namespace Matrix

variable {S : State G} {m : ℝ} {P : V → V → ℝ} {E F : Cell V → Prop}

theorem risk_index (M : Matrix S m P) {b : Bool} {x : V} (h : x ∈ S.live b) :
    risk P (atIndex b x) = 1 := by
  have a := M.sum b x
  rw [ite_eq_left h] at a
  unfold risk
  cases b
  · simp only [atIndex,side,Bool.false_eq_true,ite_false,← ite_sum_zero]
    simpa [cell,uncurry] using a
  · simpa [atIndex,side,cell,uncurry] using a

theorem risk_nonneg (M : Matrix S m P) (D : Cell V → Prop) : 0 ≤ risk P D := by
  rw [M.risk_eq]
  exact sum_nonneg fun a _ => M.pos _ _

theorem risk_card {l r : ℝ} (M : Matrix S m P)
    (bd : ∀ x i, P x i ≤ r) (hr : 0 ≤ r)
    (h : ((S.cells.filter E).card:ℝ) ≤ l) : risk P E ≤ l*r := by
  rw [M.risk_eq]
  refine (sum_le_sum (g:=fun _ => r) fun a _ => bd _ _).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right h hr

theorem risk_edge {B d Q r : ℝ} (M : Matrix S m P)
    (sh : Shape G B d Q) (bd : ∀ x i, P x i ≤ r) (hr : 0 ≤ r)
    {a : Cell V} (va : S.allowed a) : risk P (G.edge a) ≤ d*Q*r :=
  M.risk_card bd hr (S.clash_size sh va)

theorem risk_edge_index {B d Q r : ℝ} (M : Matrix S m P)
    (sh : Shape G B d Q) (bd : ∀ x i, P x i ≤ r) (hr : 0 ≤ r)
    {a : Cell V} (va : S.allowed a) (b : Bool) (x : V) :
    risk P (fun c => G.edge a c ∧ atIndex b x c) ≤ spanSize d Q b*r := by
  apply M.risk_card bd hr
  apply le_trans _ (S.clash_line_size sh va b x)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro c h
  obtain ⟨hc,e,g⟩ := (@Finset.mem_filter _ (fun t => G.edge a t ∧ atIndex b x t) (fun _ => Classical.propDecidable _) _ _).mp h
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hc,e⟩,g⟩

theorem cap_all {K r : ℝ} (M : Matrix S m P) (hm : 0 < m) (hr : 0 ≤ r)
    (bd : ∀ a, S.allowed a → S.w a ≤ K) (h : 16*K ≤ m*r) : ∀ x i, P x i ≤ r := by
  intro x i
  by_cases v : S.allowed (x,i)
  · exact le_of_mul_le_mul_left ((M.cap x i v).trans
      ((mul_le_mul_of_nonneg_left (bd _ v) (by norm_num : (0:ℝ) ≤ 16)).trans h)) hm
  rw [M.zero _ _ v]
  exact hr

end Matrix

end
end ABSS
