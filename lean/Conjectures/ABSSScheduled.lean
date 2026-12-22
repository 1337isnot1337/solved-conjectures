import Conjectures.ABSSIterate
import Conjectures.ABSSNumResult
import Conjectures.ABSSRowsEventually
import Conjectures.ABSSLabelBudget

namespace ABSS
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V}

open Filter Real

theorem nibble_of_windows
    (matrix : ∀ {V : Type} [Fintype V] [DecidableEq V] {G : Board V}
      {S : State G} {B d Q p K ε : ℝ}, Window S B d Q p K ε → Room B p K ε →
        ∃ P, Matrix S (p*B/2) P)
    (stop : ∀ {V : Type} [Fintype V] [DecidableEq V] {G : Board V}
      {S : State G} {B d Q p K ε : ℝ} {b : ℕ}, Window S B d Q p K ε → Room B p K ε →
        Rows.Budget B d p K b → Label.Budget B d Q p K b 1600 → S.solved) :
    Nibble := by
  unfold Nibble
  filter_upwards [regime,horizon,Rows.budget,Label.budget,eventually_ge_atTop (1:ℝ)] with
    d params time row col hd
  intro V _ _ G B low high sh
  obtain ⟨T,start,finish,fee⟩ := time
  have hd0 := zero_lt_one.trans_le hd
  have pos : 0 < d^(-0.01:ℝ)/2 := by positivity
  have ple : d^(-0.01:ℝ)/2 ≤ 1 := by
    have e := Real.rpow_le_one_of_one_le_of_nonpos hd (by norm_num : (-0.01:ℝ) ≤ 0)
    linarith
  have reg := params B
  specialize row B _ low high start finish
  specialize col B _ low high start finish
  have bound := fun p h1 h2 => reg p low high h1 h2
  obtain ⟨S,w,back⟩ := rounds pos ple start fee bound sh (fun a b => matrix a b)
  have room := (schedule pos ple start fee bound (i:=T) le_rfl).2
  exact back (stop w room row col)

end
end ABSS
