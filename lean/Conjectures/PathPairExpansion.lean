import Conjectures.PathPairProbability

namespace PathPair
open Finset Function SimpleGraph
open scoped Classical
noncomputable section

variable {I V W : Type} {G H : SimpleGraph V} {x y a c : I → V}

namespace Reserve
open Filter Real PCF
variable {n M k r h a J : ℕ} {X : Type}

variable [Fintype V] [NeZero M]
open Price

theorem geometric (k : ℕ) : ∑ a ∈ range k, ((1:ℝ)/8)^(a+1) ≤ 1/4 := by
  induction k with
  | zero => simp
  | succ k h =>
    rw [sum_range_succ',show (0:ℕ)+1 = 1 by rfl,pow_one]
    simp_rw [pow_succ ((1:ℝ)/8) (_+1)]
    rw [← sum_mul]
    linarith

theorem many (size : 2*k ≤ M) (wide : 72*Fintype.card V ≤ h*M) :
    prob (fun L : V → Fin (h+2) → Fin M => ∃ i ∈ range k, trapped (i+1) L) ≤ 1/4 := by
  refine (prob_exists (range k) (fun i L => trapped (i+1) L)).trans
    (le_trans (sum_le_sum ?_) (geometric k))
  intro i hi
  have := mem_range.mp hi
  exact trap_cost (by omega) (by omega) wide

theorem choice (pk : 0 < k) (size : 2*k ≤ M) (wide : 72*Fintype.card V ≤ h*M)
    (mean : 8*(Fintype.card V:ℝ)*↑(h+2 : ℕ) ≤ J*(M:ℝ))
    (tail : 2*(M:ℝ)*exp (-(J:ℝ)/4) ≤ k/4) :
    ∃ L : V → Fin (h+2) → Fin M, (excluded L J).card ≤ k ∧
      ∀ a, 0 < a → a ≤ k → ¬trapped a L := by
  let f (L : V → Fin (h+2) → Fin M) := ((excluded L J).card:ℝ)
  let B (L : V → Fin (h+2) → Fin M) := k < (excluded L J).card
  let E (L : V → Fin (h+2) → Fin M) := ∃ i ∈ range k, trapped (i+1) L
  have lim : avg f ≤ k/4 := (port_avg (X:=Fin M) (r:=h+2) (D:=J) (V:=V)
    (by simpa only [Fintype.card_fin] using mean)).trans (by rwa [Fintype.card_fin])
  have cost : prob B ≤ 1/4 := by
    have p : (0:ℝ) < k := by positivity
    have mk := prob_markov f (by intro L; unfold f; positivity) B (b:=k)
      (fun L h => by unfold f; exact_mod_cast (le_of_lt (show k < (excluded L J).card from h)))
    exact le_of_mul_le_mul_left ((mk.trans lim).trans_eq (by ring)) p
  have small : prob E ≤ 1/4 := many size wide
  by_contra! no
  have all (L) : B L ∨ E L := by
    by_cases b : B L
    · exact Or.inl b
    obtain ⟨a,ha,hk,g⟩ := no L (le_of_not_gt b)
    exact Or.inr ⟨a-1,mem_range.mpr (by omega),by rwa [Nat.sub_add_cancel ha]⟩
  have eq : prob (fun L => B L ∨ E L) = 1 := by simp [prob,all,avg_const]
  linarith only [eq,prob_or B E,cost,small]

end Reserve

end
end PathPair
