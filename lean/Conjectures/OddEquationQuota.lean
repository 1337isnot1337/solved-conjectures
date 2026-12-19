import Conjectures.OddEquationWeights

namespace OddEquation
open Finset
noncomputable section

variable {n r : ℕ}

def pop (χ : Fin n → Fin r) (c : Fin r) := (univ.filter fun j => c = χ j).card

def Balanced (χ : Fin n → Fin r) : Prop := ∀ c d, pop χ c ≤ pop χ d + 1

def quota (n : ℕ) (c : Fin r) : ℕ := n/r + if c.val < n%r then 1 else 0

theorem sum_boole_nat {m : ℕ} (P : Fin m → Prop) [DecidablePred P] :
    (∑ i, if P i then 1 else 0) = (univ.filter P).card := by
  simp

theorem pop_sum (χ : Fin n → Fin r) : ∑ c, pop χ c = n := by
  unfold pop
  simp_rw [← sum_boole_nat]
  rw [sum_comm]
  simp

theorem pop_real (χ : Fin n → Fin r) (c : Fin r) :
    (pop χ c : ℝ) = amount c (indicate χ) := by
  simp [amount,indicate,pop,sum_boole]

theorem quota_sum (hr : 0 < r) (n : ℕ) : ∑ c : Fin r, quota n c = n := by
  rw [show (∑ c : Fin r, quota n c) = ∑ c : Fin r,
    (n/r + if c.val < n%r then 1 else 0) from rfl,sum_add_distrib,sum_const,
    card_univ,Fintype.card_fin,smul_eq_mul,sum_boole_nat]
  have hc : (univ.filter fun i : Fin r => i.val < n%r).card = n%r := by
    let f : Fin (n%r) → Fin r := fun i => ⟨i.val,i.isLt.trans (Nat.mod_lt n hr)⟩
    have hf : Function.Injective f := fun _ _ h => Fin.ext (congrArg (fun x : Fin r => x.val) h)
    have h : (univ.filter fun i : Fin r => i.val < n%r) = univ.image f := by
      ext i
      simp only [mem_filter,mem_univ,true_and,mem_image]
      constructor
      · exact fun hi => ⟨⟨i.val,hi⟩,rfl⟩
      · rintro ⟨j,rfl⟩;exact j.isLt
    rw [h,card_image_of_injective _ hf,card_univ,Fintype.card_fin]
  rw [hc,Nat.div_add_mod]

theorem quota_abs (hr : 0 < r) (n : ℕ) (c : Fin r) :
    |(quota n c:ℝ) - (n:ℝ)/r| ≤ 1 := by
  have hp : (0:ℝ) < r := Nat.cast_pos.mpr hr
  have hs : (r:ℝ)*(↑(n/r):ℝ) + ↑(n%r) = n := by exact_mod_cast Nat.div_add_mod n r
  have hmod : (↑(n%r):ℝ) < r := by exact_mod_cast Nat.mod_lt n hr
  have h0 := Nat.cast_nonneg (α:=ℝ) (n%r)
  rw [abs_le,quota]
  split <;> push_cast <;> constructor <;> field_simp <;> linarith

end
end OddEquation
