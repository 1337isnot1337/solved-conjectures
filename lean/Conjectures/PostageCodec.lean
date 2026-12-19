import Conjectures.PostageBoard

namespace Postage.Lift
open Finset
noncomputable section

variable {h p q s k D H : ℕ} {V E : Type} [Fintype E] [DecidableEq E]
  {G : Board h V E} {a : E} {e : Fin h → V} {o : Fin h}

theorem encode (hq : 0 < q) (hk : k < q^h) :
    ∃ x : Fin h → ℕ, (∀ i, x i < q) ∧ ∑ i, q^i.val * x i = k := by
  induction h generalizing k with
  | zero =>
    refine ⟨Fin.elim0,fun i => i.elim0,?_⟩
    simp at hk
    simp [hk]
  | succ h ih =>
    have hb : k / q < q^h := by rwa [Nat.div_lt_iff_lt_mul hq,← pow_succ]
    obtain ⟨x,hx,he⟩ := ih hb
    refine ⟨Fin.cons (k%q) x,?_,?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using Nat.mod_lt k hq
      simpa using hx j
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero,pow_zero,Fin.cons_zero,one_mul,Fin.val_succ,Fin.cons_succ,
      pow_succ',mul_assoc,← mul_sum,he,Nat.mod_add_div]

theorem decode_slot (hq : 0 < q) (hk : k < (s*q)^h) :
    ∃ (l : ℕ) (x : Fin h → ℕ), l < s^h ∧ (∀ i, x i < q) ∧
      l*q^h + ∑ i, q^i.val * x i = k := by
  have ht := pow_pos hq h
  obtain ⟨x,hx,he⟩ := encode hq (Nat.mod_lt k ht)
  exact ⟨k/q^h,x,(Nat.div_lt_iff_lt_mul ht).mpr (by rwa [← mul_pow]),hx,
    by rw [he,Nat.div_add_mod' k]⟩

theorem digit_small {i : Fin h} (hq : 0 < q) (hk : k < q) :
    q^i.val * k < q^h :=
  calc
    _ < q^i.val * q := Nat.mul_lt_mul_of_pos_left hk (pow_pos hq _)
    _ = q^(i.val+1) := (pow_succ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right hq i.isLt

end
end Postage.Lift
