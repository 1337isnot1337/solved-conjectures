module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/DigitsRead.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66DigitsWord
public import Conjectures.Erdos66AlgebraWordCount

/-! Periodicity and exact enumeration before restricting to the outer
radix. The finite inverse is obtained from injectivity and equal sizes. -/

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Erdos66.Digit
open Plane Remote

namespace Raw

theorem value_mod (p M f x : ℕ) {j : ℕ} (hj : j < 32) :
    value p M f (x % pos p M f 32) j = value p M f x j := by
  have hd : pos p M f j * p ∣ pos p M f 32 := by
    refine ⟨f * (p*f)^(32-(j+1)), ?_⟩
    unfold pos
    calc
      _ = M * (p*f)^((j+1)+(32-(j+1))) := by rw [Nat.add_sub_of_le hj]
      _ = _ := by rw [pow_add, pow_succ]; ac_rfl
  have HH := congrArg (fun y ↦ y / pos p M f j) (Nat.mod_mod_of_dvd x hd)
  simp only [Nat.mod_mul_right_div_self] at HH
  exact (ZMod.natCast_eq_natCast_iff' _ _ p).mpr HH

theorem proj_mod (p M f x : ℕ) :
    proj p M f (x % pos p M f 32) = proj p M f x := by
  funext i
  exact Prod.ext (value_mod _ _ _ _ (by omega : 2*i.val < 32))
    (value_mod _ _ _ _ (by omega : 2*i.val+1 < 32))

end Raw

namespace Encoding

variable {m : Fin 16 → ℕ} {p : ℕ} [hp : Fact p.Prime]
variable (E : Encoding m p)

theorem q_eq : E.q = I m * E.f^33 * p^32 := by
  unfold q Raw.pos M
  rw [mul_pow, show E.f^33 = E.f^32 * E.f by rw [pow_succ]]
  ac_rfl

theorem idx_mod (x : ℕ) : E.idx (x%E.q) = E.idx x := by
  apply (idxCode m).injective
  apply Fin.ext
  rw [idx_val, idx_val]
  exact Nat.mod_mod_of_dvd x (dvd_mul_of_dvd_left (dvd_mul_right (I m) E.f) _)

theorem read_mod (x : ℕ) : E.read (x%E.q) = E.read x := by
  unfold read
  rw [idx_mod, q, Raw.proj_mod]

theorem mem_D_mod (Q x : ℕ) : x ∈ E.D Q ↔ x < Q ∧ x%E.q ∈ E.D E.q := by
  rw [mem_D, mem_D, read_mod, and_iff_right (Nat.mod_lt x E.q_pos)]

theorem reader_card :
    Fintype.card (ChartWord m (ZMod p) × (Fin 33 → Fin E.f)) = E.q := by
  rw [Fintype.card_prod, Fintype.card_prod]
  have hi : Fintype.card (Idx m) = I m :=
    (Fintype.card_congr (idxCode m)).trans (Fintype.card_fin _)
  have hc : Fintype.card (Planes (ZMod p)) = p^32 := by
    change Fintype.card (Fin 16 → ZMod p × ZMod p) = _
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, ZMod.card, ← sq, ← pow_mul]
  rw [hi, hc, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, q_eq]
  ac_rfl

def reader : Fin E.q ≃ ChartWord m (ZMod p) × (Fin 33 → Fin E.f) :=
  Equiv.ofBijective (fun x ↦ (E.read x.val, E.coins x.val)) (by
    rw [Fintype.bijective_iff_injective_and_card, E.reader_card, Fintype.card_fin]
    refine ⟨?_,rfl⟩
    intro x y he
    apply Fin.ext
    exact E.read_injective (by rw [Nat.div_eq_of_lt x.isLt, Nat.div_eq_of_lt y.isLt])
      (congrArg Prod.fst he) (congrArg Prod.snd he))

def write (w : ChartWord m (ZMod p)) (u : Fin 33 → Fin E.f) := (E.reader.symm (w,u)).val

theorem write_lt (w : ChartWord m (ZMod p)) (u : Fin 33 → Fin E.f) : E.write w u < E.q :=
  (E.reader.symm (w,u)).isLt

@[simp] theorem read_write (w : ChartWord m (ZMod p)) (u : Fin 33 → Fin E.f) :
    E.read (E.write w u) = w := congrArg Prod.fst (E.reader.apply_symm_apply (w,u))

@[simp] theorem coins_write (w : ChartWord m (ZMod p)) (u : Fin 33 → Fin E.f) :
    E.coins (E.write w u) = u := congrArg Prod.snd (E.reader.apply_symm_apply (w,u))

theorem write_read {x : ℕ} (hx : x < E.q) : E.write (E.read x) (E.coins x) = x :=
  congrArg Fin.val (E.reader.symm_apply_apply ⟨x,hx⟩)

theorem inner_card {ε : ℝ} (hA : ∀ i, (E.A i).Good ε) (hf : PrefixShift E.shifts) :
    #(E.D E.q) = I m * E.f^33 * ∏ i, (p + m i - 2) := by
  have hh : #(E.D E.q) = #(words E.A E.shifts ×ˢ (univ : Finset (Fin 33 → Fin E.f))) := by
    refine card_bij' (fun x _ ↦ (E.read x,E.coins x)) (fun w _ ↦ E.write w.1 w.2)
      ?_ ?_ ?_ ?_
    · exact fun x hx ↦ mk_mem_product (mem_words.mpr (E.mem_D.mp hx).2) (mem_univ _)
    · intro w hw
      rw [E.mem_D, E.read_write]
      exact ⟨E.write_lt _ _,mem_words.mp (mem_product.mp hw).1⟩
    · exact fun x hx ↦ E.write_read (E.mem_D.mp hx).1
    · exact fun _ _ ↦ Prod.ext (E.read_write _ _) (E.coins_write _ _)
  rw [hh, card_product, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    words_card hA hf, ZMod.card]
  exact Nat.mul_right_comm _ _ _

end Encoding
end Erdos66.Digit
