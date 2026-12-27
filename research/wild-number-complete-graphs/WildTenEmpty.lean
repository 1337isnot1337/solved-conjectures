import WildTenRow
import WildTenMarked

/-!
# Four empty exterior rows

An empty row gives an exterior edge in its unused missing colour.
The row at the other endpoint must contain at least three of the
seven internal colours. Thus the seven incidences occupy at most
five rows among the nine exterior vertices.
-/

namespace WildFour.Factorization
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype V] [Fintype C]
    (F : Factorization V C) {O : Finset V}

private theorem four_empty (nv : Fintype.card V = 16) (size : O.card = 7)
    (full : F.TenFull O) {f : V} (hf : f ∉ O) (heavy : 3 ≤ (F.tenRow O f).card) :
    ∃ Z : Finset V, Z.card = 4 ∧ ∀ e ∈ Z, F.TenEmpty O e := by
  have high (e : V) (_ : e ∈ Oᶜ) :
      1 + (if e = f then 2 else 0) ≤
        (if (F.tenRow O e).card = 0 then 1 else 0) + (F.tenRow O e).card := by
    by_cases eq : e = f
    · rw [eq, ite_eq_left rfl]
      omega
    rw [ite_eq_right eq]
    split <;> omega
  have many := sum_le_sum high
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_compl, nv, size, sum_ite_eq',
    ite_eq_left (mem_compl.mpr hf), sum_add_distrib, ← card_filter, F.ten_row_sum size full] at many
  obtain ⟨Z, sub, sz⟩ := exists_subset_card_eq (show
      4 ≤ (Oᶜ.filter fun e => (F.tenRow O e).card = 0).card by omega)
  refine ⟨Z, sz, ?_⟩
  intro e he
  obtain ⟨out, zero⟩ := mem_filter.mp (sub he)
  exact (F.ten_row_empty full (mem_compl.mp out)).mp zero

/-- The extremal seven-set supplies four exterior rows using only
colours absent from the seven-set. -/
theorem ten_empty_rows (nv : Fintype.card V = 16) (nc : Fintype.card C = 15)
    (strong : F.TenStrong O) (full : F.TenFull O) :
    ∃ Z : Finset V, Z.card = 4 ∧ ∀ e ∈ Z, F.TenEmpty O e := by
  obtain ⟨e, _, _, he, _⟩ := F.ten_empty_pair nv strong.size full
  obtain ⟨f, hf, ne, zero⟩ := F.ten_empty_mate nc strong.size full he
  have heavy := F.ten_heavy nv nc strong full he hf ne zero
  exact F.four_empty nv strong.size full hf heavy

end WildFour.Factorization
