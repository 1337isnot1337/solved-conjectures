import Conjectures.SaxtonDelete
import Conjectures.SaxtonFixColumn
import Conjectures.SaxtonSplit

namespace Saxton
open Finset
noncomputable section

variable {I J K : Type} [DecidableEq I] [DecidableEq J] [Field K]
  {R S : Finset I} {B D : Finset J} {a : I → ℕ} {c : I → J → K}

variable [CharZero K] {i : I} {p : J}
omit [CharZero K] [DecidableEq I] [DecidableEq J] in
theorem meets : p ∈ hits c D {i} ↔ p ∈ D ∧ c i p ≠ 0 := by simp [in_hits]

theorem wide_delete (hi : i ∈ R) (hn : ¬ Survives c ones R D)
    (hw : 2 * (R.erase i).card < (hits c D {i}).card) :
    ¬ Survives c ones (R.erase i) D := by
  rintro ⟨B,hB,hc,hv⟩
  apply hv
  exact (missing_zeros hi hn).vanish (hits_sub _ _ _) hw (fun _ h => (meets.mp h).2) hB
    (by simpa [budget,ones] using hc)

theorem wide_fix (hi : i ∈ R) (hn : ¬ Survives c ones R D)
    (hw : 2 * ((R.erase i).card - 1) < (hits c D {i}).card)
    (hp : p ∈ D) (hz : c i p = 0)
    (hB : B ⊆ D) (hc : B.card = (R.erase i).card) (hb : p ∈ B) :
    weight c ones (R.erase i) B = 0 := by
  have he := card_pos.mpr ⟨p,hb⟩
  have ht := missing_zeros hi hn
  have hk : (R.erase i).card = (R.erase i).card - 1 + 1 := by omega
  conv at ht => arg 2;rw [hk]
  exact ht.force hp hz (hits_sub _ _ _) (fun _ h => (meets.mp h).2) hw hB (hc.trans hk) hb

omit [CharZero K] in
theorem small_delete (h : Expands c ones R D) (hi : i ∈ R)
    (hw : (hits c D {i}).card ≤ 2) :
    Expands c ones (R \ {i}) (D \ hits c D {i}) := by
  intro T ht hn
  have hu : Disjoint ({i} : Finset I) T :=
    disjoint_left.mpr fun _ hj hk => (mem_sdiff.mp (ht hk)).2 hj
  have hh := h ({i} ∪ T) (union_subset (singleton_subset_iff.mpr hi) (ht.trans sdiff_subset))
    (hn.mono subset_union_right)
  rw [budget_sum _ hu,card_union_of_disjoint hu,split_support] at hh
  have hc := card_union_le (hits c D {i}) (hits c (D \ hits c D {i}) T)
  simp only [budget,ones,sum_singleton,card_singleton] at hh ⊢
  omega
end
end Saxton
