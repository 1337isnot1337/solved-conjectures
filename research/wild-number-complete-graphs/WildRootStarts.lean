import WildRootSurplus
import WildRootCount
import WildRootFees

/-! # From rainbow five-sets to starts of score at most 46

The transfer inequality on individual productive cores is left as a
hypothesis. A start is counted only once even if several splits work.
-/

namespace WildFour.Factorization.Rooted
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype V] [Fintype C]
  (F : Factorization V C) (z : V)

/-- Two triples partition the six ordinary points. Neither with the
root supports a double. The score counts doubles through the root
and doubles with exactly two points in each triple. -/
def GoodSplit (T : Finset V) : Prop :=
  ∃ A B : Finset V, A.card = 3 ∧ B.card = 3 ∧ Disjoint A B ∧ T.erase z = A ∪ B ∧
    (F.doubles (insert z A)).card = 0 ∧ (F.doubles (insert z B)).card = 0 ∧
    36 + (rootedD F z T).card +
      3 * ((F.doubles T).filter fun c =>
        ((F.ends T c) ∩ A).card = 2 ∧ ((F.ends T c) ∩ B).card = 2).card ≤ 46

noncomputable def qualifying : Finset (Finset V) := by
  classical
  exact ((univ : Finset V).powersetCard 7).filter fun T =>
    z ∈ T ∧ F.NoTriple T ∧ GoodSplit F z T

noncomputable def starts : Finset (Finset V) :=
  (qualifying F z).image fun T => T.erase z

private theorem valid {T : Finset V} (h : T ∈ qualifying F z) :
    T.card = 7 ∧ z ∈ T ∧ F.NoTriple T := by
  classical
  rw [qualifying, mem_filter, mem_powersetCard] at h
  exact ⟨h.1.2, h.2.1, h.2.2.1⟩

private theorem distinct : (starts F z).card = (qualifying F z).card := by
  unfold starts
  apply card_image_of_injOn
  intro S hs T ht eq
  have es := insert_erase (valid F z hs).2.1
  have et := insert_erase (valid F z ht).2.1
  exact es.symm.trans ((congrArg (insert z) eq).trans et)

private theorem send (pay : Finset V → V → ℕ) {U : Finset V} (root : z ∈ U) :
    (∑ x ∈ univ \ U, if insert x U ∈ qualifying F z then pay (insert x U) x else 0) =
      ∑ x ∈ univ \ U, if insert x U ∈ qualifying F z then
        ∑ y ∈ (insert x U).erase z, if (insert x U).erase y = U then pay (insert x U) y else 0
        else 0 := by
  apply sum_congr rfl
  intro x hx
  have out := (mem_sdiff.mp hx).2
  split
  · have ne : x ≠ z := fun e => out (e.symm ▸ root)
    rw [sum_eq_single_of_mem x (mem_erase.mpr ⟨ne, mem_insert_self ..⟩)]
    · rw [erase_insert out, ite_eq_left rfl]
    · intro y _ yx
      apply ite_eq_right
      intro h
      exact out (h ▸ mem_erase.mpr ⟨yx.symm,mem_insert_self ..⟩)
  · rfl

private noncomputable def paid (T U : Finset V) : ℕ :=
  if T ∈ qualifying F z then
    ∑ y ∈ T.erase z, if T.erase y = U then fee F z T y else 0
  else 0

private theorem received (nc : Fintype.card C = 15) :
    (∑ T ∈ (univ : Finset V).powersetCard 7, ∑ U ∈ T.powersetCard 6, paid F z T U) ≤
      14 * (starts F z).card := by
  have subset : qualifying F z ⊆ (univ : Finset V).powersetCard 7 :=
    fun T ht => mem_powersetCard.mpr ⟨subset_univ _, (valid F z ht).1⟩
  have eq : 14 * (qualifying F z).card = ∑ _ ∈ qualifying F z, 14 := by simp [mul_comm]
  rw [distinct, eq, ← sum_subset subset]
  · refine sum_le_sum fun T ht => ?_
    obtain ⟨seven, root, nt⟩ := valid F z ht
    simp only [paid, ite_eq_left ht]
    rw [sum_comm]
    refine le_trans ?_ (fee_cap F z nc seven root nt)
    refine sum_le_sum fun y hy => ?_
    rw [sum_ite_eq]
    split <;> omega
  · intro T _ out
    simp [paid, out]

include F z in
private theorem colours (nv : Fintype.card V = 16) : Fintype.card C = 15 := by
  have eq : (univ : Finset C).card = (pool z).card := by
    refine card_bij (fun c _ => F.mate c z) ?_ ?_ ?_
    · exact fun c _ => mem_erase.mpr ⟨F.ne _ _,mem_univ _⟩
    · exact fun _ _ _ _ e => F.colour_mate_inj z e
    intro x hx
    exact ⟨F.colour z x,mem_univ _,(F.edge _ _ _ (mem_erase.mp hx).1.symm).mp rfl⟩
  rwa [card_univ, pool_size z nv] at eq

/-- The local extension inequality is assumed only for productive
cores. It is the remaining input from the written extension tests. -/
theorem starts_of_transfer (nv : Fintype.card V = 16)
    (transfer : ∀ U : Finset V, U.card = 6 → z ∈ U → F.NoTriple U →
      (F.doubles U).card ≤ 2 → surplus F z U ≤
        ∑ x ∈ univ \ U, if insert x U ∈ qualifying F z then fee F z (insert x U) x else 0) :
    16 ≤ (starts F z).card := by
  have input := surplus_total F z nv
  have many := rainbow_through F z nv
  have cap := received F z (colours F z nv)
  rw [face_sum (S := univ) 6 (paid F z)] at cap
  have bound : (∑ U ∈ (univ : Finset V).powersetCard 6, surplus F z U) ≤
      14 * (starts F z).card := by
    refine le_trans (sum_le_sum ?_) cap
    intro U hu
    by_cases pos : 0 < surplus F z U
    · obtain ⟨root, nt, few⟩ := surplus_pos F z hu pos
      have step := transfer U (mem_powersetCard.mp hu).2 root nt few
      rw [send F z (fee F z) root] at step
      exact step
    exact le_trans (Nat.le_of_not_gt pos) (Nat.zero_le _)
  omega

end WildFour.Factorization.Rooted
