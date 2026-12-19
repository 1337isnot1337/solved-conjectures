import Conjectures.LassalleStackCounts
import Conjectures.LassalleStackSorting
import Mathlib.Data.List.FinRange
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The West stack and permutation conventions agree

The local algorithm pops while the next letter is no smaller. On
permutation input there are no ties, so this is exactly the strict
prefix rule in the list-count proof. The encoding adds one to every
letter. It is a bijection, including for the preimage count.
-/

namespace LassalleRefinement

open LassalleCombBridge Finset
open scoped Classical

variable {n : ℕ}

private def encode (π : Equiv.Perm (Fin n)) : List ℕ := (permWord π).map Nat.succ

private lemma nodup_permWord (π : Equiv.Perm (Fin n)) : (permWord π).Nodup :=
  List.nodup_ofFn.mpr (fun _ _ h => π.injective (Fin.ext h))

private lemma encode_inj : Function.Injective (encode (n := n)) := by
  intro π τ e
  have eq : permWord π = permWord τ := List.map_injective_iff.mpr Nat.succ_injective e
  unfold permWord at eq
  have h := List.ofFn_injective eq
  exact Equiv.ext (fun i => Fin.ext (congrFun h i))

private lemma encode_mem (π : Equiv.Perm (Fin n)) : encode π ∈ perms n := by
  apply List.mem_permutations.mpr
  unfold encode
  rw [List.perm_ext_iff_of_nodup ((nodup_permWord π).map Nat.succ_injective) List.nodup_range']
  intro a
  simp only [permWord, List.mem_map, List.mem_ofFn, List.mem_range', one_mul]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨(π i).val, (π i).isLt, by omega⟩
  · rintro ⟨j, hj, rfl⟩
    let i : Fin n := ⟨j, hj⟩
    exact ⟨j, ⟨π.symm i, by rw [π.apply_symm_apply]⟩, by omega⟩

private lemma encode_surj (l : List ℕ) (hl : l ∈ perms n) :
    ∃ π : Equiv.Perm (Fin n), encode π = l := by
  let f : Equiv.Perm (Fin n) → ↥(perms n).toFinset :=
    fun π => ⟨encode π, List.mem_toFinset.mpr (encode_mem π)⟩
  have bij : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun _ _ h => encode_inj (congrArg Subtype.val h), ?_⟩
    have hd : (perms n).Nodup := List.nodup_permutations _ List.nodup_range'
    rw [Fintype.card_coe, List.toFinset_card_of_nodup hd]
    simp [perms, Fintype.card_perm, List.length_permutations]
  obtain ⟨π, hπ⟩ := bij.2 ⟨l, List.mem_toFinset.mpr hl⟩
  exact ⟨π, congrArg Subtype.val hπ⟩

private theorem count (P : List ℕ → Prop) [DecidablePred P] :
    Nat.card {π : Equiv.Perm (Fin n) // P (encode π)} = ((perms n).filter P).length := by
  have hd : (perms n).Nodup := List.nodup_permutations _ List.nodup_range'
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← List.toFinset_card_of_nodup (hd.filter _)]
  apply Finset.card_bij (fun π _ => encode π)
  · intro π h
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨encode_mem π, decide_eq_true (mem_filter.mp h).2⟩)
  · exact fun _ _ _ _ => encode_inj.eq_iff.mp
  · intro l hl
    obtain ⟨hp, hP⟩ := List.mem_filter.mp (List.mem_toFinset.mp hl)
    obtain ⟨π, rfl⟩ := encode_surj l hp
    exact ⟨π, mem_filter.mpr ⟨mem_univ _, of_decide_eq_true hP⟩, rfl⟩

private theorem sort_map (xs s o : List ℕ) (hd : xs.Nodup)
    (dis : ∀ y ∈ s, y ∉ xs) :
    (stackLoop xs s o).map Nat.succ =
      o.reverse.map Nat.succ ++ stackSort (xs.map Nat.succ) (s.map Nat.succ) := by
  induction xs generalizing s o with
  | nil => simp [stackLoop, stackSort]
  | cons x xs ih =>
    obtain ⟨hx, nd⟩ := List.nodup_cons.mp hd
    have transfer (l : List ℕ) (h : ∀ y ∈ l, y ∉ x :: xs) : ∀ y ∈ x :: l, y ∉ xs := by
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hx
      · exact fun a => h _ hy (List.mem_cons_of_mem _ a)
    induction s generalizing o with
    | nil =>
      simpa [stackLoop, stackPush, stackSort] using ih [x] o nd (transfer [] dis)
    | cons y ys is =>
      have ne : x ≠ y := fun e => dis y List.mem_cons_self (e ▸ List.mem_cons_self)
      by_cases lt : x < y
      · have h : ¬ y < x := not_lt.mpr lt.le
        simpa [stackLoop, stackPush, stackSort, lt, h, List.takeWhile, List.dropWhile] using
          ih (x :: y :: ys) o nd (transfer _ dis)
      · have h : y < x := lt_of_le_of_ne (le_of_not_gt lt) ne.symm
        simpa [stackLoop, stackPush, stackSort, lt, h, List.takeWhile, List.dropWhile,
          List.append_assoc] using is (y :: o) (fun a ha => dis _ (List.mem_cons_of_mem _ ha))

private theorem preimage (π τ : Equiv.Perm (Fin n)) :
    stackSort (encode τ) [] = encode π ↔ westStackSort (permWord τ) = permWord π := by
  have eq := sort_map (permWord τ) [] [] (nodup_permWord τ) (by simp)
  simp only [List.reverse_nil, List.map_nil, List.nil_append] at eq
  unfold encode westStackSort
  rw [← eq]
  exact (List.map_injective_iff.mpr Nat.succ_injective).eq_iff

private theorem unique_iff (π : Equiv.Perm (Fin n)) : UniquelySorted π ↔
    ((perms n).filter (fun σ => stackSort σ [] = encode π)).length = 1 := by
  rw [← count (n := n) (fun σ => stackSort σ [] = encode π), Nat.card_eq_one_iff_exists]
  constructor
  · rintro ⟨τ, ht, h⟩
    exact ⟨⟨τ, (preimage _ _).mpr ht⟩, fun s => Subtype.ext (h _ ((preimage _ _).mp s.2))⟩
  · rintro ⟨τ, h⟩
    exact ⟨τ.val, (preimage _ _).mp τ.property,
      fun s hs => congrArg Subtype.val (h ⟨s, (preimage _ _).mpr hs⟩)⟩

theorem refinement_eq_combA (k a : ℕ) : refinement k a = combA k (a + 1) := by
  let P := fun π : List ℕ => π.head? = some (a+1) ∧
    ((perms (2*k+1)).filter (fun σ => stackSort σ [] = π)).length = 1
  have e (π : Equiv.Perm (Fin (2*k+1))) : (UniquelySorted π ∧ (π 0).val = a) ↔ P (encode π) := by
    have head : (encode π).head? = some ((π 0).val+1) := by
      simp [encode, permWord, List.ofFn_succ]
    simp [P, head, unique_iff, and_comm]
  unfold refinement combA
  rw [← count (n := 2*k+1) P]
  exact Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl _) e)

end LassalleRefinement
