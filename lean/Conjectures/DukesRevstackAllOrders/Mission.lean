import Conjectures.DukesRevstackEnumeration
import Mathlib.Data.List.FinRange
import Mathlib.Data.Fintype.Perm
import Mathlib.Basic.Real.Basic

/-! The definitions of the Prove2Me statement of Dukes's conjecture, restated
verbatim, and their agreement with the definitions of the `DukesRevstack` modules.

The Prove2Me sorting map takes a fuel argument and splits a word with
`takeWhile` and `dropWhile`; its descent polynomial sums over `Equiv.Perm (Fin n)`
instead of over permuted lists. -/

open scoped BigOperators

namespace DukesRevstackAllOrders.Mission

/-- The revstack map with a fuel argument. -/
def revstack : ℕ → List ℕ → List ℕ
  | 0, w => w
  | _k+1, [] => []
  | k+1, x::xs =>
    let w := x::xs
    let maximum := xs.foldl max x
    let left := w.takeWhile (· ≠ maximum)
    let right := (w.dropWhile (· ≠ maximum)).drop 1
    revstack k right ++ revstack k left ++ [maximum]

/-- The number of descents of a word. -/
def descents (w : List ℕ) : ℕ := (w.zip w.tail).countP (fun (x,y) => x>y)

/-- The descent polynomial of the permutations sorted by `n - 2` revstack passes. -/
noncomputable def revPoly (n : ℕ) : Polynomial ℝ := by
  classical
  exact ∑ π : Equiv.Perm (Fin n),
    let w := List.ofFn (fun i => (π i).val)
    if ((revstack n)^[n-2]) w=List.range n then Polynomial.X^(1+descents w) else 0

theorem takeWhile_ne (m : ℕ) (w : List ℕ) :
    w.takeWhile (· ≠ m) = w.take (w.idxOf m) := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    by_cases h : x = m
    · subst h; simp
    · rw [List.takeWhile_cons_of_pos (by simpa using h), List.idxOf_cons_ne _ h, ih]
      rfl

theorem dropWhile_ne (m : ℕ) (w : List ℕ) :
    w.dropWhile (· ≠ m) = w.drop (w.idxOf m) := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    by_cases h : x = m
    · subst h; simp
    · rw [List.dropWhile_cons_of_pos (by simpa using h), List.idxOf_cons_ne _ h, ih]
      rfl

/-- With enough fuel the map is the revstack map of `DukesRevstack`. -/
theorem revstack_eq (k : ℕ) (w : List ℕ) (h : w.length ≤ k) :
    revstack k w = DukesRevstack.revstack w := by
  induction k generalizing w with
  | zero =>
    have : w = [] := List.length_eq_zero_iff.mp (by omega)
    subst this
    rfl
  | succ k ih =>
    cases w with
    | nil => rfl
    | cons x xs =>
      have hm : (x :: xs).max? = some (xs.foldl max x) := rfl
      have hi := List.idxOf_lt_length_of_mem (List.max?_mem hm)
      rw [DukesRevstack.revstack_at_max hm]
      unfold revstack
      dsimp only
      rw [takeWhile_ne, dropWhile_ne, List.drop_drop, ih, ih]
      · rw [List.length_take]; omega
      · rw [List.length_drop]; omega

theorem iterate_revstack_eq (n t : ℕ) (w : List ℕ) (h : w.length = n) :
    ((revstack n)^[t]) w = (DukesRevstack.revstack^[t]) w := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact revstack_eq n _ (((DukesRevstack.iterate_revstack_perm w t).length_eq.trans h).le)

theorem descents_eq (w : List ℕ) : descents w = DukesRevstack.wordDescents w := rfl

/-- The word of a permutation. -/
def word {n : ℕ} (π : Equiv.Perm (Fin n)) : List ℕ := List.ofFn fun i => (π i).val

theorem word_injective (n : ℕ) : Function.Injective (word (n := n)) := by
  intro π σ h
  ext i
  exact congrFun (List.ofFn_injective h) i

theorem word_perm {n : ℕ} (π : Equiv.Perm (Fin n)) : (word π).Perm (List.range n) := by
  have h := Equiv.Perm.ofFn_comp_perm π (fun i : Fin n => i.val)
  have h2 : List.ofFn (fun i : Fin n => i.val) = List.range n := by
    apply List.ext_getElem <;> simp
  rw [h2] at h
  exact h

theorem image_word (n : ℕ) :
    Finset.univ.image (word (n := n)) = (List.range n).permutations.toFinset := by
  apply Finset.eq_of_subset_of_card_le
  · intro w hw
    obtain ⟨π, _, rfl⟩ := Finset.mem_image.mp hw
    exact List.mem_toFinset.mpr (List.mem_permutations.mpr (word_perm π))
  · rw [Finset.card_image_of_injective _ (word_injective n), Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin, List.toFinset_card_of_nodup (List.nodup_permutations _ List.nodup_range),
      List.length_permutations, List.length_range]

/-- The two descent polynomials agree for every `n`. -/
theorem revPoly_eq (n : ℕ) :
    revPoly n = DukesRevstack.revstackDescentPolynomial (R := ℝ) n (n - 2) := by
  classical
  unfold DukesRevstack.revstackDescentPolynomial
  rw [DukesRevstack.sum_list_map_eq_finset _ _
    ((List.nodup_permutations _ List.nodup_range).filter _), List.toFinset_filter, ← image_word,
    Finset.sum_filter, Finset.sum_image (word_injective n).injOn]
  unfold revPoly
  refine Finset.sum_congr rfl fun π _ => ?_
  change (if ((revstack n)^[n - 2]) (word π) = List.range n then _ else _) = _
  rw [iterate_revstack_eq n _ (word π) (by simp [word])]
  simp only [DukesRevstack.isRevstackSortable, beq_iff_eq]
  rfl

end DukesRevstackAllOrders.Mission
