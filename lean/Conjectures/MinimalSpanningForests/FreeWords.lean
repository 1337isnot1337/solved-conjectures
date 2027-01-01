import Mathlib.GroupTheory.CoprodI

/-!
# First letters in a free product

`FP ι M` is the free product of copies of a group `M` with index set `ι`. `idx w` is the index of
the first letter of the reduced word of `w`, and `len w` is the number of letters.
-/

namespace MinimalSpanningForests

open Monoid Monoid.CoprodI

noncomputable section

open scoped Classical

/-- The free product of copies of `M` with index set `ι`. -/
abbrev FP (ι : Type*) (M : Type*) [Group M] := CoprodI fun _ : ι ↦ M

variable {ι M : Type*} [Group M]

/-- The letter `m` in the factor with index `i`. -/
def ltr (i : ι) : M →* FP ι M := CoprodI.of (M := fun _ : ι ↦ M) (i := i)

/-- The index of the first letter. -/
def idx (w : FP ι M) : Option ι := (Word.equiv w).fstIdx

/-- The number of letters. -/
def len (w : FP ι M) : ℕ := (Word.equiv w).toList.length

lemma equiv_prod (w : Word fun _ : ι ↦ M) : Word.equiv w.prod = w := Word.equiv.apply_symm_apply w

@[simp] lemma idx_one : idx (1 : FP ι M) = none := by
  have := equiv_prod (ι := ι) (M := M) Word.empty
  rw [Word.prod_empty] at this
  rw [idx, this]; rfl

private lemma equiv_cons {i : ι} {m : M} (hm : m ≠ 1) {w : FP ι M}
    (h : (Word.equiv w).fstIdx ≠ some i) :
    Word.equiv (ltr i m * w) = Word.cons (M := fun _ : ι ↦ M) m (Word.equiv w) h hm := by
  rw [← equiv_prod (Word.cons (M := fun _ : ι ↦ M) m (Word.equiv w) h hm), Word.prod_cons]
  congr 2
  exact (Word.equiv.symm_apply_apply w).symm

lemma idx_cons {i : ι} {m : M} (hm : m ≠ 1) {w : FP ι M} (h : idx w ≠ some i) :
    idx (ltr i m * w) = some i := by
  have h' : (Word.equiv w).fstIdx ≠ some i := h
  rw [idx, equiv_cons hm h', Word.fstIdx_cons]

lemma len_cons {i : ι} {m : M} (hm : m ≠ 1) {w : FP ι M} (h : idx w ≠ some i) :
    len (ltr i m * w) = len w + 1 := by
  have h' : (Word.equiv w).fstIdx ≠ some i := h
  rw [len, equiv_cons hm h']; rfl

lemma idx_ltr {i : ι} {m : M} (hm : m ≠ 1) : idx (ltr i m) = some i := by
  have := idx_cons (i := i) hm (w := 1) (by simp)
  rwa [mul_one] at this

/-- Induction on reduced words. -/
lemma fp_induction {P : FP ι M → Prop} (h1 : P 1)
    (h2 : ∀ (i : ι) (m : M) (w : FP ι M), m ≠ 1 → idx w ≠ some i → P w → P (ltr i m * w))
    (w : FP ι M) : P w := by
  have key : ∀ w : Word fun _ : ι ↦ M, P w.prod := by
    intro w
    induction w using Word.consRecOn with
    | empty => rw [Word.prod_empty]; exact h1
    | cons i m w h3 h4 ih =>
      rw [Word.prod_cons]
      exact h2 i m _ h4 (by rw [idx, equiv_prod]; exact h3) ih
  have := key (Word.equiv w)
  rwa [show (Word.equiv w).prod = w from Word.equiv.symm_apply_apply w] at this

lemma fp_cases (w : FP ι M) :
    w = 1 ∨ ∃ (i : ι) (m : M) (w' : FP ι M), m ≠ 1 ∧ idx w' ≠ some i ∧ w = ltr i m * w' := by
  induction w using fp_induction with
  | h1 => exact Or.inl rfl
  | h2 i m w h3 h4 _ => exact Or.inr ⟨i, m, w, h3, h4, rfl⟩

lemma idx_eq_none {w : FP ι M} : idx w = none ↔ w = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, idx_one]⟩
  rcases fp_cases w with h1 | ⟨i, m, w', h1, h2, rfl⟩
  · exact h1
  · rw [idx_cons h1 h2] at h; cases h

lemma ltr_eq_one {i : ι} {m : M} : ltr i m = 1 ↔ m = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, map_one]⟩
  by_contra hm
  have := idx_ltr (i := i) hm
  rw [h, idx_one] at this; cases this

/-- Multiplication by a letter on the right does not change the first letter's index, unless one of
the words is empty. -/
lemma idx_mul_ltr {w : FP ι M} {i : ι} {m : M} (h1 : w ≠ 1) (h2 : w * ltr i m ≠ 1) :
    idx (w * ltr i m) = idx w := by
  induction w using fp_induction with
  | h1 => exact (h1 rfl).elim
  | h2 j n w hn hj ih =>
    rw [idx_cons hn hj]
    by_cases hw : w = 1
    · subst hw
      rw [mul_one] at h2 ⊢
      by_cases hij : j = i
      · subst hij
        rw [← map_mul] at h2 ⊢
        exact idx_ltr (mt ltr_eq_one.2 h2)
      · by_cases hm : m = 1
        · rw [hm, map_one, mul_one, idx_ltr hn]
        · exact idx_cons hn (by rw [idx_ltr hm]; exact fun e ↦ hij (Option.some.inj e).symm)
    · rw [mul_assoc]
      by_cases hw' : w * ltr i m = 1
      · rw [hw', mul_one, idx_ltr hn]
      · exact idx_cons hn (by rw [ih hw hw']; exact hj)

/-- If the product of two words begins without cancellation, then it starts like the first one. -/
lemma idx_mul {u v : FP ι M} (h1 : u ≠ 1) (h2 : idx u⁻¹ ≠ idx v) : idx (u * v) = idx u := by
  induction u using fp_induction with
  | h1 => exact (h1 rfl).elim
  | h2 i m u hm hi ih =>
    rw [idx_cons hm hi, mul_assoc]
    have hinv : idx (ltr i m)⁻¹ = some i := by
      rw [← map_inv]; exact idx_ltr (inv_ne_one.2 hm)
    by_cases hu : u = 1
    · subst hu
      rw [mul_one, hinv] at h2
      rw [one_mul]
      exact idx_cons hm h2.symm
    · refine idx_cons hm ?_
      rw [ih hu ?_]
      · exact hi
      · intro e
        refine h2 ?_
        rw [← e, mul_inv_rev, ← map_inv]
        refine idx_mul_ltr (inv_ne_one.2 hu) ?_
        rw [map_inv, ← mul_inv_rev]
        exact inv_ne_one.2 h1

/-- The automorphism that permutes the factors. -/
def relabel (f : ι → ι) : FP ι M →* FP ι M := CoprodI.lift fun i ↦ ltr (f i)

lemma relabel_ltr (f : ι → ι) (i : ι) (m : M) : relabel f (ltr i m) = ltr (f i) m :=
  CoprodI.lift_of _ _

lemma relabel_idx_len {f : ι → ι} (hf : Function.Injective f) (w : FP ι M) :
    idx (relabel f w) = (idx w).map f ∧ len (relabel f w) = len w := by
  induction w using fp_induction with
  | h1 => simp
  | h2 i m w hm hi ih =>
    have : idx (relabel f w) ≠ some (f i) := by
      rw [ih.1]
      intro e
      obtain ⟨j, hj, hj'⟩ := Option.map_eq_some_iff.1 e
      exact hi (by rw [hj, hf hj'])
    rw [map_mul, relabel_ltr, idx_cons hm this, len_cons hm this, idx_cons hm hi, len_cons hm hi,
      ih.2]
    exact ⟨rfl, rfl⟩

lemma relabel_comp (f g : ι → ι) (w : FP ι M) :
    relabel f (relabel g w) = relabel (f ∘ g) w := by
  have : (relabel f).comp (relabel g) = relabel (M := M) (f ∘ g) :=
    CoprodI.ext_hom _ _ fun i ↦ MonoidHom.ext fun m ↦ by
      change relabel f (relabel g (ltr i m)) = relabel (f ∘ g) (ltr i m)
      rw [relabel_ltr, relabel_ltr, relabel_ltr]; rfl
  exact DFunLike.congr_fun this w

lemma relabel_id (w : FP ι M) : relabel id w = w := by
  have : relabel (M := M) (id : ι → ι) = MonoidHom.id _ :=
    CoprodI.ext_hom _ _ fun i ↦ MonoidHom.ext fun m ↦ relabel_ltr id i m
  exact DFunLike.congr_fun this w

end

end MinimalSpanningForests
