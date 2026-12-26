import Definitions.Def_Prove2MeBinaryCyclicCode
import Mathlib.Algebra.Module.Submodule.Pointwise
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Combinatorics.Colex
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Separable
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Tactic


set_option linter.unusedSectionVars false

namespace BinarySidonSpaces

open Finset

/-! ## Binary digits as finsets -/

/-- The set of binary digit positions of `n`. -/
def bits (n : ℕ) : Finset ℕ := n.bitIndices.toFinset

/-- The number with binary digit set `T`. -/
def bs (T : Finset ℕ) : ℕ := ∑ i ∈ T, 2 ^ i

@[simp] lemma bits_bs (T : Finset ℕ) : bits (bs T) = T :=
  Finset.toFinset_bitIndices_sum_two_pow T

@[simp] lemma bs_bits (n : ℕ) : bs (bits n) = n :=
  Finset.sum_toFinset_bitIndices_two_pow n

lemma bs_injective : Function.Injective bs := by
  intro S T h
  rw [← bits_bs S, ← bits_bs T, h]

lemma bs_range (k : ℕ) : bs (range k) = 2 ^ k - 1 := by
  unfold bs
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih, pow_succ]
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega

lemma bs_union {S T : Finset ℕ} (h : Disjoint S T) : bs (S ∪ T) = bs S + bs T := by
  unfold bs; rw [sum_union h]

lemma bs_singleton (i : ℕ) : bs {i} = 2 ^ i := by simp [bs]

lemma bs_lt_of_subset_range {S : Finset ℕ} {k : ℕ} (h : S ⊆ range k) : bs S < 2 ^ k := by
  have h1 : bs S ≤ bs (range k) := by
    unfold bs; exact sum_le_sum_of_subset h
  rw [bs_range] at h1
  have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  omega

lemma bits_subset_range {n k : ℕ} (h : n < 2 ^ k) : bits n ⊆ range k := by
  intro i hi
  have : 2 ^ i ≤ n := Nat.two_pow_le_of_mem_bitIndices (by simpa [bits] using hi)
  rw [mem_range]
  by_contra hc
  have : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- Binary weight. -/
def wt (n : ℕ) : ℕ := (bits n).card

lemma wt_compl {n m : ℕ} (h : n < 2 ^ m) : wt (2 ^ m - 1 - n) = m - wt n := by
  have hs := bits_subset_range h
  have hb : bs (range m \ bits n) = 2 ^ m - 1 - n := by
    have := bs_union (S := range m \ bits n) (T := bits n) sdiff_disjoint
    rw [sdiff_union_of_subset hs, bs_range, bs_bits] at this
    omega
  unfold wt
  rw [← hb, bits_bs, card_sdiff_of_subset hs, card_range]

lemma wt_lt_of_lt {n k : ℕ} (h : n < 2 ^ k - 1) : wt n < k := by
  have hs := bits_subset_range (n := n) (k := k) (by omega)
  have hle : wt n ≤ k := by
    unfold wt; simpa using card_le_card hs
  rcases lt_or_eq_of_le hle with h' | h'
  · exact h'
  · exfalso
    have : bits n = range k := eq_of_subset_of_card_le hs (by simp [wt] at h'; simp [h'])
    have := congrArg bs this
    rw [bs_bits, bs_range] at this
    omega

/-- A subset of `range k` of size `k - 1` misses exactly one element. -/
lemma eq_erase_of_card {S : Finset ℕ} {k : ℕ} (hS : S ⊆ range k) (hc : S.card + 1 = k) :
    ∃ i < k, S = (range k).erase i := by
  have hd : (range k \ S).card = 1 := by
    rw [card_sdiff_of_subset hS, card_range]; omega
  obtain ⟨i, hi⟩ := card_eq_one.1 hd
  have hik : i ∈ range k \ S := by rw [hi]; simp
  rw [mem_sdiff] at hik
  refine ⟨i, by simpa using hik.1, ?_⟩
  ext x
  constructor
  · intro hx
    rw [mem_erase]
    exact ⟨fun h => hik.2 (h ▸ hx), hS hx⟩
  · intro hx
    rw [mem_erase] at hx
    by_contra hxS
    have : x ∈ range k \ S := mem_sdiff.2 ⟨hx.2, hxS⟩
    rw [hi, mem_singleton] at this
    exact hx.1 this

lemma bs_erase_range {i k : ℕ} (hi : i < k) : bs ((range k).erase i) = 2 ^ k - 1 - 2 ^ i := by
  have := bs_union (S := (range k).erase i) (T := {i}) (by simp)
  rw [Finset.erase_union_eq i _ (by simpa using hi), bs_range, bs_singleton] at this
  have h2 : 2 ^ i < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) hi
  generalize 2 ^ i = B at *
  generalize 2 ^ k = A at *
  omega

lemma bs_card_split (S : Finset ℕ) (k : ℕ) :
    bs S = bs (S.filter (· < k)) + bs (S.filter (fun x => ¬ x < k)) ∧
    S.card = (S.filter (· < k)).card + (S.filter (fun x => ¬ x < k)).card := by
  constructor
  · rw [← bs_union (disjoint_filter_filter_not _ _ _), filter_union_filter_not_eq]
  · rw [← card_union_of_disjoint (disjoint_filter_filter_not _ _ _), filter_union_filter_not_eq]

lemma filter_lt_subset (S : Finset ℕ) (k : ℕ) : S.filter (· < k) ⊆ range k := by
  intro x hx; simp only [mem_filter] at hx; simpa using hx.2

/-- Numbers up to `3·2^k - 2` with binary weight `k`. -/
lemma wt_eq_enum {k n : ℕ} (hn : n + 2 ≤ 3 * 2 ^ k) (hw : wt n = k) :
    n = 2 ^ k - 1 ∨ (∃ i < k, n = 2 ^ k + (2 ^ k - 1 - 2 ^ i)) ∨
      (∃ i < k, n = 2 * 2 ^ k + (2 ^ k - 1 - 2 ^ i)) := by
  set S := bits n with hSdef
  have hn4 : n < 2 ^ (k + 2) := by rw [pow_add]; omega
  have hsub : S ⊆ range (k + 2) := bits_subset_range hn4
  obtain ⟨hb, hc⟩ := bs_card_split S k
  rw [bs_bits] at hb
  have hw' : S.card = k := hw
  set S0 := S.filter (· < k)
  have hS0 : S0 ⊆ range k := filter_lt_subset S k
  have hS0c : S0.card ≤ k := by simpa using card_le_card hS0
  have hq : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  by_cases hk : k ∈ S <;> by_cases hk1 : k + 1 ∈ S
  · -- both: too large
    exfalso
    have : {k, k + 1} ⊆ S.filter (fun x => ¬ x < k) := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact mem_filter.2 ⟨hk, by omega⟩
      · exact mem_filter.2 ⟨hk1, by omega⟩
    have h2 : bs {k, k + 1} ≤ bs (S.filter (fun x => ¬ x < k)) := by
      unfold bs; exact sum_le_sum_of_subset this
    have h3 : bs {k, k + 1} = 2 ^ k + 2 ^ (k + 1) := by simp [bs]
    rw [h3, pow_succ] at h2
    omega
  · have hT : S.filter (fun x => ¬ x < k) = {k} := by
      ext x; simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨hx, hxk⟩
        have := hsub hx; rw [mem_range] at this
        by_contra hne
        have : x = k + 1 := by omega
        exact hk1 (this ▸ hx)
      · rintro rfl; exact ⟨hk, by omega⟩
    rw [hT, bs_singleton] at hb
    rw [hT, card_singleton] at hc
    obtain ⟨i, hi, hS0e⟩ := eq_erase_of_card hS0 (by omega)
    rw [hS0e, bs_erase_range hi] at hb
    exact Or.inr (Or.inl ⟨i, hi, by omega⟩)
  · have hT : S.filter (fun x => ¬ x < k) = {k + 1} := by
      ext x; simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨hx, hxk⟩
        have := hsub hx; rw [mem_range] at this
        by_contra hne
        have : x = k := by omega
        exact hk (this ▸ hx)
      · rintro rfl; exact ⟨hk1, by omega⟩
    rw [hT, bs_singleton] at hb
    rw [hT, card_singleton] at hc
    obtain ⟨i, hi, hS0e⟩ := eq_erase_of_card hS0 (by omega)
    rw [hS0e, bs_erase_range hi, pow_succ] at hb
    exact Or.inr (Or.inr ⟨i, hi, by omega⟩)
  · have hT : S.filter (fun x => ¬ x < k) = ∅ := by
      ext x; simp only [mem_filter, notMem_empty, iff_false, not_and, not_not]
      intro hx
      have := hsub hx; rw [mem_range] at this
      by_contra hxk
      have : x = k ∨ x = k + 1 := by omega
      rcases this with rfl | rfl
      · exact hk hx
      · exact hk1 hx
    rw [hT] at hb hc
    simp only [card_empty, add_zero] at hc
    have : S0 = range k := eq_of_subset_of_card_le hS0 (by simp; omega)
    rw [this, bs_range] at hb
    simp [bs] at hb
    exact Or.inl hb


/-! ## Lucas's theorem modulo two, in finset form -/

section Lucas
open Polynomial

variable {R : Type*} [CommRing R] [CharP R 2]

lemma X_add_one_pow_bs (S : Finset ℕ) :
    (X + 1 : R[X]) ^ bs S = ∑ T ∈ S.powerset, X ^ bs T := by
  unfold bs
  rw [← prod_pow_eq_pow_sum]
  have h : ∀ i ∈ S, (X + 1 : R[X]) ^ 2 ^ i = X ^ 2 ^ i + 1 := by
    intro i _
    rw [add_pow_char_pow, one_pow]
  rw [prod_congr rfl h, prod_add]
  refine sum_congr rfl fun T _ => ?_
  rw [prod_const_one, mul_one, prod_pow_eq_pow_sum]

lemma coeff_X_add_one_pow_bs (S : Finset ℕ) (n : ℕ) :
    ((X + 1 : R[X]) ^ bs S).coeff n = if bits n ⊆ S then 1 else 0 := by
  rw [X_add_one_pow_bs, finsetSum_coeff]
  have : ∀ T ∈ S.powerset, ((X : R[X]) ^ bs T).coeff n = if bits n = T then 1 else 0 := by
    intro T _
    rw [coeff_X_pow]
    by_cases h : bits n = T
    · subst h; simp
    · have h' : ¬ n = bs T := by rintro rfl; exact h (bits_bs T)
      simp [h, h']
  rw [sum_congr rfl this, sum_ite_eq]
  simp

end Lucas

/-! ## Sums of products of linear forms over a binary space -/

section Vanish

variable {R : Type*} [CommRing R] [CharP R 2] [Module (ZMod 2) R]

lemma sum_zmod2 {M : Type*} [AddCommMonoid M] (f : ZMod 2 → M) : ∑ e, f e = f 0 + f 1 :=
  Fin.sum_univ_two f

lemma sum_prod_linear_eq_zero : ∀ (k : ℕ) {ι : Type*} (S : Finset ι) (a : ι → Fin k → R),
    S.card < k → ∑ ε : Fin k → ZMod 2, ∏ r ∈ S, ∑ i, ε i • a r i = 0 := by
  intro k
  induction k with
  | zero => intro ι S a h; omega
  | succ k ih =>
    intro ι S a hS
    classical
    rw [← (Fin.consEquiv fun _ => ZMod 2).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [sum_zmod2]
    simp only [zero_smul, zero_add, one_smul]
    rw [← sum_add_distrib]
    simp_rw [prod_add]
    have hsplit : ∀ ε : Fin k → ZMod 2,
        (∏ r ∈ S, ∑ i : Fin k, ε i • a r i.succ) +
          ∑ T ∈ S.powerset, (∏ r ∈ T, a r 0) * ∏ r ∈ S \ T, ∑ i : Fin k, ε i • a r i.succ =
        ∑ T ∈ S.powerset.erase ∅,
          (∏ r ∈ T, a r 0) * ∏ r ∈ S \ T, ∑ i : Fin k, ε i • a r i.succ := by
      intro ε
      rw [← add_sum_erase _ _ (empty_mem_powerset S)]
      simp only [prod_empty, one_mul, sdiff_empty, ← add_assoc]
      rw [← two_mul, CharTwo.two_eq_zero, zero_mul, zero_add]
    simp_rw [hsplit]
    rw [sum_comm]
    refine sum_eq_zero fun T hT => ?_
    rw [← mul_sum]
    have hTne : T ≠ ∅ := ne_of_mem_erase hT
    have hTS : T ⊆ S := mem_powerset.1 (mem_of_mem_erase hT)
    have hcard : (S \ T).card < k := by
      rw [card_sdiff_of_subset hTS]
      have : 0 < T.card := card_pos.2 (nonempty_iff_ne_empty.2 hTne)
      have := card_le_card hTS
      omega
    rw [ih (S \ T) (fun r i => a r i.succ) hcard, mul_zero]

end Vanish

/-! ## Power sums over a binary subspace -/

section PowerSumsOverV

open Classical

variable {E : Type*} [Field E] [Fintype E] [CharP E 2] [Algebra (ZMod 2) E]

lemma zmod2_pow_two_pow (ε : ZMod 2) (r : ℕ) : ε ^ 2 ^ r = ε := by
  fin_cases ε
  · exact zero_pow (by positivity)
  · exact one_pow _

/-- Frobenius power `v ↦ v ^ (2 ^ r)` as a binary linear map on `V`. -/
def frob (V : Submodule (ZMod 2) E) (r : ℕ) : V →ₗ[ZMod 2] E where
  toFun v := (v : E) ^ 2 ^ r
  map_add' v w := by simp [add_pow_char_pow]
  map_smul' ε v := by
    simp only [Submodule.coe_smul, Algebra.smul_def, mul_pow, RingHom.id_apply]
    rw [← map_pow, zmod2_pow_two_pow]

lemma sum_pow_subspace_eq_zero (V : Submodule (ZMod 2) E) (k : ℕ)
    (hV : Module.finrank (ZMod 2) V = k) (j : ℕ) (hj : wt j < k) :
    ∑ v ∈ univ.filter (· ∈ V), v ^ j = 0 := by
  classical
  rw [Finset.sum_subtype (univ.filter (· ∈ V)) (p := (· ∈ V)) (by simp)]
  change ∑ v : V, (v : E) ^ j = 0
  have hpow : ∀ v : V, (v : E) ^ j = ∏ r ∈ bits j, frob V r v := by
    intro v
    conv_lhs => rw [← bs_bits j]
    unfold bs
    rw [← prod_pow_eq_pow_sum]
    rfl
  simp_rw [hpow]
  let b := Module.finBasisOfFinrankEq (ZMod 2) V hV
  rw [← b.equivFun.symm.toEquiv.sum_comp]
  simp only [LinearEquiv.coe_toEquiv, Module.Basis.equivFun_symm_apply, map_sum, map_smul]
  exact sum_prod_linear_eq_zero k (bits j) (fun r i => frob V r (b i)) hj

end PowerSumsOverV

/-! ## Missing ratios -/

section Ratios

open Classical

variable {E : Type*} [Field E] [Fintype E] [CharP E 2] [Algebra (ZMod 2) E]

/-- Nonzero vectors of `V`. -/
noncomputable def Vs (V : Submodule (ZMod 2) E) : Finset E :=
  univ.filter (fun x => x ∈ V ∧ x ≠ 0)

/-- Ratios of distinct nonzero vectors of `V`. -/
noncomputable def RatO (V : Submodule (ZMod 2) E) : Finset E :=
  (Vs V).offDiag.image (fun p => p.1 / p.2)

/-- The missing ratios `M`. -/
noncomputable def Ms (V : Submodule (ZMod 2) E) : Finset E :=
  univ.filter (fun x => x ≠ 0 ∧ x ≠ 1 ∧ x ∉ RatO V)

/-- Power sums of the missing ratios. -/
noncomputable def P (V : Submodule (ZMod 2) E) (j : ℕ) : E := ∑ m ∈ Ms V, m ^ j

/-- The Sidon property in ratio form. -/
def SidonRatio (V : Submodule (ZMod 2) E) : Prop :=
  ∀ p ∈ (Vs V).offDiag, ∀ p' ∈ (Vs V).offDiag, p.1 / p.2 = p'.1 / p'.2 → p = p'

lemma mem_Vs {V : Submodule (ZMod 2) E} {x : E} : x ∈ Vs V ↔ x ∈ V ∧ x ≠ 0 := by
  simp [Vs]

lemma mem_Ms {V : Submodule (ZMod 2) E} {x : E} :
    x ∈ Ms V ↔ x ≠ 0 ∧ x ≠ 1 ∧ x ∉ RatO V := by
  simp [Ms]

lemma mem_RatO {V : Submodule (ZMod 2) E} {x : E} :
    x ∈ RatO V ↔ ∃ v w, v ∈ V ∧ v ≠ 0 ∧ w ∈ V ∧ w ≠ 0 ∧ v ≠ w ∧ v / w = x := by
  simp only [RatO, mem_image, mem_offDiag, mem_Vs, Prod.exists]
  constructor
  · rintro ⟨v, w, ⟨⟨hv, hv0⟩, ⟨hw, hw0⟩, hvw⟩, rfl⟩
    exact ⟨v, w, hv, hv0, hw, hw0, hvw, rfl⟩
  · rintro ⟨v, w, hv, hv0, hw, hw0, hvw, rfl⟩
    exact ⟨v, w, ⟨⟨hv, hv0⟩, ⟨hw, hw0⟩, hvw⟩, rfl⟩

lemma two_ne_zero_E_aux : (2 : E) = 0 := CharTwo.two_eq_zero

lemma Ms_add_one {V : Submodule (ZMod 2) E} {x : E} (hx : x ∈ Ms V) : x + 1 ∈ Ms V := by
  rw [mem_Ms] at hx ⊢
  obtain ⟨h0, h1, hr⟩ := hx
  refine ⟨?_, ?_, ?_⟩
  · intro h; apply h1
    have : x = -1 := eq_neg_of_add_eq_zero_left h
    rw [this, CharTwo.neg_eq]
  · intro h; apply h0; simpa using h
  · intro h
    apply hr
    rw [mem_RatO] at h ⊢
    obtain ⟨v, w, hv, hv0, hw, hw0, hvw, he⟩ := h
    refine ⟨v + w, w, V.add_mem hv hw, ?_, hw, hw0, ?_, ?_⟩
    · intro h'; apply hvw
      have : v = -w := eq_neg_of_add_eq_zero_left h'
      rw [this, CharTwo.neg_eq]
    · intro h'; apply hv0; simpa using h'
    · rw [add_div, div_self hw0, he, add_assoc, CharTwo.add_self_eq_zero, add_zero]

lemma Ms_inv {V : Submodule (ZMod 2) E} {x : E} (hx : x ∈ Ms V) : x⁻¹ ∈ Ms V := by
  rw [mem_Ms] at hx ⊢
  obtain ⟨h0, h1, hr⟩ := hx
  refine ⟨inv_ne_zero h0, fun h => h1 (inv_eq_one.1 h), ?_⟩
  intro h
  apply hr
  rw [mem_RatO] at h ⊢
  obtain ⟨v, w, hv, hv0, hw, hw0, hvw, he⟩ := h
  refine ⟨w, v, hw, hw0, hv, hv0, Ne.symm hvw, ?_⟩
  rw [← inv_div, he, inv_inv]

lemma zero_notMem_Ms (V : Submodule (ZMod 2) E) : (0 : E) ∉ Ms V := by simp [mem_Ms]

lemma one_notMem_Ms (V : Submodule (ZMod 2) E) : (1 : E) ∉ Ms V := by simp [mem_Ms]

lemma card_Vs (V : Submodule (ZMod 2) E) (k : ℕ) (hV : Module.finrank (ZMod 2) V = k) :
    (Vs V).card = 2 ^ k - 1 := by
  have h1 : (univ.filter (fun x : E => x ∈ V)).card = 2 ^ k := by
    have := Module.card_eq_pow_finrank (K := ZMod 2) (V := V)
    rw [ZMod.card] at this
    rw [← hV, ← this, Fintype.card_subtype]
  have h2 : Vs V = (univ.filter (fun x : E => x ∈ V)).erase 0 := by
    ext x; simp [Vs, and_comm]
  rw [h2, card_erase_of_mem (by simp), h1]

lemma card_RatO (V : Submodule (ZMod 2) E) (k : ℕ) (hV : Module.finrank (ZMod 2) V = k)
    (hS : SidonRatio V) : (RatO V).card = (2 ^ k - 1) * (2 ^ k - 1) - (2 ^ k - 1) := by
  rw [RatO, card_image_of_injOn, offDiag_card, card_Vs V k hV]
  intro p hp p' hp' h
  exact hS p hp p' hp' h

lemma card_Ms (V : Submodule (ZMod 2) E) (k : ℕ) (hk : 1 ≤ k) (hV : Module.finrank (ZMod 2) V = k)
    (hE : Fintype.card E = 2 ^ (2 * k)) (hS : SidonRatio V) :
    (Ms V).card = 3 * 2 ^ k - 4 := by
  have hR := card_RatO V k hV hS
  have hsplit : (univ : Finset E) = insert 0 (insert 1 (RatO V ∪ Ms V)) := by
    ext x
    simp only [mem_univ, mem_insert, mem_union, mem_Ms, true_iff]
    by_cases h0 : x = 0
    · exact Or.inl h0
    by_cases h1 : x = 1
    · exact Or.inr (Or.inl h1)
    by_cases h2 : x ∈ RatO V
    · exact Or.inr (Or.inr (Or.inl h2))
    · exact Or.inr (Or.inr (Or.inr ⟨h0, h1, h2⟩))
  have hdisj : Disjoint (RatO V) (Ms V) := by
    rw [disjoint_left]; intro x hx hm; exact (mem_Ms.1 hm).2.2 hx
  have h0R : (0 : E) ∉ RatO V := by
    rw [mem_RatO]; rintro ⟨v, w, -, hv0, -, hw0, -, he⟩
    exact div_ne_zero hv0 hw0 he
  have h1R : (1 : E) ∉ RatO V := by
    rw [mem_RatO]; rintro ⟨v, w, -, -, -, hw0, hvw, he⟩
    exact hvw ((div_eq_one_iff_eq hw0).1 he)
  have hc := congrArg card hsplit
  rw [card_univ, hE, card_insert_of_notMem, card_insert_of_notMem, card_union_of_disjoint hdisj,
    hR] at hc
  · have hq : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    have h22 : 2 ^ (2 * k) = 2 ^ k * 2 ^ k := by rw [two_mul, pow_add]
    rw [h22] at hc
    generalize 2 ^ k = q at hc hq ⊢
    obtain ⟨r, rfl⟩ : ∃ r, q = r + 2 := ⟨q - 2, by omega⟩
    have : (r + 2 - 1) * (r + 2 - 1) - (r + 2 - 1) = (r + 1) * r := by
      rw [show r + 2 - 1 = r + 1 by omega]
      exact Nat.sub_eq_of_eq_add (by ring)
    rw [this] at hc
    have h2 : (r + 2) * (r + 2) = (r + 1) * r + 3 * r + 4 := by ring
    omega
  · simp [mem_union, h1R, one_notMem_Ms]
  · simp [mem_union, h0R, zero_notMem_Ms]

end Ratios

/-! ## Power sums of the missing ratios -/

section PowerSums

open Classical

variable {E : Type*} [Field E] [Fintype E] [CharP E 2] [Algebra (ZMod 2) E]

lemma pow_card_sub_one' {x : E} (hx : x ≠ 0) : x ^ (Fintype.card E - 1) = 1 :=
  FiniteField.pow_card_sub_one_eq_one x hx

lemma P_inv (V : Submodule (ZMod 2) E) {j : ℕ} (hj : j ≤ Fintype.card E - 1) :
    P V (Fintype.card E - 1 - j) = P V j := by
  unfold P
  have h1 : ∀ m ∈ Ms V, m ^ (Fintype.card E - 1 - j) = m⁻¹ ^ j := by
    intro m hm
    have hm0 : m ≠ 0 := (mem_Ms.1 hm).1
    have := pow_card_sub_one' hm0
    rw [inv_pow]
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_add, Nat.sub_add_cancel hj, this]
  rw [sum_congr rfl h1]
  exact sum_nbij' (fun x => x⁻¹) (fun x => x⁻¹) (fun x hx => Ms_inv hx) (fun x hx => Ms_inv hx)
    (fun x _ => inv_inv x) (fun x _ => inv_inv x) (fun x _ => by simp)

lemma P_frob (V : Submodule (ZMod 2) E) (j r : ℕ) : P V j ^ 2 ^ r = P V (j * 2 ^ r) := by
  unfold P
  rw [sum_pow_char_pow]
  simp [pow_mul]

lemma P_card_even (V : Submodule (ZMod 2) E) (k : ℕ) (hk : 2 ≤ k)
    (hV : Module.finrank (ZMod 2) V = k)
    (hE : Fintype.card E = 2 ^ (2 * k)) (hS : SidonRatio V) (j : ℕ)
    (hj : ∀ m ∈ Ms V, m ^ j = 1) : P V j = 0 := by
  unfold P
  rw [sum_congr rfl hj, sum_const, card_Ms V k (by omega) hV hE hS, nsmul_eq_mul, mul_one]
  have : 3 * 2 ^ k - 4 = 2 * (3 * 2 ^ (k - 1) - 2) := by
    have : 2 ^ k = 2 * 2 ^ (k - 1) := by
      rw [← pow_succ']; congr 1; omega
    have h2 : 2 ≤ 2 ^ (k - 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  rw [this, Nat.cast_mul]
  simp [CharTwo.two_eq_zero]

/-- Power sums over the nonzero vectors. -/
noncomputable def Ss (V : Submodule (ZMod 2) E) (j : ℕ) : E := ∑ v ∈ Vs V, v ^ j

lemma Ss_eq (V : Submodule (ZMod 2) E) {j : ℕ} (hj : 0 < j) :
    Ss V j = ∑ v ∈ univ.filter (· ∈ V), v ^ j := by
  unfold Ss
  have : univ.filter (· ∈ V) = insert (0 : E) (Vs V) := by
    ext x; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_Vs]
    by_cases h : x = 0
    · simp [h, V.zero_mem]
    · simp [h]
  rw [this, sum_insert (by simp [mem_Vs]), zero_pow hj.ne', zero_add]

lemma P_eq_Ss_mul (V : Submodule (ZMod 2) E) (k : ℕ) (hk : 1 ≤ k)
    (hV : Module.finrank (ZMod 2) V = k) (hS : SidonRatio V) {j : ℕ} (hj0 : 0 < j)
    (hj : j < Fintype.card E - 1) :
    P V j = Ss V j * Ss V (Fintype.card E - 1 - j) := by
  have hsum : ∑ x : E, x ^ j = 0 := FiniteField.sum_pow_lt_card_sub_one (K := E) j hj
  have hsplit : (univ : Finset E) = insert 0 (insert 1 (RatO V ∪ Ms V)) := by
    ext x
    simp only [mem_univ, mem_insert, mem_union, mem_Ms, true_iff]
    by_cases h0 : x = 0
    · exact Or.inl h0
    by_cases h1 : x = 1
    · exact Or.inr (Or.inl h1)
    by_cases h2 : x ∈ RatO V
    · exact Or.inr (Or.inr (Or.inl h2))
    · exact Or.inr (Or.inr (Or.inr ⟨h0, h1, h2⟩))
  have hdisj : Disjoint (RatO V) (Ms V) := by
    rw [disjoint_left]; intro x hx hm; exact (mem_Ms.1 hm).2.2 hx
  have h0R : (0 : E) ∉ RatO V := by
    rw [mem_RatO]; rintro ⟨v, w, -, hv0, -, hw0, -, he⟩
    exact div_ne_zero hv0 hw0 he
  have h1R : (1 : E) ∉ RatO V := by
    rw [mem_RatO]; rintro ⟨v, w, -, -, -, hw0, hvw, he⟩
    exact hvw ((div_eq_one_iff_eq hw0).1 he)
  rw [hsplit, sum_insert (by simp [mem_union, h0R, zero_notMem_Ms]),
    sum_insert (by simp [mem_union, h1R, one_notMem_Ms]), sum_union hdisj,
    zero_pow hj0.ne', one_pow, zero_add] at hsum
  -- the double sum over pairs
  have hpairs : Ss V j * Ss V (Fintype.card E - 1 - j) = 1 + ∑ x ∈ RatO V, x ^ j := by
    unfold Ss
    rw [sum_mul_sum, ← sum_product']
    have hterm : ∀ p ∈ Vs V ×ˢ Vs V, p.1 ^ j * p.2 ^ (Fintype.card E - 1 - j) =
        (p.1 / p.2) ^ j := by
      intro p hp
      rw [mem_product] at hp
      have hw0 : p.2 ≠ 0 := (mem_Vs.1 hp.2).2
      rw [div_pow, div_eq_mul_inv]
      congr 1
      apply eq_inv_of_mul_eq_one_left
      rw [← pow_add, Nat.sub_add_cancel hj.le]
      exact pow_card_sub_one' hw0
    rw [sum_congr rfl hterm, ← diag_union_offDiag, sum_union (disjoint_diag_offDiag _)]
    congr 1
    · have : ∀ p ∈ (Vs V).diag, (p.1 / p.2) ^ j = (1 : E) := by
        intro p hp
        rw [mem_diag] at hp
        rw [← hp.2, div_self (mem_Vs.1 hp.1).2, one_pow]
      rw [sum_congr rfl this, sum_const, diag_card, card_Vs V k hV, nsmul_eq_mul, mul_one]
      have hq : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rw [Nat.cast_sub hq, Nat.cast_pow, Nat.cast_ofNat]
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [pow_succ, mul_two, CharTwo.add_self_eq_zero, Nat.cast_one, zero_sub, CharTwo.neg_eq]
    · rw [RatO, sum_image]
      intro p hp p' hp' h
      exact hS p hp p' hp' h
  rw [hpairs]
  unfold P
  have := eq_neg_of_add_eq_zero_left (show (∑ x ∈ Ms V, x ^ j) + (1 + ∑ x ∈ RatO V, x ^ j) = 0 by
    rw [← hsum]; ring)
  rw [this, CharTwo.neg_eq]

lemma P_eq_zero_of_wt (V : Submodule (ZMod 2) E) (k : ℕ) (hk : 1 ≤ k)
    (hV : Module.finrank (ZMod 2) V = k) (hE : Fintype.card E = 2 ^ (2 * k))
    (hS : SidonRatio V) {j : ℕ} (hj0 : 0 < j) (hj : j < Fintype.card E - 1)
    (hw : wt j ≠ k) : P V j = 0 := by
  rw [P_eq_Ss_mul V k hk hV hS hj0 hj]
  have hj2 : j < 2 ^ (2 * k) := by rw [← hE]; omega
  have hc := wt_compl hj2
  rw [hE] at hj ⊢
  have hle : wt j ≤ 2 * k := by
    have := bits_subset_range hj2
    unfold wt; simpa using card_le_card this
  rcases lt_or_gt_of_ne hw with h | h
  · rw [Ss_eq V hj0, sum_pow_subspace_eq_zero V k hV j h, zero_mul]
  · rw [Ss_eq V (j := 2 ^ (2 * k) - 1 - j) (by omega),
      sum_pow_subspace_eq_zero V k hV _ (by omega), mul_zero]

end PowerSums

/-! ## The polynomial of missing ratios -/

section Poly

open Classical Polynomial

variable {E : Type*} [Field E] [Fintype E] [CharP E 2] [Algebra (ZMod 2) E]

/-- Standing hypotheses of the contradiction argument. -/
structure Setup (k : ℕ) (V : Submodule (ZMod 2) E) : Prop where
  hk : 4 ≤ k
  hV : Module.finrank (ZMod 2) V = k
  hE : Fintype.card E = 2 ^ (2 * k)
  hS : SidonRatio V

/-- `F = ∏_{m ∈ M} (X - m)`. -/
noncomputable def F (V : Submodule (ZMod 2) E) : E[X] := ∏ m ∈ Ms V, (X - C m)

lemma natDegree_F (V : Submodule (ZMod 2) E) : (F V).natDegree = (Ms V).card := by
  unfold F
  rw [natDegree_prod _ _ (fun m _ => X_sub_C_ne_zero m)]
  simp

lemma monic_F (V : Submodule (ZMod 2) E) : (F V).Monic :=
  monic_prod_of_monic _ _ (fun m _ => monic_X_sub_C m)

lemma derivative_F_identity (V : Submodule (ZMod 2) E) :
    (X ^ (Fintype.card E - 1) - 1) * derivative (F V) =
      F V * ∑ i ∈ range (Fintype.card E - 1), C (P V (i + 1)) * X ^ i := by
  set N := Fintype.card E - 1 with hN
  unfold F
  rw [derivative_prod_finset, mul_sum]
  have h1 : ∀ m ∈ Ms V, (X ^ N - 1) * ((∏ b ∈ (Ms V).erase m, (X - C b)) * derivative (X - C m)) =
      (∏ b ∈ Ms V, (X - C b)) * ∑ i ∈ range N, C (m ^ (N - 1 - i)) * X ^ i := by
    intro m hm
    have hm0 : m ≠ 0 := (mem_Ms.1 hm).1
    have hmN : m ^ N = 1 := pow_card_sub_one' hm0
    rw [derivative_sub, derivative_X, derivative_C, sub_zero, mul_one]
    have hgeom := geom_sum₂_mul (X : E[X]) (C m) N
    rw [← C_pow, hmN, C_1] at hgeom
    rw [← hgeom, ← mul_prod_erase _ _ hm]
    have : ∑ i ∈ range N, X ^ i * C m ^ (N - 1 - i) = ∑ i ∈ range N, C (m ^ (N - 1 - i)) * X ^ i := by
      refine sum_congr rfl fun i _ => ?_
      rw [C_pow, mul_comm]
    rw [this]
    ring
  rw [sum_congr rfl h1, ← mul_sum]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [← sum_mul, ← map_sum]
  congr 2
  rw [mem_range] at hi
  have := P_inv V (j := i + 1) (by omega)
  rw [show Fintype.card E - 1 - (i + 1) = N - 1 - i by omega] at this
  exact this

lemma F_comp_X_add_one (V : Submodule (ZMod 2) E) : (F V).comp (X + 1) = F V := by
  unfold F
  rw [Polynomial.prod_comp]
  have h1 : ∀ m ∈ Ms V, (X - C m).comp (X + 1) = X - C (m + 1) := by
    intro m _
    simp only [sub_comp, X_comp, C_comp, C_add, C_1]
    linear_combination (CharTwo.two_eq_zero : (2 : E[X]) = 0)
  rw [prod_congr rfl h1]
  exact prod_nbij' (fun x => x + 1) (fun x => x + 1) (fun x hx => Ms_add_one hx)
    (fun x hx => Ms_add_one hx)
    (fun x _ => by rw [add_assoc, CharTwo.add_self_eq_zero, add_zero])
    (fun x _ => by rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]) (fun x _ => rfl)

lemma derivative_F_ne_zero {k : ℕ} {V : Submodule (ZMod 2) E} (h : Setup k V) :
    derivative (F V) ≠ 0 := by
  intro h0
  have hsep : (F V).Separable := by
    unfold F
    exact separable_prod_X_sub_C_iff'.2 (fun x _ y _ hxy => hxy)
  rw [Separable, h0] at hsep
  have hu : IsUnit (F V) := isCoprime_zero_right.1 hsep
  have := natDegree_eq_zero_of_isUnit hu
  rw [natDegree_F, card_Ms V k (by have := h.hk; omega) h.hV h.hE h.hS] at this
  have : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by have := h.hk; omega)
  omega

lemma Setup.q_ge {k : ℕ} {V : Submodule (ZMod 2) E} (h : Setup k V) : 16 ≤ 2 ^ k := by
  calc 16 = 2 ^ 4 := by norm_num
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) h.hk

lemma Setup.card {k : ℕ} {V : Submodule (ZMod 2) E} (h : Setup k V) :
    Fintype.card E = 2 ^ k * 2 ^ k := by
  rw [h.hE, two_mul, pow_add]

/-- `P` vanishes at positive exponents below `N` whose binary weight is not `k`. -/
lemma Setup.P_zero {k : ℕ} {V : Submodule (ZMod 2) E} (h : Setup k V) {j : ℕ} (hj0 : 0 < j)
    (hj : j < Fintype.card E - 1) (hw : wt j ≠ k) : P V j = 0 :=
  P_eq_zero_of_wt V k (by have := h.hk; omega) h.hV h.hE h.hS hj0 hj hw

lemma Setup.P_N {k : ℕ} {V : Submodule (ZMod 2) E} (h : Setup k V) :
    P V (Fintype.card E - 1) = 0 :=
  P_card_even V k (by have := h.hk; omega) h.hV h.hE h.hS _
    (fun m hm => pow_card_sub_one' (mem_Ms.1 hm).1)

/-- The shifted power-sum series `S₁`. -/
noncomputable def S1 (V : Submodule (ZMod 2) E) (k : ℕ) : E[X] :=
  ∑ j ∈ range (Fintype.card E - 1 - (2 ^ k - 2)), C (P V (2 ^ k - 1 + j)) * X ^ j

lemma Setup.S_split {k : ℕ} {V : Submodule (ZMod 2) E} (h : Setup k V) :
    ∑ i ∈ range (Fintype.card E - 1), C (P V (i + 1)) * X ^ i = X ^ (2 ^ k - 2) * S1 V k := by
  have hq := h.q_ge
  have hc := h.card
  have hqq : 16 * 2 ^ k ≤ 2 ^ k * 2 ^ k := Nat.mul_le_mul_right _ hq
  have hsplit : Fintype.card E - 1 = (2 ^ k - 2) + (Fintype.card E - 1 - (2 ^ k - 2)) := by
    omega
  rw [hsplit, sum_range_add]
  have h1 : ∑ i ∈ range (2 ^ k - 2), C (P V (i + 1)) * X ^ i = 0 := by
    refine sum_eq_zero fun i hi => ?_
    rw [mem_range] at hi
    rw [h.P_zero (by omega) (by omega) (wt_lt_of_lt (by omega)).ne, C_0, zero_mul]
  rw [h1, zero_add, S1, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [pow_add, show 2 ^ k - 2 + j + 1 = 2 ^ k - 1 + j by omega]
  ring

lemma Setup.natDegree_S1 {k : ℕ} {V : Submodule (ZMod 2) E} (h : Setup k V) :
    (S1 V k).natDegree ≤ 2 ^ k * 2 ^ k + 1 - 2 * 2 ^ k := by
  have hq := h.q_ge
  have hc := h.card
  have hqq : 16 * 2 ^ k ≤ 2 ^ k * 2 ^ k := Nat.mul_le_mul_right _ hq
  unfold S1
  refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
  rw [mem_range] at hj
  by_cases hjb : j ≤ 2 ^ k * 2 ^ k + 1 - 2 * 2 ^ k
  · exact (natDegree_C_mul_X_pow_le _ _).trans hjb
  · have hP : P V (2 ^ k - 1 + j) = 0 := by
      by_cases hN : 2 ^ k - 1 + j = Fintype.card E - 1
      · rw [hN]; exact h.P_N
      · apply h.P_zero (by omega) (by omega)
        -- the weight exceeds `k`
        have hn2 : 2 ^ k - 1 + j < 2 ^ (2 * k) := by rw [← h.hE]; omega
        have hcomp := wt_compl hn2
        have hlt : wt (2 ^ (2 * k) - 1 - (2 ^ k - 1 + j)) < k := by
          apply wt_lt_of_lt
          rw [two_mul, pow_add]; omega
        have hle : wt (2 ^ k - 1 + j) ≤ 2 * k := by
          have := bits_subset_range hn2
          unfold wt; simpa using card_le_card this
        omega
    rw [hP, C_0, zero_mul, natDegree_zero]
    exact Nat.zero_le _

lemma Setup.not_X_dvd_XN {k : ℕ} {V : Submodule (ZMod 2) E} (h : Setup k V) :
    ¬ (X : E[X]) ∣ X ^ (Fintype.card E - 1) - 1 := by
  rw [X_dvd_iff, coeff_sub, coeff_X_pow, coeff_one]
  have hq := h.q_ge
  have hc := h.card
  have hqq : 16 * 2 ^ k ≤ 2 ^ k * 2 ^ k := Nat.mul_le_mul_right _ hq
  have : 0 ≠ Fintype.card E - 1 := by omega
  simp [this]

/-- The derivative of `F`. -/
lemma Setup.derivative_F_eq {k : ℕ} {V : Submodule (ZMod 2) E} (h : Setup k V) :
    ∃ c : E, c ≠ 0 ∧
      derivative (F V) = C c * (X ^ (2 ^ k - 2) * (X + 1) ^ (2 ^ k - 2)) := by
  have hq := h.q_ge
  have hc := h.card
  have hqq : 16 * 2 ^ k ≤ 2 ^ k * 2 ^ k := Nat.mul_le_mul_right _ hq
  have hid := derivative_F_identity V
  rw [h.S_split] at hid
  set D := derivative (F V) with hD
  have hD0 : D ≠ 0 := derivative_F_ne_zero h
  -- divisibility by `X ^ (q - 2)`
  have h1 : (X : E[X]) ^ (2 ^ k - 2) ∣ D := by
    apply prime_X.pow_dvd_of_dvd_mul_left _ h.not_X_dvd_XN
    rw [hid]
    exact ⟨F V * S1 V k, by ring⟩
  -- translation invariance of `D`
  have hDcomp : D.comp (X + 1) = D := by
    have := congrArg derivative (F_comp_X_add_one V)
    rw [derivative_comp, derivative_add, derivative_X, derivative_one, add_zero, one_mul] at this
    exact this
  have h2 : ((X : E[X]) + 1) ^ (2 ^ k - 2) ∣ D := by
    obtain ⟨r, hr⟩ := h1
    refine ⟨r.comp (X + 1), ?_⟩
    rw [← hDcomp, hr, mul_comp, pow_comp, X_comp]
  have hcop : IsCoprime ((X : E[X]) ^ (2 ^ k - 2)) ((X + 1) ^ (2 ^ k - 2)) := by
    apply IsCoprime.pow
    exact ⟨-1, 1, by ring⟩
  obtain ⟨r, hr⟩ := hcop.mul_dvd h1 h2
  -- degree count
  have hXN0 : (X : E[X]) ^ (Fintype.card E - 1) - 1 ≠ 0 := by
    intro h0; apply h.not_X_dvd_XN; rw [h0]; exact dvd_zero _
  have hdegXN : ((X : E[X]) ^ (Fintype.card E - 1) - 1).natDegree = Fintype.card E - 1 := by
    rw [← C_1, natDegree_X_pow_sub_C]
  have hdegL := natDegree_mul hXN0 hD0
  rw [hid, hdegXN] at hdegL
  have hdegR : (F V * (X ^ (2 ^ k - 2) * S1 V k)).natDegree ≤
      (3 * 2 ^ k - 4) + ((2 ^ k - 2) + (2 ^ k * 2 ^ k + 1 - 2 * 2 ^ k)) := by
    refine natDegree_mul_le.trans (add_le_add ?_ (natDegree_mul_le.trans (add_le_add ?_ ?_)))
    · rw [natDegree_F, card_Ms V k (by have := h.hk; omega) h.hV h.hE h.hS]
    · rw [natDegree_X_pow]
    · exact h.natDegree_S1
  have hDdeg : D.natDegree ≤ 2 * 2 ^ k - 4 := by
    rw [hc] at hdegL
    generalize 2 ^ k * 2 ^ k = Q at hdegL hdegR hqq
    omega
  have hr0 : r ≠ 0 := by rintro rfl; rw [mul_zero] at hr; exact hD0 hr
  have hprod0 : (X : E[X]) ^ (2 ^ k - 2) * (X + 1) ^ (2 ^ k - 2) ≠ 0 := by
    apply mul_ne_zero (pow_ne_zero _ X_ne_zero)
    apply pow_ne_zero
    exact X_add_C_ne_zero 1
  have hdegprod : ((X : E[X]) ^ (2 ^ k - 2) * (X + 1) ^ (2 ^ k - 2)).natDegree =
      2 * 2 ^ k - 4 := by
    rw [show (X : E[X]) + 1 = X + C 1 by rw [C_1],
      natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ (X_add_C_ne_zero 1)),
      natDegree_X_pow, natDegree_pow, natDegree_X_add_C]
    omega
  have hrdeg := natDegree_mul hprod0 hr0
  rw [← hr, hdegprod] at hrdeg
  have hr' : r = C (r.coeff 0) := eq_C_of_natDegree_le_zero (by omega)
  refine ⟨r.coeff 0, ?_, ?_⟩
  · intro h0; rw [h0, C_0] at hr'; exact hr0 hr'
  · rw [hr]
    nth_rewrite 1 [hr']
    ring

lemma prod_Ms (V : Submodule (ZMod 2) E) : ∏ m ∈ Ms V, m = 1 := by
  set π := ∏ m ∈ Ms V, m with hπ
  have hπ0 : π ≠ 0 := prod_ne_zero_iff.2 fun m hm => (mem_Ms.1 hm).1
  have hinv : π = π⁻¹ := by
    rw [hπ, ← prod_inv_distrib]
    exact prod_nbij' (fun x => x⁻¹) (fun x => x⁻¹) (fun x hx => Ms_inv hx)
      (fun x hx => Ms_inv hx) (fun x _ => inv_inv x) (fun x _ => inv_inv x) (fun x _ => by simp)
  have hsq : π * π = 1 := by
    nth_rewrite 2 [hinv]; exact mul_inv_cancel₀ hπ0
  have : (π + 1) * (π + 1) = 0 := by
    linear_combination hsq + (π + 1) * (CharTwo.two_eq_zero : (2 : E) = 0)
  have h1 : π + 1 = 0 := mul_self_eq_zero.1 this
  have := eq_neg_of_add_eq_zero_left h1
  rw [this, CharTwo.neg_eq]

lemma coeff_zero_F (V : Submodule (ZMod 2) E) : (F V).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero, F, eval_prod]
  simp only [eval_sub, eval_X, eval_C, zero_sub, CharTwo.neg_eq]
  exact prod_Ms V

lemma reflect_prod_X_sub_C (s : Finset E) :
    reflect s.card (∏ m ∈ s, (X - C m)) = ∏ m ∈ s, (1 - C m * X) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha, card_insert_of_notMem ha, add_comm,
      reflect_mul (X - C a) _ (F := 1) (G := s.card)]
    · rw [ih, reflect_sub, reflect_C]
      congr 1
      have : reflect 1 (X : E[X]) = 1 := by
        simp
      rw [this, pow_one]
    · rw [natDegree_X_sub_C]
    · rw [natDegree_prod _ _ (fun m _ => X_sub_C_ne_zero m)]
      simp

lemma reflect_F (V : Submodule (ZMod 2) E) : reflect (Ms V).card (F V) = F V := by
  rw [F, reflect_prod_X_sub_C]
  have h1 : ∀ m ∈ Ms V, (1 - C m * X : E[X]) = C m * (X - C m⁻¹) := by
    intro m hm
    have hm0 : m ≠ 0 := (mem_Ms.1 hm).1
    rw [mul_sub, ← C_mul, mul_inv_cancel₀ hm0, C_1]
    linear_combination (CharTwo.two_eq_zero : (2 : E[X]) = 0) * (1 - C m * X)
  rw [prod_congr rfl h1, prod_mul_distrib, ← map_prod, prod_Ms, C_1, one_mul]
  exact prod_nbij' (fun x => x⁻¹) (fun x => x⁻¹) (fun x hx => Ms_inv hx)
    (fun x hx => Ms_inv hx) (fun x _ => inv_inv x) (fun x _ => inv_inv x) (fun x _ => by simp)

/-- `J = (1 + X)² F`. -/
noncomputable def J (V : Submodule (ZMod 2) E) : E[X] := (X + 1) ^ 2 * F V

lemma Setup.natDegree_J {k : ℕ} {V : Submodule (ZMod 2) E} (h : Setup k V) :
    (J V).natDegree = 3 * 2 ^ k - 2 := by
  have hq := h.q_ge
  rw [J, show (X : E[X]) + 1 = X + C 1 by rw [C_1],
    natDegree_mul (pow_ne_zero _ (X_add_C_ne_zero 1)) (monic_F V).ne_zero, natDegree_pow,
    natDegree_X_add_C, natDegree_F, card_Ms V k (by have := h.hk; omega) h.hV h.hE h.hS]
  omega

lemma Setup.reflect_J {k : ℕ} {V : Submodule (ZMod 2) E} (h : Setup k V) :
    reflect (3 * 2 ^ k - 2) (J V) = J V := by
  have hq := h.q_ge
  have hcard := card_Ms V k (by have := h.hk; omega) h.hV h.hE h.hS
  have hsplit : 3 * 2 ^ k - 2 = 2 + (Ms V).card := by omega
  rw [hsplit, J, reflect_mul _ _ (F := 2) (G := (Ms V).card), reflect_F]
  · congr 1
    have hsq : ((X : E[X]) + 1) ^ 2 = C 1 * X ^ 2 + C 1 * X ^ 0 := by
      rw [C_1, one_mul, one_mul, pow_zero, add_sq]
      linear_combination (CharTwo.two_eq_zero : (2 : E[X]) = 0) * X
    rw [hsq, reflect_add, reflect_C_mul_X_pow, reflect_C_mul_X_pow]
    norm_num [revAt_le]
    ring
  · rw [show (X : E[X]) + 1 = X + C 1 by rw [C_1], natDegree_pow, natDegree_X_add_C]
  · rw [natDegree_F]

lemma coeff_zero_S1 {k : ℕ} {V : Submodule (ZMod 2) E} (h : Setup k V) :
    (S1 V k).coeff 0 = P V (2 ^ k - 1) := by
  have hq := h.q_ge
  have hc := h.card
  have hqq : 16 * 2 ^ k ≤ 2 ^ k * 2 ^ k := Nat.mul_le_mul_right _ hq
  rw [S1, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [sum_ite_eq]
  have h0 : 0 ∈ range (Fintype.card E - 1 - (2 ^ k - 2)) := by rw [mem_range]; omega
  simp [h0]

/-- The key identity `J · S₁ = c (X^N - 1)(X^q + 1)` with `c = P(q-1) ≠ 0`. -/
lemma Setup.key {k : ℕ} {V : Submodule (ZMod 2) E} (h : Setup k V) :
    P V (2 ^ k - 1) ≠ 0 ∧
      J V * S1 V k = C (P V (2 ^ k - 1)) * ((X ^ (Fintype.card E - 1) - 1) * (X ^ 2 ^ k + 1)) := by
  have hq := h.q_ge
  have hc := h.card
  have hqq : 16 * 2 ^ k ≤ 2 ^ k * 2 ^ k := Nat.mul_le_mul_right _ hq
  obtain ⟨c, hc0, hD⟩ := h.derivative_F_eq
  have hid := derivative_F_identity V
  rw [h.S_split, hD] at hid
  have h1 : (X ^ (Fintype.card E - 1) - 1) * C c * (X + 1) ^ (2 ^ k - 2) = F V * S1 V k := by
    apply mul_left_cancel₀ (pow_ne_zero (2 ^ k - 2) (X_ne_zero : (X : E[X]) ≠ 0))
    linear_combination hid
  have hpow : ((X : E[X]) + 1) ^ (2 ^ k - 2) * (X + 1) ^ 2 = X ^ 2 ^ k + 1 := by
    rw [← pow_add, show 2 ^ k - 2 + 2 = 2 ^ k by omega, add_pow_char_pow, one_pow]
  have h2 : J V * S1 V k = C c * ((X ^ (Fintype.card E - 1) - 1) * (X ^ 2 ^ k + 1)) := by
    rw [J, ← hpow]
    linear_combination (-(X + 1) ^ 2) * h1
  have hcP : c = P V (2 ^ k - 1) := by
    have := congrArg (eval 0) h2
    have hN0 : Fintype.card E - 1 ≠ 0 := by omega
    have hq0 : 2 ^ k ≠ 0 := by positivity
    simp only [J, eval_mul, eval_pow, eval_add, eval_X, eval_one, eval_C, eval_sub,
      ← coeff_zero_eq_eval_zero, coeff_zero_F, coeff_zero_S1 h, zero_pow hN0,
      zero_pow hq0] at this
    linear_combination (-1 : E) * this + c * (CharTwo.two_eq_zero : (2 : E) = 0)
  subst hcP
  exact ⟨hc0, h2⟩

end Poly

/-! ## The truncated inverse series -/

section Series

open Classical Polynomial

variable {E : Type*} [Field E] [Fintype E] [CharP E 2] [Algebra (ZMod 2) E]

lemma char2_ident1 {R : Type*} [CommRing R] (h2 : (2 : R) = 0) (Y b B1 C0 : R) :
    ((1 + (b * Y ^ 2 + Y ^ 3 * B1)) * (1 + Y ^ 4 + (b * Y ^ 2 + Y ^ 3 * B1) ^ 2) + Y ^ 6 * C0) *
        (1 + (b * Y ^ 2 + Y ^ 3 * B1) + Y ^ 6 * C0) =
      (1 + Y ^ 4) + Y ^ 8 * (B1^4*Y^4 + B1^3*C0*Y^7 + 4*B1^3*Y^3*b + 2*B1^3*Y +
        3*B1^2*C0*Y^6*b + B1^2*C0*Y^4 + 6*B1^2*Y^2*b^2 + B1^2*Y^2 + 6*B1^2*b +
        3*B1*C0*Y^5*b^2 + B1*C0*Y^5 + 2*B1*C0*Y^3*b + 2*B1*C0*Y + 4*B1*Y*b^3 + 2*B1*Y*b +
        C0^2*Y^4 + C0*Y^4*b^3 + C0*Y^4*b + C0*Y^2*b^2 + C0*Y^2 + 2*C0*b + b^4 + b^2) := by
  have h3 : (3 : R) = 1 := by
    rw [show (3 : R) = 2 + 1 by norm_num, h2, zero_add]
  have h4 : (4 : R) = 0 := by
    rw [show (4 : R) = 2 * 2 by norm_num, h2, zero_mul]
  have h6 : (6 : R) = 0 := by
    rw [show (6 : R) = 2 * 3 by norm_num, h2, zero_mul]
  simp only [h2, h3, h4, h6, zero_mul, mul_zero, zero_add, add_zero, one_mul]
  ring_nf
  simp only [h2, h3, h4, h6, zero_mul, mul_zero, zero_add, add_zero, one_mul]
  ring

lemma char2_ident2 {R : Type*} [CommRing R] (h2 : (2 : R) = 0) (Y b B1 C0 : R) :
    (1 + (b * Y ^ 2 + Y ^ 3 * B1)) * (1 + Y ^ 4 + (b * Y ^ 2 + Y ^ 3 * B1) ^ 2) + Y ^ 6 * C0 =
      (1 + (b * Y ^ 2 + Y ^ 3 * B1) + (1 + b ^ 2) * Y ^ 4) + Y ^ 6 * (B1^3*Y^3 +
        3*B1^2*Y^2*b + B1^2 + 3*B1*Y*b^2 + B1*Y + C0 + b^3 + b) := by
  have h3 : (3 : R) = 1 := by
    rw [show (3 : R) = 2 + 1 by norm_num, h2, zero_add]
  have h4 : (4 : R) = 0 := by
    rw [show (4 : R) = 2 * 2 by norm_num, h2, zero_mul]
  have h6 : (6 : R) = 0 := by
    rw [show (6 : R) = 2 * 3 by norm_num, h2, zero_mul]
  simp only [h2, h3, h4, h6, zero_mul, mul_zero, zero_add, add_zero, one_mul]
  ring_nf
  simp only [h2, h3, h4, h6, zero_mul, mul_zero, zero_add, add_zero, one_mul]
  ring

/-- Normalized coefficients `b_i = p_{2q-1-2^i} / c`. -/
noncomputable def bc (V : Submodule (ZMod 2) E) (k i : ℕ) : E :=
  P V (2 * 2 ^ k - 1 - 2 ^ i) / P V (2 ^ k - 1)

/-- Normalized coefficients `d_i = p_{3q-1-2^i} / c`. -/
noncomputable def dc (V : Submodule (ZMod 2) E) (k i : ℕ) : E :=
  P V (3 * 2 ^ k - 1 - 2 ^ i) / P V (2 ^ k - 1)

noncomputable def Bp (V : Submodule (ZMod 2) E) (k : ℕ) : E[X] :=
  ∑ i ∈ range k, C (bc V k i) * X ^ (2 ^ k - 2 ^ i)

noncomputable def Cp (V : Submodule (ZMod 2) E) (k : ℕ) : E[X] :=
  ∑ i ∈ range k, C (dc V k i) * X ^ (2 * 2 ^ k - 2 ^ i)

lemma two_pow_lt_of_lt {i k : ℕ} (h : i < k) : 2 ^ i < 2 ^ k :=
  Nat.pow_lt_pow_right (by norm_num) h

lemma two_pow_le_of_le {i k : ℕ} (h : i ≤ k) : 2 ^ i ≤ 2 ^ k :=
  Nat.pow_le_pow_right (by norm_num) h

lemma Setup.U_decomp {k : ℕ} {V : Submodule (ZMod 2) E} (h : Setup k V) :
    ∃ W : E[X], C (P V (2 ^ k - 1))⁻¹ * S1 V k = 1 + Bp V k + Cp V k + X ^ (2 * 2 ^ k) * W := by
  have hq := h.q_ge
  have hc := h.card
  have hqq : 16 * 2 ^ k ≤ 2 ^ k * 2 ^ k := Nat.mul_le_mul_right _ hq
  have hc0 := h.key.1
  set c := P V (2 ^ k - 1) with hcdef
  set L := Fintype.card E - 1 - (2 ^ k - 2) with hL
  have hLsplit : L = 2 * 2 ^ k + (L - 2 * 2 ^ k) := by omega
  obtain ⟨f, hf⟩ : ∃ f : ℕ → E[X], ∀ j, f j = C (P V (2 ^ k - 1 + j) / c) * X ^ j :=
    ⟨_, fun j => rfl⟩
  have hS1 : C c⁻¹ * S1 V k = ∑ j ∈ range L, f j := by
    rw [S1, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [hf, div_eq_mul_inv, C_mul]
    ring
  rw [hS1, hLsplit, sum_range_add]
  refine ⟨∑ j ∈ range (L - 2 * 2 ^ k), C (P V (2 ^ k - 1 + (2 * 2 ^ k + j)) / c) * X ^ j, ?_⟩
  rw [mul_sum]
  refine congrArg₂ (· + ·) ?_ ?_
  swap
  · refine sum_congr rfl fun j _ => ?_
    rw [hf, pow_add]; ring
  -- the head of the series
  set A1 := (range k).image (fun i => 2 ^ k - 2 ^ i) with hA1
  set A2 := (range k).image (fun i => 2 * 2 ^ k - 2 ^ i) with hA2
  have hsub : insert 0 (A1 ∪ A2) ⊆ range (2 * 2 ^ k) := by
    intro j hj
    simp only [hA1, hA2, mem_insert, mem_union, mem_image, mem_range] at hj ⊢
    rcases hj with rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · omega
    · have := two_pow_lt_of_lt hi; have := Nat.two_pow_pos i; ((try generalize 2 ^ i = zi at *) <;> (try generalize 2 ^ j = zj at *) <;> (try generalize 2 ^ k = zk at *) <;> omega)
    · have := two_pow_lt_of_lt hi; have := Nat.two_pow_pos i; ((try generalize 2 ^ i = zi at *) <;> (try generalize 2 ^ j = zj at *) <;> (try generalize 2 ^ k = zk at *) <;> omega)
  have hvanish : ∀ j ∈ range (2 * 2 ^ k), j ∉ insert 0 (A1 ∪ A2) → f j = 0 := by
    intro j hj hjA
    rw [mem_range] at hj
    simp only [hA1, hA2, mem_insert, mem_union, mem_image, mem_range, not_or, not_exists,
      not_and] at hjA
    obtain ⟨hj0, hjA1, hjA2⟩ := hjA
    have hP : P V (2 ^ k - 1 + j) = 0 := by
      apply h.P_zero (by omega) (by omega)
      intro hw
      rcases wt_eq_enum (k := k) (n := 2 ^ k - 1 + j) (by omega) hw with h1 | ⟨i, hi, h2⟩ | ⟨i, hi, h3⟩
      · omega
      · have := two_pow_lt_of_lt hi; have := Nat.two_pow_pos i
        exact hjA1 i hi (by omega)
      · have := two_pow_lt_of_lt hi; have := Nat.two_pow_pos i
        exact hjA2 i hi (by omega)
    rw [hf, hP, zero_div, C_0, zero_mul]
  rw [← sum_subset hsub hvanish]
  have h0 : (0 : ℕ) ∉ A1 ∪ A2 := by
    simp only [hA1, hA2, mem_union, mem_image, mem_range, not_or, not_exists, not_and]
    constructor
    · intro i hi; have := two_pow_lt_of_lt hi; omega
    · intro i hi; have := two_pow_lt_of_lt hi; omega
  have hdisj : Disjoint A1 A2 := by
    rw [disjoint_left]
    simp only [hA1, hA2, mem_image, mem_range, not_exists, not_and]
    rintro _ ⟨i, hi, rfl⟩ j hj he
    have := two_pow_lt_of_lt hi; have := two_pow_lt_of_lt hj
    have := Nat.two_pow_pos i; have := Nat.two_pow_pos j
    omega
  have hinj1 : Set.InjOn (fun i => 2 ^ k - 2 ^ i) (range k : Set ℕ) := by
    intro i hi j hj he
    simp only [coe_range, Set.mem_Iio] at hi hj
    have := two_pow_lt_of_lt hi; have := two_pow_lt_of_lt hj
    have := Nat.two_pow_pos i; have := Nat.two_pow_pos j
    exact Nat.pow_right_injective (le_refl 2) (show 2 ^ i = 2 ^ j by simp only at he; ((try generalize 2 ^ i = zi at *) <;> (try generalize 2 ^ j = zj at *) <;> (try generalize 2 ^ k = zk at *) <;> omega))
  have hinj2 : Set.InjOn (fun i => 2 * 2 ^ k - 2 ^ i) (range k : Set ℕ) := by
    intro i hi j hj he
    simp only [coe_range, Set.mem_Iio] at hi hj
    have := two_pow_lt_of_lt hi; have := two_pow_lt_of_lt hj
    have := Nat.two_pow_pos i; have := Nat.two_pow_pos j
    exact Nat.pow_right_injective (le_refl 2) (show 2 ^ i = 2 ^ j by simp only at he; ((try generalize 2 ^ i = zi at *) <;> (try generalize 2 ^ j = zj at *) <;> (try generalize 2 ^ k = zk at *) <;> omega))
  rw [sum_insert h0, sum_union hdisj, sum_image hinj1, sum_image hinj2, ← add_assoc]
  congr 1
  congr 1
  · rw [hf, add_zero, div_self hc0, C_1, pow_zero, mul_one]
  · rw [Bp]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    have := two_pow_lt_of_lt hi; have := Nat.two_pow_pos i
    rw [hf, bc, show 2 ^ k - 1 + (2 ^ k - 2 ^ i) = 2 * 2 ^ k - 1 - 2 ^ i by ((try generalize 2 ^ i = zi at *) <;> (try generalize 2 ^ j = zj at *) <;> (try generalize 2 ^ k = zk at *) <;> omega)]
  · rw [Cp]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    have := two_pow_lt_of_lt hi; have := Nat.two_pow_pos i
    rw [hf, dc, show 2 ^ k - 1 + (2 * 2 ^ k - 2 ^ i) = 3 * 2 ^ k - 1 - 2 ^ i by ((try generalize 2 ^ i = zi at *) <;> (try generalize 2 ^ j = zj at *) <;> (try generalize 2 ^ k = zk at *) <;> omega)]

lemma Setup.pow_facts {k : ℕ} {V : Submodule (ZMod 2) E} (h : Setup k V) :
    2 ^ k = 4 * 2 ^ (k - 2) ∧ 2 ^ (k - 1) = 2 * 2 ^ (k - 2) ∧ 4 ≤ 2 ^ (k - 2) := by
  have hk := h.hk
  refine ⟨?_, ?_, ?_⟩
  · rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
  · rw [← pow_succ']; congr 1; omega
  · calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (k - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)

lemma Setup.Bp_split {k : ℕ} {V : Submodule (ZMod 2) E} (h : Setup k V) :
    ∃ B1 : E[X], Bp V k = C (bc V k (k - 1)) * X ^ (2 * 2 ^ (k - 2)) +
      X ^ (3 * 2 ^ (k - 2)) * B1 := by
  obtain ⟨h4, h2, hh⟩ := h.pow_facts
  have hk := h.hk
  have hr : range k = insert (k - 1) (range (k - 1)) := by
    rw [← range_add_one]; congr 1; omega
  refine ⟨∑ i ∈ range (k - 1), C (bc V k i) * X ^ (2 ^ k - 2 ^ i - 3 * 2 ^ (k - 2)), ?_⟩
  rw [Bp, hr, sum_insert (by simp)]
  have h1 : C (bc V k (k - 1)) * X ^ (2 ^ k - 2 ^ (k - 1)) =
      C (bc V k (k - 1)) * X ^ (2 * 2 ^ (k - 2)) := by
    rw [show 2 ^ k - 2 ^ (k - 1) = 2 * 2 ^ (k - 2) by omega]
  have h2 : (∑ i ∈ range (k - 1), C (bc V k i) * X ^ (2 ^ k - 2 ^ i)) =
      X ^ (3 * 2 ^ (k - 2)) * ∑ i ∈ range (k - 1),
        C (bc V k i) * X ^ (2 ^ k - 2 ^ i - 3 * 2 ^ (k - 2)) := by
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    have : 2 ^ i ≤ 2 ^ (k - 2) := two_pow_le_of_le (by omega)
    rw [mul_left_comm, ← pow_add]
    exact congrArg (fun n : ℕ => C (bc V k i) * (X : E[X]) ^ n) (by omega)
  rw [h1, h2]

lemma Setup.Cp_split {k : ℕ} {V : Submodule (ZMod 2) E} (h : Setup k V) :
    ∃ C0 : E[X], Cp V k = X ^ (6 * 2 ^ (k - 2)) * C0 := by
  obtain ⟨h4, h2, hh⟩ := h.pow_facts
  refine ⟨∑ i ∈ range k, C (dc V k i) * X ^ (2 * 2 ^ k - 2 ^ i - 6 * 2 ^ (k - 2)), ?_⟩
  rw [Cp, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  have : 2 ^ i ≤ 2 ^ (k - 1) := two_pow_le_of_le (by omega)
  rw [mul_left_comm, ← pow_add]
  exact congrArg (fun n : ℕ => C (dc V k i) * (X : E[X]) ^ n) (by omega)

/-- The low part `L = 1 + B + a X^q` of `J`, where `a = 1 + b_{k-1}^2`. -/
noncomputable def Lp (V : Submodule (ZMod 2) E) (k : ℕ) : E[X] :=
  1 + Bp V k + C (1 + bc V k (k - 1) ^ 2) * X ^ 2 ^ k

lemma Setup.J_low {k : ℕ} {V : Submodule (ZMod 2) E} (h : Setup k V) :
    ∃ Z : E[X], J V = Lp V k + X ^ (6 * 2 ^ (k - 2)) * Z := by
  obtain ⟨h4, h2, hh⟩ := h.pow_facts
  have hq := h.q_ge
  have hc := h.card
  have hqq : 16 * 2 ^ k ≤ 2 ^ k * 2 ^ k := Nat.mul_le_mul_right _ hq
  obtain ⟨hc0, hkey⟩ := h.key
  obtain ⟨W, hW⟩ := h.U_decomp
  obtain ⟨B1, hB⟩ := h.Bp_split
  obtain ⟨C0, hC⟩ := h.Cp_split
  set c := P V (2 ^ k - 1)
  set b := bc V k (k - 1)
  set Y : E[X] := X ^ 2 ^ (k - 2) with hY
  have hpY : ∀ n : ℕ, (X : E[X]) ^ (n * 2 ^ (k - 2)) = Y ^ n := by
    intro n; rw [hY, ← pow_mul, mul_comm]
  have hXq : (X : E[X]) ^ 2 ^ k = Y ^ 4 := by rw [h4, hpY]
  have hX2q : (X : E[X]) ^ (2 * 2 ^ k) = Y ^ 8 := by rw [h4, ← mul_assoc, hpY]; norm_num
  have hXN : (X : E[X]) ^ (Fintype.card E - 1) =
      X ^ (2 * 2 ^ k) * X ^ (Fintype.card E - 1 - 2 * 2 ^ k) := by
    rw [← pow_add]; congr 1; omega
  rw [hpY, hpY] at hB
  rw [hpY] at hC
  have h2E : (2 : E[X]) = 0 := CharTwo.two_eq_zero
  -- `J (1 + B + C) = (X^N - 1)(X^q + 1) - X^{2q} J W`
  have hJU : J V * (1 + Bp V k + Cp V k) =
      (X ^ (Fintype.card E - 1) - 1) * (X ^ 2 ^ k + 1) - X ^ (2 * 2 ^ k) * (J V * W) := by
    have : J V * (C c⁻¹ * S1 V k) = (X ^ (Fintype.card E - 1) - 1) * (X ^ 2 ^ k + 1) := by
      rw [mul_left_comm, hkey, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hc0, C_1, one_mul]
    rw [hW] at this
    linear_combination this
  set K : E[X] := (1 + Bp V k) * (1 + X ^ 2 ^ k + Bp V k ^ 2) + Cp V k with hK
  obtain ⟨W1, hK1⟩ : ∃ W1 : E[X], K * (1 + Bp V k + Cp V k) =
      1 + X ^ 2 ^ k + X ^ (2 * 2 ^ k) * W1 :=
    ⟨_, by rw [hK, hB, hC, hXq, hX2q]; exact char2_ident1 h2E Y (C b) B1 C0⟩
  obtain ⟨W2, hK2⟩ : ∃ W2 : E[X], K =
      1 + Bp V k + (1 + C b ^ 2) * X ^ 2 ^ k + X ^ (6 * 2 ^ (k - 2)) * W2 :=
    ⟨_, by rw [hK, hB, hC, hXq, hpY]; exact char2_ident2 h2E Y (C b) B1 C0⟩
  -- `X^{2q} ∣ (J - K) (1 + B + C)`
  have hdvd : (X : E[X]) ^ (2 * 2 ^ k) ∣ (J V - K) * (1 + Bp V k + Cp V k) :=
    ⟨X ^ (Fintype.card E - 1 - 2 * 2 ^ k) * (X ^ 2 ^ k + 1) - J V * W - W1, by
      linear_combination hJU - hK1 + (X ^ 2 ^ k + 1) * hXN - (1 + X ^ 2 ^ k) * h2E⟩
  have hndvd : ¬ (X : E[X]) ∣ 1 + Bp V k + Cp V k := by
    intro hd
    have hX : (X : E[X]) ∣ Bp V k + Cp V k := by
      rw [hB, hC]
      have hXY : (X : E[X]) ∣ Y := dvd_pow_self X (by positivity)
      exact dvd_add (dvd_add (dvd_mul_of_dvd_right (dvd_pow hXY (by norm_num)) _)
        (dvd_mul_of_dvd_left (dvd_pow hXY (by norm_num)) _))
        (dvd_mul_of_dvd_left (dvd_pow hXY (by norm_num)) _)
    have : (X : E[X]) ∣ 1 := by
      have := dvd_sub hd hX
      rwa [add_assoc, add_sub_cancel_right] at this
    rw [X_dvd_iff, coeff_one_zero] at this
    exact one_ne_zero this
  obtain ⟨T, hT⟩ := prime_X.pow_dvd_of_dvd_mul_right _ hndvd hdvd
  have hCb : C (1 + b ^ 2) = 1 + C b ^ 2 := by rw [map_add, map_pow, C_1]
  have hsp : (X : E[X]) ^ (2 * 2 ^ k) = X ^ (6 * 2 ^ (k - 2)) * X ^ (2 * 2 ^ (k - 2)) := by
    rw [← pow_add]; congr 1; omega
  refine ⟨W2 + X ^ (2 * 2 ^ (k - 2)) * T, ?_⟩
  rw [Lp]
  linear_combination hT + hK2 - X ^ 2 ^ k * hCb + T * hsp

lemma natDegree_Lp (V : Submodule (ZMod 2) E) (k : ℕ) :
    (Lp V k).natDegree ≤ 2 ^ k := by
  unfold Lp Bp
  refine natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le ?_ ?_) ?_
  · rw [natDegree_one]; exact Nat.zero_le _
  · refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
    exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)
  · exact natDegree_C_mul_X_pow_le _ _

/-- `J = L + X^{3q-2} L(1/X)`. -/
lemma Setup.J_eq {k : ℕ} {V : Submodule (ZMod 2) E} (h : Setup k V) :
    J V = Lp V k + reflect (3 * 2 ^ k - 2) (Lp V k) := by
  obtain ⟨h4, h2, hh⟩ := h.pow_facts
  obtain ⟨Z, hZ⟩ := h.J_low
  have hR := h.reflect_J
  have hdJ := h.natDegree_J
  have hdL := natDegree_Lp V k
  have hlow : ∀ n, n < 6 * 2 ^ (k - 2) → (J V).coeff n = (Lp V k).coeff n := by
    intro n hn
    rw [hZ, coeff_add, coeff_X_pow_mul']
    simp [show ¬ (6 * 2 ^ (k - 2) ≤ n) by omega]
  ext n
  rw [coeff_add, coeff_reflect]
  by_cases hn1 : n < 6 * 2 ^ (k - 2)
  · rw [hlow n hn1, revAt_le (by omega),
      coeff_eq_zero_of_natDegree_lt (p := Lp V k) (n := 3 * 2 ^ k - 2 - n) (by omega), add_zero]
  by_cases hn2 : n ≤ 3 * 2 ^ k - 2
  · rw [← hR, coeff_reflect, revAt_le hn2, hlow _ (by omega),
      coeff_eq_zero_of_natDegree_lt (p := Lp V k) (n := n) (by omega), zero_add]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), revAt_eq_self_of_lt (by omega),
      coeff_eq_zero_of_natDegree_lt (p := Lp V k) (by omega), add_zero]

end Series

/-! ## Translation invariance -/

section Translation

open Classical Polynomial

variable {E : Type*} [Field E] [Fintype E] [CharP E 2] [Algebra (ZMod 2) E]

lemma reflect_sum' {ι : Type*} (N : ℕ) (s : Finset ι) (f : ι → E[X]) :
    reflect N (∑ i ∈ s, f i) = ∑ i ∈ s, reflect N (f i) :=
  map_sum (AddMonoidHom.mk' (reflect N) (fun f g => reflect_add f g N)) f s

/-- The explicit form of `G = X² J`, before translation is used. -/
noncomputable def Gp (V : Submodule (ZMod 2) E) (k : ℕ) : E[X] :=
  X ^ 2 + ∑ i ∈ range k, C (bc V k i) * X ^ (2 ^ k - 2 ^ i + 2) +
    C (1 + bc V k (k - 1) ^ 2) * X ^ (2 ^ k + 2) + X ^ (3 * 2 ^ k) +
    ∑ i ∈ range k, C (bc V k i) * X ^ (2 * 2 ^ k + 2 ^ i) +
    C (1 + bc V k (k - 1) ^ 2) * X ^ (2 * 2 ^ k)

lemma Setup.G_eq {k : ℕ} {V : Submodule (ZMod 2) E} (h : Setup k V) :
    X ^ 2 * J V = Gp V k := by
  obtain ⟨h4, h2, hh⟩ := h.pow_facts
  rw [h.J_eq, Lp, Bp, reflect_add, reflect_add, reflect_one, reflect_sum',
    reflect_C_mul_X_pow, revAt_le (show 2 ^ k ≤ 3 * 2 ^ k - 2 by omega)]
  have hs1 : ∑ i ∈ range k, reflect (3 * 2 ^ k - 2) (C (bc V k i) * X ^ (2 ^ k - 2 ^ i)) =
      ∑ i ∈ range k, C (bc V k i) * X ^ (3 * 2 ^ k - 2 - (2 ^ k - 2 ^ i)) := by
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    have := two_pow_lt_of_lt hi; have := Nat.two_pow_pos i
    rw [reflect_C_mul_X_pow, revAt_le (by ((try generalize 2 ^ i = zi at *) <;> (try generalize 2 ^ j = zj at *) <;> (try generalize 2 ^ k = zk at *) <;> omega))]
  rw [hs1]
  have hA : (X : E[X]) ^ 2 * ∑ i ∈ range k, C (bc V k i) * X ^ (2 ^ k - 2 ^ i) =
      ∑ i ∈ range k, C (bc V k i) * X ^ (2 ^ k - 2 ^ i + 2) := by
    rw [mul_sum]; refine sum_congr rfl fun i _ => ?_
    rw [pow_add]; ring
  have hB : (X : E[X]) ^ 2 * ∑ i ∈ range k, C (bc V k i) * X ^ (3 * 2 ^ k - 2 - (2 ^ k - 2 ^ i)) =
      ∑ i ∈ range k, C (bc V k i) * X ^ (2 * 2 ^ k + 2 ^ i) := by
    rw [mul_sum]; refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    have := two_pow_lt_of_lt hi; have := Nat.two_pow_pos i
    rw [show 2 * 2 ^ k + 2 ^ i = (3 * 2 ^ k - 2 - (2 ^ k - 2 ^ i)) + 2 by ((try generalize 2 ^ i = zi at *) <;> (try generalize 2 ^ j = zj at *) <;> (try generalize 2 ^ k = zk at *) <;> omega), pow_add]
    ring
  have hC1 : (X : E[X]) ^ 2 * X ^ (3 * 2 ^ k - 2) = X ^ (3 * 2 ^ k) := by
    rw [← pow_add, show 2 + (3 * 2 ^ k - 2) = 3 * 2 ^ k by omega]
  have hC2 : (X : E[X]) ^ 2 * (C (1 + bc V k (k - 1) ^ 2) * X ^ (3 * 2 ^ k - 2 - 2 ^ k)) =
      C (1 + bc V k (k - 1) ^ 2) * X ^ (2 * 2 ^ k) := by
    rw [mul_left_comm, ← pow_add]
    exact congrArg (fun n : ℕ => C (1 + bc V k (k - 1) ^ 2) * (X : E[X]) ^ n) (by omega)
  have hC3 : (X : E[X]) ^ 2 * (C (1 + bc V k (k - 1) ^ 2) * X ^ 2 ^ k) =
      C (1 + bc V k (k - 1) ^ 2) * X ^ (2 ^ k + 2) := by
    rw [mul_left_comm, ← pow_add]
    exact congrArg (fun n : ℕ => C (1 + bc V k (k - 1) ^ 2) * (X : E[X]) ^ n) (by omega)
  rw [Gp, mul_add, mul_add, mul_add, mul_add, mul_add, mul_one, hA, hB, hC1, hC2, hC3]
  ring

lemma Setup.G_comp {k : ℕ} {V : Submodule (ZMod 2) E} (h : Setup k V) :
    (Gp V k).comp (X + 1) = Gp V k := by
  rw [← h.G_eq, J, mul_comp, mul_comp, pow_comp, pow_comp, X_comp, F_comp_X_add_one,
    add_comp, X_comp, one_comp]
  have : (X : E[X]) + 1 + 1 = X := by
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  rw [this]
  ring

lemma coeff_comp_monomial (a : E) (e n : ℕ) :
    ((C a * X ^ e : E[X]).comp (X + 1)).coeff n = if bits n ⊆ bits e then a else 0 := by
  rw [mul_comp, C_comp, pow_comp, X_comp, coeff_C_mul]
  conv_lhs => rw [← bs_bits e]
  rw [coeff_X_add_one_pow_bs]
  split_ifs <;> simp

lemma coeff_comp_X_pow (e n : ℕ) :
    ((X ^ e : E[X]).comp (X + 1)).coeff n = if bits n ⊆ bits e then 1 else 0 := by
  have := coeff_comp_monomial (1 : E) e n
  rwa [C_1, one_mul] at this

/-- Coefficientwise form of the translation invariance. -/
lemma Setup.trans_coeff {k : ℕ} {V : Submodule (ZMod 2) E} (h : Setup k V) (n : ℕ) :
    (if bits n ⊆ bits 2 then (1 : E) else 0) +
      ∑ i ∈ range k, (if bits n ⊆ bits (2 ^ k - 2 ^ i + 2) then bc V k i else 0) +
      (if bits n ⊆ bits (2 ^ k + 2) then 1 + bc V k (k - 1) ^ 2 else 0) +
      (if bits n ⊆ bits (3 * 2 ^ k) then 1 else 0) +
      ∑ i ∈ range k, (if bits n ⊆ bits (2 * 2 ^ k + 2 ^ i) then bc V k i else 0) +
      (if bits n ⊆ bits (2 * 2 ^ k) then 1 + bc V k (k - 1) ^ 2 else 0) =
    (if n = 2 then (1 : E) else 0) +
      ∑ i ∈ range k, (if n = 2 ^ k - 2 ^ i + 2 then bc V k i else 0) +
      (if n = 2 ^ k + 2 then 1 + bc V k (k - 1) ^ 2 else 0) +
      (if n = 3 * 2 ^ k then 1 else 0) +
      ∑ i ∈ range k, (if n = 2 * 2 ^ k + 2 ^ i then bc V k i else 0) +
      (if n = 2 * 2 ^ k then 1 + bc V k (k - 1) ^ 2 else 0) := by
  have := congrArg (fun p => p.coeff n) h.G_comp
  simp only [Gp, add_comp, Polynomial.sum_comp, coeff_add, finsetSum_coeff, coeff_comp_monomial,
    coeff_comp_X_pow, coeff_C_mul_X_pow, coeff_X_pow] at this
  convert this using 2

/-! ### Binary digit sets of the exponents -/

lemma bs_Ico {i k : ℕ} (h : i ≤ k) : bs (Ico i k) = 2 ^ k - 2 ^ i := by
  have hu : range i ∪ Ico i k = range k := by
    rw [range_eq_Ico, range_eq_Ico, Ico_union_Ico_eq_Ico (Nat.zero_le _) h]
  have hd : Disjoint (range i) (Ico i k) := by
    rw [range_eq_Ico]; exact Ico_disjoint_Ico_consecutive 0 i k
  have := bs_union hd
  rw [hu, bs_range, bs_range] at this
  have h1 : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  have h2 : 2 ^ i ≤ 2 ^ k := two_pow_le_of_le h
  generalize 2 ^ i = A at *
  generalize 2 ^ k = B at *
  omega

lemma bits_Ico {i k : ℕ} (h : i ≤ k) : bits (2 ^ k - 2 ^ i) = Ico i k := by
  rw [← bs_Ico h, bits_bs]

lemma bits_pair {a b : ℕ} (hab : a ≠ b) : bits (2 ^ a + 2 ^ b) = {a, b} := by
  have : bs {a, b} = 2 ^ a + 2 ^ b := by simp [bs, sum_pair hab]
  rw [← this, bits_bs]

lemma bits_two_pow (a : ℕ) : bits (2 ^ a) = {a} := by
  rw [← bs_singleton, bits_bs]

lemma bits_two : bits 2 = {1} := by
  have := bits_two_pow 1; simpa using this

lemma bits_low_ge2 {i k : ℕ} (hi2 : 2 ≤ i) (hik : i ≤ k) :
    bits (2 ^ k - 2 ^ i + 2) = insert 1 (Ico i k) := by
  have h1 : (1 : ℕ) ∉ Ico i k := by simp; omega
  have : bs (insert 1 (Ico i k)) = 2 ^ k - 2 ^ i + 2 := by
    rw [bs, sum_insert h1, ← bs, bs_Ico hik]; ring
  rw [← this, bits_bs]

lemma bits_low0 {k : ℕ} (hk : 1 ≤ k) : bits (2 ^ k - 2 ^ 0 + 2) = {k, 0} := by
  have : 2 ^ k - 2 ^ 0 + 2 = 2 ^ k + 2 ^ 0 := by
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    simp only [pow_zero]; omega
  rw [this, bits_pair (by omega)]

lemma bits_low1 {k : ℕ} (hk : 1 ≤ k) : bits (2 ^ k - 2 ^ 1 + 2) = {k} := by
  have : 2 ^ k - 2 ^ 1 + 2 = 2 ^ k := by
    have : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := two_pow_le_of_le hk
    omega
  rw [this, bits_two_pow]

lemma bits_q2 {k : ℕ} (hk : 2 ≤ k) : bits (2 ^ k + 2) = {k, 1} := by
  rw [show 2 ^ k + 2 = 2 ^ k + 2 ^ 1 by norm_num, bits_pair (by omega)]

lemma bits_3q (k : ℕ) : bits (3 * 2 ^ k) = {k, k + 1} := by
  rw [show 3 * 2 ^ k = 2 ^ k + 2 ^ (k + 1) by rw [pow_succ]; ring, bits_pair (by omega)]

lemma bits_2q (k : ℕ) : bits (2 * 2 ^ k) = {k + 1} := by
  rw [show 2 * 2 ^ k = 2 ^ (k + 1) by rw [pow_succ]; ring, bits_two_pow]

lemma bits_2q_i {i k : ℕ} (hi : i < k) : bits (2 * 2 ^ k + 2 ^ i) = {k + 1, i} := by
  rw [show 2 * 2 ^ k = 2 ^ (k + 1) by rw [pow_succ]; ring, bits_pair (by omega)]

lemma ite_eq_zero_of_not_subset {n e : ℕ} (x : E) (h : ¬ bits n ⊆ bits e) :
    (if n = e then x else 0) = 0 := by
  rw [if_neg]; rintro rfl; exact absurd subset_rfl h

lemma Setup.trans_mid {k : ℕ} {V : Submodule (ZMod 2) E} (h : Setup k V) {j : ℕ}
    (hj2 : 2 ≤ j) (hjk : j + 2 ≤ k) :
    ∑ i ∈ range k, (if 2 ≤ i ∧ i ≤ j then bc V k i else 0) = 0 := by
  have hk := h.hk
  have ht := h.trans_coeff (2 ^ k - 2 ^ j)
  rw [bits_Ico (by omega)] at ht
  have hjI : j ∈ Ico j k := by simp; omega
  have hk1I : k - 1 ∈ Ico j k := by simp; omega
  have hn2 : ¬ Ico j k ⊆ bits 2 := by
    intro hs; have := hs hjI
    rw [show (2 : ℕ) = 2 ^ 1 by norm_num, bits_two_pow] at this; simp at this; omega
  have hnq2 : ¬ Ico j k ⊆ bits (2 ^ k + 2) := by
    intro hs; have := hs hjI; rw [bits_q2 (by omega)] at this; simp at this; omega
  have hn3q : ¬ Ico j k ⊆ bits (3 * 2 ^ k) := by
    intro hs; have := hs hjI; rw [bits_3q] at this; simp at this; omega
  have hn2q : ¬ Ico j k ⊆ bits (2 * 2 ^ k) := by
    intro hs; have := hs hjI; rw [bits_2q] at this; simp at this; omega
  have hn2qi : ∀ i ∈ range k, ¬ Ico j k ⊆ bits (2 * 2 ^ k + 2 ^ i) := by
    intro i hi hs; rw [mem_range] at hi
    have h1 := hs hjI; have h2 := hs hk1I
    rw [bits_2q_i hi] at h1 h2; simp at h1 h2; omega
  have hlow : ∀ i ∈ range k, (Ico j k ⊆ bits (2 ^ k - 2 ^ i + 2) ↔ 2 ≤ i ∧ i ≤ j) := by
    intro i hi; rw [mem_range] at hi
    rcases Nat.lt_or_ge i 2 with hi2 | hi2
    · constructor
      · intro hs; have := hs hjI
        interval_cases i
        · rw [bits_low0 (by omega)] at this; simp at this; omega
        · rw [bits_low1 (by omega)] at this; simp at this; omega
      · intro hc; omega
    · rw [bits_low_ge2 hi2 hi.le]
      constructor
      · intro hs; have := hs hjI; simp at this; omega
      · rintro ⟨-, hij⟩ x hx; simp at hx ⊢; omega
  have hlowEq : ∀ i ∈ range k, (if 2 ^ k - 2 ^ j = 2 ^ k - 2 ^ i + 2 then bc V k i else 0) = 0 := by
    intro i hi
    rw [if_neg]
    intro he
    have hs : bits (2 ^ k - 2 ^ i + 2) ⊆ bits (2 ^ k - 2 ^ j) := by rw [he]
    rw [bits_Ico (by omega)] at hs
    rw [mem_range] at hi
    rcases Nat.lt_or_ge i 2 with hi2 | hi2
    · interval_cases i
      · rw [bits_low0 (by omega)] at hs
        have := hs (show k ∈ ({k, 0} : Finset ℕ) by simp); simp at this
      · rw [bits_low1 (by omega)] at hs
        have := hs (show k ∈ ({k} : Finset ℕ) by simp); simp at this
    · rw [bits_low_ge2 hi2 hi.le] at hs
      have := hs (show 1 ∈ insert 1 (Ico i k) by simp); simp at this; omega
  rw [if_neg hn2, if_neg hnq2, if_neg hn3q, if_neg hn2q,
    ite_eq_zero_of_not_subset _ (by rw [bits_Ico (by omega)]; exact hn2),
    ite_eq_zero_of_not_subset _ (by rw [bits_Ico (by omega)]; exact hnq2),
    ite_eq_zero_of_not_subset _ (by rw [bits_Ico (by omega)]; exact hn3q),
    ite_eq_zero_of_not_subset _ (by rw [bits_Ico (by omega)]; exact hn2q),
    sum_congr rfl hlowEq,
    sum_congr rfl (fun i hi => ite_eq_zero_of_not_subset _
      (by rw [bits_Ico (by omega)]; exact hn2qi i hi)),
    sum_congr rfl (fun i hi => if_neg (hn2qi i hi))] at ht
  simp only [sum_const_zero, add_zero, zero_add] at ht
  refine Eq.trans ?_ ht
  refine sum_congr rfl fun i hi => ?_
  exact if_congr (hlow i hi).symm rfl rfl

lemma Setup.trans_q {k : ℕ} {V : Submodule (ZMod 2) E} (h : Setup k V) :
    bc V k 0 = bc V k (k - 1) ^ 2 := by
  have hk := h.hk
  have ht := h.trans_coeff (2 ^ k)
  rw [bits_two_pow] at ht
  have hm0 : (0 : ℕ) ∈ range k := by simp; omega
  have hm1 : (1 : ℕ) ∈ range k := by simp; omega
  have hS1 : ∑ i ∈ range k, (if {k} ⊆ bits (2 ^ k - 2 ^ i + 2) then bc V k i else 0) =
      bc V k 0 + bc V k 1 := by
    rw [sum_eq_add_of_mem 0 1 hm0 hm1 (by norm_num)]
    · rw [bits_low0 (by omega), bits_low1 (by omega)]; simp
    · rintro c hc ⟨hc0, hc1⟩
      rw [mem_range] at hc
      rw [bits_low_ge2 (by omega) hc.le, if_neg]
      simp; omega
  have hS2 : ∑ i ∈ range k, (if {k} ⊆ bits (2 * 2 ^ k + 2 ^ i) then bc V k i else 0) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    rw [mem_range] at hi
    rw [bits_2q_i hi, if_neg]; simp; omega
  have hR1 : ∑ i ∈ range k, (if 2 ^ k = 2 ^ k - 2 ^ i + 2 then bc V k i else 0) = bc V k 1 := by
    rw [sum_eq_single 1]
    · rw [if_pos]; have := h.q_ge; norm_num; omega
    · intro c hc hc1
      rw [if_neg]
      intro he
      have : 2 ^ c = 2 ^ 1 := by
        have := two_pow_lt_of_lt (mem_range.1 hc); have := Nat.two_pow_pos c; norm_num; omega
      exact hc1 (Nat.pow_right_injective (le_refl 2) this)
    · intro h1; exact absurd hm1 h1
  have hR2 : ∑ i ∈ range k, (if 2 ^ k = 2 * 2 ^ k + 2 ^ i then bc V k i else 0) = 0 := by
    refine sum_eq_zero fun i _ => ?_
    rw [if_neg]; have := Nat.two_pow_pos i; have := Nat.two_pow_pos k; omega
  have hq := h.q_ge
  rw [hS1, hS2, hR1, hR2, bits_2q, bits_3q, bits_q2 (by omega), bits_two] at ht
  simp only [singleton_subset_iff, mem_singleton, mem_insert] at ht
  have e1 : ¬ k = 1 := by omega
  have e2 : ¬ k = k + 1 := by omega
  have e3 : ¬ 2 ^ k = 2 := by omega
  have e4 : ¬ 2 ^ k = 2 ^ k + 2 := by omega
  have e5 : ¬ 2 ^ k = 3 * 2 ^ k := by omega
  have e6 : ¬ 2 ^ k = 2 * 2 ^ k := by omega
  simp only [e1, e2, e3, e4, e5, e6, or_false,
    ite_true, ite_false, add_zero, zero_add] at ht
  linear_combination ht - (bc V k (k - 1) ^ 2 + 1) * (CharTwo.two_eq_zero : (2 : E) = 0)

lemma Setup.trans_2q {k : ℕ} {V : Submodule (ZMod 2) E} (h : Setup k V) :
    1 + ∑ i ∈ range k, bc V k i = 0 := by
  have hk := h.hk
  have hq := h.q_ge
  have ht := h.trans_coeff (2 * 2 ^ k)
  rw [bits_2q] at ht
  have hlow : ∀ i ∈ range k, ¬ {k + 1} ⊆ bits (2 ^ k - 2 ^ i + 2) := by
    intro i hi hs
    rw [mem_range] at hi
    rw [singleton_subset_iff] at hs
    rcases Nat.lt_or_ge i 2 with hi2 | hi2
    · interval_cases i
      · rw [bits_low0 (by omega)] at hs; simp at hs
      · rw [bits_low1 (by omega)] at hs; simp at hs
    · rw [bits_low_ge2 hi2 hi.le] at hs; simp at hs; omega
  have hS1 : ∑ i ∈ range k, (if {k + 1} ⊆ bits (2 ^ k - 2 ^ i + 2) then bc V k i else 0) = 0 :=
    sum_eq_zero fun i hi => if_neg (hlow i hi)
  have hR1 : ∑ i ∈ range k, (if 2 * 2 ^ k = 2 ^ k - 2 ^ i + 2 then bc V k i else 0) = 0 :=
    sum_eq_zero fun i hi => ite_eq_zero_of_not_subset _ (by rw [bits_2q]; exact hlow i hi)
  have hS2 : ∑ i ∈ range k, (if {k + 1} ⊆ bits (2 * 2 ^ k + 2 ^ i) then bc V k i else 0) =
      ∑ i ∈ range k, bc V k i := by
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [bits_2q_i hi, if_pos]; simp
  have hR2 : ∑ i ∈ range k, (if 2 * 2 ^ k = 2 * 2 ^ k + 2 ^ i then bc V k i else 0) = 0 := by
    refine sum_eq_zero fun i _ => ?_
    rw [if_neg]; have := Nat.two_pow_pos i; omega
  rw [hS1, hS2, hR1, hR2, bits_3q, bits_q2 (by omega), bits_two] at ht
  simp only [singleton_subset_iff, mem_singleton, mem_insert] at ht
  have e1 : ¬ k + 1 = 1 := by omega
  have e2 : ¬ k + 1 = k := by omega
  have e3 : ¬ 2 * 2 ^ k = 2 := by omega
  have e4 : ¬ 2 * 2 ^ k = 2 ^ k + 2 := by omega
  have e5 : ¬ 2 * 2 ^ k = 3 * 2 ^ k := by omega
  simp only [e1, e2, e3, e4, e5, or_false, or_true,
    ite_true, ite_false, add_zero, zero_add] at ht
  linear_combination ht

end Translation

/-! ## The relations between the four surviving coefficients -/

section Relations

open Classical Polynomial

variable {E : Type*} [Field E] [Fintype E] [CharP E 2] [Algebra (ZMod 2) E]

lemma Setup.b_mid {k : ℕ} {V : Submodule (ZMod 2) E} (h : Setup k V) :
    ∀ j, 2 ≤ j → j + 2 ≤ k → bc V k j = 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj2 hjk
    have ht := h.trans_mid hj2 hjk
    rw [sum_eq_single j] at ht
    · rw [if_pos ⟨hj2, le_rfl⟩] at ht; exact ht
    · intro i hi hij
      by_cases hc : 2 ≤ i ∧ i ≤ j
      · rw [if_pos hc]; exact ih i (lt_of_le_of_ne hc.2 hij) hc.1 (by omega)
      · exact if_neg hc
    · intro hj; exact absurd (mem_range.2 (by omega)) hj

lemma Setup.sum_bc {k : ℕ} {V : Submodule (ZMod 2) E} (h : Setup k V) :
    ∑ i ∈ range k, bc V k i = bc V k 0 + bc V k 1 + bc V k (k - 1) := by
  have hk := h.hk
  have hsub : ({0, 1, k - 1} : Finset ℕ) ⊆ range k := by
    intro x hx; simp at hx; simp; omega
  rw [← sum_subset hsub]
  · rw [sum_insert (by simp; omega), sum_insert (by simp; omega), sum_singleton, add_assoc]
  · intro i hi hni
    simp at hi hni
    exact h.b_mid i (by omega) (by omega)

lemma Setup.sum_bc_fun {k : ℕ} {V : Submodule (ZMod 2) E} (h : Setup k V) (f : ℕ → E[X]) :
    ∑ i ∈ range k, C (bc V k i) * f i =
      C (bc V k 0) * f 0 + C (bc V k 1) * f 1 + C (bc V k (k - 1)) * f (k - 1) := by
  have hk := h.hk
  have hsub : ({0, 1, k - 1} : Finset ℕ) ⊆ range k := by
    intro x hx; simp at hx; simp; omega
  rw [← sum_subset hsub]
  · rw [sum_insert (by simp; omega), sum_insert (by simp; omega), sum_singleton, add_assoc]
  · intro i hi hni
    simp at hi hni
    rw [h.b_mid i (by omega) (by omega), C_0, zero_mul]

lemma Setup.bc0_eq {k : ℕ} {V : Submodule (ZMod 2) E} (h : Setup k V) :
    bc V k 0 = P V (2 ^ k - 1) := by
  have hc0 := h.key.1
  have hq := h.q_ge
  rw [bc, pow_zero, show 2 * 2 ^ k - 1 - 1 = (2 ^ k - 1) * 2 ^ 1 by omega, ← P_frob, pow_one,
    sq, mul_div_assoc, div_self hc0, mul_one]

lemma Setup.c_frob {k : ℕ} {V : Submodule (ZMod 2) E} (h : Setup k V) :
    P V (2 ^ k - 1) ^ 2 ^ k = P V (2 ^ k - 1) := by
  have hq := h.q_ge
  have hc := h.card
  have hqq : 16 * 2 ^ k ≤ 2 ^ k * 2 ^ k := Nat.mul_le_mul_right _ hq
  rw [P_frob, ← P_inv V (j := 2 ^ k - 1) (by omega)]
  congr 1
  rw [hc, Nat.sub_mul, one_mul]
  omega

lemma Setup.d_ne_zero {k : ℕ} {V : Submodule (ZMod 2) E} (h : Setup k V) : bc V k 1 ≠ 0 := by
  obtain ⟨h4, h2, hh⟩ := h.pow_facts
  have hc0 := h.key.1
  have hc := h.card
  intro hd
  have hP : P V (2 * 2 ^ k - 1 - 2 ^ 1) = 0 := by
    rw [bc, div_eq_zero_iff] at hd
    exact hd.resolve_right hc0
  have hfr := P_frob V (2 * 2 ^ k - 1 - 2 ^ 1) (k - 1)
  rw [hP, zero_pow (by positivity)] at hfr
  have harith : (2 * 2 ^ k - 1 - 2 ^ 1) * 2 ^ (k - 1) =
      Fintype.card E - 1 - (2 * 2 ^ k - 1 - 2 ^ (k - 1)) := by
    rw [hc, h4, h2]
    generalize 2 ^ (k - 2) = t at *
    have e1 : (2 * (4 * t) - 1 - 2 ^ 1) * (2 * t) = 16 * (t * t) - 6 * t := by
      rw [pow_one, Nat.sub_sub, show 1 + 2 = 3 from rfl, Nat.sub_mul]; ring_nf
    have e2 : 4 * t * (4 * t) = 16 * (t * t) := by ring
    rw [e1, e2]
    have ht4 : 4 ≤ t := hh
    have h6 : 6 * t ≤ (4 * t) * t := Nat.mul_le_mul_right t (by omega)
    have h4 : 4 * t ≤ 16 * t := Nat.mul_le_mul_right t (by norm_num)
    have : 6 * t ≤ 16 * (t * t) :=
      h6.trans ((Nat.mul_le_mul_right t h4).trans_eq (by ring))
    omega
  have hle : 2 * 2 ^ k - 1 - 2 ^ (k - 1) ≤ Fintype.card E - 1 := by
    have hq := h.q_ge
    have hqq : 16 * 2 ^ k ≤ 2 ^ k * 2 ^ k := Nat.mul_le_mul_right _ hq
    rw [hc]; omega
  rw [harith, P_inv V hle] at hfr
  have hb : bc V k (k - 1) = 0 := by rw [bc, ← hfr, zero_div]
  have := h.trans_q
  rw [hb, h.bc0_eq] at this
  exact hc0 (by rw [this]; ring)

lemma Setup.b_frob {k : ℕ} {V : Submodule (ZMod 2) E} (h : Setup k V) :
    bc V k (k - 1) ^ 2 ^ k = bc V k (k - 1) := by
  have hq := h.trans_q
  rw [h.bc0_eq] at hq
  have hc := h.c_frob
  rw [hq, ← pow_mul, mul_comm, pow_mul] at hc
  -- squaring is injective in characteristic two
  have hsq : (bc V k (k - 1) ^ 2 ^ k - bc V k (k - 1)) ^ 2 = 0 := by
    rw [sub_sq, hc]
    linear_combination (bc V k (k - 1) ^ 2 - bc V k (k - 1) ^ 2 ^ k * bc V k (k - 1)) *
      (CharTwo.two_eq_zero : (2 : E) = 0)
  exact sub_eq_zero.1 (pow_eq_zero_iff (by norm_num) |>.1 hsq)

lemma Setup.d_eq {k : ℕ} {V : Submodule (ZMod 2) E} (h : Setup k V) :
    bc V k 1 = 1 + bc V k (k - 1) + bc V k (k - 1) ^ 2 := by
  have h1 := h.trans_2q
  rw [h.sum_bc, h.trans_q] at h1
  linear_combination h1 - (1 + bc V k (k - 1) + bc V k (k - 1) ^ 2) *
    (CharTwo.two_eq_zero : (2 : E) = 0)

/-- The bivariate polynomial `T(x, y)` of the proof, as a function. -/
def Tf (a b c d x y : E) : E :=
  x ^ 4 + y ^ 6 + c * (x ^ 2 * y ^ 2 + x ^ 2 * y ^ 4) + d * (y ^ 2 + x ^ 4 * y ^ 4) +
    b * (x ^ 4 * y + y ^ 5) + a * (x ^ 4 * y ^ 2 + y ^ 4)

lemma pow_split (x : E) (n q α β : ℕ) (h : 2 * n = q * α + β) :
    (x ^ 2) ^ n = (x ^ q) ^ α * x ^ β := by
  rw [← pow_mul, ← pow_mul, ← pow_add, h]

lemma Setup.eval_Gp {k : ℕ} {V : Submodule (ZMod 2) E} (h : Setup k V) (x : E) :
    eval (x ^ 2) (Gp V k) = Tf (1 + bc V k (k - 1) ^ 2) (bc V k (k - 1)) (bc V k 0) (bc V k 1)
      x (x ^ 2 ^ k) := by
  obtain ⟨h4, h2, hh⟩ := h.pow_facts
  rw [Gp, h.sum_bc_fun (fun i => X ^ (2 ^ k - 2 ^ i + 2)),
    h.sum_bc_fun (fun i => X ^ (2 * 2 ^ k + 2 ^ i))]
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C]
  have e0 : (x ^ 2) ^ 2 = (x ^ 2 ^ k) ^ 0 * x ^ 4 := pow_split x _ _ _ _ (by omega)
  have e1 : (x ^ 2) ^ (2 ^ k - 2 ^ 0 + 2) = (x ^ 2 ^ k) ^ 2 * x ^ 2 :=
    pow_split x _ _ _ _ (by rw [pow_zero]; omega)
  have e2 : (x ^ 2) ^ (2 ^ k - 2 ^ 1 + 2) = (x ^ 2 ^ k) ^ 2 * x ^ 0 :=
    pow_split x _ _ _ _ (by rw [pow_one]; omega)
  have e3 : (x ^ 2) ^ (2 ^ k - 2 ^ (k - 1) + 2) = (x ^ 2 ^ k) ^ 1 * x ^ 4 :=
    pow_split x _ _ _ _ (by omega)
  have e4 : (x ^ 2) ^ (2 ^ k + 2) = (x ^ 2 ^ k) ^ 2 * x ^ 4 := pow_split x _ _ _ _ (by omega)
  have e5 : (x ^ 2) ^ (3 * 2 ^ k) = (x ^ 2 ^ k) ^ 6 * x ^ 0 := pow_split x _ _ _ _ (by omega)
  have e6 : (x ^ 2) ^ (2 * 2 ^ k + 2 ^ 0) = (x ^ 2 ^ k) ^ 4 * x ^ 2 :=
    pow_split x _ _ _ _ (by rw [pow_zero]; omega)
  have e7 : (x ^ 2) ^ (2 * 2 ^ k + 2 ^ 1) = (x ^ 2 ^ k) ^ 4 * x ^ 4 :=
    pow_split x _ _ _ _ (by rw [pow_one]; omega)
  have e8 : (x ^ 2) ^ (2 * 2 ^ k + 2 ^ (k - 1)) = (x ^ 2 ^ k) ^ 5 * x ^ 0 :=
    pow_split x _ _ _ _ (by omega)
  have e9 : (x ^ 2) ^ (2 * 2 ^ k) = (x ^ 2 ^ k) ^ 4 * x ^ 0 := pow_split x _ _ _ _ (by omega)
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, Tf]
  ring

lemma Tf_frob {k : ℕ} (hE : Fintype.card E = 2 ^ k * 2 ^ k) (a b c d x : E)
    (ha : a ^ 2 ^ k = a) (hb : b ^ 2 ^ k = b) (hc : c ^ 2 ^ k = c) (hd : d ^ 2 ^ k = d) :
    Tf a b c d x (x ^ 2 ^ k) ^ 2 ^ k = Tf a b c d (x ^ 2 ^ k) x := by
  have hx : (x ^ 2 ^ k) ^ 2 ^ k = x := by
    rw [← pow_mul, ← hE, FiniteField.pow_card]
  have key : ∀ z : E, z ^ 2 ^ k = iterateFrobenius E 2 k z := fun z => by
    rw [iterateFrobenius_def]
  rw [key (Tf a b c d x (x ^ 2 ^ k)), Tf, Tf]
  simp only [map_add, map_mul, map_pow]
  simp only [← key, ha, hb, hc, hd, hx]

end Relations

/-! ## The ten-row determinant -/

section Determinant

open Polynomial

variable {E : Type*} [Field E]

lemma det_coeff_uniform {n m : ℕ} (A : Matrix (Fin n) (Fin n) E[X])
    (h : ∀ i j, (A i j).natDegree ≤ m) :
    A.det.natDegree ≤ n * m ∧ A.det.coeff (n * m) = (Matrix.of fun i j => (A i j).coeff m).det := by
  have hsgn : ∀ (σ : Equiv.Perm (Fin n)) (p : E[X]),
      Equiv.Perm.sign σ • p = C ((Equiv.Perm.sign σ : ℤ) : E) * p := by
    intro σ p; rw [Units.smul_def, zsmul_eq_mul, C_eq_intCast]
  constructor
  · rw [Matrix.det_apply]
    apply natDegree_sum_le_of_forall_le
    intro σ _
    rw [hsgn]
    refine (natDegree_C_mul_le _ _).trans ?_
    refine le_trans (natDegree_prod_le univ (fun i => A (σ i) i)) ?_
    calc ∑ i, natDegree (A (σ i) i) ≤ ∑ _i : Fin n, m := sum_le_sum fun i _ => h _ _
      _ = n * m := by simp
  · rw [Matrix.det_apply, Matrix.det_apply, finsetSum_coeff]
    refine sum_congr rfl fun σ _ => ?_
    rw [hsgn, coeff_C_mul, Units.smul_def, zsmul_eq_mul]
    congr 1
    have := coeff_prod_of_natDegree_le (s := univ) (fun i => A (σ i) i) m (fun i _ => h _ _)
    rw [card_univ, Fintype.card_fin] at this
    rw [this]
    rfl

noncomputable def S0 (a b c d : E) : E[X] := X ^ 6 + C d * X ^ 2 + C b * X ^ 5 + C a * X ^ 4
noncomputable def S0' (a b c d : E) : E[X] := X ^ 4 + C d + C b * X ^ 3 + C a * X ^ 2
noncomputable def S2 (a b c d : E) : E[X] := C c * X ^ 2 + C c * X ^ 4
noncomputable def S4 (a b c d : E) : E[X] := 1 + C d * X ^ 4 + C b * X + C a * X ^ 2
noncomputable def T0 (a b c d : E) : E[X] := X ^ 4
noncomputable def T0' (a b c d : E) : E[X] := X ^ 2
noncomputable def T1 (a b c d : E) : E[X] := C b * X ^ 4
noncomputable def T1' (a b c d : E) : E[X] := C b * X ^ 2
noncomputable def T2 (a b c d : E) : E[X] := C c * X ^ 2 + C d + C a * X ^ 4
noncomputable def T4 (a b c d : E) : E[X] := C c * X ^ 2 + C d * X ^ 4 + C a
noncomputable def T5 (a b c d : E) : E[X] := C b
noncomputable def T6 (a b c d : E) : E[X] := 1

/-- The ten-row resultant matrix, with columns `0` and `1` divided by `X²`. -/
noncomputable def Nm (a b c d : E) : Matrix (Fin 10) (Fin 10) E[X] :=
  Matrix.of ![
    ![S0' a b c d, 0, S2 a b c d, 0, S4 a b c d, 0, 0, 0, 0, 0],
    ![0, S0' a b c d, 0, S2 a b c d, 0, S4 a b c d, 0, 0, 0, 0],
    ![0, 0, S0 a b c d, 0, S2 a b c d, 0, S4 a b c d, 0, 0, 0],
    ![0, 0, 0, S0 a b c d, 0, S2 a b c d, 0, S4 a b c d, 0, 0],
    ![T0' a b c d, T1' a b c d, T2 a b c d, 0, T4 a b c d, T5 a b c d, T6 a b c d, 0, 0, 0],
    ![0, T0' a b c d, T1 a b c d, T2 a b c d, 0, T4 a b c d, T5 a b c d, T6 a b c d, 0, 0],
    ![0, 0, T0 a b c d, T1 a b c d, T2 a b c d, 0, T4 a b c d, T5 a b c d, T6 a b c d, 0],
    ![0, 0, 0, T0 a b c d, T1 a b c d, T2 a b c d, 0, T4 a b c d, T5 a b c d, T6 a b c d],
    ![0, 0, 0, 0, S0 a b c d, 0, S2 a b c d, 0, S4 a b c d, 0],
    ![0, 0, 0, 0, 0, S0 a b c d, 0, S2 a b c d, 0, S4 a b c d]]

/-- Row shifts. -/
def sh : Fin 10 → ℕ := ![0, 0, 0, 0, 2, 2, 2, 2, 0, 0]

/-- Column shifts. -/
def ch : Fin 10 → ℕ := ![2, 2, 0, 0, 0, 0, 0, 0, 2, 2]
@[simp] lemma sh_0 : sh 0 = 0 := rfl
@[simp] lemma sh_1 : sh 1 = 0 := rfl
@[simp] lemma sh_2 : sh 2 = 0 := rfl
@[simp] lemma sh_3 : sh 3 = 0 := rfl
@[simp] lemma sh_4 : sh 4 = 2 := rfl
@[simp] lemma sh_5 : sh 5 = 2 := rfl
@[simp] lemma sh_6 : sh 6 = 2 := rfl
@[simp] lemma sh_7 : sh 7 = 2 := rfl
@[simp] lemma sh_8 : sh 8 = 0 := rfl
@[simp] lemma sh_9 : sh 9 = 0 := rfl
@[simp] lemma ch_0 : ch 0 = 2 := rfl
@[simp] lemma ch_1 : ch 1 = 2 := rfl
@[simp] lemma ch_2 : ch 2 = 0 := rfl
@[simp] lemma ch_3 : ch 3 = 0 := rfl
@[simp] lemma ch_4 : ch 4 = 0 := rfl
@[simp] lemma ch_5 : ch 5 = 0 := rfl
@[simp] lemma ch_6 : ch 6 = 0 := rfl
@[simp] lemma ch_7 : ch 7 = 0 := rfl
@[simp] lemma ch_8 : ch 8 = 2 := rfl
@[simp] lemma ch_9 : ch 9 = 2 := rfl

@[simp] lemma Nm_apply_0_0 (a b c d : E) : Nm a b c d 0 0 = S0' a b c d := rfl
@[simp] lemma Nm_apply_0_1 (a b c d : E) : Nm a b c d 0 1 = 0 := rfl
@[simp] lemma Nm_apply_0_2 (a b c d : E) : Nm a b c d 0 2 = S2 a b c d := rfl
@[simp] lemma Nm_apply_0_3 (a b c d : E) : Nm a b c d 0 3 = 0 := rfl
@[simp] lemma Nm_apply_0_4 (a b c d : E) : Nm a b c d 0 4 = S4 a b c d := rfl
@[simp] lemma Nm_apply_0_5 (a b c d : E) : Nm a b c d 0 5 = 0 := rfl
@[simp] lemma Nm_apply_0_6 (a b c d : E) : Nm a b c d 0 6 = 0 := rfl
@[simp] lemma Nm_apply_0_7 (a b c d : E) : Nm a b c d 0 7 = 0 := rfl
@[simp] lemma Nm_apply_0_8 (a b c d : E) : Nm a b c d 0 8 = 0 := rfl
@[simp] lemma Nm_apply_0_9 (a b c d : E) : Nm a b c d 0 9 = 0 := rfl
@[simp] lemma Nm_apply_1_0 (a b c d : E) : Nm a b c d 1 0 = 0 := rfl
@[simp] lemma Nm_apply_1_1 (a b c d : E) : Nm a b c d 1 1 = S0' a b c d := rfl
@[simp] lemma Nm_apply_1_2 (a b c d : E) : Nm a b c d 1 2 = 0 := rfl
@[simp] lemma Nm_apply_1_3 (a b c d : E) : Nm a b c d 1 3 = S2 a b c d := rfl
@[simp] lemma Nm_apply_1_4 (a b c d : E) : Nm a b c d 1 4 = 0 := rfl
@[simp] lemma Nm_apply_1_5 (a b c d : E) : Nm a b c d 1 5 = S4 a b c d := rfl
@[simp] lemma Nm_apply_1_6 (a b c d : E) : Nm a b c d 1 6 = 0 := rfl
@[simp] lemma Nm_apply_1_7 (a b c d : E) : Nm a b c d 1 7 = 0 := rfl
@[simp] lemma Nm_apply_1_8 (a b c d : E) : Nm a b c d 1 8 = 0 := rfl
@[simp] lemma Nm_apply_1_9 (a b c d : E) : Nm a b c d 1 9 = 0 := rfl
@[simp] lemma Nm_apply_2_0 (a b c d : E) : Nm a b c d 2 0 = 0 := rfl
@[simp] lemma Nm_apply_2_1 (a b c d : E) : Nm a b c d 2 1 = 0 := rfl
@[simp] lemma Nm_apply_2_2 (a b c d : E) : Nm a b c d 2 2 = S0 a b c d := rfl
@[simp] lemma Nm_apply_2_3 (a b c d : E) : Nm a b c d 2 3 = 0 := rfl
@[simp] lemma Nm_apply_2_4 (a b c d : E) : Nm a b c d 2 4 = S2 a b c d := rfl
@[simp] lemma Nm_apply_2_5 (a b c d : E) : Nm a b c d 2 5 = 0 := rfl
@[simp] lemma Nm_apply_2_6 (a b c d : E) : Nm a b c d 2 6 = S4 a b c d := rfl
@[simp] lemma Nm_apply_2_7 (a b c d : E) : Nm a b c d 2 7 = 0 := rfl
@[simp] lemma Nm_apply_2_8 (a b c d : E) : Nm a b c d 2 8 = 0 := rfl
@[simp] lemma Nm_apply_2_9 (a b c d : E) : Nm a b c d 2 9 = 0 := rfl
@[simp] lemma Nm_apply_3_0 (a b c d : E) : Nm a b c d 3 0 = 0 := rfl
@[simp] lemma Nm_apply_3_1 (a b c d : E) : Nm a b c d 3 1 = 0 := rfl
@[simp] lemma Nm_apply_3_2 (a b c d : E) : Nm a b c d 3 2 = 0 := rfl
@[simp] lemma Nm_apply_3_3 (a b c d : E) : Nm a b c d 3 3 = S0 a b c d := rfl
@[simp] lemma Nm_apply_3_4 (a b c d : E) : Nm a b c d 3 4 = 0 := rfl
@[simp] lemma Nm_apply_3_5 (a b c d : E) : Nm a b c d 3 5 = S2 a b c d := rfl
@[simp] lemma Nm_apply_3_6 (a b c d : E) : Nm a b c d 3 6 = 0 := rfl
@[simp] lemma Nm_apply_3_7 (a b c d : E) : Nm a b c d 3 7 = S4 a b c d := rfl
@[simp] lemma Nm_apply_3_8 (a b c d : E) : Nm a b c d 3 8 = 0 := rfl
@[simp] lemma Nm_apply_3_9 (a b c d : E) : Nm a b c d 3 9 = 0 := rfl
@[simp] lemma Nm_apply_4_0 (a b c d : E) : Nm a b c d 4 0 = T0' a b c d := rfl
@[simp] lemma Nm_apply_4_1 (a b c d : E) : Nm a b c d 4 1 = T1' a b c d := rfl
@[simp] lemma Nm_apply_4_2 (a b c d : E) : Nm a b c d 4 2 = T2 a b c d := rfl
@[simp] lemma Nm_apply_4_3 (a b c d : E) : Nm a b c d 4 3 = 0 := rfl
@[simp] lemma Nm_apply_4_4 (a b c d : E) : Nm a b c d 4 4 = T4 a b c d := rfl
@[simp] lemma Nm_apply_4_5 (a b c d : E) : Nm a b c d 4 5 = T5 a b c d := rfl
@[simp] lemma Nm_apply_4_6 (a b c d : E) : Nm a b c d 4 6 = T6 a b c d := rfl
@[simp] lemma Nm_apply_4_7 (a b c d : E) : Nm a b c d 4 7 = 0 := rfl
@[simp] lemma Nm_apply_4_8 (a b c d : E) : Nm a b c d 4 8 = 0 := rfl
@[simp] lemma Nm_apply_4_9 (a b c d : E) : Nm a b c d 4 9 = 0 := rfl
@[simp] lemma Nm_apply_5_0 (a b c d : E) : Nm a b c d 5 0 = 0 := rfl
@[simp] lemma Nm_apply_5_1 (a b c d : E) : Nm a b c d 5 1 = T0' a b c d := rfl
@[simp] lemma Nm_apply_5_2 (a b c d : E) : Nm a b c d 5 2 = T1 a b c d := rfl
@[simp] lemma Nm_apply_5_3 (a b c d : E) : Nm a b c d 5 3 = T2 a b c d := rfl
@[simp] lemma Nm_apply_5_4 (a b c d : E) : Nm a b c d 5 4 = 0 := rfl
@[simp] lemma Nm_apply_5_5 (a b c d : E) : Nm a b c d 5 5 = T4 a b c d := rfl
@[simp] lemma Nm_apply_5_6 (a b c d : E) : Nm a b c d 5 6 = T5 a b c d := rfl
@[simp] lemma Nm_apply_5_7 (a b c d : E) : Nm a b c d 5 7 = T6 a b c d := rfl
@[simp] lemma Nm_apply_5_8 (a b c d : E) : Nm a b c d 5 8 = 0 := rfl
@[simp] lemma Nm_apply_5_9 (a b c d : E) : Nm a b c d 5 9 = 0 := rfl
@[simp] lemma Nm_apply_6_0 (a b c d : E) : Nm a b c d 6 0 = 0 := rfl
@[simp] lemma Nm_apply_6_1 (a b c d : E) : Nm a b c d 6 1 = 0 := rfl
@[simp] lemma Nm_apply_6_2 (a b c d : E) : Nm a b c d 6 2 = T0 a b c d := rfl
@[simp] lemma Nm_apply_6_3 (a b c d : E) : Nm a b c d 6 3 = T1 a b c d := rfl
@[simp] lemma Nm_apply_6_4 (a b c d : E) : Nm a b c d 6 4 = T2 a b c d := rfl
@[simp] lemma Nm_apply_6_5 (a b c d : E) : Nm a b c d 6 5 = 0 := rfl
@[simp] lemma Nm_apply_6_6 (a b c d : E) : Nm a b c d 6 6 = T4 a b c d := rfl
@[simp] lemma Nm_apply_6_7 (a b c d : E) : Nm a b c d 6 7 = T5 a b c d := rfl
@[simp] lemma Nm_apply_6_8 (a b c d : E) : Nm a b c d 6 8 = T6 a b c d := rfl
@[simp] lemma Nm_apply_6_9 (a b c d : E) : Nm a b c d 6 9 = 0 := rfl
@[simp] lemma Nm_apply_7_0 (a b c d : E) : Nm a b c d 7 0 = 0 := rfl
@[simp] lemma Nm_apply_7_1 (a b c d : E) : Nm a b c d 7 1 = 0 := rfl
@[simp] lemma Nm_apply_7_2 (a b c d : E) : Nm a b c d 7 2 = 0 := rfl
@[simp] lemma Nm_apply_7_3 (a b c d : E) : Nm a b c d 7 3 = T0 a b c d := rfl
@[simp] lemma Nm_apply_7_4 (a b c d : E) : Nm a b c d 7 4 = T1 a b c d := rfl
@[simp] lemma Nm_apply_7_5 (a b c d : E) : Nm a b c d 7 5 = T2 a b c d := rfl
@[simp] lemma Nm_apply_7_6 (a b c d : E) : Nm a b c d 7 6 = 0 := rfl
@[simp] lemma Nm_apply_7_7 (a b c d : E) : Nm a b c d 7 7 = T4 a b c d := rfl
@[simp] lemma Nm_apply_7_8 (a b c d : E) : Nm a b c d 7 8 = T5 a b c d := rfl
@[simp] lemma Nm_apply_7_9 (a b c d : E) : Nm a b c d 7 9 = T6 a b c d := rfl
@[simp] lemma Nm_apply_8_0 (a b c d : E) : Nm a b c d 8 0 = 0 := rfl
@[simp] lemma Nm_apply_8_1 (a b c d : E) : Nm a b c d 8 1 = 0 := rfl
@[simp] lemma Nm_apply_8_2 (a b c d : E) : Nm a b c d 8 2 = 0 := rfl
@[simp] lemma Nm_apply_8_3 (a b c d : E) : Nm a b c d 8 3 = 0 := rfl
@[simp] lemma Nm_apply_8_4 (a b c d : E) : Nm a b c d 8 4 = S0 a b c d := rfl
@[simp] lemma Nm_apply_8_5 (a b c d : E) : Nm a b c d 8 5 = 0 := rfl
@[simp] lemma Nm_apply_8_6 (a b c d : E) : Nm a b c d 8 6 = S2 a b c d := rfl
@[simp] lemma Nm_apply_8_7 (a b c d : E) : Nm a b c d 8 7 = 0 := rfl
@[simp] lemma Nm_apply_8_8 (a b c d : E) : Nm a b c d 8 8 = S4 a b c d := rfl
@[simp] lemma Nm_apply_8_9 (a b c d : E) : Nm a b c d 8 9 = 0 := rfl
@[simp] lemma Nm_apply_9_0 (a b c d : E) : Nm a b c d 9 0 = 0 := rfl
@[simp] lemma Nm_apply_9_1 (a b c d : E) : Nm a b c d 9 1 = 0 := rfl
@[simp] lemma Nm_apply_9_2 (a b c d : E) : Nm a b c d 9 2 = 0 := rfl
@[simp] lemma Nm_apply_9_3 (a b c d : E) : Nm a b c d 9 3 = 0 := rfl
@[simp] lemma Nm_apply_9_4 (a b c d : E) : Nm a b c d 9 4 = 0 := rfl
@[simp] lemma Nm_apply_9_5 (a b c d : E) : Nm a b c d 9 5 = S0 a b c d := rfl
@[simp] lemma Nm_apply_9_6 (a b c d : E) : Nm a b c d 9 6 = 0 := rfl
@[simp] lemma Nm_apply_9_7 (a b c d : E) : Nm a b c d 9 7 = S2 a b c d := rfl
@[simp] lemma Nm_apply_9_8 (a b c d : E) : Nm a b c d 9 8 = 0 := rfl
@[simp] lemma Nm_apply_9_9 (a b c d : E) : Nm a b c d 9 9 = S4 a b c d := rfl

lemma nd_S0 (a b c d : E) : (S0 a b c d).natDegree ≤ 6 := by
  unfold S0; compute_degree!
lemma nd_S0' (a b c d : E) : (S0' a b c d).natDegree ≤ 4 := by
  unfold S0'; compute_degree!
lemma nd_S2 (a b c d : E) : (S2 a b c d).natDegree ≤ 4 := by
  unfold S2; compute_degree!
lemma nd_S4 (a b c d : E) : (S4 a b c d).natDegree ≤ 4 := by
  unfold S4; compute_degree!
lemma nd_T0 (a b c d : E) : (T0 a b c d).natDegree ≤ 4 := by
  unfold T0; compute_degree!
lemma nd_T0' (a b c d : E) : (T0' a b c d).natDegree ≤ 2 := by
  unfold T0'; compute_degree!
lemma nd_T1 (a b c d : E) : (T1 a b c d).natDegree ≤ 4 := by
  unfold T1; compute_degree!
lemma nd_T1' (a b c d : E) : (T1' a b c d).natDegree ≤ 2 := by
  unfold T1'; compute_degree!
lemma nd_T2 (a b c d : E) : (T2 a b c d).natDegree ≤ 4 := by
  unfold T2; compute_degree!
lemma nd_T4 (a b c d : E) : (T4 a b c d).natDegree ≤ 4 := by
  unfold T4; compute_degree!
lemma nd_T5 (a b c d : E) : (T5 a b c d).natDegree ≤ 0 := by
  unfold T5; compute_degree!
lemma nd_T6 (a b c d : E) : (T6 a b c d).natDegree ≤ 0 := by
  unfold T6; compute_degree!

lemma natDegree_mul_X_pow_le {p : E[X]} {d t : ℕ} (hp : p.natDegree ≤ d) :
    (p * X ^ t).natDegree ≤ d + t := by
  calc
    (p * X ^ t).natDegree ≤ p.natDegree + (X ^ t).natDegree := natDegree_mul_le
    _ ≤ d + t := add_le_add hp (natDegree_X_pow_le t)

lemma natDegree_X_pow_mul_le {p : E[X]} {d t : ℕ} (hp : p.natDegree ≤ d) :
    (X ^ t * p).natDegree ≤ t + d := by
  calc
    (X ^ t * p).natDegree ≤ (X ^ t).natDegree + p.natDegree := natDegree_mul_le
    _ ≤ t + d := add_le_add (natDegree_X_pow_le t) hp

lemma natDegree_X_pow_mul_mul_X_pow_le {p : E[X]} {d a b : ℕ} (hp : p.natDegree ≤ d) :
    (X ^ a * p * X ^ b).natDegree ≤ a + d + b := by
  calc
    (X ^ a * p * X ^ b).natDegree ≤ (X ^ a * p).natDegree + (X ^ b).natDegree :=
      natDegree_mul_le
    _ ≤ (a + d) + b := add_le_add (natDegree_X_pow_mul_le hp) (natDegree_X_pow_le b)

lemma Nm_deg (a b c d : E) (i j : Fin 10) :
    (X ^ sh i * Nm a b c d i j * X ^ ch j).natDegree ≤ 6 := by
  have hS0 : (S0 a b c d).natDegree ≤ 6 := nd_S0 a b c d
  have hS0' : (S0' a b c d).natDegree ≤ 4 := nd_S0' a b c d
  have hS2 : (S2 a b c d).natDegree ≤ 4 := nd_S2 a b c d
  have hS4 : (S4 a b c d).natDegree ≤ 4 := nd_S4 a b c d
  have hT0 : (T0 a b c d).natDegree ≤ 4 := nd_T0 a b c d
  have hT0' : (T0' a b c d).natDegree ≤ 2 := nd_T0' a b c d
  have hT1 : (T1 a b c d).natDegree ≤ 4 := nd_T1 a b c d
  have hT1' : (T1' a b c d).natDegree ≤ 2 := nd_T1' a b c d
  have hT2 : (T2 a b c d).natDegree ≤ 4 := nd_T2 a b c d
  have hT4 : (T4 a b c d).natDegree ≤ 4 := nd_T4 a b c d
  have hT5 : (T5 a b c d).natDegree ≤ 0 := nd_T5 a b c d
  have hT6 : (T6 a b c d).natDegree ≤ 0 := nd_T6 a b c d
  have h1 : (S0' a b c d * X ^ 2).natDegree ≤ 6 := by
    simpa using natDegree_mul_X_pow_le (p := S0' a b c d) (d := 4) (t := 2) hS0'
  have h2 : (S4 a b c d * X ^ 2).natDegree ≤ 6 := by
    simpa using natDegree_mul_X_pow_le (p := S4 a b c d) (d := 4) (t := 2) hS4
  have h3 : (X ^ 2 * T0 a b c d).natDegree ≤ 6 := by
    simpa using natDegree_X_pow_mul_le (p := T0 a b c d) (d := 4) (t := 2) hT0
  have h4 : (X ^ 2 * T0' a b c d * X ^ 2).natDegree ≤ 6 := by
    simpa using natDegree_X_pow_mul_mul_X_pow_le (p := T0' a b c d) (d := 2) (a := 2) (b := 2) hT0'
  have h5 : (X ^ 2 * T1 a b c d).natDegree ≤ 6 := by
    simpa using natDegree_X_pow_mul_le (p := T1 a b c d) (d := 4) (t := 2) hT1
  have h6 : (X ^ 2 * T1' a b c d * X ^ 2).natDegree ≤ 6 := by
    simpa using natDegree_X_pow_mul_mul_X_pow_le (p := T1' a b c d) (d := 2) (a := 2) (b := 2) hT1'
  have h7 : (X ^ 2 * T2 a b c d).natDegree ≤ 6 := by
    simpa using natDegree_X_pow_mul_le (p := T2 a b c d) (d := 4) (t := 2) hT2
  have h8 : (X ^ 2 * T4 a b c d).natDegree ≤ 6 := by
    simpa using natDegree_X_pow_mul_le (p := T4 a b c d) (d := 4) (t := 2) hT4
  have h9 : (X ^ 2 * T5 a b c d).natDegree ≤ 6 :=
    (natDegree_X_pow_mul_le (p := T5 a b c d) (d := 0) (t := 2) hT5).trans (by norm_num)
  have h10 : (X ^ 2 * T5 a b c d * X ^ 2).natDegree ≤ 6 :=
    (natDegree_X_pow_mul_mul_X_pow_le (p := T5 a b c d) (d := 0) (a := 2) (b := 2) hT5).trans (by norm_num)
  have h11 : (X ^ 2 * T6 a b c d).natDegree ≤ 6 :=
    (natDegree_X_pow_mul_le (p := T6 a b c d) (d := 0) (t := 2) hT6).trans (by norm_num)
  have h12 : (X ^ 2 * T6 a b c d * X ^ 2).natDegree ≤ 6 :=
    (natDegree_X_pow_mul_mul_X_pow_le (p := T6 a b c d) (d := 0) (a := 2) (b := 2) hT6).trans (by norm_num)
  fin_cases i <;> fin_cases j <;> simp <;> omega

/-- The matrix of top coefficients. -/
def Lexp (a b d : E) : Matrix (Fin 10) (Fin 10) E :=
  Matrix.of ![
    ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
    ![1, b, a, 0, d, 0, 0, 0, 0, 0],
    ![0, 1, b, a, 0, d, 0, 0, 0, 0],
    ![0, 0, 1, b, a, 0, d, 0, 0, 0],
    ![0, 0, 0, 1, b, a, 0, d, 0, 0],
    ![0, 0, 0, 0, 1, 0, 0, 0, d, 0],
    ![0, 0, 0, 0, 0, 1, 0, 0, 0, d]]

@[simp] lemma Lexp_apply_0_0 (a b d : E) : Lexp a b d 0 0 = 1 := rfl
@[simp] lemma Lexp_apply_0_1 (a b d : E) : Lexp a b d 0 1 = 0 := rfl
@[simp] lemma Lexp_apply_0_2 (a b d : E) : Lexp a b d 0 2 = 0 := rfl
@[simp] lemma Lexp_apply_0_3 (a b d : E) : Lexp a b d 0 3 = 0 := rfl
@[simp] lemma Lexp_apply_0_4 (a b d : E) : Lexp a b d 0 4 = 0 := rfl
@[simp] lemma Lexp_apply_0_5 (a b d : E) : Lexp a b d 0 5 = 0 := rfl
@[simp] lemma Lexp_apply_0_6 (a b d : E) : Lexp a b d 0 6 = 0 := rfl
@[simp] lemma Lexp_apply_0_7 (a b d : E) : Lexp a b d 0 7 = 0 := rfl
@[simp] lemma Lexp_apply_0_8 (a b d : E) : Lexp a b d 0 8 = 0 := rfl
@[simp] lemma Lexp_apply_0_9 (a b d : E) : Lexp a b d 0 9 = 0 := rfl
@[simp] lemma Lexp_apply_1_0 (a b d : E) : Lexp a b d 1 0 = 0 := rfl
@[simp] lemma Lexp_apply_1_1 (a b d : E) : Lexp a b d 1 1 = 1 := rfl
@[simp] lemma Lexp_apply_1_2 (a b d : E) : Lexp a b d 1 2 = 0 := rfl
@[simp] lemma Lexp_apply_1_3 (a b d : E) : Lexp a b d 1 3 = 0 := rfl
@[simp] lemma Lexp_apply_1_4 (a b d : E) : Lexp a b d 1 4 = 0 := rfl
@[simp] lemma Lexp_apply_1_5 (a b d : E) : Lexp a b d 1 5 = 0 := rfl
@[simp] lemma Lexp_apply_1_6 (a b d : E) : Lexp a b d 1 6 = 0 := rfl
@[simp] lemma Lexp_apply_1_7 (a b d : E) : Lexp a b d 1 7 = 0 := rfl
@[simp] lemma Lexp_apply_1_8 (a b d : E) : Lexp a b d 1 8 = 0 := rfl
@[simp] lemma Lexp_apply_1_9 (a b d : E) : Lexp a b d 1 9 = 0 := rfl
@[simp] lemma Lexp_apply_2_0 (a b d : E) : Lexp a b d 2 0 = 0 := rfl
@[simp] lemma Lexp_apply_2_1 (a b d : E) : Lexp a b d 2 1 = 0 := rfl
@[simp] lemma Lexp_apply_2_2 (a b d : E) : Lexp a b d 2 2 = 1 := rfl
@[simp] lemma Lexp_apply_2_3 (a b d : E) : Lexp a b d 2 3 = 0 := rfl
@[simp] lemma Lexp_apply_2_4 (a b d : E) : Lexp a b d 2 4 = 0 := rfl
@[simp] lemma Lexp_apply_2_5 (a b d : E) : Lexp a b d 2 5 = 0 := rfl
@[simp] lemma Lexp_apply_2_6 (a b d : E) : Lexp a b d 2 6 = 0 := rfl
@[simp] lemma Lexp_apply_2_7 (a b d : E) : Lexp a b d 2 7 = 0 := rfl
@[simp] lemma Lexp_apply_2_8 (a b d : E) : Lexp a b d 2 8 = 0 := rfl
@[simp] lemma Lexp_apply_2_9 (a b d : E) : Lexp a b d 2 9 = 0 := rfl
@[simp] lemma Lexp_apply_3_0 (a b d : E) : Lexp a b d 3 0 = 0 := rfl
@[simp] lemma Lexp_apply_3_1 (a b d : E) : Lexp a b d 3 1 = 0 := rfl
@[simp] lemma Lexp_apply_3_2 (a b d : E) : Lexp a b d 3 2 = 0 := rfl
@[simp] lemma Lexp_apply_3_3 (a b d : E) : Lexp a b d 3 3 = 1 := rfl
@[simp] lemma Lexp_apply_3_4 (a b d : E) : Lexp a b d 3 4 = 0 := rfl
@[simp] lemma Lexp_apply_3_5 (a b d : E) : Lexp a b d 3 5 = 0 := rfl
@[simp] lemma Lexp_apply_3_6 (a b d : E) : Lexp a b d 3 6 = 0 := rfl
@[simp] lemma Lexp_apply_3_7 (a b d : E) : Lexp a b d 3 7 = 0 := rfl
@[simp] lemma Lexp_apply_3_8 (a b d : E) : Lexp a b d 3 8 = 0 := rfl
@[simp] lemma Lexp_apply_3_9 (a b d : E) : Lexp a b d 3 9 = 0 := rfl
@[simp] lemma Lexp_apply_4_0 (a b d : E) : Lexp a b d 4 0 = 1 := rfl
@[simp] lemma Lexp_apply_4_1 (a b d : E) : Lexp a b d 4 1 = b := rfl
@[simp] lemma Lexp_apply_4_2 (a b d : E) : Lexp a b d 4 2 = a := rfl
@[simp] lemma Lexp_apply_4_3 (a b d : E) : Lexp a b d 4 3 = 0 := rfl
@[simp] lemma Lexp_apply_4_4 (a b d : E) : Lexp a b d 4 4 = d := rfl
@[simp] lemma Lexp_apply_4_5 (a b d : E) : Lexp a b d 4 5 = 0 := rfl
@[simp] lemma Lexp_apply_4_6 (a b d : E) : Lexp a b d 4 6 = 0 := rfl
@[simp] lemma Lexp_apply_4_7 (a b d : E) : Lexp a b d 4 7 = 0 := rfl
@[simp] lemma Lexp_apply_4_8 (a b d : E) : Lexp a b d 4 8 = 0 := rfl
@[simp] lemma Lexp_apply_4_9 (a b d : E) : Lexp a b d 4 9 = 0 := rfl
@[simp] lemma Lexp_apply_5_0 (a b d : E) : Lexp a b d 5 0 = 0 := rfl
@[simp] lemma Lexp_apply_5_1 (a b d : E) : Lexp a b d 5 1 = 1 := rfl
@[simp] lemma Lexp_apply_5_2 (a b d : E) : Lexp a b d 5 2 = b := rfl
@[simp] lemma Lexp_apply_5_3 (a b d : E) : Lexp a b d 5 3 = a := rfl
@[simp] lemma Lexp_apply_5_4 (a b d : E) : Lexp a b d 5 4 = 0 := rfl
@[simp] lemma Lexp_apply_5_5 (a b d : E) : Lexp a b d 5 5 = d := rfl
@[simp] lemma Lexp_apply_5_6 (a b d : E) : Lexp a b d 5 6 = 0 := rfl
@[simp] lemma Lexp_apply_5_7 (a b d : E) : Lexp a b d 5 7 = 0 := rfl
@[simp] lemma Lexp_apply_5_8 (a b d : E) : Lexp a b d 5 8 = 0 := rfl
@[simp] lemma Lexp_apply_5_9 (a b d : E) : Lexp a b d 5 9 = 0 := rfl
@[simp] lemma Lexp_apply_6_0 (a b d : E) : Lexp a b d 6 0 = 0 := rfl
@[simp] lemma Lexp_apply_6_1 (a b d : E) : Lexp a b d 6 1 = 0 := rfl
@[simp] lemma Lexp_apply_6_2 (a b d : E) : Lexp a b d 6 2 = 1 := rfl
@[simp] lemma Lexp_apply_6_3 (a b d : E) : Lexp a b d 6 3 = b := rfl
@[simp] lemma Lexp_apply_6_4 (a b d : E) : Lexp a b d 6 4 = a := rfl
@[simp] lemma Lexp_apply_6_5 (a b d : E) : Lexp a b d 6 5 = 0 := rfl
@[simp] lemma Lexp_apply_6_6 (a b d : E) : Lexp a b d 6 6 = d := rfl
@[simp] lemma Lexp_apply_6_7 (a b d : E) : Lexp a b d 6 7 = 0 := rfl
@[simp] lemma Lexp_apply_6_8 (a b d : E) : Lexp a b d 6 8 = 0 := rfl
@[simp] lemma Lexp_apply_6_9 (a b d : E) : Lexp a b d 6 9 = 0 := rfl
@[simp] lemma Lexp_apply_7_0 (a b d : E) : Lexp a b d 7 0 = 0 := rfl
@[simp] lemma Lexp_apply_7_1 (a b d : E) : Lexp a b d 7 1 = 0 := rfl
@[simp] lemma Lexp_apply_7_2 (a b d : E) : Lexp a b d 7 2 = 0 := rfl
@[simp] lemma Lexp_apply_7_3 (a b d : E) : Lexp a b d 7 3 = 1 := rfl
@[simp] lemma Lexp_apply_7_4 (a b d : E) : Lexp a b d 7 4 = b := rfl
@[simp] lemma Lexp_apply_7_5 (a b d : E) : Lexp a b d 7 5 = a := rfl
@[simp] lemma Lexp_apply_7_6 (a b d : E) : Lexp a b d 7 6 = 0 := rfl
@[simp] lemma Lexp_apply_7_7 (a b d : E) : Lexp a b d 7 7 = d := rfl
@[simp] lemma Lexp_apply_7_8 (a b d : E) : Lexp a b d 7 8 = 0 := rfl
@[simp] lemma Lexp_apply_7_9 (a b d : E) : Lexp a b d 7 9 = 0 := rfl
@[simp] lemma Lexp_apply_8_0 (a b d : E) : Lexp a b d 8 0 = 0 := rfl
@[simp] lemma Lexp_apply_8_1 (a b d : E) : Lexp a b d 8 1 = 0 := rfl
@[simp] lemma Lexp_apply_8_2 (a b d : E) : Lexp a b d 8 2 = 0 := rfl
@[simp] lemma Lexp_apply_8_3 (a b d : E) : Lexp a b d 8 3 = 0 := rfl
@[simp] lemma Lexp_apply_8_4 (a b d : E) : Lexp a b d 8 4 = 1 := rfl
@[simp] lemma Lexp_apply_8_5 (a b d : E) : Lexp a b d 8 5 = 0 := rfl
@[simp] lemma Lexp_apply_8_6 (a b d : E) : Lexp a b d 8 6 = 0 := rfl
@[simp] lemma Lexp_apply_8_7 (a b d : E) : Lexp a b d 8 7 = 0 := rfl
@[simp] lemma Lexp_apply_8_8 (a b d : E) : Lexp a b d 8 8 = d := rfl
@[simp] lemma Lexp_apply_8_9 (a b d : E) : Lexp a b d 8 9 = 0 := rfl
@[simp] lemma Lexp_apply_9_0 (a b d : E) : Lexp a b d 9 0 = 0 := rfl
@[simp] lemma Lexp_apply_9_1 (a b d : E) : Lexp a b d 9 1 = 0 := rfl
@[simp] lemma Lexp_apply_9_2 (a b d : E) : Lexp a b d 9 2 = 0 := rfl
@[simp] lemma Lexp_apply_9_3 (a b d : E) : Lexp a b d 9 3 = 0 := rfl
@[simp] lemma Lexp_apply_9_4 (a b d : E) : Lexp a b d 9 4 = 0 := rfl
@[simp] lemma Lexp_apply_9_5 (a b d : E) : Lexp a b d 9 5 = 1 := rfl
@[simp] lemma Lexp_apply_9_6 (a b d : E) : Lexp a b d 9 6 = 0 := rfl
@[simp] lemma Lexp_apply_9_7 (a b d : E) : Lexp a b d 9 7 = 0 := rfl
@[simp] lemma Lexp_apply_9_8 (a b d : E) : Lexp a b d 9 8 = 0 := rfl
@[simp] lemma Lexp_apply_9_9 (a b d : E) : Lexp a b d 9 9 = d := rfl

lemma coeff_shift (p : E[X]) (s t : ℕ) (h : s + t ≤ 6) :
    (X ^ s * p * X ^ t).coeff 6 = p.coeff (6 - s - t) := by
  rw [mul_comm (X ^ s * p), ← mul_assoc, ← pow_add, coeff_X_pow_mul', if_pos (by omega)]
  congr 1; omega

lemma sh_ch_le (i j : Fin 10) : sh i + ch j ≤ 6 := by
  fin_cases i <;> fin_cases j <;> simp

lemma Nm_coeff (a b c d : E) (i j : Fin 10) :
    (X ^ sh i * Nm a b c d i j * X ^ ch j).coeff 6 = Lexp a b d i j := by
  rw [coeff_shift _ _ _ (sh_ch_le i j)]
  fin_cases i <;> fin_cases j <;>
    simp [coeff_X_pow, coeff_C_mul, coeff_one,
      S0, S0', S2, S4, T0, T0', T1, T1', T2, T4, T5, T6]

lemma det_Lexp (a b d : E) : (Lexp a b d).det = d ^ 6 := by
  rw [Matrix.det_of_isLowerTriangular]
  · simp [Fin.prod_univ_succ]
    ring
  · intro i j hij
    rw [OrderDual.toDual_lt_toDual] at hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢

lemma prod_sh : ∏ i : Fin 10, (X : E[X]) ^ sh i = X ^ 8 := by
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, sh]
  simp
  ring

lemma prod_ch : ∏ i : Fin 10, (X : E[X]) ^ ch i = X ^ 8 := by
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, ch]
  simp
  ring

/-- The shifted matrix. -/
noncomputable def Ash (a b c d : E) : Matrix (Fin 10) (Fin 10) E[X] :=
  Matrix.of fun i j => X ^ sh i * Nm a b c d i j * X ^ ch j

omit [Field E] in
/-- Scaling rows and columns, stated generically so that all instances agree. -/
lemma det_scale {R : Type*} [CommRing R] (f g : Fin 10 → R)
    (M N : Matrix (Fin 10) (Fin 10) R) (P Q : R) (hf : ∏ i, f i = P) (hg : ∏ i, g i = Q)
    (hN : N = Matrix.of fun i j => f i * M i j * g j) :
    N.det = P * Q * M.det := by
  have : N = Matrix.diagonal f * M * Matrix.diagonal g := by
    rw [hN]; ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply]
  rw [this, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal, hf, hg]
  ring

/-- The determinant of `Nm`, kept opaque so that the kernel never unfolds it. -/
noncomputable irreducible_def DN (a b c d : E) : E[X] := (Nm a b c d).det

/-- The determinant of `Ash`, kept opaque. -/
noncomputable irreducible_def DA (a b c d : E) : E[X] := (Ash a b c d).det

lemma det_Ash (a b c d : E) : DA a b c d = X ^ 8 * X ^ 8 * DN a b c d := by
  have h := det_scale _ _ (Nm a b c d) (Ash a b c d) _ _ prod_sh prod_ch rfl
  rw [← DA_def, ← DN_def] at h
  exact h

lemma Ash_top (a b c d : E) :
    (Matrix.of fun i j => (Ash a b c d i j).coeff 6) = Lexp a b d := by
  ext i j
  rw [Matrix.of_apply, Ash, Matrix.of_apply]
  exact Nm_coeff a b c d i j

lemma det_Nm_props (a b c d : E) :
    (DN a b c d).natDegree ≤ 44 ∧ (DN a b c d).coeff 44 = d ^ 6 := by
  obtain ⟨hdeg, hcoeff⟩ := det_coeff_uniform (Ash a b c d) (fun i j => by
    rw [Ash, Matrix.of_apply]; exact Nm_deg a b c d i j)
  rw [← DA_def] at hdeg hcoeff
  rw [Ash_top, det_Lexp, det_Ash] at hcoeff
  rw [det_Ash] at hdeg
  have e : (10 * 6 : ℕ) = 44 + 8 + 8 := by norm_num
  rw [e] at hcoeff hdeg
  constructor
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro n hn
    have : (X ^ 8 * X ^ 8 * DN a b c d).coeff (n + 8 + 8) = 0 :=
      coeff_eq_zero_of_natDegree_lt (by omega)
    rwa [mul_assoc, coeff_X_pow_mul, coeff_X_pow_mul] at this
  · rwa [mul_assoc, coeff_X_pow_mul, coeff_X_pow_mul] at hcoeff

lemma eval_det_Nm (a b c d x y : E) (hx : x ≠ 0) (h1 : Tf a b c d x y = 0)
    (h2 : Tf a b c d y x = 0) : eval x (DN a b c d) = 0 := by
  rw [DN_def, ← coe_evalRingHom, RingHom.map_det]
  apply (Matrix.exists_mulVec_eq_zero_iff).1
  refine ⟨![x ^ 2, x ^ 2 * y, y ^ 2, y ^ 3, y ^ 4, y ^ 5, y ^ 6, y ^ 7, y ^ 8, y ^ 9], ?_, ?_⟩
  · intro h0
    have := congrFun h0 0
    simp at this
    exact hx this
  · unfold Tf at h1 h2
    funext i
    fin_cases i <;>
      simp only [
      Matrix.mulVec, dotProduct, Fin.zero_eta, Fin.isValue, RingHom.mapMatrix_apply, coe_evalRingHom,
        Matrix.map_apply, Fin.sum_univ_succ, Nm_apply_0_0, S0', eval_add, eval_pow, eval_X, eval_C, eval_mul,
        Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.succ_zero_eq_one, Nm_apply_0_1, eval_zero, zero_mul,
        Fin.succ_one_eq_two, Nm_apply_0_2, S2, Fin.reduceSucc, Nm_apply_0_3, Nm_apply_0_4, S4, eval_one,
        Nm_apply_0_5, Nm_apply_0_6, Nm_apply_0_7, Nm_apply_0_8, univ_unique, Fin.default_eq_zero,
        Matrix.cons_val_fin_one, sum_singleton, Nm_apply_0_9, add_zero, zero_add, Pi.zero_apply, Fin.mk_one,
        Nm_apply_1_0, Nm_apply_1_1, Nm_apply_1_2, Nm_apply_1_3, Nm_apply_1_4, Nm_apply_1_5, Nm_apply_1_6,
        Nm_apply_1_7, Nm_apply_1_8, Nm_apply_1_9, Fin.reduceFinMk, Nm_apply_2_0, Nm_apply_2_1, Nm_apply_2_2,
        S0, Nm_apply_2_3, Nm_apply_2_4, Nm_apply_2_5, Nm_apply_2_6, Nm_apply_2_7, Nm_apply_2_8, Nm_apply_2_9,
        Nm_apply_3_0, Nm_apply_3_1, Nm_apply_3_2, Nm_apply_3_3, Nm_apply_3_4, Nm_apply_3_5, Nm_apply_3_6,
        Nm_apply_3_7, Nm_apply_3_8, Nm_apply_3_9, Nm_apply_4_0, T0', Nm_apply_4_1, T1', Nm_apply_4_2, T2,
        Nm_apply_4_3, Nm_apply_4_4, T4, Nm_apply_4_5, T5, Nm_apply_4_6, T6, one_mul, Nm_apply_4_7,
        Nm_apply_4_8, Nm_apply_4_9, Nm_apply_5_0, Nm_apply_5_1, Nm_apply_5_2, T1, Nm_apply_5_3, Nm_apply_5_4,
        Nm_apply_5_5, Nm_apply_5_6, Nm_apply_5_7, Nm_apply_5_8, Nm_apply_5_9, Nm_apply_6_0, Nm_apply_6_1,
        Nm_apply_6_2, T0, Nm_apply_6_3, Nm_apply_6_4, Nm_apply_6_5, Nm_apply_6_6, Nm_apply_6_7, Nm_apply_6_8,
        Nm_apply_6_9, Nm_apply_7_0, Nm_apply_7_1, Nm_apply_7_2, Nm_apply_7_3, Nm_apply_7_4, Nm_apply_7_5,
        Nm_apply_7_6, Nm_apply_7_7, Nm_apply_7_8, Nm_apply_7_9, Nm_apply_8_0, Nm_apply_8_1, Nm_apply_8_2,
        Nm_apply_8_3, Nm_apply_8_4, Nm_apply_8_5, Nm_apply_8_6, Nm_apply_8_7, Nm_apply_8_8, Nm_apply_8_9,
        Nm_apply_9_0, Nm_apply_9_1, Nm_apply_9_2, Nm_apply_9_3, Nm_apply_9_4, Nm_apply_9_5, Nm_apply_9_6,
        Nm_apply_9_7, Nm_apply_9_8, Nm_apply_9_9]
    · linear_combination h2
    · linear_combination y * h2
    · linear_combination y ^ 2 * h2
    · linear_combination y ^ 3 * h2
    · linear_combination h1
    · linear_combination y * h1
    · linear_combination y ^ 2 * h1
    · linear_combination y ^ 3 * h1
    · linear_combination y ^ 4 * h2
    · linear_combination y ^ 5 * h2

end Determinant

/-! ## The contradiction -/

section Contradiction

open Classical Polynomial Pointwise

variable {E : Type*} [Field E] [Fintype E] [CharP E 2] [Algebra (ZMod 2) E]

lemma sq_injective : Function.Injective (fun x : E => x ^ 2) := by
  intro x y hxy
  have := frobenius_inj E 2
  exact this (by simpa [frobenius_def] using hxy)

lemma sq_surjective : Function.Surjective (fun x : E => x ^ 2) :=
  Finite.injective_iff_surjective.1 sq_injective

lemma eval_F_eq_zero {V : Submodule (ZMod 2) E} {m : E} (hm : m ∈ Ms V) : eval m (F V) = 0 := by
  rw [F, eval_prod]
  exact Finset.prod_eq_zero hm (by simp)

lemma Setup.eval_Gp_zero {k : ℕ} {V : Submodule (ZMod 2) E} (h : Setup k V) {x : E}
    (hx : x ^ 2 ∈ insert 1 (Ms V)) : eval (x ^ 2) (Gp V k) = 0 := by
  rw [← h.G_eq, J, eval_mul, eval_mul, eval_pow, eval_X, eval_pow, eval_add, eval_X, eval_one]
  rcases Finset.mem_insert.1 hx with h1 | h1
  · rw [h1, CharTwo.add_self_eq_zero]; ring
  · rw [eval_F_eq_zero h1]; ring

lemma Setup.false {k : ℕ} {V : Submodule (ZMod 2) E} (h : Setup k V) : False := by
  set b := bc V k (k - 1) with hb_def
  set c := bc V k 0 with hc_def
  set d := bc V k 1 with hd_def
  set a := 1 + b ^ 2 with ha_def
  have hq := h.q_ge
  have hcard := h.card
  have key : ∀ z : E, z ^ 2 ^ k = iterateFrobenius E 2 k z := fun z => by
    rw [iterateFrobenius_def]
  have hbF : b ^ 2 ^ k = b := h.b_frob
  have hcF : c ^ 2 ^ k = c := by rw [hc_def, h.bc0_eq]; exact h.c_frob
  have hF : ∀ z w : E, (z + w) ^ 2 ^ k = z ^ 2 ^ k + w ^ 2 ^ k := fun z w => by
    rw [key, key, key, map_add]
  have hdF : d ^ 2 ^ k = d := by
    rw [hd_def, h.d_eq, hF, hF, one_pow, ← pow_mul, mul_comm 2, pow_mul, h.b_frob]
  have haF : a ^ 2 ^ k = a := by
    rw [ha_def, hF, one_pow, ← pow_mul, mul_comm 2, pow_mul, hbF]
  have hd0 : d ≠ 0 := h.d_ne_zero
  obtain ⟨hdeg, hcoeff⟩ := det_Nm_props a b c d
  have hD0 : DN a b c d ≠ 0 := by
    intro h0
    rw [h0, coeff_zero] at hcoeff
    exact pow_ne_zero 6 hd0 hcoeff.symm
  set Sx : Finset E := univ.filter (fun x => x ^ 2 ∈ insert 1 (Ms V)) with hSx
  have hsub : Sx ⊆ (DN a b c d).roots.toFinset := by
    intro x hx
    rw [hSx, Finset.mem_filter] at hx
    have hx0 : x ≠ 0 := by
      rintro rfl
      rcases Finset.mem_insert.1 hx.2 with h1 | h1
      · simp at h1
      · simp at h1; exact zero_notMem_Ms V h1
    have h1 : Tf a b c d x (x ^ 2 ^ k) = 0 := by
      have := h.eval_Gp x
      rw [h.eval_Gp_zero hx.2] at this
      exact this.symm
    have h2 : Tf a b c d (x ^ 2 ^ k) x = 0 := by
      rw [← Tf_frob hcard a b c d x haF hbF hcF hdF, h1, zero_pow (by positivity)]
    rw [Multiset.mem_toFinset, mem_roots hD0, IsRoot.def]
    exact eval_det_Nm a b c d x _ hx0 h1 h2
  have hle : Sx.card ≤ 44 :=
    ((card_le_card hsub).trans (Multiset.toFinset_card_le _)).trans
      ((card_roots' _).trans hdeg)
  have hge : (insert 1 (Ms V)).card ≤ Sx.card := by
    refine Finset.card_le_card_of_surjOn (fun x => x ^ 2) ?_
    intro m hm
    obtain ⟨x, rfl⟩ := sq_surjective m
    exact ⟨x, by rw [hSx, Finset.coe_filter]; exact ⟨mem_univ _, hm⟩, rfl⟩
  rw [Finset.card_insert_of_notMem (one_notMem_Ms V),
    card_Ms V k (by have := h.hk; omega) h.hV h.hE h.hS] at hge
  omega

/-- A `k`-dimensional subspace with `dim (V ∩ tV) ≤ 1` for all `t ≠ 0, 1` has the
Sidon ratio property. -/
lemma sidonRatio_of_finrank (V : Submodule (ZMod 2) E)
    (hV : ∀ t : E, t ≠ 0 → t ≠ 1 → Module.finrank (ZMod 2) ↥(V ⊓ t • V) < 2) :
    SidonRatio V := by
  rintro ⟨v, w⟩ hp ⟨v', w'⟩ hp' heq
  simp only [mem_offDiag, mem_Vs] at hp hp'
  obtain ⟨⟨hv, hv0⟩, ⟨hw, hw0⟩, hvw⟩ := hp
  obtain ⟨⟨hv', hv0'⟩, ⟨hw', hw0'⟩, hvw'⟩ := hp'
  simp only at heq
  set t := v / w with ht
  have ht0 : t ≠ 0 := div_ne_zero hv0 hw0
  have ht1 : t ≠ 1 := fun h1 => hvw ((div_eq_one_iff_eq hw0).1 h1)
  have hvt : v = t • w := by rw [smul_eq_mul, ht, div_mul_cancel₀ _ hw0]
  have hvt' : v' = t • w' := by rw [smul_eq_mul, heq, div_mul_cancel₀ _ hw0']
  by_cases hvv : v = v'
  · have : w = w' := by
      have h1 : t * w = t * w' := by rw [← smul_eq_mul, ← smul_eq_mul, ← hvt, ← hvt', hvv]
      exact mul_left_cancel₀ ht0 h1
    rw [hvv, this]
  · exfalso
    have hlt := hV t ht0 ht1
    set W := V ⊓ t • V with hW
    have memW : ∀ u w0 : E, u ∈ V → w0 ∈ V → u = t • w0 → u ∈ W := by
      intro u w0 hu hw0' hu'
      refine Submodule.mem_inf.2 ⟨hu, ?_⟩
      rw [Submodule.mem_smul_pointwise_iff_exists]
      exact ⟨w0, hw0', hu'.symm⟩
    have h1 := memW v w hv hw hvt
    have h2 := memW v' w' hv' hw' hvt'
    let f : Fin 3 → W := ![0, ⟨v, h1⟩, ⟨v', h2⟩]
    have hf : Function.Injective f := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [f, Subtype.ext_iff] at hij ⊢
      · exact hv0 hij.symm
      · exact hv0' hij.symm
      · exact hv0 hij
      · exact hvv hij
      · exact hv0' hij
      · exact hvv hij.symm
    have hc := Fintype.card_le_of_injective f hf
    rw [Fintype.card_fin, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card] at hc
    have : 2 ^ Module.finrank (ZMod 2) W ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

/-- **Main theorem (general form).** Let `E` be a field with `2 ^ (2k)` elements, `k ≥ 4`.
For every `k`-dimensional `𝔽₂`-subspace `V` of `E` there is `t ∉ {0, 1}` with
`dim (V ∩ tV) ≥ 2`. -/
theorem exists_large_intersection (k : ℕ) (hk : 4 ≤ k) (hE : Fintype.card E = 2 ^ (2 * k))
    (V : Submodule (ZMod 2) E) (hV : Module.finrank (ZMod 2) V = k) :
    ∃ t : E, t ≠ 0 ∧ t ≠ 1 ∧ 2 ≤ Module.finrank (ZMod 2) ↥(V ⊓ t • V) := by
  by_contra hcon
  push Not at hcon
  exact (Setup.false ⟨hk, hV, hE, sidonRatio_of_finrank V hcon⟩ : False)

end Contradiction

open Pointwise in
/-- **No binary Sidon spaces.** For every `k ≥ 4` and every `k`-dimensional
`𝔽₂`-subspace `V` of `GF(2^(2k))` there is `t ∉ {0, 1}` with `dim_{𝔽₂} (V ∩ tV) ≥ 2`. -/
theorem no_binary_sidon_space (k : ℕ) (hk : 4 ≤ k)
    (V : Submodule (ZMod 2) (GaloisField 2 (2 * k))) (hV : Module.finrank (ZMod 2) V = k) :
    ∃ t : GaloisField 2 (2 * k), t ≠ 0 ∧ t ≠ 1 ∧
      2 ≤ Module.finrank (ZMod 2) ↥(V ⊓ t • V) := by
  let _ : Fintype (GaloisField 2 (2 * k)) := Fintype.ofFinite _
  have hE : Fintype.card (GaloisField 2 (2 * k)) = 2 ^ (2 * k) := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 2 (2 * k) (by omega)]
  exact exists_large_intersection k hk hE V hV

end BinarySidonSpaces


/-!
# Cyclic codes of binary subspaces at half dimension

Let `E` be a field with `2 ^ (2k)` elements. `Conjectures.BinarySidonSpaces` proves that for
`k ≥ 4` every `k`-dimensional `𝔽₂`-subspace `V` of `E` has a scalar `t ∉ {0, 1}` with
`dim (V ∩ tV) ≥ 2`. This module proves the consequences stated in Section 5 of
`results/binary-sidon-spaces/PROOF.md`.

* `cyclicCode_iff_spread`, `ncard_spread`, `existsUnique_cyclicCode`,
  `isGreatest_ncard_cyclicCode`: for `k ≥ 4` there is exactly one cyclic code of `k`-dimensional
  subspaces of `E` whose distinct members have distance at least `2k - 2`. Its members are the
  scalar copies of the subfield with `2 ^ k` elements, and there are `2 ^ k + 1` of them.
* `isGreatest_minDist_orbit`: for `k ≥ 4` the largest minimum distance among the orbits of
  `k`-dimensional subspaces with the full number `2 ^ (2k) - 1` of members is `2k - 4`.
* `exists_isSidonSpace_iff`, `exists_finrank_inf_le_one_iff`: `E` has a `k`-dimensional binary
  Sidon space if and only if `k ≤ 3`. The first theorem uses the definition by products, the second
  one the dimensions of `V ∩ tV`.

The last section states these results for `GaloisField 2 (2 * k)`.

The scalar copies `a • V` with `a ≠ 0` form Mathlib's orbit `MulAction.orbit Eˣ V`
(`mem_orbit_iff`). The hypothesis `Nat.card E = 2 ^ (2 * k)` makes `E` finite and forces `k ≠ 0`.
-/

namespace BinarySidonCyclicCodes

open Module Pointwise

variable {E : Type*} [Field E] [Algebra (ZMod 2) E]

/-! ## Definitions -/

/-- The subspace distance `dim (U + W) - dim (U ∩ W)`. For finite `E` the subtraction in `ℕ` does
not truncate (`subspaceDist_add`). -/
noncomputable def subspaceDist (U W : Submodule (ZMod 2) E) : ℕ :=
  finrank (ZMod 2) ↥(U ⊔ W) - finrank (ZMod 2) ↥(U ⊓ W)

/-- A binary cyclic code of `k`-dimensional subspaces of `E`: a nonempty set of such subspaces that
is closed under multiplication by the nonzero elements of `E`. -/
structure IsCyclicCode (k : ℕ) (C : Set (Submodule (ZMod 2) E)) : Prop where
  nonempty : C.Nonempty
  finrank_eq : ∀ V ∈ C, finrank (ZMod 2) V = k
  smul_mem : ∀ a : E, a ≠ 0 → ∀ V ∈ C, a • V ∈ C

/-- The minimum distance of a code, that is, the least distance between two distinct members. The
value is `0` by convention if there are no two distinct members. -/
noncomputable def minDist (C : Set (Submodule (ZMod 2) E)) : ℕ :=
  sInf {d | ∃ U ∈ C, ∃ W ∈ C, U ≠ W ∧ subspaceDist U W = d}

/-- A subfield of `E` regarded as an `𝔽₂`-subspace. -/
def subfieldSpace (K : Subfield E) : Submodule (ZMod 2) E :=
  AddSubgroup.toZModSubmodule 2 K.toAddSubgroup

/-- A binary Sidon space: a product of two nonzero elements of `V` determines the unordered pair of
its factors. -/
def IsSidonSpace (V : Submodule (ZMod 2) E) : Prop :=
  ∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V, ∀ d ∈ V, a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 →
    a * b = c * d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)

@[simp] lemma mem_subfieldSpace {K : Subfield E} {x : E} : x ∈ subfieldSpace K ↔ x ∈ K :=
  Iff.rfl

/-! ## Characteristic two and cardinalities -/

lemma charP_two : CharP E 2 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 2) E).injective 2

lemma two_eq_zero : (2 : E) = 0 := by
  have : CharP E 2 := charP_two
  exact CharTwo.two_eq_zero

lemma zmod_two_cases (c : ZMod 2) : c = 0 ∨ c = 1 := by
  revert c
  decide

lemma finite_of_card {α : Type*} {k : ℕ} (hα : Nat.card α = 2 ^ (2 * k)) : Finite α :=
  Nat.finite_of_card_ne_zero (by rw [hα]; positivity)

lemma ne_zero_of_card {α : Type*} [Nontrivial α] {k : ℕ} (hα : Nat.card α = 2 ^ (2 * k)) :
    k ≠ 0 := by
  rintro rfl
  have := finite_of_card hα
  have : 1 < Nat.card α := Finite.one_lt_card
  omega

lemma finrank_of_card {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] {n : ℕ}
    (hM : Nat.card M = 2 ^ n) : finrank (ZMod 2) M = n := by
  have : Finite M := Nat.finite_of_card_ne_zero (by rw [hM]; positivity)
  rw [← FiniteField.pow_finrank_eq_natCard 2] at hM
  exact Nat.pow_right_injective le_rfl hM

/-- If `E` is finite, a binary subspace of `E` has dimension at most one if and only if it has at
most one nonzero vector. -/
lemma finrank_le_one_iff_forall [Finite E] (W : Submodule (ZMod 2) E) :
    finrank (ZMod 2) W ≤ 1 ↔ ∀ x ∈ W, ∀ y ∈ W, x ≠ 0 → y ≠ 0 → x = y := by
  rw [finrank_le_one_iff]
  constructor
  · rintro ⟨v, hv⟩ x hx y hy hx0 hy0
    have key : ∀ z ∈ W, z ≠ 0 → z = v := by
      intro z hz hz0
      obtain ⟨c, hc⟩ := hv ⟨z, hz⟩
      have hc' : c • (v : E) = z := congrArg Subtype.val hc
      rcases zmod_two_cases c with rfl | rfl
      · exact absurd (by simpa using hc'.symm) hz0
      · simpa using hc'.symm
    rw [key x hx hx0, key y hy hy0]
  · intro h
    by_cases h0 : ∃ v ∈ W, v ≠ 0
    · obtain ⟨v, hv, hv0⟩ := h0
      refine ⟨⟨v, hv⟩, fun w => ?_⟩
      by_cases hw : (w : E) = 0
      · exact ⟨0, Subtype.ext (by simp [hw])⟩
      · exact ⟨1, Subtype.ext (by simpa using h v hv w w.2 hv0 hw)⟩
    · push Not at h0
      exact ⟨0, fun w => ⟨0, Subtype.ext (by simpa using (h0 w w.2).symm)⟩⟩

lemma two_le_finrank [Finite E] {W : Submodule (ZMod 2) E} {x y : E} (hx : x ∈ W) (hy : y ∈ W)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hxy : x ≠ y) : 2 ≤ finrank (ZMod 2) W := by
  by_contra h
  exact hxy ((finrank_le_one_iff_forall W).1 (by omega) x hx y hy hx0 hy0)

/-! ## Scalar copies and orbits -/

lemma mem_smul_iff {a : E} (ha : a ≠ 0) {V : Submodule (ZMod 2) E} {x : E} :
    x ∈ a • V ↔ a⁻¹ * x ∈ V :=
  Set.mem_smul_set_iff_inv_smul_mem₀ ha (V : Set E) x

lemma mul_mem_smul {a x : E} {V : Submodule (ZMod 2) E} (hx : x ∈ V) : a * x ∈ a • V :=
  Submodule.smul_mem_pointwise_smul x a V hx

lemma finrank_smul {a : E} (ha : a ≠ 0) (V : Submodule (ZMod 2) E) :
    finrank (ZMod 2) ↥(a • V) = finrank (ZMod 2) V :=
  (DistribMulAction.toLinearEquiv (ZMod 2) E (Units.mk0 a ha)).finrank_map_eq V

lemma smul_inf {a : E} (ha : a ≠ 0) (U W : Submodule (ZMod 2) E) :
    a • (U ⊓ W) = a • U ⊓ a • W := by
  ext x
  simp only [Submodule.mem_inf, mem_smul_iff ha]

/-- The orbit of `V` under the group `Eˣ` is the set of scalar copies `a • V` with `a ≠ 0`. -/
lemma mem_orbit_iff {V W : Submodule (ZMod 2) E} :
    W ∈ MulAction.orbit Eˣ V ↔ ∃ a : E, a ≠ 0 ∧ a • V = W := by
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨u, u.ne_zero, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨Units.mk0 a ha, rfl⟩

/-- The orbit of a `k`-dimensional subspace is a cyclic code. -/
lemma isCyclicCode_orbit {k : ℕ} {V : Submodule (ZMod 2) E} (hV : finrank (ZMod 2) V = k) :
    IsCyclicCode k (MulAction.orbit Eˣ V) where
  nonempty := ⟨V, MulAction.mem_orbit_self V⟩
  finrank_eq := by
    intro W hW
    obtain ⟨a, ha, rfl⟩ := mem_orbit_iff.1 hW
    rw [finrank_smul ha, hV]
  smul_mem := by
    intro b hb W hW
    obtain ⟨a, ha, rfl⟩ := mem_orbit_iff.1 hW
    exact mem_orbit_iff.2 ⟨b * a, mul_ne_zero hb ha, mul_smul b a V⟩

/-- Closure under multiplication by one generator `ζ` of the group `Eˣ` is enough in the definition
of a cyclic code. -/
theorem isCyclicCode_iff_generator [Finite E] {k : ℕ} {C : Set (Submodule (ZMod 2) E)} {ζ : Eˣ}
    (hζ : ∀ u : Eˣ, u ∈ Subgroup.zpowers ζ) :
    IsCyclicCode k C ↔
      C.Nonempty ∧ (∀ V ∈ C, finrank (ZMod 2) V = k) ∧ ∀ V ∈ C, (ζ : E) • V ∈ C := by
  constructor
  · intro h
    exact ⟨h.nonempty, h.finrank_eq, h.smul_mem ζ ζ.ne_zero⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun a ha V hV => ?_⟩
    obtain ⟨n, hn⟩ := mem_powers_iff_mem_zpowers.2 (hζ (Units.mk0 a ha))
    have hn' : (ζ : E) ^ n = a := by simpa using congrArg Units.val hn
    rw [← hn']
    clear hn hn' ha
    induction n with
    | zero => rwa [pow_zero, one_smul]
    | succ n ih => rw [pow_succ', mul_smul]; exact h3 _ ih

/-! ## The subspace distance -/

lemma subspaceDist_add [Finite E] (U W : Submodule (ZMod 2) E) :
    subspaceDist U W + finrank (ZMod 2) ↥(U ⊓ W) = finrank (ZMod 2) ↥(U ⊔ W) :=
  Nat.sub_add_cancel (Submodule.finrank_mono (inf_le_left.trans le_sup_left))

lemma subspaceDist_add_two_mul [Finite E] {k : ℕ} {U W : Submodule (ZMod 2) E}
    (hU : finrank (ZMod 2) U = k) (hW : finrank (ZMod 2) W = k) :
    subspaceDist U W + 2 * finrank (ZMod 2) ↥(U ⊓ W) = 2 * k := by
  have h1 := subspaceDist_add U W
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq U W
  omega

/-- If `E` is finite, two subspaces `U, W` of dimension `k` have subspace distance
`2k - 2 dim (U ∩ W)`. -/
theorem subspaceDist_eq [Finite E] {k : ℕ} {U W : Submodule (ZMod 2) E}
    (hU : finrank (ZMod 2) U = k) (hW : finrank (ZMod 2) W = k) :
    subspaceDist U W = 2 * k - 2 * finrank (ZMod 2) ↥(U ⊓ W) := by
  have := subspaceDist_add_two_mul hU hW
  omega

lemma minDist_le {C : Set (Submodule (ZMod 2) E)} {U W : Submodule (ZMod 2) E} (hU : U ∈ C)
    (hW : W ∈ C) (hUW : U ≠ W) : minDist C ≤ subspaceDist U W :=
  Nat.sInf_le ⟨U, hU, W, hW, hUW, rfl⟩

/-- For a code with at least two members, `d ≤ minDist C` says that any two distinct members have
distance at least `d`. -/
theorem le_minDist_iff {C : Set (Submodule (ZMod 2) E)} (hC : C.Nontrivial) {d : ℕ} :
    d ≤ minDist C ↔ C.Pairwise fun U W => d ≤ subspaceDist U W := by
  constructor
  · intro h U hU W hW hUW
    exact h.trans (minDist_le hU hW hUW)
  · intro h
    obtain ⟨U, hU, W, hW, hUW⟩ := hC
    refine le_csInf ⟨_, U, hU, W, hW, hUW, rfl⟩ ?_
    rintro _ ⟨U', hU', W', hW', hne, rfl⟩
    exact h hU' hW' hne

/-! ## Sidon spaces -/

/-- If `E` is finite, `V` is a Sidon space if and only if `dim (V ∩ tV) ≤ 1` for every scalar
`t ∉ {0, 1}`. -/
theorem isSidonSpace_iff [Finite E] (V : Submodule (ZMod 2) E) :
    IsSidonSpace V ↔
      ∀ t : E, t ≠ 0 → t ≠ 1 → finrank (ZMod 2) ↥(V ⊓ t • V) ≤ 1 := by
  constructor
  · intro h t ht0 ht1
    rw [finrank_le_one_iff_forall]
    rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩ hx0 hy0
    obtain ⟨v, hv, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hx'
    obtain ⟨w, hw, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hy'
    simp only [smul_eq_mul] at *
    have hv0 : v ≠ 0 := right_ne_zero_of_mul hx0
    have hw0 : w ≠ 0 := right_ne_zero_of_mul hy0
    rcases h (t * v) hx w hw (t * w) hy v hv hx0 hw0 hy0 hv0 (by ring) with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact h1
    · exact absurd (mul_right_cancel₀ hv0 (h1.trans (one_mul v).symm)) ht1
  · intro h a ha b hb c hc d hd ha0 hb0 hc0 hd0 habcd
    by_cases hac : a = c
    · subst hac
      exact Or.inl ⟨rfl, mul_left_cancel₀ ha0 habcd⟩
    · have ht0 : a / c ≠ 0 := div_ne_zero ha0 hc0
      have ht1 : a / c ≠ 1 := fun h1 => hac ((div_eq_one_iff_eq hc0).1 h1)
      have ha' : a ∈ (a / c) • V := by
        have := mul_mem_smul (a := a / c) hc
        rwa [div_mul_cancel₀ a hc0] at this
      have hd' : d ∈ (a / c) • V := by
        have := mul_mem_smul (a := a / c) hb
        rwa [show a / c * b = d by field_simp; linear_combination habcd] at this
      have had : a = d :=
        (finrank_le_one_iff_forall _).1 (h _ ht0 ht1) a ⟨ha, ha'⟩ d ⟨hd, hd'⟩ ha0 hd0
      subst had
      exact Or.inr ⟨rfl, mul_left_cancel₀ ha0 (by rw [habcd, mul_comm])⟩

/-- The theorem `BinarySidonSpaces.exists_large_intersection`, with the size of `E` given by
`Nat.card`. -/
theorem exists_two_le_finrank_inf {k : ℕ} (hk : 4 ≤ k) (hE : Nat.card E = 2 ^ (2 * k))
    (V : Submodule (ZMod 2) E) (hV : finrank (ZMod 2) V = k) :
    ∃ t : E, t ≠ 0 ∧ t ≠ 1 ∧ 2 ≤ finrank (ZMod 2) ↥(V ⊓ t • V) := by
  have := finite_of_card hE
  have : CharP E 2 := charP_two
  let _ : Fintype E := Fintype.ofFinite E
  exact BinarySidonSpaces.exists_large_intersection k hk
    (by rw [Fintype.card_eq_nat_card, hE]) V hV

/-- If `E` has `2 ^ (2k)` elements and `k ≥ 4`, then no `k`-dimensional binary subspace of `E` is a
Sidon space. -/
theorem not_isSidonSpace {k : ℕ} (hk : 4 ≤ k) (hE : Nat.card E = 2 ^ (2 * k))
    (V : Submodule (ZMod 2) E) (hV : finrank (ZMod 2) V = k) : ¬ IsSidonSpace V := by
  have := finite_of_card hE
  intro h
  obtain ⟨t, ht0, ht1, ht⟩ := exists_two_le_finrank_inf hk hE V hV
  have := (isSidonSpace_iff V).1 h t ht0 ht1
  omega

/-! ## The subfield with `2 ^ k` elements -/

/-- Two finite subfields of a field with the same number of elements are equal. -/
theorem subfield_eq_of_card {F : Type*} [Field F] {q : ℕ} (hq : q ≠ 0) {K L : Subfield F}
    (hK : Nat.card K = q) (hL : Nat.card L = q) : K = L := by
  classical
  have hq1 : 1 < q := by
    have : Finite K := Nat.finite_of_card_ne_zero (by rwa [hK])
    rw [← hK]
    exact Finite.one_lt_card
  set P : Polynomial F := Polynomial.X ^ q - Polynomial.X with hP
  have hP0 : P ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero F hq1
  have hdeg : P.natDegree = q := FiniteField.X_pow_card_sub_X_natDegree_eq F hq1
  -- Both subfields are the set of roots of `X ^ q - X`.
  have key : ∀ M : Subfield F, Nat.card M = q → (M : Set F) = (P.roots.toFinset : Set F) := by
    intro M hM
    have : Finite M := Nat.finite_of_card_ne_zero (by rwa [hM])
    let _ : Fintype M := Fintype.ofFinite M
    have hsub : (M : Set F) ⊆ (P.roots.toFinset : Set F) := by
      intro x hx
      have h1 : (⟨x, hx⟩ : M) ^ q = ⟨x, hx⟩ := by
        have := FiniteField.pow_card (⟨x, hx⟩ : M)
        rwa [Fintype.card_eq_nat_card, hM] at this
      have h2 : x ^ q = x := congrArg Subtype.val h1
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP0]
      simp [hP, h2]
    refine Set.eq_of_subset_of_ncard_le hsub ?_ (Finset.finite_toSet _)
    rw [Set.ncard_coe_finset]
    calc P.roots.toFinset.card ≤ Multiset.card P.roots := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := P.card_roots'
      _ = (M : Set F).ncard := by rw [hdeg, ← hM]; rfl
  exact SetLike.coe_injective ((key K hK).trans (key L hL).symm)

lemma exists_subfield {k : ℕ} (hE : Nat.card E = 2 ^ (2 * k)) :
    ∃ K : Subfield E, Nat.card K = 2 ^ k := by
  have := finite_of_card hE
  have hk := ne_zero_of_card hE
  obtain ⟨f⟩ : Nonempty (GaloisField 2 k →ₐ[ZMod 2] E) :=
    FiniteField.nonempty_algHom_of_finrank_dvd (by
      rw [GaloisField.finrank 2 hk, finrank_of_card hE]
      exact dvd_mul_left k 2)
  refine ⟨f.toRingHom.fieldRange, ?_⟩
  rw [← GaloisField.card 2 k hk]
  exact Nat.card_congr (Equiv.ofInjective f f.injective).symm

/-- A field with `2 ^ (2k)` elements has exactly one subfield with `2 ^ k` elements. -/
theorem existsUnique_subfield {k : ℕ} (hE : Nat.card E = 2 ^ (2 * k)) :
    ∃! K : Subfield E, Nat.card K = 2 ^ k := by
  obtain ⟨K, hK⟩ := exists_subfield hE
  exact ⟨K, hK, fun L hL => subfield_eq_of_card (by positivity) hL hK⟩

lemma finrank_subfieldSpace {k : ℕ} {K : Subfield E} (hK : Nat.card K = 2 ^ k) :
    finrank (ZMod 2) (subfieldSpace K) = k :=
  finrank_of_card hK

/-- A subspace of a finite field that contains one and is closed under multiplication is a
subfield. -/
def subfieldOfMulMem [Finite E] (W : Submodule (ZMod 2) E) (h1 : (1 : E) ∈ W)
    (hmul : ∀ x ∈ W, ∀ y ∈ W, x * y ∈ W) : Subfield E where
  carrier := W
  mul_mem' := fun {x y} hx hy => hmul x hx y hy
  one_mem' := h1
  add_mem' := W.add_mem
  zero_mem' := W.zero_mem
  neg_mem' := W.neg_mem
  inv_mem' := fun x hx =>
    (W.toSubalgebra h1 fun y z hy hz => hmul y hy z hz).inv_mem_of_algebraic (x := ⟨x, hx⟩)
      (Algebra.IsAlgebraic.isAlgebraic x)

/-- The only `k`-dimensional subspace that contains one and is closed under multiplication is the
subfield with `2 ^ k` elements. -/
lemma eq_subfieldSpace [Finite E] {k : ℕ} {K : Subfield E} (hK : Nat.card K = 2 ^ k)
    {W : Submodule (ZMod 2) E} (hW : finrank (ZMod 2) W = k) (h1 : (1 : E) ∈ W)
    (hmul : ∀ x ∈ W, ∀ y ∈ W, x * y ∈ W) : W = subfieldSpace K := by
  have hL : Nat.card (subfieldOfMulMem W h1 hmul) = 2 ^ k := by
    rw [← hW]
    exact (FiniteField.pow_finrank_eq_natCard 2 W).symm
  have h := subfield_eq_of_card (by positivity) hL hK
  ext x
  rw [mem_subfieldSpace, ← h]
  rfl

/-! ## The spread of scalar copies of a subfield -/

/-- A scalar copy of `K` that contains `x ≠ 0` is equal to `x • K`. -/
lemma smul_subfieldSpace_eq {K : Subfield E} {a x : E} (ha : a ≠ 0) (hx : x ≠ 0)
    (hxa : x ∈ a • subfieldSpace K) : a • subfieldSpace K = x • subfieldSpace K := by
  rw [mem_smul_iff ha, mem_subfieldSpace] at hxa
  ext y
  rw [mem_smul_iff ha, mem_smul_iff hx, mem_subfieldSpace, mem_subfieldSpace]
  constructor
  · intro hy
    have := K.mul_mem (K.inv_mem hxa) hy
    rwa [show (a⁻¹ * x)⁻¹ * (a⁻¹ * y) = x⁻¹ * y by field_simp] at this
  · intro hy
    have := K.mul_mem hxa hy
    rwa [show a⁻¹ * x * (x⁻¹ * y) = a⁻¹ * y by field_simp] at this

/-- The nonzero elements of the scalar copies of a subfield partition the nonzero elements
of `E`. -/
theorem existsUnique_mem_spread {K : Subfield E} {x : E} (hx : x ≠ 0) :
    ∃! V, V ∈ MulAction.orbit Eˣ (subfieldSpace K) ∧ x ∈ V := by
  refine ⟨x • subfieldSpace K, ⟨mem_orbit_iff.2 ⟨x, hx, rfl⟩, ?_⟩, ?_⟩
  · simpa using mul_mem_smul (a := x) (V := subfieldSpace K) K.one_mem
  · rintro _ ⟨hV, hxV⟩
    obtain ⟨a, ha, rfl⟩ := mem_orbit_iff.1 hV
    exact smul_subfieldSpace_eq ha hx hxV

/-- Two distinct scalar copies of a subfield with `2 ^ k` elements have distance `2k`. -/
theorem subspaceDist_spread [Finite E] {k : ℕ} {K : Subfield E} (hK : Nat.card K = 2 ^ k)
    {U W : Submodule (ZMod 2) E} (hU : U ∈ MulAction.orbit Eˣ (subfieldSpace K))
    (hW : W ∈ MulAction.orbit Eˣ (subfieldSpace K)) (hUW : U ≠ W) : subspaceDist U W = 2 * k := by
  have hbot : U ⊓ W = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hxU, hxW⟩
    by_contra hx0
    exact hUW ((existsUnique_mem_spread (K := K) hx0).unique ⟨hU, hxU⟩ ⟨hW, hxW⟩)
  have hC := isCyclicCode_orbit (finrank_subfieldSpace hK)
  rw [subspaceDist_eq (hC.finrank_eq U hU) (hC.finrank_eq W hW), hbot, finrank_bot, mul_zero,
    Nat.sub_zero]

/-- The scalars that preserve the subfield `K` are its nonzero elements, so there are `|K| - 1` of
them. -/
lemma natCard_stabilizer (K : Subfield E) :
    Nat.card (MulAction.stabilizer Eˣ (subfieldSpace K)) = Nat.card K - 1 := by
  have hrange : ((MulAction.stabilizer Eˣ (subfieldSpace K) : Subgroup Eˣ) : Set Eˣ) =
      Set.range (Units.map (K.subtype : K →* E)) := by
    ext u
    rw [SetLike.mem_coe, MulAction.mem_stabilizer_iff]
    constructor
    · intro hu
      have hmem : (u : E) ∈ (u : E) • subfieldSpace K := by
        simpa using mul_mem_smul (a := (u : E)) (V := subfieldSpace K) K.one_mem
      rw [show (u : E) • subfieldSpace K = subfieldSpace K from hu] at hmem
      exact ⟨Units.mk0 ⟨u, hmem⟩ fun h => u.ne_zero (congrArg Subtype.val h), Units.ext rfl⟩
    · rintro ⟨v, rfl⟩
      have hv0 : ((v : K) : E) ≠ 0 := fun h => v.ne_zero (Subtype.ext h)
      have := smul_subfieldSpace_eq (K := K) one_ne_zero hv0
        (by rw [one_smul]; exact (v : K).2)
      rw [one_smul] at this
      exact this.symm
  calc Nat.card (MulAction.stabilizer Eˣ (subfieldSpace K))
      = Nat.card (Set.range (Units.map (K.subtype : K →* E))) := by rw [← hrange]; rfl
    _ = Nat.card Kˣ :=
        Nat.card_congr (Equiv.ofInjective _ (Units.map_injective K.subtype_injective)).symm
    _ = Nat.card K - 1 := Nat.card_units K

/-- There are `2 ^ k + 1` scalar copies of the subfield with `2 ^ k` elements. -/
theorem ncard_spread {k : ℕ} (hE : Nat.card E = 2 ^ (2 * k)) {K : Subfield E}
    (hK : Nat.card K = 2 ^ k) :
    (MulAction.orbit Eˣ (subfieldSpace K)).ncard = 2 ^ k + 1 := by
  have h := Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup Eˣ (subfieldSpace K))
  rw [Nat.card_prod, natCard_stabilizer, hK, Nat.card_units, hE, Nat.card_coe_set_eq] at h
  have hq : 1 < 2 ^ k := Nat.one_lt_two_pow (ne_zero_of_card hE)
  have h2 : 2 ^ (2 * k) - 1 = (2 ^ k + 1) * (2 ^ k - 1) := by
    rw [mul_comm 2 k, pow_mul]
    exact Nat.sq_sub_sq (2 ^ k) 1
  rw [h2] at h
  exact Nat.eq_of_mul_eq_mul_right (by omega) h

/-! ## Cyclic codes with distance at least `2k - 2` -/

/-- Let `C` be a cyclic code whose distinct members have distance at least `2k - 2`, with `k ≥ 4`.
A member of `C` that contains one is closed under multiplication. -/
lemma mul_mem_of_mem_code {k : ℕ} (hk : 4 ≤ k) (hE : Nat.card E = 2 ^ (2 * k))
    {C : Set (Submodule (ZMod 2) E)} (hC : IsCyclicCode k C)
    (hd : C.Pairwise fun U W => 2 * k - 2 ≤ subspaceDist U W)
    {W : Submodule (ZMod 2) E} (hW : W ∈ C) (h1 : (1 : E) ∈ W) :
    ∀ x ∈ W, ∀ y ∈ W, x * y ∈ W := by
  have := finite_of_card hE
  -- By the distance condition a copy that meets `W` in dimension at least two is `W` itself.
  have key : ∀ a : E, a ≠ 0 → 2 ≤ finrank (ZMod 2) ↥(W ⊓ a • W) → a • W = W := by
    intro a ha h2
    by_contra hne
    have haW := hC.smul_mem a ha W hW
    have h3 : 2 * k - 2 ≤ subspaceDist W (a • W) := hd hW haW (Ne.symm hne)
    have h4 := subspaceDist_add_two_mul (hC.finrank_eq W hW) (hC.finrank_eq _ haW)
    omega
  obtain ⟨t, ht0, ht1, ht⟩ := exists_two_le_finrank_inf hk hE W (hC.finrank_eq W hW)
  have htW : ∀ x ∈ W, t * x ∈ W := fun x hx => by
    have := mul_mem_smul (a := t) hx
    rwa [key t ht0 ht] at this
  have htmem : t ∈ W := by simpa using htW 1 h1
  intro x hx y hy
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  -- For `x ≠ 0` in `W` the elements `x` and `t * x` lie in both `W` and `x • W`.
  have hxW : x • W = W := by
    have hxx : x ∈ x • W := by simpa using mul_mem_smul (a := x) h1
    have htx : t * x ∈ x • W := by simpa [mul_comm] using mul_mem_smul (a := x) htmem
    refine key x hx0 (two_le_finrank ⟨hx, hxx⟩ ⟨htW x hx, htx⟩ hx0 (mul_ne_zero ht0 hx0) ?_)
    intro h
    exact ht1 (mul_right_cancel₀ hx0 (by rw [one_mul]; exact h.symm))
  have := mul_mem_smul (a := x) hy
  rwa [hxW] at this

/-- **Codes with distance at least `2k - 2`.** Let `k ≥ 4` and let `K` be the subfield of `E` with
`2 ^ k` elements. A set `C` of subspaces is a cyclic code of `k`-dimensional subspaces whose
distinct members have distance at least `2k - 2` if and only if it is the set of all scalar copies
`a • K`, `a ≠ 0`. -/
theorem cyclicCode_iff_spread {k : ℕ} (hk : 4 ≤ k) (hE : Nat.card E = 2 ^ (2 * k))
    {K : Subfield E} (hK : Nat.card K = 2 ^ k) (C : Set (Submodule (ZMod 2) E)) :
    (IsCyclicCode k C ∧ C.Pairwise fun U W => 2 * k - 2 ≤ subspaceDist U W) ↔
      C = MulAction.orbit Eˣ (subfieldSpace K) := by
  have := finite_of_card hE
  constructor
  · rintro ⟨hC, hd⟩
    have hmem : ∀ V ∈ C, ∃ v : E, v ≠ 0 ∧ v • subfieldSpace K = V := by
      intro V hV
      have hpos : 0 < finrank (ZMod 2) V := by rw [hC.finrank_eq V hV]; omega
      have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ZMod 2) hpos
      obtain ⟨⟨v, hv⟩, hne⟩ := exists_ne (0 : V)
      have hv0 : v ≠ 0 := fun h => hne (Subtype.ext h)
      have hW := hC.smul_mem v⁻¹ (inv_ne_zero hv0) V hV
      have h1 : (1 : E) ∈ v⁻¹ • V := by
        simpa [inv_mul_cancel₀ hv0] using mul_mem_smul (a := v⁻¹) hv
      refine ⟨v, hv0, ?_⟩
      rw [← eq_subfieldSpace hK (hC.finrank_eq _ hW) h1 (mul_mem_of_mem_code hk hE hC hd hW h1),
        smul_smul, mul_inv_cancel₀ hv0, one_smul]
    ext V
    constructor
    · intro hV
      exact mem_orbit_iff.2 (hmem V hV)
    · intro hV
      obtain ⟨a, ha, rfl⟩ := mem_orbit_iff.1 hV
      obtain ⟨V₀, hV₀⟩ := hC.nonempty
      obtain ⟨v, hv0, hv⟩ := hmem V₀ hV₀
      have := hC.smul_mem (a * v⁻¹) (mul_ne_zero ha (inv_ne_zero hv0)) V₀ hV₀
      rwa [← hv, smul_smul, inv_mul_cancel_right₀ hv0] at this
  · rintro rfl
    refine ⟨isCyclicCode_orbit (finrank_subfieldSpace hK), fun U hU W hW hUW => ?_⟩
    show 2 * k - 2 ≤ subspaceDist U W
    rw [subspaceDist_spread hK hU hW hUW]
    exact Nat.sub_le _ _

end BinarySidonCyclicCodes

open Finset
open scoped Classical
open Prove2MeBinaryCyclicCode
open BinarySidonCyclicCodes

namespace BinaryCyclicBridge

open Module Pointwise

noncomputable section

variable {E : Type} [Field E] [Fintype E] [Algebra (ZMod 2) E]

/-- The underlying finset of an `𝔽₂`-submodule of `E`. -/
noncomputable def toFinset (V : Submodule (ZMod 2) E) : Finset E :=
  Finset.univ.filter (fun x : E => x ∈ V)

@[simp] lemma mem_toFinset {V : Submodule (ZMod 2) E} {x : E} :
    x ∈ toFinset V ↔ x ∈ V := by
  simp [toFinset]

lemma toFinset_injective : Function.Injective (toFinset : Submodule (ZMod 2) E → Finset E) := by
  intro U V h
  ext x
  have hx := Finset.ext_iff.mp h x
  simpa using hx

lemma toFinset_card (V : Submodule (ZMod 2) E) :
    (toFinset V).card = Fintype.card V := by
  simpa [toFinset] using (Fintype.card_subtype (fun x : E => x ∈ V)).symm

lemma toFinset_card_of_finrank (V : Submodule (ZMod 2) E) (k : ℕ)
    (hV : Module.finrank (ZMod 2) V = k) :
    (toFinset V).card = 2 ^ k := by
  rw [toFinset_card]
  have h := Module.card_eq_pow_finrank (K := ZMod 2) (V := V)
  simpa [hV] using h

lemma finrank_eq_of_toFinset_card (V : Submodule (ZMod 2) E) (k : ℕ)
    (h : (toFinset V).card = 2 ^ k) :
    Module.finrank (ZMod 2) V = k := by
  have hnat : Nat.card V = 2 ^ k := by
    rw [Nat.card_eq_fintype_card, ← toFinset_card V, h]
  exact BinarySidonCyclicCodes.finrank_of_card hnat

lemma toFinset_smul_eq_scale (a : E) (V : Submodule (ZMod 2) E) :
    toFinset (a • V) = scale a (toFinset V) := by
  ext y
  constructor
  · intro hy
    rw [mem_toFinset, Submodule.mem_smul_pointwise_iff_exists] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [scale, Finset.mem_image]
    exact ⟨x, by simpa using hx, by simp [smul_eq_mul]⟩
  · intro hy
    rw [scale, Finset.mem_image] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [mem_toFinset, Submodule.mem_smul_pointwise_iff_exists]
    exact ⟨x, by simpa using hx, by simp [smul_eq_mul]⟩

noncomputable def submoduleOfFinset (U : Finset E) (h0 : (0 : E) ∈ U)
    (hadd : ∀ x ∈ U, ∀ y ∈ U, x + y ∈ U) : Submodule (ZMod 2) E :=
  AddSubgroup.toZModSubmodule 2
    { carrier := (U : Set E)
      zero_mem' := by simpa using h0
      add_mem' := by
        intro x y hx hy
        exact hadd x hx y hy
      neg_mem' := by
        intro x hx
        have hxx : x + x = 0 := by
          have h2 : (2 : E) = 0 := BinarySidonCyclicCodes.two_eq_zero
          calc
            x + x = (2 : E) * x := by ring
            _ = 0 := by rw [h2, zero_mul]
        have hneg : -x = x := by
          calc
            -x = -x + 0 := by rw [add_zero]
            _ = -x + (x + x) := by rw [hxx]
            _ = (-x + x) + x := by rw [add_assoc]
            _ = 0 + x := by rw [neg_add_cancel]
            _ = x := by rw [zero_add]
        rw [hneg]
        exact hx }

lemma toFinset_submoduleOfFinset (U : Finset E) (h0 : (0 : E) ∈ U)
    (hadd : ∀ x ∈ U, ∀ y ∈ U, x + y ∈ U) :
    toFinset (submoduleOfFinset U h0 hadd) = U := by
  ext x
  simp [toFinset, submoduleOfFinset]

lemma toFinset_subfieldSpace_eq_fixed (K : Subfield E) {k : ℕ}
    (hk0 : k ≠ 0) (hK : Nat.card K = 2 ^ k) :
    toFinset (subfieldSpace K) =
      Finset.univ.filter (fun x : E => x ^ (2 ^ k : ℕ) = x) := by
  classical
  let F0 : Finset E := Finset.univ.filter (fun x : E => x ^ (2 ^ k : ℕ) = x)
  have hstep1 : ∀ x ∈ K, x ^ (2 ^ k : ℕ) = x := by
    intro x hx
    let y : K := ⟨x, hx⟩
    have hcardK : Fintype.card K = 2 ^ k := by
      rw [Fintype.card_eq_nat_card, hK]
    have hy := FiniteField.pow_card y
    rw [hcardK] at hy
    simpa using congrArg Subtype.val hy
  have hsub : toFinset (subfieldSpace K) ⊆ F0 := by
    intro x hx
    rw [mem_toFinset] at hx
    have hxK : x ∈ K := by simpa using hx
    simp only [F0, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hstep1 x hxK
  have hKfin_card : (toFinset (subfieldSpace K)).card = 2 ^ k := by
    have hfilter : (Finset.univ.filter (fun x : E => x ∈ subfieldSpace K)) =
        (Finset.univ.filter (fun x : E => x ∈ K)) := by
      ext x
      simp
    calc
      (toFinset (subfieldSpace K)).card
          = (Finset.univ.filter (fun x : E => x ∈ subfieldSpace K)).card := rfl
      _ = (Finset.univ.filter (fun x : E => x ∈ K)).card := by rw [hfilter]
      _ = Fintype.card K := (Fintype.card_subtype (fun x : E => x ∈ K)).symm
      _ = 2 ^ k := by rw [Fintype.card_eq_nat_card, hK]
  let P : Polynomial E := Polynomial.X ^ (2 ^ k) - Polynomial.X
  have hq1 : 1 < 2 ^ k := Nat.one_lt_two_pow hk0
  have hP0 : P ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero E hq1
  have hPdeg : P.natDegree = 2 ^ k := FiniteField.X_pow_card_sub_X_natDegree_eq E hq1
  have hF0sub : F0 ⊆ P.roots.toFinset := by
    intro x hx
    simp only [F0, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0]
    simp [P, hx]
  have hF0le : F0.card ≤ 2 ^ k := by
    calc
      F0.card ≤ P.roots.toFinset.card := Finset.card_le_card hF0sub
      _ ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := P.card_roots'
      _ = 2 ^ k := hPdeg
  have hEq : toFinset (subfieldSpace K) = F0 :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hKfin_card]; exact hF0le)
  rw [hEq]

lemma mem_spread_iff (k : ℕ) (hk0 : k ≠ 0) {K : Subfield E} (hK : Nat.card K = 2 ^ k)
    (U : Finset E) :
    U ∈ spread k E ↔ ∃ V ∈ MulAction.orbit Eˣ (subfieldSpace K), toFinset V = U := by
  classical
  have hFix := toFinset_subfieldSpace_eq_fixed (E := E) K hk0 hK
  constructor
  · intro hU
    rw [spread, Finset.mem_image] at hU
    obtain ⟨t, ht, rfl⟩ := hU
    have ht0 : t ≠ 0 := by simpa using ht
    refine ⟨t • subfieldSpace K, ?_, ?_⟩
    · exact BinarySidonCyclicCodes.mem_orbit_iff.2 ⟨t, ht0, rfl⟩
    · rw [toFinset_smul_eq_scale, hFix]
  · rintro ⟨V, hV, rfl⟩
    rw [BinarySidonCyclicCodes.mem_orbit_iff] at hV
    obtain ⟨t, ht0, rfl⟩ := hV
    rw [spread, Finset.mem_image]
    refine ⟨t, ?_, ?_⟩
    · simp [ht0]
    · rw [toFinset_smul_eq_scale, hFix]

lemma finrank_inf_le_one_of_toFinset_inter_card_le_two (U W : Submodule (ZMod 2) E)
    (hcard : (toFinset U ∩ toFinset W).card ≤ 2) :
    Module.finrank (ZMod 2) ↥(U ⊓ W) ≤ 1 := by
  rw [BinarySidonCyclicCodes.finrank_le_one_iff_forall]
  intro x hx y hy hx0 hy0
  have hx' : x ∈ U ∧ x ∈ W := by
    simpa [Submodule.mem_inf] using hx
  have hy' : y ∈ U ∧ y ∈ W := by
    simpa [Submodule.mem_inf] using hy
  have hxS : x ∈ toFinset U ∩ toFinset W := by
    rw [Finset.mem_inter]
    exact ⟨mem_toFinset.2 hx'.1, mem_toFinset.2 hx'.2⟩
  have hyS : y ∈ toFinset U ∩ toFinset W := by
    rw [Finset.mem_inter]
    exact ⟨mem_toFinset.2 hy'.1, mem_toFinset.2 hy'.2⟩
  have h0S : (0 : E) ∈ toFinset U ∩ toFinset W := by
    rw [Finset.mem_inter]
    exact ⟨mem_toFinset.2 U.zero_mem, mem_toFinset.2 W.zero_mem⟩
  by_contra hxy
  have hsub : ({0, x, y} : Finset E) ⊆ toFinset U ∩ toFinset W := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact h0S
    · exact hxS
    · exact hyS
  have h0not : (0 : E) ∉ ({x, y} : Finset E) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => hx0 h.symm, fun h => hy0 h.symm⟩
  have hxnot : x ∉ ({y} : Finset E) := by simpa using hxy
  have hcard3 : ({0, x, y} : Finset E).card = 3 := by
    rw [Finset.card_insert_of_notMem h0not,
      Finset.card_insert_of_notMem hxnot]
    simp
  have hle := Finset.card_le_card hsub
  omega

lemma cyclicCode_spread (k : ℕ) (hk : 4 ≤ k) (hEnat : Nat.card E = 2 ^ (2 * k))
    {K : Subfield E} (hK : Nat.card K = 2 ^ k) :
    cyclicCode k (spread k E) := by
  classical
  have hk0 : k ≠ 0 := by omega
  have hmem {U : Finset E} :
      U ∈ spread k E ↔ ∃ V ∈ MulAction.orbit Eˣ (subfieldSpace K), toFinset V = U :=
    mem_spread_iff (E := E) k hk0 hK U
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨toFinset (subfieldSpace K), ?_⟩
    rw [hmem]
    exact ⟨subfieldSpace K, MulAction.mem_orbit_self _, rfl⟩
  · intro U hU
    rw [hmem] at hU
    obtain ⟨V, hV, rfl⟩ := hU
    have hVdim : Module.finrank (ZMod 2) V = k := by
      obtain ⟨a, ha, rfl⟩ := BinarySidonCyclicCodes.mem_orbit_iff.1 hV
      rw [BinarySidonCyclicCodes.finrank_smul ha,
        BinarySidonCyclicCodes.finrank_subfieldSpace hK]
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact toFinset_card_of_finrank V k hVdim
    · exact mem_toFinset.2 V.zero_mem
    · intro x hx y hy
      rw [mem_toFinset] at hx hy ⊢
      exact V.add_mem hx hy
    · intro t ht
      rw [hmem]
      have hWmem : t • V ∈ MulAction.orbit Eˣ (subfieldSpace K) := by
        obtain ⟨a, ha, rfl⟩ := BinarySidonCyclicCodes.mem_orbit_iff.1 hV
        rw [BinarySidonCyclicCodes.mem_orbit_iff]
        exact ⟨t * a, mul_ne_zero ht ha, by rw [mul_smul]⟩
      exact ⟨t • V, hWmem, toFinset_smul_eq_scale t V⟩
  · intro U hU W hW hUW
    rw [hmem] at hU hW
    obtain ⟨U1, hU1, rfl⟩ := hU
    obtain ⟨W1, hW1, rfl⟩ := hW
    have hUW1 : U1 ≠ W1 := by
      intro h
      apply hUW
      rw [h]
    have hdimU : Module.finrank (ZMod 2) U1 = k := by
      obtain ⟨a, ha, rfl⟩ := BinarySidonCyclicCodes.mem_orbit_iff.1 hU1
      rw [BinarySidonCyclicCodes.finrank_smul ha,
        BinarySidonCyclicCodes.finrank_subfieldSpace hK]
    have hdimW : Module.finrank (ZMod 2) W1 = k := by
      obtain ⟨a, ha, rfl⟩ := BinarySidonCyclicCodes.mem_orbit_iff.1 hW1
      rw [BinarySidonCyclicCodes.finrank_smul ha,
        BinarySidonCyclicCodes.finrank_subfieldSpace hK]
    have hdist := BinarySidonCyclicCodes.subspaceDist_spread hK hU1 hW1 hUW1
    have hadd := BinarySidonCyclicCodes.subspaceDist_add_two_mul hdimU hdimW
    have hfin0 : Module.finrank (ZMod 2) ↥(U1 ⊓ W1) = 0 := by omega
    have hbot : U1 ⊓ W1 = ⊥ := (Submodule.finrank_eq_zero).1 hfin0
    have hEqInter : toFinset U1 ∩ toFinset W1 = toFinset (U1 ⊓ W1) := by
      ext x
      simp [toFinset, Submodule.mem_inf]
    rw [hEqInter, hbot]
    have hbotFinset : toFinset (⊥ : Submodule (ZMod 2) E) = {0} := by
      ext x
      simp [toFinset]
    rw [hbotFinset]
    simp

lemma cyclicCode_iff_eq_spread (k : ℕ) (hk : 4 ≤ k) (hEnat : Nat.card E = 2 ^ (2 * k))
    {K : Subfield E} (hK : Nat.card K = 2 ^ k) (C : Finset (Finset E)) :
    cyclicCode k C ↔ C = spread k E := by
  classical
  constructor
  · intro hC
    rcases hC with ⟨hne, hprops, hinter⟩
    let C' : Set (Submodule (ZMod 2) E) := {V | toFinset V ∈ C}
    have hCyc : BinarySidonCyclicCodes.IsCyclicCode k C' := by
      refine ⟨?_, ?_, ?_⟩
      · obtain ⟨U, hU⟩ := hne
        obtain ⟨-, h0U, haddU, -⟩ := hprops U hU
        let V : Submodule (ZMod 2) E := submoduleOfFinset U h0U haddU
        refine ⟨V, ?_⟩
        show toFinset V ∈ C
        rw [toFinset_submoduleOfFinset]
        exact hU
      · intro V hV
        have hcard : (toFinset V).card = 2 ^ k := (hprops (toFinset V) hV).1
        exact finrank_eq_of_toFinset_card V k hcard
      · intro a ha V hV
        have hVmem : toFinset V ∈ C := hV
        obtain ⟨-, -, -, hscalar⟩ := hprops (toFinset V) hVmem
        show toFinset (a • V) ∈ C
        rw [toFinset_smul_eq_scale]
        exact hscalar a ha
    have hDist : C'.Pairwise fun U W => 2 * k - 2 ≤ subspaceDist U W := by
      intro U hU W hW hneUW
      have hUmem : toFinset U ∈ C := hU
      have hWmem : toFinset W ∈ C := hW
      have hneFin : toFinset U ≠ toFinset W := by
        intro h
        exact hneUW (toFinset_injective h)
      have hcardInter : (toFinset U ∩ toFinset W).card ≤ 2 :=
        hinter (toFinset U) hUmem (toFinset W) hWmem hneFin
      have hdimInt := finrank_inf_le_one_of_toFinset_inter_card_le_two U W hcardInter
      have hdimU : Module.finrank (ZMod 2) U = k :=
        finrank_eq_of_toFinset_card U k (hprops (toFinset U) hUmem).1
      have hdimW : Module.finrank (ZMod 2) W = k :=
        finrank_eq_of_toFinset_card W k (hprops (toFinset W) hWmem).1
      have hdistEq := BinarySidonCyclicCodes.subspaceDist_eq hdimU hdimW
      rw [hdistEq]
      omega
    have hCeqOrbit : C' = MulAction.orbit Eˣ (subfieldSpace K) :=
      (BinarySidonCyclicCodes.cyclicCode_iff_spread hk hEnat hK C').1 ⟨hCyc, hDist⟩
    have hk0 : k ≠ 0 := by omega
    have hmem {U : Finset E} :
        U ∈ spread k E ↔ ∃ V ∈ MulAction.orbit Eˣ (subfieldSpace K), toFinset V = U :=
      mem_spread_iff (E := E) k hk0 hK U
    ext U
    rw [hmem]
    constructor
    · intro hU
      obtain ⟨-, h0U, haddU, -⟩ := hprops U hU
      let V : Submodule (ZMod 2) E := submoduleOfFinset U h0U haddU
      have hVto : toFinset V = U := toFinset_submoduleOfFinset U h0U haddU
      have hVC' : V ∈ C' := by
        show toFinset V ∈ C
        rw [hVto]
        exact hU
      rw [hCeqOrbit] at hVC'
      exact ⟨V, hVC', hVto⟩
    · rintro ⟨V, hVorb, rfl⟩
      have hVC' : V ∈ C' := by
        rw [hCeqOrbit]
        exact hVorb
      exact hVC'
  · intro hC
    rw [hC]
    exact cyclicCode_spread k hk hEnat hK

lemma card_spread (k : ℕ) (hk : 4 ≤ k) (hEnat : Nat.card E = 2 ^ (2 * k))
    {K : Subfield E} (hK : Nat.card K = 2 ^ k) :
    (spread k E).card = 2 ^ k + 1 := by
  classical
  let orbitFinset : Finset (Submodule (ZMod 2) E) :=
    (Finset.univ.erase (0 : E)).image (fun t : E => t • subfieldSpace K)
  have hmemOrbit : (orbitFinset : Set (Submodule (ZMod 2) E)) =
      MulAction.orbit Eˣ (subfieldSpace K) := by
    ext V
    constructor
    · intro hV
      rw [Finset.mem_coe, Finset.mem_image] at hV
      obtain ⟨t, ht, rfl⟩ := hV
      have ht0 : t ≠ 0 := by simpa using ht
      exact BinarySidonCyclicCodes.mem_orbit_iff.2 ⟨t, ht0, rfl⟩
    · intro hV
      rw [BinarySidonCyclicCodes.mem_orbit_iff] at hV
      obtain ⟨t, ht0, rfl⟩ := hV
      rw [Finset.mem_coe, Finset.mem_image]
      exact ⟨t, by simp [ht0], rfl⟩
  have hspreadImage : spread k E = orbitFinset.image toFinset := by
    ext U
    rw [mem_spread_iff (E := E) k (by omega) hK U, Finset.mem_image]
    constructor
    · rintro ⟨V, hV, rfl⟩
      refine ⟨V, ?_, rfl⟩
      have hVset : V ∈ (orbitFinset : Set (Submodule (ZMod 2) E)) := by
        rw [hmemOrbit]
        exact hV
      simpa using hVset
    · rintro ⟨V, hV, rfl⟩
      refine ⟨V, ?_, rfl⟩
      have hVset : V ∈ (orbitFinset : Set (Submodule (ZMod 2) E)) := by
        simpa using hV
      rw [← hmemOrbit]
      exact hVset
  calc
    (spread k E).card = (orbitFinset.image toFinset).card := by rw [hspreadImage]
    _ = orbitFinset.card := Finset.card_image_of_injective _ toFinset_injective
    _ = (orbitFinset : Set (Submodule (ZMod 2) E)).ncard :=
      (Set.ncard_coe_finset orbitFinset).symm
    _ = (MulAction.orbit Eˣ (subfieldSpace K)).ncard := by rw [hmemOrbit]
    _ = 2 ^ k + 1 := BinarySidonCyclicCodes.ncard_spread hEnat hK


end

end BinaryCyclicBridge

theorem solution (k : ℕ) (hk : 4 ≤ k) (E : Type) [Field E] [Fintype E]
    [CharP E 2] (hE : Fintype.card E = 2 ^ (2 * k)) :
    (spread k E).card = 2 ^ k + 1 ∧
    ∀ C : Finset (Finset E), cyclicCode k C ↔ C = spread k E := by
  classical
  letI : Algebra (ZMod 2) E := ZMod.algebra E 2
  have hEnat : Nat.card E = 2 ^ (2 * k) := by
    rw [Nat.card_eq_fintype_card, hE]
  obtain ⟨K, hK⟩ := BinarySidonCyclicCodes.exists_subfield hEnat
  exact ⟨BinaryCyclicBridge.card_spread k hk hEnat hK,
    fun C => BinaryCyclicBridge.cyclicCode_iff_eq_spread k hk hEnat hK C⟩

