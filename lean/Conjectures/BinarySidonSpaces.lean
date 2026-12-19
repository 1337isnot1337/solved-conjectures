import Mathlib.Combinatorics.Colex
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Module.Submodule.Pointwise
import Mathlib.FieldTheory.Separable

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

set_option hygiene false in
/-- `omega` after abstracting the powers `2 ^ i`, `2 ^ j`, `2 ^ k`. -/
macro "pomega" : tactic =>
  `(tactic| ((try generalize 2 ^ i = ti at *) <;> (try generalize 2 ^ j = tj at *) <;>
    (try generalize 2 ^ k = tk at *) <;> omega))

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
  linear_combination (B1^2*Y^6 + 3*B1*Y^7*b^2 + B1*Y^7 + 2*B1*Y^5*b + B1*Y^3 + C0*Y^6 +
    Y^6*b^3 + Y^6*b + Y^4*b^2 + Y^2*b) * h2

lemma char2_ident2 {R : Type*} [CommRing R] (h2 : (2 : R) = 0) (Y b B1 C0 : R) :
    (1 + (b * Y ^ 2 + Y ^ 3 * B1)) * (1 + Y ^ 4 + (b * Y ^ 2 + Y ^ 3 * B1) ^ 2) + Y ^ 6 * C0 =
      (1 + (b * Y ^ 2 + Y ^ 3 * B1) + (1 + b ^ 2) * Y ^ 4) + Y ^ 6 * (B1^3*Y^3 +
        3*B1^2*Y^2*b + B1^2 + 3*B1*Y*b^2 + B1*Y + C0 + b^3 + b) := by
  linear_combination (B1*Y^5*b) * h2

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
  congr 1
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
    · have := two_pow_lt_of_lt hi; have := Nat.two_pow_pos i; pomega
    · have := two_pow_lt_of_lt hi; have := Nat.two_pow_pos i; pomega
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
    exact Nat.pow_right_injective (le_refl 2) (show 2 ^ i = 2 ^ j by simp only at he; pomega)
  have hinj2 : Set.InjOn (fun i => 2 * 2 ^ k - 2 ^ i) (range k : Set ℕ) := by
    intro i hi j hj he
    simp only [coe_range, Set.mem_Iio] at hi hj
    have := two_pow_lt_of_lt hi; have := two_pow_lt_of_lt hj
    have := Nat.two_pow_pos i; have := Nat.two_pow_pos j
    exact Nat.pow_right_injective (le_refl 2) (show 2 ^ i = 2 ^ j by simp only at he; pomega)
  rw [sum_insert h0, sum_union hdisj, sum_image hinj1, sum_image hinj2, ← add_assoc]
  congr 1
  congr 1
  · rw [hf, add_zero, div_self hc0, C_1, pow_zero, mul_one]
  · rw [Bp]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    have := two_pow_lt_of_lt hi; have := Nat.two_pow_pos i
    rw [hf, bc, show 2 ^ k - 1 + (2 ^ k - 2 ^ i) = 2 * 2 ^ k - 1 - 2 ^ i by pomega]
  · rw [Cp]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    have := two_pow_lt_of_lt hi; have := Nat.two_pow_pos i
    rw [hf, dc, show 2 ^ k - 1 + (2 * 2 ^ k - 2 ^ i) = 3 * 2 ^ k - 1 - 2 ^ i by pomega]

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
  rw [Bp, hr, sum_insert (by simp), mul_sum]
  congr 1
  · rw [show 2 ^ k - 2 ^ (k - 1) = 2 * 2 ^ (k - 2) by omega]
  · refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    have : 2 ^ i ≤ 2 ^ (k - 2) := two_pow_le_of_le (by omega)
    rw [mul_left_comm, ← pow_add]
    congr 2
    omega

lemma Setup.Cp_split {k : ℕ} {V : Submodule (ZMod 2) E} (h : Setup k V) :
    ∃ C0 : E[X], Cp V k = X ^ (6 * 2 ^ (k - 2)) * C0 := by
  obtain ⟨h4, h2, hh⟩ := h.pow_facts
  refine ⟨∑ i ∈ range k, C (dc V k i) * X ^ (2 * 2 ^ k - 2 ^ i - 6 * 2 ^ (k - 2)), ?_⟩
  rw [Cp, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  have : 2 ^ i ≤ 2 ^ (k - 1) := two_pow_le_of_le (by omega)
  rw [mul_left_comm, ← pow_add]
  congr 2
  omega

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
    rw [reflect_C_mul_X_pow, revAt_le (by pomega)]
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
    rw [show 2 * 2 ^ k + 2 ^ i = (3 * 2 ^ k - 2 - (2 ^ k - 2 ^ i)) + 2 by pomega, pow_add]
    ring
  have hC1 : (X : E[X]) ^ 2 * X ^ (3 * 2 ^ k - 2) = X ^ (3 * 2 ^ k) := by
    rw [← pow_add]; congr 1; omega
  have hC2 : (X : E[X]) ^ 2 * (C (1 + bc V k (k - 1) ^ 2) * X ^ (3 * 2 ^ k - 2 - 2 ^ k)) =
      C (1 + bc V k (k - 1) ^ 2) * X ^ (2 * 2 ^ k) := by
    rw [mul_left_comm, ← pow_add]; congr 2; omega
  have hC3 : (X : E[X]) ^ 2 * (C (1 + bc V k (k - 1) ^ 2) * X ^ 2 ^ k) =
      C (1 + bc V k (k - 1) ^ 2) * X ^ (2 ^ k + 2) := by
    rw [mul_left_comm, ← pow_add]; congr 2; omega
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
  rw [ite_eq_right_iff]; rintro rfl; exact absurd subset_rfl h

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
    rw [ite_eq_right_iff]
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
  rw [ite_eq_right hn2, ite_eq_right hnq2, ite_eq_right hn3q, ite_eq_right hn2q,
    ite_eq_zero_of_not_subset _ (by rw [bits_Ico (by omega)]; exact hn2),
    ite_eq_zero_of_not_subset _ (by rw [bits_Ico (by omega)]; exact hnq2),
    ite_eq_zero_of_not_subset _ (by rw [bits_Ico (by omega)]; exact hn3q),
    ite_eq_zero_of_not_subset _ (by rw [bits_Ico (by omega)]; exact hn2q),
    sum_congr rfl hlowEq,
    sum_congr rfl (fun i hi => ite_eq_zero_of_not_subset _
      (by rw [bits_Ico (by omega)]; exact hn2qi i hi)),
    sum_congr rfl (fun i hi => ite_eq_right (hn2qi i hi))] at ht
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
      rw [bits_low_ge2 (by omega) hc.le, ite_eq_right]
      simp; omega
  have hS2 : ∑ i ∈ range k, (if {k} ⊆ bits (2 * 2 ^ k + 2 ^ i) then bc V k i else 0) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    rw [mem_range] at hi
    rw [bits_2q_i hi, ite_eq_right]; simp; omega
  have hR1 : ∑ i ∈ range k, (if 2 ^ k = 2 ^ k - 2 ^ i + 2 then bc V k i else 0) = bc V k 1 := by
    rw [sum_eq_single 1]
    · rw [ite_eq_left]; have := h.q_ge; norm_num; omega
    · intro c hc hc1
      rw [ite_eq_right]
      intro he
      have : 2 ^ c = 2 ^ 1 := by
        have := two_pow_lt_of_lt (mem_range.1 hc); have := Nat.two_pow_pos c; norm_num; omega
      exact hc1 (Nat.pow_right_injective (le_refl 2) this)
    · intro h1; exact absurd hm1 h1
  have hR2 : ∑ i ∈ range k, (if 2 ^ k = 2 * 2 ^ k + 2 ^ i then bc V k i else 0) = 0 := by
    refine sum_eq_zero fun i _ => ?_
    rw [ite_eq_right]; have := Nat.two_pow_pos i; have := Nat.two_pow_pos k; omega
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
    sum_eq_zero fun i hi => ite_eq_right (hlow i hi)
  have hR1 : ∑ i ∈ range k, (if 2 * 2 ^ k = 2 ^ k - 2 ^ i + 2 then bc V k i else 0) = 0 :=
    sum_eq_zero fun i hi => ite_eq_zero_of_not_subset _ (by rw [bits_2q]; exact hlow i hi)
  have hS2 : ∑ i ∈ range k, (if {k + 1} ⊆ bits (2 * 2 ^ k + 2 ^ i) then bc V k i else 0) =
      ∑ i ∈ range k, bc V k i := by
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [bits_2q_i hi, ite_eq_left]; simp
  have hR2 : ∑ i ∈ range k, (if 2 * 2 ^ k = 2 * 2 ^ k + 2 ^ i then bc V k i else 0) = 0 := by
    refine sum_eq_zero fun i _ => ?_
    rw [ite_eq_right]; have := Nat.two_pow_pos i; omega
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
    · rw [ite_eq_left ⟨hj2, le_rfl⟩] at ht; exact ht
    · intro i hi hij
      by_cases hc : 2 ≤ i ∧ i ≤ j
      · rw [ite_eq_left hc]; exact ih i (lt_of_le_of_ne hc.2 hij) hc.1 (by omega)
      · exact ite_eq_right hc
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
    have : 6 * t ≤ 16 * (t * t) := by nlinarith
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

/-- The ten-row resultant matrix, with columns `0` and `1` divided by `X²`. -/
noncomputable def Nm (a b c d : E) : Matrix (Fin 10) (Fin 10) E[X] :=
  let S0 : E[X] := X ^ 6 + C d * X ^ 2 + C b * X ^ 5 + C a * X ^ 4
  let S0' : E[X] := X ^ 4 + C d + C b * X ^ 3 + C a * X ^ 2
  let S2 : E[X] := C c * X ^ 2 + C c * X ^ 4
  let S4 : E[X] := 1 + C d * X ^ 4 + C b * X + C a * X ^ 2
  let T0 : E[X] := X ^ 4
  let T0' : E[X] := X ^ 2
  let T1 : E[X] := C b * X ^ 4
  let T1' : E[X] := C b * X ^ 2
  let T2 : E[X] := C c * X ^ 2 + C d + C a * X ^ 4
  let T4 : E[X] := C c * X ^ 2 + C d * X ^ 4 + C a
  let T5 : E[X] := C b
  let T6 : E[X] := 1
  Matrix.of ![
    ![S0', 0, S2, 0, S4, 0, 0, 0, 0, 0],
    ![0, S0', 0, S2, 0, S4, 0, 0, 0, 0],
    ![0, 0, S0, 0, S2, 0, S4, 0, 0, 0],
    ![0, 0, 0, S0, 0, S2, 0, S4, 0, 0],
    ![T0', T1', T2, 0, T4, T5, T6, 0, 0, 0],
    ![0, T0', T1, T2, 0, T4, T5, T6, 0, 0],
    ![0, 0, T0, T1, T2, 0, T4, T5, T6, 0],
    ![0, 0, 0, T0, T1, T2, 0, T4, T5, T6],
    ![0, 0, 0, 0, S0, 0, S2, 0, S4, 0],
    ![0, 0, 0, 0, 0, S0, 0, S2, 0, S4]]

/-- Row shifts. -/
def sh : Fin 10 → ℕ := ![0, 0, 0, 0, 2, 2, 2, 2, 0, 0]

/-- Column shifts. -/
def ch : Fin 10 → ℕ := ![2, 2, 0, 0, 0, 0, 0, 0, 2, 2]

lemma Nm_deg (a b c d : E) (i j : Fin 10) :
    (X ^ sh i * Nm a b c d i j * X ^ ch j).natDegree ≤ 6 := by
  fin_cases i <;> fin_cases j <;> simp [Nm, sh, ch] <;> compute_degree!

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

lemma coeff_shift (p : E[X]) (s t : ℕ) (h : s + t ≤ 6) :
    (X ^ s * p * X ^ t).coeff 6 = p.coeff (6 - s - t) := by
  rw [mul_comm (X ^ s * p), ← mul_assoc, ← pow_add, coeff_X_pow_mul', ite_eq_left (by omega)]
  congr 1; omega

lemma sh_ch_le (i j : Fin 10) : sh i + ch j ≤ 6 := by
  fin_cases i <;> fin_cases j <;> simp [sh, ch]

lemma Nm_coeff (a b c d : E) (i j : Fin 10) :
    (X ^ sh i * Nm a b c d i j * X ^ ch j).coeff 6 = Lexp a b d i j := by
  rw [coeff_shift _ _ _ (sh_ch_le i j)]
  fin_cases i <;> fin_cases j <;>
    simp [Nm, sh, ch, Lexp, coeff_X_pow, coeff_C_mul, coeff_one]

lemma det_Lexp (a b d : E) : (Lexp a b d).det = d ^ 6 := by
  rw [Matrix.det_of_isLowerTriangular]
  · simp [Fin.prod_univ_succ, Lexp]
    ring
  · intro i j hij
    rw [OrderDual.toDual_lt_toDual] at hij
    fin_cases i <;> fin_cases j <;> simp [Lexp] at hij ⊢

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
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Nm, RingHom.mapMatrix_apply]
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
