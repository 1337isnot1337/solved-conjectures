import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.CharP.Lemmas

set_option linter.unusedSectionVars false

namespace NihoFourValues

open Finset Polynomial

variable {E : Type*} [Field E] [Fintype E] [DecidableEq E] [CharP E 2]

/-- The absolute trace `Tr_{E/F_2}(x) = ∑_{i < 2m} x^(2^i)` of `E = F_{q^2}`, `q = 2^m`. -/
def absTr (m : ℕ) (x : E) : E := ∑ i ∈ range (2 * m), x ^ (2 ^ i)

/-- The absolute trace of `F_q`, `q = 2^m`, written as a polynomial function on `E`. -/
def trq (m : ℕ) (x : E) : E := ∑ i ∈ range m, x ^ (2 ^ i)

/-- The Walsh sum `W_d(a) = ∑_{x ∈ E} (-1)^{Tr_{E/F_2}(x^d - a x)}`. -/
def walsh (m d : ℕ) (a : E) : ℤ :=
  ∑ x : E, if absTr m (x ^ d - a * x) = 0 then 1 else -1

/-- The unit circle `U = {u ∈ E : u^(q+1) = 1}`. -/
noncomputable def U (E : Type*) [Field E] (m : ℕ) : Finset E := nthRootsFinset (2 ^ m + 1) (1 : E)

/-- The subfield `F_q = {x ∈ E : x^q = x}`. -/
def Fq (E : Type*) [Field E] [Fintype E] [DecidableEq E] (m : ℕ) : Finset E :=
  univ.filter (fun x : E => x ^ (2 ^ m) = x)

theorem mem_U {m : ℕ} {u : E} : u ∈ U E m ↔ u ^ (2 ^ m + 1) = 1 :=
  mem_nthRootsFinset (by positivity) _

theorem mem_Fq {m : ℕ} {x : E} : x ∈ Fq E m ↔ x ^ (2 ^ m) = x := by
  simp [Fq]

theorem frob (x y : E) (i : ℕ) : (x + y) ^ (2 ^ i) = x ^ (2 ^ i) + y ^ (2 ^ i) :=
  add_pow_char_pow x y 2 i

section card

variable {m : ℕ} (hE : Fintype.card E = 2 ^ (2 * m))
include hE

theorem m_pos : 0 < m := by
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h
    have := Fintype.one_lt_card (α := E)
    simp [hE] at this
  · exact h

theorem pow_q_sq (x : E) : (x ^ (2 ^ m)) ^ (2 ^ m) = x := by
  have := FiniteField.pow_card x
  rw [hE] at this
  rw [← pow_mul, ← pow_add, ← two_mul]
  exact this

theorem one_lt_card_sub : 0 < 2 ^ (2 * m) - 1 := by
  have : 2 ≤ 2 ^ (2 * m) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (2 * m) := Nat.pow_le_pow_right (by norm_num) (by have := m_pos hE; omega)
  omega

omit hE in
theorem q_sq_sub_one : 2 ^ (2 * m) - 1 = (2 ^ m - 1) * (2 ^ m + 1) := by
  have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have : 2 ^ (2 * m) = 2 ^ m * 2 ^ m := by rw [two_mul, pow_add]
  rw [this]
  obtain ⟨p, hp⟩ : ∃ p, 2 ^ m = p + 1 := ⟨2 ^ m - 1, by omega⟩
  rw [hp]
  simp only [Nat.add_sub_cancel]
  ring_nf
  omega

theorem exists_generator : ∃ g : E, IsPrimitiveRoot g (2 ^ (2 * m) - 1) := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Eˣ)
  refine ⟨(g : E), ?_⟩
  rw [IsPrimitiveRoot.coe_units_iff]
  have hc : Nat.card Eˣ = 2 ^ (2 * m) - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, hE]
  rw [← hc, ← hg]
  exact IsPrimitiveRoot.orderOf g

theorem exists_prim_U : ∃ ζ : E, IsPrimitiveRoot ζ (2 ^ m + 1) := by
  obtain ⟨g, hg⟩ := exists_generator hE
  exact ⟨g ^ (2 ^ m - 1), hg.pow (one_lt_card_sub hE) (q_sq_sub_one (m := m))⟩

theorem exists_prim_Fq : ∃ ζ : E, IsPrimitiveRoot ζ (2 ^ m - 1) := by
  obtain ⟨g, hg⟩ := exists_generator hE
  exact ⟨g ^ (2 ^ m + 1), hg.pow (one_lt_card_sub hE) (by rw [q_sq_sub_one (m := m), mul_comm])⟩

theorem card_U : (U E m).card = 2 ^ m + 1 := by
  obtain ⟨ζ, hζ⟩ := exists_prim_U hE
  exact hζ.card_nthRootsFinset

end card

theorem two_eq_zero' : (2 : E) = 0 := CharTwo.two_eq_zero

theorem neg_one_eq_one : (-1 : E) = 1 := CharTwo.neg_eq 1

theorem eq_one_of_sq_eq_one {v : E} (h : v ^ 2 = 1) : v = 1 := by
  have h2 : (v + 1) ^ 2 = 0 := by
    have := frob v 1 1
    simp only [pow_one, one_pow] at this
    rw [this, h]; exact CharTwo.add_self_eq_zero 1
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2
  rw [← CharTwo.sub_eq_add, sub_eq_zero] at this
  exact this

theorem natCast_eq_zero_iff_even (n : ℕ) : (n : E) = 0 ↔ 2 ∣ n := CharP.cast_eq_zero_iff E 2 n

section card2

variable {m : ℕ} (hE : Fintype.card E = 2 ^ (2 * m))
include hE

theorem cast_two_pow_m : ((2 ^ m : ℕ) : E) = 0 := by
  rw [natCast_eq_zero_iff_even]
  exact dvd_pow_self 2 (m_pos hE).ne'

theorem U_ne_zero {u : E} (hu : u ∈ U E m) : u ≠ 0 := by
  rintro rfl
  rw [mem_U] at hu
  simp at hu

theorem U_pow_q {u : E} (hu : u ∈ U E m) : u ^ (2 ^ m) = u⁻¹ := by
  rw [mem_U, pow_succ] at hu
  exact eq_inv_of_mul_eq_one_left hu

theorem U_inv_mem {u : E} (hu : u ∈ U E m) : u⁻¹ ∈ U E m := by
  rw [mem_U] at *
  rw [inv_pow, hu, inv_one]

theorem U_mul_mem {u v : E} (hu : u ∈ U E m) (hv : v ∈ U E m) : u * v ∈ U E m := by
  rw [mem_U] at *
  rw [mul_pow, hu, hv, one_mul]

theorem one_mem_U : (1 : E) ∈ U E m := by
  rw [mem_U, one_pow]

theorem Fq_add_mem {x y : E} (hx : x ∈ Fq E m) (hy : y ∈ Fq E m) : x + y ∈ Fq E m := by
  rw [mem_Fq] at *
  rw [frob, hx, hy]

theorem Fq_mul_mem {x y : E} (hx : x ∈ Fq E m) (hy : y ∈ Fq E m) : x * y ∈ Fq E m := by
  rw [mem_Fq] at *
  rw [mul_pow, hx, hy]

theorem Fq_inv_mem {x : E} (hx : x ∈ Fq E m) : x⁻¹ ∈ Fq E m := by
  rw [mem_Fq] at *
  rw [inv_pow, hx]

theorem Fq_erase_zero : (Fq E m).erase 0 = nthRootsFinset (2 ^ m - 1) (1 : E) := by
  have hq : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hpos : 0 < 2 ^ m - 1 := by
    have : 2 ≤ 2 ^ m := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (m_pos hE)
    omega
  ext x
  rw [mem_erase, mem_Fq, mem_nthRootsFinset hpos]
  constructor
  · rintro ⟨hx0, hx⟩
    have : x ^ (2 ^ m - 1) * x = 1 * x := by
      rw [← pow_succ, Nat.sub_add_cancel hq, one_mul, hx]
    exact mul_right_cancel₀ hx0 this
  · intro hx
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [zero_pow hpos.ne'] at hx
      exact zero_ne_one hx
    refine ⟨hx0, ?_⟩
    rw [← Nat.sub_add_cancel hq, pow_succ, hx, one_mul]

theorem card_Fq_erase : ((Fq E m).erase 0).card = 2 ^ m - 1 := by
  rw [Fq_erase_zero hE]
  obtain ⟨ζ, hζ⟩ := exists_prim_Fq hE
  exact hζ.card_nthRootsFinset

theorem zero_mem_Fq : (0 : E) ∈ Fq E m := by
  rw [mem_Fq, zero_pow (by positivity)]

theorem card_Fq : (Fq E m).card = 2 ^ m := by
  have := card_erase_of_mem (zero_mem_Fq hE)
  rw [card_Fq_erase hE] at this
  have hq : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have h1 : 1 ≤ (Fq E m).card := card_pos.mpr ⟨0, zero_mem_Fq hE⟩
  omega

/-- On `F_q` the trace is idempotent, so takes values in `{0,1}`. -/
theorem trq_sq {w : E} (hw : w ∈ Fq E m) : trq m w ^ 2 = trq m w := by
  rw [mem_Fq] at hw
  have hsq : trq m w ^ 2 = ∑ i ∈ range m, w ^ (2 ^ (i + 1)) := by
    unfold trq
    rw [sum_pow_char (p := 2)]
    refine sum_congr rfl fun i _ => ?_
    rw [← pow_mul, pow_succ]
  have h1 : ∑ i ∈ range (m + 1), w ^ (2 ^ i) = ∑ i ∈ range m, w ^ (2 ^ (i + 1)) + w := by
    rw [sum_range_succ']; simp
  have h2 : ∑ i ∈ range (m + 1), w ^ (2 ^ i) = trq m w + w := by
    rw [sum_range_succ, hw]; rfl
  rw [hsq]
  have := h1.symm.trans h2
  exact add_right_cancel this

theorem trq_zero_or_one {w : E} (hw : w ∈ Fq E m) : trq m w = 0 ∨ trq m w = 1 := by
  have h := trq_sq hE hw
  have : trq m w * (trq m w - 1) = 0 := by rw [mul_sub, mul_one, ← sq, h, sub_self]
  rcases mul_eq_zero.mp this with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)

theorem trq_mem_Fq (w : E) (hw : w ∈ Fq E m) : trq m w ∈ Fq E m := by
  rcases trq_zero_or_one hE hw with h | h <;> rw [h]
  · exact zero_mem_Fq hE
  · rw [mem_Fq, one_pow]

end card2

theorem trq_add (m : ℕ) (x y : E) : trq m (x + y) = trq m x + trq m y := by
  unfold trq
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => frob x y i

theorem absTr_eq (m : ℕ) (y : E) : absTr m y = trq m (y + y ^ (2 ^ m)) := by
  unfold absTr trq
  rw [two_mul, sum_range_add, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [frob, ← pow_mul, ← pow_add]

section card3

variable {m : ℕ} (hE : Fintype.card E = 2 ^ (2 * m))
include hE

/-- The trace of `F_q` is not identically zero on `F_q`. -/
theorem exists_trq_eq_one : ∃ z ∈ Fq E m, trq m z = 1 := by
  by_contra hcon
  push Not at hcon
  have hzero : ∀ z ∈ Fq E m, trq m z = 0 := fun z hz =>
    (trq_zero_or_one hE hz).resolve_right (hcon z hz)
  set P : E[X] := ∑ i ∈ range m, X ^ (2 ^ i) with hP
  have heval : ∀ z ∈ Fq E m, P.eval z = 0 := by
    intro z hz
    rw [hP, eval_finsetSum]
    simpa [trq] using hzero z hz
  have hm := m_pos hE
  have hdeg : P.natDegree < (Fq E m).card := by
    rw [card_Fq hE]
    have : P.natDegree ≤ 2 ^ (m - 1) := by
      rw [hP]
      apply natDegree_sum_le_of_forall_le
      intro i hi
      rw [natDegree_X_pow]
      exact Nat.pow_le_pow_right (by norm_num) (by rw [mem_range] at hi; omega)
    calc P.natDegree ≤ 2 ^ (m - 1) := this
      _ < 2 ^ m := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hP0 := eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P (Fq E m) heval hdeg
  have hc : P.coeff 1 = 1 := by
    rw [hP, finsetSum_coeff]
    rw [sum_eq_single 0]
    · simp
    · intro b _ hb
      rw [coeff_X_pow]
      have : 1 ≠ 2 ^ b := by
        intro h
        have := Nat.one_lt_two_pow hb
        omega
      simp [this]
    · intro h; exact absurd (mem_range.mpr hm) h
  rw [hP0, coeff_zero] at hc
  exact zero_ne_one hc

end card3

/-- The character `(-1)^y` for `y ∈ {0,1} ⊆ E`, written as `1` at zero and `-1` elsewhere. -/
def sgnE (y : E) : ℤ := if y = 0 then 1 else -1

theorem sgnE_add_one {y : E} (hy : y = 0 ∨ y = 1) : sgnE (y + 1) = - sgnE y := by
  rcases hy with rfl | rfl
  · simp [sgnE]
  · simp [sgnE, CharTwo.add_self_eq_zero]

/-- `Tr_{E/F_q}(y) = y + y^q`. -/
def relTr (m : ℕ) (y : E) : E := y + y ^ (2 ^ m)

/-- The number `M(a)` of points `u ∈ U` (equivalently, `F_q`-lines of `E`) on which
`Tr_{E/F_q}(u^d + a u)` vanishes. -/
noncomputable def lineCount (E : Type*) [Field E] [DecidableEq E] (m d : ℕ) (a : E) : ℕ :=
  ((U E m).filter (fun u => relTr m (u ^ d + a * u) = 0)).card

section walshSec

variable {m : ℕ} (hE : Fintype.card E = 2 ^ (2 * m))
include hE

theorem trq_zero : trq m (0 : E) = 0 := by
  unfold trq
  exact sum_eq_zero fun i _ => zero_pow (by positivity)

theorem relTr_mem_Fq (y : E) : relTr m y ∈ Fq E m := by
  rw [mem_Fq, relTr, frob, pow_q_sq hE, add_comm]

theorem relTr_smul {l : E} (hl : l ∈ Fq E m) (y : E) : relTr m (l * y) = l * relTr m y := by
  rw [mem_Fq] at hl
  rw [relTr, relTr, mul_pow, hl, mul_add]

/-- Character sum over `F_q^×`. -/
theorem sum_sgn_Fq {c : E} (hc : c ∈ Fq E m) :
    ∑ l ∈ (Fq E m).erase 0, sgnE (trq m (l * c)) = if c = 0 then (2 ^ m - 1 : ℤ) else -1 := by
  split_ifs with h0
  · subst h0
    simp only [mul_zero, trq_zero hE, sgnE, ite_true, sum_const, card_Fq_erase hE]
    have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    simp only [nsmul_eq_mul, mul_one]
    rw [Nat.cast_sub this]
    push_cast
    ring
  · obtain ⟨z, hz, hz1⟩ := exists_trq_eq_one hE
    set w := z * c⁻¹ with hw
    have hwF : w ∈ Fq E m := Fq_mul_mem hE hz (Fq_inv_mem hE hc)
    set F : E → ℤ := fun l => sgnE (trq m (l * c)) with hF
    have hshift : ∑ l ∈ Fq E m, F (l + w) = ∑ l ∈ Fq E m, F l := by
      refine sum_nbij' (· + w) (· + w) (fun a ha => Fq_add_mem hE ha hwF)
        (fun a ha => Fq_add_mem hE ha hwF) (fun a _ => ?_) (fun a _ => ?_) (fun a _ => rfl)
      · simp [add_assoc, CharTwo.add_self_eq_zero]
      · simp [add_assoc, CharTwo.add_self_eq_zero]
    have hneg : ∀ l ∈ Fq E m, F (l + w) = - F l := by
      intro l hl
      simp only [hF]
      have : (l + w) * c = l * c + z := by
        rw [add_mul, hw, mul_assoc, inv_mul_cancel₀ h0, mul_one]
      rw [this, trq_add, hz1]
      exact sgnE_add_one (trq_zero_or_one hE (Fq_mul_mem hE hl hc))
    have hS : ∑ l ∈ Fq E m, F l = 0 := by
      have := hshift
      rw [sum_congr rfl hneg, sum_neg_distrib] at this
      linarith
    have hsplit := add_sum_erase (Fq E m) F (zero_mem_Fq hE)
    rw [hS] at hsplit
    have h0' : F 0 = 1 := by simp [hF, sgnE, trq_zero hE]
    rw [h0'] at hsplit
    simp only [hF] at hsplit
    linarith

theorem U_Fq_eq_one {v : E} (hvU : v ∈ U E m) (hvF : v ∈ Fq E m) : v = 1 := by
  have h1 := U_pow_q hE hvU
  rw [mem_Fq] at hvF
  rw [hvF] at h1
  apply eq_one_of_sq_eq_one
  rw [sq]
  nth_rewrite 2 [h1]
  exact mul_inv_cancel₀ (U_ne_zero hE hvU)

theorem injOn_mul : Set.InjOn (fun p : E × E => p.1 * p.2) ↑(((Fq E m).erase 0) ×ˢ U E m) := by
  rintro ⟨l, u⟩ hp ⟨l', u'⟩ hp' heq
  simp only [coe_product, Set.mem_prod, mem_coe, mem_erase] at hp hp'
  simp only at heq
  obtain ⟨⟨hl0, hl⟩, hu⟩ := hp
  obtain ⟨⟨hl0', hl'⟩, hu'⟩ := hp'
  have hu0 := U_ne_zero hE hu
  have hv : l * l'⁻¹ = u' * u⁻¹ := by
    field_simp
    linear_combination heq
  have hvF : l * l'⁻¹ ∈ Fq E m := Fq_mul_mem hE hl (Fq_inv_mem hE hl')
  have hvU : l * l'⁻¹ ∈ U E m := by rw [hv]; exact U_mul_mem hE hu' (U_inv_mem hE hu)
  have h1 := U_Fq_eq_one hE hvU hvF
  have hll : l = l' := by
    field_simp at h1; exact h1
  subst hll
  have : u = u' := mul_left_cancel₀ hl0 heq
  rw [this]

theorem image_mul : (((Fq E m).erase 0) ×ˢ U E m).image (fun p : E × E => p.1 * p.2) =
    univ.erase 0 := by
  apply eq_of_subset_of_card_le
  · intro x hx
    rw [mem_image] at hx
    obtain ⟨⟨l, u⟩, hp, rfl⟩ := hx
    simp only [mem_product, mem_erase] at hp
    simp only [mem_erase, mem_univ, and_true]
    exact mul_ne_zero hp.1.1 (U_ne_zero hE hp.2)
  · rw [card_image_of_injOn (injOn_mul hE), card_product, card_Fq_erase hE, card_U hE,
      card_erase_of_mem (mem_univ _), card_univ, hE, q_sq_sub_one]

/-- **Walsh sums count lines.** For a Niho exponent `d = 1 + s(q-1)`,
`W_d(a) = q (M(a) - 1)`, where `M(a)` counts `u ∈ U` with `Tr_{E/F_q}(u^d + a u) = 0`. -/
theorem walsh_eq_lineCount (s d : ℕ) (hd : d = 1 + s * (2 ^ m - 1)) (a : E) :
    walsh m d a = 2 ^ m * ((lineCount E m d a : ℤ) - 1) := by
  have hq : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hd0 : d ≠ 0 := by omega
  have hW : walsh m d a = ∑ x : E, sgnE (absTr m (x ^ d - a * x)) := rfl
  rw [hW, ← add_sum_erase univ _ (mem_univ (0 : E))]
  have h0 : sgnE (absTr m ((0 : E) ^ d - a * 0)) = 1 := by
    simp [sgnE, zero_pow hd0, absTr_eq, trq_zero hE]
  rw [h0, ← image_mul hE, sum_image (injOn_mul hE), sum_product_right]
  have hinner : ∀ u ∈ U E m, ∑ l ∈ (Fq E m).erase 0,
      sgnE (absTr m ((l * u) ^ d - a * (l * u))) =
      if relTr m (u ^ d + a * u) = 0 then (2 ^ m - 1 : ℤ) else -1 := by
    intro u _
    rw [← sum_sgn_Fq hE (relTr_mem_Fq hE _)]
    refine sum_congr rfl fun l hl => ?_
    have hlF : l ∈ Fq E m := mem_of_mem_erase hl
    have hl1 : l ^ (2 ^ m - 1) = 1 := by
      have := hl
      rw [Fq_erase_zero hE, mem_nthRootsFinset (by
        have : 2 ≤ 2 ^ m := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (m_pos hE)
        omega)] at this
      exact this
    have hld : l ^ d = l := by
      rw [hd, pow_add, pow_one, mul_comm s, pow_mul, hl1, one_pow, mul_one]
    congr 1
    rw [absTr_eq, CharTwo.sub_eq_add, mul_pow, hld]
    have : l * u ^ d + a * (l * u) = l * (u ^ d + a * u) := by ring
    rw [this, ← relTr, relTr_smul hE hlF]
  rw [sum_congr rfl hinner, sum_ite, sum_const, sum_const]
  have hcard := card_filter_add_card_filter_not
    (s := U E m) (fun u => relTr m (u ^ d + a * u) = 0)
  rw [card_U hE] at hcard
  unfold lineCount
  simp only [nsmul_eq_mul]
  have : (((U E m).filter (fun u => ¬relTr m (u ^ d + a * u) = 0)).card : ℤ) =
      (2 ^ m + 1 : ℤ) - (((U E m).filter (fun u => relTr m (u ^ d + a * u) = 0)).card : ℤ) := by
    have := congrArg (fun n : ℕ => (n : ℤ)) hcard
    push_cast at this
    linarith
  rw [this]
  ring

end walshSec

theorem prod_zpow_eq {u : E} (hu : u ≠ 0) {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    ∏ i ∈ s, u ^ f i = u ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [prod_insert ha, sum_insert ha, ih, zpow_add₀ hu]

theorem sum_units_int {β : Type*} [AddCommMonoid β] (f : ℤˣ → β) :
    ∑ j : ℤˣ, f j = f 1 + f (-1) := by
  have : (univ : Finset ℤˣ) = {1, -1} := by decide
  rw [this, sum_pair (by decide)]

/-- The bit expansion `∑_{i<m, bit i of k} 2^i = k mod 2^m`. -/
theorem sum_testBit (k : ℕ) : ∀ m : ℕ,
    ∑ i ∈ range m, (if k.testBit i then 2 ^ i else 0) = k % 2 ^ m
  | 0 => by simp [Nat.mod_one]
  | m + 1 => by
    rw [sum_range_succ, sum_testBit k m, Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (k / 2 ^ m) with h | h <;> simp [h]

theorem sum_two_pow : ∀ m : ℕ, ∑ i ∈ range m, 2 ^ i = 2 ^ m - 1
  | 0 => by simp
  | m + 1 => by
    rw [sum_range_succ, sum_two_pow m, pow_succ]
    have := Nat.one_le_two_pow (n := m)
    omega

/-- Exponent attached to bit position `i` of the mask `k`: `r 2^i` on selected bits and `2^i`
elsewhere. -/
def cexp (r : ℤ) (k i : ℕ) : ℤ := if k.testBit i then r * 2 ^ i else 2 ^ i

/-- The signed exponent `∑ ε_i c_i`. -/
def expo {m : ℕ} (r : ℤ) (k : ℕ) (ε : Fin m → ℤˣ) : ℤ := ∑ i : Fin m, (ε i : ℤ) * cexp r k i

theorem expo_neg {m : ℕ} (r : ℤ) (k : ℕ) (ε : Fin m → ℤˣ) : expo r k (-ε) = - expo r k ε := by
  unfold expo
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp

/-- Expansion of the product of the `m` binomials into signed monomials. -/
theorem expand {m : ℕ} {u : E} (hu : u ≠ 0) (r : ℤ) (k : ℕ) :
    ∑ ε : Fin m → ℤˣ, u ^ expo r k ε = ∏ i : Fin m, (u ^ cexp r k i + u ^ (-cexp r k i)) := by
  have : ∀ i : Fin m, u ^ cexp r k i + u ^ (-cexp r k i) =
      ∑ j : ℤˣ, u ^ ((j : ℤ) * cexp r k i) := by
    intro i
    rw [sum_units_int]
    simp
  rw [prod_congr rfl fun i _ => this i, Fintype.prod_sum]
  refine sum_congr rfl fun ε _ => ?_
  rw [prod_zpow_eq hu]
  rfl

/-- Pair the sign vectors `ε` and `-ε`, normalising the sign at a fixed position `i0`. -/
theorem half_sum {m : ℕ} (u : E) (r : ℤ) (k : ℕ) (i0 : Fin m) :
    ∑ ε : Fin m → ℤˣ, u ^ expo r k ε =
      ∑ ε ∈ univ.filter (fun ε : Fin m → ℤˣ => ε i0 = 1),
        (u ^ expo r k ε + u⁻¹ ^ expo r k ε) := by
  rw [sum_add_distrib, ← sum_filter_add_sum_filter_not univ (fun ε : Fin m → ℤˣ => ε i0 = 1)]
  congr 1
  refine sum_nbij' (fun ε => -ε) (fun ε => -ε) ?_ ?_ ?_ ?_ ?_
  · intro ε hε
    simp only [mem_filter, mem_univ, true_and] at hε ⊢
    rcases Int.units_eq_one_or (ε i0) with h | h
    · exact absurd h hε
    · simp [h]
  · intro ε hε
    simp only [mem_filter, mem_univ, true_and] at hε ⊢
    simp only [Pi.neg_apply, hε]
    decide
  · intro ε _; simp
  · intro ε _; simp
  · intro ε _
    rw [expo_neg, inv_zpow', neg_neg]

section parity

variable {m : ℕ} (hE : Fintype.card E = 2 ^ (2 * m))
include hE

theorem natCast_n : ((2 ^ m + 1 : ℕ) : E) = 1 := by
  have := cast_two_pow_m hE
  push_cast at this ⊢
  rw [this, zero_add]

/-- Power sums over the unit circle. -/
theorem sum_U_zpow (e : ℤ) :
    ∑ u ∈ U E m, u ^ e = if ((2 ^ m + 1 : ℕ) : ℤ) ∣ e then 1 else 0 := by
  obtain ⟨ζ, hζ⟩ := exists_prim_U hE
  have hζU : ζ ∈ U E m := mem_U.mpr hζ.pow_eq_one
  have hζ0 : ζ ≠ 0 := U_ne_zero hE hζU
  split_ifs with h
  · obtain ⟨t, rfl⟩ := h
    have : ∀ u ∈ U E m, u ^ (((2 ^ m + 1 : ℕ) : ℤ) * t) = 1 := by
      intro u hu
      rw [zpow_mul, zpow_natCast, mem_U.mp hu, one_zpow]
    rw [sum_congr rfl this, sum_const, card_U hE, nsmul_eq_mul, mul_one]
    exact natCast_n hE
  · have hne : ζ ^ e ≠ 1 := fun h' => h ((hζ.zpow_eq_one_iff_dvd e).mp h')
    set S := ∑ u ∈ U E m, u ^ e with hSdef
    have hS : ∑ u ∈ U E m, (ζ * u) ^ e = S := by
      refine sum_nbij' (ζ * ·) (ζ⁻¹ * ·) (fun a ha => U_mul_mem hE hζU ha)
        (fun a ha => U_mul_mem hE (U_inv_mem hE hζU) ha) (fun a _ => ?_) (fun a _ => ?_)
        (fun a _ => rfl)
      · simp [← mul_assoc, inv_mul_cancel₀ hζ0]
      · simp [← mul_assoc, mul_inv_cancel₀ hζ0]
    have h2 : ζ ^ e * S = S := by
      rw [hSdef, mul_sum]; simp_rw [← mul_zpow]; exact hS
    have h3 : (ζ ^ e - 1) * S = 0 := by rw [sub_mul, h2, one_mul, sub_self]
    rcases mul_eq_zero.mp h3 with h1 | h1
    · exact absurd (sub_eq_zero.mp h1) hne
    · exact h1

end parity

/-- A set of representatives of the inverse pairs `{u, u⁻¹}` in `U \ {1}`. -/
noncomputable def V (E : Type*) [Field E] [Fintype E] [DecidableEq E] (m : ℕ) : Finset E :=
  ((U E m).erase 1).filter (fun u => Fintype.equivFin E u < Fintype.equivFin E u⁻¹)

/-- `u + u⁻¹`. -/
def Bval (u : E) : E := u + u⁻¹

/-- `u^d + u^{-d}`, i.e. `u^r + u^{-r}` on `U`. -/
def Aval (d : ℕ) (u : E) : E := u ^ d + u⁻¹ ^ d

/-- `D_r(u) = (u^r + u^{-r}) / (u + u^{-1})`. -/
def Dval (d : ℕ) (u : E) : E := Aval d u / Bval u

theorem Bval_inv (u : E) : Bval u⁻¹ = Bval u := by
  rw [Bval, Bval, inv_inv, add_comm]

theorem Aval_inv (d : ℕ) (u : E) : Aval d u⁻¹ = Aval d u := by
  rw [Aval, Aval, inv_inv, add_comm]

theorem Dval_inv (d : ℕ) (u : E) : Dval d u⁻¹ = Dval d u := by
  rw [Dval, Dval, Aval_inv, Bval_inv]

section pairs

variable {m : ℕ} (hE : Fintype.card E = 2 ^ (2 * m))
include hE

theorem ne_inv_of_mem_erase {u : E} (hu : u ∈ (U E m).erase 1) : u ≠ u⁻¹ := by
  intro h
  have hu0 := U_ne_zero hE (mem_of_mem_erase hu)
  apply ne_of_mem_erase hu
  apply eq_one_of_sq_eq_one
  rw [sq]; nth_rewrite 2 [h]; exact mul_inv_cancel₀ hu0

theorem inv_mem_erase {u : E} (hu : u ∈ (U E m).erase 1) : u⁻¹ ∈ (U E m).erase 1 := by
  rw [mem_erase] at hu ⊢
  exact ⟨by rw [Ne, inv_eq_one]; exact hu.1, U_inv_mem hE hu.2⟩

theorem pair_sum {β : Type*} [AddCommMonoid β] (h : E → β) :
    ∑ u ∈ (U E m).erase 1, h u = ∑ u ∈ V E m, (h u + h u⁻¹) := by
  rw [sum_add_distrib, V, ← sum_filter_add_sum_filter_not ((U E m).erase 1)
    (fun u => Fintype.equivFin E u < Fintype.equivFin E u⁻¹)]
  congr 1
  refine sum_nbij' (·⁻¹) (·⁻¹) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    simp only [mem_filter] at ha ⊢
    refine ⟨inv_mem_erase hE ha.1, ?_⟩
    rw [inv_inv]
    have hne : Fintype.equivFin E a ≠ Fintype.equivFin E a⁻¹ := fun h' =>
      ne_inv_of_mem_erase hE ha.1 ((Fintype.equivFin E).injective h')
    exact lt_of_le_of_ne (not_lt.mp ha.2) (Ne.symm hne)
  · intro a ha
    simp only [mem_filter] at ha ⊢
    refine ⟨inv_mem_erase hE ha.1, ?_⟩
    rw [inv_inv]
    exact not_lt.mpr ha.2.le
  · intro a _; simp
  · intro a _; simp
  · intro a _; simp

theorem card_V : 2 * (V E m).card = 2 ^ m := by
  have := pair_sum hE (fun _ => (1 : ℕ))
  simp only [sum_const, smul_eq_mul, mul_one] at this
  rw [card_erase_of_mem (one_mem_U hE), card_U hE] at this
  simp only [Nat.add_sub_cancel] at this
  rw [this]; ring

theorem Bval_ne_zero {u : E} (hu : u ∈ (U E m).erase 1) : Bval u ≠ 0 := by
  intro h
  apply ne_inv_of_mem_erase hE hu
  rw [← sub_eq_zero, CharTwo.sub_eq_add]
  exact h

theorem Bval_mem_Fq {u : E} (hu : u ∈ U E m) : Bval u ∈ Fq E m := by
  rw [mem_Fq, Bval, frob, U_pow_q hE hu, inv_pow, U_pow_q hE hu, inv_inv, add_comm]

theorem pow_d_q (d : ℕ) {u : E} (hu : u ∈ U E m) : (u ^ d) ^ (2 ^ m) = u⁻¹ ^ d := by
  rw [← pow_mul, mul_comm, pow_mul, U_pow_q hE hu]

theorem inv_pow_d_q (d : ℕ) {u : E} (hu : u ∈ U E m) : (u⁻¹ ^ d) ^ (2 ^ m) = u ^ d := by
  rw [← pow_mul, mul_comm, pow_mul, inv_pow, U_pow_q hE hu, inv_inv]

theorem Aval_mem_Fq (d : ℕ) {u : E} (hu : u ∈ U E m) : Aval d u ∈ Fq E m := by
  rw [mem_Fq, Aval, frob, pow_d_q hE d hu, inv_pow_d_q hE d hu, add_comm]

theorem Dval_mem_Fq (d : ℕ) {u : E} (hu : u ∈ U E m) : Dval d u ∈ Fq E m := by
  rw [Dval, div_eq_mul_inv]
  exact Fq_mul_mem hE (Aval_mem_Fq hE d hu) (Fq_inv_mem hE (Bval_mem_Fq hE hu))

theorem relTr_eq (d : ℕ) {u a : E} (hu : u ∈ U E m) (ha : a ∈ Fq E m) :
    relTr m (u ^ d + a * u) = Aval d u + a * Bval u := by
  rw [mem_Fq] at ha
  rw [relTr, frob, mul_pow, ha, pow_d_q hE d hu, U_pow_q hE hu, Aval, Bval]
  ring

theorem lineCount_eq (d : ℕ) {a : E} (ha : a ∈ Fq E m) :
    lineCount E m d a = 1 + (((U E m).erase 1).filter (fun u => Dval d u = a)).card := by
  unfold lineCount
  have hins := insert_erase (one_mem_U hE)
  conv_lhs => rw [← hins, filter_insert]
  have h1 : relTr m ((1 : E) ^ d + a * 1) = 0 := by
    rw [relTr_eq hE d (one_mem_U hE) ha]
    simp [Aval, Bval, CharTwo.add_self_eq_zero]
  simp only [h1, ↓reduceIte]
  rw [card_insert_of_notMem (by simp), add_comm]
  congr 2
  refine filter_congr fun u hu => ?_
  rw [relTr_eq hE d (mem_of_mem_erase hu) ha, Dval, div_eq_iff (Bval_ne_zero hE hu),
    ← sub_eq_zero (a := Aval d u), CharTwo.sub_eq_add]

theorem fibre_card (d : ℕ) (a : E) :
    (((U E m).erase 1).filter (fun u => Dval d u = a)).card =
      2 * ((V E m).filter (fun u => Dval d u = a)).card := by
  have := pair_sum hE (fun u => if Dval d u = a then (1 : ℕ) else 0)
  simp only [Dval_inv, ← two_mul, ← mul_sum, sum_boole] at this
  simpa using this

/-- **Fibres are even.** Under the four-valued spectrum `{-q, 0, q, tq}` with `4 ∣ t`, every
nonzero value `a ∈ F_q` is taken by `D_r` on an even number of inverse pairs. -/
theorem fibre_even (s d : ℕ) (hd : d = 1 + s * (2 ^ m - 1)) (t : ℤ) (ht : 4 ∣ t)
    {a : E} (ha : a ∈ Fq E m)
    (hW : walsh m d a ∈ ({-(2 ^ m : ℤ), 0, 2 ^ m, t * 2 ^ m} : Set ℤ)) :
    Even ((V E m).filter (fun u => Dval d u = a)).card := by
  rw [walsh_eq_lineCount hE s d hd, lineCount_eq hE d ha, fibre_card hE] at hW
  set b := ((V E m).filter (fun u => Dval d u = a)).card
  have hq : (2 : ℤ) ^ m ≠ 0 := by positivity
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hW
  push_cast at hW
  have key : ∀ c : ℤ, (2 : ℤ) ^ m * ((1 + 2 * (b : ℤ)) - 1) = c * 2 ^ m → 2 * (b : ℤ) = c := by
    intro c hc
    have : (2 : ℤ) ^ m * (2 * b) = 2 ^ m * c := by linarith
    exact mul_left_cancel₀ hq this
  rcases hW with h | h | h | h
  · have := key (-1) (by linarith); omega
  · have := key 0 (by linarith); exact ⟨0, by omega⟩
  · have := key 1 (by linarith); omega
  · have := key t h
    obtain ⟨c, hc⟩ := ht
    exact ⟨c.toNat, by omega⟩

end pairs

section final

variable {m : ℕ} (hE : Fintype.card E = 2 ^ (2 * m))
include hE

/-- On `U`, the exponent `d = 1 + s(q-1)` acts as `r ≡ 1 - 2s (mod q+1)`. -/
theorem zpow_r_eq (s d : ℕ) (hd : d = 1 + s * (2 ^ m - 1)) (r : ℤ)
    (hr : r ≡ 1 - 2 * s [ZMOD (2 ^ m + 1)]) {u : E} (hu : u ∈ U E m) :
    u ^ r = u ^ d := by
  have hq : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hu0 := U_ne_zero hE hu
  obtain ⟨c, hc⟩ := hr.dvd
  have h1 : (d : ℤ) = 1 + s * (2 ^ m - 1) := by rw [hd]; push_cast [hq]; ring
  have hrd : r = d + ((2 ^ m + 1 : ℕ) : ℤ) * (-c - s) := by
    push_cast
    linear_combination -hc - h1
  rw [hrd, zpow_add₀ hu0, zpow_mul, zpow_natCast, zpow_natCast, mem_U.mp hu, one_zpow, mul_one]

theorem prod_eq_Dpow (s d : ℕ) (hd : d = 1 + s * (2 ^ m - 1)) (r : ℤ)
    (hr : r ≡ 1 - 2 * s [ZMOD (2 ^ m + 1)]) (k : ℕ) (hk : k < 2 ^ m) {u : E}
    (hu : u ∈ (U E m).erase 1) :
    ∏ i : Fin m, (u ^ cexp r k i + u ^ (-cexp r k i)) = Dval d u ^ k := by
  have huU := mem_of_mem_erase hu
  have hu0 := U_ne_zero hE huU
  have hB := Bval_ne_zero hE hu
  have hA : Aval d u = Dval d u * Bval u := by rw [Dval, div_mul_cancel₀ _ hB]
  have hterm : ∀ i : ℕ, u ^ cexp r k i + u ^ (-cexp r k i) =
      (if k.testBit i then Dval d u ^ 2 ^ i else 1) * Bval u ^ 2 ^ i := by
    intro i
    have h2i : (2 : ℤ) ^ i = ((2 ^ i : ℕ) : ℤ) := by push_cast; rfl
    unfold cexp
    split_ifs with hb
    · have e1 : u ^ (r * 2 ^ i) = (u ^ d) ^ 2 ^ i := by
        rw [h2i, zpow_mul, zpow_r_eq hE s d hd r hr huU, zpow_natCast]
      rw [zpow_neg, e1, ← inv_pow, ← inv_pow, ← frob, ← mul_pow, ← hA]
      rfl
    · rw [one_mul, h2i, zpow_neg, zpow_natCast, ← inv_pow, ← frob]
      rfl
  rw [Fin.prod_univ_eq_prod_range (fun i => u ^ cexp r k i + u ^ (-cexp r k i)) m,
    prod_congr rfl fun i _ => hterm i, prod_mul_distrib, prod_pow_eq_pow_sum, sum_two_pow]
  have hB1 : Bval u ^ (2 ^ m - 1) = 1 := by
    have hmem : Bval u ∈ (Fq E m).erase 0 := mem_erase.mpr ⟨hB, Bval_mem_Fq hE huU⟩
    rw [Fq_erase_zero hE, mem_nthRootsFinset (by
      have : 2 ≤ 2 ^ m := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (m_pos hE)
      omega)] at hmem
    exact hmem
  rw [hB1, mul_one]
  have : ∀ i ∈ range m, (if k.testBit i then Dval d u ^ 2 ^ i else 1) =
      Dval d u ^ (if k.testBit i then 2 ^ i else 0) := by
    intro i _; split_ifs <;> simp
  rw [prod_congr rfl this, prod_pow_eq_pow_sum, sum_testBit, Nat.mod_eq_of_lt hk]

theorem card_signs_normalized (i0 : Fin m) :
    2 * (univ.filter (fun ε : Fin m → ℤˣ => ε i0 = 1)).card = 2 ^ m := by
  have h1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin m → ℤˣ)))
    (fun ε : Fin m → ℤˣ => ε i0 = 1)
  have h2 : (univ.filter (fun ε : Fin m → ℤˣ => ¬ ε i0 = 1)).card =
      (univ.filter (fun ε : Fin m → ℤˣ => ε i0 = 1)).card := by
    refine card_nbij' (fun ε => -ε) (fun ε => -ε) ?_ ?_ ?_ ?_
    · intro ε hε
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hε ⊢
      rcases Int.units_eq_one_or (ε i0) with h | h
      · exact absurd h hε
      · simp [h]
    · intro ε hε
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hε ⊢
      simp only [Pi.neg_apply, hε]
      decide
    · intro ε _; simp
    · intro ε _; simp
  rw [card_univ, Fintype.card_fun, Fintype.card_units_int, Fintype.card_fin, h2] at h1
  omega

/-- **Core parity statement.** Under the four-valued spectrum hypothesis (on nonzero `a ∈ F_q`)
with fourth value `t q`, `4 ∣ t`, the number of sign vectors `ε` with `ε i0 = 1` (one
representative per global sign class) solving `∑ ε_i c_i ≡ 0 (mod q+1)` is even. -/
theorem parity_core (s d : ℕ) (hd : d = 1 + s * (2 ^ m - 1)) (t : ℤ) (ht : 4 ∣ t)
    (hW : ∀ a ∈ Fq E m, a ≠ 0 →
      walsh m d a ∈ ({-(2 ^ m : ℤ), 0, 2 ^ m, t * 2 ^ m} : Set ℤ))
    (hm2 : 2 ≤ m) (r : ℤ) (hr : r ≡ 1 - 2 * s [ZMOD (2 ^ m + 1)]) (k : ℕ) (hk : k < 2 ^ m)
    (i0 : Fin m) :
    Even ((univ.filter (fun ε : Fin m → ℤˣ => ε i0 = 1)).filter
      (fun ε => ((2 ^ m + 1 : ℕ) : ℤ) ∣ expo r k ε)).card := by
  set N := univ.filter (fun ε : Fin m → ℤˣ => ε i0 = 1) with hN
  have hA : ∑ u ∈ V E m, Dval d u ^ k = 0 := by
    rcases Nat.eq_zero_or_pos k with hk0 | hk0
    · subst hk0
      simp only [pow_zero, sum_const, nsmul_eq_mul, mul_one]
      rw [natCast_eq_zero_iff_even]
      have := card_V hE
      have hpow : (2 : ℕ) ^ m = 2 ^ (m - 2) * 4 := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
      rw [hpow] at this
      exact ⟨2 ^ (m - 2), by omega⟩
    · rw [sum_comp (fun a => a ^ k) (Dval d)]
      apply sum_eq_zero
      intro a ha
      by_cases ha0 : a = 0
      · rw [ha0, zero_pow hk0.ne', smul_zero]
      · obtain ⟨u, hu, rfl⟩ := mem_image.mp ha
        have huU : u ∈ U E m := mem_of_mem_erase (mem_of_mem_filter u hu)
        have hev := fibre_even hE s d hd t ht (Dval_mem_Fq hE d huU)
          (hW _ (Dval_mem_Fq hE d huU) ha0)
        rw [nsmul_eq_mul, (natCast_eq_zero_iff_even _).mpr (even_iff_two_dvd.mp hev), zero_mul]
  have hB : ∑ u ∈ V E m, Dval d u ^ k = ∑ ε ∈ N,
      ((if ((2 ^ m + 1 : ℕ) : ℤ) ∣ expo r k ε then (1 : E) else 0) - 1) := by
    calc ∑ u ∈ V E m, Dval d u ^ k
        = ∑ u ∈ V E m, ∑ ε ∈ N, (u ^ expo r k ε + u⁻¹ ^ expo r k ε) := by
          refine sum_congr rfl fun u hu => ?_
          have hu' : u ∈ (U E m).erase 1 := mem_of_mem_filter u hu
          rw [← half_sum u r k i0, expand (U_ne_zero hE (mem_of_mem_erase hu')),
            prod_eq_Dpow hE s d hd r hr k hk hu']
      _ = ∑ ε ∈ N, ∑ u ∈ (U E m).erase 1, u ^ expo r k ε := by
          rw [sum_comm]
          refine sum_congr rfl fun ε _ => ?_
          rw [pair_sum hE (fun u => u ^ expo r k ε)]
      _ = _ := by
          refine sum_congr rfl fun ε _ => ?_
          rw [← sum_U_zpow hE, ← add_sum_erase _ _ (one_mem_U hE), one_zpow]
          ring
  rw [hA, sum_sub_distrib, sum_boole, sum_const, nsmul_eq_mul, mul_one, eq_comm,
    sub_eq_zero] at hB
  have hmod := (CharP.natCast_eq_natCast E 2).mp hB
  have hNc := card_signs_normalized hE i0
  rw [← hN] at hNc
  have hpow : (2 : ℕ) ^ m = 2 ^ (m - 2) * 4 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
  rw [hpow] at hNc
  unfold Nat.ModEq at hmod
  rw [Nat.even_iff]
  omega

end final

/-- The left side of the parity-test congruence, written exactly as in `SIEVE.md`:
`r ∑_{i ∈ k} ε_i 2^i + ∑_{i ∉ k} ε_i 2^i`, where `i ∈ k` means that bit `i` of `k` is set. -/
def parityLhs {m : ℕ} (r : ℤ) (k : ℕ) (ε : Fin m → ℤˣ) : ℤ :=
  r * ∑ i ∈ univ.filter (fun i : Fin m => k.testBit i = true), (ε i : ℤ) * 2 ^ (i : ℕ) +
    ∑ i ∈ univ.filter (fun i : Fin m => ¬ k.testBit i = true), (ε i : ℤ) * 2 ^ (i : ℕ)

theorem parityLhs_eq {m : ℕ} (r : ℤ) (k : ℕ) (ε : Fin m → ℤˣ) :
    parityLhs r k ε = expo r k ε := by
  unfold parityLhs expo cexp
  rw [mul_sum, sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

section mainThm

variable {m : ℕ} (hE : Fintype.card E = 2 ^ (2 * m))
include hE

theorem m_ge_two_of {j : ℕ} (hj : 2 ≤ j) (hjm : 2 * j ∣ m) : 2 ≤ m := by
  have := Nat.le_of_dvd (m_pos hE) hjm
  omega

/-- **Parity test, normalised form** (`SIEVE.md`, "Necessary condition"). Let `q = 2^m`,
`E = F_{q^2}` of characteristic two, `d = 1 + s(q-1)`, and suppose that for every `a ≠ 0`
the Walsh sum `W_d(a)` lies in `{-q, 0, q, t q}` with `t = 2^j`, `j ≥ 2`, `2j ∣ m` (the
Ranto–Rosendahl shape, taken as hypothesis). Let `r ≡ 1 - 2s (mod q+1)`. Then for every
`m`-bit mask `k`, the number of solutions `ε ∈ {±1}^m` of
`r ∑_{i∈k} ε_i 2^i + ∑_{i∉k} ε_i 2^i ≡ 0 (mod q+1)` with the sign at a fixed position
`i0` normalised to `+1` (one solution per global sign class) is even. -/
theorem parity_test_mod_sign (s d : ℕ) (hd : d = 1 + s * (2 ^ m - 1)) (j : ℕ) (hj : 2 ≤ j)
    (hjm : 2 * j ∣ m)
    (hW : ∀ a : E, a ≠ 0 →
      walsh m d a ∈ ({-(2 ^ m : ℤ), 0, 2 ^ m, 2 ^ j * 2 ^ m} : Set ℤ))
    (r : ℤ) (hr : r ≡ 1 - 2 * s [ZMOD (2 ^ m + 1)]) (k : ℕ) (hk : k < 2 ^ m) (i0 : Fin m) :
    Even (univ.filter (fun ε : Fin m → ℤˣ =>
      ε i0 = 1 ∧ (2 ^ m + 1 : ℤ) ∣ parityLhs r k ε)).card := by
  have hm2 := m_ge_two_of hE hj hjm
  have ht : (4 : ℤ) ∣ 2 ^ j := by
    refine ⟨2 ^ (j - 2), ?_⟩
    rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
  have h := parity_core hE s d hd (2 ^ j) ht (fun a _ ha0 => hW a ha0) hm2 r hr k hk i0
  rw [filter_filter] at h
  convert h using 3 with ε
  rw [parityLhs_eq]
  push_cast
  rfl

/-- **Parity test** (`SIEVE.md`, "Necessary condition"), counted over all sign vectors:
under the same hypotheses, for every `m`-bit mask `k` the number of `ε ∈ {±1}^m` with
`r ∑_{i∈k} ε_i 2^i + ∑_{i∉k} ε_i 2^i ≡ 0 (mod q+1)` is divisible by four, i.e. the number of
solutions modulo global sign reversal is even. -/
theorem parity_test (s d : ℕ) (hd : d = 1 + s * (2 ^ m - 1)) (j : ℕ) (hj : 2 ≤ j)
    (hjm : 2 * j ∣ m)
    (hW : ∀ a : E, a ≠ 0 →
      walsh m d a ∈ ({-(2 ^ m : ℤ), 0, 2 ^ m, 2 ^ j * 2 ^ m} : Set ℤ))
    (r : ℤ) (hr : r ≡ 1 - 2 * s [ZMOD (2 ^ m + 1)]) (k : ℕ) (hk : k < 2 ^ m) :
    4 ∣ (univ.filter (fun ε : Fin m → ℤˣ => (2 ^ m + 1 : ℤ) ∣ parityLhs r k ε)).card := by
  have hm2 := m_ge_two_of hE hj hjm
  set i0 : Fin m := ⟨0, by omega⟩
  have hev := parity_test_mod_sign hE s d hd j hj hjm hW r hr k hk i0
  set P : (Fin m → ℤˣ) → Prop := fun ε => (2 ^ m + 1 : ℤ) ∣ parityLhs r k ε with hP
  have hneg : ∀ ε, P (-ε) ↔ P ε := by
    intro ε
    simp only [hP, parityLhs_eq, expo_neg, dvd_neg]
  have h1 := card_filter_add_card_filter_not (s := univ.filter P) (fun ε => ε i0 = 1)
  have h2 : ((univ.filter P).filter (fun ε => ¬ ε i0 = 1)).card =
      ((univ.filter P).filter (fun ε => ε i0 = 1)).card := by
    refine card_nbij' (fun ε => -ε) (fun ε => -ε) ?_ ?_ ?_ ?_
    · intro ε hε
      simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hε ⊢
      refine ⟨(hneg ε).mpr hε.1, ?_⟩
      rcases Int.units_eq_one_or (ε i0) with h | h
      · exact absurd h hε.2
      · simp [h]
    · intro ε hε
      simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hε ⊢
      refine ⟨(hneg ε).mpr hε.1, ?_⟩
      simp only [Pi.neg_apply, hε.2]
      decide
    · intro ε _; simp
    · intro ε _; simp
  have h3 : (univ.filter (fun ε : Fin m → ℤˣ => ε i0 = 1 ∧ P ε)) =
      ((univ.filter P).filter (fun ε => ε i0 = 1)) := by
    rw [filter_filter]
    exact filter_congr fun ε _ => and_comm
  rw [h3] at hev
  rw [h2] at h1
  obtain ⟨c, hc⟩ := hev
  rw [← h1]
  exact ⟨c, by omega⟩

end mainThm


section planes

variable {m : ℕ} (hE : Fintype.card E = 2 ^ (2 * m))
include hE

/-- **Plane counts.** Under the four-valued hypothesis, each plane `Tr_{E/F_q}(aX + Y) = 0`
(`a ≠ 0`) meets the projective graph `{[u : u^d] : u ∈ U}` in `0`, `1`, `2` or `t+1` points. -/
theorem lineCount_mem (s d : ℕ) (hd : d = 1 + s * (2 ^ m - 1)) (t : ℤ) {a : E}
    (hW : walsh m d a ∈ ({-(2 ^ m : ℤ), 0, 2 ^ m, t * 2 ^ m} : Set ℤ)) :
    (lineCount E m d a : ℤ) ∈ ({0, 1, 2, t + 1} : Set ℤ) := by
  rw [walsh_eq_lineCount hE s d hd] at hW
  have hq : (2 : ℤ) ^ m ≠ 0 := by positivity
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hW ⊢
  rcases hW with h | h | h | h
  · left; have := mul_left_cancel₀ hq (h.trans (by ring : -(2:ℤ) ^ m = 2 ^ m * (-1))); linarith
  · right; left; have := mul_left_cancel₀ hq (h.trans (by ring : (0:ℤ) = 2 ^ m * 0)); linarith
  · right; right; left
    have := mul_left_cancel₀ hq (h.trans (by ring : (2:ℤ) ^ m = 2 ^ m * 1)); linarith
  · right; right; right
    have := mul_left_cancel₀ hq (h.trans (by ring : t * (2:ℤ) ^ m = 2 ^ m * t)); linarith

/-- For `a ∈ F_q^×` the plane always contains `u = 1` and the other points come in inverse
pairs, so the count is `1` or `t+1`. -/
theorem lineCount_mem_Fq (s d : ℕ) (hd : d = 1 + s * (2 ^ m - 1)) (t : ℤ) {a : E}
    (ha : a ∈ Fq E m)
    (hW : walsh m d a ∈ ({-(2 ^ m : ℤ), 0, 2 ^ m, t * 2 ^ m} : Set ℤ)) :
    (lineCount E m d a : ℤ) = 1 ∨ (lineCount E m d a : ℤ) = t + 1 := by
  have h := lineCount_mem hE s d hd t hW
  rw [lineCount_eq hE d ha, fibre_card hE] at h ⊢
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  push_cast at h ⊢
  omega

end planes

section powers

variable {m : ℕ} (hE : Fintype.card E = 2 ^ (2 * m))
include hE

/-- **Fractional linear maps versus power maps on `U`** (README, last paragraph of the
maximal-value section). If a nondegenerate fractional linear map `v ↦ (αv+β)/(γv+δ)` agrees on
`U` with `v ↦ v^c`, where `1 ≤ c ≤ q`, then `c = 1` or `c = q` (that is, the power map is
`v` or `1/v` on `U`). -/
theorem frac_linear_eq_pow (α β γ δ : E) (hdet : α * δ - β * γ ≠ 0) (c : ℕ) (hc1 : 1 ≤ c)
    (hcq : c ≤ 2 ^ m) (h : ∀ v ∈ U E m, (γ * v + δ) * v ^ c = α * v + β) :
    c = 1 ∨ c = 2 ^ m := by
  by_contra hne
  push Not at hne
  have hc2 : 2 ≤ c := by omega
  have hcq' : c + 1 ≤ 2 ^ m := by omega
  set P : E[X] := C γ * X ^ (c + 1) + C δ * X ^ c - C α * X - C β with hP
  have heval : ∀ v ∈ U E m, P.eval v = 0 := by
    intro v hv
    have := h v hv
    simp only [hP, eval_sub, eval_add, eval_mul, eval_C, eval_pow, eval_X]
    rw [pow_succ]
    linear_combination this
  have hdeg : P.natDegree < (U E m).card := by
    rw [card_U hE]
    have : P.natDegree ≤ c + 1 := by
      rw [hP]
      compute_degree
    omega
  have hP0 := eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P (U E m) heval hdeg
  have hγ : P.coeff (c + 1) = γ := by
    rw [hP]
    simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    have h1 : c + 1 ≠ c := by omega
    have h2 : (1 : ℕ) ≠ c + 1 := by omega
    have h3 : c + 1 ≠ 0 := by omega
    have h4 : c ≠ 0 := by omega
    simp [h4]
  have hδ : P.coeff c = δ := by
    rw [hP]
    simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    have h1 : c ≠ c + 1 := by omega
    have h2 : (1 : ℕ) ≠ c := by omega
    have h3 : c ≠ 0 := by omega
    simp [h2, h3]
  have hα : P.coeff 1 = -α := by
    rw [hP]
    simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    have h1 : (1 : ℕ) ≠ c + 1 := by omega
    have h2 : (1 : ℕ) ≠ c := by omega
    have h4 : c ≠ 0 := by omega
    simp [h2, h4]
  have hβ : P.coeff 0 = -β := by
    rw [hP]
    simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    have h1 : (0 : ℕ) ≠ c + 1 := by omega
    have h2 : (0 : ℕ) ≠ c := by omega
    simp [h2]
  rw [hP0, coeff_zero] at hγ hδ hα hβ
  have hα0 : α = 0 := neg_eq_zero.mp hα.symm
  have hβ0 : β = 0 := neg_eq_zero.mp hβ.symm
  apply hdet
  rw [← hγ, ← hδ, hα0, hβ0]
  ring

end powers

/-- **Overlap of the two power cases** (`PRODUCT.md`, last section). Let `m ≥ 4`,
`r = 2^l` with `1 ≤ l ≤ m/2`, and `e = σ 2^k` with `σ = ±1`, `1 ≤ k < m`. If
`(r - 1) e ≡ r + 1 (mod 2^m + 1)`, then `k = l` and `2l = m`, so `r = 2^{m/2}`. -/
theorem overlap_powers (m l k : ℕ) (hm : 4 ≤ m) (hl1 : 1 ≤ l) (hl2 : 2 * l ≤ m)
    (hk1 : 1 ≤ k) (hk2 : k < m) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1)
    (h : (2 ^ m + 1 : ℤ) ∣ (2 ^ l - 1) * (σ * 2 ^ k) - (2 ^ l + 1)) :
    k = l ∧ 2 * l = m := by
  set A : ℤ := 2 ^ l with hA
  set B : ℤ := 2 ^ k with hB
  set Q : ℤ := 2 ^ m with hQ
  obtain ⟨a', ha'⟩ : ∃ a' : ℤ, A = 2 * a' := ⟨2 ^ (l - 1), by
    rw [hA, ← pow_succ']; congr 1; omega⟩
  obtain ⟨b', hb'⟩ : ∃ b' : ℤ, B = 2 * b' := ⟨2 ^ (k - 1), by
    rw [hB, ← pow_succ']; congr 1; omega⟩
  have hApos : 0 < A := by positivity
  have hBpos : 0 < B := by positivity
  have h4A : 4 * A ≤ Q := by
    rw [hA, hQ, show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have h2B : 2 * B ≤ Q := by
    rw [hB, hQ, ← pow_succ']
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  rcases Nat.lt_or_ge (k + l) m with hkl | hkl
  · exfalso
    have h2AB : 2 * (A * B) ≤ Q := by
      rw [hA, hB, hQ, ← pow_add, ← pow_succ']
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hX := Int.eq_zero_of_abs_lt_dvd h (by
      rw [abs_lt]
      rcases hσ with rfl | rfl <;> constructor <;> nlinarith)
    have hAB : A * B = 2 * (a' * B) := by rw [ha']; ring
    rcases hσ with rfl | rfl
    · have e : A * B - B - A - 1 = 0 := by linear_combination hX
      omega
    · have e : - (A * B) + B - A - 1 = 0 := by linear_combination hX
      omega
  · set C : ℤ := 2 ^ (k + l - m) with hC
    have hCpos : 0 < C := by positivity
    have hQC : A * B = Q * C := by
      rw [hA, hB, hQ, hC, ← pow_add, ← pow_add]; congr 1; omega
    have h2C : 2 * C ≤ A := by
      rw [hC, hA, ← pow_succ']
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have h' : (2 ^ m + 1 : ℤ) ∣ σ * (- C - B) - (A + 1) := by
      have : σ * (-C - B) - (A + 1) =
          ((2 ^ l - 1) * (σ * 2 ^ k) - (2 ^ l + 1)) - (2 ^ m + 1) * (σ * C) := by
        linear_combination (-σ) * hQC
      rw [this]
      exact dvd_sub h (dvd_mul_right _ _)
    have hX := Int.eq_zero_of_abs_lt_dvd h' (by
      rw [abs_lt]
      rcases hσ with rfl | rfl <;> constructor <;> nlinarith)
    rcases hσ with rfl | rfl
    · nlinarith
    · -- C + B = A + 1 with A, B even, so C = 1, i.e. k + l = m, and then B = A
      have hC1 : C = 1 := by
        rcases Nat.eq_zero_or_pos (k + l - m) with h0 | h0
        · rw [hC, h0, pow_zero]
        · exfalso
          obtain ⟨c', hc'⟩ : ∃ c' : ℤ, C = 2 * c' := ⟨2 ^ (k + l - m - 1), by
            rw [hC, ← pow_succ']; congr 1; omega⟩
          omega
      have hklm : k + l = m := by
        have : (2 : ℤ) ^ (k + l - m) = 2 ^ 0 := by rw [← hC, hC1, pow_zero]
        have := Nat.pow_right_injective (le_refl 2) (by exact_mod_cast this)
        omega
      have hBA : B = A := by omega
      have hkl' : k = l := by
        rw [hB, hA] at hBA
        exact Nat.pow_right_injective (le_refl 2) (by exact_mod_cast hBA)
      omega


end NihoFourValues
