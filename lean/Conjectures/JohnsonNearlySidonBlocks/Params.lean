import Conjectures.JohnsonNearlySidonBlocks.Arith
import Conjectures.JohnsonNearlySidonBlocks.Cover
import Conjectures.JohnsonNearlySidonBlocks.Special
import Conjectures.JohnsonNearlySidonBlocks.Identity
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# The concrete construction

Colours `i < q`, divisible-difference nodes `a_i`, steps `P_i = ∑_{j<h} (K a_i)^j` with
`K = 1 + h m (max a)^{h-1}`, tags `3^i` with separation `W`, the modular cover of
`Cover.lean` and the special digits of `Special.lean`. The digit set at the coarse point
`(i, x)` is `C_i ∪ G`, plus the special digits when `x` is within `R` of an end, plus an
arbitrary padding set `T` at the point `(0, 0)`.
-/

namespace JohnsonNearlySidonBlocks

open Finset

variable (h q m : ℕ)

/-- Divisible-difference nodes. -/
def anode (i : ℕ) : ℤ := ddSeq q i

/-- A bound for all nodes. -/
def amax : ℤ := ∑ i ∈ range q, anode q i

/-- `K = 1 + h m (max a)^{h-1}`. -/
def Kc : ℤ := 1 + h * m * amax q ^ (h - 1)

/-- The progression steps `P_i = ∑_{j<h} (K a_i)^j`. -/
def Pc (i : ℕ) : ℤ := ∑ j ∈ range h, (Kc h q m * anode q i) ^ j

/-- A bound for all steps. -/
def Pmax : ℤ := ∑ i ∈ range q, Pc h q m i

/-- The tag separation `W = 1 + h m P_max`. -/
def Wc : ℤ := 1 + h * m * Pmax h q m

/-- Lagrange weights at zero for the colours `τ`. -/
def lagC (τ : Fin h → Fin q) (k : Fin h) : ℤ := lagW univ (fun k => anode q (τ k)) k

/-- `R = 1 + (h - 1) ∑ |c|`: larger than every carry correction. -/
def Rc : ℤ := 1 + ((h : ℤ) - 1) *
  ∑ τ ∈ univ.filter (fun τ : Fin h → Fin q => Function.Injective τ), ∑ k, |lagC h q τ k|

lemma anode_pos {i : ℕ} (hi : i < q) : 0 < anode q i := (ddSeq_props q).1 i hi.le

lemma anode_ne {i j : ℕ} (hi : i < q) (hj : j < q) (hij : i ≠ j) : anode q i ≠ anode q j :=
  ((ddSeq_props q).2 i hi.le j hj.le hij).1

lemma anode_dvd {i j : ℕ} (hi : i < q) (hj : j < q) (hij : i ≠ j) :
    (anode q i - anode q j) ∣ anode q i :=
  ((ddSeq_props q).2 i hi.le j hj.le hij).2

lemma anode_le_amax {i : ℕ} (hi : i < q) : anode q i ≤ amax q :=
  single_le_sum (f := anode q) (fun _ hj => (anode_pos q (mem_range.1 hj)).le) (mem_range.2 hi)

lemma one_le_amax (hq : 1 ≤ q) : 1 ≤ amax q := by
  have := anode_le_amax q (show 0 < q by omega)
  have := anode_pos q (show 0 < q by omega)
  omega

lemma Kc_pos (hq : 1 ≤ q) : 0 < Kc h q m := by
  unfold Kc
  have := one_le_amax q hq
  positivity

lemma Pc_pos (hh : 1 ≤ h) (hq : 1 ≤ q) {i : ℕ} (hi : i < q) : 1 ≤ Pc h q m i := by
  unfold Pc
  have hK := Kc_pos h q m hq
  have ha := anode_pos q hi
  rw [← Finset.add_sum_erase _ _ (mem_range.2 (show 0 < h by omega))]
  simp only [pow_zero]
  have : 0 ≤ ∑ x ∈ (range h).erase 0, (Kc h q m * anode q i) ^ x :=
    sum_nonneg fun j _ => pow_nonneg (mul_pos hK ha).le _
  linarith

lemma Pc_le_Pmax (hh : 1 ≤ h) (hq : 1 ≤ q) {i : ℕ} (hi : i < q) : Pc h q m i ≤ Pmax h q m :=
  single_le_sum (f := Pc h q m) (fun j hj => by
    have := Pc_pos h q m hh hq (mem_range.1 hj); omega) (mem_range.2 hi)

/-- **Bézout coefficients for the carries.** -/
lemma bezout (hh : 1 ≤ h) (τ : Fin h → Fin q) (hτ : Function.Injective τ) (r : ℕ) :
    ∃ c : Fin h → ℤ, ∑ k, sgn r k * (Pc h q m (τ k) * c k) = 1 ∧
      ∀ k, ((h : ℤ) - 1) * |c k| < Rc h q := by
  refine ⟨fun k => sgn r k * lagC h q τ k, ?_, fun k => ?_⟩
  · have hinj : Set.InjOn (fun k : Fin h => anode q (τ k)) (univ : Finset (Fin h)) := by
      intro k _ k' _ hkk
      by_contra hne
      exact anode_ne q (τ k).2 (τ k').2 (fun h => hne (hτ (Fin.ext h))) hkk
    have hdvd : ∀ k ∈ (univ : Finset (Fin h)), ∀ l ∈ (univ : Finset (Fin h)), k ≠ l →
        (anode q (τ l) - anode q (τ k)) ∣ anode q (τ l) := by
      intro k _ l _ hkl
      exact anode_dvd q (τ l).2 (τ k).2 (fun h => hkl (hτ (Fin.ext h)).symm)
    have hs := lagW_sum univ (fun k : Fin h => anode q (τ k)) hinj hdvd
    have : ∀ k, sgn r k * (Pc h q m (τ k) * (sgn r k * lagC h q τ k)) =
        ∑ j ∈ range h, Kc h q m ^ j * (lagC h q τ k * anode q (τ k) ^ j) := by
      intro k
      rw [show sgn r k * (Pc h q m (τ k) * (sgn r k * lagC h q τ k)) =
        (sgn r k * sgn r k) * (lagC h q τ k * Pc h q m (τ k)) by ring, sgn_sq, one_mul, Pc, mul_sum]
      refine sum_congr rfl fun j _ => by ring
    rw [sum_congr rfl fun k _ => this k, sum_comm]
    have hs' : ∀ j ∈ range h, ∑ k, Kc h q m ^ j * (lagC h q τ k * anode q (τ k) ^ j) =
        Kc h q m ^ j * (if j = 0 then 1 else 0) := fun j hj => by
      rw [← mul_sum]; congr 1; exact hs j (by simpa using hj)
    rw [sum_congr rfl hs']
    simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_range]
    simp; omega
  · have hmem : τ ∈ univ.filter (fun τ : Fin h → Fin q => Function.Injective τ) := by simp [hτ]
    have h1 : |lagC h q τ k| ≤ ∑ τ ∈ univ.filter (fun τ : Fin h → Fin q => Function.Injective τ),
        ∑ k, |lagC h q τ k| :=
      (single_le_sum (f := fun k => |lagC h q τ k|) (fun _ _ => abs_nonneg _) (mem_univ k)).trans
        (single_le_sum (f := fun τ => ∑ k, |lagC h q τ k|)
          (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) hmem)
    have h2 : |sgn r k * lagC h q τ k| = |lagC h q τ k| := by rw [abs_mul, abs_sgn, one_mul]
    simp only [h2, Rc]
    have h3 : (0 : ℤ) ≤ (h : ℤ) - 1 := by omega
    nlinarith

/-! ## Digits -/

variable (κ : ℤ)

/-- The low-digit radix `b = ⌊p/q⌋ + 1`. -/
def bc : ℤ := pval h q κ / q + 1

/-- The top-digit count `t = ⌊(L-1)/b^{h-1}⌋ + 1`. -/
def tc : ℤ := (Lval h q κ - 1) / bc h q κ ^ (h - 1) + 1

/-- The digit set at the coarse point `(i, x)`. -/
noncomputable def Edig (T : Finset ℤ) (i : ℕ) (x : ℤ) : Finset ℤ :=
  Cset h q κ i ∪ Gset (Lval h q κ) (bc h q κ) (h - 1) ∪
    (if x < Rc h q ∨ (m : ℤ) - Rc h q ≤ x then Sset (Lval h q κ) (bc h q κ) (tc h q κ) (h - 1)
      else ∅) ∪
    (if i = 0 ∧ x = 0 then T else ∅)

/-- The coarse set `B`. -/
def Bset : Finset ℤ := coarseSet q m (Wc h q m) (Pc h q m)

/-- The constructed set `A` (with padding `T`). -/
noncomputable def Aset (T : Finset ℤ) : Finset ℤ :=
  bigSet q m (Wc h q m) (Pc h q m) (Lval h q κ) (Edig h q m κ T)

lemma pval_ge_two (hκ : 1 ≤ κ) : 2 ≤ pval h q κ := by
  unfold pval; have := Dval_pos h q; nlinarith

lemma pval_le_mval (κ : ℤ) (j : Fin h) : pval h q κ ≤ mval h q κ j := by
  unfold mval
  have := mul_nonneg (show (0 : ℤ) ≤ j by positivity) (Dval_pos h q).le
  linarith

lemma pow_le_Lval {κ : ℤ} (hκ : 1 ≤ κ) : pval h q κ ^ h ≤ Lval h q κ := by
  unfold Lval
  have := prod_le_prod₀ (s := (univ : Finset (Fin h))) (f := fun _ => pval h q κ) (g := mval h q κ)
    (fun j _ => by have := pval_ge_two h q κ hκ; omega) (fun j _ => pval_le_mval h q κ j)
  simpa using this

lemma bc_pos {κ : ℤ} (hκ : 0 ≤ κ) : 1 ≤ bc h q κ := by
  unfold bc
  have : 0 ≤ pval h q κ / q :=
    Int.ediv_nonneg (by unfold pval; nlinarith [Dval_pos h q]) (by positivity)
  omega

lemma one_le_Rc (hh : 1 ≤ h) : 1 ≤ Rc h q := by
  unfold Rc
  have : (0 : ℤ) ≤ (h : ℤ) - 1 := by omega
  have : 0 ≤ ∑ τ ∈ univ.filter (fun τ : Fin h → Fin q => Function.Injective τ),
      ∑ k, |lagC h q τ k| := sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  nlinarith

lemma bc_le_pval (hq : 2 ≤ q) {κ : ℤ} (hκ : 1 ≤ κ) : bc h q κ ≤ pval h q κ := by
  unfold bc
  have hp := pval_ge_two h q κ hκ
  have h1 := Int.ediv_mul_le (pval h q κ) (show (q : ℤ) ≠ 0 by omega)
  have h2 : 0 ≤ pval h q κ / q := Int.ediv_nonneg (by omega) (by positivity)
  have : 2 * (pval h q κ / q) ≤ pval h q κ := by
    have : (2 : ℤ) * (pval h q κ / q) ≤ q * (pval h q κ / q) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hq) h2
    linarith
  omega

lemma bpow_le_Lval (hh : 1 ≤ h) (hq : 2 ≤ q) {κ : ℤ} (hκ : 1 ≤ κ) :
    bc h q κ ^ (h - 1) ≤ Lval h q κ := by
  have h1 : bc h q κ ^ (h - 1) ≤ pval h q κ ^ (h - 1) :=
    pow_le_pow_left₀ (by have := bc_pos h q (κ := κ) (by omega); omega) (bc_le_pval h q hq hκ) _
  have h2 : pval h q κ ^ (h - 1) ≤ pval h q κ ^ h :=
    pow_le_pow_right₀ (by have := pval_ge_two h q κ hκ; omega) (by omega)
  exact h1.trans (h2.trans (pow_le_Lval h q hκ))

lemma Lval_le_btc {κ : ℤ} (hκ : 0 ≤ κ) : Lval h q κ ≤ bc h q κ ^ (h - 1) * tc h q κ := by
  unfold tc
  have hb : 0 < bc h q κ ^ (h - 1) := pow_pos (by have := bc_pos h q (κ := κ) hκ; omega) _
  have := Int.emod_add_ediv_mul (Lval h q κ - 1) (bc h q κ ^ (h - 1))
  have := Int.emod_lt_of_pos (Lval h q κ - 1) hb
  nlinarith

lemma Gset_bounds (hh : 1 ≤ h) (hq : 2 ≤ q) {κ : ℤ} (hκ : 1 ≤ κ) :
    ∀ e ∈ Gset (Lval h q κ) (bc h q κ) (h - 1), 0 ≤ e ∧ e ≤ Lval h q κ - 1 := by
  intro e he
  simp only [Gset, mem_biUnion, mem_range] at he
  obtain ⟨j, hj, he⟩ := he
  have hb := bc_pos h q (κ := κ) (by omega)
  refine Yset_bounds (pow_nonneg (by omega) _) ?_ he
  have h1 : bc h q κ ^ j * (bc h q κ - 1) ≤ bc h q κ ^ (j + 1) - 1 := by
    have : 1 ≤ bc h q κ ^ j := one_le_pow₀ hb
    rw [pow_succ]; nlinarith
  have h2 : bc h q κ ^ (j + 1) ≤ bc h q κ ^ (h - 1) := pow_le_pow_right₀ hb (by omega)
  have h3 := bpow_le_Lval h q hh hq hκ
  omega

lemma Sset_bounds {κ : ℤ} (hκ : 1 ≤ κ) :
    ∀ e ∈ Sset (Lval h q κ) (bc h q κ) (tc h q κ) (h - 1), 0 ≤ e ∧ e ≤ Lval h q κ - 1 := by
  intro e he
  have hb := bc_pos h q (κ := κ) (by omega)
  refine Yset_bounds (pow_nonneg (by omega) _) ?_ he
  unfold tc
  simp only [add_sub_cancel_right]
  rw [mul_comm]
  exact Int.ediv_mul_le _ (ne_of_gt (pow_pos (by omega) _))

lemma Edig_bounds (hh : 1 ≤ h) (hq : 2 ≤ q) {κ : ℤ} (hκ : 1 ≤ κ) {T : Finset ℤ}
    (hT : ∀ e ∈ T, 0 ≤ e ∧ e ≤ Lval h q κ - 1) :
    ∀ i x, ∀ e ∈ Edig h q m κ T i x, 0 ≤ e ∧ e ≤ Lval h q κ - 1 := by
  intro i x e he
  simp only [Edig, mem_union] at he
  rcases he with ((he | he) | he) | he
  · have := Cset_subset h q (by omega : (0 : ℤ) ≤ κ) i e he; omega
  · exact Gset_bounds h q hh hq hκ e he
  · split_ifs at he with hc
    · exact Sset_bounds h q hκ e he
    · simp at he
  · split_ifs at he with hc
    · exact hT e he
    · simp at he

/-- **The interval identity for the construction.** -/
theorem Aset_identity (hh : 1 ≤ h) (hq : 2 ≤ q) {κ : ℤ} (hκ : 1 ≤ κ) {T : Finset ℤ}
    (hT : ∀ e ∈ T, 0 ≤ e ∧ e ≤ Lval h q κ - 1) {r s : ℕ} (hrs : r + s = h) :
    signedSumset (Aset h q m κ T) r s = (signedSumset (Bset h q m) r s).biUnion fun d =>
      Icc (Lval h q κ * d - s * (Lval h q κ - 1))
        (Lval h q κ * d - s * (Lval h q κ - 1) + h * (Lval h q κ - 1)) := by
  have hκ0 : (0 : ℤ) ≤ κ := by omega
  have hEsub := Edig_bounds h q m hh hq hκ hT
  refine Subset.antisymm (identity_subset hrs hEsub) ?_
  intro v hv
  simp only [mem_biUnion, mem_Icc] at hv
  obtain ⟨d, hd, hv1, hv2⟩ := hv
  have hh' : ((h : ℕ) : ℤ) = r + s := by rw [← hrs]; push_cast; ring
  have key := identity_supset (h := h) (r := r) (s := s) (q := q) (m := (m : ℤ)) (W := Wc h q m)
    (R := Rc h q) (L := Lval h q κ) (P := Pc h q m) (Cs := Cset h q κ)
    (G := Gset (Lval h q κ) (bc h q κ) (h - 1))
    (S := Sset (Lval h q κ) (bc h q κ) (tc h q κ) (h - 1)) (E := Edig h q m κ T) hrs
    (Lval_pos h q hκ0) (one_le_Rc h q hh)
    (fun i _ x _ _ => ⟨fun e he => by simp [Edig, he], fun e he => by simp [Edig, he]⟩)
    (fun i _ x _ _ hsp => fun e he => by
      simp only [Edig, mem_union]
      left; right
      unfold IsSpecial at hsp
      simp only [hsp, ite_true]; exact he)
    hEsub
    (fun X k0 hG hS z hz0 hz1 => special_cover' (Lval h q κ) (bc h q κ) (tc h q κ) h (h - 1)
      (by omega) (bc_pos h q hκ0) (bpow_le_Lval h q hh hq hκ) (Lval_le_btc h q hκ0) X k0 hG hS
      r (by omega) z (by rw [show h - r = s by omega]; exact hz0) hz1)
    (fun τ hτ t => cover h q hκ0 hτ (by omega) t)
    (fun τ hτ => bezout h q m hh τ hτ r) hh d hd (v - Lval h q κ * d) (by rw [hh'] at hv2; nlinarith)
      (by rw [hh'] at hv2; nlinarith)
  simpa [Aset] using key

end JohnsonNearlySidonBlocks
