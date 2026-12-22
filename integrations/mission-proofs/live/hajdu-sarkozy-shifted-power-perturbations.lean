import Mathlib
import Definitions.Def_Prove2MeShiftedPowerPerturbations

/-
Ported from 1337isnot1337/solved-conjectures, commit 63769c6281f5d47c3a71d7af4c062648b277f25b,
files lean/Conjectures/HajduSarkozy{Arithmetic,Counts,Incidence,Bins,Asymptotics,Matrix,Product,
Common,Factors,Density,}.lean, curated by OpenAI Codex and Cinna Davis; the recorded argument is by
Cinna Davis (repository commit 83c325ae). The conjecture is Conjecture 1.2 of L. Hajdu and
A. Sárközy, "On multiplicative decompositions of polynomial sequences, III". Used under the MIT License:

MIT License

Copyright (c) 2026 Repository contributors

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

Changes for Prove2Me: the eleven modules merged into one file in dependency order (imports removed,
each module wrapped in its own `section`); a new bridge lemma `hs_bridge_sparse` turning the
platform's natural-number limit hypothesis into the repository's real-variable little-o
hypothesis `Sparse`; and the final theorem `solution`, which applies
`Conjectures.HajduSarkozy.shiftedPowerPerturbations` and translates the platform's definition of
total primitivity.
-/

-- ===== from lean/Conjectures/HajduSarkozyArithmetic.lean =====
section
/-!
# Hajdu–Sárközy's shifted-power perturbation conjecture

The exact crossed-product gap argument from
`results/hajdu-sarkozy-shifted-power-perturbations/PROOF.md`, section 1.
It applies to every integer exponent at least two and every nonzero integer
shift.  No Diophantine finiteness theorem is assumed.

L. Hajdu and A. Sárközy posed the full perturbation conjecture in
*On multiplicative decompositions of polynomial sequences, III*,
Conjecture 1.2 (Acta Arith. 193 (2020)).  The geometric-bin architecture
and preceding Diophantine graph methods are credited in the existing entry,
including C. H. Yip, arXiv:2501.16620.  This module is a local arithmetic
ingredient and does not by itself prove the asymptotic conjecture.
-/

namespace Conjectures.HajduSarkozy

/-- Positive shifted powers, with a fixed integral shift. -/
def ShiftedPower (k : ℕ) (c : ℤ) (n : ℕ) : Prop :=
  0 < n ∧ ∃ m : ℕ, 0 < m ∧ (n : ℤ) = (m : ℤ)^k + c

theorem pow_gap_aux (p q m : ℕ) (hpq : p < q) :
    p^(m+2) + 2*p^(m+1) ≤ q^(m+2) := by
  induction m with
  | zero =>
    have h : p+1 ≤ q := hpq
    have hsq := Nat.pow_le_pow_left h 2
    norm_num at *
    nlinarith
  | succ m ih =>
    calc
      p^(m+1+2) + 2*p^(m+1+1) = (p^(m+2)+2*p^(m+1))*p := by ring
      _ ≤ q^(m+2)*p := Nat.mul_le_mul_right p ih
      _ ≤ q^(m+2)*q := Nat.mul_le_mul_left _ hpq.le
      _ = q^(m+1+2) := by rw [← pow_succ]

theorem pow_gap (k p q : ℕ) (hk : 2 ≤ k) (hpq : p < q) :
    p^k + 2*p^(k-1) ≤ q^k := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hk
  rw [show k = m+2 by omega, show m+2-1 = m+1 by omega]
  exact pow_gap_aux p q m hpq

/-- A gap between distinct positive integral powers is at least twice the lower predecessor power. -/
theorem abs_power_gap (k p q : ℕ) (hk : 2 ≤ k) (hpq : p ≠ q) :
    (2 : ℤ) * (min p q : ℕ)^(k-1) ≤ |(p : ℤ)^k-(q : ℤ)^k| := by
  rcases lt_or_gt_of_ne hpq with h | h
  · rw [min_eq_left h.le, abs_of_nonpos (by exact sub_nonpos.mpr (by exact_mod_cast Nat.pow_le_pow_left h.le k))]
    have hh := pow_gap k p q hk h
    have hhz : (p : ℤ)^k + 2*(p : ℤ)^(k-1) ≤ (q : ℤ)^k := by exact_mod_cast hh
    linarith
  · rw [min_eq_right h.le, abs_of_nonneg (by exact sub_nonneg.mpr (by exact_mod_cast Nat.pow_le_pow_left h.le k))]
    have hh := pow_gap k q p hk h
    have hhz : (q : ℤ)^k + 2*(q : ℤ)^(k-1) ≤ (p : ℤ)^k := by exact_mod_cast hh
    linarith

/-- Squaring removes the fractional powers in the source's lower bound. -/
theorem predecessor_power_lower (k u : ℕ) (D B : ℤ)
    (hk : 2 ≤ k) (hu : 0 < u) (hD : 1 ≤ D)
    (hB : B^2 ≤ D*(u : ℤ)^k) : B ≤ D*(u : ℤ)^(k-1) := by
  have hu' : (1 : ℤ) ≤ (u : ℤ) := by exact_mod_cast hu
  have hpow : (u : ℤ)^k ≤ (u : ℤ)^(2*(k-1)) :=
    pow_le_pow_right₀ hu' (by omega)
  have hDsq : D ≤ D^2 := by nlinarith
  have hsq : B^2 ≤ (D*(u : ℤ)^(k-1))^2 := by
    calc
      B^2 ≤ D*(u : ℤ)^k := hB
      _ ≤ D^2*(u : ℤ)^(2*(k-1)) :=
        mul_le_mul hDsq hpow (by positivity) (by positivity)
      _ = (D*(u : ℤ)^(k-1))^2 := by
        rw [mul_pow, ← pow_mul, Nat.mul_comm 2 (k-1)]
  exact le_of_sq_le_sq hsq (by positivity)

theorem scaled_power_gap (k p q : ℕ) (D B : ℤ)
    (hk : 2 ≤ k) (hp : 0 < p) (hq : 0 < q) (hpq : p ≠ q)
    (hD : 1 ≤ D) (hB : B^2 ≤ D*(min p q : ℕ)^k) :
    2*B ≤ |D*((p : ℤ)^k-(q : ℤ)^k)| := by
  have hmin : 0 < min p q := lt_min hp hq
  have hpred := predecessor_power_lower k (min p q) D B hk hmin hD hB
  have hgap := abs_power_gap k p q hk hpq
  rw [abs_mul, abs_of_nonneg (by omega : 0 ≤ D)]
  have hmul := mul_le_mul_of_nonneg_left hgap (by omega : 0 ≤ D)
  nlinarith

/-- The exact four-cycle determinant before any estimates are made. -/
theorem shifted_determinant (a a' b b' c : ℤ) :
    (a*b-c)*(a'*b'-c) - (a*b'-c)*(a'*b-c) = -c*(a'-a)*(b'-b) := by
  ring

/-- Two sufficiently close rows and columns cannot be a shifted-power four-cycle. -/
theorem no_thin_four_cycle {k a a' b b' : ℕ} {c : ℤ}
    (hk : 2 ≤ k) (hc : c ≠ 0) (ha : 0 < a) (hb : 0 < b)
    (haa : a < a') (hbb : b < b')
    (hlarge : 2*c.natAbs ≤ a*b)
    (hthin : c.natAbs*(a'-a)*(b'-b) < a*b)
    (h11 : ShiftedPower k c (a*b)) (h12 : ShiftedPower k c (a*b'))
    (h21 : ShiftedPower k c (a'*b)) (h22 : ShiftedPower k c (a'*b')) : False := by
  obtain ⟨_, u, hu, he11⟩ := h11
  obtain ⟨_, v, hv, he12⟩ := h12
  obtain ⟨_, w, hw, he21⟩ := h21
  obtain ⟨_, z, hz, he22⟩ := h22
  have he11' : (u : ℤ)^k = (a : ℤ)*b-c := by push_cast at he11; linarith
  have he12' : (v : ℤ)^k = (a : ℤ)*b'-c := by push_cast at he12; linarith
  have he21' : (w : ℤ)^k = (a' : ℤ)*b-c := by push_cast at he21; linarith
  have he22' : (z : ℤ)^k = (a' : ℤ)*b'-c := by push_cast at he22; linarith
  have hab : (0 : ℤ) < (a : ℤ)*b := by positivity
  have hcabs : c ≤ (c.natAbs : ℤ) := le_trans (le_abs_self c) (by simp)
  have hlarge' : 2*(c.natAbs : ℤ) ≤ (a : ℤ)*b := by exact_mod_cast hlarge
  have hbase : 0 ≤ (a : ℤ)*b-c := by omega
  have haale : (a : ℤ) ≤ (a' : ℤ) := by exact_mod_cast haa.le
  have hbble : (b : ℤ) ≤ (b' : ℤ) := by exact_mod_cast hbb.le
  have hmin11 : (a : ℤ)*b-c ≤ (u : ℤ)^k := he11'.symm.le
  have hmin12 : (a : ℤ)*b-c ≤ (v : ℤ)^k := by
    rw [he12']
    have := mul_le_mul_of_nonneg_left hbble (by positivity : (0 : ℤ) ≤ a)
    linarith
  have hmin21 : (a : ℤ)*b-c ≤ (w : ℤ)^k := by
    rw [he21']
    have := mul_le_mul_of_nonneg_right haale (by positivity : (0 : ℤ) ≤ b)
    linarith
  have hmin22 : (a : ℤ)*b-c ≤ (z : ℤ)^k := by
    rw [he22']
    have := mul_le_mul haale hbble (by positivity) (by positivity : (0 : ℤ) ≤ a')
    linarith
  have hp : 0 < u*z := Nat.mul_pos hu hz
  have hq : 0 < v*w := Nat.mul_pos hv hw
  have hdet : ((u*z : ℕ) : ℤ)^k - ((v*w : ℕ) : ℤ)^k =
      -c*((a' : ℤ)-a)*((b' : ℤ)-b) := by
    push_cast
    rw [mul_pow, mul_pow, he11', he12', he21', he22']
    exact shifted_determinant a a' b b' c
  have hdifA : (a' : ℤ)-a ≠ 0 := by
    exact ne_of_gt (sub_pos.mpr (by exact_mod_cast haa))
  have hdifB : (b' : ℤ)-b ≠ 0 := by
    exact ne_of_gt (sub_pos.mpr (by exact_mod_cast hbb))
  have hpq : u*z ≠ v*w := by
    intro he
    rw [he, sub_self] at hdet
    exact (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hc) hdifA) hdifB) hdet.symm
  have hpbound : ((a : ℤ)*b-c)^2 ≤ ((u*z : ℕ) : ℤ)^k := by
    rw [Nat.cast_mul, mul_pow, pow_two]
    exact mul_le_mul hmin11 hmin22 hbase (by positivity)
  have hqbound : ((a : ℤ)*b-c)^2 ≤ ((v*w : ℕ) : ℤ)^k := by
    rw [Nat.cast_mul, mul_pow, pow_two]
    exact mul_le_mul hmin12 hmin21 hbase (by positivity)
  have hminbound : ((a : ℤ)*b-c)^2 ≤ (min (u*z) (v*w) : ℕ)^k := by
    rcases le_total (u*z) (v*w) with h | h
    · simpa only [min_eq_left h] using hpbound
    · simpa only [min_eq_right h] using hqbound
  have hgap := scaled_power_gap k (u*z) (v*w) 1 ((a : ℤ)*b-c)
    hk hp hq hpq (by norm_num) (by simpa using hminbound)
  simp only [one_mul] at hgap
  rw [hdet, abs_mul, abs_mul, abs_neg,
    abs_of_nonneg (sub_nonneg.mpr haale),
    abs_of_nonneg (sub_nonneg.mpr hbble)] at hgap
  have hthin' : (c.natAbs : ℤ)*((a' : ℤ)-a)*((b' : ℤ)-b) < (a : ℤ)*b := by
    have hh : (c.natAbs : ℤ)*((a'-a : ℕ) : ℤ)*((b'-b : ℕ) : ℤ) < (a : ℤ)*b := by
      exact_mod_cast hthin
    simpa only [Nat.cast_sub haa.le, Nat.cast_sub hbb.le] using hh
  have habs : |c| = (c.natAbs : ℤ) := by simp
  rw [habs] at hgap
  omega

end Conjectures.HajduSarkozy
end

-- ===== from lean/Conjectures/HajduSarkozyCounts.lean =====
section
/-!
# Hajdu–Sárközy's shifted-power perturbation conjecture

The actual counting functions of subsets of the positive integers, the
source's little-oh hypothesis, and its finite-modification convention.
`count S X` counts precisely the members of `S` in the real interval `[1,X]`.
-/

open Classical Filter Finset Asymptotics
open scoped symmDiff

namespace Conjectures.HajduSarkozy

noncomputable section

def positivePrefix (S : Set ℕ) (N : ℕ) : Finset ℕ :=
  (Icc 1 N).filter fun n => n ∈ S

def realPrefix (S : Set ℕ) (X : ℝ) : Finset ℕ := positivePrefix S ⌊X⌋₊

def count (S : Set ℕ) (X : ℝ) : ℝ := (realPrefix S X).card

@[simp] theorem mem_positivePrefix {S : Set ℕ} {N n : ℕ} :
    n ∈ positivePrefix S N ↔ 0 < n ∧ n ≤ N ∧ n ∈ S := by
  simp only [positivePrefix, mem_filter, mem_Icc, Nat.succ_le_iff, and_assoc]

@[simp] theorem mem_realPrefix {S : Set ℕ} {X : ℝ} {n : ℕ} :
    n ∈ realPrefix S X ↔ 0 < n ∧ (n : ℝ) ≤ X ∧ n ∈ S := by
  rw [realPrefix, mem_positivePrefix]
  constructor
  · rintro ⟨hn, hN, hS⟩
    exact ⟨hn, (Nat.le_floor_iff' (Nat.ne_of_gt hn)).mp hN, hS⟩
  · rintro ⟨hn, hN, hS⟩
    exact ⟨hn, (Nat.le_floor_iff' (Nat.ne_of_gt hn)).mpr hN, hS⟩

theorem count_nonneg (S : Set ℕ) (X : ℝ) : 0 ≤ count S X := Nat.cast_nonneg _

theorem realPrefix_mono {S T : Set ℕ} {X Y : ℝ} (hST : S ⊆ T) (hXY : X ≤ Y) :
    realPrefix S X ⊆ realPrefix T Y := by
  intro n hn
  obtain ⟨hn, hX, hS⟩ := mem_realPrefix.mp hn
  exact mem_realPrefix.mpr ⟨hn, hX.trans hXY, hST hS⟩

theorem count_mono {S T : Set ℕ} {X Y : ℝ} (hST : S ⊆ T) (hXY : X ≤ Y) :
    count S X ≤ count T Y := by
  unfold count
  exact_mod_cast card_le_card (realPrefix_mono hST hXY)

theorem realPrefix_union (S T : Set ℕ) (X : ℝ) :
    realPrefix (S ∪ T) X = realPrefix S X ∪ realPrefix T X := by
  ext n
  simp only [mem_realPrefix, Set.mem_union, mem_union]
  tauto

theorem count_union_le (S T : Set ℕ) (X : ℝ) :
    count (S ∪ T) X ≤ count S X + count T X := by
  unfold count
  rw [realPrefix_union]
  exact_mod_cast card_union_le (realPrefix S X) (realPrefix T X)

theorem count_split_le (S T : Set ℕ) (X : ℝ) :
    count S X ≤ count (S ∩ T) X + count (S \ T) X := by
  have h : S = (S ∩ T) ∪ (S \ T) := by
    ext n
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]
    tauto
  simpa only [← h] using count_union_le (S ∩ T) (S \ T) X

theorem count_finite_le {S : Set ℕ} (hS : S.Finite) (X : ℝ) :
    count S X ≤ hS.toFinset.card := by
  apply Nat.cast_le.mpr
  apply card_le_card
  intro n hn
  exact hS.mem_toFinset.mpr (mem_realPrefix.mp hn).2.2

/-- The source's error scale, with a real variable tending to positive infinity. -/
def Sparse (k : ℕ) (S : Set ℕ) : Prop :=
  count S =o[atTop] fun X : ℝ => X ^ (1 / (k : ℝ))

theorem sparse_mono {k : ℕ} {S T : Set ℕ} (hST : S ⊆ T) (hT : Sparse k T) :
    Sparse k S := by
  apply (IsBigO.of_bound 1 ?_).trans_isLittleO hT
  filter_upwards [] with X
  rw [one_mul, Real.norm_of_nonneg (count_nonneg S X),
    Real.norm_of_nonneg (count_nonneg T X)]
  exact count_mono hST le_rfl

theorem sparse_union {k : ℕ} {S T : Set ℕ} (hS : Sparse k S) (hT : Sparse k T) :
    Sparse k (S ∪ T) := by
  have hh := hS.add hT
  apply (IsBigO.of_bound 1 ?_).trans_isLittleO hh
  filter_upwards [] with X
  rw [one_mul, Real.norm_of_nonneg (count_nonneg (S ∪ T) X),
    Real.norm_of_nonneg (add_nonneg (count_nonneg S X) (count_nonneg T X))]
  exact count_union_le S T X

theorem sparse_finite {k : ℕ} (hk : 0 < k) {S : Set ℕ} (hS : S.Finite) :
    Sparse k S := by
  have hpow : Tendsto (fun X : ℝ => X^(1/(k : ℝ))) atTop atTop :=
    tendsto_rpow_atTop (by positivity)
  have hconst : (fun _ : ℝ => (hS.toFinset.card : ℝ)) =o[atTop]
      fun X : ℝ => X^(1/(k : ℝ)) := by
    apply isLittleO_const_left.mpr
    exact Or.inr (tendsto_norm_atTop_atTop.comp hpow)
  apply (IsBigO.of_bound 1 ?_).trans_isLittleO hconst
  filter_upwards [] with X
  rw [one_mul, Real.norm_of_nonneg (count_nonneg S X),
    Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact count_finite_le hS X

theorem sparse_symmDiff_trans {k : ℕ} {R S T : Set ℕ}
    (hRS : Sparse k (R ∆ S)) (hST : Sparse k (S ∆ T)) : Sparse k (R ∆ T) := by
  apply sparse_mono _ (sparse_union hRS hST)
  intro n hn
  simp only [Set.mem_symmDiff, Set.mem_union] at *
  tauto

def Positive (S : Set ℕ) : Prop := ∀ n ∈ S, 0 < n

def productSet (A B : Set ℕ) : Set ℕ := {n | ∃ a ∈ A, ∃ b ∈ B, a*b = n}

/-- Multiplicative decomposition into two positive-integer sets with at least two elements. -/
def HasNontrivialProduct (R : Set ℕ) : Prop :=
  ∃ A B : Set ℕ, Positive A ∧ Positive B ∧ A.Nontrivial ∧ B.Nontrivial ∧ R = productSet A B

/-- Hajdu and Sárközy's total m-primitivity includes every finite modification. -/
def TotallyMPrimitive (R : Set ℕ) : Prop :=
  ∀ T : Set ℕ, Positive T → (T ∆ R).Finite → ¬ HasNontrivialProduct T

end

end Conjectures.HajduSarkozy
end

-- ===== from lean/Conjectures/HajduSarkozyIncidence.lean =====
section
/-!
# Hajdu–Sárközy's shifted-power perturbation conjecture

An elementary finite incidence bound used in the geometric-bin argument.
The recorded proof uses the stronger estimate `E ≤ m √n + n`.  The weaker
bound `E ≤ m² + n` below is sufficient when both factor counts are little-oh:
the squared small-side counts are still summable over the geometric bins.
Every edge except one per right vertex is encoded by a pair of left vertices.
The absence of a four-cycle makes that encoding injective.
-/

namespace Conjectures.HajduSarkozy

open Classical

/-- Two distinct left vertices have at most one common right neighbor. -/
def NoFourCycle {A B : Type*} (R : A → B → Prop) : Prop :=
  ∀ a a' b b', a ≠ a' → R a b → R a b' → R a' b → R a' b' → b = b'

/-- A four-cycle-free finite bipartite graph has at most `m² + n` edges. -/
theorem edge_card_le {A B : Type*} [Fintype A] [Fintype B]
    (R : A → B → Prop) (hR : NoFourCycle R) :
    Fintype.card {p : A × B // R p.1 p.2} ≤ (Fintype.card A)^2 + Fintype.card B := by
  classical
  cases isEmpty_or_nonempty A with
  | inl h =>
    let : IsEmpty A := h
    simp
  | inr h =>
    let : Nonempty A := h
    let : Inhabited A := Classical.inhabited_of_nonempty h
    let base (b : B) : A := if hb : ∃ a, R a b then Classical.choose hb else default
    have hbase (b : B) (hb : ∃ a, R a b) : R (base b) b := by
      simp only [base, dif_pos hb]
      exact Classical.choose_spec hb
    let encode (e : {p : A × B // R p.1 p.2}) : (A × A) ⊕ B :=
      if e.val.1 = base e.val.2 then Sum.inr e.val.2 else Sum.inl (e.val.1, base e.val.2)
    have hinj : Function.Injective encode := by
      rintro ⟨⟨a, b⟩, hab⟩ ⟨⟨a', b'⟩, hab'⟩ he
      simp only [encode] at he
      by_cases h₁ : a = base b <;> by_cases h₂ : a' = base b'
      · simp only [if_pos h₁, if_pos h₂, Sum.inr.injEq] at he
        apply Subtype.ext
        apply Prod.ext
        · exact h₁.trans ((congrArg base he).trans h₂.symm)
        · exact he
      · simp only [if_pos h₁, if_neg h₂, Sum.inr_ne_inl] at he
      · simp only [if_neg h₁, if_pos h₂, Sum.inl_ne_inr] at he
      · simp only [if_neg h₁, if_neg h₂] at he
        have hp : (a, base b) = (a', base b') := Sum.inl.inj he
        have ha : a = a' := congrArg Prod.fst hp
        have hbaseeq : base b = base b' := congrArg Prod.snd hp
        have hb : b = b' := hR a (base b) b b' h₁ hab
          (by simpa only [ha] using hab')
          (hbase b ⟨a, hab⟩)
          (by rw [hbaseeq]; exact hbase b' ⟨a', hab'⟩)
        apply Subtype.ext
        exact Prod.ext ha hb
    have hh := Fintype.card_le_of_injective encode hinj
    simpa only [Fintype.card_sum, Fintype.card_prod, pow_two] using hh

/-- A finite-set version of the incidence bound, retaining the actual edge relation. -/
theorem filter_product_card_le (S T : Finset ℕ) (R : ℕ → ℕ → Prop)
    (hR : ∀ a ∈ S, ∀ a' ∈ S, ∀ b ∈ T, ∀ b' ∈ T,
      a ≠ a' → R a b → R a b' → R a' b → R a' b' → b = b') :
    ((S ×ˢ T).filter fun p => R p.1 p.2).card ≤ S.card^2 + T.card := by
  classical
  let R' (a : S) (b : T) := R a.val b.val
  have hR' : NoFourCycle R' := by
    intro a a' b b' haa h₁ h₂ h₃ h₄
    apply Subtype.ext
    exact hR a a.property a' a'.property b b.property b' b'.property
      (fun he => haa (Subtype.ext he)) h₁ h₂ h₃ h₄
  have hh := edge_card_le R' hR'
  let e : {p : S × T // R' p.1 p.2} ≃ {p // p ∈ ((S ×ˢ T).filter fun p => R p.1 p.2)} :=
    { toFun := fun p => ⟨(p.val.1.val, p.val.2.val), by
        simpa only [Finset.mem_filter, Finset.mem_product] using
          And.intro (And.intro p.val.1.property p.val.2.property) p.property⟩
      invFun := fun p => ⟨(⟨p.val.1, (Finset.mem_product.mp (Finset.mem_filter.mp p.property).1).1⟩,
          ⟨p.val.2, (Finset.mem_product.mp (Finset.mem_filter.mp p.property).1).2⟩),
        (Finset.mem_filter.mp p.property).2⟩
      left_inv := by intro p; rfl
      right_inv := by intro p; rfl }
  have he := Fintype.card_congr e
  simpa only [Fintype.card_coe, he] using hh

end Conjectures.HajduSarkozy
end

-- ===== from lean/Conjectures/HajduSarkozyBins.lean =====
section
/-!
# Hajdu–Sárközy's shifted-power perturbation conjecture

Finite geometric bins of actual positive integers.  The graph retains exactly
those shifted-power products above the fixed small-product cutoff.  The exact
determinant obstruction makes every thin-bin rectangle four-cycle-free.
-/

open Classical Finset

namespace Conjectures.HajduSarkozy

noncomputable section

def geoBin (S : Set ℕ) (ρ : ℝ) (i : ℕ) : Finset ℕ :=
  (realPrefix S (ρ^(i+1))).filter fun n => ρ^i ≤ (n : ℝ) ∧ (n : ℝ) < ρ^(i+1)

@[simp] theorem mem_geoBin {S : Set ℕ} {ρ : ℝ} {i n : ℕ} :
    n ∈ geoBin S ρ i ↔ 0 < n ∧ n ∈ S ∧ ρ^i ≤ (n : ℝ) ∧ (n : ℝ) < ρ^(i+1) := by
  simp only [geoBin, mem_filter, mem_realPrefix]
  constructor
  · rintro ⟨⟨hn, _, hS⟩, hl, hu⟩
    exact ⟨hn, hS, hl, hu⟩
  · rintro ⟨hn, hS, hl, hu⟩
    exact ⟨⟨hn, hu.le, hS⟩, hl, hu⟩

theorem geoBin_card_le (S : Set ℕ) (ρ : ℝ) (i : ℕ) :
    ((geoBin S ρ i).card : ℝ) ≤ count S (ρ^(i+1)) := by
  unfold geoBin count
  exact_mod_cast card_filter_le (realPrefix S (ρ^(i+1))) _

theorem geoBin_index_unique {S T : Set ℕ} {ρ : ℝ} (hρ : 1 < ρ)
    {i j n : ℕ} (hi : n ∈ geoBin S ρ i) (hj : n ∈ geoBin T ρ j) : i = j := by
  have hi' := mem_geoBin.mp hi
  have hj' := mem_geoBin.mp hj
  apply le_antisymm
  · by_contra h
    have hp : ρ^(j+1) ≤ ρ^i := pow_le_pow_right₀ hρ.le (by omega)
    linarith [hi'.2.2.1, hj'.2.2.2]
  · by_contra h
    have hp : ρ^(i+1) ≤ ρ^j := pow_le_pow_right₀ hρ.le (by omega)
    linarith [hj'.2.2.1, hi'.2.2.2]

theorem realPrefix_covered_by_bins {S : Set ℕ} {ρ : ℝ} (hρ : 1 < ρ)
    {L n : ℕ} (hn : n ∈ realPrefix S (ρ^L)) :
    ∃ i ∈ range (L+1), n ∈ geoBin S ρ i := by
  obtain ⟨hn, hupper, hS⟩ := mem_realPrefix.mp hn
  have hp : ρ^L < ρ^(L+1) := (pow_lt_pow_iff_right₀ hρ).mpr (by omega)
  have hex : ∃ i : ℕ, (n : ℝ) < ρ^(i+1) := ⟨L, hupper.trans_lt hp⟩
  let i := Nat.find hex
  have hi : i ≤ L := Nat.find_min' hex (hupper.trans_lt hp)
  have hlow : ρ^i ≤ (n : ℝ) := by
    by_cases hzero : i = 0
    · rw [hzero, pow_zero]
      exact_mod_cast hn
    · have hpred := Nat.find_min hex (show i-1 < i by omega)
      change ¬ (n : ℝ) < ρ^(i-1+1) at hpred
      rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at hpred
      exact le_of_not_gt hpred
  exact ⟨i, mem_range.mpr (by omega), mem_geoBin.mpr
    ⟨hn, hS, hlow, Nat.find_spec hex⟩⟩

theorem count_le_sum_bin_cards {S : Set ℕ} {ρ : ℝ} (hρ : 1 < ρ) (L : ℕ) :
    count S (ρ^L) ≤ ∑ i ∈ range (L+1), ((geoBin S ρ i).card : ℝ) := by
  have hsub : realPrefix S (ρ^L) ⊆ (range (L+1)).biUnion (geoBin S ρ) := by
    intro n hn
    obtain ⟨i, hi, hni⟩ := realPrefix_covered_by_bins hρ hn
    exact mem_biUnion.mpr ⟨i, hi, hni⟩
  have hh := (card_le_card hsub).trans (card_biUnion_le)
  unfold count
  exact_mod_cast hh

theorem product_bin_indices {A B : Set ℕ} {ρ : ℝ} (hρ : 1 < ρ)
    {a b i j L : ℕ} (ha : a ∈ geoBin A ρ i) (hb : b ∈ geoBin B ρ j)
    (hab : (a : ℝ)*b ≤ ρ^L) : i+j ≤ L := by
  apply (pow_le_pow_iff_right₀ hρ).mp
  rw [pow_add]
  exact (mul_le_mul (mem_geoBin.mp ha).2.2.1 (mem_geoBin.mp hb).2.2.1
    (by positivity) (by positivity)).trans hab

def largeShiftedEdge (k : ℕ) (c : ℤ) (a b : ℕ) : Prop :=
  ShiftedPower k c (a*b) ∧ 2*c.natAbs ≤ a*b

def thinRatio (c : ℤ) : ℝ := 1 + 1/(2*(c.natAbs : ℝ))

theorem natAbs_pos {c : ℤ} (hc : c ≠ 0) : 0 < c.natAbs :=
  Nat.pos_of_ne_zero (fun h => hc (Int.natAbs_eq_zero.mp h))

theorem thinRatio_gt_one {c : ℤ} (hc : c ≠ 0) : 1 < thinRatio c := by
  have hd : (0 : ℝ) < c.natAbs := by exact_mod_cast natAbs_pos hc
  dsimp [thinRatio]
  exact lt_add_of_pos_right _ (by positivity)

theorem thinRatio_skinny {c : ℤ} (hc : c ≠ 0) :
    (c.natAbs : ℝ)*(thinRatio c-1)^2 < 1 := by
  have hd : (1 : ℝ) ≤ c.natAbs := by exact_mod_cast natAbs_pos hc
  have hd0 : (c.natAbs : ℝ) ≠ 0 := by linarith
  have he : (c.natAbs : ℝ)*(thinRatio c-1)^2 = 1/(4*(c.natAbs : ℝ)) := by
    dsimp [thinRatio]
    field_simp
    ring
  rw [he]
  exact (div_lt_one (by positivity)).mpr (by linarith)

theorem bin_difference_lt {S T : Set ℕ} {ρ : ℝ} (hρ : 1 < ρ)
    {a a' i : ℕ} (ha : a ∈ geoBin S ρ i) (ha' : a' ∈ geoBin T ρ i) :
    (a' : ℝ)-a < (ρ-1)*(a : ℝ) := by
  have h₁ := (mem_geoBin.mp ha).2.2.1
  have h₂ := (mem_geoBin.mp ha').2.2.2
  calc
    (a' : ℝ)-a < ρ^(i+1)-a := sub_lt_sub_right h₂ _
    _ ≤ ρ*(a : ℝ)-a := by
      apply sub_le_sub_right
      rw [pow_succ, mul_comm]
      exact mul_le_mul_of_nonneg_left h₁ (by linarith)
    _ = (ρ-1)*(a : ℝ) := by ring

theorem no_thin_bin_four_cycle {k : ℕ} {c : ℤ} (hk : 2 ≤ k) (hc : c ≠ 0)
    {A B : Set ℕ} {i j a a' b b' : ℕ}
    (ha : a ∈ geoBin A (thinRatio c) i) (ha' : a' ∈ geoBin A (thinRatio c) i)
    (hb : b ∈ geoBin B (thinRatio c) j) (hb' : b' ∈ geoBin B (thinRatio c) j)
    (haa : a < a') (hbb : b < b')
    (h11 : largeShiftedEdge k c a b) (h12 : largeShiftedEdge k c a b')
    (h21 : largeShiftedEdge k c a' b) (h22 : largeShiftedEdge k c a' b') : False := by
  have hρ := thinRatio_gt_one hc
  have hd : (0 : ℝ) < c.natAbs := by exact_mod_cast natAbs_pos hc
  have ha0 := (mem_geoBin.mp ha).1
  have hb0 := (mem_geoBin.mp hb).1
  have hda := bin_difference_lt hρ ha ha'
  have hdb := bin_difference_lt hρ hb hb'
  have hda0 : (0 : ℝ) < (a' : ℝ)-a := by exact sub_pos.mpr (by exact_mod_cast haa)
  have hdb0 : (0 : ℝ) < (b' : ℝ)-b := by exact sub_pos.mpr (by exact_mod_cast hbb)
  have hh : ((a' : ℝ)-a)*((b' : ℝ)-b) <
      ((thinRatio c-1)*(a : ℝ))*((thinRatio c-1)*(b : ℝ)) :=
    mul_lt_mul hda hdb.le hdb0 (by positivity)
  have hthinR : (c.natAbs : ℝ)*((a' : ℝ)-a)*((b' : ℝ)-b) < (a : ℝ)*b := by
    calc
      (c.natAbs : ℝ)*((a' : ℝ)-a)*((b' : ℝ)-b) =
          (c.natAbs : ℝ)*(((a' : ℝ)-a)*((b' : ℝ)-b)) := by ring
      _ < (c.natAbs : ℝ)*(((thinRatio c-1)*(a : ℝ))*((thinRatio c-1)*(b : ℝ))) :=
        mul_lt_mul_of_pos_left hh hd
      _ = ((c.natAbs : ℝ)*(thinRatio c-1)^2)*((a : ℝ)*b) := by ring
      _ < 1*((a : ℝ)*b) := mul_lt_mul_of_pos_right (thinRatio_skinny hc) (by positivity)
      _ = (a : ℝ)*b := one_mul _
  have hthin : c.natAbs*(a'-a)*(b'-b) < a*b := by
    have hh : (c.natAbs : ℝ)*((a'-a : ℕ) : ℝ)*((b'-b : ℕ) : ℝ) < (a : ℝ)*b := by
      simpa only [Nat.cast_sub haa.le, Nat.cast_sub hbb.le] using hthinR
    exact_mod_cast hh
  exact no_thin_four_cycle hk hc ha0 hb0 haa hbb h11.2 hthin h11.1 h12.1 h21.1 h22.1

theorem thin_bin_edge_card_le {k : ℕ} {c : ℤ} (hk : 2 ≤ k) (hc : c ≠ 0)
    (A B : Set ℕ) (i j : ℕ) :
    (((geoBin A (thinRatio c) i ×ˢ geoBin B (thinRatio c) j).filter
      fun p => largeShiftedEdge k c p.1 p.2).card : ℝ) ≤
      ((geoBin A (thinRatio c) i).card : ℝ)^2 + (geoBin B (thinRatio c) j).card := by
  have hh := filter_product_card_le (geoBin A (thinRatio c) i)
    (geoBin B (thinRatio c) j) (largeShiftedEdge k c) (by
    intro a ha a' ha' b hb b' hb' haa h11 h12 h21 h22
    by_contra hbb
    rcases lt_or_gt_of_ne haa with haa | haa <;> rcases lt_or_gt_of_ne hbb with hbb | hbb
    · exact no_thin_bin_four_cycle hk hc ha ha' hb hb' haa hbb h11 h12 h21 h22
    · exact no_thin_bin_four_cycle hk hc ha ha' hb' hb haa hbb h12 h11 h22 h21
    · exact no_thin_bin_four_cycle hk hc ha' ha hb hb' haa hbb h21 h22 h11 h12
    · exact no_thin_bin_four_cycle hk hc ha' ha hb' hb haa hbb h22 h21 h12 h11)
  exact_mod_cast hh

end

end Conjectures.HajduSarkozy
end

-- ===== from lean/Conjectures/HajduSarkozyAsymptotics.lean =====
section
/-!
# Hajdu–Sárközy's shifted-power perturbation conjecture

Geometric summation preserves little-oh bounds.  Applying this twice removes
the logarithmic multiplicity of the geometric rectangles in the recorded
proof.  The squared smaller-side counts obey the same bound after embedding
their indices at the even integers.
-/

open Filter Finset Asymptotics

namespace Conjectures.HajduSarkozy

def prefixSum (f : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ range n, f i

def doublePrefix (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ t ∈ range (n+1), ∑ s ∈ range (t+1), f s

theorem geometric_prefix_tendsto {q : ℝ} (hq : 1 < q) :
    Tendsto (prefixSum fun n => q^n) atTop atTop := by
  apply tendsto_atTop_mono _ tendsto_natCast_atTop_atTop
  intro n
  calc
    (n : ℝ) = ∑ i ∈ range n, (1 : ℝ) := by simp
    _ ≤ ∑ i ∈ range n, q^i := by
      exact sum_le_sum fun i _ => one_le_pow₀ hq.le

theorem geometric_prefix_isBigO {q : ℝ} (hq : 1 < q) :
    (prefixSum fun n => q^n) =O[atTop] fun n => q^n := by
  apply IsBigO.of_bound (1/(q-1))
  filter_upwards [] with n
  have hsum : 0 ≤ prefixSum (fun n => q^n) n := by
    exact sum_nonneg fun i _ => pow_nonneg (by linarith) i
  rw [Real.norm_of_nonneg hsum, Real.norm_of_nonneg (pow_nonneg (by linarith : 0 ≤ q) n)]
  unfold prefixSum
  rw [geom_sum_eq (ne_of_gt hq)]
  calc
    (q^n-1)/(q-1) ≤ q^n/(q-1) := by gcongr; linarith
    _ = 1/(q-1)*q^n := by ring

theorem prefixSum_isLittleO {q : ℝ} {f : ℕ → ℝ} (hq : 1 < q)
    (hf : f =o[atTop] fun n => q^n) :
    prefixSum f =o[atTop] fun n => q^n := by
  have hh := hf.sum_range (fun n => pow_nonneg (by linarith : 0 ≤ q) n)
    (geometric_prefix_tendsto hq)
  exact hh.trans_isBigO (geometric_prefix_isBigO hq)

theorem shift_isLittleO {q : ℝ} {f : ℕ → ℝ} (_hq : 1 < q)
    (hf : f =o[atTop] fun n => q^n) :
    (fun n => f (n+1)) =o[atTop] fun n => q^n := by
  have hh := hf.comp_tendsto (tendsto_add_atTop_nat 1)
  have hb : (fun n : ℕ => q^(n+1)) =O[atTop] fun n => q^n := by
    simpa only [pow_succ, mul_comm] using
      (isBigO_refl (fun n : ℕ => q^n) atTop).const_mul_left q
  exact hh.trans_isBigO hb

theorem doublePrefix_isLittleO {q : ℝ} {f : ℕ → ℝ} (hq : 1 < q)
    (hf : f =o[atTop] fun n => q^n) :
    doublePrefix f =o[atTop] fun n => q^n := by
  have h₁ := shift_isLittleO hq (prefixSum_isLittleO hq hf)
  have h₂ := shift_isLittleO hq (prefixSum_isLittleO hq h₁)
  exact h₂

theorem half_square_isLittleO {q : ℝ} {f : ℕ → ℝ} (hq : 1 < q)
    (hf : f =o[atTop] fun n => q^n) :
    (fun n => (f (n/2))^2) =o[atTop] fun n => q^n := by
  have hhalf : Tendsto (fun n : ℕ => n/2) atTop atTop := by
    refine tendsto_atTop.2 fun n => ?_
    exact eventually_atTop.2 ⟨2*n, fun m hm => by omega⟩
  apply IsLittleO.of_bound
  intro ε hε
  let δ := min ε 1
  have hδ : 0 < δ := lt_min hε zero_lt_one
  have hδsq : δ^2 ≤ ε := by
    have h₁ : δ ≤ ε := min_le_left _ _
    have h₂ : δ ≤ 1 := min_le_right _ _
    nlinarith
  filter_upwards [(hf.comp_tendsto hhalf).bound hδ] with n hn
  change ‖f (n/2)‖ ≤ δ*‖q^(n/2)‖ at hn
  rw [Real.norm_of_nonneg (pow_nonneg (by linarith : 0 ≤ q) (n/2))] at hn
  rw [Real.norm_of_nonneg (pow_nonneg (by linarith : 0 ≤ q) n)]
  calc
    ‖(f (n/2))^2‖ = ‖f (n/2)‖^2 := norm_pow _ _
    _ ≤ (δ*q^(n/2))^2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
    _ = δ^2*q^(n/2+n/2) := by rw [mul_pow, pow_two (q^(n/2)), ← pow_add]
    _ ≤ ε*q^n := mul_le_mul hδsq (pow_le_pow_right₀ hq.le (by omega))
      (by positivity) hε.le

theorem doublePrefix_nonneg {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (n : ℕ) :
    0 ≤ doublePrefix f n := by
  exact sum_nonneg fun i _ => sum_nonneg fun j _ => hf j

end Conjectures.HajduSarkozy
end

-- ===== from lean/Conjectures/HajduSarkozyMatrix.lean =====
section
/-!
# Hajdu–Sárközy's shifted-power perturbation conjecture

The full triangular sum of the finite geometric-bin incidence estimates.
The two injections `(i,j) ↦ (i+j,2i)` and `(i,j) ↦ (i+j,j)` place the
quadratic and linear contributions inside double prefix sums.  This is the
discrete form of the no-logarithmic-loss summation in the recorded proof.
-/

open Filter Finset Asymptotics

namespace Conjectures.HajduSarkozy

/-- Backport (added in this port): the injective-map sum comparison of newer Mathlib. -/
theorem sum_le_sum_of_injOn {ι κ : Type*} [DecidableEq κ] {s : Finset ι} {t : Finset κ}
    {f : ι → ℝ} {g : κ → ℝ} (e : ι → κ) (he : Set.InjOn e s) (hest : s.image e ⊆ t)
    (h : ∀ i ∈ s, f i ≤ g (e i)) (hnn : ∀ i ∈ t, i ∉ s.image e → 0 ≤ g i) :
    ∑ i ∈ s, f i ≤ ∑ j ∈ t, g j := by
  calc ∑ i ∈ s, f i ≤ ∑ i ∈ s, g (e i) := Finset.sum_le_sum h
    _ = ∑ j ∈ s.image e, g j := (Finset.sum_image he).symm
    _ ≤ ∑ j ∈ t, g j := Finset.sum_le_sum_of_subset_of_nonneg hest hnn

def triangle (L : ℕ) : Finset (ℕ × ℕ) :=
  (range (L+1) ×ˢ range (L+1)).filter fun p => p.1+p.2 ≤ L

def upperTriangle (L : ℕ) : Finset (ℕ × ℕ) :=
  (triangle L).filter fun p => p.1 ≤ p.2

@[simp] theorem mem_triangle {L : ℕ} {p : ℕ × ℕ} :
    p ∈ triangle L ↔ p.1+p.2 ≤ L := by
  simp only [triangle, mem_filter, mem_product, mem_range]
  omega

@[simp] theorem mem_upperTriangle {L : ℕ} {p : ℕ × ℕ} :
    p ∈ upperTriangle L ↔ p.1+p.2 ≤ L ∧ p.1 ≤ p.2 := by
  simp only [upperTriangle, mem_filter, mem_triangle]

def triangleSum (E : ℕ → ℕ → ℝ) (L : ℕ) : ℝ :=
  ∑ p ∈ triangle L, E p.1 p.2

def upperSum (E : ℕ → ℕ → ℝ) (L : ℕ) : ℝ :=
  ∑ p ∈ upperTriangle L, E p.1 p.2

theorem upper_square_le_doublePrefix (m : ℕ → ℝ) (L : ℕ) :
    (∑ p ∈ upperTriangle L, (m p.1)^2) ≤ doublePrefix (fun n => (m (n/2))^2) L := by
  unfold doublePrefix
  rw [← sum_sigma (range (L+1)) (fun t => range (t+1))
    (fun x : Σ _ : ℕ, ℕ => (m (x.2/2))^2)]
  apply sum_le_sum_of_injOn (fun p : ℕ × ℕ => (⟨p.1+p.2, 2*p.1⟩ : Σ _ : ℕ, ℕ))
  · intro p _ r _ he
    have h₁ := congrArg Sigma.fst he
    have h₂ := congrArg (fun x : Σ _ : ℕ, ℕ => x.2) he
    apply Prod.ext <;> dsimp at h₁ h₂ ⊢ <;> omega
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    obtain ⟨hL, hle⟩ := mem_upperTriangle.mp hp
    exact mem_sigma.mpr ⟨mem_range.mpr (by change p.1+p.2 < L+1; omega),
      mem_range.mpr (by change 2*p.1 < p.1+p.2+1; omega)⟩
  · intro p _
    dsimp
    rw [show 2*p.1/2 = p.1 by omega]
  · intro x _ _
    exact sq_nonneg _

theorem upper_linear_le_doublePrefix (m : ℕ → ℝ) (hm : ∀ n, 0 ≤ m n) (L : ℕ) :
    (∑ p ∈ upperTriangle L, m p.2) ≤ doublePrefix m L := by
  unfold doublePrefix
  rw [← sum_sigma (range (L+1)) (fun t => range (t+1))
    (fun x : Σ _ : ℕ, ℕ => m x.2)]
  apply sum_le_sum_of_injOn (fun p : ℕ × ℕ => (⟨p.1+p.2, p.2⟩ : Σ _ : ℕ, ℕ))
  · intro p _ r _ he
    have h₁ := congrArg Sigma.fst he
    have h₂ := congrArg (fun x : Σ _ : ℕ, ℕ => x.2) he
    apply Prod.ext <;> dsimp at h₁ h₂ ⊢ <;> omega
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    have hL := (mem_upperTriangle.mp hp).1
    exact mem_sigma.mpr ⟨mem_range.mpr (by change p.1+p.2 < L+1; omega),
      mem_range.mpr (by change p.2 < p.1+p.2+1; omega)⟩
  · intro p _
    exact le_rfl
  · intro x _ _
    exact hm _

theorem upperSum_le {E : ℕ → ℕ → ℝ} {m n : ℕ → ℝ}
    (hn : ∀ i, 0 ≤ n i) (hE : ∀ i j, E i j ≤ (m i)^2+n j) (L : ℕ) :
    upperSum E L ≤ doublePrefix (fun i => (m (i/2))^2) L + doublePrefix n L := by
  calc
    upperSum E L ≤ ∑ p ∈ upperTriangle L, ((m p.1)^2 + n p.2) :=
      sum_le_sum fun p _ => hE p.1 p.2
    _ = (∑ p ∈ upperTriangle L, (m p.1)^2) + ∑ p ∈ upperTriangle L, n p.2 := sum_add_distrib
    _ ≤ doublePrefix (fun i => (m (i/2))^2) L + doublePrefix n L :=
      add_le_add (upper_square_le_doublePrefix m L) (upper_linear_le_doublePrefix n hn L)

theorem triangleSum_le_upper {E : ℕ → ℕ → ℝ} (hE : ∀ i j, 0 ≤ E i j) (L : ℕ) :
    triangleSum E L ≤ upperSum E L + upperSum (fun i j => E j i) L := by
  unfold triangleSum
  rw [← sum_filter_add_sum_filter_not (triangle L) (fun p => p.1 ≤ p.2)]
  apply add_le_add le_rfl
  unfold upperSum
  apply sum_le_sum_of_injOn Prod.swap Prod.swap_injective.injOn
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    obtain ⟨htri, hle⟩ := mem_filter.mp hp
    have hsum := mem_triangle.mp htri
    apply mem_upperTriangle.mpr
    dsimp
    constructor <;> omega
  · intro p _
    exact le_rfl
  · intro p _ _
    exact hE _ _

theorem triangleSum_isLittleO {q : ℝ} (hq : 1 < q)
    {E : ℕ → ℕ → ℝ} {m n : ℕ → ℝ}
    (hm0 : ∀ i, 0 ≤ m i) (hn0 : ∀ i, 0 ≤ n i) (hE0 : ∀ i j, 0 ≤ E i j)
    (hE₁ : ∀ i j, E i j ≤ (m i)^2+n j)
    (hE₂ : ∀ i j, E i j ≤ (n j)^2+m i)
    (hm : m =o[atTop] fun i => q^i) (hn : n =o[atTop] fun i => q^i) :
    triangleSum E =o[atTop] fun i => q^i := by
  have hm₂ := doublePrefix_isLittleO hq (half_square_isLittleO hq hm)
  have hn₂ := doublePrefix_isLittleO hq (half_square_isLittleO hq hn)
  have hm₁ := doublePrefix_isLittleO hq hm
  have hn₁ := doublePrefix_isLittleO hq hn
  have hmajor := (hm₂.add hn₁).add (hn₂.add hm₁)
  apply (IsBigO.of_bound 1 ?_).trans_isLittleO hmajor
  filter_upwards [] with L
  have hpos : 0 ≤ triangleSum E L := sum_nonneg fun p _ => hE0 _ _
  rw [one_mul, Real.norm_of_nonneg hpos, Real.norm_of_nonneg (by
    exact add_nonneg
      (add_nonneg (doublePrefix_nonneg (fun _ => sq_nonneg _) L) (doublePrefix_nonneg hn0 L))
      (add_nonneg (doublePrefix_nonneg (fun _ => sq_nonneg _) L) (doublePrefix_nonneg hm0 L)))]
  exact (triangleSum_le_upper hE0 L).trans (add_le_add
    (upperSum_le hn0 hE₁ L) (upperSum_le hm0 (fun i j => hE₂ j i) L))

end Conjectures.HajduSarkozy
end

-- ===== from lean/Conjectures/HajduSarkozyProduct.lean =====
section
/-!
# Hajdu–Sárközy's shifted-power perturbation conjecture

The sparse-factor estimate for actual product sets.  Distinct retained
products are covered by images of the finite bin edge sets.  Small products
cost only the fixed cutoff; all remaining representations are bounded by the
verified triangular incidence sum.
-/

open Classical Filter Finset Asymptotics

namespace Conjectures.HajduSarkozy

noncomputable section

def shiftedPowers (k : ℕ) (c : ℤ) : Set ℕ := {n | ShiftedPower k c n}

def binMass (A : Set ℕ) (ρ : ℝ) (i : ℕ) : ℝ := (geoBin A ρ i).card

def binEdges (k : ℕ) (c : ℤ) (A B : Set ℕ) (i j : ℕ) : Finset (ℕ × ℕ) :=
  (geoBin A (thinRatio c) i ×ˢ geoBin B (thinRatio c) j).filter
    fun p => largeShiftedEdge k c p.1 p.2

def edgeCount (k : ℕ) (c : ℤ) (A B : Set ℕ) (i j : ℕ) : ℝ :=
  (binEdges k c A B i j).card

@[simp] theorem mem_binEdges {k i j : ℕ} {c : ℤ} {A B : Set ℕ} {p : ℕ × ℕ} :
    p ∈ binEdges k c A B i j ↔ p.1 ∈ geoBin A (thinRatio c) i ∧
      p.2 ∈ geoBin B (thinRatio c) j ∧ largeShiftedEdge k c p.1 p.2 := by
  simp only [binEdges, mem_filter, mem_product, and_assoc]

@[simp] theorem largeShiftedEdge_comm (k : ℕ) (c : ℤ) (a b : ℕ) :
    largeShiftedEdge k c a b ↔ largeShiftedEdge k c b a := by
  simp only [largeShiftedEdge, Nat.mul_comm]

theorem edgeCount_comm (k : ℕ) (c : ℤ) (A B : Set ℕ) (i j : ℕ) :
    edgeCount k c A B i j = edgeCount k c B A j i := by
  unfold edgeCount
  congr 1
  apply card_bij (fun p _ => p.swap)
  · intro p hp
    obtain ⟨ha, hb, hP⟩ := mem_binEdges.mp hp
    exact mem_binEdges.mpr ⟨hb, ha, (largeShiftedEdge_comm k c _ _).mp hP⟩
  · intro p _ r _ he
    exact Prod.swap_injective he
  · intro p hp
    obtain ⟨hb, ha, hP⟩ := mem_binEdges.mp hp
    exact ⟨p.swap, mem_binEdges.mpr ⟨ha, hb, (largeShiftedEdge_comm k c _ _).mp hP⟩, rfl⟩

theorem count_below_le (M : ℕ) (X : ℝ) : count {n : ℕ | n < M} X ≤ M := by
  unfold count
  apply Nat.cast_le.mpr
  calc
    (realPrefix {n : ℕ | n < M} X).card ≤ (range M).card := card_le_card (by
      intro n hn
      exact mem_range.mpr (mem_realPrefix.mp hn).2.2)
    _ = M := card_range M

theorem count_threshold_le (S : Set ℕ) (M : ℕ) (X : ℝ) :
    count S X ≤ M + count {n : ℕ | n ∈ S ∧ M ≤ n} X := by
  have hsub : S ⊆ {n : ℕ | n < M} ∪ {n : ℕ | n ∈ S ∧ M ≤ n} := by
    intro n hn
    rcases lt_or_ge n M with h | h
    · exact Or.inl h
    · exact Or.inr ⟨hn, h⟩
  exact (count_mono hsub le_rfl).trans
    ((count_union_le _ _ X).trans (add_le_add (count_below_le M X) le_rfl))

theorem large_product_count_le_triangle {k : ℕ} {c : ℤ} (hc : c ≠ 0)
    (A B : Set ℕ) (hA : Positive A) (hB : Positive B) (L : ℕ) :
    count {n : ℕ | n ∈ productSet A B ∩ shiftedPowers k c ∧ 2*c.natAbs ≤ n}
      ((thinRatio c)^L) ≤ triangleSum (edgeCount k c A B) L := by
  let V (p : ℕ × ℕ) := (binEdges k c A B p.1 p.2).image fun ab => ab.1*ab.2
  have hsub : realPrefix {n : ℕ | n ∈ productSet A B ∩ shiftedPowers k c ∧
      2*c.natAbs ≤ n} ((thinRatio c)^L) ⊆ (triangle L).biUnion V := by
    intro n hn
    obtain ⟨hn0, hnX, ⟨⟨a, ha, b, hb, he⟩, hP⟩, hlarge⟩ := mem_realPrefix.mp hn
    change ShiftedPower k c n at hP
    have ha0 := hA a ha
    have hb0 := hB b hb
    have han : a ≤ n := by rw [← he]; exact Nat.le_mul_of_pos_right a hb0
    have hbn : b ≤ n := by rw [← he, mul_comm]; exact Nat.le_mul_of_pos_right b ha0
    have haX : (a : ℝ) ≤ (thinRatio c)^L := (by exact_mod_cast han : (a : ℝ) ≤ n).trans hnX
    have hbX : (b : ℝ) ≤ (thinRatio c)^L := (by exact_mod_cast hbn : (b : ℝ) ≤ n).trans hnX
    obtain ⟨i, _, hai⟩ := realPrefix_covered_by_bins (thinRatio_gt_one hc)
      (mem_realPrefix.mpr ⟨ha0, haX, ha⟩)
    obtain ⟨j, _, hbj⟩ := realPrefix_covered_by_bins (thinRatio_gt_one hc)
      (mem_realPrefix.mpr ⟨hb0, hbX, hb⟩)
    have habX : (a : ℝ)*b ≤ (thinRatio c)^L := by
      simpa only [← he, Nat.cast_mul] using hnX
    have hij := product_bin_indices (thinRatio_gt_one hc) hai hbj habX
    apply mem_biUnion.mpr
    refine ⟨(i,j), mem_triangle.mpr hij, ?_⟩
    apply mem_image.mpr
    refine ⟨(a,b), mem_binEdges.mpr ⟨hai, hbj, ?_⟩, he⟩
    exact ⟨by simpa only [he] using hP, by simpa only [he] using hlarge⟩
  have h₁ := (card_le_card hsub).trans card_biUnion_le
  have h₂ : ∑ p ∈ triangle L, (V p).card ≤ ∑ p ∈ triangle L, (binEdges k c A B p.1 p.2).card :=
    sum_le_sum fun p _ => card_image_le
  have hh := h₁.trans h₂
  unfold count triangleSum edgeCount
  exact_mod_cast hh

theorem product_grid_isLittleO {k : ℕ} {c : ℤ} (hk : 2 ≤ k) (hc : c ≠ 0)
    {q : ℝ} (hq : 1 < q) (A B : Set ℕ) (hA : Positive A) (hB : Positive B)
    (hm : binMass A (thinRatio c) =o[atTop] fun i => q^i)
    (hn : binMass B (thinRatio c) =o[atTop] fun i => q^i) :
    (fun L : ℕ => count (productSet A B ∩ shiftedPowers k c) ((thinRatio c)^L))
      =o[atTop] fun L => q^L := by
  have htri := triangleSum_isLittleO hq (m := binMass A (thinRatio c))
    (n := binMass B (thinRatio c)) (E := edgeCount k c A B)
    (fun _ => Nat.cast_nonneg _) (fun _ => Nat.cast_nonneg _) (fun _ _ => Nat.cast_nonneg _)
    (fun i j => thin_bin_edge_card_le hk hc A B i j)
    (fun i j => by rw [edgeCount_comm]; exact thin_bin_edge_card_le hk hc B A j i) hm hn
  have hconst : (fun _ : ℕ => (2*c.natAbs : ℝ)) =o[atTop] fun L => q^L := by
    apply isLittleO_const_left.mpr
    exact Or.inr (tendsto_norm_atTop_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt hq))
  apply (IsBigO.of_bound 1 ?_).trans_isLittleO (hconst.add htri)
  filter_upwards [] with L
  have hpos : 0 ≤ triangleSum (edgeCount k c A B) L := sum_nonneg fun _ _ => Nat.cast_nonneg _
  rw [one_mul, Real.norm_of_nonneg (count_nonneg _ _), Real.norm_of_nonneg (by positivity)]
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using
    (count_threshold_le (productSet A B ∩ shiftedPowers k c) (2*c.natAbs) ((thinRatio c)^L)).trans
      (add_le_add le_rfl (large_product_count_le_triangle hc A B hA hB L))

end

end Conjectures.HajduSarkozy
end

-- ===== from lean/Conjectures/HajduSarkozyCommon.lean =====
section
/-!
# Hajdu–Sárközy's shifted-power perturbation conjecture

Two fixed positive multipliers have only linearly many common shifted-power
neighbors along any geometric grid.  This is exactly the logarithmic common
neighbor estimate from the recorded argument, with the logarithm eliminated
by comparing two geometric grids.
-/

open Classical Filter Finset Asymptotics

namespace Conjectures.HajduSarkozy

noncomputable section

def commonLarge (k : ℕ) (c : ℤ) (a a' : ℕ) : Set ℕ :=
  {b | largeShiftedEdge k c a b ∧ largeShiftedEdge k c a' b}

def commonPowers (k : ℕ) (c : ℤ) (a a' : ℕ) : Set ℕ :=
  {b | ShiftedPower k c (a*b) ∧ ShiftedPower k c (a'*b)}

theorem no_common_bin_pair {k a a' b b' j : ℕ} {c : ℤ} {σ : ℝ}
    (hk : 2 ≤ k) (hc : c ≠ 0) (ha : 0 < a) (haa : a < a') (hσ : 1 < σ)
    (hskinny : (c.natAbs : ℝ)*((a' : ℝ)-a)*(σ-1) < a)
    (hb : b ∈ geoBin (commonLarge k c a a') σ j)
    (hb' : b' ∈ geoBin (commonLarge k c a a') σ j) (hbb : b < b') : False := by
  obtain ⟨hb0, ⟨h11, h21⟩, _⟩ := mem_geoBin.mp hb
  obtain ⟨_, ⟨h12, h22⟩, _⟩ := mem_geoBin.mp hb'
  have hd : (0 : ℝ) < (c.natAbs : ℝ)*((a' : ℝ)-a) := by
    apply mul_pos
    · exact_mod_cast natAbs_pos hc
    · exact sub_pos.mpr (by exact_mod_cast haa)
  have hwidth := bin_difference_lt hσ hb hb'
  have hthinR : (c.natAbs : ℝ)*((a' : ℝ)-a)*((b' : ℝ)-b) < (a : ℝ)*b := by
    calc
      (c.natAbs : ℝ)*((a' : ℝ)-a)*((b' : ℝ)-b) <
        ((c.natAbs : ℝ)*((a' : ℝ)-a))*((σ-1)*(b : ℝ)) := mul_lt_mul_of_pos_left hwidth hd
      _ = ((c.natAbs : ℝ)*((a' : ℝ)-a)*(σ-1))*(b : ℝ) := by ring
      _ < (a : ℝ)*b := mul_lt_mul_of_pos_right hskinny (by exact_mod_cast hb0)
  have hthin : c.natAbs*(a'-a)*(b'-b) < a*b := by
    have hh : (c.natAbs : ℝ)*((a'-a : ℕ) : ℝ)*((b'-b : ℕ) : ℝ) < (a : ℝ)*b := by
      simpa only [Nat.cast_sub haa.le, Nat.cast_sub hbb.le] using hthinR
    exact_mod_cast hh
  exact no_thin_four_cycle hk hc ha hb0 haa hbb h11.2 hthin h11.1 h12.1 h21.1 h22.1

theorem common_bin_card_le_one {k a a' : ℕ} {c : ℤ} {σ : ℝ}
    (hk : 2 ≤ k) (hc : c ≠ 0) (ha : 0 < a) (haa : a < a') (hσ : 1 < σ)
    (hskinny : (c.natAbs : ℝ)*((a' : ℝ)-a)*(σ-1) < a) (j : ℕ) :
    (geoBin (commonLarge k c a a') σ j).card ≤ 1 := by
  apply card_le_one.mpr
  intro b hb b' hb'
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact no_common_bin_pair hk hc ha haa hσ hskinny hb hb' h
  · exact no_common_bin_pair hk hc ha haa hσ hskinny hb' hb h

theorem exists_common_ratio {a a' : ℕ} {c : ℤ}
    (hc : c ≠ 0) (ha : 0 < a) (haa : a < a') :
    ∃ σ : ℝ, 1 < σ ∧ (c.natAbs : ℝ)*((a' : ℝ)-a)*(σ-1) < a := by
  let D : ℝ := (c.natAbs : ℝ)*((a' : ℝ)-a)
  have hD : 0 < D := mul_pos (by exact_mod_cast natAbs_pos hc)
    (sub_pos.mpr (by exact_mod_cast haa))
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  refine ⟨1+(a : ℝ)/(2*D), lt_add_of_pos_right _ (by positivity), ?_⟩
  change D*(1+(a : ℝ)/(2*D)-1) < (a : ℝ)
  have he : D*(1+(a : ℝ)/(2*D)-1) = (a : ℝ)/2 := by field_simp; ring
  rw [he]
  linarith

theorem commonLarge_grid_bound {k a a' : ℕ} {c : ℤ} {ρ : ℝ}
    (hk : 2 ≤ k) (hc : c ≠ 0) (ha : 0 < a) (haa : a < a') (hρ : 1 < ρ) :
    ∃ K : ℕ, ∀ L : ℕ, count (commonLarge k c a a') (ρ^L) ≤ (K : ℝ)*L+1 := by
  obtain ⟨σ, hσ, hskinny⟩ := exists_common_ratio hc ha haa
  obtain ⟨K, hK⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hσ).eventually
    (eventually_ge_atTop ρ)).exists
  refine ⟨K, fun L => ?_⟩
  have hpow : ρ^L ≤ σ^(K*L) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by linarith) hK L
  calc
    count (commonLarge k c a a') (ρ^L) ≤ count (commonLarge k c a a') (σ^(K*L)) :=
      count_mono (by intro n hn; exact hn) hpow
    _ ≤ ∑ j ∈ range (K*L+1), ((geoBin (commonLarge k c a a') σ j).card : ℝ) :=
      count_le_sum_bin_cards hσ (K*L)
    _ ≤ ∑ j ∈ range (K*L+1), (1 : ℝ) := sum_le_sum fun j _ => by
      exact_mod_cast common_bin_card_le_one hk hc ha haa hσ hskinny j
    _ = (K : ℝ)*L+1 := by simp

theorem commonPowers_grid_bound {k a a' : ℕ} {c : ℤ} {ρ : ℝ}
    (hk : 2 ≤ k) (hc : c ≠ 0) (ha : 0 < a) (haa : a < a') (hρ : 1 < ρ) :
    ∃ K : ℕ, ∀ L : ℕ, count (commonPowers k c a a') (ρ^L) ≤
      (2*c.natAbs : ℝ) + (K : ℝ)*L+1 := by
  obtain ⟨K, hK⟩ := commonLarge_grid_bound hk hc ha haa hρ
  have hsub : {b : ℕ | b ∈ commonPowers k c a a' ∧ 2*c.natAbs ≤ b} ⊆ commonLarge k c a a' := by
    intro b hb
    exact ⟨⟨hb.1.1, hb.2.trans (Nat.le_mul_of_pos_left b ha)⟩,
      ⟨hb.1.2, hb.2.trans (Nat.le_mul_of_pos_left b (ha.trans haa))⟩⟩
  refine ⟨K, fun L => ?_⟩
  have hh := (count_threshold_le (commonPowers k c a a') (2*c.natAbs) (ρ^L)).trans
    (add_le_add le_rfl ((count_mono hsub le_rfl).trans (hK L)))
  simpa only [Nat.cast_mul, Nat.cast_ofNat, add_assoc] using hh

end

end Conjectures.HajduSarkozy
end

-- ===== from lean/Conjectures/HajduSarkozyFactors.lean =====
section
/-!
# Hajdu–Sárközy's shifted-power perturbation conjecture

An approximate product decomposition forces both factors to be sparse.
The two multiplication maps are proved injective on actual finite prefixes;
their exceptional images are counted in the actual missing-power set.
-/

open Classical Filter Finset Asymptotics

namespace Conjectures.HajduSarkozy

noncomputable section

def rootRatio (k : ℕ) (ρ : ℝ) : ℝ := ρ^(1/(k : ℝ))

theorem rootRatio_gt_one {k : ℕ} {ρ : ℝ} (hk : 0 < k) (hρ : 1 < ρ) :
    1 < rootRatio k ρ := Real.one_lt_rpow hρ (by positivity)

theorem rootRatio_pow {k : ℕ} {ρ : ℝ} (hk : 0 < k) (hρ : 0 ≤ ρ) :
    (rootRatio k ρ)^k = ρ := by
  unfold rootRatio
  rw [one_div]
  exact Real.rpow_inv_natCast_pow hρ hk.ne'

theorem sparse_scaled_grid {k : ℕ} {S : Set ℕ} {ρ t : ℝ}
    (hS : Sparse k S) (hρ : 1 < ρ) (ht : 0 < t) :
    (fun L : ℕ => count S (t*ρ^L)) =o[atTop] fun L => (rootRatio k ρ)^L := by
  have hgrid : Tendsto (fun L : ℕ => t*ρ^L) atTop atTop :=
    Tendsto.const_mul_atTop ht (tendsto_pow_atTop_atTop_of_one_lt hρ)
  have hcomp := hS.comp_tendsto hgrid
  have he (L : ℕ) : (t*ρ^L)^(1/(k : ℝ)) = t^(1/(k : ℝ))*(rootRatio k ρ)^L := by
    rw [Real.mul_rpow ht.le (pow_nonneg (by linarith) L)]
    rw [← Real.rpow_pow_comm (by linarith : 0 ≤ ρ)]
    rfl
  have hb : (fun L : ℕ => (t*ρ^L)^(1/(k : ℝ))) =O[atTop] fun L => (rootRatio k ρ)^L := by
    simp_rw [he]
    exact (isBigO_refl (fun L : ℕ => (rootRatio k ρ)^L) atTop).const_mul_left (t^(1/(k : ℝ)))
  exact hcomp.trans_isBigO hb

theorem bad_multiplier_card_le {k u v : ℕ} {c : ℤ} {A B : Set ℕ} {X : ℝ}
    (huA : u ∈ A) (hu0 : 0 < u) (huv : u ≤ v) :
    ((realPrefix B X).filter fun b => u*b ∉ shiftedPowers k c).card ≤
      (realPrefix (productSet A B \ shiftedPowers k c) ((v : ℝ)*X)).card := by
  apply card_le_card_of_injOn (fun b => u*b)
  · intro b hb
    obtain ⟨hbX, hbad⟩ := mem_filter.mp hb
    obtain ⟨hb0, hbX, hbB⟩ := mem_realPrefix.mp hbX
    apply mem_realPrefix.mpr
    refine ⟨Nat.mul_pos hu0 hb0, ?_, ⟨⟨u, huA, b, hbB, rfl⟩, hbad⟩⟩
    rw [Nat.cast_mul]
    exact mul_le_mul (by exact_mod_cast huv) hbX (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · intro b _ b' _ he
    exact Nat.eq_of_mul_eq_mul_left hu0 he

theorem factor_count_bound {k a a' : ℕ} {c : ℤ} {A B : Set ℕ}
    (haA : a ∈ A) (ha'A : a' ∈ A) (ha0 : 0 < a) (haa : a < a') (X : ℝ) :
    count B X ≤ 2*count (productSet A B \ shiftedPowers k c) ((a' : ℝ)*X) +
      count (commonPowers k c a a') X := by
  let S := realPrefix B X
  let U := S.filter fun b => a*b ∉ shiftedPowers k c
  let V := S.filter fun b => a'*b ∉ shiftedPowers k c
  let W := realPrefix (commonPowers k c a a') X
  let T := realPrefix (productSet A B \ shiftedPowers k c) ((a' : ℝ)*X)
  have hsub : S ⊆ (U ∪ V) ∪ W := by
    intro b hb
    by_cases h₁ : a*b ∈ shiftedPowers k c
    · by_cases h₂ : a'*b ∈ shiftedPowers k c
      · apply mem_union.mpr
        right
        obtain ⟨hb0, hbX, _⟩ := mem_realPrefix.mp hb
        exact mem_realPrefix.mpr ⟨hb0, hbX, h₁, h₂⟩
      · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (mem_filter.mpr ⟨hb, h₂⟩))))
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_filter.mpr ⟨hb, h₁⟩))))
  have hU : U.card ≤ T.card := bad_multiplier_card_le haA ha0 haa.le
  have hV : V.card ≤ T.card := bad_multiplier_card_le ha'A (ha0.trans haa) le_rfl
  have h₁ := card_le_card hsub
  have h₂ := card_union_le (U ∪ V) W
  have h₃ := card_union_le U V
  have hh : S.card ≤ 2*T.card+W.card := by omega
  unfold count
  exact_mod_cast hh

theorem factor_grid_isLittleO {k : ℕ} {c : ℤ} {ρ : ℝ}
    (hk : 2 ≤ k) (hc : c ≠ 0) (hρ : 1 < ρ) (A B : Set ℕ)
    (hA : Positive A) (hA₂ : A.Nontrivial)
    (herror : Sparse k (productSet A B \ shiftedPowers k c)) :
    (fun L : ℕ => count B (ρ^L)) =o[atTop] fun L => (rootRatio k ρ)^L := by
  have hex : ∃ a ∈ A, ∃ a' ∈ A, a < a' := by
    obtain ⟨a, ha, a', ha', hne⟩ := hA₂
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨a, ha, a', ha', h⟩
    · exact ⟨a', ha', a, ha, h⟩
  obtain ⟨a, ha, a', ha', haa⟩ := hex
  have ha0 := hA a ha
  have hq := rootRatio_gt_one (show 0 < k by omega) hρ
  have hE := sparse_scaled_grid (t := (a' : ℝ)) herror hρ (by exact_mod_cast hA a' ha')
  have hE₂ := hE.const_mul_left 2
  obtain ⟨K, hK⟩ := commonPowers_grid_bound hk hc ha0 haa hρ
  have hconst (C : ℝ) : (fun _ : ℕ => C) =o[atTop] fun L => (rootRatio k ρ)^L := by
    apply isLittleO_const_left.mpr
    exact Or.inr (tendsto_norm_atTop_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt hq))
  have hlinear := (isLittleO_coe_const_pow_of_one_lt (R := ℝ) hq).const_mul_left (K : ℝ)
  have hcommon := ((hconst (2*c.natAbs)).add hlinear).add (hconst 1)
  have hbound := hE₂.add hcommon
  apply (IsBigO.of_bound 1 ?_).trans_isLittleO hbound
  filter_upwards [] with L
  rw [one_mul, Real.norm_of_nonneg (count_nonneg _ _), Real.norm_of_nonneg (by
    have hcount := count_nonneg (productSet A B \ shiftedPowers k c) ((a' : ℝ)*ρ^L)
    positivity)]
  exact (factor_count_bound ha ha' ha0 haa (ρ^L)).trans (add_le_add le_rfl (hK L))

theorem factor_binMass_isLittleO {k : ℕ} {c : ℤ} {ρ : ℝ}
    (hk : 2 ≤ k) (hc : c ≠ 0) (hρ : 1 < ρ) (A B : Set ℕ)
    (hA : Positive A) (hA₂ : A.Nontrivial)
    (herror : Sparse k (productSet A B \ shiftedPowers k c)) :
    binMass B ρ =o[atTop] fun L => (rootRatio k ρ)^L := by
  have hq := rootRatio_gt_one (show 0 < k by omega) hρ
  have hh := shift_isLittleO hq (factor_grid_isLittleO hk hc hρ A B hA hA₂ herror)
  apply (IsBigO.of_bound 1 ?_).trans_isLittleO hh
  filter_upwards [] with L
  rw [one_mul, Real.norm_of_nonneg (by exact Nat.cast_nonneg _ : 0 ≤ binMass B ρ L),
    Real.norm_of_nonneg (count_nonneg B (ρ^(L+1)))]
  exact geoBin_card_le B ρ L

theorem productSet_comm (A B : Set ℕ) : productSet A B = productSet B A := by
  ext n
  constructor
  · rintro ⟨a, ha, b, hb, he⟩
    exact ⟨b, hb, a, ha, by simpa only [Nat.mul_comm] using he⟩
  · rintro ⟨b, hb, a, ha, he⟩
    exact ⟨a, ha, b, hb, by simpa only [Nat.mul_comm] using he⟩

end

end Conjectures.HajduSarkozy
end

-- ===== from lean/Conjectures/HajduSarkozyDensity.lean =====
section
/-!
# Hajdu–Sárközy's shifted-power perturbation conjecture

A positive-density lower bound at the natural power scale.  The proof uses
the actual distinct values `m^k+c`, for all roots from `|c|+1` through the
integer part of half the scale.  It is enough for the final contradiction
and does not assume an asymptotic formula for a counting function.
-/

open Classical Filter Finset Asymptotics

namespace Conjectures.HajduSarkozy

noncomputable section

def rootValue (k : ℕ) (c : ℤ) (m : ℕ) : ℕ := ((m : ℤ)^k+c).toNat

theorem root_expression_pos {k m : ℕ} {c : ℤ} (hk : 0 < k) (hm : c.natAbs+1 ≤ m) :
    (0 : ℤ) < (m : ℤ)^k+c := by
  have hmZ : (c.natAbs : ℤ)+1 ≤ (m : ℤ) := by exact_mod_cast hm
  have hm1 : (1 : ℤ) ≤ (m : ℤ) := by omega
  have hp : (m : ℤ) ≤ (m : ℤ)^k := by
    simpa only [pow_one] using pow_le_pow_right₀ hm1 (show 1 ≤ k from hk)
  have hcLow : -(c.natAbs : ℤ) ≤ c := by simpa using neg_abs_le c
  omega

theorem rootValue_eq {k m : ℕ} {c : ℤ} (hk : 0 < k) (hm : c.natAbs+1 ≤ m) :
    (rootValue k c m : ℤ) = (m : ℤ)^k+c :=
  Int.toNat_of_nonneg (root_expression_pos hk hm).le

theorem rootValue_pos {k m : ℕ} {c : ℤ} (hk : 0 < k) (hm : c.natAbs+1 ≤ m) :
    0 < rootValue k c m := by
  have hh : (0 : ℤ) < (rootValue k c m : ℤ) := by
    rw [rootValue_eq hk hm]
    exact root_expression_pos hk hm
  exact_mod_cast hh

theorem rootValue_mem {k m : ℕ} {c : ℤ} (hk : 0 < k) (hm : c.natAbs+1 ≤ m) :
    rootValue k c m ∈ shiftedPowers k c :=
  ⟨rootValue_pos hk hm, m, by omega, rootValue_eq hk hm⟩

theorem rootValue_injective_on_tail {k : ℕ} {c : ℤ} (hk : 0 < k) :
    Set.InjOn (rootValue k c) {m : ℕ | c.natAbs+1 ≤ m} := by
  intro m hm n hn he
  have heZ := congrArg (fun x : ℕ => (x : ℤ)) he
  rw [rootValue_eq hk hm, rootValue_eq hk hn] at heZ
  have hp : (m : ℤ)^k = (n : ℤ)^k := by linarith
  exact Nat.pow_left_injective hk.ne' (by exact_mod_cast hp)

theorem shiftedPowers_grid_lower {k : ℕ} {c : ℤ} {q ρ : ℝ}
    (hk : 0 < k) (_hq : 0 < q) (hρ : 0 ≤ ρ) (hqk : q^k = ρ)
    (L : ℕ) (hlarge : (2*c.natAbs : ℝ) ≤ ρ^L) :
    q^L/2-((c.natAbs : ℝ)+1) ≤ count (shiftedPowers k c) (ρ^L) := by
  let S := Icc (c.natAbs+1) ⌊q^L/2⌋₊
  have hinj : Set.InjOn (rootValue k c) S := by
    intro m hm n hn he
    exact rootValue_injective_on_tail hk (mem_Icc.mp hm).1 (mem_Icc.mp hn).1 he
  have hsub : S.image (rootValue k c) ⊆ realPrefix (shiftedPowers k c) (ρ^L) := by
    intro n hn
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hn
    obtain ⟨hml, hmu⟩ := mem_Icc.mp hm
    have hmpos : 0 < m := by omega
    have hmuR : (m : ℝ) ≤ q^L/2 := (Nat.le_floor_iff' hmpos.ne').mp hmu
    have htwo : (2 : ℝ) ≤ (2 : ℝ)^k := by
      simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 1 ≤ k from hk)
    have hp : (m : ℝ)^k ≤ ρ^L/2 := by
      calc
        (m : ℝ)^k ≤ (q^L/2)^k := pow_le_pow_left₀ (Nat.cast_nonneg _) hmuR k
        _ = ρ^L/(2 : ℝ)^k := by
          rw [div_pow, ← pow_mul, Nat.mul_comm L k, pow_mul, hqk]
        _ ≤ ρ^L/2 := div_le_div_of_nonneg_left (pow_nonneg hρ _) (by norm_num) htwo
    have heR : (rootValue k c m : ℝ) = (m : ℝ)^k+(c : ℝ) := by
      exact_mod_cast rootValue_eq hk hml
    have hcUpper : (c : ℝ) ≤ (c.natAbs : ℝ) := by
      have hh : c ≤ (c.natAbs : ℤ) := le_trans (le_abs_self c) (by simp)
      have hhR : (c : ℝ) ≤ ((c.natAbs : ℤ) : ℝ) := Int.cast_le.mpr hh
      simpa only [Int.cast_natCast] using hhR
    exact mem_realPrefix.mpr ⟨rootValue_pos hk hml, by linarith, rootValue_mem hk hml⟩
  have hcard : (S.card : ℝ) ≤ count (shiftedPowers k c) (ρ^L) := by
    have hh := card_le_card hsub
    rw [card_image_of_injOn hinj] at hh
    unfold count
    exact_mod_cast hh
  have hfloor : (⌊q^L/2⌋₊ : ℝ) ≤ (S.card : ℝ)+(c.natAbs : ℝ) := by
    have hh : ⌊q^L/2⌋₊ ≤ S.card+c.natAbs := by
      dsimp [S]
      rw [Nat.card_Icc]
      omega
    exact_mod_cast hh
  have hround := Nat.lt_floor_add_one (q^L/2)
  linarith

theorem shiftedPowers_not_grid_isLittleO {k : ℕ} {c : ℤ} {q ρ : ℝ}
    (hk : 0 < k) (hq : 1 < q) (hρ : 1 < ρ) (hqk : q^k = ρ) :
    ¬ ((fun L : ℕ => count (shiftedPowers k c) (ρ^L)) =o[atTop] fun L => q^L) := by
  intro h
  have hsmall := h.bound (by norm_num : (0 : ℝ) < 1/4)
  have hlarge := (tendsto_pow_atTop_atTop_of_one_lt hρ).eventually
    (eventually_ge_atTop (2*(c.natAbs : ℝ)))
  have hgrowth := (tendsto_pow_atTop_atTop_of_one_lt hq).eventually
    (eventually_gt_atTop (4*((c.natAbs : ℝ)+1)))
  obtain ⟨L, hsmall, hlarge, hgrowth⟩ := (hsmall.and (hlarge.and hgrowth)).exists
  rw [Real.norm_of_nonneg (count_nonneg _ _),
    Real.norm_of_nonneg (pow_nonneg (by linarith : 0 ≤ q) L)] at hsmall
  have hlower := shiftedPowers_grid_lower hk (by linarith) (by linarith) hqk L hlarge
  linarith

end

end Conjectures.HajduSarkozy
end

-- ===== from lean/Conjectures/HajduSarkozy.lean =====
section
/-!
# Hajdu–Sárközy's multiplicative perturbation conjecture

Full scope of `results/hajdu-sarkozy-shifted-power-perturbations/PROOF.md`:
every exponent `k ≥ 2`, every nonzero integral shift, every perturbation with
`o(X^(1/k))` symmetric-difference count, and every finite modification.

The original conjecture is L. Hajdu and A. Sárközy, *On multiplicative
decompositions of polynomial sequences, III*, Conjecture 1.2, with total
m-primitivity as in Definition 1.6.  Its root range includes zero; the last
theorem explicitly accounts for the resulting extra value `1`.

The proof follows the existing repository argument: its exact determinant
gap, geometric bins, sparse-factor counting, and error-map injections.  The
weaker elementary incidence bound is enough after a double-prefix summation.
The recorded argument is by Cinna Davis, repository commit
`83c325ae559864ec0b5e916d90a342b50a81de7f` (24 November 2026).
Prior graph and geometric-bin methods, including C. H. Yip's general-shift
result for `k ≥ 3` (arXiv:2501.16620), are credited by that entry.  The source's
bounded priority search is not treated as a guarantee of priority.
-/

open Classical Filter Asymptotics
open scoped symmDiff

namespace Conjectures.HajduSarkozy

theorem no_product_of_sparse_error {k : ℕ} {c : ℤ}
    (hk : 2 ≤ k) (hc : c ≠ 0) (R : Set ℕ)
    (herror : Sparse k (R ∆ shiftedPowers k c)) : ¬ HasNontrivialProduct R := by
  rintro ⟨A, B, hA, hB, hA₂, hB₂, rfl⟩
  let ρ := thinRatio c
  let q := rootRatio k ρ
  have hk0 : 0 < k := by omega
  have hρ : 1 < ρ := thinRatio_gt_one hc
  have hq : 1 < q := rootRatio_gt_one hk0 hρ
  have hmissing : Sparse k (productSet A B \ shiftedPowers k c) :=
    sparse_mono (fun _ hn => Or.inl hn) herror
  have hmissingSwap : Sparse k (productSet B A \ shiftedPowers k c) := by
    rw [productSet_comm B A]
    exact hmissing
  have hm := factor_binMass_isLittleO hk hc hρ B A hB hB₂ hmissingSwap
  have hn := factor_binMass_isLittleO hk hc hρ A B hA hA₂ hmissing
  have hretained := product_grid_isLittleO hk hc hq A B hA hB hm hn
  have hremoved : Sparse k (shiftedPowers k c \ productSet A B) :=
    sparse_mono (fun _ hn => Or.inr hn) herror
  have hremovedGrid : (fun L : ℕ => count (shiftedPowers k c \ productSet A B) (ρ^L))
      =o[atTop] fun L => q^L := by
    simpa only [one_mul] using sparse_scaled_grid (t := 1) hremoved hρ zero_lt_one
  have hsum := hretained.add hremovedGrid
  have hP : (fun L : ℕ => count (shiftedPowers k c) (ρ^L)) =o[atTop] fun L => q^L := by
    apply (IsBigO.of_bound 1 ?_).trans_isLittleO hsum
    filter_upwards [] with L
    rw [one_mul, Real.norm_of_nonneg (count_nonneg _ _),
      Real.norm_of_nonneg (add_nonneg (count_nonneg _ _) (count_nonneg _ _))]
    simpa only [Set.inter_comm] using count_split_le (shiftedPowers k c) (productSet A B) (ρ^L)
  exact shiftedPowers_not_grid_isLittleO hk0 hq hρ (rootRatio_pow hk0 (by linarith)) hP

/-- The full general-shift theorem, including every finite modification of the perturbation. -/
theorem shiftedPowerPerturbations {k : ℕ} {c : ℤ}
    (hk : 2 ≤ k) (hc : c ≠ 0) (R : Set ℕ)
    (herror : Sparse k (R ∆ shiftedPowers k c)) : TotallyMPrimitive R := by
  intro T _ hfinite
  have herrorT := sparse_symmDiff_trans (sparse_finite (by omega : 0 < k) hfinite) herror
  exact no_product_of_sparse_error hk hc T herrorT

/-- The original root convention: all nonnegative integer roots, including zero. -/
def originalPowers (k : ℕ) : Set ℕ := {n | ∃ m : ℕ, n = m^k+1}

theorem shiftedPowers_one_subset_original (k : ℕ) : shiftedPowers k 1 ⊆ originalPowers k := by
  intro n hn
  obtain ⟨_, m, _, he⟩ := hn
  exact ⟨m, by exact_mod_cast he⟩

theorem original_mem_shifted_or_one {k n : ℕ} (hk : 0 < k) (hn : n ∈ originalPowers k) :
    n ∈ shiftedPowers k 1 ∨ n = 1 := by
  obtain ⟨m, he⟩ := hn
  by_cases hm : m = 0
  · right
    simpa only [hm, zero_pow hk.ne', zero_add] using he
  · left
    refine ⟨by omega, m, Nat.pos_of_ne_zero hm, ?_⟩
    exact_mod_cast he

theorem original_shifted_finite_difference {k : ℕ} (hk : 0 < k) :
    (originalPowers k ∆ shiftedPowers k 1).Finite := by
  apply (Set.finite_singleton 1).subset
  intro n hn
  rcases hn with ⟨ho, hs⟩ | ⟨hs, ho⟩
  · rcases original_mem_shifted_or_one hk ho with hp | he
    · exact False.elim (hs hp)
    · exact he
  · exact False.elim (ho (shiftedPowers_one_subset_original k hs))

/-- Hajdu and Sárközy's original Conjecture 1.2, including `k = 2`. -/
theorem hajdu_sarkozy_conjecture (k : ℕ) (hk : 2 ≤ k) (R : Set ℕ)
    (_hR : Positive R) (herror : Sparse k (R ∆ originalPowers k)) : TotallyMPrimitive R := by
  have hk0 : 0 < k := by omega
  have htransfer := sparse_symmDiff_trans herror
    (sparse_finite hk0 (original_shifted_finite_difference hk0))
  exact shiftedPowerPerturbations hk (by norm_num) R htransfer

end Conjectures.HajduSarkozy
end

open Prove2MeShiftedPowerPerturbations

open scoped BigOperators


/-! ## Bridge to the Prove2Me statement (new in this port) -/

theorem hs_bridge_sparse (k : ℕ) (E : Set ℕ)
    (h : Filter.Tendsto (fun N : ℕ => (Prove2MeShiftedPowerPerturbations.countThrough E N : ℝ) /
      (N : ℝ) ^ (1 / (k : ℝ))) Filter.atTop (nhds 0)) :
    Conjectures.HajduSarkozy.Sparse k E := by
  classical
  unfold Conjectures.HajduSarkozy.Sparse
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hev := h.eventually (gt_mem_nhds hε)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N0, hN0⟩ := hev
  rw [Filter.eventually_atTop]
  refine ⟨max (N0 : ℝ) 1, fun X hX => ?_⟩
  have hX1 : (1 : ℝ) ≤ X := le_trans (le_max_right _ _) hX
  have hX0 : (0 : ℝ) ≤ X := by linarith
  have hNN0 : N0 ≤ ⌊X⌋₊ := Nat.le_floor (le_trans (le_max_left _ _) hX)
  have hN1 : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by simpa using hX1)
  have hNX : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le hX0
  have hpos : 0 < (⌊X⌋₊ : ℝ) ^ (1 / (k : ℝ)) :=
    Real.rpow_pos_of_pos (by exact_mod_cast hN1) _
  have hlt := hN0 ⌊X⌋₊ hNN0
  rw [div_lt_iff₀ hpos] at hlt
  have hcount : Conjectures.HajduSarkozy.count E X =
      (Prove2MeShiftedPowerPerturbations.countThrough E ⌊X⌋₊ : ℝ) := by
    simp only [Conjectures.HajduSarkozy.count, Conjectures.HajduSarkozy.realPrefix,
      Conjectures.HajduSarkozy.positivePrefix, Prove2MeShiftedPowerPerturbations.countThrough]

  rw [Real.norm_of_nonneg (by rw [hcount]; positivity),
    Real.norm_of_nonneg (Real.rpow_nonneg hX0 _), hcount]
  calc _ ≤ ε * (⌊X⌋₊ : ℝ) ^ (1 / (k : ℝ)) := hlt.le
    _ ≤ ε * X ^ (1 / (k : ℝ)) := by
      gcongr

theorem solution (k : ℕ) (hk : 2 ≤ k) (c : ℤ) (hc : c ≠ 0) (R : Set ℕ)
    (hR : Positive R)
    (sparse : Filter.Tendsto
      (fun N : ℕ => (countThrough ((R \ shiftedPowers k c) ∪ (shiftedPowers k c \ R)) N : ℝ) /
        (N : ℝ) ^ (1 / (k : ℝ))) Filter.atTop (nhds 0)) :
    TotallyPrimitive R := by
  have hsp : Conjectures.HajduSarkozy.Sparse k
      (symmDiff R (Conjectures.HajduSarkozy.shiftedPowers k c)) :=
    hs_bridge_sparse k _ sparse
  have htp := Conjectures.HajduSarkozy.shiftedPowerPerturbations hk hc R hsp
  rintro T hT hfin ⟨A, B, hA, hB, ⟨a, ha, a', ha', haa⟩, ⟨b, hb, b', hb', hbb⟩, hTeq⟩
  have hfin' : (symmDiff T R).Finite := by
    rw [symmDiff_comm]
    exact hfin
  apply htp T (fun n hn => hT hn) hfin'
  refine ⟨A, B, fun n hn => hA hn, fun n hn => hB hn, ⟨a, ha, a', ha', haa⟩,
    ⟨b, hb, b', hb', hbb⟩, ?_⟩
  rw [hTeq]
  ext m
  simp only [Set.mem_setOf_eq, Conjectures.HajduSarkozy.productSet]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨x, hx, y, hy, rfl⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨x, hx, y, hy, rfl⟩
