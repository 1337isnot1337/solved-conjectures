import Conjectures.JohnsonNearlySidonBlocks.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination

/-!
# The exact interval identity

For coarse points `y(i, x) = W 3^i + P_i x` (`i < q`, `0 ≤ x < m`) and digit sets
`E_{i,x} ⊆ [0, L-1]`, put `A = ⋃ (L y(i,x) + E_{i,x})`. Under the covering hypotheses
(modular cover for distinct colours, Bézout coefficients for the carries, special digits at the
ends of the progressions) we prove
`rA - sA = ⋃_{d ∈ rB - sB} [L d - s(L-1), L d + r(L-1)]`.
-/

namespace JohnsonNearlySidonBlocks

open Finset

/-- Coarse points `y(i, x) = W 3^i + P_i x`. -/
def ypt (W : ℤ) (P : ℕ → ℤ) (i : ℕ) (x : ℤ) : ℤ := W * 3 ^ i + P i * x

/-- The index set `[0, q) × [0, m)` of coarse points. -/
def idx (q : ℕ) (m : ℤ) : Finset (ℕ × ℤ) := range q ×ˢ Ico 0 m

/-- The coarse set `B`. -/
def coarseSet (q : ℕ) (m W : ℤ) (P : ℕ → ℤ) : Finset ℤ :=
  (idx q m).image fun ix => ypt W P ix.1 ix.2

/-- The set `A = ⋃_{(i,x)} (L y(i,x) + E_{i,x})`. -/
def bigSet (q : ℕ) (m W : ℤ) (P : ℕ → ℤ) (L : ℤ) (E : ℕ → ℤ → Finset ℤ) : Finset ℤ :=
  (idx q m).biUnion fun ix => (E ix.1 ix.2).image fun e => L * ypt W P ix.1 ix.2 + e

/-- A coarse index is special if it is within `R` of an end of the progression. -/
def IsSpecial (m R x : ℤ) : Prop := x < R ∨ m - R ≤ x

lemma signed_sum_bounds {h r s : ℕ} (hrs : r + s = h) (M : ℤ) (w : Fin h → ℤ)
    (hw : ∀ k, 0 ≤ w k ∧ w k ≤ M) :
    -((s : ℤ) * M) ≤ ∑ k, sgn r k * w k ∧ ∑ k, sgn r k * w k ≤ r * M := by
  subst hrs
  rw [sum_sgn_split]
  have h1 : ∑ i : Fin r, w (Fin.castAdd s i) ≤ r * M := by
    have := sum_le_card_nsmul (univ : Finset (Fin r)) (fun i => w (Fin.castAdd s i)) M
      (fun i _ => (hw _).2)
    simpa using this
  have h2 : ∑ i : Fin s, w (Fin.natAdd r i) ≤ s * M := by
    have := sum_le_card_nsmul (univ : Finset (Fin s)) (fun i => w (Fin.natAdd r i)) M
      (fun i _ => (hw _).2)
    simpa using this
  have h3 : 0 ≤ ∑ i : Fin r, w (Fin.castAdd s i) := sum_nonneg fun i _ => (hw _).1
  have h4 : 0 ≤ ∑ i : Fin s, w (Fin.natAdd r i) := sum_nonneg fun i _ => (hw _).1
  constructor <;> linarith

/-- Changing two indices of the same colour while keeping their signed total, so that the
first becomes an endpoint `0` or `m - 1`. -/
lemma modify_pair (m x x' ε ε' : ℤ) (hε : ε = 1 ∨ ε = -1) (hε' : ε' = 1 ∨ ε' = -1)
    (hx : 0 ≤ x ∧ x < m) (hx' : 0 ≤ x' ∧ x' < m) :
    ∃ a a' : ℤ, ε * a + ε' * a' = ε * x + ε' * x' ∧ 0 ≤ a ∧ a < m ∧ 0 ≤ a' ∧ a' < m ∧
      (a = 0 ∨ a = m - 1) := by
  rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl
  · by_cases hc : x + x' ≤ m - 1
    · exact ⟨0, x + x', by ring, by omega⟩
    · exact ⟨m - 1, x + x' - (m - 1), by ring, by omega⟩
  · by_cases hc : x' ≤ x
    · exact ⟨m - 1, m - 1 - (x - x'), by ring, by omega⟩
    · exact ⟨0, x' - x, by ring, by omega⟩
  · by_cases hc : x' ≤ x
    · exact ⟨m - 1, m - 1 - (x - x'), by ring, by omega⟩
    · exact ⟨0, x' - x, by ring, by omega⟩
  · by_cases hc : x + x' ≤ m - 1
    · exact ⟨0, x + x', by ring, by omega⟩
    · exact ⟨m - 1, x + x' - (m - 1), by ring, by omega⟩

section

variable {h r s q : ℕ} {m W R L : ℤ} {P : ℕ → ℤ} {Cs : ℕ → Finset ℤ} {G S : Finset ℤ}
  {E : ℕ → ℤ → Finset ℤ}

lemma mem_big_of (hrs : r + s = h) (ι : Fin h → ℕ) (ξ e : Fin h → ℤ)
    (hk : ∀ k, ι k < q ∧ 0 ≤ ξ k ∧ ξ k < m ∧ e k ∈ E (ι k) (ξ k)) :
    L * ∑ k, sgn r k * ypt W P (ι k) (ξ k) + ∑ k, sgn r k * e k ∈
      signedSumset (bigSet q m W P L E) r s := by
  refine (mem_signedSumset' hrs).2 ⟨fun k => L * ypt W P (ι k) (ξ k) + e k, fun k => ?_, ?_⟩
  · simp only [bigSet, mem_biUnion, mem_image, idx, mem_product, mem_range, mem_Ico]
    exact ⟨(ι k, ξ k), ⟨(hk k).1, (hk k).2.1, (hk k).2.2.1⟩, e k, (hk k).2.2.2, rfl⟩
  · simp only [mul_add, sum_add_distrib, mul_sum]
    congr 1
    refine sum_congr rfl fun k _ => by ring

variable (hrs : r + s = h) (hL : 0 < L) (hR : 1 ≤ R)
  (hE1 : ∀ i < q, ∀ x, 0 ≤ x → x < m → Cs i ⊆ E i x ∧ G ⊆ E i x)
  (hE2 : ∀ i < q, ∀ x, 0 ≤ x → x < m → IsSpecial m R x → S ⊆ E i x)
  (hEsub : ∀ i x, ∀ e ∈ E i x, 0 ≤ e ∧ e ≤ L - 1)
  (hspec : ∀ (X : Fin h → Finset ℤ) (k0 : Fin h), (∀ k, G ⊆ X k) → S ⊆ X k0 →
    ∀ z, -((s : ℤ) * (L - 1)) ≤ z → z ≤ r * (L - 1) →
      ∃ e : Fin h → ℤ, (∀ k, e k ∈ X k) ∧ ∑ k, sgn r k * e k = z)
  (hcov : ∀ τ : Fin h → Fin q, Function.Injective τ → ∀ t, ∃ w : Fin h → ℤ,
    (∀ k, w k ∈ Cs (τ k)) ∧ L ∣ ∑ k, sgn r k * w k - t)
  (hbez : ∀ τ : Fin h → Fin q, Function.Injective τ → ∃ c : Fin h → ℤ,
    ∑ k, sgn r k * (P (τ k) * c k) = 1 ∧ ∀ k, ((h : ℤ) - 1) * |c k| < R)

include hrs hE1 hE2 hspec in
lemma core_special (ι : Fin h → ℕ) (ξ : Fin h → ℤ) (hι : ∀ k, ι k < q)
    (hξ : ∀ k, 0 ≤ ξ k ∧ ξ k < m) (k0 : Fin h) (hsp : IsSpecial m R (ξ k0)) (z : ℤ)
    (hz0 : -((s : ℤ) * (L - 1)) ≤ z) (hz1 : z ≤ r * (L - 1)) :
    L * ∑ k, sgn r k * ypt W P (ι k) (ξ k) + z ∈ signedSumset (bigSet q m W P L E) r s := by
  obtain ⟨e, he, hsum⟩ := hspec (fun k => E (ι k) (ξ k)) k0
    (fun k => (hE1 _ (hι k) _ (hξ k).1 (hξ k).2).2) (hE2 _ (hι k0) _ (hξ k0).1 (hξ k0).2 hsp)
    z hz0 hz1
  have := mem_big_of (q := q) (m := m) (W := W) (P := P) (L := L) (E := E) hrs ι ξ e
    (fun k => ⟨hι k, (hξ k).1, (hξ k).2, he k⟩)
  rwa [hsum] at this

include hrs hR hE1 hE2 hspec in
lemma core_repeat (ι : Fin h → ℕ) (ξ : Fin h → ℤ) (hι : ∀ k, ι k < q)
    (hξ : ∀ k, 0 ≤ ξ k ∧ ξ k < m) (k k' : Fin h) (hne : k ≠ k') (hcol : ι k = ι k') (z : ℤ)
    (hz0 : -((s : ℤ) * (L - 1)) ≤ z) (hz1 : z ≤ r * (L - 1)) :
    L * ∑ k, sgn r k * ypt W P (ι k) (ξ k) + z ∈ signedSumset (bigSet q m W P L E) r s := by
  obtain ⟨a, a', heq, ha0, ha1, ha0', ha1', hend⟩ :=
    modify_pair m (ξ k) (ξ k') (sgn r k) (sgn r k') (sgn_cases r k) (sgn_cases r k') (hξ k) (hξ k')
  set ξ' := Function.update (Function.update ξ k a) k' a' with hξ'
  have hξ'k : ξ' k = a := by
    rw [hξ', Function.update_of_ne hne, Function.update_self]
  have hξ'k' : ξ' k' = a' := by rw [hξ', Function.update_self]
  have hξ'o : ∀ j, j ≠ k → j ≠ k' → ξ' j = ξ j := fun j h1 h2 => by
    rw [hξ', Function.update_of_ne h2, Function.update_of_ne h1]
  have hξ'b : ∀ j, 0 ≤ ξ' j ∧ ξ' j < m := by
    intro j
    by_cases h1 : j = k
    · subst h1; rw [hξ'k]; exact ⟨ha0, ha1⟩
    · by_cases h2 : j = k'
      · subst h2; rw [hξ'k']; exact ⟨ha0', ha1'⟩
      · rw [hξ'o j h1 h2]; exact hξ j
  have hsame : ∑ j, sgn r j * ypt W P (ι j) (ξ' j) = ∑ j, sgn r j * ypt W P (ι j) (ξ j) := by
    rw [← sub_eq_zero, ← sum_sub_distrib]
    have : ∀ j, sgn r j * ypt W P (ι j) (ξ' j) - sgn r j * ypt W P (ι j) (ξ j) =
        sgn r j * P (ι j) * (ξ' j - ξ j) := fun j => by unfold ypt; ring
    simp_rw [this]
    rw [Fintype.sum_eq_add k k' hne (fun j hj => by rw [hξ'o j hj.1 hj.2]; ring), hξ'k, hξ'k',
      ← hcol]
    linear_combination P (ι k) * heq
  have hsp : IsSpecial m R (ξ' k) := by
    rw [hξ'k]; unfold IsSpecial; omega
  have := core_special (W := W) (P := P) hrs hE1 hE2 hspec ι ξ' hι hξ'b k hsp z hz0 hz1
  rwa [hsame] at this

include hrs hL hE1 hEsub hcov hbez in
lemma core_carry (ι : Fin h → ℕ) (ξ : Fin h → ℤ) (hι : ∀ k, ι k < q)
    (hξ : ∀ k, 0 ≤ ξ k ∧ ξ k < m) (hinj : Function.Injective ι) (hh1 : 1 ≤ h)
    (hns : ∀ k, ¬ IsSpecial m R (ξ k)) (z : ℤ)
    (hz0 : -((s : ℤ) * (L - 1)) ≤ z) (hz1 : z ≤ r * (L - 1)) :
    L * ∑ k, sgn r k * ypt W P (ι k) (ξ k) + z ∈ signedSumset (bigSet q m W P L E) r s := by
  set τ : Fin h → Fin q := fun k => ⟨ι k, hι k⟩ with hτ
  have hτi : Function.Injective τ := fun k k' hkk => hinj (by simpa [hτ] using hkk)
  obtain ⟨w, hw, κ, hκ⟩ := hcov τ hτi z
  obtain ⟨c, hc1, hc2⟩ := hbez τ hτi
  -- bound the carry
  have hwb : ∀ k, 0 ≤ w k ∧ w k ≤ L - 1 := fun k =>
    hEsub _ _ _ ((hE1 _ (hι k) _ (hξ k).1 (hξ k).2).1 (hw k))
  obtain ⟨hs0, hs1⟩ := signed_sum_bounds hrs (L - 1) w hwb
  have hh : ((h : ℕ) : ℤ) = r + s := by rw [← hrs]; push_cast; ring
  have hrsL : (r : ℤ) * (L - 1) + s * (L - 1) = L * h - h := by rw [hh]; ring
  have hh1' : (1 : ℤ) ≤ h := by exact_mod_cast hh1
  have hκ1 : κ ≤ (h : ℤ) - 1 := by
    by_contra hc; push Not at hc
    have : L * (h : ℤ) ≤ L * κ := mul_le_mul_of_nonneg_left (by omega) hL.le
    linarith
  have hκ2 : -((h : ℤ) - 1) ≤ κ := by
    by_contra hc; push Not at hc
    have : L * κ ≤ L * (-(h : ℤ)) := mul_le_mul_of_nonneg_left (by omega) hL.le
    linarith
  have hκabs : |κ| ≤ (h : ℤ) - 1 := abs_le.2 ⟨hκ2, hκ1⟩
  set ξ' : Fin h → ℤ := fun k => ξ k - κ * c k with hξ'
  have hξ'b : ∀ k, 0 ≤ ξ' k ∧ ξ' k < m := by
    intro k
    have h1 : |κ * c k| < R := by
      rw [abs_mul]
      calc |κ| * |c k| ≤ ((h : ℤ) - 1) * |c k| := mul_le_mul_of_nonneg_right hκabs (abs_nonneg _)
        _ < R := hc2 k
    have h2 := hns k
    unfold IsSpecial at h2
    rw [abs_lt] at h1
    simp only [hξ']
    constructor <;> omega
  have hcv : ∑ k, sgn r k * ypt W P (ι k) (ξ' k) = ∑ k, sgn r k * ypt W P (ι k) (ξ k) - κ := by
    have : ∀ k, sgn r k * ypt W P (ι k) (ξ' k) =
        sgn r k * ypt W P (ι k) (ξ k) - κ * (sgn r k * (P (τ k) * c k)) := fun k => by
      simp only [hξ', ypt, hτ]; ring
    rw [sum_congr rfl fun k _ => this k, sum_sub_distrib, ← mul_sum, hc1, mul_one]
  have := mem_big_of (q := q) (m := m) (W := W) (P := P) (L := L) (E := E) hrs ι ξ' w
    (fun k => ⟨hι k, (hξ'b k).1, (hξ'b k).2,
      (hE1 _ (hι k) _ (hξ'b k).1 (hξ'b k).2).1 (hw k)⟩)
  rw [hcv] at this
  convert this using 1
  linear_combination -hκ

include hrs hL hR hE1 hE2 hEsub hspec hcov hbez in
/-- **The interval identity, inclusion `⊇`.** -/
theorem identity_supset (hh1 : 1 ≤ h) (d : ℤ) (hd : d ∈ signedSumset (coarseSet q m W P) r s) (z : ℤ)
    (hz0 : -((s : ℤ) * (L - 1)) ≤ z) (hz1 : z ≤ r * (L - 1)) :
    L * d + z ∈ signedSumset (bigSet q m W P L E) r s := by
  classical
  obtain ⟨g, hg, rfl⟩ := (mem_signedSumset' hrs).1 hd
  have hg' : ∀ k, ∃ ix : ℕ × ℤ, ix ∈ idx q m ∧ ypt W P ix.1 ix.2 = g k := fun k => by
    simpa [coarseSet] using hg k
  choose ix hix hixy using hg'
  set ι : Fin h → ℕ := fun k => (ix k).1
  set ξ : Fin h → ℤ := fun k => (ix k).2
  have hι : ∀ k, ι k < q := fun k => by
    have := hix k; simp only [idx, mem_product, mem_range] at this; exact this.1
  have hξ : ∀ k, 0 ≤ ξ k ∧ ξ k < m := fun k => by
    have := hix k; simp only [idx, mem_product, mem_Ico] at this; exact this.2
  have hgy : ∑ k, sgn r k * g k = ∑ k, sgn r k * ypt W P (ι k) (ξ k) :=
    sum_congr rfl fun k _ => by rw [← hixy k]
  rw [hgy]
  by_cases hsp : ∃ k0, IsSpecial m R (ξ k0)
  · obtain ⟨k0, hk0⟩ := hsp
    exact core_special hrs hE1 hE2 hspec ι ξ hι hξ k0 hk0 z hz0 hz1
  · push Not at hsp
    by_cases hinj : Function.Injective ι
    · exact core_carry hrs hL hE1 hEsub hcov hbez ι ξ hι hξ hinj hh1 hsp z hz0 hz1
    · simp only [Function.Injective, not_forall] at hinj
      obtain ⟨k, k', hcol, hne⟩ := hinj
      exact core_repeat hrs hR hE1 hE2 hspec ι ξ hι hξ k k' hne hcol z hz0 hz1

end

/-- **The interval identity, inclusion `⊆`.** -/
theorem identity_subset {h r s q : ℕ} {m W L : ℤ} {P : ℕ → ℤ} {E : ℕ → ℤ → Finset ℤ}
    (hrs : r + s = h) (hEsub : ∀ i x, ∀ e ∈ E i x, 0 ≤ e ∧ e ≤ L - 1) :
    signedSumset (bigSet q m W P L E) r s ⊆ (signedSumset (coarseSet q m W P) r s).biUnion
      fun d => Icc (L * d - s * (L - 1)) (L * d - s * (L - 1) + h * (L - 1)) := by
  classical
  intro v hv
  obtain ⟨g, hg, rfl⟩ := (mem_signedSumset' hrs).1 hv
  have hg' : ∀ k, ∃ ix : ℕ × ℤ, ix ∈ idx q m ∧ ∃ e ∈ E ix.1 ix.2,
      L * ypt W P ix.1 ix.2 + e = g k := fun k => by
    have := hg k
    simp only [bigSet, mem_biUnion, mem_image] at this
    exact this
  choose ix hix e he hge using hg'
  have hsplit : ∑ k, sgn r k * g k =
      L * ∑ k, sgn r k * ypt W P (ix k).1 (ix k).2 + ∑ k, sgn r k * e k := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => by rw [← hge k]; ring
  obtain ⟨hb0, hb1⟩ := signed_sum_bounds hrs (L - 1) e (fun k => hEsub _ _ _ (he k))
  refine mem_biUnion.2 ⟨∑ k, sgn r k * ypt W P (ix k).1 (ix k).2,
    (mem_signedSumset' hrs).2 ⟨fun k => ypt W P (ix k).1 (ix k).2, fun k => ?_, rfl⟩, ?_⟩
  · simp only [coarseSet, mem_image]; exact ⟨ix k, hix k, rfl⟩
  · rw [hsplit, mem_Icc]
    have hh : ((h : ℕ) : ℤ) = r + s := by rw [← hrs]; push_cast; ring
    rw [hh]
    constructor <;> nlinarith

end JohnsonNearlySidonBlocks
