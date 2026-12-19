import Mathlib.Order.Partition.Finpartition
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Erdős 789: modular certificates and admissibility

Section 1 of `results/erdos-789-simultaneous-congruences/PROOF.md`.
-/

namespace Erdos789SimultaneousCongruences

open Finset

variable {ι : Type*} [DecidableEq ι]

/-- The additive order `s = q / gcd(q, r)` of the residue `r` modulo `q`. -/
def resOrder (q : ℕ) (r : ℤ) : ℕ := q / Int.gcd (q : ℤ) r

/-- A modular certificate for the selection `S` of positions of the list `b`: a partition
`P` of `S` into nonempty groups, and for each group `G` a modulus `q G ≥ 2` and a residue
`r G` such that all members of `G` are `≡ r G (mod q G)`, the additive order of `r G`
modulo `q G` exceeds `|G|`, and every selected label outside `G` is divisible by `q G`. -/
structure IsCertificate (b : ι → ℤ) (S : Finset ι) (P : Finpartition S)
    (q : Finset ι → ℕ) (r : Finset ι → ℤ) : Prop where
  two_le : ∀ G ∈ P.parts, 2 ≤ q G
  cong : ∀ G ∈ P.parts, ∀ i ∈ G, b i ≡ r G [ZMOD (q G : ℤ)]
  card_lt : ∀ G ∈ P.parts, G.card < resOrder (q G) (r G)
  dvd_out : ∀ G ∈ P.parts, ∀ j ∈ S, j ∉ G → (q G : ℤ) ∣ b j

/-- The selection `S` has a modular certificate. -/
def HasCertificate (b : ι → ℤ) (S : Finset ι) : Prop :=
  ∃ (P : Finpartition S) (q : Finset ι → ℕ) (r : Finset ι → ℤ), IsCertificate b S P q r

/-- Admissibility of a selection of positions: two sub-selections with the same sum of
labels have the same number of positions. -/
def IsAdmissible (b : ι → ℤ) (S : Finset ι) : Prop :=
  ∀ A ⊆ S, ∀ B ⊆ S, ∑ i ∈ A, b i = ∑ i ∈ B, b i → A.card = B.card

/-- `CertFails b k`: no selection of size `≥ k` has a modular certificate (i.e. `ρ < k`). -/
def CertFails (b : ι → ℤ) (k : ℕ) : Prop :=
  ∀ S : Finset ι, HasCertificate b S → S.card < k

/-- `ρ`, the largest size of a selection with a modular certificate (finite lists). -/
noncomputable def rho [Fintype ι] (b : ι → ℤ) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Finset ι)).filter (HasCertificate b)).sup Finset.card

theorem hasCertificate_empty (b : ι → ℤ) : HasCertificate b ∅ :=
  ⟨Finpartition.empty _, fun _ => 2, fun _ => 0,
    { two_le := by simp, cong := by simp, card_lt := by simp, dvd_out := by simp }⟩

theorem rho_lt_iff [Fintype ι] (b : ι → ℤ) (k : ℕ) : rho b < k ↔ CertFails b k := by
  classical
  unfold rho CertFails
  constructor
  · intro h S hS
    refine lt_of_le_of_lt ?_ h
    convert Finset.le_sup (f := Finset.card) (Finset.mem_filter.2 ⟨Finset.mem_univ S, hS⟩)
  · intro h
    have hk : 0 < k := lt_of_le_of_lt (Nat.zero_le _) (h ∅ (hasCertificate_empty b))
    convert (Finset.sup_lt_iff (f := Finset.card) hk).2 (fun S hS =>
      h S (Finset.mem_filter.1 hS).2)

/-- Key step: in a signed zero relation with coefficients of absolute value at most one,
reduction modulo the modulus of a group forces the coefficient sum on the group to vanish. -/
theorem group_coeff_sum_eq_zero {b : ι → ℤ} {S : Finset ι} {P : Finpartition S}
    {q : Finset ι → ℕ} {r : Finset ι → ℤ} (hc : IsCertificate b S P q r) (c : ι → ℤ)
    (hc1 : ∀ i, |c i| ≤ 1) (hz : ∑ i ∈ S, c i * b i = 0) {G : Finset ι}
    (hG : G ∈ P.parts) : ∑ i ∈ G, c i = 0 := by
  set t := ∑ i ∈ G, c i with ht
  have hGS : G ⊆ S := P.le hG
  have hsplit := Finset.sum_sdiff hGS (f := fun i => c i * b i)
  have h1 : (q G : ℤ) ∣ ∑ i ∈ S \ G, c i * b i := by
    refine Finset.dvd_sum fun j hj => ?_
    rw [Finset.mem_sdiff] at hj
    exact Dvd.dvd.mul_left (hc.dvd_out G hG j hj.1 hj.2) _
  have h2 : (q G : ℤ) ∣ ∑ i ∈ G, c i * b i - r G * t := by
    have : ∑ i ∈ G, c i * b i - r G * t = ∑ i ∈ G, c i * (b i - r G) := by
      rw [ht, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [this]
    refine Finset.dvd_sum fun i hi => ?_
    exact Dvd.dvd.mul_left ((hc.cong G hG i hi).symm.dvd) _
  have h3 : (q G : ℤ) ∣ r G * t := by
    have e : r G * t = -(∑ i ∈ S \ G, c i * b i) - (∑ i ∈ G, c i * b i - r G * t) := by
      linarith
    rw [e]
    exact dvd_sub (dvd_neg.2 h1) h2
  -- divide out the gcd
  have hq2 := hc.two_le G hG
  set g := Int.gcd (q G : ℤ) (r G) with hg
  have hgpos : 0 < g := Int.gcd_pos_of_ne_zero_left _ (by exact_mod_cast (by omega : q G ≠ 0))
  have hgq : (g : ℤ) ∣ (q G : ℤ) := Int.gcd_dvd_left _ _
  have hgr : (g : ℤ) ∣ r G := Int.gcd_dvd_right _ _
  obtain ⟨q', hq'⟩ := hgq
  obtain ⟨r', hr'⟩ := hgr
  have hgz : (g : ℤ) ≠ 0 := by exact_mod_cast hgpos.ne'
  have hq'div : (q G : ℤ) / g = q' := by rw [hq']; exact Int.mul_ediv_cancel_left _ hgz
  have hr'div : r G / g = r' := by rw [hr']; exact Int.mul_ediv_cancel_left _ hgz
  have hcop : Int.gcd q' r' = 1 := by
    rw [← hq'div, ← hr'div]; exact Int.gcd_div_gcd_div_gcd hgpos
  have h4 : q' ∣ r' * t := by
    rw [hq', hr', mul_assoc] at h3
    exact (Int.mul_dvd_mul_iff_left hgz).1 h3
  have h5 : q' ∣ t := Int.dvd_of_dvd_mul_right_of_gcd_one h4 hcop
  have hord : (resOrder (q G) (r G) : ℤ) = q' := by
    rw [resOrder, ← hq'div, ← hg]; push_cast; rfl
  have habs : |t| ≤ (G.card : ℤ) := by
    calc |t| ≤ ∑ i ∈ G, |c i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ G, (1 : ℤ) := Finset.sum_le_sum fun i _ => hc1 i
      _ = G.card := by simp
  have hlt : |t| < q' := by
    rw [← hord]; exact lt_of_le_of_lt habs (by exact_mod_cast hc.card_lt G hG)
  exact Int.eq_zero_of_abs_lt_dvd h5 hlt

/-- The coefficient sum over the whole selection vanishes. -/
theorem coeff_sum_eq_zero {b : ι → ℤ} {S : Finset ι} (hS : HasCertificate b S) (c : ι → ℤ)
    (hc1 : ∀ i, |c i| ≤ 1) (hz : ∑ i ∈ S, c i * b i = 0) : ∑ i ∈ S, c i = 0 := by
  obtain ⟨P, q, r, hc⟩ := hS
  rw [← P.biUnion_parts, Finset.sum_biUnion P.disjoint]
  exact Finset.sum_eq_zero fun G hG => group_coeff_sum_eq_zero hc c hc1 hz hG

/-- **Soundness of the method** (Section 1): a selection with a modular certificate is
admissible. -/
theorem HasCertificate.isAdmissible {b : ι → ℤ} {S : Finset ι} (hS : HasCertificate b S) :
    IsAdmissible b S := by
  intro A hA B hB hAB
  let c : ι → ℤ := fun i => (if i ∈ A then 1 else 0) - (if i ∈ B then 1 else 0)
  have hc1 : ∀ i, |c i| ≤ 1 := by
    intro i; simp only [c]; split_ifs <;> simp
  have hA' : ∑ i ∈ S, (if i ∈ A then b i else 0) = ∑ i ∈ A, b i := by
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hA]
  have hB' : ∑ i ∈ S, (if i ∈ B then b i else 0) = ∑ i ∈ B, b i := by
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hB]
  have hz : ∑ i ∈ S, c i * b i = 0 := by
    have : ∀ i, c i * b i = (if i ∈ A then b i else 0) - (if i ∈ B then b i else 0) := by
      intro i; simp only [c]; split_ifs <;> ring
    simp only [this, Finset.sum_sub_distrib, hA', hB', hAB, sub_self]
  have h := coeff_sum_eq_zero hS c hc1 hz
  have hA1 : ∑ i ∈ S, (if i ∈ A then (1 : ℤ) else 0) = A.card := by
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hA]; simp
  have hB1 : ∑ i ∈ S, (if i ∈ B then (1 : ℤ) else 0) = B.card := by
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hB]; simp
  simp only [c, Finset.sum_sub_distrib, hA1, hB1] at h
  exact_mod_cast sub_eq_zero.1 h

/-- Signed-relation form of soundness: every signed zero relation with coefficients in
`{-1, 0, 1}` supported on a certified selection has coefficient sum zero. -/
theorem HasCertificate.signed_relation {b : ι → ℤ} {S : Finset ι} (hS : HasCertificate b S)
    (c : ι → ℤ) (hc : ∀ i, c i = -1 ∨ c i = 0 ∨ c i = 1) (hz : ∑ i ∈ S, c i * b i = 0) :
    ∑ i ∈ S, c i = 0 :=
  coeff_sum_eq_zero hS c (fun i => by rcases hc i with h | h | h <;> simp [h]) hz

end Erdos789SimultaneousCongruences
