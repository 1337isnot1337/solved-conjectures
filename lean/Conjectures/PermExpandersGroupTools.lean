import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum

/-!
# Finite Group-Theoretic Lemmas for Permutation Group Expanders

Unconditional Lean 4 formalizations of the core finite-group arguments in
`results/permutation-group-expanders/`:
1. Odd-order squaring bijection and unique solution to `x * u * x = v` (`accuracy.md` §2).
2. Brauer–Fowler involution-pair centralizer bound (`rounding.md` §3.1).
3. Feit–Thompson-free subgroup-or-segment theorem via Cauchy + Sylow for fixed `L`
   (`rounding.md` §3.1).
4. Exact group-algebra sign-correction identity for unmatched inverse pairs (`rounding.md` §4).
5. Independent simple coordinate selection (`synchronization.md` §2).
6. Conjugate-kernel separation of a minimal normal subgroup (`synchronization.md` §3).
7. Existence of maximal proper normal subgroups (giving simple quotients) and chief series
   of length `≤ Nat.log 2 |P|` (`synchronization.md` §3).
-/

namespace PermExpanders

open Subgroup

/-- Strict subgroup inclusion implies strict cardinality drop in a finite group. -/
theorem subgroup_card_lt_of_lt {G : Type*} [Group G] [Fintype G]
    {H K : Subgroup G} (hHK : H < K) : Nat.card H < Nat.card K := by
  classical
  have hsub : (Finset.univ.filter (fun x : G => x ∈ H)) ⊂
      (Finset.univ.filter (fun x : G => x ∈ K)) := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ x, hHK.le (Finset.mem_filter.mp hx).2⟩,
      fun heq => hHK.ne (Subgroup.ext fun x => ?_)⟩
    have hx := Finset.ext_iff.mp heq x
    simpa using hx
  have hlt := Finset.card_lt_card hsub
  have hcH : Nat.card H = (Finset.univ.filter (fun x : G => x ∈ H)).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hcK : Nat.card K = (Finset.univ.filter (fun x : G => x ∈ K)).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  omega

section OddOrderSquaring

/-- In a finite group of odd order, `x ↦ x^2` is bijective (inverse `x ↦ x^((|G|+1)/2)`). -/
theorem sq_bijective_of_odd_card {G : Type*} [Group G] [Fintype G]
    (hodd : Odd (Fintype.card G)) : Function.Bijective (fun x : G => x * x) := by
  have hinv : Function.LeftInverse (fun x : G => x ^ ((Fintype.card G + 1) / 2))
      (fun x : G => x * x) := by
    intro x
    have h2 : 2 * ((Fintype.card G + 1) / 2) = Fintype.card G + 1 := by
      rcases hodd with ⟨k, hk⟩
      omega
    calc
      (x * x) ^ ((Fintype.card G + 1) / 2)
          = (x ^ 2) ^ ((Fintype.card G + 1) / 2) := by rw [sq]
      _ = x ^ (2 * ((Fintype.card G + 1) / 2)) := by rw [← pow_mul]
      _ = x ^ (Fintype.card G + 1) := by rw [h2]
      _ = x ^ Fintype.card G * x := by rw [pow_succ]
      _ = 1 * x := by rw [pow_card_eq_one]
      _ = x := one_mul x
  exact Finite.injective_iff_bijective.mp hinv.injective

/-- In an odd-order finite group, `x * u * x = v` has at most one solution `x`
(`accuracy.md`, odd-order collision rule). -/
theorem odd_card_eq_of_mul_mul_eq {G : Type*} [Group G] [Fintype G]
    (hodd : Odd (Fintype.card G)) (u v x y : G)
    (hx : x * u * x = v) (hy : y * u * y = v) : x = y := by
  have hsq : (x * u) * (x * u) = (y * u) * (y * u) := by
    calc
      (x * u) * (x * u) = (x * u * x) * u := by group
      _ = v * u := by rw [hx]
      _ = (y * u * y) * u := by rw [hy]
      _ = (y * u) * (y * u) := by group
  have hxu : x * u = y * u := (sq_bijective_of_odd_card hodd).1 hsq
  exact mul_right_cancel hxu

end OddOrderSquaring

section BrauerFowler

/-- Involution-pair fiber bound (`rounding.md` §3.1): if `x₁, y₁, x₂, y₂` are involutions
with `x₁ * y₁ = g = x₂ * y₂`, then `x₁⁻¹ * x₂ ∈ centralizer {g}`. -/
theorem involution_pair_centralizer {Q : Type*} [Group Q]
    {x₁ y₁ x₂ y₂ g : Q}
    (hx₁ : x₁ * x₁ = 1) (hy₁ : y₁ * y₁ = 1)
    (hx₂ : x₂ * x₂ = 1) (hy₂ : y₂ * y₂ = 1)
    (h1 : x₁ * y₁ = g) (h2 : x₂ * y₂ = g) :
    x₁⁻¹ * x₂ ∈ Subgroup.centralizer ({g} : Set Q) := by
  rw [Subgroup.mem_centralizer_iff]
  intro z hz
  rw [Set.mem_singleton_iff] at hz
  rw [hz]
  have hx1_inv : x₁⁻¹ = x₁ := inv_eq_of_mul_eq_one_right hx₁
  have hy1_inv : y₁⁻¹ = y₁ := inv_eq_of_mul_eq_one_right hy₁
  have hx2_inv : x₂⁻¹ = x₂ := inv_eq_of_mul_eq_one_right hx₂
  have hy2_inv : y₂⁻¹ = y₂ := inv_eq_of_mul_eq_one_right hy₂
  have hconj1 : x₁ * g * x₁ = g⁻¹ := by
    rw [← h1, mul_inv_rev, hx1_inv, hy1_inv]
    calc
      x₁ * (x₁ * y₁) * x₁ = (x₁ * x₁) * y₁ * x₁ := by group
      _ = y₁ * x₁ := by rw [hx₁, one_mul]
  have hconj2 : x₂ * g * x₂ = g⁻¹ := by
    rw [← h2, mul_inv_rev, hx2_inv, hy2_inv]
    calc
      x₂ * (x₂ * y₂) * x₂ = (x₂ * x₂) * y₂ * x₂ := by group
      _ = y₂ * x₂ := by rw [hx₂, one_mul]
  rw [hx1_inv]
  calc
    g * (x₁ * x₂) = (x₁ * x₁) * g * (x₁ * x₂) := by rw [hx₁, one_mul]
    _ = x₁ * (x₁ * g * x₁) * x₂ := by group
    _ = x₁ * g⁻¹ * x₂ := by rw [hconj1]
    _ = x₁ * (x₂ * g * x₂) * x₂ := by rw [hconj2]
    _ = x₁ * x₂ * g * (x₂ * x₂) := by group
    _ = (x₁ * x₂) * g := by rw [hx₂, mul_one]

/-- Brauer–Fowler counting lemma (`rounding.md` §3.1): if `C` is a set of involutions in
a finite group `Q` of order `s` with `|C| = f` and `f * (f - 1) > (s - 1) * (L - 1)`,
then some nonidentity `g ∈ Q` has `Nat.card (centralizer {g}) ≥ L`. -/
theorem brauer_fowler_centralizer {Q : Type*} [Group Q] [Fintype Q] [DecidableEq Q]
    (C : Finset Q) (hC : ∀ x ∈ C, x * x = 1)
    (L : ℕ) (hL : 1 ≤ L)
    (hf : (Fintype.card Q - 1) * (L - 1) < C.card * (C.card - 1)) :
    ∃ g : Q, g ≠ 1 ∧ L ≤ Nat.card (Subgroup.centralizer ({g} : Set Q)) := by
  classical
  by_contra hall
  push Not at hall
  let pairs : Finset (Q × Q) := (C ×ˢ C).filter (fun p => p.1 ≠ p.2)
  have hpairs_card : pairs.card = C.card * (C.card - 1) := by
    have hdiag : ((C ×ˢ C).filter (fun p => p.1 = p.2)).card = C.card := by
      have : (C ×ˢ C).filter (fun p => p.1 = p.2) = C.image (fun x => (x, x)) := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨ha, _⟩, rfl⟩; exact ⟨a, ha, rfl, rfl⟩
        · rintro ⟨x, hx, rfl, rfl⟩; exact ⟨⟨hx, hx⟩, rfl⟩
      rw [this, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := C ×ˢ C) (p := fun p : Q × Q => p.1 = p.2)
    simp only [Finset.card_product] at hsplit
    have hle : C.card ≤ C.card * C.card := Nat.le_mul_self C.card
    have hsub : C.card * C.card - C.card = C.card * (C.card - 1) := by
      rw [Nat.mul_sub_left_distrib, mul_one]
    change ((C ×ˢ C).filter (fun p => ¬p.1 = p.2)).card = C.card * (C.card - 1)
    omega
  let nonid : Finset Q := Finset.univ.erase 1
  have hnonid_card : nonid.card = Fintype.card Q - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 1), Finset.card_univ]
  have hmaps : ∀ p ∈ pairs, p.1 * p.2 ∈ nonid := by
    intro p hp
    simp only [pairs, Finset.mem_filter, Finset.mem_product] at hp
    simp only [nonid, Finset.mem_erase, Finset.mem_univ, and_true]
    intro hmul
    have h1 := hC p.1 hp.1.1
    have h2 : p.1 = p.2 := by
      calc
        p.1 = p.1 * (p.1 * p.2) := by rw [hmul, mul_one]
        _ = (p.1 * p.1) * p.2 := by group
        _ = p.2 := by rw [h1, one_mul]
    exact hp.2 h2
  have hfiber : ∀ g ∈ nonid, (pairs.filter (fun p => p.1 * p.2 = g)).card ≤ L - 1 := by
    intro g hg
    have hg1 : g ≠ 1 := (Finset.mem_erase.mp hg).1
    have hcg : Fintype.card (Subgroup.centralizer ({g} : Set Q)) ≤ L - 1 := by
      have h1 := hall g hg1
      rw [Nat.card_eq_fintype_card] at h1
      omega
    set fib := pairs.filter (fun p => p.1 * p.2 = g)
    rcases fib.eq_empty_or_nonempty with hemp | ⟨p₀, hp₀⟩
    · simp [hemp]
    · have hp₀_mem := Finset.mem_filter.mp hp₀
      have hp₀_p := Finset.mem_filter.mp hp₀_mem.1
      have hp₀_prod := Finset.mem_product.mp hp₀_p.1
      let mapFib : Q × Q → Subgroup.centralizer ({g} : Set Q) := fun p =>
        if hp : p ∈ fib then
          ⟨p₀.1⁻¹ * p.1, involution_pair_centralizer
            (hC _ hp₀_prod.1) (hC _ hp₀_prod.2)
            (hC _ (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1)
            (hC _ (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2)
            hp₀_mem.2 (Finset.mem_filter.mp hp).2⟩
        else 1
      have hcard_le : fib.card ≤ Fintype.card (Subgroup.centralizer ({g} : Set Q)) := by
        refine Finset.card_le_card_of_injOn mapFib (fun _ _ => Finset.mem_univ _) ?_
        intro p₁ hp₁ p₂ hp₂ heq
        have hp₁' : p₁ ∈ fib := hp₁
        have hp₂' : p₂ ∈ fib := hp₂
        have hval := congrArg Subtype.val heq
        simp only [mapFib, hp₁', hp₂', ↓reduceDIte] at hval
        have hfst : p₁.1 = p₂.1 := mul_left_cancel hval
        have hmul1 : p₁.1 * p₁.2 = g := (Finset.mem_filter.mp hp₁').2
        have hmul2 : p₂.1 * p₂.2 = g := (Finset.mem_filter.mp hp₂').2
        have hsnd : p₁.2 = p₂.2 := mul_left_cancel (by rw [hmul1, hfst, hmul2])
        exact Prod.ext hfst hsnd
      exact hcard_le.trans hcg
  have hsum : pairs.card = ∑ g ∈ nonid, (pairs.filter (fun p => p.1 * p.2 = g)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · intro hp; exact ⟨p.1 * p.2, hmaps p hp, hp, rfl⟩
      · rintro ⟨_, _, hp, _⟩; exact hp
    · intro a _ b _ hab
      exact Finset.disjoint_left.mpr fun p hp1 hp2 =>
        hab ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
  have hbound : pairs.card ≤ nonid.card * (L - 1) := by
    rw [hsum]
    calc
      ∑ g ∈ nonid, (pairs.filter (fun p => p.1 * p.2 = g)).card
          ≤ ∑ _g ∈ nonid, (L - 1) := Finset.sum_le_sum hfiber
      _ = nonid.card * (L - 1) := by simp
  rw [hpairs_card, hnonid_card] at hbound
  omega

end BrauerFowler

section FixedAccuracyNoFeitThompson

/-- Feit–Thompson-free subgroup-or-segment theorem (`rounding.md` §3.1 for fixed `L`):
If `|G| ≥ L^L` with `L ≥ 2`, then either `G` contains an element of order `≥ L`
or `G` contains a subgroup of order in `[L, L^2]`. Uses only Cauchy + Sylow! -/
theorem exists_large_order_or_medium_subgroup {G : Type*} [Group G] [Fintype G]
    (L : ℕ) (hL : 2 ≤ L) (hcard : L ^ L ≤ Fintype.card G) :
    (∃ g : G, L ≤ orderOf g) ∨
    (∃ H : Subgroup G, L ≤ Nat.card H ∧ Nat.card H ≤ L ^ 2) := by
  classical
  by_cases hbigp : ∃ p : ℕ, p.Prime ∧ p ∣ Fintype.card G ∧ L ≤ p
  · rcases hbigp with ⟨p, hp, hdvd, hLp⟩
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card p hdvd
    exact Or.inl ⟨g, hg ▸ hLp⟩
  · push Not at hbigp
    have hcard_pos : 0 < Fintype.card G := lt_of_lt_of_le (pow_pos (by omega) L) hcard
    have hex_pp : ∃ p : ℕ, p.Prime ∧ p < L ∧ L ≤ p ^ ((Fintype.card G).factorization p) := by
      by_contra hno
      push Not at hno
      have hprod : Fintype.card G =
          ∏ p ∈ (Fintype.card G).primeFactors, p ^ ((Fintype.card G).factorization p) :=
        Nat.prod_primeFactors_pow_factorization hcard_pos.ne'
      have hsub : (Fintype.card G).primeFactors ⊆ Finset.range L := by
        intro p hp
        rw [Finset.mem_range]
        exact hbigp p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
      have hpf_card : (Fintype.card G).primeFactors.card ≤ L := by
        calc
          (Fintype.card G).primeFactors.card ≤ (Finset.range L).card :=
            Finset.card_le_card hsub
          _ = L := Finset.card_range L
      have hlt : Fintype.card G < L ^ L := by
        rw [hprod]
        calc
          ∏ p ∈ (Fintype.card G).primeFactors, p ^ ((Fintype.card G).factorization p)
              ≤ ∏ _p ∈ (Fintype.card G).primeFactors, (L - 1) := by
                refine Finset.prod_le_prod fun p hp => ?_
                have hp_prime := Nat.prime_of_mem_primeFactors hp
                have hp_lt := hbigp p hp_prime (Nat.dvd_of_mem_primeFactors hp)
                have := hno p hp_prime hp_lt
                omega
          _ = (L - 1) ^ (Fintype.card G).primeFactors.card := by simp
          _ ≤ (L - 1) ^ L := Nat.pow_le_pow_right (by omega) hpf_card
          _ < L ^ L := Nat.pow_lt_pow_left (by omega) (by omega)
      omega
    rcases hex_pp with ⟨p, hp, hpL, hpp⟩
    have : Fact p.Prime := ⟨hp⟩
    have hex_b : ∃ b : ℕ, b ≤ (Fintype.card G).factorization p ∧ L ≤ p ^ b ∧ p ^ b ≤ L ^ 2 := by
      let S : Set ℕ := {b | L ≤ p ^ b}
      have hne : S.Nonempty := ⟨(Fintype.card G).factorization p, hpp⟩
      let b := Nat.find hne
      have hb_ge : L ≤ p ^ b := Nat.find_spec hne
      have hb_le : b ≤ (Fintype.card G).factorization p := Nat.find_min' hne hpp
      have hb_pos : 0 < b := by
        by_contra h0
        have hb0 : b = 0 := by omega
        rw [hb0, pow_zero] at hb_ge
        omega
      have hprev : p ^ (b - 1) < L := by
        have hlt := Nat.find_min hne (show b - 1 < b by omega)
        exact not_le.mp hlt
      have hb_ub : p ^ b ≤ L ^ 2 := by
        calc
          p ^ b = p ^ (b - 1) * p := by
            rw [← pow_succ, Nat.sub_add_cancel hb_pos]
          _ ≤ L * L := Nat.mul_le_mul hprev.le hpL.le
          _ = L ^ 2 := (sq L).symm
      exact ⟨b, hb_le, hb_ge, hb_ub⟩
    rcases hex_b with ⟨b, hba, hpb_ge, hpb_le⟩
    have hdvd_G : p ^ b ∣ Nat.card G := by
      rw [Nat.card_eq_fintype_card]
      exact (pow_dvd_pow p hba).trans (Nat.ordProj_dvd (Fintype.card G) p)
    obtain ⟨H, hHcard⟩ := Sylow.exists_subgroup_card_pow_prime p hdvd_G
    exact Or.inr ⟨H, hHcard ▸ hpb_ge, hHcard ▸ hpb_le⟩

end FixedAccuracyNoFeitThompson

section SignCorrectionIdentity

/-- Exact group-algebra sign-correction identity (`rounding.md` §4):
starting with `T ∩ T⁻¹`, and for each `a ∈ T \ T⁻¹` including both `a` and `a⁻¹`
when `σ a = 1` and neither when `σ a = -1`, the resulting set `S` is inverse-closed
and satisfies `2·1_{x∈S} - 1_{x∈T} - 1_{x⁻¹∈T} = ∑_{a ∈ T\T⁻¹} σ(a)·(1_{x=a} + 1_{x=a⁻¹})`. -/
theorem sign_correction_identity {G : Type*} [Group G] [DecidableEq G]
    (T : Finset G) (σ : G → ℤ) (hσ : ∀ a, σ a = 1 ∨ σ a = -1) :
    let U := T.filter (fun a => a⁻¹ ∉ T)
    let S := (T.filter (fun a => a⁻¹ ∈ T)) ∪
      (U.filter (fun a => σ a = 1)) ∪
      ((U.filter (fun a => σ a = 1)).image Inv.inv)
    (∀ x : G, x ∈ S ↔ x⁻¹ ∈ S) ∧
    ∀ x : G,
      (2 : ℤ) * (if x ∈ S then 1 else 0) -
        (if x ∈ T then 1 else 0) - (if x⁻¹ ∈ T then 1 else 0) =
      ∑ a ∈ U, σ a * ((if x = a then 1 else 0) + (if x = a⁻¹ then 1 else 0)) := by
  intro U S
  have hS_inv : ∀ x : G, x ∈ S ↔ x⁻¹ ∈ S := by
    intro x
    simp only [S, U, Finset.mem_union, Finset.mem_filter, Finset.mem_image, inv_inv]
    constructor
    · rintro ((⟨h1, h2⟩ | ⟨⟨h1, h2⟩, h3⟩) | ⟨a, ⟨⟨h1, h2⟩, h3⟩, rfl⟩)
      · exact Or.inl (Or.inl ⟨h2, h1⟩)
      · exact Or.inr ⟨x, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
      · exact Or.inl (Or.inr ⟨⟨by simpa using h1, h2⟩, by simpa using h3⟩)
    · rintro ((⟨h1, h2⟩ | ⟨⟨h1, h2⟩, h3⟩) | ⟨a, ⟨⟨h1, h2⟩, h3⟩, heq⟩)
      · exact Or.inl (Or.inl ⟨h2, h1⟩)
      · exact Or.inr ⟨x⁻¹, ⟨⟨h1, by simpa using h2⟩, h3⟩, inv_inv x⟩
      · have hxa : x = a := (by simpa using congrArg Inv.inv heq : a = x).symm
        subst hxa
        exact Or.inl (Or.inr ⟨⟨h1, h2⟩, h3⟩)
  refine ⟨hS_inv, fun x => ?_⟩
  have hsum1 : ∑ a ∈ U, σ a * (if x = a then (1 : ℤ) else 0) =
      if x ∈ U then σ x else 0 := by
    have hrew : ∀ a : G, σ a * (if x = a then (1 : ℤ) else 0) =
        if x = a then σ a else 0 := fun a => by split_ifs <;> simp
    simp_rw [hrew]
    exact Finset.sum_ite_eq U x σ
  have hsum2 : ∑ a ∈ U, σ a * (if x = a⁻¹ then (1 : ℤ) else 0) =
      if x⁻¹ ∈ U then σ x⁻¹ else 0 := by
    have hrew : ∀ a : G, σ a * (if x = a⁻¹ then (1 : ℤ) else 0) =
        if x⁻¹ = a then σ a else 0 := fun a => by
      have : (x = a⁻¹) ↔ (x⁻¹ = a) := ⟨fun h => by simp [h], fun h => by simp [← h]⟩
      simp_rw [this]
      split_ifs <;> simp
    simp_rw [hrew]
    exact Finset.sum_ite_eq U x⁻¹ σ
  have hsplit : ∑ a ∈ U, σ a * ((if x = a then (1 : ℤ) else 0) + (if x = a⁻¹ then 1 else 0)) =
      (if x ∈ U then σ x else 0) + (if x⁻¹ ∈ U then σ x⁻¹ else 0) := by
    simp_rw [mul_add, Finset.sum_add_distrib, hsum1, hsum2]
  rw [hsplit]
  by_cases hxT : x ∈ T <;> by_cases hxiT : x⁻¹ ∈ T
  · have hxU : x ∉ U := by simp [U, hxiT]
    have hxiU : x⁻¹ ∉ U := by simp [U, hxT]
    have hxS : x ∈ S := by simp [S, hxT, hxiT]
    simp [hxT, hxiT, hxU, hxiU, hxS]
  · have hxU : x ∈ U := by simp [U, hxT, hxiT]
    have hxiU : x⁻¹ ∉ U := by simp [U, hxiT]
    rcases hσ x with h1 | hm1
    · have hxS : x ∈ S := by simp [S, hxU, h1]
      simp [hxT, hxiT, hxU, hxiU, hxS, h1]
    · have hxS : x ∉ S := by
        simp only [S, Finset.mem_union, Finset.mem_filter, Finset.mem_image, not_or]
        refine ⟨⟨fun h => hxiT h.2, fun h => by omega⟩, ?_⟩
        rintro ⟨a, ha, rfl⟩
        have haT : a ∈ T := (Finset.mem_filter.mp ha.1).1
        exact hxiT (by simpa using haT)
      simp [hxT, hxiT, hxU, hxiU, hxS, hm1]
  · have hxU : x ∉ U := by simp [U, hxT]
    have hxiU : x⁻¹ ∈ U := by simp [U, hxT, hxiT]
    rcases hσ x⁻¹ with h1 | hm1
    · have hxS : x ∈ S := by
        simp only [S, Finset.mem_union, Finset.mem_image]
        exact Or.inr ⟨x⁻¹, by simp [hxiU, h1], inv_inv x⟩
      simp [hxT, hxiT, hxU, hxiU, hxS, h1]
    · have hxS : x ∉ S := by
        simp only [S, Finset.mem_union, Finset.mem_filter, Finset.mem_image, not_or]
        refine ⟨⟨fun h => hxT h.1, fun h => hxT (Finset.mem_filter.mp h.1).1⟩, ?_⟩
        rintro ⟨a, ha, heq⟩
        have hax : a = x⁻¹ := by simpa using congrArg Inv.inv heq
        subst hax
        have := ha.2
        omega
      simp [hxT, hxiT, hxU, hxiU, hxS, hm1]
  · have hxU : x ∉ U := by simp [U, hxT]
    have hxiU : x⁻¹ ∉ U := by simp [U, hxiT]
    have hxS : x ∉ S := by
      simp only [S, Finset.mem_union, Finset.mem_filter, Finset.mem_image, not_or]
      refine ⟨⟨fun h => hxT h.1, fun h => hxT (Finset.mem_filter.mp h.1).1⟩, ?_⟩
      rintro ⟨a, ha, rfl⟩
      have haT : a ∈ T := (Finset.mem_filter.mp ha.1).1
      exact hxiT (by simpa using haT)
    simp [hxT, hxiT, hxU, hxiU, hxS]

end SignCorrectionIdentity

section IndependentCoordinates

variable {V : Type*} [Group V]

/-- State of the greedy coordinate-selection scan (`synchronization.md` §2). -/
structure ScanState {ι : Type*} (S : ι → Type*) [∀ i, Group (S i)]
    (φ : ∀ i, V →* S i) where
  kept : List ι
  kerMeet : Subgroup V
  hNormal : kerMeet.Normal
  hKerEq : kerMeet = ⨅ i ∈ kept, (φ i).ker
  hSurj : ∀ (y : ∀ i, S i), ∃ v : V, ∀ i ∈ kept, φ i v = y i

/-- Initial empty scan state: `kept = []`, `kerMeet = ⊤`. -/
def ScanState.init {ι : Type*} (S : ι → Type*) [∀ i, Group (S i)]
    (φ : ∀ i, V →* S i) : ScanState S φ where
  kept := []
  kerMeet := ⊤
  hNormal := inferInstance
  hKerEq := by simp
  hSurj := fun _ => ⟨1, fun _ h => by simp at h⟩

/-- One step of the greedy coordinate scan on a surjective map `φ i : V →* S i`
onto a simple group `S i`. -/
noncomputable def ScanState.step {ι : Type*} [DecidableEq ι]
    (S : ι → Type*) [∀ i, Group (S i)] [∀ i, IsSimpleGroup (S i)]
    (φ : ∀ i, V →* S i) (hφ : ∀ i, Function.Surjective (φ i))
    (st : ScanState S φ) (i : ι) : ScanState S φ := by
  classical
  by_cases hsub : st.kerMeet ≤ (φ i).ker
  · exact st
  · refine
      { kept := i :: st.kept
        kerMeet := st.kerMeet ⊓ (φ i).ker
        hNormal := by
          have := st.hNormal
          infer_instance
        hKerEq := by
          rw [st.hKerEq]
          simp [iInf_or, iInf_inf_eq, inf_comm]
        hSurj := fun y => ?_ }
    have hmap_norm : (st.kerMeet.map (φ i)).Normal :=
      st.hNormal.map (φ i) (hφ i)
    have hmap_ne_bot : st.kerMeet.map (φ i) ≠ ⊥ := by
      intro hbot
      apply hsub
      intro x hx
      rw [MonoidHom.mem_ker]
      have hmem : φ i x ∈ (⊥ : Subgroup (S i)) := hbot ▸ ⟨x, hx, rfl⟩
      exact Subgroup.mem_bot.mp hmem
    have hmap_top : st.kerMeet.map (φ i) = ⊤ :=
      (IsSimpleGroup.eq_bot_or_eq_top_of_normal (st.kerMeet.map (φ i))).resolve_left hmap_ne_bot
    obtain ⟨v₀, hv₀⟩ := st.hSurj y
    have hmem_top : (φ i v₀)⁻¹ * y i ∈ st.kerMeet.map (φ i) := by
      rw [hmap_top]; trivial
    rcases hmem_top with ⟨b, hb_mem, hb_eq⟩
    refine ⟨v₀ * b, fun j hj => ?_⟩
    rw [List.mem_cons] at hj
    rcases hj with rfl | hj_old
    · rw [map_mul, hb_eq, mul_inv_cancel_left]
    · have hb_ker : b ∈ (φ j).ker := by
        rw [st.hKerEq] at hb_mem
        exact Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hb_mem j) hj_old
      rw [map_mul, MonoidHom.mem_ker.mp hb_ker, mul_one, hv₀ j hj_old]

/-- Greedy scan over a full list `L` of simple quotients (`synchronization.md` §2):
returns a sublist `kept` (with `kept.length ≤ L.length`) whose joint projection is surjective
AND whose kernel intersection equals the intersection of ALL kernels in `L`. -/
theorem greedy_independent_coordinates {ι : Type*} [DecidableEq ι]
    (S : ι → Type*) [∀ i, Group (S i)] [∀ i, IsSimpleGroup (S i)]
    (φ : ∀ i, V →* S i) (hφ : ∀ i, Function.Surjective (φ i)) (L : List ι) :
    ∃ kept : List ι,
      kept.length ≤ L.length ∧
      (∀ i ∈ kept, i ∈ L) ∧
      (⨅ i ∈ kept, (φ i).ker) = (⨅ i ∈ L, (φ i).ker) ∧
      (∀ y : ∀ i, S i, ∃ v : V, ∀ i ∈ kept, φ i v = y i) := by
  suffices h : ∀ (st : ScanState S φ) (M : List ι),
      ∃ st' : ScanState S φ,
        st'.kept.length ≤ st.kept.length + M.length ∧
        (∀ i ∈ st'.kept, i ∈ st.kept ∨ i ∈ M) ∧
        st'.kerMeet ≤ st.kerMeet ∧
        (∀ i ∈ M, st'.kerMeet ≤ (φ i).ker) ∧
        (st.kerMeet ⊓ ⨅ i ∈ M, (φ i).ker) ≤ st'.kerMeet by
    obtain ⟨st', hlen, hsub, _, hleM, hge⟩ := h (ScanState.init S φ) L
    refine ⟨st'.kept, by simpa [ScanState.init] using hlen,
      fun i hi => (hsub i hi).resolve_left (by simp [ScanState.init]), ?_, st'.hSurj⟩
    apply le_antisymm
    · rw [← st'.hKerEq]
      exact le_iInf fun i => le_iInf fun hi => hleM i hi
    · rw [← st'.hKerEq]
      have hinit : (ScanState.init S φ).kerMeet = ⊤ := rfl
      rw [hinit, top_inf_eq] at hge
      exact hge
  intro st M
  induction M generalizing st with
  | nil =>
    exact ⟨st, le_rfl, fun _ h => Or.inl h, le_rfl, fun _ h => by simp at h, by simp⟩
  | cons a tl ih =>
    let st₁ := st.step S φ hφ a
    have hst₁_len : st₁.kept.length ≤ st.kept.length + 1 := by
      dsimp only [st₁, ScanState.step]
      split_ifs <;> simp
    have hst₁_sub : ∀ i ∈ st₁.kept, i = a ∨ i ∈ st.kept := by
      intro i hi
      dsimp only [st₁, ScanState.step] at hi
      split_ifs at hi with hsub
      · exact Or.inr hi
      · exact List.mem_cons.mp hi
    have hst₁_le : st₁.kerMeet ≤ st.kerMeet := by
      dsimp only [st₁, ScanState.step]
      split_ifs
      · exact le_rfl
      · exact inf_le_left
    have hst₁_a : st₁.kerMeet ≤ (φ a).ker := by
      dsimp only [st₁, ScanState.step]
      split_ifs with hsub
      · exact hsub
      · exact inf_le_right
    have hst₁_ge : st.kerMeet ⊓ (φ a).ker ≤ st₁.kerMeet := by
      dsimp only [st₁, ScanState.step]
      split_ifs with hsub
      · exact inf_le_left
      · exact le_rfl
    obtain ⟨st', hlen', hsub', hle', hle_tl, hge'⟩ := ih st₁
    refine ⟨st', by simp only [List.length_cons]; omega, ?_, hle'.trans hst₁_le, ?_, ?_⟩
    · intro i hi
      rcases hsub' i hi with h1 | h2
      · rcases hst₁_sub i h1 with rfl | h0
        · exact Or.inr List.mem_cons_self
        · exact Or.inl h0
      · exact Or.inr (List.mem_cons_of_mem _ h2)
    · intro i hi
      rcases List.mem_cons.mp hi with rfl | htl
      · exact hle'.trans hst₁_a
      · exact hle_tl i htl
    · refine le_trans ?_ hge'
      have hcons : (⨅ i ∈ a :: tl, (φ i).ker) = (φ a).ker ⊓ (⨅ i ∈ tl, (φ i).ker) := by
        simp [iInf_or, iInf_inf_eq]
      rw [hcons, ← inf_assoc]
      exact inf_le_inf_right _ hst₁_ge

end IndependentCoordinates

section ChiefConjugateSeparation

/-- Conjugate-kernel separation of a minimal normal subgroup (`synchronization.md` §3):
If `F ◁ P` is a nontrivial minimal normal subgroup of a finite group `P` and `A < F`
is a proper subgroup of `F`, then some finite list of `≤ Nat.log 2 (Nat.card F) + 1`
conjugates of `A` in `P` intersects trivially. -/
theorem minimal_normal_conjugate_separation {P : Type*} [Group P] [Fintype P]
    (F : Subgroup P) [F.Normal]
    (hF_ne : F ≠ ⊥)
    (hF_min : ∀ N : Subgroup P, N.Normal → N ≤ F → N = ⊥ ∨ N = F)
    (A : Subgroup P) (hAF : A < F) :
    ∃ gs : List P,
      gs.length ≤ Nat.log 2 (Nat.card F) + 1 ∧
      (⨅ g ∈ gs, A.map (MulAut.conj g).toMonoidHom) = ⊥ := by
  classical
  suffices h : ∀ (n : ℕ) (gs : List P) (B : Subgroup P),
      B = (⨅ g ∈ gs, A.map (MulAut.conj g).toMonoidHom) →
      B ≤ F →
      B ≠ F →
      Nat.card B ≤ n →
      ∃ gs' : List P,
        gs'.length ≤ gs.length + Nat.log 2 (Nat.card B) ∧
        (⨅ g ∈ gs', A.map (MulAut.conj g).toMonoidHom) = ⊥ by
    have hA_ne_F : A ≠ F := hAF.ne
    have hA_le_F : A ≤ F := hAF.le
    have h1 : A = (⨅ g ∈ ([1] : List P), A.map (MulAut.conj g).toMonoidHom) := by
      ext x
      simp
    obtain ⟨gs', hlen, hbot⟩ := h (Nat.card A) [1] A h1 hA_le_F hA_ne_F le_rfl
    have hcard_le : Nat.card A ≤ Nat.card F := (subgroup_card_lt_of_lt hAF).le
    have hlog_le : Nat.log 2 (Nat.card A) ≤ Nat.log 2 (Nat.card F) :=
      Nat.log_mono_right hcard_le
    refine ⟨gs', ?_, hbot⟩
    simp only [List.length_singleton] at hlen
    omega
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro gs B hBeq hBF hBneF hBcard
    by_cases hBbot : B = ⊥
    · exact ⟨gs, Nat.le_add_right _ _, hBeq ▸ hBbot⟩
    · have hB_not_norm : ¬ B.Normal := by
        intro hnorm
        rcases hF_min B hnorm hBF with rfl | rfl
        · exact hBbot rfl
        · exact hBneF rfl
      have hex : ∃ g ∈ gs, ∃ x : P, ¬ B ≤ (A.map (MulAut.conj (x * g)).toMonoidHom) := by
        by_contra hall
        push Not at hall
        apply hB_not_norm
        refine ⟨fun b hb x => ?_⟩
        rw [hBeq]
        refine Subgroup.mem_iInf.mpr fun g => Subgroup.mem_iInf.mpr fun hg => ?_
        have hmem := hall g hg x⁻¹ hb
        rcases hmem with ⟨a, haA, haeq⟩
        refine ⟨a, haA, ?_⟩
        have hval : (x⁻¹ * g) * a * (x⁻¹ * g)⁻¹ = b := haeq
        change g * a * g⁻¹ = x * b * x⁻¹
        calc
          g * a * g⁻¹ = x * ((x⁻¹ * g) * a * (x⁻¹ * g)⁻¹) * x⁻¹ := by group
          _ = x * b * x⁻¹ := by rw [hval]
      rcases hex with ⟨g, _, x, hnotle⟩
      let B' : Subgroup P := B ⊓ A.map (MulAut.conj (x * g)).toMonoidHom
      have hB'_strict : B' < B := lt_of_le_of_ne inf_le_left fun heq => hnotle (heq ▸ inf_le_right)
      have hdvd : Nat.card B' ∣ Nat.card B := Subgroup.card_dvd_of_le inf_le_left
      have hlt_card : Nat.card B' < Nat.card B := subgroup_card_lt_of_lt hB'_strict
      have hB'_card_pos : 0 < Nat.card B' := by
        rw [Nat.card_eq_fintype_card]; exact Fintype.card_pos
      have hhalf : 2 * Nat.card B' ≤ Nat.card B := by
        rcases hdvd with ⟨q, hq⟩
        have hq_ge : 2 ≤ q := by
          rcases q with _ | _ | q
          · rw [mul_zero] at hq; omega
          · rw [Nat.zero_add, mul_one] at hq; omega
          · exact Nat.le_add_left 2 q
        calc
          2 * Nat.card B' = Nat.card B' * 2 := mul_comm _ _
          _ ≤ Nat.card B' * q := Nat.mul_le_mul_left _ hq_ge
          _ = Nat.card B := hq.symm
      have hlog_step : Nat.log 2 (Nat.card B') + 1 ≤ Nat.log 2 (Nat.card B) := by
        have h1 : Nat.log 2 (2 * Nat.card B') = Nat.log 2 (Nat.card B') + 1 := by
          rw [mul_comm, Nat.log_mul_base (by norm_num) hB'_card_pos.ne']
        rw [← h1]
        exact Nat.log_mono_right hhalf
      have hB'_eq : B' = ⨅ h ∈ (x * g) :: gs, A.map (MulAut.conj h).toMonoidHom := by
        rw [show (⨅ h ∈ (x * g) :: gs, A.map (MulAut.conj h).toMonoidHom) =
            A.map (MulAut.conj (x * g)).toMonoidHom ⊓ ⨅ h ∈ gs, A.map (MulAut.conj h).toMonoidHom by
          simp [iInf_or, iInf_inf_eq]]
        rw [← hBeq, inf_comm]
      have hB'_neF : B' ≠ F := fun h => hBneF (le_antisymm hBF (h ▸ inf_le_left))
      obtain ⟨gs', hlen', hbot'⟩ := ih (Nat.card B') (lt_of_lt_of_le hlt_card hBcard)
        ((x * g) :: gs) B' hB'_eq (inf_le_left.trans hBF) hB'_neF le_rfl
      refine ⟨gs', ?_, hbot'⟩
      simp only [List.length_cons] at hlen'
      omega

/-- Every nontrivial finite group has a maximal proper normal subgroup whose quotient is simple. -/
theorem exists_maximal_proper_normal {F : Type*} [Group F] [Fintype F]
    (hF : 1 < Fintype.card F) :
    ∃ A : Subgroup F, A.Normal ∧ A < ⊤ ∧
      ∀ N : Subgroup F, N.Normal → A ≤ N → N = A ∨ N = ⊤ := by
  classical
  let propNorm : Finset (Subgroup F) := Finset.univ.filter (fun N : Subgroup F => N.Normal ∧ N < ⊤)
  have hbot_mem : (⊥ : Subgroup F) ∈ propNorm := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, inferInstance, lt_top_iff_ne_top.mpr ?_⟩
    intro htop
    have h1 : Nat.card (⊥ : Subgroup F) = Nat.card (⊤ : Subgroup F) :=
      congrArg (fun H : Subgroup F => Nat.card H) htop
    rw [Nat.card_eq_fintype_card, Fintype.card_unique, Nat.card_eq_fintype_card,
      Fintype.card_congr Subgroup.topEquiv.toEquiv] at h1
    omega
  obtain ⟨A, hA_mem, hA_max⟩ :=
    Finset.exists_max_image propNorm (fun N : Subgroup F => Nat.card N) ⟨⊥, hbot_mem⟩
  have hA_spec := (Finset.mem_filter.mp hA_mem).2
  refine ⟨A, hA_spec.1, hA_spec.2, fun N hN_norm hAN => ?_⟩
  by_cases hNtop : N = ⊤
  · exact Or.inr hNtop
  · left
    have hN_mem : N ∈ propNorm :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ N, hN_norm, lt_top_iff_ne_top.mpr hNtop⟩
    have hcard_le : Nat.card N ≤ Nat.card A := hA_max N hN_mem
    by_contra hneA
    have hlt : Nat.card A < Nat.card N := subgroup_card_lt_of_lt (lt_of_le_of_ne hAN (Ne.symm hneA))
    omega

/-- The quotient of a finite group by a maximal proper normal subgroup is simple. -/
theorem isSimpleGroup_quotient_of_maximal_normal {F : Type*} [Group F]
    (A : Subgroup F) [A.Normal] (hAlt : A < ⊤)
    (hmax : ∀ N : Subgroup F, N.Normal → A ≤ N → N = A ∨ N = ⊤) :
    IsSimpleGroup (F ⧸ A) := by
  have : Nontrivial (F ⧸ A) := by
    have hne : A ≠ ⊤ := hAlt.ne
    obtain ⟨g, hg⟩ : ∃ g : F, g ∉ A := by
      by_contra hall
      push Not at hall
      exact hne (eq_top_iff.mpr fun g _ => hall g)
    refine ⟨⟨QuotientGroup.mk g, 1, fun heq => hg ?_⟩⟩
    exact (QuotientGroup.eq_one_iff g).mp heq
  refine ⟨fun H hH => ?_⟩
  let N : Subgroup F := H.comap (QuotientGroup.mk' A)
  have hN_norm : N.Normal := hH.comap (QuotientGroup.mk' A)
  have hAN : A ≤ N := by
    intro a ha
    change (QuotientGroup.mk a : F ⧸ A) ∈ H
    rw [(QuotientGroup.eq_one_iff a).mpr ha]
    exact H.one_mem
  rcases hmax N hN_norm hAN with hNA | hNtop
  · left
    ext q
    induction q using QuotientGroup.induction_on with
    | H g =>
      simp only [Subgroup.mem_bot]
      constructor
      · intro hq
        have hgN : g ∈ N := hq
        rw [hNA] at hgN
        exact (QuotientGroup.eq_one_iff g).mpr hgN
      · intro h1
        rw [h1]
        exact H.one_mem
  · right
    ext q
    induction q using QuotientGroup.induction_on with
    | H g =>
      simp only [Subgroup.mem_top, iff_true]
      have hgN : g ∈ N := hNtop ▸ Subgroup.mem_top g
      exact hgN

/-- Every finite group `P` has a chief series of length `r ≤ Nat.log 2 |P|`:
a descending chain `P_0 = ⊤ ≥ P_1 ≥ ... ≥ P_r = ⊥` of subgroups normal in `P`
such that no normal subgroup of `P` lies strictly between `P_{j+1}` and `P_j`. -/
theorem exists_chief_series {P : Type*} [Group P] [Fintype P] :
    ∃ (r : ℕ) (S : Fin (r + 1) → Subgroup P),
      r ≤ Nat.log 2 (Fintype.card P) ∧
      S 0 = ⊤ ∧
      S ⟨r, Nat.lt_succ_self r⟩ = ⊥ ∧
      (∀ j, (S j).Normal) ∧
      (∀ j : Fin r, S ⟨j.1 + 1, by omega⟩ ≤ S ⟨j.1, by omega⟩) ∧
      (∀ j : Fin r, ∀ N : Subgroup P, N.Normal →
        S ⟨j.1 + 1, by omega⟩ ≤ N → N ≤ S ⟨j.1, by omega⟩ →
        N = S ⟨j.1 + 1, by omega⟩ ∨ N = S ⟨j.1, by omega⟩) := by
  classical
  suffices h : ∀ (n : ℕ) (K : Subgroup P), K.Normal → Nat.card K ≤ n →
      ∃ (r : ℕ) (S : Fin (r + 1) → Subgroup P),
        r ≤ Nat.log 2 (Nat.card K) ∧
        S 0 = K ∧
        S ⟨r, Nat.lt_succ_self r⟩ = ⊥ ∧
        (∀ j, (S j).Normal) ∧
        (∀ j : Fin r, S ⟨j.1 + 1, by omega⟩ ≤ S ⟨j.1, by omega⟩) ∧
        (∀ j : Fin r, ∀ N : Subgroup P, N.Normal →
          S ⟨j.1 + 1, by omega⟩ ≤ N → N ≤ S ⟨j.1, by omega⟩ →
          N = S ⟨j.1 + 1, by omega⟩ ∨ N = S ⟨j.1, by omega⟩) by
    have htop : Nat.card (⊤ : Subgroup P) = Fintype.card P := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_congr Subgroup.topEquiv.toEquiv
    obtain ⟨r, S, hr, h0, hlast, hnorm, hanti, hmin⟩ := h (Fintype.card P) ⊤ inferInstance htop.le
    rw [htop] at hr
    exact ⟨r, S, hr, h0, hlast, hnorm, hanti, hmin⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro K hKnorm hKcard
    by_cases hKbot : K = ⊥
    · refine ⟨0, fun _ => ⊥, Nat.zero_le _, hKbot.symm, rfl, fun _ => inferInstance,
        fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩
    · let properSub : Finset (Subgroup P) :=
        Finset.univ.filter (fun N : Subgroup P => N.Normal ∧ N < K)
      have hbot_mem : (⊥ : Subgroup P) ∈ properSub :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, inferInstance, lt_of_le_of_ne bot_le (Ne.symm hKbot)⟩
      obtain ⟨M, hM_mem, hM_max⟩ :=
        Finset.exists_max_image properSub (fun N : Subgroup P => Nat.card N) ⟨⊥, hbot_mem⟩
      have hM_spec := (Finset.mem_filter.mp hM_mem).2
      have hM_norm : M.Normal := hM_spec.1
      have hM_lt : M < K := hM_spec.2
      have hM_card_lt : Nat.card M < Nat.card K := subgroup_card_lt_of_lt hM_lt
      have hM_dvd : Nat.card M ∣ Nat.card K := Subgroup.card_dvd_of_le hM_lt.le
      have hM_pos : 0 < Nat.card M := by rw [Nat.card_eq_fintype_card]; exact Fintype.card_pos
      have hM_half : 2 * Nat.card M ≤ Nat.card K := by
        rcases hM_dvd with ⟨q, hq⟩
        have hq2 : 2 ≤ q := by
          rcases q with _ | _ | q
          · rw [mul_zero] at hq; omega
          · rw [Nat.zero_add, mul_one] at hq; omega
          · exact Nat.le_add_left 2 q
        calc
          2 * Nat.card M = Nat.card M * 2 := mul_comm _ _
          _ ≤ Nat.card M * q := Nat.mul_le_mul_left _ hq2
          _ = Nat.card K := hq.symm
      have hlog_step : Nat.log 2 (Nat.card M) + 1 ≤ Nat.log 2 (Nat.card K) := by
        have h1 : Nat.log 2 (2 * Nat.card M) = Nat.log 2 (Nat.card M) + 1 := by
          rw [mul_comm, Nat.log_mul_base (by norm_num) hM_pos.ne']
        rw [← h1]
        exact Nat.log_mono_right hM_half
      obtain ⟨r, S, hr, h0, hlast, hnorm, hanti, hmin⟩ :=
        ih (Nat.card M) (lt_of_lt_of_le hM_card_lt hKcard) M hM_norm le_rfl
      let S' : Fin (r + 1 + 1) → Subgroup P := fun j =>
        if hj : j.1 = 0 then K else S ⟨j.1 - 1, by omega⟩
      refine ⟨r + 1, S', by omega, by simp [S'], ?_, ?_, ?_, ?_⟩
      · simp [S', hlast]
      · intro j
        dsimp only [S']
        split_ifs
        · exact hKnorm
        · exact hnorm _
      · intro j
        by_cases hj : j.1 = 0
        · simp [S', hj, h0, hM_lt.le]
        · have hj1 : j.1 + 1 ≠ 0 := by omega
          simp only [S', hj, hj1, ↓reduceDIte]
          have hsub : j.1 + 1 - 1 = (j.1 - 1) + 1 := by omega
          simpa [hsub] using hanti ⟨j.1 - 1, by omega⟩
      · intro j N hNnorm hlo hhi
        by_cases hj : j.1 = 0
        · have hS0 : S' ⟨j.1, by omega⟩ = K := by simp [S', hj]
          have hS1 : S' ⟨j.1 + 1, by omega⟩ = M := by
            simp only [S', hj, Nat.zero_add, one_ne_zero, ↓reduceDIte, Nat.sub_self]
            exact h0
          rw [hS0] at hhi ⊢
          rw [hS1] at hlo ⊢
          by_cases hNK : N = K
          · exact Or.inr hNK
          · left
            have hN_mem : N ∈ properSub :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ N, hNnorm, lt_of_le_of_ne hhi hNK⟩
            have hcard_le : Nat.card N ≤ Nat.card M := hM_max N hN_mem
            by_contra hneM
            have hlt : Nat.card M < Nat.card N :=
              subgroup_card_lt_of_lt (lt_of_le_of_ne hlo (Ne.symm hneM))
            omega
        · have hj1 : j.1 + 1 ≠ 0 := by omega
          simp only [S', hj, hj1, ↓reduceDIte] at hlo hhi ⊢
          have hsub : j.1 + 1 - 1 = (j.1 - 1) + 1 := by omega
          simpa [hsub] using hmin ⟨j.1 - 1, by omega⟩ N hNnorm
            (by simpa [hsub] using hlo) hhi

end ChiefConjugateSeparation

end PermExpanders
