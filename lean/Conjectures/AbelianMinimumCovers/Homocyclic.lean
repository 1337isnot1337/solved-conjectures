import Conjectures.AbelianMinimumCovers.Basic
import Conjectures.AbelianMinimumCovers.Hall
import Conjectures.AbelianMinimumCovers.ProductBound
import Mathlib.GroupTheory.Schreier

/-!
# The lower bound from homocyclic subgroups

This file proves Lemma 3 of the written proof in a general form that `Families` uses for Theorem 3.
The induction uses
only that certain normal subgroups of exponent `p` exist, so it is stated for a class `Φ` of groups
with this property (`NormalizationClass`). It is applied to the finite `p`-groups with the bound
`p - 1` on the rank (by Lemma 2) and to the abelian `p`-groups without any bound on the rank.
-/

namespace AbelianMinimumCovers

open Subgroup

universe u

/-- A class of groups that is closed under quotients and in which every elementary abelian subgroup
of order `p ^ n`, `n ≤ R`, can be replaced by a normal subgroup of the same order and of exponent
dividing `p`. -/
structure NormalizationClass (p R : ℕ) (Φ : ∀ (G : Type u) [Group G], Prop) : Prop where
  quotient : ∀ (G : Type u) [Group G] [Finite G] (N : Subgroup G) [N.Normal], Φ G → Φ (G ⧸ N)
  normalize : ∀ (G : Type u) [Group G] [Finite G], Φ G → ∀ n ≤ R, ∀ E : Subgroup G,
    IsElementary p E → Nat.card E = p ^ n →
      ∃ N : Subgroup G, N.Normal ∧ Nat.card N = p ^ n ∧ ∀ x ∈ N, x ^ p = 1

/-- `G` has an abelian section `C_{p^i} ^ s`. -/
def HasSection (p i s : ℕ) (G : Type u) [Group G] : Prop :=
  ∃ (B : Type) (_ : CommGroup B) (_ : Finite B) (j : B →* G) (φ : B →* (Fin s → C (p ^ i))),
    Function.Surjective φ ∧ j.ker ≤ φ.ker

lemma HasSection.of_embeds {p i s : ℕ} (hp : p.Prime) {G : Type u} [Group G]
    (h : Embeds (Fin s → C (p ^ i)) G) : HasSection p i s G := by
  obtain ⟨φ, hφ⟩ := h
  have : NeZero (p ^ i) := ⟨(pow_pos hp.pos i).ne'⟩
  have : Finite (C (p ^ i)) := inferInstanceAs (Finite (ZMod (p ^ i)))
  exact ⟨Fin s → C (p ^ i), inferInstance, inferInstance, φ, MonoidHom.id _, fun x => ⟨x, rfl⟩, by
    rw [(MonoidHom.ker_eq_bot_iff φ).2 hφ]; exact bot_le⟩

/-- Sections survive a quotient by a subgroup of exponent `p`, with one factor `p` lost. -/
lemma HasSection.quotient {p i s : ℕ} (hp : p.Prime) {G : Type u} [Group G]
    (h : HasSection p (i + 1) s G) (N : Subgroup G) [N.Normal] (hN : ∀ x ∈ N, x ^ p = 1) :
    HasSection p i s (G ⧸ N) := by
  obtain ⟨B, _, _, j, φ, hφ, hker⟩ := h
  let ρ : C (p ^ (i + 1)) →* C (p ^ i) :=
    AddMonoidHom.toMultiplicative (ZMod.castHom (pow_dvd_pow p (Nat.le_succ i)) (ZMod (p ^ i)))
  have hρs : Function.Surjective ρ := ZMod.ringHom_surjective
    (ZMod.castHom (pow_dvd_pow p (Nat.le_succ i)) (ZMod (p ^ i)))
  have hρ : ∀ x, x ^ p = 1 → ρ x = 1 := by
    intro x hx
    obtain ⟨n, hn⟩ : ∃ n : ℤ, (n : ZMod (p ^ (i + 1))) = Multiplicative.toAdd x :=
      ZMod.intCast_surjective _
    have h1 : ((p * n : ℤ) : ZMod (p ^ (i + 1))) = 0 := by
      have h2 : p • Multiplicative.toAdd x = 0 := hx
      rw [← hn, nsmul_eq_mul] at h2
      push_cast
      exact h2
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
    have h3 : ((p ^ i : ℕ) : ℤ) ∣ n := by
      push_cast at h1 ⊢
      rw [pow_succ, mul_comm] at h1
      exact Int.dvd_of_mul_dvd_mul_left (by exact_mod_cast hp.ne_zero) h1
    show (ZMod.castHom (pow_dvd_pow p (Nat.le_succ i)) (ZMod (p ^ i))) (Multiplicative.toAdd x) = 0
    rw [← hn, map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact h3
  let ρ' : (Fin s → C (p ^ (i + 1))) →* (Fin s → C (p ^ i)) :=
    MonoidHom.mk' (fun x k => ρ (x k)) (fun x y => by ext k; simp)
  refine ⟨B, inferInstance, inferInstance, (QuotientGroup.mk' N).comp j, ρ'.comp φ, ?_, ?_⟩
  · refine Function.Surjective.comp (g := ρ') (fun y => ?_) hφ
    choose x hx using fun k => hρs (y k)
    exact ⟨x, funext hx⟩
  · intro b hb
    have h1 : j b ∈ N := (QuotientGroup.eq_one_iff (j b)).1 hb
    have h2 : b ^ p ∈ j.ker := by rw [MonoidHom.mem_ker, map_pow]; exact hN _ h1
    have h3 := hker h2
    rw [MonoidHom.mem_ker, map_pow] at h3
    show ρ' (φ b) = 1
    funext k
    exact hρ _ (congrFun h3 k)

/-- A section `C_p ^ s` gives an elementary abelian subgroup of order `p ^ s`. -/
lemma HasSection.exists_elementary {p s : ℕ} [Fact p.Prime] {G : Type u} [Group G] [Finite G]
    (h : HasSection p 1 s G) : ∃ E : Subgroup G, IsElementary p E ∧ Nat.card E = p ^ s := by
  have hp := Fact.out (p := p.Prime)
  obtain ⟨B, _, _, j, φ, hφ, hker⟩ := h
  have hcomm : ∀ a ∈ j.range, ∀ b ∈ j.range, a * b = b * a := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    rw [← map_mul, ← map_mul, mul_comm]
  let _ : CommGroup j.range := { (inferInstance : Group j.range) with
    mul_comm := fun a b => Subtype.ext (hcomm a a.2 b b.2) }
  -- the surjection factors through the image of `j`
  let ψ : j.range →* (Fin s → C (p ^ 1)) :=
    j.rangeRestrict.liftOfSurjective j.rangeRestrict_surjective
      ⟨φ, by rw [MonoidHom.ker_rangeRestrict]; exact hker⟩
  have hψ : Function.Surjective ψ := by
    intro y
    obtain ⟨b, rfl⟩ := hφ y
    exact ⟨j.rangeRestrict b, MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _⟩
  let P : j.range →* j.range := powMonoidHom p
  have h1 : P.range ≤ ψ.ker := by
    rintro _ ⟨a, rfl⟩
    show ψ (a ^ p) = 1
    rw [map_pow]
    funext k
    show p • Multiplicative.toAdd (ψ a k) = 0
    rw [nsmul_eq_mul]
    have : ((p : ℕ) : ZMod (p ^ 1)) = 0 := by
      rw [ZMod.natCast_eq_zero_iff, pow_one]
    rw [this, zero_mul]
  have h2 : Nat.card (Fin s → C (p ^ 1)) = p ^ s := by
    rw [card_pi_C p (fun _ => 1)]; simp
  have h3 : p ^ s * Nat.card ψ.ker = Nat.card j.range := by
    rw [← h2, ← Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective ψ hψ).toEquiv]
    exact (card_eq_card_quotient_mul_card_subgroup _).symm
  have h4 : Nat.card P.range * Nat.card P.ker = Nat.card j.range := by
    rw [← index_ker, mul_comm, card_mul_index]
  have h5 : p ^ s ≤ Nat.card P.ker := by
    have h6 : Nat.card P.range ≤ Nat.card ψ.ker := Nat.le_of_dvd Nat.card_pos (card_dvd_of_le h1)
    have h7 : p ^ s * Nat.card ψ.ker ≤ Nat.card P.ker * Nat.card ψ.ker := by
      rw [h3, ← h4, mul_comm]
      exact Nat.mul_le_mul_left _ h6
    exact Nat.le_of_mul_le_mul_right h7 Nat.card_pos
  have h6 : ∀ a ∈ P.ker, a ^ p = 1 := fun a ha => ha
  have h7 : IsPGroup p P.ker := fun a => ⟨1, Subtype.ext (by simpa using h6 a a.2)⟩
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 h7
  have h8 : p ^ s ∣ Nat.card P.ker := by
    rw [hn] at h5 ⊢
    exact pow_dvd_pow p ((Nat.pow_le_pow_iff_right hp.one_lt).1 h5)
  obtain ⟨E, hE, -, hEP⟩ := Sylow.exists_subgroup_card_pow_prime_le_le hp (n := s) (H := ⊥)
    (L := P.ker) (by simp) h8 bot_le
  refine ⟨E.map j.range.subtype, ⟨?_, ?_⟩, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    simpa using congrArg Subtype.val (h6 a (hEP ha))
  · rintro _ ⟨a, _, rfl⟩ _ ⟨b, _, rfl⟩
    exact hcomm a a.2 b b.2
  · rw [card_map_of_injective j.range.subtype_injective, hE]

/-- **Lemma 3**, for a class of groups with the normalization property. -/
theorem card_ge_of_sections {p R : ℕ} [Fact p.Prime] {Φ : ∀ (G : Type u) [Group G], Prop}
    (hΦ : NormalizationClass p R Φ) (e : ℕ) : ∀ (s : ℕ → ℕ), (∀ i < e, s i ≤ R) →
      ∀ (G : Type u) [Group G] [Finite G], Φ G → (∀ i < e, HasSection p (i + 1) (s i) G) →
        p ^ ∑ i ∈ Finset.range e, s i ≤ Nat.card G := by
  induction e with
  | zero => intro s _ G _ _ _ _; simpa using Nat.one_le_iff_ne_zero.2 Nat.card_pos.ne'
  | succ e ih =>
    intro s hs G _ _ hG h
    obtain ⟨E, hE, hEc⟩ := (h 0 (Nat.succ_pos e)).exists_elementary
    obtain ⟨N, _, hNc, hN⟩ := hΦ.normalize G hG (s 0) (hs 0 (Nat.succ_pos e)) E hE hEc
    have h1 := ih (fun i => s (i + 1)) (fun i hi => hs (i + 1) (by omega)) (G ⧸ N)
      (hΦ.quotient G N hG) (fun i hi => (h (i + 1) (by omega)).quotient Fact.out N hN)
    rw [Finset.sum_range_succ', pow_add, card_eq_card_quotient_mul_card_subgroup N, hNc]
    exact Nat.mul_le_mul_right _ h1

/-- Lemma 2 in the form used by the induction. -/
theorem normalizationClass_pGroup (p : ℕ) [Fact p.Prime] :
    NormalizationClass.{u} p (p - 1) (fun G _ => IsPGroup p G) where
  quotient _ _ _ N _ h := h.to_quotient N
  normalize G _ _ h _ hn E hE hEc := exists_normal_of_exponent_prime hn _ G rfl h E hEc hE.pow_eq

/-- In abelian groups every subgroup is normal. -/
theorem normalizationClass_abelian (p R : ℕ) :
    NormalizationClass.{u} p R (fun G _ => ∀ a b : G, a * b = b * a) where
  quotient G _ _ N _ h := by
    rintro ⟨a⟩ ⟨b⟩
    exact congrArg (QuotientGroup.mk (s := N)) (h a b)
  normalize G _ _ h n _ E hE hEc :=
    ⟨E, ⟨fun a ha g => by rwa [h g a, mul_inv_cancel_right]⟩, hEc, hE.pow_eq⟩

/-- **Lemma 3** of the written proof. -/
theorem card_ge_of_homocyclic {p : ℕ} [Fact p.Prime] (e : ℕ) (s : ℕ → ℕ)
    (hs : ∀ i < e, s i ≤ p - 1) (G : Type u) [Group G] [Finite G] (hG : IsPGroup p G)
    (h : ∀ i < e, Embeds (Fin (s i) → C (p ^ (i + 1))) G) :
    p ^ ∑ i ∈ Finset.range e, s i ≤ Nat.card G :=
  card_ge_of_sections (normalizationClass_pGroup p) e s hs G hG fun i hi =>
    HasSection.of_embeds Fact.out (h i hi)

end AbelianMinimumCovers
