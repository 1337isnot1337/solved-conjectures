import Conjectures.PermExpandersGroupTools
import Conjectures.PermExpandersMatrixRound
import Conjectures.PermExpandersCollision
import Conjectures.PermExpandersWalkOp
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Short Lists with Sign Control and Inverse-Pair Weight Correction (`rounding.md` §§3–4)

Formalizes the remainder of `results/permutation-group-expanders/rounding.md`:
1. Polynomial-size subgroup-or-segment theorem (`exists_large_order_or_poly_subgroup`):
   under `FeitThompsonOddOrder` (`rounding.md` §3.1, `sources.md`), any finite group `G`
   with `|G| > 2 * L^4` (`L ≥ 2`) has either an element of order `≥ L` or a subgroup of
   order in `[L, 2 * L^4]` (proved via `brauer_fowler_centralizer` + `exists_maximal_proper_normal`).
   (Note: for any fixed `ε`, `PermExpandersGroupTools.exists_large_order_or_medium_subgroup`
   already gives the Feit–Thompson-free alternative for `|G| ≥ L^L`!)
2. Hermitian-dilation signing (`sign_control_hermitian_dilation`):
   given `q` real orthogonal/permutation `D × D` matrices `U_i`, `matrix_rounding_estimate`
   on the `2 D × 2 D` Hermitian dilation `± [[0, U_i], [U_iᵀ, 0]]` produces signs `σ_i ∈ {±1}`
   with `‖∑ σ_i U_i‖_op ≤ θ * q + Real.log (4 * D) / θ`.
3. `sign_control_subgroup` and `sign_control_segment` (`rounding.md` §3.2):
   - Subgroup case (`L ≤ |H| ≤ D`): lifts `L²(H)` signing to ALL of `L²(G)` by coset decomposition.
   - Cyclic segment case (`L ≤ orderOf g`): lifts `2 L × 2 L` cyclic-shift signing to unit-circle
     polynomial bound `|P(z)| ≤ √2 B` and thence to ALL of `L²(G)` via discrete Fourier analysis
     on `<g>`-orbits!
4. `weight_correction_symmetric_finset` (`rounding.md` §4):
   given `T = {z_w * a | w ∈ W, a ∈ A}` of exact cardinality `M * L` with `FinsetHasBias T η`
   and rowwise sign control `≤ η * L` on `A`, applies `sign_correction_identity` to build an
   inverse-closed set `S : Finset G` with `||S| - M * L| ≤ η * M * L` and
   `FinsetHasBias S (2 * η / (1 - η))`!
-/

namespace PermExpanders

open scoped BigOperators Matrix

/-! ## 1. Polynomial Subgroup-or-Segment Theorem under Feit–Thompson (`rounding.md` §3.1) -/

section PolynomialSubgroupOrSegment

/-- Published external input (`rounding.md` §3.1, `sources.md`, Feit–Thompson Odd Order Theorem):
every finite nonabelian simple group has even order. -/
def FeitThompsonOddOrder : Prop :=
  ∀ (Q : Type) [Group Q] [Fintype Q],
    IsSimpleGroup Q → (∃ a b : Q, a * b ≠ b * a) → Even (Fintype.card Q)

/-- **Polynomial Subgroup-or-Segment Theorem (`rounding.md` §3.1):**
Under `FeitThompsonOddOrder`, if `|G| ≥ L` (`L ≥ 2`), then either `G` has an element of order
`≥ L`, or `G` has a subgroup `H` with `L ≤ |H| ≤ 2 * L^4`! -/
theorem exists_large_order_or_poly_subgroup (hFT : FeitThompsonOddOrder)
    {G : Type} [Group G] [Fintype G]
    (L : ℕ) (hL : 2 ≤ L) (hcard : L ≤ Fintype.card G) :
    (∃ g : G, L ≤ orderOf g) ∨
    (∃ H : Subgroup G, L ≤ Nat.card H ∧ Nat.card H ≤ 2 * L ^ 4) := by
  classical
  -- Strong induction on `n = Nat.card H` for subgroups `H ≤ G` with `L ≤ Nat.card H`!
  suffices h : ∀ (n : ℕ) (H : Subgroup G), Nat.card H ≤ n → L ≤ Nat.card H →
      (∃ g : G, L ≤ orderOf g) ∨
      (∃ K : Subgroup G, L ≤ Nat.card K ∧ Nat.card K ≤ 2 * L ^ 4) by
    have htop : Nat.card (⊤ : Subgroup G) = Fintype.card G := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_congr Subgroup.topEquiv.toEquiv
    exact h (Fintype.card G) ⊤ htop.le (htop ▸ hcard)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro H hHn hHL
    by_cases hsmall : Nat.card H ≤ 2 * L ^ 4
    · exact Or.inr ⟨H, hHL, hsmall⟩
    · push Not at hsmall
      have hH_gt1 : 1 < Fintype.card H := by
        rw [← Nat.card_eq_fintype_card]; omega
      obtain ⟨B, hBnorm, hBlt, hBmax⟩ := exists_maximal_proper_normal hH_gt1
      have : B.Normal := hBnorm
      by_cases hBL : L ≤ Nat.card B
      · -- Descend to `B.map H.subtype < H`!
        have hBcard_lt : Nat.card B < Nat.card H := by
          have h1 := subgroup_card_lt_of_lt hBlt
          have htop : Nat.card (⊤ : Subgroup H) = Nat.card H := by
            rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
            exact Fintype.card_congr Subgroup.topEquiv.toEquiv
          rwa [htop] at h1
        let B' : Subgroup G := B.map H.subtype
        have hB'_card : Nat.card B' = Nat.card B :=
          Nat.card_congr (B.equivMapOfInjective H.subtype Subtype.val_injective).toEquiv.symm
        exact ih (Nat.card B') (by omega) B' le_rfl (by omega)
      · push Not at hBL
        -- Simple quotient `Q = H ⧸ B` has order `s = |H| / |B| > 2 * L^3`!
        let Q := H ⧸ B
        have : IsSimpleGroup Q := isSimpleGroup_quotient_of_maximal_normal B hBlt hBmax
        have hmul_card : Fintype.card Q * Nat.card B = Nat.card H := by
          have h1 := Subgroup.card_mul_index B
          rw [Subgroup.index_eq_card] at h1
          rw [← Nat.card_eq_fintype_card (α := Q)]
          change Nat.card (H ⧸ B) * Nat.card B = Nat.card H
          linarith
        have hQ_gt : 2 * L ^ 3 < Fintype.card Q := by
          have hBpos : 0 < Nat.card B := by rw [Nat.card_eq_fintype_card]; exact Fintype.card_pos
          nlinarith
        by_cases hcomm : ∀ a b : Q, a * b = b * a
        · -- Abelian simple group `Q` is cyclic of prime order `|Q| > 2 L^3 ≥ L`: pick any `q ≠ 1`,
          -- lift to `h ∈ H`; then `orderOf q = |Q| ≥ L` divides `orderOf h.1`!
          left
          have hQ_gt1 : 1 < Fintype.card Q := by nlinarith
          have : Nontrivial Q := Fintype.one_lt_card_iff_nontrivial.mp hQ_gt1
          obtain ⟨q, hq1⟩ := exists_ne (1 : Q)
          have hcyc_top : Subgroup.zpowers q = ⊤ := by
            have hnorm_z : (Subgroup.zpowers q).Normal :=
              ⟨fun a ha g => by rw [hcomm g a, mul_inv_cancel_right]; exact ha⟩
            rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.zpowers q) with hbot | htop
            · exfalso
              have : q ∈ (⊥ : Subgroup Q) := hbot ▸ Subgroup.mem_zpowers q
              exact hq1 (Subgroup.mem_bot.mp this)
            · exact htop
          have hord_q : orderOf q = Fintype.card Q := by
            rw [← Nat.card_zpowers, hcyc_top, Nat.card_eq_fintype_card]
            exact Fintype.card_congr Subgroup.topEquiv.toEquiv
          obtain ⟨h, hhq⟩ := QuotientGroup.mk_surjective q
          refine ⟨h.1, ?_⟩
          have hdvd : orderOf q ∣ orderOf h := by
            rw [← hhq]
            exact orderOf_map_dvd (QuotientGroup.mk' B) h
          have hord_eq : orderOf h.1 = orderOf h := Subgroup.orderOf_coe h
          have hord_pos : 0 < orderOf h := orderOf_pos h
          have hle : orderOf q ≤ orderOf h := Nat.le_of_dvd hord_pos hdvd
          rw [hord_eq]
          have hLsq : 4 ≤ L * L := by nlinarith
          have hL3 : L ≤ 2 * L ^ 3 := by
            have hpow : L ^ 3 = L * (L * L) := by ring
            nlinarith
          omega
        · -- Nonabelian simple `Q`: by Feit–Thompson, `2 ∣ |Q|`, so `Q` has an involution `t`!
          push Not at hcomm
          have hQ_even : Even (Fintype.card Q) := hFT Q inferInstance hcomm
          have h2dvd : 2 ∣ Fintype.card Q := even_iff_two_dvd.mp hQ_even
          have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
          obtain ⟨t, ht_ord⟩ := exists_prime_orderOf_dvd_card 2 h2dvd
          have ht1 : t ≠ 1 := by
            intro h1; rw [h1, orderOf_one] at ht_ord; omega
          -- Check if some nonidentity `g ∈ Q` has `L ≤ |C_Q(g)|`!
          have hex_cent : ∃ g : Q, g ≠ 1 ∧ L ≤ Nat.card (Subgroup.centralizer ({g} : Set Q)) := by
            by_contra hall
            push Not at hall
            -- Let `C` be the conjugacy class of `t` in `Q`; every `x ∈ C` is an involution!
            let C : Finset Q := Finset.univ.image fun u : Q => u * t * u⁻¹
            have hC_inv : ∀ x ∈ C, x * x = 1 := by
              intro x hx
              rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
              have ht2 : t * t = 1 := by
                have := pow_orderOf_eq_one t
                rw [ht_ord, sq] at this; exact this
              calc
                (u * t * u⁻¹) * (u * t * u⁻¹) = u * (t * t) * u⁻¹ := by group
                _ = 1 := by rw [ht2]; group
            -- Orbit-stabilizer: `|C| * |C_Q(t)| = |Q|`!
            have horb : C.card * Nat.card (Subgroup.centralizer ({t} : Set Q)) = Fintype.card Q := by
              have hfib : ∀ x ∈ C, (Finset.univ.filter fun u : Q => u * t * u⁻¹ = x).card =
                  Nat.card (Subgroup.centralizer ({t} : Set Q)) := by
                intro x hx
                rcases Finset.mem_image.mp hx with ⟨u₀, _, rfl⟩
                rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
                symm
                refine Finset.card_bij (fun (z : Subgroup.centralizer ({t} : Set Q)) _ => u₀ * z.1)
                  ?_ ?_ ?_
                · intro z _
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  have hz : t * z.1 = z.1 * t := z.2 t (Set.mem_singleton t)
                  calc
                    u₀ * z.1 * t * (u₀ * z.1)⁻¹ = u₀ * (z.1 * t) * z.1⁻¹ * u₀⁻¹ := by group
                    _ = u₀ * (t * z.1) * z.1⁻¹ * u₀⁻¹ := by rw [← hz]
                    _ = u₀ * t * u₀⁻¹ := by group
                · intro z₁ _ z₂ _ heq; ext; exact mul_left_cancel heq
                · intro u hu
                  have heq : u * t * u⁻¹ = u₀ * t * u₀⁻¹ := (Finset.mem_filter.mp hu).2
                  refine ⟨⟨u₀⁻¹ * u, ?_⟩, Finset.mem_univ _, by simp⟩
                  rw [Subgroup.mem_centralizer_iff]
                  intro w hw
                  rw [Set.mem_singleton_iff.mp hw]
                  calc
                    t * (u₀⁻¹ * u) = u₀⁻¹ * (u₀ * t * u₀⁻¹) * u := by group
                    _ = u₀⁻¹ * (u * t * u⁻¹) * u := by rw [← heq]
                    _ = (u₀⁻¹ * u) * t := by group
              have hsum := Finset.card_eq_sum_card_fiberwise (f := fun u : Q => u * t * u⁻¹)
                (s := (Finset.univ : Finset Q)) (t := C) (fun u _ => Finset.mem_image_of_mem _ (Finset.mem_univ u))
              rw [Finset.card_univ] at hsum
              rw [hsum, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
            have hct_lt : Nat.card (Subgroup.centralizer ({t} : Set Q)) < L := hall t ht1
            have hC_ge : 2 * L ^ 2 < C.card := by nlinarith
            have hbf : (Fintype.card Q - 1) * (L - 1) < C.card * (C.card - 1) := by
              have hct_le : Nat.card (Subgroup.centralizer ({t} : Set Q)) ≤ L - 1 := by omega
              have hQ_le : Fintype.card Q ≤ C.card * (L - 1) := by
                rw [← horb]; exact Nat.mul_le_mul_left C.card hct_le
              have h1 : (Fintype.card Q - 1) * (L - 1) ≤ C.card * (L - 1) * (L - 1) := by
                have : Fintype.card Q - 1 ≤ C.card * (L - 1) := by omega
                exact Nat.mul_le_mul_right (L - 1) this
              have h2 : (L - 1) * (L - 1) < C.card - 1 := by
                have hsq : (L - 1) * (L - 1) ≤ L ^ 2 := by
                  rw [sq]; exact Nat.mul_le_mul (Nat.sub_le L 1) (Nat.sub_le L 1)
                have hLsq : 4 ≤ L ^ 2 := by nlinarith
                omega
              have h3 : C.card * ((L - 1) * (L - 1)) < C.card * (C.card - 1) :=
                Nat.mul_lt_mul_of_pos_left h2 (by omega)
              nlinarith
            obtain ⟨g, hg1, hgl⟩ := brauer_fowler_centralizer C hC_inv L (by omega) hbf
            exact absurd (hall g hg1) (not_lt.mpr hgl)
          obtain ⟨g, hg1, hcg_ge⟩ := hex_cent
          -- Since `Q` is nonabelian simple, `Z(Q) = ⊥`, so `C_Q(g) < ⊤` is a PROPER subgroup of `Q`!
          have hcg_proper : Subgroup.centralizer ({g} : Set Q) < ⊤ := by
            rw [lt_top_iff_ne_top]
            intro htop
            have hgz : g ∈ Subgroup.center Q := by
              rw [Subgroup.mem_center_iff]
              intro u
              have hu : u ∈ Subgroup.centralizer ({g} : Set Q) := htop ▸ Subgroup.mem_top u
              exact (hu g (Set.mem_singleton g)).symm
            -- `Subgroup.center Q` is normal in `Q`; it cannot be `⊤` since `Q` is nonabelian, so `= ⊥`!
            rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center Q) with hbot | hctop
            · exact hg1 (Subgroup.mem_bot.mp (hbot ▸ hgz))
            · rcases hcomm with ⟨a, b, hab⟩
              have ha : a ∈ Subgroup.center Q := hctop ▸ Subgroup.mem_top a
              exact hab ((Subgroup.mem_center_iff.mp ha) b).symm
          -- Descend to the preimage `K = (C_Q(g).comap mk').map H.subtype < H`!
          let Ksub : Subgroup H := (Subgroup.centralizer ({g} : Set Q)).comap (QuotientGroup.mk' B)
          have hKsub_lt : Ksub < ⊤ := by
            rw [lt_top_iff_ne_top]
            intro htop
            apply hcg_proper.ne
            rw [eq_top_iff]
            intro q _
            obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective q
            have hh : h ∈ Ksub := htop ▸ Subgroup.mem_top h
            exact hh
          have hKsub_card_lt : Nat.card Ksub < Nat.card H := by
            have h1 := subgroup_card_lt_of_lt hKsub_lt
            have htop : Nat.card (⊤ : Subgroup H) = Nat.card H := by
              rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
              exact Fintype.card_congr Subgroup.topEquiv.toEquiv
            rwa [htop] at h1
          have hKsub_ge_L : L ≤ Nat.card Ksub := by
            have hsurj : Function.Surjective
                (fun x : Ksub => (⟨QuotientGroup.mk x.1, x.2⟩ : Subgroup.centralizer ({g} : Set Q))) := by
              rintro ⟨q, hq⟩
              obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective q
              exact ⟨⟨h, hq⟩, rfl⟩
            have hle : Nat.card (Subgroup.centralizer ({g} : Set Q)) ≤ Nat.card Ksub := by
              rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
              exact Fintype.card_le_of_surjective _ hsurj
            exact hcg_ge.trans hle
          let K : Subgroup G := Ksub.map H.subtype
          have hK_card : Nat.card K = Nat.card Ksub :=
            Nat.card_congr (Ksub.equivMapOfInjective H.subtype Subtype.val_injective).toEquiv.symm
          exact ih (Nat.card K) (by omega) K le_rfl (by omega)

end PolynomialSubgroupOrSegment

/-! ## 2. Hermitian-Dilation Signing (`rounding.md` §3.2) -/

section HermitianDilationSigning

/-- **Hermitian-Dilation Signing (`rounding.md` §3.2):**
Given `q` real `D × D` orthogonal/contraction matrices `U : Fin q → Matrix (Fin D) (Fin D) ℝ`
(`D ≥ 1`, `‖U i *ᵥ w‖ ≤ ‖w‖` and `‖(U i)ᵀ *ᵥ w‖ ≤ ‖w‖`), and `0 < θ ≤ 1`, under
`GoldenThompsonIneq` there exist signs `σ : Fin q → ℤ` (`σ i ∈ {1, -1}`) such that
`‖(∑ i, σ i • U i) *ᵥ w‖ ≤ (θ * q + Real.log (4 * D) / θ) * ‖w‖` for all `w : Fin D → ℝ`! -/
theorem sign_control_hermitian_dilation (hGT : GoldenThompsonIneq)
    {D q : ℕ} (hD : 1 ≤ D) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (U : Fin q → Matrix (Fin D) (Fin D) ℝ)
    (hU : ∀ i (w : Fin D → ℝ), (U i *ᵥ w) ⬝ᵥ (U i *ᵥ w) ≤ w ⬝ᵥ w)
    (hUt : ∀ i (w : Fin D → ℝ), ((U i)ᵀ *ᵥ w) ⬝ᵥ ((U i)ᵀ *ᵥ w) ≤ w ⬝ᵥ w) :
    ∃ σ : Fin q → ℤ,
      (∀ i, σ i = 1 ∨ σ i = -1) ∧
      ∀ w : Fin D → ℝ,
        ((∑ i : Fin q, (σ i : ℝ) • U i) *ᵥ w) ⬝ᵥ ((∑ i : Fin q, (σ i : ℝ) • U i) *ᵥ w) ≤
          (θ * (q : ℝ) + Real.log (4 * (D : ℝ)) / θ) ^ 2 * (w ⬝ᵥ w) := by
  -- Build `2 * D × 2 * D` symmetric dilation `M i = [[0, U i], [(U i)ᵀ, 0]]`!
  let M : Fin q → Matrix (Fin (2 * D)) (Fin (2 * D)) ℝ := fun i =>
    Matrix.of fun r c =>
      if hr : r.1 < D then
        if hc : c.1 < D then 0 else U i ⟨r.1, hr⟩ ⟨c.1 - D, by omega⟩
      else
        if hc : c.1 < D then U i ⟨c.1, hc⟩ ⟨r.1 - D, by omega⟩ else 0
  have hM_herm : ∀ i, (M i).IsHermitian := by
    intro i; ext r c
    simp only [Matrix.conjTranspose_apply, star_trivial, M, Matrix.of_apply]
    by_cases hr : r.1 < D <;> by_cases hc : c.1 < D <;> simp [hr, hc]
  -- Block evaluation of `M i *ᵥ z` where `z` splits as `(z₁, z₂) : (Fin D → ℝ) × (Fin D → ℝ)`.
  have hM_eval : ∀ (i : Fin q) (z : Fin (2 * D) → ℝ),
      let z₁ : Fin D → ℝ := fun k => z ⟨k.1, by omega⟩
      let z₂ : Fin D → ℝ := fun k => z ⟨D + k.1, by omega⟩
      (∀ k : Fin D, (M i *ᵥ z) ⟨k.1, by omega⟩ = (U i *ᵥ z₂) k) ∧
      (∀ k : Fin D, (M i *ᵥ z) ⟨D + k.1, by omega⟩ = ((U i)ᵀ *ᵥ z₁) k) := by
    intro i z z₁ z₂
    let e : Fin D ⊕ Fin D ≃ Fin (2 * D) :=
      { toFun := fun s => match s with
          | Sum.inl k => ⟨k.1, by omega⟩
          | Sum.inr k => ⟨D + k.1, by omega⟩
        invFun := fun r => if hr : r.1 < D then Sum.inl ⟨r.1, hr⟩ else Sum.inr ⟨r.1 - D, by omega⟩
        left_inv := fun s => by
          cases s with
          | inl k => simp [k.isLt]
          | inr k =>
            have hnot : ¬ D + k.1 < D := by omega
            simp [hnot]
        right_inv := fun r => by
          by_cases hr : r.1 < D
          · simp [hr]
          · ext; simp [hr]; omega }
    constructor
    · intro k
      rw [Matrix.mulVec, dotProduct, ← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_sum_type]
      have hL : ∑ j : Fin D, M i ⟨k.1, by omega⟩ (e (Sum.inl j)) * z (e (Sum.inl j)) = 0 :=
        Finset.sum_eq_zero fun j _ => by simp [e, M, k.isLt, j.isLt]
      rw [hL, zero_add]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hnot : ¬ D + j.1 < D := by omega
      simp [e, M, k.isLt, hnot, z₂]
    · intro k
      rw [Matrix.mulVec, dotProduct, ← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_sum_type]
      have hnotk : ¬ D + k.1 < D := by omega
      have hR : ∑ j : Fin D, M i ⟨D + k.1, by omega⟩ (e (Sum.inr j)) * z (e (Sum.inr j)) = 0 :=
        Finset.sum_eq_zero fun j _ => by
          have hnotj : ¬ D + j.1 < D := by omega
          simp [e, M, hnotk, hnotj]
      rw [hR, add_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [e, M, hnotk, j.isLt, z₁, Matrix.transpose_apply]
  have hM_norm : ∀ i (z : Fin (2 * D) → ℝ), (M i *ᵥ z) ⬝ᵥ (M i *ᵥ z) ≤ z ⬝ᵥ z := by
    intro i z
    let z₁ : Fin D → ℝ := fun k => z ⟨k.1, by omega⟩
    let z₂ : Fin D → ℝ := fun k => z ⟨D + k.1, by omega⟩
    let e : Fin D ⊕ Fin D ≃ Fin (2 * D) :=
      { toFun := fun s => match s with
          | Sum.inl k => ⟨k.1, by omega⟩
          | Sum.inr k => ⟨D + k.1, by omega⟩
        invFun := fun r => if hr : r.1 < D then Sum.inl ⟨r.1, hr⟩ else Sum.inr ⟨r.1 - D, by omega⟩
        left_inv := fun s => by
          cases s with
          | inl k => simp [k.isLt]
          | inr k =>
            have hnot : ¬ D + k.1 < D := by omega
            simp [hnot]
        right_inv := fun r => by
          by_cases hr : r.1 < D
          · simp [hr]
          · ext; simp [hr]; omega }
    have hsplit : ∀ v : Fin (2 * D) → ℝ,
        v ⬝ᵥ v = (fun k : Fin D => v ⟨k.1, by omega⟩) ⬝ᵥ (fun k : Fin D => v ⟨k.1, by omega⟩) +
          (fun k : Fin D => v ⟨D + k.1, by omega⟩) ⬝ᵥ (fun k : Fin D => v ⟨D + k.1, by omega⟩) := by
      intro v
      rw [dotProduct, ← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_sum_type]; rfl
    rw [hsplit (M i *ᵥ z), hsplit z]
    have hev := hM_eval i z
    have h1 : (fun k : Fin D => (M i *ᵥ z) ⟨k.1, by omega⟩) = U i *ᵥ z₂ := funext hev.1
    have h2 : (fun k : Fin D => (M i *ᵥ z) ⟨D + k.1, by omega⟩) = (U i)ᵀ *ᵥ z₁ := funext hev.2
    rw [h1, h2]
    linarith [hU i z₂, hUt i z₁]
  -- Apply `matrix_rounding_estimate` with `X i true = M i`, `X i false = -M i`, `p = 1/2`, `vVar = 1`!
  let X : Fin q → Bool → Matrix (Fin (2 * D)) (Fin (2 * D)) ℝ := fun i b =>
    if b then M i else -M i
  have hX_herm : ∀ i b, (X i b).IsHermitian := fun i b => by
    cases b
    · exact isHermitian_neg (hM_herm i)
    · exact hM_herm i
  have hX_mean : ∀ i, (1 / 2 : ℝ) • X i true + (1 - 1 / 2 : ℝ) • X i false = 0 := fun i => by
    ext r c; simp [X]; ring
  have hX_norm : ∀ i b (z : Fin (2 * D) → ℝ), (X i b *ᵥ z) ⬝ᵥ (X i b *ᵥ z) ≤ z ⬝ᵥ z := fun i b z => by
    cases b
    · simp only [X, Bool.false_eq_true, ↓reduceIte, Matrix.neg_mulVec, dotProduct_neg, neg_dotProduct,
        neg_neg]
      exact hM_norm i z
    · exact hM_norm i z
  have hX_var : ∀ i (z : Fin (2 * D) → ℝ),
      (1 / 2 : ℝ) * ((X i true *ᵥ z) ⬝ᵥ (X i true *ᵥ z)) +
        (1 - 1 / 2 : ℝ) * ((X i false *ᵥ z) ⬝ᵥ (X i false *ᵥ z)) ≤ 1 * (z ⬝ᵥ z) := fun i z => by
    linarith [hX_norm i true z, hX_norm i false z]
  have hVsum : ∑ _i : Fin q, (1 : ℝ) ≤ (q : ℝ) := by simp
  obtain ⟨b, hb⟩ := matrix_rounding_estimate hGT (d := 2 * D) (by omega) hθ0 hθ1
    X (fun _ => 1 / 2) (fun _ => 1) (fun _ => by norm_num) (fun _ => by norm_num)
    hX_herm hX_mean hX_norm hX_var hVsum
  let σ : Fin q → ℤ := fun i => if b i then 1 else -1
  refine ⟨σ, fun i => by cases b i <;> simp [σ], fun w => ?_⟩
  -- Embed `w` in the second block `z = (0, w)` so `(∑ X i (b i)) *ᵥ z = ((∑ σ i • U i) *ᵥ w, 0)`!
  let z : Fin (2 * D) → ℝ := fun r => if hr : r.1 < D then 0 else w ⟨r.1 - D, by omega⟩
  have hz_norm : z ⬝ᵥ z = w ⬝ᵥ w := by
    let e : Fin D ⊕ Fin D ≃ Fin (2 * D) :=
      { toFun := fun s => match s with
          | Sum.inl k => ⟨k.1, by omega⟩
          | Sum.inr k => ⟨D + k.1, by omega⟩
        invFun := fun r => if hr : r.1 < D then Sum.inl ⟨r.1, hr⟩ else Sum.inr ⟨r.1 - D, by omega⟩
        left_inv := fun s => by
          cases s with
          | inl k => simp [k.isLt]
          | inr k =>
            have hnot : ¬ D + k.1 < D := by omega
            simp [hnot]
        right_inv := fun r => by
          by_cases hr : r.1 < D
          · simp [hr]
          · ext; simp [hr]; omega }
    rw [dotProduct, ← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_sum_type]
    have hL : ∑ k : Fin D, z (e (Sum.inl k)) * z (e (Sum.inl k)) = 0 :=
      Finset.sum_eq_zero fun k _ => by simp [e, z, k.isLt]
    rw [hL, zero_add]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hnot : ¬ D + k.1 < D := by omega
    simp [e, z, hnot]
  have htop_eval : ∀ k : Fin D,
      ((∑ i : Fin q, X i (b i)) *ᵥ z) ⟨k.1, by omega⟩ =
        ((∑ i : Fin q, (σ i : ℝ) • U i) *ᵥ w) k := by
    intro k
    rw [Matrix.sum_mulVec, Matrix.sum_mulVec, Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hz2 : (fun j : Fin D => z ⟨D + j.1, by omega⟩) = w := by
      funext j
      have hnot : ¬ D + j.1 < D := by omega
      simp [z, hnot]
    have hev := (hM_eval i z).1 k
    simp only [hz2] at hev
    cases hbi : b i
    · simp only [X, σ, hbi, Bool.false_eq_true, ↓reduceIte, Matrix.neg_mulVec, Pi.neg_apply, hev,
        Int.cast_neg, Int.cast_one, neg_smul, one_smul]
    · simp only [X, σ, hbi, ↓reduceIte, hev, Int.cast_one, one_smul]
  have hle_dot :
      ((∑ i : Fin q, (σ i : ℝ) • U i) *ᵥ w) ⬝ᵥ ((∑ i : Fin q, (σ i : ℝ) • U i) *ᵥ w) ≤
      ((∑ i : Fin q, X i (b i)) *ᵥ z) ⬝ᵥ ((∑ i : Fin q, X i (b i)) *ᵥ z) := by
    let e : Fin D ⊕ Fin D ≃ Fin (2 * D) :=
      { toFun := fun s => match s with
          | Sum.inl k => ⟨k.1, by omega⟩
          | Sum.inr k => ⟨D + k.1, by omega⟩
        invFun := fun r => if hr : r.1 < D then Sum.inl ⟨r.1, hr⟩ else Sum.inr ⟨r.1 - D, by omega⟩
        left_inv := fun s => by
          cases s with
          | inl k => simp [k.isLt]
          | inr k =>
            have hnot : ¬ D + k.1 < D := by omega
            simp [hnot]
        right_inv := fun r => by
          by_cases hr : r.1 < D
          · simp [hr]
          · ext; simp [hr]; omega }
    rw [dotProduct, dotProduct, ← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_sum_type]
    have hRnn : 0 ≤ ∑ k : Fin D,
        ((∑ i : Fin q, X i (b i)) *ᵥ z) (e (Sum.inr k)) *
        ((∑ i : Fin q, X i (b i)) *ᵥ z) (e (Sum.inr k)) :=
      Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have hL : ∑ k : Fin D,
        ((∑ i : Fin q, X i (b i)) *ᵥ z) (e (Sum.inl k)) *
        ((∑ i : Fin q, X i (b i)) *ᵥ z) (e (Sum.inl k)) =
        ∑ k : Fin D,
        ((∑ i : Fin q, (σ i : ℝ) • U i) *ᵥ w) k *
        ((∑ i : Fin q, (σ i : ℝ) • U i) *ᵥ w) k :=
      Finset.sum_congr rfl fun k _ => by simp only [e, Equiv.coe_fn_mk, htop_eval k]
    linarith
  have hcast : 2 * ((2 * D : ℕ) : ℝ) = 4 * (D : ℝ) := by push_cast; ring
  have hbz := hb z
  rw [hz_norm, hcast] at hbz
  exact hle_dot.trans hbz

end HermitianDilationSigning

/-! ## 3. Signing in a Subgroup or Cyclic Segment (`rounding.md` §3.2) -/

section SubgroupAndSegmentSigning

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- **Subgroup Sign Control (`rounding.md` §3.2):**
Given ANY subgroup `H : Subgroup G` (`D = |H|`), ANY finite subset `A' ⊆ H` (`q = A'.card`),
and `0 < θ ≤ 1`, under `GoldenThompsonIneq` there exist signs `σ : G → ℤ` (`σ a ∈ {1, -1}`)
such that on **ALL** of `L²(G)` (including constant functions!),
`‖∑_{a ∈ A'} σ(a) L_a f‖₂ ≤ (θ * |A'| + Real.log (4 * |H|) / θ) * ‖f‖₂`! -/
theorem sign_control_subgroup (hGT : GoldenThompsonIneq)
    (H : Subgroup G) (A' : Finset G) (hA' : ∀ a ∈ A', a ∈ H)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    ∃ σ : G → ℤ,
      (∀ a, σ a = 1 ∨ σ a = -1) ∧
      ∀ f : G → ℝ,
        normSq (fun x => ∑ a ∈ A', (σ a : ℝ) * regAction a f x) ≤
          (θ * (A'.card : ℝ) + Real.log (4 * (Nat.card H : ℝ)) / θ) ^ 2 * normSq f := by
  classical
  let D := Fintype.card H
  have hD1 : 1 ≤ D := Fintype.card_pos
  let eH : Fin D ≃ H := (Fintype.equivFin H).symm
  let eA : Fin A'.card ≃ A' := (Fintype.equivFinOfCardEq (Fintype.card_coe A')).symm
  -- Left-regular permutation matrices `U i` on `Fin D ≃ H`!
  let U : Fin A'.card → Matrix (Fin D) (Fin D) ℝ := fun i =>
    let h : H := ⟨(eA i).1, hA' (eA i).1 (eA i).2⟩
    Matrix.of fun r c => if h⁻¹ * eH r = eH c then (1 : ℝ) else 0
  have hU_apply : ∀ (i : Fin A'.card) (w : Fin D → ℝ) (r : Fin D),
      (U i *ᵥ w) r = w (eH.symm ((⟨(eA i).1, hA' _ (eA i).2⟩ : H)⁻¹ * eH r)) := by
    intro i w r
    rw [Matrix.mulVec, dotProduct]
    let h : H := ⟨(eA i).1, hA' (eA i).1 (eA i).2⟩
    rw [Finset.sum_eq_single (eH.symm (h⁻¹ * eH r))]
    · simp [U, h]
    · intro c _ hne
      have hne' : h⁻¹ * eH r ≠ eH c := fun heq => hne (by rw [heq, eH.symm_apply_apply])
      simp [U, h, hne']
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hUt_apply : ∀ (i : Fin A'.card) (w : Fin D → ℝ) (r : Fin D),
      ((U i)ᵀ *ᵥ w) r = w (eH.symm ((⟨(eA i).1, hA' _ (eA i).2⟩ : H) * eH r)) := by
    intro i w r
    rw [Matrix.mulVec, dotProduct]
    let h : H := ⟨(eA i).1, hA' (eA i).1 (eA i).2⟩
    rw [Finset.sum_eq_single (eH.symm (h * eH r))]
    · simp [U, h, Matrix.transpose_apply]
    · intro c _ hne
      have hne' : h⁻¹ * eH c ≠ eH r := fun heq => hne (by
        have : eH c = h * eH r := by rw [← heq, mul_inv_cancel_left]
        rw [← this, eH.symm_apply_apply])
      simp [U, h, Matrix.transpose_apply, hne']
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hU_iso : ∀ i (w : Fin D → ℝ), (U i *ᵥ w) ⬝ᵥ (U i *ᵥ w) ≤ w ⬝ᵥ w := by
    intro i w
    let h : H := ⟨(eA i).1, hA' (eA i).1 (eA i).2⟩
    let perm : Fin D ≃ Fin D := (eH.trans (Equiv.mulLeft h⁻¹)).trans eH.symm
    have heq : (U i *ᵥ w) ⬝ᵥ (U i *ᵥ w) = w ⬝ᵥ w := by
      simp only [dotProduct, hU_apply]
      exact Fintype.sum_equiv perm (fun r => w (perm r) * w (perm r)) (fun r => w r * w r) (fun _ => rfl)
    exact heq.le
  have hUt_iso : ∀ i (w : Fin D → ℝ), ((U i)ᵀ *ᵥ w) ⬝ᵥ ((U i)ᵀ *ᵥ w) ≤ w ⬝ᵥ w := by
    intro i w
    let h : H := ⟨(eA i).1, hA' (eA i).1 (eA i).2⟩
    let perm : Fin D ≃ Fin D := (eH.trans (Equiv.mulLeft h)).trans eH.symm
    have heq : ((U i)ᵀ *ᵥ w) ⬝ᵥ ((U i)ᵀ *ᵥ w) = w ⬝ᵥ w := by
      simp only [dotProduct, hUt_apply]
      exact Fintype.sum_equiv perm (fun r => w (perm r) * w (perm r)) (fun r => w r * w r) (fun _ => rfl)
    exact heq.le
  obtain ⟨σ0, hσ0, hbound⟩ := sign_control_hermitian_dilation hGT hD1 hθ0 hθ1 U hU_iso hUt_iso
  let σ : G → ℤ := fun a => if ha : a ∈ A' then σ0 (eA.symm ⟨a, ha⟩) else 1
  refine ⟨σ, fun a => by dsimp only [σ]; split_ifs; exact hσ0 _; exact Or.inl rfl, fun f => ?_⟩
  let B : ℝ := θ * (A'.card : ℝ) + Real.log (4 * (D : ℝ)) / θ
  -- Coset decomposition: average over right cosets `H * x` (exactly as in `cayleyAvg_subgroup_on_projPerp`)!
  have hcoset : ∀ x : G,
      ∑ h : H, (∑ a ∈ A', (σ a : ℝ) * regAction a f ((h : G) * x)) ^ 2 ≤
        B ^ 2 * ∑ h : H, (f ((h : G) * x)) ^ 2 := by
    intro x
    let wx : Fin D → ℝ := fun r => f ((eH r : G) * x)
    have heval : ∀ r : Fin D,
        ((∑ i : Fin A'.card, (σ0 i : ℝ) • U i) *ᵥ wx) r =
          ∑ a ∈ A', (σ a : ℝ) * regAction a f ((eH r : G) * x) := by
      intro r
      rw [Matrix.sum_mulVec, Finset.sum_apply]
      have hterm : ∀ i : Fin A'.card, (((σ0 i : ℝ) • U i) *ᵥ wx) r =
          (σ (eA i).1 : ℝ) * regAction (eA i).1 f ((eH r : G) * x) := by
        intro i
        rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, hU_apply]
        have hσeq : σ (eA i).1 = σ0 i := by simp [σ, (eA i).2]
        rw [hσeq]
        congr 1
        simp only [wx, eH.apply_symm_apply, regAction, Subgroup.coe_mul, InvMemClass.coe_inv, mul_assoc]
      simp_rw [hterm]
      rw [Fintype.sum_equiv eA (fun i => (σ (eA i).1 : ℝ) * regAction (eA i).1 f ((eH r : G) * x))
        (fun a : A' => (σ a.1 : ℝ) * regAction a.1 f ((eH r : G) * x)) (fun _ => rfl)]
      exact Finset.sum_coe_sort A' (fun a => (σ a : ℝ) * regAction a f ((eH r : G) * x))
    have hbx := hbound wx
    have hL : ((∑ i : Fin A'.card, (σ0 i : ℝ) • U i) *ᵥ wx) ⬝ᵥ
        ((∑ i : Fin A'.card, (σ0 i : ℝ) • U i) *ᵥ wx) =
        ∑ h : H, (∑ a ∈ A', (σ a : ℝ) * regAction a f ((h : G) * x)) ^ 2 := by
      simp only [dotProduct, heval, ← sq]
      exact Fintype.sum_equiv eH _ _ (fun _ => rfl)
    have hR : wx ⬝ᵥ wx = ∑ h : H, (f ((h : G) * x)) ^ 2 := by
      simp only [dotProduct, wx, ← sq]
      exact Fintype.sum_equiv eH _ _ (fun _ => rfl)
    rwa [hL, hR] at hbx
  have hsum : ∑ x : G, ∑ h : H, (∑ a ∈ A', (σ a : ℝ) * regAction a f ((h : G) * x)) ^ 2 ≤
      B ^ 2 * ∑ x : G, ∑ h : H, (f ((h : G) * x)) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => hcoset x
  have hdouble : ∀ F : G → ℝ, ∑ x : G, ∑ h : H, F ((h : G) * x) = (D : ℝ) * ∑ x : G, F x := by
    intro F
    rw [Finset.sum_comm]
    have hinner : ∀ h : H, ∑ x : G, F ((h : G) * x) = ∑ x : G, F x := fun h =>
      Fintype.sum_equiv (Equiv.mulLeft (h : G)) _ _ (fun _ => rfl)
    simp [hinner, Finset.sum_const, nsmul_eq_mul, D]
  have hL := hdouble (fun y => (∑ a ∈ A', (σ a : ℝ) * regAction a f y) ^ 2)
  have hR := hdouble (fun y => (f y) ^ 2)
  rw [hL, hR] at hsum
  simp only [normSq_eq_sum_sq, Nat.card_eq_fintype_card]
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD1
  nlinarith

omit [DecidableEq G] in
/-- Helper: cyclic-orbit discrete Fourier bound (`rounding.md` §3.2):
if `c : Fin L → ℝ` satisfies `‖∑ j : Fin L, (c j : ℂ) * z ^ j.1‖ ≤ B` for every `z : ℂ`
with `‖z‖ = 1`, then for ANY `g : G` and ANY `f : G → ℝ`,
`normSq (fun x => ∑ j : Fin L, c j * regAction (g ^ j.1) f x) ≤ B ^ 2 * normSq f`! -/
lemma cyclic_poly_regAction_bound {L : ℕ} (c : Fin L → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hpoly : ∀ z : ℂ, ‖z‖ = 1 → ‖∑ j : Fin L, (c j : ℂ) * z ^ j.1‖ ≤ B)
    (g : G) (f : G → ℝ) :
    normSq (fun x => ∑ j : Fin L, c j * regAction (g ^ j.1) f x) ≤ B ^ 2 * normSq f := by
  let m := orderOf g
  have hm_pos : 0 < m := orderOf_pos g
  have : NeZero m := ⟨hm_pos.ne'⟩
  have hmR_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  -- Step 1: Prove the circular-convolution bound on `ZMod m → ℝ` via discrete Fourier transform!
  have hconv : ∀ h : ZMod m → ℝ,
      ∑ a : ZMod m, (∑ j : Fin L, c j * h (a - (j.1 : ZMod m))) ^ 2 ≤
        B ^ 2 * ∑ a : ZMod m, (h a) ^ 2 := by
    intro h
    let χ : ZMod m → ZMod m → ℂ := fun r a =>
      Complex.exp (2 * Real.pi * Complex.I * ((r.val * a.val : ℕ) : ℂ) / (m : ℂ))
    have hχ_norm : ∀ r a : ZMod m, ‖χ r a‖ = 1 := by
      intro r a
      have harg : 2 * Real.pi * Complex.I * ((r.val * a.val : ℕ) : ℂ) / (m : ℂ) =
          (((2 * Real.pi * ((r.val * a.val : ℕ) : ℝ) / (m : ℝ)) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      dsimp only [χ]
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    have hχ_add : ∀ r a b : ZMod m, χ r (a + b) = χ r a * χ r b := by
      intro r a b
      dsimp only [χ]
      rw [← Complex.exp_add]
      have hmod : (a + b).val ≡ a.val + b.val [MOD m] := by
        rw [ZMod.val_add]; exact Nat.mod_modEq _ _
      have hdvd : (m : ℤ) ∣ ((r.val * (a + b).val : ℕ) : ℤ) - ((r.val * (a.val + b.val) : ℕ) : ℤ) := by
        have h1 : r.val * (a + b).val ≡ r.val * (a.val + b.val) [MOD m] := hmod.mul_left r.val
        exact Int.ModEq.dvd (Int.natCast_modEq_iff.mpr h1).symm
      rcases hdvd with ⟨q, hq⟩
      have hdiff : (2 * Real.pi * Complex.I * ((r.val * (a + b).val : ℕ) : ℂ) / (m : ℂ)) -
          (2 * Real.pi * Complex.I * ((r.val * a.val : ℕ) : ℂ) / (m : ℂ) +
           2 * Real.pi * Complex.I * ((r.val * b.val : ℕ) : ℂ) / (m : ℂ)) =
          (q : ℂ) * (2 * Real.pi * Complex.I) := by
        have hqC : ((r.val * (a + b).val : ℕ) : ℂ) - ((r.val * a.val : ℕ) : ℂ) -
            ((r.val * b.val : ℕ) : ℂ) = (m : ℂ) * (q : ℂ) := by
          have hq' : ((r.val * (a + b).val : ℕ) : ℤ) - ((r.val * a.val : ℕ) : ℤ) -
              ((r.val * b.val : ℕ) : ℤ) = (m : ℤ) * q := by
            push_cast at hq ⊢; linarith
          exact_mod_cast hq'
        have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
        calc
          _ = 2 * Real.pi * Complex.I *
                (((r.val * (a + b).val : ℕ) : ℂ) - ((r.val * a.val : ℕ) : ℂ) -
                 ((r.val * b.val : ℕ) : ℂ)) / (m : ℂ) := by ring
          _ = 2 * Real.pi * Complex.I * ((m : ℂ) * (q : ℂ)) / (m : ℂ) := by rw [hqC]
          _ = (q : ℂ) * (2 * Real.pi * Complex.I) := by
                rw [mul_comm (m : ℂ) (q : ℂ), ← mul_assoc, mul_div_cancel_right₀ _ hmC, mul_comm]
      have hsum : 2 * Real.pi * Complex.I * ((r.val * (a + b).val : ℕ) : ℂ) / (m : ℂ) =
          (2 * Real.pi * Complex.I * ((r.val * a.val : ℕ) : ℂ) / (m : ℂ) +
           2 * Real.pi * Complex.I * ((r.val * b.val : ℕ) : ℂ) / (m : ℂ)) +
          (q : ℂ) * (2 * Real.pi * Complex.I) := by linear_combination hdiff
      rw [hsum, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hχ_zero : ∀ r : ZMod m, χ r 0 = 1 := fun r => by simp [χ]
    have hχ_pow : ∀ (r : ZMod m) (j : ℕ), χ r (j : ZMod m) = (χ r 1) ^ j := by
      intro r j
      induction j with
      | zero => simp [hχ_zero]
      | succ j ih => rw [Nat.cast_succ, hχ_add, ih, pow_succ]
    -- Orthogonality of `χ` across frequencies `r`: `∑ r : ZMod m, χ r a * star (χ r b) = if a = b then m else 0`!
    have horth : ∀ a b : ZMod m, ∑ r : ZMod m, χ r a * star (χ r b) = if a = b then (m : ℂ) else 0 := by
      intro a b
      have hconj : ∀ r : ZMod m, χ r a * star (χ r b) = χ r (a - b) := by
        intro r
        have h1 : χ r (a - b) * χ r b = χ r a := by rw [← hχ_add, sub_add_cancel]
        have hstar : star (χ r b) * χ r b = 1 := by
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hχ_norm,
            one_pow, Complex.ofReal_one]
        calc
          χ r a * star (χ r b) = (χ r (a - b) * χ r b) * star (χ r b) := by rw [h1]
          _ = χ r (a - b) * (star (χ r b) * χ r b) := by ring
          _ = χ r (a - b) := by rw [hstar, mul_one]
      simp_rw [hconj]
      by_cases hab : a = b
      · subst hab; simp [hχ_zero]
      · simp only [hab, ↓reduceIte]
        have hne : a - b ≠ 0 := sub_ne_zero.mpr hab
        -- Shift `r ↦ r + 1`: `χ 1 (a - b) ≠ 1` since `0 < (a - b).val < m`!
        have hχ1_ne : χ 1 (a - b) ≠ 1 := by
          intro h1
          have harg : 2 * Real.pi * Complex.I * (((1 : ZMod m).val * (a - b).val : ℕ) : ℂ) / (m : ℂ) =
              (((2 * Real.pi * ((a - b).val : ℝ) / (m : ℝ)) : ℝ) : ℂ) * Complex.I := by
            have h1val : (1 : ZMod m).val = 1 := by
              have hlt : 1 < m := by
                by_contra hle
                have hm1 : m = 1 := by omega
                apply hne
                have : Subsingleton (ZMod m) := hm1 ▸ inferInstance
                exact Subsingleton.elim _ _
              have : Fact (1 < m) := ⟨hlt⟩
              exact ZMod.val_one m
            rw [h1val, one_mul]; push_cast; ring
          dsimp only [χ] at h1
          rw [harg, Complex.exp_eq_one_iff] at h1
          rcases h1 with ⟨n, hn⟩
          have hre := congrArg Complex.im hn
          simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
            mul_one, mul_zero, add_zero, zero_mul, Complex.intCast_re, Complex.intCast_im] at hre
          have hval_eq : ((a - b).val : ℝ) = (n : ℝ) * (m : ℝ) := by
            have h1' : 2 * Real.pi * ((a - b).val : ℝ) / (m : ℝ) = (n : ℝ) * (2 * Real.pi) := by
              simpa using hre
            have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hmR_pos
            have h2' : 2 * Real.pi * ((a - b).val : ℝ) = (n : ℝ) * (2 * Real.pi) * (m : ℝ) :=
              (div_eq_iff hm_ne).mp h1'
            nlinarith [Real.pi_pos]
          have hpos : 0 < (a - b).val := Nat.pos_of_ne_zero fun hz => hne ((ZMod.val_eq_zero _).mp hz)
          have hlt : (a - b).val < m := ZMod.val_lt (a - b)
          have hposR : (0 : ℝ) < ((a - b).val : ℝ) := Nat.cast_pos.mpr hpos
          have hltR : ((a - b).val : ℝ) < (m : ℝ) := Nat.cast_lt.mpr hlt
          have hn_gt : (0 : ℝ) < (n : ℝ) := by nlinarith
          have hn_lt : (n : ℝ) < 1 := by nlinarith
          have hn_ge1 : (1 : ℤ) ≤ n := by
            have : (0 : ℤ) < n := by exact_mod_cast hn_gt
            omega
          have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge1
          linarith
        have hshift : χ 1 (a - b) * ∑ r : ZMod m, χ r (a - b) = ∑ r : ZMod m, χ r (a - b) := by
          rw [Finset.mul_sum]
          have hterm : ∀ r : ZMod m, χ 1 (a - b) * χ r (a - b) = χ (r + 1) (a - b) := by
            intro r
            -- By symmetry `χ r c = χ c r`!
            have hsym : ∀ u v : ZMod m, χ u v = χ v u := fun u v => by
              simp only [χ, mul_comm u.val v.val]
            rw [hsym 1, hsym r, ← hχ_add, add_comm, hsym]
          simp_rw [hterm]
          exact Fintype.sum_equiv (Equiv.addRight (1 : ZMod m)) _ _ (fun _ => rfl)
        have hzero : (χ 1 (a - b) - 1) * ∑ r : ZMod m, χ r (a - b) = 0 := by linear_combination hshift
        exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hχ1_ne)
    -- Parseval for ANY real function `u : ZMod m → ℝ`!
    have hparseval : ∀ u : ZMod m → ℝ,
        ∑ r : ZMod m, ‖∑ a : ZMod m, (u a : ℂ) * χ r a‖ ^ 2 = (m : ℝ) * ∑ a : ZMod m, (u a) ^ 2 := by
      intro u
      have hC : ((∑ r : ZMod m, ‖∑ a : ZMod m, (u a : ℂ) * χ r a‖ ^ 2 : ℝ) : ℂ) =
          (((m : ℝ) * ∑ a : ZMod m, (u a) ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        have hsq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := fun z => by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        simp_rw [hsq]
        have hexp : ∑ r : ZMod m,
            (∑ a : ZMod m, (u a : ℂ) * χ r a) * star (∑ b : ZMod m, (u b : ℂ) * χ r b) =
            ∑ a : ZMod m, ∑ b : ZMod m, (u a : ℂ) * (u b : ℂ) * ∑ r : ZMod m, χ r a * star (χ r b) := by
          simp_rw [star_sum, star_mul, Complex.star_def, Complex.conj_ofReal, Finset.sum_mul,
            Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          refine Finset.sum_congr rfl fun r _ => by ring
        rw [hexp]
        simp_rw [horth]
        have hdiag : ∀ a : ZMod m,
            ∑ b : ZMod m, (u a : ℂ) * (u b : ℂ) * (if a = b then (m : ℂ) else 0) =
              (m : ℂ) * ((u a : ℂ) ^ 2) := by
          intro a
          rw [Finset.sum_eq_single a]
          · simp [sq]; ring
          · intro b _ hne; simp [Ne.symm hne]
          · intro hnot; exact absurd (Finset.mem_univ a) hnot
        simp_rw [hdiag, ← Finset.mul_sum]
        push_cast; rfl
      exact Complex.ofReal_injective hC
    -- Apply Parseval to `Fh a = ∑ j, c j * h (a - j.1)`!
    let Fh : ZMod m → ℝ := fun a => ∑ j : Fin L, c j * h (a - (j.1 : ZMod m))
    have hhat : ∀ r : ZMod m,
        ∑ a : ZMod m, (Fh a : ℂ) * χ r a =
          (∑ j : Fin L, (c j : ℂ) * (χ r 1) ^ j.1) * ∑ a : ZMod m, (h a : ℂ) * χ r a := by
      intro r
      simp only [Fh, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← hχ_pow r j.1, Finset.mul_sum]
      have hterm : ∀ a : ZMod m, (c j : ℂ) * (h (a - (j.1 : ZMod m)) : ℂ) * χ r a =
          (c j : ℂ) * χ r (j.1 : ZMod m) * ((h (a - (j.1 : ZMod m)) : ℂ) * χ r (a - (j.1 : ZMod m))) := by
        intro a
        have h1 : χ r a = χ r (j.1 : ZMod m) * χ r (a - (j.1 : ZMod m)) := by
          rw [← hχ_add, add_sub_cancel]
        rw [h1]; ring
      simp_rw [hterm, ← Finset.mul_sum]
      congr 1
      exact Fintype.sum_equiv (Equiv.subRight (j.1 : ZMod m)) _ _ (fun _ => rfl)
    have hparse_Fh := hparseval Fh
    have hparse_h := hparseval h
    have hineq : (m : ℝ) * ∑ a : ZMod m, (Fh a) ^ 2 ≤ B ^ 2 * ((m : ℝ) * ∑ a : ZMod m, (h a) ^ 2) := by
      rw [← hparse_Fh, ← hparse_h, Finset.mul_sum]
      refine Finset.sum_le_sum fun r _ => ?_
      rw [hhat r, Complex.norm_mul, mul_pow]
      have hp := hpoly (χ r 1) (hχ_norm r 1)
      have hsq : ‖∑ j : Fin L, (c j : ℂ) * (χ r 1) ^ j.1‖ ^ 2 ≤ B ^ 2 := by
        have hnn : 0 ≤ ‖∑ j : Fin L, (c j : ℂ) * (χ r 1) ^ j.1‖ := norm_nonneg _
        nlinarith
      exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    nlinarith
  -- Step 2: Sum `hconv` over ALL starting points `x : G` (`h_x(a) = f (g ^ a.val * x)`)!
  have horb_x : ∀ x : G,
      ∑ a : ZMod m, (∑ j : Fin L, c j * regAction (g ^ j.1) f (g ^ a.val * x)) ^ 2 ≤
        B ^ 2 * ∑ a : ZMod m, (f (g ^ a.val * x)) ^ 2 := by
    intro x
    let hx : ZMod m → ℝ := fun a => f (g ^ a.val * x)
    have hterm : ∀ (a : ZMod m) (j : Fin L),
        regAction (g ^ j.1) f (g ^ a.val * x) = hx (a - (j.1 : ZMod m)) := by
      intro a j
      unfold regAction hx
      congr 1
      rw [← mul_assoc]
      congr 1
      -- Show `(g ^ j.1)⁻¹ * g ^ a.val = g ^ (a - j.1).val` since `g ^ m = 1`!
      have hpow_mod : ∀ n : ℕ, g ^ n = g ^ (n % m) := fun n => by
        conv_lhs => rw [← Nat.div_add_mod n m, pow_add, pow_mul, pow_orderOf_eq_one g, one_pow, one_mul]
      have hLHS : g ^ j.1 * g ^ (a - (j.1 : ZMod m)).val = g ^ a.val := by
        rw [← pow_add, hpow_mod (j.1 + (a - (j.1 : ZMod m)).val), hpow_mod a.val]
        congr 1
        have heq_zmod : ((j.1 + (a - (j.1 : ZMod m)).val : ℕ) : ZMod m) = ((a.val : ℕ) : ZMod m) := by
          simp
        exact (ZMod.natCast_eq_natCast_iff' _ _ m).mp heq_zmod
      calc
        (g ^ j.1)⁻¹ * g ^ a.val = (g ^ j.1)⁻¹ * (g ^ j.1 * g ^ (a - (j.1 : ZMod m)).val) := by rw [← hLHS]
        _ = g ^ (a - (j.1 : ZMod m)).val := by group
    simpa [hx, hterm] using hconv hx
  have hsum : ∑ x : G, ∑ a : ZMod m, (∑ j : Fin L, c j * regAction (g ^ j.1) f (g ^ a.val * x)) ^ 2 ≤
      B ^ 2 * ∑ x : G, ∑ a : ZMod m, (f (g ^ a.val * x)) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => horb_x x
  have hdouble : ∀ F : G → ℝ, ∑ x : G, ∑ a : ZMod m, F (g ^ a.val * x) = (m : ℝ) * ∑ x : G, F x := by
    intro F
    rw [Finset.sum_comm]
    have hinner : ∀ a : ZMod m, ∑ x : G, F (g ^ a.val * x) = ∑ x : G, F x := fun a =>
      Fintype.sum_equiv (Equiv.mulLeft (g ^ a.val)) _ _ (fun _ => rfl)
    simp [hinner, Finset.sum_const, nsmul_eq_mul]
  have hL := hdouble (fun y => (∑ j : Fin L, c j * regAction (g ^ j.1) f y) ^ 2)
  have hR := hdouble (fun y => (f y) ^ 2)
  rw [hL, hR] at hsum
  simp only [normSq_eq_sum_sq]
  nlinarith

/-- **Cyclic-Segment Sign Control (`rounding.md` §3.2):**
Given ANY `g : G` with `L ≤ orderOf g` (`1 ≤ L`), let `A = {g^j | j < L}` (exact cardinality `L`).
For ANY `A' ⊆ A` and `0 < θ ≤ 1`, under `GoldenThompsonIneq` there exist signs `σ : G → ℤ`
(`σ a ∈ {1, -1}`) such that on **ALL** of `L²(G)`,
`‖∑_{a ∈ A'} σ(a) L_a f‖₂ ≤ √2 * (θ * |A'| + Real.log (8 * L) / θ) * ‖f‖₂`! -/
theorem sign_control_segment (hGT : GoldenThompsonIneq)
    {L : ℕ} (hL : 1 ≤ L) (g : G) (hord : L ≤ orderOf g)
    (A' : Finset G) (hA' : A' ⊆ (Finset.univ : Finset (Fin L)).image fun j => g ^ j.1)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    ∃ σ : G → ℤ,
      (∀ a, σ a = 1 ∨ σ a = -1) ∧
      ∀ f : G → ℝ,
        normSq (fun x => ∑ a ∈ A', (σ a : ℝ) * regAction a f x) ≤
          2 * (θ * (A'.card : ℝ) + Real.log (8 * (L : ℝ)) / θ) ^ 2 * normSq f := by
  classical
  have hinj_pow : Function.Injective (fun j : Fin L => g ^ j.1) := by
    intro j₁ j₂ heq
    have h1 : j₁.1 < orderOf g := lt_of_lt_of_le j₁.isLt hord
    have h2 : j₂.1 < orderOf g := lt_of_lt_of_le j₂.isLt hord
    have hmod : j₁.1 ≡ j₂.1 [MOD orderOf g] := pow_eq_pow_iff_modEq.mp heq
    rw [Nat.ModEq, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod
    exact Fin.ext hmod
  let J : Finset (Fin L) := Finset.univ.filter fun j : Fin L => g ^ j.1 ∈ A'
  have hJ_card : J.card = A'.card := by
    have himg : J.image (fun j : Fin L => g ^ j.1) = A' := by
      ext a
      simp only [Finset.mem_image, J, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, hj, rfl⟩; exact hj
      · intro ha
        rcases Finset.mem_image.mp (hA' ha) with ⟨j, _, rfl⟩
        exact ⟨j, ha, rfl⟩
    rw [← himg, Finset.card_image_of_injective _ hinj_pow]
  let eJ : Fin A'.card ≃ J := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hJ_card])).symm
  -- Cyclic shift powers `S^j` on `Fin (2 * L)` (`D = 2 * L`)!
  let D := 2 * L
  have hD1 : 1 ≤ D := by omega
  let shiftPerm (j : ℕ) : Equiv.Perm (Fin D) :=
    { toFun := fun k => ⟨(k.1 + j) % D, Nat.mod_lt _ (by omega)⟩
      invFun := fun k => ⟨(k.1 + (D - j % D)) % D, Nat.mod_lt _ (by omega)⟩
      left_inv := fun k => by
        ext; dsimp
        have hlt : j % D < D := Nat.mod_lt j (by omega)
        have h1 : (k.1 + j) % D + (D - j % D) ≡ k.1 + (j + (D - j % D)) [MOD D] := by
          have := (Nat.mod_modEq (k.1 + j) D).add_right (D - j % D)
          simpa [Nat.add_assoc] using this
        have h2 : j + (D - j % D) ≡ 0 [MOD D] := by
          have hdiv := Nat.div_add_mod j D
          have heq : j + (D - j % D) = D * (j / D + 1) := by rw [Nat.mul_add, mul_one]; omega
          rw [heq]; exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right D _)
        have h3 : k.1 + (j + (D - j % D)) ≡ k.1 [MOD D] := by
          simpa using h2.add_left k.1
        have h4 := h1.trans h3
        rw [Nat.ModEq] at h4
        rw [h4, Nat.mod_eq_of_lt k.isLt]
      right_inv := fun k => by
        ext; dsimp
        have hlt : j % D < D := Nat.mod_lt j (by omega)
        have h1 : (k.1 + (D - j % D)) % D + j ≡ k.1 + ((D - j % D) + j) [MOD D] := by
          have := (Nat.mod_modEq (k.1 + (D - j % D)) D).add_right j
          simpa [Nat.add_assoc] using this
        have h2 : (D - j % D) + j ≡ 0 [MOD D] := by
          have hdiv := Nat.div_add_mod j D
          have heq : (D - j % D) + j = D * (j / D + 1) := by rw [Nat.mul_add, mul_one]; omega
          rw [heq]; exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right D _)
        have h3 : k.1 + ((D - j % D) + j) ≡ k.1 [MOD D] := by
          simpa using h2.add_left k.1
        have h4 := h1.trans h3
        rw [Nat.ModEq] at h4
        rw [h4, Nat.mod_eq_of_lt k.isLt] }
  let U : Fin A'.card → Matrix (Fin D) (Fin D) ℝ := fun i =>
    Matrix.of fun r c => if shiftPerm (eJ i).1.1 r = c then (1 : ℝ) else 0
  have hU_apply : ∀ (i : Fin A'.card) (w : Fin D → ℝ) (r : Fin D),
      (U i *ᵥ w) r = w (shiftPerm (eJ i).1.1 r) := by
    intro i w r
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (shiftPerm (eJ i).1.1 r)]
    · simp [U]
    · intro c _ hne; simp [U, Ne.symm hne]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hUt_apply : ∀ (i : Fin A'.card) (w : Fin D → ℝ) (r : Fin D),
      ((U i)ᵀ *ᵥ w) r = w ((shiftPerm (eJ i).1.1)⁻¹ r) := by
    intro i w r
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ((shiftPerm (eJ i).1.1)⁻¹ r)]
    · simp [U, Matrix.transpose_apply]
    · intro c _ hne
      have hne' : shiftPerm (eJ i).1.1 c ≠ r := fun heq => hne (by
        rw [← heq]; exact ((shiftPerm (eJ i).1.1).symm_apply_apply c).symm)
      simp [U, Matrix.transpose_apply, hne']
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hU_iso : ∀ i (w : Fin D → ℝ), (U i *ᵥ w) ⬝ᵥ (U i *ᵥ w) ≤ w ⬝ᵥ w := fun i w => by
    have heq : (U i *ᵥ w) ⬝ᵥ (U i *ᵥ w) = w ⬝ᵥ w := by
      simp only [dotProduct, hU_apply]
      exact Fintype.sum_equiv (shiftPerm (eJ i).1.1) _ _ (fun _ => rfl)
    exact heq.le
  have hUt_iso : ∀ i (w : Fin D → ℝ), ((U i)ᵀ *ᵥ w) ⬝ᵥ ((U i)ᵀ *ᵥ w) ≤ w ⬝ᵥ w := fun i w => by
    have heq : ((U i)ᵀ *ᵥ w) ⬝ᵥ ((U i)ᵀ *ᵥ w) = w ⬝ᵥ w := by
      simp only [dotProduct, hUt_apply]
      exact Fintype.sum_equiv (shiftPerm (eJ i).1.1)⁻¹ _ _ (fun _ => rfl)
    exact heq.le
  obtain ⟨σ0, hσ0, hbound⟩ := sign_control_hermitian_dilation hGT hD1 hθ0 hθ1 U hU_iso hUt_iso
  let B₀ : ℝ := θ * (A'.card : ℝ) + Real.log (8 * (L : ℝ)) / θ
  have hB₀_eq : θ * (A'.card : ℝ) + Real.log (4 * (D : ℝ)) / θ = B₀ := by
    dsimp only [B₀, D]; congr 3; push_cast; ring
  rw [hB₀_eq] at hbound
  have hB₀_nn : 0 ≤ B₀ := by
    have hlog_nn : 0 ≤ Real.log (8 * (L : ℝ)) :=
      Real.log_nonneg (by have : (1 : ℝ) ≤ (L : ℝ) := Nat.one_le_cast.mpr hL; linarith)
    dsimp only [B₀]; positivity
  -- Define coefficients `c : Fin L → ℝ` (`σ0` on `J`, `0` off `J`) and `σ : G → ℤ`!
  let c : Fin L → ℝ := fun j => if hj : j ∈ J then (σ0 (eJ.symm ⟨j, hj⟩) : ℝ) else 0
  let σ : G → ℤ := fun a =>
    if ha : a ∈ A' then
      let j := Classical.choose (Finset.mem_image.mp (hA' ha))
      have hj : j ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ j, by
        have hspec := (Classical.choose_spec (Finset.mem_image.mp (hA' ha))).2
        rwa [hspec]⟩
      σ0 (eJ.symm ⟨j, hj⟩)
    else 1
  -- Show `‖∑ j : Fin L, (c j : ℂ) * z ^ j.1‖ ≤ √2 * B₀` for all `‖z‖ = 1`!
  have hpoly : ∀ z : ℂ, ‖z‖ = 1 → ‖∑ j : Fin L, (c j : ℂ) * z ^ j.1‖ ≤ Real.sqrt 2 * B₀ := by
    intro z hz
    let Msum : Matrix (Fin D) (Fin D) ℝ := ∑ i : Fin A'.card, (σ0 i : ℝ) • U i
    let wR : Fin D → ℝ := fun k => (z ^ k.1).re
    let wI : Fin D → ℝ := fun k => (z ^ k.1).im
    have hR := hbound wR
    have hI := hbound wI
    have hsum_in : wR ⬝ᵥ wR + wI ⬝ᵥ wI = (D : ℝ) := by
      simp only [dotProduct, wR, wI, ← Finset.sum_add_distrib]
      have hterm : ∀ k : Fin D, (z ^ k.1).re * (z ^ k.1).re + (z ^ k.1).im * (z ^ k.1).im = 1 := by
        intro k
        have h1 : ‖z ^ k.1‖ ^ 2 = 1 := by rw [norm_pow, hz, one_pow, one_pow]
        rw [Complex.sq_norm, Complex.normSq_apply] at h1
        exact h1
      simp [hterm, Finset.sum_const, nsmul_eq_mul]
    -- On coordinates `k.1 < L`, `(Msum *ᵥ wR) k + I * (Msum *ᵥ wI) k = z ^ k.1 * P(z)`!
    let Pz : ℂ := ∑ j : Fin L, (c j : ℂ) * z ^ j.1
    have hpt : ∀ k : Fin D, k.1 < L →
        (Msum *ᵥ wR) k * (Msum *ᵥ wR) k + (Msum *ᵥ wI) k * (Msum *ᵥ wI) k = ‖Pz‖ ^ 2 := by
      intro k hkL
      have hC_eq : (((Msum *ᵥ wR) k : ℝ) : ℂ) + (((Msum *ᵥ wI) k : ℝ) : ℂ) * Complex.I =
          z ^ k.1 * Pz := by
        have hre : (Msum *ᵥ wR) k = (z ^ k.1 * Pz).re := by
          rw [show Msum = _ from rfl, Matrix.sum_mulVec, Finset.sum_apply]
          have hterm : ∀ i : Fin A'.card, (((σ0 i : ℝ) • U i) *ᵥ wR) k =
              (σ0 i : ℝ) * (z ^ (k.1 + (eJ i).1.1)).re := by
            intro i
            rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, hU_apply]
            congr 1
            have hlt : k.1 + (eJ i).1.1 < D := by have := (eJ i).1.isLt; omega
            simp [wR, shiftPerm, Nat.mod_eq_of_lt hlt]
          simp_rw [hterm]
          rw [Fintype.sum_equiv eJ
            (fun i => (σ0 i : ℝ) * (z ^ (k.1 + (eJ i).1.1)).re)
            (fun j : J => c j.1 * (z ^ (k.1 + j.1.1)).re)
            (fun i => by simp [c, (eJ i).2])]
          rw [Finset.sum_coe_sort J (fun j => c j * (z ^ (k.1 + j.1)).re)]
          have hfull : ∑ j ∈ J, c j * (z ^ (k.1 + j.1)).re =
              ∑ j : Fin L, c j * (z ^ (k.1 + j.1)).re :=
            Finset.sum_subset (Finset.subset_univ J) fun j _ hnot => by simp [c, hnot]
          rw [hfull, show Pz = _ from rfl, Finset.mul_sum, Complex.re_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← mul_assoc, mul_comm (z ^ k.1), mul_assoc, ← pow_add, Complex.mul_re]
          simp
        have him : (Msum *ᵥ wI) k = (z ^ k.1 * Pz).im := by
          rw [show Msum = _ from rfl, Matrix.sum_mulVec, Finset.sum_apply]
          have hterm : ∀ i : Fin A'.card, (((σ0 i : ℝ) • U i) *ᵥ wI) k =
              (σ0 i : ℝ) * (z ^ (k.1 + (eJ i).1.1)).im := by
            intro i
            rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, hU_apply]
            congr 1
            have hlt : k.1 + (eJ i).1.1 < D := by have := (eJ i).1.isLt; omega
            simp [wI, shiftPerm, Nat.mod_eq_of_lt hlt]
          simp_rw [hterm]
          rw [Fintype.sum_equiv eJ
            (fun i => (σ0 i : ℝ) * (z ^ (k.1 + (eJ i).1.1)).im)
            (fun j : J => c j.1 * (z ^ (k.1 + j.1.1)).im)
            (fun i => by simp [c, (eJ i).2])]
          rw [Finset.sum_coe_sort J (fun j => c j * (z ^ (k.1 + j.1)).im)]
          have hfull : ∑ j ∈ J, c j * (z ^ (k.1 + j.1)).im =
              ∑ j : Fin L, c j * (z ^ (k.1 + j.1)).im :=
            Finset.sum_subset (Finset.subset_univ J) fun j _ hnot => by simp [c, hnot]
          rw [hfull, show Pz = _ from rfl, Finset.mul_sum, Complex.im_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← mul_assoc, mul_comm (z ^ k.1), mul_assoc, ← pow_add, Complex.mul_im]
          simp
        rw [hre, him, Complex.re_add_im]
      have hnorm_sq : ‖z ^ k.1 * Pz‖ ^ 2 = ‖Pz‖ ^ 2 := by
        rw [Complex.norm_mul, norm_pow, hz, one_pow, one_mul]
      rw [← hnorm_sq, ← hC_eq, Complex.sq_norm, Complex.normSq_apply]
      simp
    -- Sum over `k : Fin D` with `k.1 < L` (there are `L` such indices!).
    let low : Finset (Fin D) := Finset.univ.filter fun k : Fin D => k.1 < L
    have hlow_card : low.card = L := by
      have heq : low = (Finset.univ : Finset (Fin L)).image (fun j : Fin L => (⟨j.1, by omega⟩ : Fin D)) := by
        ext k
        simp only [low, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun hk => ⟨⟨k.1, hk⟩, rfl⟩, fun ⟨j, hj⟩ => by rw [← hj]; exact j.isLt⟩
      rw [heq, Finset.card_image_of_injective _ (f := fun j : Fin L => (⟨j.1, by omega⟩ : Fin D))
          (fun a b h => Fin.ext (congrArg (Fin.val : Fin D → ℕ) h)),
        Finset.card_univ, Fintype.card_fin]
    have hlow_sum : (L : ℝ) * ‖Pz‖ ^ 2 ≤ (Msum *ᵥ wR) ⬝ᵥ (Msum *ᵥ wR) + (Msum *ᵥ wI) ⬝ᵥ (Msum *ᵥ wI) := by
      rw [dotProduct, dotProduct, ← Finset.sum_add_distrib]
      calc
        (L : ℝ) * ‖Pz‖ ^ 2 = ∑ _k ∈ low, ‖Pz‖ ^ 2 := by
          rw [Finset.sum_const, hlow_card, nsmul_eq_mul]
        _ = ∑ k ∈ low, ((Msum *ᵥ wR) k * (Msum *ᵥ wR) k + (Msum *ᵥ wI) k * (Msum *ᵥ wI) k) :=
          Finset.sum_congr rfl fun k hk => (hpt k (Finset.mem_filter.mp hk).2).symm
        _ ≤ ∑ k : Fin D, ((Msum *ᵥ wR) k * (Msum *ᵥ wR) k + (Msum *ᵥ wI) k * (Msum *ᵥ wI) k) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ low) fun k _ _ =>
            add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
    have htot : (L : ℝ) * ‖Pz‖ ^ 2 ≤ B₀ ^ 2 * (2 * (L : ℝ)) := by
      have hD_cast : (D : ℝ) = 2 * (L : ℝ) := by dsimp only [D]; push_cast; ring
      have hadd : (Msum *ᵥ wR) ⬝ᵥ (Msum *ᵥ wR) + (Msum *ᵥ wI) ⬝ᵥ (Msum *ᵥ wI) ≤
          B₀ ^ 2 * (wR ⬝ᵥ wR + wI ⬝ᵥ wI) := by linarith
      rw [hsum_in, hD_cast] at hadd
      exact hlow_sum.trans hadd
    have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
    have hsq : ‖Pz‖ ^ 2 ≤ (Real.sqrt 2 * B₀) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      nlinarith
    have hrhs_nn : 0 ≤ Real.sqrt 2 * B₀ := by positivity
    nlinarith [norm_nonneg Pz]
  refine ⟨σ, fun a => by dsimp only [σ]; split_ifs; exact hσ0 _; exact Or.inl rfl, fun f => ?_⟩
  have hsum_eq : (fun x => ∑ a ∈ A', (σ a : ℝ) * regAction a f x) =
      fun x => ∑ j : Fin L, c j * regAction (g ^ j.1) f x := by
    ext x
    have hA'_eq : A' = J.image (fun j : Fin L => g ^ j.1) := by
      ext a
      simp only [Finset.mem_image, J, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ha => by rcases Finset.mem_image.mp (hA' ha) with ⟨j, _, rfl⟩; exact ⟨j, ha, rfl⟩,
        fun ⟨j, hj, hja⟩ => hja ▸ hj⟩
    rw [hA'_eq, Finset.sum_image (fun a _ b _ h => hinj_pow h)]
    have hterm : ∀ j ∈ J, (σ (g ^ j.1) : ℝ) = c j := by
      intro j hj
      have ha : g ^ j.1 ∈ A' := (Finset.mem_filter.mp hj).2
      simp only [σ, ha, ↓reduceDIte, c, hj]
      congr 3
      apply Subtype.ext
      exact hinj_pow (Classical.choose_spec (Finset.mem_image.mp (hA' ha))).2
    rw [Finset.sum_congr rfl fun j hj => by rw [hterm j hj]]
    exact Finset.sum_subset (Finset.subset_univ J) fun j _ hnot => by simp [c, hnot]
  rw [hsum_eq]
  have hcb := cyclic_poly_regAction_bound c (by positivity) hpoly g f
  have hsq : (Real.sqrt 2 * B₀) ^ 2 = 2 * B₀ ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]
  rwa [hsq] at hcb

end SubgroupAndSegmentSigning

/-! ## 4. Inverse-Pair Weight Correction (`rounding.md` §4) -/

section WeightCorrection

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- **Inverse-Pair Weight Correction Theorem (`rounding.md` §4):**
Given `M = |W|` walk words `z : W → G` and a subset `A : Finset G` (`L = A.card ≥ 1`) such that:
1. All `M * L` products `z w * a` are pairwise distinct, forming `T : Finset G` with `T.card = M * L`.
2. `FinsetHasBias T η` (`0 ≤ η < 1`).
3. For every `A' ⊆ A`, there exist signs `σ : G → ℤ` (`σ a ∈ {1, -1}`) with operator norm
   `≤ η * L` on ALL of `L²(G)` (from `sign_control_subgroup` or `sign_control_segment`).

Then applying `sign_correction_identity` rowwise produces a nonempty inverse-closed set
`S : Finset G` satisfying:
- `(1 - η) * (M * L) ≤ S.card ≤ (1 + η) * (M * L)`,
- `FinsetHasBias S (2 * η / (1 - η))`! -/
theorem weight_correction_symmetric_finset
    {W : Type*} [Fintype W] [Nonempty W] [DecidableEq W]
    (z : W → G) (A : Finset G) (hA : A.Nonempty)
    (hdist : ∀ (w₁ w₂ : W) (a₁ a₂ : A), z w₁ * a₁.1 = z w₂ * a₂.1 → w₁ = w₂ ∧ a₁ = a₂)
    {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1)
    (T : Finset G)
    (hT_eq : T = (Finset.univ : Finset W).biUnion fun w => A.image fun a => z w * a)
    (hT_bias : FinsetHasBias T η)
    (hsign : ∀ A' : Finset G, A' ⊆ A → ∃ σ : G → ℤ,
      (∀ a, σ a = 1 ∨ σ a = -1) ∧
      ∀ f : G → ℝ, normSq (fun x => ∑ a ∈ A', (σ a : ℝ) * regAction a f x) ≤
        (η * (A.card : ℝ)) ^ 2 * normSq f) :
    ∃ S : Finset G,
      S.Nonempty ∧
      (∀ x : G, x ∈ S ↔ x⁻¹ ∈ S) ∧
      (1 - η) * ((Fintype.card W * A.card : ℕ) : ℝ) ≤ (S.card : ℝ) ∧
      (S.card : ℝ) ≤ (1 + η) * ((Fintype.card W * A.card : ℕ) : ℝ) ∧
      FinsetHasBias S (2 * η / (1 - η)) := by
  classical
  let M := Fintype.card W
  let L := A.card
  have hM1 : 1 ≤ M := Fintype.card_pos
  have hL1 : 1 ≤ L := hA.card_pos
  have hML_pos : (0 : ℝ) < ((M * L : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hM1 hL1)
  -- Disjoint rows `row w = A.image (z w * ·)` of size `L`, hence `T.card = M * L`!
  have hrow_disj : ∀ w₁ w₂ : W, w₁ ≠ w₂ →
      Disjoint (A.image fun a => z w₁ * a) (A.image fun a => z w₂ * a) := by
    intro w₁ w₂ hne
    rw [Finset.disjoint_left]
    intro x h1 h2
    rcases Finset.mem_image.mp h1 with ⟨a₁, ha₁, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨a₂, ha₂, heq⟩
    exact hne (hdist w₁ w₂ ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ heq.symm).1
  have hrow_card : ∀ w : W, (A.image fun a => z w * a).card = L := fun w =>
    Finset.card_image_of_injective A fun _ _ h => mul_left_cancel h
  have hT_card : T.card = M * L := by
    rw [hT_eq, Finset.card_biUnion fun w₁ _ w₂ _ h => hrow_disj w₁ w₂ h]
    rw [Finset.sum_congr rfl fun w _ => hrow_card w, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  -- For each row `w : W`, sign the unmatched elements `A'_w = {a ∈ A | (z w * a)⁻¹ ∉ T}`!
  let A' (w : W) : Finset G := A.filter fun a => (z w * a)⁻¹ ∉ T
  have hrow_sign : ∀ w : W, ∃ σw : G → ℤ,
      (∀ a, σw a = 1 ∨ σw a = -1) ∧
      ∀ f : G → ℝ, normSq (fun x => ∑ a ∈ A' w, (σw a : ℝ) * regAction a f x) ≤
        (η * (L : ℝ)) ^ 2 * normSq f := fun w => hsign (A' w) (Finset.filter_subset _ _)
  choose σw hσw_pm hσw_norm using hrow_sign
  -- Assemble global signing `σ : G → ℤ` on `U = T.filter (fun x => x⁻¹ ∉ T)`!
  let U : Finset G := T.filter fun x => x⁻¹ ∉ T
  have hmem_T_row : ∀ x ∈ T, ∃ w : W, ∃ a ∈ A, z w * a = x := by
    intro x hx
    rw [hT_eq, Finset.mem_biUnion] at hx
    rcases hx with ⟨w, _, hxw⟩
    rcases Finset.mem_image.mp hxw with ⟨a, ha, rfl⟩
    exact ⟨w, a, ha, rfl⟩
  let σ : G → ℤ := fun x =>
    if hx : x ∈ T then
      let w := Classical.choose (hmem_T_row x hx)
      let a := Classical.choose (Classical.choose_spec (hmem_T_row x hx))
      σw w a
    else 1
  have hσ_pm : ∀ x, σ x = 1 ∨ σ x = -1 := fun x => by
    dsimp only [σ]; split_ifs
    · exact hσw_pm _ _
    · exact Or.inl rfl
  have hσ_row : ∀ (w : W) (a : G) (ha : a ∈ A), σ (z w * a) = σw w a := by
    intro w a ha
    have hx : z w * a ∈ T := by
      rw [hT_eq, Finset.mem_biUnion]
      exact ⟨w, Finset.mem_univ w, Finset.mem_image_of_mem _ ha⟩
    simp only [σ, hx, ↓reduceDIte]
    have hspec := Classical.choose_spec (Classical.choose_spec (hmem_T_row (z w * a) hx))
    have huniq := hdist _ w ⟨_, hspec.1⟩ ⟨a, ha⟩ hspec.2
    exact congrArg₂ σw huniq.1 (congrArg Subtype.val huniq.2)
  -- Apply `sign_correction_identity`!
  obtain ⟨hS_inv, hS_id⟩ := sign_correction_identity T σ hσ_pm
  let S : Finset G := (T.filter fun a => a⁻¹ ∈ T) ∪ (U.filter fun a => σ a = 1) ∪
    ((U.filter fun a => σ a = 1).image Inv.inv)
  -- Convert `hS_id` into the operator identity on ANY `f : G → ℝ`!
  -- `2 ∑_{s ∈ S} L_s f - ∑_{x ∈ T} (L_x f + L_{x⁻¹} f) = ∑_{a ∈ U} σ a * (L_a f + L_{a⁻¹} f)`!
  have hop_id : ∀ (f : G → ℝ) (y : G),
      2 * (∑ s ∈ S, regAction s f y) - (∑ x ∈ T, regAction x f y + ∑ x ∈ T, regAction x⁻¹ f y) =
        ∑ a ∈ U, (σ a : ℝ) * (regAction a f y + regAction a⁻¹ f y) := by
    intro f y
    have h1 : ∀ g : G,
        ((2 : ℝ) * (if g ∈ S then 1 else 0) - (if g ∈ T then 1 else 0) - (if g⁻¹ ∈ T then 1 else 0)) *
          regAction g f y =
        (∑ a ∈ U, (σ a : ℝ) * ((if g = a then 1 else 0) + (if g = a⁻¹ then 1 else 0))) *
          regAction g f y := by
      intro g
      congr 1
      have hid := hS_id g
      have hidR : ((2 : ℤ) * (if g ∈ S then 1 else 0) -
          (if g ∈ T then 1 else 0) - (if g⁻¹ ∈ T then 1 else 0) : ℝ) =
          ((∑ a ∈ U, σ a * ((if g = a then 1 else 0) + (if g = a⁻¹ then 1 else 0)) : ℤ) : ℝ) := by
        exact_mod_cast hid
      push_cast at hidR
      simpa using hidR
    have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset G)) rfl fun g _ => h1 g
    -- Simplify LHS = `2 ∑_{s ∈ S} L_s f y - ∑_{x ∈ T} L_x f y - ∑_{x ∈ T} L_{x⁻¹} f y`!
    have hLHS : ∑ g : G,
        ((2 : ℝ) * (if g ∈ S then 1 else 0) - (if g ∈ T then 1 else 0) - (if g⁻¹ ∈ T then 1 else 0)) *
          regAction g f y =
        2 * (∑ s ∈ S, regAction s f y) - (∑ x ∈ T, regAction x f y + ∑ x ∈ T, regAction x⁻¹ f y) := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
      have hS1 : ∑ g : G, (if g ∈ S then (1 : ℝ) else 0) * regAction g f y = ∑ s ∈ S, regAction s f y := by
        simp [Finset.sum_ite_mem]
      have hT1 : ∑ g : G, (if g ∈ T then (1 : ℝ) else 0) * regAction g f y = ∑ x ∈ T, regAction x f y := by
        simp [Finset.sum_ite_mem]
      have hT2 : ∑ g : G, (if g⁻¹ ∈ T then (1 : ℝ) else 0) * regAction g f y =
          ∑ x ∈ T, regAction x⁻¹ f y := by
        have hinv := Fintype.sum_equiv (Equiv.inv G)
          (fun g : G => (if g⁻¹ ∈ T then (1 : ℝ) else 0) * regAction g f y)
          (fun x : G => (if x ∈ T then (1 : ℝ) else 0) * regAction x⁻¹ f y)
          (fun g => by simp)
        rw [hinv]; simp [Finset.sum_ite_mem]
      rw [hS1, hT1, hT2]; ring
    -- Simplify RHS = `∑_{a ∈ U} σ a * (L_a f y + L_{a⁻¹} f y)`!
    have hRHS : ∑ g : G,
        (∑ a ∈ U, (σ a : ℝ) * ((if g = a then 1 else 0) + (if g = a⁻¹ then 1 else 0))) *
          regAction g f y =
        ∑ a ∈ U, (σ a : ℝ) * (regAction a f y + regAction a⁻¹ f y) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp_rw [mul_assoc, ← Finset.mul_sum, add_mul, Finset.sum_add_distrib]
      congr 1
      have h1' : ∑ g : G, (if g = a then (1 : ℝ) else 0) * regAction g f y = regAction a f y := by
        rw [Finset.sum_eq_single a]
        · simp
        · intro b _ hne; simp [hne]
        · intro hnot; exact absurd (Finset.mem_univ a) hnot
      have h2' : ∑ g : G, (if g = a⁻¹ then (1 : ℝ) else 0) * regAction g f y = regAction a⁻¹ f y := by
        rw [Finset.sum_eq_single a⁻¹]
        · simp
        · intro b _ hne; simp [hne]
        · intro hnot; exact absurd (Finset.mem_univ a⁻¹) hnot
      rw [h1', h2']
    rw [← hLHS, ← hRHS]
    exact hsum
  -- Partition `U` by rows: `U = biUnion_w ((A' w).image (z w * ·))`!
  have hU_part : U = (Finset.univ : Finset W).biUnion fun w => (A' w).image fun a => z w * a := by
    ext x
    simp only [U, Finset.mem_filter, hT_eq, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_image, A']
    constructor
    · rintro ⟨⟨w, a, ha, rfl⟩, hxinv⟩
      exact ⟨w, a, ⟨ha, hxinv⟩, rfl⟩
    · rintro ⟨w, a, ⟨ha, hxinv⟩, rfl⟩
      exact ⟨⟨w, a, ha, rfl⟩, hxinv⟩
  have hU_disj : ∀ w₁ w₂ : W, w₁ ≠ w₂ →
      Disjoint ((A' w₁).image fun a => z w₁ * a) ((A' w₂).image fun a => z w₂ * a) := fun w₁ w₂ h =>
    (hrow_disj w₁ w₂ h).mono
      (Finset.image_subset_image (Finset.filter_subset _ _))
      (Finset.image_subset_image (Finset.filter_subset _ _))
  -- Bound the forward error `Err⁺ f = ∑_{u ∈ U} σ u * L_u f` by `M * η * L * ‖f‖` on ALL `f : G → ℝ`!
  let errPos (f : G → ℝ) : G → ℝ := fun y => ∑ u ∈ U, (σ u : ℝ) * regAction u f y
  let errNeg (f : G → ℝ) : G → ℝ := fun y => ∑ u ∈ U, (σ u : ℝ) * regAction u⁻¹ f y
  have herrPos_bound : ∀ f : G → ℝ, normSq (errPos f) ≤ (η * ((M * L : ℕ) : ℝ)) ^ 2 * normSq f := by
    intro f
    have hsplit : ∀ y : G, errPos f y =
        ∑ w : W, regAction (z w) (fun x => ∑ a ∈ A' w, (σw w a : ℝ) * regAction a f x) y := by
      intro y
      unfold errPos
      rw [hU_part, Finset.sum_biUnion fun w₁ _ w₂ _ h => hU_disj w₁ w₂ h]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.sum_image fun _ _ _ _ h => mul_left_cancel h]
      refine Finset.sum_congr rfl fun a ha => ?_
      have haA : a ∈ A := (Finset.mem_filter.mp ha).1
      rw [hσ_row w a haA]
      simp [regAction, mul_inv_rev, mul_assoc]
    -- Triangle inequality over `M` rows via Cauchy–Schwarz: `‖∑_w v_w‖² ≤ M * ∑_w ‖v_w‖²`!
    let rowVec : W → G → ℝ := fun w =>
      regAction (z w) (fun x => ∑ a ∈ A' w, (σw w a : ℝ) * regAction a f x)
    have hrow_norm : ∀ w : W, normSq (rowVec w) ≤ (η * (L : ℝ)) ^ 2 * normSq f := by
      intro w
      rw [show rowVec w = _ from rfl, regAction_normSq]
      exact hσw_norm w f
    have hcs : ∀ y : G, (∑ w : W, rowVec w y) ^ 2 ≤ (M : ℝ) * ∑ w : W, (rowVec w y) ^ 2 := by
      intro y
      have hnn : 0 ≤ ∑ w₁ : W, ∑ w₂ : W, (rowVec w₁ y - rowVec w₂ y) ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hexp : ∑ w₁ : W, ∑ w₂ : W, (rowVec w₁ y - rowVec w₂ y) ^ 2 =
          2 * ((M : ℝ) * ∑ w : W, (rowVec w y) ^ 2 - (∑ w : W, rowVec w y) ^ 2) := by
        calc
          _ = ∑ w₁ : W, ∑ w₂ : W,
                ((rowVec w₁ y) ^ 2 - 2 * (rowVec w₁ y * rowVec w₂ y) + (rowVec w₂ y) ^ 2) :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
          _ = _ := by
                simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
                  Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum,
                  ← Finset.sum_mul, sq, M]
                ring
      linarith
    rw [normSq_eq_sum_sq]
    simp_rw [hsplit]
    calc
      ∑ y : G, (∑ w : W, rowVec w y) ^ 2
          ≤ ∑ y : G, (M : ℝ) * ∑ w : W, (rowVec w y) ^ 2 := Finset.sum_le_sum fun y _ => hcs y
      _ = (M : ℝ) * ∑ w : W, normSq (rowVec w) := by
            rw [← Finset.mul_sum, Finset.sum_comm]; simp_rw [normSq_eq_sum_sq]
      _ ≤ (M : ℝ) * ∑ _w : W, ((η * (L : ℝ)) ^ 2 * normSq f) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => hrow_norm w) (Nat.cast_nonneg _)
      _ = (η * ((M * L : ℕ) : ℝ)) ^ 2 * normSq f := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, M, Nat.cast_mul]; ring
  -- Adjoint bound for `errNeg`: `⟨errNeg f, h⟩ = ⟨f, errPos h⟩`, so `‖errNeg f‖ ≤ M * η * L * ‖f‖`!
  have herrNeg_bound : ∀ f : G → ℝ, normSq (errNeg f) ≤ (η * ((M * L : ℕ) : ℝ)) ^ 2 * normSq f := by
    intro f
    let g := errNeg f
    have hadj : innerProd g g = innerProd f (errPos g) := by
      change ∑ y : G, (∑ u ∈ U, (σ u : ℝ) * regAction u⁻¹ f y) * g y =
        ∑ x : G, f x * (∑ u ∈ U, (σ u : ℝ) * regAction u g x)
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hL : ∑ y : G, (σ u : ℝ) * regAction u⁻¹ f y * g y =
          (σ u : ℝ) * innerProd (regAction u⁻¹ f) g := by
        rw [innerProd, Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
      have hR : ∑ x : G, f x * ((σ u : ℝ) * regAction u g x) =
          (σ u : ℝ) * innerProd f (regAction u g) := by
        rw [innerProd, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
      rw [hL, hR]
      congr 1
      have h1 := regAction_innerProd u (regAction u⁻¹ f) g
      rw [← regAction_mul, mul_inv_cancel, regAction_one] at h1
      exact h1.symm
    have hcs := innerProd_sq_le f (errPos g)
    rw [← hadj] at hcs
    have hpos_g := herrPos_bound g
    have h4 : (normSq g) ^ 2 ≤ normSq f * ((η * ((M * L : ℕ) : ℝ)) ^ 2 * normSq g) :=
      hcs.trans (mul_le_mul_of_nonneg_left hpos_g (normSq_nonneg f))
    by_cases hg0 : normSq g = 0
    · rw [show normSq (errNeg f) = normSq g from rfl, hg0]
      exact mul_nonneg (sq_nonneg _) (normSq_nonneg f)
    · have hg_pos : 0 < normSq g := lt_of_le_of_ne (normSq_nonneg g) (Ne.symm hg0)
      change normSq g ≤ _
      nlinarith
  -- Step 1: Test `hop_id` on constant `f ≡ 1` to bound `||S| - M * L| ≤ η * M * L`!
  have hS_diff : |(S.card : ℝ) - ((M * L : ℕ) : ℝ)| ≤ η * ((M * L : ℕ) : ℝ) := by
    let ones : G → ℝ := fun _ => 1
    have hones_norm : normSq ones = (Fintype.card G : ℝ) := by
      simp [normSq_eq_sum_sq, ones]
    have herr_ones : ∀ y : G, errPos ones y = ∑ u ∈ U, (σ u : ℝ) := fun _ => by
      simp [errPos, regAction, ones]
    have hconst_id : 2 * (S.card : ℝ) - 2 * ((M * L : ℕ) : ℝ) = 2 * ∑ u ∈ U, (σ u : ℝ) := by
      have h := hop_id ones 1
      simp only [regAction, ones, mul_one, Finset.sum_const, nsmul_eq_mul, hT_card] at h
      have h2 : ∑ u ∈ U, (σ u : ℝ) * (1 + 1) = 2 * ∑ u ∈ U, (σ u : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by ring
      linarith
    have hbound_ones := herrPos_bound ones
    have hL_ones : normSq (errPos ones) = (Fintype.card G : ℝ) * (∑ u ∈ U, (σ u : ℝ)) ^ 2 := by
      simp [normSq_eq_sum_sq, herr_ones, Finset.sum_const, nsmul_eq_mul]
    rw [hL_ones, hones_norm] at hbound_ones
    have hG_pos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hsq : (∑ u ∈ U, (σ u : ℝ)) ^ 2 ≤ (η * ((M * L : ℕ) : ℝ)) ^ 2 := by nlinarith
    have hdiff_eq : (S.card : ℝ) - ((M * L : ℕ) : ℝ) = ∑ u ∈ U, (σ u : ℝ) := by linarith
    rw [hdiff_eq, abs_le]
    have hnn : 0 ≤ η * ((M * L : ℕ) : ℝ) := mul_nonneg hη0 (Nat.cast_nonneg _)
    constructor <;> nlinarith
  have hS_lo : (1 - η) * ((M * L : ℕ) : ℝ) ≤ (S.card : ℝ) := by linarith [(abs_le.mp hS_diff).1]
  have hS_hi : (S.card : ℝ) ≤ (1 + η) * ((M * L : ℕ) : ℝ) := by linarith [(abs_le.mp hS_diff).2]
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := by nlinarith
  have hSne : S.Nonempty := Finset.card_pos.mp (by exact_mod_cast hS_pos)
  have hbias_nn : 0 ≤ 2 * η / (1 - η) := div_nonneg (by linarith) (by linarith)
  refine ⟨S, hSne, hS_inv, hS_lo, hS_hi, hSne, hbias_nn, fun f hf => ?_⟩
  -- Step 2: Bound `2 ∑_{s ∈ S} L_s f = ∑_{x ∈ T} L_x f + ∑_{x ∈ T} L_{x⁻¹} f + errPos f + errNeg f`!
  let v₁ : G → ℝ := fun y => ∑ x ∈ T, regAction x f y
  let v₂ : G → ℝ := fun y => ∑ x ∈ T, regAction x⁻¹ f y
  have hv₁_norm : normSq v₁ ≤ (η * ((M * L : ℕ) : ℝ)) ^ 2 * normSq f := by
    have hb := hT_bias.2.2 f hf
    have hscale : normSq (cayleyAvgFinset T f) = normSq v₁ / (T.card : ℝ) ^ 2 := by
      rw [normSq_eq_sum_sq, normSq_eq_sum_sq]
      simp_rw [cayleyAvgFinset, v₁, div_pow]
      rw [← Finset.sum_div]
    rw [hscale, hT_card, div_le_iff₀ (sq_pos_of_pos hML_pos)] at hb
    linarith
  have hv₂_norm : normSq v₂ ≤ (η * ((M * L : ℕ) : ℝ)) ^ 2 * normSq f := by
    -- Push `hasBias_inv` through enumeration of `T`!
    let eT : Fin T.card ≃ T := (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
    let Tlist : Fin T.card → G := fun i => (eT i).1
    have hTlist_avg : ∀ g : G → ℝ, cayleyAvg Tlist g = cayleyAvgFinset T g := by
      intro g; ext x; unfold cayleyAvg cayleyAvgFinset Tlist; congr 1
      rw [Fintype.sum_equiv eT (fun i => regAction (eT i).1 g x) (fun s : T => regAction s.1 g x) (fun _ => rfl)]
      exact Finset.sum_coe_sort T (fun s => regAction s g x)
    have hTlist_bias : HasBias Tlist η :=
      ⟨hT_bias.1.card_pos, hT_bias.2.1, fun g hg => by rw [hTlist_avg]; exact hT_bias.2.2 g hg⟩
    have hinv := (hasBias_inv hTlist_bias).2.2 f hf
    have hinv_eq : cayleyAvg (fun i => (Tlist i)⁻¹) f = fun y => v₂ y / (T.card : ℝ) := by
      ext y; unfold cayleyAvg v₂ Tlist; congr 1
      rw [Fintype.sum_equiv eT (fun i => regAction (eT i).1⁻¹ f y) (fun s : T => regAction s.1⁻¹ f y) (fun _ => rfl)]
      exact Finset.sum_coe_sort T (fun s => regAction s⁻¹ f y)
    rw [hinv_eq] at hinv
    have hscale : normSq (fun y => v₂ y / (T.card : ℝ)) = normSq v₂ / (T.card : ℝ) ^ 2 := by
      rw [normSq_eq_sum_sq, normSq_eq_sum_sq]
      simp_rw [div_pow]
      rw [← Finset.sum_div]
    rw [hscale, hT_card, div_le_iff₀ (sq_pos_of_pos hML_pos)] at hinv
    linarith
  let C : ℝ := η * ((M * L : ℕ) : ℝ)
  have hC_nn : 0 ≤ C := mul_nonneg hη0 (Nat.cast_nonneg _)
  -- Helper: `‖u + w‖ ≤ a + b` from `normSq_add` + Cauchy–Schwarz!
  have hnorm_add : ∀ (u w : G → ℝ) (a b : ℝ), 0 ≤ a → 0 ≤ b →
      normSq u ≤ a ^ 2 * normSq f → normSq w ≤ b ^ 2 * normSq f →
      normSq (fun y => u y + w y) ≤ (a + b) ^ 2 * normSq f := by
    intro u w a b ha hb hu hw
    have hcs := abs_innerProd_le_of_normSq ha hb (normSq_nonneg f) hu hw
    rw [normSq_add]
    linarith [(le_abs_self _).trans hcs]
  have h2S_eq : (fun y => 2 * ∑ s ∈ S, regAction s f y) =
      fun y => (v₁ y + v₂ y) + (errPos f y + errNeg f y) := by
    ext y
    have h := hop_id f y
    have herr_split : ∑ a ∈ U, (σ a : ℝ) * (regAction a f y + regAction a⁻¹ f y) =
        errPos f y + errNeg f y := by
      simp_rw [mul_add, Finset.sum_add_distrib]; rfl
    rw [herr_split] at h
    dsimp only [v₁, v₂]
    linarith
  have h12 := hnorm_add v₁ v₂ C C hC_nn hC_nn hv₁_norm hv₂_norm
  have h34 := hnorm_add (errPos f) (errNeg f) C C hC_nn hC_nn (herrPos_bound f) (herrNeg_bound f)
  have h1234 := hnorm_add (fun y => v₁ y + v₂ y) (fun y => errPos f y + errNeg f y)
    (C + C) (C + C) (by linarith) (by linarith) h12 h34
  rw [← h2S_eq] at h1234
  have h2S_scale : normSq (fun y => 2 * ∑ s ∈ S, regAction s f y) =
      4 * normSq (fun y => ∑ s ∈ S, regAction s f y) := by
    simp only [normSq_eq_sum_sq, mul_pow, ← Finset.mul_sum]; norm_num
  rw [h2S_scale] at h1234
  have hS_norm : normSq (fun y => ∑ s ∈ S, regAction s f y) ≤ (2 * C) ^ 2 * normSq f := by linarith
  have havg_scale : normSq (cayleyAvgFinset S f) =
      normSq (fun y => ∑ s ∈ S, regAction s f y) / (S.card : ℝ) ^ 2 := by
    rw [normSq_eq_sum_sq, normSq_eq_sum_sq]
    simp_rw [cayleyAvgFinset, div_pow]
    rw [← Finset.sum_div]
  rw [havg_scale, div_le_iff₀ (sq_pos_of_pos hS_pos)]
  have hcoeff : (2 * C) ^ 2 ≤ (2 * η / (1 - η)) ^ 2 * (S.card : ℝ) ^ 2 := by
    have h1 : 2 * C ≤ (2 * η / (1 - η)) * (S.card : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : (0 : ℝ) < 1 - η)]
      dsimp only [C]; nlinarith
    nlinarith
  exact (hS_norm.trans (mul_le_mul_of_nonneg_right hcoeff (normSq_nonneg f))).trans_eq (by ring)

/-- Right-multiplication by ANY nonempty `A : Finset G` preserves walk spectral bias `η`
when all `M * L` products `z w * a` are pairwise distinct (`rounding.md` §4:
"Its bias is at most `η` since the mean operator on the right factor has norm at most one"). -/
theorem hasBias_mul_right_finset
    {W : Type*} [Fintype W] [Nonempty W] [DecidableEq W]
    (z : W → G) (A : Finset G) (hA : A.Nonempty)
    (hdist : ∀ (w₁ w₂ : W) (a₁ a₂ : A), z w₁ * a₁.1 = z w₂ * a₂.1 → w₁ = w₂ ∧ a₁ = a₂)
    {η : ℝ} (hη0 : 0 ≤ η)
    (hz_bias : ∀ f : G → ℝ, IsZeroMean f →
      normSq (fun x => (∑ w : W, regAction (z w) f x) / (Fintype.card W : ℝ)) ≤ η ^ 2 * normSq f) :
    let T : Finset G := (Finset.univ : Finset W).biUnion fun w => A.image fun a => z w * a
    T.card = Fintype.card W * A.card ∧ FinsetHasBias T η := by
  classical
  intro T
  have hrow_disj : ∀ w₁ w₂ : W, w₁ ≠ w₂ →
      Disjoint (A.image fun a => z w₁ * a) (A.image fun a => z w₂ * a) := by
    intro w₁ w₂ hne
    rw [Finset.disjoint_left]
    intro x h1 h2
    rcases Finset.mem_image.mp h1 with ⟨a₁, ha₁, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨a₂, ha₂, heq⟩
    exact hne (hdist w₁ w₂ ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ heq.symm).1
  have hrow_card : ∀ w : W, (A.image fun a => z w * a).card = A.card := fun w =>
    Finset.card_image_of_injective A fun _ _ h => mul_left_cancel h
  have hT_card : T.card = Fintype.card W * A.card := by
    rw [show T = _ from rfl, Finset.card_biUnion fun w₁ _ w₂ _ h => hrow_disj w₁ w₂ h]
    rw [Finset.sum_congr rfl fun w _ => hrow_card w, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hTne : T.Nonempty := Finset.card_pos.mp (by rw [hT_card]; exact Nat.mul_pos Fintype.card_pos hA.card_pos)
  refine ⟨hT_card, hTne, hη0, fun f hf => ?_⟩
  let M : ℝ := (Fintype.card W : ℝ)
  let L : ℝ := (A.card : ℝ)
  have hLpos : 0 < L := Nat.cast_pos.mpr hA.card_pos
  let gA : G → G → ℝ := fun a x => (∑ w : W, regAction (z w) (regAction a f) x) / M
  have havg_eq : cayleyAvgFinset T f = fun x => (∑ a ∈ A, gA a x) / L := by
    ext x
    unfold cayleyAvgFinset gA
    rw [hT_card, show T = _ from rfl, Finset.sum_biUnion fun w₁ _ w₂ _ h => hrow_disj w₁ w₂ h]
    have hrow_sum : ∀ w : W, ∑ s ∈ A.image (fun a => z w * a), regAction s f x =
        ∑ a ∈ A, regAction (z w) (regAction a f) x := by
      intro w
      rw [Finset.sum_image fun _ _ _ _ h => mul_left_cancel h]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp [regAction, mul_inv_rev, mul_assoc]
    simp_rw [hrow_sum]
    rw [Finset.sum_comm, ← Finset.sum_div, div_div]
    push_cast; rfl
  have hpt : ∀ x : G, ((∑ a ∈ A, gA a x) / L) ^ 2 ≤ (∑ a ∈ A, (gA a x) ^ 2) / L := by
    intro x
    have hcs : (∑ a ∈ A, gA a x) ^ 2 ≤ L * ∑ a ∈ A, (gA a x) ^ 2 := by
      have hnn : 0 ≤ ∑ a₁ ∈ A, ∑ a₂ ∈ A, (gA a₁ x - gA a₂ x) ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hexp : ∑ a₁ ∈ A, ∑ a₂ ∈ A, (gA a₁ x - gA a₂ x) ^ 2 =
          2 * (L * ∑ a ∈ A, (gA a x) ^ 2 - (∑ a ∈ A, gA a x) ^ 2) := by
        calc
          _ = ∑ a₁ ∈ A, ∑ a₂ ∈ A, ((gA a₁ x) ^ 2 - 2 * (gA a₁ x * gA a₂ x) + (gA a₂ x) ^ 2) :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
          _ = _ := by
                simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
                  Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, sq, L]
                ring
      linarith
    rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hLpos) hLpos]
    nlinarith
  rw [havg_eq, normSq_eq_sum_sq]
  calc
    ∑ x : G, ((∑ a ∈ A, gA a x) / L) ^ 2
        ≤ ∑ x : G, (∑ a ∈ A, (gA a x) ^ 2) / L := Finset.sum_le_sum fun x _ => hpt x
    _ = (∑ a ∈ A, normSq (gA a)) / L := by
          rw [← Finset.sum_div, Finset.sum_comm]; simp_rw [normSq_eq_sum_sq]
    _ ≤ (∑ _a ∈ A, η ^ 2 * normSq f) / L := by
          refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => ?_) hLpos.le
          have hb := hz_bias (regAction a f) (regAction_zeroMean a hf)
          rwa [regAction_normSq] at hb
    _ = η ^ 2 * normSq f := by
          simp only [Finset.sum_const, nsmul_eq_mul, L, mul_div_cancel_left₀ _ (ne_of_gt hLpos)]

/-- **Prescribed-Bias Genuine Symmetric Set Theorem (General Group, `accuracy.md` + `rounding.md`):**
Combining `noncommuting_collision_free` (`accuracy.md` §2), `small_group_order_symmetric_expander`
(`rounding.md` §2), `exists_large_order_or_poly_subgroup` / `exists_large_order_or_medium_subgroup`
+ `sign_control_subgroup` / `sign_control_segment` (`rounding.md` §3), and
`weight_correction_symmetric_finset` (`rounding.md` §4):

Given a walk collision spec `spec : WalkRecordSpec G t` (with `M = |W| ≥ 1` words) whose output
`spec.wordVal b u` achieves bias `≤ η` (`0 < η ≤ 1/8`) for EVERY multiplier assignment `(b, u)`
(as proved by `RegisterWalkSystem.matrix_walk_bias_bound`), and signing parameters `(L, D)` with
`L ≥ 2`, `D ≥ L`, and signing bounds `≤ η * L`:
- If `|G| > (M * L)^2` and `G` admits either an element of order `≥ L` or a subgroup of order
  in `[L, D]` (automatic when `|G| ≥ L^L` WITHOUT Feit–Thompson, OR when `|G| ≥ L` with
  `D = 2 * L^4` UNDER `FeitThompsonOddOrder`!),
- OR if `|G| ≤ max ((M * L)^2) (L^L)` (handled by `small_group_order_symmetric_expander`),

there exists a nonempty inverse-closed set `S : Finset G` with `FinsetHasBias S (2 * η / (1 - 2 * η))`
and cardinality at most `max ((1 + η) * M * L) ((1 + 2 * η) * m_small)`! -/
theorem prescribed_bias_symmetric_set_of_walk (hGT : GoldenThompsonIneq)
    {t : ℕ} (spec : WalkRecordSpec G t) [Nonempty spec.W]
    {η : ℝ} (hη0 : 0 < η) (hη8 : η ≤ 1 / 8)
    (hwalk_bias : ∀ (b : spec.Y → G) (u : ∀ j : Fin (t + 1), spec.B j → G)
      (f : G → ℝ), IsZeroMean f →
      normSq (fun x => (∑ w : spec.W, regAction (spec.wordVal b u w) f x) / (Fintype.card spec.W : ℝ)) ≤
        η ^ 2 * normSq f)
    {L D : ℕ} (hL : 2 ≤ L)
    (hsub_sign : (η / 4) * (L : ℝ) + Real.log (4 * (D : ℝ)) / (η / 4) ≤ η * (L : ℝ))
    (hseg_sign : Real.sqrt 2 * ((η / 4) * (L : ℝ) + Real.log (8 * (L : ℝ)) / (η / 4)) ≤ η * (L : ℝ))
    (hstruct : (Fintype.card spec.W * L) ^ 2 < Fintype.card G →
      (∃ g : G, L ≤ orderOf g) ∨ (∃ H : Subgroup G, L ≤ Nat.card H ∧ Nat.card H ≤ D)) :
    ∃ S : Finset G,
      S.Nonempty ∧
      (∀ x : G, x ∈ S ↔ x⁻¹ ∈ S) ∧
      (S.card : ℝ) ≤ max ((1 + η) * ((Fintype.card spec.W * L : ℕ) : ℝ))
        ((1 + 2 * η) * (8 * Real.log (2 * (((min (Fintype.card G) ((Fintype.card spec.W * L) ^ 2) : ℕ) : ℝ) + 1)) / η ^ 2)) ∧
      FinsetHasBias S (2 * η / (1 - 2 * η)) := by
  classical
  by_cases hbig : (Fintype.card spec.W * L) ^ 2 < Fintype.card G
  · -- Large group case: build `A` (`|A| = L`) with sign control `≤ η * L`, choose collision-free
    -- walk multipliers, and apply `weight_correction_symmetric_finset`!
    have hA_exists : ∃ A : Finset G, A.card = L ∧
        ∀ A' : Finset G, A' ⊆ A → ∃ σ : G → ℤ,
          (∀ a, σ a = 1 ∨ σ a = -1) ∧
          ∀ f : G → ℝ, normSq (fun x => ∑ a ∈ A', (σ a : ℝ) * regAction a f x) ≤
            (η * (L : ℝ)) ^ 2 * normSq f := by
      rcases hstruct hbig with ⟨g, hord⟩ | ⟨H, hHL, hHD⟩
      · -- Cyclic segment `A = {g^j | j < L}`!
        have hinj : Function.Injective (fun j : Fin L => g ^ j.1) := by
          intro j₁ j₂ heq
          have hmod : j₁.1 ≡ j₂.1 [MOD orderOf g] := pow_eq_pow_iff_modEq.mp heq
          rw [Nat.ModEq, Nat.mod_eq_of_lt (lt_of_lt_of_le j₁.isLt hord),
            Nat.mod_eq_of_lt (lt_of_lt_of_le j₂.isLt hord)] at hmod
          exact Fin.ext hmod
        let A : Finset G := (Finset.univ : Finset (Fin L)).image fun j => g ^ j.1
        have hAcard : A.card = L := by
          rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
        refine ⟨A, hAcard, fun A' hA' => ?_⟩
        obtain ⟨σ, hσpm, hσb⟩ := sign_control_segment hGT (by omega) g hord A' hA'
          (θ := η / 4) (by linarith) (by linarith)
        refine ⟨σ, hσpm, fun f => (hσb f).trans (mul_le_mul_of_nonneg_right ?_ (normSq_nonneg f))⟩
        have hA'_le : (A'.card : ℝ) ≤ (L : ℝ) := by
          have : A'.card ≤ L := hAcard ▸ Finset.card_le_card hA'
          exact_mod_cast this
        have hB_le : (η / 4) * (A'.card : ℝ) + Real.log (8 * (L : ℝ)) / (η / 4) ≤
            (η / 4) * (L : ℝ) + Real.log (8 * (L : ℝ)) / (η / 4) := by nlinarith
        have hB_nn : 0 ≤ (η / 4) * (A'.card : ℝ) + Real.log (8 * (L : ℝ)) / (η / 4) := by
          have hlog_nn : 0 ≤ Real.log (8 * (L : ℝ)) :=
            Real.log_nonneg (by
              have : (1 : ℝ) ≤ (L : ℝ) := Nat.one_le_cast.mpr (by omega)
              linarith)
          positivity
        have hsq : (Real.sqrt 2 * ((η / 4) * (A'.card : ℝ) + Real.log (8 * (L : ℝ)) / (η / 4))) ^ 2 ≤
            (η * (L : ℝ)) ^ 2 := by
          have h1 : Real.sqrt 2 * ((η / 4) * (A'.card : ℝ) + Real.log (8 * (L : ℝ)) / (η / 4)) ≤
              η * (L : ℝ) :=
            (mul_le_mul_of_nonneg_left hB_le (Real.sqrt_nonneg 2)).trans hseg_sign
          have hnn : 0 ≤ Real.sqrt 2 * ((η / 4) * (A'.card : ℝ) + Real.log (8 * (L : ℝ)) / (η / 4)) := by
            positivity
          nlinarith
        have heq : (Real.sqrt 2 * ((η / 4) * (A'.card : ℝ) + Real.log (8 * (L : ℝ)) / (η / 4))) ^ 2 =
            2 * ((η / 4) * (A'.card : ℝ) + Real.log (8 * (L : ℝ)) / (η / 4)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]
        rwa [heq] at hsq
      · -- Subgroup `H` (`L ≤ |H| ≤ D`): pick any `L`-subset `A ⊆ H`!
        let Hfin : Finset G := Finset.univ.filter fun x : G => x ∈ H
        have hHfin_card : Hfin.card = Nat.card H := by
          rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]
        obtain ⟨A, hAH, hAcard⟩ := Finset.exists_subset_card_eq (hHfin_card ▸ hHL)
        refine ⟨A, hAcard, fun A' hA' => ?_⟩
        have hA'_inH : ∀ a ∈ A', a ∈ H := fun a ha => (Finset.mem_filter.mp (hAH (hA' ha))).2
        obtain ⟨σ, hσpm, hσb⟩ := sign_control_subgroup hGT H A' hA'_inH
          (θ := η / 4) (by linarith) (by linarith)
        refine ⟨σ, hσpm, fun f => (hσb f).trans (mul_le_mul_of_nonneg_right ?_ (normSq_nonneg f))⟩
        have hA'_le : (A'.card : ℝ) ≤ (L : ℝ) := by
          have : A'.card ≤ L := hAcard ▸ Finset.card_le_card hA'
          exact_mod_cast this
        have hH_le_D : (Nat.card H : ℝ) ≤ (D : ℝ) := by exact_mod_cast hHD
        have hHposN : 1 ≤ Nat.card H := by rw [Nat.card_eq_fintype_card]; exact Fintype.card_pos
        have hlog_le : Real.log (4 * (Nat.card H : ℝ)) ≤ Real.log (4 * (D : ℝ)) := by
          have hHpos : (0 : ℝ) < 4 * (Nat.card H : ℝ) := by
            have : (0 : ℝ) < (Nat.card H : ℝ) := Nat.cast_pos.mpr hHposN
            positivity
          exact Real.log_le_log hHpos (by linarith)
        have hB_le : (η / 4) * (A'.card : ℝ) + Real.log (4 * (Nat.card H : ℝ)) / (η / 4) ≤
            η * (L : ℝ) := by
          have hdiv : Real.log (4 * (Nat.card H : ℝ)) / (η / 4) ≤
              Real.log (4 * (D : ℝ)) / (η / 4) :=
            div_le_div_of_nonneg_right hlog_le (by linarith)
          nlinarith [hsub_sign]
        have hB_nn : 0 ≤ (η / 4) * (A'.card : ℝ) + Real.log (4 * (Nat.card H : ℝ)) / (η / 4) := by
          have hlog_nn : 0 ≤ Real.log (4 * (Nat.card H : ℝ)) :=
            Real.log_nonneg (by
              have : (1 : ℝ) ≤ (Nat.card H : ℝ) := Nat.one_le_cast.mpr hHposN
              linarith)
          positivity
        nlinarith
    obtain ⟨A, hAcard, hAsign⟩ := hA_exists
    have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨b, u, hdist⟩ := noncommuting_collision_free spec A (by rwa [hAcard])
    let T : Finset G := (Finset.univ : Finset spec.W).biUnion fun w => A.image fun a => spec.wordVal b u w * a
    have hT_res := hasBias_mul_right_finset (spec.wordVal b u) A hAne hdist hη0.le (hwalk_bias b u)
    obtain ⟨S, hSne, hSinv, _, hShi, hSbias⟩ := weight_correction_symmetric_finset
      (spec.wordVal b u) A hAne hdist hη0.le (by linarith) T rfl hT_res.2
      (fun A' hA' => by simpa [hAcard] using hAsign A' hA')
    refine ⟨S, hSne, hSinv, ?_, ?_⟩
    · rw [hAcard] at hShi
      exact hShi.trans (le_max_left _ _)
    · refine ⟨hSbias.1, div_nonneg (by linarith) (by linarith), fun f hf => ?_⟩
      have h1 := hSbias.2.2 f hf
      have hmono : 2 * η / (1 - η) ≤ 2 * η / (1 - 2 * η) :=
        div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
      have hnn : 0 ≤ 2 * η / (1 - η) := div_nonneg (by linarith) (by linarith)
      have hsq : (2 * η / (1 - η)) ^ 2 ≤ (2 * η / (1 - 2 * η)) ^ 2 := by nlinarith
      exact h1.trans (mul_le_mul_of_nonneg_right hsq (normSq_nonneg f))
  · -- Small group case: apply `small_group_order_symmetric_expander` directly!
    obtain ⟨S, hSne, hSinv, hShi, hSbias⟩ :=
      small_group_order_symmetric_expander (G := G) hGT hη0 hη8 le_rfl
    have hmin : min (Fintype.card G) ((Fintype.card spec.W * L) ^ 2) = Fintype.card G :=
      Nat.min_eq_left (not_lt.mp hbig)
    refine ⟨S, hSne, hSinv, ?_, hSbias⟩
    rw [hmin]
    exact hShi.trans (le_max_right _ _)

end WeightCorrection

end PermExpanders
