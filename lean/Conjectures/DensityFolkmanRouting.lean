import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Push
import Conjectures.DensityFolkmanLinesProb

/-!
# Valiant–Brebner Deletion-Resistant Butterfly Routing (`routing.md` §1)

Proves unconditionally the complete routing lemma from
`results/bollobas-erdos-tuza-maximum-sets/routing.md` §1:

Let `Q ≥ 10`, `1 ≤ t ≤ Q`, `M = 2^t`, `R = Q^2`. On the `(2t + 1)`-column
butterfly network with addresses `Addr t := Fin t → Bool` and `R` copies per
internal position (1 copy at input column `0` and output column `2t`), where
step `k → k + 1` flips or keeps bit `k % t`:

After forbidding any set `BadPos` of at most `H` positions, there exist
excluded input and output sets `ExclIn`, `ExclOut` of cardinality at most `4 H`
such that EVERY partial matching from `ExclInᶜ` to `ExclOutᶜ` admits
simultaneous valid butterfly routes avoiding `BadPos` and sharing NO copies
(equivalently, load `< R` at every internal position and load `≤ 1` at ends).
-/

namespace DensityFolkman

open Finset

noncomputable section

/-- A `t`-bit network address represented as a bit vector `Fin t → Bool`. -/
abbrev Addr (t : ℕ) := Fin t → Bool

lemma card_addr (t : ℕ) : Fintype.card (Addr t) = 2 ^ t := by
  simp [Addr]

/-- First-half butterfly address at step `k ≤ t` routing from `u` to `z`:
writes bits `0, ..., k - 1` of `z` onto `u`. -/
def vbFirst {t : ℕ} (u z : Addr t) (k : ℕ) : Addr t :=
  fun i => if i.1 < k then z i else u i

/-- Second-half butterfly address at step `k` (`t ≤ k ≤ 2t`) routing from `z` to `v`:
writes bits `0, ..., k - t - 1` of `v` onto `z`. -/
def vbSecond {t : ℕ} (z v : Addr t) (k : ℕ) : Addr t :=
  fun i => if i.1 < k - t then v i else z i

/-- Full Valiant–Brebner route `u → z → v` across columns `0..2t`. -/
def vbRoute {t : ℕ} (u z v : Addr t) (k : Fin (2 * t + 1)) : Addr t :=
  if k.1 ≤ t then vbFirst u z k.1 else vbSecond z v k.1

lemma vbRoute_zero {t : ℕ} (u z v : Addr t) :
    vbRoute u z v ⟨0, by omega⟩ = u := by
  ext i
  simp [vbRoute, vbFirst]

lemma vbRoute_mid {t : ℕ} (u z v : Addr t) :
    vbRoute u z v ⟨t, by omega⟩ = z := by
  ext i
  simp [vbRoute, vbFirst, i.2]

lemma vbRoute_last {t : ℕ} (u z v : Addr t) :
    vbRoute u z v ⟨2 * t, by omega⟩ = v := by
  ext i
  by_cases ht : t = 0
  · subst ht; exact Fin.elim0 i
  · have hnot : ¬ (2 * t ≤ t) := by omega
    have hlt : i.1 < 2 * t - t := by omega
    simp [vbRoute, hnot, vbSecond, hlt]

lemma vbRoute_eq_vbSecond {t : ℕ} (u z v : Addr t) (k : Fin (2 * t + 1)) (hk : t ≤ k.1) :
    vbRoute u z v k = vbSecond z v k.1 := by
  by_cases heq : k.1 = t
  · ext i
    simp [vbRoute, vbFirst, vbSecond, heq, i.2]
  · have hnot : ¬ k.1 ≤ t := by omega
    simp [vbRoute, hnot]

/-- A butterfly step from column `k` to `k + 1` changes ONLY bit `k % t`. -/
def IsButterflyStep {t : ℕ} (k : ℕ) (w₁ w₂ : Addr t) : Prop :=
  ∀ i : Fin t, i.1 ≠ k % t → w₂ i = w₁ i

lemma vbRoute_step {t : ℕ} (u z v : Addr t) (k : ℕ) (hk : k < 2 * t) :
    IsButterflyStep k (vbRoute u z v ⟨k, by omega⟩) (vbRoute u z v ⟨k + 1, by omega⟩) := by
  intro i hi
  by_cases hk1 : k < t
  · have hle1 : k ≤ t := by omega
    have hle2 : k + 1 ≤ t := by omega
    have hmod : k % t = k := Nat.mod_eq_of_lt hk1
    rw [hmod] at hi
    simp only [vbRoute, hle1, hle2, ↓reduceIte, vbFirst]
    have hiff : i.1 < k + 1 ↔ i.1 < k := by omega
    simp [hiff]
  · have hge : t ≤ k := by omega
    have hge2 : t ≤ k + 1 := by omega
    rw [vbRoute_eq_vbSecond u z v ⟨k, by omega⟩ hge,
        vbRoute_eq_vbSecond u z v ⟨k + 1, by omega⟩ hge2]
    have hmod : k % t = k - t := by
      have h1 : k = t + (k - t) := by omega
      have h2 : k - t < t := by omega
      conv_lhs => rw [h1, Nat.add_mod_left]
      exact Nat.mod_eq_of_lt h2
    rw [hmod] at hi
    simp only [vbSecond]
    have hiff : i.1 < k + 1 - t ↔ i.1 < k - t := by omega
    simp [hiff]

/-- Exact uniformity of first-half addresses: for any column `k` and target `w`,
exactly `2^t` pairs `(u, z)` satisfy `vbFirst u z k = w`. -/
lemma card_vbFirst_eq {t : ℕ} (k : ℕ) (w : Addr t) :
    ((Finset.univ : Finset (Addr t × Addr t)).filter
      (fun p => vbFirst p.1 p.2 k = w)).card = 2 ^ t := by
  have hbij : ((Finset.univ : Finset (Addr t × Addr t)).filter
      (fun p => vbFirst p.1 p.2 k = w)).card = (Finset.univ : Finset (Addr t)).card := by
    refine Finset.card_bij
      (fun p _ => fun i => if i.1 < k then p.1 i else p.2 i)
      (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 : vbFirst p₁.1 p₁.2 k = w := (Finset.mem_filter.mp hp₁).2
      have h2 : vbFirst p₂.1 p₂.2 k = w := (Finset.mem_filter.mp hp₂).2
      apply Prod.ext <;> ext i
      · by_cases hi : i.1 < k
        · have := congrFun heq i; simpa [hi] using this
        · have e1 := congrFun h1 i; have e2 := congrFun h2 i
          simp only [vbFirst, hi, ↓reduceIte] at e1 e2; exact e1.trans e2.symm
      · by_cases hi : i.1 < k
        · have e1 := congrFun h1 i; have e2 := congrFun h2 i
          simp only [vbFirst, hi, ↓reduceIte] at e1 e2; exact e1.trans e2.symm
        · have := congrFun heq i; simpa [hi] using this
    · intro r _
      let u : Addr t := fun i => if i.1 < k then r i else w i
      let z : Addr t := fun i => if i.1 < k then w i else r i
      refine ⟨(u, z), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · ext i; by_cases hi : i.1 < k <;> simp [vbFirst, u, z, hi]
      · ext i; by_cases hi : i.1 < k <;> simp [u, z, hi]
  rw [hbij, Finset.card_univ, card_addr]

/-- Exact uniformity of second-half addresses: for any column `k` and target `w`,
exactly `2^t` pairs `(v, z)` satisfy `vbSecond z v k = w`. -/
lemma card_vbSecond_eq {t : ℕ} (k : ℕ) (w : Addr t) :
    ((Finset.univ : Finset (Addr t × Addr t)).filter
      (fun p => vbSecond p.2 p.1 k = w)).card = 2 ^ t := by
  have hswap : ((Finset.univ : Finset (Addr t × Addr t)).filter
      (fun p => vbSecond p.2 p.1 k = w)).card =
      ((Finset.univ : Finset (Addr t × Addr t)).filter
        (fun p => vbFirst p.1 p.2 (k - t) = w)).card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
    · intro p₁ _ p₂ _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro p hp
      exact ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, rfl⟩
  rw [hswap]
  exact card_vbFirst_eq (t := t) (k - t) w

/-- Elementary symmetric polynomial upper bound (`routing.md` §1):
For `p : ι → ℝ` with `0 ≤ p i`,
`R! * ∑_{|B| = R} ∏_{i ∈ B} p i ≤ (∑ i, p i) ^ R`. -/
lemma factorial_mul_elemSymm_le_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (R : ℕ) :
    (R.factorial : ℝ) * (∑ B ∈ (Finset.univ : Finset ι).powersetCard R, ∏ i ∈ B, p i) ≤
      (∑ i : ι, p i) ^ R := by
  classical
  have hpow : (∑ i : ι, p i) ^ R =
      ∑ f : Fin R → ι, ∏ j : Fin R, p (f j) := by
    calc (∑ i : ι, p i) ^ R = ∏ _j : Fin R, ∑ i : ι, p i := by simp
      _ = ∑ f : Fin R → ι, ∏ j : Fin R, p (f j) := Fintype.prod_sum (fun (_ : Fin R) (i : ι) => p i)
  rw [hpow]
  let Inj := (Finset.univ : Finset (Fin R → ι)).filter (fun f => Function.Injective f)
  have hle_inj : ∑ f ∈ Inj, ∏ j : Fin R, p (f j) ≤
      ∑ f : Fin R → ι, ∏ j : Fin R, p (f j) :=
    Finset.sum_le_univ_sum_of_nonneg (fun f => Finset.prod_nonneg fun j _ => hp (f j))
  have hfib : ∑ f ∈ Inj, ∏ j : Fin R, p (f j) =
      ∑ B ∈ (Finset.univ : Finset ι).powersetCard R,
        ∑ f ∈ Inj.filter (fun f => Finset.univ.image f = B), ∏ j : Fin R, p (f j) := by
    refine (Finset.sum_fiberwise_of_maps_to (fun f hf => ?_) _).symm
    have hinj : Function.Injective f := (Finset.mem_filter.mp hf).2
    refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have heach : ∀ B ∈ (Finset.univ : Finset ι).powersetCard R,
      ∑ f ∈ Inj.filter (fun f => Finset.univ.image f = B), ∏ j : Fin R, p (f j) =
        (R.factorial : ℝ) * ∏ i ∈ B, p i := by
    intro B hB
    have hBcard : B.card = R := (Finset.mem_powersetCard.mp hB).2
    have hterm : ∀ f ∈ Inj.filter (fun f => Finset.univ.image f = B),
        ∏ j : Fin R, p (f j) = ∏ i ∈ B, p i := by
      intro f hf
      rcases Finset.mem_filter.mp hf with ⟨hfInj, himg⟩
      have hinj : Function.Injective f := (Finset.mem_filter.mp hfInj).2
      rw [← himg, Finset.prod_image (fun a _ b _ h => hinj h)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    congr 1
    -- Count injective maps `Fin R → ι` with image `B`: in bijection with `Fin R ≃ {i // i ∈ B}`.
    have hbij : (Inj.filter (fun f => Finset.univ.image f = B)).card =
        Fintype.card (Fin R ≃ {i : ι // i ∈ B}) := by
      rw [← Finset.card_univ]
      refine Finset.card_bij
        (fun f hf =>
          have h1 := Finset.mem_filter.mp hf
          have hinj : Function.Injective f := (Finset.mem_filter.mp h1.1).2
          have himg : Finset.univ.image f = B := h1.2
          Equiv.ofBijective
            (fun j => ⟨f j, himg ▸ Finset.mem_image_of_mem f (Finset.mem_univ j)⟩)
            ⟨fun a b h => hinj (congrArg Subtype.val h), fun ⟨i, hi⟩ => by
              rw [← himg] at hi
              rcases Finset.mem_image.mp hi with ⟨j, _, rfl⟩
              exact ⟨j, rfl⟩⟩)
        (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro f₁ _ f₂ _ heq
        ext j
        exact congrArg (fun e : Fin R ≃ {i // i ∈ B} => (e j).1) heq
      · intro e _
        refine ⟨fun j => (e j).1, ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun a b h => e.injective (Subtype.ext h)⟩, ?_⟩
          ext i
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨fun ⟨j, hj⟩ => hj ▸ (e j).2, fun hi => ⟨e.symm ⟨i, hi⟩, by simp⟩⟩
        · ext j; rfl
    have hcB : Fintype.card {i : ι // i ∈ B} = R := by rw [Fintype.card_coe, hBcard]
    have hcard_eq : Fintype.card (Fin R ≃ {i : ι // i ∈ B}) = R.factorial := by
      rw [Fintype.card_equiv (Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcB])),
        Fintype.card_fin]
    rw [hbij, hcard_eq]
  rw [hfib, Finset.sum_congr rfl heach, ← Finset.mul_sum] at hle_inj
  exact hle_inj

/-- Bound `∑_{|B| = R} ∏_{i ∈ B} p i ≤ (2 * exp 1 / R)^R` whenever `∑ p i ≤ 2`. -/
lemma elemSymm_le_two_exp_div_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i : ι, p i ≤ 2) {R : ℕ} (hR : 0 < R) :
    ∑ B ∈ (Finset.univ : Finset ι).powersetCard R, ∏ i ∈ B, p i ≤
      (2 * Real.exp 1 / (R : ℝ)) ^ R := by
  have h1 := factorial_mul_elemSymm_le_pow p hp R
  have h2 : (∑ i : ι, p i) ^ R ≤ (2 : ℝ) ^ R :=
    pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => hp i) hsum R
  have hfact_pos : (0 : ℝ) < (R.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos R
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have h3 : ∑ B ∈ (Finset.univ : Finset ι).powersetCard R, ∏ i ∈ B, p i ≤
      (2 : ℝ) ^ R / (R.factorial : ℝ) :=
    (le_div_iff₀' hfact_pos).mpr (le_trans h1 h2)
  have hstirling : ((R : ℝ) ^ R) / (R.factorial : ℝ) ≤ Real.exp (R : ℝ) := by
    simpa using Real.pow_div_factorial_le_exp (R : ℝ) (le_of_lt hR_pos) R
  have h4 : (2 : ℝ) ^ R / (R.factorial : ℝ) ≤ (2 * Real.exp 1 / (R : ℝ)) ^ R := by
    have hrew : (2 : ℝ) ^ R / (R.factorial : ℝ) =
        (2 / (R : ℝ)) ^ R * ((R : ℝ) ^ R / (R.factorial : ℝ)) := by
      rw [div_pow]; field_simp [ne_of_gt hR_pos]
    have hexp : Real.exp (R : ℝ) = (Real.exp 1) ^ R := by
      rw [← Real.exp_nat_mul, mul_one]
    calc (2 : ℝ) ^ R / (R.factorial : ℝ)
        = (2 / (R : ℝ)) ^ R * ((R : ℝ) ^ R / (R.factorial : ℝ)) := hrew
      _ ≤ (2 / (R : ℝ)) ^ R * Real.exp (R : ℝ) :=
          mul_le_mul_of_nonneg_left hstirling (by positivity)
      _ = (2 * Real.exp 1 / (R : ℝ)) ^ R := by
          rw [hexp, ← mul_pow]; congr 1; ring
  exact le_trans h3 h4

/-- Complete Valiant–Brebner deletion-resistant routing lemma (`routing.md` §1):
For `Q ≥ 10`, `1 ≤ t ≤ Q`, `R = Q^2`, and any set `BadPos` of at most `H`
forbidden positions, there exist `ExclIn, ExclOut : Finset (Addr t)` of size at
most `4 * H` such that for EVERY partial matching `M` between `ExclInᶜ` and
`ExclOutᶜ`, there is a choice of routes `(addr, copy)` for each `(u, v) ∈ M`
satisfying:
1. Starts at `(0, u, 0)` and ends at `(2t, v, 0)`.
2. Every consecutive step `k → k + 1` is a valid butterfly step.
3. No route visits any position in `BadPos`.
4. Copy index is `0` at columns `0` and `2t`, and `< R` everywhere.
5. Distinct matched pairs share NO `(col, addr, copy)` vertex anywhere! -/
theorem valiant_brebner_routing_lemma {Q t H : ℕ} (hQ : 10 ≤ Q) (ht1 : 1 ≤ t) (htQ : t ≤ Q)
    (BadPos : Finset (Fin (2 * t + 1) × Addr t)) (hBad : BadPos.card ≤ H) :
    let R : ℕ := Q ^ 2
    ∃ (ExclIn ExclOut : Finset (Addr t)),
      ExclIn.card ≤ 4 * H ∧
      ExclOut.card ≤ 4 * H ∧
      ∀ (matchPairs : Finset (Addr t × Addr t)),
        (∀ p ∈ matchPairs, p.1 ∉ ExclIn ∧ p.2 ∉ ExclOut) →
        Set.InjOn Prod.fst (matchPairs : Set (Addr t × Addr t)) →
        Set.InjOn Prod.snd (matchPairs : Set (Addr t × Addr t)) →
        ∃ (routeAddr : (Addr t × Addr t) → Fin (2 * t + 1) → Addr t)
          (routeCopy : (Addr t × Addr t) → Fin (2 * t + 1) → Fin R),
          (∀ p ∈ matchPairs, routeAddr p ⟨0, by omega⟩ = p.1 ∧
            routeAddr p ⟨2 * t, by omega⟩ = p.2) ∧
          (∀ p ∈ matchPairs, ∀ k : ℕ, (hk : k < 2 * t) →
            IsButterflyStep k (routeAddr p ⟨k, by omega⟩) (routeAddr p ⟨k + 1, by omega⟩)) ∧
          (∀ p ∈ matchPairs, ∀ k : Fin (2 * t + 1), (k, routeAddr p k) ∉ BadPos) ∧
          (∀ p ∈ matchPairs, (routeCopy p ⟨0, by omega⟩).1 = 0 ∧
            (routeCopy p ⟨2 * t, by omega⟩).1 = 0) ∧
          (∀ p₁ ∈ matchPairs, ∀ p₂ ∈ matchPairs, p₁ ≠ p₂ → ∀ k : Fin (2 * t + 1),
            (routeAddr p₁ k, routeCopy p₁ k) ≠ (routeAddr p₂ k, routeCopy p₂ k)) := by
  classical
  intro R
  have hR_pos : 0 < R := by dsimp only [R]; positivity
  -- Step 1: Exclude inputs/outputs with `> 1/4` fraction of middle addresses hitting `BadPos`.
  let badL : Addr t → ℕ := fun u =>
    ((Finset.univ : Finset (Addr t)).filter (fun z =>
      ∃ k : Fin (2 * t + 1), k.1 ≤ t ∧ (k, vbFirst u z k.1) ∈ BadPos)).card
  let badR : Addr t → ℕ := fun v =>
    ((Finset.univ : Finset (Addr t)).filter (fun z =>
      ∃ k : Fin (2 * t + 1), t ≤ k.1 ∧ (k, vbSecond z v k.1) ∈ BadPos)).card
  have hsum_badL : ∑ u : Addr t, badL u ≤ H * 2 ^ t := by
    let BadL := (Finset.univ : Finset (Addr t × Addr t)).filter
      (fun p => ∃ k : Fin (2 * t + 1), k.1 ≤ t ∧ (k, vbFirst p.1 p.2 k.1) ∈ BadPos)
    have hsum_eq : ∑ u : Addr t, badL u = BadL.card := by
      have hfib := Finset.card_eq_sum_card_fiberwise
        (f := Prod.fst) (s := BadL) (t := (Finset.univ : Finset (Addr t)))
        (fun _ _ => Finset.mem_univ _)
      rw [hfib]
      refine Finset.sum_congr rfl fun u _ => ?_
      refine Finset.card_bij (fun z _ => (u, z)) ?_ ?_ ?_
      · intro z hz
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩, rfl⟩
      · intro z₁ _ z₂ _ h; exact congrArg Prod.snd h
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpB, hfst⟩
        refine ⟨p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Prod.ext hfst.symm rfl⟩
        have h := (Finset.mem_filter.mp hpB).2
        rwa [hfst] at h
    have hsub : BadL ⊆ BadPos.biUnion (fun pos =>
        (Finset.univ : Finset (Addr t × Addr t)).filter (fun p => vbFirst p.1 p.2 pos.1.1 = pos.2)) := by
      intro p hp
      rcases (Finset.mem_filter.mp hp).2 with ⟨k, _, hkmem⟩
      exact Finset.mem_biUnion.mpr ⟨(k, vbFirst p.1 p.2 k.1), hkmem,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    calc ∑ u : Addr t, badL u = BadL.card := hsum_eq
      _ ≤ (BadPos.biUnion (fun pos =>
            (Finset.univ : Finset (Addr t × Addr t)).filter
              (fun p => vbFirst p.1 p.2 pos.1.1 = pos.2))).card := Finset.card_le_card hsub
      _ ≤ ∑ pos ∈ BadPos, ((Finset.univ : Finset (Addr t × Addr t)).filter
            (fun p => vbFirst p.1 p.2 pos.1.1 = pos.2)).card := Finset.card_biUnion_le
      _ = ∑ _pos ∈ BadPos, 2 ^ t := Finset.sum_congr rfl fun pos _ => card_vbFirst_eq pos.1.1 pos.2
      _ = BadPos.card * 2 ^ t := by simp
      _ ≤ H * 2 ^ t := Nat.mul_le_mul_right _ hBad
  have hsum_badR : ∑ v : Addr t, badR v ≤ H * 2 ^ t := by
    let BadR := (Finset.univ : Finset (Addr t × Addr t)).filter
      (fun p => ∃ k : Fin (2 * t + 1), t ≤ k.1 ∧ (k, vbSecond p.2 p.1 k.1) ∈ BadPos)
    have hsum_eq : ∑ v : Addr t, badR v = BadR.card := by
      have hfib := Finset.card_eq_sum_card_fiberwise
        (f := Prod.fst) (s := BadR) (t := (Finset.univ : Finset (Addr t)))
        (fun _ _ => Finset.mem_univ _)
      rw [hfib]
      refine Finset.sum_congr rfl fun v _ => ?_
      refine Finset.card_bij (fun z _ => (v, z)) ?_ ?_ ?_
      · intro z hz
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩, rfl⟩
      · intro z₁ _ z₂ _ h; exact congrArg Prod.snd h
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpB, hfst⟩
        refine ⟨p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Prod.ext hfst.symm rfl⟩
        have h := (Finset.mem_filter.mp hpB).2
        rwa [hfst] at h
    have hsub : BadR ⊆ BadPos.biUnion (fun pos =>
        (Finset.univ : Finset (Addr t × Addr t)).filter (fun p => vbSecond p.2 p.1 pos.1.1 = pos.2)) := by
      intro p hp
      rcases (Finset.mem_filter.mp hp).2 with ⟨k, _, hkmem⟩
      exact Finset.mem_biUnion.mpr ⟨(k, vbSecond p.2 p.1 k.1), hkmem,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    calc ∑ v : Addr t, badR v = BadR.card := hsum_eq
      _ ≤ (BadPos.biUnion (fun pos =>
            (Finset.univ : Finset (Addr t × Addr t)).filter
              (fun p => vbSecond p.2 p.1 pos.1.1 = pos.2))).card := Finset.card_le_card hsub
      _ ≤ ∑ pos ∈ BadPos, ((Finset.univ : Finset (Addr t × Addr t)).filter
            (fun p => vbSecond p.2 p.1 pos.1.1 = pos.2)).card := Finset.card_biUnion_le
      _ = ∑ _pos ∈ BadPos, 2 ^ t := Finset.sum_congr rfl fun pos _ => card_vbSecond_eq pos.1.1 pos.2
      _ = BadPos.card * 2 ^ t := by simp
      _ ≤ H * 2 ^ t := Nat.mul_le_mul_right _ hBad
  let ExclIn : Finset (Addr t) := Finset.univ.filter (fun u => 2 ^ t < 4 * badL u)
  let ExclOut : Finset (Addr t) := Finset.univ.filter (fun v => 2 ^ t < 4 * badR v)
  have hExclIn : ExclIn.card ≤ 4 * H := by
    have h1 : ExclIn.card * 2 ^ t ≤ 4 * ∑ u : Addr t, badL u := by
      calc ExclIn.card * 2 ^ t = ∑ _u ∈ ExclIn, 2 ^ t := by simp
        _ ≤ ∑ u ∈ ExclIn, 4 * badL u :=
            Finset.sum_le_sum fun u hu => le_of_lt (Finset.mem_filter.mp hu).2
        _ = 4 * ∑ u ∈ ExclIn, badL u := (Finset.mul_sum _ _ _).symm
        _ ≤ 4 * ∑ u : Addr t, badL u := Nat.mul_le_mul_left 4
            (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _)
    have h2 : ExclIn.card * 2 ^ t ≤ (4 * H) * 2 ^ t := by
      calc ExclIn.card * 2 ^ t ≤ 4 * (H * 2 ^ t) := le_trans h1 (Nat.mul_le_mul_left 4 hsum_badL)
        _ = (4 * H) * 2 ^ t := by ring
    exact Nat.le_of_mul_le_mul_right h2 (by positivity)
  have hExclOut : ExclOut.card ≤ 4 * H := by
    have h1 : ExclOut.card * 2 ^ t ≤ 4 * ∑ v : Addr t, badR v := by
      calc ExclOut.card * 2 ^ t = ∑ _v ∈ ExclOut, 2 ^ t := by simp
        _ ≤ ∑ v ∈ ExclOut, 4 * badR v :=
            Finset.sum_le_sum fun v hv => le_of_lt (Finset.mem_filter.mp hv).2
        _ = 4 * ∑ v ∈ ExclOut, badR v := (Finset.mul_sum _ _ _).symm
        _ ≤ 4 * ∑ v : Addr t, badR v := Nat.mul_le_mul_left 4
            (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _)
    have h2 : ExclOut.card * 2 ^ t ≤ (4 * H) * 2 ^ t := by
      calc ExclOut.card * 2 ^ t ≤ 4 * (H * 2 ^ t) := le_trans h1 (Nat.mul_le_mul_left 4 hsum_badR)
        _ = (4 * H) * 2 ^ t := by ring
    exact Nat.le_of_mul_le_mul_right h2 (by positivity)
  refine ⟨ExclIn, ExclOut, hExclIn, hExclOut, ?_⟩
  -- Step 2: Fix any allowed partial matching `matchPairs`.
  intro matchPairs hallow hinjL hinjR
  let GoodZ : Addr t × Addr t → Finset (Addr t) := fun p =>
    Finset.univ.filter (fun z => ∀ k : Fin (2 * t + 1), (k, vbRoute p.1 z p.2 k) ∉ BadPos)
  have hGoodZ_card : ∀ p ∈ matchPairs, 2 ^ t ≤ 2 * (GoodZ p).card := by
    intro p hp
    have hu_ok : 4 * badL p.1 ≤ 2 ^ t := by
      have hnot := (hallow p hp).1
      simp only [ExclIn, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
      exact hnot
    have hv_ok : 4 * badR p.2 ≤ 2 ^ t := by
      have hnot := (hallow p hp).2
      simp only [ExclOut, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
      exact hnot
    let BL := (Finset.univ : Finset (Addr t)).filter (fun z =>
      ∃ k : Fin (2 * t + 1), k.1 ≤ t ∧ (k, vbFirst p.1 z k.1) ∈ BadPos)
    let BR := (Finset.univ : Finset (Addr t)).filter (fun z =>
      ∃ k : Fin (2 * t + 1), t ≤ k.1 ∧ (k, vbSecond z p.2 k.1) ∈ BadPos)
    have hcov : (Finset.univ : Finset (Addr t)) ⊆ GoodZ p ∪ (BL ∪ BR) := by
      intro z _
      by_cases hG : z ∈ GoodZ p
      · exact Finset.mem_union_left _ hG
      · apply Finset.mem_union_right
        simp only [GoodZ, Finset.mem_filter, Finset.mem_univ, true_and] at hG
        push Not at hG
        obtain ⟨k, hk⟩ := hG
        by_cases hkt : k.1 ≤ t
        · apply Finset.mem_union_left
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, k, hkt, ?_⟩
          simpa [vbRoute, hkt] using hk
        · apply Finset.mem_union_right
          have hge : t ≤ k.1 := by omega
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, k, hge, ?_⟩
          rwa [← vbRoute_eq_vbSecond p.1 z p.2 k hge]
    have hcard_le : 2 ^ t ≤ (GoodZ p).card + badL p.1 + badR p.2 := by
      have h1 := Finset.card_le_card hcov
      rw [Finset.card_univ, card_addr] at h1
      have h2 := Finset.card_union_le (GoodZ p) (BL ∪ BR)
      have h3 := Finset.card_union_le BL BR
      have hBL : BL.card = badL p.1 := rfl
      have hBR : BR.card = badR p.2 := rfl
      omega
    omega
  -- Sample space `Ω := ∀ e : {p // p ∈ matchPairs}, {z // z ∈ GoodZ e.1}`.
  let ι := {p : Addr t × Addr t // p ∈ matchPairs}
  let α : ι → Type := fun e => {z : Addr t // z ∈ GoodZ e.1}
  let Ω := ∀ e : ι, α e
  have hGoodZ_pos : ∀ e : ι, 0 < (GoodZ e.1).card := fun e => by
    have := hGoodZ_card e.1 e.2
    have h2 : 0 < 2 ^ t := by positivity
    omega
  have hcard_Ω_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by
    have hne : Nonempty Ω := ⟨fun e =>
      let z := (Finset.card_pos.mp (hGoodZ_pos e)).choose
      ⟨z, (Finset.card_pos.mp (hGoodZ_pos e)).choose_spec⟩⟩
    exact_mod_cast Fintype.card_pos_iff.mpr hne
  -- For each position `pos = (k, w)`, bound the number of `ω ∈ Ω` with load `≥ R` at `pos`.
  let Overload : Fin (2 * t + 1) × Addr t → Finset Ω := fun pos =>
    Finset.univ.filter (fun ω : Ω =>
      R ≤ (Finset.univ.filter (fun e : ι => vbRoute e.1.1 (ω e).1 e.1.2 pos.1 = pos.2)).card)
  have hOverload_le : ∀ pos : Fin (2 * t + 1) × Addr t,
      ((Overload pos).card : ℝ) ≤ (2 * Real.exp 1 / (R : ℝ)) ^ R * (Fintype.card Ω : ℝ) := by
    intro ⟨k, w⟩
    let HitE : ∀ e : ι, Finset (α e) := fun e =>
      Finset.univ.filter (fun z : α e => vbRoute e.1.1 z.1 e.1.2 k = w)
    let pe : ι → ℝ := fun e => ((HitE e).card : ℝ) / ((GoodZ e.1).card : ℝ)
    have hpe_nonneg : ∀ e : ι, 0 ≤ pe e := fun e => by dsimp only [pe]; positivity
    have hHit_eq : ∀ e : ι, ((HitE e).card : ℝ) ≤ pe e * (Fintype.card (α e) : ℝ) := by
      intro e
      have hcard_α : (Fintype.card (α e) : ℝ) = ((GoodZ e.1).card : ℝ) := by
        exact_mod_cast Fintype.card_coe (GoodZ e.1)
      have hpos : (0 : ℝ) < ((GoodZ e.1).card : ℝ) := by exact_mod_cast hGoodZ_pos e
      rw [hcard_α]; dsimp only [pe]; rw [div_mul_cancel₀ _ (ne_of_gt hpos)]
    have hsum_pe : ∑ e : ι, pe e ≤ 2 := by
      have hsum_num : ∑ e : ι, (HitE e).card ≤ 2 ^ t := by
        by_cases hkt : k.1 ≤ t
        · -- First half: inputs `e.1.1` are pairwise distinct!
          have hle_each : ∀ e : ι, (HitE e).card ≤
              ((Finset.univ : Finset (Addr t)).filter (fun z => vbFirst e.1.1 z k.1 = w)).card := by
            intro e
            refine Finset.card_le_card_of_injOn Subtype.val (fun z hz => ?_)
              (fun a _ b _ h => Subtype.ext h)
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have := (Finset.mem_filter.mp hz).2
            simpa [vbRoute, hkt] using this
          have hsum_u : ∑ e : ι,
              ((Finset.univ : Finset (Addr t)).filter (fun z => vbFirst e.1.1 z k.1 = w)).card ≤
              ∑ u : Addr t,
                ((Finset.univ : Finset (Addr t)).filter (fun z => vbFirst u z k.1 = w)).card := by
            let f : ι → Addr t := fun e => e.1.1
            have hf_inj : Function.Injective f := fun e₁ e₂ h =>
              Subtype.ext (hinjL e₁.2 e₂.2 h)
            calc ∑ e : ι, ((Finset.univ : Finset (Addr t)).filter (fun z => vbFirst (f e) z k.1 = w)).card
                = ∑ u ∈ Finset.univ.image f,
                    ((Finset.univ : Finset (Addr t)).filter (fun z => vbFirst u z k.1 = w)).card := by
                  symm
                  exact Finset.sum_image
                    (f := fun u => ((Finset.univ : Finset (Addr t)).filter (fun z => vbFirst u z k.1 = w)).card)
                    (g := f) (fun a _ b _ h => hf_inj h)
              _ ≤ ∑ u : Addr t,
                    ((Finset.univ : Finset (Addr t)).filter (fun z => vbFirst u z k.1 = w)).card :=
                  Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
          have htotal : ∑ u : Addr t,
              ((Finset.univ : Finset (Addr t)).filter (fun z => vbFirst u z k.1 = w)).card =
              2 ^ t := by
            rw [← card_vbFirst_eq k.1 w]
            rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := (Finset.univ : Finset (Addr t)))
              (fun _ _ => Finset.mem_univ _)]
            refine Finset.sum_congr rfl fun u _ => ?_
            refine Finset.card_bij (fun z _ => (u, z)) ?_ ?_ ?_
            · intro z hz
              exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩, rfl⟩
            · intro z₁ _ z₂ _ h; exact congrArg Prod.snd h
            · intro p hp
              rcases Finset.mem_filter.mp hp with ⟨hp', hfst⟩
              refine ⟨p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Prod.ext hfst.symm rfl⟩
              have := (Finset.mem_filter.mp hp').2
              rwa [hfst] at this
          exact le_trans (Finset.sum_le_sum fun e _ => hle_each e) (htotal ▸ hsum_u)
        · -- Second half: outputs `e.1.2` are pairwise distinct!
          have hge : t ≤ k.1 := by omega
          have hle_each : ∀ e : ι, (HitE e).card ≤
              ((Finset.univ : Finset (Addr t)).filter (fun z => vbSecond z e.1.2 k.1 = w)).card := by
            intro e
            refine Finset.card_le_card_of_injOn Subtype.val (fun z hz => ?_)
              (fun a _ b _ h => Subtype.ext h)
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have := (Finset.mem_filter.mp hz).2
            rwa [vbRoute_eq_vbSecond e.1.1 z.1 e.1.2 k hge] at this
          have hsum_v : ∑ e : ι,
              ((Finset.univ : Finset (Addr t)).filter (fun z => vbSecond z e.1.2 k.1 = w)).card ≤
              ∑ v : Addr t,
                ((Finset.univ : Finset (Addr t)).filter (fun z => vbSecond z v k.1 = w)).card := by
            let f : ι → Addr t := fun e => e.1.2
            have hf_inj : Function.Injective f := fun e₁ e₂ h =>
              Subtype.ext (hinjR e₁.2 e₂.2 h)
            calc ∑ e : ι, ((Finset.univ : Finset (Addr t)).filter (fun z => vbSecond z (f e) k.1 = w)).card
                = ∑ v ∈ Finset.univ.image f,
                    ((Finset.univ : Finset (Addr t)).filter (fun z => vbSecond z v k.1 = w)).card := by
                  symm
                  exact Finset.sum_image
                    (f := fun v => ((Finset.univ : Finset (Addr t)).filter (fun z => vbSecond z v k.1 = w)).card)
                    (g := f) (fun a _ b _ h => hf_inj h)
              _ ≤ ∑ v : Addr t,
                    ((Finset.univ : Finset (Addr t)).filter (fun z => vbSecond z v k.1 = w)).card :=
                  Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
          have htotal : ∑ v : Addr t,
              ((Finset.univ : Finset (Addr t)).filter (fun z => vbSecond z v k.1 = w)).card =
              2 ^ t := by
            rw [← card_vbSecond_eq k.1 w]
            rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := (Finset.univ : Finset (Addr t)))
              (fun _ _ => Finset.mem_univ _)]
            refine Finset.sum_congr rfl fun v _ => ?_
            refine Finset.card_bij (fun z _ => (v, z)) ?_ ?_ ?_
            · intro z hz
              exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩, rfl⟩
            · intro z₁ _ z₂ _ h; exact congrArg Prod.snd h
            · intro p hp
              rcases Finset.mem_filter.mp hp with ⟨hp', hfst⟩
              refine ⟨p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Prod.ext hfst.symm rfl⟩
              have := (Finset.mem_filter.mp hp').2
              rwa [hfst] at this
          exact le_trans (Finset.sum_le_sum fun e _ => hle_each e) (htotal ▸ hsum_v)
      calc ∑ e : ι, pe e
          ≤ ∑ e : ι, (((HitE e).card : ℝ) / ((2 : ℝ) ^ t / 2)) := by
            refine Finset.sum_le_sum fun e _ => ?_
            dsimp only [pe]
            have hge : (2 : ℝ) ^ t / 2 ≤ ((GoodZ e.1).card : ℝ) := by
              have hnat := hGoodZ_card e.1 e.2
              have hreal : (2 : ℝ) ^ t ≤ 2 * ((GoodZ e.1).card : ℝ) := by exact_mod_cast hnat
              linarith
            exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hge
        _ = (∑ e : ι, ((HitE e).card : ℝ)) / ((2 : ℝ) ^ t / 2) := by
              simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
        _ ≤ ((2 : ℝ) ^ t) / ((2 : ℝ) ^ t / 2) := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            exact_mod_cast hsum_num
        _ = 2 := by field_simp [ne_of_gt (by positivity : (0 : ℝ) < (2 : ℝ) ^ t)]
    have hmany := card_many_bad_coords HitE pe hpe_nonneg hHit_eq Finset.univ R
    have hfilt_eq : Overload (k, w) =
        Finset.univ.filter (fun ω : Ω => R ≤ (Finset.univ.filter (fun e : ι => ω e ∈ HitE e)).card) := by
      ext ω; simp [Overload, HitE]
    rw [hfilt_eq]
    exact le_trans hmany
      (mul_le_mul_of_nonneg_right (elemSymm_le_two_exp_div_pow pe hpe_nonneg hsum_pe hR_pos)
        (le_of_lt hcard_Ω_pos))
  -- Step 3: Union bound over all `(2t + 1) * 2^t` positions: strictly `< |Ω|` for `Q ≥ 10`!
  have htotal_lt : (((Finset.univ : Finset (Fin (2 * t + 1) × Addr t)).biUnion Overload).card : ℝ) <
      (Fintype.card Ω : ℝ) := by
    have hpos_card : ((Fintype.card (Fin (2 * t + 1) × Addr t) : ℕ) : ℝ) =
        ((2 * t + 1 : ℕ) : ℝ) * (2 : ℝ) ^ t := by
      rw [Fintype.card_prod, Fintype.card_fin, card_addr]; push_cast; rfl
    have hsmall_prob : ((2 * t + 1 : ℕ) : ℝ) * (2 : ℝ) ^ t *
        (2 * Real.exp 1 / (R : ℝ)) ^ R < 1 := by
      have hbase : 2 * Real.exp 1 / (R : ℝ) ≤ 1 / 16 := by
        rw [div_le_div_iff₀ (by exact_mod_cast hR_pos) (by norm_num)]
        have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
        have hR100 : (100 : ℝ) ≤ (R : ℝ) := by
          have : 100 ≤ R := by dsimp only [R]; nlinarith
          exact_mod_cast this
        nlinarith
      have hpow_le : (2 * Real.exp 1 / (R : ℝ)) ^ R ≤ (1 / 16 : ℝ) ^ R :=
        pow_le_pow_left₀ (by positivity) hbase R
      have h2t1 : ((2 * t + 1 : ℕ) : ℝ) < (2 : ℝ) ^ (2 * t + 1) := by
        have : 2 * t + 1 < 2 ^ (2 * t + 1) := Nat.lt_two_pow_self
        exact_mod_cast this
      have hnum_lt : ((2 * t + 1 : ℕ) : ℝ) * (2 : ℝ) ^ t < (2 : ℝ) ^ (3 * t + 1) := by
        calc ((2 * t + 1 : ℕ) : ℝ) * (2 : ℝ) ^ t
            < (2 : ℝ) ^ (2 * t + 1) * (2 : ℝ) ^ t :=
              mul_lt_mul_of_pos_right h2t1 (by positivity)
          _ = (2 : ℝ) ^ (3 * t + 1) := by rw [← pow_add]; congr 1; omega
      have h16_eq : (1 / 16 : ℝ) ^ R = ((2 : ℝ) ^ (4 * R))⁻¹ := by
        rw [one_div, inv_pow, show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, ← pow_mul]
      have hexp_le : 3 * t + 1 ≤ 4 * R := by
        dsimp only [R]; nlinarith
      have hpow_mono : (2 : ℝ) ^ (3 * t + 1) ≤ (2 : ℝ) ^ (4 * R) :=
        pow_le_pow_right₀ (by norm_num) hexp_le
      calc ((2 * t + 1 : ℕ) : ℝ) * (2 : ℝ) ^ t * (2 * Real.exp 1 / (R : ℝ)) ^ R
          ≤ ((2 * t + 1 : ℕ) : ℝ) * (2 : ℝ) ^ t * (1 / 16 : ℝ) ^ R :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ < (2 : ℝ) ^ (3 * t + 1) * (1 / 16 : ℝ) ^ R :=
            mul_lt_mul_of_pos_right hnum_lt (by positivity)
        _ ≤ (2 : ℝ) ^ (4 * R) * (1 / 16 : ℝ) ^ R :=
            mul_le_mul_of_nonneg_right hpow_mono (by positivity)
        _ = 1 := by rw [h16_eq]; exact mul_inv_cancel₀ (by positivity)
    calc (((Finset.univ : Finset (Fin (2 * t + 1) × Addr t)).biUnion Overload).card : ℝ)
        ≤ ∑ pos : Fin (2 * t + 1) × Addr t, ((Overload pos).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _pos : Fin (2 * t + 1) × Addr t,
            ((2 * Real.exp 1 / (R : ℝ)) ^ R * (Fintype.card Ω : ℝ)) :=
          Finset.sum_le_sum fun pos _ => hOverload_le pos
      _ = ((Fintype.card (Fin (2 * t + 1) × Addr t) : ℕ) : ℝ) *
            ((2 * Real.exp 1 / (R : ℝ)) ^ R * (Fintype.card Ω : ℝ)) := by simp
      _ = (((2 * t + 1 : ℕ) : ℝ) * (2 : ℝ) ^ t * (2 * Real.exp 1 / (R : ℝ)) ^ R) *
            (Fintype.card Ω : ℝ) := by rw [hpos_card]; ring
      _ < 1 * (Fintype.card Ω : ℝ) := mul_lt_mul_of_pos_right hsmall_prob hcard_Ω_pos
      _ = (Fintype.card Ω : ℝ) := one_mul _
  have hlt_nat :
      ((Finset.univ : Finset (Fin (2 * t + 1) × Addr t)).biUnion Overload).card <
        Fintype.card Ω := by exact_mod_cast htotal_lt
  have hne : ((Finset.univ : Finset Ω) \
      ((Finset.univ : Finset (Fin (2 * t + 1) × Addr t)).biUnion Overload)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have := Finset.card_le_card hsub
    rw [Finset.card_univ] at this
    omega
  obtain ⟨ω, hω⟩ := hne
  have hload_lt : ∀ k : Fin (2 * t + 1), ∀ w : Addr t,
      (Finset.univ.filter (fun e : ι => vbRoute e.1.1 (ω e).1 e.1.2 k = w)).card < R := by
    intro k w
    have hnot : ω ∉ (Finset.univ : Finset (Fin (2 * t + 1) × Addr t)).biUnion Overload :=
      (Finset.mem_sdiff.mp hω).2
    by_contra hge
    push Not at hge
    exact hnot (Finset.mem_biUnion.mpr ⟨(k, w), Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩⟩)
  -- Step 4: Assign distinct copy indices `< R` at each `(k, w)`, and copy `0` at columns `0` and `2t`.
  let routeAddr : (Addr t × Addr t) → Fin (2 * t + 1) → Addr t := fun p k =>
    if hp : p ∈ matchPairs then vbRoute p.1 (ω ⟨p, hp⟩).1 p.2 k else p.1
  let usersAt : Fin (2 * t + 1) → Addr t → Finset ι := fun k w =>
    Finset.univ.filter (fun e : ι => vbRoute e.1.1 (ω e).1 e.1.2 k = w)
  let copyEquiv : ∀ k w, {e : ι // e ∈ usersAt k w} ≃ Fin (usersAt k w).card := fun k w =>
    Fintype.equivFinOfCardEq (Fintype.card_coe (usersAt k w))
  let routeCopy : (Addr t × Addr t) → Fin (2 * t + 1) → Fin R := fun p k =>
    if hp : p ∈ matchPairs then
      if k.1 = 0 ∨ k.1 = 2 * t then ⟨0, hR_pos⟩
      else
        let w := vbRoute p.1 (ω ⟨p, hp⟩).1 p.2 k
        let idx := copyEquiv k w ⟨⟨p, hp⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
        ⟨idx.1, lt_trans idx.2 (hload_lt k w)⟩
    else ⟨0, hR_pos⟩
  refine ⟨routeAddr, routeCopy, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    simp only [routeAddr, hp, ↓reduceDIte, vbRoute_zero, vbRoute_last, and_self]
  · intro p hp k hk
    simp only [routeAddr, hp, ↓reduceDIte]
    exact vbRoute_step p.1 (ω ⟨p, hp⟩).1 p.2 k hk
  · intro p hp k
    simp only [routeAddr, hp, ↓reduceDIte]
    exact (Finset.mem_filter.mp (ω ⟨p, hp⟩).2).2 k
  · intro p hp
    simp [routeCopy, hp]
  · intro p₁ hp₁ p₂ hp₂ hne k heq
    have haddr : routeAddr p₁ k = routeAddr p₂ k := congrArg Prod.fst heq
    have hcopy : routeCopy p₁ k = routeCopy p₂ k := congrArg Prod.snd heq
    simp only [routeAddr, hp₁, hp₂, ↓reduceDIte] at haddr
    by_cases hend : k.1 = 0 ∨ k.1 = 2 * t
    · rcases hend with hk0 | hk2t
      · have hk_eq : k = ⟨0, by omega⟩ := Fin.ext hk0
        rw [hk_eq, vbRoute_zero, vbRoute_zero] at haddr
        exact hne (hinjL hp₁ hp₂ haddr)
      · have hk_eq : k = ⟨2 * t, by omega⟩ := Fin.ext hk2t
        rw [hk_eq, vbRoute_last, vbRoute_last] at haddr
        exact hne (hinjR hp₁ hp₂ haddr)
    · simp only [routeCopy, hp₁, hp₂, hend, ↓reduceDIte, ↓reduceIte] at hcopy
      set w := vbRoute p₁.1 (ω ⟨p₁, hp₁⟩).1 p₁.2 k
      have hcopy_val :
          (copyEquiv k w ⟨⟨p₁, hp₁⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).1 =
          (copyEquiv k w ⟨⟨p₂, hp₂⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, haddr.symm⟩⟩).1 := by
        have hv := congrArg Fin.val hcopy
        have hrhs : ∀ (w₂ : Addr t) (hw₂ : w = w₂) (hmem : ⟨p₂, hp₂⟩ ∈ usersAt k w₂),
            (copyEquiv k w₂ ⟨⟨p₂, hp₂⟩, hmem⟩).1 =
            (copyEquiv k w ⟨⟨p₂, hp₂⟩, hw₂ ▸ hmem⟩).1 := by
          rintro _ rfl _; rfl
        exact hv.trans (hrhs _ haddr _)
      have hsub := (copyEquiv k w).injective (Fin.ext hcopy_val)
      exact hne (congrArg (fun x : {e : ι // e ∈ usersAt k w} => x.1.1) hsub)

end

end DensityFolkman
