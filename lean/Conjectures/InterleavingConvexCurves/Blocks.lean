import Conjectures.InterleavingConvexCurves.SignLemma
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.AffineSpace.AffineMap

/-!
# The theorem on blocks

Theorem 3 of the written proof. The order of a finite sequence of points bounds the number of sign
changes of every affine function along the sequence. If a sequence of order at most `q` is divided
into `13q` consecutive blocks, then the convex hulls of all transversals of the blocks have a
common point.
-/

open MeasureTheory ProbabilityTheory Real Set

namespace InterleavingConvexCurves

/-! ### Sign changes -/

open Classical in
/-- The sign changes of a finite sequence with zeros left out: pairs of positions with values of
opposite sign and only zeros in between. -/
noncomputable def changes {n : ℕ} (a : Fin n → ℝ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.1 < p.2 ∧ a p.1 * a p.2 < 0 ∧ ∀ l, p.1 < l → l < p.2 → a l = 0

/-- The number of sign changes of a finite sequence, with zeros left out. -/
noncomputable def signChanges {n : ℕ} (a : Fin n → ℝ) : ℕ := (changes a).card

lemma mem_changes {n : ℕ} {a : Fin n → ℝ} {p : Fin n × Fin n} :
    p ∈ changes a ↔ p.1 < p.2 ∧ a p.1 * a p.2 < 0 ∧ ∀ l, p.1 < l → l < p.2 → a l = 0 := by
  classical
  simp [changes]

/-- Two values of opposite sign have a sign change between them. -/
lemma exists_change {n : ℕ} (a : Fin n → ℝ) {i j : Fin n} (hij : i < j) (h : a i * a j < 0) :
    ∃ p ∈ changes a, i ≤ p.1 ∧ p.2 ≤ j := by
  obtain ⟨N, hN⟩ : ∃ N, N = (j : ℕ) - i := ⟨_, rfl⟩
  induction N using Nat.strong_induction_on generalizing i j with
  | _ N ih =>
    by_cases hz : ∀ l, i < l → l < j → a l = 0
    · exact ⟨(i, j), mem_changes.2 ⟨hij, h, hz⟩, le_rfl, le_rfl⟩
    · push Not at hz
      obtain ⟨l, h1, h2, h3⟩ := hz
      have h1' : (i : ℕ) < l := h1
      have h2' : (l : ℕ) < j := h2
      rcases lt_or_ge (a i * a l) 0 with h4 | h4
      · obtain ⟨p, hp, h5, h6⟩ := ih (l - i) (by omega) h1 h4 rfl
        exact ⟨p, hp, h5, h6.trans h2.le⟩
      · have hi : a i ≠ 0 := fun h0 => by simp [h0] at h
        have h5 : 0 < a i * a l := lt_of_le_of_ne h4 (mul_ne_zero hi h3).symm
        have h6 : a l * a j < 0 := by
          by_contra hcon
          have h7 : 0 ≤ (a i * a l) * (a l * a j) := mul_nonneg h4 (not_lt.1 hcon)
          have h8 : (a i * a l) * (a l * a j) = (a i * a j) * (a l * a l) := by ring
          have h9 : 0 < a l * a l := mul_self_pos.2 h3
          nlinarith [mul_neg_of_neg_of_pos h h9]
        obtain ⟨p, hp, h7, h8⟩ := ih (j - l) (by omega) h2 h6 rfl
        exact ⟨p, hp, h1.le.trans h7, h8⟩

/-- A positive and a negative value in a block give a sign change inside the block. -/
lemma exists_change_block {n m : ℕ} (a : Fin n → ℝ) {β : Fin n → Fin m} (hβ : Monotone β)
    {i j : Fin n} {k : Fin m} (hi : β i = k) (hj : β j = k) (hai : 0 < a i) (haj : a j < 0) :
    ∃ p ∈ changes a, β p.1 = k := by
  have key : ∀ i j : Fin n, β i = k → β j = k → i < j → a i * a j < 0 →
      ∃ p ∈ changes a, β p.1 = k := by
    intro i j hi hj hij h
    obtain ⟨p, hp, h1, h2⟩ := exists_change a hij h
    refine ⟨p, hp, le_antisymm ?_ (hi ▸ hβ h1)⟩
    exact hj ▸ hβ (((mem_changes.1 hp).1.le).trans h2)
  rcases lt_trichotomy i j with h | h | h
  · exact key i j hi hj h (mul_neg_of_pos_of_neg hai haj)
  · subst h; exact absurd hai (not_lt.2 haj.le)
  · exact key j i hj hi h (mul_neg_of_neg_of_pos haj hai)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A sequence of points has order at most `q` if along it every affine function changes sign at
most `q` times, zeros left out. -/
def OrderAtMost {n : ℕ} (q : ℕ) (x : Fin n → E) : Prop :=
  ∀ f : E →ᵃ[ℝ] ℝ, signChanges (fun i => f (x i)) ≤ q

/-! ### Separation -/

/-- Finitely many nonempty compact convex sets without a common point are separated by affine
functions with sum `0`, see (4) in the written proof. -/
lemma separation {ι : Type*} [Fintype ι] [Nonempty ι] (K : ι → Set E)
    (hconv : ∀ i, Convex ℝ (K i)) (hcomp : ∀ i, IsCompact (K i)) (hne : ∀ i, (K i).Nonempty)
    (hempty : ⋂ i, K i = ∅) :
    ∃ f : ι → E →ᵃ[ℝ] ℝ, (∀ z, ∑ i, f i z = 0) ∧ ∀ i, ∀ z ∈ K i, 0 < f i z := by
  classical
  let D : Set (ι → E) := {z | ∀ i j, z i = z j}
  have hDconv : Convex ℝ D := by
    intro z hz w hw a b _ _ _ i j
    simp only [Pi.add_apply, Pi.smul_apply]
    rw [hz i j, hw i j]
  have hDclosed : IsClosed D := by
    have : D = ⋂ i, ⋂ j, {z | z i = z j} := by ext; simp [D]
    rw [this]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_eq (continuous_apply i) (continuous_apply j)
  have hdisj : Disjoint (Set.univ.pi K) D := by
    rw [Set.disjoint_left]
    intro z hz hzD
    obtain ⟨i⟩ := ‹Nonempty ι›
    have : z i ∈ ⋂ j, K j := Set.mem_iInter.2 fun j => by
      rw [hzD i j]; exact hz j (Set.mem_univ j)
    rw [hempty] at this
    exact this
  obtain ⟨F, u, v, hF1, huv, hF2⟩ := geometric_hahn_banach_compact_closed
    (convex_pi fun i _ => hconv i) (isCompact_univ_pi hcomp) hDconv hDclosed hdisj
  have hdiag : ∀ z : E, F (fun _ => z) = 0 := by
    intro z
    by_contra h
    have h1 := hF2 ((v / F fun _ => z) • fun _ => z) (fun i j => rfl)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ h] at h1
    exact lt_irrefl _ h1
  have hv : v < 0 := by
    have := hF2 (fun _ => 0) (fun i j => rfl)
    rwa [hdiag] at this
  let g : ι → E →L[ℝ] ℝ := fun i => -(F.comp (ContinuousLinearMap.single ℝ (fun _ : ι => E) i))
  have hg : ∀ z : ι → E, ∑ i, g i (z i) = -F z := by
    intro z
    conv_rhs => rw [← Finset.univ_sum_single z, map_sum, ← Finset.sum_neg_distrib]
    rfl
  choose w hwK hwmin using fun i => (hcomp i).exists_isMinOn (hne i) (g i).continuous.continuousOn
  have hmu : 0 < ∑ i, g i (w i) := by
    rw [hg]
    have := hF1 w (fun i _ => hwK i)
    linarith
  set M := ∑ i, g i (w i) with hM
  have hcard : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  refine ⟨fun i => (g i).toLinearMap.toAffineMap +
    AffineMap.const ℝ E (-(g i (w i)) + M / Fintype.card ι), fun z => ?_, fun i z hz => ?_⟩
  · have h1 := hg fun _ => z
    rw [hdiag, neg_zero] at h1
    simp only [AffineMap.coe_add, Pi.add_apply, LinearMap.coe_toAffineMap,
      ContinuousLinearMap.coe_coe, AffineMap.const_apply, Finset.sum_add_distrib, h1,
      Finset.sum_neg_distrib, ← hM, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
    ring
  · have h1 : g i (w i) ≤ g i z := hwmin i hz
    have h2 : 0 < M / Fintype.card ι := by positivity
    simp only [AffineMap.coe_add, Pi.add_apply, LinearMap.coe_toAffineMap,
      ContinuousLinearMap.coe_coe, AffineMap.const_apply]
    linarith

/-! ### Theorem 3 -/

/-- The random combination: a sequence of order at most `q` cannot have `13q` blocks on whose
transversals affine functions as in `separation` exist. -/
lemma no_separation {n m q : ℕ} (hq : 1 ≤ q) (x : Fin n → E) (hx : OrderAtMost q x)
    (β : Fin n → Fin m) (hβ : Monotone β) (hm : 13 * q ≤ m)
    {ι : Type*} [Fintype ι] [Nonempty ι] (s : ι → Fin m → Fin n) (hs : ∀ i k, β (s i k) = k)
    (f : ι → E →ᵃ[ℝ] ℝ) (hsum : ∀ z, ∑ i, f i z = 0) (hpos : ∀ i k, 0 < f i (x (s i k))) :
    False := by
  classical
  let Y : Fin m → Finset (ι → ℝ) := fun k => Finset.univ.image fun i j => f j (x (s i k))
  have hprob : ∀ k, delta ≤ (mu ι).real (bothSigns (Y k)) := by
    intro k
    refine sign_lemma (Y k) (fun y hy => ?_) fun j => ?_
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
      exact hsum _
    · exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ j), hpos j k⟩
  have hcount : ∀ c : ι → ℝ, ∑ k, (bothSigns (Y k)).indicator (fun _ => (1 : ℝ)) c ≤ q := by
    intro c
    let fc : E →ᵃ[ℝ] ℝ := ∑ i, c i • f i
    have hfc : ∀ z, fc z = ∑ i, f i z * c i := by
      intro z
      have : ∀ t : Finset ι, (∑ i ∈ t, c i • f i : E →ᵃ[ℝ] ℝ) z = ∑ i ∈ t, f i z * c i := by
        intro t
        induction t using Finset.induction_on with
        | empty => simp
        | insert i t hi ih =>
          rw [Finset.sum_insert hi, Finset.sum_insert hi, AffineMap.coe_add, Pi.add_apply, ih]
          simp [mul_comm]
      exact this _
    have hex : ∀ k, c ∈ bothSigns (Y k) →
        ∃ p ∈ changes (fun i => fc (x i)), β p.1 = k := by
      rintro k ⟨⟨y, hy, hy0⟩, ⟨z, hz, hz0⟩⟩
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hz
      rw [← hfc] at hy0 hz0
      exact exists_change_block (fun i => fc (x i)) hβ (hs i k) (hs j k) hy0 hz0
    have h1 : ∑ k, (bothSigns (Y k)).indicator (fun _ => (1 : ℝ)) c
        = ((Finset.univ.filter fun k => c ∈ bothSigns (Y k)).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun k _ => by simp [Set.indicator_apply]
    rw [h1]
    have h2 : (Finset.univ.filter fun k => c ∈ bothSigns (Y k))
        ⊆ (changes fun i => fc (x i)).image fun p => β p.1 := by
      intro k hk
      obtain ⟨p, hp, hpk⟩ := hex k (Finset.mem_filter.1 hk).2
      exact Finset.mem_image.2 ⟨p, hp, hpk⟩
    exact_mod_cast ((Finset.card_le_card h2).trans Finset.card_image_le).trans (hx fc)
  have hint : ∀ k ∈ (Finset.univ : Finset (Fin m)),
      Integrable ((bothSigns (Y k)).indicator fun _ => (1 : ℝ)) (mu ι) :=
    fun k _ => (integrable_const _).indicator (measurableSet_bothSigns _)
  have h1 : ∑ k, (mu ι).real (bothSigns (Y k)) ≤ q := by
    calc ∑ k, (mu ι).real (bothSigns (Y k))
        = ∫ c, ∑ k, (bothSigns (Y k)).indicator (fun _ => (1 : ℝ)) c ∂(mu ι) := by
          rw [integral_finsetSum _ hint]
          exact Finset.sum_congr rfl fun k _ => by
            rw [integral_indicator_const _ (measurableSet_bothSigns _), smul_eq_mul, mul_one]
      _ ≤ ∫ _, (q : ℝ) ∂(mu ι) :=
          integral_mono (integrable_finsetSum _ hint) (integrable_const _) hcount
      _ = q := by simp
  have h2 : (m : ℝ) * delta ≤ q := by
    refine le_trans ?_ h1
    have := Finset.sum_le_sum fun k (_ : k ∈ (Finset.univ : Finset (Fin m))) => hprob k
    simpa using this
  have h3 : (13 * q : ℝ) ≤ m := by exact_mod_cast hm
  have h4 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have h5 := delta_gt
  norm_num at h5
  nlinarith

/-- **Theorem 3.** Let `x` be a sequence of order at most `q ≥ 1`, divided into `m ≥ 13q`
consecutive blocks by the monotone map `β`. Then the convex hulls of all subfamilies that contain
an index from every block have a common point. -/
theorem blocks_common_point {n m q : ℕ} (hq : 1 ≤ q) (x : Fin n → E) (hx : OrderAtMost q x)
    (β : Fin n → Fin m) (hβ : Monotone β) (hm : 13 * q ≤ m) :
    ∃ p : E, ∀ B : Set (Fin n), (∀ k, ∃ i ∈ B, β i = k) → p ∈ convexHull ℝ (x '' B) := by
  classical
  let ι := {s : Fin m → Fin n // ∀ k, β (s k) = k}
  let K : ι → Set E := fun s => convexHull ℝ (range fun k => x (s.1 k))
  have hm0 : 0 < m := by omega
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine ⟨0, fun B hB => ?_⟩
    choose s _ hs using hB
    exact (hι.false ⟨s, hs⟩).elim
  have hne : (⋂ s, K s).Nonempty := by
    by_contra hcon
    obtain ⟨f, hsum, hpos⟩ := separation K (fun s => convex_convexHull ℝ _)
      (fun s => (Set.finite_range _).isCompact_convexHull ℝ)
      (fun s => convexHull_nonempty_iff.2 ⟨_, mem_range_self (⟨0, hm0⟩ : Fin m)⟩)
      (Set.not_nonempty_iff_eq_empty.1 hcon)
    exact no_separation hq x hx β hβ hm (fun s : ι => s.1) (fun s => s.2) f hsum
      fun s k => hpos s _ (subset_convexHull ℝ _ (mem_range_self k))
  obtain ⟨p, hp⟩ := hne
  refine ⟨p, fun B hB => ?_⟩
  choose s hsB hs using hB
  refine convexHull_mono ?_ (Set.mem_iInter.1 hp ⟨s, hs⟩)
  rintro _ ⟨k, rfl⟩
  exact ⟨s k, hsB k, rfl⟩

end InterleavingConvexCurves
