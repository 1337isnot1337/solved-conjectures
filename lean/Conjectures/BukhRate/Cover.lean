import Conjectures.BukhRate.Lower
import Conjectures.BukhRate.Periodic

/-!
# The upper bound for the number of colours

Greedily chosen translates of a product of periodic avoiding sets cover a finite net, which gives
proper colourings for every choice of the dilation factors.
-/

noncomputable section

open Filter Topology MeasureTheory BukhIndependentDistances

namespace BukhRate

variable {d : ℕ}

/-- Some translate of a set of upper density above `p` contains a proportion `p` of a given finite
family. -/
theorem exists_translate {A : Set (Eu d)} (hA : MeasurableSet A) {p : ℝ} (hp : p < upperDensity A)
    {α : Type*} (F : Finset α) (x : α → Eu d) :
    ∃ g : Eu d, p * F.card ≤ ({a ∈ (F : Set α) | g + x a ∈ A}.ncard : ℝ) := by
  classical
  rcases F.eq_empty_or_nonempty with rfl | hF
  · exact ⟨0, by simp⟩
  by_contra hcon
  push Not at hcon
  let e : Fin F.card ≃ F := F.equivFin.symm
  refine (not_le.mpr hp) (upperDensity_le_of_count (q := fun i => x (e i)) hF.card_pos hA fun g => ?_)
  refine le_trans (le_of_eq ?_) (hcon g).le
  congr 1
  have hinj : Function.Injective fun i => ((e i : F) : α) :=
    Subtype.val_injective.comp e.injective
  rw [← Set.ncard_image_of_injective _ hinj]
  congr 1
  ext a
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨(e i).2, hi⟩
  · rintro ⟨ha, h⟩
    exact ⟨e.symm ⟨a, ha⟩, by simpa using h, by simp⟩

/-- The same for products, choosing the coordinates one after the other. -/
theorem exists_vector {A : Set (Eu d)} (hA : MeasurableSet A) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < upperDensity A) {α : Type*} (k : ℕ) : ∀ (F : Finset α) (x : α → Fin k → Eu d),
      ∃ g : Fin k → Eu d, p ^ k * F.card ≤ ({a ∈ (F : Set α) | ∀ j, g j + x a j ∈ A}.ncard : ℝ) := by
  classical
  induction k with
  | zero =>
    intro F x
    refine ⟨Fin.elim0, le_of_eq ?_⟩
    have h : {a ∈ (F : Set α) | ∀ j : Fin 0, (Fin.elim0 j : Eu d) + x a j ∈ A} = F := by
      ext a
      simp
    rw [h, Set.ncard_coe_finset, pow_zero, one_mul]
  | succ k ih =>
    intro F x
    obtain ⟨g₀, h0⟩ := exists_translate hA hp F fun a => x a 0
    let F' : Finset α := F.filter fun a => g₀ + x a 0 ∈ A
    have hF' : ({a ∈ (F : Set α) | g₀ + x a 0 ∈ A}.ncard : ℝ) = F'.card := by
      rw [← Set.ncard_coe_finset]
      congr 2
      ext a
      simp [F']
    obtain ⟨g, hg⟩ := ih F' fun a j => x a j.succ
    refine ⟨Fin.cons g₀ g, ?_⟩
    have h1 : {a ∈ (F : Set α) | ∀ j, (Fin.cons g₀ g : Fin (k + 1) → Eu d) j + x a j ∈ A} =
        {a ∈ (F' : Set α) | ∀ j, g j + x a j.succ ∈ A} := by
      ext a
      simp [F', Fin.forall_fin_succ, and_assoc]
    rw [h1]
    refine le_trans ?_ hg
    rw [pow_succ, mul_assoc]
    rw [hF'] at h0
    exact mul_le_mul_of_nonneg_left h0 (pow_nonneg hp0 k)

/-- After `N` translates the uncovered part of the family has shrunk by `(1 - pᵏ)ᴺ`. -/
theorem exists_vectors {A : Set (Eu d)} (hA : MeasurableSet A) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < upperDensity A) {α : Type*} (k N : ℕ) : ∀ (F : Finset α) (x : α → Fin k → Eu d),
      ∃ G : Fin N → Fin k → Eu d,
        ({a ∈ (F : Set α) | ∀ i, ¬ ∀ j, G i j + x a j ∈ A}.ncard : ℝ) ≤
          (1 - p ^ k) ^ N * F.card := by
  classical
  have hp1 : p ≤ 1 := hp.le.trans (upperDensity_le_one A)
  induction N with
  | zero =>
    intro F x
    refine ⟨Fin.elim0, le_of_eq ?_⟩
    have h : {a ∈ (F : Set α) | ∀ i : Fin 0, ¬ ∀ j, (Fin.elim0 i : Fin k → Eu d) j + x a j ∈ A} =
        F := by
      ext a
      simp
    rw [h, Set.ncard_coe_finset, pow_zero, one_mul]
  | succ N ih =>
    intro F x
    obtain ⟨g, hg⟩ := exists_vector hA hp0 hp k F x
    let F' : Finset α := F.filter fun a => ¬ ∀ j, g j + x a j ∈ A
    have hF' : (F'.card : ℝ) = F.card - {a ∈ (F : Set α) | ∀ j, g j + x a j ∈ A}.ncard := by
      have h1 := Finset.card_filter_add_card_filter_not (s := F) fun a => ∀ j, g j + x a j ∈ A
      have h2 : {a ∈ (F : Set α) | ∀ j, g j + x a j ∈ A}.ncard =
          (F.filter fun a => ∀ j, g j + x a j ∈ A).card := by
        rw [← Set.ncard_coe_finset]
        congr 1
        ext a
        simp
      rw [h2, ← h1]
      push_cast
      ring
    obtain ⟨G, hG⟩ := ih F' x
    refine ⟨Fin.cons g G, ?_⟩
    have h1 : {a ∈ (F : Set α) | ∀ i, ¬ ∀ j,
        (Fin.cons g G : Fin (N + 1) → Fin k → Eu d) i j + x a j ∈ A} =
          {a ∈ (F' : Set α) | ∀ i, ¬ ∀ j, G i j + x a j ∈ A} := by
      ext a
      simp [F', Fin.forall_fin_succ, and_assoc]
    rw [h1]
    refine hG.trans ?_
    rw [pow_succ, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (sub_nonneg.mpr (pow_le_one₀ hp0 hp1)) N)
    rw [hF']
    linarith

theorem isCompact_cube (R : ℝ) : IsCompact (cube d R) := by
  have h : cube d R = WithLp.toLp 2 '' Set.pi Set.univ fun _ : Fin d => Set.Icc (-R) R := by
    ext x
    constructor
    · exact fun hx => ⟨x.ofLp, fun i _ => abs_le.mp (hx i), rfl⟩
    · rintro ⟨y, hy, rfl⟩ i
      exact abs_le.mpr (hy i (Set.mem_univ i))
  rw [h]
  exact (isCompact_univ_pi fun _ => isCompact_Icc).image (PiLp.continuous_toLp 2 _)

/-- A finite net modulo the lattice. -/
theorem exists_net {T δ : ℝ} (hT : 0 < T) (hδ : 0 < δ) : ∃ W : Finset (Eu d), 0 < W.card ∧
    ∀ x : Eu d, ∃ w ∈ W, ∃ z, dist (x - lat T z) w ≤ δ := by
  obtain ⟨W, _, hW, hcov⟩ := (isCompact_cube (d := d) T).finite_cover_balls hδ
  have key (x : Eu d) : ∃ w ∈ hW.toFinset, ∃ z, dist (x - lat T z) w ≤ δ := by
    let z : Fin d → ℤ := fun i => ⌊x i / T⌋
    have hx : x - lat T z ∈ cube d T := by
      intro i
      have h1 := Int.floor_le (x i / T)
      have h2 := Int.lt_floor_add_one (x i / T)
      rw [le_div_iff₀ hT] at h1
      rw [div_lt_iff₀ hT] at h2
      change |x i - T * ((⌊x i / T⌋ : ℤ) : ℝ)| ≤ T
      rw [abs_le]
      constructor <;> linarith
    obtain ⟨w, hw, hxw⟩ := Set.mem_iUnion₂.mp (hcov hx)
    exact ⟨w, hW.mem_toFinset.mpr hw, z, (Metric.mem_ball.mp hxw).le⟩
  obtain ⟨w, hw, _⟩ := key 0
  exact ⟨hW.toFinset, Finset.card_pos.mpr ⟨w, hw⟩, key⟩

/-- **Upper bound.** For `p` below the avoiding density there is a net size `s` such that all
unions of `k` dilates have proper colourings with `N` colours as soon as `(1 - pᵏ)ᴺ sᵏ < 1`. -/
theorem exists_colorable {B : Set ℝ} (hB : IsCompact B) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < avoidDensity d B) : ∃ s : ℕ, 0 < s ∧ ∀ (k : ℕ) (t : Fin k → ℝ), (∀ i, 0 < t i) →
      ∀ N : ℕ, (1 - p ^ k) ^ N * (s : ℝ) ^ k < 1 → (distGraph d (dilates B t)).Colorable N := by
  classical
  obtain ⟨T, A, δ, hT, hA, hpA, hper, hδ, hroom⟩ := exists_periodic hB hp0 hp
  obtain ⟨W, hW, hnet⟩ := exists_net (d := d) hT hδ
  refine ⟨W.card, hW, fun k t ht N hN => ?_⟩
  choose w hwW z hwz using hnet
  let F : Finset (Fin k → Eu d) := Fintype.piFinset fun _ => W
  obtain ⟨G, hG⟩ := exists_vectors hA hp0 hpA k N F fun a => a
  have hcard : (F.card : ℝ) = (W.card : ℝ) ^ k := by
    rw [Fintype.card_piFinset_const]
    push_cast
    rfl
  have hempty : {a ∈ (F : Set (Fin k → Eu d)) | ∀ i, ¬ ∀ j, G i j + a j ∈ A} = ∅ := by
    have h1 := hG.trans_lt (hcard ▸ hN)
    rw [← Set.ncard_eq_zero (F.finite_toSet.subset fun a ha => ha.1)]
    exact_mod_cast Nat.lt_one_iff.mp (by exact_mod_cast h1)
  have hcov (x : Eu d) : ∃ i : Fin N, ∀ j, G i j + w ((t j)⁻¹ • x) ∈ A := by
    by_contra hcon
    push Not at hcon
    have h1 : (fun j => w ((t j)⁻¹ • x)) ∈
        {a ∈ (F : Set (Fin k → Eu d)) | ∀ i, ¬ ∀ j, G i j + a j ∈ A} := by
      refine ⟨Finset.mem_coe.mpr (Fintype.mem_piFinset.mpr fun j => hwW _), fun i h => ?_⟩
      obtain ⟨j, hj⟩ := hcon i
      exact hj (h j)
    rw [hempty] at h1
    exact h1
  choose col hcol using hcov
  refine ⟨SimpleGraph.Coloring.mk col fun {x y} hxy heq => ?_⟩
  obtain ⟨j, r, hr, hrd⟩ := mem_dilates.mp hxy.2
  have hnear (x : Eu d) : dist ((t j)⁻¹ • x + G (col x) j)
      (G (col x) j + w ((t j)⁻¹ • x) + lat T (z ((t j)⁻¹ • x))) ≤ δ := by
    refine le_trans (le_of_eq ?_) (hwz ((t j)⁻¹ • x))
    rw [dist_eq_norm, dist_eq_norm]
    congr 1
    abel
  have h1 := hroom ((t j)⁻¹ • x + G (col x) j) ((t j)⁻¹ • y + G (col y) j) _ _
    (hper _ (hcol x j) _) (hper _ (hcol y j) _) (hnear x) (hnear y)
  refine h1 ?_
  rw [heq, dist_add_right, dist_smul₀, ← hrd, norm_inv, Real.norm_of_nonneg (ht j).le,
    inv_mul_cancel_left₀ (ht j).ne']
  exact hr

end BukhRate
