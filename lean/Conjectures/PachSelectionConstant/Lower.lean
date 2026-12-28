import Conjectures.PachSelectionConstant.Core
import Conjectures.PachSelectionConstant.Defs
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# The lower bound for Pach's selection constant

`exists_selection_of_generalPosition` combines Sections 2 to 5 of the written proof for points in
general position.  `exists_selection` removes the general position hypothesis by a compactness
argument along segments to points on the moment curve.
-/

namespace PachSelectionConstant

open Matrix Finset

variable {d n : ℕ}

/-- The constant `e^(-D) / (8 D²) * (1 + 40 D²)^(-D)` of Theorem 1, with `D = d + 1`. -/
noncomputable def lowerBound (d : ℕ) : ℝ :=
  Real.exp (-((d : ℝ) + 1)) / (8 * ((d : ℝ) + 1) ^ 2) *
    ((1 + 40 * ((d : ℝ) + 1) ^ 2) ^ (d + 1))⁻¹

theorem lowerBound_eq (d : ℕ) : lowerBound d =
    loss (d + 1) / (1 + 40 * ((d + 1 : ℕ) : ℝ) ^ 2) ^ (d + 1) := by
  unfold lowerBound loss
  push_cast
  exact (div_eq_mul_inv _ _).symm

theorem lowerBound_pos (d : ℕ) : 0 < lowerBound d := by
  unfold lowerBound; positivity

theorem lowerBound_le_one (d : ℕ) : lowerBound d ≤ 1 := by
  have hd : (0 : ℝ) ≤ d := by positivity
  unfold lowerBound
  refine (mul_le_of_le_one_right (by positivity)
    (inv_le_one_of_one_le₀ (one_le_pow₀ (by nlinarith)))).trans ?_
  rw [div_le_one (by positivity)]
  have : Real.exp (-((d : ℝ) + 1)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  nlinarith

/-- The vector `(1, x)`. -/
def hat (x : Fin d → ℝ) : Fin (d + 1) → ℝ := Fin.cons 1 x

theorem span_eq_top_of_det {D : ℕ} {α : Type*} (v : α → Fin D → ℝ) (S : Set α) (f : Fin D → α)
    (hf : ∀ j, f j ∈ S) (h : (Matrix.of fun j => v (f j)).det ≠ 0) :
    Submodule.span ℝ (v '' S) = ⊤ := by
  have h1 : LinearIndependent ℝ fun j => v (f j) := linearIndependent_rows_of_det_ne_zero h
  have h2 := h1.span_eq_top_of_card_eq_finrank' (by simp)
  rw [← top_le_iff, ← h2]
  refine Submodule.span_mono ?_
  rintro _ ⟨j, rfl⟩
  exact ⟨f j, hf j, rfl⟩

theorem exists_selection_of_generalPosition (hd : 1 ≤ d) (hn : 2 ≤ n)
    (x : Fin (d + 1) → Fin n → Fin d → ℝ)
    (hgp : ∀ f : Fin (d + 1) → Fin (d + 1) × Fin n, Function.Injective f →
      (Matrix.of fun j => hat (x (f j).1 (f j).2)).det ≠ 0) :
    ∃ Y : Fin (d + 1) → Finset (Fin n), (∀ i, lowerBound d * n ≤ (Y i).card) ∧
      ∃ p : Fin d → ℝ, ∀ g : Fin (d + 1) → Fin n, (∀ i, g i ∈ Y i) →
        p ∈ convexHull ℝ (Set.range fun i => x i (g i)) := by
  obtain ⟨τ, hτ, h1, h2⟩ := exists_weights (D := d + 1) (by omega) hn (fun i k => hat (x i k)) hgp
  obtain ⟨Y, hY, q, hq⟩ := exists_common_combination (D := d + 1) (by omega) (by omega)
    (fun i k => τ i k • hat (x i k)) h1 h2 (fun i S => by
      rcases lt_or_ge S.card (d + 1) with h | h
      · exact Or.inl h
      right
      obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin (d + 1)) (β := S)
        (by simpa using h)
      refine span_eq_top_of_det _ _ (fun j => (e j : Fin n)) (fun j => (e j).2) ?_
      have h3 := hgp (fun j => (i, (e j : Fin n))) fun a b hab =>
        e.injective (Subtype.ext (congrArg Prod.snd hab))
      have h4 : (Matrix.of fun j => τ i (e j) • hat (x i (e j))) =
          diagonal (fun j => τ i (e j)) * Matrix.of fun j => hat (x i (e j)) := by
        ext a b; simp [diagonal_mul]
      rw [h4, det_mul, det_diagonal]
      exact mul_ne_zero (prod_ne_zero_iff.2 fun j _ => (hτ i _).ne') h3)
  refine ⟨Y, fun i => ?_, fun k => (q 0)⁻¹ * q k.succ, fun g hg => ?_⟩
  · rw [lowerBound_eq]; exact hY i
  obtain ⟨c, hc, hcq⟩ := hq g hg
  have hw : ∀ i, 0 < c i * τ i (g i) := fun i => mul_pos (hc i) (hτ i _)
  have h0 : ∑ i, c i * τ i (g i) = q 0 := by
    rw [← hcq, Finset.sum_apply]
    exact sum_congr rfl fun i _ => by simp [hat]
  have hq0 : 0 < q 0 := by rw [← h0]; exact sum_pos (fun i _ => hw i) univ_nonempty
  have h5 : (fun k : Fin d => (q 0)⁻¹ * q k.succ) =
      ∑ i, ((q 0)⁻¹ * (c i * τ i (g i))) • x i (g i) := by
    funext k
    have h6 : q k.succ = ∑ i, (c i • τ i (g i) • hat (x i (g i))) k.succ := by
      rw [← hcq, Finset.sum_apply]
    rw [h6, Finset.sum_apply, mul_sum]
    exact sum_congr rfl fun i _ => by simp [hat, mul_assoc]
  rw [h5]
  refine (convex_convexHull ℝ _).sum_mem (fun i _ => ?_) ?_ fun i _ =>
    subset_convexHull ℝ _ ⟨i, rfl⟩
  · exact mul_nonneg (inv_pos.2 hq0).le (hw i).le
  · rw [← mul_sum, h0, inv_mul_cancel₀ hq0.ne']

/-- The standard simplex as a set of weight vectors. -/
def weights (D : ℕ) : Set (Fin D → ℝ) := {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}

theorem isCompact_weights (D : ℕ) : IsCompact (weights D) := by
  refine (isCompact_univ_pi fun _ : Fin D => (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1)))
    |>.of_isClosed_subset ?_ fun w hw i _ => ⟨hw.1 i, ?_⟩
  · refine IsClosed.inter ?_ (isClosed_eq (by fun_prop) continuous_const)
    exact isClosed_le continuous_const continuous_id
  · rw [← hw.2]
    exact single_le_sum (fun j _ => hw.1 j) (mem_univ i)

theorem mem_convexHull_range_iff {D : ℕ} (v : Fin D → Fin d → ℝ) (p : Fin d → ℝ) :
    p ∈ convexHull ℝ (Set.range v) ↔ ∃ w ∈ weights D, ∑ i, w i • v i = p := by
  classical
  constructor
  · intro hp
    refine convexHull_min (t := {p | ∃ w ∈ weights D, ∑ i, w i • v i = p}) ?_ ?_ hp
    · rintro _ ⟨j, rfl⟩
      refine ⟨Pi.single j 1, ⟨fun i => ?_, by simp⟩, ?_⟩
      · by_cases h : i = j
        · subst h; simp
        · simp [Pi.single_eq_of_ne h]
      · rw [Finset.sum_eq_single j] <;> simp +contextual
    · rintro _ ⟨w, hw, rfl⟩ _ ⟨w', hw', rfl⟩ a b ha hb hab
      refine ⟨a • w + b • w', ⟨fun i => ?_, ?_⟩, ?_⟩
      · exact add_nonneg (mul_nonneg ha (hw.1 i)) (mul_nonneg hb (hw'.1 i))
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, hw.2,
          hw'.2, mul_one, hab]
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, sum_add_distrib, smul_sum,
          smul_smul]
  · rintro ⟨w, hw, rfl⟩
    exact (convex_convexHull ℝ _).sum_mem (fun i _ => hw.1 i) hw.2 fun i _ =>
      subset_convexHull ℝ _ ⟨i, rfl⟩

/-- The parameters for which the simplices of a family of transversals have a common point form a
closed set. -/
theorem isClosed_common {D : ℕ} (x : ℝ → Fin D → Fin n → Fin d → ℝ)
    (hx : ∀ i k, Continuous fun s => x s i k) (G : Finset (Fin D → Fin n)) :
    IsClosed {s ∈ Set.Icc (0 : ℝ) 1 | ∃ p, ∀ g ∈ G,
      p ∈ convexHull ℝ (Set.range fun i => x s i (g i))} := by
  rcases G.eq_empty_or_nonempty with rfl | ⟨g1, hg1⟩
  · have e : {s ∈ Set.Icc (0 : ℝ) 1 | ∃ p, ∀ g ∈ (∅ : Finset (Fin D → Fin n)),
        p ∈ convexHull ℝ (Set.range fun i => x s i (g i))} = Set.Icc 0 1 := by
      ext s; simp
    rw [e]
    exact isClosed_Icc
  let K : Set (ℝ × ((Fin D → Fin n) → Fin D → ℝ)) :=
    Set.Icc (0 : ℝ) 1 ×ˢ Set.univ.pi fun _ => weights D
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_weights D)
  have hC : IsClosed {q : ℝ × ((Fin D → Fin n) → Fin D → ℝ) | ∀ g ∈ G,
      ∑ i, q.2 g i • x q.1 i (g i) = ∑ i, q.2 g1 i • x q.1 i (g1 i)} := by
    simp only [Set.ofPred_forall]
    refine isClosed_biInter fun g _ => isClosed_eq ?_ ?_ <;>
    · refine continuous_finsetSum _ fun i _ => ?_
      exact (by fun_prop : Continuous fun q : ℝ × ((Fin D → Fin n) → Fin D → ℝ) => q.2 _ i).smul
        ((hx i _).comp continuous_fst)
  convert ((hK.inter_right hC).image continuous_fst).isClosed using 1
  ext s
  constructor
  · rintro ⟨hs, p, hp⟩
    have : ∀ g, ∃ w ∈ weights D, g ∈ G → ∑ i, w i • x s i (g i) = p := by
      intro g
      by_cases hg : g ∈ G
      · obtain ⟨w, hw, h⟩ := (mem_convexHull_range_iff _ _).1 (hp g hg)
        exact ⟨w, hw, fun _ => h⟩
      · obtain ⟨w, hw, -⟩ := (mem_convexHull_range_iff _ _).1 (hp g1 hg1)
        exact ⟨w, hw, fun h => absurd h hg⟩
    choose W hW hWp using this
    exact ⟨(s, W), ⟨⟨hs, fun g _ => hW g⟩, fun g hg => (hWp g hg).trans (hWp g1 hg1).symm⟩, rfl⟩
  · rintro ⟨⟨s, W⟩, ⟨⟨hs, hW⟩, h⟩, rfl⟩
    exact ⟨hs, _, fun g hg => (mem_convexHull_range_iff _ _).2 ⟨W g, hW g (Set.mem_univ _), h g hg⟩⟩

/-- Points on the segments from `x` to distinct points of the moment curve. -/
noncomputable def path (x : Fin (d + 1) → Fin n → Fin d → ℝ) (s : ℝ) (i : Fin (d + 1))
    (k : Fin n) : Fin d → ℝ :=
  fun a => (1 - s) * x i k a + s * ((finProdFinEquiv (i, k) : ℕ) : ℝ) ^ ((a : ℕ) + 1)

theorem finite_bad (x : Fin (d + 1) → Fin n → Fin d → ℝ) :
    {s : ℝ | ∃ f : Fin (d + 1) → Fin (d + 1) × Fin n, Function.Injective f ∧
      (Matrix.of fun j => hat (path x s (f j).1 (f j).2)).det = 0}.Finite := by
  classical
  let t : Fin (d + 1) × Fin n → ℝ := fun q => ((finProdFinEquiv q : ℕ) : ℝ)
  have ht : Function.Injective t := fun a b h => finProdFinEquiv.injective
    (Fin.ext (Nat.cast_injective (R := ℝ) h))
  let P : (Fin (d + 1) → Fin (d + 1) × Fin n) → Polynomial ℝ := fun f =>
    (Matrix.of fun j b => (1 - Polynomial.X) * Polynomial.C (hat (x (f j).1 (f j).2) b) +
      Polynomial.X * Polynomial.C (t (f j) ^ (b : ℕ))).det
  have hP : ∀ f s, (P f).eval s = (Matrix.of fun j => hat (path x s (f j).1 (f j).2)).det := by
    intro f s
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext j b
    simp only [RingHom.mapMatrix_apply, map_apply, of_apply, Polynomial.coe_evalRingHom,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_X, Polynomial.eval_C]
    refine Fin.cases ?_ (fun a => ?_) b
    · simp [hat]
    · simp [hat, path, t]
  have h1 : {s : ℝ | ∃ f : Fin (d + 1) → Fin (d + 1) × Fin n, Function.Injective f ∧
      (Matrix.of fun j => hat (path x s (f j).1 (f j).2)).det = 0} ⊆
      ⋃ f ∈ {f : Fin (d + 1) → Fin (d + 1) × Fin n | Function.Injective f},
        {s | (P f).IsRoot s} := by
    rintro s ⟨f, hf, h⟩
    exact Set.mem_iUnion₂.2 ⟨f, hf, by rw [← hP] at h; exact h⟩
  refine ((Set.toFinite _).biUnion fun f hf => ?_).subset h1
  refine Polynomial.finite_setOfPred_isRoot fun h0 => ?_
  have h2 := hP f 1
  rw [h0, Polynomial.eval_zero] at h2
  have h3 : (Matrix.of fun j => hat (path x 1 (f j).1 (f j).2)) =
      vandermonde fun j => t (f j) := by
    ext j b
    refine Fin.cases ?_ (fun a => ?_) b
    · simp [hat]
    · simp [hat, path, t, vandermonde]
  rw [h3] at h2
  exact det_vandermonde_ne_zero_iff.2 (ht.comp hf) h2.symm

theorem exists_selection (hd : 1 ≤ d) (hn : 2 ≤ n) (x : Fin (d + 1) → Fin n → Fin d → ℝ) :
    ∃ Y : Fin (d + 1) → Finset (Fin n), (∀ i, lowerBound d * n ≤ (Y i).card) ∧
      ∃ p : Fin d → ℝ, ∀ g : Fin (d + 1) → Fin n, (∀ i, g i ∈ Y i) →
        p ∈ convexHull ℝ (Set.range fun i => x i (g i)) := by
  classical
  let good : Set (Fin (d + 1) → Finset (Fin n)) := {Y | ∀ i, lowerBound d * n ≤ (Y i).card}
  let K : (Fin (d + 1) → Finset (Fin n)) → Set ℝ := fun Y =>
    {s ∈ Set.Icc (0 : ℝ) 1 | ∃ p, ∀ g ∈ Fintype.piFinset Y,
      p ∈ convexHull ℝ (Set.range fun i => path x s i (g i))}
  have hclosed : IsClosed (⋃ Y ∈ good, K Y) := (Set.toFinite good).isClosed_biUnion fun Y _ =>
    isClosed_common (path x) (fun i k => by unfold path; fun_prop) _
  have hsub : Set.Ioo (0 : ℝ) 1 ∩ {s : ℝ | ∃ f : Fin (d + 1) → Fin (d + 1) × Fin n,
      Function.Injective f ∧ (Matrix.of fun j => hat (path x s (f j).1 (f j).2)).det = 0}ᶜ ⊆
      ⋃ Y ∈ good, K Y := by
    rintro s ⟨hs, hbad⟩
    obtain ⟨Y, hY, p, hp⟩ := exists_selection_of_generalPosition hd hn (path x s)
      fun f hf h0 => hbad ⟨f, hf, h0⟩
    exact Set.mem_iUnion₂.2 ⟨Y, hY, ⟨hs.1.le, hs.2.le⟩, p, fun g hg =>
      hp g (Fintype.mem_piFinset.1 hg)⟩
  have h0 : (0 : ℝ) ∈ ⋃ Y ∈ good, K Y := by
    refine hclosed.closure_subset_iff.2 hsub ?_
    have h1 := ((finite_bad x).countable.dense_compl ℝ).open_subset_closure_inter
      (isOpen_Ioo : IsOpen (Set.Ioo (0 : ℝ) 1))
    have h2 := closure_mono h1
    rw [closure_closure, closure_Ioo zero_ne_one] at h2
    exact h2 ⟨le_rfl, zero_le_one⟩
  obtain ⟨Y, hY, -, p, hp⟩ := Set.mem_iUnion₂.1 h0
  refine ⟨Y, hY, p, fun g hg => ?_⟩
  have := hp g (Fintype.mem_piFinset.2 hg)
  have e : ∀ i k, path x 0 i k = x i k := fun i k => by funext a; simp [path]
  simpa only [e] using this

/-- **Theorem 1**, as a statement about the constant itself. -/
theorem isPachConstant_lowerBound (hd : 1 ≤ d) : IsPachConstant d (lowerBound d) := by
  classical
  intro n X hX
  rcases Nat.lt_or_ge n 2 with hn | hn
  · rcases Nat.lt_or_ge n 1 with hn0 | hn1
    · obtain rfl : n = 0 := by omega
      exact ⟨0, fun _ => ∅, by simp, by simp, fun y hy => absurd (hy 0) (by simp)⟩
    · obtain rfl : n = 1 := by omega
      obtain ⟨a, ha⟩ := card_eq_one.1 (hX 0)
      refine ⟨a, X, fun _ => Subset.rfl, fun i => ?_, fun y hy => ?_⟩
      · rw [hX i]; simpa using lowerBound_le_one d
      · refine subset_convexHull ℝ _ ⟨0, ?_⟩
        have := hy 0
        rwa [ha, mem_singleton] at this
  let e : ∀ i, Fin n ≃ X i := fun i => ((X i).equivFinOfCardEq (hX i)).symm
  obtain ⟨Y, hY, p, hp⟩ := exists_selection hd hn fun i k => (e i k : Fin d → ℝ)
  refine ⟨p, fun i => (Y i).image fun k => (e i k : Fin d → ℝ), fun i => ?_, fun i => ?_,
    fun y hy => ?_⟩
  · intro v hv
    obtain ⟨k, -, rfl⟩ := mem_image.1 hv
    exact (e i k).2
  · have h1 : ((Y i).image fun k => (e i k : Fin d → ℝ)).card = (Y i).card :=
      card_image_of_injective _ (Subtype.val_injective.comp (e i).injective)
    rw [h1]
    exact hY i
  · choose g hg hgy using fun i => mem_image.1 (hy i)
    have := hp g hg
    simpa only [hgy] using this

theorem IsPachConstant.le_one {c : ℝ} (hc : IsPachConstant d c) : c ≤ 1 := by
  obtain ⟨p, Y, hYX, hY, -⟩ := hc 1 (fun _ => {0}) fun _ => by simp
  have h1 : (Y 0).card ≤ 1 := (card_le_card (hYX 0)).trans (by simp)
  have h2 := hY 0
  have h3 : ((Y 0).card : ℝ) ≤ 1 := by exact_mod_cast h1
  simp only [Nat.cast_one, mul_one] at h2
  linarith

theorem bddAbove_isPachConstant (d : ℕ) : BddAbove {c | IsPachConstant d c} :=
  ⟨1, fun _ hc => hc.le_one⟩

theorem isPachConstant_zero (d : ℕ) : IsPachConstant d 0 := fun _ _ _ =>
  ⟨0, fun _ => ∅, by simp, by simp, fun y hy => absurd (hy 0) (by simp)⟩

/-- The supremum in the definition of `pachConstant` is attained: it is the largest constant with
the property in Pach's theorem. -/
theorem isGreatest_pachConstant (d : ℕ) : IsGreatest {c | IsPachConstant d c} (pachConstant d) := by
  classical
  refine ⟨fun n X hX => ?_, fun c hc => le_csSup (bddAbove_isPachConstant d) hc⟩
  let good : Finset (Fin (d + 1) → Finset (Fin d → ℝ)) :=
    (Fintype.piFinset fun i => (X i).powerset).filter fun Y => ∃ p, ∀ y : Fin (d + 1) → Fin d → ℝ,
      (∀ i, y i ∈ Y i) → p ∈ convexHull ℝ (Set.range y)
  have hgood : ∀ c, IsPachConstant d c → ∃ Y ∈ good, ∀ i, c * n ≤ (Y i).card := by
    intro c hc
    obtain ⟨p, Y, hYX, hY, hp⟩ := hc n X hX
    exact ⟨Y, mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => mem_powerset.2 (hYX i), p, hp⟩, hY⟩
  obtain ⟨Y0, hY0, -⟩ := hgood 0 (isPachConstant_zero d)
  obtain ⟨Y, hY, hmax⟩ := exists_max_image good
    (fun Y => univ.inf' univ_nonempty fun i => (Y i).card) ⟨Y0, hY0⟩
  obtain ⟨hYX, p, hp⟩ := mem_filter.1 hY
  refine ⟨p, Y, fun i => mem_powerset.1 (Fintype.mem_piFinset.1 hYX i), fun i => ?_, hp⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← le_div_iff₀ hn']
  refine csSup_le ⟨0, isPachConstant_zero d⟩ fun c hc => ?_
  rw [le_div_iff₀ hn']
  obtain ⟨Z, hZ, hZc⟩ := hgood c hc
  obtain ⟨j, -, hj⟩ := exists_mem_eq_inf' univ_nonempty fun i => (Z i).card
  refine (hZc j).trans ?_
  have h1 := hmax Z hZ
  rw [hj] at h1
  exact_mod_cast h1.trans (inf'_le _ (mem_univ i))

end PachSelectionConstant
