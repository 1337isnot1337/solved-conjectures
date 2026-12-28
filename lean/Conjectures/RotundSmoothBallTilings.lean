import Conjectures.RotundSmoothBallTilings.Step
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Convex.StrictConvexSpace
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Topology.MetricSpace.Perfect

/-!
# Strictly convex and smooth normed spaces tiled by disjoint balls

This file formalizes the written results of `results/rotund-smooth-ball-tilings/PROOF.md`. They
answer Problem 6.5 of De Bernardi, Russo and Somaglia (arXiv:2505.04267v1) for normed spaces.

* `theorem1`: every real normed space `Y` embeds isometrically in a normed space `X` with a set `D`
  of centres that have mutual distances greater than `2` and such that every point of `X` is within
  distance `1` of `D`. So the closed unit balls centred at `D` are pairwise disjoint and tile `X`.
  If `Y` is rotund, so is `X`. If `Y` is smooth, so is `X`. The space `X` is not complete.
* `corollary2`: there is a rotund and smooth normed space of density `𝔠` that has a tiling by
  pairwise disjoint closed balls of radius `1`. It is infinite-dimensional and not separable, and
  it is not complete.

* `continuum_le_density_of_disjoint_tiling`: Klee's bound. A normed space with a tiling by pairwise
  disjoint closed convex sets with nonempty interior has density at least `𝔠`.

The spaces constructed here are never complete. Nothing is proved about Banach spaces.

The written proof builds an increasing sequence of spaces `X_n` and takes the union. Here all norms
live on one vector space `V Y`, whose vectors have a component in `Y` and finitely many nonzero
coordinates. Coordinates that the written proof does not introduce are kept as additional
directions. The final norm of a vector is its norm at any late enough step.
-/

open Set Filter Topology Cardinal Metric

namespace RotundSmoothBallTilings

universe u

/-! ### Definitions -/

section Definitions

variable (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A normed space is rotund if `‖x‖ = ‖y‖ = ‖(x + y) / 2‖ = 1` implies `x = y`. -/
def Rotund : Prop :=
  ∀ x y : X, ‖x‖ = 1 → ‖y‖ = 1 → ‖(1 / 2 : ℝ) • (x + y)‖ = 1 → x = y

/-- A normed space is smooth if its norm is Gâteaux differentiable at every nonzero point: the
directional derivatives exist and are given by a continuous linear functional. -/
def Smooth : Prop :=
  ∀ x : X, x ≠ 0 → ∃ f : X →L[ℝ] ℝ, ∀ v, HasLineDerivAt ℝ (fun z : X ↦ ‖z‖) (f v) x v

variable {X}

/-- A tiling by balls: a cover of the space by at least two closed balls of positive radius whose
interiors are pairwise disjoint. -/
structure IsBallTiling (T : Set (Set X)) : Prop where
  nontrivial : T.Nontrivial
  ball : ∀ B ∈ T, ∃ (c : X) (r : ℝ), 0 < r ∧ B = closedBall c r
  cover : ⋃₀ T = Set.univ
  disjoint : T.Pairwise fun B C ↦ Disjoint (interior B) (interior C)

/-- The density of a topological space: the least cardinality of a dense subset. -/
noncomputable def density (X : Type u) [TopologicalSpace X] : Cardinal.{u} :=
  sInf {κ | ∃ s : Set X, Dense s ∧ #s = κ}

end Definitions

section Characterizations

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Rotundity is Mathlib's strict convexity. -/
theorem rotund_iff_strictConvexSpace : Rotund X ↔ StrictConvexSpace ℝ X := by
  constructor
  · intro h
    refine .of_norm_add_ne_two fun x y hx hy hxy h2 ↦ hxy (h x y hx hy ?_)
    rw [norm_smul, h2]; norm_num
  · intro _ x y hx hy h
    by_contra hxy
    have := norm_combo_lt_of_ne hx.le hy.le hxy (one_half_pos (α := ℝ)) one_half_pos (by norm_num)
    rw [← smul_add, h] at this
    exact lt_irrefl _ this

/-- For a norm, existence of all two-sided directional derivatives gives Gâteaux
differentiability. -/
theorem smooth_iff : Smooth X ↔ SmN (normSeminorm ℝ X) := by
  constructor
  · intro h z w hz
    obtain ⟨f, hf⟩ := h z (by simpa using hz)
    exact ⟨f w, hf w⟩
  · intro h x hx
    have hx' : normSeminorm ℝ X x ≠ 0 := by simpa using hx
    choose l hl using fun w ↦ h x w hx'
    have hadd : ∀ v w, l (v + w) = l v + l w := fun v w ↦
      deriv_add_of_convex (normSeminorm ℝ X).convexOn (hl v) (hl w) (hl (v + w))
    have hsmul : ∀ (r : ℝ) v, l (r • v) = r * l v := fun r v ↦ by
      rw [mul_comm]; exact (hl (r • v)).unique (hasDerivAt_smul_dir (hl v) r)
    let g : X →ₗ[ℝ] ℝ := ⟨⟨l, hadd⟩, hsmul⟩
    refine ⟨g.mkContinuous 1 fun v ↦ ?_, fun v ↦ hl v⟩
    refine (hl v).le_of_lip' (by positivity) (.of_forall fun t ↦ ?_)
    have h1 := abs_norm_sub_norm_le (x + t • v) (x + (0 : ℝ) • v)
    have e : x + t • v - (x + (0 : ℝ) • v) = t • v := by module
    rw [e, norm_smul] at h1
    simp only [coe_normSeminorm, sub_zero, one_mul]
    rw [mul_comm]
    exact h1

end Characterizations

/-! ### The union of the stages -/

variable (Y : Type u) [NormedAddCommGroup Y] [NormedSpace ℝ Y]

open V

/-- The stages of the construction. -/
noncomputable def stage : (n : ℕ) → Stage Y n
  | 0 => Stage.zero
  | n + 1 => (stage n).exists_next.choose

variable {Y}

lemma stage_succ (n : ℕ) :
    (∀ z, P n z = z → (stage Y (n + 1)).N z = (stage Y n).N z) ∧
      (stage Y n).J ⊆ (stage Y (n + 1)).J ∧
      ∀ x, P n x = x → ∃ j ∈ (stage Y (n + 1)).J, (stage Y (n + 1)).N (x - ctr j) ≤ 1 :=
  (stage Y n).exists_next.choose_spec

lemma stage_eq {m n : ℕ} (hmn : m ≤ n) {z : V Y} (hz : P m z = z) :
    (stage Y n).N z = (stage Y m).N z := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ n hn ih => rw [(stage_succ n).1 z (P_mono hn hz), ih]

lemma J_mono : Monotone fun n ↦ (stage Y n).J :=
  monotone_nat_of_le_succ fun n ↦ (stage_succ n).2.1

lemma exists_level (z : V Y) : ∃ n, P n z = z := by
  refine ⟨(tail z).support.sup fun i ↦ i.1 + 1, P_eq_iff.2 fun i hi ↦ ?_⟩
  by_contra h
  have := Finset.le_sup (f := fun i : Idx Y ↦ i.1 + 1) (Finsupp.mem_support_iff.2 h)
  omega

/-- The final norm as a function. -/
noncomputable def limFun (z : V Y) : ℝ := (stage Y (exists_level z).choose).N z

lemma limFun_eq {n : ℕ} {z : V Y} (h : P n z = z) : limFun z = (stage Y n).N z := by
  have h' := (exists_level z).choose_spec
  rw [limFun, ← stage_eq (le_max_left _ n) h', stage_eq (le_max_right _ n) h]

lemma exists_level₂ (z w : V Y) : ∃ n, P n z = z ∧ P n w = w := by
  obtain ⟨m, hm⟩ := exists_level z
  obtain ⟨n, hn⟩ := exists_level w
  exact ⟨max m n, P_mono (le_max_left _ _) hm, P_mono (le_max_right _ _) hn⟩

/-- The final norm as a seminorm. -/
noncomputable def limN : Seminorm ℝ (V Y) :=
  Seminorm.of limFun
    (fun z w ↦ by
      obtain ⟨n, hz, hw⟩ := exists_level₂ z w
      rw [limFun_eq hz, limFun_eq hw, limFun_eq (n := n) (by rw [map_add, hz, hw])]
      exact map_add_le_add _ _ _)
    (fun r z ↦ by
      obtain ⟨n, hz⟩ := exists_level z
      rw [limFun_eq hz, limFun_eq (n := n) (by rw [map_smul, hz])]
      exact map_smul_eq_mul _ _ _)

lemma limN_eq {n : ℕ} {z : V Y} (h : P n z = z) : limN z = (stage Y n).N z := limFun_eq h

lemma base_le_limN (z : V Y) : base z ≤ limN z := by
  obtain ⟨n, hn⟩ := exists_level z
  rw [limN_eq hn]
  exact (stage Y n).base_le z

lemma limN_emb (y : Y) : limN (emb y) = ‖y‖ := by
  rw [limN_eq (n := 0) (P_eq_iff.2 fun i _ ↦ coord_emb i y), (stage Y 0).emb_eq]

lemma limN_e (i : Idx Y) : limN (e i) = 1 := by
  rw [limN_eq (n := i.1 + 1) (P_e (Nat.lt_succ_self _)), (stage Y _).unit]

lemma limN_rot (hY : Rotund Y) : RotN (limN (Y := Y)) := by
  intro x y hx hy h
  obtain ⟨n, hnx, hny⟩ := exists_level₂ x y
  rw [limN_eq hnx] at hx
  rw [limN_eq hny] at hy
  rw [limN_eq (n := n) (by rw [map_smul, map_add, hnx, hny])] at h
  exact (stage Y n).rot hY x y hx hy h

lemma limN_smooth (hY : Smooth Y) : SmN (limN (Y := Y)) := by
  intro z w hz
  obtain ⟨n, hnz, hnw⟩ := exists_level₂ z w
  rw [limN_eq hnz] at hz
  obtain ⟨l, hl⟩ := (stage Y n).smooth (smooth_iff.1 hY) z w hz
  refine ⟨l, hl.congr_of_eventuallyEq (.of_forall fun t ↦ ?_)⟩
  exact limN_eq (by rw [map_add, map_smul, hnz, hnw])

variable (Y)

/-- The constructed space: `V Y` with the final norm. -/
def Space : Type u := V Y

noncomputable instance : AddCommGroup (Space Y) := inferInstanceAs (AddCommGroup (V Y))
noncomputable instance : Module ℝ (Space Y) := inferInstanceAs (Module ℝ (V Y))

noncomputable instance : NormedAddCommGroup (Space Y) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun z : V Y ↦ limN z
      map_zero' := map_zero limN
      add_le' := map_add_le_add limN
      neg' := map_neg_eq_map limN
      eq_zero_of_map_eq_zero' := fun z hz ↦
        base_eq_zero (le_antisymm (hz ▸ base_le_limN z) (apply_nonneg _ _)) }

variable {Y}

noncomputable instance : NormedSpace ℝ (Space Y) where
  norm_smul_le r z := (map_smul_eq_mul (limN (Y := Y)) r z).le

/-- The identity map from the vector space `V Y` to the normed space `Space Y`. -/
noncomputable def toSpace : V Y ≃ₗ[ℝ] Space Y := LinearEquiv.refl ℝ (V Y)

lemma norm_toSpace (z : V Y) : ‖toSpace z‖ = limN z := rfl

variable (Y)

/-- The isometric embedding of `Y`. -/
noncomputable def embed : Y →ₗᵢ[ℝ] Space Y := ⟨toSpace.toLinearMap ∘ₗ emb, limN_emb⟩

/-- The set of all centres. -/
def centres : Set (Space Y) := {d | ∃ n, ∃ j ∈ (stage Y n).J, d = toSpace (ctr j)}

variable {Y}

lemma centres_sep {d d' : Space Y} (hd : d ∈ centres Y) (hd' : d' ∈ centres Y) (h : d ≠ d') :
    2 < ‖d - d'‖ := by
  obtain ⟨m, i, hi, rfl⟩ := hd
  obtain ⟨n, j, hj, rfl⟩ := hd'
  have hi' := J_mono (le_max_left m n) hi
  have hj' := J_mono (le_max_right m n) hj
  rw [← map_sub, norm_toSpace, limN_eq (n := max m n)
    (by rw [map_sub, (stage Y _).P_ctr hi', (stage Y _).P_ctr hj'])]
  exact (stage Y _).sep i hi' j hj' fun hij ↦ h (by rw [hij])

lemma centres_cover (x : Space Y) : ∃ d ∈ centres Y, ‖x - d‖ ≤ 1 := by
  obtain ⟨z, rfl⟩ := toSpace.surjective x
  obtain ⟨n, hn⟩ := exists_level z
  obtain ⟨j, hj, h⟩ := (stage_succ n).2.2 z hn
  refine ⟨toSpace (ctr j), ⟨n + 1, j, hj, rfl⟩, ?_⟩
  rwa [← map_sub, norm_toSpace, limN_eq (n := n + 1)
    (by rw [map_sub, P_mono n.le_succ hn, (stage Y _).P_ctr hj])]

lemma norm_e (i : Idx Y) : ‖toSpace (e i)‖ = 1 := limN_e i

/-- Different new directions have distance at least `√2`. -/
lemma sqrt_two_le_norm_e_sub {i k : Idx Y} (h : i ≠ k) :
    √2 ≤ ‖toSpace (e i) - toSpace (e k)‖ := by
  classical
  have h1 := sum_coord_le (e i - e k) (insert i {k})
  rw [Finset.sum_pair h, map_sub (coord i), map_sub (coord k), coord_e_self, coord_e_self,
    coord_e_ne h, coord_e_ne h.symm] at h1
  have h2 := base_le_limN (e i - e k)
  have h3 := apply_nonneg (base (Y := Y)) (e i - e k)
  rw [← map_sub, norm_toSpace]
  refine Real.sqrt_le_iff.2 ⟨h3.trans h2, ?_⟩
  nlinarith [sq_nonneg ‖body (e i - e k)‖]

/-! ### Tilings from separated centres -/

section Tiling

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

omit [NormedSpace ℝ X] in
/-- Closed unit balls whose centres have mutual distances greater than `2` are disjoint. -/
lemma disjoint_balls {D : Set X} (h : ∀ d ∈ D, ∀ d' ∈ D, d ≠ d' → 2 < ‖d - d'‖) :
    D.PairwiseDisjoint fun d ↦ closedBall d 1 := by
  intro d hd d' hd' hne
  refine closedBall_disjoint_closedBall ?_
  rw [dist_eq_norm]
  linarith [h d hd d' hd' hne]

lemma isBallTiling_of_centres [Nontrivial X] {D : Set X}
    (h : ∀ d ∈ D, ∀ d' ∈ D, d ≠ d' → 2 < ‖d - d'‖) (hc : ∀ x, ∃ d ∈ D, ‖x - d‖ ≤ 1) :
    IsBallTiling ((fun d ↦ closedBall d 1) '' D) where
  nontrivial := by
    obtain ⟨d, hd, -⟩ := hc 0
    obtain ⟨v, hv⟩ := NormedSpace.exists_lt_norm ℝ X 1
    obtain ⟨d', hd', h'⟩ := hc (d + v)
    have hne : d ≠ d' := by
      rintro rfl
      rw [add_sub_cancel_left] at h'
      linarith
    refine ⟨_, mem_image_of_mem _ hd, _, mem_image_of_mem _ hd', fun heq ↦ ?_⟩
    have : Disjoint (closedBall d 1) (closedBall d' 1) := disjoint_balls h hd hd' hne
    change closedBall d 1 = closedBall d' 1 at heq
    rw [← heq, disjoint_self] at this
    exact (this ▸ mem_closedBall_self zero_le_one : d ∈ (⊥ : Set X))
  ball := by
    rintro _ ⟨d, -, rfl⟩
    exact ⟨d, 1, one_pos, rfl⟩
  cover := by
    refine eq_univ_of_forall fun x ↦ ?_
    obtain ⟨d, hd, hx⟩ := hc x
    exact ⟨_, mem_image_of_mem _ hd, by simpa [dist_eq_norm] using hx⟩
  disjoint := by
    rintro _ ⟨d, hd, rfl⟩ _ ⟨d', hd', rfl⟩ hne
    exact (disjoint_balls h hd hd' fun hdd ↦ hne (by rw [hdd])).mono interior_subset
      interior_subset

end Tiling

instance : Nontrivial (Space Y) :=
  ⟨toSpace (e (0, 0, 0)), 0, fun h ↦ by
    have := norm_e (Y := Y) (0, 0, 0)
    rw [h, norm_zero] at this
    exact zero_ne_one this⟩

/-! ### Completeness and density -/

/-- The coordinate functionals are continuous on the constructed space. -/
noncomputable def coordL (i : Idx Y) : Space Y →L[ℝ] ℝ :=
  LinearMap.mkContinuous (coord i ∘ₗ toSpace.symm.toLinearMap) 1 fun x ↦ by
    obtain ⟨z, rfl⟩ := toSpace.surjective x
    obtain ⟨n, hn⟩ := exists_level z
    rw [one_mul, norm_toSpace, limN_eq hn, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply]
    exact (stage Y n).abs_coord_le i z

lemma coordL_toSpace (i : Idx Y) (z : V Y) : coordL i (toSpace z) = coord i z := rfl

/-- The constructed space is never complete. -/
theorem not_completeSpace : ¬ CompleteSpace (Space Y) := by
  intro _
  let i : ℕ → Idx Y := fun k ↦ (k, 0, 0)
  let f : ℕ → Space Y := fun k ↦ ((1 / 2 : ℝ) ^ k) • toSpace (e (i k))
  have hf : Summable f := by
    refine .of_norm_bounded (g := fun k ↦ (1 / 2 : ℝ) ^ k) summable_geometric_two fun k ↦ ?_
    simp only [f]
    rw [norm_smul, norm_e, mul_one, Real.norm_of_nonneg (by positivity)]
  obtain ⟨x, hx⟩ := hf
  obtain ⟨z, rfl⟩ := toSpace.surjective x
  have hcoord : ∀ m, coord (i m) z = (1 / 2 : ℝ) ^ m := by
    intro m
    have h1 : HasSum (fun k ↦ coordL (i m) (f k)) (coordL (i m) (toSpace z)) :=
      (coordL (i m)).hasSum hx
    have h2 : HasSum (fun k ↦ coordL (i m) (f k)) (coordL (i m) (f m)) := by
      refine hasSum_single m fun k hk ↦ ?_
      simp only [f]
      rw [map_smul, coordL_toSpace, coord_e_ne fun h ↦ hk (Prod.ext_iff.1 h).1.symm, smul_zero]
    have h3 := h1.unique h2
    simp only [f] at h3
    rwa [map_smul, coordL_toSpace, coordL_toSpace, coord_e_self, smul_eq_mul, mul_one] at h3
  refine (Set.infinite_of_injective_forall_mem (f := i) (fun a b h ↦ (Prod.ext_iff.1 h).1)
    (s := ((tail z).support : Set (Idx Y))) fun m ↦ ?_) (Finset.finite_toSet _)
  refine Finsupp.mem_support_iff.2 ?_
  rw [tail_apply, hcoord m]
  positivity

/-- Every dense subset of the constructed space has at least as many points as there are
directions. -/
lemma mk_idx_le_of_dense {s : Set (Space Y)} (hs : Dense s) : #(Idx Y) ≤ #s := by
  have h : ∀ i : Idx Y, ∃ d : s, dist (toSpace (e i)) (d : Space Y) < 1 / 2 := fun i ↦ by
    obtain ⟨d, hd, h⟩ := hs.exists_dist_lt (toSpace (e i)) (one_half_pos (α := ℝ))
    exact ⟨⟨d, hd⟩, h⟩
  choose d hd using h
  refine mk_le_of_injective (f := d) fun i k hik ↦ ?_
  by_contra hne
  have h1 := lt_of_lt_of_le ((Real.lt_sqrt zero_le_one).2 (by norm_num : (1 : ℝ) ^ 2 < 2))
    (sqrt_two_le_norm_e_sub hne)
  have h2 := dist_triangle_right (toSpace (e i)) (toSpace (e k)) (d i : Space Y)
  have h3 := hd k
  rw [← hik] at h3
  rw [← dist_eq_norm] at h1
  linarith [hd i]

lemma mk_idx_punit : #(Idx PUnit.{1}) = 𝔠 := by simp [mk_real]

lemma density_space_punit : density (Space PUnit.{1}) = 𝔠 := by
  have hV : #(Space PUnit.{1}) = 𝔠 := by
    change #(V PUnit.{1}) = 𝔠
    rw [← mk_label]
    simp [mk_real]
  refine le_antisymm (csInf_le' ⟨Set.univ, dense_univ, by rw [mk_univ, hV]⟩) ?_
  refine le_csInf ⟨_, Set.univ, dense_univ, rfl⟩ ?_
  rintro _ ⟨s, hs, rfl⟩
  exact mk_idx_punit ▸ mk_idx_le_of_dense hs

/-! ### The theorems -/

/-- **Theorem 1.** Every normed space `Y` embeds isometrically in a normed space `X` that is tiled
by pairwise disjoint closed unit balls. If `Y` is rotund, so is `X`. If `Y` is smooth, so is `X`.
The space `X` is not complete. -/
theorem theorem1 (Y : Type u) [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    ∃ (X : Type u) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : Y →ₗᵢ[ℝ] X) (D : Set X),
      (∀ d ∈ D, ∀ d' ∈ D, d ≠ d' → 2 < ‖d - d'‖) ∧
      (∀ x, ∃ d ∈ D, ‖x - d‖ ≤ 1) ∧
      D.PairwiseDisjoint (fun d ↦ closedBall d 1) ∧
      IsBallTiling ((fun d ↦ closedBall d 1) '' D) ∧
      (Rotund Y → Rotund X) ∧
      (Smooth Y → Smooth X) ∧
      ¬ CompleteSpace X :=
  have hsep : ∀ d ∈ centres Y, ∀ d' ∈ centres Y, d ≠ d' → 2 < ‖d - d'‖ :=
    fun _ hd _ hd' h ↦ centres_sep hd hd' h
  ⟨Space Y, inferInstance, inferInstance, embed Y, centres Y, hsep, centres_cover,
    disjoint_balls hsep, isBallTiling_of_centres hsep centres_cover, limN_rot,
    fun hY ↦ smooth_iff.2 (limN_smooth hY), not_completeSpace⟩

/-- **Corollary 2.** There is a rotund and smooth normed space of density `𝔠` that has a tiling by
pairwise disjoint closed balls of radius `1`. The space is infinite-dimensional and not separable,
and it is not complete. -/
theorem corollary2 :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (D : Set X),
      Rotund X ∧ Smooth X ∧ density X = 𝔠 ∧
      D.PairwiseDisjoint (fun d ↦ closedBall d 1) ∧
      IsBallTiling ((fun d ↦ closedBall d 1) '' D) ∧
      ¬ FiniteDimensional ℝ X ∧ ¬ TopologicalSpace.SeparableSpace X ∧ ¬ CompleteSpace X := by
  have hsep : ∀ d ∈ centres PUnit.{1}, ∀ d' ∈ centres PUnit.{1}, d ≠ d' → 2 < ‖d - d'‖ :=
    fun _ hd _ hd' h ↦ centres_sep hd hd' h
  refine ⟨Space PUnit.{1}, inferInstance, inferInstance, centres _,
    limN_rot fun _ _ _ _ _ ↦ Subsingleton.elim _ _,
    smooth_iff.2 (limN_smooth fun x hx ↦ (hx (Subsingleton.elim _ _)).elim), density_space_punit,
    disjoint_balls hsep, isBallTiling_of_centres hsep centres_cover, fun _ ↦ ?_, ?_,
    not_completeSpace⟩
  · exact not_completeSpace (FiniteDimensional.complete ℝ (Space PUnit.{1}))
  · rintro ⟨s, hs, hd⟩
    have h1 := mk_idx_le_of_dense hd
    rw [mk_idx_punit] at h1
    exact absurd (h1.trans hs.le_aleph0) (not_le.2 aleph0_lt_continuum)

/-! ### Klee's lower bound for the density -/

/-- A partition of the real line into at least two nonempty closed intervals has at least `𝔠`
members. Here the members are the closed order-connected sets `C t`. -/
theorem continuum_le_of_partition {ι : Type*} (C : ι → Set ℝ) (hcl : ∀ t, IsClosed (C t))
    (hconv : ∀ t, (C t).OrdConnected) (hdis : ∀ s t x, x ∈ C s → x ∈ C t → s = t)
    (hcov : ∀ x, ∃ t, x ∈ C t) (hne : ∀ t, C t ≠ Set.univ) :
    𝔠 ≤ #ι := by
  classical
  choose τ hτ using hcov
  have hτ' : ∀ {x t}, x ∈ C t → τ x = t := fun h ↦ hdis _ _ _ (hτ _) h
  -- the points that are not interior to their interval
  set K : Set ℝ := {x | x ∉ interior (C (τ x))} with hK
  have hKc : Kᶜ = ⋃ t, interior (C t) := by
    ext x
    simp only [hK, mem_compl_iff, mem_ofPred_eq, not_not, mem_iUnion]
    exact ⟨fun h ↦ ⟨_, h⟩, fun ⟨t, h⟩ ↦ by rwa [hτ' (interior_subset h)]⟩
  have hKcl : IsClosed K := ⟨hKc ▸ isOpen_iUnion fun t ↦ isOpen_interior⟩
  -- an interval that misses `K` lies in one member
  have hint : ∀ a b, a < b → (∀ x ∈ Ioo a b, x ∉ K) → ∃ t, Icc a b ⊆ C t := by
    intro a b hab h
    set m := (a + b) / 2 with hm
    have hmI : m ∈ Ioo a b := ⟨by linarith, by linarith⟩
    refine ⟨τ m, ?_⟩
    have hsub : Ioo a b ⊆ interior (C (τ m)) := by
      refine isPreconnected_Ioo.subset_left_of_subset_union (v := ⋃ t ∈ {t | t ≠ τ m},
        interior (C t)) isOpen_interior (isOpen_biUnion fun _ _ ↦ isOpen_interior) ?_ ?_ ?_
      · refine Set.disjoint_left.2 fun x hx hx' ↦ ?_
        simp only [mem_iUnion] at hx'
        obtain ⟨t, ht, hx'⟩ := hx'
        exact ht (hdis _ _ x (interior_subset hx') (interior_subset hx))
      · intro x hx
        have hx1 : x ∈ interior (C (τ x)) := not_not.1 (h x hx)
        by_cases hxm : τ x = τ m
        · exact .inl (hxm ▸ hx1)
        · exact .inr (mem_biUnion (show τ x ∈ {t | t ≠ τ m} from hxm) hx1)
      · exact ⟨m, hmI, not_not.1 (h m hmI)⟩
    rw [← closure_Ioo hab.ne]
    exact closure_minimal (hsub.trans interior_subset) (hcl _)
  have hKne : K.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    refine hne (τ 0) (eq_univ_of_forall fun x ↦ ?_)
    obtain ⟨t, ht⟩ := hint (min x 0 - 1) (max x 0 + 1)
      (by linarith [min_le_right x 0, le_max_right x 0]) (by simp [hemp])
    have h0 : (0 : ℝ) ∈ C t := ht ⟨by linarith [min_le_right x 0], by linarith [le_max_right x 0]⟩
    have hx : x ∈ C t := ht ⟨by linarith [min_le_left x 0], by linarith [le_max_left x 0]⟩
    rwa [hτ' h0]
  have hKp : Preperfect K := by
    intro x hx
    rw [accPt_iff_nhds]
    intro U hU
    by_contra hcon
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
    have hno : ∀ y, |y - x| < ε → y ≠ x → y ∉ K := fun y hy hyx hyK ↦
      hcon ⟨y, ⟨hεU (by rwa [Metric.mem_ball, Real.dist_eq]), hyK⟩, hyx⟩
    obtain ⟨s, hs⟩ := hint (x - ε) x (by linarith) fun y hy ↦
      hno y (abs_lt.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩) hy.2.ne
    obtain ⟨t, ht⟩ := hint x (x + ε) (by linarith) fun y hy ↦
      hno y (abs_lt.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩) hy.1.ne'
    have hsx := hτ' (hs ⟨by linarith, le_rfl⟩)
    have htx := hτ' (ht ⟨le_rfl, by linarith⟩)
    refine hx (mem_interior_iff_mem_nhds.2 (Filter.mem_of_superset
      (Icc_mem_nhds (by linarith : x - ε < x) (by linarith : x < x + ε)) fun y hy ↦ ?_))
    rcases le_total y x with h | h
    · rw [hsx]; exact hs ⟨hy.1, h⟩
    · rw [htx]; exact ht ⟨h, hy.2⟩
  obtain ⟨f, hf, -, hfi⟩ := Perfect.exists_nat_bool_injection ⟨hKcl, hKp⟩ hKne
  have hcK : 𝔠 ≤ #K := by
    have := lift_mk_le_lift_mk_of_injective (f := fun a ↦ (⟨f a, hf ⟨a, rfl⟩⟩ : K))
      fun a b h ↦ hfi (Subtype.ext_iff.1 h)
    simpa using this
  -- a point of `K` is an end of its interval, so a member has at most two points in `K`
  have hend : ∀ x ∈ K, (∀ y ∈ C (τ x), x ≤ y) ∨ ∀ y ∈ C (τ x), y ≤ x := by
    intro x hx
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨a, ha, hax⟩, b, hb, hbx⟩ := hcon
    exact hx (mem_interior_iff_mem_nhds.2 (Filter.mem_of_superset (Icc_mem_nhds hax hbx)
      ((hconv _).out ha hb)))
  let g : K → ι × Bool := fun x ↦ (τ x, decide (∀ y ∈ C (τ x), (x : ℝ) ≤ y))
  have hg : Function.Injective g := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hxy
    simp only [g] at h1 h2
    have h2' := decide_eq_decide.1 h2
    have hyx : y ∈ C (τ x) := h1 ▸ hτ y
    have hxy' : x ∈ C (τ y) := h1 ▸ hτ x
    refine Subtype.ext ?_
    by_cases hl : ∀ z ∈ C (τ x), x ≤ z
    · have hl' : ∀ z ∈ C (τ y), y ≤ z := h2'.1 hl
      exact le_antisymm (hl y hyx) (hl' x hxy')
    · have hl' : ¬ ∀ z ∈ C (τ y), y ≤ z := fun h ↦ hl (h2'.2 h)
      exact le_antisymm ((hend y hy).resolve_left hl' x hxy') ((hend x hx).resolve_left hl y hyx)
  have h3 := lift_mk_le_lift_mk_of_injective hg
  have h4 : 𝔠 ≤ #ι * 2 := by
    refine (Cardinal.lift_le.2 hcK |>.trans h3 |> fun h ↦ ?_)
    simpa using h
  by_contra hlt
  rw [not_le] at hlt
  exact absurd h4 (not_le.2 (mul_lt_of_lt aleph0_le_continuum hlt
    ((ofNat_lt_aleph0 (n := 2)).trans_le aleph0_le_continuum)))

/-- **Klee.** If a normed space is covered by pairwise disjoint closed convex sets with nonempty
interior, at least two in number, then its density is at least `𝔠`. -/
theorem continuum_le_density_of_disjoint_tiling {X : Type u} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {T : Set (Set X)} (hT : T.Nontrivial) (hcl : ∀ B ∈ T, IsClosed B)
    (hconv : ∀ B ∈ T, Convex ℝ B) (hint : ∀ B ∈ T, (interior B).Nonempty)
    (hcov : ⋃₀ T = Set.univ) (hdis : T.Pairwise Disjoint) : 𝔠 ≤ density X := by
  obtain ⟨A, hA, B, hB, hAB⟩ := hT
  obtain ⟨a, ha⟩ := (hint A hA).mono interior_subset
  obtain ⟨b, hb⟩ := (hint B hB).mono interior_subset
  have huniq : ∀ (P Q : T) (x : X), x ∈ P.1 → x ∈ Q.1 → P = Q := fun P Q x hP hQ ↦ by
    by_contra h
    exact Set.disjoint_left.1 (hdis P.2 Q.2 fun h' ↦ h (Subtype.ext h')) hP hQ
  have hT𝔠 : 𝔠 ≤ #T := by
    have := continuum_le_of_partition (fun P : T ↦ AffineMap.lineMap a b ⁻¹' P.1)
      (fun P ↦ (hcl _ P.2).preimage AffineMap.lineMap_continuous)
      (fun P ↦ ((hconv _ P.2).affine_preimage _).ordConnected)
      (fun P Q x hP hQ ↦ huniq P Q _ hP hQ)
      (fun x ↦ by
        obtain ⟨P, hP, h⟩ := mem_sUnion.1 (hcov ▸ mem_univ (AffineMap.lineMap a b x : X))
        exact ⟨⟨P, hP⟩, h⟩)
      (fun P h ↦ by
        have h0 : (0 : ℝ) ∈ AffineMap.lineMap a b ⁻¹' P.1 := h ▸ mem_univ _
        have h1 : (1 : ℝ) ∈ AffineMap.lineMap a b ⁻¹' P.1 := h ▸ mem_univ _
        rw [mem_preimage, AffineMap.lineMap_apply_zero] at h0
        rw [mem_preimage, AffineMap.lineMap_apply_one] at h1
        exact hAB (congrArg Subtype.val
          ((huniq ⟨A, hA⟩ P a ha h0).trans (huniq P ⟨B, hB⟩ b h1 hb))))
    simpa using this
  refine le_csInf ⟨_, Set.univ, dense_univ, rfl⟩ ?_
  rintro _ ⟨s, hs, rfl⟩
  have h : ∀ P : T, ∃ d : s, (d : X) ∈ P.1 := fun P ↦ by
    obtain ⟨d, hd, hds⟩ := hs.inter_open_nonempty _ isOpen_interior (hint _ P.2)
    exact ⟨⟨d, hds⟩, interior_subset hd⟩
  choose d hd using h
  exact hT𝔠.trans (mk_le_of_injective (f := d) fun P Q h ↦
    huniq P Q (d P) (hd P) (h ▸ hd Q))

/-- Two closed unit balls in a normed space are disjoint exactly when their centres have distance
greater than `2`. -/
theorem disjoint_unit_balls_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (c d : X) :
    Disjoint (closedBall c 1) (closedBall d 1) ↔ 2 < ‖c - d‖ := by
  rw [disjoint_closedBall_closedBall_iff zero_le_one zero_le_one, dist_eq_norm]
  norm_num

end RotundSmoothBallTilings
