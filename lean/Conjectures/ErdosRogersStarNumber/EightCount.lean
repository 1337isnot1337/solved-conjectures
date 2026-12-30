import Conjectures.ErdosRogersStarNumber.Eight
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Data.Int.Interval

/-!
# Counting contacts for the eight-dimensional blocks

The sites are vectors with blocks in the lattice or among the selected centers. The number of
contacts is bounded by a product of two-state transfer matrices.
-/

open Set Metric Topology Pointwise Filter

namespace ErdosRogersStarNumber

namespace Eight

/-- Vectors with quarter-integer coordinates. All sites have this form. -/
noncomputable def quarter (w : Pt) : V := WithLp.toLp 2 fun j => (w j : ℝ) / 4

@[simp] theorem quarter_apply (w : Pt) (j : Fin 8) : quarter w j = (w j : ℝ) / 4 := rfl

theorem toV_eq_quarter (u : Pt) : toV u = quarter (u + u) := by ext j; simp; ring

theorem quarter_sub (u v : Pt) : quarter (u - v) = quarter u - quarter v := by ext j; simp; ring

theorem center_eq_quarter (u f : Pt) :
    toV u + (1 / 2 : ℝ) • toV f = quarter (u + u + f) := by ext j; simp; ring

theorem finite_ball (R : ℝ) : (range quarter ∩ closedBall 0 R).Finite := by
  obtain ⟨n, hn⟩ := exists_nat_ge (4 * R)
  refine ((Set.Finite.pi' fun _ : Fin 8 => finite_Icc (-(n : ℤ)) n).image quarter).subset ?_
  rintro _ ⟨⟨u, rfl⟩, h⟩
  refine ⟨u, fun j => ?_, rfl⟩
  rw [mem_closedBall, dist_zero_right] at h
  have h1 := (PiLp.norm_apply_le (quarter u) j).trans h
  rw [quarter_apply, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4),
    div_le_iff₀ (by norm_num)] at h1
  have h2 : |(u j : ℝ)| ≤ n := by linarith
  rw [← Int.cast_abs] at h2
  exact abs_le.1 (by exact_mod_cast h2)

theorem A_subset : A ⊆ range quarter := by
  rintro _ ⟨u, -, rfl⟩; exact ⟨_, (toV_eq_quarter u).symm⟩

theorem Ctr_subset (s : Finset (Fin 135)) : Ctr s ⊆ range quarter := by
  rintro _ ⟨c, -, u, -, rfl⟩; exact ⟨_, (center_eq_quarter u _).symm⟩

/-- The lattice as a submodule. -/
def lattice : Submodule ℤ V where
  carrier := A
  zero_mem' := ⟨0, lat_zero, toV_zero⟩
  add_mem' := by
    rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    exact ⟨u + v, hu.add hv, toV_add u v⟩
  smul_mem' := by
    rintro n _ ⟨u, hu, rfl⟩
    refine ⟨n • u, ?_, by ext j; simp; ring⟩
    refine ⟨fun j => ?_, ?_⟩
    · have := hu.1 j
      simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub]
      exact Int.emod_eq_zero_of_dvd ((Int.dvd_of_emod_eq_zero this).mul_left n)
    · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      exact Int.emod_eq_zero_of_dvd ((Int.dvd_of_emod_eq_zero hu.2).mul_left n)

theorem mem_lattice {x : V} : x ∈ lattice ↔ x ∈ A := Iff.rfl

instance : DiscreteTopology lattice := by
  let b : Module.Basis (Fin 8) ℝ V :=
    (EuclideanSpace.basisFun (Fin 8) ℝ).toBasis.isUnitSMul (w := fun _ => (1 / 2 : ℝ))
      fun _ => isUnit_iff_ne_zero.2 (by norm_num)
  have h : (lattice : Set V) ⊆ Submodule.span ℤ (range b) := by
    rintro _ ⟨u, -, rfl⟩
    have h1 : toV u = ∑ k, u k • b k := by
      ext j
      simp [b, Module.Basis.isUnitSMul_apply, Finset.sum_apply, Pi.single_apply, div_eq_inv_mul, mul_comm]
    rw [h1]
    exact sum_mem fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  exact DiscreteTopology.of_subset
    (inferInstanceAs (DiscreteTopology (Submodule.span ℤ (range b)))) h

instance : IsZLattice ℝ lattice where
  span_top := by
    rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
    intro x hx
    exact eq_zero_of_frame 0 fun k =>
      (Submodule.mem_orthogonal _ _).1 hx _ (Submodule.subset_span ⟨_, fr_lat 0 k, rfl⟩)

/-- A basis of the lattice. -/
noncomputable def basis : Module.Basis (Module.Free.ChooseBasisIndex ℤ lattice) ℝ V :=
  (Module.Free.chooseBasis ℤ lattice).ofZLatticeBasis ℝ lattice

theorem basis_span : Submodule.span ℤ (range basis) = lattice :=
  Module.Basis.ofZLatticeBasis_span _ _ _

theorem basis_mem (k) : basis k ∈ A := by
  have h : basis k ∈ Submodule.span ℤ (range basis) := Submodule.subset_span ⟨k, rfl⟩
  rwa [basis_span] at h

theorem A_add {x v : V} (hv : v ∈ A) : x + v ∈ A ↔ x ∈ A :=
  Submodule.add_mem_iff_left lattice hv

theorem Ctr_add {s : Finset (Fin 135)} {x v : V} (hv : v ∈ A) : x + v ∈ Ctr s ↔ x ∈ Ctr s := by
  obtain ⟨v, hv, rfl⟩ := hv
  constructor
  · rintro ⟨c, hc, u, hu, h⟩
    refine ⟨c, hc, u - v, hu.sub hv, ?_⟩
    rw [toV_sub, sub_add_eq_add_sub, h, add_sub_cancel_right]
  · rintro ⟨c, hc, u, hu, rfl⟩
    refine ⟨c, hc, u + v, hu.add hv, ?_⟩
    rw [toV_add]; abel

theorem Ctr_neg {s : Finset (Fin 135)} {x : V} (h : x ∈ Ctr s) : -x ∈ Ctr s := by
  obtain ⟨c, hc, u, hu, rfl⟩ := h
  refine ⟨c, hc, -u - fr c 0, hu.neg.sub (fr_lat c 0), ?_⟩
  rw [toV_sub, toV_neg]; module

/-- Coefficients for which no nonzero rational vector is a zero of the linear form. -/
theorem exists_coef (r : ℕ) : ∃ c : Fin r × Fin 8 → ℝ, LinearIndependent ℚ c := by
  have h : Cardinal.lift.{0} (Cardinal.mk (Fin r × Fin 8)) ≤ Module.rank ℚ ℝ := by
    rw [Real.rank_rat_real, Cardinal.lift_uzero]
    exact (Cardinal.lt_aleph0_of_finite _).le.trans Cardinal.aleph0_le_continuum
  rw [Cardinal.lift_uzero, le_rank_iff_exists_linearIndependent] at h
  obtain ⟨s, hs, hi⟩ := h
  obtain ⟨e⟩ := Cardinal.eq.1 hs
  exact ⟨fun x => (e.symm x : ℝ), hi.comp _ e.symm.injective⟩

section Data

variable {r : ℕ} (sel : Fin r → Finset (Fin 135)) (co : Fin r × Fin 8 → ℝ)

/-- The linear form on block `i`. -/
noncomputable def form (i : Fin r) : V →ₗ[ℝ] ℝ where
  toFun x := ∑ j, co (i, j) * x j
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

variable {co} in
theorem form_eq_zero (hco : LinearIndependent ℚ co) {y : Fin r → V}
    (hy : ∀ i, y i ∈ range quarter) (h : ∑ i, form co i (y i) = 0) : y = 0 := by
  choose w hw using hy
  have h1 : ∑ x : Fin r × Fin 8, (fun x : Fin r × Fin 8 => (w x.1 x.2 : ℚ) / 4) x • co x = 0 := by
    rw [Fintype.sum_prod_type, ← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hw]
    change _ = ∑ j, co (i, j) * quarter (w i) j
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Rat.smul_def, quarter_apply]; push_cast; ring
  have h2 := Fintype.linearIndependent_iff.1 hco _ h1
  funext i
  rw [← hw]
  ext j
  have h3 := h2 (i, j)
  have h4 : (w i j : ℚ) = 0 := by linarith
  have h5 : w i j = 0 := by exact_mod_cast h4
  simp [h5]

open Classical in
/-- The type of a block: whether it is a selected center. -/
noncomputable def isCtr (s : Finset (Fin 135)) (x : V) : Bool := decide (x ∈ Ctr s)

theorem isCtr_true {s : Finset (Fin 135)} {x : V} : isCtr s x = true ↔ x ∈ Ctr s := by
  unfold isCtr
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

theorem isCtr_false {s : Finset (Fin 135)} {x : V} : isCtr s x = false ↔ x ∉ Ctr s := by
  rw [← isCtr_true, Bool.not_eq_true]

theorem isCtr_of_mem_A {s : Finset (Fin 135)} {x : V} (h : x ∈ A) : isCtr s x = false :=
  isCtr_false.2 fun h' => disjoint s h h'

/-- The data of the construction with selected classes `sel i` in block `i`. -/
noncomputable def data : BlockData V r (Module.Free.ChooseBasisIndex ℤ lattice) where
  S := fun i => A ∪ Ctr (sel i)
  p := fun i => isCtr (sel i)
  b := basis
  c₀ := 1
  c₁ := -1
  L := form co
  nonempty := fun _ => ⟨toV 0, Or.inl ⟨0, lat_zero, rfl⟩⟩
  periodic := fun i k x => by
    rw [mem_union, mem_union, A_add (basis_mem k), Ctr_add (basis_mem k)]
  p_periodic := fun i k x => by
    rw [Bool.eq_iff_iff, isCtr_true, isCtr_true, Ctr_add (basis_mem k)]
  finite := fun i R =>
    (finite_ball R).subset (inter_subset_inter_left _ (union_subset A_subset (Ctr_subset _)))
  strict := by
    intro i s hs t ht hst
    have h : 0 < ‖t - s‖ ^ 2 := by
      have := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hst))
      positivity
    rcases hs with hs | hs <;> rcases ht with ht | ht
    · simp only [isCtr_of_mem_A hs, isCtr_of_mem_A ht, Bool.false_eq_true, ite_false]
      exact ⟨by linarith, fun h0 => by linarith⟩
    · simp only [isCtr_of_mem_A hs, isCtr_true.2 ht, Bool.false_eq_true, ite_false, ite_true]
      exact ⟨by linarith, fun h0 => by linarith⟩
    · have h1 := one_le_dist ht hs
      simp only [isCtr_of_mem_A ht, isCtr_true.2 hs, Bool.false_eq_true, ite_false, ite_true]
      exact ⟨by linarith, fun h0 => by norm_num⟩
    · simp only [isCtr_true.2 hs, isCtr_true.2 ht, ite_true]
      exact ⟨by linarith, fun h0 => by linarith⟩

variable {sel co} {u v : BlockData.Sp V r}

theorem ty_A {i : Fin r} {x : V} (h : x ∈ A) : (data sel co).ty i x = 0 := by
  have : (data sel co).p i x = false := isCtr_of_mem_A h
  rw [BlockData.ty, this]; rfl

theorem ty_Ctr {i : Fin r} {x : V} (h : x ∈ Ctr (sel i)) : (data sel co).ty i x = 1 := by
  have : (data sel co).p i x = true := isCtr_true.2 h
  rw [BlockData.ty, this]; rfl

/-- At a point where a site with a center block is minimal, that block is the center. -/
theorem center_minimal {x : BlockData.Sp V r} (hu : u ∈ (data sel co).family.Z)
    (h : ∀ w ∈ (data sel co).family.Z,
      ‖u - x‖ ^ 2 + (data sel co).family.a u ≤ ‖w - x‖ ^ 2 + (data sel co).family.a w)
    {i : Fin r} (hi : u i ∈ Ctr (sel i)) : x i = u i := by
  have h1 : ∀ a ∈ A, ‖u i - x i‖ ^ 2 + 1 ≤ ‖a - x i‖ ^ 2 := by
    intro a ha
    have h2 := BlockData.block_minimal hu h i (Or.inl ha)
    rw [ty_A ha, ty_Ctr hi] at h2
    simpa [data] using h2
  obtain ⟨c, -, w, hw, he⟩ := hi
  rw [← he] at h1 ⊢
  exact eq_center hw h1

/-- A center block that stays a center is fixed. -/
theorem center_fixed (hu : u ∈ (data sel co).family.Z) (hv : v ∈ (data sel co).family.Z)
    (h : ∃ᶠ δ in 𝓝[>] (0 : ℝ), (data sel co).family.Meet δ u v) {i : Fin r}
    (hi : u i ∈ Ctr (sel i)) (hi' : v i ∈ Ctr (sel i)) : u i = v i := by
  obtain ⟨x, h1, h2⟩ := (data sel co).family.meet_zero hu h
  rw [← center_minimal hu h1 hi, ← center_minimal hv h2 hi']

/-- A block changing from a center to the lattice moves to a neighbour. -/
theorem center_step (hu : u ∈ (data sel co).family.Z) (hv : v ∈ (data sel co).family.Z)
    (h : ∃ᶠ δ in 𝓝[>] (0 : ℝ), (data sel co).family.Meet δ u v) {i : Fin r} {c : Fin 135}
    (hc : c ∈ sel i) {w : Pt} (hw : Lat w) (hi : toV w + (1 / 2 : ℝ) • toV (fr c 0) = u i)
    (hi' : v i ∈ A) : v i - u i ∈ steps c := by
  obtain ⟨x, h1, h2⟩ := (data sel co).family.meet_zero hu h
  have hi0 : u i ∈ Ctr (sel i) := ⟨c, hc, w, hw, hi⟩
  have hx := center_minimal hu h1 hi0
  have h3 := BlockData.block_minimal hv h2 i (hu i)
  rw [ty_A hi', ty_Ctr hi0, hx] at h3
  simp only [data, sub_self] at h3
  norm_num at h3
  obtain ⟨a, ha, ha'⟩ := hi'
  rw [← ha', ← hi] at h3 ⊢
  exact mem_steps hw ha (by nlinarith [norm_nonneg (toV a - (toV w + (1 / 2 : ℝ) • toV (fr c 0)))])

theorem norm_pair (x y : V) : ‖x‖ ^ 2 + ‖y‖ ^ 2 = (‖x + y‖ ^ 2 + ‖y - x‖ ^ 2) / 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real, real_inner_comm]; ring

/-- The differences of a lattice block that stays in the lattice. -/
theorem lattice_keep (hu : u ∈ (data sel co).family.Z) (hv : v ∈ (data sel co).family.Z)
    (h : ∃ᶠ δ in 𝓝[>] (0 : ℝ), (data sel co).family.Meet δ u v) {i : Fin r}
    (hi : u i ∈ A) (hi' : v i ∈ A) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (h0 : 0 ≤ σ * (data sel co).lin (v - u)) :
    v i - u i ∈ Keep (sel i) fun x => σ * form co i x := by
  obtain ⟨a, ha, ha'⟩ := hi
  obtain ⟨b, hb, hb'⟩ := hi'
  have hiA : u i ∈ A := ⟨a, ha, ha'⟩
  have hiA' : v i ∈ A := ⟨b, hb, hb'⟩
  refine ⟨b - a, by rw [toV_sub, ha', hb'], hb.sub ha, fun c hc hcl => ?_, fun e he hed => ?_⟩
  · obtain ⟨w, hw, hw'⟩ := cong_of_cl (hb.sub ha) (fr_lat c 0) hcl
    have hm : toV (a + w) + (1 / 2 : ℝ) • toV (fr c 0) ∈ Ctr (sel i) :=
      ⟨c, hc, a + w, ha.add hw, rfl⟩
    have hbe : b = a + (fr c 0 + (w + w)) := by rw [← hw']; abel
    have hsum : toV (a + w) + (1 / 2 : ℝ) • toV (fr c 0) +
        (toV (a + w) + (1 / 2 : ℝ) • toV (fr c 0)) = u i + v i := by
      rw [← ha', ← hb', hbe]; simp only [toV_add]; module
    obtain ⟨h1, h2⟩ := BlockData.replace_block hu hv h i (Or.inr hm) (Or.inr hm) hsum
    rw [norm_pair, norm_pair (u i), hsum, sub_self, norm_zero, ty_Ctr hm, ty_A hiA, ty_A hiA',
      ← ha', ← hb', ← toV_sub, norm_toV] at h1 h2
    have h3 : (16 : ℝ) ≤ nsq (b - a) := by
      exact_mod_cast sixteen_le (fr_lat c 0) (fr_nsq c 0) ⟨w, hw, hw'⟩
    simp only [data] at h1 h2
    push_cast at h1 h2
    have h4 := h2 (by linarith)
    linarith
  · obtain ⟨w, hw, rfl⟩ := hed
    have hs : toV (a - w) ∈ A := ⟨_, ha.sub hw, rfl⟩
    have ht : toV (b + w) ∈ A := ⟨_, hb.add hw, rfl⟩
    have hsum : toV (a - w) + toV (b + w) = u i + v i := by
      rw [← ha', ← hb', toV_sub, toV_add]; abel
    have hdiff : toV (b + w) - toV (a - w) = toV (b - a + (w + w)) := by
      rw [← toV_sub]; congr 1; abel
    obtain ⟨h1, -⟩ := BlockData.replace_block hu hv h i (Or.inl hs) (Or.inl ht) hsum
    have hn : ‖toV (a - w)‖ ^ 2 + ‖toV (b + w)‖ ^ 2 - (‖u i‖ ^ 2 + ‖v i‖ ^ 2) =
        ((nsq (b - a + (w + w)) : ℝ) - nsq (b - a)) / 8 := by
      rw [norm_pair, norm_pair (u i), hsum, hdiff, ← ha', ← hb', ← toV_sub, norm_toV, norm_toV]
      ring
    constructor
    · rw [hn, ty_A hs, ty_A ht, ty_A hiA, ty_A hiA'] at h1
      simp only [data] at h1
      push_cast at h1
      have : (nsq (b - a) : ℝ) ≤ nsq (b - a + (w + w)) := by linarith
      exact_mod_cast this
    · intro heq
      have h2 := BlockData.replace_sign hu hv h i (Or.inl hs) (Or.inl ht) hsum
        ((isCtr_of_mem_A hs).trans (isCtr_of_mem_A hiA).symm)
        ((isCtr_of_mem_A ht).trans (isCtr_of_mem_A hiA').symm)
        (by rw [← sub_eq_zero, hn, heq]; simp) hσ h0
      rw [hdiff, ← ha', ← hb', ← toV_sub] at h2
      exact h2

/-- The class of a center, and an arbitrary value elsewhere. -/
theorem exists_class (sel : Fin r → Finset (Fin 135)) (u : BlockData.Sp V r) : ∃ c : Fin r → Fin 135, ∀ i,
    u i ∈ Ctr (sel i) → c i ∈ sel i ∧
      ∃ w, Lat w ∧ toV w + (1 / 2 : ℝ) • toV (fr (c i) 0) = u i := by
  have : ∀ i, ∃ c : Fin 135, u i ∈ Ctr (sel i) → c ∈ sel i ∧
      ∃ w, Lat w ∧ toV w + (1 / 2 : ℝ) • toV (fr c 0) = u i := by
    intro i
    by_cases h : u i ∈ Ctr (sel i)
    · obtain ⟨c, hc, w, hw, h'⟩ := h
      exact ⟨c, fun _ => ⟨hc, w, hw, h'⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose c hc using this
  exact ⟨c, hc⟩

theorem mem_A_of_not {i : Fin r} (hu : u ∈ (data sel co).family.Z)
    (h : isCtr (sel i) (u i) = false) : u i ∈ A :=
  (hu i).resolve_right (isCtr_false.1 h)

theorem changeSum_ne_zero (hco : LinearIndependent ℚ co) (hu : u ∈ (data sel co).family.Z)
    (hv : v ∈ (data sel co).family.Z) {i : Fin r}
    (hi : (isCtr (sel i) (u i) != isCtr (sel i) (v i)) = true) :
    (data sel co).changeSum u v ≠ 0 := by
  have hq : ∀ {z : BlockData.Sp V r}, z ∈ (data sel co).family.Z → ∀ k, z k ∈ range quarter :=
    fun hz k => (union_subset A_subset (Ctr_subset _)) (hz k)
  intro h0
  let y : Fin r → V := fun k =>
    if isCtr (sel k) (u k) != isCtr (sel k) (v k) then v k - u k else 0
  have h1 : ∑ k, form co k (y k) = 0 := by
    rw [← h0]
    refine Finset.sum_congr rfl fun k _ => ?_
    change form co k (if _ then _ else _) = if (isCtr (sel k) (u k) != isCtr (sel k) (v k)) = true
      then form co k (v k - u k) else 0
    split_ifs
    · rfl
    · exact map_zero _
  have h2 := form_eq_zero hco (y := y) (fun k => by
    obtain ⟨a, ha⟩ := hq hu k
    obtain ⟨b, hb⟩ := hq hv k
    by_cases hk : (isCtr (sel k) (u k) != isCtr (sel k) (v k)) = true
    · exact ⟨b - a, by simp only [y, hk, ite_true]; rw [quarter_sub, ha, hb]⟩
    · refine ⟨0, ?_⟩
      simp only [y, hk]
      ext j; simp) h1
  have h3 := congrFun h2 i
  simp only [y, hi, ite_true, Pi.zero_apply, sub_eq_zero] at h3
  rw [h3] at hi
  simp at hi

/-- **The two-state bound** for the number of possible contacts of the cell of `u`. -/
theorem count (hco : LinearIndependent ℚ co) (hu : u ∈ (data sel co).family.Z) :
    {v ∈ (data sel co).family.Z |
        ∃ᶠ δ in 𝓝[>] (0 : ℝ), (data sel co).family.Meet δ u v}.encard + 1 ≤
      pathTotal r (fun i => isCtr (sel i) (u i))
        (fun i => if isCtr (sel i) (u i) then 1 else 256 - (sel i).card)
        fun i => if isCtr (sel i) (u i) then 16 else 16 * (sel i).card := by
  classical
  set D := {v ∈ (data sel co).family.Z |
    ∃ᶠ δ in 𝓝[>] (0 : ℝ), (data sel co).family.Meet δ u v}
  obtain ⟨cu, hcu⟩ := exists_class sel u
  let f : BlockData.Sp V r → Fin r → V := fun v i => v i - u i
  have hfa : ∀ v i, u i + f v i = v i := fun v i => add_sub_cancel _ _
  have hinj : Function.Injective f := by
    intro v w h
    ext i : 1
    have := congrFun h i
    simpa [f] using this
  let sgn : (Fin r → V) → Bool := fun d => decide (0 ≤ ∑ i, form co i (d i))
  let σ : Bool → ℝ := fun s => if s then 1 else -1
  have hσ : ∀ s, σ s = 1 ∨ σ s = -1 := fun s => by cases s <;> simp [σ]
  have hl : ∀ v, ∑ i, form co i (f v i) = (data sel co).lin (v - u) := fun v => rfl
  have hs : ∀ v, 0 ≤ σ (sgn (f v)) * (data sel co).lin (v - u) := by
    intro v
    simp only [sgn, hl]
    set y := (data sel co).lin (v - u)
    by_cases h0 : 0 ≤ y
    · rw [decide_eq_true h0]; simpa [σ] using h0
    · rw [decide_eq_false h0]
      simp only [σ, Bool.false_eq_true, ite_false]
      linarith [not_le.1 h0]
  have hsc : ∀ v ∈ D, (∃ i, (isCtr (sel i) (u i) != isCtr (sel i) (v i)) = true) →
      sgn (f v) = decide (0 ≤ (data sel co).changeSum u v) := by
    rintro v ⟨hv, hm⟩ ⟨i, hi⟩
    have h1 := changeSum_ne_zero hco hu hv hi
    have h2 := BlockData.changeSum_nonneg hu hv hm (hσ _) (hs v)
    cases h3 : sgn (f v) with
    | true =>
      rw [h3] at h2
      simp only [σ, ite_true, one_mul] at h2
      exact (decide_eq_true h2).symm
    | false =>
      rw [h3] at h2
      simp only [σ, Bool.false_eq_true, ite_false] at h2
      refine (decide_eq_false fun h4 => h1 ?_).symm
      linarith
  have hdesc : Described (f '' D) (fun i => isCtr (sel i) (u i))
      (fun i x => isCtr (sel i) (u i) != isCtr (sel i) (u i + x))
      (fun s i => if isCtr (sel i) (u i) then {0} else Keep (sel i) fun x => σ s * form co i x)
      (fun i => if isCtr (sel i) (u i) then (steps (cu i) : Set V) else
        ((sel i).biUnion steps : Finset V)) sgn := by
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨v, ⟨hv, hm⟩, rfl⟩
      simp only [hfa]
      exact BlockData.alternates hu hv hm
    · rintro _ ⟨v, ⟨hv, hm⟩, rfl⟩ i hi
      simp only [hfa, bne_eq_false_iff_eq] at hi
      cases ho : isCtr (sel i) (u i) with
      | true =>
        rw [ho] at hi
        have := center_fixed hu hv hm (isCtr_true.1 ho) (isCtr_true.1 hi.symm)
        simp [f, this]
      | false =>
        rw [ho] at hi
        simp only [Bool.false_eq_true, ite_false]
        exact lattice_keep hu hv hm (mem_A_of_not hu ho) (mem_A_of_not hv hi.symm) (hσ _) (hs v)
    · rintro _ ⟨v, ⟨hv, hm⟩, rfl⟩ i hi
      simp only [hfa, bne_iff_ne, ne_eq] at hi
      cases ho : isCtr (sel i) (u i) with
      | true =>
        rw [ho] at hi
        obtain ⟨hc, w, hw, hw'⟩ := hcu i (isCtr_true.1 ho)
        simp only [ite_true]
        exact center_step hu hv hm hc hw hw' (mem_A_of_not hv (by simpa using Ne.symm hi))
      | false =>
        rw [ho] at hi
        have hvi : v i ∈ Ctr (sel i) := isCtr_true.1 (by simpa using Ne.symm hi)
        have hm' : ∃ᶠ δ in 𝓝[>] (0 : ℝ), (data sel co).family.Meet δ v u := hm.mono fun δ h => by
          rw [CostFamily.Meet, inter_comm]; exact h
        obtain ⟨c, hc, w, hw, hw'⟩ := hvi
        have := neg_mem_steps (center_step hv hu hm' hc hw hw' (mem_A_of_not hu ho))
        rw [neg_sub] at this
        simp only [Bool.false_eq_true, ite_false]
        exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨c, hc, this⟩)
  rw [← hinj.encard_image]
  refine encard_add_one_le hdesc (fun s i => ?_) (fun i => ?_) ?_ (z := 0) (fun i => by simp)
    (fun i => ?_) (by simp [sgn])
  · split_ifs
    · simp
    · refine encard_Keep _ fun d e hde => ?_
      have h1 : form co i (toV (d - e)) = 0 := by
        rw [toV_sub, map_sub, sub_eq_zero]
        rcases hσ s with h | h <;> rw [h] at hde <;> linarith
      have h2 := form_eq_zero hco (y := Pi.single i (toV (d - e))) (fun k => by
        rcases eq_or_ne k i with rfl | hk
        · rw [Pi.single_eq_same]; exact ⟨_, (toV_eq_quarter _).symm⟩
        · rw [Pi.single_eq_of_ne hk]; exact ⟨0, by ext j; simp⟩) (by
        rw [Finset.sum_eq_single i (fun k _ hk => by rw [Pi.single_eq_of_ne hk, map_zero])
          (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same, h1])
      have h3 := congrFun h2 i
      rw [Pi.single_eq_same, Pi.zero_apply, ← toV_zero] at h3
      exact sub_eq_zero.1 (toV_injective h3)
  · split_ifs
    · rw [encard_coe_eq_coe_finsetCard]
      exact_mod_cast card_steps _
    · rw [encard_coe_eq_coe_finsetCard, Nat.cast_le, mul_comm]
      exact Finset.card_biUnion_le_card_mul _ _ _ fun c _ => card_steps c
  · rintro _ ⟨v, hv, rfl⟩ _ ⟨v', hv', rfl⟩ hex hch heq
    simp only [hfa] at hex hch heq
    rw [hsc v hv hex, hsc v' hv' (by obtain ⟨i, hi⟩ := hex; exact ⟨i, hch i ▸ hi⟩)]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    change (if (isCtr (sel i) (u i) != isCtr (sel i) (v i)) = true then
      form co i (f v i) else 0) = if (isCtr (sel i) (u i) != isCtr (sel i) (v' i)) = true then
      form co i (f v' i) else 0
    rw [← hch i]
    split_ifs with h
    · rw [heq i h]
    · rfl
  · split_ifs
    · simp
    · exact zero_mem_Keep _

end Data

end Eight

end ErdosRogersStarNumber
