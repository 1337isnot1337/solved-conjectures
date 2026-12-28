import Conjectures.RotundSmoothBallTilings.Renorm
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.SetTheory.Cardinal.Finsupp
import Mathlib.Analysis.Real.Cardinality

/-!
# One step of the construction

All norms of the construction live on one vector space `V Y = Y × (Idx Y →₀ ℝ)`, where
`Idx Y = ℕ × (Y × ℝ)`. The first component of an index is its level, and `P n` deletes all
coordinates of level at least `n`. A `Stage n` consists of a norm on `V Y` and a set `J` of active
indices of level less than `n` with the properties (a)–(e) of the written proof that the induction
needs. An index `i` carries the point `pt i`, which is read off from the second component of `i`
through a bijection of `Y × ℝ` with `V Y`, and the centre `ctr i = pt i + e i`.
-/

open Set Filter Topology Cardinal
open scoped ENNReal

namespace RotundSmoothBallTilings

universe u

/-- Indices of the new directions: a level and a label. -/
abbrev Idx (Y : Type u) : Type u := ℕ × (Y × ℝ)

variable (Y : Type u) [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The vector space that carries all norms of the construction. -/
def V : Type u := Y × (Idx Y →₀ ℝ)

noncomputable instance : AddCommGroup (V Y) := inferInstanceAs (AddCommGroup (Y × (Idx Y →₀ ℝ)))
noncomputable instance : Module ℝ (V Y) := inferInstanceAs (Module ℝ (Y × (Idx Y →₀ ℝ)))

variable {Y}

namespace V

/-- The component in `Y`. -/
noncomputable def body : V Y →ₗ[ℝ] Y := LinearMap.fst ℝ Y (Idx Y →₀ ℝ)

/-- The finitely supported family of new coordinates. -/
noncomputable def tail : V Y →ₗ[ℝ] (Idx Y →₀ ℝ) := LinearMap.snd ℝ Y (Idx Y →₀ ℝ)

/-- The coordinate at the index `i`. -/
noncomputable def coord (i : Idx Y) : V Y →ₗ[ℝ] ℝ := Finsupp.lapply i ∘ₗ tail

/-- The copy of `Y`. -/
noncomputable def emb : Y →ₗ[ℝ] V Y := LinearMap.inl ℝ Y (Idx Y →₀ ℝ)

/-- The new direction with index `i`. -/
noncomputable def e (i : Idx Y) : V Y := ((0 : Y), Finsupp.single i (1 : ℝ))

lemma ext' {z w : V Y} (h1 : body z = body w) (h2 : ∀ i, coord i z = coord i w) : z = w :=
  Prod.ext h1 (Finsupp.ext h2)

lemma tail_apply (z : V Y) (i : Idx Y) : tail z i = coord i z := rfl

@[simp] lemma body_e (i : Idx Y) : body (e i) = 0 := rfl
@[simp] lemma body_emb (y : Y) : body (emb y) = y := rfl
@[simp] lemma tail_emb (y : Y) : tail (emb y) = 0 := rfl
@[simp] lemma coord_emb (i : Idx Y) (y : Y) : coord i (emb y) = 0 := rfl
@[simp] lemma tail_e (i : Idx Y) : tail (e i) = Finsupp.single i 1 := rfl
@[simp] lemma coord_e_self (i : Idx Y) : coord i (e i) = 1 := by simp [coord]
lemma coord_e_ne {i k : Idx Y} (h : k ≠ i) : coord k (e i) = 0 := by simp [coord, h.symm]

/-- The projection that deletes all coordinates of level at least `n`. -/
noncomputable def P (n : ℕ) : V Y →ₗ[ℝ] V Y where
  toFun z := (body z, (tail z).filter fun i ↦ i.1 < n)
  map_add' z w := by
    rw [map_add, map_add, Finsupp.filter_add]; rfl
  map_smul' r z := by
    rw [map_smul, map_smul, Finsupp.filter_smul]; rfl

@[simp] lemma body_P (n : ℕ) (z : V Y) : body (P n z) = body z := rfl

lemma coord_P (n : ℕ) (i : Idx Y) (z : V Y) :
    coord i (P n z) = if i.1 < n then coord i z else 0 :=
  Finsupp.filter_apply (fun i : Idx Y ↦ i.1 < n) (tail z) i

lemma P_P (m n : ℕ) (z : V Y) : P m (P n z) = P (min m n) z := by
  refine ext' rfl fun i ↦ ?_
  simp only [coord_P, lt_min_iff]
  split_ifs <;> simp_all

lemma P_eq_iff {n : ℕ} {z : V Y} : P n z = z ↔ ∀ i : Idx Y, n ≤ i.1 → coord i z = 0 := by
  constructor
  · intro h i hi
    rw [← h, coord_P, ite_eq_right (not_lt.2 hi)]
  · intro h
    refine ext' rfl fun i ↦ ?_
    rw [coord_P]
    split_ifs with hi
    · rfl
    · exact (h i (not_lt.1 hi)).symm

lemma P_mono {m n : ℕ} (hmn : m ≤ n) {z : V Y} (h : P m z = z) : P n z = z :=
  P_eq_iff.2 fun i hi ↦ P_eq_iff.1 h i (hmn.trans hi)

lemma P_e {n : ℕ} {i : Idx Y} (h : i.1 < n) : P n (e i) = e i :=
  P_eq_iff.2 fun k hk ↦ coord_e_ne fun hki ↦ by subst hki; omega

lemma P_e_zero {n : ℕ} {i : Idx Y} (h : n ≤ i.1) : P n (e i) = 0 := by
  refine ext' (by simp) fun k ↦ ?_
  rw [coord_P, map_zero]
  split_ifs with hk
  · exact coord_e_ne fun hki ↦ by subst hki; omega
  · rfl

end V

open V

/-! ### The bijection between labels and points -/

omit [NormedSpace ℝ Y] in
lemma mk_label : #(Y × ℝ) = #(V Y) := by
  have h1 : #(Idx Y) = #(Y × ℝ) := by
    rw [Cardinal.mk_prod, Cardinal.mk_nat, lift_aleph0, lift_id'.{0, u}]
    exact aleph0_mul_eq (aleph0_le_mk _)
  have h2 : #(Idx Y →₀ ℝ) = #(Y × ℝ) := by
    rw [mk_finsupp_lift_of_infinite, h1]
    simp only [mk_prod, lift_uzero, mk_real, lift_continuum]
    exact max_eq_left (le_mul_left (mk_ne_zero Y))
  change _ = #(Y × (Idx Y →₀ ℝ))
  rw [mk_prod Y (Idx Y →₀ ℝ), h2, lift_id, lift_id]
  refine (mul_eq_right (aleph0_le_mk _) ?_ (mk_ne_zero Y)).symm
  exact mk_le_of_injective (f := fun y : Y ↦ (y, (0 : ℝ))) fun a b h ↦ (Prod.ext_iff.1 h).1

/-- A bijection between labels and points. -/
noncomputable def label : Y × ℝ ≃ V Y := Classical.choice (Cardinal.eq.1 mk_label)

/-- The point `x_i` that is covered by the ball with index `i`. -/
noncomputable def pt (i : Idx Y) : V Y := label i.2

/-- The centre `d_i = x_i + e_i`. -/
noncomputable def ctr (i : Idx Y) : V Y := pt i + e i

/-! ### The Euclidean combination of the norm of `Y` with the new coordinates -/

/-- The Hilbert space of square summable families. -/
abbrev L2 (Y : Type u) : Type u := lp (fun _ : Idx Y ↦ ℝ) 2

/-- The isometric model of finitely supported families in `ℓ²`. -/
noncomputable def toL2 : (Idx Y →₀ ℝ) →ₗ[ℝ] L2 Y :=
  Finsupp.linearCombination ℝ
    (HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ (L2 Y)))

omit [NormedAddCommGroup Y] [NormedSpace ℝ Y] in
lemma norm_toL2_sq (s : Idx Y →₀ ℝ) : ‖toL2 s‖ ^ 2 = ∑ i ∈ s.support, s i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, toL2,
    (HilbertBasis.orthonormal _).inner_finsupp_eq_sum_left, Finsupp.sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [sq]

section Comb

variable {E F H : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The Euclidean combination `z ↦ √(p (A z) ^ 2 + ‖T z‖ ^ 2)`. -/
noncomputable def comb (p : Seminorm ℝ F) (A : E →ₗ[ℝ] F) (T : E →ₗ[ℝ] H) : Seminorm ℝ E :=
  Seminorm.of (fun z ↦ √(p (A z) ^ 2 + ‖T z‖ ^ 2))
    (fun x y ↦ by
      have h : ∀ (a : ℝ) (u : H), √(a ^ 2 + ‖u‖ ^ 2) = ‖WithLp.toLp 2 (a, u)‖ := fun a u ↦ by
        rw [WithLp.prod_norm_eq_of_L2]; simp
      calc √(p (A (x + y)) ^ 2 + ‖T (x + y)‖ ^ 2)
          ≤ √((p (A x) + p (A y)) ^ 2 + ‖T x + T y‖ ^ 2) := by
            rw [map_add A, map_add T]
            exact Real.sqrt_le_sqrt (add_le_add_left
              (pow_le_pow_left₀ (apply_nonneg _ _) (map_add_le_add p _ _) 2) _)
        _ = ‖WithLp.toLp 2 (p (A x), T x) + WithLp.toLp 2 (p (A y), T y)‖ := h _ _
        _ ≤ _ := by rw [h, h]; exact norm_add_le _ _)
    (fun r z ↦ by
      rw [map_smul A, map_smul T, map_smul_eq_mul, norm_smul, mul_pow, mul_pow, ← mul_add,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg r)])

lemma comb_sq (p : Seminorm ℝ F) (A : E →ₗ[ℝ] F) (T : E →ₗ[ℝ] H) (z : E) :
    comb p A T z ^ 2 = p (A z) ^ 2 + ‖T z‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- The Euclidean combination of a rotund norm with an inner product norm is rotund. -/
lemma comb_rot {p : Seminorm ℝ F} {A : E →ₗ[ℝ] F} {T : E →ₗ[ℝ] H} (hp : RotN p)
    (h0 : ∀ z, p z = 0 → z = 0) (hinj : ∀ x y, A x = A y → T x = T y → x = y) :
    RotN (comb p A T) := by
  intro x y hx hy hm
  have hm2 : comb p A T ((1 / 2 : ℝ) • (x + y)) ^ 2 = 1 := by rw [hm]; norm_num
  have hx2 : comb p A T x ^ 2 = 1 := by rw [hx]; norm_num
  have hy2 : comb p A T y ^ 2 = 1 := by rw [hy]; norm_num
  rw [comb_sq] at hm2 hx2 hy2
  simp only [map_smul, map_add] at hm2
  have hpar := parallelogram_law_with_norm ℝ (T x) (T y)
  have hT : ‖(1 / 2 : ℝ) • (T x + T y)‖ ^ 2 =
      (‖T x‖ ^ 2 + ‖T y‖ ^ 2) / 2 - ‖T x - T y‖ ^ 2 / 4 := by
    rw [norm_smul, mul_pow]; norm_num; linarith
  have hB : p ((1 / 2 : ℝ) • (A x + A y)) ^ 2 ≤ (p (A x) ^ 2 + p (A y) ^ 2) / 2 := by
    have := (convexOn_sq p).2 (mem_univ (A x)) (mem_univ (A y))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [← smul_add] at this
    simp only [smul_eq_mul] at this
    linarith
  have h1 : A x = A y := by
    by_contra h
    have := sq_midpoint_lt hp h0 h
    nlinarith [sq_nonneg ‖T x - T y‖]
  refine hinj x y h1 ?_
  rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff]
  nlinarith [sq_nonneg ‖T x - T y‖]

/-- The Euclidean combination of a smooth norm with an inner product norm is smooth. -/
lemma comb_smooth {p : Seminorm ℝ F} {A : E →ₗ[ℝ] F} {T : E →ₗ[ℝ] H} (hp : SmN p) :
    SmN (comb p A T) := by
  intro z w hz
  obtain ⟨l, hl⟩ := exists_hasDerivAt_sq hp (A z) (A w)
  have h1 : HasDerivAt (fun t : ℝ ↦ T z + t • T w) (T w) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (T w)).const_add (T z)
  have h2 := hl.add h1.norm_sq
  have h3 := h2.congr_of_eventuallyEq (f₁ := fun t : ℝ ↦ comb p A T (z + t • w) ^ 2) (by
    refine .of_forall fun t ↦ ?_
    simp only [comb_sq, map_add, map_smul, Pi.add_apply])
  refine ⟨_, (h3.sqrt (by simpa using hz)).congr_of_eventuallyEq (.of_forall fun t ↦ ?_)⟩
  exact (Real.sqrt_sq (apply_nonneg _ _)).symm

end Comb

/-- The norm with square `‖z_Y‖ ^ 2 + ∑ i, z i ^ 2`. -/
noncomputable def base : Seminorm ℝ (V Y) := comb (normSeminorm ℝ Y) body (toL2 ∘ₗ tail)

lemma base_sq (z : V Y) : base z ^ 2 = ‖body z‖ ^ 2 + ‖toL2 (tail z)‖ ^ 2 := comb_sq _ _ _ _

lemma base_sq' (z : V Y) :
    base z ^ 2 = ‖body z‖ ^ 2 + ∑ i ∈ (tail z).support, coord i z ^ 2 := by
  rw [base_sq, norm_toL2_sq]; rfl

lemma sum_coord_le (z : V Y) (F : Finset (Idx Y)) :
    ‖body z‖ ^ 2 + ∑ i ∈ F, coord i z ^ 2 ≤ base z ^ 2 := by
  classical
  rw [base_sq']
  refine add_le_add_right ?_ _
  rw [← Finset.sum_subset (Finset.inter_subset_left (s₂ := (tail z).support)) fun i hi h ↦ ?_]
  · exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
      fun i _ _ ↦ sq_nonneg _
  · have : tail z i = 0 := by simpa [hi] using h
    rw [← tail_apply, this]; simp

lemma base_e (i : Idx Y) : base (e i) = 1 := by
  have h : base (e i) ^ 2 = 1 := by
    rw [base_sq, norm_toL2_sq, tail_e, Finsupp.support_single i (one_ne_zero : (1 : ℝ) ≠ 0)]
    simp
  exact (pow_eq_one_iff_of_nonneg (apply_nonneg _ _) two_ne_zero).1 h

lemma base_emb (y : Y) : base (emb y) = ‖y‖ := by
  refine (sq_eq_sq₀ (apply_nonneg _ _) (norm_nonneg _)).1 ?_
  rw [base_sq]; simp

lemma base_eq_zero {z : V Y} (h : base z = 0) : z = 0 := by
  refine ext' ?_ fun i ↦ ?_
  · have := sum_coord_le z ∅
    rw [h] at this
    simpa using this
  · have h1 := sum_coord_le z {i}
    rw [h, Finset.sum_singleton] at h1
    have : coord i z ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖body z‖]
    simpa using le_antisymm this (sq_nonneg _)

lemma base_P (m : ℕ) (z : V Y) : base (P m z) ≤ base z := by
  refine (sq_le_sq₀ (apply_nonneg _ _) (apply_nonneg _ _)).1 ?_
  rw [base_sq' (P m z)]
  refine le_trans (add_le_add_right ?_ _) (sum_coord_le z (tail (P m z)).support)
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [coord_P]
  split_ifs
  · rfl
  · simpa using sq_nonneg _

omit [NormedAddCommGroup Y] [NormedSpace ℝ Y] in
lemma toL2_injective : Function.Injective (toL2 : (Idx Y →₀ ℝ) →ₗ[ℝ] L2 Y) :=
  (HilbertBasis.orthonormal _).linearIndependent

lemma base_rot (hY : RotN (normSeminorm ℝ Y)) : RotN (base (Y := Y)) :=
  comb_rot hY (fun z hz ↦ by simpa using hz) fun _ _ h1 h2 ↦ Prod.ext h1 (toL2_injective h2)

lemma base_smooth (hY : SmN (normSeminorm ℝ Y)) : SmN (base (Y := Y)) := comb_smooth hY

/-! ### Stages -/

/-- The data after `n` steps: a norm on `V Y` and the set `J` of active indices. -/
structure Stage (Y : Type u) [NormedAddCommGroup Y] [NormedSpace ℝ Y] (n : ℕ) where
  /-- the norm -/
  N : Seminorm ℝ (V Y)
  /-- the active indices -/
  J : Set (Idx Y)
  /-- property (b) -/
  base_le : ∀ z, base z ≤ N z
  /-- the norm on `Y` is unchanged -/
  emb_eq : ∀ y, N (emb y) = ‖y‖
  /-- property (c), for all directions -/
  unit : ∀ i, N (e i) = 1
  /-- deleting unused levels does not increase the norm -/
  proj : ∀ m, n ≤ m → ∀ z, N (P m z) ≤ N z
  lvl : ∀ i ∈ J, i.1 < n
  pt_lvl : ∀ i ∈ J, P i.1 (pt i) = pt i
  /-- property (d) -/
  sep : ∀ i ∈ J, ∀ k ∈ J, i ≠ k → 2 < N (ctr i - ctr k)
  /-- property (e), rotundity -/
  rot : RotN (normSeminorm ℝ Y) → RotN N
  /-- property (e), smoothness -/
  smooth : SmN (normSeminorm ℝ Y) → SmN N

/-- The initial stage. No index is active. -/
noncomputable def Stage.zero : Stage Y 0 where
  N := base
  J := ∅
  base_le _ := le_rfl
  emb_eq := base_emb
  unit := base_e
  proj m _ := base_P m
  lvl _ hi := hi.elim
  pt_lvl _ hi := hi.elim
  sep _ hi := hi.elim
  rot := base_rot
  smooth := base_smooth

namespace Stage

variable {n : ℕ} (S : Stage Y n)

lemma eq_zero_of_N {z : V Y} (h : S.N z = 0) : z = 0 :=
  base_eq_zero (le_antisymm (h ▸ S.base_le z) (apply_nonneg _ _))

/-- The quadratic combination `q` of the written proof: the square of the norm of the component of
level `n` plus the sum of the squares of all coordinates of level at least `n`. -/
noncomputable def q (z : V Y) : ℝ :=
  S.N (P n z) ^ 2 + ∑ i ∈ (tail z).support with n ≤ i.1, coord i z ^ 2

/-- The norm `√q`. -/
noncomputable def sqrtQ : Seminorm ℝ (V Y) :=
  comb S.N (P n) (toL2 ∘ₗ tail ∘ₗ (LinearMap.id - P n))

lemma coord_sub_P (z : V Y) (i : Idx Y) :
    coord i (z - P n z) = if n ≤ i.1 then coord i z else 0 := by
  rw [map_sub, coord_P]
  split_ifs <;> first | omega | simp

lemma sqrtQ_sq (z : V Y) : S.sqrtQ z ^ 2 = S.q z := by
  classical
  rw [sqrtQ, comb_sq, q]
  congr 1
  change ‖toL2 (tail (z - P n z))‖ ^ 2 = _
  rw [norm_toL2_sq]
  simp only [tail_apply, coord_sub_P]
  rw [Finset.sum_filter]
  have hsub : (tail (z - P n z)).support ⊆ (tail z).support := by
    intro i hi
    rw [Finsupp.mem_support_iff, tail_apply, coord_sub_P] at hi
    rw [Finsupp.mem_support_iff, tail_apply]
    exact fun h ↦ hi (by rw [h, ite_self])
  rw [Finset.sum_subset hsub fun i _ hi ↦ ?_]
  · exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
  · rw [Finsupp.notMem_support_iff, tail_apply, coord_sub_P] at hi
    rw [hi]; simp

lemma sqrtQ_eq {z : V Y} (hz : P n z = z) : S.sqrtQ z = S.N z := by
  refine (sq_eq_sq₀ (apply_nonneg _ _) (apply_nonneg _ _)).1 ?_
  rw [sqrtQ_sq, q, hz, Finset.sum_eq_zero, add_zero]
  intro i hi
  rw [P_eq_iff.1 hz i (Finset.mem_filter.1 hi).2]; simp

lemma base_le_sqrtQ (z : V Y) : base z ≤ S.sqrtQ z := by
  classical
  refine (sq_le_sq₀ (apply_nonneg _ _) (apply_nonneg _ _)).1 ?_
  rw [sqrtQ_sq, q, base_sq', ← Finset.sum_filter_add_sum_filter_not _ (fun i : Idx Y ↦ i.1 < n)]
  have h1 := (sum_coord_le (P n z) {i ∈ (tail z).support | i.1 < n}).trans
    (pow_le_pow_left₀ (apply_nonneg _ _) (S.base_le (P n z)) 2)
  rw [body_P, Finset.sum_congr rfl fun i hi ↦ by
    rw [coord_P, ite_eq_left (Finset.mem_filter.1 hi).2]] at h1
  simp only [not_lt]
  linarith

/-- The stage with the same active indices and the norm `√q`. The two norms agree on the vectors
of level `n`. The written proof adds the penalties to this norm. -/
noncomputable def euclid : Stage Y n where
  N := S.sqrtQ
  J := S.J
  base_le := S.base_le_sqrtQ
  emb_eq y := by rw [S.sqrtQ_eq (P_eq_iff.2 fun i _ ↦ coord_emb i y), S.emb_eq]
  unit i := by
    by_cases hi : i.1 < n
    · rw [S.sqrtQ_eq (P_e hi), S.unit]
    · have h : S.sqrtQ (e i) ^ 2 = 1 := by
        rw [sqrtQ_sq, q, P_e_zero (not_lt.1 hi), tail_e,
          Finsupp.support_single i (one_ne_zero : (1 : ℝ) ≠ 0), Finset.sum_filter]
        simp [not_lt.1 hi]
      exact (pow_eq_one_iff_of_nonneg (apply_nonneg _ _) two_ne_zero).1 h
  proj m hm z := by
    refine (sq_le_sq₀ (apply_nonneg _ _) (apply_nonneg _ _)).1 ?_
    rw [sqrtQ_sq, sqrtQ_sq, q, q, P_P, min_eq_left hm]
    refine add_le_add_right ?_ _
    calc _ ≤ ∑ i ∈ (tail (P m z)).support with n ≤ i.1, coord i z ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [coord_P]
          split_ifs
          · rfl
          · simpa using sq_nonneg _
      _ ≤ _ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ ?_)
            fun i _ _ ↦ sq_nonneg _
          intro i hi
          rw [Finsupp.mem_support_iff, tail_apply] at hi ⊢
          exact fun h ↦ hi (by rw [coord_P, h, ite_self])
  lvl := S.lvl
  pt_lvl := S.pt_lvl
  sep i hi k hk hik := by
    have hP : ∀ {i}, i ∈ S.J → P n (ctr i) = ctr i := fun {i} hi ↦ by
      rw [ctr, map_add, P_mono (S.lvl i hi).le (S.pt_lvl i hi), P_e (S.lvl i hi)]
    rw [S.sqrtQ_eq (by rw [map_sub, hP hi, hP hk])]
    exact S.sep i hi k hk hik
  rot hY := comb_rot (S.rot hY) (fun _ ↦ S.eq_zero_of_N) fun x y h1 h2 ↦ by
    have h3 : tail (x - P n x) = tail (y - P n y) := toL2_injective h2
    refine ext' (by simpa using congrArg body h1) fun i ↦ ?_
    have h4 : coord i (x - P n x) = coord i (y - P n y) := DFunLike.congr_fun h3 i
    rw [map_sub, map_sub, h1] at h4
    linarith
  smooth hY := comb_smooth (S.smooth hY)

end Stage

/-- The Hahn–Banach theorem for a seminorm and one vector. -/
lemma exists_dual {E : Type*} [AddCommGroup E] [Module ℝ E] (N : Seminorm ℝ E) (v : E) :
    ∃ f : E →ₗ[ℝ] ℝ, f v = N v ∧ ∀ z, |f z| ≤ N z := by
  by_cases hv : N v = 0
  · exact ⟨0, by simp [hv], fun z ↦ by simp⟩
  have hv0 : v ≠ 0 := fun h ↦ hv (by simp [h])
  obtain ⟨g, hg1, hg2⟩ := exists_extension_of_le_sublinear
    (LinearPMap.mkSpanSingleton (K := ℝ) v (N v) hv0) N
    (fun c hc x ↦ seminorm_smul_nonneg N hc.le x) (map_add_le_add N) (by
      rintro ⟨x, hx⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
      change LinearPMap.mkSpanSingleton' v (N v) _ ⟨c • v, hx⟩ ≤ N (c • v)
      rw [LinearPMap.mkSpanSingleton'_apply, map_smul_eq_mul, smul_eq_mul]
      exact mul_le_mul_of_nonneg_right (le_abs_self c) (apply_nonneg N v))
  refine ⟨g, ?_, fun z ↦ abs_le.2 ⟨?_, hg2 z⟩⟩
  · have := hg1 ⟨v, Submodule.mem_span_singleton_self v⟩
    rw [this]
    exact LinearPMap.mkSpanSingleton_apply ℝ ℝ hv0 (N v)
  · have := hg2 (-z)
    rw [map_neg, map_neg_eq_map] at this
    linarith

end RotundSmoothBallTilings
