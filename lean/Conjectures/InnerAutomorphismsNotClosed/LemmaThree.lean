import Conjectures.InnerAutomorphismsNotClosed.Completion
import Mathlib.Topology.Algebra.Group.Quotient

/-!
# Lemma 3: the groups `Y` and `Y₀`

`YY p` and `Y0 p` are the closures `Y` and `Y₀` of `N` and `N₀` in `E`, and `theta : Y → P = Y / Y₀` is
the quotient map.

* `lemma3a`, `lemma3a'`: `J ∩ Y = N` and `J ∩ Y₀ = N₀`.
* `comm_mem_Y0`, `pow_mem_Y0`, `lemma3b`, `lemma3b_dense`, `lemma3b_infinite`: Lemma 3(b).
-/

namespace InnerAutomorphismsNotClosed

open Filter Topology
open FreeProPPerfectAutomorphisms

variable {p : ℕ} [hp : Fact p.Prime]

/-- Continuous homomorphisms from `E` to discrete groups take on the closure of `K` the same values
as on `K`. -/
theorem exists_mem_eq {K : Subgroup (JJ p)} {Q : Type} [Group Q] [TopologicalSpace Q]
    [DiscreteTopology Q] (b : EE p →ₜ* Q) {e : EE p} (he : e ∈ clJ K) :
    ∃ g ∈ K, b (je p g) = b e := by
  have h1 : IsOpen {x | b x = b e} := (isOpen_discrete ({b e} : Set Q)).preimage b.continuous_toFun
  obtain ⟨_, h2, g, hg, rfl⟩ := mem_closure_iff.1 he _ h1 rfl
  exact ⟨g, hg, h2⟩

theorem normal_clJ (K : Subgroup (JJ p)) [hK : K.Normal] : (clJ K).Normal := by
  refine ⟨fun e he x => mem_clJ_iff.2 fun A => ?_⟩
  obtain ⟨g, hg, h1⟩ := exists_mem_of_mem_clJ he A
  obtain ⟨a, ha⟩ := exists_je_eq A x
  exact ⟨a * g * a⁻¹, hK.conj_mem g hg a, by simp only [map_mul, map_inv, h1, ha]⟩

variable (p)

/-- The closure `Y` of `N`. -/
noncomputable def YY : Subgroup (EE p) := clJ (NJ p)
/-- The closure `Y₀` of `N₀`. -/
noncomputable def Y0 : Subgroup (EE p) := clJ (N0J p)

instance : (YY p).Normal := normal_clJ _
instance : (Y0 p).Normal := normal_clJ _

theorem isClosed_YY : IsClosed (YY p : Set (EE p)) := isClosed_clJ _
theorem isClosed_Y0 : IsClosed (Y0 p : Set (EE p)) := isClosed_clJ _
theorem Y0_le : Y0 p ≤ YY p := clJ_mono (N0J_le p)

variable {p}

theorem je_mem_YY {g : JJ p} (h : g ∈ NJ p) : je p g ∈ YY p := je_mem_clJ h
theorem je_mem_Y0 {g : JJ p} (h : g ∈ N0J p) : je p g ∈ Y0 p := je_mem_clJ h

/-- **Lemma 3(a)**: `J ∩ Y = N`. -/
theorem lemma3a {g : JJ p} : je p g ∈ YY p ↔ g ∈ NJ p := by
  refine ⟨fun h => mem_zc_of_forall fun k => ?_, je_mem_YY⟩
  obtain ⟨n, hn, h1⟩ := exists_mem_of_mem_clJ h (JIdx.cong (k + 1) (Nat.le_add_left 1 k))
  have h2 : n⁻¹ * g ∈ (JIdx.cong (p := p) (k + 1) (Nat.le_add_left 1 k)).K := by
    rw [← prE_je_eq_one, map_mul, map_mul, map_inv, map_inv, h1, inv_mul_cancel]
  have h3 : al p (n⁻¹ * g) ∈ cong p k := cong_anti (Nat.le_succ k) h2
  have h4 : al p g = al p n * al p (n⁻¹ * g) := by rw [← map_mul, mul_inv_cancel_left]
  rw [h4]
  exact Subgroup.mul_mem_sup hn h3

/-- **Lemma 3(a)**: `J ∩ Y₀ = N₀`. -/
theorem lemma3a' {g : JJ p} : je p g ∈ Y0 p ↔ g ∈ N0J p := by
  refine ⟨fun h => eq_one_of_mem_cong fun k => ?_, je_mem_Y0⟩
  obtain ⟨n, hn, h1⟩ := exists_mem_of_mem_clJ h (JIdx.cong (k + 1) (Nat.le_add_left 1 k))
  have h2 : n⁻¹ * g ∈ (JIdx.cong (p := p) (k + 1) (Nat.le_add_left 1 k)).K := by
    rw [← prE_je_eq_one, map_mul, map_mul, map_inv, map_inv, h1, inv_mul_cancel]
  have h3 : al p (n⁻¹ * g) ∈ cong p k := cong_anti (Nat.le_succ k) h2
  rwa [map_mul, map_inv, show al p n = 1 from hn, inv_one, one_mul] at h3

/-- **Lemma 3(b)**: `θ(e y e⁻¹) = θ(y)` for `e ∈ E` and `y ∈ Y`. -/
theorem comm_mem_Y0 (e : EE p) {y : EE p} (hy : y ∈ YY p) : e * y * e⁻¹ * y⁻¹ ∈ Y0 p := by
  refine mem_clJ_iff.2 fun A => ?_
  obtain ⟨n, hn, h1⟩ := exists_mem_of_mem_clJ hy A
  obtain ⟨a, ha⟩ := exists_je_eq A e
  refine ⟨a * n * a⁻¹ * n⁻¹, ?_, by simp only [map_mul, map_inv, h1, ha]⟩
  change al p _ = 1
  rw [map_mul, map_mul, map_mul, map_inv, map_inv, zc_central hn, mul_inv_cancel_right,
    mul_inv_cancel]

/-- **Lemma 3(b)**: `P` has exponent `p`. -/
theorem pow_mem_Y0 {y : EE p} (hy : y ∈ YY p) : y ^ p ∈ Y0 p := by
  refine mem_clJ_iff.2 fun A => ?_
  obtain ⟨n, hn, h1⟩ := exists_mem_of_mem_clJ hy A
  refine ⟨n ^ p, ?_, by simp only [map_pow, h1]⟩
  change al p _ = 1
  rw [map_pow]; exact zc_pow hn

variable (p)

/-- The group `P = Y / Y₀`. -/
abbrev PP : Type := YY p ⧸ (Y0 p).subgroupOf (YY p)

/-- The quotient map `θ : Y → P`. -/
noncomputable def theta : YY p →* PP p := QuotientGroup.mk' _

/-- The subgroup `D = θ(N)`. -/
noncomputable def DD : Subgroup (PP p) := ((NJ p).map (je p)).subgroupOf (YY p) |>.map (theta p)

variable {p}

theorem theta_eq_one {y : YY p} : theta p y = 1 ↔ (y : EE p) ∈ Y0 p :=
  (QuotientGroup.eq_one_iff y).trans Subgroup.mem_subgroupOf

theorem continuous_theta : Continuous (theta p) := continuous_quot_mk
theorem isOpenMap_theta : IsOpenMap (theta p) := QuotientGroup.isOpenMap_coe

/-- **Lemma 3(b)**: `P` is an elementary abelian pro-`p` group. -/
theorem lemma3b : ProP p (PP p) ∧ (∀ a b : PP p, a * b = b * a) ∧ ∀ a : PP p, a ^ p = 1 := by
  have h1 : ∀ a b : PP p, a * b = b * a := by
    intro a b
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective _ a
    obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective _ b
    change theta p y * theta p z = theta p z * theta p y
    rw [← mul_inv_eq_iff_eq_mul, ← mul_inv_eq_one, ← map_mul, ← map_inv, ← map_mul, ← map_inv,
      ← map_mul, theta_eq_one]
    exact comm_mem_Y0 _ z.2
  have h2 : ∀ a : PP p, a ^ p = 1 := by
    intro a
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective _ a
    change theta p y ^ p = 1
    rw [← map_pow, theta_eq_one]
    exact pow_mem_Y0 y.2
  have : Profin (YY p) := Profin.of_isClosed (isClosed_YY p)
  have hc : IsClosed ((Y0 p).subgroupOf (YY p) : Set (YY p)) :=
    (isClosed_Y0 p).preimage continuous_subtype_val
  have : Profin (PP p) := by
    have h3 : T2Space (PP p) := by
      have : T3Space (PP p) := QuotientGroup.instT3Space _
      infer_instance
    have h4 : TotallyDisconnectedSpace (PP p) := by
      have h5 : TotallySeparatedSpace (PP p) := by
        refine totallySeparatedSpace_iff_exists_isClopen.2 fun a b hab => ?_
        have h6 : IsOpen {y : YY p | theta p y ≠ a⁻¹ * b} :=
          (isOpen_compl_singleton (x := a⁻¹ * b)).preimage continuous_theta
        have h7 : theta p 1 ≠ a⁻¹ * b := fun h => hab (by
          rw [map_one, eq_comm, inv_mul_eq_one] at h; exact h)
        obtain ⟨N, hN⟩ := exists_openNormal_le h6 h7
        have h8 : IsOpen (N.toSubgroup.map (theta p) : Set (PP p)) := isOpenMap_theta _ N.isOpen'
        refine ⟨(fun x => a⁻¹ * x) ⁻¹' (N.toSubgroup.map (theta p) : Set (PP p)),
          IsClopen.preimage ⟨Subgroup.isClosed_of_isOpen _ h8, h8⟩
            (continuous_const.mul continuous_id), ?_, ?_⟩
        · change a⁻¹ * a ∈ N.toSubgroup.map (theta p)
          rw [inv_mul_cancel]; exact one_mem _
        · rintro ⟨y, hy, hy'⟩
          exact hN hy hy'
      infer_instance
    exact {}
  exact ⟨ProP.of_basis fun W hW h => ⟨⊥, by simpa using h, fun a => ⟨1, by
    rw [pow_one, h2]; exact one_mem _⟩⟩, h1, h2⟩

/-- **Lemma 3(b)**: `D` is dense in `P`. -/
theorem lemma3b_dense : Dense (DD p : Set (PP p)) := by
  have h1 : Dense (((NJ p).map (je p)).subgroupOf (YY p) : Set (YY p)) := by
    refine fun y => (closure_subtype (p := (· ∈ YY p))).2 ?_
    refine closure_mono ?_ y.2
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨⟨_, je_mem_YY hg⟩, ⟨g, hg, rfl⟩, rfl⟩
  exact (QuotientGroup.mk'_surjective _).denseRange.dense_image continuous_theta h1

/-- **Lemma 3(b)**: `D` is infinite. -/
theorem lemma3b_infinite : Infinite (DD p) := by
  -- `D` is isomorphic to `Z`
  choose s hs using fun z : Zc p => al_surjective (p := p) z.1
  have hsN : ∀ z, s z ∈ NJ p := fun z => by
    change al p (s z) ∈ Zc p
    rw [hs]; exact z.2
  refine Infinite.of_injective (fun z : Zc p => (⟨theta p ⟨_, je_mem_YY (hsN z)⟩,
    ⟨_, ⟨s z, hsN z, rfl⟩, rfl⟩⟩ : DD p)) fun z w h => ?_
  have h1 : theta p ⟨_, je_mem_YY (hsN z)⟩ = theta p ⟨_, je_mem_YY (hsN w)⟩ := congrArg Subtype.val h
  rw [← inv_mul_eq_one, ← map_inv, ← map_mul, theta_eq_one] at h1
  have h2 : je p ((s z)⁻¹ * s w) ∈ Y0 p := by rw [map_mul, map_inv]; exact h1
  have h3 : al p ((s z)⁻¹ * s w) = 1 := lemma3a'.1 h2
  rw [map_mul, map_inv, hs, hs, inv_mul_eq_one] at h3
  exact Subtype.ext h3

end InnerAutomorphismsNotClosed
