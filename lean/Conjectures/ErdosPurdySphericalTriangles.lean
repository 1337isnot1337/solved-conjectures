import Conjectures.ErdosPurdySphericalTriangles.Count
import Conjectures.ErdosPurdySphericalTriangles.Good
import Conjectures.ErdosPurdySphericalTriangles.Lower
import Conjectures.ErdosPurdySphericalTriangles.ScalarTest

/-!
# Similar Euclidean triangles on a round two-sphere

The count of triangles of one shape among `n` sites of a round two-sphere. The bound
`O_ε(n^(12/7+ε))` is proved here under explicit hypotheses. `SemialgebraicZarankiewicz` is a
published theorem. `BadCurveStatement`, `PairClassStatement`, `LineStatement`, `PreimageStatement`
and `PartitionStatement` are steps of the written proof that rest on semialgebraic geometry and
polynomial partitions. The imported modules prove the quadratic bound and the lower-bound examples
without hypotheses.
-/

namespace ErdosPurdySphericalTriangles

open Finset

open Classical in
/-- Each direction of Section 8.1 removes `O(a¹²)` triangles, where `n = a⁷`. -/
theorem removal_numeric {C a : ℝ} (hC : 0 < C) (ha : 1 ≤ a) (hF : FixedDotWith C)
    {K : ℕ} {k l s : ℝ} (hs : Shape k l) {o : Site} {F Hts : Finset ℝ}
    {R : Set Site → Site → Site → Prop} (hR : BadCurves K k l s o F Hts R) (P : Finset Site)
    (hn : (P.card : ℝ) = a ^ 7) (hP : ∀ p ∈ P, OnSphere p) (T : Finset (Site × Site × Site))
    (hT : ∀ x y z, (x, y, z) ∈ T → x ∈ P ∧ y ∈ P ∧ z ∈ P ∧ Strict k l s x y z) :
    ((T.filter fun t => ¬ Survives K Hts o R P (2 * C + a ^ 3) t.1 t.2.1).card : ℝ) ≤
      8 * K ^ 2 * ((4 * C) ^ 3 + 4 * C) * a ^ 12 := by
  have ha0 : 0 < a := by linarith
  have h3 : 0 < a ^ 3 := by positivity
  refine (removal_cost hC hF (by linarith) hs hR P hP T hT).trans ?_
  rw [hn]
  have hq : a ^ 3 ≤ 2 * C + a ^ 3 := by linarith
  have e1 : (4 * C) ^ 3 * (a ^ 7) ^ 2 / (2 * C + a ^ 3) ^ 3 ≤ (4 * C) ^ 3 * a ^ 5 := by
    calc _ ≤ (4 * C) ^ 3 * (a ^ 7) ^ 2 / (a ^ 3) ^ 3 := by gcongr
      _ = _ := by field_simp
  have e2 : 4 * C * a ^ 7 / (2 * C + a ^ 3) ≤ 4 * C * a ^ 5 := by
    calc _ ≤ 4 * C * a ^ 7 / a ^ 3 := by gcongr
      _ = 4 * C * a ^ 4 := by field_simp
      _ ≤ _ := by gcongr; norm_num
  calc _ ≤ K * (((4 * C) ^ 3 * a ^ 5 + 4 * C * a ^ 5) * (K * (8 * a ^ 7))) := by gcongr
    _ = _ := by ring

/-- The absorption that solves (9). -/
theorem solve_quadratic {A S Z : ℝ} (hA : 0 ≤ A) (hZ : 0 < Z)
    (h : S ^ 2 ≤ A * Z * (S + Z)) : S ≤ (A + 1) * Z := by
  by_contra hc
  push Not at hc
  have h1 : Z ≤ S := by nlinarith [mul_nonneg hA hZ.le]
  have h2 : (A + 1) * Z * S < S * S := mul_lt_mul_of_pos_right hc (by linarith)
  nlinarith

/-- The balance of exponents. All sizes are written in terms of `a`, where `n = a⁷`. -/
theorem balance {K L C c1 c4 a n m q σ J A Z : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hc1 : 0 ≤ c1) (hc4 : 0 ≤ c4) (hm : 0 ≤ m) (hσ : 0 ≤ σ) (hJ0 : 0 ≤ J) (ha1 : 1 ≤ a)
    (hn : n = a ^ 7) (hm2 : m ≤ L * a ^ 2) (hq : q = 2 * C + a ^ 3) (hwZ : a ^ 12 ≤ Z)
    (hJ : J ≤ 2 * (K * (n * m) + 2 * (K * σ + n * (K * (K * (K * m) ^ 2))) + K * (n * m) * q)
      + c4 * Z) (hA : A ≤ 2 * L * a ^ 12) (hlow : σ ^ 2 ≤ A * (2 * J + c1 * σ)) :
    σ ≤ (2 * L * (8 * K + c1
      + 4 * (K * L + 2 * (K * (K * (K * L) ^ 2)) + K * L * (2 * C + 1)) + 2 * c4) + 1) * Z := by
  have ha0 : 0 < a := by linarith
  obtain ⟨c3, hc3⟩ : ∃ c3, c3 = K * L + 2 * (K * (K * (K * L) ^ 2)) + K * L * (2 * C + 1) :=
    ⟨_, rfl⟩
  have c30 : 0 ≤ c3 := by rw [hc3]; positivity
  have hZ0 : 0 < Z := lt_of_lt_of_le (by positivity) hwZ
  have hnm : n * m ≤ L * a ^ 9 := by
    rw [hn]
    calc a ^ 7 * m ≤ a ^ 7 * (L * a ^ 2) := by gcongr
      _ = _ := by ring
  have hnm0 : 0 ≤ n * m := by rw [hn]; positivity
  have e1 : K * (n * m) ≤ K * L * a ^ 12 := by
    have h912 : a ^ 9 ≤ a ^ 12 := pow_le_pow_right₀ ha1 (by norm_num)
    calc K * (n * m) ≤ K * (L * a ^ 9) := by gcongr
      _ ≤ K * (L * a ^ 12) := by gcongr
      _ = _ := by ring
  have e2 : n * (K * (K * (K * m) ^ 2)) ≤ K * (K * (K * L) ^ 2) * a ^ 12 := by
    have h1112 : a ^ 11 ≤ a ^ 12 := pow_le_pow_right₀ ha1 (by norm_num)
    calc n * (K * (K * (K * m) ^ 2))
        ≤ a ^ 7 * (K * (K * (K * (L * a ^ 2)) ^ 2)) := by rw [hn]; gcongr
      _ = K * (K * (K * L) ^ 2) * a ^ 11 := by ring
      _ ≤ _ := by gcongr
  have e3 : K * (n * m) * q ≤ K * L * (2 * C + 1) * a ^ 12 := by
    have h3 : q ≤ (2 * C + 1) * a ^ 3 := by
      have : 1 ≤ a ^ 3 := one_le_pow₀ ha1
      rw [hq]; nlinarith
    have hq0 : 0 ≤ q := by rw [hq]; positivity
    calc K * (n * m) * q ≤ K * (L * a ^ 9) * ((2 * C + 1) * a ^ 3) := by gcongr
      _ = _ := by ring
  have hJ' : J ≤ 4 * K * σ + (2 * c3 + c4) * Z := by
    have h1 : c3 * a ^ 12 ≤ c3 * Z := by gcongr
    have h2 : c3 * a ^ 12 = K * L * a ^ 12 + 2 * (K * (K * (K * L) ^ 2) * a ^ 12)
        + K * L * (2 * C + 1) * a ^ 12 := by rw [hc3]; ring
    linarith
  rw [← hc3]
  refine solve_quadratic (by positivity) hZ0 (hlow.trans ?_)
  have g1 : 0 ≤ (8 * K + c1) * Z := by positivity
  have g2 : 0 ≤ (4 * c3 + 2 * c4) * σ := by positivity
  calc _ ≤ 2 * L * a ^ 12 * (2 * (4 * K * σ + (2 * c3 + c4) * Z) + c1 * σ) := by gcongr
    _ ≤ 2 * L * Z * (2 * (4 * K * σ + (2 * c3 + c4) * Z) + c1 * σ) := by gcongr
    _ ≤ 2 * L * Z * ((8 * K + c1 + 4 * c3 + 2 * c4) * (σ + Z)) := by
        gcongr
        linarith
    _ = _ := by ring

open Classical in
/-- The occupied triples of a shared site and two classes. -/
theorem key_count {K M : ℕ} {k l s : ℝ} (P : Finset Site) (cls : Site → ℕ)
    (S : Finset (Site × Site × Site))
    (hS : ∀ x y z, (x, y, z) ∈ S → x ∈ P ∧ y ∈ P ∧ z ∈ P ∧ Strict k l s x y z)
    (h : ∀ y ∈ P, (((P ×ˢ P).filter fun t => Strict k l s t.1 y t.2).image
      fun t => (cls t.1, cls t.2)).card ≤ K * M) :
    (S.image fun t => (t.2.1, cls t.1, cls t.2.2)).card ≤ P.card * (K * M) := by
  have hsub : (S.image fun t => (t.2.1, cls t.1, cls t.2.2)).card ≤
      (P.sigma fun y => ((P ×ˢ P).filter fun t => Strict k l s t.1 y t.2).image
        fun t => (cls t.1, cls t.2)).card := by
    refine card_le_card_of_injOn (fun p => ⟨p.1, p.2⟩) ?_ ?_
    · intro p hp
      obtain ⟨⟨x, y, z⟩, ht, rfl⟩ := mem_image.mp hp
      obtain ⟨g1, g2, g3, g4⟩ := hS _ _ _ ht
      exact mem_sigma.mpr ⟨g2, mem_image.mpr
        ⟨(x, z), mem_filter.mpr ⟨mem_product.mpr ⟨g1, g3⟩, g4⟩, rfl⟩⟩
    · rintro ⟨a, b⟩ - ⟨a', b'⟩ - e
      simpa using e
  rw [card_sigma] at hsub
  refine hsub.trans ((sum_le_sum h).trans ?_)
  rw [sum_const, smul_eq_mul]

/-- The bound for strict triangles of one sign, from the inputs of Sections 1 and 4 to 7. -/
theorem strict_bound (hF : FixedDotBound) (hB : BadCurveStatement) (hC : PairClassStatement)
    (hI : GoodIncidenceStatement) (ε : ℝ) (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ k l, Shape k l → ∀ s : ℝ, (s = 1 ∨ s = -1) →
      ∀ P : Finset Site, (∀ p ∈ P, OnSphere p) →
        ((strictSet k l s P).card : ℝ) ≤ A * (P.card : ℝ) ^ ((12 : ℝ) / 7 + ε) := by
  classical
  obtain ⟨C, hC0, hF⟩ := hF
  have hF : FixedDotWith C := hF
  obtain ⟨K, hB⟩ := hB
  obtain ⟨L, hC⟩ := hC
  obtain ⟨D, hD0, hI⟩ := hI (7 * ε / 9) (by positivity)
  set c1 : ℝ := 2 * ((2 * K * C) * (1 + 2 * (2 * K * C)) + 2 * (2 * K * C)) with hc1
  set c3 : ℝ := K * L + 2 * (K * (K * (K * L) ^ 2)) + K * L * (2 * C + 1) with hc3
  set c4 : ℝ := D * ((L : ℝ) + 1) ^ ((4 : ℝ) / 3 + 7 * ε / 9) with hc4
  set A1 : ℝ := 2 * L * (8 * K + c1 + 4 * c3 + 2 * c4) with hA1
  set c5 : ℝ := 8 * K ^ 2 * ((4 * C) ^ 3 + 4 * C) with hc5
  have c10 : 0 ≤ c1 := by positivity
  have c30 : 0 ≤ c3 := by positivity
  have c40 : 0 ≤ c4 := by positivity
  have c50 : 0 ≤ c5 := by positivity
  have A10 : 0 ≤ A1 := by positivity
  refine ⟨A1 + 1 + 2 * c5, by positivity, fun k l hs s hsign P hP => ?_⟩
  rcases P.eq_empty_or_nonempty with rfl | hne
  · have : strictSet k l s ∅ = ∅ := by simp [strictSet]
    rw [this]; simp; positivity
  have hn1 : 1 ≤ P.card := card_pos.mpr hne
  have hn1' : (1 : ℝ) ≤ P.card := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) < P.card := by linarith
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = (P.card : ℝ) ^ ((1 : ℝ) / 7) := ⟨_, rfl⟩
  have ha1 : 1 ≤ a := ha ▸ Real.one_le_rpow hn1' (by norm_num)
  have ha0 : 0 < a := by linarith
  have hn : (P.card : ℝ) = a ^ 7 := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = (P.card : ℝ) ^ ((12 : ℝ) / 7 + ε) := ⟨_, rfl⟩
  rw [← hZ]
  have hZ0 : 0 < Z := hZ ▸ Real.rpow_pos_of_pos hn0 _
  have hwZ : a ^ 12 ≤ Z := by
    have : a ^ 12 = (P.card : ℝ) ^ ((12 : ℝ) / 7) := by
      rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
    rw [this, hZ]
    exact Real.rpow_le_rpow_of_exponent_le hn1' (by linarith)
  have h9 : (a ^ 9) ^ ((4 : ℝ) / 3 + 7 * ε / 9) = Z := by
    have : a ^ 9 = (P.card : ℝ) ^ ((9 : ℝ) / 7) := by
      rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
    rw [this, ← Real.rpow_mul hn0.le, hZ]
    congr 1; ring
  -- the chart pole and the two systems of bad curves
  obtain ⟨o, ho, hoP⟩ : ∃ o, OnSphere o ∧ o ∉ P := by
    obtain ⟨o, h1, h2⟩ := (sphere_infinite.sdiff P.finite_toSet).nonempty
    exact ⟨o, h1, h2⟩
  have hsign' : -s = 1 ∨ -s = -1 := by rcases hsign with rfl | rfl <;> norm_num
  obtain ⟨F, Hts, R, hR⟩ := hB k l hs s hsign o ho
  obtain ⟨F', Hts', R', hR'⟩ := hB _ _ hs.rev (-s) hsign' o ho
  -- the classes
  have hM5 : a ^ 5 ≤ a ^ 7 := pow_le_pow_right₀ ha1 (by norm_num)
  set M : ℕ := ⌈a ^ 5⌉₊ with hM
  have hM1 : 1 ≤ M := Nat.ceil_pos.mpr (by positivity)
  have hMn : M ≤ P.card := Nat.ceil_le.mpr (by rw [hn]; exact hM5)
  have hMa : a ^ 5 ≤ M := Nat.le_ceil _
  have hMb : (M : ℝ) ≤ 2 * a ^ 5 := by
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ a ^ 5 by positivity)
    have h2 : 1 ≤ a ^ 5 := one_le_pow₀ ha1
    linarith
  obtain ⟨cls, hcls, hocc⟩ := hC P hP M hM1 hMn
  set m : ℕ := L * P.card / M with hm
  have hmc : ∀ x ∈ P, (P.filter fun b => cls x = cls b).card ≤ m := by
    intro x _
    rw [hm, Nat.le_div_iff_mul_le (by omega)]
    have := hcls (cls x)
    simpa only [eq_comm] using this
  have hm2 : (m : ℝ) ≤ L * a ^ 2 := by
    have h1 : m * M ≤ L * P.card := Nat.div_mul_le_self _ _
    have h2 : (m : ℝ) * M ≤ L * a ^ 7 := by rw [← hn]; exact_mod_cast h1
    have h3 : (m : ℝ) * a ^ 5 ≤ L * a ^ 2 * a ^ 5 := by
      calc (m : ℝ) * a ^ 5 ≤ m * M := by gcongr
        _ ≤ L * a ^ 7 := h2
        _ = _ := by ring
    exact le_of_mul_le_mul_right h3 (by positivity)
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 2 * C + a ^ 3 := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  -- the surviving triangles
  set T := strictSet k l s P with hT
  have hTm : ∀ x y z, (x, y, z) ∈ T → x ∈ P ∧ y ∈ P ∧ z ∈ P ∧ Strict k l s x y z :=
    fun x y z h => mem_strictSet.mp h
  set S := T.filter fun t => Survives K Hts o R P q t.1 t.2.1 ∧
    Survives K Hts' o R' P q t.2.2 t.2.1 with hS
  have hSm : ∀ x y z, (x, y, z) ∈ S → x ∈ P ∧ y ∈ P ∧ z ∈ P ∧ Strict k l s x y z :=
    fun x y z h => hTm x y z (mem_filter.mp h).1
  have r1 := removal_numeric hC0 ha1 hF hs hR P hn hP T hTm
  rw [← hq] at r1
  have r2 : ((T.filter fun t => ¬ Survives K Hts' o R' P q t.2.2 t.2.1).card : ℝ) ≤
      c5 * a ^ 12 := by
    have h1 := removal_numeric hC0 ha1 hF hs.rev hR' P hn hP (T.image flip) (by
      intro x y z h
      obtain ⟨⟨u, v, w⟩, hu, e⟩ := mem_image.mp h
      simp only [flip, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      obtain ⟨g1, g2, g3, g4⟩ := hTm _ _ _ hu
      exact ⟨g3, g2, g1, g4.rev hs.l_pos⟩)
    rw [← hq] at h1
    refine le_trans ?_ h1
    have h2 : (T.filter fun t => ¬ Survives K Hts' o R' P q t.2.2 t.2.1).card ≤
        ((T.image flip).filter fun t => ¬ Survives K Hts' o R' P q t.1 t.2.1).card := by
      refine card_le_card_of_injOn flip ?_ (flip_inj.injOn)
      intro t ht
      obtain ⟨h1, h2⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨mem_image_of_mem _ h1, h2⟩
    exact_mod_cast h2
  have hTS : (T.card : ℝ) ≤ S.card + c5 * a ^ 12 + c5 * a ^ 12 := by
    have hcov : T ⊆ S ∪ (T.filter fun t => ¬ Survives K Hts o R P q t.1 t.2.1) ∪
        (T.filter fun t => ¬ Survives K Hts' o R' P q t.2.2 t.2.1) := by
      intro t ht
      simp only [hS, mem_union, mem_filter]
      tauto
    have h1 := (card_le_card hcov).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
    have h2 := (Nat.cast_le (α := ℝ)).mpr h1
    rw [Nat.cast_add, Nat.cast_add] at h2
    linarith
  -- the pairs
  have hnm : (P.card : ℝ) * m ≤ L * a ^ 9 := by
    rw [hn]
    calc a ^ 7 * (m : ℝ) ≤ a ^ 7 * (L * a ^ 2) := by gcongr
      _ = _ := by ring
  have hN1 : 1 ≤ ((L : ℝ) + 1) * a ^ 9 := by
    have : 1 ≤ a ^ 9 := one_le_pow₀ ha1
    have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg _
    nlinarith
  have hnm' : ((P.card * m : ℕ) : ℝ) ≤ ((L : ℝ) + 1) * a ^ 9 := by
    rw [Nat.cast_mul]
    have : 0 ≤ a ^ 9 := by positivity
    linarith
  have hJ := pairSet_le (B := c4 * Z) hs hq0 hR hR' P hP hoP cls hmc S hSm
    (fun x y z h => (mem_filter.mp h).2.1) (fun x y z h => (mem_filter.mp h).2.2) (by
      intro E hE h1 h2
      refine (hI k l hs s hsign E hE _ hN1 (le_trans (Nat.cast_le.mpr h1) hnm')
        (le_trans (Nat.cast_le.mpr h2) hnm')).trans_eq ?_
      rw [Real.mul_rpow (by positivity) (by positivity), h9, hc4]; ring)
  have hlow := pairs_lower hC0 hF hs S (fun x y z h => (hSm x y z h).2.2.2) cls F F'
    hR.card_F hR'.card_F
  have hkey := key_count P cls S hSm (hocc k l hs s hsign)
  have hkey' : ((S.image fun t => (t.2.1, cls t.1, cls t.2.2)).card : ℝ) ≤ 2 * L * a ^ 12 := by
    calc _ ≤ ((P.card * (L * M) : ℕ) : ℝ) := Nat.cast_le.mpr hkey
      _ = a ^ 7 * (L * M) := by push_cast; rw [hn]
      _ ≤ a ^ 7 * (L * (2 * a ^ 5)) := by gcongr
      _ = _ := by ring
  have hσZ := balance (Nat.cast_nonneg K) (Nat.cast_nonneg L) hC0.le c10 c40 (Nat.cast_nonneg m)
    (Nat.cast_nonneg S.card) (Nat.cast_nonneg _) ha1 hn hm2 hq hwZ hJ hkey' hlow
  rw [← hc3, ← hA1] at hσZ
  have : c5 * a ^ 12 ≤ c5 * Z := mul_le_mul_of_nonneg_left hwZ c50
  linarith

open Classical in
/-- The labelled triangles with dependent radius vectors number `O(n^(4/3))`, since their dot
product `x·y` is the critical value and `z` is then determined. -/
theorem dependent_bound {C : ℝ} (hF : FixedDotWith C) {k l : ℝ} (hs : Shape k l)
    (P : Finset Site) (hP : ∀ p ∈ P, OnSphere p) :
    (((labelled k l P).filter fun t => det3 t.1 t.2.1 t.2.2 = 0).card : ℝ) ≤
      C * ((P.card : ℝ) ^ ((4 : ℝ) / 3) + 2 * P.card) := by
  have h1 : ((labelled k l P).filter fun t => det3 t.1 t.2.1 t.2.2 = 0).card ≤
      ((P ×ˢ P).filter fun p => dot p.1 p.2 = h0 k l).card := by
    refine card_le_card_of_injOn (fun t => (t.1, t.2.1)) ?_ ?_
    · rintro ⟨x, y, z⟩ h
      obtain ⟨h, hd⟩ := mem_filter.mp h
      obtain ⟨g1, g2, g3, g4, g5⟩ := mem_labelled.mp h
      exact mem_filter.mpr ⟨mem_product.mpr ⟨g1, g2⟩, (g5.det_eq_zero_iff hs g4).mp hd⟩
    · rintro ⟨x, y, z⟩ h ⟨x', y', z'⟩ h' e
      obtain ⟨h, hd⟩ := mem_filter.mp h
      obtain ⟨h', hd'⟩ := mem_filter.mp h'
      obtain ⟨g1, g2, g3, g4, g5⟩ := mem_labelled.mp h
      obtain ⟨-, -, -, -, g5'⟩ := mem_labelled.mp h'
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      have hz : z = z' := eq_of_dots (gram_ne g5.hx g5.hy (dot_lt_one g5.hx g5.hy g4).ne
        (by linarith [g5.h0_le hs g4, (h0_mem hs).1])) (g5.xz.trans g5'.xz.symm)
        (g5.yz.trans g5'.yz.symm) (Eq.trans hd hd'.symm)
      rw [hz]
  refine le_trans (Nat.cast_le.mpr h1) ((hF _ P P hP hP).trans_eq ?_)
  rw [← pow_two, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num
  left; ring

/-- The written theorem follows from the published bound for semialgebraic graphs and the three
inputs of Sections 4 to 7. -/
theorem main_of_inputs (hZ : SemialgebraicZarankiewicz) (hB : BadCurveStatement)
    (hC : PairClassStatement) (hI : GoodIncidenceStatement) : MainStatement := by
  classical
  intro ε hε
  have hF := fixedDotBound_of_zarankiewicz hZ
  obtain ⟨A, hA, hst⟩ := strict_bound hF hB hC hI ε hε
  obtain ⟨C, hC0, hF⟩ := hF
  have hF : FixedDotWith C := hF
  refine ⟨2 * A + 3 * C, by positivity, fun o r hr P hP a b c h => ?_⟩
  obtain ⟨Q, hQ, hS, hc⟩ := normalize hr P hP
  obtain ⟨k, l, hs, H⟩ := triangleCount_le_labelled h
  rw [hc, ← hQ]
  have h1 := H Q hS
  have hcov : labelled k l Q ⊆ strictSet k l 1 Q ∪ strictSet k l (-1) Q ∪
      ((labelled k l Q).filter fun t => det3 t.1 t.2.1 t.2.2 = 0) := by
    rintro ⟨x, y, z⟩ ht
    obtain ⟨g1, g2, g3, g4, g5⟩ := mem_labelled.mp ht
    simp only [mem_union]
    rcases lt_trichotomy (det3 x y z) 0 with hd | hd | hd
    · exact Or.inl (Or.inr (mem_strictSet.mpr ⟨g1, g2, g3, g5, by linarith⟩))
    · exact Or.inr (mem_filter.mpr ⟨ht, hd⟩)
    · exact Or.inl (Or.inl (mem_strictSet.mpr ⟨g1, g2, g3, g5, by linarith⟩))
  have h2 := h1.trans ((card_le_card hcov).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _)))
  have h3 := (Nat.cast_le (α := ℝ)).mpr h2
  rw [Nat.cast_add, Nat.cast_add] at h3
  have s1 := hst k l hs 1 (Or.inl rfl) Q hS
  have s2 := hst k l hs (-1) (Or.inr rfl) Q hS
  have s3 := dependent_bound hF hs Q hS
  set Z := (Q.card : ℝ) ^ ((12 : ℝ) / 7 + ε) with hZ
  have s4 : (Q.card : ℝ) ^ ((4 : ℝ) / 3) + 2 * Q.card ≤ 3 * Z := by
    rcases Nat.eq_zero_or_pos Q.card with h0 | h0
    · rw [hZ, h0]; norm_num; positivity
    · have h0' : (1 : ℝ) ≤ Q.card := by exact_mod_cast h0
      have e1 : (Q.card : ℝ) ^ ((4 : ℝ) / 3) ≤ Z :=
        Real.rpow_le_rpow_of_exponent_le h0' (by linarith)
      have e2 : (Q.card : ℝ) ≤ Z := by
        conv_lhs => rw [← Real.rpow_one (Q.card : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le h0' (by linarith)
      linarith
  have s5 : C * ((Q.card : ℝ) ^ ((4 : ℝ) / 3) + 2 * Q.card) ≤ C * (3 * Z) := by gcongr
  linarith

/-- The written theorem with the incidence bound of Section 7 replaced by the inputs of its
proof: two finiteness statements of Section 3 and the partition step of Section 7.1. -/
theorem main_of_pieces (hZ : SemialgebraicZarankiewicz) (hB : BadCurveStatement)
    (hC : PairClassStatement) (hL : LineStatement) (hP : PreimageStatement)
    (hS : PartitionStatement) : MainStatement :=
  main_of_inputs hZ hB hC (goodIncidence_of_pieces hL hP hS)

/-- The choice `ε = 1/28` gives the exponent `7/4`. -/
theorem seven_fourths (h : MainStatement) : ∃ C : ℝ, 0 < C ∧ ∀ (o : Site) (r : ℝ), 0 < r →
    ∀ P : Finset Site, (∀ p ∈ P, dist p o = r) → ∀ a b c : ℝ, IsTriangle a b c →
      (triangleCount P a b c : ℝ) ≤ C * (P.card : ℝ) ^ ((7 : ℝ) / 4) := by
  obtain ⟨C, hC, H⟩ := h (1 / 28) (by norm_num)
  refine ⟨C, hC, fun o r hr P hP a b c ht => ?_⟩
  have := H o r hr P hP a b c ht
  rwa [show (12 : ℝ) / 7 + 1 / 28 = 7 / 4 by norm_num] at this

/-- The function `wmap` used in `Bad` is the vector `W = z - ky - (1-k)x` of the completion of
sign `s`. So the sign in (2) is the sign of the determinant. -/
theorem Strict.wvec_eq_wmap {k l s : ℝ} (hk : 0 < k) (hl : 0 < l) (hs : s = 1 ∨ s = -1)
    {x y z : Site} (h : Strict k l s x y z) : wvec k x y z = wmap k l s x y := by
  have hdet : det3 x y z ≠ 0 := by intro h0; have := h.2; rw [h0] at this; simp at this
  have hsq := h.1.det_sq
  have hpos : 0 < det3 x y z ^ 2 := by positivity
  have hne : x ≠ y := by rintro rfl; exact hdet (by unfold det3; ring)
  have h2 := dot_lt_one h.1.hx h.1.hy hne
  have h3 : 0 < 2 * k * l * (1 + dot x y) - (1 - k - l) ^ 2 := by
    rw [hsq] at hpos
    exact (pos_iff_pos_of_mul_pos hpos).mp (by have : 0 < 1 - dot x y := by linarith
                                               positivity)
  have hkl : 0 < k * l := mul_pos hk hl
  have h1 : 0 < 1 + dot x y := by
    by_contra hc
    push Not at hc
    nlinarith [sq_nonneg (1 - k - l), mul_nonneg hkl.le (neg_nonneg.mpr hc)]
  obtain ⟨e, he, H⟩ := (tri_iff_formula h.1.hx h.1.hy (by linarith) h2 (by linarith)).mp h.1
  have hR := Real.sqrt_pos.mpr h3
  have hcr : 0 < dot (cross x y) (cross x y) := by
    rw [cross_sq, h.1.hx, h.1.hy]; nlinarith
  have hd : (1 + dot x y) * det3 x y z =
      e * √(2 * k * l * (1 + dot x y) - (1 - k - l) ^ 2) * dot (cross x y) (cross x y) := by
    have g := congrArg (dot (cross x y)) H
    simp only [wvec, dot_add, dot_sub, dot_smul, dot_comm (cross x y) x, dot_comm (cross x y) y,
      dot_comm (cross x y) z, dot_cross_left, dot_cross_right, dot_cross] at g
    rw [dot_cross x y (cross x y)]
    linarith
  have hes : e = s := by
    have h4 : 0 < (1 + dot x y) * (s * det3 x y z) := mul_pos h1 h.2
    have h5 := mul_pos hR hcr
    rcases he with rfl | rfl <;> rcases hs with rfl | rfl <;> first | rfl | (exfalso; nlinarith)
  rw [wmap, ← hes, ← H, smul_smul, inv_mul_cancel₀ h1.ne', one_smul]

end ErdosPurdySphericalTriangles
