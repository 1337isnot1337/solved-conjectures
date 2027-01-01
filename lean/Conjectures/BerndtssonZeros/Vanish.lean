import Conjectures.BerndtssonZeros.Square
import Conjectures.BerndtssonZeros.Lelong
import Conjectures.BerndtssonZeros.Riesz
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Uniqueness sets

Corollary 1: a bounded analytic function in the tube that vanishes on a separated set of real
points with too many points in the dyadic shells is zero.
-/

open MeasureTheory Set Filter Metric Topology
open scoped ENNReal

namespace BerndtssonZeros

variable {n : ℕ} {K K' : Set (Fin n → ℝ)}

/-- The ball of radius `r` in `ℂⁿ`. -/
def eball (a : Fin n → ℂ) (r : ℝ) : Set (Fin n → ℂ) := {z | sq (z - a) ≤ r ^ 2}

lemma sq_eq_euc (z : Fin n → ℂ) : sq z = euc (reV z) ^ 2 + euc (imV z) ^ 2 := by
  rw [euc, euc, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), sq_eq, Finset.sum_add_distrib]
  rfl

lemma reV_sub (z w : Fin n → ℂ) : reV (z - w) = reV z - reV w := by ext i; simp [reV]
lemma imV_sub (z w : Fin n → ℂ) : imV (z - w) = imV z - imV w := by ext i; simp [imV]

lemma eball_re {a z : Fin n → ℂ} {r : ℝ} (hr : 0 ≤ r) (h : z ∈ eball a r) :
    euc (reV z - reV a) ≤ r ∧ euc (imV z - imV a) ≤ r := by
  have h1 : sq (z - a) ≤ r ^ 2 := h
  rw [sq_eq_euc, reV_sub, imV_sub] at h1
  exact ⟨le_of_sq_le_sq (by nlinarith [sq_nonneg (euc (imV z - imV a))]) hr,
    le_of_sq_le_sq (by nlinarith [sq_nonneg (euc (reV z - reV a))]) hr⟩

lemma euc_eq_norm (x : Fin n → ℝ) : euc x = ‖WithLp.toLp 2 x‖ := by
  rw [EuclideanSpace.norm_eq, euc]; simp

lemma euc_add_le (x y : Fin n → ℝ) : euc (x + y) ≤ euc x + euc y := by
  simp only [euc_eq_norm, WithLp.toLp_add]; exact norm_add_le _ _

lemma euc_neg (x : Fin n → ℝ) : euc (-x) = euc x := by simp [euc]

lemma euc_sub_comm (x y : Fin n → ℝ) : euc (x - y) = euc (y - x) := by rw [← euc_neg, neg_sub]

lemma sqrt_sq_triangle (x y : Fin n → ℂ) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hx : sq x ≤ r ^ 2)
    (hy : sq y ≤ s ^ 2) : sq (x - y) ≤ (r + s) ^ 2 := by
  have e : ∀ z : Fin n → ℂ, sq z = ‖WithLp.toLp 2 z‖ ^ 2 := fun z => by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]; rfl
  rw [e] at hx hy ⊢
  have h1 := le_of_sq_le_sq hx hr
  have h2 := le_of_sq_le_sq hy hs
  rw [WithLp.toLp_sub]
  gcongr
  exact (norm_sub_le _ _).trans (by gcongr)

lemma isCompact_eball (a : Fin n → ℂ) (r : ℝ) : IsCompact (eball a r) := isCompact_sq_le a _

/-- Disjoint balls around zeros. -/
theorem packing (n : ℕ) : ∃ c > 0, ∀ (F : (Fin n → ℂ) → ℂ) (Ω D : Set (Fin n → ℂ))
    (μ : Measure (Fin n → ℂ)) (S : Finset (Fin n → ℂ)) (ρ : ℝ), IsOpen Ω → IsPreconnected Ω →
    DifferentiableOn ℂ F Ω → (∃ z ∈ Ω, F z ≠ 0) → IsRieszMeasure (logAbs F) Ω μ → 0 < ρ →
    (∀ a ∈ S, F a = 0) → (∀ a ∈ S, eball a (2 * ρ) ⊆ D) → (∀ a ∈ S, eball a (2 * ρ) ⊆ Ω) →
    (∀ a ∈ S, ∀ b ∈ S, a ≠ b → (4 * ρ) ^ 2 < sq (a - b)) → 
      ENNReal.ofReal (S.card * (c * ρ ^ (2 * n) / ρ ^ 2)) ≤ μ D := by
  classical
  obtain ⟨c, hc, h⟩ := lelong n
  refine ⟨c, hc, fun F Ω D μ S ρ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 => ?_⟩
  have hd : (S : Set (Fin n → ℂ)).PairwiseDisjoint fun a => eball a (2 * ρ) := by
    intro a ha b hb hab
    refine Set.disjoint_left.2 fun z hz1 hz2 => ?_
    have := sqrt_sq_triangle (z - b) (z - a) (by positivity) (by positivity) hz2 hz1
    rw [sub_sub_sub_cancel_left] at this
    have h' := h10 a ha b hb hab
    rw [show 2 * ρ + 2 * ρ = 4 * ρ by ring] at this
    linarith
  have hm : ∀ a ∈ S, MeasurableSet (eball a (2 * ρ)) := fun a _ => (isCompact_eball a _).measurableSet
  calc _ = ∑ _a ∈ S, ENNReal.ofReal (c * ρ ^ (2 * n) / ρ ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_natCast]
    _ ≤ ∑ a ∈ S, μ (eball a (2 * ρ)) := Finset.sum_le_sum fun a ha => by
        have hfin := (h5.finite _ (isCompact_eball a (2 * ρ)) (h9 a ha)).ne
        rw [← ENNReal.ofReal_toReal hfin]
        exact ENNReal.ofReal_le_ofReal (h F Ω μ a ρ h1 h2 h3 h4 h5 h6 (h9 a ha) (h7 a ha))
    _ = μ (⋃ a ∈ S, eball a (2 * ρ)) := (measure_biUnion_finset hd hm).symm
    _ ≤ μ D := measure_mono (iUnion₂_subset h8)

/-- A cone `K' ⋐ K` can be enlarged. -/
lemma enlarge (hK : IsOpenConvexCone K) (hK' : WellInside K' K) : ∃ ε > 0, ∃ K'', WellInside K'' K ∧
    ∀ x ∈ K', x ≠ 0 → ∀ v, ‖v - x‖ < ε * ‖x‖ → v ∈ K'' := by
  set S := closure K' ∩ sphere 0 1 with hS
  have hSc : IsCompact S := (isCompact_sphere _ _).inter_left isClosed_closure
  have hSK : S ⊆ K := fun x hx => hK'.closure_subset ⟨hx.1, fun h => by
    have := hx.2; rw [mem_singleton_iff.1 h] at this; simp at this⟩
  obtain ⟨d, hd, hdK⟩ := hSc.exists_cthickening_subset_open hK.isOpen hSK
  have norma : ∀ x ∈ K', x ≠ 0 → ‖x‖⁻¹ • x ∈ S := fun x hx h0 =>
    ⟨subset_closure (hK'.smul_mem _ (inv_pos.2 (norm_pos_iff.2 h0)) _ hx), by
      simp [norm_smul, (norm_pos_iff.2 h0).ne']⟩
  refine ⟨d / 2, by positivity, K' ∪ {v | ∃ x ∈ K', x ≠ 0 ∧ ‖v - x‖ < d / 2 * ‖x‖},
    ⟨?_, hK'.nonempty.mono subset_union_left, ?_, ?_⟩, fun x hx h0 v hv => Or.inr ⟨x, hx, h0, hv⟩⟩
  · refine hK'.isOpen.union ?_
    have : {v | ∃ x ∈ K', x ≠ 0 ∧ ‖v - x‖ < d / 2 * ‖x‖} =
        ⋃ x ∈ {x | x ∈ K' ∧ x ≠ 0}, ball x (d / 2 * ‖x‖) := by
      ext v; simp [dist_eq_norm, and_assoc]
    rw [this]; exact isOpen_biUnion fun _ _ => isOpen_ball
  · rintro s hs v (hv | ⟨x, hx, h0, hv⟩)
    · exact Or.inl (hK'.smul_mem s hs v hv)
    · refine Or.inr ⟨s • x, hK'.smul_mem s hs x hx, smul_ne_zero hs.ne' h0, ?_⟩
      rw [← smul_sub, norm_smul, norm_smul, Real.norm_of_nonneg hs.le]
      nlinarith
  · rintro v ⟨hv, hv0⟩
    rw [closure_union] at hv
    rcases hv with hv | hv
    · exact hK'.closure_subset ⟨hv, hv0⟩
    have hv0' : 0 < ‖v‖ := norm_pos_iff.2 hv0
    set η := min (‖v‖ / 2) (d / 2 * (‖v‖ / 2 / (1 + d / 2))) with hη
    have hη0 : 0 < η := by positivity
    obtain ⟨w, ⟨x, hx, h0, hw⟩, hvw⟩ := Metric.mem_closure_iff.1 hv η hη0
    have hx0 := norm_pos_iff.2 h0
    rw [dist_eq_norm] at hvw
    have hw1 : ‖v‖ / 2 ≤ ‖w‖ := by
      have := norm_sub_norm_le v w; linarith [min_le_left (‖v‖ / 2) (d / 2 * (‖v‖ / 2 / (1 + d / 2)))]
    have hw2 : ‖w‖ ≤ (1 + d / 2) * ‖x‖ := by
      have := norm_sub_norm_le w x; linarith
    have hx1 : ‖v‖ / 2 / (1 + d / 2) ≤ ‖x‖ := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have hvx : ‖v - x‖ ≤ d * ‖x‖ := by
      have a1 : ‖v - x‖ ≤ ‖v - w‖ + ‖w - x‖ := by
        rw [show v - x = (v - w) + (w - x) by abel]; exact norm_add_le _ _
      have a2 : η ≤ d / 2 * ‖x‖ := (min_le_right _ _).trans (by gcongr)
      linarith
    have : ‖x‖⁻¹ • v ∈ K := by
      refine hdK (mem_cthickening_of_dist_le _ _ _ _ (norma x hx h0) ?_)
      rw [dist_eq_norm, ← smul_sub, norm_smul, norm_inv, norm_norm, inv_mul_le_iff₀ hx0]
      linarith
    have := hK.smul_mem _ hx0 _ this
    rwa [smul_smul, mul_inv_cancel₀ hx0.ne', one_smul] at this

/-- The region of integration in `s_k`. -/
def shellSet (K' : Set (Fin n → ℝ)) (t : ℝ → ℝ) (k : ℕ) : Set (Fin n → ℂ) :=
  {z | reV z ∈ K' ∧ 2 ^ k ≤ euc (reV z) ∧ euc (reV z) < 2 ^ (k + 1) ∧
    euc (imV z) < t (euc (reV z))}

lemma shell_lower (hK' : IsOpen K') {t : ℝ → ℝ} (hpos : ∀ r, 1 ≤ r → 0 < t r)
    (hmono : MonotoneOn t (Ici 1)) (μ : Measure (Fin n → ℂ)) (k : ℕ) :
    ENNReal.ofReal (((2 ^ (k + 1)) ^ n * t (2 ^ (k + 1)) ^ (n - 1))⁻¹) * μ (shellSet K' t k) ≤
      shell μ K' t k := by
  have hk1 : ∀ k : ℕ, (1:ℝ) ≤ 2 ^ k := fun k => one_le_pow₀ one_le_two
  rw [← setLIntegral_const]
  refine setLIntegral_mono' (measurableSet_shell hK' hmono k) fun z hz => ?_
  refine ENNReal.ofReal_le_ofReal ?_
  have a1 := (hk1 k).trans hz.2.1
  have a2 := hmono a1 (hk1 (k + 1)) hz.2.2.1.le
  have a3 := hpos _ a1
  have a4 := hz.2.2.1.le
  have a5 : 0 < euc (reV z) := by linarith
  gcongr

/-- The number of points of `E` in the `k`-th dyadic shell. -/
noncomputable def shellCount (E : Set (Fin n → ℝ)) (k : ℕ) : ℕ :=
  {a ∈ E | 2 ^ k ≤ euc a ∧ euc a < 2 ^ (k + 1)}.ncard

/-- **Corollary 1, uniqueness.** Let `E ⊆ K'` be `h`-separated, and let `e_k` be the number of its
points with `2ᵏ ≤ |a| < 2ᵏ⁺¹`. If `∑ (2⁻ᵏⁿ e_k)² = ∞`, then every bounded analytic function in
`T(K)` that vanishes on `E` is zero. -/
theorem eq_zero_of_vanishing (hK : IsOpenConvexCone K) (hK' : WellInside K' K)
    {E : Set (Fin n → ℝ)} (hE : E ⊆ K') {h : ℝ} (hh : 0 < h)
    (hsep : ∀ a ∈ E, ∀ b ∈ E, a ≠ b → h ≤ euc (a - b))
    (hdiv : ¬ Summable fun k => ((shellCount E k : ℝ) / 2 ^ (k * n)) ^ 2)
    {F : (Fin n → ℂ) → ℂ} (hF : DifferentiableOn ℂ F (Tube K))
    (hb : ∃ M, ∀ z ∈ Tube K, ‖F z‖ ≤ M) (h0 : ∀ a ∈ E, F (cpx a 0) = 0) :
    ∀ z ∈ Tube K, F z = 0 := by
  classical
  by_contra! hcon
  refine hdiv ?_
  obtain ⟨M, hM⟩ := hb
  set M' := max M 1 with hM'
  have hM0 : 0 < M' := lt_max_of_lt_right one_pos
  set G : (Fin n → ℂ) → ℂ := fun z => F z * ((M' : ℂ))⁻¹ with hG
  have hG1 : DifferentiableOn ℂ G (Tube K) := hF.mul_const _
  have hG2 : ∀ z ∈ Tube K, ‖G z‖ ≤ 1 := fun z hz => by
    rw [hG, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hM0.le, ← div_eq_mul_inv,
      div_le_one hM0]
    exact (hM z hz).trans (le_max_left _ _)
  have hG3 : ∃ z ∈ Tube K, G z ≠ 0 := by
    obtain ⟨z, hz, h1⟩ := hcon
    exact ⟨z, hz, mul_ne_zero h1 (inv_ne_zero (by exact_mod_cast hM0.ne'))⟩
  have hG0 : ∀ a ∈ E, G (cpx a 0) = 0 := fun a ha => by simp [hG, h0 a ha]
  have hP := classP_logAbs hK.isOpen hG1 hG2 hG3
  have hTo := isOpen_tube hK.isOpen
  have hTp := (convex_tube hK.convex).isPreconnected
  obtain ⟨μ, hμ⟩ := exists_riesz hTo hTp hP.psh hP.ne_bot
  obtain ⟨ε, hε, K'', hK'', hnear⟩ := enlarge hK hK'
  have hsq := shell_sq_summable (t := fun _ => 1) hK hK'' hP hμ (fun _ _ => one_pos)
    (fun _ _ _ _ _ => le_rfl) ⟨1, by simp⟩ (by
      have := (integrableOn_Ioi_rpow_of_lt (show (-3:ℝ) < -1 by norm_num) one_pos)
      rw [integrableOn_Ici_iff_integrableOn_Ioi]
      refine this.congr_fun (fun r hr => ?_) measurableSet_Ioi
      have hr0 : 0 < r := one_pos.trans hr
      dsimp only
      rw [Real.rpow_neg hr0.le, one_pow, one_div]; norm_num)
  set s : ℕ → ℝ := fun k => (shell μ K'' (fun _ => 1) k).toReal with hs
  have sfin : ∀ k, shell μ K'' (fun _ => 1) k ≠ ⊤ := fun k hk => by
    have := ENNReal.ne_top_of_tsum_ne_top hsq.ne k
    rw [hk] at this; simp at this
  have ssum : Summable fun k => s k ^ 2 := by
    have := ENNReal.summable_toReal hsq.ne
    simpa only [ENNReal.toReal_pow] using this
  obtain ⟨c, hc, hpack⟩ := packing n
  set ρ := min (1/4) (h / 5) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ ≤ 1/4 := min_le_left _ _
  have hρ2 : ρ ≤ h / 5 := min_le_right _ _
  set κ := c * ρ ^ (2 * n) / ρ ^ 2 with hκ
  have hκ0 : 0 < κ := by positivity
  -- the main inequality
  have main : ∀ k : ℕ, 1 ≤ k → 2 * √n < ε * 2 ^ (k + 1) → (shellCount E (k + 1) : ℝ) * κ ≤
      (2 ^ (k + 3)) ^ n * (s k + s (k + 1) + s (k + 2)) := by
    intro k hk hke
    have p1 : (1:ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
    set D := shellSet K'' (fun _ => 1) k ∪ shellSet K'' (fun _ => 1) (k + 1) ∪
      shellSet K'' (fun _ => 1) (k + 2) with hD
    have hDm : μ D ≤ ENNReal.ofReal ((2 ^ (k + 3)) ^ n * (s k + s (k + 1) + s (k + 2))) := by
      have each : ∀ j ≤ k + 2, μ (shellSet K'' (fun _ => 1) j) ≤
          ENNReal.ofReal ((2 ^ (k + 3)) ^ n * s j) := fun j hj => by
        have h1 := shell_lower hK''.isOpen (t := fun _ => 1) (fun _ _ => one_pos)
          (fun _ _ _ _ _ => le_rfl) μ j
        rw [one_pow, mul_one, ENNReal.ofReal_inv_of_pos (by positivity), mul_comm,
          ← div_eq_mul_inv, ENNReal.div_le_iff_le_mul (Or.inl (by simp)) (Or.inl (by simp))] at h1
        refine h1.trans ?_
        rw [← ENNReal.ofReal_toReal (sfin j), ← ENNReal.ofReal_mul (by positivity), mul_comm]
        refine ENNReal.ofReal_le_ofReal ?_
        have : (2:ℝ) ^ (j + 1) ≤ 2 ^ (k + 3) := pow_le_pow_right₀ one_le_two (by omega)
        gcongr
      have sn : ∀ j, 0 ≤ s j := fun j => ENNReal.toReal_nonneg
      refine (measure_union_le _ _).trans ((add_le_add ((measure_union_le _ _).trans (add_le_add
        (each _ (by omega)) (each _ (by omega)))) (each _ le_rfl)).trans (le_of_eq ?_))
      rw [← ENNReal.ofReal_add, ← ENNReal.ofReal_add]
      · congr 1; ring
      all_goals positivity
    have rhs0 : 0 ≤ (2 ^ (k + 3) : ℝ) ^ n * (s k + s (k + 1) + s (k + 2)) := by
      have sn : ∀ j, 0 ≤ s j := fun j => ENNReal.toReal_nonneg
      have := sn k; have := sn (k+1); have := sn (k+2); positivity
    rw [shellCount]
    set Ek := {a ∈ E | 2 ^ (k + 1) ≤ euc a ∧ euc a < 2 ^ (k + 1 + 1)} with hEk
    by_cases hfin : Ek.Finite
    swap
    · rw [Set.Infinite.ncard hfin]; simpa using rhs0
    set S := hfin.toFinset.image fun a => cpx a 0 with hS
    have hScard : S.card = Ek.ncard := by
      rw [hS, Finset.card_image_of_injective _ fun a b hab => by
        have := congrArg reV hab; simpa using this, Set.ncard_eq_toFinset_card _ hfin]
    have mem : ∀ z ∈ S, ∃ a ∈ Ek, z = cpx a 0 := fun z hz => by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hz
      exact ⟨a, hfin.mem_toFinset.1 ha, rfl⟩
    have sub1 : ∀ a ∈ S, eball a (2 * ρ) ⊆ D := by
      intro z hz w hw
      obtain ⟨a, ha, rfl⟩ := mem z hz
      obtain ⟨b1, b2⟩ := eball_re (by positivity) hw
      rw [reV_cpx] at b1; rw [imV_cpx, sub_zero] at b2
      have ha0 : a ≠ 0 := fun h' => by
        have h2 := ha.2.1
        rw [h'] at h2; simp [euc] at h2
        exact absurd h2 (not_le.2 (by positivity))
      have c1 : euc (reV w) ≤ euc a + 1/2 := by
        have := euc_add_le (reV w - a) a; rw [sub_add_cancel] at this; linarith
      have c2 : euc a ≤ euc (reV w) + 1/2 := by
        have := euc_add_le (a - reV w) (reV w); rw [sub_add_cancel, euc_sub_comm] at this; linarith
      have c3 := ha.2.1; have c4 := ha.2.2
      have inK : reV w ∈ K'' := by
        refine hnear a (hE ha.1) ha0 _ ((norm_le_euc _).trans_lt (b1.trans_lt ?_))
        have hn : 0 < √(n:ℝ) := by
          refine Real.sqrt_pos.2 ?_
          rcases Nat.eq_zero_or_pos n with h' | h'
          · subst h'; exact absurd (Subsingleton.elim a 0) ha0
          · exact_mod_cast h'
        have h1 : 2 ^ (k + 1) ≤ √n * ‖a‖ := c3.trans (euc_le a)
        have h2 : 2 * √n < ε * (√n * ‖a‖) := hke.trans_le (by gcongr)
        have h3 : 2 < ε * ‖a‖ := by
          by_contra h'; push Not at h'
          nlinarith
        linarith
      have im : euc (imV w) < 1 := by linarith
      have e1 : (2:ℝ) ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
      have e2 : (2:ℝ) ^ (k + 1 + 1) = 4 * 2 ^ k := by rw [pow_succ, pow_succ]; ring
      have e3 : (2:ℝ) ^ (k + 2 + 1) = 8 * 2 ^ k := by rw [pow_succ, pow_succ, pow_succ]; ring
      rcases lt_or_ge (euc (reV w)) (2 ^ (k + 1)) with h1 | h1
      · exact Or.inl (Or.inl ⟨inK, by linarith, h1, im⟩)
      rcases lt_or_ge (euc (reV w)) (2 ^ (k + 1 + 1)) with h2 | h2
      · exact Or.inl (Or.inr ⟨inK, h1, h2, im⟩)
      · exact Or.inr ⟨inK, h2, by rw [e3]; linarith, im⟩
    have sub2 : ∀ a ∈ S, eball a (2 * ρ) ⊆ Tube K := fun a ha z hz => by
      have hzK : reV z ∈ K'' ∧ reV z ≠ 0 := by
        have pz : ∀ j, z ∈ shellSet K'' (fun _ => 1) j → reV z ∈ K'' ∧ reV z ≠ 0 := fun j h' =>
          ⟨h'.1, fun h2 => by
            have := h'.2.1; rw [h2] at this; simp [euc] at this
            exact absurd this (not_le.2 (by positivity))⟩
        rcases sub1 a ha hz with (h' | h') | h' <;> exact pz _ h'
      exact hK''.closure_subset ⟨subset_closure hzK.1, hzK.2⟩
    have := hpack G (Tube K) D μ S ρ hTo hTp hG1 hG3 hμ hρ0 (fun z hz => by
      obtain ⟨a, ha, rfl⟩ := mem z hz; exact hG0 a ha.1) sub1 sub2 (fun z hz w hw hzw => by
      obtain ⟨a, ha, rfl⟩ := mem z hz; obtain ⟨b, hb', rfl⟩ := mem w hw
      have hab : a ≠ b := fun h' => hzw (by rw [h'])
      have h1 := hsep a ha.1 b hb'.1 hab
      rw [sq_eq_euc, reV_sub, imV_sub]
      simp only [reV_cpx, imV_cpx, sub_self]
      have h2 : euc (0 : Fin n → ℝ) = 0 := by simp [euc]
      rw [h2]
      nlinarith)
    have h1 := this.trans hDm
    rw [ENNReal.ofReal_le_ofReal_iff rhs0, hScard] at h1
    exact h1
  -- summation
  set C := 2 ^ (2 * n) / κ with hC
  have final : ∀ k : ℕ, 1 ≤ k → 2 * √n < ε * 2 ^ (k + 1) →
      ((shellCount E (k + 1) : ℝ) / 2 ^ ((k + 1) * n)) ^ 2 ≤
        3 * C ^ 2 * (s k ^ 2 + s (k + 1) ^ 2 + s (k + 2) ^ 2) := by
    intro k hk hke
    have h1 := main k hk hke
    have h2 : (shellCount E (k + 1) : ℝ) / 2 ^ ((k + 1) * n) ≤ C * (s k + s (k + 1) + s (k + 2)) := by
      rw [hC, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hκ0]
      refine h1.trans (le_of_eq ?_)
      rw [← pow_mul, show (k + 3) * n = 2 * n + (k + 1) * n by ring, pow_add]; ring
    calc _ ≤ (C * (s k + s (k + 1) + s (k + 2))) ^ 2 := by gcongr
      _ = C ^ 2 * (s k + s (k + 1) + s (k + 2)) ^ 2 := by ring
      _ ≤ C ^ 2 * (3 * (s k ^ 2 + s (k + 1) ^ 2 + s (k + 2) ^ 2)) := by
          gcongr
          nlinarith [sq_nonneg (s k - s (k + 1)), sq_nonneg (s k - s (k + 2)),
            sq_nonneg (s (k + 1) - s (k + 2))]
      _ = _ := by ring
  have big : ∀ᶠ k : ℕ in atTop, 2 * √n < ε * 2 ^ (k + 1) := by
    have : Tendsto (fun k : ℕ => ε * (2:ℝ) ^ (k + 1)) atTop atTop :=
      ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (tendsto_add_atTop_nat 1)).const_mul_atTop hε
    exact this.eventually_gt_atTop _
  obtain ⟨N, hN⟩ := eventually_atTop.1 (big.and (eventually_ge_atTop 1))
  have sm : Summable fun k => 3 * C ^ 2 * (s (k + N) ^ 2 + s (k + N + 1) ^ 2 + s (k + N + 2) ^ 2) := by
    have a1 := (summable_nat_add_iff N).2 ssum
    have a2 := (summable_nat_add_iff (N + 1)).2 ssum
    have a3 := (summable_nat_add_iff (N + 2)).2 ssum
    exact (((a1.add a2).add a3).mul_left _)
  refine (summable_nat_add_iff (N + 1)).1 (sm.of_nonneg_of_le (fun _ => sq_nonneg _) fun k => ?_)
  obtain ⟨b1, b2⟩ := hN (k + N) (by omega)
  exact final (k + N) b2 b1

end BerndtssonZeros
