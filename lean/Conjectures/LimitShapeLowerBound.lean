import Conjectures.LimitShapeLower
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Soundness of the lower certificate

Almost surely, every long chain of tiles has a small proportion of bad tiles. So every path to a
distant point costs almost as much as the gauge prescribes.
-/

namespace LimitShapes

open MeasureTheory ProbabilityTheory Filter Topology AhlbergHoffman AhlbergHoffman.Shape
open scoped NNReal ENNReal

/-! ### Chains with many bad tiles -/

/-- The points from which the steps of a chain depart. -/
def deps : ℤ × ℤ → List (ℤ × ℤ) → List (ℤ × ℤ)
  | _, [] => []
  | z, a :: l => z :: deps (z + a) l

theorem length_deps : ∀ (l : List (ℤ × ℤ)) z, (deps z l).length = l.length
  | [], _ => rfl
  | _ :: l, _ => congrArg (· + 1) (length_deps l _)

/-- The sequences of `k` increments of sup norm at most `M`. -/
def incs (M : ℕ) : ℕ → Finset (List (ℤ × ℤ))
  | 0 => {[]}
  | k + 1 => Finset.image₂ List.cons (box M) (incs M k)

theorem card_incs (M : ℕ) : ∀ k, (incs M k).card ≤ ((2 * M + 1) ^ 2) ^ k
  | 0 => by simp [incs]
  | k + 1 => by
    refine (Finset.card_image₂_le _ _ _).trans ?_
    rw [card_box, pow_succ, mul_comm]
    exact Nat.mul_le_mul_right _ (card_incs M k)

theorem length_of_mem_incs {M : ℕ} : ∀ {k : ℕ} {l : List (ℤ × ℤ)}, l ∈ incs M k → l.length = k
  | 0, l, h => by simp only [incs, Finset.mem_singleton] at h; simp [h]
  | k + 1, l, h => by
    obtain ⟨a, _, l', hl', rfl⟩ := Finset.mem_image₂.1 h
    exact congrArg (· + 1) (length_of_mem_incs hl')

theorem exists_incs {M : ℕ} {z z' : ℤ × ℤ} (q : (tileGraph M).Walk z z') :
    ∃ l ∈ incs M q.length, (q.darts.map fun d => d.fst) = deps z l := by
  induction q with
  | nil => exact ⟨[], by simp [incs], rfl⟩
  | @cons u v w hadj q ih =>
    obtain ⟨l, h1, h2⟩ := ih
    refine ⟨(v - u) :: l, Finset.mem_image₂_of_mem (mem_box hadj.2.le) h1, ?_⟩
    simp only [SimpleGraph.Walk.darts_cons, List.map_cons, h2, deps, add_sub_cancel]

/-- All tiles have the same residues modulo `2M + 1`. -/
def SameColor (M : ℕ) (T : Finset (ℤ × ℤ)) : Prop :=
  ∀ z ∈ T, ∀ z' ∈ T, z.1 % (2 * M + 1 : ℤ) = z'.1 % (2 * M + 1) ∧
    z.2 % (2 * M + 1 : ℤ) = z'.2 % (2 * M + 1)

open Classical in
/-- Some chain of `k` steps from the origin has at least `k/m` bad departures of one color. -/
def Many (h : ℤ × ℤ → ℚ≥0) (ρ : ℚ≥0) (L M m k : ℕ) : Set Config :=
  ⋃ l ∈ incs M k, ⋃ T ∈ (deps 0 l).toFinset.powerset.filter
    fun T => SameColor M T ∧ k ≤ m * T.card, ⋂ z ∈ T, {ω | Bad h ρ L M ω z}

variable {h : ℤ × ℤ → ℚ≥0} {ρ : ℚ≥0} {L M m : ℕ}

theorem law_many_le (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] (hL : 0 < L)
    (hp : lowProb ν (lowList h ρ L M) ≤ ((4 * (2 * M + 1) ^ 2 : ℝ≥0∞)⁻¹) ^ m) (k : ℕ) :
    law ν (Many h ρ L M m k) ≤ 2⁻¹ ^ k := by
  classical
  set D : ℝ≥0∞ := (2 * M + 1) ^ 2 with hD
  have hD1 : (1 : ℝ≥0∞) ≤ D := by rw [hD]; exact one_le_pow₀ (by simp)
  have hDt : D ≠ ∞ := by rw [hD]; finiteness
  have hq : (4 * D)⁻¹ ≤ 1 := ENNReal.inv_le_one.2 (hD1.trans (le_mul_of_one_le_left' (by norm_num)))
  have hT : ∀ l ∈ incs M k, law ν (⋃ T ∈ (deps 0 l).toFinset.powerset.filter
      fun T => SameColor M T ∧ k ≤ m * T.card, ⋂ z ∈ T, {ω | Bad h ρ L M ω z}) ≤
        2 ^ k * (4 * D)⁻¹ ^ k := by
    intro l hl
    refine (measure_biUnion_finset_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ ((4 * D)⁻¹ ^ k) fun T hT => ?_).trans ?_
    · obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hT
      rw [law_all_bad ν hL T h1]
      refine (pow_le_pow_left' hp _).trans ?_
      rw [← pow_mul]
      exact pow_le_pow_right_of_le_one' hq h2
    · rw [nsmul_eq_mul]
      gcongr
      have h1 : ((deps 0 l).toFinset.powerset.filter
          fun T => SameColor M T ∧ k ≤ m * T.card).card ≤ 2 ^ k := by
        refine (Finset.card_filter_le _ _).trans ?_
        rw [Finset.card_powerset]
        refine Nat.pow_le_pow_right two_pos ((List.toFinset_card_le _).trans ?_)
        rw [length_deps, length_of_mem_incs hl]
      exact_mod_cast h1
  refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ hT).trans ?_)
  have h2 : ((incs M k).card : ℝ≥0∞) ≤ D ^ k := by rw [hD]; exact_mod_cast card_incs M k
  have h3 : D * (2 * (4 * D)⁻¹) = 2⁻¹ := by
    have hD0 : D ≠ 0 := (zero_lt_one.trans_le hD1).ne'
    rw [ENNReal.mul_inv (by simp) (by simp), show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_inv (by simp) (by simp)]
    calc D * (2 * (2⁻¹ * 2⁻¹ * D⁻¹)) = (D * D⁻¹) * (2 * 2⁻¹) * 2⁻¹ := by ring
      _ = 2⁻¹ := by
        rw [ENNReal.mul_inv_cancel hD0 hDt, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul,
          one_mul]
  rw [nsmul_eq_mul, ← h3, mul_pow, mul_pow]
  gcongr

theorem ae_not_many (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] (hL : 0 < L)
    (hp : lowProb ν (lowList h ρ L M) ≤ ((4 * (2 * M + 1) ^ 2 : ℝ≥0∞)⁻¹) ^ m) :
    ∀ᵐ ω ∂law ν, ∀ᶠ k in atTop, ω ∉ Many h ρ L M m k := by
  refine ae_eventually_notMem (ne_top_of_le_ne_top ?_
    (ENNReal.tsum_le_tsum fun k => law_many_le ν hL hp k))
  rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
  exact ENNReal.ofNat_ne_top

open Classical in
/-- Without many bad tiles of one color, few departures are bad. -/
theorem card_bad_le {ω : Config} {z' : ℤ × ℤ} (q : (tileGraph M).Walk 0 z')
    (hω : ω ∉ Many h ρ L M m q.length) :
    m * ((q.darts.map fun d => d.fst).toFinset.filter fun z => Bad h ρ L M ω z).card ≤
      (2 * M + 1) ^ 2 * q.length := by
  set B := (q.darts.map fun d => d.fst).toFinset.filter fun z => Bad h ρ L M ω z
  let col : ℤ × ℤ → ℤ × ℤ := fun z => (z.1 % (2 * M + 1), z.2 % (2 * M + 1))
  let C : Finset (ℤ × ℤ) := Finset.Ico 0 (2 * M + 1 : ℤ) ×ˢ Finset.Ico 0 (2 * M + 1 : ℤ)
  have hC : C.card = (2 * M + 1) ^ 2 := by
    simp only [C, Finset.card_product, Int.card_Ico, sub_zero, pow_two]
    norm_cast
  have hm : ∀ z ∈ B, col z ∈ C := fun z _ => by
    have hM : (0 : ℤ) < 2 * M + 1 := by positivity
    simp only [C, col, Finset.mem_product, Finset.mem_Ico]
    exact ⟨⟨Int.emod_nonneg _ hM.ne', Int.emod_lt_of_pos _ hM⟩,
      Int.emod_nonneg _ hM.ne', Int.emod_lt_of_pos _ hM⟩
  rw [Finset.card_eq_sum_card_fiberwise hm, Finset.mul_sum, ← hC, ← smul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun c _ => ?_
  by_contra hc
  obtain ⟨l, hl, hd⟩ := exists_incs q
  refine hω (Set.mem_biUnion hl (Set.mem_biUnion (x := B.filter fun z => col z = c) ?_ ?_))
  · refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 fun z hz => ?_, ?_,
      (not_le.1 hc).le⟩)
    · rw [← hd]
      exact (Finset.mem_filter.1 (Finset.mem_filter.1 hz).1).1
    · intro z hz z' hz'
      have := (Finset.mem_filter.1 hz).2.trans (Finset.mem_filter.1 hz').2.symm
      exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
  · exact Set.mem_iInter₂.2 fun z hz => (Finset.mem_filter.1 (Finset.mem_filter.1 hz).1).2

/-! ### The cost of a chain -/

theorem sum_le_sum_add_filter {δ : Type*} (p : δ → Prop) [DecidablePred p] {f g : δ → ℝ} {c : ℝ} :
    ∀ ds : List δ, (∀ d ∈ ds, f d ≤ g d + if p d then c else 0) →
      (ds.map f).sum ≤ (ds.map g).sum + c * (ds.filter p).length
  | [], _ => by simp
  | d :: ds, hd => by
    have h1 := sum_le_sum_add_filter p ds fun e he => hd e (List.mem_cons_of_mem _ he)
    have h2 := hd d List.mem_cons_self
    by_cases hp : p d
    · simp only [hp, ite_true] at h2
      simp only [List.map_cons, List.sum_cons, List.filter_cons, hp, decide_true, ite_true,
        List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith
    · simp only [hp, ite_false, add_zero] at h2
      simp only [List.map_cons, List.sum_cons, List.filter_cons, hp, decide_false,
        Bool.false_eq_true, ite_false]
      linarith

variable {a b : ℚ≥0}

theorem IsGauge.map_zero (hg : IsGauge h a b) : h 0 = 0 := by
  have := hg.nsmul 0 0
  simpa using this

theorem gauge_le_sum (hg : IsGauge h a b) {z z' : ℤ × ℤ} (q : (tileGraph M).Walk z z') :
    ((h (z' - z) : ℚ≥0) : ℝ) ≤ (q.darts.map fun d => ((h (d.snd - d.fst) : ℚ≥0) : ℝ)).sum := by
  induction q with
  | nil => simp [hg.map_zero]
  | @cons u v w hadj q ih =>
    rw [SimpleGraph.Walk.darts_cons, List.map_cons, List.sum_cons]
    have h1 := hg.add_le (v - u) (w - v)
    rw [show v - u + (w - v) = w - u by abel] at h1
    have h2 : ((h (w - u) : ℚ≥0) : ℝ) ≤ (h (v - u) : ℚ≥0) + (h (w - v) : ℚ≥0) := by
      exact_mod_cast h1
    linarith

theorem length_mul_le_sum (hg : IsGauge h a b) {z z' : ℤ × ℤ} (q : (tileGraph M).Walk z z') :
    (q.length : ℝ) * (a * M) ≤ (q.darts.map fun d => ((h (d.snd - d.fst) : ℚ≥0) : ℝ)).sum := by
  induction q with
  | nil => simp
  | @cons u v w hadj q ih =>
    rw [SimpleGraph.Walk.darts_cons, List.map_cons, List.sum_cons, SimpleGraph.Walk.length_cons]
    have h1 := hg.lower (v - u)
    rw [hadj.2] at h1
    have h2 : ((a : ℝ) * M) ≤ (h (v - u) : ℚ≥0) := by exact_mod_cast h1
    push_cast
    linarith

theorem supNorm_walk_le {z z' : ℤ × ℤ} (q : (tileGraph M).Walk z z') :
    supNorm (z' - z) ≤ q.length * M := by
  induction q with
  | nil => simp [supNorm]
  | @cons u v w hadj q ih =>
    have h1 := supNorm_add_le (v - u) (w - v)
    rw [show v - u + (w - v) = w - u by abel, hadj.2] at h1
    rw [SimpleGraph.Walk.length_cons, add_mul, one_mul]
    omega

open Classical in
/-- Every path to a distant point costs almost the gauge of the point. -/
theorem gauge_le_walkCost (hg : IsGauge h a b) (ha : 0 < a) (hL : 0 < L) (hM : 0 < M) {η : ℚ≥0}
    (hη : b * (2 * M + 1) ^ 2 ≤ m * η * a) (hη1 : η ≤ 1) {ω : Config} {k₀ : ℕ}
    (hω : ∀ k ≥ k₀, ω ∉ Many h ρ L M m k) {x : ℤ × ℤ} (hx : L * (k₀ * M) + M * L ≤ supNorm x)
    (p : grid.Walk 0 x) :
    (ρ : ℝ) * (1 - η) * ((h x : ℚ≥0) - b * (M * L)) ≤ (walkCost ω p : ℝ) := by
  obtain ⟨l, hl1, -, -, hl2⟩ := exists_steps p
  let φ : ℤ × ℤ → ℤ × ℤ → ℝ≥0 := fun z w =>
    if Bad h ρ L M ω z then 0 else ((ρ * L * h (w - z) : ℚ≥0) : ℝ≥0)
  obtain ⟨z', q, hq1, hq2⟩ := exists_chain hL hM (coord ω) φ (fun z x l h1 h2 h3 => by
      by_cases hb : Bad h ρ L M ω z
      · simp [φ, hb]
      · simp only [φ, hb, ite_false]
        exact le_cost_of_not_bad hL h1 h2 h3 hb) l 0 0 []
    (by simp only [InTile, Prod.fst_zero, Prod.snd_zero]; omega)
    (fun y hy => by
      rw [verts, List.mem_singleton] at hy
      subst hy
      simp only [smul_zero, sub_zero, supNorm, Prod.fst_zero, Prod.snd_zero, Int.natAbs_zero,
        max_self]
      positivity)
  rw [List.nil_append, hl1] at hq1
  rw [List.nil_append, hl2] at hq2
  replace hq2 := (sum_bypass_le q φ).trans hq2
  set r := q.bypass
  have hrp : r.IsPath := q.bypass_isPath
  -- the chain is long
  have hz' : L * (k₀ * M) ≤ L * supNorm z' := by
    have h1 := supNorm_add_le (x - L • z') (L • z')
    rw [sub_add_cancel, supNorm_nsmul] at h1
    omega
  have hk : k₀ ≤ r.length := by
    have h1 := supNorm_walk_le r
    rw [sub_zero] at h1
    exact le_of_mul_le_mul_right ((le_of_mul_le_mul_left hz' hL).trans h1) hM
  have hcard := card_bad_le r (hω _ hk)
  -- compare the sum over good tiles with the full sum
  set S := (r.darts.map fun d => ((h (d.snd - d.fst) : ℚ≥0) : ℝ)).sum
  set c := (r.darts.filter fun d => Bad h ρ L M ω d.fst).length
  have hc : m * c ≤ (2 * M + 1) ^ 2 * r.length := by
    have hn : (r.darts.map fun d => d.fst).Nodup :=
      hrp.support_nodup.sublist (by
        rw [← SimpleGraph.Walk.map_fst_darts_append]; exact List.sublist_append_left _ _)
    have h1 : c = ((r.darts.map fun d => d.fst).toFinset.filter
        fun z => Bad h ρ L M ω z).card := by
      have h2 : (r.darts.map fun d => d.fst).toFinset.filter (fun z => Bad h ρ L M ω z) =
          ((r.darts.map fun d => d.fst).filter fun z => Bad h ρ L M ω z).toFinset := by
        ext y; simp
      rw [h2, List.toFinset_card_of_nodup (hn.filter _), List.filter_map, List.length_map]
      rfl
    rw [h1]; exact hcard
  have hsum : (ρ : ℝ) * L * S ≤ (r.darts.map fun d => (φ d.fst d.snd : ℝ)).sum +
      ρ * L * (b * M) * c := by
    have h1 := sum_le_sum_add_filter (fun d => Bad h ρ L M ω d.fst)
      (f := fun d => (ρ : ℝ) * L * (h (d.snd - d.fst) : ℚ≥0))
      (g := fun d => (φ d.fst d.snd : ℝ)) (c := ρ * L * (b * M)) r.darts (fun d _ => by
        by_cases hb : Bad h ρ L M ω d.fst
        · simp only [φ, hb, ite_true, NNReal.coe_zero, zero_add]
          have h2 := hg.upper (d.snd - d.fst)
          rw [d.adj.2] at h2
          have h3 : ((h (d.snd - d.fst) : ℚ≥0) : ℝ) ≤ b * M := by exact_mod_cast h2
          gcongr
        · simp only [φ, hb, ite_false, add_zero]
          push_cast
          exact le_rfl)
    rwa [List.sum_map_mul_left] at h1
  have hS1 := length_mul_le_sum hg r
  have hS2 := gauge_le_sum hg r
  rw [sub_zero] at hS2
  have hbS : (b : ℝ) * M * c ≤ η * S := by
    have hm : 0 < m := by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · have hb0 : b * (2 * M + 1) ^ 2 = 0 := le_antisymm (by simpa using hη) zero_le
        have hb1 : b = 0 := (mul_eq_zero.1 hb0).resolve_right (by positivity)
        have h1 := (hg.lower (1, 0)).trans (hg.upper (1, 0))
        rw [hb1, zero_mul] at h1
        exact absurd h1 (not_le.2 (by simp [supNorm, ha]))
      · exact hm
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have e1 : (m : ℝ) * c ≤ (2 * M + 1) ^ 2 * r.length := by exact_mod_cast hc
    have e2 : (b : ℝ) * (2 * M + 1) ^ 2 ≤ m * η * a := by exact_mod_cast hη
    have e3 : (m : ℝ) * (b * M * c) ≤ m * (η * S) := by
      calc (m : ℝ) * (b * M * c) = b * M * (m * c) := by ring
        _ ≤ b * M * ((2 * M + 1) ^ 2 * r.length) := by gcongr
        _ = (b * (2 * M + 1) ^ 2) * (M * r.length) := by ring
        _ ≤ (m * η * a) * (M * r.length) := by gcongr
        _ = m * η * (r.length * (a * M)) := by ring
        _ ≤ m * η * S := by gcongr
        _ = m * (η * S) := by ring
    exact le_of_mul_le_mul_left e3 hm'
  have hq2' : (r.darts.map fun d => (φ d.fst d.snd : ℝ)).sum ≤ (walkCost ω p : ℝ) := by
    have := NNReal.coe_le_coe.2 hq2
    refine le_trans (le_of_eq ?_) this
    rw [NNReal.coe_list_sum, List.map_map]
    rfl
  have hxz : ((h x : ℚ≥0) : ℝ) - b * (M * L) ≤ L * S := by
    have h1 := hg.add_le (L • z') (x - L • z')
    rw [add_sub_cancel, hg.nsmul] at h1
    have h2 := hg.upper (x - L • z')
    have h3 : b * (supNorm (x - L • z') : ℚ≥0) ≤ b * (M * L) := by gcongr; exact_mod_cast hq1
    have h4 : ((h x : ℚ≥0) : ℝ) ≤ L * (h z' : ℚ≥0) + b * (M * L) := by
      exact_mod_cast h1.trans (add_le_add_right (h2.trans h3) _)
    have h5 : (L : ℝ) * (h z' : ℚ≥0) ≤ L * S := by gcongr
    linarith
  have hη1' : (0 : ℝ) ≤ 1 - η := sub_nonneg.2 (by exact_mod_cast hη1)
  calc (ρ : ℝ) * (1 - η) * ((h x : ℚ≥0) - b * (M * L)) ≤ ρ * (1 - η) * (L * S) := by gcongr
    _ = ρ * L * S - ρ * L * (η * S) := by ring
    _ ≤ ρ * L * S - ρ * L * (b * M * c) := by gcongr
    _ ≤ (r.darts.map fun d => (φ d.fst d.snd : ℝ)).sum := by linarith
    _ ≤ _ := hq2'

/-- **Soundness of the lower certificate.** -/
theorem gauge_le_of_low (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] (hg : IsGauge h a b)
    (ha : 0 < a) (hL : 0 < L) (hM : 0 < M) {η : ℚ≥0}
    (hη : b * (2 * M + 1) ^ 2 ≤ m * η * a) (hη1 : η ≤ 1)
    (hp : lowProb ν (lowList h ρ L M) ≤ ((4 * (2 * M + 1) ^ 2 : ℝ≥0∞)⁻¹) ^ m)
    {z : ℤ × ℤ} (hz : z ≠ 0) {t : ℝ}
    (ht : ∀ᵐ ω ∂law ν, Tendsto (fun n : ℕ => (passageTime ω 0 (n • z) : ℝ) / n) atTop (𝓝 t)) :
    (ρ : ℝ) * (1 - η) * (h z : ℚ≥0) ≤ t := by
  obtain ⟨ω, hω, hlim⟩ := ((ae_not_many ν hL hp).and ht).exists
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 hω
  have hz1 : 1 ≤ supNorm z := by
    by_contra hc
    refine hz ?_
    simp only [supNorm] at hc
    ext <;> simp <;> omega
  have hlow : Tendsto (fun n : ℕ => (ρ : ℝ) * (1 - η) * ((h z : ℚ≥0) - b * (M * L) / n)) atTop
      (𝓝 ((ρ : ℝ) * (1 - η) * ((h z : ℚ≥0) - 0))) :=
    (tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat _)).const_mul _
  rw [sub_zero] at hlow
  refine le_of_tendsto_of_tendsto hlow hlim ?_
  filter_upwards [eventually_ge_atTop (L * (k₀ * M) + M * L + 1)] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [le_div_iff₀ hn0]
  have hwalk : ∀ p : grid.Walk 0 (n • z),
      (ρ : ℝ) * (1 - η) * ((h (n • z) : ℚ≥0) - b * (M * L)) ≤ (walkCost ω p : ℝ) := fun p =>
    gauge_le_walkCost hg ha hL hM hη hη1 hk₀ (by
      rw [supNorm_nsmul]
      nlinarith) p
  have hinf : (ρ : ℝ) * (1 - η) * ((h (n • z) : ℚ≥0) - b * (M * L)) ≤
      (passageTime ω 0 (n • z) : ℝ) := by
    rw [passageTime, NNReal.coe_iInf]
    have : Nonempty (grid.Walk 0 (n • z)) := nonempty_walk _ _
    exact le_ciInf hwalk
  refine le_trans (le_of_eq ?_) hinf
  rw [hg.nsmul]
  push_cast
  field_simp

end LimitShapes
