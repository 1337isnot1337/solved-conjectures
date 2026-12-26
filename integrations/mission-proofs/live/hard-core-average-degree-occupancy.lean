import Mathlib
import Definitions.Def_Prove2MeAverageDegreeOccupancy


/-!
# Buys–van den Heuvel–Kang: pointwise average-degree occupancy bound (Conjecture 12 redux)

For a finite nonempty triangle-free graph `G` with average degree `d` and fugacity
`0 < t ≤ 1`, the hard-core occupancy fraction `α(t) = E_t|I| / |V(G)|` satisfies
`α(t) ≥ (W(td) - W(2t)) / (d - 2)` (continuous value `t e^{-W(2t)}/(1+W(2t))` at `d = 2`),
where `W` is the nonnegative inverse of `x ↦ x e^x`.

The proof follows `results/buys-van-den-heuvel-kang-occupancy/POINTWISE.md` and the variance
section of `PROOF.md`:

* `toggle`, `Y_zero`, `sum_wMS`, `sum_wSS`: single-vertex scores and covariance identities;
* `Z_star`, `Tv_eq`: conditioning on the closed neighbourhood of a vertex (triangle-free star);
* `tangent_ineq`, `sum_Tv_le`: the Jensen step (via the tangent line of the concave function);
* `variance_bound`: `Var_t|I|/n ≥ α / (1 + t + (t / log(1+t)) log(t(1-α)/α))`;
* `hasDerivAt_occ`: `t α'(t) = Var_t|I|/n`;
* `stepA`: the differential inequality integrated from `t = 0`, giving `z e^z ≤ d t (1 + t/2)`;
* `low_range`, `I_nonneg`: comparison with the Lambert bound while `W(td) ≤ 9/4`;
* `occupancy_lambert_bound`: first-contact comparison (`image_le_of_deriv_right_lt_deriv_boundary'`)
  in the range `W(td) ≥ 9/4`, and the full theorem;
* `conjecture12_redux`: the theorem stated with explicit sums over Mathlib independent sets.
-/

namespace BuysOccupancyLambert
open Real Set Filter Topology

set_option linter.unusedSectionVars false


lemma nonneg_of_hasDeriv {f f' : ℝ → ℝ} (hf : ∀ x, 0 ≤ x → HasDerivAt f (f' x) x)
    (h0 : f 0 = 0) (hf' : ∀ x, 0 < x → 0 ≤ f' x) : ∀ x, 0 ≤ x → 0 ≤ f x := by
  have hmono : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    · intro x hx; exact (hf x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      exact (hf x (le_of_lt hx)).hasDerivWithinAt
    · intro x hx; rw [interior_Ici] at hx; exact hf' x hx
  intro x hx
  have := hmono (show (0:ℝ) ∈ Ici 0 from mem_Ici.2 le_rfl) hx hx
  rwa [h0] at this

lemma one_sub_mul_exp_le_sq (z : ℝ) (hz : 0 ≤ z) : 1 - (1 + z) * exp (-z) ≤ z ^ 2 / 2 := by
  have := nonneg_of_hasDeriv (f := fun z => (1 + z) * exp (-z) - 1 + z ^ 2 / 2)
    (f' := fun z => z * (1 - exp (-z)))
    (by
      intro x _
      have h1 : HasDerivAt (fun z : ℝ => (1 + z) * exp (-z)) (1 * exp (-x) + (1 + x) * (exp (-x) * (-1))) x := by
        apply HasDerivAt.mul
        · simpa using (hasDerivAt_id x).const_add 1
        · exact (hasDerivAt_neg x).exp
      have h2 := ((h1.sub_const 1).add ((hasDerivAt_pow 2 x).div_const 2))
      convert h2 using 1
      case e'_4 => ext <;> rfl
      case e'_5 => ext; rfl
      case e'_8 => funext y; simp only [Pi.add_apply]
      case e'_9 => push_cast; ring)
    (by simp)
    (by
      intro x hx
      apply mul_nonneg hx.le
      have : exp (-x) ≤ 1 := by rw [exp_le_one_iff]; linarith
      linarith) z hz
  linarith

lemma one_sub_mul_exp_le_half (z : ℝ) (hz : 0 ≤ z) : 1 - (1 + z) * exp (-z) ≤ z / 2 := by
  have := nonneg_of_hasDeriv (f := fun z => (1 + z) * exp (-z) - 1 + z / 2)
    (f' := fun z => 1 / 2 - z * exp (-z))
    (by
      intro x _
      have h1 : HasDerivAt (fun z : ℝ => (1 + z) * exp (-z)) (1 * exp (-x) + (1 + x) * (exp (-x) * (-1))) x := by
        apply HasDerivAt.mul
        · simpa using (hasDerivAt_id x).const_add 1
        · exact (hasDerivAt_neg x).exp
      have h2 : HasDerivAt (fun z : ℝ => (1 + z) * exp (-z) - 1 + z / 2) _ x :=
        ((h1.sub_const 1).add ((hasDerivAt_id' x).div_const 2))
      convert h2 using 1
      ring)
    (by simp)
    (by
      intro x hx
      -- x * exp(-x) ≤ exp(-1) < 1/2
      have h1 : x ≤ exp (x - 1) := by linarith [add_one_le_exp (x - 1)]
      have h2 : x * exp (-x) ≤ exp (-1) := by
        calc x * exp (-x) ≤ exp (x - 1) * exp (-x) := by
              exact mul_le_mul_of_nonneg_right h1 (exp_pos _).le
          _ = exp (-1) := by rw [← exp_add]; ring_nf
      have h3 : exp (-1) < 1 / 2 := by
        rw [exp_neg]
        have := exp_one_gt_d9
        rw [inv_lt_comm₀ (exp_pos 1) (by norm_num)]
        linarith
      linarith) z hz
  linarith

lemma log_one_add_ge (t : ℝ) (ht : 0 ≤ t) : 2 * t / (2 + t) ≤ log (1 + t) := by
  have := nonneg_of_hasDeriv (f := fun t => log (1 + t) - 2 * t / (2 + t))
    (f' := fun t => t ^ 2 / ((1 + t) * (2 + t) ^ 2))
    (by
      intro x hx
      have h1 : HasDerivAt (fun t : ℝ => log (1 + t)) (1 / (1 + x)) x := by
        have := ((hasDerivAt_id x).const_add 1).log (by simp; linarith)
        simpa using this
      have h2 : HasDerivAt (fun t : ℝ => 2 * t / (2 + t)) ((2 * (2 + x) - 2 * x * 1) / (2 + x) ^ 2) x := by
        apply HasDerivAt.div
        · simpa using (hasDerivAt_id x).const_mul 2
        · simpa using (hasDerivAt_id x).const_add 2
        · linarith
      convert h1.sub h2 using 1
      case e'_4 => ext <;> rfl
      case e'_5 => ext; rfl
      case e'_8 => funext y; simp only [Pi.sub_apply]
      case e'_9 => field_simp; ring)
    (by simp)
    (by intro x hx; positivity) t ht
  linarith

lemma tanh_half_le (k : ℝ) (hk : 0 ≤ k) : 2 * (exp k - 1) ≤ k * (exp k + 1) := by
  have := nonneg_of_hasDeriv (f := fun k => k * (exp k + 1) - 2 * (exp k - 1))
    (f' := fun k => 1 - exp k + k * exp k)
    (by
      intro x _
      have h1 : HasDerivAt (fun k : ℝ => k * (exp k + 1)) (1 * (exp x + 1) + x * exp x) x :=
        (hasDerivAt_id x).mul ((hasDerivAt_exp x).add_const 1)
      have h2 : HasDerivAt (fun k : ℝ => 2 * (exp k - 1)) (2 * exp x) x :=
        ((hasDerivAt_exp x).sub_const 1).const_mul 2
      convert h1.sub h2 using 1
      case e'_4 => ext <;> rfl
      case e'_5 => ext; rfl
      case e'_8 => funext y; simp only [Pi.sub_apply]
      case e'_9 => ring)
    (by simp)
    (by
      intro x hx
      have h := add_one_le_exp (-x)
      have : exp x * exp (-x) = 1 := by rw [← exp_add]; simp
      nlinarith [exp_pos x]) k hk
  linarith



/-- `W` is a (principal, nonnegative) Lambert function on `[0, ∞)`:
for every `u ≥ 0`, `W u ≥ 0` and `W u * exp (W u) = u`. -/
def IsLambertW (W : ℝ → ℝ) : Prop := ∀ u : ℝ, 0 ≤ u → 0 ≤ W u ∧ W u * exp (W u) = u

lemma xexp_lt {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) : x * exp x < y * exp y := by
  have h1 : exp x < exp y := exp_lt_exp.2 hxy
  have : x * exp x ≤ x * exp y := mul_le_mul_of_nonneg_left h1.le hx
  have : x * exp y < y * exp y := mul_lt_mul_of_pos_right hxy (exp_pos y)
  linarith

lemma xexp_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : x * exp x ≤ y * exp y := by
  rcases hxy.lt_or_eq with h | h
  · exact (xexp_lt hx h).le
  · rw [h]

lemma xexp_le_iff {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : x * exp x ≤ y * exp y ↔ x ≤ y := by
  constructor
  · intro h; by_contra h'; push Not at h'; linarith [xexp_lt hy h']
  · exact xexp_le hx

lemma xexp_lt_iff {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : x * exp x < y * exp y ↔ x < y := by
  constructor
  · intro h; by_contra h'; push Not at h'; linarith [xexp_le hy h']
  · exact xexp_lt hx

namespace IsLambertW
variable {W : ℝ → ℝ} (hW : IsLambertW W)
include hW

lemma nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ W u := (hW u hu).1
lemma spec {u : ℝ} (hu : 0 ≤ u) : W u * exp (W u) = u := (hW u hu).2

lemma apply_xexp {x : ℝ} (hx : 0 ≤ x) : W (x * exp x) = x := by
  have hu : 0 ≤ x * exp x := mul_nonneg hx (exp_pos x).le
  have h1 := hW.spec hu
  have h2 := hW.nonneg hu
  apply le_antisymm
  · exact (xexp_le_iff h2 hx).1 h1.le
  · exact (xexp_le_iff hx h2).1 h1.ge

lemma le_iff {u x : ℝ} (hu : 0 ≤ u) (hx : 0 ≤ x) : W u ≤ x ↔ u ≤ x * exp x := by
  conv_rhs => rw [← hW.spec hu]
  exact (xexp_le_iff (hW.nonneg hu) hx).symm

lemma lt_iff {u x : ℝ} (hu : 0 ≤ u) (hx : 0 ≤ x) : x < W u ↔ x * exp x < u := by
  conv_rhs => rw [← hW.spec hu]
  exact (xexp_lt_iff hx (hW.nonneg hu)).symm

lemma mono {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) : W u ≤ W v := by
  have hv : 0 ≤ v := hu.trans huv
  rw [hW.le_iff hu (hW.nonneg hv), hW.spec hv]; exact huv

lemma strictMono {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) : W u < W v := by
  have hv : 0 ≤ v := hu.trans huv.le
  rw [hW.lt_iff hv (hW.nonneg hu), hW.spec hu]; exact huv

lemma zero : W 0 = 0 := by simpa using hW.apply_xexp (le_refl 0)

lemma pos {u : ℝ} (hu : 0 < u) : 0 < W u := by
  have := hW.strictMono (le_refl 0) hu; rwa [hW.zero] at this

lemma exp_eq {u : ℝ} (hu : 0 < u) : exp (W u) = u / W u := by
  have := hW.spec hu.le
  have hp := hW.pos hu
  field_simp; linarith

lemma continuousAt {u : ℝ} (hu : 0 < u) : ContinuousAt W u := by
  apply continuousAt_of_monotoneOn_of_image_mem_nhds (s := Ioi 0)
  · intro a ha b _ hab; exact hW.mono (le_of_lt ha) hab
  · exact Ioi_mem_nhds hu
  · have : W '' Ioi 0 = Ioi 0 := by
      ext y; constructor
      · rintro ⟨x, hx, rfl⟩; exact hW.pos hx
      · intro hy
        refine ⟨y * exp y, mul_pos hy (exp_pos y), hW.apply_xexp (le_of_lt hy)⟩
    rw [this]; exact Ioi_mem_nhds (hW.pos hu)

lemma hasDerivAt {u : ℝ} (hu : 0 < u) :
    HasDerivAt W (W u / (u * (1 + W u))) u := by
  have hp := hW.pos hu
  have hd : HasDerivAt (fun x => x * exp x) (1 * exp (W u) + W u * exp (W u)) (W u) :=
    (hasDerivAt_id' _).mul (hasDerivAt_exp _)
  have hne : (1 * exp (W u) + W u * exp (W u)) ≠ 0 := by positivity
  have := HasDerivAt.of_local_left_inverse (hW.continuousAt hu) hd hne
    (by
      filter_upwards [Ioi_mem_nhds hu] with y hy
      exact hW.spec (le_of_lt hy))
  convert this using 1
  case e'_4 => ext <;> rfl
  rw [hW.exp_eq hu]
  field_simp

end IsLambertW

/-- A concrete Lambert function: the nonnegative inverse of `x ↦ x e^x` on `[0, ∞)`
(extended by `0` on negative arguments). -/
lemma exists_xexp_eq (u : ℝ) (h : 0 ≤ u) : ∃ x, 0 ≤ x ∧ x * exp x = u := by
  have hc : ContinuousOn (fun x : ℝ => x * exp x) (Icc 0 u) := by fun_prop
  have hmem : u ∈ Icc ((fun x : ℝ => x * exp x) 0) ((fun x : ℝ => x * exp x) u) := by
    simp only [zero_mul, mem_Icc]
    refine ⟨h, ?_⟩
    nlinarith [add_one_le_exp u, exp_pos u]
  obtain ⟨x, hx, hxu⟩ := intermediate_value_Icc h hc hmem
  exact ⟨x, hx.1, hxu⟩

noncomputable def lambertW (u : ℝ) : ℝ :=
  if h : 0 ≤ u then Classical.choose (exists_xexp_eq u h) else 0

theorem isLambertW_lambertW : IsLambertW lambertW := by
  intro u hu
  unfold lambertW
  simp only [hu, ↓reduceDIte]
  exact Classical.choose_spec (exists_xexp_eq u hu)

/-! Numerical bounds. -/

lemma exp_Y_lt : exp (853 / 1000 : ℝ) < 47 / 20 := by
  have := Real.exp_bound' (x := (853/1000 : ℝ)) (by norm_num) (by norm_num) (n := 8) (by norm_num)
  refine lt_of_le_of_lt this ?_
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  norm_num

lemma exp_Y_gt : (2000 / 853 : ℝ) < exp (853 / 1000 : ℝ) := by
  have := Real.sum_le_exp_of_nonneg (x := (853/1000 : ℝ)) (by norm_num) 8
  refine lt_of_lt_of_le ?_ this
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  norm_num

lemma exp_X_gt : (500 / 53 : ℝ) < exp (9 / 4 : ℝ) := by
  have := Real.sum_le_exp_of_nonneg (x := (9/4 : ℝ)) (by norm_num) 8
  refine lt_of_lt_of_le ?_ this
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  norm_num

lemma W_two_le {W : ℝ → ℝ} (hW : IsLambertW W) : W 2 ≤ 853 / 1000 := by
  rw [hW.le_iff (by norm_num) (by norm_num)]
  have := exp_Y_gt
  nlinarith

lemma W_two_gt {W : ℝ → ℝ} (hW : IsLambertW W) : 40 / 47 < W 2 := by
  rw [hW.lt_iff (by norm_num) (by norm_num)]
  have h1 : exp (40/47 : ℝ) < exp (853/1000) := exp_lt_exp.2 (by norm_num)
  have := exp_Y_lt
  nlinarith



section Comb
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The independent vertex sets of `G`, as a finset of finsets (Mathlib's `IsIndepSet`). -/
noncomputable def indepSets : Finset (Finset V) := by
  classical exact Finset.univ.filter (fun I : Finset V => G.IsIndepSet (I : Set V))

lemma mem_indepSets {I : Finset V} :
    I ∈ indepSets G ↔ ∀ u ∈ I, ∀ w ∈ I, ¬ G.Adj u w := by
  unfold indepSets
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.isIndepSet_iff]
  constructor
  · intro h u hu w hw hadj
    exact h (Finset.mem_coe.2 hu) (Finset.mem_coe.2 hw) (G.ne_of_adj hadj) hadj
  · intro h u hu w hw _
    exact h u (Finset.mem_coe.1 hu) w (Finset.mem_coe.1 hw)

/-- Indicator that `v ∈ I`. -/
def Bv (v : V) (I : Finset V) : ℝ := if v ∈ I then 1 else 0
/-- Indicator that no neighbour of `v` is in `I`. -/
def Uv (v : V) (I : Finset V) : ℝ := if Disjoint (G.neighborFinset v) I then 1 else 0

/-- Independent sets avoiding the closed neighbourhood of `v`. -/
noncomputable def jSets (v : V) : Finset (Finset V) :=
  (indepSets G).filter (fun J => v ∉ J ∧ Disjoint (G.neighborFinset v) J)

/-- Number of neighbours of `v` with no neighbour in `J` ("available" neighbours). -/
def Kv (v : V) (J : Finset V) : ℕ :=
  ((G.neighborFinset v).filter (fun u => Disjoint (G.neighborFinset u) J)).card

variable {G}

lemma disjoint_of_mem {I : Finset V} (hI : I ∈ indepSets G) {v : V} (hv : v ∈ I) :
    Disjoint (G.neighborFinset v) I := by
  rw [Finset.disjoint_left]
  intro u hu huI
  rw [SimpleGraph.mem_neighborFinset] at hu
  exact (mem_indepSets G).1 hI v hv u huI hu

lemma toggle (t : ℝ) (v : V) (F : Finset V → ℝ) (hF : ∀ I, F (insert v I) = F (I.erase v)) :
    ∑ I ∈ indepSets G, t ^ I.card * Bv v I * F I = t * ∑ J ∈ jSets G v, t ^ J.card * F J := by
  have h1 : ∑ I ∈ indepSets G, t ^ I.card * Bv v I * F I =
      ∑ I ∈ (indepSets G).filter (fun I => v ∈ I), t ^ I.card * F I := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro I _
    unfold Bv; split_ifs <;> ring
  rw [h1, Finset.mul_sum]
  apply Finset.sum_nbij' (fun I => I.erase v) (fun J => insert v J)
  · intro I hI
    simp only [Finset.mem_filter] at hI
    obtain ⟨hI, hvI⟩ := hI
    simp only [jSets, Finset.mem_filter, Finset.notMem_erase, not_false_eq_true, true_and]
    refine ⟨?_, ?_⟩
    · rw [mem_indepSets] at hI ⊢
      intro u hu w hw
      exact hI u (Finset.mem_of_mem_erase hu) w (Finset.mem_of_mem_erase hw)
    · exact Finset.disjoint_of_subset_right (Finset.erase_subset _ _) (disjoint_of_mem hI hvI)
  · intro J hJ
    simp only [jSets, Finset.mem_filter] at hJ
    obtain ⟨hJ, hvJ, hdis⟩ := hJ
    simp only [Finset.mem_filter, Finset.mem_insert_self, and_true]
    rw [mem_indepSets] at hJ ⊢
    have hnot : ∀ u ∈ J, ¬ G.Adj v u := by
      intro u hu hadj
      exact Finset.disjoint_left.1 hdis ((SimpleGraph.mem_neighborFinset _ _ _).2 hadj) hu
    intro u hu w hw
    rw [Finset.mem_insert] at hu hw
    rcases hu with rfl | hu <;> rcases hw with rfl | hw
    · exact G.irrefl
    · exact hnot w hw
    · exact fun h => hnot u hu h.symm
    · exact hJ u hu w hw
  · intro I hI
    simp only [Finset.mem_filter] at hI
    exact Finset.insert_erase hI.2
  · intro J hJ
    simp only [jSets, Finset.mem_filter] at hJ
    exact Finset.erase_insert hJ.2.1
  · intro I hI
    simp only [Finset.mem_filter] at hI
    have hc := Finset.card_erase_of_mem hI.2
    have hpos : 0 < I.card := Finset.card_pos.2 ⟨v, hI.2⟩
    have : F I = F (I.erase v) := by
      rw [← hF I, Finset.insert_eq_of_mem hI.2]
    rw [this, hc]
    have : I.card = (I.card - 1) + 1 := by omega
    conv_lhs => rw [this]
    ring

lemma U_split (t : ℝ) (v : V) (F : Finset V → ℝ) :
    ∑ I ∈ indepSets G, t ^ I.card * Uv G v I * F I =
      ∑ I ∈ indepSets G, t ^ I.card * Bv v I * F I + ∑ J ∈ jSets G v, t ^ J.card * F J := by
  rw [jSets, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro I hI
  unfold Uv Bv
  by_cases hv : v ∈ I
  · simp [hv, disjoint_of_mem hI hv]
  · by_cases hd : Disjoint (G.neighborFinset v) I <;> simp [hv, hd]

lemma Y_zero (t : ℝ) (ht : 0 < t) (v : V) (F : Finset V → ℝ)
    (hF : ∀ I, F (insert v I) = F (I.erase v)) :
    ∑ I ∈ indepSets G, t ^ I.card * (Bv v I - t / (1 + t) * Uv G v I) * F I = 0 := by
  have e : ∀ I, t ^ I.card * (Bv v I - t / (1 + t) * Uv G v I) * F I =
      t ^ I.card * Bv v I * F I - t / (1 + t) * (t ^ I.card * Uv G v I * F I) := by
    intro I; ring
  simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [U_split, toggle t v F hF]
  field_simp
  ring


variable (G) in
/-- The single-vertex score `Y_v = B_v - p U_v` with `p = t/(1+t)`. -/
noncomputable def Yv (t : ℝ) (v : V) (I : Finset V) : ℝ := Bv v I - t / (1 + t) * Uv G v I

variable (G) in
/-- The total score `S = ∑_v Y_v`. -/
noncomputable def Sf (t : ℝ) (I : Finset V) : ℝ := ∑ v, Yv G t v I

lemma sum_Bv (I : Finset V) : ∑ v, Bv v I = (I.card : ℝ) := by
  unfold Bv
  rw [Finset.sum_boole]
  congr 1
  simp

lemma card_eq_Bv_add (v : V) (I : Finset V) :
    (I.card : ℝ) = Bv v I + ((I.erase v).card : ℝ) := by
  unfold Bv
  by_cases hv : v ∈ I
  · have : 0 < I.card := Finset.card_pos.2 ⟨v, hv⟩
    simp only [hv, ↓reduceIte, Finset.card_erase_of_mem hv]
    rw [Nat.cast_sub (by omega)]; ring
  · simp only [hv, ↓reduceIte, Finset.erase_eq_of_notMem hv]; ring

lemma disjoint_insert_iff_erase {s I : Finset V} {v : V} (hv : v ∉ s) :
    Disjoint s (insert v I) ↔ Disjoint s (I.erase v) := by
  simp only [Finset.disjoint_left, Finset.mem_insert, Finset.mem_erase]
  constructor
  · intro h x hx ⟨_, hxI⟩; exact h hx (Or.inr hxI)
  · intro h x hx hxI
    rcases hxI with rfl | hxI
    · exact hv hx
    · exact h hx ⟨fun e => hv (e ▸ hx), hxI⟩

lemma Uv_toggle_of_not_adj {u v : V} (h : ¬ G.Adj u v) (I : Finset V) :
    Uv G u (insert v I) = Uv G u (I.erase v) := by
  unfold Uv
  have : v ∉ G.neighborFinset u := by simpa [SimpleGraph.mem_neighborFinset] using h
  rw [if_congr (disjoint_insert_iff_erase this) rfl rfl]

lemma Yv_toggle {t : ℝ} {u v : V} (huv : u ≠ v) (h : ¬ G.Adj u v) (I : Finset V) :
    Yv G t u (insert v I) = Yv G t u (I.erase v) := by
  unfold Yv
  rw [Uv_toggle_of_not_adj h]
  congr 1
  unfold Bv
  simp [Finset.mem_insert, Finset.mem_erase, huv]

lemma sum_wB (t : ℝ) (v : V) :
    ∑ I ∈ indepSets G, t ^ I.card * Bv v I = t * ∑ J ∈ jSets G v, t ^ J.card := by
  have := toggle (G := G) t v (fun _ => 1) (fun _ => rfl)
  simpa using this

lemma sum_wS_zero (t : ℝ) (ht : 0 < t) : ∑ I ∈ indepSets G, t ^ I.card * Sf G t I = 0 := by
  unfold Sf
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro v _
  have := Y_zero (G := G) t ht v (fun _ => 1) (fun _ => rfl)
  simpa [Yv] using this

lemma wYB (t : ℝ) (v : V) :
    ∑ I ∈ indepSets G, t ^ I.card * Yv G t v I * Bv v I =
      (1 - t / (1 + t)) * ∑ I ∈ indepSets G, t ^ I.card * Bv v I := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro I hI
  unfold Yv Uv Bv
  by_cases hv : v ∈ I
  · simp [hv, disjoint_of_mem hI hv]; ring
  · simp [hv]

lemma sum_wMS (t : ℝ) (ht : 0 < t) :
    ∑ I ∈ indepSets G, t ^ I.card * (I.card : ℝ) * Sf G t I =
      (1 - t / (1 + t)) * ∑ I ∈ indepSets G, t ^ I.card * (I.card : ℝ) := by
  unfold Sf
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hv : ∀ v : V, ∑ I ∈ indepSets G, t ^ I.card * (I.card : ℝ) * Yv G t v I =
      (1 - t / (1 + t)) * ∑ I ∈ indepSets G, t ^ I.card * Bv v I := by
    intro v
    have e : ∀ I, t ^ I.card * (I.card : ℝ) * Yv G t v I =
        t ^ I.card * Yv G t v I * Bv v I +
          t ^ I.card * (Bv v I - t / (1 + t) * Uv G v I) * ((I.erase v).card : ℝ) := by
      intro I; rw [card_eq_Bv_add v I]; unfold Yv; ring
    simp only [e, Finset.sum_add_distrib]
    rw [Y_zero t ht v (fun I => ((I.erase v).card : ℝ)) (by
      intro I; simp [Finset.erase_insert_eq_erase]), wYB]
    ring
  simp only [hv, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro I _
  rw [← Finset.mul_sum, sum_Bv]

lemma erase_filter_adj (v : V) :
    (Finset.univ.erase v).filter (G.Adj v) = G.neighborFinset v := by
  ext u
  simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
    SimpleGraph.mem_neighborFinset]
  constructor
  · exact fun h => h.2
  · intro h; exact ⟨(G.ne_of_adj h).symm, h⟩

lemma Sf_decomp (t : ℝ) (v : V) (I : Finset V) :
    Sf G t I = Bv v I + ∑ u ∈ G.neighborFinset v, Yv G t u I +
      (- (t / (1 + t)) * Uv G v I +
        ∑ u ∈ (Finset.univ.erase v).filter (fun u => ¬ G.Adj v u), Yv G t u I) := by
  unfold Sf
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v),
    ← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase v) (G.Adj v), erase_filter_adj]
  unfold Yv; ring

lemma YY_adj (t : ℝ) {u v : V} (h : G.Adj v u) {I : Finset V} (hI : I ∈ indepSets G) :
    Yv G t v I * Yv G t u I = (t / (1 + t)) ^ 2 * (Uv G v I * Uv G u I) := by
  have hvu : v ∈ G.neighborFinset u := (SimpleGraph.mem_neighborFinset _ _ _).2 h.symm
  have huv : u ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset _ _ _).2 h
  unfold Yv Bv Uv
  by_cases hv : v ∈ I
  · have hu : u ∉ I := fun hu => (mem_indepSets G).1 hI v hv u hu h
    have : ¬ Disjoint (G.neighborFinset u) I := fun hd => Finset.disjoint_left.1 hd hvu hv
    simp [hv, hu, this]
  · by_cases hu : u ∈ I
    · have : ¬ Disjoint (G.neighborFinset v) I := fun hd => Finset.disjoint_left.1 hd huv hu
      simp [hv, hu, this]
    · simp only [hv, hu, ↓reduceIte]; ring

variable (G) in
/-- `T_v`: the sum over (ordered) edges `vu` of the weight of jointly uncovering `v,u`. -/
noncomputable def Tv (t : ℝ) (v : V) : ℝ :=
  ∑ u ∈ G.neighborFinset v, ∑ I ∈ indepSets G, t ^ I.card * (Uv G v I * Uv G u I)

lemma sum_wSS (t : ℝ) (ht : 0 < t) :
    ∑ I ∈ indepSets G, t ^ I.card * (Sf G t I * Sf G t I) =
      (1 - t / (1 + t)) * ∑ I ∈ indepSets G, t ^ I.card * (I.card : ℝ) +
        (t / (1 + t)) ^ 2 * ∑ v, Tv G t v := by
  have h1 : ∀ I, t ^ I.card * (Sf G t I * Sf G t I) = ∑ v, t ^ I.card * Yv G t v I * Sf G t I := by
    intro I
    conv_lhs => rw [show Sf G t I * Sf G t I = (∑ v, Yv G t v I) * Sf G t I from rfl]
    rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro v _; ring
  simp only [h1]
  rw [Finset.sum_comm]
  have hv : ∀ v : V, ∑ I ∈ indepSets G, t ^ I.card * Yv G t v I * Sf G t I =
      (1 - t / (1 + t)) * ∑ I ∈ indepSets G, t ^ I.card * Bv v I +
        (t / (1 + t)) ^ 2 * Tv G t v := by
    intro v
    have e : ∀ I, t ^ I.card * Yv G t v I * Sf G t I =
        t ^ I.card * Yv G t v I * Bv v I +
        ∑ u ∈ G.neighborFinset v, t ^ I.card * (Yv G t v I * Yv G t u I) +
        t ^ I.card * (Bv v I - t / (1 + t) * Uv G v I) *
          (- (t / (1 + t)) * Uv G v I +
            ∑ u ∈ (Finset.univ.erase v).filter (fun u => ¬ G.Adj v u), Yv G t u I) := by
      intro I
      have hs : t ^ I.card * Yv G t v I * ∑ u ∈ G.neighborFinset v, Yv G t u I =
          ∑ u ∈ G.neighborFinset v, t ^ I.card * (Yv G t v I * Yv G t u I) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u _; ring
      rw [Sf_decomp t v I]
      simp only [Yv] at hs ⊢
      linear_combination hs
    simp only [e, Finset.sum_add_distrib]
    rw [Y_zero t ht v _ (by
      intro I
      congr 1
      · rw [Uv_toggle_of_not_adj (G.loopless.irrefl v)]
      · apply Finset.sum_congr rfl
        intro u hu
        simp only [Finset.mem_filter, Finset.mem_erase] at hu
        exact Yv_toggle hu.1.1 (fun h => hu.2 h.symm) I), wYB, add_zero]
    congr 1
    rw [Finset.sum_comm, Tv, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u hu
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro I hI
    rw [YY_adj t ((SimpleGraph.mem_neighborFinset _ _ _).1 hu) hI]; ring
  simp only [hv, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 2
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro I _
  rw [← Finset.mul_sum, sum_Bv]


lemma Tv_eq (t : ℝ) (v : V) :
    Tv G t v = ∑ J ∈ jSets G v, t ^ J.card * (Kv G v J : ℝ) := by
  unfold Tv
  rw [Finset.sum_comm, jSets, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro I _
  split_ifs with hc
  · unfold Kv Uv
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    simp only [hc.2, ↓reduceIte, one_mul]
    split_ifs <;> simp
  · apply Finset.sum_eq_zero
    intro u hu
    unfold Uv
    by_cases hd : Disjoint (G.neighborFinset v) I
    · have hvI : v ∈ I := by
        by_contra h; exact hc ⟨h, hd⟩
      have hvu : v ∈ G.neighborFinset u := by
        rw [SimpleGraph.mem_neighborFinset] at hu ⊢; exact hu.symm
      have : ¬ Disjoint (G.neighborFinset u) I := fun h => Finset.disjoint_left.1 h hvu hvI
      simp [this]
    · simp [hd]

/-- The local (star) decomposition of the partition function at a vertex `v` of a
triangle-free graph. -/
lemma Z_star (hG : G.CliqueFree 3) (t : ℝ) (v : V) :
    ∑ I ∈ indepSets G, t ^ I.card =
      ∑ J ∈ jSets G v, t ^ J.card * (t + (1 + t) ^ (Kv G v J)) := by
  have hsplit : ∑ I ∈ indepSets G, t ^ I.card =
      ∑ I ∈ indepSets G, t ^ I.card * Bv v I +
        ∑ I ∈ (indepSets G).filter (fun I => v ∉ I), t ^ I.card := by
    rw [Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro I _
    unfold Bv; by_cases hv : v ∈ I <;> simp [hv]
  rw [hsplit, sum_wB, Finset.mul_sum]
  -- fibres of `I ↦ I \ N[v]`
  set NN := insert v (G.neighborFinset v) with hNN
  have hv_nn : v ∉ G.neighborFinset v := by simp
  have hmaps : ∀ I ∈ (indepSets G).filter (fun I => v ∉ I), I \ NN ∈ jSets G v := by
    intro I hI
    simp only [Finset.mem_filter] at hI
    simp only [jSets, Finset.mem_filter, Finset.mem_sdiff, hNN, Finset.mem_insert_self,
      not_true_eq_false, and_false, not_false_eq_true, true_and]
    refine ⟨?_, ?_⟩
    · rw [mem_indepSets] at hI ⊢
      intro u hu w hw
      exact hI.1 u (Finset.mem_sdiff.1 hu).1 w (Finset.mem_sdiff.1 hw).1
    · rw [Finset.disjoint_left]
      intro u hu hu'
      exact (Finset.mem_sdiff.1 hu').2 (Finset.mem_insert_of_mem hu)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro J hJ
  have hJ' := hJ
  simp only [jSets, Finset.mem_filter] at hJ'
  obtain ⟨hJi, hvJ, hdJ⟩ := hJ'
  set A := (G.neighborFinset v).filter (fun u => Disjoint (G.neighborFinset u) J) with hA
  have hfib : ((indepSets G).filter (fun I => v ∉ I)).filter (fun I => I \ NN = J) =
      A.powerset.image (fun S => J ∪ S) := by
    ext I
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_powerset]
    constructor
    · rintro ⟨⟨hI, hvI⟩, hIJ⟩
      refine ⟨I ∩ G.neighborFinset v, ?_, ?_⟩
      · intro u hu
        rw [Finset.mem_inter] at hu
        rw [hA, Finset.mem_filter]
        refine ⟨hu.2, ?_⟩
        rw [Finset.disjoint_left]
        intro x hx hxJ
        have hxI : x ∈ I := by rw [← hIJ] at hxJ; exact (Finset.mem_sdiff.1 hxJ).1
        rw [SimpleGraph.mem_neighborFinset] at hx
        exact (mem_indepSets G).1 hI u hu.1 x hxI hx
      · ext x
        rw [← hIJ]
        simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter, hNN, Finset.mem_insert]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro hx
          by_cases h1 : x = v
          · exact absurd (h1 ▸ hx) hvI
          · by_cases h2 : x ∈ G.neighborFinset v
            · exact Or.inr ⟨hx, h2⟩
            · exact Or.inl ⟨hx, by tauto⟩
    · rintro ⟨S, hS, rfl⟩
      have hSN : S ⊆ G.neighborFinset v := fun u hu => (Finset.mem_filter.1 (hS hu)).1
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [mem_indepSets]
        rw [mem_indepSets] at hJi
        have hind := SimpleGraph.isIndepSet_neighborSet_of_triangleFree G hG v
        intro x hx y hy hxy
        rw [Finset.mem_union] at hx hy
        rcases hx with hx | hx <;> rcases hy with hy | hy
        · exact hJi x hx y hy hxy
        · have := (Finset.mem_filter.1 (hS hy)).2
          exact Finset.disjoint_left.1 this
            ((SimpleGraph.mem_neighborFinset _ _ _).2 hxy.symm) hx
        · have := (Finset.mem_filter.1 (hS hx)).2
          exact Finset.disjoint_left.1 this
            ((SimpleGraph.mem_neighborFinset _ _ _).2 hxy) hy
        · have hx' : x ∈ G.neighborSet v := by
            rw [SimpleGraph.mem_neighborSet, ← SimpleGraph.mem_neighborFinset]; exact hSN hx
          have hy' : y ∈ G.neighborSet v := by
            rw [SimpleGraph.mem_neighborSet, ← SimpleGraph.mem_neighborFinset]; exact hSN hy
          exact hind hx' hy' (G.ne_of_adj hxy) hxy
      · rw [Finset.mem_union, not_or]
        exact ⟨hvJ, fun h => hv_nn (hSN h)⟩
      · ext x
        simp only [Finset.mem_sdiff, Finset.mem_union, hNN, Finset.mem_insert]
        constructor
        · rintro ⟨hx | hx, hx'⟩
          · exact hx
          · exact absurd (Or.inr (hSN hx)) hx'
        · intro hx
          refine ⟨Or.inl hx, ?_⟩
          rintro (rfl | h)
          · exact hvJ hx
          · exact Finset.disjoint_left.1 hdJ h hx
  rw [hfib, Finset.sum_image]
  · have hcard : ∀ S ∈ A.powerset, (J ∪ S).card = J.card + S.card := by
      intro S hS
      rw [Finset.mem_powerset] at hS
      apply Finset.card_union_of_disjoint
      rw [Finset.disjoint_left]
      intro x hxJ hxS
      exact Finset.disjoint_left.1 hdJ (Finset.mem_filter.1 (hS hxS)).1 hxJ
    rw [Finset.sum_congr rfl (fun S hS => by rw [hcard S hS, pow_add])]
    rw [← Finset.mul_sum]
    have hb := Finset.sum_pow_mul_eq_add_pow t (1 : ℝ) A
    simp only [one_pow, mul_one] at hb
    rw [hb, Kv, ← hA]
    ring
  · intro S hS S' hS' h
    simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff,
      Finset.coe_subset] at hS hS'
    have hdis : ∀ S, S ⊆ A → Disjoint J S := by
      intro S hS
      rw [Finset.disjoint_left]
      intro x hxJ hxS
      exact Finset.disjoint_left.1 hdJ (Finset.mem_filter.1 (hS hxS)).1 hxJ
    have e1 : (J ∪ S) \ J = S := Finset.union_sdiff_cancel_left (hdis S hS)
    have e2 : (J ∪ S') \ J = S' := Finset.union_sdiff_cancel_left (hdis S' hS')
    simp only at h
    rw [← e1, ← e2, h]


lemma tangent_ineq (t a x : ℝ) (ht : 0 < t) (ha0 : 0 < a) (ha1 : a < 1) (hx0 : 0 < x)
    (hx1 : x < 1) :
    x * log (t * (1 - x) / x) ≤
      a * log (t * (1 - a) / a) + (log (t * (1 - a) / a) - 1 / (1 - a)) * (x - a) := by
  have h1a : 0 < 1 - a := by linarith
  have h1x : 0 < 1 - x := by linarith
  have ex : log (t * (1 - x) / x) = log t + log (1 - x) - log x := by
    rw [log_div (by positivity) hx0.ne', log_mul ht.ne' h1x.ne']
  have ea : log (t * (1 - a) / a) = log t + log (1 - a) - log a := by
    rw [log_div (by positivity) ha0.ne', log_mul ht.ne' h1a.ne']
  have h1 : x * (log a - log x) ≤ a - x := by
    have := log_le_sub_one_of_pos (div_pos ha0 hx0)
    rw [log_div ha0.ne' hx0.ne'] at this
    have := mul_le_mul_of_nonneg_left this hx0.le
    have e : x * (a / x - 1) = a - x := by field_simp
    linarith
  have h2 : x * (log (1 - x) - log (1 - a)) ≤ x * (a - x) / (1 - a) := by
    have := log_le_sub_one_of_pos (div_pos h1x h1a)
    rw [log_div h1x.ne' h1a.ne'] at this
    have := mul_le_mul_of_nonneg_left this hx0.le
    have e : x * ((1 - x) / (1 - a) - 1) = x * (a - x) / (1 - a) := by field_simp; ring
    linarith
  have key : x * (a - x) / (1 - a) + (a - x) + (x - a) / (1 - a) ≤ 0 := by
    have : x * (a - x) / (1 - a) + (a - x) + (x - a) / (1 - a) = -((x - a) ^ 2 / (1 - a)) := by
      field_simp; ring
    rw [this]; have : 0 ≤ (x - a) ^ 2 / (1 - a) := by positivity
    linarith
  rw [ex, ea]
  have e2 : (log t + log (1 - a) - log a - 1 / (1 - a)) * (x - a) =
      (log t + log (1 - a) - log a) * (x - a) - (x - a) / (1 - a) := by ring
  rw [e2]
  nlinarith [h1, h2, key]

lemma K_le (t a : ℝ) (K : ℕ) (ht : 0 < t) (ha0 : 0 < a) (ha1 : a < 1) :
    (K : ℝ) ≤ (t + (1 + t) ^ K) / (t * log (1 + t)) *
      (a * log (t * (1 - a) / a) +
        (log (t * (1 - a) / a) - 1 / (1 - a)) * (t / (t + (1 + t) ^ K) - a)) := by
  set D := t + (1 + t) ^ K with hD
  have hpow : 0 < (1 + t) ^ K := by positivity
  have hDpos : 0 < D := by positivity
  have hL : 0 < log (1 + t) := log_pos (by linarith)
  have hX0 : 0 < t / D := div_pos ht hDpos
  have hX1 : t / D < 1 := by rw [div_lt_one hDpos]; linarith
  have htan := tangent_ineq t a (t / D) ht ha0 ha1 hX0 hX1
  have e1 : t * (1 - t / D) / (t / D) = (1 + t) ^ K := by
    field_simp; rw [hD]; ring
  rw [e1, Real.log_pow] at htan
  have hc : 0 < D / (t * log (1 + t)) := by positivity
  have := mul_le_mul_of_nonneg_left htan hc.le
  have e2 : D / (t * log (1 + t)) * (t / D * (K * log (1 + t))) = K := by
    field_simp
  linarith

variable [Nonempty V]

/-- The Jensen (tangent-line) step bounding the joint-uncovering sum. -/
lemma sum_Tv_le (hG : G.CliqueFree 3) (t a : ℝ) (ht : 0 < t) (ha0 : 0 < a) (ha1 : a < 1)
    (hN : ∑ I ∈ indepSets G, t ^ I.card * (I.card : ℝ) =
      a * (Fintype.card V) * ∑ I ∈ indepSets G, t ^ I.card) :
    ∑ v, Tv G t v ≤ a * log (t * (1 - a) / a) * (Fintype.card V) *
      (∑ I ∈ indepSets G, t ^ I.card) / (t * log (1 + t)) := by
  set z := log (t * (1 - a) / a)
  set c := z - 1 / (1 - a)
  set Z := ∑ I ∈ indepSets G, t ^ I.card
  have hL : 0 < log (1 + t) := log_pos (by linarith)
  have hv : ∀ v, Tv G t v ≤ (a * z * Z + c * (∑ I ∈ indepSets G, t ^ I.card * Bv v I - a * Z)) /
      (t * log (1 + t)) := by
    intro v
    rw [Tv_eq]
    calc ∑ J ∈ jSets G v, t ^ J.card * (Kv G v J : ℝ)
        ≤ ∑ J ∈ jSets G v, t ^ J.card * ((t + (1 + t) ^ (Kv G v J)) / (t * log (1 + t)) *
            (a * z + c * (t / (t + (1 + t) ^ (Kv G v J)) - a))) := by
          apply Finset.sum_le_sum
          intro J _
          exact mul_le_mul_of_nonneg_left (K_le t a _ ht ha0 ha1) (by positivity)
      _ = (a * z * ∑ J ∈ jSets G v, t ^ J.card * (t + (1 + t) ^ (Kv G v J)) +
            c * (t * ∑ J ∈ jSets G v, t ^ J.card -
              a * ∑ J ∈ jSets G v, t ^ J.card * (t + (1 + t) ^ (Kv G v J)))) /
            (t * log (1 + t)) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
            Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
          apply Finset.sum_congr rfl
          intro J _
          have : 0 < t + (1 + t) ^ (Kv G v J) := by positivity
          field_simp
      _ = _ := by rw [← Z_star hG, ← sum_wB]
  calc ∑ v, Tv G t v ≤ ∑ v, (a * z * Z + c * (∑ I ∈ indepSets G, t ^ I.card * Bv v I - a * Z)) /
        (t * log (1 + t)) := Finset.sum_le_sum (fun v _ => hv v)
    _ = (a * z * Z * (Fintype.card V) +
          c * (∑ I ∈ indepSets G, t ^ I.card * (I.card : ℝ) - a * Z * (Fintype.card V))) /
          (t * log (1 + t)) := by
        rw [← Finset.sum_div]
        congr 1
        have hB : ∑ v, ∑ I ∈ indepSets G, t ^ I.card * Bv v I =
            ∑ I ∈ indepSets G, t ^ I.card * (I.card : ℝ) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro I _
          rw [← Finset.mul_sum, sum_Bv]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, hB]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
    _ = _ := by rw [hN]; ring

/-- `Σ_I w B_v = p Σ_I w U_v`. -/
lemma sum_wB_eq_pU (t : ℝ) (ht : 0 < t) (v : V) :
    ∑ I ∈ indepSets G, t ^ I.card * Bv v I =
      t / (1 + t) * ∑ I ∈ indepSets G, t ^ I.card * Uv G v I := by
  have := Y_zero (G := G) t ht v (fun _ => 1) (fun _ => rfl)
  simp only [mul_one] at this
  have e : ∀ I, t ^ I.card * (Bv v I - t / (1 + t) * Uv G v I) =
      t ^ I.card * Bv v I - t / (1 + t) * (t ^ I.card * Uv G v I) := by intro I; ring
  simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum] at this
  linarith

lemma Uv_le_one (v : V) (I : Finset V) : Uv G v I ≤ 1 := by
  unfold Uv; split_ifs <;> norm_num
lemma Uv_nonneg (v : V) (I : Finset V) : 0 ≤ Uv G v I := by
  unfold Uv; split_ifs <;> norm_num
lemma Bv_nonneg (v : V) (I : Finset V) : 0 ≤ Bv v I := by
  unfold Bv; split_ifs <;> norm_num

lemma sum_wU_le (t : ℝ) (ht : 0 < t) (v : V) :
    ∑ I ∈ indepSets G, t ^ I.card * Uv G v I ≤ ∑ I ∈ indepSets G, t ^ I.card := by
  apply Finset.sum_le_sum; intro I _
  have := Uv_le_one (G := G) v I
  have : 0 ≤ t ^ I.card := by positivity
  nlinarith

lemma Uv_ge (v : V) (I : Finset V) : 1 - ∑ u ∈ G.neighborFinset v, Bv u I ≤ Uv G v I := by
  unfold Uv
  split_ifs with hd
  · have : 0 ≤ ∑ u ∈ G.neighborFinset v, Bv u I :=
      Finset.sum_nonneg (fun u _ => Bv_nonneg u I)
    linarith
  · rw [Finset.disjoint_left] at hd
    push Not at hd
    obtain ⟨u, hu, huI⟩ := hd
    have : Bv u I ≤ ∑ u ∈ G.neighborFinset v, Bv u I :=
      Finset.single_le_sum (fun u _ => Bv_nonneg u I) hu
    have : Bv u I = 1 := by simp [Bv, huI]
    linarith

lemma Z_pos (t : ℝ) (ht : 0 < t) : 0 < ∑ I ∈ indepSets G, t ^ I.card := by
  have h0 : (∅ : Finset V) ∈ indepSets G := by rw [mem_indepSets]; simp
  have := Finset.single_le_sum (f := fun I : Finset V => t ^ I.card)
    (fun I _ => by positivity) h0
  simp only [Finset.card_empty, pow_zero] at this
  linarith

lemma N1_pos (t : ℝ) (ht : 0 < t) : 0 < ∑ I ∈ indepSets G, t ^ I.card * (I.card : ℝ) := by
  obtain ⟨v⟩ := (inferInstance : Nonempty V)
  have h0 : ({v} : Finset V) ∈ indepSets G := by
    rw [mem_indepSets]; simp
  have := Finset.single_le_sum (f := fun I : Finset V => t ^ I.card * (I.card : ℝ))
    (fun I _ => by positivity) h0
  simp only [Finset.card_singleton, pow_one, Nat.cast_one, mul_one] at this
  linarith

lemma sum_wB_sum (t : ℝ) : ∑ v, ∑ I ∈ indepSets G, t ^ I.card * Bv v I =
    ∑ I ∈ indepSets G, t ^ I.card * (I.card : ℝ) := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro I _
  rw [← Finset.mul_sum, sum_Bv]

lemma N1_le (t : ℝ) (ht : 0 < t) :
    ∑ I ∈ indepSets G, t ^ I.card * (I.card : ℝ) ≤
      t / (1 + t) * (Fintype.card V) * ∑ I ∈ indepSets G, t ^ I.card := by
  rw [← sum_wB_sum]
  simp only [sum_wB_eq_pU t ht]
  rw [← Finset.mul_sum]
  have : ∑ v : V, ∑ I ∈ indepSets G, t ^ I.card * Uv G v I ≤
      (Fintype.card V) * ∑ I ∈ indepSets G, t ^ I.card := by
    calc _ ≤ ∑ v : V, ∑ I ∈ indepSets G, t ^ I.card := Finset.sum_le_sum (fun v _ => sum_wU_le t ht v)
      _ = _ := by simp
  have hp : 0 ≤ t / (1 + t) := by positivity
  nlinarith

lemma N1_ge (t : ℝ) (ht : 0 < t) :
    t / (1 + t) * ((Fintype.card V) - t / (1 + t) * ∑ v, (G.degree v : ℝ)) *
      ∑ I ∈ indepSets G, t ^ I.card ≤ ∑ I ∈ indepSets G, t ^ I.card * (I.card : ℝ) := by
  set Z := ∑ I ∈ indepSets G, t ^ I.card
  set p := t / (1 + t)
  rw [← sum_wB_sum]
  simp only [sum_wB_eq_pU t ht]
  rw [← Finset.mul_sum]
  have hBu : ∀ u, ∑ I ∈ indepSets G, t ^ I.card * Bv u I ≤ p * Z := by
    intro u
    rw [sum_wB_eq_pU t ht]
    exact mul_le_mul_of_nonneg_left (sum_wU_le t ht u) (by positivity)
  have hv : ∀ v, Z - (G.degree v : ℝ) * (p * Z) ≤ ∑ I ∈ indepSets G, t ^ I.card * Uv G v I := by
    intro v
    calc Z - (G.degree v : ℝ) * (p * Z)
        ≤ Z - ∑ u ∈ G.neighborFinset v, ∑ I ∈ indepSets G, t ^ I.card * Bv u I := by
          have : ∑ u ∈ G.neighborFinset v, ∑ I ∈ indepSets G, t ^ I.card * Bv u I ≤
              ∑ u ∈ G.neighborFinset v, p * Z := Finset.sum_le_sum (fun u _ => hBu u)
          rw [Finset.sum_const, nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree] at this
          linarith
      _ = ∑ I ∈ indepSets G, t ^ I.card * (1 - ∑ u ∈ G.neighborFinset v, Bv u I) := by
          rw [Finset.sum_comm]
          simp only [mul_sub, mul_one, Finset.sum_sub_distrib, Finset.mul_sum]
          rfl
      _ ≤ _ := by
          apply Finset.sum_le_sum; intro I _
          exact mul_le_mul_of_nonneg_left (Uv_ge v I) (by positivity)
  have : ∑ v : V, (Z - (G.degree v : ℝ) * (p * Z)) ≤
      ∑ v, ∑ I ∈ indepSets G, t ^ I.card * Uv G v I := Finset.sum_le_sum (fun v _ => hv v)
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at this
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
  have hp : 0 ≤ p := by positivity
  nlinarith



variable (G) in
/-- The hard-core partition function `Z_G(t) = ∑_{I independent} t^{|I|}`. -/
noncomputable def partitionFn (t : ℝ) : ℝ := ∑ I ∈ indepSets G, t ^ I.card

variable (G) in
/-- `∑_I |I| t^{|I|}`, so that `E_t|I| = sizeMoment1 / partitionFn`. -/
noncomputable def sizeMoment1 (t : ℝ) : ℝ := ∑ I ∈ indepSets G, t ^ I.card * (I.card : ℝ)

variable (G) in
/-- `∑_I |I|^2 t^{|I|}`. -/
noncomputable def sizeMoment2 (t : ℝ) : ℝ := ∑ I ∈ indepSets G, t ^ I.card * (I.card : ℝ) ^ 2

variable (G) in
/-- The occupancy fraction `α(t) = E_t|I| / |V(G)|` of the hard-core model. -/
noncomputable def occ (t : ℝ) : ℝ := sizeMoment1 G t / ((Fintype.card V : ℝ) * partitionFn G t)

lemma variance_alg (Z N1 N2 n a t p L z SS MS S0 T : ℝ)
    (hZ : 0 < Z) (hn : 0 < n) (hN1 : 0 < N1) (ht : 0 < t) (hL : 0 < L)
    (ha_def : a = N1 / (n * Z)) (hp : p = t / (1 + t)) (hz : 0 ≤ z)
    (hquad : ∀ c : ℝ, 0 ≤ N2 - 2 * (N1 / Z) * N1 + (N1 / Z) ^ 2 * Z - 2 * c * MS
      + 2 * c * (N1 / Z) * S0 + c ^ 2 * SS)
    (hS0 : S0 = 0) (hMS : MS = (1 - p) * N1) (hSS : SS = (1 - p) * N1 + p ^ 2 * T)
    (hT : T ≤ a * z * n * Z / (t * L)) :
    a / (1 + t + t / L * z) ≤ (N2 / Z - (N1 / Z) ^ 2) / n := by
  have hp0 : 0 < p := by rw [hp]; positivity
  have hp1 : p < 1 := by rw [hp, div_lt_one (by linarith)]; linarith
  have hN : N1 = a * n * Z := by rw [ha_def]; field_simp
  have ha0 : 0 < a := by rw [ha_def]; positivity
  set U := (1 - p) * N1 + p ^ 2 * (a * z * n * Z / (t * L)) with hU_def
  have hSU : SS ≤ U := by
    rw [hSS]
    have := mul_le_mul_of_nonneg_left hT (sq_nonneg p)
    linarith
  have hUpos : 0 < U := by
    have : 0 < (1 - p) * N1 := mul_pos (by linarith) hN1
    have : 0 ≤ p ^ 2 * (a * z * n * Z / (t * L)) := by positivity
    linarith
  have hq2 : ∀ c : ℝ, 2 * c * ((1 - p) * N1) - c ^ 2 * U ≤ N2 - 2 * (N1 / Z) * N1 + (N1 / Z) ^ 2 * Z := by
    intro c
    have h0 := hquad c
    rw [hS0, hMS] at h0
    have : c ^ 2 * SS ≤ c ^ 2 * U := mul_le_mul_of_nonneg_left hSU (sq_nonneg c)
    linarith
  have hbest := hq2 ((1 - p) * N1 / U)
  have hlhs : 2 * ((1 - p) * N1 / U) * ((1 - p) * N1) - ((1 - p) * N1 / U) ^ 2 * U =
      (1 - p) ^ 2 * N1 ^ 2 / U := by
    field_simp; ring
  rw [hlhs] at hbest
  have hmid : N2 - 2 * (N1 / Z) * N1 + (N1 / Z) ^ 2 * Z = (N2 / Z - (N1 / Z) ^ 2) * Z := by
    field_simp; ring
  have key : (1 - p) ^ 2 * N1 ^ 2 / U = a / (1 + t + t / L * z) * n * Z := by
    have hDe : 1 + t + t / L * z = (L + t * L + t * z) / L := by field_simp
    rw [hDe, hU_def, hN, hp]
    have hD'' : L + t * L + t * z ≠ 0 := by positivity
    have hU : 0 < (1 - t/(1+t)) * (a*n*Z) + (t/(1+t))^2 * (a*z*n*Z/(t*L)) := by
      have : 1 - t/(1+t) = 1/(1+t) := by field_simp; ring
      rw [this]; positivity
    rw [div_eq_iff hU.ne']
    field_simp
    ring
  rw [hmid, key] at hbest
  rw [le_div_iff₀ hn]
  exact le_of_mul_le_mul_right hbest hZ

lemma occ_pos (t : ℝ) (ht : 0 < t) : 0 < occ G t := by
  have hn : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
  exact div_pos (N1_pos t ht) (mul_pos hn (Z_pos t ht))

lemma occ_le (t : ℝ) (ht : 0 < t) : occ G t ≤ t / (1 + t) := by
  unfold occ
  have := Z_pos (G := G) t ht
  have : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
  rw [div_le_iff₀ (show 0 < (Fintype.card V : ℝ) * partitionFn G t from mul_pos this (Z_pos t ht))]
  have := N1_le (G := G) t ht
  unfold sizeMoment1 partitionFn
  linarith

lemma occ_ge (t : ℝ) (ht : 0 < t) :
    t / (1 + t) * (1 - t / (1 + t) * ((∑ v, (G.degree v : ℝ)) / Fintype.card V)) ≤ occ G t := by
  unfold occ
  have := Z_pos (G := G) t ht
  have hn : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
  rw [le_div_iff₀ (show 0 < (Fintype.card V : ℝ) * partitionFn G t from mul_pos hn (Z_pos t ht))]
  have := N1_ge (G := G) t ht
  unfold sizeMoment1 partitionFn
  have e : t / (1 + t) * (1 - t / (1 + t) * ((∑ v, (G.degree v : ℝ)) / Fintype.card V)) *
      (Fintype.card V * ∑ I ∈ indepSets G, t ^ I.card) =
      t / (1 + t) * ((Fintype.card V) - t / (1 + t) * ∑ v, (G.degree v : ℝ)) *
      ∑ I ∈ indepSets G, t ^ I.card := by
    field_simp
  linarith

/-- **Score variance bound.** For a finite nonempty triangle-free graph and fugacity `t > 0`,
with occupancy fraction `a = E_t|I| / n`,
`Var_t |I| / n ≥ a / (1 + t + (t / log (1+t)) log (t(1-a)/a))`. -/
theorem variance_bound (hG : G.CliqueFree 3) (t : ℝ) (ht : 0 < t) :
    occ G t / (1 + t + t / log (1 + t) * log (t * (1 - occ G t) / occ G t)) ≤
      (sizeMoment2 G t / partitionFn G t - (sizeMoment1 G t / partitionFn G t) ^ 2) /
        (Fintype.card V : ℝ) := by
  have hn : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
  have hZ : 0 < partitionFn G t := Z_pos t ht
  have hN1 : 0 < sizeMoment1 G t := N1_pos t ht
  have hL : 0 < log (1 + t) := log_pos (by linarith)
  have ha0 := occ_pos (G := G) t ht
  have hap := occ_le (G := G) t ht
  have hp1 : t / (1 + t) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have ha1 : occ G t < 1 := lt_of_le_of_lt hap hp1
  have hz : 0 ≤ log (t * (1 - occ G t) / occ G t) := by
    apply log_nonneg
    rw [le_div_iff₀ ha0]
    have : occ G t * (1 + t) ≤ t := by
      have := hap; rw [le_div_iff₀ (by linarith)] at this; exact this
    linarith
  have hN : ∑ I ∈ indepSets G, t ^ I.card * (I.card : ℝ) =
      occ G t * (Fintype.card V) * ∑ I ∈ indepSets G, t ^ I.card := by
    change sizeMoment1 G t = occ G t * (Fintype.card V) * partitionFn G t
    unfold occ; field_simp
  apply variance_alg (partitionFn G t) (sizeMoment1 G t) (sizeMoment2 G t) (Fintype.card V)
    (occ G t) t (t / (1 + t)) (log (1 + t)) (log (t * (1 - occ G t) / occ G t))
    (∑ I ∈ indepSets G, t ^ I.card * (Sf G t I * Sf G t I))
    (∑ I ∈ indepSets G, t ^ I.card * (I.card : ℝ) * Sf G t I)
    (∑ I ∈ indepSets G, t ^ I.card * Sf G t I) (∑ v, Tv G t v)
    hZ hn hN1 ht hL rfl rfl hz
  · intro c
    have h0 : 0 ≤ ∑ I ∈ indepSets G, t ^ I.card *
        ((I.card : ℝ) - sizeMoment1 G t / partitionFn G t - c * Sf G t I) ^ 2 :=
      Finset.sum_nonneg (fun I _ => by positivity)
    have e : ∀ I : Finset V, t ^ I.card *
        ((I.card : ℝ) - sizeMoment1 G t / partitionFn G t - c * Sf G t I) ^ 2 =
        t ^ I.card * (I.card : ℝ) ^ 2
        - 2 * (sizeMoment1 G t / partitionFn G t) * (t ^ I.card * (I.card : ℝ))
        + (sizeMoment1 G t / partitionFn G t) ^ 2 * t ^ I.card
        - 2 * c * (t ^ I.card * (I.card : ℝ) * Sf G t I)
        + 2 * c * (sizeMoment1 G t / partitionFn G t) * (t ^ I.card * Sf G t I)
        + c ^ 2 * (t ^ I.card * (Sf G t I * Sf G t I)) := by intro I; ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at h0
    exact h0
  · exact sum_wS_zero t ht
  · exact sum_wMS t ht
  · exact sum_wSS t ht
  · exact sum_Tv_le hG t _ ht ha0 ha1 hN

end Comb

section Analysis
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma hasDerivAt_pow_card (k : ℕ) (t : ℝ) :
    HasDerivAt (fun x : ℝ => x ^ k) ((k : ℝ) * t ^ (k - 1)) t := by
  simpa using hasDerivAt_pow k t

lemma mul_pow_pred (k : ℕ) (t : ℝ) : t * ((k : ℝ) * t ^ (k - 1)) = (k : ℝ) * t ^ k := by
  rcases k with _ | k
  · simp
  · simp [pow_succ]; ring

lemma hasDerivAt_partitionFn (t : ℝ) :
    HasDerivAt (partitionFn G)
      (∑ I ∈ indepSets G, (I.card : ℝ) * t ^ (I.card - 1)) t := by
  unfold partitionFn
  exact HasDerivAt.fun_sum (fun I _ => hasDerivAt_pow_card I.card t)

lemma hasDerivAt_sizeMoment1 (t : ℝ) :
    HasDerivAt (sizeMoment1 G)
      (∑ I ∈ indepSets G, (I.card : ℝ) * t ^ (I.card - 1) * (I.card : ℝ)) t := by
  unfold sizeMoment1
  exact HasDerivAt.fun_sum (fun I _ => (hasDerivAt_pow_card I.card t).mul_const _)

lemma t_mul_dZ (t : ℝ) :
    t * (∑ I ∈ indepSets G, (I.card : ℝ) * t ^ (I.card - 1)) = sizeMoment1 G t := by
  unfold sizeMoment1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro I _
  rw [mul_pow_pred]; ring

lemma t_mul_dN1 (t : ℝ) :
    t * (∑ I ∈ indepSets G, (I.card : ℝ) * t ^ (I.card - 1) * (I.card : ℝ)) =
      sizeMoment2 G t := by
  unfold sizeMoment2
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro I _
  have := mul_pow_pred I.card t
  calc t * ((I.card : ℝ) * t ^ (I.card - 1) * (I.card : ℝ))
      = (t * ((I.card : ℝ) * t ^ (I.card - 1))) * (I.card : ℝ) := by ring
    _ = _ := by rw [this]; ring

/-- The occupancy is `E_t|I| = t Z'(t) / Z(t)`. -/
theorem expectedSize_eq_logDeriv (t : ℝ) :
    t * deriv (partitionFn G) t / partitionFn G t = sizeMoment1 G t / partitionFn G t := by
  rw [(hasDerivAt_partitionFn t).deriv, t_mul_dZ]

variable [Nonempty V]

/-- The variance per vertex `V(t) = Var_t|I| / n`. -/
noncomputable def varPer (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℝ) : ℝ :=
  (sizeMoment2 G t / partitionFn G t - (sizeMoment1 G t / partitionFn G t) ^ 2) /
    (Fintype.card V : ℝ)

lemma hasDerivAt_occ (t : ℝ) (ht : 0 < t) :
    HasDerivAt (occ G) (varPer G t / t) t := by
  have hn : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
  have hZ : 0 < partitionFn G t := Z_pos t ht
  have h1 := hasDerivAt_sizeMoment1 (G := G) t
  have h2 := (hasDerivAt_partitionFn (G := G) t).const_mul (Fintype.card V : ℝ)
  have h := h1.div h2 (by positivity)
  have e : occ G = fun x => sizeMoment1 G x / ((Fintype.card V : ℝ) * partitionFn G x) := rfl
  rw [e]
  convert h using 1
  case e'_4 => ext <;> rfl
  case e'_5 => ext; rfl
  case e'_8 => funext x; simp only [Pi.div_apply]
  have hA := t_mul_dZ (G := G) t
  have hB := t_mul_dN1 (G := G) t
  set A := ∑ I ∈ indepSets G, (I.card : ℝ) * t ^ (I.card - 1)
  set B := ∑ I ∈ indepSets G, (I.card : ℝ) * t ^ (I.card - 1) * (I.card : ℝ)
  have hA' : A = sizeMoment1 G t / t := by rw [← hA]; field_simp
  have hB' : B = sizeMoment2 G t / t := by rw [← hB]; field_simp
  rw [hA', hB']
  unfold varPer
  field_simp

lemma continuousOn_occ : ContinuousOn (occ G) (Ioi 0) := fun t ht =>
  (hasDerivAt_occ t ht).continuousAt.continuousWithinAt

/-- Logarithmic comparison variable `z(t) = log (t (1 - α) / α)`. -/
noncomputable def zf (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℝ) : ℝ :=
  log (t * (1 - occ G t) / occ G t)

lemma occ_lt_one (t : ℝ) (ht : 0 < t) : occ G t < 1 := by
  have := occ_le (G := G) t ht
  have : t / (1 + t) < 1 := by rw [div_lt_one (by linarith)]; linarith
  linarith

lemma zf_nonneg (t : ℝ) (ht : 0 < t) : 0 ≤ zf G t := by
  unfold zf
  have ha0 := occ_pos (G := G) t ht
  have hap := occ_le (G := G) t ht
  apply log_nonneg
  rw [le_div_iff₀ ha0]
  have : occ G t * (1 + t) ≤ t := by
    rw [le_div_iff₀ (by linarith)] at hap; exact hap
  linarith

lemma exp_zf (t : ℝ) (ht : 0 < t) : exp (zf G t) = t * (1 - occ G t) / occ G t := by
  unfold zf
  have := occ_pos (G := G) t ht
  have := occ_lt_one (G := G) t ht
  rw [exp_log (by apply div_pos; apply mul_pos ht; linarith; assumption)]

lemma occ_eq_of_zf (t : ℝ) (ht : 0 < t) : occ G t = t / (t + exp (zf G t)) := by
  rw [exp_zf t ht]
  have := occ_pos (G := G) t ht
  field_simp
  ring

lemma B_ge_one (t : ℝ) (ht : 0 < t) : 1 ≤ t / log (1 + t) := by
  have hL : 0 < log (1 + t) := log_pos (by linarith)
  rw [le_div_iff₀ hL, one_mul]
  have := log_le_sub_one_of_pos (show 0 < 1 + t by linarith)
  linarith

lemma B_le (t : ℝ) (ht : 0 < t) : t / log (1 + t) ≤ 1 + t / 2 := by
  have hL : 0 < log (1 + t) := log_pos (by linarith)
  rw [div_le_iff₀ hL]
  have := log_one_add_ge t ht.le
  rw [div_le_iff₀ (by linarith)] at this
  nlinarith

lemma stepA_ineq (t z a B V : ℝ) (ht : 0 < t) (ha0 : 0 < a) (ha1 : a < 1)
    (hz : exp z = t * (1 - a) / a) (hz0 : 0 ≤ z) (hB1 : 1 ≤ B) (hB2 : B ≤ 1 + t / 2)
    (hV : a / (1 + t + B * z) ≤ V) :
    (1 + z) * (2 + t) * (1 - V / (a * (1 - a))) ≤ 2 * z * (1 + t) := by
  have h1a : 0 < 1 - a := by linarith
  set D := 1 + t + B * z with hD
  have hDpos : 0 < D := by positivity
  have hq1 := one_sub_mul_exp_le_sq z hz0
  have hq2 := one_sub_mul_exp_le_half z hz0
  have hez : exp (-z) = a / (t * (1 - a)) := by
    rw [exp_neg, hz]; field_simp
  -- 1 - V/(a(1-a)) ≤ (t (1 - e^{-z}) + B z) / D
  have hstep : 1 - V / (a * (1 - a)) ≤ (t * (1 - exp (-z)) + B * z) / D := by
    have : 1 / ((1 - a) * D) ≤ V / (a * (1 - a)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have := (div_le_iff₀ hDpos).1 hV
      nlinarith
    have e : (t * (1 - exp (-z)) + B * z) / D = 1 - 1 / ((1 - a) * D) := by
      rw [hez, hD]; field_simp; ring
    linarith
  have hpos : 0 ≤ (1 + z) * (2 + t) := by positivity
  have := mul_le_mul_of_nonneg_left hstep hpos
  refine le_trans this ?_
  rw [mul_div_assoc', div_le_iff₀ hDpos]
  set q := 1 - (1 + z) * exp (-z)
  have hexpand : (1 + z) * (2 + t) * (t * (1 - exp (-z)) + B * z) =
      (2 + t) * (t * (z + q) + (1 + z) * B * z) := by simp only [q]; ring
  rw [hexpand, hD]
  have h3 : (2 + t) * t * q ≤ t * z ^ 2 + t ^ 2 * z / 2 := by
    have : 2 * t * q ≤ t * z ^ 2 := by nlinarith
    have : t ^ 2 * q ≤ t ^ 2 * z / 2 := by nlinarith [sq_nonneg t]
    nlinarith
  have h4 : B * (2 + t) ≤ 2 + 2 * t + t ^ 2 / 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h4 hz0, mul_nonneg (mul_nonneg ht.le (sq_nonneg z)) (sub_nonneg.2 hB1)]

end Analysis


section StepA
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable [Nonempty V]

lemma hasDerivAt_zf (s : ℝ) (hs : 0 < s) :
    HasDerivAt (zf G) ((1 - varPer G s / (occ G s * (1 - occ G s))) / s) s := by
  have ha0 := occ_pos (G := G) s hs
  have ha1 := occ_lt_one (G := G) s hs
  have h1a : 0 < 1 - occ G s := by linarith
  have hocc := hasDerivAt_occ (G := G) s hs
  have hu : HasDerivAt (fun x => x * (1 - occ G x) / occ G x)
      (((1 * (1 - occ G s) + s * (-(varPer G s / s))) * occ G s -
        s * (1 - occ G s) * (varPer G s / s)) / (occ G s) ^ 2) s := by
    apply HasDerivAt.div _ hocc ha0.ne'
    exact (hasDerivAt_id' s).mul ((hocc.const_sub 1))
  have hpos : s * (1 - occ G s) / occ G s ≠ 0 := by positivity
  have := hu.log hpos
  unfold zf
  convert this using 1
  field_simp
  ring

/-- The monotone quantity of Step A: `z e^z / (t (2 + t))`. -/
noncomputable def hA (G : SimpleGraph V) [DecidableRel G.Adj] (s : ℝ) : ℝ :=
  zf G s * exp (zf G s) / (s * (2 + s))

lemma hA_antitone (hG : G.CliqueFree 3) : AntitoneOn (hA G) (Ioi 0) := by
  have hderiv : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt (hA G)
      (((((1 - varPer G s / (occ G s * (1 - occ G s))) / s) * exp (zf G s) +
          zf G s * (exp (zf G s) * ((1 - varPer G s / (occ G s * (1 - occ G s))) / s))) *
          (s * (2 + s)) - zf G s * exp (zf G s) * (1 * (2 + s) + s * 1)) / (s * (2 + s)) ^ 2) s := by
    intro s hs
    have hs : 0 < s := hs
    have hz := hasDerivAt_zf (G := G) s hs
    have h1 := hz.mul hz.exp
    have h2 : HasDerivAt (fun x : ℝ => x * (2 + x)) (1 * (2 + s) + s * 1) s :=
      (hasDerivAt_id' s).mul ((hasDerivAt_id' s).const_add 2)
    exact h1.div h2 (by positivity)
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi 0)
  · intro s hs; exact (hderiv s hs).continuousAt.continuousWithinAt
  · intro s hs; rw [interior_Ioi] at hs; exact (hderiv s hs).hasDerivWithinAt
  · intro s hs
    rw [interior_Ioi] at hs
    have hs : 0 < s := hs
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    have ha0 := occ_pos (G := G) s hs
    have ha1 := occ_lt_one (G := G) s hs
    have hkey := stepA_ineq s (zf G s) (occ G s) (s / log (1 + s)) (varPer G s) hs ha0 ha1
      (exp_zf s hs) (zf_nonneg s hs) (B_ge_one s hs) (B_le s hs) (by
        have := variance_bound (G := G) hG s hs
        unfold varPer
        convert this using 2
        unfold zf; ring)
    set z := zf G s
    set c := 1 - varPer G s / (occ G s * (1 - occ G s))
    have he : 0 < exp z := exp_pos z
    have e : ((c / s) * exp z + z * (exp z * (c / s))) * (s * (2 + s)) -
        z * exp z * (1 * (2 + s) + s * 1) =
        exp z * ((1 + z) * (2 + s) * c - 2 * z * (1 + s)) := by
      field_simp; ring
    rw [e]
    exact mul_nonpos_of_nonneg_of_nonpos he.le (by linarith)

/-- Average degree. -/
noncomputable def avgDeg (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  (∑ v, (G.degree v : ℝ)) / Fintype.card V

lemma avgDeg_nonneg : 0 ≤ avgDeg G := by
  unfold avgDeg; positivity

/-- Small-fugacity upper bound for `z`: `z ≤ d s / (1 - d s/(1+s))`. -/
lemma zf_le_small (s : ℝ) (hs : 0 < s) (hsd : avgDeg G * (s / (1 + s)) < 1) :
    zf G s ≤ avgDeg G * s / (1 - avgDeg G * (s / (1 + s))) := by
  set d := avgDeg G
  set p := s / (1 + s)
  have hp0 : 0 < p := by positivity
  have h1 : 0 < 1 - d * p := by linarith
  have hlow : p * (1 - p * d) ≤ occ G s := by
    have := occ_ge (G := G) s hs
    simpa [d, avgDeg] using this
  set a1 := p * (1 - p * d)
  have ha1pos : 0 < a1 := by
    have : 0 < 1 - p * d := by linarith
    positivity
  have ha0 := occ_pos (G := G) s hs
  have ha1 := occ_lt_one (G := G) s hs
  unfold zf
  have hmono : s * (1 - occ G s) / occ G s ≤ s * (1 - a1) / a1 := by
    rw [div_le_div_iff₀ ha0 ha1pos]
    nlinarith
  have hpos : 0 < s * (1 - occ G s) / occ G s := by
    apply div_pos (mul_pos hs (by linarith)) ha0
  calc log (s * (1 - occ G s) / occ G s) ≤ log (s * (1 - a1) / a1) :=
        log_le_log hpos hmono
    _ ≤ s * (1 - a1) / a1 - 1 := log_le_sub_one_of_pos (lt_of_lt_of_le hpos hmono)
    _ = d * s / (1 - d * p) := by
        simp only [a1, p]
        have h1' : 1 - d * (s / (1 + s)) ≠ 0 := by simp only [p] at h1; linarith
        have h2' : 1 - s / (1 + s) * d ≠ 0 := by
          have : s / (1 + s) * d = d * (s / (1 + s)) := by ring
          rw [this]; exact h1'
        have h3 : 1 + s - s * d ≠ 0 := by
          have : (1 + s) * (1 - d * (s / (1 + s))) = 1 + s - s * d := by field_simp
          rw [← this]; exact mul_ne_zero (by linarith) h1'
        field_simp
        ring

/-- **Step A** (the occupancy bound): `z e^z ≤ d t (1 + t/2)`. -/
theorem stepA (hG : G.CliqueFree 3) (t : ℝ) (ht : 0 < t) :
    zf G t * exp (zf G t) ≤ avgDeg G * t * (1 + t / 2) := by
  set d := avgDeg G
  have hd : 0 ≤ d := avgDeg_nonneg
  set R : ℝ → ℝ := fun s => d / (1 - d * (s / (1 + s))) *
    exp (d * s / (1 - d * (s / (1 + s)))) / (2 + s) with hR
  have hRc : ContinuousAt R 0 := by
    rw [hR]
    have h1 : ContinuousAt (fun s : ℝ => 1 - d * (s / (1 + s))) 0 := by
      apply ContinuousAt.sub continuousAt_const
      apply ContinuousAt.mul continuousAt_const
      exact ContinuousAt.div continuousAt_id (continuousAt_const.add continuousAt_id) (by norm_num)
    have h1ne : (1 - d * ((0:ℝ) / (1 + 0))) ≠ 0 := by norm_num
    apply ContinuousAt.div _ (continuousAt_const.add continuousAt_id) (by norm_num)
    apply ContinuousAt.mul
    · exact ContinuousAt.div continuousAt_const h1 h1ne
    · apply ContinuousAt.rexp
      exact ContinuousAt.div (continuousAt_const.mul continuousAt_id) h1 h1ne
  have hR0 : R 0 = d / 2 := by simp [hR]
  have hlim : Tendsto R (𝓝[>] 0) (𝓝 (d / 2)) := by
    rw [← hR0]; exact hRc.tendsto.mono_left nhdsWithin_le_nhds
  have hant := hA_antitone (G := G) hG
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), hA G t ≤ R s := by
    have hδ : 0 < min t (1 / (d + 1)) := lt_min ht (by positivity)
    filter_upwards [Ioo_mem_nhdsGT hδ] with s hs
    obtain ⟨hs0, hs1⟩ := hs
    have hst : s ≤ t := le_trans hs1.le (min_le_left _ _)
    have hsd' : s < 1 / (d + 1) := lt_of_lt_of_le hs1 (min_le_right _ _)
    have hsd : d * (s / (1 + s)) < 1 := by
      have : d * (s / (1 + s)) ≤ d * s := by
        apply mul_le_mul_of_nonneg_left _ hd
        rw [div_le_iff₀ (by linarith)]; nlinarith
      have : d * s < 1 := by
        rw [lt_div_iff₀ (by linarith)] at hsd'; nlinarith
      linarith
    have h1 : hA G t ≤ hA G s := hant hs0 ht hst
    refine le_trans h1 ?_
    have hzle := zf_le_small (G := G) s hs0 hsd
    have hz0 := zf_nonneg (G := G) s hs0
    set ζ := d * s / (1 - d * (s / (1 + s)))
    have hζ : 0 ≤ ζ := le_trans hz0 hzle
    have hxe := xexp_le hz0 hzle
    unfold hA
    rw [div_le_iff₀ (by positivity)]
    calc zf G s * exp (zf G s) ≤ ζ * exp ζ := hxe
      _ = R s * (s * (2 + s)) := by
        simp only [hR, ζ]
        have : 1 - d * (s / (1 + s)) ≠ 0 := by linarith
        field_simp
  have hfin : hA G t ≤ d / 2 := ge_of_tendsto hlim hev
  unfold hA at hfin
  rw [div_le_iff₀ (by positivity)] at hfin
  linarith

end StepA


section Lambert

lemma exp_le_of_xexp_le {x s w : ℝ} (hx : 0 ≤ x) (hs : 0 ≤ s)
    (hw : w * exp w ≤ x * exp x * (1 + s)) : exp w ≤ exp x * (1 + s * x / (1 + x)) := by
  set c := s * x / (1 + x) with hc
  have hc0 : 0 ≤ c := by positivity
  by_contra hlt
  push Not at hlt
  set E := exp x * (1 + c)
  have hE : 0 < E := by positivity
  have hlogE : log E = x + log (1 + c) := by
    simp only [E]; rw [log_mul (exp_pos x).ne' (by positivity), log_exp]
  have hlog1c : c / (1 + c) ≤ log (1 + c) := by
    have := one_sub_inv_le_log_of_pos (show 0 < 1 + c by positivity)
    have e : 1 - (1 + c)⁻¹ = c / (1 + c) := by field_simp; ring
    linarith
  have hlogc0 : 0 ≤ log (1 + c) := log_nonneg (by linarith)
  have hwE : log E < w := by
    rw [← exp_lt_exp, exp_log hE]; exact hlt
  have hlE0 : 0 ≤ log E := by rw [hlogE]; linarith
  have h1 : log E * E < w * exp w := by
    have : log E * E ≤ log E * exp w := mul_le_mul_of_nonneg_left hlt.le hlE0
    have : log E * exp w < w * exp w := mul_lt_mul_of_pos_right hwE (exp_pos w)
    linarith
  have h2 : x * exp x * (1 + s) ≤ log E * E := by
    rw [hlogE]
    simp only [E]
    have : x * (1 + s) ≤ (x + log (1 + c)) * (1 + c) := by
      have e1 : c * (1 + x) = s * x := by simp only [hc]; field_simp
      have : c ≤ log (1 + c) * (1 + c) := by
        rw [div_le_iff₀ (by positivity)] at hlog1c; linarith
      nlinarith
    have := mul_le_mul_of_nonneg_left this (exp_pos x).le
    nlinarith [exp_pos x]
  linarith

/-- The divided difference of `u ↦ e^{-u}` at `x, y` (its derivative when `x = y`). -/
noncomputable def Jf (x y : ℝ) : ℝ := if x = y then exp (-x) else (exp (-y) - exp (-x)) / (x - y)

lemma sinh_bound {x y : ℝ} (hxy : x < y) :
    exp (-((x + y) / 2)) * (y - x) ≤ exp (-x) - exp (-y) := by
  set δ := (y - x) / 2
  have hδ : 0 ≤ δ := by simp only [δ]; linarith
  have e1 : exp (-x) = exp (-((x + y) / 2)) * exp δ := by rw [← exp_add]; congr 1; simp only [δ]; ring
  have e2 : exp (-y) = exp (-((x + y) / 2)) * exp (-δ) := by rw [← exp_add]; congr 1; simp only [δ]; ring
  have hs : δ ≤ sinh δ := self_le_sinh_iff.2 hδ
  rw [sinh_eq] at hs
  rw [e1, e2]
  have hm := exp_pos (-((x + y) / 2))
  have : y - x = 2 * δ := by simp only [δ]; ring
  rw [this]
  nlinarith

lemma exp_neg_Y_gt : (20 / 47 : ℝ) < exp (-(853 / 1000)) := by
  rw [exp_neg, lt_inv_comm₀ (by norm_num) (exp_pos _)]
  have := exp_Y_lt
  calc exp (853 / 1000 : ℝ) < 47 / 20 := this
    _ = (20 / 47)⁻¹ := by norm_num

lemma exp_neg_X_lt : exp (-(9 / 4 : ℝ)) < 53 / 500 := by
  rw [exp_neg, inv_lt_comm₀ (exp_pos _) (by norm_num)]
  have := exp_X_gt
  calc (53 / 500 : ℝ)⁻¹ = 500 / 53 := by norm_num
    _ < _ := this

lemma I_case1 {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 853 / 1000) :
    exp (-x) + x / (2 * (1 + x)) ≤ 2 * exp (-((x + y) / 2)) := by
  set m := exp (-(x / 2))
  set c := exp (-((853 / 1000 : ℝ) / 2))
  have hm2 : exp (-x) = m ^ 2 := by simp only [m]; rw [← exp_nat_mul]; congr 1; push_cast; ring
  have hc2 : exp (-(853 / 1000 : ℝ)) = c ^ 2 := by
    simp only [c]; rw [← exp_nat_mul]; congr 1; push_cast; ring
  have hmy : exp (-((x + y) / 2)) = m * exp (-(y / 2)) := by
    simp only [m]; rw [← exp_add]; congr 1; ring
  have hyc : c ≤ exp (-(y / 2)) := by simp only [c]; rw [exp_le_exp]; linarith
  have hm1 : m ≤ 1 := by simp only [m]; rw [exp_le_one_iff]; linarith
  have hmc : c ≤ m := by simp only [c, m]; rw [exp_le_exp]; linarith
  have hc0 : 0 < c := exp_pos _
  have hc1 : c ≤ 1 := le_trans hmc hm1
  have hcsq : (20 / 47 : ℝ) < c ^ 2 := by rw [← hc2]; exact exp_neg_Y_gt
  have hc62 : (62 / 100 : ℝ) ≤ c := by nlinarith
  have hfrac : x / (2 * (1 + x)) ≤ 853 / 3706 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  rw [hm2, hmy]
  have h1 : m * c ≤ m * exp (-(y / 2)) := mul_le_mul_of_nonneg_left hyc (le_trans hc0.le hmc)
  nlinarith [mul_nonneg (sub_nonneg.2 hm1) (show 0 ≤ m + 1 - 2 * c by linarith)]

lemma g_antitone (y : ℝ) (hy : 0 ≤ y) :
    AntitoneOn (fun x => 2 * ((exp (-y) - exp (-x)) / (x - y)) - exp (-x) - x / (2 * (1 + x)))
      (Ioi y) := by
  have hderiv : ∀ x ∈ Ioi y, HasDerivAt
      (fun x => 2 * ((exp (-y) - exp (-x)) / (x - y)) - exp (-x) - x / (2 * (1 + x)))
      (2 * (((-(exp (-x) * (-1))) * (x - y) - (exp (-y) - exp (-x)) * 1) / (x - y) ^ 2)
        - exp (-x) * (-1) - (1 * (2 * (1 + x)) - x * (2 * 1)) / (2 * (1 + x)) ^ 2) x := by
    intro x hx
    have hx : y < x := hx
    have hne : x - y ≠ 0 := by linarith
    have h1 : HasDerivAt (fun x => exp (-y) - exp (-x)) (-(exp (-x) * (-1))) x :=
      ((hasDerivAt_neg x).exp).const_sub _
    have h2 : HasDerivAt (fun x : ℝ => x - y) 1 x := (hasDerivAt_id' x).sub_const y
    have h3 := (h1.div h2 hne).const_mul 2
    have h4 : HasDerivAt (fun x => exp (-x)) (exp (-x) * (-1)) x := (hasDerivAt_neg x).exp
    have h5 : HasDerivAt (fun x : ℝ => 2 * (1 + x)) (2 * 1) x :=
      ((hasDerivAt_id' x).const_add 1).const_mul 2
    have h6 := (hasDerivAt_id' x).div h5 (by nlinarith)
    exact (h3.sub h4).sub h6
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi y)
  · intro x hx; exact (hderiv x hx).continuousAt.continuousWithinAt
  · intro x hx; rw [interior_Ioi] at hx; exact (hderiv x hx).hasDerivWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    have hx : y < x := hx
    set k := x - y with hk
    have hk0 : 0 < k := by simp only [hk]; linarith
    set E := exp (-x)
    have hE : 0 < E := exp_pos _
    have hey : exp (-y) = E * exp k := by simp only [E, hk]; rw [← exp_add]; congr 1; ring
    have hq := quadratic_le_exp_of_nonneg hk0.le
    have hfirst : 2 * (((-(E * (-1))) * k - (exp (-y) - E) * 1) / k ^ 2) ≤ -E := by
      rw [hey]
      have : ((-(E * (-1))) * k - (E * exp k - E) * 1) / k ^ 2 ≤ -E / 2 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      linarith
    have hlast : 0 ≤ (1 * (2 * (1 + x)) - x * (2 * 1)) / (2 * (1 + x)) ^ 2 := by
      apply div_nonneg _ (sq_nonneg _); linarith
    linarith

lemma f_antitone (X : ℝ) :
    AntitoneOn (fun y => (exp (-y) - exp (-X)) / (X - y)) (Iio X) := by
  have hderiv : ∀ y ∈ Iio X, HasDerivAt (fun y => (exp (-y) - exp (-X)) / (X - y))
      (((exp (-y) * (-1)) * (X - y) - (exp (-y) - exp (-X)) * (-1)) / (X - y) ^ 2) y := by
    intro y hy
    have hy : y < X := hy
    have h1 : HasDerivAt (fun y => exp (-y) - exp (-X)) (exp (-y) * (-1)) y :=
      ((hasDerivAt_neg y).exp).sub_const _
    have h2 : HasDerivAt (fun y : ℝ => X - y) (-1) y := by
      simpa using (hasDerivAt_id' y).const_sub X
    exact h1.div h2 (by linarith)
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iio X)
  · intro y hy; exact (hderiv y hy).continuousAt.continuousWithinAt
  · intro y hy; rw [interior_Iio] at hy; exact (hderiv y hy).hasDerivWithinAt
  · intro y hy
    rw [interior_Iio] at hy
    have hy : y < X := hy
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    have hX : exp (-X) = exp (-y) * exp (-(X - y)) := by rw [← exp_add]; congr 1; ring
    have h1 := add_one_le_exp (-(X - y))
    have hE := exp_pos (-y)
    rw [hX]
    nlinarith

lemma I_corner : 0 < 2 * ((exp (-(853 / 1000 : ℝ)) - exp (-(9 / 4))) / (9 / 4 - 853 / 1000))
    - exp (-(9 / 4 : ℝ)) - (9 / 4) / (2 * (1 + 9 / 4)) := by
  have h1 := exp_neg_Y_gt
  have h2 := exp_neg_X_lt
  have e : 2 * ((exp (-(853 / 1000 : ℝ)) - exp (-(9 / 4))) / (9 / 4 - 853 / 1000)) =
      (2000 / 1397) * (exp (-(853 / 1000 : ℝ)) - exp (-(9 / 4))) := by ring
  rw [e]
  norm_num
  nlinarith

/-- The low-range inequality `I(x,y) ≥ 0`: `e^{-x} + x/(2(1+x)) ≤ 2 J(x,y)`. -/
lemma I_nonneg {x y : ℝ} (hx : 0 ≤ x) (hxX : x ≤ 9 / 4) (hy : 0 ≤ y) (hyY : y ≤ 853 / 1000) :
    exp (-x) + x / (2 * (1 + x)) ≤ 2 * Jf x y := by
  rcases le_or_gt x y with hxy | hxy
  · have hJ : exp (-((x + y) / 2)) ≤ Jf x y := by
      unfold Jf
      split_ifs with h
      · rw [h]; ring_nf; exact le_rfl
      · have hlt : x < y := lt_of_le_of_ne hxy h
        have := sinh_bound hlt
        rw [show (exp (-y) - exp (-x)) / (x - y) = (exp (-x) - exp (-y)) / (y - x) by
          rw [← neg_div_neg_eq]; ring_nf]
        rw [le_div_iff₀ (by linarith)]; exact this
    have := I_case1 hx hxy hyY
    linarith
  · have hJ : Jf x y = (exp (-y) - exp (-x)) / (x - y) := by
      unfold Jf; simp only [ne_of_gt hxy, ↓reduceIte]
    rw [hJ]
    have hg := g_antitone y hy (show y < x from hxy) (show y < (9 / 4 : ℝ) by linarith) hxX
    simp only at hg
    have hf := f_antitone (9 / 4) (show y < (9 / 4 : ℝ) by linarith)
      (show (853 / 1000 : ℝ) < 9 / 4 by norm_num) hyY
    simp only at hf
    have hc := I_corner
    linarith

/-- Bounds on the divided difference `Q = (x e^x - y e^y)/(x - y)` for `0 ≤ y < x`. -/
lemma Q_bounds {x y : ℝ} (hy : 0 ≤ y) (hxy : y < x) :
    exp x ≤ (x * exp x - y * exp y) / (x - y) ∧
      (x * exp x - y * exp y) / (x - y) ≤ exp x * (1 + y / 2) + y * exp y / 2 := by
  have hk : 0 < x - y := by linarith
  have hey : exp y ≤ exp x := exp_le_exp.2 hxy.le
  constructor
  · rw [le_div_iff₀ hk]; nlinarith
  · rw [div_le_iff₀ hk]
    have ht := tanh_half_le (x - y) hk.le
    have hex : exp x = exp y * exp (x - y) := by rw [← exp_add]; ring_nf
    have hmain : 2 * (exp x - exp y) ≤ (x - y) * (exp x + exp y) := by
      rw [hex]
      have := mul_le_mul_of_nonneg_left ht (exp_pos y).le
      nlinarith [exp_pos y]
    nlinarith [mul_le_mul_of_nonneg_left hmain hy]

/-- The strict contact inequality of the upper range. -/
lemma contact_ineq {x y s B g : ℝ} (hx : 9 / 4 ≤ x) (hy : 0 < y) (hey : exp y < 47 / 20)
    (hs : s = y * exp y / 2) (hB0 : 0 ≤ B) (hB1 : B ≤ 1 + s / 2) (hB2 : B ≤ 3 / 2)
    (hg : g ≤ x + y / 2) : 1 + s + B * g < (1 + x) * (1 + y) := by
  have h1 : B * g ≤ B * (x + y / 2) := mul_le_mul_of_nonneg_left hg hB0
  have h2 : B * x ≤ (1 + s / 2) * x := mul_le_mul_of_nonneg_right hB1 (by linarith)
  have h3 : B * (y / 2) ≤ 3 / 2 * (y / 2) := mul_le_mul_of_nonneg_right hB2 (by linarith)
  have hbr : 0 < x * (1 - exp y / 4) + 1 / 4 - exp y / 2 := by nlinarith
  have hmain : 0 < y * (x * (1 - exp y / 4) + 1 / 4 - exp y / 2) := mul_pos hy hbr
  subst hs
  nlinarith

end Lambert


section Main

/-- **Low range.** If `x = W(td) ≤ 9/4` and the occupancy bound `z e^z ≤ d t (1 + t/2)` holds
for `z = log (t (1-a)/a)`, then `a` is at least the proposed Lambert bound. -/
lemma low_range {W : ℝ → ℝ} (hW : IsLambertW W) {t d a z : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hd : 0 ≤ d) (hx : W (t * d) ≤ 9 / 4) (ha0 : 0 < a) (ha1 : a < 1)
    (hz : exp z = t * (1 - a) / a) (hze : z * exp z ≤ d * t * (1 + t / 2)) :
    (d ≠ 2 → (W (t * d) - W (2 * t)) / (d - 2) ≤ a) ∧
      (d = 2 → t * exp (-W (2 * t)) / (1 + W (2 * t)) ≤ a) := by
  set x := W (t * d) with hx_def
  set y := W (2 * t) with hy_def
  have htd : 0 ≤ t * d := by positivity
  have hx0 : 0 ≤ x := hW.nonneg htd
  have hxs : x * exp x = t * d := hW.spec htd
  have hy0 : 0 < y := hW.pos (by positivity)
  have hys : y * exp y = 2 * t := hW.spec (by positivity)
  have hyY : y ≤ 853 / 1000 := le_trans (hW.mono (by positivity) (by linarith)) (W_two_le hW)
  have hez : exp z ≤ exp x * (1 + t / 2 * x / (1 + x)) := by
    apply exp_le_of_xexp_le hx0 (by positivity)
    rw [hxs]; linarith
  have hI := I_nonneg hx0 hx hy0.le hyY
  set J := Jf x y
  set Q := exp x * (1 + 2 * t * J) with hQ
  have hexx : exp x * exp (-x) = 1 := by rw [← exp_add]; simp
  have hQge : t + exp z ≤ Q := by
    have h1 : exp x * (t / 2 * x / (1 + x)) ≤ exp x * (t * (2 * J - exp (-x))) := by
      apply mul_le_mul_of_nonneg_left _ (exp_pos x).le
      have : x / (2 * (1 + x)) ≤ 2 * J - exp (-x) := by linarith
      have e : t / 2 * x / (1 + x) = t * (x / (2 * (1 + x))) := by field_simp
      rw [e]; exact mul_le_mul_of_nonneg_left this ht0.le
    have e2 : exp x * (t * (2 * J - exp (-x))) = 2 * t * J * exp x - t * (exp x * exp (-x)) := by
      ring
    rw [hexx] at e2
    have e3 : exp x * (1 + t / 2 * x / (1 + x)) = exp x + exp x * (t / 2 * x / (1 + x)) := by ring
    rw [hQ]; nlinarith
  have hzpos : 0 < t + exp z := by positivity
  have ha : a = t / (t + exp z) := by
    rw [hz]; field_simp; ring
  have haQ : t / Q ≤ a := by
    rw [ha]; exact div_le_div_of_nonneg_left ht0.le hzpos hQge
  have hQpos : 0 < Q := lt_of_lt_of_le hzpos hQge
  constructor
  · intro hd2
    have hxy : x ≠ y := by
      intro h
      apply hd2
      have : t * d = 2 * t := by rw [← hxs, ← hys, h]
      nlinarith
    have hJ : J = (exp (-y) - exp (-x)) / (x - y) := by
      simp only [J, Jf, hxy, ↓reduceIte]
    have hsub : x - y ≠ 0 := sub_ne_zero.2 hxy
    have hd2' : d - 2 ≠ 0 := sub_ne_zero.2 hd2
    have hQxy : Q * (x - y) = t * (d - 2) := by
      have hJxy : J * (x - y) = exp (-y) - exp (-x) := by rw [hJ]; field_simp
      have hyy : exp y * exp (-y) = 1 := by rw [← exp_add]; simp
      have h2t : 2 * t = y * exp y := hys.symm
      calc Q * (x - y) = exp x * (x - y) + 2 * t * exp x * (J * (x - y)) := by rw [hQ]; ring
        _ = exp x * (x - y) + 2 * t * exp x * (exp (-y) - exp (-x)) := by rw [hJxy]
        _ = t * (d - 2) := by
          linear_combination hxs + (exp x * exp (-y)) * h2t + (y * exp x) * hyy - (2 * t) * hexx
    have : (x - y) / (d - 2) = t / Q := by
      rw [div_eq_div_iff hd2' hQpos.ne']
      linarith [hQxy]
    rw [this]; exact haQ
  · intro hd2
    have hxy : x = y := by simp only [hx_def, hy_def, hd2]; ring_nf
    have hJ : J = exp (-y) := by simp only [J, Jf, hxy, ↓reduceIte]
    have : t * exp (-y) / (1 + y) = t / Q := by
      rw [hQ, hJ, hxy]
      have hyy : exp y * exp (-y) = 1 := by rw [← exp_add]; simp
      have h2t : 2 * t = y * exp y := hys.symm
      rw [div_eq_div_iff (by positivity) (by positivity)]
      have : t * exp (-y) * (exp y * (1 + 2 * t * exp (-y))) =
          t * (exp y * exp (-y)) + t * (2 * t) * exp (-y) * (exp y * exp (-y)) := by ring
      rw [this, hyy, h2t]
      have : t * (y * exp y) * exp (-y) = t * y * (exp y * exp (-y)) := by ring
      rw [this, hyy]; ring
    rw [this]; exact haQ

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable [Nonempty V]

lemma hasDerivAt_W_comp {W : ℝ → ℝ} (hW : IsLambertW W) {c s : ℝ} (hc : 0 < c) (hs : 0 < s) :
    HasDerivAt (fun s => W (c * s)) (W (c * s) / (c * s * (1 + W (c * s))) * c) s := by
  have h := (hW.hasDerivAt (u := c * s) (by positivity)).comp s
    ((hasDerivAt_id' s).const_mul c)
  rw [mul_one] at h
  exact h

/-- **Main theorem (pointwise Conjecture 12 redux).** For every finite nonempty
triangle-free graph `G` of average degree `d` and every `0 < t ≤ 1`, the hard-core occupancy
fraction `α(t) = E_t|I| / |V(G)|` satisfies `α(t) ≥ (W(td) - W(2t)) / (d - 2)`, with the
continuous value `t e^{-W(2t)} / (1 + W(2t))` at `d = 2`. -/
theorem occupancy_lambert_bound (hG : G.CliqueFree 3) {W : ℝ → ℝ} (hW : IsLambertW W)
    (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (avgDeg G ≠ 2 → (W (t * avgDeg G) - W (2 * t)) / (avgDeg G - 2) ≤ occ G t) ∧
      (avgDeg G = 2 → t * exp (-W (2 * t)) / (1 + W (2 * t)) ≤ occ G t) := by
  set d := avgDeg G with hd_def
  have hd : 0 ≤ d := avgDeg_nonneg
  by_cases hx : W (t * d) ≤ 9 / 4
  · exact low_range hW ht0 ht1 hd hx (occ_pos t ht0) (occ_lt_one t ht0) (exp_zf t ht0)
      (stepA hG t ht0)
  push Not at hx
  set X : ℝ := 9 / 4
  set u0 := X * exp X with hu0
  have hX0 : (0 : ℝ) ≤ X := by norm_num
  have hu0pos : 0 < u0 := by positivity
  have htd0 : 0 ≤ t * d := by positivity
  have htd : u0 < t * d := (hW.lt_iff htd0 hX0).1 hx
  have heX := exp_X_gt
  have hu0big : 2 < u0 := by simp only [hu0, X]; nlinarith
  have hdpos : 0 < d := by
    by_contra h; push Not at h; nlinarith
  have hd2 : 2 < d := by nlinarith
  have hd2' : d ≠ 2 := ne_of_gt hd2
  refine ⟨fun _ => ?_, fun h => absurd h hd2'⟩
  set ts := u0 / d with hts
  have hts0 : 0 < ts := by positivity
  have htst : ts < t := by rw [hts, div_lt_iff₀ hdpos]; linarith
  have hts1 : ts ≤ 1 := by linarith
  set f : ℝ → ℝ := fun s => (W (s * d) - W (2 * s)) / (d - 2) with hf
  -- derivative of the lower function
  set f' : ℝ → ℝ := fun s => (W (d * s) / (d * s * (1 + W (d * s))) * d -
      W (2 * s) / (2 * s * (1 + W (2 * s))) * 2) / (d - 2) with hf'
  have hfd : ∀ s, 0 < s → HasDerivAt f (f' s) s := by
    intro s hs
    have h1 := hasDerivAt_W_comp hW hdpos hs
    have h2 := hasDerivAt_W_comp hW (show (0:ℝ) < 2 by norm_num) hs
    have := (h1.sub h2).div_const (d - 2)
    have e : f = fun s => (W (d * s) - W (2 * s)) / (d - 2) := by
      funext s; simp only [hf, mul_comm s d]
    rw [e]; exact this
  -- the comparison
  have hcomp := image_le_of_deriv_right_lt_deriv_boundary' (f := f) (f' := f') (a := ts) (b := t)
    (B := occ G) (B' := fun s => varPer G s / s)
    (fun s hs => (hfd s (lt_of_lt_of_le hts0 hs.1)).continuousAt.continuousWithinAt)
    (fun s hs => (hfd s (lt_of_lt_of_le hts0 hs.1)).hasDerivWithinAt)
    (by
      have hWts : W (ts * d) = X := by
        rw [hts, div_mul_cancel₀ _ hdpos.ne', hu0]; exact hW.apply_xexp hX0
      exact (low_range hW hts0 hts1 hd (by rw [hWts]) (occ_pos ts hts0) (occ_lt_one ts hts0)
        (exp_zf ts hts0) (stepA hG ts hts0)).1 hd2')
    (fun s hs => (hasDerivAt_occ s (lt_of_lt_of_le hts0 hs.1)).continuousAt.continuousWithinAt)
    (fun s hs => (hasDerivAt_occ s (lt_of_lt_of_le hts0 hs.1)).hasDerivWithinAt)
    (by
      intro s hs hfs
      have hs0 : 0 < s := lt_of_lt_of_le hts0 hs.1
      have hs1 : s ≤ 1 := by linarith [hs.2]
      set x := W (s * d) with hx_def
      set y := W (2 * s) with hy_def
      have hsd0 : 0 ≤ s * d := by positivity
      have hxX : X ≤ x := by
        have : u0 ≤ s * d := by
          have := hs.1; rw [hts, div_le_iff₀ hdpos] at this; linarith
        have h := hW.mono hu0pos.le this
        rwa [hu0, hW.apply_xexp hX0] at h
      have hxs : x * exp x = s * d := hW.spec hsd0
      have hy0 : 0 < y := hW.pos (by positivity)
      have hys : y * exp y = 2 * s := hW.spec (by positivity)
      have hyW2 : y ≤ W 2 := hW.mono (by positivity) (by linarith)
      have hyY : y ≤ 853 / 1000 := le_trans hyW2 (W_two_le hW)
      have hey : exp y < 47 / 20 := by
        have h1 : exp y ≤ exp (W 2) := exp_le_exp.2 hyW2
        have h2 : exp (W 2) = 2 / W 2 := hW.exp_eq (by norm_num)
        have h3 := W_two_gt hW
        have h4 : 2 / W 2 < 47 / 20 := by
          rw [div_lt_iff₀ (by linarith)]; linarith
        linarith
      have hxy : y < x := by simp only [X] at hxX; linarith
      set a := occ G s with ha_def
      have hfa : f s = (x - y) / (d - 2) := by simp only [hf, hx_def, hy_def]
      have ha_eq : a = (x - y) / (d - 2) := by rw [← hfa]; exact hfs.symm
      have ha0 : 0 < a := occ_pos s hs0
      have ha1 : a < 1 := occ_lt_one s hs0
      -- derivative of the lower function at s
      have hf's : f' s = a / (s * ((1 + x) * (1 + y))) := by
        simp only [hf', ha_eq]
        rw [show d * s = s * d by ring, ← hx_def]
        rw [← hy_def]
        have hd2'' : d - 2 ≠ 0 := by linarith
        have hx1 : 1 + x ≠ 0 := by positivity
        have hy1 : 1 + y ≠ 0 := by positivity
        have hdne : d ≠ 0 := by positivity
        have hsne : s ≠ 0 := by positivity
        field_simp
        ring
      -- variance bound
      have hvar := variance_bound (G := G) hG s hs0
      set B := s / log (1 + s)
      set z := zf G s
      have hvar' : a / (1 + s + B * z) ≤ varPer G s := by
        unfold varPer; simp only [B, z, zf, ha_def]
        convert hvar using 2
      -- identify z
      set Q := (x * exp x - y * exp y) / (x - y) with hQ
      have hQb := Q_bounds hy0.le hxy
      have hQa : Q = s / a := by
        rw [hQ, ha_eq, hxs, hys]
        have : x - y ≠ 0 := by linarith
        have : d - 2 ≠ 0 := by linarith
        field_simp
      have hzQ : z = log (Q - s) := by
        simp only [z, zf]; congr 1; rw [hQa, ← ha_def]; field_simp
      have hexX : 1 < exp x := one_lt_exp_iff.2 (by simp only [X] at hxX; linarith)
      have hQs : 0 < Q - s := by linarith [hQb.1]
      have hzle : z ≤ x + y / 2 := by
        rw [hzQ]
        have h1 : Q - s ≤ exp x * (1 + y / 2) := by
          have := hQb.2; rw [show y * exp y / 2 = s by linarith] at this; linarith
        calc log (Q - s) ≤ log (exp x * (1 + y / 2)) := log_le_log hQs h1
          _ = x + log (1 + y / 2) := by rw [log_mul (exp_pos x).ne' (by positivity), log_exp]
          _ ≤ x + y / 2 := by
              have := log_le_sub_one_of_pos (show 0 < 1 + y / 2 by positivity)
              linarith
      have hB1 := B_ge_one s hs0
      have hB2 := B_le s hs0
      have hcont := contact_ineq (s := s) (B := B) (g := z) hxX hy0 hey (by linarith)
        (by linarith) hB2 (by linarith) hzle
      have hz0 := zf_nonneg (G := G) s hs0
      have hD : 0 < 1 + s + B * z := by positivity
      rw [hf's]
      have : a / (s * ((1 + x) * (1 + y))) < a / (1 + s + B * z) / s := by
        rw [div_div, div_lt_div_iff₀ (by positivity) (by positivity)]
        have := mul_lt_mul_of_pos_left hcont (mul_pos ha0 hs0)
        nlinarith
      calc a / (s * ((1 + x) * (1 + y))) < a / (1 + s + B * z) / s := this
        _ ≤ varPer G s / s := div_le_div_of_nonneg_right hvar' hs0.le)
  have := hcomp (show t ∈ Icc ts t from ⟨htst.le, le_rfl⟩)
  simpa [hf] using this

end Main


section Statement

/-- Membership in `indepSets G` is exactly Mathlib's `SimpleGraph.IsIndepSet`. -/
theorem mem_indepSets_iff_isIndepSet {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (I : Finset V) :
    I ∈ indepSets G ↔ G.IsIndepSet (I : Set V) := by
  unfold indepSets
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- **Conjecture 12 redux of Buys, van den Heuvel and Kang (pointwise average-degree
occupancy bound).** Let `G` be a finite nonempty triangle-free graph with average degree `d`,
let `W` be the nonnegative inverse of `x ↦ x e^x` on `[0, ∞)`, and let `0 < t ≤ 1`.
Let `Z(t) = ∑_{I independent} t^{|I|}` and let `E_t|I| = (∑_I |I| t^{|I|}) / Z(t)` be the
expected size of a hard-core random independent set of fugacity `t`. Then
`E_t|I| / |V(G)| ≥ (W(td) - W(2t)) / (d - 2)` when `d ≠ 2`, and
`E_t|I| / |V(G)| ≥ t e^{-W(2t)} / (1 + W(2t))` when `d = 2`. -/
theorem conjecture12_redux {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.CliqueFree 3)
    (W : ℝ → ℝ) (hW : ∀ u : ℝ, 0 ≤ u → 0 ≤ W u ∧ W u * exp (W u) = u)
    (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    let d : ℝ := (∑ v, (G.degree v : ℝ)) / Fintype.card V
    let Z : ℝ := ∑ I ∈ indepSets G, t ^ I.card
    let EI : ℝ := (∑ I ∈ indepSets G, (I.card : ℝ) * t ^ I.card) / Z
    (d ≠ 2 → (W (t * d) - W (2 * t)) / (d - 2) ≤ EI / Fintype.card V) ∧
      (d = 2 → t * exp (-W (2 * t)) / (1 + W (2 * t)) ≤ EI / Fintype.card V) := by
  intro d Z EI
  have hocc : EI / Fintype.card V = occ G t := by
    simp only [EI, Z, occ, sizeMoment1, partitionFn]
    rw [div_div, mul_comm (∑ I ∈ indepSets G, t ^ I.card)]
    congr 1
    apply Finset.sum_congr rfl; intro I _; ring
  rw [hocc]
  exact occupancy_lambert_bound hG hW t ht0 ht1

/-- The same statement for the concrete Lambert function `lambertW`. -/
theorem conjecture12_redux_lambertW {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.CliqueFree 3)
    (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    let d : ℝ := (∑ v, (G.degree v : ℝ)) / Fintype.card V
    let Z : ℝ := ∑ I ∈ indepSets G, t ^ I.card
    let EI : ℝ := (∑ I ∈ indepSets G, (I.card : ℝ) * t ^ I.card) / Z
    (d ≠ 2 → (lambertW (t * d) - lambertW (2 * t)) / (d - 2) ≤ EI / Fintype.card V) ∧
      (d = 2 → t * exp (-lambertW (2 * t)) / (1 + lambertW (2 * t)) ≤ EI / Fintype.card V) :=
  conjecture12_redux G hG lambertW isLambertW_lambertW t ht0 ht1

end Statement

end BuysOccupancyLambert


/-!
# Buys–van den Heuvel–Kang: the asymptotic occupancy bound (Conjecture 12)

`Conjectures.BuysOccupancyLambert` proves Conjecture 12 redux: a finite nonempty triangle-free
graph of average degree `d ≠ 2` has hard-core occupancy fraction
`E_t|I| / |V| ≥ (W(td) - W(2t)) / (d - 2)` for `0 < t ≤ 1`, where `W` is the nonnegative inverse
of `x ↦ x e^x`. This module deduces the asymptotic theorem of
`results/buys-van-den-heuvel-kang-occupancy/PROOF.md`.

* `log_sub_log_log_le`: `log u - log log u ≤ W(u)` for `u ≥ e`.
* `occupancy_ge_log_sub_log_log`: if `td ≥ e`, the occupancy fraction is at least
  `(log(td) - log log(td) - 1) / d`.
* `log_log_add_one_le`: `log log u + 1 ≤ ε log u` for `ε > 0` and `u ≥ threshold ε`, where
  `threshold ε = max(e, (2/ε)^(2/ε))`.
* `uniform_asymptotic`: for every `ε > 0` there is `M > 0` such that every finite nonempty
  triangle-free graph and every `0 < t ≤ 1` with `td ≥ M` satisfy
  `E_t|I| / |V| ≥ (1 - ε) log(td) / d`.
* `conjecture12`: the case `t = 1`, for a uniformly random independent set.
  `conjecture12_logDeriv` writes the expected size as `Z'(1) / Z(1)`, as the source does.
* `tendsto_lambert_quotient`: the bound that `conjecture12_redux` gives at `d = 2` is the limit of
  the quotient above as `d → 2`.
* `Mission.pointwise` and `Mission.uniform_asymptotic`: the two statements of the Prove2Me mission
  `hard-core-average-degree-occupancy`, on that mission's own definitions.

`PROOF.md` proves the asymptotic theorem by a free-energy argument. The proof here goes through
the pointwise bound instead.
-/

namespace BuysOccupancyAsymptotic
open Real Filter Topology BuysOccupancyLambert

/-! ### The Lambert function and iterated logarithms -/

/-- For `u ≥ e`, a Lambert function satisfies `log u - log log u ≤ W u`. -/
lemma log_sub_log_log_le {W : ℝ → ℝ} (hW : IsLambertW W) {u : ℝ} (hu : exp 1 ≤ u) :
    log u - log (log u) ≤ W u := by
  have hu0 : 0 < u := (exp_pos 1).trans_le hu
  have hL : 1 ≤ log u := (le_log_iff_exp_le hu0).2 hu
  have hL0 : 0 < log u := by linarith
  have hLL : 0 ≤ log (log u) := log_nonneg hL
  have hx : 0 ≤ log u - log (log u) := by linarith [log_le_sub_one_of_pos hL0]
  rw [← xexp_le_iff hx (hW.nonneg hu0.le), hW.spec hu0.le, exp_sub, exp_log hu0, exp_log hL0,
    mul_div_assoc', div_le_iff₀ hL0]
  nlinarith [mul_nonneg hLL hu0.le]

/-- The value of `td` from which the bound with factor `1 - ε` is proved. -/
noncomputable def threshold (ε : ℝ) : ℝ := max (exp 1) ((2 / ε) ^ (2 / ε))

lemma threshold_pos (ε : ℝ) : 0 < threshold ε := (exp_pos 1).trans_le (le_max_left _ _)

/-- For `ε > 0` and `u ≥ threshold ε`, `log log u + 1 ≤ ε log u`. -/
lemma log_log_add_one_le {ε u : ℝ} (hε : 0 < ε) (hu : threshold ε ≤ u) :
    log (log u) + 1 ≤ ε * log u := by
  have hu1 : exp 1 ≤ u := (le_max_left _ _).trans hu
  have hL : 0 < log u := by
    linarith [(le_log_iff_exp_le ((exp_pos 1).trans_le hu1)).2 hu1]
  have h2 : 0 < 2 / ε := by positivity
  have h3 : 2 / ε * log (2 / ε) ≤ log u := by
    rw [← log_rpow h2]
    exact log_le_log (rpow_pos_of_pos h2 _) ((le_max_right _ _).trans hu)
  have h4 : log (2 / ε) ≤ ε / 2 * log u := by
    have h := mul_le_mul_of_nonneg_left h3 (show 0 ≤ ε / 2 by positivity)
    rwa [← mul_assoc, show ε / 2 * (2 / ε) = 1 by field_simp, one_mul] at h
  have h5 : log (log u) = log (ε / 2 * log u) + log (2 / ε) := by
    rw [← log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
  linarith [log_le_sub_one_of_pos (show 0 < ε / 2 * log u by positivity)]

/-! ### The asymptotic bound -/

/-- Let `G` be a finite nonempty triangle-free graph of average degree `d`, and let `0 < t ≤ 1`
with `td ≥ e`. Then `E_t|I| / |V| ≥ (log(td) - log log(td) - 1) / d`. -/
theorem occupancy_ge_log_sub_log_log {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.CliqueFree 3)
    (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    let d : ℝ := (∑ v, (G.degree v : ℝ)) / Fintype.card V
    let Z : ℝ := ∑ I ∈ indepSets G, t ^ I.card
    let EI : ℝ := (∑ I ∈ indepSets G, (I.card : ℝ) * t ^ I.card) / Z
    exp 1 ≤ t * d →
      (log (t * d) - log (log (t * d)) - 1) / d ≤ EI / Fintype.card V := by
  intro d Z EI hd
  have hW := isLambertW_lambertW
  have hd0 : 0 ≤ d := by positivity
  have hd2 : 2 < d := by nlinarith [exp_one_gt_d9]
  have h1 : lambertW (2 * t) ≤ 1 := by
    have h := (hW.mono (by positivity) (show 2 * t ≤ 2 by linarith)).trans (W_two_le hW)
    linarith
  have h2 : lambertW (2 * t) ≤ lambertW (t * d) := hW.mono (by positivity) (by nlinarith)
  calc (log (t * d) - log (log (t * d)) - 1) / d
      ≤ (lambertW (t * d) - lambertW (2 * t)) / d := by
        apply div_le_div_of_nonneg_right _ hd0
        linarith [log_sub_log_log_le hW hd]
    _ ≤ (lambertW (t * d) - lambertW (2 * t)) / (d - 2) :=
        div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
    _ ≤ EI / Fintype.card V := (conjecture12_redux_lambertW G hG t ht0 ht1).1 hd2.ne'

/-- The uniform bound with its threshold written out. Let `ε > 0`, let `G` be a finite nonempty
triangle-free graph of average degree `d`, and let `0 < t ≤ 1` with `td ≥ threshold ε`. Then
`E_t|I| / |V| ≥ (1 - ε) log(td) / d`. -/
theorem occupancy_ge_of_threshold_le {ε : ℝ} (hε : 0 < ε)
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.CliqueFree 3)
    (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    let d : ℝ := (∑ v, (G.degree v : ℝ)) / Fintype.card V
    let Z : ℝ := ∑ I ∈ indepSets G, t ^ I.card
    let EI : ℝ := (∑ I ∈ indepSets G, (I.card : ℝ) * t ^ I.card) / Z
    threshold ε ≤ t * d → (1 - ε) * log (t * d) / d ≤ EI / Fintype.card V := by
  intro d Z EI hd
  have hd0 : 0 ≤ d := by positivity
  refine le_trans (div_le_div_of_nonneg_right ?_ hd0)
    (occupancy_ge_log_sub_log_log G hG t ht0 ht1 ((le_max_left _ _).trans hd))
  linarith [log_log_add_one_le hε hd]

/-- **Uniform asymptotic lower bound for the hard-core occupancy fraction.** For every `ε > 0`
there is `M > 0`, depending only on `ε`, such that the following holds for every finite nonempty
triangle-free graph `G` and every `0 < t ≤ 1`. Let `d` be the average degree of `G`, let
`Z(t) = ∑_{I independent} t^{|I|}`, and let `E_t|I| = (∑_I |I| t^{|I|}) / Z(t)` be the expected
size of a hard-core random independent set of fugacity `t`. If `td ≥ M`, then
`E_t|I| / |V(G)| ≥ (1 - ε) log(td) / d`. -/
theorem uniform_asymptotic (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧
      ∀ (V : Type*) [Fintype V] [DecidableEq V] [Nonempty V]
        (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℝ),
        G.CliqueFree 3 → 0 < t → t ≤ 1 →
        let d : ℝ := (∑ v, (G.degree v : ℝ)) / Fintype.card V
        let Z : ℝ := ∑ I ∈ indepSets G, t ^ I.card
        let EI : ℝ := (∑ I ∈ indepSets G, (I.card : ℝ) * t ^ I.card) / Z
        M ≤ t * d → (1 - ε) * log (t * d) / d ≤ EI / Fintype.card V :=
  ⟨threshold ε, threshold_pos ε, fun _ _ _ _ G _ t hG ht0 ht1 =>
    occupancy_ge_of_threshold_le hε G hG t ht0 ht1⟩

/-- **Conjecture 12 of Buys, van den Heuvel and Kang.** For every `ε > 0` there is `d₀ > 0` such
that every finite triangle-free graph `G` of average degree `d ≥ d₀` satisfies
`(∑_{I independent} |I|) / #{I independent} ≥ (1 - ε) |V(G)| log(d) / d`. The left side is the
expected size of a uniformly random independent set. The source writes `1 + o(1)` as `d → ∞` for
the factor `1 - ε`. The graph without vertices has average degree `0`, as in the source, so the
hypothesis `d ≥ d₀` excludes it. -/
theorem conjecture12 (ε : ℝ) (hε : 0 < ε) :
    ∃ d₀ : ℝ, 0 < d₀ ∧
      ∀ (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.CliqueFree 3 →
        let d : ℝ := (∑ v, (G.degree v : ℝ)) / Fintype.card V
        d₀ ≤ d →
          (1 - ε) * Fintype.card V * log d / d ≤
            (∑ I ∈ indepSets G, (I.card : ℝ)) / (indepSets G).card := by
  refine ⟨threshold ε, threshold_pos ε, ?_⟩
  intro V _ _ G _ hG d hd
  rcases isEmpty_or_nonempty V with hV | hV
  · have hd0 : d = 0 := by simp [d]
    linarith [threshold_pos ε]
  · have h := occupancy_ge_of_threshold_le hε G hG 1 one_pos le_rfl (by rwa [one_mul])
    simp only [one_mul, one_pow, mul_one, Finset.sum_const, nsmul_eq_mul] at h
    rw [le_div_iff₀ (Nat.cast_pos.2 Fintype.card_pos)] at h
    calc (1 - ε) * Fintype.card V * log d / d = (1 - ε) * log d / d * Fintype.card V := by ring
      _ ≤ _ := h

/-- **Conjecture 12 with the logarithmic derivative, as displayed in the source.** For every
`ε > 0` there is `d₀ > 0` such that every finite triangle-free graph `G` of average degree
`d ≥ d₀` satisfies `Z'(1) / Z(1) ≥ (1 - ε) (log(d) / d) |V(G)|`. Here `Z = partitionFn G` is the
independence polynomial `Z(t) = ∑_{I independent} t^{|I|}`. -/
theorem conjecture12_logDeriv (ε : ℝ) (hε : 0 < ε) :
    ∃ d₀ : ℝ, 0 < d₀ ∧
      ∀ (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.CliqueFree 3 →
        let d : ℝ := (∑ v, (G.degree v : ℝ)) / Fintype.card V
        d₀ ≤ d →
          (1 - ε) * (log d / d) * Fintype.card V ≤
            deriv (partitionFn G) 1 / partitionFn G 1 := by
  obtain ⟨d₀, hd₀, h⟩ := conjecture12 ε hε
  refine ⟨d₀, hd₀, ?_⟩
  intro V _ _ G _ hG d hd
  have h1 := expectedSize_eq_logDeriv (G := G) 1
  simp only [one_mul, sizeMoment1, one_pow] at h1
  rw [h1]
  calc (1 - ε) * (log d / d) * Fintype.card V = (1 - ε) * Fintype.card V * log d / d := by ring
    _ ≤ _ := h V G hG hd
    _ = _ := by simp [partitionFn]

/-! ### The pointwise bound at average degree two -/

/-- For `t > 0`, the quotient `(W(td) - W(2t)) / (d - 2)` tends to `t e^{-W(2t)} / (1 + W(2t))`
as `d → 2`. This limit is the bound that `conjecture12_redux` gives at `d = 2`. -/
theorem tendsto_lambert_quotient {W : ℝ → ℝ} (hW : IsLambertW W) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun d => (W (t * d) - W (2 * t)) / (d - 2)) (𝓝[≠] 2)
      (𝓝 (t * exp (-W (2 * t)) / (1 + W (2 * t)))) := by
  have h := (hasDerivAt_W_comp hW ht (zero_lt_two (α := ℝ))).tendsto_slope
  rw [mul_comm t 2] at h
  have hy : 0 < W (2 * t) := hW.pos (by positivity)
  have hv : t * exp (-W (2 * t)) / (1 + W (2 * t)) =
      W (2 * t) / (2 * t * (1 + W (2 * t))) * t := by
    rw [exp_neg, hW.exp_eq (by positivity)]
    field_simp
  rw [hv]
  refine h.congr fun d => ?_
  rw [slope_def_field, mul_comm t 2]

/-! ### The Prove2Me mission -/

namespace Mission

/-! The five definitions below are those of
`integrations/prove2me/Definitions/Def_Prove2MeAverageDegreeOccupancy.lean`, unchanged. The
theorems after them show that they agree with the definitions used above. -/

def TriangleFree {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a

noncomputable def avgDegree {V : Type} [Fintype V] (G : SimpleGraph V) : ℝ := by
  classical
  exact (∑ u : V, ∑ v : V, if G.Adj u v then (1 : ℝ) else 0) / Fintype.card V

noncomputable def independentSets {V : Type} [Fintype V] (G : SimpleGraph V) :
    Finset (Finset V) := by
  classical
  exact Finset.univ.powerset.filter
    (fun S => ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v)

noncomputable def occupancy {V : Type} [Fintype V] (G : SimpleGraph V) (t : ℝ) : ℝ :=
  let sets := independentSets G
  (∑ S ∈ sets, (S.card : ℝ) * t^S.card) / (∑ S ∈ sets, t^S.card) / Fintype.card V

noncomputable def W (x : ℝ) : ℝ :=
  sSup {w : ℝ | 0 ≤ w ∧ w * Real.exp w = x}

/-- The mission's triangle predicate is Mathlib's `CliqueFree 3`. -/
theorem triangleFree_iff {V : Type} (G : SimpleGraph V) : TriangleFree G ↔ G.CliqueFree 3 := by
  classical
  constructor
  · intro h s hs
    obtain ⟨a, b, c, hab, hac, hbc, -⟩ := SimpleGraph.is3Clique_iff.1 hs
    exact h a b c hab hbc hac.symm
  · intro h a b c hab hbc hca
    exact h {a, b, c} (SimpleGraph.is3Clique_triple_iff.2 ⟨hab, hca.symm, hbc⟩)

/-- The mission's average degree is the mean of the vertex degrees. -/
theorem avgDegree_eq {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    avgDegree G = (∑ v, (G.degree v : ℝ)) / Fintype.card V := by
  have h : ∀ v, (∑ w, if G.Adj v w then (1 : ℝ) else 0) = G.degree v := fun v => by
    rw [Finset.sum_boole, ← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]
  simp only [← h]
  unfold avgDegree
  congr!

/-- The mission's independent sets are the ones used above. -/
theorem independentSets_eq {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : independentSets G = indepSets G := by
  ext I
  simp [independentSets, mem_indepSets]

/-- The mission's occupancy is the fraction `E_t|I| / |V|`. -/
theorem occupancy_eq {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (t : ℝ) :
    occupancy G t =
      (∑ I ∈ indepSets G, (I.card : ℝ) * t ^ I.card) / (∑ I ∈ indepSets G, t ^ I.card) /
        Fintype.card V := by
  simp only [occupancy, independentSets_eq]

/-- The mission's `W` is `lambertW`. Both are `0` at negative arguments. -/
theorem W_eq_lambertW : W = lambertW := by
  funext x
  unfold W
  rcases le_or_gt 0 x with hx | hx
  · have h : {w : ℝ | 0 ≤ w ∧ w * exp w = x} = {lambertW x} := by
      ext w
      constructor
      · rintro ⟨hw, rfl⟩
        exact (isLambertW_lambertW.apply_xexp hw).symm
      · rintro rfl
        exact isLambertW_lambertW x hx
    rw [h, csSup_singleton]
  · have h : {w : ℝ | 0 ≤ w ∧ w * exp w = x} = ∅ := by
      refine Set.eq_empty_of_forall_notMem ?_
      rintro w ⟨hw, rfl⟩
      exact not_le.2 hx (mul_nonneg hw (exp_pos w).le)
    rw [h, Real.sSup_empty]
    simp [lambertW, not_le.2 hx]

/-- The mission's `goal.lean`: Conjecture 12 redux. -/
theorem pointwise {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (hG : TriangleFree G) (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1) :
    let d := avgDegree G
    (if d = 2 then t * Real.exp (-W (2*t)) / (1 + W (2*t))
     else (W (t*d) - W (2*t)) / (d-2)) ≤ occupancy G t := by
  classical
  intro d
  have h := conjecture12_redux_lambertW G ((triangleFree_iff G).1 hG) t ht ht'
  rw [occupancy_eq, W_eq_lambertW, show d = _ from avgDegree_eq G]
  split_ifs with hd
  · exact h.2 hd
  · exact h.1 hd

/-- The mission's `uniform-asymptotic.lean`: the theorem `uniform_asymptotic` above for graphs on
`Fin n`. -/
theorem uniform_asymptotic (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ (n : ℕ) (_hn : 0 < n) (G : SimpleGraph (Fin n)) (t : ℝ),
      TriangleFree G → 0 < t → t ≤ 1 → M ≤ t*avgDegree G →
      (1-ε) * Real.log (t*avgDegree G) / avgDegree G ≤ occupancy G t := by
  classical
  obtain ⟨M, hM, h⟩ := BuysOccupancyAsymptotic.uniform_asymptotic.{0} ε hε
  refine ⟨M, hM, fun n hn G t hG ht ht' hMd => ?_⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [avgDegree_eq] at hMd ⊢
  rw [occupancy_eq]
  exact h (Fin n) G t ((triangleFree_iff G).1 hG) ht ht' hMd

end Mission

end BuysOccupancyAsymptotic

theorem solution {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (hG : Prove2MeAverageDegreeOccupancy.TriangleFree G)
    (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1) :
    let d := Prove2MeAverageDegreeOccupancy.avgDegree G
    (if d = 2 then
        t * Real.exp (-Prove2MeAverageDegreeOccupancy.W (2*t)) /
          (1 + Prove2MeAverageDegreeOccupancy.W (2*t))
     else
        (Prove2MeAverageDegreeOccupancy.W (t*d) -
          Prove2MeAverageDegreeOccupancy.W (2*t)) / (d-2))
      ≤ Prove2MeAverageDegreeOccupancy.occupancy G t :=
  BuysOccupancyAsymptotic.Mission.pointwise G hG t ht ht'
