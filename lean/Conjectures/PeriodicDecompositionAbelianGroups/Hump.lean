import Conjectures.PeriodicDecompositionAbelianGroups.CompactQuotients
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Lemma 12 and its data

`Hump c v` collects the assumptions of Section 4.3 on the compact group `X`, the element `c` and the
function `v`. The two examples of the written proof are `hump_circle` and `hump_padic`. `coc v c` is
the cocycle `V(k, x)`, and `exists_approx` gives the functions `F(k, ·)`.
-/

open Filter Topology Set

namespace PeriodicDecompositionAbelianGroups

universe u

variable {X : Type u} [AddCommGroup X] [TopologicalSpace X]

/-- The multiples of `c` are distinct and dense, and `v` is a function with values in `[0, 1]` and
`v 0 = 0` that is continuous away from `0` and agrees there with no continuous function. -/
structure Hump (c : X) (v : X → ℝ) : Prop where
  order : ∀ k : ℤ, k • c = 0 → k = 0
  dense : DenseRange fun k : ℤ => k • c
  bound : ∀ x, v x ∈ Icc (0 : ℝ) 1
  zero : v 0 = 0
  cont : ∀ x, x ≠ 0 → ContinuousAt v x
  noext : ¬ ∃ w : X → ℝ, Continuous w ∧ ∀ x, x ≠ 0 → w x = v x

variable [IsTopologicalAddGroup X] [CompactSpace X] [T2Space X] {c : X} {v : X → ℝ}

omit [T2Space X] in
lemma denseRange_add_nsmul {c : X} (h : DenseRange fun k : ℤ => k • c) (x : X) :
    DenseRange fun k : ℕ => x + k • c :=
  (Homeomorph.addLeft x).surjective.denseRange.comp (denseRange_zsmul_iff_nsmul.1 h)
    (Homeomorph.addLeft x).continuous

omit [T2Space X] in
/-- **Lemma 12.** There is no continuous `w` for which the sums `∑_{s < k} (v - w)(x + s c)` are
bounded uniformly in `x` and `k`. -/
theorem lemma12 (H : Hump c v) {w : X → ℝ} (hw : Continuous w) (C : ℝ) :
    ¬ ∀ (k : ℕ) x, |∑ s ∈ Finset.range k, (v - w) (x + s • c)| ≤ C := by
  intro hC
  let h := potential (v - w) c
  have hb : Bdd h := potential_bdd hC
  have hs : ∀ x, h (x + c) = h x + (v - w) x := potential_add hC
  have hcont : ∀ x, x ≠ 0 → ContinuousAt (v - w) x := fun x hx => (H.cont x hx).sub hw.continuousAt
  have hosc : ∀ x, x ≠ 0 → osc h (x + c) = osc h x := fun x hx =>
    osc_shift hb (hcont x hx) (Eventually.of_forall hs)
  have hle : ∀ x y, osc h x ≤ osc h y := by
    intro x y
    have hcl : IsClosed {y | osc h x ≤ osc h y} :=
      upperSemicontinuous_iff_isClosed_preimage.1 (osc_usc hb) (osc h x)
    by_cases hx : ∀ k : ℕ, x + k • c ≠ 0
    · have h1 : ∀ k : ℕ, osc h (x + k • c) = osc h x := by
        intro k
        induction k with
        | zero => simp
        | succ k ih => rw [succ_nsmul, ← add_assoc, hosc _ (hx k), ih]
      refine closure_minimal ?_ hcl (denseRange_add_nsmul H.dense x y)
      rintro _ ⟨k, rfl⟩; exact (h1 k).ge
    · push Not at hx
      obtain ⟨k, hk⟩ := hx
      have h1 : ∀ j : ℕ, osc h (x + j • -c) = osc h x := by
        intro j
        induction j with
        | zero => simp
        | succ j ih =>
          have h2 : x + (j + 1) • -c ≠ 0 := by
            intro h0
            have h3 : ((k + j + 1 : ℕ) : ℤ) • c = 0 := by
              rw [natCast_zsmul]
              have : (k + j + 1) • c = (x + k • c) - (x + (j + 1) • -c) := by
                rw [smul_neg, show k + j + 1 = k + (j + 1) by omega, add_smul]; abel
              rw [this, hk, h0, sub_zero]
            have := H.order _ h3
            omega
          rw [← ih, ← hosc _ h2]
          congr 1
          rw [succ_nsmul]; abel
      have hd : DenseRange fun k : ℤ => k • -c := by
        have h2 := H.dense.comp (neg_surjective (G := ℤ)).denseRange continuous_of_discreteTopology
        have h3 : (fun k : ℤ => k • -c) = (fun k : ℤ => k • c) ∘ Neg.neg := funext fun k => by simp
        rw [h3]; exact h2
      refine closure_minimal ?_ hcl (denseRange_add_nsmul hd x y)
      rintro _ ⟨k, rfl⟩; exact (h1 k).ge
  have hup : Continuous (up h) := continuous_iff_continuousAt.2 fun x =>
    continuousAt_up hb (Eventually.of_forall fun y => le_antisymm (hle y x) (hle x y))
  refine H.noext ⟨fun x => w x + up h (x + c) - up h x, by fun_prop, fun x hx => ?_⟩
  have := up_shift hb (hcont x hx) (Eventually.of_forall hs)
  show w x + up h (x + c) - up h x = v x
  rw [this, Pi.sub_apply]; ring

/-- The cocycle `V(k, x)`. -/
noncomputable def coc (v : X → ℝ) (c : X) : ℤ → X → ℝ
  | Int.ofNat k, x => ∑ s ∈ Finset.range k, v (x + s • c)
  | Int.negSucc k, x => -∑ s ∈ Finset.range (k + 1), v (x - (k + 1) • c + s • c)

omit [TopologicalSpace X] [IsTopologicalAddGroup X] [CompactSpace X] [T2Space X] in
lemma coc_nat (k : ℕ) (x : X) : coc v c k x = ∑ s ∈ Finset.range k, v (x + s • c) := rfl

omit [TopologicalSpace X] [IsTopologicalAddGroup X] [CompactSpace X] [T2Space X] in
lemma coc_neg (k : ℕ) (x : X) : coc v c (-k) x = -coc v c k (x - k • c) := by
  cases k with
  | zero => simp [show coc v c 0 x = 0 from by simpa using coc_nat (v := v) (c := c) 0 x]
  | succ k => rfl

omit [TopologicalSpace X] [IsTopologicalAddGroup X] [CompactSpace X] [T2Space X] in
lemma coc_succ (k : ℤ) (x : X) : coc v c (k + 1) x = coc v c k x + v (x + k • c) := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · have := coc_nat (v := v) (c := c) (n + 1) x
    rw [Finset.sum_range_succ, ← coc_nat] at this
    simpa using this
  · cases n with
    | zero =>
      have h0 := coc_nat (v := v) (c := c) 0 x
      have h1 := coc_nat (v := v) (c := c) 1 x
      simp at h0 h1 ⊢; rw [h0, h1]; simp
    | succ n =>
      have h1 : (-((n + 1 : ℕ) : ℤ) + 1) = -(n : ℤ) := by push_cast; ring
      rw [h1, coc_neg, coc_neg, coc_nat, coc_nat, Finset.sum_range_succ']
      have h2 : ∀ i : ℕ, x - (n + 1) • c + (i + 1) • c = x - n • c + i • c := fun i => by
        rw [succ_nsmul, succ_nsmul]; abel
      simp only [h2, neg_smul, natCast_zsmul, zero_smul, add_zero, ← sub_eq_add_neg]
      ring

omit [TopologicalSpace X] [IsTopologicalAddGroup X] [CompactSpace X] [T2Space X] in
/-- Equation (4). -/
lemma coc_add (k l : ℤ) (x : X) : coc v c (k + l) x = coc v c k x + coc v c l (x + k • c) := by
  have h0 : ∀ y, coc v c 0 y = 0 := fun y => by simpa using coc_nat (v := v) (c := c) 0 y
  induction l using Int.induction_on with
  | zero => rw [add_zero, h0, add_zero]
  | succ l ih => rw [← add_assoc, coc_succ, coc_succ, ih, add_smul, add_assoc, ← add_assoc x]
  | pred l ih =>
    have h1 := coc_succ (v := v) (c := c) (k + (-l - 1)) x
    have h2 := coc_succ (v := v) (c := c) (-l - 1) (x + k • c)
    rw [show k + (-(l : ℤ) - 1) + 1 = k + -l by ring, ih, add_smul, ← add_assoc] at h1
    rw [show -(l : ℤ) - 1 + 1 = -l by ring] at h2
    linarith

/-- The continuous functions `F(k, ·)` with `|F(k, x) - V(k, x)| ≤ 1`. -/
lemma exists_approx (H : Hump c v) (k : ℤ) :
    ∃ F : X → ℝ, Continuous F ∧ ∀ x, |F x - coc v c k x| ≤ 1 := by
  have key : ∀ k : ℕ, ∃ F : X → ℝ, Continuous F ∧ ∀ x, |F x - coc v c k x| ≤ 1 := by
    intro k
    -- the neighbourhood `Y`
    let E : Set X := (fun j : ℤ => j • c) '' (Icc (-(k : ℤ)) k \ {0})
    have hE : E.Finite := ((finite_Icc _ _).subset sdiff_subset).image _
    have h0E : (0 : X) ∉ E := by
      rintro ⟨j, hj, h⟩; exact hj.2 (H.order j h)
    have h1 : Tendsto (fun p : X × X => p.1 - p.2) (𝓝 (0, 0)) (𝓝 0) := by
      have : Continuous fun p : X × X => p.1 - p.2 := by fun_prop
      simpa using this.tendsto (0, 0)
    obtain ⟨Y₁, Y₂, hY₁, h01, hY₂, h02, hY⟩ :=
      mem_nhds_prod_iff'.1 (h1 (hE.isClosed.isOpen_compl.mem_nhds h0E))
    let Y := Y₁ ∩ Y₂
    have hYo : IsOpen Y := hY₁.inter hY₂
    obtain ⟨φ, hφ1, hφ0, -, hφI⟩ := exists_continuous_one_zero_of_isCompact
      (isCompact_singleton (x := (0 : X))) hYo.isClosed_compl
      (disjoint_left.2 fun x hx hx' => hx' (by rw [mem_singleton_iff.1 hx]; exact ⟨h01, h02⟩))
    let g : X → ℝ := fun x => v x * (1 - φ x)
    have hg : Continuous g := by
      refine continuous_iff_continuousAt.2 fun x => ?_
      by_cases hx : x = 0
      · subst hx
        have h2 : Tendsto (fun x => 1 - φ x) (𝓝 0) (𝓝 0) := by
          have : Continuous fun x => 1 - φ x := by fun_prop
          simpa [hφ1 rfl] using this.tendsto 0
        have h3 : g 0 = 0 := by simp [g, H.zero]
        show Tendsto g _ _
        rw [h3]
        refine squeeze_zero (fun x => mul_nonneg (H.bound x).1 (by linarith [(hφI x).2]))
          (fun x => ?_) h2
        exact mul_le_of_le_one_left (by linarith [(hφI x).2]) (H.bound x).2
      · exact (H.cont x hx).mul (by fun_prop)
    refine ⟨fun x => ∑ s ∈ Finset.range k, g (x + s • c),
      continuous_finsetSum _ fun s _ => by fun_prop, fun x => ?_⟩
    rw [coc_nat, ← Finset.sum_sub_distrib]
    have h2 : ∀ s : ℕ, g (x + s • c) - v (x + s • c) = -(v (x + s • c) * φ (x + s • c)) := fun s => by
      simp only [g]; ring
    simp only [h2]
    have h3 : ∀ y, |v y * φ y| ≤ 1 := fun y => by
      rw [abs_mul, abs_of_nonneg (H.bound y).1, abs_of_nonneg (hφI y).1]
      exact (mul_le_of_le_one_left (hφI y).1 (H.bound y).2).trans (hφI y).2
    by_cases hex : ∃ s ∈ Finset.range k, x + s • c ∈ Y
    · obtain ⟨s, hs, hsY⟩ := hex
      rw [Finset.sum_eq_single_of_mem s hs, abs_neg]
      · exact h3 _
      · intro t ht hts
        rw [hφ0 (x := x + t • c) fun htY => ?_]
        · simp
        have h4 : ((x + s • c) - (x + t • c)) ∉ E := hY (mk_mem_prod hsY.1 htY.2)
        refine h4 ⟨(s : ℤ) - t, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
        · rw [Finset.mem_range] at hs ht; omega
        · rw [Finset.mem_range] at hs ht; omega
        · intro h; apply hts; have : (s : ℤ) - t = 0 := h; omega
        · show ((s : ℤ) - t) • c = _
          rw [sub_smul, natCast_zsmul, natCast_zsmul]; abel
    · push Not at hex
      rw [Finset.sum_eq_zero fun s hs => ?_]
      · simp
      · rw [hφ0 (hex s hs)]; simp
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · exact key n
  · obtain ⟨F, hF, h⟩ := key n
    refine ⟨fun x => -F (x - n • c), by fun_prop, fun x => ?_⟩
    rw [coc_neg, show -F (x - n • c) - -coc v c n (x - n • c) =
      -(F (x - n • c) - coc v c n (x - n • c)) by ring, abs_neg]
    exact h _

/-- The first example: the circle of length `p`, an element of infinite order, and the representative
in `[0, 1)`. -/
theorem hump_circle {p : ℝ} [hp : Fact (0 < p)] {c : AddCircle p} (hc : ¬ IsOfFinAddOrder c) :
    ∃ v, Hump c v := by
  have hp0 : (0 : ℝ) < p := hp.out
  let v : AddCircle p → ℝ := fun x => (AddCircle.equivIco p 0 x : ℝ) / p
  have hIco : ∀ x, (AddCircle.equivIco p 0 x : ℝ) ∈ Ico (0 : ℝ) p := fun x => by
    simpa using (AddCircle.equivIco p 0 x).2
  have hv : ∀ t ∈ Ioo (0 : ℝ) p, v t = t / p := fun t ht => by
    simp only [v]; rw [AddCircle.equivIco_coe_of_mem]; simpa using Ioo_subset_Ico_self ht
  refine ⟨v, ⟨fun k hk => ?_, ?_, fun x => ?_, ?_, fun x hx => ?_, ?_⟩⟩
  · by_contra h0
    exact hc (isOfFinAddOrder_iff_zsmul_eq_zero.2 ⟨k, h0, hk⟩)
  · exact AddCircle.denseRange_zsmul_iff.2 (addOrderOf_eq_zero_iff.2 hc)
  · exact ⟨div_nonneg (hIco x).1 hp0.le, (div_le_one hp0).2 (hIco x).2.le⟩
  · have : (AddCircle.equivIco p 0 ((0 : ℝ) : AddCircle p) : ℝ) = 0 :=
      AddCircle.equivIco_coe_of_mem (by simpa using hp0)
    simp only [v]
    rw [show (0 : AddCircle p) = ((0 : ℝ) : AddCircle p) from rfl, this, zero_div]
  · exact (continuousAt_subtype_val.comp (AddCircle.continuousAt_equivIco p 0 hx)).div_const p
  · rintro ⟨w, hw, hwv⟩
    have hne : ∀ t ∈ Ioo (0 : ℝ) p, (t : AddCircle p) ≠ 0 := by
      intro t ht h
      have h1 : (AddCircle.equivIco p 0 (t : AddCircle p) : ℝ) = t :=
        AddCircle.equivIco_coe_of_mem (by simpa using Ioo_subset_Ico_self ht)
      have h2 : (AddCircle.equivIco p 0 ((0 : ℝ) : AddCircle p) : ℝ) = 0 :=
        AddCircle.equivIco_coe_of_mem (by simpa using hp0)
      rw [h, show (0 : AddCircle p) = ((0 : ℝ) : AddCircle p) from rfl, h2] at h1
      exact ht.1.ne h1
    have hc : Continuous fun t : ℝ => w t := hw.comp (AddCircle.continuous_mk' p)
    have hd : Continuous fun t : ℝ => t / p := continuous_id.div_const p
    have hcl : closure (Ioo (0 : ℝ) p) = Icc 0 p := closure_Ioo hp0.ne
    have hsub : Icc (0 : ℝ) p ⊆ {t : ℝ | w t = t / p} := by
      rw [← hcl]
      exact closure_minimal (fun t ht => (hwv _ (hne t ht)).trans (hv t ht)) (isClosed_eq hc hd)
    have h0 : w ((0 : ℝ) : AddCircle p) = 0 / p := hsub ⟨le_rfl, hp0.le⟩
    have h1 : w ((p : ℝ) : AddCircle p) = p / p := hsub ⟨hp0.le, le_rfl⟩
    rw [AddCircle.coe_period, show (0 : AddCircle p) = ((0 : ℝ) : AddCircle p) from rfl, h0,
      zero_div, div_self hp0.ne'] at h1
    exact zero_ne_one h1

/-- The second example: the `p`-adic integers, `c = 1`, and `v x = 1` if `x ≠ 0` and the exponent of
`p` in `x` is even. -/
theorem hump_padic (p : ℕ) [hp : Fact p.Prime] : ∃ v, Hump (1 : ℤ_[p]) v := by
  classical
  let v : ℤ_[p] → ℝ := fun x => if x ≠ 0 ∧ Even x.valuation then 1 else 0
  refine ⟨v, ⟨fun k hk => ?_, ?_, fun x => ?_, ?_, fun x hx => ?_, ?_⟩⟩
  · simpa using hk
  · simpa using PadicInt.denseRange_intCast (p := p)
  · simp only [v]; split_ifs <;> simp
  · simp [v]
  · refine (continuousAt_const (y := v x)).congr ?_
    filter_upwards [Metric.ball_mem_nhds x (norm_pos_iff.2 hx)] with y hy
    rw [mem_ball_iff_norm] at hy
    have h1 : ‖y‖ = ‖x‖ := by
      have := PadicInt.norm_add_eq_max_of_ne hy.ne
      rw [sub_add_cancel, max_eq_right hy.le] at this; exact this
    have hy0 : y ≠ 0 := by rw [← norm_pos_iff, h1]; exact norm_pos_iff.2 hx
    have h2 : y.valuation = x.valuation := by
      rw [PadicInt.norm_eq_zpow_neg_valuation hy0, PadicInt.norm_eq_zpow_neg_valuation hx] at h1
      have := zpow_right_injective₀ (by exact_mod_cast hp.out.pos)
        (by exact_mod_cast hp.out.one_lt.ne') h1
      omega
    simp only [v, h2, hx, hy0, ne_eq, not_false_eq_true]
  · rintro ⟨w, hw, hwv⟩
    have hp0 : (p : ℤ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    have ht : Tendsto (fun k : ℕ => (p : ℤ_[p]) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by
        rw [PadicInt.norm_p]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt))
    have hvk : ∀ k : ℕ, v ((p : ℤ_[p]) ^ k) = if Even k then 1 else 0 := fun k => by
      simp only [v, PadicInt.valuation_pow, PadicInt.valuation_p, mul_one, pow_ne_zero k hp0, ne_eq, not_false_eq_true, true_and]
    have h1 := (hw.tendsto 0).comp ht
    have h2 : ∀ k : ℕ, w ((p : ℤ_[p]) ^ k) = if Even k then 1 else 0 := fun k => by
      rw [hwv _ (pow_ne_zero k hp0), hvk]
    have h3 : Tendsto (fun k : ℕ => w ((p : ℤ_[p]) ^ (2 * k))) atTop (𝓝 (w 0)) :=
      h1.comp (tendsto_id.const_mul_atTop' (by norm_num))
    have h4 : Tendsto (fun k : ℕ => w ((p : ℤ_[p]) ^ (2 * k + 1))) atTop (𝓝 (w 0)) :=
      h1.comp ((tendsto_add_atTop_nat 1).comp (tendsto_id.const_mul_atTop' (by norm_num)))
    simp only [h2, even_two_mul, ite_true, Nat.not_even_two_mul_add_one, ite_false] at h3 h4
    have := tendsto_nhds_unique h3 tendsto_const_nhds
    have := tendsto_nhds_unique h4 tendsto_const_nhds
    linarith

end PeriodicDecompositionAbelianGroups
