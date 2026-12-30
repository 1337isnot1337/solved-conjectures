import Conjectures.PeriodicDecompositionAbelianGroups.Mean
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.Order.LocalExtr
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# The construction of Section 3

Let `H` be a closed subgroup of `A` that is not open and is the closure of `ℤ a + ℤ b`. Suppose that
there are `a`-periodic functions `u k` and `b`-periodic functions `v k` that are close to each other
on large compact subsets of `H`, while each `u k` oscillates on a fixed compact set. Then there is a
bounded continuous `f` on `A` with `Δ_a Δ_b f = 0` that is not a sum of an `a`-periodic and a
`b`-periodic continuous function.
-/

open Filter Topology Set Pointwise

namespace PeriodicDecompositionAbelianGroups

universe u

variable {A : Type u} [AddCommGroup A] [TopologicalSpace A]

/-- A continuous function that has the periods `a` and `b` on `H` is constant on `H`. -/
lemma const_on [IsTopologicalAddGroup A] {H : AddSubgroup A} {a b : A}
    (hab : (AddSubgroup.closure {a, b}).topologicalClosure = H) {g : A → ℝ} (hg : Continuous g)
    (ga : ∀ h ∈ H, g (h + a) = g h) (gb : ∀ h ∈ H, g (h + b) = g h) : ∀ h ∈ H, g h = g 0 := by
  have hle : AddSubgroup.closure {a, b} ≤ H := hab ▸ AddSubgroup.le_topologicalClosure _
  have key : ∀ d ∈ AddSubgroup.closure {a, b}, ∀ h ∈ H, g (h + d) = g h := by
    intro d hd
    induction hd using AddSubgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · exact ga
      · exact gb
    | zero => intro h _; rw [add_zero]
    | add x y hx _ h1 h2 =>
      intro h hh; rw [← add_assoc, h2 _ (add_mem hh (hle hx)), h1 h hh]
    | neg x hx h1 =>
      intro h hh
      have := h1 (h + -x) (add_mem hh (neg_mem (hle hx)))
      rw [neg_add_cancel_right] at this; exact this.symm
  intro h hh
  have hcl : IsClosed {x | g x = g 0} := isClosed_eq hg continuous_const
  have hsub : (AddSubgroup.closure {a, b} : Set A) ⊆ {x | g x = g 0} := fun d hd => by
    simpa using key d hd 0 (zero_mem _)
  exact closure_minimal hsub hcl (hab ▸ hh : h ∈ (AddSubgroup.closure {a, b}).topologicalClosure)

section Bumps

variable {G : Type u} [TopologicalSpace G] [T2Space G]

private lemma bump_step {o : G} (ho : ¬ IsOpen ({o} : Set G)) {V N : Set G} (hV : IsOpen V)
    (hoV : o ∈ V) (hN : N ∈ 𝓝 o) :
    ∃ (w : G) (W V' : Set G), IsOpen W ∧ w ∈ W ∧ W ⊆ N ∧ W ⊆ V ∧ IsOpen V' ∧ o ∈ V' ∧ V' ⊆ V ∧
      Disjoint W V' := by
  obtain ⟨w, hw, hwo⟩ : ∃ w ∈ interior N ∩ V, w ≠ o := by
    by_contra hcon
    push Not at hcon
    refine ho ?_
    have : ({o} : Set G) = interior N ∩ V := by
      refine Subset.antisymm (singleton_subset_iff.2 ⟨mem_interior_iff_mem_nhds.2 hN, hoV⟩) hcon
    rw [this]; exact isOpen_interior.inter hV
  obtain ⟨W, V', hW, hV', hwW, hoV', hd⟩ := t2_separation hwo
  exact ⟨w, W ∩ (interior N ∩ V), V' ∩ V, hW.inter (isOpen_interior.inter hV), ⟨hwW, hw⟩,
    fun x hx => interior_subset hx.2.1, fun x hx => hx.2.2, hV'.inter hV, ⟨hoV', hoV⟩,
    fun x hx => hx.2, hd.mono inter_subset_left inter_subset_left⟩

/-- Disjoint open sets `W k` inside given neighbourhoods `N k` of a point that is not isolated. -/
lemma exists_disjoint_opens {o : G} (ho : ¬ IsOpen ({o} : Set G)) (N : ℕ → Set G)
    (hN : ∀ k, N k ∈ 𝓝 o) : ∃ (w : ℕ → G) (W : ℕ → Set G), (∀ k, IsOpen (W k)) ∧
      (∀ k, w k ∈ W k) ∧ (∀ k, W k ⊆ N k) ∧ ∀ j k, ∀ x, x ∈ W j → x ∈ W k → j = k := by
  choose w W V' h1 h2 h3 h4 h5 h6 h7 h8 using fun (V : {V : Set G // IsOpen V ∧ o ∈ V}) (k : ℕ) =>
    bump_step ho V.2.1 V.2.2 (hN k)
  let Vs : ℕ → {V : Set G // IsOpen V ∧ o ∈ V} := fun n =>
    Nat.rec ⟨univ, isOpen_univ, mem_univ _⟩ (fun k V => ⟨V' V k, h5 V k, h6 V k⟩) n
  have hVs : ∀ k, (Vs (k + 1)).1 = V' (Vs k) k := fun k => rfl
  have hanti : ∀ j k, j ≤ k → (Vs k).1 ⊆ (Vs j).1 := fun j k hjk => by
    induction k, hjk using Nat.le_induction with
    | base => exact Subset.rfl
    | succ k _ ih => rw [hVs]; exact (h7 _ _).trans ih
  have hlt : ∀ j k, j < k → ∀ x, x ∈ W (Vs j) j → x ∉ W (Vs k) k := by
    intro j k hjk x hxj hxk
    have h9 : x ∈ (Vs (j + 1)).1 := hanti _ _ (Nat.succ_le_of_lt hjk) (h4 _ _ hxk)
    rw [hVs] at h9
    exact disjoint_left.1 (h8 (Vs j) j) hxj h9
  refine ⟨fun k => w (Vs k) k, fun k => W (Vs k) k, fun k => h1 _ _, fun k => h2 _ _,
    fun k => h3 _ _, fun j k x hj hk => ?_⟩
  rcases lt_trichotomy j k with h | h | h
  · exact absurd hk (hlt j k h x hj)
  · exact h
  · exact absurd hj (hlt k j h x hk)

end Bumps

variable [IsTopologicalAddGroup A] [LocallyCompactSpace A] [T2Space A]

omit [T2Space A] in
/-- The construction of Section 3 of the written proof. -/
theorem no_decomposition {H : AddSubgroup A} (hHc : IsClosed (H : Set A))
    (hHo : ¬ IsOpen (H : Set A)) {a b : A}
    (hab : (AddSubgroup.closure {a, b}).topologicalClosure = H) {S : Set A} (hS : IsCompact S)
    (hSH : S ⊆ H) (haS : ∀ h ∈ H, ∃ n : ℤ, h - n • a ∈ S) {u v : ℕ → A → ℝ}
    (hu : ∀ k, Continuous (u k)) (hv : ∀ k, Continuous (v k)) (hu1 : ∀ k x, |u k x| ≤ 1)
    (hv1 : ∀ k x, |v k x| ≤ 1) (hua : ∀ k, Per a (u k)) (hvb : ∀ k, Per b (v k))
    (hu0 : ∀ k, u k 0 = 1) (hneg : ∀ k, ∃ s ∈ S, u k s ≤ 0) (h0S : (0 : A) ∈ S)
    (hconv : ∀ Q ⊆ (H : Set A), IsCompact Q → ∀ ε > 0, ∃ m, ∀ x ∈ Q, |u m x - v m x| ≤ ε) :
    ∃ f : A → ℝ, BC f ∧ fwdDiff a (fwdDiff b f) = 0 ∧
      ∀ F₁ F₂ : A → ℝ, Continuous F₁ → Continuous F₂ → Per a F₁ → Per b F₂ → f ≠ F₁ + F₂ := by
  classical
  have hle : AddSubgroup.closure {a, b} ≤ H := hab ▸ AddSubgroup.le_topologicalClosure _
  have haH : a ∈ H := hle (AddSubgroup.subset_closure (by simp))
  have hbH : b ∈ H := hle (AddSubgroup.subset_closure (by simp))
  obtain ⟨W₁, hW₁c, hW₁⟩ := exists_compact_mem_nhds (0 : A)
  -- an exhaustion of `H`
  let Q : ℕ → Set A := fun k =>
    (⋃ n ∈ Finset.Icc (-(k : ℤ)) k, (fun x => n • a + x) '' (S + W₁)) ∩ H
  have hQc : ∀ k, IsCompact (Q k) := fun k =>
    (Finset.isCompact_biUnion _ fun n _ => (hS.add hW₁c).image (by fun_prop)).inter_right hHc
  have hQm : ∀ j k, j ≤ k → Q j ⊆ Q k := by
    rintro j k hjk x ⟨hx, hxH⟩
    obtain ⟨n, hn, hx⟩ := mem_iUnion₂.1 hx
    refine ⟨mem_iUnion₂.2 ⟨n, ?_, hx⟩, hxH⟩
    rw [Finset.mem_Icc] at hn ⊢; omega
  have hQex : ∀ L ⊆ (H : Set A), IsCompact L → ∃ k, L ⊆ Q k := by
    intro L hL hLc
    obtain ⟨t, ht⟩ := hLc.elim_finite_subcover
      (fun n : ℤ => (fun x => n • a + x) '' (S + interior W₁))
      (fun n => (Homeomorph.addLeft (n • a)).isOpenMap _ isOpen_interior.add_left)
      (fun x hx => by
        obtain ⟨n, hn⟩ := haS x (hL hx)
        refine mem_iUnion.2 ⟨n, _, ⟨_, hn, 0, mem_interior_iff_mem_nhds.2 hW₁, rfl⟩, ?_⟩
        show n • a + (x - n • a + 0) = x
        abel)
    refine ⟨t.sup Int.natAbs, fun x hx => ⟨?_, hL hx⟩⟩
    obtain ⟨n, hn, y, hy, hxy⟩ := mem_iUnion₂.1 (ht hx)
    have h1 : n.natAbs ≤ t.sup Int.natAbs := Finset.le_sup hn
    exact mem_iUnion₂.2 ⟨n, Finset.mem_Icc.2 (by omega), y,
      Set.add_subset_add_left interior_subset hy, hxy⟩
  -- pass to a subsequence
  have hsub := fun k : ℕ => hconv (Q k) inter_subset_right (hQc k) (1 / ((k : ℝ) + 1)) (by positivity)
  choose m hm using hsub
  -- neighbourhoods of zero
  let O : ℕ → Set A := fun k => {o | (∀ h ∈ Q k, |u (m k) (o + h) - v (m k) (o + h)| ≤ 2 / ((k : ℝ) + 1)) ∧
    (∀ s ∈ S, |u (m k) (o + s) - u (m k) s| ≤ 1 / 10) ∧ o ∈ W₁}
  have hO : ∀ k, O k ∈ 𝓝 (0 : A) := by
    intro k
    have h1 := eventually_shift_lt ((hu (m k)).sub (hv (m k))) (hQc k) 0
      (show 0 < 1 / ((k : ℝ) + 1) by positivity)
    have h2 := eventually_shift_lt (hu (m k)) hS 0 (show (0 : ℝ) < 1 / 10 by norm_num)
    filter_upwards [h1, h2, hW₁] with o ho1 ho2 ho3
    refine ⟨fun h hh => ?_, fun s hs => ?_, ho3⟩
    · have h3 := ho1 h hh
      have h4 := hm k h hh
      simp only [zero_add, Pi.sub_apply] at h3
      have h5 : u (m k) (o + h) - v (m k) (o + h) = (u (m k) (o + h) - v (m k) (o + h) -
        (u (m k) h - v (m k) h)) + (u (m k) h - v (m k) h) := by ring
      have h6 : 2 / ((k : ℝ) + 1) = 1 / ((k : ℝ) + 1) + 1 / ((k : ℝ) + 1) := by ring
      rw [h5, h6]
      exact (abs_add_le _ _).trans (add_le_add h3.le h4)
    · have h3 := ho2 s hs
      rw [zero_add] at h3; exact h3.le
  let π : A → A ⧸ H := QuotientAddGroup.mk
  have hπ : Continuous π := QuotientAddGroup.continuous_mk
  have hπH : ∀ x, ∀ h ∈ H, π (x + h) = π x := fun x h hh =>
    QuotientAddGroup.eq.2 (by rw [neg_add_rev, neg_add_cancel_right]; exact neg_mem hh)
  have : IsClosed (H : Set A) := hHc
  have hnd : ¬ IsOpen ({0} : Set (A ⧸ H)) := fun h => hHo (by
    have h1 : (H : Set A) = π ⁻¹' {0} := by
      ext x; exact (QuotientAddGroup.eq_zero_iff (N := H) x).symm
    rw [h1]; exact h.preimage hπ)
  obtain ⟨w, W, hWo, hwW, hWO, hWd⟩ := exists_disjoint_opens hnd (fun k => π '' O k) fun k => by
    have := (QuotientAddGroup.isOpenMap_coe (N := H)).image_mem_nhds (hO k)
    exact this
  -- bump functions
  have hφex : ∀ k, ∃ φ : C(A ⧸ H, ℝ), φ (w k) = 1 ∧ (∀ x ∉ W k, φ x = 0) ∧ ∀ x, φ x ∈ Icc (0 : ℝ) 1 := by
    intro k
    obtain ⟨φ, h1, h2, -, h3⟩ := exists_continuous_one_zero_of_isCompact
      (isCompact_singleton (x := w k)) (hWo k).isClosed_compl
      (disjoint_left.2 fun x hx hx' => hx' (by rw [mem_singleton_iff.1 hx]; exact hwW k))
    exact ⟨φ, h1 rfl, fun x hx => h2 hx, h3⟩
  choose φ hφ1 hφ0 hφI using hφex
  let T : ℕ → A → ℝ := fun k x => φ k (π x) * (u (m k) x - v (m k) x)
  have hTc : ∀ k, Continuous (T k) := fun k =>
    ((φ k).continuous.comp hπ).mul ((hu _).sub (hv _))
  have hT0 : ∀ k x, π x ∉ W k → T k x = 0 := fun k x hx => by simp only [T, hφ0 k _ hx, zero_mul]
  let f : A → ℝ := fun x => ∑' k, T k x
  have hf1 : ∀ k x, π x ∈ W k → f x = T k x := fun k x hx =>
    tsum_eq_single k fun j hj => hT0 j x fun hx' => hj (hWd j k _ hx' hx)
  have hf0 : ∀ x, (∀ k, π x ∉ W k) → f x = 0 := fun x hx => by
    simp only [f, hT0 _ x (hx _), tsum_zero]
  have hTle : ∀ k x, |T k x| ≤ |u (m k) x - v (m k) x| := fun k x => by
    simp only [T, abs_mul]
    refine mul_le_of_le_one_left (abs_nonneg _) ?_
    rw [abs_of_nonneg (hφI k _).1]; exact (hφI k _).2
  -- continuity
  have hfc : Continuous f := by
    refine continuous_iff_continuousAt.2 fun x₀ => ?_
    obtain ⟨Y, hYc, hY⟩ := exists_compact_mem_nhds x₀
    obtain ⟨k₀, hk₀⟩ := hQex ((Y + -W₁) ∩ H) inter_subset_right ((hYc.add hW₁c.neg).inter_right hHc)
    have hsmall : ∀ k ≥ k₀, ∀ x ∈ Y, π x ∈ W k → |T k x| ≤ 2 / ((k : ℝ) + 1) := by
      intro k hk x hx hxW
      obtain ⟨o, ho, hox⟩ := hWO k hxW
      have h1 : -o + x ∈ H := QuotientAddGroup.eq.1 hox
      have h2 : -o + x ∈ Q k := hQm k₀ k hk (hk₀ ⟨⟨x, hx, -o, by simpa using ho.2.2, by
        show x + -o = -o + x; abel⟩, h1⟩)
      have h3 := ho.1 _ h2
      rw [add_neg_cancel_left] at h3
      exact (hTle k x).trans h3
    refine continuousAt_of_locally_uniform_approx_of_continuousAt fun e he => ?_
    obtain ⟨ε, hε, hεe⟩ := Metric.mem_uniformity_dist.1 he
    obtain ⟨n₁, hn₁⟩ := exists_nat_gt (2 / ε)
    let n := max k₀ n₁
    refine ⟨Y, hY, fun x => ∑ k ∈ Finset.range n, T k x,
      (continuous_finsetSum _ fun k _ => hTc k).continuousAt, fun x hx => hεe ?_⟩
    rw [Real.dist_eq]
    show |f x - ∑ k ∈ Finset.range n, T k x| < ε
    by_cases hex : ∃ k, π x ∈ W k
    · obtain ⟨k, hk⟩ := hex
      by_cases hkn : k < n
      · rw [hf1 k x hk, Finset.sum_eq_single_of_mem k (Finset.mem_range.2 hkn)
          fun j _ hj => hT0 j x fun hx' => hj (hWd j k _ hx' hk), sub_self, abs_zero]
        exact hε
      · rw [hf1 k x hk, Finset.sum_eq_zero, sub_zero]
        · refine (hsmall k ((le_max_left _ _).trans (not_lt.1 hkn)) x hx hk).trans_lt ?_
          have h1 : (n₁ : ℝ) ≤ k := by exact_mod_cast (le_max_right _ _).trans (not_lt.1 hkn)
          rw [div_lt_iff₀ hε] at hn₁
          rw [div_lt_iff₀ (by positivity)]
          nlinarith
        · intro j hj
          refine hT0 j x fun hx' => ?_
          have := hWd j k _ hx' hk
          rw [Finset.mem_range] at hj; omega
    · push Not at hex
      rw [hf0 x hex, Finset.sum_eq_zero fun j _ => hT0 j x (hex j), sub_self, abs_zero]
      exact hε
  have hfb : Bdd f := by
    refine ⟨2, fun x => ?_⟩
    by_cases hex : ∃ k, π x ∈ W k
    · obtain ⟨k, hk⟩ := hex
      rw [hf1 k x hk]
      refine (hTle k x).trans ((abs_sub _ _).trans ?_)
      have := hu1 (m k) x; have := hv1 (m k) x; linarith
    · push Not at hex
      rw [hf0 x hex]; simp
  refine ⟨f, ⟨hfc, hfb⟩, ?_, ?_⟩
  · funext x
    show f (x + a + b) - f (x + a) - (f (x + b) - f x) = 0
    have e1 : π (x + a) = π x := hπH x a haH
    have e2 : π (x + b) = π x := hπH x b hbH
    have e3 : π (x + a + b) = π x := by rw [hπH _ b hbH, e1]
    by_cases hex : ∃ k, π x ∈ W k
    · obtain ⟨k, hk⟩ := hex
      rw [hf1 k x hk, hf1 k (x + a) (by rwa [e1]), hf1 k (x + b) (by rwa [e2]),
        hf1 k (x + a + b) (by rwa [e3])]
      simp only [T, e1, e2, e3]
      have h1 : u (m k) (x + a + b) = u (m k) (x + b) := by rw [add_right_comm, hua]
      rw [h1, hvb, hvb, hua]; ring
    · push Not at hex
      rw [hf0 x hex, hf0 (x + a) (by rwa [e1]), hf0 (x + b) (by rwa [e2]),
        hf0 (x + a + b) (by rwa [e3])]; ring
  · intro F₁ F₂ hF₁ hF₂ ha hb hF
    choose o ho how using fun k => hWO k (hwW k)
    choose s hs hsu using fun k => hneg (m k)
    have hdrop : ∀ k, F₁ (o k + s k) - F₁ (o k) ≤ -(4 / 5) := by
      intro k
      have hval : ∀ h ∈ H, F₁ (o k + h) + F₂ (o k + h) = u (m k) (o k + h) - v (m k) (o k + h) := by
        intro h hh
        have h1 : π (o k + h) = w k := by rw [hπH _ h hh]; exact how k
        have h2 := hf1 k (o k + h) (by rw [h1]; exact hwW k)
        rw [hF] at h2
        simp only [T, h1, hφ1, one_mul, Pi.add_apply] at h2
        exact h2
      have hconst := const_on hab (g := fun h => F₁ (o k + h) - u (m k) (o k + h))
        (by fun_prop) (fun h _ => by
          show F₁ (o k + (h + a)) - u (m k) (o k + (h + a)) = _
          rw [← add_assoc, ha, hua])
        (fun h hh => by
          have h1 := hval h hh
          have h2 := hval (h + b) (add_mem hh hbH)
          rw [← add_assoc, hb, hvb] at h2
          show F₁ (o k + (h + b)) - u (m k) (o k + (h + b)) = F₁ (o k + h) - u (m k) (o k + h)
          rw [← add_assoc]; linarith)
      have h1 := hconst (s k) (hSH (hs k))
      simp only [add_zero] at h1
      have h2 := abs_le.1 ((ho k).2.1 (s k) (hs k))
      have h3 := abs_le.1 ((ho k).2.1 0 h0S)
      rw [add_zero, hu0] at h3
      have h4 := hsu k
      linarith [h2.2, h3.1]
    obtain ⟨⟨o', s'⟩, hos, hlim⟩ := isCompact_iff_ultrafilter_le_nhds.1 (hW₁c.prod hS)
      ((hyperfilter ℕ).map fun k => (o k, s k)) (by
        rw [le_principal_iff, Ultrafilter.mem_coe, Ultrafilter.mem_map]
        exact Filter.univ_mem' fun k => ⟨(ho k).2.2, hs k⟩)
    have hlim' : Tendsto (fun k => (o k, s k)) (hyperfilter ℕ : Filter ℕ) (𝓝 (o', s')) := hlim
    have ho' : ∀ j, π o' ∉ W j := by
      intro j hj
      have h1 : Tendsto (fun k => π (o k)) (hyperfilter ℕ : Filter ℕ) (𝓝 (π o')) :=
        (hπ.tendsto o').comp ((continuous_fst.tendsto _).comp hlim')
      have h2 := h1.eventually ((hWo j).mem_nhds hj)
      have h3 : ∀ᶠ k in (hyperfilter ℕ : Filter ℕ), j + 1 ≤ k :=
        Nat.hyperfilter_le_atTop (eventually_ge_atTop (j + 1))
      obtain ⟨k, hk1, hk2⟩ := (h2.and h3).exists
      have h4 : π (o k) = w k := how k
      rw [h4] at hk1
      have := hWd j k _ hk1 (hwW k)
      omega
    have h1 : F₁ (o' + s') - F₁ o' ≤ -(4 / 5) := by
      have hc : Continuous fun p : A × A => F₁ (p.1 + p.2) - F₁ p.1 := by fun_prop
      exact le_of_tendsto ((hc.tendsto _).comp hlim') (Eventually.of_forall hdrop)
    have hval : ∀ h ∈ H, F₁ (o' + h) = - F₂ (o' + h) := by
      intro h hh
      have h2 := hf0 (o' + h) (by rw [hπH _ h hh]; exact ho')
      rw [hF] at h2
      exact eq_neg_of_add_eq_zero_left h2
    have hconst := const_on hab (g := fun h => F₁ (o' + h)) (by fun_prop)
      (fun h _ => by show F₁ (o' + (h + a)) = _; rw [← add_assoc, ha])
      (fun h hh => by
        show F₁ (o' + (h + b)) = F₁ (o' + h)
        rw [hval _ (add_mem hh hbH), hval h hh, ← add_assoc, hb])
    have h2 := hconst s' (hSH hos.2)
    simp only [add_zero] at h2
    linarith

end PeriodicDecompositionAbelianGroups
