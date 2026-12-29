import Conjectures.QueffelecContinuedFractionNormal.Build
import Mathlib.Data.Nat.Nth
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Large drops between successive gaps

If the gaps between the ones tend to infinity and the lower limit of the ratios of successive gaps
is zero, then the upper limit of `p(n) / n` is at least two. The constructed numbers have such
drops.
-/

namespace QueffelecContinuedFractionNormal

open Finset Filter Topology

/-- The distance between the ones of index `k` and `k + 1` in the base-`b` digits of `x`. -/
noncomputable def oneGap (b : ℕ) (x : ℝ) (k : ℕ) : ℕ :=
  Nat.nth (fun i => digit b x i = 1) (k + 1) - Nat.nth (fun i => digit b x i = 1) k

theorem infinite_of_gaps {p : ℕ → Prop}
    (h : Tendsto (fun k => Nat.nth p (k + 1) - Nat.nth p k) atTop atTop) :
    (Set.ofPred p).Infinite := by
  intro hf
  obtain ⟨k, hk1, hk2⟩ := ((h.eventually_ge_atTop 1).and
    (eventually_ge_atTop #hf.toFinset)).exists
  rw [Nat.nth_of_card_le hf (by omega), Nat.nth_of_card_le hf hk2] at hk1
  omega

theorem drop_count {g e : ℕ → ℕ} (hg : ∀ i, g i ≤ 1) (he : StrictMono e)
    (h1 : ∀ i, g i = 1 ↔ ∃ k, e k = i) (hG : Tendsto (fun k => e (k + 1) - e k) atTop atTop)
    (k : ℕ) : 2 * (e (k + 1) - e k) + 1 ≤
      bc g (e (k + 1) - e k) + (e (k + 2) - e (k + 1)) := by
  classical
  set n := e (k + 1) - e k with hn
  set q := e (k + 2) - e (k + 1) with hq
  have m1 := he (by omega : k < k + 1)
  have m2 := he (by omega : k + 1 < k + 2)
  obtain ⟨l, hl⟩ := (hG.eventually_ge_atTop (n + 1)).exists_forall_of_atTop
  have l1 := hl l le_rfl
  have l2 := hl (l + 1) (by omega)
  have m3 := he (by omega : l < l + 1)
  have m4 := he (by omega : l + 1 < l + 1 + 1)
  have zero : ∀ {c i}, e c < i → i < e (c + 1) → g i ≠ 1 := by
    intro c i hi1 hi2 h
    obtain ⟨c', rfl⟩ := (h1 i).1 h
    have := he.lt_iff_lt.1 hi1
    have := he.lt_iff_lt.1 hi2
    omega
  have one : ∀ c, g (e c) = 1 := fun c => (h1 _).2 ⟨c, rfl⟩
  set I : Finset (ℕ × ℕ) := {(0, 0)} ∪ (range n).image (fun u => (1, u)) ∪
    (range (n - q)).image (fun u => (2, u)) with hI
  have hIc : #I = 1 + n + (n - q) := by
    rw [hI, card_union_of_disjoint, card_union_of_disjoint,
      card_image_of_injective _ (fun _ _ e => (Prod.mk.inj e).2),
      card_image_of_injective _ (fun _ _ e => (Prod.mk.inj e).2), card_range, card_range,
      card_singleton]
    all_goals
      rw [disjoint_left]
      rintro ⟨t, u⟩ h1 h2
      simp only [mem_union, mem_singleton, mem_image, Prod.mk.injEq] at h1 h2
      omega
  set start : ℕ × ℕ → ℕ := fun p => if p.1 = 0 then e l + 1 else if p.1 = 1 then e (l + 1) - p.2
    else e (k + 1) - p.2 with hst
  have hmem : ∀ {t u}, (t, u) ∈ I → t = 0 ∧ u = 0 ∨ t = 1 ∧ u < n ∨ t = 2 ∧ u + q < n := by
    intro t u hp
    simp only [hI, mem_union, mem_singleton, mem_image, Prod.mk.injEq, mem_range] at hp
    rcases hp with (⟨rfl, rfl⟩ | ⟨v, hv, rfl, rfl⟩) | ⟨v, hv, rfl, rfl⟩ <;> omega
  have s0 : ∀ u, start (0, u) = e l + 1 := fun u => by simp [hst]
  have s1 : ∀ u, start (1, u) = e (l + 1) - u := fun u => by simp [hst]
  have s2 : ∀ u, start (2, u) = e (k + 1) - u := fun u => by simp [hst]
  -- the first one of each word and the presence of a second one
  have a0 : ∀ i < n, g (e l + 1 + i) ≠ 1 := fun i hi => zero (c := l) (by omega) (by omega)
  have a1 : ∀ u < n, ∀ i < n, (g (e (l + 1) - u + i) = 1 ↔ i = u) := by
    intro u hu i hi
    constructor
    · intro h
      rcases lt_trichotomy i u with h2 | h2 | h2
      · exact absurd h (zero (c := l) (by omega) (by omega))
      · exact h2
      · exact absurd h (zero (c := l + 1) (by omega) (by omega))
    · rintro rfl
      rw [show e (l + 1) - i + i = e (l + 1) by omega]; exact one _
  have a2 : ∀ u, u + q < n → (∀ i < u, g (e (k + 1) - u + i) ≠ 1) ∧ g (e (k + 1) - u + u) = 1 ∧
      g (e (k + 1) - u + (u + q)) = 1 := by
    intro u hu
    refine ⟨fun i hi => zero (c := k) (by omega) (by omega), ?_, ?_⟩
    · rw [show e (k + 1) - u + u = e (k + 1) by omega]; exact one _
    · rw [show e (k + 1) - u + (u + q) = e (k + 2) by omega]; exact one _
  have hinj : Set.InjOn (fun p => blk g n (start p)) (I : Set (ℕ × ℕ)) := by
    rintro ⟨t, u⟩ hp ⟨t', u'⟩ hp' heq
    have c1 := hmem (mem_coe.1 hp)
    have c2 := hmem (mem_coe.1 hp')
    have H : ∀ i < n, g (start (t, u) + i) = g (start (t', u') + i) := fun i hi =>
      congrFun heq ⟨i, hi⟩
    rcases c1 with ⟨rfl, rfl⟩ | ⟨rfl, hu⟩ | ⟨rfl, hu⟩ <;>
    rcases c2 with ⟨rfl, rfl⟩ | ⟨rfl, hu'⟩ | ⟨rfl, hu'⟩ <;>
    simp only [s0, s1, s2] at H
    · rfl
    · exact absurd ((H _ hu').trans ((a1 _ hu' _ hu').2 rfl)) (a0 _ hu')
    · exact absurd ((H u' (by omega)).trans (a2 _ hu').2.1) (a0 _ (by omega))
    · exact absurd ((H _ hu).symm.trans ((a1 _ hu _ hu).2 rfl)) (a0 _ hu)
    · rw [(a1 _ hu' _ hu).1 ((H _ hu).symm.trans ((a1 _ hu _ hu).2 rfl))]
    · have b1 := (a1 _ hu _ (by omega)).1 ((H u' (by omega)).trans (a2 _ hu').2.1)
      have b2 := (a1 _ hu _ (by omega)).1 ((H (u' + q) (by omega)).trans (a2 _ hu').2.2)
      omega
    · exact absurd ((H u (by omega)).symm.trans (a2 _ hu).2.1) (a0 _ (by omega))
    · have b1 := (a1 _ hu' _ (by omega)).1 ((H u (by omega)).symm.trans (a2 _ hu).2.1)
      have b2 := (a1 _ hu' _ (by omega)).1 ((H (u + q) (by omega)).symm.trans (a2 _ hu).2.2)
      omega
    · rcases lt_trichotomy u u' with h | h | h
      · exact absurd ((H u (by omega)).symm.trans (a2 _ hu).2.1) ((a2 _ hu').1 u h)
      · rw [h]
      · exact absurd ((H u' (by omega)).trans (a2 _ hu').2.1) ((a2 _ hu).1 u' h)
  have := le_bc (finite_blk hg n) start hinj
  omega

/-- The sharp bound with large gap drops. No condition on the continued fraction is needed. -/
theorem two_le_limsup_of_gap_drops {b : ℕ} {x : ℝ} (hd : ∀ i, digit b x i ≤ 1)
    (hG : Tendsto (oneGap b x) atTop atTop)
    (hdrop : liminf (fun k => (((oneGap b x (k + 1) : ℝ) / oneGap b x k : ℝ) : EReal)) atTop = 0) :
    2 ≤ limsup (fun n => (((complexity b x n : ℝ) / n : ℝ) : EReal)) atTop := by
  have hinf := infinite_of_gaps hG
  refine le_of_forall_lt fun c hc => ?_
  obtain ⟨c', hc1, hc2⟩ := EReal.lt_iff_exists_real_btwn.1 hc
  refine hc1.trans_le (le_limsup_of_frequently_le ?_)
  have hc3 : c' < 2 := EReal.coe_lt_coe_iff.1 hc2
  have hf : ∃ᶠ k in atTop, (((oneGap b x (k + 1) : ℝ) / oneGap b x k : ℝ) : EReal) <
      ((2 - c' : ℝ) : EReal) := by
    refine frequently_lt_of_liminf_lt (by isBoundedDefault) ?_
    rw [hdrop]
    exact_mod_cast (by linarith : (0 : ℝ) < 2 - c')
  have hf2 := (hf.and_eventually (hG.eventually_ge_atTop 1))
  refine hG.frequently (p := fun n => (c' : EReal) ≤ (((complexity b x n : ℝ) / n : ℝ) : EReal))
    (hf2.mono ?_)
  rintro k ⟨hk1, hk2⟩
  have hk1 : (oneGap b x (k + 1) : ℝ) / oneGap b x k < 2 - c' := by exact_mod_cast hk1
  have hn : (0 : ℝ) < oneGap b x k := by exact_mod_cast hk2
  rw [div_lt_iff₀ hn] at hk1
  have h := drop_count (g := digit b x) hd (Nat.nth_strictMono hinf) (fun i => by
    have := Nat.range_nth_of_infinite hinf
    rw [Set.ext_iff] at this
    exact (this i).symm) hG k
  have h2 : (2 * (oneGap b x k : ℝ) + 1) ≤ complexity b x (oneGap b x k) + oneGap b x (k + 1) := by
    exact_mod_cast h
  have h3 : c' ≤ (complexity b x (oneGap b x k) : ℝ) / oneGap b x k := by
    rw [le_div_iff₀ hn]; linarith
  exact_mod_cast h3

variable {b : ℕ} {K I : ℕ → ℕ} {θ : ℝ} {W : ℕ → List ℕ} {m d r s v : ℕ → ℕ}

theorem Chain.tendsto_oneGap (C : Chain b K I θ W m d r s v) :
    Tendsto (oneGap b (xval C.hb m d r s)) atTop atTop := by
  have hinf : (Set.ofPred fun i => digit b (xval C.hb m d r s) i = 1).Infinite := by
    refine Set.infinite_of_not_bddAbove fun ⟨N, hN⟩ => ?_
    have h1 := C.facts (N + 1)
    have h2 := hN (show digit b (xval C.hb m d r s) (fpos m d r s (N + 1)) = 1 by
      rw [C.digit_eq, Chain.dig_f])
    omega
  refine tendsto_atTop.2 fun L => ?_
  filter_upwards [eventually_ge_atTop (m L)] with k hk
  have h1 := (C.digit_eq _).symm.trans (Nat.nth_mem_of_infinite hinf k)
  have h2 := (C.digit_eq _).symm.trans (Nat.nth_mem_of_infinite hinf (k + 1))
  have h3 := Nat.nth_strictMono hinf (by omega : k < k + 1)
  have h4 := (Nat.nth_strictMono hinf).id_le k
  have h5 := C.gap (hk.trans h4) h3 h1 h2
  have h6 := C.facts L
  unfold oneGap
  omega

/-- The gap before each new group is much larger than the first gap inside the group. -/
theorem Chain.liminf_oneGap (C : Chain b K I θ W m d r s v) :
    liminf (fun k => (((oneGap b (xval C.hb m d r s) (k + 1) : ℝ) /
      oneGap b (xval C.hb m d r s) k : ℝ) : EReal)) atTop = 0 := by
  have key : ∀ j, ∃ k, j ≤ k ∧ (oneGap b (xval C.hb m d r s) (k + 1) : ℝ) /
      oneGap b (xval C.hb m d r s) k ≤ 1 / (j + 1) := by
    intro j
    set p : ℕ → Prop := fun i => digit b (xval C.hb m d r s) i = 1 with hp
    have F := C.facts j
    have F1 := C.facts (j + 1)
    have F2 := C.facts (j + 1 + 1)
    have hpg : ∀ i, p i ↔ dig m d r s i = 1 := fun i => by rw [hp]; simp only [C.digit_eq]
    set M := m (j + 1) - 1
    set f := fpos m d r s (j + 1)
    set R := d (j + 1) * r (j + 1)
    have p1 : p M := by
      rw [hpg, C.ones (j := j) (by omega) (by omega), grp]; omega
    have p2 : p f := (hpg _).2 (Chain.dig_f m d r s (j + 1))
    have p3 : p (f + R) := by
      rw [hpg, C.ones (j := j + 1) (by omega) (by omega), grp]; omega
    have const : ∀ {a c : ℕ}, a ≤ c → (∀ i, a ≤ i → i < c → ¬ p i) →
        Nat.count p c = Nat.count p a := by
      intro a c hac
      induction c, hac using Nat.le_induction with
      | base => intro _; rfl
      | succ c hc ih =>
        intro h
        rw [Nat.count_succ, ite_eq_right (h c hc (by omega)), add_zero]
        exact ih fun i h1 h2 => h i h1 (by omega)
    have c1 : Nat.count p f = Nat.count p M + 1 := by
      rw [← Nat.count_succ_eq_succ_count_iff.2 p1]
      refine const (by omega) fun i h1 h2 => ?_
      rw [hpg, C.ones (j := j) (by omega) (by omega), grp]; omega
    have c2 : Nat.count p (f + R) = Nat.count p M + 2 := by
      have : Nat.count p (f + R) = Nat.count p (f + 1) := by
        refine const (by omega) fun i h1 h2 => ?_
        rw [hpg, C.ones (j := j + 1) (by omega) (by omega), grp]; omega
      rw [this, Nat.count_succ_eq_succ_count_iff.2 p2, c1]
    have g1 : oneGap b (xval C.hb m d r s) (Nat.count p M) = f - M := by
      rw [oneGap, ← c1, Nat.nth_count p2, Nat.nth_count p1]
    have g2 : oneGap b (xval C.hb m d r s) (Nat.count p M + 1) = R := by
      rw [oneGap, show Nat.count p M + 1 + 1 = Nat.count p (f + R) from c2.symm, ← c1,
        Nat.nth_count p2, Nat.nth_count p3]
      omega
    refine ⟨Nat.count p M, ?_, ?_⟩
    · have mono : ∀ l, l + 1 ≤ Nat.count p (m l) := by
        intro l
        induction l with
        | zero =>
          rw [C.m0, Nat.count_succ, ite_eq_left ((hpg 0).2 (dig_eq_one.2 (Or.inl rfl)))]
          omega
        | succ l ih =>
          have G := C.facts l
          have h1 : Nat.count p (fpos m d r s l + 1) = Nat.count p (fpos m d r s l) + 1 :=
            Nat.count_succ_eq_succ_count_iff.2 ((hpg _).2 (Chain.dig_f m d r s l))
          have h2 := Nat.count_monotone p (by omega : m l ≤ fpos m d r s l)
          have h3 := Nat.count_monotone p (by omega : fpos m d r s l + 1 ≤ m (l + 1))
          omega
      have h1 := mono (j + 1)
      have h2 := Nat.count_succ_eq_succ_count_iff.2 p1
      rw [show M + 1 = m (j + 1) by omega] at h2
      omega
    · rw [g1, g2]
      have hv : j + 1 ≤ v (j + 1) := by
        have := (Chain.need_facts (K := K) (I := I) (j + 1) (W (j + 1)) (m (j + 1))).2.2.1
        have := C.hv (j + 1); omega
      have hP : 2 * (d (j + 1) * s (j + 1)) * v (j + 1) ≤
          2 * (r (j + 1) * s (j + 1)) * d (j + 1) * v (j + 1) := by
        refine Nat.mul_le_mul_right _ ?_
        calc 2 * (d (j + 1) * s (j + 1)) = 2 * (1 * s (j + 1)) * d (j + 1) := by ring
          _ ≤ _ := by gcongr; exact (C.hr (j + 1)).pos
      have hn := C.next (j + 1)
      have hv2 : 2 ≤ v (j + 1) := by
        have := (Chain.need_facts (K := K) (I := I) (j + 1) (W (j + 1)) (m (j + 1))).2.2.1
        have := C.hv (j + 1); omega
      have h1 : R * (j + 1) ≤ f - M := by
        have h2 : R * (j + 1) ≤ d (j + 1) * s (j + 1) * v (j + 1) :=
          Nat.mul_le_mul (by omega) hv
        have h3 : d (j + 1) * s (j + 1) * 2 ≤ d (j + 1) * s (j + 1) * v (j + 1) :=
          Nat.mul_le_mul_left _ hv2
        have h4 : 2 * (d (j + 1) * s (j + 1)) * v (j + 1) =
          2 * (d (j + 1) * s (j + 1) * v (j + 1)) := by ring
        omega
      have h0 : 0 < f - M := by omega
      rw [div_le_div_iff₀ (by exact_mod_cast h0) (by positivity), one_mul]
      exact_mod_cast h1
  refine le_antisymm (EReal.le_of_forall_lt_iff_le.1 fun z hz => ?_)
    (le_liminf_of_le (by isBoundedDefault) (Eventually.of_forall fun k => ?_))
  · have hz : 0 < z := by exact_mod_cast hz
    refine liminf_le_of_frequently_le' (frequently_atTop.2 fun N => ?_)
    obtain ⟨j, hj⟩ := exists_nat_gt (1 / z)
    obtain ⟨k, hk1, hk2⟩ := key (max N j)
    refine ⟨k, (le_max_left _ _).trans hk1, ?_⟩
    have h1 : (j : ℝ) ≤ (max N j : ℕ) := by exact_mod_cast le_max_right N j
    have h2 : 1 / (((max N j : ℕ) : ℝ) + 1) ≤ z := by
      rw [div_lt_iff₀ hz] at hj
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    exact_mod_cast hk2.trans h2
  · exact_mod_cast (by positivity : (0 : ℝ) ≤ (oneGap b (xval C.hb m d r s) (k + 1) : ℝ) /
      oneGap b (xval C.hb m d r s) k)

/-- The constructed numbers also satisfy the bounds of display (14) on the block count and the
matching lower bounds up to the peak, and their gaps have large drops. In `Stages` the sequences
`m`, `a`, `h` and `d` are the last old position, the gaps `a, h, a` in the new group, and the scale
of the stage. -/
theorem mk_solutions_with_stages {b : ℕ} (hb : 2 ≤ b) {θ : ℝ} (h1 : 2 ≤ θ) (h2 : θ ≤ 5 / 2)
    {A : ℕ → ℕ} (hA : Monotone A) (hA' : ∀ K, ∃ i, K ≤ A i) :
    Cardinal.mk {x ∈ Solutions b A θ | (∃ d m a h, Stages (complexity b x) d m a h θ) ∧
      Tendsto (oneGap b x) atTop atTop ∧
      liminf (fun k => (((oneGap b x (k + 1) : ℝ) / oneGap b x k : ℝ) : EReal)) atTop = 0} =
        Cardinal.continuum := by
  choose I hI using fun j : ℕ => hA' (4 * j + 5)
  obtain ⟨K, F, hF, hC⟩ := exists_chains hb h1 h2 I
  refine mk_eq_of_injective hF fun c => ?_
  obtain ⟨W, m, d, r, s, v, C, hc⟩ := hC c
  rw [hc]
  refine ⟨C.mem_solutions hA hI, ⟨d, m, fun j => d j * r j, fun j => d j * s j - d j * r j, ?_⟩,
    C.tendsto_oneGap, C.liminf_oneGap⟩
  have e : complexity b (xval C.hb m d r s) = bc (dig m d r s) := by
    funext n; rw [complexity_eq, funext C.digit_eq]
  rw [e]
  exact C.stages

theorem Stages.liminf_eq {p d m a h : ℕ → ℕ} {θ : ℝ} (H : Stages p d m a h θ) (hθ : 1 ≤ θ) :
    liminf (fun n => (((p n : ℝ) / n : ℝ) : EReal)) atTop = 1 := by
  refine le_antisymm (EReal.le_of_forall_lt_iff_le.1 fun z hz => ?_)
    (le_liminf_of_le (by isBoundedDefault) ?_)
  · have hz : 1 < z := EReal.coe_lt_coe_iff.1 hz
    refine liminf_le_of_frequently_le' (frequently_atTop.2 fun N => ?_)
    obtain ⟨n, h1, h2⟩ := H.near le_rfl hθ (lt_min (sub_pos.2 hz) one_pos) (min_le_right _ _) N
    refine ⟨n, h1, ?_⟩
    have h3 := (abs_lt.1 h2).2
    have h4 := min_le_left (z - 1) 1
    exact EReal.coe_le_coe_iff.2 (by linarith)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have h2 : (0 : ℝ) < n := by exact_mod_cast hn
    have h3 : (n : ℝ) ≤ p n := by exact_mod_cast (Nat.le_succ n).trans (H.low n)
    exact EReal.coe_le_coe_iff.2 ((le_div_iff₀ h2).2 (by rwa [one_mul]))

theorem Stages.limsup_eq {p d m a h : ℕ → ℕ} {θ : ℝ} (H : Stages p d m a h θ) (hθ : 1 ≤ θ) :
    limsup (fun n => (((p n : ℝ) / n : ℝ) : EReal)) atTop = θ := by
  refine le_antisymm (EReal.le_of_forall_lt_iff_le.1 fun z hz => ?_)
    (EReal.ge_of_forall_gt_iff_ge.1 fun z hz => ?_)
  · have hz : θ < z := EReal.coe_lt_coe_iff.1 hz
    obtain ⟨J, hJ⟩ := exists_nat_gt (3 / (z - θ))
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [eventually_ge_atTop (d J)] with n hn
    obtain ⟨j, h1, h2, h3⟩ := H.exists_stage J hn
    have h4 : (J : ℝ) ≤ j := by exact_mod_cast h1
    have h5 : 3 / ((j : ℝ) + 1) ≤ z - θ := by
      rw [div_lt_iff₀ (sub_pos.2 hz)] at hJ
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    exact EReal.coe_le_coe_iff.2 ((H.le_add h2 h3).trans (by linarith))
  · have hz : z < θ := EReal.coe_lt_coe_iff.1 hz
    refine le_limsup_of_frequently_le (frequently_atTop.2 fun N => ?_)
    obtain ⟨n, h1, h2⟩ := H.near hθ le_rfl (lt_min (sub_pos.2 hz) one_pos) (min_le_right _ _) N
    refine ⟨n, h1, ?_⟩
    have h3 := (abs_lt.1 h2).1
    have h4 := min_le_left (θ - z) 1
    exact EReal.coe_le_coe_iff.2 (by linarith)

/-- The lower limit of `p(n) / n` is `1` and the upper limit is `θ` for some of these numbers. For
`θ = 2` this is the case named after the theorem in the text. -/
theorem exists_liminf_limsup {b : ℕ} (hb : 2 ≤ b) {θ : ℝ} (h1 : 2 ≤ θ) (h2 : θ ≤ 5 / 2)
    {A : ℕ → ℕ} (hA : Monotone A) (hA' : ∀ K, ∃ i, K ≤ A i) :
    ∃ x ∈ Solutions b A θ,
      liminf (fun n => (((complexity b x n : ℝ) / n : ℝ) : EReal)) atTop = 1 ∧
      limsup (fun n => (((complexity b x n : ℝ) / n : ℝ) : EReal)) atTop = θ := by
  have h := mk_solutions_with_stages hb h1 h2 hA hA'
  have h0 : Cardinal.mk {x ∈ Solutions b A θ | (∃ d m a h, Stages (complexity b x) d m a h θ) ∧
      Tendsto (oneGap b x) atTop atTop ∧
      liminf (fun k => (((oneGap b x (k + 1) : ℝ) / oneGap b x k : ℝ) : EReal)) atTop = 0} ≠ 0 := by
    rw [h]; exact Cardinal.continuum_ne_zero
  obtain ⟨⟨x, hx, ⟨d, m, a, h', H⟩, -⟩⟩ := Cardinal.mk_ne_zero_iff.1 h0
  exact ⟨x, hx, H.liminf_eq (by linarith), H.limsup_eq (by linarith)⟩

end QueffelecContinuedFractionNormal
