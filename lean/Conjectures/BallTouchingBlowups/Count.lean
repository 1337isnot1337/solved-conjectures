import Conjectures.BallTouchingBlowups.Levels

/-!
# Counting

`Run` collects the conditions under which all rounds are made. The lemmas bound the total measure of
all regions (Lemma 9 of the written proof) and the number of deleted vertices.
-/

namespace BallTouchingBlowups

open Real
open scoped Classical

variable {V : Type*}

/-- All rounds of the construction. The region `R₀` is the graph without the vertices of large degree,
and `step i R` consists of the new regions, the cuts and the deleted vertices of round `i + 1`
inside the region `R` of round `i`. -/
structure Run (P : Par V) (G : SimpleGraph V) (K z : ℝ)
    (step : ℕ → Region V → List (Region V) × Finset V × Finset V) (R₀ : Region V) : Prop where
  valid : P.Valid G
  K_ge : 1 ≤ K
  z_nonneg : 0 ≤ z
  round : ∀ i < P.s, ∀ R, Good G P.d P.m P.τ P.s i R → P.nu G i R ≤ K →
    RoundOut P G (i + 1) K (R.start i) (2 * P.nu G (i + 1) (R.start i)) z
      (step i R).1 (step i R).2.1 (step i R).2.2
  good : Good G P.d P.m P.τ P.s 0 R₀
  nu_le : P.nu G 0 R₀ ≤ K
  front_empty : ∀ j, R₀.Φ j = ∅
  slab_empty : ∀ j, R₀.Λ j = ∅
  card_le : (R₀.U.card : ℝ) ≤ P.n
  low_le : ∀ j, 1 ≤ j → j ≤ P.s → lowDeg P.ε P.d R₀.U (P.τ j) ≤ P.n * P.D j

namespace Run

variable {P : Par V} {G : SimpleGraph V} {K z : ℝ}
  {step : ℕ → Region V → List (Region V) × Finset V × Finset V} {R₀ : Region V}
  (r : Run P G K z step R₀)
include r

/-- The regions of every round satisfy the invariant, they are disjoint, and their slabs are small. -/
lemma level_spec : ∀ i ≤ P.s,
    (∀ R ∈ level step R₀ i, Good G P.d P.m P.τ P.s i R ∧ P.nu G i R ≤ K ∧ R.U ⊆ R₀.U ∧
      ∀ j, i < j → j ≤ P.s → R.slab j ≤ i * z) ∧
    (level step R₀ i).Pairwise fun Q Q' => Disjoint Q.U Q'.U := by
  intro i
  induction i with
  | zero =>
    intro _
    refine ⟨fun R hR => ?_, by simp [level]⟩
    obtain rfl : R = R₀ := by simpa [level] using hR
    exact ⟨r.good, r.nu_le, subset_rfl, fun j _ _ => by simp [Region.slab, r.slab_empty]⟩
  | succ i ih =>
    intro hi
    obtain ⟨h1, h2⟩ := ih (by omega)
    have out := fun R hR => r.round i (by omega) R (h1 R hR).1 (h1 R hR).2.1
    have hst : ∀ R : Region V, (R.start i).U ⊆ R.U := fun R => Finset.filter_subset _ _
    refine ⟨fun Q hQ => ?_, ?_⟩
    · obtain ⟨R, hR, hQ⟩ := List.mem_flatMap.1 hQ
      have o := out R hR
      refine ⟨(o.good Q hQ).1, (o.good Q hQ).2,
        ((o.sub Q hQ).1.trans (hst R)).trans (h1 R hR).2.2.1, fun j hij hjs => ?_⟩
      have h3 := o.slab Q hQ j hij hjs
      have h4 := (h1 R hR).2.2.2 j (by omega) hjs
      have h5 : (R.start i).slab j ≤ R.slab j := by
        unfold Region.slab
        exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (hst R))
      push_cast
      linarith
    · refine List.pairwise_flatMap.2 ⟨fun R hR => (out R hR).disj, ?_⟩
      refine h2.imp_of_mem fun {R R'} hR hR' hd Q hQ Q' hQ' => ?_
      exact (hd.mono_left (((out R hR).sub Q hQ).1.trans (hst R))).mono_right
        (((out R' hR').sub Q' hQ').1.trans (hst R'))

/-- The sum of a weight over all regions of a round. -/
lemma sum_level_le {i : ℕ} (hi : i ≤ P.s) {f : V → ℝ} (hf : ∀ v, 0 ≤ f v) :
    ((level step R₀ i).map fun Q => ∑ v ∈ Q.U, f v).sum ≤ ∑ v ∈ R₀.U, f v :=
  sum_disjoint_le (r.level_spec i hi).2 (fun Q hQ => ((r.level_spec i hi).1 Q hQ).2.2.1) hf

/-- The total measure at the beginning of round `i + 1`. -/
noncomputable def q (_ : Run P G K z step R₀) (i : ℕ) : ℝ :=
  ((level step R₀ i).map fun R => P.nu G (i + 1) (R.start i)).sum

omit r in
lemma sum_map_le {β : Type*} {l : List β} {f g : β → ℝ} (h : ∀ b ∈ l, f b ≤ g b) :
    (l.map f).sum ≤ (l.map g).sum := List.sum_le_sum h

/-- The bounds of all regions together, by Hölder's inequality. This is (7) of the written proof. -/
lemma sum_tot_le {i : ℕ} (hi : i < P.s) (k : ℕ) {f : V → ℝ} (hf : ∀ v, 0 ≤ f v) :
    ((level step R₀ i).map fun R => P.tot (2 * P.nu G (i + 1) (R.start i)) k
      (∑ v ∈ (R.start i).U, f v)).sum ≤ P.tot (2 * r.q i) k (∑ v ∈ R₀.U, f v) := by
  have h := r.valid
  have hA := h.A_pos
  have hpf := pf_pos k
  have hν : ∀ R : Region V, 0 ≤ 2 * P.nu G (i + 1) (R.start i) := fun R =>
    mul_nonneg zero_le_two (h.nu_nonneg _ _)
  unfold Par.tot
  rw [List.sum_map_mul_left]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (list_holder h.ε_pos h.ε_lt _ _ _ (fun R _ => hν R)
    fun R _ => Finset.sum_nonneg fun v _ => hf v).trans ?_
  rw [List.sum_map_mul_left]
  refine mul_le_mul_of_nonneg_left (rpow_le_rpow (List.sum_nonneg ?_) ?_ h.r_pos.le) ?_
  · simpa using fun R _ => Finset.sum_nonneg fun v _ => hf v
  · refine le_trans (sum_map_le fun R _ => ?_) (r.sum_level_le hi.le hf)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun v _ _ => hf v
  · refine rpow_nonneg (mul_nonneg zero_le_two (List.sum_nonneg ?_)) _
    simpa using fun R _ => h.nu_nonneg _ _

/-- The growth of the fronts from one round to the next. -/
lemma front_succ {i : ℕ} (hi : i < P.s) {j : ℕ} (hij : i + 1 < j) (hjs : j ≤ P.s) :
    ((level step R₀ (i + 1)).map fun Q => Q.front (fun v => P.d v) j).sum ≤
      ((level step R₀ i).map fun Q => Q.front (fun v => P.d v) j).sum +
        P.tot (2 * r.q i) (j - (i + 1)) (lowDeg P.ε P.d R₀.U (P.τ j)) ∧
    ((level step R₀ (i + 1)).map fun Q => Q.front 1 j).sum ≤
      ((level step R₀ i).map fun Q => Q.front 1 j).sum +
        P.tot (2 * r.q i) (j - (i + 1)) R₀.U.card := by
  have h1 := (r.level_spec i hi.le).1
  have out := fun R hR => r.round i hi R (h1 R hR).1 (h1 R hR).2.1
  rw [sum_level_succ, sum_level_succ]
  constructor
  · have h2 := r.sum_tot_le hi (j - (i + 1))
      (f := fun v => if P.d v < P.τ j then (P.d v : ℝ) ^ (1 / (1 - P.ε)) else 0)
      (fun v => by split_ifs <;> positivity)
    simp only [← lowDeg_eq] at h2
    refine (sum_map_le fun R hR => (out R hR).deg j hij hjs).trans ?_
    rw [List.sum_map_add]
    exact add_le_add (sum_map_le fun R _ => R.front_start_le (fun v => Nat.cast_nonneg _) i j) h2
  · have h2 := r.sum_tot_le hi (j - (i + 1)) (f := fun _ => 1) (fun _ => zero_le_one)
    simp only [← card_eq_sum] at h2
    refine (sum_map_le fun R hR => (out R hR).card j hij hjs).trans ?_
    rw [List.sum_map_add]
    exact add_le_add (sum_map_le fun R _ => R.front_start_le (fun v => zero_le_one) i j) h2

/-- The total measure in terms of the total fronts. -/
lemma q_le {i : ℕ} (hi : i < P.s) : r.q i ≤ 4 * P.D (i + 1) +
    ∑ j ∈ Finset.Icc (i + 1) P.s, (P.lam (i + 1) j *
      (((level step R₀ i).map fun Q => Q.front (fun v => P.d v) j).sum / P.m) +
      4 * (1 / 4) ^ (j - (i + 1)) * (((level step R₀ i).map fun Q => Q.front 1 j).sum / P.m)) := by
  have h := r.valid
  have hn := h.n_pos
  have key : ∀ l : List (Region V), (l.map fun R => P.nu G (i + 1) (R.start i)).sum ≤
      ∑ j ∈ Finset.Icc (i + 1) P.s, (P.lam (i + 1) j *
        (P.D j * (l.map fun R => (R.U.card : ℝ)).sum / P.n +
          (l.map fun R => lowDeg P.ε P.d R.U (P.τ j)).sum / P.n)) +
      ∑ j ∈ Finset.Icc (i + 1) P.s, (P.lam (i + 1) j *
        ((l.map fun Q => Q.front (fun v => P.d v) j).sum / P.m) +
        4 * (1 / 4) ^ (j - (i + 1)) * ((l.map fun Q => Q.front 1 j).sum / P.m)) := by
    intro l
    induction l with
    | nil => simp
    | cons R l ih =>
      simp only [List.map_cons, List.sum_cons]
      refine (add_le_add (h.nu_start_le hi R) ih).trans (le_of_eq ?_)
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
  refine (key _).trans (add_le_add ?_ le_rfl)
  have h1 : ∀ j ∈ Finset.Icc (i + 1) P.s, P.lam (i + 1) j *
      (P.D j * ((level step R₀ i).map fun R => (R.U.card : ℝ)).sum / P.n +
      ((level step R₀ i).map fun R => lowDeg P.ε P.d R.U (P.τ j)).sum / P.n) ≤
      2 * P.D (i + 1) * (1 / 4) ^ (j - (i + 1)) := by
    intro j hj
    obtain ⟨hij, hjs⟩ := Finset.mem_Icc.1 hj
    have hDj := h.D_pos j
    have hl := h.lam_pos (i + 1) j
    have h2 := r.sum_level_le hi.le (f := fun _ => 1) (fun _ => zero_le_one)
    simp only [← card_eq_sum] at h2
    have h3 := r.sum_level_le hi.le
      (f := fun v => if P.d v < P.τ j then (P.d v : ℝ) ^ (1 / (1 - P.ε)) else 0)
      (fun v => by split_ifs <;> positivity)
    simp only [← lowDeg_eq] at h3
    have h4 : P.D j * ((level step R₀ i).map fun R => (R.U.card : ℝ)).sum / P.n ≤ P.D j := by
      rw [div_le_iff₀ hn]
      exact mul_le_mul_of_nonneg_left (h2.trans r.card_le) hDj.le
    have h5 : ((level step R₀ i).map fun R => lowDeg P.ε P.d R.U (P.τ j)).sum / P.n ≤ P.D j := by
      rw [div_le_iff₀ hn, mul_comm]
      exact h3.trans (r.low_le j (by omega) hjs)
    refine (mul_le_mul_of_nonneg_left (add_le_add h4 h5) hl.le).trans (le_of_eq ?_)
    unfold Par.lam; field_simp; ring
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum]
  have h2 := geom_le (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num) (i + 1) P.s
  have h3 := h.D_pos (i + 1)
  nlinarith

/-- Lemma 9 of the written proof. Here `t` depends only on `A`. -/
lemma q_bound {t : ℝ} (ht : t = 3000 * P.A + 8) : ∀ i < P.s, r.q i ≤ t ^ 2 / 2 * P.D (i + 1) := by
  have h := r.valid
  have hA := h.A_pos
  have hm := h.m_pos
  have ht1 : 1 ≤ t := by linarith
  have ht0 : 0 < t := by linarith
  -- the factor `D_i ^ ε`, but zero for `i = 0`
  let e : ℕ → ℝ := fun i => if i = 0 then 0 else P.D i ^ P.ε
  have e0 : ∀ i, 0 ≤ e i := fun i => by
    have := h.D_pos i; simp only [e]; split_ifs <;> positivity
  have e1 : ∀ i, 16 * e i ≤ P.D (i + 1) ^ P.ε := fun i => by
    have := h.D_pos (i + 1)
    simp only [e]; split_ifs with h0
    · rw [mul_zero]; positivity
    · exact h.D_pow i (by omega)
  have e2 : ∀ i j, i ≤ j → e i ≤ P.D j ^ P.ε := fun i j hij => by
    have := h.D_pos i
    have := h.D_pos j
    simp only [e]; split_ifs with h0
    · positivity
    · exact rpow_le_rpow (h.D_pos i).le (h.D_mono hij) h.ε_pos.le
  -- the total measure is controlled by the bounds for the fronts
  have hq : ∀ i < P.s, (∀ j, i < j → j ≤ P.s →
      ((level step R₀ i).map fun Q => Q.front (fun v => P.d v) j).sum ≤
        100 * P.A * t * P.m * (3 / 2) ^ (j - i) * e i * P.D j ^ (1 - P.ε) ∧
      ((level step R₀ i).map fun Q => Q.front 1 j).sum ≤
        100 * P.A * t * P.m * (3 / 2) ^ (j - i) * e i) → r.q i ≤ t ^ 2 / 2 * P.D (i + 1) := by
    intro i hi hf
    refine (r.q_le hi).trans ?_
    have hD := h.D_pos (i + 1)
    have h1 : ∀ j ∈ Finset.Icc (i + 1) P.s, P.lam (i + 1) j *
        (((level step R₀ i).map fun Q => Q.front (fun v => P.d v) j).sum / P.m) +
        4 * (1 / 4) ^ (j - (i + 1)) * (((level step R₀ i).map fun Q => Q.front 1 j).sum / P.m) ≤
        750 * P.A * t * P.D (i + 1) * (3 / 8) ^ (j - (i + 1)) := by
      intro j hj
      obtain ⟨hij, hjs⟩ := Finset.mem_Icc.1 hj
      obtain ⟨ha, hb⟩ := hf j hij hjs
      have hDj := h.D_pos j
      obtain ⟨k, hk⟩ : ∃ k, j - (i + 1) = k := ⟨_, rfl⟩
      have hk' : j - i = k + 1 := by omega
      rw [hk'] at ha hb
      have hs : (3 / 8 : ℝ) ^ k = (1 / 4) ^ k * (3 / 2) ^ k := by rw [← mul_pow]; norm_num
      have hl : P.lam (i + 1) j = (1 / 4) ^ k * (P.D (i + 1) / P.D j) := by rw [Par.lam, hk]
      have ha' := div_le_div_of_nonneg_right ha hm.le
      have hb' := div_le_div_of_nonneg_right hb hm.le
      have c1 := mul_le_mul_of_nonneg_left ha' (h.lam_pos (i + 1) j).le
      have c2 := mul_le_mul_of_nonneg_left hb' (by positivity : 0 ≤ 4 * (1 / 4 : ℝ) ^ k)
      rw [hk, hs]
      refine (add_le_add c1 c2).trans ?_
      have d1 : e i * P.D j ^ (1 - P.ε) ≤ P.D j := by
        calc e i * P.D j ^ (1 - P.ε) ≤ P.D j ^ P.ε * P.D j ^ (1 - P.ε) :=
              mul_le_mul_of_nonneg_right (e2 i j (by omega)) (by positivity)
          _ = P.D j := by rw [← rpow_add hDj]; simp
      have d2 : e i ≤ P.D (i + 1) := by
        refine (e2 i (i + 1) (by omega)).trans ?_
        calc P.D (i + 1) ^ P.ε ≤ P.D (i + 1) ^ (1 : ℝ) :=
              rpow_le_rpow_of_exponent_le (h.D_ge _) h.ε_lt.le
          _ = _ := rpow_one _
      have c3 : P.lam (i + 1) j * (100 * P.A * t * P.m * (3 / 2) ^ (k + 1) * e i *
          P.D j ^ (1 - P.ε) / P.m) ≤ 150 * P.A * t * P.D (i + 1) * ((1 / 4) ^ k * (3 / 2) ^ k) := by
        have d3 : e i * P.D j ^ (1 - P.ε) / P.D j ≤ 1 := (div_le_one hDj).2 d1
        have := mul_le_mul_of_nonneg_left d3
          (by positivity : 0 ≤ 150 * P.A * t * P.D (i + 1) * ((1 / 4 : ℝ) ^ k * (3 / 2) ^ k))
        refine le_trans (le_of_eq ?_) (this.trans (le_of_eq (mul_one _)))
        rw [hl, pow_succ]; field_simp; ring
      have c4 : 4 * (1 / 4 : ℝ) ^ k * (100 * P.A * t * P.m * (3 / 2) ^ (k + 1) * e i / P.m) ≤
          600 * P.A * t * P.D (i + 1) * ((1 / 4) ^ k * (3 / 2) ^ k) := by
        have := mul_le_mul_of_nonneg_left d2
          (by positivity : 0 ≤ 600 * P.A * t * ((1 / 4 : ℝ) ^ k * (3 / 2) ^ k))
        refine le_trans (le_of_eq ?_) (this.trans (le_of_eq (by ring)))
        rw [pow_succ]; field_simp; ring
      linarith
    have h2 := Finset.sum_le_sum h1
    rw [← Finset.mul_sum] at h2
    have h3 := geom_le (by norm_num : (0 : ℝ) ≤ 3 / 8) (by norm_num) (i + 1) P.s
    have h4 := mul_le_mul_of_nonneg_left h3
      (by positivity : 0 ≤ 750 * P.A * t * P.D (i + 1))
    have h5 : 4 + 1500 * P.A * t ≤ t ^ 2 / 2 := by rw [ht]; nlinarith
    have h6 := mul_le_mul_of_nonneg_right h5 hD.le
    linarith
  -- the bounds for the fronts
  have hfront : ∀ i < P.s, ∀ j, i < j → j ≤ P.s →
      ((level step R₀ i).map fun Q => Q.front (fun v => P.d v) j).sum ≤
        100 * P.A * t * P.m * (3 / 2) ^ (j - i) * e i * P.D j ^ (1 - P.ε) ∧
      ((level step R₀ i).map fun Q => Q.front 1 j).sum ≤
        100 * P.A * t * P.m * (3 / 2) ^ (j - i) * e i := by
    intro i
    induction i with
    | zero =>
      intro _ j _ _
      have h0 : ∀ f, R₀.front f j = 0 := fun f => by simp [Region.front, r.front_empty]
      have h1 : e 0 = 0 := ite_eq_left rfl
      simp only [level, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h0, h1, mul_zero,
        zero_mul, add_zero, le_refl, and_self]
    | succ i ih =>
      intro hi j hij hjs
      have ih' := ih (by omega)
      have hqi := hq i (by omega) ih'
      obtain ⟨ha, hb⟩ := ih' j (by omega) hjs
      obtain ⟨ha', hb'⟩ := r.front_succ (by omega) hij hjs
      have hDj := h.D_pos j
      have hDi := h.D_pos (i + 1)
      obtain ⟨k, hk⟩ : ∃ k, j - (i + 1) = k := ⟨_, rfl⟩
      have hk' : j - i = k + 1 := by omega
      rw [hk] at ha' hb' ⊢
      rw [hk'] at ha hb
      have hq0 : 0 ≤ r.q i := by
        refine List.sum_nonneg ?_
        simpa using fun R _ => h.nu_nonneg _ _
      have he : e (i + 1) = P.D (i + 1) ^ P.ε := ite_eq_right (Nat.succ_ne_zero i)
      -- the power of the total measure
      have c1 : (2 * r.q i) ^ P.ε ≤ t * P.D (i + 1) ^ P.ε := by
        refine (rpow_le_rpow (by positivity) (by linarith : 2 * r.q i ≤ t ^ 2 * P.D (i + 1))
          h.ε_pos.le).trans ?_
        rw [mul_rpow (by positivity) hDi.le]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [← rpow_natCast t 2, ← rpow_mul ht0.le]
        calc t ^ (((2 : ℕ) : ℝ) * P.ε) ≤ t ^ (1 : ℝ) :=
              rpow_le_rpow_of_exponent_le ht1 (by push_cast; linarith [h.ε_le])
          _ = t := rpow_one t
      have hmr : P.n ^ (1 - P.ε) = P.m := h.m_eq.symm
      have c2 : P.tot (2 * r.q i) k (lowDeg P.ε P.d R₀.U (P.τ j)) ≤
          80 * P.A * t * P.m * (3 / 2) ^ k * P.D (i + 1) ^ P.ε * P.D j ^ (1 - P.ε) := by
        have c3 := rpow_le_rpow (lowDeg_nonneg _ _ _ _) (r.low_le j (by omega) hjs) h.r_pos.le
        rw [mul_rpow h.n_pos.le hDj.le, hmr] at c3
        have c4 := mul_le_mul c1 c3 (rpow_nonneg (lowDeg_nonneg _ _ _ _) _) (by positivity)
        have hpf := pf_pos k
        refine (mul_le_mul_of_nonneg_left c4 (by positivity : 0 ≤ 4 * P.A * pf k)).trans
          (le_of_eq ?_)
        unfold pf; ring
      have c3 : P.tot (2 * r.q i) k R₀.U.card ≤
          80 * P.A * t * P.m * (3 / 2) ^ k * P.D (i + 1) ^ P.ε := by
        have c3 := rpow_le_rpow (Nat.cast_nonneg _) r.card_le h.r_pos.le
        rw [hmr] at c3
        have c4 := mul_le_mul c1 c3 (rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
        have hpf := pf_pos k
        refine (mul_le_mul_of_nonneg_left c4 (by positivity : 0 ≤ 4 * P.A * pf k)).trans
          (le_of_eq ?_)
        unfold pf; ring
      have c4 : 100 * P.A * t * P.m * (3 / 2) ^ (k + 1) * e i +
          80 * P.A * t * P.m * (3 / 2) ^ k * P.D (i + 1) ^ P.ε ≤
          100 * P.A * t * P.m * (3 / 2) ^ k * P.D (i + 1) ^ P.ε := by
        have c5 := mul_le_mul_of_nonneg_left (e1 i)
          (by positivity : 0 ≤ 150 / 16 * P.A * t * P.m * (3 / 2) ^ k)
        have c6 : 0 ≤ P.A * t * P.m * (3 / 2) ^ k * P.D (i + 1) ^ P.ε := by positivity
        rw [pow_succ]
        linarith
      rw [he]
      constructor
      · have c5 := mul_le_mul_of_nonneg_right c4 (by positivity : 0 ≤ P.D j ^ (1 - P.ε))
        linarith
      · linarith
  exact fun i hi => hq i hi (hfront i hi)

omit r in
lemma geom_rev_le {q : ℝ} (hq : 0 ≤ q) (hq2 : q ≤ 1 / 2) (j : ℕ) :
    ∑ i ∈ Finset.Icc 1 j, q ^ (j - i) ≤ 2 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Nat.sub_self, pow_zero]
    have : ∑ i ∈ Finset.Icc 1 j, q ^ (j + 1 - i) = q * ∑ i ∈ Finset.Icc 1 j, q ^ (j - i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← pow_succ']; congr 1
      have := (Finset.mem_Icc.1 hi).2; omega
    rw [this]; nlinarith

/-- The number of deleted vertices of all rounds. The number `M` bounds the numbers `D j` for the
rounds before the last one. -/
lemma deleted_le {t M c : ℝ} (ht : t = 3000 * P.A + 8) (hM : ∀ j < P.s, P.D j ≤ M)
    (hbig : P.s * (t ^ 2 * M * (20 * P.s * (P.A ^ (1 / P.ε) * P.γ ^ (1 - 1 / P.ε)))) ≤ P.m)
    (hc : ∑ j ∈ Finset.Icc 1 P.s, P.D j ^ P.ε * highDeg P.d R₀.U (P.τ j) ^ (1 - P.ε) ≤ c * P.m) :
    ∑ i ∈ Finset.range P.s, ((level step R₀ i).map fun R => ((step i R).2.2.card : ℝ)).sum ≤
      (1 + 160 * P.A * t * c) * P.m := by
  have h := r.valid
  have hA := h.A_pos
  have hγ := h.γ_pos
  have hm := h.m_pos
  have ht1 : 1 ≤ t := by linarith
  have ht0 : 0 < t := by linarith
  set T := P.A ^ (1 / P.ε) * P.γ ^ (1 - 1 / P.ε) with hT
  have hT0 : 0 ≤ T := by positivity
  have hN : ∀ j, 0 ≤ highDeg P.d R₀.U (P.τ j) := fun j => Nat.cast_nonneg _
  rcases Nat.eq_zero_or_pos P.s with hs0 | hs0
  · have hc0 : 0 ≤ c * P.m := le_trans (Finset.sum_nonneg fun j _ => by
      have := h.D_pos j
      have := hN j
      positivity) hc
    rw [hs0, Finset.range_zero, Finset.sum_empty]
    have := mul_nonneg (by positivity : 0 ≤ 160 * P.A * t) hc0
    linarith
  have hM0 : 0 ≤ M := (h.D_pos 0).le.trans (hM 0 hs0)
  -- one round
  have h1 : ∀ i ∈ Finset.range P.s,
      ((level step R₀ i).map fun R => ((step i R).2.2.card : ℝ)).sum ≤
      t ^ 2 * M * (20 * P.s * T) + ∑ j ∈ Finset.Icc (i + 1) P.s, 80 * P.A * t *
        ((3 / 32) ^ (j - (i + 1)) * (P.D j ^ P.ε * highDeg P.d R₀.U (P.τ j) ^ (1 - P.ε))) := by
    intro i hi
    have hi := Finset.mem_range.1 hi
    have hs := (r.level_spec i hi.le).1
    refine (sum_map_le fun R hR => (r.round i hi R (hs R hR).1 (hs R hR).2.1).X_card).trans ?_
    rw [List.sum_map_add]
    have hqi := r.q_bound ht i hi
    have hDi := h.D_pos (i + 1)
    have hq0 : 0 ≤ r.q i := by
      refine List.sum_nonneg ?_
      simpa using fun R _ => h.nu_nonneg _ _
    refine add_le_add ?_ ?_
    · have e1 : ((level step R₀ i).map fun R => 2 * P.nu G (i + 1) (R.start i) *
          P.two (i + 1)).sum = 2 * r.q i * P.two (i + 1) := by
        rw [List.sum_map_mul_right, List.sum_map_mul_left]; rfl
      rw [e1]
      have htwo := h.two_nonneg (i + 1)
      rcases Nat.lt_or_ge (i + 1) P.s with hlt | hge
      · have h2 : P.two (i + 1) ≤ 20 * P.s * T := by
          have : ((P.s - (i + 1) : ℕ) : ℝ) ≤ P.s := by exact_mod_cast Nat.sub_le _ _
          unfold Par.two; rw [← hT]; gcongr
        have h3 : 2 * r.q i ≤ t ^ 2 * M := by
          have := mul_le_mul_of_nonneg_left (hM _ hlt) (by positivity : 0 ≤ t ^ 2)
          linarith
        exact mul_le_mul h3 h2 htwo (by positivity)
      · have : P.two (i + 1) = 0 := by
          unfold Par.two; rw [Nat.sub_eq_zero_of_le hge]; simp
        rw [this, mul_zero]; positivity
    · have h2 : ∀ l : List (Region V), (l.map fun R => ∑ j ∈ Finset.Icc (i + 1) P.s,
          P.tot (2 * P.nu G (i + 1) (R.start i)) (j - (i + 1))
            (highDeg P.d (R.start i).U (P.τ j))).sum = ∑ j ∈ Finset.Icc (i + 1) P.s,
          (l.map fun R => P.tot (2 * P.nu G (i + 1) (R.start i)) (j - (i + 1))
            (highDeg P.d (R.start i).U (P.τ j))).sum := by
        intro l
        induction l with
        | nil => simp
        | cons a l ih => simp [ih, Finset.sum_add_distrib]
      rw [h2]
      refine Finset.sum_le_sum fun j hj => ?_
      obtain ⟨hij, hjs⟩ := Finset.mem_Icc.1 hj
      have h3 := r.sum_tot_le hi (j - (i + 1)) (f := fun v => if P.τ j ≤ P.d v then 1 else 0)
        (fun v => by split_ifs <;> norm_num)
      simp only [← highDeg_eq] at h3
      refine h3.trans ?_
      have c1 : (2 * r.q i) ^ P.ε ≤ t * P.D (i + 1) ^ P.ε := by
        refine (rpow_le_rpow (by positivity) (by linarith : 2 * r.q i ≤ t ^ 2 * P.D (i + 1))
          h.ε_pos.le).trans ?_
        rw [mul_rpow (by positivity) hDi.le]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [← rpow_natCast t 2, ← rpow_mul ht0.le]
        calc t ^ (((2 : ℕ) : ℝ) * P.ε) ≤ t ^ (1 : ℝ) :=
              rpow_le_rpow_of_exponent_le ht1 (by push_cast; linarith [h.ε_le])
          _ = t := rpow_one t
      have c2 := mul_le_mul_of_nonneg_left (h.ratio_pow_le (by omega) hij) ht0.le
      have hNr := rpow_nonneg (hN j) (1 - P.ε)
      have c3 := mul_le_mul_of_nonneg_right (c1.trans c2) hNr
      have hpf := pf_pos (j - (i + 1))
      refine (mul_le_mul_of_nonneg_left c3
        (by positivity : 0 ≤ 4 * P.A * pf (j - (i + 1)))).trans (le_of_eq ?_)
      have e : (3 / 32 : ℝ) ^ (j - (i + 1)) = (3 / 2) ^ (j - (i + 1)) * (1 / 16) ^ (j - (i + 1)) := by
        rw [← mul_pow]; norm_num
      rw [e]; unfold pf; ring
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h2 : ∑ i ∈ Finset.range P.s, ∑ j ∈ Finset.Icc (i + 1) P.s, 80 * P.A * t *
      ((3 / 32) ^ (j - (i + 1)) * (P.D j ^ P.ε * highDeg P.d R₀.U (P.τ j) ^ (1 - P.ε))) ≤
      160 * P.A * t * (c * P.m) := by
    have e1 : ∑ i ∈ Finset.range P.s, ∑ j ∈ Finset.Icc (i + 1) P.s, 80 * P.A * t *
        ((3 / 32) ^ (j - (i + 1)) * (P.D j ^ P.ε * highDeg P.d R₀.U (P.τ j) ^ (1 - P.ε))) =
        ∑ j ∈ Finset.Icc 1 P.s, ∑ i ∈ Finset.Icc 1 j, 80 * P.A * t *
        ((3 / 32) ^ (j - i) * (P.D j ^ P.ε * highDeg P.d R₀.U (P.τ j) ^ (1 - P.ε))) := by
      have e2 : ∀ F : ℕ → ℝ, ∑ i ∈ Finset.range P.s, F (i + 1) = ∑ i ∈ Finset.Icc 1 P.s, F i := by
        intro F
        rw [Finset.range_eq_Ico, Finset.sum_Ico_add' F 0 P.s 1, zero_add,
          Finset.Ico_add_one_right_eq_Icc]
      rw [e2 fun i => ∑ j ∈ Finset.Icc i P.s, 80 * P.A * t *
        ((3 / 32) ^ (j - i) * (P.D j ^ P.ε * highDeg P.d R₀.U (P.τ j) ^ (1 - P.ε)))]
      refine Finset.sum_comm' fun i j => ?_
      simp only [Finset.mem_Icc]; omega
    rw [e1]
    have h3 : ∀ j ∈ Finset.Icc 1 P.s, ∑ i ∈ Finset.Icc 1 j, 80 * P.A * t *
        ((3 / 32) ^ (j - i) * (P.D j ^ P.ε * highDeg P.d R₀.U (P.τ j) ^ (1 - P.ε))) ≤
        160 * P.A * t * (P.D j ^ P.ε * highDeg P.d R₀.U (P.τ j) ^ (1 - P.ε)) := by
      intro j _
      rw [← Finset.mul_sum, ← Finset.sum_mul]
      have hDj := h.D_pos j
      have hNr := rpow_nonneg (hN j) (1 - P.ε)
      have := mul_le_mul_of_nonneg_right
        (geom_rev_le (by norm_num : (0 : ℝ) ≤ 3 / 32) (by norm_num) j)
        (by positivity : 0 ≤ 80 * P.A * t *
          (P.D j ^ P.ε * highDeg P.d R₀.U (P.τ j) ^ (1 - P.ε)))
      linarith
    refine (Finset.sum_le_sum h3).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hc (by positivity)
  linarith

end Run

end BallTouchingBlowups
