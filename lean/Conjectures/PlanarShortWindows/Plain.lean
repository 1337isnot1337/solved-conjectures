import Conjectures.PlanarShortWindows.Exits

/-! # Elementary estimates for the walk

The maximal inequality, slow exit from a disk, hitting a finite set before leaving a disk, returning
to a small disk, reversal of a prefix, and the probability of no return to the origin. -/

open MeasureTheory Set Filter
open scoped Topology Real

namespace PlanarShortWindows

/-- The walk itself as a machine. -/
def wk (x : Site) (e : Dir) : Site := x + vec e

lemma run_wk (i : ℕ) (x : Site) (ω : Steps) : run wk i x ω = x + pos ω i := by
  induction i with
  | zero => simp
  | succ i ih => rw [run_succ, pos_succ, ← add_assoc, ← ih]; rfl

/-- The position with a clock. -/
def wkt (s : Site × ℕ) (e : Dir) : Site × ℕ := (s.1 + vec e, s.2 + 1)

lemma run_wkt (i : ℕ) (s : Site × ℕ) (ω : Steps) : run wkt i s ω = (s.1 + pos ω i, s.2 + i) := by
  induction i with
  | zero => simp
  | succ i ih => rw [run_succ, pos_succ, ih, wkt, add_assoc, add_assoc]

/-- **The maximal inequality.** -/
lemma max_ineq (t : ℕ) {s : ℝ} (hs : 0 < s) : Pr {ω | ∃ i ≤ t, s ≤ nm (pos ω i)} ≤ t / s ^ 2 := by
  have h := Ev_le' (nx := wkt) (p := fun z => s ≤ nm z.1 ∨ t ≤ z.2) (q := fun z => s ≤ nm z.1)
    (I := fun z => z.2 ≤ t) (f := fun z => (nm z.1 ^ 2 + (t - z.2)) / s ^ 2)
    (fun z e _ hp => by push Not at hp; simp only [wkt]; omega)
    (fun z _ hp => by
      have h1 := avg_nm_sq z.1
      simp only [wkt]
      rw [avg_eq] at h1 ⊢
      refine le_of_eq ?_
      push_cast
      field_simp
      linarith)
    (fun z hz => by
      have : (z.2 : ℝ) ≤ t := by exact_mod_cast hz
      have := sq_nonneg (nm z.1)
      exact div_nonneg (by linarith) (by positivity))
    (fun z hz _ hq => by
      have : (z.2 : ℝ) ≤ t := by exact_mod_cast hz
      rw [one_le_div (by positivity)]
      have : s ^ 2 ≤ nm z.1 ^ 2 := pow_le_pow_left₀ hs.le hq 2
      linarith) (0, 0) (Nat.zero_le _)
  simp only [nm_zero] at h
  refine le_trans (Pr_mono ?_) (h.trans (le_of_eq (by simp)))
  rintro ω ⟨i, hi, hq⟩
  classical
  have h' : ∃ i, s ≤ nm (pos ω i) := ⟨i, hq⟩
  have hf := Nat.find_spec h'
  refine ⟨Nat.find h', ⟨Or.inl ?_, ?_⟩, fun l hl => ?_⟩
  · rw [run_wkt]; simpa using hf
  · rw [run_wkt]; simpa using hf
  · have h2 := Nat.find_min' h' hq
    have h3 := Nat.find_min h' hl
    rw [run_wkt]; simp only [zero_add, not_or, not_le]
    exact ⟨not_le.1 h3, by omega⟩

/-- Staying in a disk for a long time. -/
lemma stay_le {x : Site} {s : ℝ} (hs : 0 ≤ s) (hx : nm x ≤ s + 1) {t : ℕ} (ht : 0 < t) :
    Pr {ω | ∀ i ≤ t, nm (x + pos ω i) ≤ s} ≤ (s + 1) ^ 2 / t := by
  have h := live_ball (nx := wk) (p := fun x => s < nm x) id (fun _ _ => rfl) hs
    (fun s h => not_lt.1 h) (s := x) hx t
  rw [le_div_iff₀ (by exact_mod_cast ht), mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left (Pr_mono fun ω hω => ?_) (Nat.cast_nonneg _)) h
  rcases frz_cases (nx := wk) (p := fun x => s < nm x) t x ω with ⟨j, hj, _, h1, _⟩ | ⟨e, h1⟩
  · rw [run_wk] at h1; linarith [hω j hj]
  · change ¬ _; rw [e]; exact h1 t le_rfl

/-- **Returning to the disk of radius `r`** before leaving the disk of radius `G`. -/
lemma return_le {r G : ℝ} (hr : 2 ≤ r) (hrG : r + 1 ≤ G) (hd : 0 < al G - al r)
    {x : Site} (hx : r < nm x) (hxG : nm x ≤ G + 1) :
    Pr (Ev wk (fun x => nm x ≤ r ∨ G < nm x) (fun x => nm x ≤ r) x) ≤
      (al G + eps r - pk x) / (al G - al r) := by
  have hr0 : 0 < r := by linarith
  have hpk : ∀ y : Site, r < nm y → nm y ≤ G + 1 → pk y ≤ al G + eps r := by
    intro y h1 h2
    have hy : y ≠ 0 := by rintro rfl; simp at h1; linarith
    by_cases h3 : nm y ≤ G - 1
    · have h4 := (abs_le.1 (pk_asymp hy)).2
      have h5 : C₀ / nm y ≤ eps r := by
        rw [eps, div_le_div_iff₀ (by linarith) hr0]
        nlinarith [mul_nonneg C₀_nonneg hr0.le, mul_nonneg C₀_nonneg (nm_nonneg y),
          mul_nonneg κ_pos.le (nm_nonneg y)]
      have := al_mono (by linarith) (h3.trans (by linarith : G - 1 ≤ G))
      linarith
    · have h4 := (abs_le.1 (pk_shell (r := G) (x := y) (by linarith)
        (abs_le.2 ⟨by linarith, by linarith⟩))).2
      have := eps_anti hr0 (by linarith : r ≤ G)
      linarith
  refine Ev_le' (nx := wk) (I := fun y => r - 1 ≤ nm y ∧ nm y ≤ G + 1)
    (f := fun y => if nm y ≤ r then 1 else (al G + eps r - pk y) / (al G - al r)) ?_ ?_ ?_ ?_ x
    ⟨by linarith, hxG⟩ |>.trans (by simp [not_le.2 hx])
  · intro y e _ hp
    push Not at hp
    exact ⟨by have := nm_step_ge y e; simp only [wk]; linarith,
      by have := nm_step_le y e; simp only [wk]; linarith⟩
  · intro y _ hp
    push Not at hp
    have hy : y ≠ 0 := by rintro rfl; simp at hp; linarith
    rw [ite_eq_right (not_le.2 hp.1)]
    refine (avg_mono (h := fun e => (al G + eps r - pk (y + vec e)) / (al G - al r)) fun e => ?_).trans ?_
    · by_cases h : nm (wk y e) ≤ r
      · rw [ite_eq_left h, one_le_div hd]
        simp only [wk] at h
        have h1 := nm_step_ge y e
        have h2 := (abs_le.1 (pk_shell hr (abs_le.2 ⟨by linarith, by linarith⟩ : |nm (y + vec e) - r| ≤ 1))).2
        linarith
      · rw [ite_eq_right h]; exact le_rfl
    · have h3 := avg_pk hy
      rw [avg_eq] at h3 ⊢
      refine le_of_eq ?_
      field_simp; linarith
  · intro y hy
    split_ifs with h
    · exact zero_le_one
    · exact div_nonneg (by linarith [hpk y (not_le.1 h) hy.2]) hd.le
  · intro y _ _ hq; rw [ite_eq_left hq]

/-- **Hitting a finite set** from `0` before leaving the disk of radius `w`. -/
lemma hit_ge {w m₁ m₂ : ℝ} (hw : 0 ≤ w) (A : Finset Site) (hm : m₁ < m₂)
    (h1 : ∀ x ∈ A, m₁ ≤ ∑ y ∈ A, pk (x - y))
    (h2 : ∀ x, w < nm x → nm x ≤ w + 1 → m₂ ≤ ∑ y ∈ A, pk (x - y)) :
    (m₂ - ∑ y ∈ A, pk y) / (m₂ - m₁) ≤ Pr {ω | ∃ i, pos ω i ∈ A ∧ ∀ j < i, nm (pos ω j) ≤ w} := by
  have hm' : 0 < m₂ - m₁ := by linarith
  have h := Ev_ge' (nx := wk) (p := fun x => x ∈ A ∨ w < nm x) (q := fun x => x ∈ A)
    (I := fun x => nm x ≤ w + 1) (B := |m₂| / (m₂ - m₁))
    (f := fun x => (m₂ - ∑ y ∈ A, pk (x - y)) / (m₂ - m₁))
    (fun x e _ hp => by push Not at hp; exact (nm_step_le x e).trans (by linarith))
    (fun x _ hp => by
      push Not at hp
      have h3 := pot_harm (f₀ := 0) hp.1
      simp only [pot, sub_zero] at h3
      rw [avg_eq] at h3 ⊢
      refine le_of_eq ?_
      simp only [wk]
      field_simp; linarith)
    (fun x _ _ => div_le_div_of_nonneg_right (by
      have : 0 ≤ ∑ y ∈ A, pk (x - y) := Finset.sum_nonneg fun _ _ => pk_nonneg _
      linarith [le_abs_self m₂]) hm'.le)
    (fun x _ _ hq => by rw [div_le_one hm']; linarith [h1 x hq])
    (fun x hx hp hq => div_nonpos_of_nonpos_of_nonneg
      (by linarith [h2 x (hp.resolve_left hq) hx]) hm'.le) 0 (by simp; linarith)
    (live_ball_tendsto id (fun _ _ => rfl) hw (fun x hp => by push Not at hp; exact hp.2)
      (by simp; linarith))
  simp only [zero_sub, pk_neg] at h
  refine h.trans (Pr_mono ?_)
  rintro ω ⟨j, ⟨_, hq⟩, hl⟩
  rw [run_wk, zero_add] at hq
  refine ⟨j, hq, fun l hlj => ?_⟩
  have := hl l hlj
  rw [run_wk, zero_add] at this
  push Not at this; exact this.2

/-! ### Reversal -/

/-- The opposite step. -/
def flp (e : Dir) : Dir := (e.1, !e.2)

@[simp] lemma flp_flp (e : Dir) : flp (flp e) = e := by simp [flp]

lemma vec_flp (e : Dir) : vec (flp e) = - vec e := by
  obtain ⟨i, b⟩ := e; fin_cases i <;> cases b <;> simp [vec, flp]

lemma coin_flp (t : Set Dir) : coin (flp ⁻¹' t) = coin t := by
  have h : ∀ u : Set Dir, coin u = ∑ e, 4⁻¹ * u.indicator 1 e := by
    intro u
    simp only [coin, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Measure.dirac_apply]
  rw [h, h]
  refine Fintype.sum_equiv (Function.Involutive.toPerm flp flp_flp) _ _ fun e => ?_
  rfl

/-- Reverse the first `n` steps and change their signs. -/
def rev (n : ℕ) (ω : Steps) : Steps := fun i => if i < n then flp (ω (n - 1 - i)) else ω i

lemma measurable_rev (n : ℕ) : Measurable (rev n) := by
  refine measurable_pi_iff.2 fun i => ?_
  by_cases h : i < n
  · simp only [rev, h, ite_true]
    exact (measurable_of_finite flp).comp (measurable_pi_apply _)
  · simp only [rev, h, ite_false]; exact measurable_pi_apply _

lemma mp_rev (n : ℕ) : MeasurePreserving (rev n) W W := by
  classical
  refine ⟨measurable_rev n, ?_⟩
  refine Measure.eq_infinitePi (μ := fun _ : ℕ => coin) fun s t ht => ?_
  rw [Measure.map_apply (measurable_rev n) (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
  let σ : ℕ → ℕ := fun i => if i < n then n - 1 - i else i
  have hσσ : ∀ i, σ (σ i) = i := by intro i; simp only [σ]; split_ifs <;> omega
  have hσ : Function.Injective σ := Function.LeftInverse.injective hσσ
  have hσn : ∀ i, σ i < n ↔ i < n := by intro i; simp only [σ]; split_ifs <;> omega
  have h : rev n ⁻¹' (Set.pi (s : Set ℕ) t) = Set.pi ((s.image σ : Finset ℕ) : Set ℕ)
      (fun i => if i < n then flp ⁻¹' (t (σ i)) else t (σ i)) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_image, forall_exists_index,
      and_imp, forall_apply_eq_imp_iff₂, hσσ, hσn]
    refine forall₂_congr fun i _ => ?_
    by_cases hi : i < n <;> simp [rev, hi, σ]
  rw [h, W_box, Finset.prod_image fun i _ j _ h => hσ h]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [hσσ, hσn]
  split_ifs
  · exact coin_flp _
  · rfl

lemma pos_rev {n j : ℕ} (h : j ≤ n) (ω : Steps) : pos (rev n ω) j = pos ω (n - j) - pos ω n := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pos_succ, ih (by omega), rev, ite_eq_left (by omega), vec_flp]
    have : n - j = (n - (j + 1)) + 1 := by omega
    rw [this, pos_succ, show n - 1 - j = n - (j + 1) by omega]; abel

lemma Pr_rev (n : ℕ) {A : Set Steps} (hA : MeasurableSet A) : Pr (rev n ⁻¹' A) = Pr A := by
  unfold Pr Measure.real; rw [(mp_rev n).measure_preimage hA.nullMeasurableSet]

/-! ### No return to the origin -/

/-- The probability of no return to the origin in steps `1, …, i`. -/
noncomputable def bb (i : ℕ) : ℝ := Pr {ω | ∀ j, 1 ≤ j → j ≤ i → pos ω j ≠ 0}

lemma bb_anti {i k : ℕ} (h : i ≤ k) : bb k ≤ bb i := Pr_mono fun _ hω j h1 h2 => hω j h1 (h2.trans h)

lemma bb_nonneg (i : ℕ) : 0 ≤ bb i := Pr_nonneg _
lemma bb_le_one (i : ℕ) : bb i ≤ 1 := Pr_le_one _

lemma bb_succ (i : ℕ) : bb (i + 1) = avg fun e => Pr {ω | ∀ j ≤ i, vec e + pos ω j ≠ 0} := by
  have hd : ∀ x i, Dep i fun ω => ∀ j ≤ i, x + pos ω j ≠ 0 := by
    intro x i ω ω' h
    refine propext (forall₂_congr fun j hj => ?_)
    have e : pos ω j = pos ω' j := (dep_pos j).mono hj ω ω' h
    rw [e]
  have h1 : {ω | ∀ j, 1 ≤ j → j ≤ i + 1 → pos ω j ≠ 0} =
      {ω | ∀ j ≤ i, pos ω (j + 1) ≠ 0} := by
    ext ω; constructor
    · intro h j hj; exact h (j + 1) (by omega) (by omega)
    · intro h j h1 h2
      obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      exact h k (by omega)
  have hd1 : Dep (i + 1) fun ω => ∀ j ≤ i, pos ω (j + 1) ≠ 0 := by
    intro ω ω' h
    refine propext (forall₂_congr fun j hj => ?_)
    have e : pos ω (j + 1) = pos ω' (j + 1) := (dep_pos (j + 1)).mono (by omega) ω ω' h
    rw [e]
  rw [bb, h1, Pr_eq_integral hd1.measurableSet,
    integral_cons_real ((integrable_const 1).indicator hd1.measurableSet)]
  congr 1; funext e
  rw [Pr_eq_integral (hd _ _).measurableSet]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  have e1 : ∀ j, pos (cons e ω) (j + 1) = vec e + pos ω j := by
    intro j; rw [add_comm j 1, pos_shift, shift_cons]; simp [pos]
  have : (cons e ω ∈ {ω | ∀ j ≤ i, pos ω (j + 1) ≠ 0}) = (ω ∈ {ω | ∀ j ≤ i, vec e + pos ω j ≠ 0}) := by
    simp only [mem_ofPred_eq, e1]
  classical
  simp only [indicator_apply, this]

lemma avg_pk_vec : avg (fun e => pk (vec e)) = 1 := by
  have := pk_lap 0; simpa [pk_zero] using this

/-- Upper bound for the probability of no return. -/
lemma bb_le {s : ℝ} (hs : 2 ≤ s) (hp : 0 < al s - eps s) {i : ℕ} (hi : 0 < i) :
    bb (i + 1) ≤ 1 / (al s - eps s) + (s + 1) ^ 2 / i := by
  have key : ∀ e, Pr {ω | ∀ j ≤ i, vec e + pos ω j ≠ 0} ≤
      pk (vec e) / (al s - eps s) + (s + 1) ^ 2 / i := by
    intro e
    have h1 := Ev_le' (nx := wk) (p := fun x => x = 0 ∨ s < nm x) (q := fun x => x ≠ 0)
      (I := fun x => nm x ≤ s + 1) (f := fun x => pk x / (al s - eps s))
      (fun x e _ hp => by push Not at hp; exact (nm_step_le x e).trans (by linarith))
      (fun x _ h => by
        push Not at h
        have h3 := avg_pk h.1
        rw [avg_eq] at h3 ⊢
        simp only [wk]
        refine le_of_eq ?_
        field_simp; linarith)
      (fun x _ => div_nonneg (pk_nonneg x) hp.le)
      (fun x hx h hq => by
        rw [one_le_div hp]
        have := (abs_le.1 (pk_shell hs (x := x) (abs_le.2 ⟨by linarith [h.resolve_left hq], by linarith⟩))).1
        linarith) (vec e) (by simp; linarith)
    have h2 := stay_le (x := vec e) (s := s) (by linarith) (by simp; linarith) hi
    refine le_trans (Pr_mono ?_) ((Pr_union _ _).trans (add_le_add h1 h2))
    intro ω hω
    by_cases h : ∀ j ≤ i, nm (vec e + pos ω j) ≤ s
    · exact Or.inr h
    · left
      push Not at h
      classical
      have h' : ∃ j, s < nm (vec e + pos ω j) := h.imp fun _ => And.right
      obtain ⟨j, hj, hj2⟩ := h
      have hf := Nat.find_min' h' hj2
      have hx := hω _ (hf.trans hj)
      refine ⟨Nat.find h', ⟨Or.inr (by rw [run_wk]; exact Nat.find_spec h'), by rw [run_wk]; exact hx⟩, ?_⟩
      intro l hl
      rw [run_wk]; push Not
      exact ⟨hω l (by omega), not_lt.1 (Nat.find_min h' hl)⟩
  rw [bb_succ]
  refine (avg_mono key).trans (le_of_eq ?_)
  have h : ∀ a b : ℝ, avg (fun e => pk (vec e) / a + b) = avg (fun e => pk (vec e)) / a + b := by
    intro a b; simp only [avg_eq]; ring
  rw [h, avg_pk_vec]

/-- Lower bound for the probability of no return. -/
lemma bb_ge {s : ℝ} (hs : 2 ≤ s) (hp : 0 < al s + eps s) (i : ℕ) :
    1 / (al s + eps s) - i / (s - 1) ^ 2 ≤ bb (i + 1) := by
  have key : ∀ e, pk (vec e) / (al s + eps s) - i / (s - 1) ^ 2 ≤ Pr {ω | ∀ j ≤ i, vec e + pos ω j ≠ 0} := by
    intro e
    have hb : ∀ x : Site, nm x ≤ s + 1 → x ≠ 0 → pk x ≤ |al s| + C₀ + κ := by
      intro x hx h0
      have h1 := (abs_le.1 (pk_asymp h0)).2
      have h2 : C₀ / nm x ≤ C₀ := div_le_self C₀_nonneg (one_le_nm h0)
      have h3 := al_mono (by linarith [one_le_nm h0]) hx
      have h4 : al (s + 1) ≤ al s + κ := by
        unfold al
        have := (abs_le.1 (log_near hs (s := s + 1) (by simp))).2
        have h5 : 2 / s ≤ 1 := by rw [div_le_one (by linarith)]; exact hs
        nlinarith [κ_pos]
      linarith [le_abs_self (al s)]
    have h1 := Ev_ge' (nx := wk) (p := fun x => x = 0 ∨ s < nm x) (q := fun x => x ≠ 0)
      (I := fun x => nm x ≤ s + 1) (f := fun x => pk x / (al s + eps s))
      (B := (|al s| + C₀ + κ) / (al s + eps s))
      (fun x e _ hp => by push Not at hp; exact (nm_step_le x e).trans (by linarith))
      (fun x _ h => by
        push Not at h
        have h3 := avg_pk h.1
        rw [avg_eq] at h3 ⊢
        simp only [wk]
        refine le_of_eq ?_
        field_simp; linarith)
      (fun x hx h => by push Not at h; exact div_le_div_of_nonneg_right (hb x hx h.1) hp.le)
      (fun x hx h hq => by
        rw [div_le_one hp]
        have := (abs_le.1 (pk_shell hs (x := x) (abs_le.2 ⟨by linarith [h.resolve_left hq], by linarith⟩))).2
        linarith)
      (fun x _ _ hq => by rw [not_not.1 hq, pk_zero]; simp) (vec e) (by simp; linarith)
      (live_ball_tendsto id (fun _ _ => rfl) (by linarith : 0 ≤ s) (fun x hp => by push Not at hp; exact hp.2)
        (by simp; linarith))
    have h2 := max_ineq i (s := s - 1) (by linarith)
    have h3 : Ev wk (fun x => x = 0 ∨ s < nm x) (fun x => x ≠ 0) (vec e) ⊆
        {ω | ∀ j ≤ i, vec e + pos ω j ≠ 0} ∪ {ω | ∃ j ≤ i, s - 1 ≤ nm (pos ω j)} := by
      rintro ω ⟨j, ⟨h4, h5⟩, hl⟩
      have h6 := h4.resolve_left h5
      rw [run_wk] at h6
      by_cases hj : j ≤ i
      · right; exact ⟨j, hj, by have := nm_add_le (vec e) (pos ω j); rw [nm_vec] at this; linarith⟩
      · left; intro l hl2
        have := hl l (by omega)
        rw [run_wk] at this; push Not at this; exact this.1
    have := (Pr_mono h3).trans (Pr_union _ _)
    linarith
  rw [bb_succ]
  refine le_trans (le_of_eq ?_) (avg_mono key)
  have h : ∀ a b : ℝ, avg (fun e => pk (vec e) / a - b) = avg (fun e => pk (vec e)) / a - b := by
    intro a b; simp only [avg_eq]; ring
  rw [h, avg_pk_vec]

end PlanarShortWindows
