import Conjectures.PlanarShortWindows.Kernel

/-! # Crossings between two circles

The walk is followed by a machine recording its position, whether it is on a leg that left the
larger disk and has not yet re-entered the smaller one, the number of exits from the larger disk,
and the number of visits to the origin. The number of crossings made before leaving a much larger
disk is compared with a geometric variable. -/

open MeasureTheory Set Filter
open scoped Topology Real

namespace PlanarShortWindows

/-! ### The norm -/

/-- A site as a complex number. -/
noncomputable def cx (x : Site) : ℂ := x.1 + x.2 * Complex.I

lemma nm_eq (x : Site) : nm x = ‖cx x‖ := by
  rw [Complex.norm_def, Complex.normSq_apply, nm]; simp [cx]; ring_nf

lemma cx_add (x y : Site) : cx (x + y) = cx x + cx y := by simp [cx]; ring

lemma nm_add_le (x y : Site) : nm (x + y) ≤ nm x + nm y := by
  simp only [nm_eq, cx_add]; exact norm_add_le _ _

@[simp] lemma nm_neg (x : Site) : nm (-x) = nm x := by simp [nm]

@[simp] lemma nm_zero : nm 0 = 0 := by simp [nm]

lemma nm_sub_comm (x y : Site) : nm (x - y) = nm (y - x) := by rw [← nm_neg, neg_sub]

lemma nm_sub_le (x y : Site) : nm (x - y) ≤ nm x + nm y := by
  rw [sub_eq_add_neg]; simpa using nm_add_le x (-y)

lemma nm_sub_ge (x y : Site) : nm x - nm y ≤ nm (x - y) := by
  have := nm_add_le (x - y) y; rw [sub_add_cancel] at this; linarith

@[simp] lemma nm_vec (e : Dir) : nm (vec e) = 1 := by
  obtain ⟨i, b⟩ := e; fin_cases i <;> cases b <;> simp [vec, nm]

lemma nm_step_le (x : Site) (e : Dir) : nm (x + vec e) ≤ nm x + 1 := by
  simpa using nm_add_le x (vec e)

lemma nm_step_ge (x : Site) (e : Dir) : nm x - 1 ≤ nm (x + vec e) := by
  have := nm_add_le (x + vec e) (-vec e); simp at this; linarith

lemma one_le_nm {x : Site} (h : x ≠ 0) : 1 ≤ nm x := by
  refine Real.one_le_sqrt.2 ?_
  have h1 : x.1 ≠ 0 ∨ x.2 ≠ 0 := by
    by_contra h2; push Not at h2; exact h (Prod.ext h2.1 h2.2)
  have h3 : ∀ a : ℤ, a ≠ 0 → (1 : ℤ) ≤ a ^ 2 := fun a ha => by have := sq_pos_of_ne_zero ha; omega
  rcases h1 with h1 | h1
  · have : (1 : ℝ) ≤ (x.1 : ℝ) ^ 2 := by exact_mod_cast h3 _ h1
    nlinarith [sq_nonneg (x.2 : ℝ)]
  · have : (1 : ℝ) ≤ (x.2 : ℝ) ^ 2 := by exact_mod_cast h3 _ h1
    nlinarith [sq_nonneg (x.1 : ℝ)]

lemma avg_nm_sq (x : Site) : avg (fun e => nm (x + vec e) ^ 2) = nm x ^ 2 + 1 := by
  rw [avg_eq]; simp only [nm_sq, vec]; norm_num; ring

/-! ### The kernel -/

/-- The potential kernel. -/
noncomputable def pk : Site → ℝ := exists_kernel.choose
/-- The additive constant in its expansion. -/
noncomputable def c₀ : ℝ := exists_kernel.choose_spec.choose
/-- The constant in the error term of its expansion. -/
noncomputable def C₀ : ℝ := exists_kernel.choose_spec.choose_spec.choose

lemma pk_zero : pk 0 = 0 := exists_kernel.choose_spec.choose_spec.choose_spec.1
lemma pk_nonneg (x : Site) : 0 ≤ pk x := exists_kernel.choose_spec.choose_spec.choose_spec.2.1 x
lemma pk_neg (x : Site) : pk (-x) = pk x := exists_kernel.choose_spec.choose_spec.choose_spec.2.2.1 x
lemma pk_lap (x : Site) : avg (fun e => pk (x + vec e)) = pk x + if x = 0 then 1 else 0 :=
  exists_kernel.choose_spec.choose_spec.choose_spec.2.2.2.1 x

/-- `κ = 2/π`. -/
noncomputable def κ : ℝ := 2 / π

lemma κ_pos : 0 < κ := by unfold κ; positivity

/-- The radial main term `κ log r + c₀`. -/
noncomputable def al (r : ℝ) : ℝ := κ * Real.log r + c₀

lemma pk_asymp {x : Site} (h : x ≠ 0) : |pk x - al (nm x)| ≤ C₀ / nm x :=
  exists_kernel.choose_spec.choose_spec.choose_spec.2.2.2.2 x h

lemma C₀_nonneg : 0 ≤ C₀ := by
  have h := (abs_nonneg _).trans (pk_asymp (x := (1, 0)) (by simp))
  simpa [nm] using h

lemma pk_lap_shift (y x : Site) (h : x ≠ y) : avg (fun e => pk (x + vec e - y)) = pk (x - y) := by
  have := pk_lap (x - y)
  rw [ite_eq_right (sub_ne_zero.2 h), add_zero] at this
  rw [← this]; congr 1; funext e; congr 1; abel

/-- The kernel near a circle of radius `r` is within `eps r` of `al r`. -/
noncomputable def eps (r : ℝ) : ℝ := (2 * C₀ + 2 * κ) / r

lemma eps_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ eps r :=
  div_nonneg (by have := C₀_nonneg; have := κ_pos; linarith) hr

lemma eps_anti {r s : ℝ} (hr : 0 < r) (h : r ≤ s) : eps s ≤ eps r :=
  div_le_div_of_nonneg_left (by have := C₀_nonneg; have := κ_pos; linarith) hr h

lemma log_near {r s : ℝ} (hr : 2 ≤ r) (h : |s - r| ≤ 1) : |Real.log s - Real.log r| ≤ 2 / r := by
  have h1 := abs_le.1 h
  have hr0 : 0 < r := by linarith
  have hs0 : 0 < s := by linarith
  have a1 := Real.log_le_sub_one_of_pos (div_pos hs0 hr0)
  have a2 := Real.log_le_sub_one_of_pos (div_pos hr0 hs0)
  rw [Real.log_div hs0.ne' hr0.ne'] at a1
  rw [Real.log_div hr0.ne' hs0.ne'] at a2
  have b1 : s / r - 1 ≤ 2 / r := by rw [div_sub_one hr0.ne']; gcongr; linarith
  have b2 : r / s - 1 ≤ 2 / r := by
    rw [div_sub_one hs0.ne', div_le_div_iff₀ hs0 hr0]; nlinarith
  rw [abs_le]; constructor <;> linarith

lemma pk_shell {r : ℝ} (hr : 2 ≤ r) {x : Site} (h : |nm x - r| ≤ 1) : |pk x - al r| ≤ eps r := by
  have h1 := abs_le.1 h
  have hx : x ≠ 0 := by rintro rfl; simp at h1; linarith
  have h2 := pk_asymp hx
  have h3 := log_near hr h
  have hr0 : 0 < r := by linarith
  have hx0 : 0 < nm x := by linarith
  have h4 : C₀ / nm x ≤ 2 * C₀ / r := by
    rw [div_le_div_iff₀ hx0 hr0]; nlinarith [C₀_nonneg]
  have h5 : |al (nm x) - al r| ≤ 2 * κ / r := by
    rw [al, al, show κ * Real.log (nm x) + c₀ - (κ * Real.log r + c₀) =
      κ * (Real.log (nm x) - Real.log r) by ring, abs_mul, abs_of_pos κ_pos]
    calc κ * |Real.log (nm x) - Real.log r| ≤ κ * (2 / r) := by gcongr; exact κ_pos.le
      _ = _ := by ring
  calc |pk x - al r| = |(pk x - al (nm x)) + (al (nm x) - al r)| := by ring_nf
    _ ≤ _ := abs_add_le _ _
    _ ≤ 2 * C₀ / r + 2 * κ / r := by linarith
    _ = _ := by rw [eps]; ring

/-- The increment `κ log 2` of the kernel between the two circles. -/
noncomputable def dd : ℝ := κ * Real.log 2

lemma dd_pos : 0 < dd := mul_pos κ_pos (Real.log_pos (by norm_num))

lemma al_two {r : ℝ} (hr : 0 < r) : al (2 * r) = al r + dd := by
  rw [al, al, dd, Real.log_mul (by norm_num) hr.ne']; ring

lemma al_mono {r s : ℝ} (hr : 0 < r) (h : r ≤ s) : al r ≤ al s := by
  unfold al; have := Real.log_le_log hr h; nlinarith [κ_pos]

/-! ### The crossing machine -/

/-- Position, phase (`out` after leaving the larger disk, until the smaller one is entered), number
of exits and number of visits to zero. -/
structure St where
  x : Site
  out : Bool
  c : ℕ
  v : ℕ

open Classical in
/-- One step of the crossing machine with radii `r` and `2r`. -/
noncomputable def nx (r : ℝ) (s : St) (e : Dir) : St where
  x := s.x + vec e
  out := if s.out then decide (r < nm (s.x + vec e)) else decide (2 * r < nm (s.x + vec e))
  c := if s.out = false ∧ 2 * r < nm (s.x + vec e) then s.c + 1 else s.c
  v := if s.x + vec e = 0 then s.v + 1 else s.v

/-- The states compatible with the phases. -/
def Good (r : ℝ) (s : St) : Prop := (s.out = true → r < nm s.x) ∧ (s.out = false → nm s.x ≤ 2 * r)

lemma good_nx {r : ℝ} (hr : 0 ≤ r) (s : St) (e : Dir) (_ : Good r s) : Good r (nx r s e) := by
  unfold Good nx
  cases s.out <;> simp only [Bool.false_eq_true, ite_false, ite_true, decide_eq_true_eq,
    decide_eq_false_iff_not, not_lt]
  · exact ⟨fun h => by linarith, id⟩
  · exact ⟨id, fun h => by linarith⟩

/-- The start: at the origin, before the first exit, with one visit to the origin. -/
def st₀ : St := ⟨0, false, 0, 1⟩

/-- A state just after an exit from the larger disk. -/
def Exit (r : ℝ) (s : St) : Prop := s.out = true ∧ 2 * r < nm s.x ∧ nm s.x ≤ 2 * r + 1

lemma Exit.good {r : ℝ} (hr : 0 ≤ r) {s : St} (h : Exit r s) : Good r s :=
  ⟨fun _ => by linarith [h.2.1], fun h1 => by rw [h.1] at h1; cases h1⟩

lemma good_st₀ {r : ℝ} (hr : 0 ≤ r) : Good r st₀ := ⟨fun h => by simp [st₀] at h, fun _ => by simpa [st₀] using hr⟩

/-- Comparison of one step with functions `F` (inside) and `G` (outside). -/
lemma cross_super {r : ℝ} {F G : ℕ → Site → ℝ} {s : St} (hs : Good r s)
    (hin : s.out = false → avg (fun e => F s.c (s.x + vec e)) ≤ F s.c s.x)
    (hout : s.out = true → avg (fun e => G s.c (s.x + vec e)) ≤ G s.c s.x)
    (hex : ∀ y, |nm y - 2 * r| ≤ 1 → s.out = false → G (s.c + 1) y ≤ F s.c y)
    (hen : ∀ y, |nm y - r| ≤ 1 → s.out = true → F s.c y ≤ G s.c y) :
    avg (fun e => if (nx r s e).out then G (nx r s e).c (nx r s e).x else F (nx r s e).c (nx r s e).x)
      ≤ if s.out then G s.c s.x else F s.c s.x := by
  cases ho : s.out
  · simp only [Bool.false_eq_true, ite_false]
    refine le_trans (avg_mono fun e => ?_) (hin ho)
    have h1 := hs.2 ho
    have h2 := nm_step_le s.x e
    by_cases h : 2 * r < nm (s.x + vec e)
    · simp only [nx, ho, h, Bool.false_eq_true, ite_false, decide_true, ite_true, and_self]
      exact hex _ (abs_le.2 ⟨by linarith, by linarith⟩) ho
    · simp [nx, ho, h]
  · simp only [ite_true]
    refine le_trans (avg_mono fun e => ?_) (hout ho)
    have h1 := hs.1 ho
    have h2 := nm_step_ge s.x e
    by_cases h : r < nm (s.x + vec e)
    · simp [nx, ho, h]
    · simp only [nx, ho, h, Bool.true_eq_false, false_and, decide_false, Bool.false_eq_true, ite_false, ite_true]
      exact hen _ (abs_le.2 ⟨by linarith, by linarith⟩) ho

lemma cross_sub {r : ℝ} {F G : ℕ → Site → ℝ} {s : St} (hs : Good r s)
    (hin : s.out = false → F s.c s.x ≤ avg (fun e => F s.c (s.x + vec e)))
    (hout : s.out = true → G s.c s.x ≤ avg (fun e => G s.c (s.x + vec e)))
    (hex : ∀ y, |nm y - 2 * r| ≤ 1 → s.out = false → F s.c y ≤ G (s.c + 1) y)
    (hen : ∀ y, |nm y - r| ≤ 1 → s.out = true → G s.c y ≤ F s.c y) :
    (if s.out then G s.c s.x else F s.c s.x) ≤
    avg (fun e => if (nx r s e).out then G (nx r s e).c (nx r s e).x else F (nx r s e).c (nx r s e).x) := by
  have h := cross_super (F := fun c x => - F c x) (G := fun c x => - G c x) hs
    (fun h => by have := hin h; rw [avg_eq] at this ⊢; linarith)
    (fun h => by have := hout h; rw [avg_eq] at this ⊢; linarith)
    (fun y h1 h2 => neg_le_neg (hex y h1 h2)) (fun y h1 h2 => neg_le_neg (hen y h1 h2))
  have e1 : ∀ s : St, (if s.out then - G s.c s.x else - F s.c s.x) =
      -(if s.out then G s.c s.x else F s.c s.x) := fun s => by split_ifs <;> rfl
  rw [e1] at h
  simp only [e1] at h
  rw [avg_eq] at h ⊢; linarith

/-- Stop at the `E`-th exit or on leaving the disk of radius `G`. -/
def stopG (G : ℝ) (E : ℕ) (s : St) : Prop := G < nm s.x ∨ E ≤ s.c

lemma avg_pk {x : Site} (h : x ≠ 0) : avg (fun e => pk (x + vec e)) = pk x := by
  rw [pk_lap, ite_eq_right h, add_zero]

/-- The state is within one step of the disk of radius `G` if it was stopped on leaving it. -/
def InG (r G : ℝ) (s : St) : Prop := Good r s ∧ nm s.x ≤ G + 1

/-- A disk is left in finite time, for any machine whose position `X` is the walk. -/
lemma live_ball {S : Type*} {nx : S → Dir → S} (X : S → Site) (hX : ∀ s e, X (nx s e) = X s + vec e)
    {p : S → Prop} {G : ℝ} (hG : 0 ≤ G) (hp : ∀ s, ¬ p s → nm (X s) ≤ G) {s : S}
    (hs : nm (X s) ≤ G + 1) (i : ℕ) : i * live nx p s i ≤ (G + 1) ^ 2 := by
  classical
  let nx' : S → Dir → S := frz p nx
  have hI : ∀ s e, nm (X s) ≤ G + 1 → nm (X (nx' s e)) ≤ G + 1 := by
    intro s e h
    simp only [nx', frz]
    split_ifs with h1
    · exact h
    · rw [hX]; exact (nm_step_le _ _).trans (by linarith [hp s h1])
  have h := live_le (nx := nx') (p := p) (I := fun s => nm (X s) ≤ G + 1) hI
    (f := fun s => (G + 1) ^ 2 - nm (X s) ^ 2)
    (fun s h => by have := nm_nonneg (X s); nlinarith)
    (fun s h hp => by
      have e1 : ∀ e, X (nx' s e) = X s + vec e := fun e => by simp only [nx', frz, hp, ite_false, hX]
      simp only [e1]
      have := avg_nm_sq (X s)
      rw [avg_eq] at this ⊢; linarith) i s hs
  have e2 : frz p nx' = nx' := by
    funext s e; simp only [nx', frz]; split_ifs <;> rfl
  have e3 : live nx' p s i = live nx p s i := by
    unfold live; rw [e2]
  rw [e3] at h
  exact h.trans (by nlinarith [nm_nonneg (X s)])

lemma live_ball_tendsto {S : Type*} {nx : S → Dir → S} (X : S → Site)
    (hX : ∀ s e, X (nx s e) = X s + vec e)
    {p : S → Prop} {G : ℝ} (hG : 0 ≤ G) (hp : ∀ s, ¬ p s → nm (X s) ≤ G) {s : S}
    (hs : nm (X s) ≤ G + 1) : Tendsto (live nx p s) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun i => Pr_nonneg _)
    (g := fun i : ℕ => (G + 1) ^ 2 / i) ?_ (tendsto_const_div_atTop_nhds_zero_nat _)
  filter_upwards [eventually_gt_atTop 0] with i hi
  rw [le_div_iff₀ (by exact_mod_cast hi), mul_comm]
  exact live_ball X hX hG hp hs i

/-- The disk of radius `G` is left in finite time. -/
lemma live_G {r G : ℝ} (hG : 0 ≤ G) (E : ℕ) {s : St} (hs : nm s.x ≤ G + 1) :
    Tendsto (live (nx r) (stopG G E) s) atTop (𝓝 0) :=
  live_ball_tendsto St.x (fun _ _ => rfl) hG (fun s h => by
    by_contra h3; exact h (Or.inl (not_le.1 h3))) hs

/-- `p` may be assumed to hold on the frozen states: change of transition off the running states. -/
lemma Ev_frz {S : Type*} (nx : S → Dir → S) (p q : S → Prop) (s : S) :
    Ev (frz p nx) p q s = Ev nx p q s := by
  have e2 : frz p (frz p nx) = frz p nx := by
    classical
    funext s e; simp only [frz]; split_ifs <;> rfl
  ext ω; rw [mem_Ev_iff, mem_Ev_iff, e2]

lemma live_frz {S : Type*} (nx : S → Dir → S) (p : S → Prop) (s : S) :
    live (frz p nx) p s = live nx p s := by
  have e2 : frz p (frz p nx) = frz p nx := by
    classical
    funext s e; simp only [frz]; split_ifs <;> rfl
  unfold live; rw [e2]

/-- `Ev_le` with an invariant that only needs to be preserved by running states. -/
lemma Ev_le' {S : Type*} {nx : S → Dir → S} {p : S → Prop} {I : S → Prop}
    (hI : ∀ s e, I s → ¬ p s → I (nx s e)) {q : S → Prop} {f : S → ℝ}
    (hf : ∀ s, I s → ¬ p s → avg (fun e => f (nx s e)) ≤ f s) (h0 : ∀ s, I s → 0 ≤ f s)
    (h1 : ∀ s, I s → p s → q s → 1 ≤ f s) (s : S) (hs : I s) : Pr (Ev nx p q s) ≤ f s := by
  classical
  rw [← Ev_frz]
  refine Ev_le (I := I) (fun s e h => ?_) (fun s h hp => ?_) h0 h1 s hs
  · unfold frz; split_ifs with h2; exacts [h, hI s e h h2]
  · simpa [frz, hp] using hf s h hp

lemma Ev_ge' {S : Type*} {nx : S → Dir → S} {p : S → Prop} {I : S → Prop}
    (hI : ∀ s e, I s → ¬ p s → I (nx s e)) {q : S → Prop} {f : S → ℝ} {B : ℝ}
    (hf : ∀ s, I s → ¬ p s → f s ≤ avg fun e => f (nx s e)) (hB : ∀ s, I s → ¬ p s → f s ≤ B)
    (h1 : ∀ s, I s → p s → q s → f s ≤ 1) (h2 : ∀ s, I s → p s → ¬ q s → f s ≤ 0)
    (s : S) (hs : I s) (hl : Tendsto (live nx p s) atTop (𝓝 0)) : f s ≤ Pr (Ev nx p q s) := by
  classical
  rw [← Ev_frz]
  refine Ev_ge (I := I) (B := B) (fun s e h => ?_) (fun s h hp => ?_) hB h1 h2 s hs
    (by rw [live_frz]; exact hl)
  · unfold frz; split_ifs with h2; exacts [h, hI s e h h2]
  · simpa [frz, hp] using hf s h hp

lemma inG_nx {r G : ℝ} {E : ℕ} (hr : 0 ≤ r) (s : St) (e : Dir) (h : InG r G s) (hp : ¬ stopG G E s) :
    InG r G (nx r s e) := by
  refine ⟨good_nx hr s e h.1, (nm_step_le _ _).trans ?_⟩
  have h2 : nm s.x ≤ G := by by_contra h3; exact hp (Or.inl (not_le.1 h3))
  linarith

/-- The crossing ratio with outer value `M`, inner value `N`. -/
noncomputable def lamU (r G : ℝ) : ℝ := (al G + eps r - al (2 * r) + eps r) / (al G - al r)
noncomputable def lamL (r G : ℝ) : ℝ := (al G - eps r - al (2 * r) - eps r) / (al G - al r)

/-- The function used for the crossing count. -/
noncomputable def cntF (lam : ℝ) (E : ℕ) (c : ℕ) (_ : Site) : ℝ :=
  if E ≤ c then 1 else lam ^ (E - 1 - c)
noncomputable def cntG (lam M N : ℝ) (E : ℕ) (c : ℕ) (x : Site) : ℝ :=
  if E ≤ c then 1 else lam ^ (E - 1 - c) * ((M - pk x) / N)

/-- **Upper bound**: reaching the `E`-th exit before leaving the disk of radius `G`. -/
lemma count_le {r G : ℝ} (hr : 2 ≤ r) (hrG : 2 * r + 1 ≤ G) (hd : eps r ≤ al G - al (2 * r)) (E : ℕ) :
    (Pr (Ev (nx r) (stopG G E) (fun s => E ≤ s.c) st₀) ≤ lamU r G ^ (E - 1)) ∧
    ∀ s, Exit r s → Pr (Ev (nx r) (stopG G E) (fun s => E ≤ s.c) s) ≤ lamU r G ^ (E - s.c) := by
  have hr0 : 0 < r := by linarith
  have he := eps_nonneg hr0.le
  have hA := al_two hr0
  have hdd := dd_pos
  set N := al G - al r with hN
  set M := al G + eps r with hM
  have hN0 : 0 < N := by linarith
  have hlam : 0 ≤ lamU r G := div_nonneg (by linarith) hN0.le
  let f : St → ℝ := fun s => if s.out then cntG (lamU r G) M N E s.c s.x else cntF (lamU r G) E s.c s.x
  have hpkM : ∀ s : St, InG r G s → s.out = true → 0 ≤ M - pk s.x := by
    intro s h ho
    have h1 := h.1.1 ho
    have hx : s.x ≠ 0 := by intro h2; rw [h2] at h1; simp at h1; linarith
    have h2 : pk s.x ≤ al G + eps r := by
      by_cases h3 : nm s.x ≤ G - 1
      · have h4 := (abs_le.1 (pk_asymp hx)).2
        have h5 : C₀ / nm s.x ≤ eps r := by
          rw [eps, div_le_div_iff₀ (by linarith) hr0]
          have := C₀_nonneg; have := κ_pos
          nlinarith [mul_nonneg C₀_nonneg hr0.le, mul_nonneg C₀_nonneg (nm_nonneg s.x), mul_nonneg κ_pos.le (nm_nonneg s.x)]
        have := al_mono (by linarith) (h3.trans (by linarith : G - 1 ≤ G))
        linarith
      · have h4 := (abs_le.1 (pk_shell (r := G) (x := s.x) (by linarith)
          (abs_le.2 ⟨by linarith, by linarith [h.2]⟩))).2
        have := eps_anti hr0 (by linarith : r ≤ G)
        linarith
    linarith
  have main : ∀ s, InG r G s → Pr (Ev (nx r) (stopG G E) (fun s => E ≤ s.c) s) ≤ f s := by
    intro s hs
    refine Ev_le' (I := InG r G) (inG_nx hr0.le) ?_ ?_ ?_ s hs
    · intro s hs hp
      have hc : ¬ E ≤ s.c := fun h => hp (Or.inr h)
      refine cross_super hs.1 ?_ ?_ ?_ ?_
      · intro _; simp [cntF]
      · intro ho
        have h1 := hs.1.1 ho
        have hx : s.x ≠ 0 := by intro h2; rw [h2] at h1; simp at h1; linarith
        have h3 := avg_pk hx
        simp only [cntG, hc, ite_false]
        rw [avg_eq] at h3 ⊢
        refine le_of_eq ?_
        linear_combination (-(lamU r G ^ (E - 1 - s.c)) / N) * h3
      · intro y hy _
        have h1 := (abs_le.1 (pk_shell (r := 2 * r) (by linarith) hy)).1
        have h2 := eps_anti hr0 (by linarith : r ≤ 2 * r)
        simp only [cntG, cntF, hc, ite_false]
        split_ifs with h3
        · have : E - 1 - s.c = 0 := by omega
          rw [this]; simp
        · have : E - 1 - s.c = (E - 1 - (s.c + 1)) + 1 := by omega
          rw [this, pow_succ]
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hlam _)
          exact div_le_div_of_nonneg_right (by linarith) hN0.le
      · intro y hy _
        have h1 := (abs_le.1 (pk_shell hr hy)).2
        simp only [cntG, cntF, hc, ite_false]
        refine le_mul_of_one_le_right (pow_nonneg hlam _) ?_
        rw [one_le_div hN0]; linarith
    · intro s hs
      simp only [f, cntF, cntG]
      split_ifs with h1
      · exact zero_le_one
      · exact mul_nonneg (pow_nonneg hlam _) (div_nonneg (hpkM s hs (by assumption)) hN0.le)
      · exact zero_le_one
      · exact pow_nonneg hlam _
    · intro s _ _ hq
      simp [f, cntF, cntG, hq]
  constructor
  · refine (main st₀ ⟨good_st₀ hr0.le, by simp [st₀]; linarith⟩).trans ?_
    simp only [f, st₀, cntF]
    by_cases h : E ≤ 0
    · have : E = 0 := by omega
      simp [this]
    · simp [h]
  · intro s hs
    refine (main s ⟨hs.good hr0.le, by linarith [hs.2.2]⟩).trans ?_
    simp only [f, hs.1, ite_true, cntG]
    split_ifs with h
    · simp [Nat.sub_eq_zero_of_le h]
    · have : E - s.c = (E - 1 - s.c) + 1 := by omega
      rw [this, pow_succ]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hlam _)
      have h1 := (abs_le.1 (pk_shell (r := 2 * r) (x := s.x) (by linarith)
        (abs_le.2 ⟨by linarith [hs.2.1], by linarith [hs.2.2]⟩))).1
      have h2 := eps_anti hr0 (by linarith : r ≤ 2 * r)
      exact div_le_div_of_nonneg_right (by linarith) hN0.le

/-- **Lower bound** for the same probability. -/
lemma count_ge {r G : ℝ} (hr : 2 ≤ r) (hrG : 2 * r + 1 ≤ G) (hd : 2 * eps r ≤ al G - al (2 * r)) (E : ℕ) :
    (lamL r G ^ (E - 1) ≤ Pr (Ev (nx r) (stopG G E) (fun s => E ≤ s.c) st₀)) ∧
    ∀ s, Exit r s → lamL r G ^ (E - s.c) ≤ Pr (Ev (nx r) (stopG G E) (fun s => E ≤ s.c) s) := by
  have hr0 : 0 < r := by linarith
  have he := eps_nonneg hr0.le
  have hA := al_two hr0
  have hdd := dd_pos
  set N := al G - al r with hN
  set M := al G - eps r with hM
  have hN0 : 0 < N := by linarith
  have hlam : 0 ≤ lamL r G := div_nonneg (by linarith) hN0.le
  have hlam1 : lamL r G ≤ 1 := by rw [lamL, div_le_one hN0]; linarith
  let f : St → ℝ := fun s => if s.out then cntG (lamL r G) M N E s.c s.x else cntF (lamL r G) E s.c s.x
  have main : ∀ s, InG r G s → f s ≤ Pr (Ev (nx r) (stopG G E) (fun s => E ≤ s.c) s) := by
    intro s hs
    refine Ev_ge' (I := InG r G) (B := 1 + |M| / N) (inG_nx hr0.le) ?_ ?_ ?_ ?_ s hs (live_G (by linarith) E hs.2)
    · intro s hs hp
      have hc : ¬ E ≤ s.c := fun h => hp (Or.inr h)
      refine cross_sub hs.1 ?_ ?_ ?_ ?_
      · intro _; simp [cntF]
      · intro ho
        have h1 := hs.1.1 ho
        have hx : s.x ≠ 0 := by intro h2; rw [h2] at h1; simp at h1; linarith
        have h3 := avg_pk hx
        simp only [cntG, hc, ite_false]
        rw [avg_eq] at h3 ⊢
        refine le_of_eq ?_
        linear_combination ((lamL r G ^ (E - 1 - s.c)) / N) * h3
      · intro y hy _
        have h1 := (abs_le.1 (pk_shell (r := 2 * r) (by linarith) hy)).2
        have h2 := eps_anti hr0 (by linarith : r ≤ 2 * r)
        simp only [cntG, cntF, hc, ite_false]
        split_ifs with h3
        · have : E - 1 - s.c = 0 := by omega
          rw [this]; simp
        · have : E - 1 - s.c = (E - 1 - (s.c + 1)) + 1 := by omega
          rw [this, pow_succ]
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hlam _)
          exact div_le_div_of_nonneg_right (by linarith) hN0.le
      · intro y hy _
        have h1 := (abs_le.1 (pk_shell hr hy)).1
        simp only [cntG, cntF, hc, ite_false]
        refine mul_le_of_le_one_right (pow_nonneg hlam _) ?_
        rw [div_le_one hN0]; linarith
    · intro s _ hp
      have hc : ¬ E ≤ s.c := fun h => hp (Or.inr h)
      have hp1 := pow_le_one₀ hlam hlam1 (n := E - 1 - s.c)
      have hp0 := pow_nonneg hlam (E - 1 - s.c)
      have hM : 0 ≤ |M| / N := by positivity
      simp only [f, cntF, cntG, hc, ite_false]
      split_ifs
      · have : (M - pk s.x) / N ≤ |M| / N :=
          div_le_div_of_nonneg_right (by linarith [le_abs_self M, pk_nonneg s.x]) hN0.le
        nlinarith
      · linarith
    · intro s _ _ hq
      simp [f, cntF, cntG, hq]
    · intro s hs hp hq
      have h1 : G < nm s.x := hp.resolve_right hq
      have ho : s.out = true := by
        by_contra h
        have := hs.1.2 (by simpa using h); linarith
      have h4 := (abs_le.1 (pk_shell (r := G) (x := s.x) (by linarith)
          (abs_le.2 ⟨by linarith, by linarith [hs.2]⟩))).1
      have := eps_anti hr0 (by linarith : r ≤ G)
      simp only [f, ho, ite_true, cntG, hq, ite_false]
      exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hlam _) (div_nonpos_of_nonpos_of_nonneg (by linarith) hN0.le)
  constructor
  · refine le_trans ?_ (main st₀ ⟨good_st₀ hr0.le, by simp [st₀]; linarith⟩)
    simp only [f, st₀, cntF]
    by_cases h : E ≤ 0
    · have : E = 0 := by omega
      simp [this]
    · simp [h]
  · intro s hs
    refine le_trans ?_ (main s ⟨hs.good hr0.le, by linarith [hs.2.2]⟩)
    simp only [f, hs.1, ite_true, cntG]
    split_ifs with h
    · simp [Nat.sub_eq_zero_of_le h]
    · have : E - s.c = (E - 1 - s.c) + 1 := by omega
      rw [this, pow_succ]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hlam _)
      have h1 := (abs_le.1 (pk_shell (r := 2 * r) (x := s.x) (by linarith)
        (abs_le.2 ⟨by linarith [hs.2.1], by linarith [hs.2.2]⟩))).2
      have h2 := eps_anti hr0 (by linarith : r ≤ 2 * r)
      exact div_le_div_of_nonneg_right (by linarith) hN0.le

end PlanarShortWindows
