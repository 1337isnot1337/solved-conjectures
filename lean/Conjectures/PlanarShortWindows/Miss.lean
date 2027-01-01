import Conjectures.PlanarShortWindows.Cross

/-! # Missing a set of sites during a given number of crossings

For a set `A` near the origin whose equilibrium potential is explicit (one or two sites), the
probability that the walk avoids `A` until its `E`-th exit is squeezed between two geometric
sequences. -/

open MeasureTheory Set Filter
open scoped Topology Real

namespace PlanarShortWindows

/-! ### Recurrence -/

section Generic
variable {S : Type*} {nx : S → Dir → S}

lemma live_anti {p p' : S → Prop} (h : ∀ s, p' s → p s) (s : S) (i : ℕ) :
    live nx p s i ≤ live nx p' s i := by
  refine Pr_mono fun ω hω => ?_
  rcases frz_cases (nx := nx) (p := p) i s ω with ⟨j, _, e, h1, _⟩ | ⟨e, h1⟩
  · exact absurd (e ▸ h1) hω
  · rcases frz_cases (nx := nx) (p := p') i s ω with ⟨j, hj, _, h2, _⟩ | ⟨e', h2⟩
    · exact absurd (h _ h2) (h1 j hj)
    · change ¬ p' _; rw [e']; exact h2 i le_rfl

lemma Ev_true (p : S → Prop) (s : S) : Ev nx p (fun _ => True) s = {ω | ∃ j, p (run nx j s ω)} := by
  classical
  ext ω
  constructor
  · rintro ⟨j, h, _⟩; exact ⟨j, h.1⟩
  · intro h
    exact ⟨Nat.find h, ⟨Nat.find_spec h, trivial⟩, fun l hl => Nat.find_min h hl⟩

lemma live_eq (p : S → Prop) (s : S) (i : ℕ) :
    live nx p s i = 1 - Pr {ω | p (run (frz p nx) i s ω) ∧ True} := by
  rw [live, ← Pr_compl (meas_run i s fun s => p s ∧ True)]
  congr 1; ext ω; simp

/-- If `p` is reached with probability one then the live probabilities vanish. -/
lemma live_of_Pr {p : S → Prop} {s : S} (h : Pr (Ev nx p (fun _ => True) s) = 1) :
    Tendsto (live nx p s) atTop (𝓝 0) := by
  have h1 := (Ev_tendsto (nx := nx) (p := p) (fun _ => True) s).const_sub 1
  rw [h, sub_self] at h1
  exact h1.congr fun i => (live_eq p s i).symm

/-- The maximum principle for a bounded subharmonic function. -/
lemma max_principle {p : S → Prop} {I : S → Prop} (hI : ∀ s e, I s → ¬ p s → I (nx s e))
    {f : S → ℝ} {B : ℝ} (hf : ∀ s, I s → ¬ p s → f s ≤ avg fun e => f (nx s e))
    (hB : ∀ s, I s → ¬ p s → f s ≤ B) (h2 : ∀ s, I s → p s → f s ≤ 0) (s : S) (hs : I s)
    (hl : Tendsto (live nx p s) atTop (𝓝 0)) : f s ≤ 0 := by
  have h := Ev_ge' (q := fun _ => False) hI hf hB (fun _ _ _ h => h.elim) (fun s h1 h3 _ => h2 s h1 h3) s hs hl
  have e : Ev nx p (fun _ => False) s = ∅ := by
    ext ω; simp [Ev]
  rw [e] at h; simpa [Pr] using h

end Generic

lemma al_tendsto : Tendsto al atTop atTop :=
  tendsto_atTop_add_const_right _ _ (Real.tendsto_log_atTop.const_mul_atTop κ_pos)

lemma lamL_tendsto (r : ℝ) : Tendsto (lamL r) atTop (𝓝 1) := by
  have h1 : Tendsto (fun G => (al G - al r)) atTop atTop := tendsto_atTop_add_const_right _ _ al_tendsto
  have h2 : Tendsto (fun G => 1 - (2 * eps r + al (2 * r) - al r) / (al G - al r)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop h1)
  rw [sub_zero] at h2
  refine h2.congr' ?_
  filter_upwards [h1.eventually_gt_atTop 0] with G hG
  rw [lamL, eq_div_iff hG.ne', sub_mul, div_mul_cancel₀ _ hG.ne']; ring

lemma exits_as {r : ℝ} (hr : 2 ≤ r) (E : ℕ) {s : St} (hs : s = st₀ ∨ Exit r s) :
    Pr (Ev (nx r) (fun s => E ≤ s.c) (fun _ => True) s) = 1 := by
  refine le_antisymm (Pr_le_one _) ?_
  have key : ∃ k : ℕ, ∀ᶠ G in atTop, lamL r G ^ k ≤ Pr (Ev (nx r) (fun s => E ≤ s.c) (fun _ => True) s) := by
    have hsub : ∀ G, Ev (nx r) (stopG G E) (fun s => E ≤ s.c) s ⊆
        Ev (nx r) (fun s => E ≤ s.c) (fun _ => True) s := by
      intro G ω h; rw [Ev_true]; obtain ⟨j, hj, _⟩ := h; exact ⟨j, hj.2⟩
    have hev : ∀ᶠ G in atTop, 2 * r + 1 ≤ G ∧ 2 * eps r ≤ al G - al (2 * r) :=
      (eventually_ge_atTop _).and ((tendsto_atTop_add_const_right _ _ al_tendsto).eventually_ge_atTop _)
    rcases hs with rfl | hs
    · exact ⟨E - 1, hev.mono fun G h => ((count_ge hr h.1 h.2 E).1).trans (Pr_mono (hsub G))⟩
    · exact ⟨E - s.c, hev.mono fun G h => ((count_ge hr h.1 h.2 E).2 s hs).trans (Pr_mono (hsub G))⟩
  obtain ⟨k, hk⟩ := key
  have h := (lamL_tendsto r).pow k
  rw [one_pow] at h
  exact le_of_tendsto h hk

/-- The machine makes any number of exits. -/
lemma live_exits {r : ℝ} (hr : 2 ≤ r) (E : ℕ) {s : St} (hs : s = st₀ ∨ Exit r s) :
    Tendsto (live (nx r) (fun s => E ≤ s.c) s) atTop (𝓝 0) := live_of_Pr (exits_as hr E hs)

/-! ### Equilibrium sets -/

/-- Bound for `|a(x-y) - a(x)|` when `|y| ≤ r/2` and `|x| ≥ r-1`. -/
noncomputable def C₁ : ℝ := κ * Real.log 4 + 2 * C₀

/-- The constant controlling the oscillation of the potential on the circles. -/
noncomputable def C₃ : ℝ := C₁ + dd + C₀ + κ

lemma C₁_nonneg : 0 ≤ C₁ := by
  have := C₀_nonneg; have := κ_pos; have := Real.log_pos (by norm_num : (1 : ℝ) < 4)
  unfold C₁; positivity

lemma C₃_pos : 0 < C₃ := by
  have := C₀_nonneg; have := κ_pos; have := C₁_nonneg; have := dd_pos
  unfold C₃; positivity

lemma eps_le {r : ℝ} (hr : 2 ≤ r) : eps r ≤ C₀ + κ := by
  rw [eps, div_le_iff₀ (by linarith)]; nlinarith [C₀_nonneg, κ_pos]

lemma pk_diff {r : ℝ} (hr : 4 ≤ r) {x y : Site} (hx : r - 1 ≤ nm x) (hy : nm y ≤ r / 2) :
    |pk (x - y) - pk x| ≤ C₁ := by
  have h1 := nm_sub_ge x y
  have h2 := nm_sub_le x y
  have hx0 : 0 < nm x := by linarith
  have hxy0 : 1 ≤ nm (x - y) := by linarith
  have a1 := pk_asymp (x := x) (by rintro rfl; simp at hx0)
  have a2 := pk_asymp (x := x - y) (by intro h; rw [h] at hxy0; simp at hxy0; linarith)
  have b1 : C₀ / nm x ≤ C₀ := div_le_self C₀_nonneg (by linarith)
  have b2 : C₀ / nm (x - y) ≤ C₀ := div_le_self C₀_nonneg hxy0
  have c1 : Real.log (nm (x - y)) ≤ Real.log (nm x) + Real.log 4 := by
    rw [← Real.log_mul hx0.ne' (by norm_num)]
    exact Real.log_le_log (by linarith) (by linarith)
  have c2 : Real.log (nm x) ≤ Real.log (nm (x - y)) + Real.log 4 := by
    rw [← Real.log_mul (by linarith) (by norm_num)]
    exact Real.log_le_log hx0 (by linarith)
  have hk := κ_pos
  have d1 : κ * Real.log (nm (x - y)) ≤ κ * Real.log (nm x) + κ * Real.log 4 := by nlinarith
  have d2 : κ * Real.log (nm x) ≤ κ * Real.log (nm (x - y)) + κ * Real.log 4 := by nlinarith
  unfold al at a1 a2
  rw [abs_le] at a1 a2 ⊢
  unfold C₁
  constructor <;> linarith

/-- The potential of a finite set, normalized to vanish on it. -/
noncomputable def pot (A : Finset Site) (f₀ : ℝ) (x : Site) : ℝ := ∑ y ∈ A, pk (x - y) - f₀

/-- The set lies in the disk of radius `r/2` and its potential is the constant `f₀` on it. -/
structure Equi (r : ℝ) (A : Finset Site) (f₀ : ℝ) : Prop where
  near : ∀ y ∈ A, nm y ≤ r / 2
  const : ∀ x ∈ A, ∑ y ∈ A, pk (x - y) = f₀

lemma equi_one {r : ℝ} {y : Site} (h : nm y ≤ r / 2) : Equi r {y} 0 :=
  ⟨by simpa using h, by simp [pk_zero]⟩

lemma equi_two {r : ℝ} {y z : Site} (hy : nm y ≤ r / 2) (hz : nm z ≤ r / 2) (hyz : y ≠ z) :
    Equi r {y, z} (pk (y - z)) := by
  refine ⟨by simp [hy, hz], ?_⟩
  intro x hx
  rw [Finset.sum_pair hyz]
  rcases Finset.mem_insert.1 hx with rfl | hx
  · simp [pk_zero]
  · rw [Finset.mem_singleton.1 hx, sub_self, pk_zero, add_zero, ← pk_neg, neg_sub]

section Equi
variable {r : ℝ} {A : Finset Site} {f₀ : ℝ}

lemma pot_harm {x : Site} (h : x ∉ A) : avg (fun e => pot A f₀ (x + vec e)) = pot A f₀ x := by
  have h1 : ∀ y ∈ A, avg (fun e => pk (x + vec e - y)) = pk (x - y) :=
    fun y hy => pk_lap_shift y x fun h2 => h (h2 ▸ hy)
  simp only [pot]
  rw [← Finset.sum_congr rfl h1]
  simp only [avg_eq]
  rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  ring

lemma pot_zero (hA : Equi r A f₀) {x : Site} (h : x ∈ A) : pot A f₀ x = 0 := by
  rw [pot, hA.const x h, sub_self]

/-- The leading value `j al r - f₀` of the potential on the circles. -/
noncomputable def lead (r : ℝ) (A : Finset Site) (f₀ : ℝ) : ℝ := A.card * al r - f₀

lemma pot_far (hr : 4 ≤ r) (hA : Equi r A f₀) {x : Site} (hx : r - 1 ≤ nm x) :
    |pot A f₀ x - A.card * pk x + f₀| ≤ A.card * C₁ := by
  have e : pot A f₀ x - A.card * pk x + f₀ = ∑ y ∈ A, (pk (x - y) - pk x) := by
    rw [pot, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring
  rw [e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun y hy => pk_diff hr hx (hA.near y hy)

lemma pot_exit (hr : 4 ≤ r) (hA : Equi r A f₀) {y : Site} (hy : |nm y - 2 * r| ≤ 1) :
    lead r A f₀ - A.card * C₃ ≤ pot A f₀ y ∧ pot A f₀ y ≤ lead r A f₀ + A.card * C₃ := by
  have h1 := abs_le.1 (pot_far hr hA (x := y) (by linarith [(abs_le.1 hy).1]))
  have h2 := abs_le.1 (pk_shell (r := 2 * r) (by linarith) hy)
  have h3 := (eps_anti (by linarith) (by linarith : r ≤ 2 * r)).trans (eps_le (by linarith : 2 ≤ r))
  rw [al_two (by linarith)] at h2
  have hd := dd_pos
  have hj : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
  have h5 : (A.card : ℝ) * (al r + dd - (C₀ + κ)) ≤ A.card * pk y :=
    mul_le_mul_of_nonneg_left (by linarith) hj
  have h6 : (A.card : ℝ) * pk y ≤ A.card * (al r + dd + (C₀ + κ)) :=
    mul_le_mul_of_nonneg_left (by linarith) hj
  unfold lead C₃
  constructor <;> nlinarith [mul_nonneg hj hd.le]

lemma pot_nonneg (hr : 4 ≤ r) (hA : Equi r A f₀) (hU : 0 ≤ lead r A f₀ - A.card * C₃) {x : Site}
    (hx : nm x ≤ 2 * r) : 0 ≤ pot A f₀ x := by
  have h := max_principle (nx := fun (x : Site) e => x + vec e) (p := fun x => x ∈ A ∨ 2 * r < nm x)
    (I := fun x => nm x ≤ 2 * r + 1) (f := fun x => - pot A f₀ x) (B := f₀)
    (fun x e _ hp => by
      push Not at hp; exact (nm_step_le x e).trans (by linarith))
    (fun x _ hp => by
      push Not at hp
      have := pot_harm (f₀ := f₀) hp.1
      rw [avg_eq] at this ⊢; linarith)
    (fun x _ _ => by
      have : 0 ≤ ∑ y ∈ A, pk (x - y) := Finset.sum_nonneg fun y _ => pk_nonneg _
      unfold pot; linarith)
    (fun x hx hp => by
      by_cases h : x ∈ A
      · rw [pot_zero hA h, neg_zero]
      · have h2 := hp.resolve_left h
        have := (pot_exit hr hA (y := x) (abs_le.2 ⟨by linarith, by linarith⟩)).1
        linarith) x (by linarith)
    (live_ball_tendsto id (fun _ _ => rfl) (by linarith : 0 ≤ 2 * r)
      (fun x hp => by push Not at hp; exact hp.2) (by simpa using (by linarith : nm x ≤ 2 * r + 1)))
  linarith

/-- Stop on hitting `A` or at the `E`-th exit. -/
def stopA (A : Finset Site) (E : ℕ) (s : St) : Prop := s.x ∈ A ∨ E ≤ s.c

/-- The walk avoids `A` until its `E`-th exit. -/
def Miss (r : ℝ) (A : Finset Site) (E : ℕ) (s : St) : Set Steps :=
  Ev (nx r) (stopA A E) (fun s => s.x ∉ A) s

/-- The bounds for the potential on the larger circle. -/
noncomputable def Umx (r : ℝ) (A : Finset Site) (f₀ : ℝ) : ℝ := lead r A f₀ + A.card * C₃
noncomputable def Umn (r : ℝ) (A : Finset Site) (f₀ : ℝ) : ℝ := lead r A f₀ - A.card * C₃

noncomputable def rU (r : ℝ) (A : Finset Site) (f₀ : ℝ) : ℝ := 1 - A.card * (dd - 2 * eps r) / Umx r A f₀
noncomputable def rL (r : ℝ) (A : Finset Site) (f₀ : ℝ) : ℝ := 1 - A.card * (dd + 2 * eps r) / Umn r A f₀

/-- The comparison function: `δ = ± j eps r`, normalized by `T`. -/
noncomputable def msF (A : Finset Site) (f₀ lam T : ℝ) (E c : ℕ) (x : Site) : ℝ :=
  if E ≤ c then 1 else lam ^ (E - 1 - c) * (pot A f₀ x / T)
noncomputable def msG (r : ℝ) (A : Finset Site) (f₀ lam T δ : ℝ) (E c : ℕ) (x : Site) : ℝ :=
  if E ≤ c then 1 else lam ^ (E - 1 - c) * ((pot A f₀ x - A.card * pk x + A.card * al r + δ) / T)

def InA (r : ℝ) (E : ℕ) (s : St) : Prop := Good r s ∧ (E ≤ s.c → s.out = true)

lemma inA_nx {E : ℕ} (hr : 0 ≤ r) (s : St) (e : Dir) (h : InA r E s) (hp : ¬ stopA A E s) :
    InA r E (nx r s e) := by
  refine ⟨good_nx hr s e h.1, fun hE => ?_⟩
  have hc : ¬ E ≤ s.c := fun h => hp (Or.inr h)
  by_contra ho
  simp only [nx] at hE ho
  split_ifs at hE with h1
  · simp [h1.1, h1.2] at ho
  · exact hc hE

lemma msG_harm {lam T δ : ℝ} {E c : ℕ} {x : Site} (hc : ¬ E ≤ c) (hx : x ∉ A) (hx0 : x ≠ 0) :
    avg (fun e => msG r A f₀ lam T δ E c (x + vec e)) = msG r A f₀ lam T δ E c x := by
  have h1 := pot_harm (f₀ := f₀) hx
  have h2 := avg_pk hx0
  simp only [msG, hc, ite_false]
  rw [avg_eq] at h1 h2 ⊢
  linear_combination (lam ^ (E - 1 - c) / T) * h1 - (lam ^ (E - 1 - c) / T) * A.card * h2

lemma msF_harm {lam T : ℝ} {E c : ℕ} {x : Site} (hc : ¬ E ≤ c) (hx : x ∉ A) :
    avg (fun e => msF A f₀ lam T E c (x + vec e)) = msF A f₀ lam T E c x := by
  have h1 := pot_harm (f₀ := f₀) hx
  simp only [msF, hc, ite_false]
  rw [avg_eq] at h1 ⊢
  linear_combination (lam ^ (E - 1 - c) / T) * h1

lemma out_ne {s : St} (hr : 0 ≤ r) (hA : Equi r A f₀) (h : Good r s) (ho : s.out = true) :
    s.x ∉ A ∧ s.x ≠ 0 := by
  have h1 := h.1 ho
  refine ⟨fun h2 => by linarith [hA.near _ h2], fun h2 => by rw [h2] at h1; simp at h1; linarith⟩

lemma miss_le (hr : 4 ≤ r) (hA : Equi r A f₀) (hU : 0 < Umn r A f₀) (he : 2 * eps r ≤ dd)
    {E : ℕ} (hE : 1 ≤ E) :
    Pr (Miss r A E st₀) ≤ rU r A f₀ ^ (E - 1) * (pot A f₀ 0 / Umn r A f₀) ∧
    ∀ s, Exit r s → Pr (Miss r A E s) ≤ rU r A f₀ ^ (E - s.c) * (Umx r A f₀ / Umn r A f₀) := by
  have hr0 : 0 < r := by linarith
  have hj : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
  have heps := eps_nonneg hr0.le
  have hC3 := C₃_pos
  have hUU : Umn r A f₀ ≤ Umx r A f₀ := by unfold Umn Umx; nlinarith
  have hUx : 0 < Umx r A f₀ := hU.trans_le hUU
  have hlam : 0 ≤ rU r A f₀ := by
    rw [rU, sub_nonneg, div_le_one hUx]
    have : (A.card : ℝ) * (dd - 2 * eps r) ≤ A.card * C₃ := by
      refine mul_le_mul_of_nonneg_left ?_ hj
      have := C₁_nonneg; have := C₀_nonneg; have := κ_pos
      unfold C₃; linarith
    have h2 : Umx r A f₀ = Umn r A f₀ + 2 * (A.card * C₃) := by unfold Umx Umn; ring
    have := mul_nonneg hj hC3.le
    linarith
  set lam := rU r A f₀ with hlamdef
  let δ : ℝ := A.card * eps r
  let f : St → ℝ := fun s => if s.out then msG r A f₀ lam (Umn r A f₀) δ E s.c s.x
    else msF A f₀ lam (Umn r A f₀) E s.c s.x
  have hw0 : ∀ x : Site, r - 1 ≤ nm x → 0 ≤ pot A f₀ x - A.card * pk x + A.card * al r + δ := by
    intro x hx
    have h1 := (abs_le.1 (pot_far hr hA hx)).1
    have h3 : (0 : ℝ) ≤ δ := mul_nonneg hj heps
    have h4 : (A.card : ℝ) * C₁ ≤ A.card * C₃ := mul_le_mul_of_nonneg_left (by
      have := C₀_nonneg; have := κ_pos; have := dd_pos; unfold C₃; linarith) hj
    unfold Umn lead at hU
    linarith
  have main : ∀ s, InA r E s → Pr (Miss r A E s) ≤ f s := by
    intro s hs
    refine Ev_le' (I := InA r E) (inA_nx hr0.le) ?_ ?_ ?_ s hs
    · intro s hs hp
      have hc : ¬ E ≤ s.c := fun h => hp (Or.inr h)
      have hxA : s.x ∉ A := fun h => hp (Or.inl h)
      refine cross_super hs.1 (fun _ => (msF_harm hc hxA).le)
        (fun ho => (msG_harm hc hxA (out_ne hr0.le hA hs.1 ho).2).le) ?_ ?_
      · intro y hy _
        have h1 := (abs_le.1 (pk_shell (r := 2 * r) (by linarith) hy)).1
        have h2 := eps_anti hr0 (by linarith : r ≤ 2 * r)
        have h3 := pot_exit hr hA hy
        simp only [msG, msF, hc, ite_false]
        split_ifs with h4
        · have : E - 1 - s.c = 0 := by omega
          rw [this, pow_zero, one_mul, one_le_div hU]; exact h3.1
        · have : E - 1 - s.c = (E - 1 - (s.c + 1)) + 1 := by omega
          rw [this, pow_succ, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hlam _)
          rw [← mul_div_assoc]
          refine div_le_div_of_nonneg_right ?_ hU.le
          rw [al_two hr0] at h1
          have h5 : (A.card : ℝ) * (al r + dd - eps r) ≤ A.card * pk y :=
            mul_le_mul_of_nonneg_left (by linarith) hj
          have h6 : (A.card * (dd - 2 * eps r) / Umx r A f₀) * pot A f₀ y ≤ A.card * (dd - 2 * eps r) := by
            rw [div_mul_eq_mul_div, div_le_iff₀ hUx]
            exact mul_le_mul_of_nonneg_left h3.2 (mul_nonneg hj (by linarith))
          simp only [hlamdef, rU, δ]; linarith
      · intro y hy _
        have h1 := (abs_le.1 (pk_shell (by linarith) hy)).2
        simp only [msG, msF, hc, ite_false]
        refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hU.le) (pow_nonneg hlam _)
        have h5 : (A.card : ℝ) * pk y ≤ A.card * (al r + eps r) :=
            mul_le_mul_of_nonneg_left (by linarith) hj
        simp only [δ]; linarith
    · intro s hs
      simp only [f, msF, msG]
      split_ifs with h1
      · exact zero_le_one
      · exact mul_nonneg (pow_nonneg hlam _) (div_nonneg (hw0 _ (by linarith [hs.1.1 h1])) hU.le)
      · exact zero_le_one
      · exact mul_nonneg (pow_nonneg hlam _)
          (div_nonneg (pot_nonneg hr hA hU.le (hs.1.2 (by simpa using h1))) hU.le)
    · intro s _ hp hq
      have : E ≤ s.c := hp.resolve_left hq
      simp [f, msF, msG, this]
  constructor
  · refine (main st₀ ⟨good_st₀ hr0.le, fun h => by simp [st₀] at h; omega⟩).trans (le_of_eq ?_)
    have : ¬ E ≤ 0 := by omega
    simp [f, st₀, msF, this]
  · intro s hs
    refine (main s ⟨hs.good hr0.le, fun _ => hs.1⟩).trans ?_
    simp only [f, hs.1, ite_true, msG]
    have hq : 1 ≤ Umx r A f₀ / Umn r A f₀ := (one_le_div hU).2 hUU
    split_ifs with h
    · simpa [Nat.sub_eq_zero_of_le h] using hq
    · have : E - s.c = (E - 1 - s.c) + 1 := by omega
      rw [this, pow_succ, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hlam _)
      rw [← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ hU.le
      have h1 := (abs_le.1 (pot_far hr hA (x := s.x) (by linarith [hs.2.1]))).2
      have h7 : lam * Umx r A f₀ = Umx r A f₀ - A.card * (dd - 2 * eps r) := by
        rw [hlamdef, rU, sub_mul, one_mul, div_mul_cancel₀ _ hUx.ne']
      have h8 := mul_nonneg hj C₀_nonneg
      have h9 := mul_nonneg hj κ_pos.le
      have h10 := mul_nonneg hj heps
      rw [h7]
      simp only [Umx, lead, C₃, δ]; linarith

lemma miss_ge (hr : 4 ≤ r) (hA : Equi r A f₀) (hU : 4 * (A.card * C₃) ≤ Umn r A f₀)
    (hU0 : 0 < Umn r A f₀) (he : 2 * eps r ≤ dd) {E : ℕ} (hE : 1 ≤ E) :
    rL r A f₀ ^ (E - 1) * (pot A f₀ 0 / Umx r A f₀) ≤ Pr (Miss r A E st₀) ∧
    ∀ s, Exit r s → rL r A f₀ ^ (E - s.c) * (Umn r A f₀ / Umx r A f₀) ≤ Pr (Miss r A E s) := by
  have hr0 : 0 < r := by linarith
  have hj : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
  have heps := eps_nonneg hr0.le
  have hC3 := C₃_pos
  have hjC := mul_nonneg hj hC3.le
  have hUU : Umn r A f₀ ≤ Umx r A f₀ := by unfold Umn Umx; nlinarith
  have hUx : 0 < Umx r A f₀ := hU0.trans_le hUU
  have hddC : dd ≤ C₃ := by
    have := C₁_nonneg; have := C₀_nonneg; have := κ_pos; unfold C₃; linarith
  have hlam : 0 ≤ rL r A f₀ := by
    rw [rL, sub_nonneg, div_le_one hU0]
    have : (A.card : ℝ) * (dd + 2 * eps r) ≤ A.card * (2 * C₃) :=
      mul_le_mul_of_nonneg_left (by linarith) hj
    linarith
  have hlam1 : rL r A f₀ ≤ 1 := by
    rw [rL, sub_le_self_iff]
    exact div_nonneg (mul_nonneg hj (by linarith [dd_pos])) hU0.le
  set lam := rL r A f₀ with hlamdef
  let δ : ℝ := -(A.card * eps r)
  let f : St → ℝ := fun s => if s.out then msG r A f₀ lam (Umx r A f₀) δ E s.c s.x
    else msF A f₀ lam (Umx r A f₀) E s.c s.x
  have main : ∀ s, InA r E s → (s = st₀ ∨ Exit r s) → f s ≤ Pr (Miss r A E s) := by
    intro s hs hs'
    obtain ⟨B, hB⟩ : ∃ B, ∀ x : Site, nm x ≤ 2 * r → |pot A f₀ x / Umx r A f₀| ≤ B := by
      let T : Finset Site := Finset.Icc (-⌈2 * r⌉) ⌈2 * r⌉ ×ˢ Finset.Icc (-⌈2 * r⌉) ⌈2 * r⌉
      refine ⟨∑ x ∈ T, |pot A f₀ x / Umx r A f₀|, fun x hx => ?_⟩
      refine Finset.single_le_sum (f := fun x => |pot A f₀ x / Umx r A f₀|) (fun _ _ => abs_nonneg _) ?_
      have h1 : |(x.1 : ℝ)| ≤ 2 * r :=
        le_trans (Real.abs_le_sqrt (by nlinarith [sq_nonneg (x.2 : ℝ)])) hx
      have h2 : |(x.2 : ℝ)| ≤ 2 * r :=
        le_trans (Real.abs_le_sqrt (by nlinarith [sq_nonneg (x.1 : ℝ)])) hx
      have h3 := Int.le_ceil (2 * r)
      have h4 : |x.1| ≤ ⌈2 * r⌉ := by exact_mod_cast h1.trans h3
      have h5 : |x.2| ≤ ⌈2 * r⌉ := by exact_mod_cast h2.trans h3
      simp only [T, Finset.mem_product, Finset.mem_Icc]
      exact ⟨abs_le.1 h4, abs_le.1 h5⟩
    have hl : Tendsto (live (nx r) (stopA A E) s) atTop (𝓝 0) :=
      squeeze_zero (fun _ => Pr_nonneg _) (fun i => live_anti (fun _ h => Or.inr h) s i)
        (live_exits (by linarith) E hs')
    have hbd : ∀ x : Site, r - 1 ≤ nm x → pot A f₀ x - A.card * pk x + A.card * al r + δ ≤ Umx r A f₀ := by
      intro x hx
      have h1 := (abs_le.1 (pot_far hr hA hx)).2
      have h4 : (A.card : ℝ) * C₁ ≤ A.card * C₃ := mul_le_mul_of_nonneg_left (by
        have := C₀_nonneg; have := κ_pos; have := dd_pos; unfold C₃; linarith) hj
      have h5 := mul_nonneg hj heps
      simp only [δ, Umx, lead]; linarith
    refine Ev_ge' (I := InA r E) (B := 1 + |B|) (inA_nx hr0.le) ?_ ?_ ?_ ?_ s hs hl
    · intro s hs hp
      have hc : ¬ E ≤ s.c := fun h => hp (Or.inr h)
      have hxA : s.x ∉ A := fun h => hp (Or.inl h)
      refine cross_sub hs.1 (fun _ => (msF_harm hc hxA).ge)
        (fun ho => (msG_harm hc hxA (out_ne hr0.le hA hs.1 ho).2).ge) ?_ ?_
      · intro y hy _
        have h1 := (abs_le.1 (pk_shell (r := 2 * r) (by linarith) hy)).2
        have h2 := eps_anti hr0 (by linarith : r ≤ 2 * r)
        have h3 := pot_exit hr hA hy
        simp only [msG, msF, hc, ite_false]
        split_ifs with h4
        · have : E - 1 - s.c = 0 := by omega
          rw [this, pow_zero, one_mul, div_le_one hUx]; exact h3.2
        · have : E - 1 - s.c = (E - 1 - (s.c + 1)) + 1 := by omega
          rw [this, pow_succ, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hlam _)
          rw [← mul_div_assoc]
          refine div_le_div_of_nonneg_right ?_ hUx.le
          rw [al_two hr0] at h1
          have h5 : (A.card : ℝ) * pk y ≤ A.card * (al r + dd + eps r) :=
            mul_le_mul_of_nonneg_left (by linarith) hj
          have h6 : A.card * (dd + 2 * eps r) ≤ (A.card * (dd + 2 * eps r) / Umn r A f₀) * pot A f₀ y := by
            rw [div_mul_eq_mul_div, le_div_iff₀ hU0]
            exact mul_le_mul_of_nonneg_left h3.1 (mul_nonneg hj (by linarith [dd_pos]))
          simp only [hlamdef, rL, δ]; linarith
      · intro y hy _
        have h1 := (abs_le.1 (pk_shell (by linarith) hy)).1
        simp only [msG, msF, hc, ite_false]
        refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hUx.le) (pow_nonneg hlam _)
        have h5 : (A.card : ℝ) * (al r - eps r) ≤ A.card * pk y :=
            mul_le_mul_of_nonneg_left (by linarith) hj
        simp only [δ]; linarith
    · intro s hs hp
      have hc : ¬ E ≤ s.c := fun h => hp (Or.inr h)
      have hp1 := pow_le_one₀ hlam hlam1 (n := E - 1 - s.c)
      have hp0 := pow_nonneg hlam (E - 1 - s.c)
      simp only [f, msF, msG, hc, ite_false]
      split_ifs with ho
      · have h1 := (div_le_one hUx).2 (hbd s.x (by linarith [hs.1.1 ho]))
        nlinarith [abs_nonneg B]
      · have h1 := (le_abs_self _).trans ((hB s.x (hs.1.2 (by simpa using ho))).trans (le_abs_self B))
        nlinarith [abs_nonneg B]
    · intro s _ hp hq
      have : E ≤ s.c := hp.resolve_left hq
      simp [f, msF, msG, this]
    · intro s hs hp hq
      have hxA : s.x ∈ A := not_not.1 hq
      have ho : s.out = false := by
        by_contra h; exact (out_ne hr0.le hA hs.1 (by simpa using h)).1 hxA
      have hc : ¬ E ≤ s.c := fun h => by have := hs.2 h; rw [ho] at this; cases this
      simp [f, ho, msF, hc, pot_zero hA hxA]
  constructor
  · refine le_trans (le_of_eq ?_) (main st₀ ⟨good_st₀ hr0.le, fun h => by simp [st₀] at h; omega⟩ (Or.inl rfl))
    have : ¬ E ≤ 0 := by omega
    simp [f, st₀, msF, this]
  · intro s hs
    refine le_trans ?_ (main s ⟨hs.good hr0.le, fun _ => hs.1⟩ (Or.inr hs))
    simp only [f, hs.1, ite_true, msG]
    have hq : Umn r A f₀ / Umx r A f₀ ≤ 1 := (div_le_one hUx).2 hUU
    split_ifs with h
    · simpa [Nat.sub_eq_zero_of_le h] using hq
    · have : E - s.c = (E - 1 - s.c) + 1 := by omega
      rw [this, pow_succ, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hlam _)
      rw [← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ hUx.le
      have h1 := (abs_le.1 (pot_far hr hA (x := s.x) (by linarith [hs.2.1]))).1
      have h7 : lam * Umn r A f₀ = Umn r A f₀ - A.card * (dd + 2 * eps r) := by
        rw [hlamdef, rL, sub_mul, one_mul, div_mul_cancel₀ _ hU0.ne']
      have h8 := mul_nonneg hj C₀_nonneg
      have h9 := mul_nonneg hj κ_pos.le
      have h10 := mul_nonneg hj heps
      have h11 := mul_nonneg hj dd_pos.le
      rw [h7]
      simp only [Umn, lead, C₃, δ]; linarith

end Equi

end PlanarShortWindows
