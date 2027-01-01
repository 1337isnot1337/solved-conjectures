import Conjectures.ConstantinescuSewing.Zigzag

/-!
# Normalized boundary values

For the boundary values `X` of a conformal map onto the upper half-plane, `N X` is the boundary map
of the lower side, normalized to be `0` at the parameter `0` and `-1` at the parameter `-1`. For the
upper side we use `N (rf X)`. We prove the continuity of the normalized values in the harmonic
measures, which is Lemma 3 of the written proof, and the choice of the vertices with prescribed
normalized values.
-/

open Set Filter Topology

namespace ConstantinescuSewing

/-- Normalized boundary values of the lower side. -/
noncomputable def N (X : ℝ → ℝ) (s : ℝ) : ℝ := (X s - X 0) / (X 0 - X (-1))

/-- Reflection, which interchanges the two sides. -/
def rf (X : ℝ → ℝ) (t : ℝ) : ℝ := -X (-1 - t)

/-- The normalized value in terms of the harmonic measures. -/
noncomputable def nn (a b e : ℝ) : ℝ := (Real.tan a - Real.tan b) / (Real.tan b - Real.tan e)

lemma N_eq (X : ℝ → ℝ) (s : ℝ) : N X s = nn (ang X s) (ang X 0) (ang X (-1)) := by
  simp [N, nn, ang, Real.tan_arctan]

lemma ang_rf (X : ℝ → ℝ) (t : ℝ) : ang (rf X) t = -ang X (-1 - t) := by
  simp [ang, rf, Real.arctan_neg]

lemma rf_mono {X : ℝ → ℝ} (h : StrictMono X) : StrictMono (rf X) := fun _ _ hab =>
  neg_lt_neg (h (by linarith))

lemma rf_surj {X : ℝ → ℝ} (h : Function.Surjective X) : Function.Surjective (rf X) := by
  intro y
  obtain ⟨t, ht⟩ := h (-y)
  exact ⟨-1 - t, by simp [rf, ht]⟩

lemma N_mono {X : ℝ → ℝ} (h : StrictMono X) : StrictMono (N X) := by
  intro a b hab
  have h1 : 0 < X 0 - X (-1) := sub_pos.2 (h (by norm_num))
  have := h hab
  exact (div_lt_div_iff_of_pos_right h1).2 (by linarith)

@[simp] lemma N_zero (X : ℝ → ℝ) : N X 0 = 0 := by simp [N]

lemma N_surj {X : ℝ → ℝ} (h : StrictMono X) (hs : Function.Surjective X) (y : ℝ) :
    ∃ s, N X s = y := by
  have h1 : 0 < X 0 - X (-1) := sub_pos.2 (h (by norm_num))
  obtain ⟨s, hs⟩ := hs (X 0 + y * (X 0 - X (-1)))
  exact ⟨s, by rw [N, hs, add_sub_cancel_left, mul_div_cancel_right₀ _ h1.ne']⟩

/-- **Lemma 3** of the written proof, in the form of a tolerance. -/
lemma exists_tol {X : ℝ → ℝ} (h : StrictMono X) {s L R : ℝ} (hs : N X s ∈ Ioo L R) :
    ∃ ε > 0, ∀ a b e, |a - ang X s| ≤ ε → |b - ang X 0| ≤ ε → |e - ang X (-1)| ≤ ε →
      nn a b e ∈ Ioo L R := by
  have h1 : 0 < X 0 - X (-1) := sub_pos.2 (h (by norm_num))
  have ct : ∀ t, ContinuousAt Real.tan (ang X t) := fun t =>
    Real.continuousAt_tan.2 (Real.cos_arctan_pos (X t)).ne'
  have hc : ContinuousAt (fun x : ℝ × ℝ × ℝ => nn x.1 x.2.1 x.2.2)
      (ang X s, ang X 0, ang X (-1)) := by
    have c1 : ContinuousAt (fun x : ℝ × ℝ × ℝ => Real.tan x.1) (ang X s, ang X 0, ang X (-1)) :=
      ContinuousAt.comp (g := Real.tan) (f := fun x : ℝ × ℝ × ℝ => x.1) (ct s) (by fun_prop)
    have c2 : ContinuousAt (fun x : ℝ × ℝ × ℝ => Real.tan x.2.1) (ang X s, ang X 0, ang X (-1)) :=
      ContinuousAt.comp (g := Real.tan) (f := fun x : ℝ × ℝ × ℝ => x.2.1) (ct 0) (by fun_prop)
    have c3 : ContinuousAt (fun x : ℝ × ℝ × ℝ => Real.tan x.2.2) (ang X s, ang X 0, ang X (-1)) :=
      ContinuousAt.comp (g := Real.tan) (f := fun x : ℝ × ℝ × ℝ => x.2.2) (ct (-1)) (by fun_prop)
    refine (c1.sub c2).div₀ (c2.sub c3) ?_
    simpa [ang, Real.tan_arctan] using h1.ne'
  have h2 := hc.eventually_mem (isOpen_Ioo.mem_nhds (by rw [← N_eq]; exact hs))
  obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff_ball.1 h2
  refine ⟨ε / 2, half_pos hε, fun a b e ha hb he => h3 (a, b, e) ?_⟩
  simp only [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, max_lt_iff]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Targets `ξ k` with disjoint windows `(l k, r k)`. -/
structure Tgt (ξ l r : ℤ → ℝ) : Prop where
  exh : Exh ξ
  pos : ∀ k, 0 < l k
  left : ∀ k, l k < ξ k
  right : ∀ k, ξ k < r k
  sep : ∀ k, r k < l (k + 1)

variable {ξ l r : ℤ → ℝ}

lemma Tgt.mono_l (h : Tgt ξ l r) (k : ℤ) : ξ k < l (k + 1) := (h.right k).trans (h.sep k)
lemma Tgt.mono_r (h : Tgt ξ l r) (k : ℤ) : r k < ξ (k + 1) := (h.sep k).trans (h.left _)

/-- Points whose normalized values lie in the windows exhaust the side. -/
lemma Tgt.exh_of_window (hT : Tgt ξ l r) {X : ℝ → ℝ} (h : StrictMono X) {a : ℤ → ℝ}
    (hw : ∀ k, N X (a k) ∈ Ioo (l k) (r k)) : Exh a := by
  have hN := N_mono h
  refine ⟨strictMono_int_of_lt_succ fun k => hN.lt_iff_lt.1
    (((hw k).2.trans (hT.sep k)).trans (hw (k + 1)).1), ?_, ?_⟩
  · rw [tendsto_order]
    constructor
    · intro b hb
      refine Eventually.of_forall fun k => hb.trans (hN.lt_iff_lt.1 ?_)
      rw [N_zero]; exact (hT.pos k).trans (hw k).1
    · intro b hb
      have h1 : 0 < N X b := by rw [← N_zero X]; exact hN hb
      have h2 := (hT.exh.shift).bot.eventually (gt_mem_nhds h1)
      filter_upwards [h2] with k hk
      exact hN.lt_iff_lt.1 (((hw k).2.trans (hT.mono_r k)).trans hk)
  · rw [Filter.tendsto_atTop]
    intro b
    have h2 := (hT.exh.top.comp (tendsto_atTop_add_const_right _ (-1) tendsto_id)).eventually_ge_atTop
      (N X b)
    filter_upwards [h2] with k hk
    have h3 := hT.mono_l (k + -1)
    rw [neg_add_cancel_right] at h3
    exact (hN.lt_iff_lt.1 ((hk.trans_lt h3).trans (hw k).1)).le

open Classical in
lemma Tgt.choose_points (hT : Tgt ξ l r) {X : ℝ → ℝ} (h : StrictMono X) (hs : Function.Surjective X)
    {A : Set ℤ} {a : ℤ → ℝ} (hw : ∀ k ∈ A, N X (a k) ∈ Ioo (l k) (r k)) :
    ∃ a' : ℤ → ℝ, (∀ k ∈ A, a' k = a k) ∧ ∀ k, N X (a' k) ∈ Ioo (l k) (r k) := by
  choose y hy using N_surj h hs
  refine ⟨fun k => if k ∈ A then a k else y (ξ k), fun k hk => ite_eq_left hk, fun k => ?_⟩
  by_cases hk : k ∈ A
  · simp only [ite_eq_left hk]; exact hw k hk
  · simp only [ite_eq_right hk, hy]; exact ⟨hT.left k, hT.right k⟩

variable {η l' r' : ℤ → ℝ} {c : ℝ}

open Classical in
/-- The vertices outside a finite set can be chosen such that all normalized values lie in the
windows. -/
lemma rechoose (hc : 0 ≤ c) (hT : Tgt ξ l r) (hT' : Tgt η l' r') {d : Data} (hd : d.Zig)
    {J A : Set ℤ} (hJ : ∀ k ∈ J, k ∈ A ∧ k + 1 ∈ A)
    (hu : ∀ k ∈ A, N (d.bX c J) (d.u k) ∈ Ioo (l k) (r k))
    (hv : ∀ k ∈ A, N (rf (d.bX c J)) (d.v k) ∈ Ioo (l' k) (r' k)) :
    ∃ d' : Data, d'.Zig ∧ (∀ k ∈ A, d'.u k = d.u k ∧ d'.v k = d.v k) ∧ (∀ k ∈ J, d'.g k = d.g k) ∧
      (∀ k, N (d.bX c J) (d'.u k) ∈ Ioo (l k) (r k)) ∧
      ∀ k, N (rf (d.bX c J)) (d'.v k) ∈ Ioo (l' k) (r' k) := by
  have hm := Data.bX_mono (J := J) hc hd
  have hs := Data.bX_surj (J := J) hc hd
  obtain ⟨u, u1, u2⟩ := hT.choose_points hm hs hu
  obtain ⟨v, v1, v2⟩ := hT'.choose_points (rf_mono hm) (rf_surj hs) hv
  have eu := hT.exh_of_window hm u2
  have ev := hT'.exh_of_window (rf_mono hm) v2
  have du : ∀ k, 0 < u (k + 1) - u k := fun k => sub_pos.2 (eu.mono (by omega))
  have dv : ∀ k, 0 < v (k + 1) - v k := fun k => sub_pos.2 (ev.mono (by omega))
  refine ⟨⟨u, v, fun k => if k ∈ J then d.g k else min (u (k + 1) - u k) (v (k + 1) - v k) / 2⟩,
    ⟨eu, ev, fun k => ?_, fun k => ?_, fun k => ?_⟩, fun k hk => ⟨u1 k hk, v1 k hk⟩,
    fun k hk => ite_eq_left hk, u2, v2⟩
  · by_cases hk : k ∈ J
    · simp only [ite_eq_left hk]; exact hd.hg k
    · simp only [ite_eq_right hk]; exact half_pos (lt_min (du k) (dv k))
  · by_cases hk : k ∈ J
    · simp only [ite_eq_left hk, u1 k (hJ k hk).1, u1 _ (hJ k hk).2]; exact hd.hug k
    · simp only [ite_eq_right hk]
      linarith [min_le_left (u (k + 1) - u k) (v (k + 1) - v k), du k]
  · by_cases hk : k ∈ J
    · simp only [ite_eq_left hk, v1 k (hJ k hk).1, v1 _ (hJ k hk).2]; exact hd.hvg k
    · simp only [ite_eq_right hk]
      linarith [min_le_right (u (k + 1) - u k) (v (k + 1) - v k), dv k]

lemma exh_exp : Exh fun k : ℤ => Real.exp k :=
  ⟨fun _ _ h => Real.exp_lt_exp.2 (by exact_mod_cast h),
    Real.tendsto_exp_atBot.comp (tendsto_intCast_atBot_iff.2 tendsto_id),
    Real.tendsto_exp_atTop.comp tendsto_intCast_atTop_atTop⟩

lemma exists_zig : ∃ d : Data, d.Zig := by
  have h : ∀ k : ℤ, Real.exp k < Real.exp ((k + 1 : ℤ) : ℝ) := fun k => exh_exp.mono (by omega)
  refine ⟨⟨fun k => Real.exp k, fun k => Real.exp k,
    fun k => (Real.exp ((k + 1 : ℤ) : ℝ) - Real.exp k) / 2⟩, exh_exp, exh_exp,
    fun k => half_pos (sub_pos.2 (h k)), fun k => ?_, fun k => ?_⟩ <;>
  · have := h k
    simp only; linarith

lemma sub_arctan_mono {x y : ℝ} (h : x ≤ y) : Real.arctan y - Real.arctan x ≤ y - x := by
  have h1 : Monotone fun x => x - Real.arctan x := by
    refine monotone_of_deriv_nonneg (differentiable_id.sub Real.differentiable_arctan) fun x => ?_
    have h2 := (hasDerivAt_id x).sub (Real.hasDerivAt_arctan x)
    have h3 : (1 : ℝ) / (1 + x ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith [sq_nonneg x]
    change 0 ≤ deriv (id - Real.arctan) x
    rw [h2.deriv]; linarith
  have := h1 h
  simp only at this; linarith

/-- The argument at the end of Section 4 of the written proof that the vertices tend to the ends. -/
lemma Tgt.exh_limit (hT : Tgt ξ l r) {X : ℕ → ℝ → ℝ} (hm : ∀ n, StrictMono (X n)) {M w : ℝ}
    (hw : 0 < w) (h0 : ∀ n, |X n 0| ≤ M) (h1 : ∀ n, |X n (-1)| ≤ M)
    (h2 : ∀ n, w ≤ X n 0 - X n (-1)) {a : ℤ → ℝ} (ha : StrictMono a) (hp : ∀ k, 0 < a k)
    (e1 : ∀ n : ℕ, l (n + 1) < N (X n) (a (n + 1)))
    (e2 : ∀ n : ℕ, N (X n) (a (-n - 1)) < r (-n - 1))
    (top : ∀ t, (∀ k, a k ≤ t) → ∃ Y, ∀ n, X n t ≤ Y)
    (bot : ∀ t, 0 < t → (∀ k, t ≤ a k) → ∃ δ > 0, ∀ n, δ ≤ X n t - X n 0) : Exh a := by
  have hM : ∀ n, X n 0 - X n (-1) ≤ 2 * M := fun n => by
    have := abs_le.1 (h0 n); have := abs_le.1 (h1 n); linarith
  have hW : ∀ n, 0 < X n 0 - X n (-1) := fun n => hw.trans_le (h2 n)
  have hM0 : 0 < M := by linarith [hM 0, hW 0]
  refine ⟨ha, ?_, ?_⟩
  · rw [tendsto_order]
    refine ⟨fun b hb => Eventually.of_forall fun k => hb.trans (hp k), fun b hb => ?_⟩
    have : ∃ k, a k < b := by
      by_contra hcon
      push Not at hcon
      obtain ⟨δ, hδ, h3⟩ := bot b hb hcon
      have h4 : Tendsto (fun n : ℕ => ξ (-n)) atTop (𝓝 0) :=
        hT.exh.bot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
      obtain ⟨n, hn⟩ := (h4.eventually (gt_mem_nhds (by positivity : 0 < δ / (2 * M)))).exists
      have h5 := hT.mono_r (-n - 1)
      rw [sub_add_cancel] at h5
      have h6 : δ / (2 * M) ≤ N (X n) (a (-n - 1)) := by
        have h7 := (hm n).monotone (hcon (-n - 1))
        rw [N]
        calc δ / (2 * M) ≤ δ / (X n 0 - X n (-1)) := by gcongr; exacts [hW n, hM n]
          _ ≤ _ := by
            have := h3 n
            have := hW n
            gcongr; linarith
      linarith [e2 n]
    obtain ⟨k, hk⟩ := this
    filter_upwards [eventually_le_atBot k] with j hj using (ha.monotone hj).trans_lt hk
  · rw [Filter.tendsto_atTop]
    intro b
    have : ∃ k, b ≤ a k := by
      by_contra hcon
      push Not at hcon
      obtain ⟨Y, hY⟩ := top b fun k => (hcon k).le
      have h4 : Tendsto (fun n : ℕ => ξ n) atTop atTop := hT.exh.top.comp tendsto_natCast_atTop_atTop
      obtain ⟨n, hn⟩ := (h4.eventually_ge_atTop ((|Y| + M) / w)).exists
      have h5 := hT.mono_l n
      have h6 : N (X n) (a (n + 1)) ≤ (|Y| + M) / w := by
        have h7 := (hm n).monotone (hcon (n + 1)).le
        have h8 := hY n
        have h9 := abs_le.1 (h0 n)
        have h10 := le_abs_self Y
        rw [N]
        calc _ ≤ (|Y| + M) / (X n 0 - X n (-1)) := by
              have := hW n
              gcongr; linarith
          _ ≤ _ := by gcongr; exact h2 n
      linarith [e1 n]
    obtain ⟨k, hk⟩ := this
    filter_upwards [eventually_ge_atTop k] with j hj using hk.trans (ha.monotone hj)

lemma exists_dep_seq {α : Type*} (P : ℕ → α → Prop) (R : ℕ → α → α → Prop) (h0 : ∃ a, P 0 a)
    (h : ∀ n a, P n a → ∃ b, P (n + 1) b ∧ R n a b) :
    ∃ f : ℕ → α, ∀ n, P n (f n) ∧ R n (f n) (f (n + 1)) := by
  choose! F hF using h
  obtain ⟨a, ha⟩ := h0
  let f : ℕ → α := fun n => Nat.rec a (fun n x => F n x) n
  have hP : ∀ n, P n (f n) := fun n => by
    induction n with
    | zero => exact ha
    | succ n ih => exact (hF n _ ih).1
  exact ⟨f, fun n => ⟨hP n, (hF n _ (hP n)).2⟩⟩

end ConstantinescuSewing
