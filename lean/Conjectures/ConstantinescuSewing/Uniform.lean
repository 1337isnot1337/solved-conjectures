import Conjectures.ConstantinescuSewing.Grid
import Conjectures.ConstantinescuSewing.Regular

/-!
# The sewing function close to a given one

The choice of the zigzag in `exists_zigzag` with the grid of `SewingFunction.exists_grid` gives a
sewing function that is uniformly close to a given one. This contains Lemma 4 of the written proof.
-/

open Set Filter Topology Metric Complex

namespace ConstantinescuSewing

open Data

local notation "π" => Real.pi

lemma Exh.comp {E : ℤ → ℝ} (hE : Exh E) {f : ℝ → ℝ} (hf : StrictMonoOn f (Ioi 0))
    (hi : f '' Ioi 0 = Ioi 0) : Exh fun k => f (E k) := by
  have pos : ∀ x, 0 < x → 0 < f x := fun x hx => by
    have : f x ∈ f '' Ioi 0 := mem_image_of_mem _ hx
    rwa [hi] at this
  have sur : ∀ y, 0 < y → ∃ x, 0 < x ∧ f x = y := fun y hy => by
    have : y ∈ f '' Ioi 0 := by rw [hi]; exact hy
    exact this
  refine ⟨fun a b hab => hf (hE.pos a) (hE.pos b) (hE.mono hab), ?_, ?_⟩
  · rw [tendsto_order]
    refine ⟨fun b hb => Eventually.of_forall fun k => hb.trans (pos _ (hE.pos k)), fun b hb => ?_⟩
    obtain ⟨x, hx, rfl⟩ := sur b hb
    filter_upwards [hE.bot.eventually (gt_mem_nhds hx)] with k hk using hf (hE.pos k) hx hk
  · rw [Filter.tendsto_atTop]
    intro b
    obtain ⟨x, hx, e⟩ := sur (max b 1) (lt_max_of_lt_right one_pos)
    filter_upwards [hE.top.eventually_ge_atTop x] with k hk
    exact (le_max_left _ _).trans (e ▸ hf.monotoneOn hx (hE.pos k) hk)

/-- Every third point of a grid, with its neighbours as windows. -/
lemma Exh.tgt {E : ℤ → ℝ} (hE : Exh E) :
    Tgt (fun k => E (3 * k)) (fun k => E (3 * k - 1)) (fun k => E (3 * k + 1)) where
  exh := ⟨fun a b hab => hE.mono (by omega),
    hE.bot.comp (tendsto_atBot_mono' _ (by
      filter_upwards [eventually_le_atBot 0] with k hk using (by omega : 3 * k ≤ k)) tendsto_id),
    hE.top.comp (tendsto_atTop_mono' _ (by
      filter_upwards [eventually_ge_atTop 0] with k hk using (by omega : k ≤ 3 * k)) tendsto_id)⟩
  pos := fun k => hE.pos _
  left := fun k => hE.mono (by omega)
  right := fun k => hE.mono (by omega)
  sep := fun k => hE.mono (by omega)

lemma Exh.exists_mem {E : ℤ → ℝ} (hE : Exh E) {x : ℝ} (hx : 0 < x) :
    ∃ j, E j ≤ x ∧ x < E (j + 1) := by
  obtain ⟨j, h1, h2⟩ := exists_line hE hE hx le_rfl zero_le_one
  exact ⟨j, by simpa using h1, by simpa using h2⟩

lemma Vx_pos {p : ℤ → ℝ} (hp : Exh p) {x : ℝ} (hx : x ∈ Vx p) : 0 < x := by
  obtain ⟨k, hk⟩ := mem_iUnion.1 hx
  have h1 := hp.mono (by omega : 2 * k < 2 * k + 1)
  have h2 := hp.pos (2 * k)
  simp only [mem_insert_iff, mem_singleton_iff] at hk
  rcases hk with rfl | rfl | rfl | rfl <;> linarith

variable {c : ℝ} {d : Data}

/-- The vertex `q k` of the zigzag on both sides of the cut. -/
lemma sg_vertex (hd : d.Zig) (k : ℤ) :
    sg c d univ (d.u k) + 2 * π * I = sg c d univ (-1 - (d.v k + d.g k / 3)) := by
  have hv := hd.hv.pos k
  have hu := hd.hu.pos k
  have hg := hd.hg k
  rw [sg, sig_lower hu.le, sig_upper (by linarith), sub_add_cancel, sub_sub_cancel]
  congr 1
  have h1 : st d.p' d.q' univ (d.u k) = (d.u k, 0) := by
    refine st_of_notMem fun i _ hi => ?_
    have e : d.u k = d.p' (2 * (k - 1) + 1) := by simp
    rw [e] at hi
    have e1 := hd.exh_p'.mono.lt_iff_lt.1 hi.1
    have e2 := hd.exh_p'.mono.lt_iff_lt.1 hi.2
    omega
  have h2 : st d.p d.q univ (d.v k + d.g k / 3) = (d.u k, 1) := by
    rw [st_gap hd.exh_p (mem_univ k) (by rw [p_even]; linarith) (by rw [p_odd]; linarith)]
    have h3 := detour_one (a := d.p (2 * k)) (a' := d.p (2 * k + 1)) (b := d.q (2 * k))
      (b' := d.q (2 * k + 1)) (by rw [p_even, p_odd]; linarith) zero_le_one le_rfl
    simp only [p_even, p_odd, q_even, q_odd, add_sub_cancel_left] at h3 ⊢
    rw [show d.v k + d.g k / 3 = d.v k + d.g k * (1 / 3) by ring, h3]
    ext <;> simp
  rw [h1, h2]; simp [fl]

/-- The analytic part of Theorem 1. For every sewing function `α` there is a sewing function `β`
close to it that is realized by the cut strip of a zigzag. -/
theorem exists_sewing (hc : 0 ≤ c) (α : SewingFunction) {ε : ℝ → ℝ}
    (hε : ContinuousOn ε (Ioi 0)) (hp : ∀ x, 0 < x → 0 < ε x) :
    ∃ (β : SewingFunction) (g : ℂ → ℂ) (V : Set ℝ), β.start = α.start ∧
      (∀ x, 0 < x → |β x - α x| < ε x) ∧ V ⊆ Ioi 0 ∧
      (∀ m M : ℝ, 0 < m → (V ∩ Icc m M).Finite) ∧
      (∀ x, 0 < x → x ∉ V → AnalyticAt ℝ β x ∧ 0 < deriv β x) ∧
      Weld c β.start g β ∧ ∀ x, 0 < x → x ∉ V → RegLo g x := by
  obtain ⟨w, hw, hwε⟩ := α.exists_grid hε hp
  set a := α.start with ha'
  have ha : 0 ≤ a := α.start_nonneg
  set C := Real.cosh (π * a)
  have hC : 0 < 1 + C := by positivity
  -- the normalized targets
  set f₁ : ℝ → ℝ := fun x => (Real.cosh (π * x) - 1) / (1 + C) with hf₁
  set f₂ : ℝ → ℝ := fun x => (Real.cosh (π * α x) - C) / (1 + C) with hf₂
  have m1 : StrictMonoOn f₁ (Ioi 0) := fun x hx y _ hxy =>
    (div_lt_div_iff_of_pos_right hC).2 (by linarith [cosh_lt (le_of_lt hx) hxy])
  have m2 : StrictMonoOn f₂ (Ioi 0) := fun x hx y hy hxy =>
    (div_lt_div_iff_of_pos_right hC).2
      (by linarith [cosh_lt (ha.trans (α.lt hx).le) (α.strictMonoOn hx hy hxy)])
  have i1 : f₁ '' Ioi 0 = Ioi 0 := by
    refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨x, hx, rfl⟩
      have := cosh_lt le_rfl (mem_Ioi.1 hx)
      rw [mul_zero, Real.cosh_zero] at this
      exact div_pos (by linarith) hC
    · have := mul_pos hC (mem_Ioi.1 hy)
      obtain ⟨x, hx, e⟩ := exists_cosh (a := 0) (r := 1 + (1 + C) * y) (by simpa using this)
      exact ⟨x, hx, by simp only [hf₁]; rw [e]; field_simp; ring⟩
  have i2 : f₂ '' Ioi 0 = Ioi 0 := by
    refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact div_pos (by linarith [cosh_lt ha (α.lt hx)]) hC
    · have := mul_pos hC (mem_Ioi.1 hy)
      obtain ⟨z, hz, e⟩ := exists_cosh (a := a) (r := C + (1 + C) * y) (by linarith)
      have h1 : z ∈ α.toFun '' Ioi 0 := by rw [α.image_eq]; exact hz
      obtain ⟨x, hx, rfl⟩ := h1
      exact ⟨x, hx, by simp only [hf₂]; rw [e]; field_simp; ring⟩
  obtain ⟨d, hd, hdk⟩ := exists_zigzag hc (hw.comp m1 i1).tgt (hw.comp m2 i2).tgt
  obtain ⟨Φ, F, g, T, β, hX, hN, hW⟩ := exists_weld hc hd ha
  set X := bX c d univ
  have hσi : Function.Injective (sg c d univ) :=
    sig_inj hc hd.exh_p hd.exh_q hd.exh_p' hd.exh_q'
  have T1 := hN.T_one hX.X_mono
  have T2 := hN.T_neg hX.X_mono
  have hl : X 0 - X (-1) ≠ 0 := (sub_pos.2 (hX.X_mono (by norm_num))).ne'
  have hlam : lam X a = (X 0 - X (-1)) / (1 + C) := rfl
  have pair : ∀ x, 0 < x → sg c d univ (T (-Real.cosh (π * β x))) =
      sg c d univ (T (Real.cosh (π * x))) + 2 * π * I := fun x hx => by
    rw [← hN.upper ha _ (hW.val x hx), hW.glue x hx, hN.lower x hx]
  -- the points that correspond to the vertices
  have vx : ∀ k, ∃ x, 0 < x ∧ T (Real.cosh (π * x)) = d.u k ∧
      w (3 * k - 1) < x ∧ x < w (3 * k + 1) ∧
      α (w (3 * k - 1)) < β x ∧ β x < α (w (3 * k + 1)) := by
    intro k
    obtain ⟨r, hr⟩ := hN.T_surj (d.u k)
    have hr1 : 1 < r := hN.T_mono.lt_iff_lt.1 (by rw [T1, hr]; exact hd.hu.pos k)
    obtain ⟨x, hx, e⟩ := exists_cosh (a := 0) (by simpa using hr1)
    have e1 : T (Real.cosh (π * x)) = d.u k := by rw [e, hr]
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hdk k
    have n1 : N X (d.u k) = f₁ x := by
      rw [N, ← e1, hN.T_eq, hlam]; simp only [hf₁]; field_simp; ring
    rw [n1] at a1 a2
    have e2 : T (-Real.cosh (π * β x)) = -1 - (d.v k + d.g k / 3) :=
      hσi (by rw [pair x hx, e1, sg_vertex hd])
    have n2 : N (rf X) (d.v k + d.g k / 3) = (Real.cosh (π * β x) - C) / (1 + C) := by
      have h1 := hN.T_eq (-Real.cosh (π * β x))
      have h2 := hN.T_eq (-C)
      rw [T2] at h2
      rw [e2] at h1
      have h3 : X 0 - X (-1) = (1 + C) * lam X a := by rw [h2]; ring
      have h4 : lam X a ≠ 0 := (lam_pos hX.X_mono a).ne'
      rw [N, rf, rf, rf, h1, show (-1 : ℝ) - 0 = -1 by ring, show (-1 : ℝ) - -1 = 0 by ring,
        show -X (-1) - -X 0 = X 0 - X (-1) by ring, h3, h2]
      field_simp; ring
    obtain ⟨x', hx', e3⟩ : β x ∈ α.toFun '' Ioi 0 := by rw [α.image_eq]; exact hW.val x hx
    have n3 : (Real.cosh (π * β x) - C) / (1 + C) = f₂ x' := by simp only [hf₂]; rw [← e3]
    rw [n2, n3] at a3 a4
    have b1 := (m2.lt_iff_lt (hw.pos _) hx').1 a3
    have b2 := (m2.lt_iff_lt hx' (hw.pos _)).1 a4
    refine ⟨x, hx, e1, (m1.lt_iff_lt (hw.pos _) hx).1 a1, (m1.lt_iff_lt hx (hw.pos _)).1 a2, ?_, ?_⟩
    · rw [← e3]; exact α.strictMonoOn (hw.pos _) hx' b1
    · rw [← e3]; exact α.strictMonoOn hx' (hw.pos _) b2
  choose x x0 xT x1 x2 x3 x4 using vx
  have hmono : StrictMonoOn β (Ioi 0) := by
    refine hW.strictMonoOn (x0 0) (x₂ := x 1) ?_ ?_
    · exact (x2 0).trans ((hw.mono (by norm_num)).trans (x1 1))
    · exact (x4 0).trans ((α.strictMonoOn (hw.pos _) (hw.pos _) (hw.mono (by norm_num))).trans
        (x3 1))
  set B : SewingFunction :=
    { toFun := β
      start := a
      start_nonneg := ha
      strictMonoOn := hmono
      continuousOn := fun x hx => (hW.continuousAt hx).continuousWithinAt
      image_eq := Subset.antisymm (image_subset_iff.2 fun x hx => hW.val x hx)
        fun y hy => hW.surj y hy }
  -- Lemma 4
  have close : ∀ t, 0 < t → |β t - α t| < ε t := by
    intro t ht
    obtain ⟨k, hk1, hk2⟩ : ∃ k, x k ≤ t ∧ t ≤ x (k + 1) := by
      obtain ⟨j, hj1, hj2⟩ := hw.exists_mem ht
      obtain ⟨k, hk, hk'⟩ : ∃ k, 3 * k ≤ j ∧ j ≤ 3 * k + 2 := ⟨j / 3, by omega, by omega⟩
      have l1 : w (3 * k) ≤ t := (hw.mono.monotone hk).trans hj1
      have l2 : t < w (3 * k + 3) := hj2.trans_le (hw.mono.monotone (by omega))
      rcases le_total (x k) t with h1 | h1
      · rcases le_total t (x (k + 1)) with h2 | h2
        · exact ⟨k, h1, h2⟩
        · refine ⟨k + 1, h2, l2.le.trans ((hw.mono.monotone (by omega)).trans (x1 _).le)⟩
      · refine ⟨k - 1, ?_, by rw [sub_add_cancel]; exact h1⟩
        exact (x2 _).le.trans ((hw.mono.monotone (by omega)).trans l1)
    have h1 := hwε (3 * k - 1) t ⟨(x1 k).le.trans hk1,
      hk2.trans ((x2 (k + 1)).le.trans (hw.mono.monotone (by omega)))⟩
    have h2 : α (w (3 * (k + 1) + 1)) = α (w (3 * k - 1 + 5)) := by congr 2; ring
    have b1 := hmono.monotoneOn (x0 k) ht hk1
    have b2 := hmono.monotoneOn ht (x0 _) hk2
    have b3 := α.strictMonoOn.monotoneOn (hw.pos _) ht ((x1 k).le.trans hk1)
    have b4 := α.strictMonoOn.monotoneOn ht (hw.pos _) (hk2.trans (x2 (k + 1)).le)
    have b5 := x3 k
    have b6 := x4 (k + 1)
    rw [abs_lt]; constructor <;> linarith
  -- the exceptional points
  set V : Set ℝ := {x | 0 < x ∧ (T (Real.cosh (π * x)) ∈ Ex d.p d.p' ∨
    T (-Real.cosh (π * β x)) ∈ Ex d.p d.p')}
  have reg : ∀ x, 0 < x → x ∉ V → RegLo g x := fun x hx hV =>
    hN.reg_lower hX hx fun h => hV ⟨hx, Or.inl h⟩
  refine ⟨B, g, V, rfl, close, fun x hx => hx.1, ?_, fun x hx hV => ?_, hW, reg⟩
  · intro m M hm
    have t1 : ∀ x, 0 < x → 0 < T (Real.cosh (π * x)) := fun x hx => by
      rw [← T1]; refine hN.T_mono ?_
      simpa using cosh_lt le_rfl hx
    have t2 : ∀ x, 0 < x → T (-Real.cosh (π * β x)) < -1 := fun x hx => by
      rw [← T2]; exact hN.T_mono (neg_lt_neg (cosh_lt ha (hW.val x hx)))
    have s1 : StrictMonoOn (fun x => T (Real.cosh (π * x))) (Ioi 0) := fun x hx y _ hxy =>
      hN.T_mono (cosh_lt (le_of_lt hx) hxy)
    have s2 : StrictMonoOn (fun x => -1 - T (-Real.cosh (π * β x))) (Ioi 0) := fun x hx y hy hxy =>
      sub_lt_sub_left (hN.T_mono (neg_lt_neg
        (cosh_lt (ha.trans (hW.val x hx).le) (hmono hx hy hxy)))) _
    have fin : ∀ (s : ℝ → ℝ) (p : ℤ → ℝ), Exh p → StrictMonoOn s (Ioi 0) → 0 < s m →
        {x | 0 < x ∧ x ∈ Icc m M ∧ s x ∈ Vx p}.Finite := by
      intro s p hp hs h0
      refine Finite.of_finite_image ((Vx_finite hp (M := s M) h0).subset ?_)
        (hs.injOn.mono fun x hx => hx.1)
      rintro _ ⟨x, ⟨h1, h2, h3⟩, rfl⟩
      exact ⟨h3, hs.monotoneOn hm h1 h2.1, hs.monotoneOn h1 (h1.trans_le h2.2) h2.2⟩
    refine ((fin _ _ hd.exh_p' s1 (t1 m hm)).union (fin _ _ hd.exh_p s2
      (by linarith [t2 m hm]))).subset ?_
    rintro x ⟨⟨hx, h1 | h1⟩, h2⟩
    · have h3 := t1 x hx
      simp only [Ex, mem_union, mem_insert_iff, mem_singleton_iff, mem_image] at h1
      rcases h1 with (h1 | h1) | h1 | ⟨y, hy, h1⟩
      · exact absurd h1 h3.ne'
      · linarith
      · exact Or.inl ⟨hx, h2, h1⟩
      · have := Vx_pos hd.exh_p hy; linarith
    · have h3 := t2 x hx
      simp only [Ex, mem_union, mem_insert_iff, mem_singleton_iff, mem_image] at h1
      rcases h1 with (h1 | h1) | h1 | ⟨y, hy, h1⟩
      · linarith
      · exact absurd h1 h3.ne
      · have := Vx_pos hd.exh_p' h1; linarith
      · refine Or.inr ⟨hx, h2, ?_⟩
        simp only [← h1, sub_sub_cancel]; exact hy
  · exact hW.analytic hmono hx (reg x hx hV)
      (hN.reg_upper hX ha (hW.val x hx) fun h => hV ⟨hx, Or.inr h⟩)

end ConstantinescuSewing
