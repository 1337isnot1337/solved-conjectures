import Conjectures.AugmentedChowSimplexMinimum.LocalVertex
import Conjectures.AugmentedChowSimplexMinimum.Lifting
import Conjectures.AugmentedChowSimplexMinimum.Pyramid

/-!
# Theorem A

The comparison of the numbers `⟨g_m^k w, Φ_P⟩` of a polytope with those of the pyramid over a vertex figure and with
those of the simplex. The only hypothesis is Karu's relative hard Lefschetz theorem, `KaruRHL`.
-/

namespace AugmentedChowSimplexMinimum

open Polynomial Finset Module W

set_option linter.unusedSectionVars false

lemma Hom_cdIndex {N : ℕ} (P : Polytope N) : Hom P.dim (cdIndex P) :=
  (Hom_cdx (isEulerian_face P) (face_bot_lt_top P)).cast (by rw [frank_top, frank_bot]; rfl)

lemma toricG_cdIndex {N : ℕ} (P : Polytope N) : toricG (frank P) ⊥ ⊤ = ev gam (cdIndex P) :=
  (toricG_eq_gam (isEulerian_face P) _ _ (face_bot_lt_top P)).1

/-- The defining property of `g_m^k`. -/
theorem pair_gpoly_cdIndex {N : ℕ} (Q : Polytope N) {k : ℕ} (hk : Q.dim = k) (m : ℕ) :
    pair (gpoly k m) (cdIndex Q) = (toricG (frank Q) ⊥ ⊤).coeff m := by
  rw [pair_gpoly m ((Hom_cdIndex Q).cast hk), toricG_cdIndex]

lemma exists_atom {N : ℕ} (P : Polytope N) : ∃ V : Face P, frank P V = 1 := by
  have hE := isEulerian_face P
  obtain ⟨V, h1, _⟩ := exists_cover (face_bot_lt_top P)
  exact ⟨V, by rw [hE.cov _ _ h1, frank_bot]⟩

/-- The interval above a vertex is the face lattice of a polytope, the vertex figure. -/
lemma cdx_vertex {N : ℕ} (P : Polytope N) {V : Face P} (hV : frank P V = 1) {M : ℕ} (Q : Polytope M)
    (e : Face Q ≃o Set.Icc V (⊤ : Face P)) : cdx (frank P) V ⊤ = cdIndex Q ∧ Q.dim + 1 = P.dim := by
  have hE := isEulerian_face P
  have hVt : V ≤ ⊤ := le_top
  let f : Face Q ↪o Face P := e.toOrderEmbedding.trans (OrderEmbedding.subtype _)
  have hf : ∀ (a b : Face Q) (c : Face P), f a ≤ c → c ≤ f b → c ∈ Set.range f := fun a b c h1 _ =>
    ⟨e.symm ⟨c, (e a).2.1.trans h1, le_top⟩, by
      change (e (e.symm _)).1 = c; rw [e.apply_symm_apply]⟩
  have h1 : f ⊥ = V := by
    have : e ⊥ ≤ ⟨V, le_rfl, hVt⟩ := by rw [← e.le_symm_apply]; exact bot_le
    exact le_antisymm this (e ⊥).2.1
  have h2 : f ⊤ = ⊤ := by
    have : (⟨⊤, hVt, le_rfl⟩ : Set.Icc V (⊤ : Face P)) ≤ e ⊤ := by rw [← e.symm_apply_le]; exact le_top
    exact le_antisymm le_top this
  have h3 : ∀ F, 1 ≤ frank P (f F) := fun F => hV ▸ hE.mono.monotone (e F).2.1
  have h4 : IsEulerian fun F => frank P (f F) - 1 := IsEulerian.of_embed f (k := 1)
    (fun F => by have := h3 F; omega) hf hE
  have h5 : ∀ F, frank P (f F) = frank Q F + 1 := fun F => by
    have := rank_unique h4 (isEulerian_face Q) (by simp [h1, hV]) F
    have := h3 F
    omega
  constructor
  · rw [← h1, ← h2, cdIndex]
    exact cdx_embed f h5 (fun a b c h6 h7 => hf a b c h6.le h7.le) ⊥ ⊤
  · have := h5 ⊤
    rw [h2, frank_top, frank_top] at this; omega

/-- **Existence of vertex figures.** -/
theorem exists_vertexFigure {N : ℕ} (P : Polytope N) {V : Face P} (hVt : V < ⊤) :
    ∃ (M : ℕ) (Q : Polytope M), Nonempty (Face Q ≃o Set.Icc V (⊤ : Face P)) := by
  obtain ⟨M, Q, f, h1, _⟩ := exists_quotient P hVt
  refine ⟨M, Q, ⟨RelIso.ofSurjective (OrderEmbedding.ofMapLEIff (fun F => ⟨f F, (h1 _).1 ⟨F, rfl⟩⟩)
    fun _ _ => f.le_iff_le) ?_⟩⟩
  rintro ⟨F, hF⟩
  obtain ⟨G, rfl⟩ := (h1 F).2 hF
  exact ⟨G, rfl⟩

lemma cdx_lower {N : ℕ} (P : Polytope N) {x : Face P} (hx : ⊥ < x) {V : Face P} (hV : frank P V = 1) (hVx : V < x) :
    ∃ (M : ℕ) (Q : Polytope M) (V' : Face Q), frank Q V' = 1 ∧ V' < ⊤ ∧ Q.dim + 1 = frank P x ∧
      Dcl (frank P) V x = Dcl (frank Q) V' ⊤ := by
  obtain ⟨M, Q, f, h1, h2, h3, h4⟩ := exists_quotient P hx
  simp only [frank_bot, add_zero] at h4
  obtain ⟨V', rfl⟩ := (h1 V).2 ⟨bot_le, hVx.le⟩
  have h5 : V' < ⊤ := by rw [← f.lt_iff_lt, h3]; exact hVx
  refine ⟨M, Q, V', by rw [← h4, hV], h5, by rw [← frank_top, ← h4, h3], ?_⟩
  have hc : ∀ a b : Face Q, cdx (frank P) (f a) (f b) = cdx (frank Q) a b := fun a b =>
    cdx_embed f (k := 0) h4 (fun a b c h6 h7 => (h1 c).2 ⟨bot_le, h7.le.trans ((h1 _).1 ⟨b, rfl⟩).2⟩) a b
  have hi : Ico (f V') (f ⊤) = (Ico V' ⊤).map f.toEmbedding := by
    ext F
    simp only [mem_Ico, mem_map]
    constructor
    · rintro ⟨h6, h7⟩
      obtain ⟨G, rfl⟩ := (h1 F).2 ⟨bot_le, h3 ▸ h7.le⟩
      exact ⟨G, ⟨f.le_iff_le.1 h6, f.lt_iff_lt.1 h7⟩, rfl⟩
    · rintro ⟨G, ⟨h6, h7⟩, rfl⟩
      exact ⟨f.le_iff_le.2 h6, f.lt_iff_lt.2 h7⟩
  rw [Dcl_lt _ hVx, Dcl_lt _ h5, ← h3, hi, sum_map, ← h2, hc]
  congr 1
  refine sum_congr rfl fun F _ => ?_
  change cdx (frank P) (f ⊥) (f F) * alp (frank P (f ⊤) - frank P (f F)) = _
  rw [hc, h4, h4]

section main

variable (hK : KaruRHL)
include hK

/-- Lemma 6 for the class `D` of a face, second part. -/
lemma NN_Dcl {n : ℕ} (ih : ∀ m < n, ∀ (N : ℕ) (Q : Polytope N), Q.dim = m → PNN (ev gam (cdIndex Q)))
    {N : ℕ} (P : Polytope N) (hP : P.dim ≤ n) {V : Face P} (hV : frank P V = 1) {x : Face P} (hx : V < x)
    {v : W} (hv : BeginsD v) (hd : v.deg ≤ frank P x - 1) : PNN (NN v (Dcl (frank P) V x)) := by
  have hE := isEulerian_face P
  obtain ⟨M, Q, V', h1, h2, h3, h4⟩ := cdx_lower P ((bot_lt_atom hE (frank_bot P) hV).trans hx) hV hx
  have h5 : frank P x ≤ P.dim + 1 := frank_top P ▸ hE.mono.monotone le_top
  have h6 : 1 ≤ v.deg := by
    cases v with
    | one => exact hv.elim
    | c v => simp
    | d v => simp
  rw [h4]
  exact NN_Dcl_top Q h1 h2 hv (k := Q.dim - v.deg) (by omega) fun N Q' hQ' => ih _ (by omega) N Q' hQ'

/-- The polynomials `N_w` of the difference between a polytope and the pyramid over a vertex figure,
under the induction hypothesis. -/
lemma NN_diff {n : ℕ} (ih : ∀ m < n, ∀ (N : ℕ) (Q : Polytope N), Q.dim = m → ∀ w, PNN (NN w (cdIndex Q)))
    {N : ℕ} (P : Polytope N) (hP : P.dim ≤ n) {V : Face P} (hV : frank P V = 1) (hVt : V < ⊤) (w : W) :
    PNN (NN w (cdIndex P - pyrCD (cdx (frank P) V ⊤))) := by
  have hE := isEulerian_face P
  have hl := nab_vertex hK P hV
  have hN : ∀ z, V < z → z < ⊤ → ∀ w, PNN (NN w (cdx (frank P) z ⊤)) := by
    intro z h1 h2 w
    obtain ⟨M, Q, h3, h4⟩ := cdx_quotient P h2
    have := hE.mono h1
    rw [frank_top] at h4
    rw [h3]; exact ih Q.dim (by omega) M Q rfl w
  have hHom : Hom P.dim (cdIndex P - pyrCD (cdx (frank P) V ⊤)) := by
    refine (Hom_cdIndex P).sub ((Hom_cdx hE hVt).pyr.cast ?_)
    have := hE.mono hVt
    rw [frank_top] at this ⊢; omega
  refine NN_reduction hHom ?_ (fun v hv => ?_) w
  · exact first_one hE (frank_bot P) hV hl hVt fun z h1 h2 => by
      have := hN z h1 h2 W.one
      rwa [NN_one] at this
  · exact first_d hE (frank_bot P) hV hl (fun x hx v hv hd => NN_Dcl hK
      (fun m hm N Q hQ => by have := ih m hm N Q hQ W.one; rwa [NN_one] at this) P hP hV hx hv hd) hVt hN hv

/-- **Nonnegativity** of all numbers `⟨g_m^k w, Φ_P⟩`. -/
theorem NN_cdIndex {N : ℕ} (P : Polytope N) (w : W) : PNN (NN w (cdIndex P)) := by
  suffices h : ∀ n, ∀ (N : ℕ) (P : Polytope N), P.dim = n → ∀ w, PNN (NN w (cdIndex P)) from h _ N P rfl w
  clear w P N
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro N P hP w
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [cdIndex_point hP, ← mon_one, NN_mon]
    intro i
    cases w with
    | one =>
      change 0 ≤ (gam W.one).coeff i
      rw [gam_one, coeff_one]; split_ifs <;> norm_num
    | c w => exact le_rfl
    | d w => exact le_rfl
  · have hE := isEulerian_face P
    obtain ⟨V, hV⟩ := exists_atom P
    have hVt : V < ⊤ := lt_of_le_of_ne le_top (by rintro rfl; rw [frank_top] at hV; omega)
    obtain ⟨M, Q, h3, h4⟩ := cdx_quotient P hVt
    rw [frank_top] at h4
    have h1 := NN_diff hK ih P hP.le hV hVt w
    have h2 := NN_pyr_nonneg (Hom_cdIndex Q) (ih Q.dim (by omega) M Q rfl) w
    rw [h3, NN, map_sub] at h1
    have := h1.add h2
    rwa [NN, sub_add_cancel] at this

/-- Karu's theorem that the toric `g`-numbers of a polytope are nonnegative, derived from
his relative hard Lefschetz theorem. -/
theorem toricG_nonneg {N : ℕ} (P : Polytope N) (m : ℕ) : 0 ≤ (toricG (frank P) ⊥ ⊤).coeff m := by
  have := NN_cdIndex hK P W.one m
  rwa [NN_one, ← toricG_cdIndex] at this

/-- Lemma 6, first part: the coefficients of the classes `D` are nonnegative. -/
theorem CNN_Dcl {N : ℕ} (P : Polytope N) {V : Face P} (hV : frank P V = 1) {x : Face P} (hx : V ≤ x) :
    CNN (Dcl (frank P) V x) := by
  have hE := isEulerian_face P
  rcases hx.eq_or_lt with rfl | hx'
  · rw [Dcl_self, ← mon_one]
    intro w; rw [coeff_mon]; split_ifs <;> norm_num
  have hHom := Hom_Dcl hE (frank_bot P) hV hx
  refine CNN_of_NN hHom fun w => NN_reduction hHom ?_ (fun v hv => ?_) w
  · rw [four_two hE (frank_bot P) hV (fun x hx => ⟨(nab_vertex hK P hV x hx).1, (nab_vertex hK P hV x hx).2.1⟩) hx]
    refine PNN.sum _ _ fun z hz => PNN.tr (PNN.mul (nab_vertex hK P hV z (mem_Icc.1 hz).1).2.2 ?_) _
    rcases (mem_Icc.1 hz).2.eq_or_lt with rfl | h1
    · rw [ghat_self]; intro i; rw [coeff_one]; split_ifs <;> norm_num
    · rw [ghat_lt _ h1]
      obtain ⟨M, Q, h3, _⟩ := cdx_quotient P h1
      intro i
      rw [hat, coeff_reflect, (toricG_eq_gam hE _ _ h1).1, h3, ← NN_one]
      exact NN_cdIndex hK Q W.one _
  · by_cases hd : v.deg ≤ frank P x - 1
    · exact NN_Dcl hK (n := P.dim) (fun m _ N Q _ => by
        have := NN_cdIndex hK Q W.one; rwa [NN_one] at this) P le_rfl hV hx' hv hd
    · intro i
      rw [Lo_NN hHom v (by omega)]

/-- Theorem A, first inequality, for the polynomials `N_w`. -/
theorem NN_first {N : ℕ} (P : Polytope N) {V : Face P} (hV : frank P V = 1) (hVt : V < ⊤) (w : W) :
    PNN (NN w (cdIndex P - pyrCD (cdx (frank P) V ⊤))) :=
  NN_diff hK (n := P.dim) (fun _ _ _ Q _ => NN_cdIndex hK Q) P le_rfl hV hVt w

/-- The comparison with the simplex, for the polynomials `N_w`. -/
theorem NN_simplex {N : ℕ} (P : Polytope N) (w : W) : PNN (NN w (cdIndex P - pyrCD^[P.dim] 1)) := by
  suffices h : ∀ n, ∀ (N : ℕ) (P : Polytope N), P.dim = n → ∀ w, PNN (NN w (cdIndex P - pyrCD^[n] 1)) from h _ N P rfl w
  clear w P N
  intro n
  induction n with
  | zero =>
    intro N P hP w
    rw [cdIndex_point hP, Function.iterate_zero, id, sub_self, NN, map_zero]; exact PNN.zero
  | succ n ih =>
    intro N P hP w
    obtain ⟨V, hV⟩ := exists_atom P
    have hVt : V < ⊤ := lt_of_le_of_ne le_top (by rintro rfl; rw [frank_top] at hV; omega)
    obtain ⟨M, Q, h3, h4⟩ := cdx_quotient P hVt
    rw [frank_top] at h4
    have h1 := NN_first hK P hV hVt w
    have h5 : Hom n (cdIndex Q - pyrCD^[n] 1) := by
      obtain ⟨D, hD⟩ := exists_simplex n
      refine ((Hom_cdIndex Q).cast (by omega)).sub ?_
      rw [← hD.cdIndex.1]; exact (Hom_cdIndex D).cast hD.cdIndex.2
    have h2 := NN_pyr_nonneg h5 (ih M Q (by omega)) w
    rw [h3, NN, map_sub] at h1
    rw [map_sub, NN, map_sub] at h2
    have := h1.add h2
    rwa [sub_add_sub_cancel, ← map_sub, ← Function.iterate_succ_apply' (⇑pyrCD)] at this

/-- **Theorem A.** Let `P` be a polytope of dimension `n`, let `Q` be a polytope whose face lattice is the
interval above a vertex `V` of `P`, let `R` be a pyramid over `Q`, let `D` be a simplex of dimension `n`, and let `w` be a
word of degree at most `n`. Then `⟨g_m^k w, Φ_D⟩ ≤ ⟨g_m^k w, Φ_R⟩ ≤ ⟨g_m^k w, Φ_P⟩` for `k = n - |w|` and all `m`. -/
theorem theoremA {N : ℕ} (P : Polytope N) {V : Face P} (hV : IsAtom V) {M : ℕ} (Q R : Polytope M)
    (e : Face Q ≃o Set.Icc V (⊤ : Face P)) (hR : IsPyramid R Q) {M' : ℕ} (D : Polytope M') (hD : IsSimplex D P.dim)
    (w : W) (hw : w.deg ≤ P.dim) (m : ℕ) :
    pair (gpoly (P.dim - w.deg) m * mon w) (cdIndex D) ≤ pair (gpoly (P.dim - w.deg) m * mon w) (cdIndex R) ∧
      pair (gpoly (P.dim - w.deg) m * mon w) (cdIndex R) ≤ pair (gpoly (P.dim - w.deg) m * mon w) (cdIndex P) := by
  have hV1 : frank P V = 1 := by rw [(isEulerian_face P).cov _ _ (bot_covBy_iff.2 hV), frank_bot]
  obtain ⟨h1, h2⟩ := cdx_vertex P hV1 Q e
  obtain ⟨h3, h4⟩ := hR.cdIndex
  obtain ⟨h5, h6⟩ := hD.cdIndex
  have hVt : V < ⊤ := lt_of_le_of_ne le_top (by rintro rfl; rw [frank_top] at hV1; omega)
  have e1 : ∀ {L : ℕ} (T : Polytope L), T.dim = P.dim →
      pair (gpoly (P.dim - w.deg) m * mon w) (cdIndex T) = (NN w (cdIndex T)).coeff m := fun T hT =>
    pair_gpoly_mul m w ((Hom_cdIndex T).cast (by omega))
  rw [e1 D h6, e1 R (by omega), e1 P rfl]
  constructor
  · have h7 := NN_simplex hK R w m
    rw [NN, map_sub, coeff_sub, sub_nonneg, show R.dim = P.dim by omega, ← h5] at h7
    exact h7
  · have h7 := NN_first hK P hV1 hVt w m
    rw [NN, map_sub, coeff_sub, sub_nonneg, h1, ← h3] at h7
    exact h7

/-- **Theorem A**, comparison with the simplex, in every dimension. -/
theorem theoremA_simplex {N : ℕ} (P : Polytope N) {M : ℕ} (D : Polytope M) (hD : IsSimplex D P.dim)
    (w : W) (hw : w.deg ≤ P.dim) (m : ℕ) :
    pair (gpoly (P.dim - w.deg) m * mon w) (cdIndex D) ≤ pair (gpoly (P.dim - w.deg) m * mon w) (cdIndex P) := by
  obtain ⟨h5, h6⟩ := hD.cdIndex
  rw [pair_gpoly_mul m w ((Hom_cdIndex D).cast (by omega)), pair_gpoly_mul m w ((Hom_cdIndex P).cast (by omega)), h5]
  have h7 := NN_simplex hK P w m
  rw [NN, map_sub, coeff_sub, sub_nonneg] at h7
  exact h7

end main

end AugmentedChowSimplexMinimum
