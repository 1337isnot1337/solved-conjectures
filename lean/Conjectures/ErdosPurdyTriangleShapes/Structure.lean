import Conjectures.ErdosPurdyTriangleShapes.Radii3

/-!
# Structure of maximizing sets

Both equilateral formulas are bounds and are attained for every vector of circle sizes.  A maximizing
set with at least as many triangles as these constructions lies on orthogonal circles.
-/

namespace ErdosPurdyTriangleShapes

open Finset ErdosPurdyIsoscelesTriangles
open scoped Classical RealInnerProductSpace Real

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {τ : Target} {S : Finset E} {o : E} {δ : ℝ} {r : ℕ}
  {P : Fin r → Submodule ℝ E}

/-- The target is equilateral. -/
def Target.Equi (τ : Target) : Prop := τ.a = τ.b ∧ τ.b = τ.c

lemma Target.equi_iff (τ : Target) : τ.Equi ↔ τ.α = τ.β ∧ τ.β = τ.γ := by
  have ha := τ.pos
  have hb := ha.trans_le τ.hab
  have hc := hb.trans_le τ.hbc
  unfold Target.Equi
  rw [← pow_left_inj₀ ha.le hb.le two_ne_zero, ← pow_left_inj₀ hb.le hc.le two_ne_zero]
  unfold Target.α Target.β Target.γ
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- The equilateral target with side one. -/
noncomputable def unitT (L : Set ℝ) (hL : ∀ t ∈ L, 0 < t) : Target where
  L := L
  a := 1
  b := 1
  c := 1
  pos := one_pos
  hab := le_rfl
  hbc := le_rfl
  tri := by norm_num
  hL := hL

/-! ### Exact values -/

lemma N_rigid {φ : Fin r → ℂ →ₗᵢ[ℝ] E} {ω : ℝ} (h : Circles P φ fun _ => ω) (hL : τ.L = {1})
    (he : τ.Equi) (hω : τ.a ^ 2 = 2 * ω ^ 2) (F : Fin r → Finset Real.Angle) {n : ℕ}
    (hn : ∑ i, #(F i) = n) : τ.N (conf φ o (fun _ => ω) F) =
      (∑ T ∈ (Finset.univ : Finset (Fin r)).powersetCard 3, ∏ i ∈ T, #(F i)) +
        ∑ i, sh qt (F i) * (n - #(F i)) := by
  have h1 := ordCnt_rigid (o := o) h τ.isSym (by rw [← hω]; exact τ.equiClass hL he) F hn
  rw [τ.ordCnt_eq_N, e3_eq] at h1
  omega

lemma N_regular {φ : Fin r → ℂ →ₗᵢ[ℝ] E} {ω : ℝ} (h : Circles P φ fun _ => ω)
    (hL : τ.L = Set.Ioi 0) (he : τ.Equi) (F : Fin r → Finset Real.Angle) {n : ℕ}
    (hn : ∑ i, #(F i) = n) : 3 * τ.N (conf φ o (fun _ => ω) F) =
      3 * ((∑ T ∈ (Finset.univ : Finset (Fin r)).powersetCard 3, ∏ i ∈ T, #(F i)) +
        ∑ i, sh qt (F i) * (n - #(F i))) + ∑ i, ctr tt (F i) := by
  have hQ : IsoClass (τ.Q (E := E)) 1 := by
    have := τ.isoClass (E := E) hL (g := τ.b) (f := τ.c) (Or.inl ⟨he.1, rfl, rfl⟩)
    have hb := τ.pos.trans_le τ.hab
    rwa [← he.2, div_self (by positivity)] at this
  have h1 := ordCnt_regular (o := o) h τ.isSym hQ F hn
  rw [τ.ordCnt_eq_N, e3_eq] at h1
  omega

lemma sh_qt_le (F : Finset Real.Angle) : sh qt F ≤ orthogonalPairs #F :=
  sh_le_orthogonalPairs four_qt two_qt_ne F

lemma N_rigid_le {φ : Fin r → ℂ →ₗᵢ[ℝ] E} {ω : ℝ} (h : Circles P φ fun _ => ω) (hL : τ.L = {1})
    (he : τ.Equi) (hω : τ.a ^ 2 = 2 * ω ^ 2) (F : Fin r → Finset Real.Angle) {n : ℕ}
    (hn : ∑ i, #(F i) = n) :
    τ.N (conf φ o (fun _ => ω) F) ≤ rigidScore n fun i => #(F i) := by
  rw [N_rigid h hL he hω F hn]
  exact Nat.add_le_add_left (sum_le_sum fun i _ => Nat.mul_le_mul_right _ (sh_qt_le _)) _

/-- The loss of one right angle exceeds the possible gain from inscribed triangles. -/
lemma circle_regular_le (F : Finset Real.Angle) {c : ℕ} (hc : 4 ≤ c) :
    3 * (sh qt F * c) + ctr tt F ≤
      3 * (orthogonalPairs #F * c) + 3 * internalEquilaterals #F := by
  rcases (sh_qt_le F).eq_or_lt with h | h
  · rw [h]
    exact Nat.add_le_add_left (ctr_le_of_sh four_qt two_qt_ne three_tt tt_ne F h) _
  · have h1 : (sh qt F + 1) * c ≤ orthogonalPairs #F * c := Nat.mul_le_mul_right _ h
    have h2 := ctr_le tt F
    have h3 : #F ≤ 3 * internalEquilaterals #F + 11 := by unfold internalEquilaterals; omega
    rw [add_mul, one_mul] at h1
    omega

lemma N_regular_le {φ : Fin r → ℂ →ₗᵢ[ℝ] E} {ω : ℝ} (h : Circles P φ fun _ => ω)
    (hL : τ.L = Set.Ioi 0) (he : τ.Equi) (F : Fin r → Finset Real.Angle) {n : ℕ}
    (hn : ∑ i, #(F i) = n) (h4 : ∀ i, 4 ≤ n - #(F i)) :
    τ.N (conf φ o (fun _ => ω) F) ≤ regularScore n fun i => #(F i) := by
  have h1 := N_regular (o := o) h hL he F hn
  have h2 : ∑ i, (3 * (sh qt (F i) * (n - #(F i))) + ctr tt (F i)) ≤
      ∑ i, (3 * (orthogonalPairs #(F i) * (n - #(F i))) + 3 * internalEquilaterals #(F i)) :=
    sum_le_sum fun i _ => circle_regular_le (F i) (h4 i)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at h2
  unfold regularScore rigidScore
  beta_reduce
  omega

/-! ### Constructions -/

/-- The extremal set of `m` angles. -/
noncomputable def ang (m : ℕ) : Finset Real.Angle := block ((1 : ℝ) : Real.Angle) tt qt m

lemma card_ang (m : ℕ) : #(ang m) = m :=
  card_block four_qt two_qt_ne three_tt tt_ne radian_order m

lemma sh_ang (m : ℕ) : sh qt (ang m) = orthogonalPairs m :=
  sh_block four_qt two_qt_ne three_tt tt_ne radian_order m

lemma ctr_ang (m : ℕ) : ctr tt (ang m) = 3 * internalEquilaterals m := by
  refine le_antisymm ?_ (ctr_block four_qt two_qt_ne three_tt tt_ne radian_order m)
  have := ctr_le_of_sh four_qt two_qt_ne three_tt tt_ne (ang m) (by rw [sh_ang, card_ang])
  rwa [card_ang] at this

lemma exists_circles (hE : Module.finrank ℝ E = 2 * r) :
    ∃ (P : Fin r → Submodule ℝ E) (φ : Fin r → ℂ →ₗᵢ[ℝ] E),
      ∀ ρ : Fin r → ℝ, (∀ i, 0 < ρ i) → Circles P φ ρ := by
  obtain ⟨P, hP⟩ := exists_frame_even hE
  choose φ hφ _ using fun i => exists_plane_iso (hP.two i)
  exact ⟨P, φ, fun ρ hρ => ⟨hP, hφ, hρ⟩⟩

theorem exists_rigid (hE : Module.finrank ℝ E = 2 * r) (hL : τ.L = {1}) (he : τ.Equi)
    (u : Fin r → ℕ) : ∃ S : Finset E, #S = ∑ i, u i ∧ τ.N S = rigidScore (∑ i, u i) u := by
  obtain ⟨P, φ, hc⟩ := exists_circles hE
  have ha := τ.pos
  have h := hc (fun _ => τ.a / √2) fun _ => by positivity
  have hn : ∑ i, #(ang (u i)) = ∑ i, u i := sum_congr rfl fun i _ => card_ang _
  refine ⟨conf φ 0 (fun _ => τ.a / √2) fun i => ang (u i), ?_, ?_⟩
  · rw [h.card_conf, hn]
  · rw [N_rigid h hL he (by rw [div_pow, Real.sq_sqrt zero_le_two]; ring) _ hn]
    unfold rigidScore
    simp only [card_ang, sh_ang]

theorem exists_regular (hE : Module.finrank ℝ E = 2 * r) (hL : τ.L = Set.Ioi 0) (he : τ.Equi)
    (u : Fin r → ℕ) : ∃ S : Finset E, #S = ∑ i, u i ∧ τ.N S = regularScore (∑ i, u i) u := by
  obtain ⟨P, φ, hc⟩ := exists_circles hE
  have h := hc (fun _ => 1) fun _ => one_pos
  have hn : ∑ i, #(ang (u i)) = ∑ i, u i := sum_congr rfl fun i _ => card_ang _
  refine ⟨conf φ 0 (fun _ => 1) fun i => ang (u i), ?_, ?_⟩
  · rw [h.card_conf, hn]
  · have h1 := N_regular (o := 0) h hL he (fun i => ang (u i)) hn
    simp only [card_ang, sh_ang, ctr_ang] at h1
    rw [← mul_sum] at h1
    unfold regularScore rigidScore
    omega

/-! ### Density of a balanced vector -/

lemma exists_balanced (hr : 0 < r) (n : ℕ) : ∃ u : Fin r → ℕ, ∑ i, u i = n ∧ ∀ i, n / r ≤ u i := by
  have : NeZero r := ⟨hr.ne'⟩
  refine ⟨fun i => n / r + if i = 0 then n % r else 0, ?_, fun i => Nat.le_add_right _ _⟩
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, sum_ite_eq' univ,
    ite_eq_left (mem_univ _)]
  exact Nat.div_add_mod n r

lemma e3_ge (u : Fin r → ℕ) (b : ℕ) (hb : ∀ i, b ≤ u i) :
    r * (r - 1) * (r - 2) * b ^ 3 ≤ e3 u := by
  rw [e3_eq]
  have h1 : ∑ T ∈ (Finset.univ : Finset (Fin r)).powersetCard 3, b ^ 3 ≤
      ∑ T ∈ (Finset.univ : Finset (Fin r)).powersetCard 3, ∏ i ∈ T, u i := by
    refine sum_le_sum fun T hT => ?_
    rw [← (mem_powersetCard.1 hT).2, ← prod_const]
    exact prod_le_prod fun i _ => hb i
  rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul] at h1
  have h2 : 6 * r.choose 3 = r * (r - 1) * (r - 2) := by
    have := Nat.descFactorial_eq_factorial_mul_choose r 3
    simp [Nat.descFactorial, Nat.factorial] at this
    rw [← this]; ring
  calc _ = 6 * (r.choose 3 * b ^ 3) := by rw [← h2]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ h1

lemma exists_dense (hr : 3 ≤ r) {η : ℝ} (hη : 0 < η) : ∃ N : ℕ, ∀ n ≥ N, ∃ u : Fin r → ℕ,
    ∑ i, u i = n ∧ (dens r - η) * (n : ℝ) ^ 3 ≤ e3 u := by
  have hr' : (3 : ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨N, hN⟩ := exists_nat_ge (3 * r / η)
  refine ⟨max N r, fun n hn => ?_⟩
  obtain ⟨u, hu, hb⟩ := exists_balanced (r := r) (by omega) n
  refine ⟨u, hu, ?_⟩
  have h1 : ((r * (r - 1) * (r - 2) * (n / r) ^ 3 : ℕ) : ℝ) ≤ e3 u :=
    Nat.cast_le.2 (e3_ge u _ hb)
  refine le_trans ?_ h1
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega),
    Nat.cast_sub (by omega)]
  push_cast
  have hnr : (r : ℝ) ≤ n := by exact_mod_cast (le_of_max_le_right hn)
  have hn0 : (0 : ℝ) < n := by linarith
  have h2 : (n : ℝ) / r - 1 ≤ ((n / r : ℕ) : ℝ) := by
    have h3 : (n : ℝ) < ((n / r : ℕ) + 1) * r := by
      exact_mod_cast Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) (by omega)
    rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]; exact h3.le
  have h3 : 0 ≤ (n : ℝ) / r - 1 := by
    rw [sub_nonneg, le_div_iff₀ (by linarith)]; linarith
  have h4 := pow_le_pow_left₀ h3 h2 3
  have hc : 0 ≤ (r : ℝ) * (r - 1) * (r - 2) := by
    have : 0 ≤ (r : ℝ) - 1 := by linarith
    have : 0 ≤ (r : ℝ) - 2 := by linarith
    positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h4 hc)
  have h5 : 3 * (r : ℝ) ≤ η * n := by
    have h6 : (N : ℝ) ≤ n := by exact_mod_cast (le_of_max_le_left hn)
    have := (div_le_iff₀ hη).1 (hN.trans h6)
    linarith
  have h7 : (r : ℝ) * (r - 1) * (r - 2) * (n / r - 1) ^ 3 = dens r * (n - r) ^ 3 := by
    unfold dens; field_simp
  rw [h7]
  have hd0 : 0 ≤ dens r := by
    unfold dens
    have : 0 ≤ (r : ℝ) - 1 := by linarith
    have : 0 ≤ (r : ℝ) - 2 := by linarith
    positivity
  have hd1 : dens r ≤ 1 := by
    unfold dens; rw [div_le_one (by positivity)]; nlinarith
  have h8 : (n : ℝ) ^ 3 - 3 * r * n ^ 2 ≤ (n - r) ^ 3 := by nlinarith [pow_pos (show (0 : ℝ) < r by linarith) 2, mul_nonneg (sq_nonneg (r : ℝ)) (show 0 ≤ 3 * (n : ℝ) - r by linarith)]
  have h9 := mul_le_mul_of_nonneg_left h8 hd0
  have h10 : dens r * (3 * r * (n : ℝ) ^ 2) ≤ η * n * n ^ 2 := by
    calc _ ≤ 1 * (3 * r * (n : ℝ) ^ 2) := by gcongr
      _ ≤ _ := by rw [one_mul]; gcongr
  nlinarith

/-! ### Structure -/

/-- The set has at least as many triangles as every rigid equilateral construction. -/
def High (r : ℕ) (τ : Target) (S : Finset E) : Prop :=
  ∀ u : Fin r → ℕ, ∑ i, u i = #S → rigidScore #S u ≤ τ.N S

theorem exists_planar (hr : 3 ≤ r) (hE : Module.finrank ℝ E = 2 * r) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ (τ : Target) (S : Finset E), N ≤ #S → τ.Ext S → High r τ S →
      ∃ (P : Fin r → Submodule ℝ E) (o : E), Planar τ S P o δ := by
  obtain ⟨η, hη, N1, h1⟩ := planar_exists E hr hE hδ
  obtain ⟨N2, h2⟩ := exists_dense hr hη
  refine ⟨max N1 N2, fun τ S hS hext hh => h1 τ S (le_of_max_le_left hS) hext ?_⟩
  obtain ⟨u, hu, hd⟩ := h2 #S (le_of_max_le_right hS)
  refine hd.trans ?_
  rw [τ.ordCnt_eq_N, e3_eq]
  refine Nat.cast_le.2 (Nat.mul_le_mul_left _ (le_trans ?_ (hh u hu)))
  exact Nat.le_add_right _ _

/-- The set consists of points of circles of one radius with a common center in orthogonal planes,
and no circle contains almost all points. -/
def OnCircles (r : ℕ) (S : Finset E) (ω : ℝ) : Prop :=
  ∃ (P : Fin r → Submodule ℝ E) (φ : Fin r → ℂ →ₗᵢ[ℝ] E) (o : E) (F : Fin r → Finset Real.Angle),
    Circles P φ (fun _ => ω) ∧ S = conf φ o (fun _ => ω) F ∧ ∀ i, 4 ≤ #S - #(F i)

lemma Planar.card_compl (h : Planar τ S P o δ) (hr : 3 ≤ r) (hs : Planar.Small r δ)
    (hS : 8 * r ≤ #S) (i : Fin r) : 4 ≤ #S - #(inP S o (P i)) := by
  obtain ⟨j, hj, -⟩ := h.exists_third hr i i
  have h1 := h.card_ge hr hs j
  have h2 : 4 ≤ #(inP S o (P j)) := by
    have h3 : (4 : ℝ) ≤ #(inP S o (P j)) := by
      refine le_trans ?_ h1
      have hr' : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
      have : (8 * r : ℝ) ≤ #S := by exact_mod_cast hS
      linarith
    exact_mod_cast h3
  have h3 : #(inP S o (P i) ∪ inP S o (P j)) ≤ #S :=
    card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  rw [card_union_of_disjoint (h.disj hj.symm)] at h3
  omega

/-- An equilateral target forces circles of one radius. -/
theorem Planar.onCircles (h : Planar τ S P o δ) (hr : 3 ≤ r) (hs : Planar.Small r δ)
    (hS : 8 * r ≤ #S) (he : τ.Equi) :
    ∃ ω, OnCircles r S ω ∧ (τ.L = {1} → τ.a ^ 2 = 2 * ω ^ 2) := by
  have hS0 : 0 < #S := by omega
  have he' := τ.equi_iff.1 he
  have hc := h.equilateral_const hr hs he'
  obtain ⟨p, hp⟩ := card_pos.1 hS0
  have hpos : 0 < ‖p - o‖ := norm_pos_iff.2 (sub_ne_zero.2 (h.ne p hp))
  have hn : ∀ x ∈ S, ‖x - o‖ = ‖p - o‖ := fun x hx =>
    (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (hc x hx p hp)
  obtain ⟨φ, F, h1, h2, h3⟩ := h.exists_conf (ρ := fun _ => ‖p - o‖) (fun _ => hpos)
    fun i x hx => hn x (mem_inP.1 hx).1
  refine ⟨‖p - o‖, ⟨P, φ, o, F, h1, h2, fun i => ?_⟩, fun hL => ?_⟩
  · rw [h3]; exact h.card_compl hr hs hS i
  · let i : Fin r := ⟨0, by omega⟩
    obtain ⟨j, hj, -⟩ := h.exists_third hr i i
    obtain ⟨k, hk, hk'⟩ := h.exists_third hr i j
    obtain ⟨x, hx⟩ := h.nonempty hr hs hS0 i
    obtain ⟨y, hy, z, hz, ⟨t, ht, a⟩, -⟩ := h.common' hr hs hj.symm hk.symm hk'.symm hx hx
    rw [hL] at ht
    have ht : t = 1 := ht
    have h5 : wgt o x = τ.α := by
      unfold Per at a
      rw [ht, ← he'.2, ← he'.1] at a
      rcases a with a | a | a | a | a | a <;> linarith [a.1]
    have h6 : wgt o x = ‖p - o‖ ^ 2 := by unfold wgt; rw [hn x (mem_inP.1 hx).1]
    have h7 : τ.a ^ 2 = τ.α + τ.β := by unfold Target.α Target.β; ring
    rw [h7, ← he'.1, ← h5, h6]; ring

/-- From dimension eight on maximizing sets lie on orthogonal circles of one radius. -/
theorem structure_four (hr : 4 ≤ r) (hE : Module.finrank ℝ E = 2 * r) :
    ∃ N : ℕ, ∀ (τ : Target) (S : Finset E), N ≤ #S → τ.Ext S → High r τ S →
      τ.Equi ∧ ∃ ω, OnCircles r S ω ∧ (τ.L = {1} → τ.a ^ 2 = 2 * ω ^ 2) := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hs : Planar.Small r (1 / (100 * (r : ℝ) ^ 4)) :=
    ⟨by positivity, by rw [mul_one_div_cancel (by positivity)]⟩
  obtain ⟨N, hN⟩ := exists_planar (E := E) (by omega) hE (δ := 1 / (100 * (r : ℝ) ^ 4))
    (by positivity)
  refine ⟨max N (8 * r), fun τ S hS hext hh => ?_⟩
  have hS8 := le_of_max_le_right hS
  obtain ⟨P, o, h⟩ := hN τ S (le_of_max_le_left hS) hext hh
  have he := τ.equi_iff.2 (h.equilateral_of_four_planes hr hs (by omega))
  exact ⟨he, h.onCircles (by omega) hs hS8 he⟩

end ErdosPurdyTriangleShapes
