import Conjectures.ErdosRogersStarNumber.Basic
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Staggered prisms

Over every tile of a periodic convex tiling put a stack of prisms of height one. Shift the stacks
by phases that are periodic and differ for distinct tiles that meet. The prisms tile the space
with one more dimension, and the star number `S` of the base becomes `2 * (S + 1) - 1`.
-/

open Set Metric Topology Pointwise

namespace ErdosRogersStarNumber

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {T : Set (Set E)}

/-- Phases for the stacks: periodic under some basis, and different for tiles that meet. -/
structure IsPhase (T : Set (Set E)) (f : Set E → ℝ) (b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E) :
    Prop where
  nonneg : ∀ C ∈ T, 0 ≤ f C
  lt_one : ∀ C ∈ T, f C < 1
  period : ∀ v ∈ Submodule.span ℤ (range b), ∀ C ∈ T, v +ᵥ C ∈ T ∧ f (v +ᵥ C) = f C
  ne : ∀ C ∈ T, ∀ D ∈ T, C ≠ D → (C ∩ D).Nonempty → f C ≠ f D

theorem exists_phase [FiniteDimensional ℝ E] (h : IsConvexTiling T) : ∃ f b, IsPhase T f b := by
  classical
  obtain ⟨b₀, hb₀⟩ := h.exists_basis
  obtain ⟨R, hR⟩ := h.bounded
  obtain ⟨δ, hδ, hδ'⟩ : ∃ δ > 0, ∀ w ∈ Submodule.span ℤ (range b₀), ‖w‖ < δ → w = 0 := by
    have hd : IsDiscrete (Submodule.span ℤ (range b₀) : Set E) :=
      ⟨inferInstanceAs (DiscreteTopology (Submodule.span ℤ (range b₀)))⟩
    obtain ⟨δ, hδ, h1⟩ := exists_ball_inter_eq_singleton_of_mem_discrete hd (zero_mem _)
    refine ⟨δ, hδ, fun w hw hwd => ?_⟩
    have : w ∈ ball (0 : E) δ ∩ (Submodule.span ℤ (range b₀) : Set E) := ⟨by simpa using hwd, hw⟩
    rw [h1] at this
    exact this
  obtain ⟨N, hN⟩ := exists_nat_gt (max 0 (R / δ))
  have hN0 : (0 : ℝ) < N := (le_max_left _ _).trans_lt hN
  have hNR : R < N * δ := by
    have := (le_max_right 0 (R / δ)).trans_lt hN
    rwa [div_lt_iff₀ hδ] at this
  let b := b₀.isUnitSMul (w := fun _ => (N : ℝ)) fun _ => isUnit_iff_ne_zero.2 hN0.ne'
  have hsp : ∀ v ∈ Submodule.span ℤ (range b),
      ∃ w ∈ Submodule.span ℤ (range b₀), v = (N : ℝ) • w := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact ⟨b₀ i, Submodule.subset_span ⟨i, rfl⟩, b₀.isUnitSMul_apply _ i⟩
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨u, hu, rfl⟩ := hx
      obtain ⟨w, hw, rfl⟩ := hy
      exact ⟨u + w, add_mem hu hw, (smul_add _ _ _).symm⟩
    | smul n x _ hx =>
      obtain ⟨u, hu, rfl⟩ := hx
      exact ⟨n • u, Submodule.smul_mem _ _ hu, smul_comm _ _ _⟩
  have hper : ∀ v ∈ Submodule.span ℤ (range b), ∀ C ∈ T, v +ᵥ C ∈ T := by
    intro v hv C hC
    obtain ⟨w, hw, rfl⟩ := hsp v hv
    refine hb₀ _ ?_ C hC
    rw [Nat.cast_smul_eq_nsmul]
    exact nsmul_mem hw N
  have hfar : ∀ v ∈ Submodule.span ℤ (range b), v ≠ 0 → R < ‖v‖ := by
    intro v hv hv0
    obtain ⟨w, hw, rfl⟩ := hsp v hv
    have hw0 : w ≠ 0 := by rintro rfl; simp at hv0
    have : δ ≤ ‖w‖ := not_lt.1 fun hh => hw0 (hδ' w hw hh)
    rw [norm_smul, Real.norm_of_nonneg hN0.le]
    exact hNR.trans_le (by gcongr)
  let r : Setoid T :=
    { r := fun C D => ∃ v ∈ Submodule.span ℤ (range b), (D : Set E) = v +ᵥ (C : Set E)
      iseqv :=
        { refl := fun C => ⟨0, zero_mem _, by simp⟩
          symm := by
            rintro C D ⟨v, hv, hD⟩
            exact ⟨-v, neg_mem hv, by rw [hD, vadd_vadd]; simp⟩
          trans := by
            rintro C D F ⟨v, hv, hD⟩ ⟨w, hw, hF⟩
            exact ⟨w + v, add_mem hw hv, by rw [hF, hD, vadd_vadd]⟩ } }
  have hfin : Finite (Quotient r) := by
    obtain ⟨S, hST, hS, hcl⟩ := h.finite_classes_of_basis b hper
    have := hS.to_subtype
    refine Finite.of_surjective (fun s : S => (⟦⟨s, hST s.2⟩⟧ : Quotient r)) ?_
    rintro ⟨C, hC⟩
    obtain ⟨D, hD, v, hv, hCD⟩ := hcl C hC
    exact ⟨⟨D, hD⟩, Quotient.sound ⟨v, hv, hCD⟩⟩
  let e := Finite.equivFin (Quotient r)
  let f : Set E → ℝ := fun C =>
    if hC : C ∈ T then ((e ⟦⟨C, hC⟩⟧ : ℕ) : ℝ) / Nat.card (Quotient r) else 0
  have hf : ∀ C (hC : C ∈ T), f C = ((e ⟦⟨C, hC⟩⟧ : ℕ) : ℝ) / Nat.card (Quotient r) :=
    fun C hC => dite_eq_left hC
  have hpos : ∀ C ∈ T, (0 : ℝ) < Nat.card (Quotient r) := fun C hC =>
    Nat.cast_pos.2 ((Nat.zero_le _).trans_lt (e ⟦⟨C, hC⟩⟧).2)
  refine ⟨f, b, ⟨fun C hC => ?_, fun C hC => ?_, fun v hv C hC => ⟨hper v hv C hC, ?_⟩,
    fun C hC D hD hne hm hfe => ?_⟩⟩
  · rw [hf C hC]; positivity
  · rw [hf C hC, div_lt_one (hpos C hC)]
    exact_mod_cast (e ⟦⟨C, hC⟩⟧).2
  · rw [hf C hC, hf _ (hper v hv C hC)]
    have : (⟦⟨v +ᵥ C, hper v hv C hC⟩⟧ : Quotient r) = ⟦⟨C, hC⟩⟧ :=
      (Quotient.sound ⟨v, hv, rfl⟩ : (⟦⟨C, hC⟩⟧ : Quotient r) = _).symm
    rw [this]
  · rw [hf C hC, hf D hD, div_left_inj' (hpos C hC).ne', Nat.cast_inj, Fin.val_inj,
      e.apply_eq_iff_eq] at hfe
    obtain ⟨v, hv, hDv⟩ := Quotient.exact hfe
    change D = v +ᵥ C at hDv
    rcases eq_or_ne v 0 with rfl | hv0
    · exact hne (by rw [hDv, zero_vadd])
    · obtain ⟨x, hxC, hxD⟩ := hm
      rw [hDv] at hxD
      obtain ⟨y, hy, rfl⟩ := hxD
      have h1 := hR C hC _ hxC y hy
      have h2 := hfar v hv hv0
      simp only [vadd_eq_add, dist_eq_norm, add_sub_cancel_right] at h1
      linarith

/-- The prism over `C` with vertical interval `[q, q + 1]`. -/
def prism (C : Set E) (q : ℝ) : Set (WithLp 2 (E × ℝ)) :=
  {p | p.fst ∈ C ∧ q ≤ p.snd ∧ p.snd ≤ q + 1}

/-- The staggered stacks of prisms over all tiles. -/
def prisms (T : Set (Set E)) (f : Set E → ℝ) : Set (Set (WithLp 2 (E × ℝ))) :=
  {P | ∃ C ∈ T, ∃ j : ℤ, P = prism C (j + f C)}

omit [InnerProductSpace ℝ E] in
theorem prism_eq (C : Set E) (q : ℝ) :
    prism C q = WithLp.homeomorphProd 2 E ℝ ⁻¹' (C ×ˢ Icc q (q + 1)) := by
  ext p; rfl

omit [InnerProductSpace ℝ E] in
theorem interior_prism (C : Set E) (q : ℝ) :
    interior (prism C q) = {p | p.fst ∈ interior C ∧ q < p.snd ∧ p.snd < q + 1} := by
  rw [prism_eq, ← Homeomorph.preimage_interior, interior_prod_eq, interior_Icc]
  rfl

theorem prism_isPolytope {C : Set E} (hC : IsPolytope C) (q : ℝ) : IsPolytope (prism C q) := by
  obtain ⟨s, hs, rfl⟩ := hC
  have h1 : IsPolytope ((convexHull ℝ s) ×ˢ Icc q (q + 1)) := by
    refine ⟨s ×ˢ {q, q + 1}, hs.prod (by simp), ?_⟩
    rw [convexHull_prod, convexHull_pair, segment_eq_Icc (by linarith)]
  have h2 := h1.image (WithLp.linearEquiv 2 ℝ (E × ℝ)).symm.toLinearMap
  convert h2 using 1
  ext p
  constructor
  · intro hp
    exact ⟨(p.fst, p.snd), ⟨hp.1, hp.2⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hx.1, hx.2⟩

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem prism_injective {C D : Set E} (hC : C.Nonempty) (hD : D.Nonempty) {q r : ℝ}
    (h : prism C q = prism D r) : C = D ∧ q = r := by
  have key : ∀ {C D : Set E} {q r : ℝ}, C.Nonempty → prism C q = prism D r → C ⊆ D ∧ r ≤ q := by
    intro C D q r hC h
    have h1 : ∀ x ∈ C, WithLp.toLp 2 (x, q) ∈ prism D r := fun x hx =>
      h ▸ ⟨hx, le_rfl, by change q ≤ q + 1; linarith⟩
    obtain ⟨x, hx⟩ := hC
    exact ⟨fun y hy => (h1 y hy).1, (h1 x hx).2.1⟩
  exact ⟨(key hC h).1.antisymm (key hD h.symm).1, le_antisymm (key hD h.symm).2 (key hC h).2⟩

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem prism_inter {C D : Set E} {q r : ℝ} :
    (prism C q ∩ prism D r).Nonempty ↔ (C ∩ D).Nonempty ∧ |q - r| ≤ 1 := by
  rw [abs_le]
  constructor
  · rintro ⟨p, ⟨h1, h2, h3⟩, h4, h5, h6⟩
    exact ⟨⟨p.fst, h1, h4⟩, by linarith, by linarith⟩
  · rintro ⟨⟨x, hx, hx'⟩, h1, h2⟩
    refine ⟨WithLp.toLp 2 (x, max q r), ⟨hx, le_max_left _ _, ?_⟩, hx', le_max_right _ _, ?_⟩
    · change max q r ≤ q + 1
      exact max_le (by linarith) (by linarith)
    · change max q r ≤ r + 1
      exact max_le (by linarith) (by linarith)

variable {f : Set E → ℝ} {b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E}

theorem prisms_isConvexTiling (h : IsConvexTiling T) (hf : IsPhase T f b) :
    IsConvexTiling (prisms T f) where
  polytope := by
    rintro _ ⟨C, hC, j, rfl⟩
    exact prism_isPolytope (h.polytope C hC) _
  nonempty_interior := by
    rintro _ ⟨C, hC, j, rfl⟩
    obtain ⟨x, hx⟩ := h.nonempty_interior C hC
    rw [interior_prism]
    refine ⟨WithLp.toLp 2 (x, j + f C + 1 / 2), hx, ?_, ?_⟩
    · change (j : ℝ) + f C < j + f C + 1 / 2
      linarith
    · change (j : ℝ) + f C + 1 / 2 < j + f C + 1
      linarith
  cover := by
    refine eq_univ_of_forall fun p => ?_
    obtain ⟨C, hC, hp⟩ := h.exists_mem p.fst
    refine ⟨_, ⟨C, hC, ⌊p.snd - f C⌋, rfl⟩, hp, ?_, ?_⟩
    · linarith [Int.floor_le (p.snd - f C)]
    · linarith [Int.lt_floor_add_one (p.snd - f C)]
  interiors_disjoint := by
    rintro _ ⟨C, hC, j, rfl⟩ _ ⟨D, hD, k, rfl⟩ hne
    simp only [Function.onFun, interior_prism]
    rw [Set.disjoint_left]
    rintro p ⟨hp1, hp2, hp3⟩ ⟨hq1, hq2, hq3⟩
    have hCD : C = D := by
      by_contra hCD
      exact Set.disjoint_left.1 (h.interiors_disjoint hC hD hCD) hp1 hq1
    subst hCD
    have h1 : (j : ℝ) < k + 1 := by linarith
    have h2 : (k : ℝ) < j + 1 := by linarith
    have h1 : j < k + 1 := by exact_mod_cast h1
    have h2 : k < j + 1 := by exact_mod_cast h2
    exact hne (by rw [show j = k by omega])
  locallyFinite := by
    intro K hK
    have hK1 : IsCompact ((fun p : WithLp 2 (E × ℝ) => p.fst) '' K) :=
      hK.image (WithLp.homeomorphProd 2 E ℝ).continuous.fst
    have hK2 : IsCompact ((fun p : WithLp 2 (E × ℝ) => p.snd) '' K) :=
      hK.image (WithLp.homeomorphProd 2 E ℝ).continuous.snd
    obtain ⟨H, hH⟩ := hK2.isBounded.subset_closedBall 0
    refine (((h.locallyFinite _ hK1).prod (finite_Icc (⌊-H - 2⌋) (⌈H + 1⌉))).image
      fun q : Set E × ℤ => prism q.1 (q.2 + f q.1)).subset ?_
    rintro _ ⟨⟨C, hC, j, rfl⟩, p, hpK, hp1, hp2, hp3⟩
    refine ⟨(C, j), ⟨⟨hC, p.fst, ⟨p, hpK, rfl⟩, hp1⟩, ?_, ?_⟩, rfl⟩
    · have h1 := hH ⟨p, hpK, rfl⟩
      rw [mem_closedBall, Real.dist_eq, sub_zero, abs_le] at h1
      have h2 := hf.lt_one C hC
      have h3 := Int.floor_le (-H - 2)
      have : ((⌊-H - 2⌋ : ℤ) : ℝ) ≤ j := by linarith
      exact_mod_cast this
    · have h1 := hH ⟨p, hpK, rfl⟩
      rw [mem_closedBall, Real.dist_eq, sub_zero, abs_le] at h1
      have h2 := hf.nonneg C hC
      have h3 := Int.le_ceil (H + 1)
      have : (j : ℝ) ≤ (⌈H + 1⌉ : ℤ) := by linarith
      exact_mod_cast this
  bounded := by
    obtain ⟨R, hR⟩ := h.bounded
    refine ⟨√(R ^ 2 + 1), ?_⟩
    rintro _ ⟨C, hC, j, rfl⟩ p hp q hq
    rw [WithLp.prod_dist_eq_of_L2]
    have h1 := hR C hC _ hp.1 _ hq.1
    have h2 : dist p.snd q.snd ≤ 1 := by
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith [hp.2.1, hp.2.2, hq.2.1, hq.2.2]
    have h3 : dist p.fst q.fst ^ 2 ≤ R ^ 2 := by gcongr
    have h4 : dist p.snd q.snd ^ 2 ≤ 1 ^ 2 := by gcongr
    exact Real.sqrt_le_sqrt (by linarith)
  periodic := by
    let b' := (b.prod (Module.Basis.singleton Unit ℝ)).map (WithLp.linearEquiv 2 ℝ (E × ℝ)).symm
    refine ⟨Submodule.span ℤ (range b'), inferInstance, inferInstance, ?_⟩
    have key : ∀ v ∈ Submodule.span ℤ (range b'),
        v.fst ∈ Submodule.span ℤ (range b) ∧ ∃ n : ℤ, v.snd = n := by
      intro v hv
      induction hv using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i | i, rfl⟩ := hx
        · exact ⟨Submodule.subset_span ⟨i, by simp [b']⟩, 0, by simp [b']⟩
        · exact ⟨by simp [b'], 1, by simp [b']⟩
      | zero => exact ⟨zero_mem _, 0, by simp⟩
      | add x y _ _ hx hy =>
        obtain ⟨hx, m, hm⟩ := hx
        obtain ⟨hy, n, hn⟩ := hy
        exact ⟨add_mem hx hy, m + n, by simp [hm, hn]⟩
      | smul n x _ hx =>
        obtain ⟨hx, m, hm⟩ := hx
        exact ⟨Submodule.smul_mem _ _ hx, n * m, by simp [hm]⟩
    rintro v hv _ ⟨C, hC, j, rfl⟩
    obtain ⟨h1, n, hn⟩ := key v hv
    obtain ⟨h2, h3⟩ := hf.period _ h1 C hC
    refine ⟨v.fst +ᵥ C, h2, j + n, ?_⟩
    rw [h3]
    ext p
    rw [mem_vadd_set_iff_neg_vadd_mem]
    simp only [prism, mem_ofPred_eq, vadd_eq_add, WithLp.add_fst, WithLp.neg_fst, WithLp.add_snd,
      WithLp.neg_snd, hn, Int.cast_add, mem_vadd_set_iff_neg_vadd_mem]
    refine and_congr_right fun _ => and_congr ?_ ?_ <;> constructor <;> intro h <;> linarith

/-- The exact count: a prism over `C` meets `3 + 2 (s - 1)` prisms if `C` meets `s` tiles. -/
theorem star_prism (h : IsConvexTiling T) (hf : IsPhase T f b) {C : Set E} (hC : C ∈ T) (j : ℤ) :
    star (prisms T f) (prism C (j + f C)) + 1 = 2 * (star T C + 1) := by
  classical
  have hfin := h.locallyFinite C (h.isCompact hC)
  set M := hfin.toFinset with hM
  have hCM : C ∈ M := by
    rw [hM, Finite.mem_toFinset]
    exact ⟨hC, by simpa using h.nonempty hC⟩
  have hst : star T C = M.card := by
    rw [star, ← hfin.coe_toFinset, encard_coe_eq_coe_finsetCard]
  let J : Set E → Finset ℤ := fun D =>
    if D = C then {j - 1, j, j + 1} else {⌊j + f C - f D⌋, ⌊j + f C - f D⌋ + 1}
  have hJ : ∀ D ∈ M, ∀ k : ℤ, k ∈ J D ↔ |((j : ℝ) + f C) - (k + f D)| ≤ 1 := by
    intro D hD k
    rw [hM, Finite.mem_toFinset] at hD
    by_cases hDC : D = C
    · subst hDC
      have h1 : ((j : ℝ) + f D) - (k + f D) = ((j - k : ℤ) : ℝ) := by push_cast; ring
      rw [h1, ← Int.cast_abs]
      simp only [J, ite_true, Finset.mem_insert, Finset.mem_singleton]
      rw [show (1 : ℝ) = ((1 : ℤ) : ℝ) by simp, Int.cast_le, abs_le]
      omega
    · have hne := hf.ne C hC D hD.1 (Ne.symm hDC) hD.2
      simp only [J, ite_eq_right hDC, Finset.mem_insert, Finset.mem_singleton]
      set y := (j : ℝ) + f C - f D with hy
      have h1 := Int.floor_le y
      have h2 := Int.lt_floor_add_one y
      have hnot : ∀ m : ℤ, y ≠ m := by
        intro m hm
        have h3 : f C - f D = ((m - j : ℤ) : ℝ) := by push_cast; linarith
        have h4 := hf.nonneg C hC
        have h5 := hf.lt_one C hC
        have h6 := hf.nonneg D hD.1
        have h7 := hf.lt_one D hD.1
        have h8 : ((m - j : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by rw [← h3]; push_cast; linarith
        have h9 : ((-1 : ℤ) : ℝ) < ((m - j : ℤ) : ℝ) := by rw [← h3]; push_cast; linarith
        have h8 := Int.cast_lt.1 h8
        have h9 := Int.cast_lt.1 h9
        have h10 : m - j = 0 := by omega
        rw [h10] at h3
        simp only [Int.cast_zero, sub_eq_zero] at h3
        exact hne h3
      rw [show (j : ℝ) + f C - (k + f D) = y - k by rw [hy]; ring, abs_le]
      constructor
      · rintro (rfl | rfl)
        · constructor <;> linarith
        · push_cast; constructor <;> linarith
      · rintro ⟨h3, h4⟩
        have h5 : ((k : ℤ) : ℝ) < ((⌊y⌋ + 2 : ℤ) : ℝ) := by push_cast; linarith
        have h6 : (⌊y⌋ : ℝ) ≤ k := by
          by_contra hlt
          have h7 : k < ⌊y⌋ := by exact_mod_cast not_le.1 hlt
          have h8 : ((k + 1 : ℤ) : ℝ) ≤ ⌊y⌋ := by exact_mod_cast h7
          push_cast at h8
          exact hnot (k + 1) (by push_cast; linarith)
        have h5 := Int.cast_lt.1 h5
        have h6 := Int.cast_le.1 h6
        omega
  have hcard : (M.sigma J).card = 2 * M.card + 1 := by
    rw [Finset.card_sigma, ← Finset.add_sum_erase M _ hCM]
    have h1 : (J C).card = 3 := by
      simp only [J, ite_true]
      rw [Finset.card_eq_three]
      exact ⟨_, _, _, by omega, by omega, by omega, rfl⟩
    have h2 : ∀ D ∈ M.erase C, (J D).card = 2 := by
      intro D hD
      simp only [J, ite_eq_right (Finset.ne_of_mem_erase hD)]
      exact Finset.card_pair (by omega)
    rw [h1, Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_erase_of_mem hCM]
    have := Finset.card_pos.2 ⟨C, hCM⟩
    simp only [smul_eq_mul]
    omega
  have hset : {P ∈ prisms T f | (prism C (j + f C) ∩ P).Nonempty} =
      (fun x : (_ : Set E) × ℤ => prism x.1 (x.2 + f x.1)) '' (M.sigma J : Set ((_ : Set E) × ℤ)) := by
    ext P
    constructor
    · rintro ⟨⟨D, hD, k, rfl⟩, hm⟩
      rw [prism_inter] at hm
      have hDM : D ∈ M := by rw [hM, Finite.mem_toFinset]; exact ⟨hD, hm.1⟩
      exact ⟨⟨D, k⟩, Finset.mem_coe.2 (Finset.mem_sigma.2 ⟨hDM, (hJ D hDM k).2 hm.2⟩), rfl⟩
    · rintro ⟨⟨D, k⟩, hx, rfl⟩
      obtain ⟨hDM, hk⟩ := Finset.mem_sigma.1 (Finset.mem_coe.1 hx)
      have hD := hDM
      rw [hM, Finite.mem_toFinset] at hD
      exact ⟨⟨D, hD.1, k, rfl⟩, prism_inter.2 ⟨hD.2, (hJ D hDM k).1 hk⟩⟩
  have hinj : InjOn (fun x : (_ : Set E) × ℤ => prism x.1 (x.2 + f x.1))
      (M.sigma J : Set ((_ : Set E) × ℤ)) := by
    rintro ⟨D, k⟩ hx ⟨D', k'⟩ hx' hh
    obtain ⟨hD, -⟩ := Finset.mem_sigma.1 (Finset.mem_coe.1 hx)
    obtain ⟨hD', -⟩ := Finset.mem_sigma.1 (Finset.mem_coe.1 hx')
    simp only [hM, Finite.mem_toFinset] at hD hD'
    obtain ⟨h1, h2⟩ := prism_injective (h.nonempty hD.1) (h.nonempty hD'.1) hh
    simp only at h1 h2
    subst h1
    have h3 : k = k' := by exact_mod_cast add_right_cancel h2
    rw [h3]
  rw [star, hset, hinj.encard_image, encard_coe_eq_coe_finsetCard, hcard, hst]
  norm_cast

theorem starNumber_prisms (h : IsConvexTiling T) (hf : IsPhase T f b) :
    starNumber (prisms T f) + 1 = 2 * (starNumber T + 1) := by
  obtain ⟨C₀, hC₀, -⟩ := h.exists_mem 0
  have h1 : starNumber (prisms T f) = ⨆ C ∈ T, (2 * (star T C + 1) - 1) := by
    apply le_antisymm
    · refine starNumber_le_iff.2 ?_
      rintro _ ⟨C, hC, j, rfl⟩
      refine le_iSup₂_of_le C hC ?_
      rw [← star_prism h hf hC j, (ENat.addLECancellable_of_ne_top ENat.one_ne_top).add_tsub_cancel_right]
    · refine iSup₂_le fun C hC => ?_
      refine le_iSup₂_of_le (prism C ((0 : ℤ) + f C)) ⟨C, hC, 0, rfl⟩ ?_
      rw [← star_prism h hf hC 0, (ENat.addLECancellable_of_ne_top ENat.one_ne_top).add_tsub_cancel_right]
  have h2 : ∀ C : Set E, 2 * (star T C + 1) - 1 + 1 = 2 * (star T C + 1) := fun C =>
    tsub_add_cancel_of_le (le_mul_of_one_le_of_le (by norm_num) (by simp))
  rw [h1, ENat.biSup_add ⟨C₀, hC₀⟩]
  simp only [h2]
  rw [starNumber, ENat.biSup_add ⟨C₀, hC₀⟩]
  simp only [ENat.mul_iSup]

theorem prisms_allSymmetric (h : AllSymmetric T) : AllSymmetric (prisms T f) := by
  rintro _ ⟨C, hC, j, rfl⟩
  obtain ⟨c, hc⟩ := h C hC
  refine ⟨WithLp.toLp 2 (c, j + f C + 1 / 2), fun p hp => ⟨hc _ hp.1, ?_, ?_⟩⟩
  · change (j : ℝ) + f C ≤ 2 * (j + f C + 1 / 2) - p.snd
    linarith [hp.2.2]
  · change 2 * ((j : ℝ) + f C + 1 / 2) - p.snd ≤ j + f C + 1
    linarith [hp.2.1]

omit [InnerProductSpace ℝ E] in
theorem prisms_hasDistinctInradii (h : HasDistinctInradii T) :
    HasDistinctInradii (prisms T f) := by
  obtain ⟨C, hC, D, hD, ρ, h0, h1, ⟨x, hx⟩, hn⟩ := h
  refine ⟨_, ⟨C, hC, 0, rfl⟩, _, ⟨D, hD, 0, rfl⟩, ρ, h0, h1,
    ⟨WithLp.toLp 2 (x, (0 : ℤ) + f C + 1 / 2), fun p hp => ?_⟩, fun p hp => hn p.fst fun y hy => ?_⟩
  · rw [mem_closedBall, WithLp.prod_dist_eq_of_L2] at hp
    have h2 := (Real.sqrt_le_left h0.le).1 hp
    have h3 : dist p.fst x ^ 2 + dist p.snd ((0 : ℤ) + f C + 1 / 2) ^ 2 ≤ ρ ^ 2 := h2
    have h4 : dist p.fst x ≤ ρ :=
      le_of_sq_le_sq (by nlinarith [sq_nonneg (dist p.snd ((0 : ℤ) + f C + 1 / 2))]) h0.le
    have h5 : dist p.snd ((0 : ℤ) + f C + 1 / 2) ≤ ρ :=
      le_of_sq_le_sq (by nlinarith [sq_nonneg (dist p.fst x)]) h0.le
    rw [Real.dist_eq, abs_le] at h5
    obtain ⟨h5, h6⟩ := h5
    refine ⟨hx h4, ?_, ?_⟩
    · change ((0 : ℤ) : ℝ) + f C ≤ p.snd
      norm_num at h5 ⊢
      linarith
    · change p.snd ≤ ((0 : ℤ) : ℝ) + f C + 1
      norm_num at h6 ⊢
      linarith
  · have : WithLp.toLp 2 (y, p.snd) ∈ closedBall p ρ := by
      rw [mem_closedBall, WithLp.prod_dist_eq_of_L2]
      change √(dist y p.fst ^ 2 + dist p.snd p.snd ^ 2) ≤ ρ
      rw [dist_self]
      simpa [Real.sqrt_sq] using hy
    exact (hp this).1

/-- Spaces of the same dimension are isometric. -/
theorem exists_isometry {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (h : Module.finrank ℝ E = Module.finrank ℝ F) : Nonempty (E ≃ₗᵢ[ℝ] F) :=
  ⟨(stdOrthonormalBasis ℝ E).equiv (stdOrthonormalBasis ℝ F) (finCongr h)⟩

/-- **Adding one dimension.** A periodic convex tiling of `ℝⁿ` with star number `S` gives one of
`ℝⁿ⁺¹` with star number `S'` such that `S' + 1 = 2 (S + 1)`. -/
theorem exists_next {n : ℕ} {T : Set (Set (EuclideanSpace ℝ (Fin n)))} (h : IsConvexTiling T) :
    ∃ T' : Set (Set (EuclideanSpace ℝ (Fin (n + 1)))), IsConvexTiling T' ∧
      starNumber T' + 1 = 2 * (starNumber T + 1) ∧ (AllSymmetric T → AllSymmetric T') ∧
      (HasDistinctInradii T → HasDistinctInradii T') := by
  obtain ⟨f, b, hf⟩ := exists_phase h
  obtain ⟨e⟩ := exists_isometry (E := WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ))
    (F := EuclideanSpace ℝ (Fin (n + 1))) (by
      rw [(WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin n) × ℝ)).finrank_eq]; simp)
  refine ⟨mapFamily e (prisms T f), mapFamily_isConvexTiling e (prisms_isConvexTiling h hf), ?_,
    fun hs => allSymmetric_mapFamily e (prisms_allSymmetric hs),
    fun hs => hasDistinctInradii_mapFamily e (prisms_hasDistinctInradii hs)⟩
  rw [starNumber_mapFamily, starNumber_prisms h hf]

/-- Adding `t` dimensions. -/
theorem exists_add {n : ℕ} {T : Set (Set (EuclideanSpace ℝ (Fin n)))} (h : IsConvexTiling T)
    (t : ℕ) : ∃ T' : Set (Set (EuclideanSpace ℝ (Fin (n + t)))), IsConvexTiling T' ∧
      starNumber T' + 1 = 2 ^ t * (starNumber T + 1) ∧ (AllSymmetric T → AllSymmetric T') ∧
      (HasDistinctInradii T → HasDistinctInradii T') := by
  induction t with
  | zero => exact ⟨T, h, by simp, id, id⟩
  | succ t ih =>
    obtain ⟨T₁, h1, h2, h3, h4⟩ := ih
    obtain ⟨T₂, g1, g2, g3, g4⟩ := exists_next h1
    exact ⟨T₂, g1, by rw [g2, h2]; ring, g3 ∘ h3, g4 ∘ h4⟩

end ErdosRogersStarNumber
