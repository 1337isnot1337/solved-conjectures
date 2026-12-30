import Conjectures.AmenableNonElementaryGroup.Elementary
import Conjectures.NonElementaryGroupWithoutUrs.Serre
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated

/-!
# The group `SL₂(ℚ_p)`

For a prime `p ≥ 5` the group `P = SL₂(ℚ_p)` with the subgroups `K = SL₂(ℤ_p)` and `U`, the kernel of the
reduction modulo `p`, satisfies the hypotheses of the construction.  The group `P` is not elementary, because
it is compactly generated and has no proper open normal subgroup.
-/

namespace NonElementaryGroupWithoutUrs

open Matrix Set Filter Topology AmenableNonElementaryGroup
open SimpleElementaryGroupsRank (TopPerfect topPerfect_of_isPerfect)
open scoped MatrixGroups

namespace PadicGroup

open SLTwo

variable (p : ℕ) [Fact p.Prime]

instance : TDLCSC SL(2, ℚ_[p]) := by
  have e := SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℚ_[p])
  have : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) ℚ_[p]) :=
    inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → ℚ_[p]))
  have : SecondCountableTopology ℚ_[p] := secondCountable_of_proper
  have : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℚ_[p]) :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℚ_[p]))
  have : TotallyDisconnectedSpace (Matrix (Fin 2) (Fin 2) ℚ_[p]) :=
    inferInstanceAs (TotallyDisconnectedSpace (Fin 2 → Fin 2 → ℚ_[p]))
  have : LocallyCompactSpace SL(2, ℚ_[p]) := e.locallyCompactSpace
  have : T2Space SL(2, ℚ_[p]) := e.isEmbedding.t2Space
  have : TotallyDisconnectedSpace SL(2, ℚ_[p]) :=
    e.isEmbedding.isTotallyDisconnected_range.1 (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  have : SecondCountableTopology SL(2, ℚ_[p]) := e.isEmbedding.secondCountableTopology
  exact { toTDLC := { } }

instance : CompactSpace SL(2, ℤ_[p]) := by
  have : CompactSpace (Matrix (Fin 2) (Fin 2) ℤ_[p]) :=
    inferInstanceAs (CompactSpace (Fin 2 → Fin 2 → ℤ_[p]))
  exact SpecialLinearGroup.isClosedEmbedding_val.compactSpace

/-- The inclusion of `SL₂(ℤ_p)` in `SL₂(ℚ_p)`. -/
noncomputable def incl : SL(2, ℤ_[p]) →* SL(2, ℚ_[p]) := SpecialLinearGroup.map PadicInt.Coe.ringHom

/-- The kernel of the reduction `SL₂(ℤ_p) → SL₂(𝔽_p)`. -/
noncomputable def redKer : Subgroup SL(2, ℤ_[p]) := (SpecialLinearGroup.map PadicInt.toZMod).ker

/-- The subgroup `K = SL₂(ℤ_p)` of `SL₂(ℚ_p)`. -/
noncomputable def KK : Subgroup SL(2, ℚ_[p]) := (incl p).range

/-- The kernel `U` of the reduction, as a subgroup of `SL₂(ℚ_p)`. -/
noncomputable def UU : Subgroup SL(2, ℚ_[p]) := (redKer p).map (incl p)

variable {p}

theorem incl_apply (g : SL(2, ℤ_[p])) (i j : Fin 2) : incl p g i j = (g i j : ℚ_[p]) := rfl

theorem continuous_incl : Continuous (incl p) :=
  (continuous_subtype_val : Continuous ((↑) : ℤ_[p] → ℚ_[p])).specialLinearGroup_map
    (f := PadicInt.Coe.ringHom)

theorem incl_injective : Function.Injective (incl p) := fun g h hgh =>
  SpecialLinearGroup.ext _ _ fun i j => Subtype.ext (by rw [← incl_apply, hgh, incl_apply])

theorem toZMod_eq_zero {x : ℤ_[p]} : PadicInt.toZMod x = 0 ↔ (p : ℤ_[p]) ∣ x := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]

theorem mem_redKer {g : SL(2, ℤ_[p])} :
    g ∈ redKer p ↔ ∀ i j, (p : ℤ_[p]) ∣ g i j - (1 : Matrix (Fin 2) (Fin 2) ℤ_[p]) i j := by
  rw [redKer, MonoidHom.mem_ker, SpecialLinearGroup.ext_iff]
  refine forall₂_congr fun i j => ?_
  rw [← toZMod_eq_zero, map_sub, sub_eq_zero]
  have h : ((1 : SL(2, ZMod p)) i j) =
      PadicInt.toZMod ((1 : Matrix (Fin 2) (Fin 2) ℤ_[p]) i j) := by
    rw [SpecialLinearGroup.coe_one, one_apply, one_apply]
    split_ifs <;> simp
  rw [h]; rfl

theorem dvd_of_mul_mem {g c : SL(2, ℤ_[p])} (h : c⁻¹ * g ∈ redKer p) :
    (p : Matrix (Fin 2) (Fin 2) ℤ_[p]) ∣ (g : Matrix (Fin 2) (Fin 2) ℤ_[p]) - c := by
  have h1 : SpecialLinearGroup.map (n := Fin 2) PadicInt.toZMod c =
      SpecialLinearGroup.map PadicInt.toZMod g := by
    rw [redKer, MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] at h; exact h
  refine natCast_dvd fun i j => ?_
  rw [Matrix.sub_apply, ← toZMod_eq_zero, map_sub, sub_eq_zero]
  exact (SpecialLinearGroup.ext_iff _ _).1 h1.symm i j

theorem isOpen_UU : IsOpen (UU p : Set SL(2, ℚ_[p])) := by
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
  have h1 : ∀ᶠ g : SL(2, ℚ_[p]) in 𝓝 1, ∀ i j,
      ‖g i j - (1 : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j‖ < 1 := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    have h2 : Continuous fun g : SL(2, ℚ_[p]) =>
        ‖g i j - (1 : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j‖ := by fun_prop
    refine h2.continuousAt.eventually_lt continuousAt_const ?_
    rw [SpecialLinearGroup.coe_one, sub_self, norm_zero]; exact one_pos
  filter_upwards [h1] with g hg
  have h2 : ∀ i j, ‖(1 : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j‖ ≤ 1 := fun i j => by
    rw [one_apply]; split_ifs <;> simp
  have h3 : ∀ i j, ‖g i j‖ ≤ 1 := fun i j => by
    rw [← sub_add_cancel (g i j) ((1 : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j)]
    exact (Padic.nonarchimedean _ _).trans (max_le (hg i j).le (h2 i j))
  let m : Matrix (Fin 2) (Fin 2) ℤ_[p] := of fun i j => ⟨g i j, h3 i j⟩
  have hm : m.det = 1 := by
    refine Subtype.ext ?_
    have h4 := det_eq g
    rw [det_fin_two]
    push_cast
    exact h4
  refine ⟨⟨m, hm⟩, mem_redKer.2 fun i j => ?_, SpecialLinearGroup.ext _ _ fun _ _ => rfl⟩
  rw [← PadicInt.norm_lt_one_iff_dvd]
  have h5 : (((1 : Matrix (Fin 2) (Fin 2) ℤ_[p]) i j : ℤ_[p]) : ℚ_[p]) =
      (1 : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j := by
    rw [one_apply, one_apply]; split_ifs <;> simp
  have h6 := hg i j
  rw [← h5] at h6
  exact h6

theorem UU_le : UU p ≤ KK p := by
  rintro _ ⟨g, -, rfl⟩; exact ⟨g, rfl⟩

theorem isOpen_KK : IsOpen (KK p : Set SL(2, ℚ_[p])) := Subgroup.isOpen_mono UU_le isOpen_UU

theorem isCompact_KK : IsCompact (KK p : Set SL(2, ℚ_[p])) := isCompact_range continuous_incl

theorem isUnit_natCast {n : ℕ} (h : p.Coprime n) : IsUnit (n : ℤ_[p]) := by
  rw [PadicInt.isUnit_iff]
  exact PadicInt.norm_natCast_eq_one_iff.2 h

theorem noFin_SL : NoFin SL(2, ℚ_[p]) := noFin fun _ hn => (Nat.cast_ne_zero.2 hn).isUnit

theorem isPerfect_SL : Group.IsPerfect SL(2, ℚ_[p]) :=
  isPerfect (Units.mk0 2 two_ne_zero) (Units.mk0 3 three_ne_zero) (by simp only [Units.val_mk0]; norm_num)

theorem normal_UU : ((UU p).subgroupOf (KK p)).Normal := by
  refine ⟨?_⟩
  rintro ⟨_, u, rfl⟩ ⟨u', hu, h⟩ ⟨_, k, rfl⟩
  obtain rfl := incl_injective h
  refine ⟨k * u' * k⁻¹, (MonoidHom.normal_ker _).conj_mem _ hu k, ?_⟩
  rw [map_mul, map_mul, map_inv]; rfl

/-- The group `SL₂(ℚ_p)` with the subgroups `U` and `K` satisfies the hypotheses of the construction. -/
theorem startPair (hp : 5 ≤ p) : StartPair (UU p) (KK p) where
  topPerfect := by
    have := isPerfect_SL (p := p)
    exact topPerfect_of_isPerfect
  noClosedFin _ _ hM := noFin_SL _ hM
  isOpen_U := isOpen_UU
  isCompact_U := isCompact_KK.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ isOpen_UU) UU_le
  isOpen_K := isOpen_KK
  isCompact_K := isCompact_KK
  le := UU_le
  normal := normal_UU
  perfect := by
    have hpr : p.Prime := Fact.out
    obtain ⟨u, hu⟩ := isUnit_natCast (p := p) (n := 2)
      ((Nat.coprime_primes hpr Nat.prime_two).2 (by omega))
    obtain ⟨v, hv⟩ := isUnit_natCast (p := p) (n := 3)
      ((Nat.coprime_primes hpr Nat.prime_three).2 (by omega))
    have : Group.IsPerfect SL(2, ℤ_[p]) := isPerfect u v (by rw [hu, hv]; push_cast; norm_num)
    have : Group.IsPerfect (KK p) := Group.IsPerfect.range _
    have := normal_UU (p := p)
    infer_instance
  eq_of_mul := by
    intro C hC hCK h
    have h1 : C.comap (incl p) = ⊤ := by
      refine serre hp (hC.preimage continuous_incl) fun g => ?_
      obtain ⟨c, hc, _, ⟨u, hu, rfl⟩, h2⟩ := h (incl p g) ⟨g, rfl⟩
      obtain ⟨c, rfl⟩ := hCK hc
      refine ⟨c, hc, dvd_of_mul_mem ?_⟩
      rw [← map_mul] at h2
      rwa [incl_injective h2, inv_mul_cancel_left]
    refine le_antisymm hCK ?_
    rintro _ ⟨g, rfl⟩
    have : g ∈ C.comap (incl p) := by rw [h1]; trivial
    exact this

/-! ### `SL₂(ℚ_p)` is not elementary -/

/-- The unit `p` of `ℚ_p`. -/
noncomputable def pp : ℚ_[p]ˣ := Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)

theorem tendsto_pp (t : ℚ_[p]) :
    Tendsto (fun k : ℕ => ((pp ^ k : ℚ_[p]ˣ) * (pp ^ k : ℚ_[p]ˣ) * t : ℚ_[p])) atTop (𝓝 0) := by
  have h1 : Tendsto (fun k : ℕ => ((pp ^ k : ℚ_[p]ˣ) : ℚ_[p])) atTop (𝓝 0) := by
    simp only [Units.val_pow_eq_pow_val]
    exact tendsto_pow_atTop_nhds_zero_of_norm_lt_one Padic.norm_p_lt_one
  simpa using (h1.mul h1).mul_const t

theorem continuous_up : Continuous (up : ℚ_[p] → SL(2, ℚ_[p])) := by
  refine Continuous.subtype_mk (continuous_matrix fun i j => ?_) _
  fin_cases i <;> fin_cases j <;> simp [continuous_const, continuous_id']

theorem continuous_lo : Continuous (lo : ℚ_[p] → SL(2, ℚ_[p])) := by
  refine Continuous.subtype_mk (continuous_matrix fun i j => ?_) _
  fin_cases i <;> fin_cases j <;> simp [continuous_const, continuous_id']

/-- A subgroup that contains a neighbourhood of 1 and is normalised by the powers of `diag(p, 1/p)` is the
whole group. -/
theorem eq_top_of_conj {N : Subgroup SL(2, ℚ_[p])} (hN : IsOpen (N : Set SL(2, ℚ_[p])))
    (h : ∀ k : ℕ, ∀ x, dg (pp ^ k) * x * (dg (pp ^ k))⁻¹ ∈ N ∨ (dg (pp ^ k))⁻¹ * x * dg (pp ^ k) ∈ N →
      x ∈ N) : N = ⊤ := by
  refine top_le_iff.1 ?_
  rw [← EE_eq_top, EE, Subgroup.closure_le]
  rintro _ (⟨t, rfl⟩ | ⟨t, rfl⟩)
  · have h1 := (continuous_up.tendsto' 0 1 up_zero).comp (tendsto_pp t)
    obtain ⟨k, hk⟩ := (h1.eventually (hN.mem_nhds N.one_mem)).exists
    exact h k _ (.inl (by rw [dg_up, mul_inv_cancel_right]; exact hk))
  · have h1 := (continuous_lo.tendsto' 0 1 lo_zero).comp (tendsto_pp t)
    obtain ⟨k, hk⟩ := (h1.eventually (hN.mem_nhds N.one_mem)).exists
    exact h k _ (.inr (by rw [mul_assoc, ← dg_lo, inv_mul_cancel_left]; exact hk))

/-- `SL₂(ℚ_p)` has no proper open normal subgroup. -/
theorem eq_top_of_normal {N : Subgroup SL(2, ℚ_[p])} (hN : IsOpen (N : Set SL(2, ℚ_[p])))
    (hn : N.Normal) : N = ⊤ :=
  eq_top_of_conj hN fun k x hx => by
    rcases hx with hx | hx
    · have := hn.conj_mem _ hx (dg (pp ^ k))⁻¹
      simpa [mul_assoc] using this
    · have := hn.conj_mem _ hx (dg (pp ^ k))
      simpa [mul_assoc] using this

theorem dg_one : dg (1 : ℚ_[p]ˣ) = 1 := Subtype.ext (by rw [coe_dg]; simp [one_fin_two])

theorem dg_pow (u : ℚ_[p]ˣ) (k : ℕ) : dg (u ^ k) = dg u ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, dg_one]
  | succ k ih =>
    rw [pow_succ (dg u), ← ih]
    refine Subtype.ext ?_
    rw [SpecialLinearGroup.coe_mul, coe_dg, coe_dg, coe_dg]
    simp [pow_succ, mul_comm]

/-- `SL₂(ℚ_p)` is generated by the compact set `K ∪ {diag(p, 1/p)}`. -/
theorem closure_eq_top : Subgroup.closure ((KK p : Set SL(2, ℚ_[p])) ∪ {dg pp}) = ⊤ := by
  let N := Subgroup.closure ((KK p : Set SL(2, ℚ_[p])) ∪ {dg pp})
  have h1 : KK p ≤ N := fun x hx => Subgroup.subset_closure (.inl hx)
  have h2 : ∀ k : ℕ, dg (pp ^ k) ∈ N := fun k => by
    rw [dg_pow]; exact pow_mem (Subgroup.subset_closure (.inr rfl)) k
  refine eq_top_of_conj (Subgroup.isOpen_mono h1 isOpen_KK) fun k x hx => ?_
  rcases hx with hx | hx
  · exact (N.mul_mem_cancel_left (h2 k)).1 ((N.mul_mem_cancel_right (N.inv_mem (h2 k))).1 hx)
  · exact (N.mul_mem_cancel_left (N.inv_mem (h2 k))).1 ((N.mul_mem_cancel_right (h2 k)).1 hx)

/-- **`SL₂(ℚ_p)` is not elementary.** -/
theorem not_elementary : ¬ Elementary SL(2, ℚ_[p]) := by
  intro h
  let G := SL(2, ℚ_[p])
  have hnt : Nontrivial G := ⟨up 1, 1, fun h1 => by
    have h2 := congrArg (fun g : G => g 0 1) h1
    simp [coe_up] at h2⟩
  have hcg : CG (⊤ : Subgroup G) := by
    have := cg_closure ((isCompact_KK (p := p)).union (isCompact_singleton (x := dg pp)))
    rwa [closure_eq_top] at this
  have : TDLC (⊤ : Subgroup G) := TDLC.of_isOpen isOpen_univ
  have h1 := xi_res_lt h.ranked (O := ⊤) isOpen_univ hcg
  have h2 : ∀ x : (⊤ : Subgroup G), x ∈ Res (⊤ : Subgroup G) := fun x => mem_res.2 fun N hN hNo => by
    let e : G →* (⊤ : Subgroup G) := Subgroup.topEquiv.symm.toMonoidHom
    have he : Continuous e := continuous_id.subtype_mk _
    have h3 := eq_top_of_normal (hNo.preimage he) (hN.comap e)
    have h4 : x.1 ∈ N.comap e := by rw [h3]; trivial
    exact h4
  let ψ : G →* Res (⊤ : Subgroup G) :=
    { toFun := fun x => ⟨⟨x, trivial⟩, h2 _⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have h3 := xi_le_of_injective h.ranked.res ψ ((continuous_id.subtype_mk _).subtype_mk _)
    fun x y hxy => congrArg (fun z => z.1.1) hxy
  exact absurd h1 (not_lt.2 h3)

end PadicGroup

end NonElementaryGroupWithoutUrs
