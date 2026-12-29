import Conjectures.FreeProPPerfectAutomorphisms.IndexDet

/-!
# Adapted bases

For an open subgroup `V` of index `p` there is a basis of `U` all of whose elements but one lie in
`V` (`exists_adapted`).  For two different subgroups of index `p` there is a basis adapted to both
(`exists_adapted_pair`).  Then we prove the index formula of Schreier for all open subgroups
(`exists_basis_of_isOpenEmbedding`).
-/

namespace FreeProPPerfectAutomorphisms

variable {p : ℕ} [hp : Fact p.Prime]
variable {U V V' : Type} [Group U] [TopologicalSpace U] [Group V] [TopologicalSpace V]
  [Group V'] [TopologicalSpace V']

/-- Multiplying the other basis elements by powers of one element gives a basis. -/
theorem IsFreeProP.mul_pow {κ : Type} [Finite κ] {x : κ → U} (hx : IsFreeProP p x) (o : κ)
    (n : κ → ℕ) (hn : n o = 0) : IsFreeProP p fun i => x i * x o ^ n i := by
  refine hx.of_chom fun f hf => hx.chom_ext fun i => ?_
  have h1 : f.1 (x o) = 0 := by simpa [hn] using hf o
  have h2 := hf i
  rw [CHom.map_mul, CHom.map_pow, h1, mul_zero, add_zero] at h2
  exact h2

/-- A power of `t` that corrects the value of a homomorphism to `ℤ/p`. -/
theorem exists_pow_correct (f : CHom U (ZMod p)) {t : U} (ht : f.1 t ≠ 0) (u : U) :
    ∃ n : ℕ, f.1 (u * t ^ n) = 0 := by
  refine ⟨(-(f.1 u) * (f.1 t)⁻¹).val, ?_⟩
  rw [CHom.map_mul, CHom.map_pow, ZMod.natCast_zmod_val, inv_mul_cancel_right₀ ht]
  exact add_neg_cancel _

/-- The homomorphism `U → ℤ/p` that belongs to a subgroup of index `p`. -/
theorem IsIndexP.exists_chom {j : V →ₜ* U} (hj : IsIndexP p j) (hU : ProP p U) :
    ∃ f : CHom U (ZMod p), f ≠ 0 ∧ ∀ u, f.1 u = 0 ↔ u ∈ j.toMonoidHom.range := by
  obtain ⟨χ, h1, h2⟩ := hj.exists_hom hU
  refine ⟨CHom.ofHom χ, fun h => ?_, h1⟩
  obtain ⟨g, hg⟩ := h2 (Multiplicative.ofAdd 1)
  have h3 : (χ g).toAdd = 0 := congrFun (congrArg Subtype.val h) g
  rw [hg] at h3
  exact one_ne_zero h3

theorem exists_adapted {ι : Type} [Finite ι] {x : Option ι → U} (hx : IsFreeProP p x)
    {j : V →ₜ* U} (hj : IsIndexP p j) :
    ∃ y : Option ι → U, IsFreeProP p y ∧ ∀ i, y (some i) ∈ j.toMonoidHom.range := by
  classical
  obtain ⟨f, hf0, hf⟩ := hj.exists_chom hx.proP
  obtain ⟨o, ho⟩ : ∃ o, f.1 (x o) ≠ 0 := by
    by_contra h
    push Not at h
    exact hf0 (hx.chom_ext h)
  have hx' := hx.reindex (Equiv.swap none o)
  set x' : Option ι → U := fun i => x (Equiv.swap none o i) with hx'd
  have ht : f.1 (x' none) ≠ 0 := by simpa [hx'd] using ho
  choose n hn using fun i : ι => exists_pow_correct f ht (x' (some i))
  refine ⟨_, hx'.mul_pow none (fun i => i.elim 0 n) rfl, fun i => ?_⟩
  exact (hf _).1 (hn i)

/-- For two different subgroups of index `p` there is a basis `t, s, …` such that the first contains
all elements but `t` and the second contains all elements but `s`. -/
theorem exists_adapted_pair {ι : Type} [Finite ι] {x : Option (Option ι) → U}
    (hx : IsFreeProP p x) {j : V →ₜ* U} (hj : IsIndexP p j) {j' : V' →ₜ* U} (hj' : IsIndexP p j')
    (hne : j.toMonoidHom.range ≠ j'.toMonoidHom.range) :
    ∃ y : Option (Option ι) → U, IsFreeProP p y ∧ (∀ i, y (some i) ∈ j.toMonoidHom.range) ∧
      ∀ i, i ≠ some none → y i ∈ j'.toMonoidHom.range := by
  classical
  obtain ⟨y, hy, hyj⟩ := exists_adapted hx hj
  obtain ⟨f, hf0, hf⟩ := hj.exists_chom hx.proP
  obtain ⟨g, hg0, hg⟩ := hj'.exists_chom hx.proP
  have hfy : f.1 (y none) ≠ 0 := fun h => hj.notMem hy hyj ((hf _).1 h)
  obtain ⟨o, ho⟩ : ∃ o : Option ι, g.1 (y (some o)) ≠ 0 := by
    by_contra h
    push Not at h
    have hgy : g.1 (y none) ≠ 0 := fun h0 => hg0 (hy.chom_ext (Option.rec h0 h))
    have key : g = (g.1 (y none) * (f.1 (y none))⁻¹) • f := by
      refine hy.chom_ext (Option.rec ?_ fun i => ?_)
      · change _ = g.1 (y none) * (f.1 (y none))⁻¹ * f.1 (y none)
        rw [inv_mul_cancel_right₀ hfy]
      · change _ = g.1 (y none) * (f.1 (y none))⁻¹ * f.1 (y (some i))
        rw [h, (hf _).2 (hyj i), mul_zero]
    refine hne (Subgroup.ext fun u => ?_)
    rw [← hf, ← hg]
    have h1 : g.1 u = g.1 (y none) * (f.1 (y none))⁻¹ * f.1 u :=
      congrFun (congrArg Subtype.val key) u
    rw [h1, mul_eq_zero, or_iff_right (mul_ne_zero hgy (inv_ne_zero hfy))]
  have hy' := hy.reindex (Equiv.optionCongr (Equiv.swap none o))
  set y' : Option (Option ι) → U := fun i => y (Equiv.optionCongr (Equiv.swap none o) i) with hy'd
  have hyj' : ∀ i, y' (some i) ∈ j.toMonoidHom.range := fun i => hyj _
  have ht : g.1 (y' (some none)) ≠ 0 := by simpa [hy'd] using ho
  choose n hn using fun i => exists_pow_correct g ht (y' i)
  refine ⟨_, hy'.mul_pow (some none) (fun i => if i = some none then 0 else n i) (by simp),
    fun i => ?_, fun i hi => ?_⟩
  · exact Subgroup.mul_mem _ (hyj' i) (Subgroup.pow_mem _ (hyj' none) _)
  · simp only [hi, ite_false]
    exact (hg _).1 (hn i)

/-! ### The index formula -/

omit hp in
theorem isIndexP_incl {M : Subgroup U} (hMo : IsOpen (M : Set U)) (hM : M.index = p) :
    IsIndexP p (incl M) :=
  ⟨hMo.isOpenEmbedding_subtypeVal, by
    rw [← hM]; congr 1; exact M.range_subtype⟩

/-- Every open subgroup of a free pro-`p` group of finite rank `m + 1` is free pro-`p`, of rank
`N * m + 1` if `N` is its index. -/
theorem exists_basis_of_isOpenEmbedding (N : ℕ) : ∀ {U V : Type} [Group U] [TopologicalSpace U]
    [Group V] [TopologicalSpace V] {m : ℕ} {x : Fin (m + 1) → U}, IsFreeProP p x →
    ∀ {j : V →ₜ* U}, Topology.IsOpenEmbedding j → j.toMonoidHom.range.index = N →
    ∃ z : Fin (N * m + 1) → V, IsFreeProP p z := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro U V _ _ _ _ m x hx j hj hN
  have hU := hx.proP
  have := hU.toProfin
  by_cases htop : j.toMonoidHom.range = ⊤
  · rw [htop, Subgroup.index_top] at hN
    subst hN
    have hs : ∀ u, u ∈ j.toMonoidHom.range := fun u => htop ▸ Subgroup.mem_top u
    let e : V ≃ₜ* U := (embEquiv hj).trans
      { toFun := fun u => u.1
        invFun := fun u => ⟨u, hs u⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl
        continuous_toFun := continuous_subtype_val
        continuous_invFun := continuous_id.subtype_mk _ }
    exact ⟨_, (hx.map e.symm).reindex (finCongr (by rw [one_mul]))⟩
  · obtain ⟨M, hle, hMo, hM⟩ := hU.exists_index (Subgroup.isClosed_of_isOpen _ hj.isOpen_range) htop
    have hiM := isIndexP_incl hMo hM
    have hrM : ∀ u, u ∈ (incl M).toMonoidHom.range ↔ u ∈ M := fun u =>
      ⟨by rintro ⟨w, rfl⟩; exact w.2, fun h => ⟨⟨u, h⟩, rfl⟩⟩
    obtain ⟨y, hy, hyM⟩ := exists_adapted (hx.reindex (finSuccEquiv m).symm) hiM
    obtain ⟨z, hz⟩ := hiM.exists_isSchreier hU hyM
    have hzf := hz.isFreeProP hy hiM hyM
    have e : Fin (p * m + 1) ≃ Option (Fin m × ZMod p) :=
      (Fintype.equivFinOfCardEq (by simp [mul_comm])).symm
    let j' : V →ₜ* M :=
      { toFun := fun v => ⟨j v, hle ⟨v, rfl⟩⟩
        map_one' := Subtype.ext (map_one j)
        map_mul' := fun v w => Subtype.ext (map_mul j v w)
        continuous_toFun := j.continuous_toFun.subtype_mk _ }
    have hj' : Topology.IsOpenEmbedding j' :=
      Topology.IsOpenEmbedding.of_comp j' hMo.isOpenEmbedding_subtypeVal hj
    have hr : j'.toMonoidHom.range = j.toMonoidHom.range.subgroupOf M := by
      ext u
      constructor
      · rintro ⟨v, rfl⟩; exact ⟨v, rfl⟩
      · rintro ⟨v, hv⟩; exact ⟨v, Subtype.ext hv⟩
    have hidx : j'.toMonoidHom.range.index * p = N := by
      rw [hr, ← hN, ← hM]
      exact Subgroup.relIndex_mul_index hle
    have hN0 : N ≠ 0 := by
      have := Subgroup.quotient_finite_of_isOpen j.toMonoidHom.range hj.isOpen_range
      rw [← hN]
      exact (Subgroup.finiteIndex_of_finite_quotient (H := j.toMonoidHom.range)).index_ne_zero
    have hlt : j'.toMonoidHom.range.index < N := by
      have h1 := hp.1.one_lt
      rcases Nat.eq_zero_or_pos j'.toMonoidHom.range.index with h | h
      · rw [h]; exact Nat.pos_of_ne_zero hN0
      · nlinarith
    obtain ⟨w, hw⟩ := ih _ hlt (hzf.reindex e) hj' rfl
    refine ⟨_, hw.reindex (finCongr ?_)⟩
    rw [← mul_assoc, hidx]

end FreeProPPerfectAutomorphisms
