import Conjectures.InnerAutomorphismsNotClosed.LemmaEight

/-!
# Lemma 10

`lemma10`: if `K` is a proper closed normal subgroup of `G`, then `K ∩ Y^♯ ≤ Y₀` in both copies of `M`.
-/

namespace InnerAutomorphismsNotClosed

open Filter Topology
open FreeProPPerfectAutomorphisms FreeProPCommensuratorRank

variable {p : ℕ} [hp : Fact p.Prime]

/-- A nontrivial element of a finite `p`-group has a central image of order `p` in some quotient. -/
theorem exists_central_quotient {Q : Type} [Group Q] [Finite Q] (hQ : IsPGroup p Q) {ζ : Q}
    (hζ : ζ ≠ 1) : ∃ N : Subgroup Q, N.Normal ∧ ζ ∉ N ∧ (∀ g, g * ζ * g⁻¹ * ζ⁻¹ ∈ N) ∧ ζ ^ p ∈ N := by
  obtain ⟨N, ⟨hN, h1⟩, h2⟩ := (Set.toFinite {N : Subgroup Q | N.Normal ∧ ζ ∉ N}).exists_maximal
    ⟨⊥, inferInstance, fun h => hζ (Subgroup.mem_bot.1 h)⟩
  have h3 : ∀ L : Subgroup (Q ⧸ N), L.Normal → L ≠ ⊥ → (ζ : Q ⧸ N) ∈ L := fun L hL hne => by
    by_contra h
    have h4 : N ≤ L.comap (QuotientGroup.mk' N) := fun n hn => by
      rw [Subgroup.mem_comap, show QuotientGroup.mk' N n = 1 from (QuotientGroup.eq_one_iff n).2 hn]
      exact one_mem L
    have h5 := h2 (y := L.comap (QuotientGroup.mk' N)) ⟨hL.comap _, h⟩ h4
    refine hne ((Subgroup.eq_bot_iff_forall _).2 fun x hx => ?_)
    obtain ⟨q, rfl⟩ := QuotientGroup.mk_surjective x
    exact (QuotientGroup.eq_one_iff q).2 (h5 hx)
  have h4 : (ζ : Q ⧸ N) ≠ 1 := fun h => h1 ((QuotientGroup.eq_one_iff ζ).1 h)
  have : Nontrivial (Q ⧸ N) := ⟨⟨_, _, h4⟩⟩
  have h5 := (hQ.to_quotient N).bot_lt_center
  have h6 : (ζ : Q ⧸ N) ∈ Subgroup.center (Q ⧸ N) := h3 _ inferInstance h5.ne'
  have h7 : ∀ g, g * ζ * g⁻¹ * ζ⁻¹ ∈ N := fun g => by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
      QuotientGroup.mk_inv, QuotientGroup.mk_inv, Subgroup.mem_center_iff.1 h6, mul_inv_cancel_right,
      mul_inv_cancel]
  refine ⟨N, hN, h1, h7, ?_⟩
  by_contra h8
  have h9 : (ζ : Q ⧸ N) ^ p ≠ 1 := fun h => h8 ((QuotientGroup.eq_one_iff _).1 h)
  have h10 : (Subgroup.zpowers ((ζ : Q ⧸ N) ^ p)).Normal := ⟨by
    rintro _ ⟨i, rfl⟩ g
    refine ⟨i, ?_⟩
    have h11 : ((ζ : Q ⧸ N) ^ p) ^ i ∈ Subgroup.center (Q ⧸ N) := zpow_mem (pow_mem h6 _) _
    change ((ζ : Q ⧸ N) ^ p) ^ i = g * ((ζ : Q ⧸ N) ^ p) ^ i * g⁻¹
    rw [Subgroup.mem_center_iff.1 h11, mul_inv_cancel_right]⟩
  obtain ⟨i, hi⟩ := h3 _ h10 (by rwa [Ne, Subgroup.zpowers_eq_bot])
  have h12 : (ζ : Q ⧸ N) ^ ((p : ℤ) * i - 1) = 1 := by
    rw [zpow_sub, zpow_mul, zpow_natCast, zpow_one, mul_inv_eq_one]; exact hi
  obtain ⟨k, hk⟩ := IsPGroup.iff_orderOf.1 (hQ.to_quotient N) (ζ : Q ⧸ N)
  have h13 := orderOf_dvd_iff_zpow_eq_one.2 h12
  have hk0 : k ≠ 0 := by
    rintro rfl
    rw [pow_zero, orderOf_eq_one_iff] at hk
    exact h4 hk
  have h14 : (p : ℤ) ∣ (p : ℤ) * i - 1 :=
    (Int.natCast_dvd_natCast.2 (hk ▸ dvd_pow_self p hk0)).trans h13
  have h15 : (p : ℤ) ∣ 1 := (dvd_sub_right (Dvd.intro i rfl)).1 h14
  have := Int.le_of_dvd one_pos h15
  have := hp.1.one_lt
  omega

/-- A closed normal subgroup of a pro-`p` group that does not contain `X` is contained in an open normal
subgroup `L` such that the image of `X` in the quotient is central of order `p`. -/
theorem exists_central_open {F : Type} [Group F] [TopologicalSpace F] (hF : ProP p F) {K : Subgroup F}
    [K.Normal] (hK : IsClosed (K : Set F)) {X : F} (hX : X ∉ K) :
    ∃ L : OpenNormalSubgroup F, K ≤ L.toSubgroup ∧ X ∉ L.toSubgroup ∧
      (∀ g, g * X * g⁻¹ * X⁻¹ ∈ L.toSubgroup) ∧ X ^ p ∈ L.toSubgroup := by
  have := hF.toProfin
  obtain ⟨N, hN⟩ := exists_openNormal_le (G := F) (W := (fun n => X * n) ⁻¹' (K : Set F)ᶜ)
    (hK.isOpen_compl.preimage (continuous_const_mul X)) (by
      rw [Set.mem_preimage, mul_one]; exact hX)
  have hnorm : N.toSubgroup.Normal := N.isNormal'
  let L0 : OpenNormalSubgroup F :=
    { toSubgroup := K ⊔ N.toSubgroup
      isOpen' := Subgroup.isOpen_mono le_sup_right N.isOpen'
      isNormal' := inferInstance }
  have hX0 : X ∉ L0.toSubgroup := fun h => by
    obtain ⟨k, hk, n, hn, h1⟩ := Subgroup.mem_sup_of_normal_left.1 h
    refine hN (inv_mem hn) ?_
    change X * n⁻¹ ∈ K
    rwa [← h1, mul_inv_cancel_right]
  have hfin := L0.toSubgroup.quotient_finite_of_isOpen L0.isOpen'
  obtain ⟨M, hM, h1, h2, h3⟩ := exists_central_quotient (hF.isPGroup L0)
    (ζ := (X : F ⧸ L0.toSubgroup)) fun h => hX0 ((QuotientGroup.eq_one_iff X).1 h)
  have hle : L0.toSubgroup ≤ M.comap (QuotientGroup.mk' L0.toSubgroup) := fun n hn => by
    rw [Subgroup.mem_comap, show QuotientGroup.mk' L0.toSubgroup n = 1 from
      (QuotientGroup.eq_one_iff n).2 hn]
    exact one_mem M
  exact ⟨{
    toSubgroup := M.comap (QuotientGroup.mk' L0.toSubgroup)
    isOpen' := Subgroup.isOpen_mono hle L0.isOpen'
    isNormal' := hM.comap _ }, le_sup_left.trans hle, h1, fun g => h2 g, h3⟩

theorem dense_Ysh : Dense (Ysh p : Set (YY p)) := (lemma3b_dense (p := p)).preimage isOpenMap_theta

theorem IsConvBasis.chom_ext {ι F : Type} [Group F] [TopologicalSpace F] {b : ι → F}
    (hb : IsConvBasis p b) {χ ψ : CHom F (ZMod p)} (h : ∀ i, χ.1 (b i) = ψ.1 (b i)) (u : F) :
    χ.1 u = ψ.1 u :=
  congrArg Multiplicative.toAdd (DFunLike.congr_fun (hb.hom_ext (φ := CHom.toHom χ)
    (ψ := CHom.toHom ψ) fun i => congrArg Multiplicative.ofAdd (h i)) u)

namespace Choice

variable (d : Choice p)

/-- The equation `θ(y) = ∑ ε_{m,s}(y) δ_m` of the proof of Lemma 10, in the form that is used: if the
coefficients `ε_{m,1}(s⁻¹(y))` are 0, then `θ(y) = 1`. -/
theorem theta_eq_one_of_coeff {ε : ℕ → CHom (YY p) (ZMod p)}
    (hε : ∀ m j, (ε m).1 (d.b j) = if j = Sum.inr (m, 1) then 1 else 0) {y : YY p}
    (h : ∀ m s, (ε m).1 (Sf d.basis_b s⁻¹ y) = 0) : theta p y = 1 := by
  obtain ⟨hP1, hP2, hP3⟩ := lemma3b (p := p)
  refine eq_one_of_chom hP1 hP2 hP3 fun ψ => ?_
  have hfin : {m | ψ.1 (d.δ m) ≠ 0}.Finite := d.basis_δ.coords.fin ψ
  let ω : CHom (YY p) (ZMod p) := ∑ m ∈ hfin.toFinset, ∑ s : TT, ψ.1 (d.δ m) •
    CHom.pull (ZMod p) ((Sf d.basis_b s⁻¹ : YY p ≃ₜ* YY p) : YY p →ₜ* YY p) (ε m)
  have hω : ∀ z, ω.1 z = ∑ m ∈ hfin.toFinset, ∑ s : TT, ψ.1 (d.δ m) *
      (ε m).1 (Sf d.basis_b s⁻¹ z) := fun z => by
    change evalAt z ω = _
    simp only [ω, map_sum, map_smul]; rfl
  have h1 : ∀ z, (CHom.pull (ZMod p) thetaC ψ).1 z = ω.1 z := d.basis_b.chom_ext fun i => by
    rw [hω, CHom.pull_apply]
    change ψ.1 (theta p (d.b i)) = _
    rcases i with ⟨n, t⟩ | ⟨k, t⟩
    · rw [d.theta_w, CHom.map_one]
      refine (Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun s _ => ?_).symm
      rw [Sf_w, hε, ite_eq_right (by simp), mul_zero]
    · rw [d.theta_a]
      have h2 : ∀ m s, ψ.1 (d.δ m) * (ε m).1 (Sf d.basis_b s⁻¹ (d.b (Sum.inr (k, t)))) =
          if s = t then (if m = k then ψ.1 (d.δ k) else 0) else 0 := fun m s => by
        rw [Sf_a, hε]
        by_cases h3 : s = t
        · by_cases h4 : m = k
          · subst h3 h4; simp
          · rw [ite_eq_right (by simp [Ne.symm h4]), ite_eq_left h3, ite_eq_right h4, mul_zero]
        · rw [ite_eq_right (by simp [inv_mul_eq_one, h3]), ite_eq_right h3, mul_zero]
      simp only [h2, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      by_cases h5 : ψ.1 (d.δ k) = 0
      · rw [h5]; simp
      · rw [ite_eq_left (hfin.mem_toFinset.2 h5)]
  have h2 := h1 y
  rw [hω] at h2
  exact h2.trans (Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun s _ => by rw [h, mul_zero])

/-- The equation `π(τ_m(y)) = ζ^{ε_{m,1}(y)} π(y)` of the proof of Lemma 10. -/
theorem tau_eq {L : OpenNormalSubgroup (YY p)} (hc : ∀ g, g * d.X * g⁻¹ * d.X⁻¹ ∈ L.toSubgroup)
    (hX : d.X ^ p ∈ L.toSubgroup) {m : ℕ} {ε : CHom (YY p) (ZMod p)}
    (hε : ∀ j, ε.1 (d.b j) = if j = Sum.inr (m, 1) then 1 else 0) {τ : YY p ≃ₜ* YY p}
    (h1 : ∀ j, τ (d.b (Sum.inl j)) = d.b (Sum.inl j))
    (h2 : ∀ k s, τ (d.b (Sum.inr (k, s))) =
      (if s = 1 ∧ k = m then d.b (Sum.inl (0, 1)) else 1) * d.b (Sum.inr (k, s))) (y : YY p) :
    ((τ y : YY p) : YY p ⧸ L.toSubgroup) = (d.X : YY p ⧸ L.toSubgroup) ^ (ε.1 y).val * y := by
  have hnorm : L.toSubgroup.Normal := L.isNormal'
  have hdisc : DiscreteTopology (YY p ⧸ L.toSubgroup) :=
    inferInstanceAs (DiscreteTopology (YY p ⧸ L.toOpenSubgroup.toSubgroup))
  have hp1 : Fact (1 < p) := ⟨hp.1.one_lt⟩
  set ζ : YY p ⧸ L.toSubgroup := QuotientGroup.mk d.X with hζ
  have hζp : ζ ^ p = 1 := (QuotientGroup.eq_one_iff _).2 hX
  have hζc : ∀ q : YY p ⧸ L.toSubgroup, Commute q ζ := fun q => by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    have h3 := (QuotientGroup.eq_one_iff _).2 (hc g)
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
      QuotientGroup.mk_inv, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h3
    exact h3
  let φ1 : YY p →ₜ* YY p ⧸ L.toSubgroup :=
    ⟨(QuotientGroup.mk' L.toSubgroup).comp τ.toMulEquiv.toMonoidHom,
      QuotientGroup.continuous_mk.comp τ.continuous_toFun⟩
  let φ2 : YY p →ₜ* YY p ⧸ L.toSubgroup :=
    { toFun := fun y => ζ ^ (ε.1 y).val * y
      map_one' := by rw [CHom.map_one, ZMod.val_zero, pow_zero, one_mul]; rfl
      map_mul' := fun a b => by
        rw [CHom.map_mul, ZMod.val_add, ← pow_eq_pow_mod _ hζp, pow_add, QuotientGroup.mk_mul]
        exact ((hζc (a : YY p ⧸ L.toSubgroup)).pow_right _).symm.mul_mul_mul_comm _ _
      continuous_toFun := by
        have h3 : Continuous fun y : YY p => ζ ^ (ε.1 y).val :=
          (continuous_of_discreteTopology (f := fun c : ZMod p => ζ ^ c.val)).comp ε.2.1
        exact h3.mul QuotientGroup.continuous_mk }
  have h3 : φ1 = φ2 := d.basis_b.hom_ext fun i => by
    change ((τ (d.b i) : YY p) : YY p ⧸ L.toSubgroup) = ζ ^ (ε.1 (d.b i)).val * (d.b i : YY p)
    rw [hε]
    rcases i with j | ⟨k, s⟩
    · rw [h1, ite_eq_right (by simp), ZMod.val_zero, pow_zero, one_mul]
    · rw [h2]
      by_cases h4 : s = 1 ∧ k = m
      · rw [ite_eq_left h4, ite_eq_left (by rw [h4.1, h4.2]), ZMod.val_one, pow_one, d.b_X]; rfl
      · rw [ite_eq_right h4, ite_eq_right (by simpa [and_comm] using h4), ZMod.val_zero, pow_zero]; rfl
  exact DFunLike.congr_fun h3 y

/-- The elements `q(y) y⁻¹`. -/
theorem comm_Q_mem (q : d.Q) (y : YY p) : ((q.1 y * y⁻¹ : YY p) : EE p) ∈ Y0 p := by
  rw [← theta_eq_one, map_mul, map_inv, theta_Q, mul_inv_cancel]

theorem comm_Q_eq (i : Bool) (q : d.Q) (y : Ysh p) :
    d.qq i q * d.ee i (yM y) * (d.qq i q)⁻¹ * (d.ee i (yM y))⁻¹ =
      d.j0 i ⟨_, d.comm_Q_mem q y.1⟩ := by
  rw [qq_conj, ← map_inv, ← map_mul]; rfl

/-- **Lemma 10.** -/
theorem lemma10 {K : Subgroup d.GG} [hKn : K.Normal] (hK : IsClosed (K : Set d.GG)) (hne : K ≠ ⊤)
    {i : Bool} {y : Ysh p} (hy : d.ee i (yM y) ∈ K) : ((y : YY p) : EE p) ∈ Y0 p := by
  have hX : d.ee i d.X1 ∉ K := fun h => hne ((Subgroup.eq_top_iff' _).2 fun g => by
    have : T3Space (d.GG ⧸ K) := QuotientGroup.instT3Space (hN := hK)
    exact (QuotientGroup.eq_one_iff g).1 (d.lemma8_X (QuotientGroup.mk' K)
      QuotientGroup.continuous_mk ((QuotientGroup.eq_one_iff _).2 h) g))
  let K0 : Subgroup (YY p) := (K.comap (d.j0 i)).map (Subgroup.inclusion (Y0_le p))
  have hK0c : IsClosed (K0 : Set (YY p)) :=
    (((hK.preimage (d.isOpenEmbedding_j0 i).continuous).isCompact).image
      (continuous_inclusion (Y0_le p))).isClosed
  have hK0n : K0.Normal := ⟨fun k hk g => by
    have hc : IsClosed {g : YY p | g * k * g⁻¹ ∈ K0} :=
      hK0c.preimage ((continuous_id.mul continuous_const).mul continuous_inv)
    refine closure_minimal ?_ hc (dense_Ysh (p := p) g)
    intro g hg
    obtain ⟨u, hu, rfl⟩ := hk
    refine ⟨⟨g * u * (g : EE p)⁻¹, (inferInstance : (Y0 p).Normal).conj_mem _ u.2 _⟩, ?_, rfl⟩
    have h1 := hKn.conj_mem _ hu (d.ee i (yM ⟨g, hg⟩))
    change d.ee i (yM ⟨g, hg⟩) * d.ee i (y0M u) * (d.ee i (yM ⟨g, hg⟩))⁻¹ ∈ K at h1
    rw [← map_mul, ← map_inv, ← map_mul] at h1
    exact h1⟩
  have hX0 : d.X ∉ K0 := by
    rintro ⟨u, hu, h1⟩
    refine hX ?_
    have h2 : y0M u = d.X1 := Subtype.ext (congrArg (fun y : YY p => (y : EE p)) h1)
    rw [← h2]; exact hu
  obtain ⟨L, hL1, hL2, hL3, hL4⟩ := exists_central_open proP_YY hK0c hX0
  have hnorm : L.toSubgroup.Normal := L.isNormal'
  choose ε hε using fun m => d.basis_b.exists_eps (Sum.inr (m, 1))
  have key : ∀ y : Ysh p, d.ee i (yM y) ∈ K → ∀ m, (ε m).1 y.1 = 0 := fun y hy m => by
    obtain ⟨τ, hτ, h1, h2⟩ := lemma7b d.basis_b m
    have h3 : d.qq i ⟨τ, hτ⟩ * d.ee i (yM y) * (d.qq i ⟨τ, hτ⟩)⁻¹ * (d.ee i (yM y))⁻¹ ∈ K :=
      mul_mem (hKn.conj_mem _ hy _) (inv_mem hy)
    rw [comm_Q_eq] at h3
    have h4 : τ y.1 * (y.1)⁻¹ ∈ L.toSubgroup := hL1 ⟨_, h3, rfl⟩
    have h5 := (QuotientGroup.eq_one_iff _).2 h4
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, mul_inv_eq_one, d.tau_eq hL3 hL4 (hε m) h1 h2,
      mul_eq_right] at h5
    have h6 : orderOf (d.X : YY p ⧸ L.toSubgroup) = p := orderOf_eq_prime
      ((QuotientGroup.eq_one_iff _).2 hL4) fun h => hL2 ((QuotientGroup.eq_one_iff _).1 h)
    have h7 := orderOf_dvd_of_pow_eq_one h5
    rw [h6] at h7
    exact (ZMod.val_eq_zero _).1 (Nat.eq_zero_of_dvd_of_lt h7 (ZMod.val_lt _))
  rw [← theta_eq_one]
  refine d.theta_eq_one_of_coeff hε fun m s => ?_
  refine key (d.act ⟨_, Sf_mem d.basis_b s⁻¹⟩ y) ?_ m
  rw [← qq_conj]
  exact hKn.conj_mem _ hy _

end Choice

end InnerAutomorphismsNotClosed
