import Conjectures.InnerAutomorphismsNotClosed.Simple

/-!
# A simple group whose inner automorphisms do not form a closed subgroup

Let `𝒮` be the class of the totally disconnected locally compact Hausdorff groups that are
non-discrete, compactly generated and topologically simple (`InS`).  Problem 5.4 of Caprace and Monod
asks whether there is a group `S` in `𝒮` such that `Inn(S)` is not closed in `Aut(S)`, with the
Braconnier topology on `Aut(S)`.

* `exists_inner_not_closed`: for every odd prime `p` there are a second countable group `S` in `𝒮`
  and a sequence `s_m` in `S` without a convergent subsequence such that `Ad(s_m) → 1` in `Aut(S)`,
  and `Inn(S)` is not closed in `Aut(S)`.
* `theorem_one`: Theorem 1 of the written proof, which is the case `p = 3`.
* `problem_5_4`: the answer to Problem 5.4.
* `remark_one`, `remark_two`: the first two remarks after the proof.

No published theorem is assumed.  The definitions of `InS`, `Ad` and `Inn` are the same as in the
development for sticky subgroups; they are repeated here such that the two developments are
independent.
-/

namespace InnerAutomorphismsNotClosed

open Filter Topology
open FreeProPPerfectAutomorphisms FreeProPCommensuratorRank

/-- The class `𝒮`: the totally disconnected locally compact Hausdorff groups that are non-discrete,
compactly generated and topologically simple. -/
structure InS (G : Type) [Group G] [TopologicalSpace G] : Prop where
  isTopologicalGroup : IsTopologicalGroup G
  t2 : T2Space G
  totallyDisconnected : TotallyDisconnectedSpace G
  locallyCompact : LocallyCompactSpace G
  nondiscrete : ¬DiscreteTopology G
  compactlyGenerated : ∃ K : Set G, IsCompact K ∧ Subgroup.closure K = ⊤
  nontrivial : Nontrivial G
  topologicallySimple : ∀ N : Subgroup G, N.Normal → IsClosed (N : Set G) → N = ⊥ ∨ N = ⊤

section General

variable {S : Type} [Group S] [TopologicalSpace S] [IsTopologicalGroup S] [T2Space S]

/-- If the centre of `S` is trivial and `Ad(s_m) → 1`, then the limit of a convergent subsequence of
`s_m` is 1. -/
theorem eq_one_of_tendsto (hc : Subgroup.center S = ⊥) {s : ℕ → S}
    (hs : Tendsto (fun m => Ad S (s m)) atTop (𝓝 1)) {φ : ℕ → ℕ} (hφ : StrictMono φ) {x : S}
    (hx : Tendsto (s ∘ φ) atTop (𝓝 x)) : x = 1 := by
  refine Ad_injective hc (Eq.trans (ContinuousMulEquiv.ext fun y => ?_) (map_one _).symm)
  have h1 : Tendsto (fun m => Ad S (s (φ m)) y) atTop (𝓝 (Ad S x y)) :=
    (hx.mul tendsto_const_nhds).mul hx.inv
  exact tendsto_nhds_unique h1
    (((continuous_aut_apply y).tendsto 1).comp (hs.comp hφ.tendsto_atTop))

omit [T2Space S] in
/-- If the centre `Z` of `S` is trivial and the image of a sequence in `S / Z` is contained in a compact
set, then the sequence has a convergent subsequence. -/
theorem exists_subseq_of_center [FirstCountableTopology S] (hc : Subgroup.center S = ⊥) {s : ℕ → S}
    {T : Set (S ⧸ Subgroup.center S)} (hT : IsCompact T)
    (hs : ∀ m, (s m : S ⧸ Subgroup.center S) ∈ T) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ x, Tendsto (s ∘ φ) atTop (𝓝 x) := by
  obtain ⟨q, -, φ, hφ, h⟩ := hT.tendsto_subseq hs
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  refine ⟨φ, hφ, x, fun V hV => ?_⟩
  rw [QuotientGroup.nhds_eq] at h
  refine mem_map.2 (mem_of_superset (h (image_mem_map hV)) fun m hm => ?_)
  obtain ⟨v, hv, h1⟩ := hm
  have h2 := QuotientGroup.eq.1 h1
  rw [hc, Subgroup.mem_bot, inv_mul_eq_one] at h2
  exact (h2 ▸ hv : s (φ m) ∈ V)

end General

variable {p : ℕ} [hp : Fact p.Prime]

/-- The simple quotient `S = G / K` and the sequence of the written proof. -/
theorem exists_simple_quotient (h2 : p ≠ 2) :
    ∃ (S : Type) (_ : Group S) (_ : TopologicalSpace S) (_ : IsTopologicalGroup S),
      InS S ∧ SecondCountableTopology S ∧ Subgroup.center S = ⊥ ∧
      ∃ s : ℕ → S, Tendsto (fun m => Ad S (s m)) atTop (𝓝 1) ∧ ∃ W ∈ 𝓝 (1 : S), ∀ m, s m ∉ W := by
  obtain ⟨d⟩ := nonempty_choice (p := p) h2
  obtain ⟨K, hKn, hKc, hKt, hKmax⟩ := d.exists_maximal_closed
  have hT3 : T3Space (d.GG ⧸ K) := QuotientGroup.instT3Space (hN := hKc)
  let π : d.GG →* d.GG ⧸ K := QuotientGroup.mk' K
  have hπc : Continuous π := QuotientGroup.continuous_mk
  have hπo : IsOpenMap π := QuotientGroup.isOpenMap_coe
  have hπs : Function.Surjective π := QuotientGroup.mk'_surjective K
  have hj : Continuous (π.comp (d.j0 true)) := hπc.comp (d.isOpenEmbedding_j0 true).continuous
  have hjo : IsOpenMap (π.comp (d.j0 true)) := hπo.comp (d.isOpenEmbedding_j0 true).isOpenMap
  have hna : NonarchimedeanGroup (d.GG ⧸ K) := nonarchimedean_of_open hj hjo
  have hnt : Nontrivial (d.GG ⧸ K) := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact hKt ((Subgroup.eq_top_iff' K).2 fun g =>
      (QuotientGroup.eq_one_iff g).1 (Subsingleton.elim _ _))
  have hsimple : ∀ N : Subgroup (d.GG ⧸ K), N.Normal → IsClosed (N : Set (d.GG ⧸ K)) →
      N = ⊥ ∨ N = ⊤ := fun N hN hNc => by
    have h1 : K ≤ N.comap π := fun k hk => by
      rw [Subgroup.mem_comap, show π k = 1 from (QuotientGroup.eq_one_iff k).2 hk]
      exact one_mem N
    rcases hKmax (N.comap π) (hN.comap π) (hNc.preimage hπc) h1 with h | h
    · refine Or.inl ((Subgroup.eq_bot_iff_forall _).2 fun x hx => ?_)
      obtain ⟨g, rfl⟩ := hπs x
      exact (QuotientGroup.eq_one_iff g).2 (h ▸ hx)
    · refine Or.inr ((Subgroup.eq_top_iff' _).2 fun x => ?_)
      obtain ⟨g, rfl⟩ := hπs x
      exact (h ▸ Subgroup.mem_top g : g ∈ N.comap π)
  have hcenter : Subgroup.center (d.GG ⧸ K) = ⊥ := by
    refine (hsimple _ inferInstance ?_).resolve_right fun h => ?_
    · have h1 : ((Subgroup.center (d.GG ⧸ K) : Subgroup _) : Set (d.GG ⧸ K)) =
          ⋂ y, {x | y * x = x * y} := by
        ext x; simp [Subgroup.mem_center_iff]
      rw [h1]
      exact isClosed_iInter fun y =>
        isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)
    · refine hKt ((Subgroup.eq_top_iff' K).2 fun g => (QuotientGroup.eq_one_iff g).1 ?_)
      refine d.lemma8_comm π hπc (fun a b => ?_) g
      exact (Subgroup.mem_center_iff.1 (h ▸ Subgroup.mem_top (π a) :
        π a ∈ Subgroup.center (d.GG ⧸ K)) (π b)).symm
  obtain ⟨y, hy, hy0⟩ := exists_seq (p := p)
  let z : ℕ → d.GG := fun m => d.ee true (yM (y m))
  have hz : Tendsto z atTop (d.FY true) := tendsto_map.comp hy
  have hconj : ∀ w : ℕ → d.GG, Tendsto w atTop (d.FY true) → ∀ x : d.GG ⧸ K,
      Tendsto (fun q : ℕ × (d.GG ⧸ K) => π (w q.1) * q.2 * (π (w q.1))⁻¹) (atTop ×ˢ 𝓝 x) (𝓝 x) := by
    intro w hw x
    obtain ⟨g, rfl⟩ := hπs x
    have h1 : 𝓝 (π g) = map π (𝓝 g) := QuotientGroup.nhds_eq K g
    have h3 := (d.tendsto_conj g).comp (hw.prodMap (tendsto_id (x := 𝓝 g)))
    have h4 : (atTop : Filter ℕ) ×ˢ map π (𝓝 g) = map (Prod.map id π) (atTop ×ˢ 𝓝 g) := by
      rw [← prod_map_map_eq', map_id]
    rw [h1, h4, tendsto_map'_iff]
    refine (tendsto_map.comp h3).congr fun q => ?_
    change π (w q.1 * q.2 * (w q.1)⁻¹) = π (w q.1) * π q.2 * (π (w q.1))⁻¹
    rw [map_mul, map_mul, map_inv]
  have hAd : Tendsto (fun m => Ad (d.GG ⧸ K) (π (z m))) atTop (𝓝 1) := by
    refine tendsto_aut (hconj z hz) fun x => ?_
    refine (hconj (fun m => (z m)⁻¹) (d.tendsto_inv_FY.comp hz) x).congr fun q => ?_
    rw [← map_inv (Ad _), Ad_apply, map_inv π]
  have hW : Set.range (π.comp (d.j0 true)) ∈ 𝓝 (1 : d.GG ⧸ K) :=
    hjo.isOpen_range.mem_nhds ⟨1, map_one _⟩
  have hzW : ∀ m, π (z m) ∉ Set.range (π.comp (d.j0 true)) := by
    rintro m ⟨u, hu⟩
    have h1 : (d.j0 true u)⁻¹ * z m ∈ K := QuotientGroup.eq.1 hu
    have h3 : (d.j0 true u)⁻¹ * z m =
        d.ee true (yM (⟨_, Choice.mem_Ysh_of_mem_Y0 u.2⟩⁻¹ * y m)) := by
      rw [map_mul, map_inv, map_mul, map_inv]; rfl
    rw [h3] at h1
    have h4 := mul_mem u.2 (d.lemma10 hKc hKt h1)
    refine hy0 m ?_
    change (u : EE p) * ((u : EE p)⁻¹ * ((y m : YY p) : EE p)) ∈ Y0 p at h4
    rwa [mul_inv_cancel_left] at h4
  have hgen : ∃ T : Set (d.GG ⧸ K), IsCompact T ∧ Subgroup.closure T = ⊤ := by
    obtain ⟨T, hT, hTc⟩ := d.exists_compact
    refine ⟨π '' T, hT.image hπc, ?_⟩
    rw [← MonoidHom.map_closure, hTc, ← MonoidHom.range_eq_map, MonoidHom.range_eq_top.2 hπs]
  have hnd : ¬DiscreteTopology (d.GG ⧸ K) := fun hd => by
    obtain ⟨T, hT, hTc⟩ := hgen
    have h1 : ∀ x : d.GG ⧸ K, ∀ᶠ m in atTop, π (z m) * x * (π (z m))⁻¹ = x := fun x => by
      have h3 := ((continuous_aut_apply x).tendsto 1).comp hAd
      exact h3.eventually ((isOpen_discrete ({x} : Set (d.GG ⧸ K))).mem_nhds rfl)
    obtain ⟨m, hm⟩ := ((hT.finite_of_discrete.eventually_all).2 fun x _ => h1 x).exists
    have h4 : (⊤ : Subgroup (d.GG ⧸ K)) ≤ Subgroup.centralizer {π (z m)} := by
      rw [← hTc, Subgroup.closure_le]
      intro x hx
      refine Subgroup.mem_centralizer_singleton_iff.2 ?_
      exact (mul_inv_eq_iff_eq_mul.1 (hm x hx)).symm
    have h5 : π (z m) ∈ Subgroup.center (d.GG ⧸ K) := Subgroup.mem_center_iff.2 fun x =>
      Subgroup.mem_centralizer_singleton_iff.1 (h4 (Subgroup.mem_top x))
    rw [hcenter, Subgroup.mem_bot] at h5
    exact hzW m ⟨1, (map_one _).trans h5.symm⟩
  exact ⟨d.GG ⧸ K, inferInstance, inferInstance, inferInstance,
    { isTopologicalGroup := inferInstance
      t2 := inferInstance
      totallyDisconnected := inferInstance
      locallyCompact := inferInstance
      nondiscrete := hnd
      compactlyGenerated := hgen
      nontrivial := hnt
      topologicallySimple := hsimple }, inferInstance, hcenter, fun m => π (z m), hAd, _, hW, hzW⟩

/-- For every odd prime `p` the construction gives a group as in Theorem 1. -/
theorem exists_inner_not_closed (h2 : p ≠ 2) :
    ∃ (S : Type) (_ : Group S) (_ : TopologicalSpace S) (_ : IsTopologicalGroup S),
      InS S ∧ SecondCountableTopology S ∧
      (∃ s : ℕ → S, Tendsto (fun m => Ad S (s m)) atTop (𝓝 1) ∧
        ∀ φ : ℕ → ℕ, StrictMono φ → ∀ x : S, ¬Tendsto (s ∘ φ) atTop (𝓝 x)) ∧
      ¬IsClosed (Inn S : Set (S ≃ₜ* S)) := by
  obtain ⟨S, _, _, _, hS, hS2, hc, s, hs, W, hW, hsW⟩ := exists_simple_quotient (p := p) h2
  have := hS.t2
  have := hS.locallyCompact
  refine ⟨S, _, _, _, hS, hS2, ⟨s, hs, fun φ hφ x hx => ?_⟩, not_isClosed_Inn hc hs hW hsW⟩
  rw [eq_one_of_tendsto hc hs hφ hx] at hx
  obtain ⟨m, hm⟩ := (hx.eventually hW).exists
  exact hsW _ hm

/-- **Theorem 1.**  There are a second countable group `S` in `𝒮` and a sequence `s_m` in `S` such that
`Ad(s_m)` converges to 1 in `Aut(S)` and no subsequence of `s_m` converges in `S`.  In particular,
`Inn(S)` is not closed in `Aut(S)`. -/
theorem theorem_one :
    ∃ (S : Type) (_ : Group S) (_ : TopologicalSpace S) (_ : IsTopologicalGroup S),
      InS S ∧ SecondCountableTopology S ∧
      (∃ s : ℕ → S, Tendsto (fun m => Ad S (s m)) atTop (𝓝 1) ∧
        ∀ φ : ℕ → ℕ, StrictMono φ → ∀ x : S, ¬Tendsto (s ∘ φ) atTop (𝓝 x)) ∧
      ¬IsClosed (Inn S : Set (S ≃ₜ* S)) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact exists_inner_not_closed (p := 3) (by decide)

/-- The answer to Problem 5.4 of Caprace and Monod: there is a group `S` in `𝒮` such that `Inn(S)` is not
closed in `Aut(S)`. -/
theorem problem_5_4 :
    ∃ (S : Type) (_ : Group S) (_ : TopologicalSpace S) (_ : IsTopologicalGroup S),
      InS S ∧ ¬IsClosed (Inn S : Set (S ≃ₜ* S)) := by
  obtain ⟨S, h1, h2, h3, h4, -, -, h5⟩ := theorem_one
  exact ⟨S, h1, h2, h3, h4, h5⟩

/-- **Remark (1).**  There are a second countable group `S` in `𝒮` and an asymptotically central sequence
`s_m` in `S`, which means that `Ad(s_m) → 1`, such that the image of the sequence in the quotient of `S`
by its centre is not relatively compact.  The centre of `S` is trivial and `S` is not Ad-closed. -/
theorem remark_one :
    ∃ (S : Type) (_ : Group S) (_ : TopologicalSpace S) (_ : IsTopologicalGroup S),
      InS S ∧ SecondCountableTopology S ∧ Subgroup.center S = ⊥ ∧
      (∃ s : ℕ → S, Tendsto (fun m => Ad S (s m)) atTop (𝓝 1) ∧
        ¬∃ T : Set (S ⧸ Subgroup.center S), IsCompact T ∧ ∀ m, (s m : S ⧸ Subgroup.center S) ∈ T) ∧
      ¬IsClosed (Inn S : Set (S ≃ₜ* S)) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨S, _, _, _, hS, hS2, hc, s, hs, W, hW, hsW⟩ := exists_simple_quotient (p := 3) (by decide)
  have := hS.t2
  have := hS.locallyCompact
  refine ⟨S, _, _, _, hS, hS2, hc, ⟨s, hs, ?_⟩, not_isClosed_Inn hc hs hW hsW⟩
  rintro ⟨T, hT, hsT⟩
  obtain ⟨φ, hφ, x, hx⟩ := exists_subseq_of_center hc hT hsT
  rw [eq_one_of_tendsto hc hs hφ hx] at hx
  obtain ⟨m, hm⟩ := (hx.eventually hW).exists
  exact hsW _ hm

/-- **Remark (2).**  If `Inn(S)` is not closed in `Aut(S)`, then it is a proper dense normal subgroup of
its closure. -/
theorem remark_two {S : Type} [Group S] [TopologicalSpace S] [IsTopologicalGroup S]
    [LocallyCompactSpace S] (h : ¬IsClosed (Inn S : Set (S ≃ₜ* S))) :
    let H := (Inn S).subgroupOf (Inn S).topologicalClosure
    H.Normal ∧ H ≠ ⊤ ∧ Dense (H : Set (Inn S).topologicalClosure) := by
  refine ⟨inferInstance, fun h1 => h ?_, fun x => (closure_subtype
    (p := (· ∈ (Inn S).topologicalClosure))).2 (closure_mono ?_ x.2)⟩
  · rw [Subgroup.subgroupOf_eq_top] at h1
    rw [le_antisymm (Subgroup.le_topologicalClosure _) h1]
    exact Subgroup.isClosed_topologicalClosure _
  · exact fun α hα => ⟨⟨α, Subgroup.le_topologicalClosure _ hα⟩, hα, rfl⟩

end InnerAutomorphismsNotClosed

/-! ### Supplements -/

namespace InnerAutomorphismsNotClosed

open Filter Topology
open FreeProPPerfectAutomorphisms FreeProPCommensuratorRank

/-- A group with a convergent basis has the lifting property.  So `isConvBasis_of_dual` and
`exists_convBasis_extending` apply to every free pro-`p` group, as stated in (F3). -/
theorem IsConvBasis.liftP {p : ℕ} [Fact p.Prime] {ι F : Type} [Group F] [TopologicalSpace F] {x : ι → F}
    (hx : IsConvBasis p x) : LiftP p F := by
  intro P Q _ _ _ _ _ _ _ hP π hπ f
  classical
  let s : Q → P := fun q => if q = 1 then 1 else (hπ q).choose
  have hs : ∀ q, π (s q) = q := fun q => by
    by_cases h : q = 1
    · simp [s, h]
    · simp only [s, ite_eq_right h]; exact (hπ q).choose_spec
  have h1 : Tendsto (fun i => f (x i)) cofinite (𝓝 1) := by
    have := (f.continuous_toFun.tendsto 1).comp hx.tendsto
    rwa [show f.toFun 1 = 1 from map_one f] at this
  have h2 : Tendsto (fun i => s (f (x i))) cofinite (𝓝 1) := by
    have h3 : Tendsto s (𝓝 1) (𝓝 1) := by
      have := (continuous_of_discreteTopology (f := s)).tendsto 1
      rwa [show s 1 = 1 by simp [s]] at this
    exact h3.comp h1
  have hPP : ProP p P := ProP.of_finite hP
  obtain ⟨g, hg⟩ := hx.exists_hom hPP _ h2
  refine ⟨g, fun u => ?_⟩
  let π' : P →ₜ* Q := ⟨π, continuous_of_discreteTopology⟩
  have h4 : π'.comp g = f := hx.hom_ext fun i => by
    change π (g (x i)) = f (x i)
    rw [hg, hs]
  exact DFunLike.congr_fun h4 u

/-- The sets that define the Braconnier topology in the written proof form a basis of neighbourhoods
of 1 in `Aut(S)`. -/
theorem hasBasis_nhds_one_braconnier {S : Type} [Group S] [TopologicalSpace S] [IsTopologicalGroup S] :
    (𝓝 (1 : S ≃ₜ* S)).HasBasis (fun q : Set S × Set S => IsCompact q.1 ∧ q.2 ∈ 𝓝 (1 : S))
      fun q => {α | ∀ g ∈ q.1, α g * g⁻¹ ∈ q.2 ∧ α⁻¹ g * g⁻¹ ∈ q.2} := by
  have h0 : (𝓝 (ContinuousMap.id S)).HasBasis
      (fun q : Set S × Set S => IsCompact q.1 ∧ q.2 ∈ 𝓝 (1 : S))
      fun q => {f | ∀ g ∈ q.1, f g * g⁻¹ ∈ q.2} := by
    let _ := IsTopologicalGroup.rightUniformSpace S
    have : IsRightUniformGroup S := ⟨rfl⟩
    have h1 : (uniformity S).HasBasis (fun W : Set S => W ∈ 𝓝 (1 : S))
        fun W => {q : S × S | q.2 * q.1⁻¹ ∈ W} := by
      rw [IsRightUniformGroup.uniformity_eq]
      exact (𝓝 (1 : S)).basis_sets.comap _
    exact nhds_basis_uniformity' h1.compactConvergenceUniformity
  rw [nhds_induced, nhds_prod_eq]
  refine ((h0.prod h0).comap _).to_hasBasis ?_ ?_
  · rintro ⟨⟨K, V⟩, L, W⟩ ⟨⟨hK, hV⟩, hL, hW⟩
    exact ⟨(K ∪ L, V ∩ W), ⟨hK.union hL, inter_mem hV hW⟩, fun α hα =>
      ⟨fun g hg => (hα g (Or.inl hg)).1.1, fun g hg => (hα g (Or.inr hg)).2.2⟩⟩
  · rintro ⟨K, W⟩ h
    exact ⟨((K, W), K, W), ⟨h, h⟩, fun α hα g hg => ⟨hα.1 g hg, hα.2 g hg⟩⟩

end InnerAutomorphismsNotClosed
