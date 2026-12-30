import Conjectures.AmenableNonElementaryGroup.Amenable

/-!
# Extensions of amenable groups

`Amenable.of_extension`: an extension of amenable totally disconnected locally compact groups is
amenable.
-/

namespace AmenableNonElementaryGroup

open Topology Filter Pointwise

universe u v

section Vectors

variable {G X : Type*} [Group G] [MulAction G X]

theorem mapDomain_smul_eq_self {w : X →₀ ℝ} {s : G} (h : ∀ x, w (s • x) = w x) :
    w.mapDomain (s • ·) = w := by
  ext x
  have := Finsupp.mapDomain_apply_of_injective (MulAction.injective s) w (s⁻¹ • x)
  simp only [smul_inv_smul] at this
  rw [this, ← h, smul_inv_smul]

theorem mapDomain_smul_smul (w : X →₀ ℝ) (s t : G) :
    (w.mapDomain (t • ·)).mapDomain (s • ·) = w.mapDomain ((s * t) • ·) := by
  rw [← Finsupp.mapDomain_comp]
  congr 1
  ext x
  exact (mul_smul s t x).symm

theorem mapDomain_smul_congr {w : X →₀ ℝ} {s t : G} (h : ∀ x ∈ w.support, s • x = t • x) :
    w.mapDomain (s • ·) = w.mapDomain (t • ·) := Finsupp.mapDomain_congr h

/-- Averaging a finitely supported probability vector over a subgroup with finite orbits. -/
theorem exists_average {S : Subgroup G} (hS : FinOrb S X) {w : X →₀ ℝ} (hw : IsProb w) :
    ∃ ψ : X →₀ ℝ, IsProb ψ ∧ (∀ s ∈ S, ψ.mapDomain (s • ·) = ψ) ∧
      ∀ (g : G) (ε : ℝ), (∀ s ∈ S, n1 (w.mapDomain ((s⁻¹ * g * s) • ·) - w) ≤ ε) →
        n1 (ψ.mapDomain (g • ·) - ψ) ≤ ε := by
  classical
  let S₁ : Subgroup S := ⨅ x : w.support, MulAction.stabilizer S (x : X)
  have h1 : S₁.FiniteIndex := by
    refine Subgroup.finiteIndex_iInf fun x => ⟨?_⟩
    rw [MulAction.index_stabilizer]
    have := hS x
    exact (Set.ncard_pos this).2 ⟨_, MulAction.mem_orbit_self _⟩ |>.ne'
  have : Fintype (S ⧸ S₁) := Fintype.ofFinite _
  let r : S ⧸ S₁ → G := fun c => (c.out : G)
  let n : ℝ := Fintype.card (S ⧸ S₁)
  have hn : 0 < n := Nat.cast_pos.2 Fintype.card_pos
  let ψ : X →₀ ℝ := n⁻¹ • ∑ c, w.mapDomain (r c • ·)
  have hψ : ∀ g : G, ψ.mapDomain (g • ·) = n⁻¹ • ∑ c, w.mapDomain ((g * r c) • ·) := by
    intro g
    have : ψ.mapDomain (g • ·) = Finsupp.lmapDomain ℝ ℝ (g • ·) ψ := rfl
    rw [this, map_smul, map_sum]
    congr 1
    exact Finset.sum_congr rfl fun c _ => mapDomain_smul_smul _ _ _
  refine ⟨ψ, ⟨fun x => ?_, ?_⟩, fun s hs => ?_, fun g ε hg => ?_⟩
  · simp only [ψ, Finsupp.smul_apply, Finsupp.finsetSum_apply, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 hn.le)
      (Finset.sum_nonneg fun c _ => (hw.mapDomain _).nonneg x)
  · have : pair ψ (fun _ => 1) = n⁻¹ * pair (∑ c, w.mapDomain (r c • ·)) fun _ => 1 := by
      simp only [ψ]
      rw [pair, Finsupp.sum_smul_index' (by simp), pair, Finsupp.mul_sum]
      simp
    rw [this, pair_sum, Finset.sum_congr rfl fun c _ => (hw.mapDomain (r c • ·)).sum]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ hn.ne'
  · rw [hψ]
    simp only [ψ]
    congr 1
    refine Fintype.sum_equiv (MulAction.toPerm (⟨s, hs⟩ : S)) _ _ fun c => ?_
    refine mapDomain_smul_congr fun x hx => ?_
    have h2 : (((⟨s, hs⟩ : S) • c).out : S ⧸ S₁) = ((⟨s, hs⟩ * c.out : S) : S ⧸ S₁) := by
      rw [QuotientGroup.out_eq']
      conv_lhs => rw [← QuotientGroup.out_eq' c]
      rfl
    have h3 := QuotientGroup.eq.1 h2
    have h4 : ((((⟨s, hs⟩ : S) • c).out)⁻¹ * (⟨s, hs⟩ * c.out)) • x = x :=
      Subgroup.mem_iInf.1 h3 ⟨x, hx⟩
    rw [mul_smul, inv_smul_eq_iff] at h4
    exact h4
  · have : ψ.mapDomain (g • ·) - ψ =
        n⁻¹ • ∑ c, (w.mapDomain ((g * r c) • ·) - w.mapDomain (r c • ·)) := by
      rw [hψ, Finset.sum_sub_distrib, smul_sub]
    rw [this, n1_smul, abs_of_pos (inv_pos.2 hn), inv_mul_le_iff₀ hn]
    refine (n1_sum_le _ _).trans ?_
    have h5 : ∀ c, n1 (w.mapDomain ((g * r c) • ·) - w.mapDomain (r c • ·)) ≤ ε := by
      intro c
      have h6 : w.mapDomain ((g * r c) • ·) - w.mapDomain (r c • ·) =
          (w.mapDomain (((r c)⁻¹ * g * r c) • ·) - w).mapDomain (r c • ·) := by
        change _ = Finsupp.lmapDomain ℝ ℝ (r c • ·) _
        rw [map_sub]
        simp only [Finsupp.lmapDomain_apply, mapDomain_smul_smul]
        group
      rw [h6, n1_mapDomain_of_injective (MulAction.injective _)]
      exact hg _ c.out.2
    refine (Finset.sum_le_sum fun c _ => h5 c).trans ?_
    simp [n]

end Vectors

section Extension

variable {G : Type u} [Group G] [TopologicalSpace G] {Q : Type v} [Group Q] [TopologicalSpace Q]

/-- An extension of amenable groups is amenable. -/
theorem Amenable.of_extension [TDLC G] [IsTopologicalGroup Q] [T2Space Q] (q : G →* Q)
    (hq : IsOpenQuotientMap q) (hN : Amenable q.ker) (hQ : Amenable Q) : Amenable G := by
  classical
  obtain ⟨U, hU, hUc, -⟩ := exists_compactOpen (Filter.univ_mem : Set.univ ∈ 𝓝 (1 : G))
  rw [amenable_iff hU hUc]
  have hNc : IsClosed (q.ker : Set G) := isClosed_singleton.preimage hq.continuous
  have hV : IsOpen (U.subgroupOf q.ker : Set q.ker) := hU.preimage continuous_subtype_val
  have hVc : IsCompact (U.subgroupOf q.ker : Set q.ker) :=
    hNc.isClosedEmbedding_subtypeVal.isCompact_preimage hUc
  rw [amenable_iff hV hVc] at hN
  have hW : IsOpen (U.map q : Set Q) := isOpen_map hq.isOpenMap hU
  have hWc : IsCompact (U.map q : Set Q) := by
    rw [Subgroup.coe_map]; exact hUc.image hq.continuous
  rw [amenable_iff hW hWc] at hQ
  let P : Subgroup G := (U.map q).comap q
  have hP : ∀ p ∈ P, ∃ n ∈ q.ker, ∃ u ∈ U, p = n * u := by
    rintro p ⟨u, hu, h⟩
    exact ⟨p * u⁻¹, by rw [MonoidHom.mem_ker, map_mul, map_inv, h]; simp, u, hu, by simp⟩
  let j : q.ker ⧸ U.subgroupOf q.ker → G ⧸ U := Quotient.lift (fun g => ((g : G) : G ⧸ U)) (by
    intro a b hab
    have h : a⁻¹ * b ∈ U.subgroupOf q.ker := QuotientGroup.leftRel_apply.1 hab
    exact QuotientGroup.eq.2 h)
  have hj : ∀ (k : q.ker) x, j (k • x) = (k : G) • j x := by
    intro k x
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    rfl
  have hj1 : ∀ v : q.ker ⧸ U.subgroupOf q.ker →₀ ℝ, n1 (v.mapDomain j) ≤ n1 v := by
    intro v
    refine (n1_sum_le v.support fun x => Finsupp.single (j x) (v x)).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun x _ => n1_single _ _
  -- a mean on `G ⧸ U` that is invariant under `P = ker q ⬝ U`
  have hA : HasInvMean P (G ⧸ U) := by
    refine hasInvMean_of_almost_invariant fun F ε hε => ?_
    choose! ν hν υ hυ hνυ using hP
    let K : Set q.ker := (↑) ⁻¹' ⋃ p ∈ F, (fun u : G => u⁻¹ * ν p * u) '' U
    have hK : IsCompact K := by
      refine hNc.isClosedEmbedding_subtypeVal.isCompact_preimage ?_
      exact F.isCompact_biUnion fun p _ => hUc.image (by fun_prop)
    obtain ⟨w, hw, hwV, hwF⟩ := exists_almost_invariant hN (finOrb_of_compact hV hVc)
      (commensurated_of_compact_open hV hVc)
      ((finite_image_mk hV hK).toFinset.image Quotient.out) hε
    have hwK : ∀ k ∈ K, n1 (w.mapDomain (k • ·) - w) ≤ ε := by
      intro k hk
      have h1 := hwF _ (Finset.mem_image_of_mem Quotient.out
        ((finite_image_mk hV hK).mem_toFinset.2 ⟨k, hk, rfl⟩))
      convert h1 using 3
      set f := Quotient.out (k : q.ker ⧸ U.subgroupOf q.ker)
      have h2 : f⁻¹ * k ∈ U.subgroupOf q.ker := QuotientGroup.eq.1 (QuotientGroup.out_eq' _)
      conv_lhs => rw [show k = f * (f⁻¹ * k) by group, ← mapDomain_smul_smul,
        mapDomain_smul_eq_self (hwV _ h2)]
    obtain ⟨ψ, hψ, hψU, hψg⟩ := exists_average (finOrb_of_compact (S := U) hU hUc) (hw.mapDomain j)
    refine ⟨ψ, hψ, fun p hp => ?_⟩
    have h1 : ψ.mapDomain (p • ·) = ψ.mapDomain (ν p • ·) := by
      have : ψ.mapDomain (p • ·) = ψ.mapDomain ((ν p * υ p) • ·) := by
        rw [← hνυ p p.2]; rfl
      rw [this, ← mapDomain_smul_smul, hψU _ (hυ p p.2)]
    rw [h1]
    refine hψg _ _ fun s hs => ?_
    have hkm : s⁻¹ * ν p * s ∈ q.ker := by
      simpa using q.normal_ker.conj_mem _ (hν p p.2) s⁻¹
    have h2 : (w.mapDomain j).mapDomain ((s⁻¹ * ν p * s) • ·) - w.mapDomain j =
        (w.mapDomain ((⟨_, hkm⟩ : q.ker) • ·) - w).mapDomain j := by
      change _ = Finsupp.lmapDomain ℝ ℝ j _
      rw [map_sub, Finsupp.lmapDomain_apply, Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp,
        ← Finsupp.mapDomain_comp]
      congr 2
      funext x
      exact (hj ⟨_, hkm⟩ x).symm
    rw [h2]
    refine (hj1 _).trans (hwK _ ?_)
    exact Set.mem_biUnion hp ⟨s, hs, rfl⟩
  -- the mean on `G ⧸ U`
  obtain ⟨μ, hμ⟩ := hA
  obtain ⟨m, hm⟩ := hQ
  have hφ : ∀ f : G ⧸ U → ℝ, Bdd f → ∀ g g' : G, (q g : Q ⧸ U.map q) = q g' →
      μ.val (fun x => f (g • x)) = μ.val fun x => f (g' • x) := by
    intro f hf g g' h
    have hp : g⁻¹ * g' ∈ P := by
      have := QuotientGroup.eq.1 h
      rwa [← map_inv, ← map_mul] at this
    rw [← hμ ⟨_, hp⟩ _ (hf.comp (g • ·))]
    refine congrArg μ.val (funext fun x => ?_)
    change f (g • (g⁻¹ * g') • x) = _
    rw [smul_smul, mul_inv_cancel_left]
  choose σ hσ using hq.surjective
  let rep : Q ⧸ U.map q → G := fun y => σ y.out
  have hrep : ∀ y, ((q (rep y) : Q) : Q ⧸ U.map q) = y := fun y => by
    simp only [rep, hσ, QuotientGroup.out_eq']
  have hb : ∀ f : G ⧸ U → ℝ, Bdd f → Bdd fun y => μ.val fun x => f (rep y • x) :=
    fun f ⟨C, hC⟩ => ⟨C, fun y => μ.abs_le fun x => hC _⟩
  refine ⟨m.comap (fun f y => μ.val fun x => f (rep y • x))
    (fun f g hf hg y => μ.add _ _ (hf.comp _) (hg.comp _))
    (fun c f hf y => μ.smul c _ (hf.comp _)) hb
    (fun f hf h y => μ.nonneg _ (hf.comp _) fun x => h _) (fun y => μ.one), fun g f hf => ?_⟩
  refine Eq.trans (congrArg m.val (funext fun y => ?_)) (hm (q g) _ (hb f hf))
  change μ.val (fun x => f (g • rep y • x)) = μ.val fun x => f (rep (q g • y) • x)
  rw [← hφ f hf (g * rep y) (rep (q g • y))]
  · simp_rw [mul_smul]
  · rw [hrep, map_mul]
    conv_rhs => rw [← hrep y]
    rfl

end Extension

end AmenableNonElementaryGroup
