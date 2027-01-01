import Conjectures.InnerAutomorphismsNotClosed.ElementX
import Conjectures.InnerAutomorphismsNotClosed.PartialBasis
import Mathlib.Combinatorics.Pigeonhole

/-!
# Lemma 5

`AA p` is the group `A = Y⟨h⟩` and `A0 p` is the kernel `Y₀⟨h⟩` of the extension of `θ` to `A`.  So the
equation `θ(σ(c)) = θ(c)` for `c ∈ A` says that `σ(c) c⁻¹ ∈ A0 p`.

The condition that the image of `X` in `V` has nonzero components in `V⁺` and `V⁻` is expressed by
homomorphisms `Y → ℤ/p` in the two eigenspaces of `ρ` that do not vanish at `X`.
-/

namespace InnerAutomorphismsNotClosed

open Filter Topology
open FreeProPPerfectAutomorphisms FreeProPCommensuratorRank

variable {p : ℕ} [hp : Fact p.Prime]

section General

variable {G : Type} [Group G]

theorem mem_sup_zpowers {N : Subgroup G} [N.Normal] {h g : G} :
    g ∈ N ⊔ Subgroup.zpowers h ↔ ∃ i : ℤ, g * (h ^ i)⁻¹ ∈ N := by
  constructor
  · intro hg
    obtain ⟨a, ha, b, ⟨i, rfl⟩, rfl⟩ := Subgroup.mem_sup_of_normal_left.1 hg
    exact ⟨i, by simpa using ha⟩
  · rintro ⟨i, hi⟩
    have := mul_mem (Subgroup.mem_sup_left hi) (Subgroup.mem_sup_right
      (Subgroup.zpow_mem_zpowers h i) : h ^ i ∈ N ⊔ Subgroup.zpowers h)
    rwa [inv_mul_cancel_right] at this

theorem isClosed_sup_zpowers [TopologicalSpace G] [IsTopologicalGroup G] {N : Subgroup G} [N.Normal]
    (hN : IsClosed (N : Set G)) {h : G} {n : ℕ} (hn : n ≠ 0) (hh : h ^ n = 1) :
    IsClosed ((N ⊔ Subgroup.zpowers h : Subgroup G) : Set G) := by
  have h1 : ((N ⊔ Subgroup.zpowers h : Subgroup G) : Set G) =
      ⋃ i ∈ Finset.range n, (fun g => g * (h ^ i)⁻¹) ⁻¹' (N : Set G) := by
    ext g
    rw [SetLike.mem_coe, mem_sup_zpowers, Set.mem_iUnion₂]
    constructor
    · rintro ⟨i, hi⟩
      have hn' : (0 : ℤ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
      have e1 : h ^ i = h ^ (i % n).toNat := by
        conv_lhs => rw [← Int.emod_add_mul_ediv i n]
        rw [zpow_add, zpow_mul, zpow_natCast, hh, one_zpow, mul_one, ← zpow_natCast,
          Int.toNat_of_nonneg (Int.emod_nonneg _ hn'.ne')]
      refine ⟨(i % n).toNat, Finset.mem_range.2 ?_, ?_⟩
      · have := Int.emod_lt_of_pos i hn'
        omega
      · change g * (h ^ (i % n).toNat)⁻¹ ∈ N
        rwa [← e1]
    · rintro ⟨i, -, hi⟩
      exact ⟨i, by rw [zpow_natCast]; exact hi⟩
  rw [h1]
  exact (Finset.range n).finite_toSet.isClosed_biUnion fun i _ =>
    hN.preimage (continuous_id.mul continuous_const)

/-- A topological embedding restricts to isomorphisms of subgroups. -/
noncomputable def mapEquiv {U : Type} [Group U] [TopologicalSpace U] [TopologicalSpace G] (j : U →* G)
    (hj : IsEmbedding j) (C : Subgroup U) : C ≃ₜ* C.map j :=
  { C.equivMapOfInjective j hj.injective with
    continuous_toFun := Continuous.subtype_mk (hj.continuous.comp continuous_subtype_val) _
    continuous_invFun := by
      refine IsEmbedding.subtypeVal.continuous_iff.2 (hj.continuous_iff.2 ?_)
      refine continuous_subtype_val.congr fun y => ?_
      exact (congrArg Subtype.val ((C.equivMapOfInjective j hj.injective).apply_symm_apply y)).symm }

end General

variable (p) in
/-- The group `A = Y⟨h⟩`. -/
noncomputable def AA : Subgroup (EE p) := YY p ⊔ Subgroup.zpowers (je p (hJ p))

variable (p) in
/-- The group `Y₀⟨h⟩`. -/
noncomputable def A0 : Subgroup (EE p) := Y0 p ⊔ Subgroup.zpowers (je p (hJ p))

theorem hJ_pow : hJ p ^ p = 1 := by rw [hJ, ← map_pow, x3_pow_p, map_one]

theorem isClosed_AA : IsClosed (AA p : Set (EE p)) :=
  isClosed_sup_zpowers (isClosed_YY p) hp.1.ne_zero (by rw [← map_pow, hJ_pow, map_one])

theorem isClosed_A0 : IsClosed (A0 p : Set (EE p)) :=
  isClosed_sup_zpowers (isClosed_Y0 p) hp.1.ne_zero (by rw [← map_pow, hJ_pow, map_one])

theorem A0_le : A0 p ≤ AA p := sup_le_sup_right (Y0_le p) _

/-- `Y₀⟨h⟩` is normal in `A`. -/
theorem conj_mem_A0 {a z : EE p} (ha : a ∈ AA p) (hz : z ∈ A0 p) : a * z * a⁻¹ ∈ A0 p := by
  have hN : AA p ≤ Subgroup.normalizer (A0 p : Set (EE p)) := by
    have key : ∀ y ∈ YY p, ∀ w ∈ A0 p, y * w * y⁻¹ ∈ A0 p := by
      intro y hy w hw
      have h1 : y * w * y⁻¹ = (w * y * w⁻¹ * y⁻¹)⁻¹ * w := by group
      rw [h1]
      exact mul_mem (inv_mem (Subgroup.mem_sup_left (comm_mem_Y0 w hy))) hw
    refine sup_le (fun y hy => Subgroup.mem_normalizer_iff.2 fun w => ⟨key y hy w, fun h => ?_⟩) ?_
    · have h2 := key y⁻¹ (inv_mem hy) _ h
      rwa [show y⁻¹ * (y * w * y⁻¹) * y⁻¹⁻¹ = w by group] at h2
    · exact (le_sup_right : _ ≤ A0 p).trans Subgroup.le_normalizer
  exact (Subgroup.mem_normalizer_iff.1 (hN ha) z).1 hz

theorem xJ_mem_A0 : je p (xJ p) ∈ A0 p := by
  refine mem_sup_zpowers.2 ⟨1, ?_⟩
  rw [zpow_one, ← map_inv, ← map_mul]
  exact je_mem_Y0 xJ_mul_mem

theorem xJ_notMem_YY : je p (xJ p) ∉ YY p := fun h => by
  have h1 : xJ p ^ (1 : ℤ) ∈ FJ p := by rw [zpow_one]; exact NJ_le p (lemma3a.1 h)
  have h2 := Int.le_of_dvd one_pos (dvd_of_xJ_zpow_mem h1)
  have := hp.1.one_lt
  omega

/-- By Lemma 4 there are homomorphisms in both eigenspaces that vanish at a given element and do not
vanish on a given open subgroup of `Y₀`. -/
theorem exists_eigen_open (h2 : p ≠ 2) {ε : ZMod p} (hε : ε * ε = 1) {W : Subgroup (EE p)}
    (hW : IsOpen (W : Set (EE p))) (v : YY p) :
    ∃ χ : CHom (YY p) (ZMod p), (∀ z, χ.1 (conjY (je p rhoJ) z) = ε * χ.1 z) ∧ χ.1 v = 0 ∧
      ∃ w : YY p, (w : EE p) ∈ Y0 p ∧ (w : EE p) ∈ W ∧ χ.1 w ≠ 0 := by
  classical
  have := W.quotient_finite_of_isOpen hW
  have := Fintype.ofFinite (EE p ⧸ W)
  obtain ⟨χ, y, hy, h3, h4⟩ := lemma4_dual (p := p) h2 hε (Fintype.card (EE p ⧸ W) * 2 + 1)
  obtain ⟨c, hc⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card
    (f := fun j => ((y j : EE p) : EE p ⧸ W)) (n := 2) (by rw [Fintype.card_fin]; exact Nat.lt_succ_self _)
  obtain ⟨i, hi, j, hj, l, hl, hij, hil, hjl⟩ := Finset.two_lt_card.1 hc
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj hl
  have hw : ∀ a : Fin _, ((y a : EE p) : EE p ⧸ W) = c →
      (((y i)⁻¹ * y a : YY p) : EE p) ∈ Y0 p ∧ (((y i)⁻¹ * y a : YY p) : EE p) ∈ W := fun a ha =>
    ⟨mul_mem (inv_mem (hy i)) (hy a), QuotientGroup.eq.1 (hi.trans ha.symm)⟩
  have hval : ∀ a b, a ≠ i → (χ a).1 ((y i)⁻¹ * y b) = if a = b then 1 else 0 := fun a b hai => by
    rw [CHom.map_mul, CHom.map_inv, h4, h4, ite_eq_right hai, neg_zero, zero_add]
  by_cases hv : (χ j).1 v = 0
  · exact ⟨χ j, h3 j, hv, _, (hw j hj).1, (hw j hj).2, by
      rw [hval j j hij.symm, ite_eq_left rfl]; exact one_ne_zero⟩
  · refine ⟨(χ j).1 v • χ l - (χ l).1 v • χ j, fun z => ?_, ?_, _, (hw l hl).1, (hw l hl).2, ?_⟩
    · change (χ j).1 v * (χ l).1 _ - (χ l).1 v * (χ j).1 _ =
        ε * ((χ j).1 v * (χ l).1 z - (χ l).1 v * (χ j).1 z)
      rw [h3, h3]; ring
    · change (χ j).1 v * (χ l).1 v - (χ l).1 v * (χ j).1 v = 0
      ring
    · change (χ j).1 v * (χ l).1 _ - (χ l).1 v * (χ j).1 _ ≠ 0
      rw [hval l l hil.symm, hval j l hij.symm, ite_eq_left rfl, ite_eq_right hjl]
      simpa using hv

/-- **Choice of `X`.** -/
theorem exists_X (h2 : p ≠ 2) {W : Subgroup (EE p)} (hW : IsOpen (W : Set (EE p))) (v : YY p) :
    ∃ (X : YY p) (χ ψ : CHom (YY p) (ZMod p)), (X : EE p) ∈ Y0 p ∧ (X : EE p) ∈ W ∧
      (∀ z, χ.1 (conjY (je p rhoJ) z) = χ.1 z) ∧ (∀ z, ψ.1 (conjY (je p rhoJ) z) = -ψ.1 z) ∧
      χ.1 X ≠ 0 ∧ ψ.1 X ≠ 0 ∧ ψ.1 v = 0 := by
  obtain ⟨χ, h3, -, w, hw1, hw2, hw3⟩ := exists_eigen_open h2 (one_mul (1 : ZMod p)) hW v
  obtain ⟨ψ, h4, h5, u, hu1, hu2, hu3⟩ := exists_eigen_open h2 (by ring : (-1 : ZMod p) * -1 = 1) hW v
  simp only [one_mul] at h3
  simp only [neg_one_mul] at h4
  by_cases h6 : ψ.1 w = 0
  · by_cases h7 : χ.1 u = 0
    · refine ⟨w * u, χ, ψ, mul_mem hw1 hu1, mul_mem hw2 hu2, h3, h4, ?_, ?_, h5⟩
      · rwa [CHom.map_mul, h7, add_zero]
      · rwa [CHom.map_mul, h6, zero_add]
    · exact ⟨u, χ, ψ, hu1, hu2, h3, h4, h7, hu3, h5⟩
  · exact ⟨w, χ, ψ, hw1, hw2, h3, h4, hw3, h6, h5⟩

/-- `X` is not in the closed subgroup generated by `x`. -/
theorem notMem_closure_zpowers {v X : YY p} (hv : (v : EE p) = je p (xJ p) ^ p)
    {ψ : CHom (YY p) (ZMod p)} (hψv : ψ.1 v = 0) (hψX : ψ.1 X ≠ 0) :
    (X : EE p) ∉ (Subgroup.zpowers (je p (xJ p))).topologicalClosure := by
  let M : Subgroup (EE p) := (CHom.toHom ψ).toMonoidHom.ker.map (YY p).subtype
  have hM : IsClosed (M : Set (EE p)) := (isClosed_YY p).isClosedEmbedding_subtypeVal.isClosedMap _
    ((isClosed_discrete ({1} : Set (Multiplicative (ZMod p)))).preimage
      (CHom.toHom ψ).continuous_toFun)
  have hvM : je p (xJ p) ^ p ∈ M := ⟨v, congrArg Multiplicative.ofAdd hψv, hv⟩
  let R : Set (EE p) := ⋃ i ∈ Finset.range p, (fun g => (je p (xJ p) ^ i)⁻¹ * g) ⁻¹' (M : Set (EE p))
  have hR : IsClosed R := (Finset.range p).finite_toSet.isClosed_biUnion fun i _ =>
    hM.preimage (continuous_const.mul continuous_id)
  have hzR : ((Subgroup.zpowers (je p (xJ p)) : Subgroup (EE p)) : Set (EE p)) ⊆ R := by
    rintro _ ⟨n, rfl⟩
    have hp' : (0 : ℤ) < p := by exact_mod_cast hp.1.pos
    have h1 := Int.emod_lt_of_pos n hp'
    have h2 := Int.emod_nonneg n hp'.ne'
    refine Set.mem_iUnion₂.2 ⟨(n % p).toNat, Finset.mem_range.2 (by omega), ?_⟩
    change (je p (xJ p) ^ (n % p).toNat)⁻¹ * je p (xJ p) ^ n ∈ M
    have e1 : je p (xJ p) ^ n = je p (xJ p) ^ (n % p).toNat * (je p (xJ p) ^ p) ^ (n / p) := by
      conv_lhs => rw [← Int.emod_add_mul_ediv n p]
      rw [zpow_add, zpow_mul, zpow_natCast, ← zpow_natCast _ (n % p).toNat, Int.toNat_of_nonneg h2]
    rw [e1, inv_mul_cancel_left]
    exact zpow_mem hvM _
  intro hX
  obtain ⟨i, hi, h3⟩ := Set.mem_iUnion₂.1 (closure_minimal hzR hR hX)
  obtain ⟨w, hw, h4⟩ : (je p (xJ p) ^ i)⁻¹ * (X : EE p) ∈ M := h3
  have h5 : je p (xJ p ^ i) ∈ YY p := by
    have h6 : je p (xJ p ^ i) = (X : EE p) * (w : EE p)⁻¹ := by
      rw [map_pow, show (w : EE p) = _ from h4]; group
    rw [h6]; exact mul_mem X.2 (inv_mem w.2)
  have h7 : (p : ℤ) ∣ i := dvd_of_xJ_zpow_mem (by rw [zpow_natCast]; exact NJ_le p (lemma3a.1 h5))
  have h8 : i = 0 := Nat.eq_zero_of_dvd_of_lt (by exact_mod_cast h7) (Finset.mem_range.1 hi)
  rw [h8, pow_zero, inv_one, one_mul] at h4
  have h9 : w = X := Subtype.ext h4
  exact hψX (h9 ▸ congrArg Multiplicative.toAdd hw)

/-- There is a member of `𝒥` that does not contain `x^p`. -/
theorem exists_JIdx : ∃ A : JIdx p, xJ p ^ p ∉ A.K := by
  obtain ⟨χ, hχ⟩ := exists_hom_xJ_pow (p := p)
  have h1 : je p (xJ p ^ p) ≠ 1 := fun h => by
    have h2 := hχ 1 (by rw [← map_pow, h]; rfl)
    rw [CHom.map_one] at h2
    exact zero_ne_one h2
  obtain ⟨A, hA⟩ := exists_prE_subset ((isOpen_compl_singleton (x := je p (xJ p ^ p))).mem_nhds h1.symm)
  exact ⟨A, fun h => hA _ ((prE_je_eq_one A _).2 h) rfl⟩

/-- The group `C` with a convergent basis that contains `x` and `X`. -/
theorem exists_C (h2 : p ≠ 2) : ∃ (X : YY p) (C : Subgroup (EE p)) (c : Fin 2 → C),
    (X : EE p) ∈ Y0 p ∧ (c 0 : EE p) = je p (xJ p) ∧ (c 1 : EE p) = X ∧
    (∃ W : Subgroup (EE p), IsOpen (W : Set (EE p)) ∧ C = AA p ⊓ W) ∧
    (∃ χ : CHom (YY p) (ZMod p), (∀ z, χ.1 (conjY (je p rhoJ) z) = χ.1 z) ∧ χ.1 X ≠ 0) ∧
    (∃ ψ : CHom (YY p) (ZMod p), (∀ z, ψ.1 (conjY (je p rhoJ) z) = -ψ.1 z) ∧ ψ.1 X ≠ 0) ∧
    ∃ (κ : Type) (b : Fin 2 ⊕ κ → C), IsConvBasis p b ∧ ∀ i, b (Sum.inl i) = c i := by
  obtain ⟨A, hxA⟩ := exists_JIdx (p := p)
  obtain ⟨K, hAK, hxK, m, z, hz⟩ := exists_free_open A hxA
  have hxpY : je p (xJ p) ^ p ∈ YY p := by rw [← map_pow]; exact je_mem_YY (N0J_le p xJ_pow_mem)
  obtain ⟨X, χ, ψ, hX0, hXW, h3, h4, h5, h6, h7⟩ := exists_X h2 (isOpen_clJ A le_rfl)
    ⟨_, hxpY⟩
  have hXT := notMem_closure_zpowers (v := ⟨_, hxpY⟩) rfl h7 h6
  let F0 : Subgroup (EE p) := clJ K
  have hF0 : IsOpen (F0 : Set (EE p)) := isOpen_clJ A hAK
  let c0 : Fin 2 → F0 := ![⟨je p (xJ p), je_mem_clJ hxK⟩, ⟨X, clJ_mono hAK hXW⟩]
  have hBp : ProP p (cl c0) := proP_of_isClosed hz.proP isClosed_cl
  let i0 : cl c0 →* EE p := F0.subtype.comp (cl c0).subtype
  have hi0 : Continuous i0 := continuous_subtype_val.comp continuous_subtype_val
  obtain ⟨ω, hω⟩ := exists_dual_pair hBp (a := ⟨c0 0, mem_cl 0⟩) (b := ⟨c0 1, mem_cl 1⟩)
    (A := (Subgroup.zpowers (je p (xJ p))).topologicalClosure.comap i0) (B := (YY p).comap i0)
    ((Subgroup.isClosed_topologicalClosure _).preimage hi0) ((isClosed_YY p).preimage hi0)
    (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _)) X.2 hXT xJ_notMem_YY (by
      have h := generates_cl (c := c0)
      convert h using 1
      funext i; fin_cases i <;> rfl)
  obtain ⟨s, U, hU, -, zz, hzz, hzc⟩ := hasPart_of_dual hz isOpen_univ le_top
    (c := fun i => (⟨c0 i, mem_cl i⟩ : cl c0)) (χ := ω) (fun i j => by
      rw [← hω i j]
      fin_cases j <;> rfl)
  let j : U →* EE p := F0.subtype.comp U.subtype
  have hj : IsEmbedding j := IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  let C0 : Subgroup U := (AA p).comap j
  have hC0 : IsClosed (C0 : Set U) := isClosed_AA.preimage hj.continuous
  have hUo : IsOpen ((U.map F0.subtype : Subgroup (EE p)) : Set (EE p)) :=
    hF0.isOpenEmbedding_subtypeVal.isOpenMap _ hU
  have hcA : ∀ i, j (zz (Sum.inl i)) ∈ AA p := fun i => by
    change (((zz (Sum.inl i) : U) : F0) : EE p) ∈ AA p
    rw [hzc]
    fin_cases i
    · exact A0_le xJ_mem_A0
    · exact Subgroup.mem_sup_left X.2
  let e := mapEquiv j hj C0
  let c : Fin 2 → C0.map j := fun i => e ⟨zz (Sum.inl i), hcA i⟩
  have hc : ∀ i, (c i : EE p) = c0 i := fun i => congrArg Subtype.val (hzc i)
  have hbasis := hzz.reindex ((finSumFinEquiv (m := 2) (n := s)).trans
    (finCongr (show 2 + s = (1 + s) + 1 by omega))).symm
  have hCp : ProP p (C0.map j) := (proP_of_isClosed hbasis.proP hC0).congr e
  have hCL : LiftP p (C0.map j) := (liftP_subgroup hbasis C0).congr e
  have : FirstCountableTopology (C0.map j) := IsInducing.subtypeVal.firstCountableTopology
  obtain ⟨κ, -, b, hb, hbc⟩ := exists_convBasis_extending hCp hCL c (fun i =>
    CHom.pull (ZMod p) ((incl C0).comp (e.symm : C0.map j →ₜ* C0))
      (hzz.coord.symm (Pi.single (Sum.inl i) 1))) fun i l => by
    rw [CHom.pull_apply]
    have h8 : ((incl C0).comp (e.symm : C0.map j →ₜ* C0)) (c l) = zz (Sum.inl l) :=
      congrArg Subtype.val (e.symm_apply_apply ⟨zz (Sum.inl l), hcA l⟩)
    rw [h8, hzz.coord_symm_apply, Pi.single_apply]
    simp only [Sum.inl.injEq, eq_comm]
  refine ⟨X, C0.map j, c, hX0, hc 0, hc 1, ⟨U.map F0.subtype, hUo, ?_⟩, ⟨χ, h3, h5⟩, ⟨ψ, h4, h6⟩, κ, b, hb,
    hbc⟩
  ext g
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨hu, u, u.2, rfl⟩
  · rintro ⟨hg, u, hu, rfl⟩
    exact ⟨⟨u, hu⟩, hg, rfl⟩

/-- **Lemma 5.** -/
theorem lemma5 (h2 : p ≠ 2) : ∃ (X : YY p) (C : Subgroup (EE p)) (x' X' : C) (σ : C ≃ₜ* C),
    (X : EE p) ∈ Y0 p ∧ (x' : EE p) = je p (xJ p) ∧ (X' : EE p) = X ∧
    (∃ W : Subgroup (EE p), IsOpen (W : Set (EE p)) ∧ C = AA p ⊓ W) ∧
    (∀ c, σ (σ c) = c) ∧ σ x' = X' ∧ (∀ c : C, (σ c : EE p) * (c : EE p)⁻¹ ∈ A0 p) ∧
    (∃ χ : CHom (YY p) (ZMod p), (∀ z, χ.1 (conjY (je p rhoJ) z) = χ.1 z) ∧ χ.1 X ≠ 0) ∧
    (∃ ψ : CHom (YY p) (ZMod p), (∀ z, ψ.1 (conjY (je p rhoJ) z) = -ψ.1 z) ∧ ψ.1 X ≠ 0) := by
  obtain ⟨X, C, c, hX0, hc0, hc1, hW, hχ, hψ, κ, b, hb, hbc⟩ := exists_C h2
  have hCA : C ≤ AA p := by obtain ⟨W, -, rfl⟩ := hW; exact inf_le_left
  let π : Fin 2 ⊕ κ ≃ Fin 2 ⊕ κ := (Equiv.swap 0 1).sumCongr (Equiv.refl κ)
  have hπ : ∀ i, π (π i) = i := by
    rintro (i | i)
    · exact congrArg Sum.inl (Equiv.swap_apply_self 0 1 i)
    · rfl
  obtain ⟨σ, hσ⟩ := hb.exists_equiv (hb.reindex π)
  have hσσ : (σ : C →ₜ* C).comp (σ : C →ₜ* C) = ContinuousMonoidHom.id C := hb.hom_ext fun i => by
    change σ (σ (b i)) = b i
    rw [hσ]
    change σ (b (π i)) = b i
    rw [hσ]
    exact congrArg b (hπ i)
  have hσ0 : σ (c 0) = c 1 := by rw [← hbc, hσ, ← hbc]; rfl
  have hσ1 : σ (c 1) = c 0 := by rw [← hbc, hσ, ← hbc]; rfl
  let T : Subgroup C :=
    { carrier := {u | (σ u : EE p) * (u : EE p)⁻¹ ∈ A0 p}
      one_mem' := by
        change (σ 1 : EE p) * ((1 : C) : EE p)⁻¹ ∈ A0 p
        rw [map_one, mul_inv_cancel]; exact one_mem _
      mul_mem' := by
        intro u v hu hv
        change (σ (u * v) : EE p) * ((u * v : C) : EE p)⁻¹ ∈ A0 p
        have h1 : (σ (u * v) : EE p) * ((u * v : C) : EE p)⁻¹ = (σ u : EE p) * (u : EE p)⁻¹ *
            ((u : EE p) * ((σ v : EE p) * (v : EE p)⁻¹) * (u : EE p)⁻¹) := by
          rw [map_mul, Subgroup.coe_mul, Subgroup.coe_mul]; group
        rw [h1]
        exact mul_mem hu (conj_mem_A0 (hCA u.2) hv)
      inv_mem' := by
        intro u hu
        change (σ u⁻¹ : EE p) * ((u⁻¹ : C) : EE p)⁻¹ ∈ A0 p
        have h1 : (σ u⁻¹ : EE p) * ((u⁻¹ : C) : EE p)⁻¹ = (u : EE p)⁻¹ *
            ((σ u : EE p) * (u : EE p)⁻¹)⁻¹ * (u : EE p)⁻¹⁻¹ := by
          rw [map_inv, Subgroup.coe_inv, Subgroup.coe_inv]; group
        rw [h1]
        exact conj_mem_A0 (inv_mem (hCA u.2)) (inv_mem hu) }
  have hT : IsClosed (T : Set C) := isClosed_A0.preimage
    ((continuous_subtype_val.comp σ.continuous_toFun).mul continuous_subtype_val.inv)
  have hxA0 : (c 0 : EE p) ∈ A0 p := hc0 ▸ xJ_mem_A0
  have hXA0 : (c 1 : EE p) ∈ A0 p := hc1 ▸ Subgroup.mem_sup_left hX0
  have hTtop : T = ⊤ := hb.generates T hT fun i => by
    change (σ (b i) : EE p) * (b i : EE p)⁻¹ ∈ A0 p
    rcases i with i | i
    · rw [hbc]
      fin_cases i
      · change (σ (c 0) : EE p) * (c 0 : EE p)⁻¹ ∈ A0 p
        rw [hσ0]; exact mul_mem hXA0 (inv_mem hxA0)
      · change (σ (c 1) : EE p) * (c 1 : EE p)⁻¹ ∈ A0 p
        rw [hσ1]; exact mul_mem hxA0 (inv_mem hXA0)
    · rw [hσ, show (b ∘ π) (Sum.inr i) = b (Sum.inr i) from rfl, mul_inv_cancel]
      exact one_mem _
  exact ⟨X, C, c 0, c 1, σ, hX0, hc0, hc1, hW, DFunLike.congr_fun hσσ, hσ0,
    fun u => (hTtop ▸ Subgroup.mem_top u : u ∈ T), hχ, hψ⟩

end InnerAutomorphismsNotClosed
