import Conjectures.MetschPlaneBlockers.Basic

/-!
# General linear-algebra lemmas for the Metsch construction
-/

namespace MetschPlaneBlockers

open Module

section SpanSingleton

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem inf_span_singleton_eq_bot {P : Submodule K V} {x : V} (hx : x ∉ P) :
    P ⊓ K ∙ x = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun w hw => ?_
  obtain ⟨hwP, hw2⟩ := Submodule.mem_inf.mp hw
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hw2
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · exact absurd ((P.smul_mem_iff ht).mp hwP) hx

theorem finrank_sup_span_singleton [FiniteDimensional K V] {P : Submodule K V} {x : V}
    (hx : x ∉ P) : finrank K ↥(P ⊔ K ∙ x) = finrank K P + 1 := by
  have hx0 : x ≠ 0 := fun h => hx (h ▸ P.zero_mem)
  have := Submodule.finrank_sup_add_finrank_inf_eq P (K ∙ x)
  rw [inf_span_singleton_eq_bot hx, finrank_bot, finrank_span_singleton hx0] at this
  omega

/-- If `x ∉ P`, then every `y ∈ P ⊔ Kx` outside `P` spans the same subspace
together with `P`. -/
theorem sup_span_eq_of_mem [FiniteDimensional K V] {P : Submodule K V} {x y : V}
    (hx : x ∉ P) (hy : y ∈ P ⊔ K ∙ x) (hyP : y ∉ P) : P ⊔ K ∙ y = P ⊔ K ∙ x := by
  apply Submodule.eq_of_le_of_finrank_eq
  · exact sup_le le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).mpr hy)
  · rw [finrank_sup_span_singleton hx, finrank_sup_span_singleton hyP]

end SpanSingleton

section FiberCount

variable {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V] [Fintype V]
  [DecidableEq V]

/-- Subspaces of dimension `k + 1` through a subspace `P` of dimension `k`,
counted through their vectors off `P`.  If `X` is a set of vectors outside `P`
that contains, with each `x`, all vectors of `P ⊔ Kx` outside `P`, then the
number of the subspaces `P ⊔ Kx`, `x ∈ X`, times `q^(k+1) - q^k` is `|X|`. -/
theorem card_lines_through_mul [DecidableEq (Submodule K V)] (P : Submodule K V) {k : ℕ}
    (hP : finrank K P = k) (X : Finset V) (hX : ∀ x ∈ X, x ∉ P)
    (hcl : ∀ x ∈ X, ∀ y ∈ P ⊔ K ∙ x, y ∉ P → y ∈ X) :
    (X.image (fun x => P ⊔ K ∙ x)).card * (Fintype.card K ^ (k + 1) - Fintype.card K ^ k) =
      X.card := by
  classical
  rw [Finset.card_eq_sum_card_image (fun x => P ⊔ K ∙ x) X, Finset.card_eq_sum_ones,
    Finset.sum_mul, one_mul]
  refine Finset.sum_congr rfl fun ℓ hℓ => ?_
  obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.mp hℓ
  have hx0P := hX x0 hx0
  have hfib : X.filter (fun a => P ⊔ K ∙ a = P ⊔ K ∙ x0) =
      Finset.univ.filter (· ∈ P ⊔ K ∙ x0) \ Finset.univ.filter (· ∈ P) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨ha, hEq⟩
      refine ⟨?_, hX a ha⟩
      rw [← hEq]
      exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self a)
    · rintro ⟨ha, haP⟩
      exact ⟨hcl x0 hx0 a ha haP, sup_span_eq_of_mem hx0P ha haP⟩
  have hsub : Finset.univ.filter (· ∈ P) ⊆ Finset.univ.filter (· ∈ P ⊔ K ∙ x0) := by
    intro a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun h => Submodule.mem_sup_left h
  rw [hfib, Finset.card_sdiff_of_subset hsub, card_filter_mem, card_filter_mem,
    finrank_sup_span_singleton hx0P, hP]

end FiberCount

section Graph

variable {K G W : Type*} [Field K] [AddCommGroup G] [Module K G] [AddCommGroup W]
  [Module K W]

/-- The graph `{(f y, y) : y ∈ σ}` of a linear map `f : σ → G`, a subspace of
`G × W`. -/
def graphSub {σ : Submodule K W} (f : σ →ₗ[K] G) : Submodule K (G × W) :=
  LinearMap.range (f.prod σ.subtype)

theorem mem_graphSub {σ : Submodule K W} (f : σ →ₗ[K] G) (v : G × W) :
    v ∈ graphSub f ↔ ∃ y : σ, f y = v.1 ∧ (y : W) = v.2 := by
  simp only [graphSub, LinearMap.mem_range, LinearMap.prod_apply]
  constructor
  · rintro ⟨y, rfl⟩; exact ⟨y, rfl, rfl⟩
  · rintro ⟨y, h1, h2⟩; exact ⟨y, Prod.ext h1 h2⟩

theorem graphSub_injective (σ : Submodule K W) :
    Function.Injective (fun f : σ →ₗ[K] G => graphSub f) := by
  intro f f' h
  ext y
  have hy : (f y, (y : W)) ∈ graphSub f' := by
    simp only at h; rw [← h, mem_graphSub]; exact ⟨y, rfl, rfl⟩
  obtain ⟨y', h1, h2⟩ := (mem_graphSub f' _).mp hy
  have : y' = y := Subtype.ext h2
  rw [this] at h1
  exact h1.symm

theorem finrank_graphSub [FiniteDimensional K W] {σ : Submodule K W} (f : σ →ₗ[K] G) :
    finrank K (graphSub f) = finrank K σ := by
  apply LinearMap.finrank_range_of_inj
  intro a b h
  have := congrArg Prod.snd h
  simpa using this

theorem graphSub_snd_mem {σ : Submodule K W} (f : σ →ₗ[K] G) {v : G × W}
    (hv : v ∈ graphSub f) : v.2 ∈ σ := by
  obtain ⟨y, -, h2⟩ := (mem_graphSub f v).mp hv
  rw [← h2]; exact y.2

theorem graphSub_disjoint {σ : Submodule K W} (f : σ →ₗ[K] G) :
    Disjoint (graphSub f) (LinearMap.ker (LinearMap.snd K G W)) := by
  rw [Submodule.disjoint_def]
  intro v hv hker
  obtain ⟨y, h1, h2⟩ := (mem_graphSub f v).mp hv
  have hv2 : v.2 = 0 := hker
  have hy : y = 0 := Subtype.ext (by rw [h2, hv2]; rfl)
  subst hy
  exact Prod.ext (by rw [← h1, map_zero]; rfl) hv2

/-- A subspace `ℓ` with `ℓ ∩ (G × 0) = 0`, whose second projection is exactly
`σ`, is the graph of a linear map `σ → G`. -/
theorem exists_graphSub_eq [FiniteDimensional K W] [FiniteDimensional K G]
    {σ : Submodule K W} (ℓ : Submodule K (G × W))
    (hdisj : Disjoint ℓ (LinearMap.ker (LinearMap.snd K G W)))
    (hsub : ∀ v ∈ ℓ, v.2 ∈ σ) (hsurj : ∀ y ∈ σ, ∃ v ∈ ℓ, v.2 = y) :
    ∃ f : σ →ₗ[K] G, graphSub f = ℓ := by
  let φ : ℓ →ₗ[K] σ :=
    ((LinearMap.snd K G W).comp ℓ.subtype).codRestrict σ (fun v => hsub v v.2)
  have hφinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    have h0 : (v : G × W).2 = 0 := by
      have := congrArg Subtype.val (LinearMap.mem_ker.mp hv)
      exact this
    have : (v : G × W) = 0 :=
      (Submodule.disjoint_def.mp hdisj) v v.2 (by simpa using h0)
    exact Subtype.ext this
  have hφsurj : Function.Surjective φ := by
    intro y
    obtain ⟨v, hv, hvy⟩ := hsurj y y.2
    exact ⟨⟨v, hv⟩, Subtype.ext hvy⟩
  let e := LinearEquiv.ofBijective φ ⟨hφinj, hφsurj⟩
  refine ⟨(LinearMap.fst K G W).comp (ℓ.subtype.comp (e.symm : σ →ₗ[K] ℓ)), ?_⟩
  have key : ∀ y : σ, (((e.symm y : ℓ) : G × W)).2 = y := by
    intro y
    exact congrArg Subtype.val (e.apply_symm_apply y)
  ext v
  rw [mem_graphSub]
  constructor
  · rintro ⟨y, h1, h2⟩
    have : v = ((e.symm y : ℓ) : G × W) := by
      refine Prod.ext ?_ ?_
      · rw [← h1]; rfl
      · rw [← h2, key]
    rw [this]; exact (e.symm y).2
  · intro hv
    refine ⟨e ⟨v, hv⟩, ?_, ?_⟩
    · simp
    · rfl

end Graph

section Spread

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- In `W = L × L`, a `K`-subspace of codimension one contains a whole
`L`-line: there is `w ≠ 0` with `L • w ⊆ U`. -/
theorem exists_L_line_le [FiniteDimensional K L] (hL : finrank K L = 2)
    (U : Submodule K (L × L)) (hU : finrank K U = 3) :
    ∃ w : L × L, w ≠ 0 ∧ ∀ t : L, t • w ∈ U := by
  let Ψ : (L × L) →ₗ[K] (L →ₗ[K] ((L × L) ⧸ U)) :=
    { toFun := fun w =>
        { toFun := fun t => U.mkQ (t • w)
          map_add' := fun a b => by rw [add_smul, map_add]
          map_smul' := fun c t => by
            rw [smul_assoc, map_smul]; rfl }
      map_add' := fun a b => by
        ext t; simp [smul_add]
      map_smul' := fun c a => by
        ext t; simp [smul_comm t c a] }
  have hW : finrank K (L × L) = 4 := by rw [Module.finrank_prod, hL]
  have hQ : finrank K ((L × L) ⧸ U) = 1 := by
    have := Submodule.finrank_quotient_add_finrank U; omega
  have hlt : finrank K (L →ₗ[K] ((L × L) ⧸ U)) < finrank K (L × L) := by
    rw [Module.finrank_linearMap, hL, hQ, hW]; norm_num
  obtain ⟨w, hw, hw0⟩ := Submodule.ne_bot_iff _ |>.mp (LinearMap.ker_ne_bot_of_finrank_lt hlt)
  refine ⟨w, hw0, fun t => ?_⟩
  have : Ψ w t = 0 := by rw [LinearMap.mem_ker.mp hw]; rfl
  simpa [Ψ, Submodule.Quotient.mk_eq_zero] using this

end Spread

end MetschPlaneBlockers
