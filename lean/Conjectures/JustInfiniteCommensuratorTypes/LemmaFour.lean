import Conjectures.JustInfiniteCommensuratorTypes.Factors
import Conjectures.JustInfiniteCommensuratorTypes.TowerTwo

/-!
# Lemma 4

* `supp_of_mulEquiv`: an automorphism of a power of a finite nonabelian simple group permutes the
  factors.
* `Tower.exists_induced`: an element `θ` of `Comm G` that normalizes `B_j` and `B_{j+1}` induces an
  automorphism of `T_j` and permutes the preimages of the factors of `T_j`.
* `exists_acts` is Lemma 4 of the written proof: for the tower with coordinates every `θ` in
  `Comm G` permutes the factors of `T_j` like an element of `P_j`, for all large `j`.
-/

namespace JustInfiniteCommensuratorTypes

open SemidirectProduct Topology FreeProPPerfectAutomorphisms FreeProPCommensuratorRank Pointwise

/-- An automorphism of a power of a finite nonabelian simple group maps factors into factors. -/
theorem supp_of_mulEquiv {Y S : Type} [Group S] [Finite S] [IsSimpleGroup S]
    (hS : ∃ a b : S, a * b ≠ b * a) (α : (Y → S) ≃* (Y → S)) (y : Y) :
    ∃ y', ∀ u, Supp y u → Supp y' (α u) := by
  classical
  obtain ⟨s₀, hs₀⟩ := exists_ne (1 : S)
  obtain ⟨y', hy'⟩ : ∃ y', α (Pi.mulSingle y s₀) y' ≠ 1 := by
    by_contra! h
    have h1 : Pi.mulSingle y s₀ = (1 : Y → S) := α.injective (by
      rw [map_one]; exact funext h)
    exact hs₀ (by simpa using congrFun h1 y)
  refine ⟨y', fun u hu z hz => ?_⟩
  by_contra hne
  -- the two coordinates of `α` on the factor `y` are automorphisms of `S`
  let f : Y → S →* S := fun z =>
    ((Pi.evalMonoidHom (fun _ : Y => S) z).comp α.toMonoidHom).comp
      (MonoidHom.mulSingle (fun _ : Y => S) y)
  have hf : ∀ z s, f z s = α (Pi.mulSingle y s) z := fun _ _ => rfl
  have hinj : ∀ z s, f z s ≠ 1 → Function.Injective (f z) := fun z s h =>
    (MonoidHom.ker_eq_bot_iff _).1 ((MonoidHom.normal_ker _).eq_bot_or_eq_top.resolve_right
      fun ht => h (MonoidHom.mem_ker.1 (ht ▸ Subgroup.mem_top s)))
  have h1 : Function.Injective (f y') := hinj y' s₀ hy'
  have h2 : Function.Injective (f z) := hinj z (u y) (by
    rw [hf, ← hu.eq_mulSingle]; exact hne)
  obtain ⟨a, b, hab⟩ := hS
  obtain ⟨s, rfl⟩ := Finite.surjective_of_injective h1 b
  -- conjugation by an element of the factor `y'` changes only one coordinate
  obtain ⟨v, hv⟩ := α.surjective (Pi.mulSingle y' a)
  have h3 : v * Pi.mulSingle y s * v⁻¹ = Pi.mulSingle y (v y * s * (v y)⁻¹) := by
    funext x
    by_cases hx : x = y
    · subst hx; simp
    · simp [Pi.mulSingle_eq_of_ne hx]
  have h4 := congrArg α h3
  rw [map_mul, map_mul, map_inv, hv] at h4
  have h5 : f z s = f z (v y * s * (v y)⁻¹) := by
    have := congrFun h4 z
    simpa [Pi.mulSingle_eq_of_ne hz, ← hf] using this
  have h6 : a * f y' s * a⁻¹ = f y' (v y * s * (v y)⁻¹) := by
    have := congrFun h4 y'
    simpa [← hf] using this
  rw [← h2 h5] at h6
  exact hab (mul_inv_eq_iff_eq_mul.1 h6)

namespace Tower

variable {𝒯 : Tower}

/-- `θ` conjugates the image of `b` to the image of `b'`. -/
def Conj (θ : Comm 𝒯.G) (b b' : 𝒯.M) : Prop := θ * 𝒯.toComm b * θ⁻¹ = 𝒯.toComm b'

theorem Conj.unique {θ : Comm 𝒯.G} {b b' b'' : 𝒯.M} (h : Conj θ b b') (h' : Conj θ b b'') :
    b' = b'' := toComm_injective (h.symm.trans h')

theorem Conj.mul {θ : Comm 𝒯.G} {a b a' b' : 𝒯.M} (h : Conj θ a a') (h' : Conj θ b b') :
    Conj θ (a * b) (a' * b') := by
  rw [Conj, map_mul, map_mul, ← show _ = 𝒯.toComm a' from h, ← show _ = 𝒯.toComm b' from h']
  group

theorem Conj.inv {θ : Comm 𝒯.G} {a a' : 𝒯.M} (h : Conj θ a a') : Conj θ a⁻¹ a'⁻¹ := by
  rw [Conj, map_inv, map_inv, ← show _ = 𝒯.toComm a' from h]
  group

theorem Conj.symm {θ : Comm 𝒯.G} {a a' : 𝒯.M} (h : Conj θ a a') : Conj θ⁻¹ a' a := by
  rw [Conj, ← show _ = 𝒯.toComm a' from h]
  group

theorem exists_conj {θ : Comm 𝒯.G} {K K' : Subgroup 𝒯.M}
    (h : MulAut.conj θ • im K = im K') {b : 𝒯.M} (hb : b ∈ K) : ∃ b' ∈ K', Conj θ b b' := by
  have h1 : θ * 𝒯.toComm b * θ⁻¹ ∈ im K' := h ▸ ⟨_, ⟨b, hb, rfl⟩, rfl⟩
  obtain ⟨b', hb', h2⟩ := h1
  exact ⟨b', hb', h2.symm⟩

theorem smul_im_le {θ : Comm 𝒯.G} {K K' : Subgroup 𝒯.M}
    (h : ∀ b ∈ K, ∃ b' ∈ K', Conj θ b b') : MulAut.conj θ • im K ≤ im K' := by
  rintro _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩
  obtain ⟨b', hb', h1⟩ := h b hb
  exact ⟨b', hb', Eq.symm h1⟩

/-- If `θ` normalizes `B_j` and `B_{j+1}`, then it induces a homomorphism `T_j → T_j`. -/
theorem exists_induced_hom {θ : Comm 𝒯.G} {j : ℕ} (h : MulAut.conj θ • im (𝒯.B j) = im (𝒯.B j))
    (h' : MulAut.conj θ • im (𝒯.B (j + 1)) = im (𝒯.B (j + 1))) :
    ∃ α : (𝒯.Y j → 𝒯.S j) →* (𝒯.Y j → 𝒯.S j), ∀ b b' u, Conj θ b b' →
      𝒯.Val b (j + 1) (𝒯.ι j (inl u)) → 𝒯.Val b' (j + 1) (𝒯.ι j (inl (α u))) := by
  have key : ∀ u : 𝒯.Y j → 𝒯.S j, ∃ v : 𝒯.Y j → 𝒯.S j, ∀ b b', Conj θ b b' →
      𝒯.Val b (j + 1) (𝒯.ι j (inl u)) → 𝒯.Val b' (j + 1) (𝒯.ι j (inl v)) := by
    intro u
    obtain ⟨b₀, hb₀, hu₀⟩ := exists_of_vec j u
    obtain ⟨c₀, hc₀, h₀⟩ := exists_conj h hb₀
    obtain ⟨v, hv⟩ := exists_vec hc₀
    refine ⟨v, fun b b' hbb hb => ?_⟩
    obtain ⟨d, hd, hd'⟩ := exists_conj h' (hu₀.inv_mul_mem hb)
    have h2 : c₀⁻¹ * b' = d := (h₀.inv.mul hbb).unique hd'
    have h3 : b' = c₀ * d := by rw [← h2, mul_inv_cancel_left]
    rw [h3]
    exact (hv.mul hd).eq_of (mul_one _)
  choose α hα using key
  refine ⟨MonoidHom.mk' α fun u v => ?_, fun b b' u => hα u b b'⟩
  obtain ⟨b, hb, hu⟩ := exists_of_vec j u
  obtain ⟨c, hc, hv⟩ := exists_of_vec j v
  obtain ⟨b', -, hbb⟩ := exists_conj h hb
  obtain ⟨c', -, hcc⟩ := exists_conj h hc
  refine vec_unique (hα (u * v) _ _ (hbb.mul hcc) ((hu.mul hv).eq_of ?_))
    (((hα u _ _ hbb hu).mul (hα v _ _ hcc hv)).eq_of ?_) <;> rw [map_mul, map_mul]

/-- If `θ` normalizes `B_j` and `B_{j+1}`, then it induces an automorphism `α` of `T_j`, which
permutes the factors. -/
theorem exists_induced {θ : Comm 𝒯.G} {j : ℕ} (h : MulAut.conj θ • im (𝒯.B j) = im (𝒯.B j))
    (h' : MulAut.conj θ • im (𝒯.B (j + 1)) = im (𝒯.B (j + 1))) :
    ∃ (α : (𝒯.Y j → 𝒯.S j) ≃* (𝒯.Y j → 𝒯.S j)) (c : 𝒯.Y j → 𝒯.Y j),
      (∀ b b' u, Conj θ b b' →
        𝒯.Val b (j + 1) (𝒯.ι j (inl u)) → 𝒯.Val b' (j + 1) (𝒯.ι j (inl (α u)))) ∧
      (∀ y u, Supp y u → Supp (c y) (α u)) ∧
      ∀ y, MulAut.conj θ • im (𝒯.factor j y) = im (𝒯.factor j (c y)) := by
  classical
  have hi : MulAut.conj θ⁻¹ • im (𝒯.B j) = im (𝒯.B j) := by
    rw [map_inv, inv_smul_eq_iff, h]
  have hi' : MulAut.conj θ⁻¹ • im (𝒯.B (j + 1)) = im (𝒯.B (j + 1)) := by
    rw [map_inv, inv_smul_eq_iff, h']
  obtain ⟨α, hα⟩ := exists_induced_hom h h'
  obtain ⟨β, hβ⟩ := exists_induced_hom hi hi'
  have hβα : ∀ u, β (α u) = u := fun u => by
    obtain ⟨b, hb, hu⟩ := exists_of_vec j u
    obtain ⟨b', -, hbb⟩ := exists_conj h hb
    exact vec_unique (hβ _ _ _ hbb.symm (hα _ _ _ hbb hu)) hu
  have hαβ : ∀ u, α (β u) = u := fun u => by
    obtain ⟨b, hb, hu⟩ := exists_of_vec j u
    obtain ⟨b', -, hbb⟩ := exists_conj hi hb
    have h3 := hbb.symm
    rw [inv_inv] at h3
    exact vec_unique (hα _ _ _ h3 (hβ _ _ _ hbb hu)) hu
  let α' : (𝒯.Y j → 𝒯.S j) ≃* (𝒯.Y j → 𝒯.S j) :=
    { toFun := α, invFun := β, left_inv := hβα, right_inv := hαβ, map_mul' := map_mul α }
  choose c hc using supp_of_mulEquiv (𝒯.nonabelian j) α'
  choose d hd using supp_of_mulEquiv (𝒯.nonabelian j) α'.symm
  have hdc : ∀ y, d (c y) = y := fun y => by
    obtain ⟨s, hs⟩ := exists_ne (1 : 𝒯.S j)
    have h1 := hd _ _ (hc y _ (supp_mulSingle y s))
    rw [MulEquiv.symm_apply_apply] at h1
    by_contra hne
    have := h1 y (Ne.symm hne)
    rw [Pi.mulSingle_eq_same] at this
    exact hs this
  have hB : ∀ y, 𝒯.factor j y ≤ 𝒯.B j := fun y b ⟨u, _, hb⟩ => mem_B_of_vec hb
  refine ⟨α', c, hα, hc, fun y => le_antisymm (smul_im_le fun b hb => ?_) ?_⟩
  · obtain ⟨b', -, hbb⟩ := exists_conj h (hB y hb)
    obtain ⟨u, hu, hbu⟩ := hb
    exact ⟨b', ⟨_, hc y u hu, hα _ _ _ hbb hbu⟩, hbb⟩
  · rw [Subgroup.subset_pointwise_smul_iff, ← map_inv]
    refine smul_im_le fun b hb => ?_
    obtain ⟨b', -, hbb⟩ := exists_conj hi (hB _ hb)
    obtain ⟨u, hu, hbu⟩ := hb
    exact ⟨b', ⟨_, hdc y ▸ hd (c y) u hu, hβ _ _ _ hbb hbu⟩, hbb⟩

end Tower

/-- The point of `Y⁺` all of whose coordinates are the first copy of the coset `H`. -/
noncomputable def StageTwo.point (Z : StageTwo) (j : ℕ) : (Z.next j).Y (j + 1) :=
  fun _ => (((1 : Z.E j) : Z.F j), false)

/-- The combinatorial part of Lemma 4.  Let `α` be an automorphism of `T = S ^ Y` that maps the
factor `y` to the factor `c y`, and suppose that `α` maps the stabilizer in `T` of the point
`Z.point j` to the stabilizer of some point.  Then `c` is given by an element of `P`. -/
theorem StageTwo.exists_smul_eq (Z : StageTwo) (j : ℕ) (α : (Z.Y j → Z.S j) ≃* (Z.Y j → Z.S j))
    (c : Z.Y j → Z.Y j) (hc : ∀ y u, Supp y u → Supp (c y) (α u)) (y' : (Z.next j).Y (j + 1))
    (h : ∀ t : Z.Y j → Z.S j,
      Z.ι j (inl t) • Z.point j = Z.point j ↔ Z.ι j (inl (α t)) • y' = y') : ∃ p : Z.P j, ∀ y, c y = p • y := by
  classical
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective
    ((y' (Fin.last (j + 1)) : Z.F j × Bool)).1
  let u : Z.Y j → Z.S j := fun y => g.left (g.right • y)
  have hstar : ∀ t : Z.Y j → Z.S j, (∀ y, t y ∈ Z.A j y) ↔
      ∀ y, (u y)⁻¹ * α t (g.right • y) * u y ∈ Z.A j y := by
    intro t
    have h3 := Z.ι_inl_smul_iff j t (Z.point j) 1 rfl
    have h4 := Z.ι_inl_smul_iff j (α t) (y') g hg
    rw [inv_one, one_mul, mul_one, Z.inl_mem_H] at h3
    rw [Wr.inv_conj_inl, Z.inl_mem_H] at h4
    exact h3.symm.trans ((h t).trans h4)
  refine ⟨g.right, fun y => ?_⟩
  -- compare the orders of `A_y` and `A_{y₂}`
  let y₂ : Z.Y j := g.right⁻¹ • c y
  have hy₂ : g.right • y₂ = c y := smul_inv_smul _ _
  let f : Z.S j → Z.S j := fun s => (u y₂)⁻¹ * α (Pi.mulSingle y s) (c y) * u y₂
  have hf : Function.Injective f := fun s s' h => by
    have h3 : α (Pi.mulSingle y s) (c y) = α (Pi.mulSingle y s') (c y) :=
      mul_left_cancel (mul_right_cancel h)
    have h4 : α (Pi.mulSingle y s) = α (Pi.mulSingle y s') := by
      rw [(hc y _ (supp_mulSingle y s)).eq_mulSingle, h3,
        ← (hc y _ (supp_mulSingle y s')).eq_mulSingle]
    exact Pi.mulSingle_injective y (α.injective h4)
  have hfA : ∀ s, s ∈ Z.A j y ↔ f s ∈ Z.A j y₂ := by
    intro s
    have h3 := hstar (Pi.mulSingle y s)
    constructor
    · intro hs
      have h4 := h3.1 (fun z => by
        by_cases hz : z = y
        · subst hz; rwa [Pi.mulSingle_eq_same]
        · rw [Pi.mulSingle_eq_of_ne hz]; exact one_mem _) y₂
      rwa [hy₂] at h4
    · intro hs
      have h4 := h3.2 (fun z => by
        by_cases hz : z = y₂
        · subst hz; rw [hy₂]; exact hs
        · rw [hc y _ (supp_mulSingle y s) _ fun h => hz (by
            change z = g.right⁻¹ • c y
            rw [← h, inv_smul_smul])]
          simp) y
      rwa [Pi.mulSingle_eq_same] at h4
  have hcard : Nat.card (Z.A j y) = Nat.card (Z.A j y₂) :=
    Nat.card_congr ((Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf)).subtypeEquiv hfA)
  have h5 : y = y₂ := Z.card_A_injective j hcard
  rw [← hy₂, ← h5]

/-- **Lemma 4**, for a given index `j`: if `θ` normalizes `B_j`, `B_{j+1}` and `B_{j+2}`, then it
permutes the factors of `T_j` like an element of `P_j`. -/
theorem exists_acts_of {θ : Comm towerTwo.G} {j : ℕ}
    (h0 : MulAut.conj θ • Tower.im (towerTwo.B j) = Tower.im (towerTwo.B j))
    (h1 : MulAut.conj θ • Tower.im (towerTwo.B (j + 1)) = Tower.im (towerTwo.B (j + 1)))
    (h2 : MulAut.conj θ • Tower.im (towerTwo.B (j + 2)) = Tower.im (towerTwo.B (j + 2))) :
    ∃ p, towerTwo.Acts j θ p := by
  classical
  obtain ⟨α, c, hα, hc, hcf⟩ := Tower.exists_induced h0 h1
  obtain ⟨-, τ, -, -, hτ⟩ := Tower.exists_induced h1 h2
  have hτinj : Function.Injective τ := fun y y' h =>
    Tower.factor_injective _ (Tower.im_injective (smul_left_cancel (MulAut.conj θ)
      ((hτ y).trans (h ▸ (hτ y').symm))))
  -- `τ` is compatible with `α`
  have heq : ∀ t y, τ (towerTwo.ι j (inl t) • y) = towerTwo.ι j (inl (α t)) • τ y := by
    intro t y
    obtain ⟨b, hb, ht⟩ := Tower.exists_of_vec j t
    obtain ⟨b', -, hbb⟩ := Tower.exists_conj h0 hb
    have h3 := ht.acts y
    have h4 := (hα _ _ _ hbb ht).acts (τ y)
    have h5 : θ * towerTwo.toComm b = towerTwo.toComm b' * θ := mul_inv_eq_iff_eq_mul.1 hbb
    refine Tower.factor_injective _ (Tower.im_injective ?_)
    rw [← hτ, ← h3, ← h4, ← hτ, ← mul_smul, ← mul_smul, ← map_mul, ← map_mul, h5]
  -- so `α` maps stabilizers to stabilizers
  have hstab : ∀ t y, towerTwo.ι j (inl t) • y = y ↔ towerTwo.ι j (inl (α t)) • τ y = τ y :=
    fun t y => by rw [← heq]; exact hτinj.eq_iff.symm
  obtain ⟨p, hp⟩ := (stageTwo j).exists_smul_eq j α c hc (τ ((stageTwo j).point j)) fun t => hstab t _
  exact ⟨p, fun y => (hcf y).trans (congrArg (fun z => Tower.im (towerTwo.factor j z)) (hp y))⟩

/-- **Lemma 4**: every element of `Comm G` acts on the factors of `T_j` through an element of
`P_j`, for all large `j`. -/
theorem exists_acts (θ : Comm towerTwo.G) : ∃ m, ∀ j ≥ m, ∃ p, towerTwo.Acts j θ p := by
  obtain ⟨m, hm⟩ := Tower.exists_normalizes (fun _ _ => card_P_lt_card_S) θ
  exact ⟨m, fun j hj => exists_acts_of (hm j hj) (hm _ (by omega)) (hm _ (by omega))⟩

end JustInfiniteCommensuratorTypes
