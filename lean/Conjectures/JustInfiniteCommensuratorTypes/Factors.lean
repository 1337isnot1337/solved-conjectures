import Conjectures.JustInfiniteCommensuratorTypes.LemmaOne

/-!
# The commensurator of the group of a tower

Let `𝒯` be a tower, `M` its group and `G = B_0`.  The canonical homomorphism `𝒯.toComm : M → Comm G`
is an open embedding.

* `Tower.rel_mem_iff` is Lemma 3 of the written proof, for all towers with `|P_j| < |S_l|` for
  `j ≤ l`.  `Tower.exists_normalizes` is its consequence for the elements of `Comm G`.
* `𝒯.factor j y` is the preimage in `B_j` of the factor with index `y` of `B_j / B_{j+1} = T_j`.
  `𝒯.Acts j θ p` says that `θ ∈ Comm G` permutes these subgroups like the element `p` of `P_j`.
-/

namespace JustInfiniteCommensuratorTypes

open SemidirectProduct Topology FreeProPPerfectAutomorphisms
  FreeProPPerfectAutomorphisms.LocalIso FreeProPCommensuratorRank Pointwise

/-- A homomorphism to a group of order less than `|S|` is trivial if it factors through a surjection
to a power of the simple group `S`. -/
theorem eq_one_of_card_lt {B X S P : Type} [Group B] [Finite X] [Group S] [IsSimpleGroup S]
    [Group P] [Finite P] {q : B →* (X → S)} (hq : Function.Surjective q) {ψ : B →* P}
    (hk : q.ker ≤ ψ.ker) (hc : Nat.card P < Nat.card S) : ψ = 1 := by
  classical
  let f : (X → S) →* P := q.liftOfSurjective hq ⟨ψ, hk⟩
  have hf : ∀ b, f (q b) = ψ b := fun b =>
    q.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hq) ⟨ψ, hk⟩ b
  have h1 : ∀ x s, f (Pi.mulSingle x s) = 1 := fun x s => by
    let g : S →* P := f.comp (MonoidHom.mulSingle (fun _ : X => S) x)
    rcases (MonoidHom.normal_ker g).eq_bot_or_eq_top with h | h
    · exact absurd hc (not_lt.2 (Nat.card_le_card_of_injective g ((MonoidHom.ker_eq_bot_iff g).1 h)))
    · exact MonoidHom.mem_ker.1 (h ▸ Subgroup.mem_top s : s ∈ g.ker)
  ext b
  rw [← hf]
  exact Subgroup.pi_mem_of_mulSingle_mem (H := f.ker) (q b) fun x => h1 x _

namespace Tower

variable {𝒯 : Tower}

/-! ### Projections as homomorphisms -/

/-- The projection `σ_j : M_j → P_j`. -/
noncomputable def proj (j : ℕ) : 𝒯.level j →* 𝒯.P j :=
  MonoidHom.mk' (fun g => g.2.choose) fun g h =>
    (g * h).2.choose_spec.unique (g.2.choose_spec.mul h.2.choose_spec)

theorem proj_spec {j : ℕ} (g : 𝒯.level j) : 𝒯.Val g j (proj j g) := g.2.choose_spec

/-- The homomorphism `B_j → T_j` with kernel `B_{j+1}`. -/
noncomputable def vec (j : ℕ) : 𝒯.B j →* (𝒯.Y j → 𝒯.S j) :=
  MonoidHom.mk' (fun b => (exists_vec b.2).choose) fun a b => by
    have h1 := (exists_vec (a * b).2).choose_spec
    have h2 := (exists_vec a.2).choose_spec.mul (exists_vec b.2).choose_spec
    refine inl_injective (𝒯.ι_injective j ?_)
    rw [h1.unique h2, map_mul, map_mul]

theorem vec_spec {j : ℕ} (b : 𝒯.B j) : 𝒯.Val b (j + 1) (𝒯.ι j (inl (vec j b))) :=
  (exists_vec b.2).choose_spec

theorem vec_unique {b : 𝒯.M} {j : ℕ} {u v : 𝒯.Y j → 𝒯.S j}
    (hu : 𝒯.Val b (j + 1) (𝒯.ι j (inl u))) (hv : 𝒯.Val b (j + 1) (𝒯.ι j (inl v))) : u = v :=
  inl_injective (𝒯.ι_injective j (hu.unique hv))

theorem vec_surjective (j : ℕ) : Function.Surjective (vec (𝒯 := 𝒯) j) := fun u => by
  obtain ⟨b, hb, h⟩ := exists_of_vec j u
  exact ⟨⟨b, hb⟩, vec_unique (vec_spec ⟨b, hb⟩) h⟩

/-! ### Lemma 3 -/

variable (𝒯) in
/-- The profinite group `G = B_0`. -/
abbrev G : Type := 𝒯.B 0

theorem G_mem_level (g : 𝒯.G) (j : ℕ) : (g : 𝒯.M) ∈ 𝒯.level j :=
  level_mono (Nat.zero_le j) (B_le_level 0 g.2)

/-- One half of Lemma 3. -/
theorem rel_mem (hc : ∀ j l, j ≤ l → Nat.card (𝒯.P j) < Nat.card (𝒯.S l)) (φ : LocalIso 𝒯.G)
    {m : ℕ} (hm : ∀ g : 𝒯.G, (g : 𝒯.M) ∈ 𝒯.B m → g ∈ φ.src) {j : ℕ} (hj : m ≤ j) {u v : 𝒯.G}
    (h : φ.Rel u v) (hu : (u : 𝒯.M) ∈ 𝒯.B j) : (v : 𝒯.M) ∈ 𝒯.B j := by
  -- the statement for `B_k` in place of `B_j`, for a large `k`
  obtain ⟨l, hl⟩ : ∃ l, ∀ u v, φ.Rel u v → (u : 𝒯.M) ∈ 𝒯.B l → (v : 𝒯.M) ∈ 𝒯.B j := by
    let V : Subgroup φ.src := ((𝒯.B j).comap (𝒯.B 0).subtype).comap φ.map.toMonoidHom
    have hV : IsOpen (V : Set φ.src) :=
      ((𝒯.isOpen_B j).preimage continuous_subtype_val).preimage φ.map.continuous_toFun
    obtain ⟨l, hl⟩ := exists_B_le (O := (V.map φ.src.subtype).map (𝒯.B 0).subtype)
      ((𝒯.isOpen_B 0).isOpenMap_subtype_val _ (φ.isOpen_src.isOpenMap_subtype_val _ hV))
    refine ⟨l, ?_⟩
    rintro u _ ⟨hu, rfl⟩ hul
    obtain ⟨_, ⟨w, hw, rfl⟩, h⟩ := hl hul
    have : w = ⟨u, hu⟩ := Subtype.ext (Subtype.ext h)
    subst this
    exact hw
  have key : ∀ n k, j ≤ k → l ≤ k + n →
      ∀ u v, φ.Rel u v → (u : 𝒯.M) ∈ 𝒯.B k → (v : 𝒯.M) ∈ 𝒯.B j := by
    intro n
    induction n with
    | zero => exact fun k _ hk u v h hu => hl u v h (B_anti hk hu)
    | succ n ih =>
      intro k hjk hk u v h hu
      have hs : ∀ b : 𝒯.B k, (⟨b, B_anti (Nat.zero_le k) b.2⟩ : 𝒯.G) ∈ φ.src := fun b =>
        hm _ (B_anti (hj.trans hjk) b.2)
      -- the homomorphism `b ↦ σ_j(φ(b))` on `B_k`
      let inc : 𝒯.B k →* φ.src := MonoidHom.mk' (fun b => ⟨_, hs b⟩) fun _ _ => rfl
      let val : φ.tgt →* 𝒯.level j := MonoidHom.mk' (fun g => ⟨(g : 𝒯.G), G_mem_level (g : 𝒯.G) j⟩)
        fun _ _ => rfl
      let ψ : 𝒯.B k →* 𝒯.P j := (proj j).comp (val.comp (φ.iso.toMulEquiv.toMonoidHom.comp inc))
      have hψ : ∀ b, 𝒯.Val (φ.iso (inc b) : 𝒯.G) j (ψ b) := fun b =>
        proj_spec (val (φ.iso (inc b)))
      have h1 : ψ = 1 := by
        refine eq_one_of_card_lt (vec_surjective k) (fun b hb => ?_) (hc j k hjk)
        have h2 : (b : 𝒯.M) ∈ 𝒯.B (k + 1) := (vec_spec b).eq_of (by
          rw [MonoidHom.mem_ker.1 hb, map_one, map_one])
        exact (hψ b).unique (ih (k + 1) (by omega) (by omega) _ _ ⟨hs b, rfl⟩ h2)
      obtain ⟨hu', rfl⟩ := h
      have h2 := hψ ⟨u, hu⟩
      rw [h1] at h2
      exact h2
  exact key l j le_rfl (by omega) u v h hu

/-- **Lemma 3.**  Let `φ` be an isomorphism between open subgroups `U` and `U'` of `G = B_0` that
both contain `B_m`.  Then `φ(B_j) = B_j` for all `j ≥ m`. -/
theorem rel_mem_iff (hc : ∀ j l, j ≤ l → Nat.card (𝒯.P j) < Nat.card (𝒯.S l)) (φ : LocalIso 𝒯.G)
    {m : ℕ} (hm : ∀ g : 𝒯.G, (g : 𝒯.M) ∈ 𝒯.B m → g ∈ φ.src)
    (hm' : ∀ g : 𝒯.G, (g : 𝒯.M) ∈ 𝒯.B m → g ∈ φ.tgt) {j : ℕ} (hj : m ≤ j) {u v : 𝒯.G}
    (h : φ.Rel u v) : (u : 𝒯.M) ∈ 𝒯.B j ↔ (v : 𝒯.M) ∈ 𝒯.B j :=
  ⟨rel_mem hc φ hm hj h, rel_mem hc φ.inv hm' hj (inv_rel.2 h)⟩

/-! ### The embedding of `M` in `Comm G` -/

variable (𝒯) in
theorem isOpenEmbedding_G : IsOpenEmbedding (𝒯.B 0).subtype :=
  (𝒯.isOpen_B 0).isOpenEmbedding_subtypeVal

variable (𝒯) in
/-- The canonical homomorphism `M → Comm G`. -/
noncomputable def toComm : 𝒯.M →* Comm 𝒯.G := envMap 𝒯.isOpenEmbedding_G

theorem toComm_coe (g : 𝒯.G) : 𝒯.toComm g = emb g := envMap_apply 𝒯.isOpenEmbedding_G g

variable (𝒯) in
theorem isOpenEmbedding_toComm : IsOpenEmbedding 𝒯.toComm :=
  isOpenEmbedding_envMap 𝒯.isOpenEmbedding_G 𝒯.virtualCenter_M

theorem toComm_injective : Function.Injective 𝒯.toComm := 𝒯.isOpenEmbedding_toComm.injective

/-- The image of a subgroup of `M` in `Comm G`. -/
noncomputable def im (K : Subgroup 𝒯.M) : Subgroup (Comm 𝒯.G) := K.map 𝒯.toComm

theorem im_injective : Function.Injective (im (𝒯 := 𝒯)) := Subgroup.map_injective toComm_injective

/-- An open subgroup of `Comm G` contains the image of some `B_m`. -/
theorem exists_im_le {N : Subgroup (Comm 𝒯.G)} (hN : IsOpen (N : Set (Comm 𝒯.G))) :
    ∃ m, ∀ b ∈ 𝒯.B m, 𝒯.toComm b ∈ N :=
  exists_B_le (O := N.comap 𝒯.toComm) (hN.preimage 𝒯.isOpenEmbedding_toComm.continuous)

/-- A subgroup of `Comm G` is open if it contains the image of some `B_m`. -/
theorem isOpen_of_im_le {N : Subgroup (Comm 𝒯.G)} {m : ℕ} (h : ∀ b ∈ 𝒯.B m, 𝒯.toComm b ∈ N) :
    IsOpen (N : Set (Comm 𝒯.G)) := by
  refine Subgroup.isOpen_mono (H₁ := im (𝒯.B m)) ?_
    (𝒯.isOpenEmbedding_toComm.isOpenMap _ (𝒯.isOpen_B m))
  rintro _ ⟨b, hb, rfl⟩
  exact h b hb

/-- An element of `Comm G` is trivial if it commutes with the image of some `B_m`. -/
theorem eq_one_of_commute_im {θ : Comm 𝒯.G} {m : ℕ}
    (h : ∀ b ∈ 𝒯.B m, θ * 𝒯.toComm b = 𝒯.toComm b * θ) : θ = 1 :=
  eq_one_of_commute (virtualCenter_sub (𝒯.isOpen_B 0)) (U := (𝒯.B m).subgroupOf (𝒯.B 0))
    ((𝒯.isOpen_B m).preimage continuous_subtype_val) fun u hu => by
      rw [← toComm_coe]; exact h u hu

/-- By Lemma 3 every element of `Comm G` normalizes `B_j` for all large `j`. -/
theorem exists_normalizes (hc : ∀ j l, j ≤ l → Nat.card (𝒯.P j) < Nat.card (𝒯.S l))
    (θ : Comm 𝒯.G) : ∃ m, ∀ j ≥ m, MulAut.conj θ • im (𝒯.B j) = im (𝒯.B j) := by
  obtain ⟨φ, rfl⟩ := commOf_surjective θ
  obtain ⟨m, hm⟩ := exists_B_le (O := (φ.src ⊓ φ.tgt).map (𝒯.B 0).subtype)
    ((𝒯.isOpen_B 0).isOpenMap_subtype_val _ (φ.isOpen_src.inter φ.isOpen_tgt))
  have hm' : ∀ g : 𝒯.G, (g : 𝒯.M) ∈ 𝒯.B m → g ∈ φ.src ∧ g ∈ φ.tgt := fun g hg => by
    obtain ⟨g', h, hg'⟩ := hm hg
    exact (Subtype.ext hg' : g' = g) ▸ h
  refine ⟨m, fun j hj => ?_⟩
  have h1 : ∀ {u v : 𝒯.G}, φ.Rel u v → ((u : 𝒯.M) ∈ 𝒯.B j ↔ (v : 𝒯.M) ∈ 𝒯.B j) := fun h =>
    rel_mem_iff hc φ (fun g hg => (hm' g hg).1) (fun g hg => (hm' g hg).2) hj h
  have h2 : ∀ b ∈ 𝒯.B j, ∃ g : 𝒯.G, (g : 𝒯.M) = b ∧ g ∈ φ.src ∧ g ∈ φ.tgt := fun b hb =>
    ⟨⟨b, B_anti (Nat.zero_le j) hb⟩, rfl, hm' _ (B_anti hj hb)⟩
  refine le_antisymm ?_ ?_
  · rintro _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩
    obtain ⟨g, rfl, hg, -⟩ := h2 b hb
    obtain ⟨v, hv⟩ := exists_rel φ hg
    refine ⟨v, (h1 hv).1 hb, ?_⟩
    change 𝒯.toComm v = commOf φ * 𝒯.toComm g * (commOf φ)⁻¹
    rw [toComm_coe, toComm_coe, conj_emb φ hv]
  · rintro _ ⟨b, hb, rfl⟩
    obtain ⟨g, rfl, -, hg⟩ := h2 b hb
    obtain ⟨v, hv⟩ := exists_rel φ.inv hg
    rw [inv_rel] at hv
    refine ⟨_, ⟨v, (h1 hv).2 hb, rfl⟩, ?_⟩
    change commOf φ * 𝒯.toComm v * (commOf φ)⁻¹ = 𝒯.toComm g
    rw [toComm_coe, toComm_coe, conj_emb φ hv]

/-! ### The factors of `T_j` -/

variable (𝒯) in
/-- The preimage in `B_j` of the factor `S_{j,y}` of `T_j`. -/
def factor (j : ℕ) (y : 𝒯.Y j) : Subgroup 𝒯.M where
  carrier := {b | ∃ u, Supp y u ∧ 𝒯.Val b (j + 1) (𝒯.ι j (inl u))}
  one_mem' := ⟨1, fun _ _ => rfl, (Val.one _).eq_of (by rw [map_one, map_one])⟩
  mul_mem' := by
    rintro a b ⟨u, hu, ha⟩ ⟨v, hv, hb⟩
    refine ⟨u * v, fun z hz => ?_, (ha.mul hb).eq_of (by rw [map_mul, map_mul])⟩
    rw [Pi.mul_apply, hu z hz, hv z hz, one_mul]
  inv_mem' := by
    rintro a ⟨u, hu, ha⟩
    refine ⟨u⁻¹, fun z hz => ?_, ha.inv.eq_of (by rw [map_inv, map_inv])⟩
    rw [Pi.inv_apply, hu z hz, inv_one]

theorem factor_injective (j : ℕ) : Function.Injective (𝒯.factor j) := fun y y' h => by
  classical
  by_contra hne
  obtain ⟨s, hs⟩ := exists_ne (1 : 𝒯.S j)
  obtain ⟨b, -, hb⟩ := exists_of_vec j (Pi.mulSingle y s)
  obtain ⟨u, hu, hb'⟩ := (h ▸ ⟨_, supp_mulSingle y s, hb⟩ : b ∈ 𝒯.factor j y')
  have h1 := hu y hne
  rw [← vec_unique hb hb', Pi.mulSingle_eq_same] at h1
  exact hs h1

variable (𝒯) in
/-- `θ` permutes the factors of `T_j` in the same way as the element `p` of `P_j`; so `p` is the
element `σ_j(θ)` of the written proof. -/
def Acts (j : ℕ) (θ : Comm 𝒯.G) (p : 𝒯.P j) : Prop :=
  ∀ y, MulAut.conj θ • im (𝒯.factor j y) = im (𝒯.factor j (p • y))

theorem Acts.mul {j : ℕ} {θ θ' : Comm 𝒯.G} {p p' : 𝒯.P j} (h : 𝒯.Acts j θ p)
    (h' : 𝒯.Acts j θ' p') : 𝒯.Acts j (θ * θ') (p * p') := fun y => by
  rw [map_mul, mul_smul, h' y, h (p' • y), mul_smul]

theorem Acts.inv {j : ℕ} {θ : Comm 𝒯.G} {p : 𝒯.P j} (h : 𝒯.Acts j θ p) :
    𝒯.Acts j θ⁻¹ p⁻¹ := fun y => by
  rw [map_inv, inv_smul_eq_iff, h, smul_inv_smul]

theorem Acts.one (j : ℕ) : 𝒯.Acts j 1 1 := fun y => by rw [map_one, one_smul, one_smul]

theorem Acts.unique {j : ℕ} {θ : Comm 𝒯.G} {p q : 𝒯.P j} (h : 𝒯.Acts j θ p)
    (h' : 𝒯.Acts j θ q) : p = q :=
  FaithfulSMul.eq_of_smul_eq_smul (α := 𝒯.Y j) fun y =>
    factor_injective j (im_injective ((h y).symm.trans (h' y)))

/-- An element `g` of `M_j` permutes the factors of `T_j` like `σ_j(g)`. -/
theorem Val.acts {g : 𝒯.M} {j : ℕ} {a : 𝒯.P j} (h : 𝒯.Val g j a) :
    𝒯.Acts j (𝒯.toComm g) a := by
  have key : ∀ {g : 𝒯.M} {a : 𝒯.P j}, 𝒯.Val g j a → ∀ y, ∀ b ∈ 𝒯.factor j y,
      g * b * g⁻¹ ∈ 𝒯.factor j (a • y) := by
    rintro g a h y b ⟨u, hu, hb⟩
    obtain ⟨e, rfl, he⟩ := h.succ
    obtain ⟨v, hv, huv⟩ := Wr.conj_supp e hu
    exact ⟨v, hv, (he.conj hb).eq_of (by rw [← huv, map_mul, map_mul, map_inv])⟩
  intro y
  refine le_antisymm ?_ ?_
  · rintro _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨_, key h y b hb, by rw [map_mul, map_mul, map_inv]; rfl⟩
  · rintro _ ⟨b, hb, rfl⟩
    have h1 := key h.inv _ b hb
    rw [inv_smul_smul] at h1
    refine ⟨_, ⟨_, h1, rfl⟩, ?_⟩
    · change 𝒯.toComm g * 𝒯.toComm (g⁻¹ * b * g⁻¹⁻¹) * (𝒯.toComm g)⁻¹ = 𝒯.toComm b
      rw [← map_mul, ← map_inv, ← map_mul]
      congr 1; group

end Tower

end JustInfiniteCommensuratorTypes
