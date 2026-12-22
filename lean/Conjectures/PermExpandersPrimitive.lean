import Conjectures.PermExpandersAlternating
import Conjectures.PermExpandersBlocks

/-!
# One Level of Minimal Blocks (`primitive.md` §§3–4)

Completes the formalization of `results/permutation-group-expanders/primitive.md`:
1. **Alternating core (`kernel_alt_subdirect_good_list`, `primitive.md` §3):**
   The joint kernel `D = ⨅ B, (qHom B).ker` embeds as a direct product of active
   alternating factors `Alt(r)` with `∑ r ≤ n`, yielding a good list of length
   `≤ altConst * (1 + n)`.
2. **Dyadic block-size grouping (`kernel_quotient_dyadic_good_list`, `primitive.md` §4):**
   Partitioning blocks by `j = ⌊log₂ log₂ |B|⌋`, solving each class via
   `sync_subdirect_product`, and combining downward with `normal_extension_good` and
   `dyadic_block_cost_nat` produces a good list for `K ⧸ D` of length
   `≤ smallStepConst * M_dyad * n + 1`.
3. **One-level block kernel theorem (`one_level_block_kernel_good_list`, `primitive.md` §§3–4):**
   Under `GabberGalilBound`, `KassabovGridShiftKazhdan`, and `MarotiPrimitiveClassification`,
   every `G ≤ Equiv.Perm (Fin n)` (`n ≥ 1`) admits `n' ≤ n / 2` and
   `φ : G →* Equiv.Perm (Fin n')` whose kernel `φ.ker` has a good list of length
   `≤ oneLevelConst * n`.
-/

namespace PermExpanders

open scoped BigOperators Classical

section OneLevelTheorem

private def smallStepConst : ℕ := syncConst * 261 ^ syncExp

private lemma mul_reassoc_4 (a b c d : ℕ) : a * b * (c * d) = (a * c) * (b * d) := by ring

private lemma mul_reassoc_dyad (a b c d : ℕ) : a * (b * (c * d)) = b * (c * a * d) := by ring

private lemma oneLevel_arith (E A S M n : ℕ) :
    E * (2 * (A * n) + S * M * n + n) = E * (2 * A + S * M + 1) * n := by ring

/-- Permutation action of `G` on a `G`-invariant set of blocks `blocks`. -/
private noncomputable def blockPermHom {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n)))
    (blocks : Finset (Finset (Fin n)))
    (hB_inv : ∀ g ∈ G, ∀ B ∈ blocks, B.image g ∈ blocks) :
    G →* Equiv.Perm blocks where
  toFun g :=
    { toFun := fun B => ⟨B.1.image g.1, hB_inv g.1 g.2 B.1 B.2⟩
      invFun := fun B =>
        ⟨B.1.image (g.1⁻¹ : Equiv.Perm (Fin n)), hB_inv g.1⁻¹ (G.inv_mem g.2) B.1 B.2⟩
      left_inv := fun B => by
        ext z; simp only [Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; simpa using hy
        · intro hz; exact ⟨g.1 z, ⟨z, hz, rfl⟩, by simp⟩
      right_inv := fun B => by
        ext z; simp only [Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; simpa using hy
        · intro hz; exact ⟨(g.1⁻¹ : Equiv.Perm (Fin n)) z, ⟨z, hz, rfl⟩, by simp⟩ }
  map_one' := by apply Equiv.ext; intro B; apply Subtype.ext; ext z; simp
  map_mul' g₁ g₂ := by
    apply Equiv.ext; intro B; apply Subtype.ext; ext z
    change z ∈ B.1.image (g₁.1 * g₂.1) ↔ z ∈ (B.1.image g₂.1).image g₁.1
    simp [Finset.mem_image]

/-- Homomorphism `G →* Equiv.Perm (Fin blocks.card)` induced by the action on `blocks`. -/
private noncomputable def blockActionHom {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n)))
    (blocks : Finset (Finset (Fin n)))
    (hB_inv : ∀ g ∈ G, ∀ B ∈ blocks, B.image g ∈ blocks) :
    G →* Equiv.Perm (Fin blocks.card) :=
  (permCongrMulEquiv (Fintype.equivFinOfCardEq (Fintype.card_coe blocks))).toMonoidHom.comp
    (blockPermHom G blocks hB_inv)

private lemma blockActionHom_ker_fix {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n)))
    (blocks : Finset (Finset (Fin n)))
    (hB_inv : ∀ g ∈ G, ∀ B ∈ blocks, B.image g ∈ blocks)
    (g : (blockActionHom G blocks hB_inv).ker) (B : blocks) :
    B.1.image g.1.1 = B.1 := by
  have h1 : blockPermHom G blocks hB_inv g.1 = 1 := by
    apply (permCongrMulEquiv (Fintype.equivFinOfCardEq (Fintype.card_coe blocks))).injective
    rw [map_one]
    exact g.2
  exact congrArg (fun p : Equiv.Perm blocks => (p B).1) h1

/-- Restriction of a block-fixing subgroup `K ≤ G` to the induced group on block `B`. -/
private def blockKernelProj {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n)))
    (blocks : Finset (Finset (Fin n)))
    (K : Subgroup G)
    (hK_fix : ∀ (g : K) (B : blocks), B.1.image g.1.1 = B.1)
    (B : blocks) :
    K →* blockInducedGroup G B.1 where
  toFun g :=
    ⟨{ toFun := fun x => ⟨g.1.1 x.1,
         (Finset.ext_iff.mp (hK_fix g B) (g.1.1 x.1)).mp
           (Finset.mem_image_of_mem g.1.1 x.2)⟩
       invFun := fun x => ⟨g.1.1⁻¹ x.1, by
         have hx : x.1 ∈ B.1.image g.1.1 :=
           (Finset.ext_iff.mp (hK_fix g B) x.1).mpr x.2
         rcases Finset.mem_image.mp hx with ⟨w, hw, hgw⟩
         have : w = g.1.1⁻¹ x.1 := by rw [← hgw]; simp
         exact this ▸ hw⟩
       left_inv := fun x => by apply Subtype.ext; simp
       right_inv := fun x => by apply Subtype.ext; simp },
     ⟨g.1.1, g.1.2, hK_fix g B, fun _ => rfl⟩⟩
  map_one' := by apply Subtype.ext; apply Equiv.ext; intro x; apply Subtype.ext; rfl
  map_mul' _ _ := by apply Subtype.ext; apply Equiv.ext; intro x; apply Subtype.ext; rfl

private lemma blockKernelProj_apply {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n)))
    (blocks : Finset (Finset (Fin n)))
    (K : Subgroup G)
    (hK_fix : ∀ (g : K) (B : blocks), B.1.image g.1.1 = B.1)
    (B : blocks) (g : K) (x : B.1) :
    ((blockKernelProj G blocks K hK_fix B g).1 x).1 = g.1.1 x.1 := rfl

private lemma blockKernelProj_range_normal {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n)))
    (blocks : Finset (Finset (Fin n)))
    (K : Subgroup G) [K.Normal]
    (hK_fix : ∀ (g : K) (B : blocks), B.1.image g.1.1 = B.1)
    (B : blocks) :
    ((blockKernelProj G blocks K hK_fix B).range).Normal := by
  refine ⟨fun τ hτ σ => ?_⟩
  rcases hτ with ⟨g, rfl⟩
  rcases σ.2 with ⟨h, hhG, hhB, hhact⟩
  have hconj_K : (⟨h, hhG⟩ : G) * g.1 * (⟨h, hhG⟩ : G)⁻¹ ∈ K :=
    (inferInstance : K.Normal).conj_mem g.1 g.2 ⟨h, hhG⟩
  refine ⟨⟨⟨h, hhG⟩ * g.1 * ⟨h, hhG⟩⁻¹, hconj_K⟩, ?_⟩
  apply Subtype.ext; apply Equiv.ext; intro x; apply Subtype.ext
  rw [blockKernelProj_apply]
  simp only [Subgroup.coe_mul, InvMemClass.coe_inv, Equiv.Perm.mul_apply]
  rw [hhact, blockKernelProj_apply]
  have hinv_act : (σ.1⁻¹ x).1 = h⁻¹ x.1 := by
    have h1 := hhact (σ.1⁻¹ x)
    have happ : σ.1 (σ.1⁻¹ x) = x := σ.1.apply_symm_apply x
    rw [happ] at h1
    exact Equiv.Perm.eq_inv_iff_eq.mpr h1.symm
  rw [hinv_act]

private lemma blockKernelProj_iInf_ker {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n)))
    (blocks : Finset (Finset (Fin n)))
    (hB_cov : ∀ x ∈ movedPts G, ∃ B ∈ blocks, x ∈ B)
    (K : Subgroup G)
    (hK_fix : ∀ (g : K) (B : blocks), B.1.image g.1.1 = B.1) :
    (⨅ B : blocks, (blockKernelProj G blocks K hK_fix B).ker) = ⊥ := by
  ext g
  simp only [Subgroup.mem_iInf, MonoidHom.mem_ker, Subgroup.mem_bot]
  constructor
  · intro hall
    apply Subtype.ext; apply Subtype.ext
    refine Equiv.ext fun x => ?_
    by_cases hx : x ∈ movedPts G
    · obtain ⟨B, hB, hxB⟩ := hB_cov x hx
      have h1 := hall ⟨B, hB⟩
      exact congrArg (fun τ : blockInducedGroup G B => (τ.1 ⟨x, hxB⟩).1) h1
    · by_contra hne
      exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, g.1.1, g.1.2, hne⟩)
  · rintro rfl B; exact map_one _

/-- Step 1 of `one_level_block_kernel_good_list` (`primitive.md` §3):
the alternating core `D = ⨅ B, (qHom B).ker` embeds as a direct product of active
alternating factors `Alt(r)` with `∑ r ≤ n`, yielding a good list of length
`≤ altConst * (1 + n)`. -/
private lemma kernel_alt_subdirect_good_list
    {n altConst : ℕ}
    (halt_prod : ∀ (b : ℕ) (r : Fin b → ℕ), (∀ ν : Fin b, 5 ≤ r ν) →
      ∃ (m : ℕ) (S : Fin m → (∀ ν : Fin b, alternatingGroup (Fin (r ν)))),
        m ≤ altConst * (1 + ∑ ν : Fin b, r ν) ∧ IsGoodList S)
    (G : Subgroup (Equiv.Perm (Fin n)))
    (blocks : Finset (Finset (Fin n)))
    (hB_disj : ∀ B₁ ∈ blocks, ∀ B₂ ∈ blocks, B₁ ≠ B₂ → Disjoint B₁ B₂)
    {K : Type} [Group K] [Fintype K]
    (projK : ∀ B : blocks, K →* blockInducedGroup G B.1)
    (hprojK_inj : (⨅ B : blocks, (projK B).ker) = ⊥)
    (Q : blocks → Type) [∀ B, Group (Q B)] [∀ B, Fintype (Q B)]
    (qHom : ∀ B : blocks, K →* Q B)
    (tAlt rAlt : blocks → ℕ)
    (altHom : ∀ B : blocks, Fin (tAlt B) → (qHom B).ker →* alternatingGroup (Fin (rAlt B)))
    (halt_size : ∀ B : blocks, 0 < tAlt B → 5 ≤ rAlt B ∧ tAlt B * rAlt B ≤ B.1.card)
    (halt_dich : ∀ B : blocks, ∀ i : Fin (tAlt B),
      (altHom B i).range = ⊥ ∨ (altHom B i).range = ⊤)
    (halt_ker : ∀ B : blocks,
      (⨅ i : Fin (tAlt B), (altHom B i).ker) = (projK B).ker.subgroupOf (qHom B).ker)
    (D : Subgroup K) [D.Normal] [Fintype D]
    (hD_eq : D = ⨅ B : blocks, (qHom B).ker) :
    ∃ (mD : ℕ) (SD : Fin mD → D), mD ≤ altConst * (1 + n) ∧ IsGoodList SD := by
  let resAlt (B : blocks) (i : Fin (tAlt B)) : D →* alternatingGroup (Fin (rAlt B)) :=
    (altHom B i).comp
      { toFun := fun d => ⟨d.1, Subgroup.mem_iInf.mp (hD_eq.le d.2) B⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
  have hres_dich : ∀ (B : blocks) (i : Fin (tAlt B)),
      (resAlt B i).range = ⊥ ∨ (resAlt B i).range = ⊤ := by
    intro B i
    have hr5 := (halt_size B (Fin.pos i)).1
    have : IsSimpleGroup (alternatingGroup (Fin (rAlt B))) :=
      alternatingGroup.isSimpleGroup (by simpa using hr5)
    rcases halt_dich B i with hbot | htop
    · left
      ext α
      simp only [Subgroup.mem_bot, MonoidHom.mem_range]
      constructor
      · rintro ⟨d, rfl⟩
        exact Subgroup.mem_bot.mp (hbot ▸ ⟨⟨d.1, Subgroup.mem_iInf.mp (hD_eq.le d.2) B⟩, rfl⟩)
      · rintro rfl; exact ⟨1, map_one _⟩
    · have hsurj : Function.Surjective (altHom B i) := by
        intro α
        have : α ∈ (altHom B i).range := by rw [htop]; trivial
        exact this
      let D_sub : Subgroup (qHom B).ker := D.subgroupOf (qHom B).ker
      have hD_sub_norm : D_sub.Normal := (inferInstance : D.Normal).comap (qHom B).ker.subtype
      have hrange_eq : (resAlt B i).range = D_sub.map (altHom B i) := by
        ext α
        simp only [MonoidHom.mem_range, Subgroup.mem_map, D_sub, Subgroup.mem_subgroupOf]
        constructor
        · rintro ⟨d, rfl⟩; exact ⟨⟨d.1, Subgroup.mem_iInf.mp (hD_eq.le d.2) B⟩, d.2, rfl⟩
        · rintro ⟨x, hxD, rfl⟩; exact ⟨⟨x.1, hxD⟩, rfl⟩
      rw [hrange_eq]
      have : (D_sub.map (altHom B i)).Normal := hD_sub_norm.map (altHom B i) hsurj
      exact IsSimpleGroup.eq_bot_or_eq_top_of_normal _
  let ι := {p : Σ B : blocks, Fin (tAlt B) // (resAlt p.1 p.2).range = ⊤}
  have hactive_surj : ∀ α : ι, Function.Surjective (resAlt α.1.1 α.1.2) := by
    intro α y
    have : y ∈ (resAlt α.1.1 α.1.2).range := by rw [α.2]; trivial
    exact this
  have : ∀ α : ι, IsSimpleGroup (alternatingGroup (Fin (rAlt α.1.1))) := fun α =>
    alternatingGroup.isSimpleGroup (by simpa using (halt_size α.1.1 (Fin.pos α.1.2)).1)
  let allAct : List ι := (Finset.univ : Finset ι).toList
  obtain ⟨kept, _, _, hkept_ker, hkept_surj⟩ :=
    greedy_independent_coordinates (V := D)
      (fun α : ι => alternatingGroup (Fin (rAlt α.1.1)))
      (fun α => resAlt α.1.1 α.1.2) hactive_surj allAct
  let kd : List ι := kept.dedup
  have hkd_nodup : kd.Nodup := List.nodup_dedup kept
  have hkd_ker : (⨅ α ∈ kd, (resAlt α.1.1 α.1.2).ker) = ⊥ := by
    have h1 : (⨅ α ∈ kd, (resAlt α.1.1 α.1.2).ker) = ⨅ α ∈ allAct, (resAlt α.1.1 α.1.2).ker := by
      rw [← hkept_ker]; ext d; simp [kd, Subgroup.mem_iInf, List.mem_dedup]
    rw [h1]
    ext d
    simp only [Subgroup.mem_iInf, MonoidHom.mem_ker, Subgroup.mem_bot]
    constructor
    · intro hall
      apply Subtype.ext
      have hmem_bot : d.1 ∈ (⨅ B : blocks, (projK B).ker) := by
        refine Subgroup.mem_iInf.mpr fun B => ?_
        have hmem_ker : (⟨d.1, Subgroup.mem_iInf.mp (hD_eq.le d.2) B⟩ : (qHom B).ker) ∈
            (projK B).ker.subgroupOf (qHom B).ker := by
          rw [← halt_ker B]
          refine Subgroup.mem_iInf.mpr fun i => ?_
          rcases hres_dich B i with hbot | htop
          · exact Subgroup.mem_bot.mp (hbot ▸ ⟨d, rfl⟩)
          · exact hall ⟨⟨B, i⟩, htop⟩ (Finset.mem_toList.mpr (Finset.mem_univ _))
        exact hmem_ker
      rwa [hprojK_inj, Subgroup.mem_bot] at hmem_bot
    · rintro rfl α _; exact map_one _
  let ψD : D →* (∀ idx : Fin kd.length, alternatingGroup (Fin (rAlt (kd.get idx).1.1))) :=
    { toFun := fun d idx => resAlt (kd.get idx).1.1 (kd.get idx).1.2 d
      map_one' := by funext idx; exact map_one _
      map_mul' := fun x y => by funext idx; exact map_mul _ x y }
  have hψD_surj : Function.Surjective ψD := by
    intro y
    let y_full : ∀ α : ι, alternatingGroup (Fin (rAlt α.1.1)) := fun α =>
      if h : ∃ idx : Fin kd.length, kd.get idx = α then
        cast (congrArg (fun β : ι => ↥(alternatingGroup (Fin (rAlt β.1.1)))) (Classical.choose_spec h))
          (y (Classical.choose h))
      else 1
    obtain ⟨d, hd⟩ := hkept_surj y_full
    refine ⟨d, funext fun idx => ?_⟩
    have hd_eq := hd (kd.get idx) (List.mem_dedup.mp (List.get_mem kd idx))
    change resAlt (kd.get idx).1.1 (kd.get idx).1.2 d = y idx
    rw [hd_eq]
    have hex : ∃ idx' : Fin kd.length, kd.get idx' = kd.get idx := ⟨idx, rfl⟩
    simp only [y_full, hex, ↓reduceDIte]
    have hidx_eq : Classical.choose hex = idx :=
      (List.Nodup.get_inj_iff hkd_nodup).mp (Classical.choose_spec hex)
    have hcast : ∀ (idx₁ idx₂ : Fin kd.length) (h : kd.get idx₁ = kd.get idx₂),
        idx₁ = idx₂ →
        cast (congrArg (fun β : ι => ↥(alternatingGroup (Fin (rAlt β.1.1)))) h) (y idx₁) = y idx₂ := by
      rintro idx₁ _ h rfl; rfl
    exact hcast (Classical.choose hex) idx (Classical.choose_spec hex) hidx_eq
  have hψD_inj : Function.Injective ψD := by
    rw [injective_iff_map_eq_one]
    intro d hd
    have hd_mem : d ∈ (⨅ α ∈ kd, (resAlt α.1.1 α.1.2).ker) := by
      refine Subgroup.mem_iInf.mpr fun α => Subgroup.mem_iInf.mpr fun hα => ?_
      obtain ⟨idx, rfl⟩ := List.mem_iff_get.mp hα
      exact congrFun hd idx
    rwa [hkd_ker, Subgroup.mem_bot] at hd_mem
  let eD : (∀ idx : Fin kd.length, alternatingGroup (Fin (rAlt (kd.get idx).1.1))) ≃* D :=
    (MulEquiv.ofBijective ψD ⟨hψD_inj, hψD_surj⟩).symm
  obtain ⟨mD, SD, hmD, hgoodD⟩ := halt_prod kd.length (fun idx => rAlt (kd.get idx).1.1)
    (fun idx => (halt_size _ (Fin.pos (kd.get idx).1.2)).1)
  have hsum_r_le : ∑ idx : Fin kd.length, rAlt (kd.get idx).1.1 ≤ n := by
    let fInj : Fin kd.length → Σ B : blocks, Fin (tAlt B) := fun idx => (kd.get idx).1
    have hfInj : Function.Injective fInj := fun i j h =>
      (List.Nodup.get_inj_iff hkd_nodup).mp (Subtype.ext h)
    calc
      ∑ idx : Fin kd.length, rAlt (kd.get idx).1.1
          = ∑ p ∈ Finset.univ.image fInj, rAlt p.1 :=
            (Finset.sum_image (f := fun p : Σ B : blocks, Fin (tAlt B) => rAlt p.1) (g := fInj)
              (fun _ _ _ _ h => hfInj h)).symm
      _ ≤ ∑ p : Σ B : blocks, Fin (tAlt B), rAlt p.1 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      _ = ∑ B : blocks, ∑ _i : Fin (tAlt B), rAlt B := Fintype.sum_sigma _
      _ = ∑ B : blocks, tAlt B * rAlt B := by simp
      _ ≤ ∑ B : blocks, B.1.card := by
            refine Finset.sum_le_sum fun B _ => ?_
            by_cases ht0 : tAlt B = 0
            · simp [ht0]
            · exact (halt_size B (Nat.pos_of_ne_zero ht0)).2
      _ = ∑ B ∈ blocks, B.card := Finset.sum_coe_sort blocks Finset.card
      _ = (blocks.biUnion id).card :=
            (Finset.card_biUnion fun B₁ hB₁ B₂ hB₂ hne => hB_disj B₁ hB₁ B₂ hB₂ hne).symm
      _ ≤ n := by simpa using Finset.card_le_univ (blocks.biUnion id)
  refine ⟨mD, fun t => eD (SD t), ?_, hasBias_mulEquiv eD hgoodD⟩
  exact hmD.trans (Nat.mul_le_mul_left altConst (by omega))

/-- Piece A of Step 2 (`primitive.md` §4): for a single nonempty dyadic block class `j`,
`R j ⧸ (R (j + 1)).subgroupOf (R j)` embeds as a subdirect product of groups of log-order
`≤ 260 * 4 ^ j`, yielding a good list of length `≤ C_step * (bCard j * 2 ^ (K_exp * j))`. -/
private lemma dyadic_class_layer_good_list
    (hGG : GabberGalilBound)
    {n K_exp C_step : ℕ}
    (hK_exp : K_exp = 2 * syncExp)
    (hC_step : C_step = smallStepConst)
    (G : Subgroup (Equiv.Perm (Fin n)))
    (blocks : Finset (Finset (Fin n)))
    (hB_props : ∀ B ∈ blocks, 2 ≤ B.card ∧ B ⊆ movedPts G ∧ IsBlock G B)
    {G_q : Type} [Group G_q] [Fintype G_q]
    (Q : blocks → Type) [∀ B, Group (Q B)] [∀ B, Fintype (Q B)]
    (qBar : ∀ B : blocks, G_q →* Q B)
    (hQ_log : ∀ B : blocks, Nat.log 2 (Fintype.card (Q B)) ≤ 65 * (Nat.clog 2 B.1.card) ^ 2)
    (R : ℕ → Subgroup G_q)
    (hR_def : ∀ j, R j = ⨅ (B : blocks) (_ : Nat.log 2 (Nat.log 2 B.1.card) < j), (qBar B).ker)
    (j : ℕ)
    (hN : ((R (j + 1)).subgroupOf (R j)).Normal)
    (hbj : 1 ≤ (Finset.univ.filter fun B : blocks => Nat.log 2 (Nat.log 2 B.1.card) = j).card) :
    ∃ (m : ℕ) (S : Fin m → R j ⧸ (R (j + 1)).subgroupOf (R j)),
      m ≤ C_step * ((Finset.univ.filter fun B : blocks =>
        Nat.log 2 (Nat.log 2 B.1.card) = j).card * 2 ^ (K_exp * j)) ∧
      IsGoodList S := by
  have : ((R (j + 1)).subgroupOf (R j)).Normal := hN
  let classOf (B : blocks) : ℕ := Nat.log 2 (Nat.log 2 B.1.card)
  let blkClassJ : Finset blocks := Finset.univ.filter fun B : blocks => classOf B = j
  let bCardJ : ℕ := blkClassJ.card
  let eCls : Fin bCardJ ≃ blkClassJ :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe blkClassJ)).symm
  let resQ (i : Fin bCardJ) : R j →* Q (eCls i).1 :=
    (qBar (eCls i).1).comp (R j).subtype
  let P (i : Fin bCardJ) : Type := (resQ i).range
  have hker_sub : ∀ i : Fin bCardJ,
      (R (j + 1)).subgroupOf (R j) ≤ (resQ i).rangeRestrict.ker := by
    intro i x hx
    rw [MonoidHom.mem_ker]
    apply Subtype.ext
    have hcls : classOf (eCls i).1 = j := (Finset.mem_filter.mp (eCls i).2).2
    have hx' : x.1 ∈ R (j + 1) := hx
    rw [hR_def (j + 1)] at hx'
    exact Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hx' (eCls i).1) (by dsimp only [classOf] at hcls; omega)
  let π (i : Fin bCardJ) : (R j ⧸ (R (j + 1)).subgroupOf (R j)) →* P i :=
    QuotientGroup.lift ((R (j + 1)).subgroupOf (R j)) (resQ i).rangeRestrict (hker_sub i)
  have hπ_surj : ∀ i : Fin bCardJ, Function.Surjective (π i) := fun i y => by
    rcases (resQ i).rangeRestrict_surjective y with ⟨x, rfl⟩
    exact ⟨QuotientGroup.mk x, rfl⟩
  have hπ_inj : (⨅ i : Fin bCardJ, (π i).ker) = ⊥ := by
    ext q
    induction q using QuotientGroup.induction_on with
    | H x =>
      simp only [Subgroup.mem_iInf, MonoidHom.mem_ker, Subgroup.mem_bot, QuotientGroup.eq_one_iff]
      constructor
      · intro hall
        change x.1 ∈ R (j + 1)
        rw [hR_def (j + 1)]
        refine Subgroup.mem_iInf.mpr fun B => Subgroup.mem_iInf.mpr fun hB => ?_
        by_cases hlt : classOf B < j
        · exact Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp ((hR_def j).le x.2) B) hlt
        · have heq : classOf B = j := by dsimp only [classOf] at hlt ⊢; omega
          have hBmem : B ∈ blkClassJ := Finset.mem_filter.mpr ⟨Finset.mem_univ B, heq⟩
          have hgen : ∀ (b' : blkClassJ) (i : Fin bCardJ),
              eCls i = b' → qBar b'.1 x.1 = 1 := by
            intro b' i hEq
            subst hEq
            exact congrArg Subtype.val (hall i)
          exact hgen ⟨B, hBmem⟩ (eCls.symm ⟨B, hBmem⟩) (eCls.apply_symm_apply ⟨B, hBmem⟩)
      · intro hx i
        exact hker_sub i hx
  have hlog2_eq : Nat.log 2 2 = 1 :=
    (Nat.log_eq_iff (Or.inr ⟨by norm_num, by norm_num⟩)).mpr ⟨by norm_num, by norm_num⟩
  let Lj : ℕ := 260 * 4 ^ j
  have hLj1 : 1 ≤ Lj := by
    have h4 : 1 ≤ 4 ^ j := Nat.one_le_pow _ _ (by norm_num)
    dsimp only [Lj]; omega
  have hP_log : ∀ i : Fin bCardJ, Nat.log 2 (Fintype.card (P i)) ≤ Lj := by
    intro i
    let B := (eCls i).1
    have hcls : Nat.log 2 (Nat.log 2 B.1.card) = j := (Finset.mem_filter.mp (eCls i).2).2
    have hB2 : 2 ≤ B.1.card := (hB_props B.1 B.2).1
    have hlogB_pos : 1 ≤ Nat.log 2 B.1.card := by
      have h := Nat.log_mono_right (b := 2) hB2
      omega
    have hlogB_lt : Nat.log 2 B.1.card < 2 ^ (j + 1) := by
      rw [← hcls]
      exact Nat.lt_pow_succ_log_self (by norm_num) (Nat.log 2 B.1.card)
    have hclogB_le : Nat.clog 2 B.1.card ≤ 2 ^ (j + 1) := by
      have h1 : Nat.clog 2 B.1.card ≤ Nat.log 2 B.1.card + 1 := by
        rw [← Nat.clog_pow 2 (Nat.log 2 B.1.card + 1) (by norm_num)]
        exact Nat.clog_mono_right 2 (Nat.lt_pow_succ_log_self (by norm_num) B.1.card).le
      omega
    have hsq : (Nat.clog 2 B.1.card) ^ 2 ≤ 4 * 4 ^ j := by
      calc
        (Nat.clog 2 B.1.card) ^ 2 ≤ (2 ^ (j + 1)) ^ 2 := Nat.pow_le_pow_left hclogB_le 2
        _ = (2 * 2 ^ j) ^ 2 := by rw [pow_succ' 2 j]
        _ = 4 * (2 ^ 2) ^ j := by rw [mul_pow, ← pow_mul, mul_comm j 2, pow_mul]; ring
        _ = 4 * 4 ^ j := by norm_num
    have hcard_le : Fintype.card (P i) ≤ Fintype.card (Q B) :=
      Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    have h1 := (Nat.log_mono_right (b := 2) hcard_le).trans (hQ_log B)
    calc
      Nat.log 2 (Fintype.card (P i)) ≤ 65 * (Nat.clog 2 B.1.card) ^ 2 := h1
      _ ≤ 65 * (4 * 4 ^ j) := Nat.mul_le_mul_left 65 hsq
      _ = Lj := by dsimp only [Lj]; ring
  obtain ⟨m, S, hm, hgood⟩ := sync_subdirect_product hGG hbj hLj1 P π hπ_surj hπ_inj hP_log
  refine ⟨m, S, ?_, hgood⟩
  have h1Lj : 1 + Lj ≤ 261 * 4 ^ j := by
    have h4 : 1 ≤ 4 ^ j := Nat.one_le_pow _ _ (by norm_num)
    dsimp only [Lj]; omega
  have hpow : (1 + Lj) ^ syncExp ≤ 261 ^ syncExp * 2 ^ (K_exp * j) := by
    rw [hK_exp]
    calc
      (1 + Lj) ^ syncExp ≤ (261 * 4 ^ j) ^ syncExp := Nat.pow_le_pow_left h1Lj _
      _ = 261 ^ syncExp * (4 ^ j) ^ syncExp := mul_pow _ _ _
      _ = 261 ^ syncExp * 2 ^ (2 * syncExp * j) := by
          congr 1
          rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul]
          congr 1
          rw [mul_comm j syncExp, ← mul_assoc]
  calc
    m ≤ syncConst * bCardJ * (1 + Lj) ^ syncExp := hm
    _ ≤ syncConst * bCardJ * (261 ^ syncExp * 2 ^ (K_exp * j)) :=
        Nat.mul_le_mul_left _ hpow
    _ = (syncConst * 261 ^ syncExp) * (bCardJ * 2 ^ (K_exp * j)) :=
        mul_reassoc_4 syncConst bCardJ (261 ^ syncExp) (2 ^ (K_exp * j))
    _ = C_step * (bCardJ * 2 ^ (K_exp * j)) := by rw [hC_step]; rfl

/-- Piece B of Step 2 (`primitive.md` §4): abstract downward normal-extension induction along
any descending normal chain `R 0 ≥ R 1 ≥ ... ≥ R Jmax = ⊥`. -/
private lemma dyadic_chain_downward_good_list
    (hGG : GabberGalilBound)
    {G_q : Type} [Group G_q] [Fintype G_q]
    {Jmax C_ext K_exp C_step : ℕ}
    (hC_ext : C_ext = extConst)
    (R : ℕ → Subgroup G_q)
    (hR_norm : ∀ j, (R j).Normal)
    (hRlast : R Jmax = ⊥)
    (hRanti : ∀ j, R (j + 1) ≤ R j)
    (bCard : ℕ → ℕ)
    (hzero : ∀ j, j < Jmax → bCard j = 0 → R j = R (j + 1))
    (hstep : ∀ j, 1 ≤ bCard j →
      have : ((R (j + 1)).subgroupOf (R j)).Normal := (hR_norm (j + 1)).comap _
      ∃ (m : ℕ) (S : Fin m → R j ⧸ (R (j + 1)).subgroupOf (R j)),
        m ≤ C_step * (bCard j * 2 ^ (K_exp * j)) ∧ IsGoodList S) :
    ∀ d : ℕ, d ≤ Jmax →
      R (Jmax - d) = ⊥ ∨
      ∃ (m : ℕ) (S : Fin m → R (Jmax - d)),
        m ≤ ∑ i ∈ Finset.Ico (Jmax - d) Jmax,
          C_ext ^ (i - (Jmax - d) + 1) * (C_step * (bCard i * 2 ^ (K_exp * i))) ∧
        IsGoodList S := by
  have hC1 : 1 ≤ C_ext := hC_ext ▸ le_trans (by norm_num) two_le_extConst
  intro d
  induction d with
  | zero =>
    intro _; left; simpa using hRlast
  | succ d ih =>
    intro hd
    set j := Jmax - (d + 1)
    have hj1 : Jmax - d = j + 1 := by omega
    have hj_lt : j < Jmax := by omega
    have hprev := ih (by omega)
    rw [hj1] at hprev
    by_cases hbj : bCard j = 0
    · have hReq : R j = R (j + 1) := hzero j hj_lt hbj
      rcases hprev with hbot | ⟨m₁, S₁, hm₁, hgood₁⟩
      · left; exact hReq.trans hbot
      · right
        let eEq : R (j + 1) ≃* R j := MulEquiv.subgroupCongr hReq.symm
        refine ⟨m₁, fun t => eEq (S₁ t), ?_, hasBias_mulEquiv eEq hgood₁⟩
        refine hm₁.trans ?_
        have hsub : Finset.Ico (j + 1) Jmax ⊆ Finset.Ico j Jmax := by
          intro i hi; simp only [Finset.mem_Ico] at hi ⊢; omega
        calc
          ∑ i ∈ Finset.Ico (j + 1) Jmax,
              C_ext ^ (i - (j + 1) + 1) * (C_step * (bCard i * 2 ^ (K_exp * i)))
              ≤ ∑ i ∈ Finset.Ico (j + 1) Jmax,
                C_ext ^ (i - j + 1) * (C_step * (bCard i * 2 ^ (K_exp * i))) := by
                refine Finset.sum_le_sum fun i _ => ?_
                exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hC1 (by omega))
          _ ≤ ∑ i ∈ Finset.Ico j Jmax,
                C_ext ^ (i - j + 1) * (C_step * (bCard i * 2 ^ (K_exp * i))) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
    · have hbj1 : 1 ≤ bCard j := Nat.pos_of_ne_zero hbj
      let N : Subgroup (R j) := (R (j + 1)).subgroupOf (R j)
      have : N.Normal := (hR_norm (j + 1)).comap _
      obtain ⟨m_j, S_j, hm_j, hgood_j⟩ := hstep j hbj1
      have hsplit_sum :
          ∑ i ∈ Finset.Ico j Jmax,
            C_ext ^ (i - j + 1) * (C_step * (bCard i * 2 ^ (K_exp * i))) =
          C_ext * (C_step * (bCard j * 2 ^ (K_exp * j))) +
          C_ext * ∑ i ∈ Finset.Ico (j + 1) Jmax,
            C_ext ^ (i - (j + 1) + 1) * (C_step * (bCard i * 2 ^ (K_exp * i))) := by
        have hIco_eq : Finset.Ico j Jmax = insert j (Finset.Ico (j + 1) Jmax) := by
          ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        have hj_not : j ∉ Finset.Ico (j + 1) Jmax := by simp [Finset.mem_Ico]
        rw [hIco_eq, Finset.sum_insert hj_not, Nat.sub_self, zero_add, pow_one, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i hi => ?_
        have hij : j + 1 ≤ i := (Finset.mem_Ico.mp hi).1
        have hexp : i - j + 1 = (i - (j + 1) + 1) + 1 := by omega
        rw [hexp, pow_succ', mul_assoc]
      rcases hprev with hbot | ⟨m₁, S₁, hm₁, hgood₁⟩
      · right
        have hNbot : N = ⊥ := by
          ext x; simp [N, hbot]
        let eQ : (R j ⧸ N) ≃* R j :=
          (QuotientGroup.quotientMulEquivOfEq hNbot).trans QuotientGroup.quotientBot
        refine ⟨m_j, fun t => eQ (S_j t), ?_, hasBias_mulEquiv eQ hgood_j⟩
        rw [hsplit_sum]
        have h1 : m_j ≤ C_ext * (C_step * (bCard j * 2 ^ (K_exp * j))) :=
          hm_j.trans (Nat.le_mul_of_pos_left _ (Nat.lt_of_lt_of_le Nat.zero_lt_one hC1))
        exact Nat.le_add_right_of_le h1
      · right
        let eN : R (j + 1) ≃* N :=
          { toFun := fun x => ⟨⟨x.1, hRanti j x.2⟩, x.2⟩
            invFun := fun y => ⟨y.1.1, y.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_mul' := fun _ _ => rfl }
        obtain ⟨m_all, S_all, hm_all, hgood_all⟩ :=
          normal_extension_good hGG N (hasBias_mulEquiv eN hgood₁) hgood_j
        refine ⟨m_all, S_all, ?_, hgood_all⟩
        rw [hsplit_sum]
        have hm_all' : m_all ≤ C_ext * (m₁ + m_j) := hC_ext.symm ▸ hm_all
        calc
          m_all ≤ C_ext * (m₁ + m_j) := hm_all'
          _ ≤ C_ext * ((∑ i ∈ Finset.Ico (j + 1) Jmax,
                C_ext ^ (i - (j + 1) + 1) * (C_step * (bCard i * 2 ^ (K_exp * i)))) +
                C_step * (bCard j * 2 ^ (K_exp * j))) :=
            Nat.mul_le_mul_left _ (Nat.add_le_add hm₁ hm_j)
          _ = C_ext * (C_step * (bCard j * 2 ^ (K_exp * j))) +
              C_ext * ∑ i ∈ Finset.Ico (j + 1) Jmax,
                C_ext ^ (i - (j + 1) + 1) * (C_step * (bCard i * 2 ^ (K_exp * i))) := by
            rw [mul_add, add_comm]

/-- Step 2 of `one_level_block_kernel_good_list` (`primitive.md` §4):
dyadic block-size grouping on `K ⧸ D` with `sync_subdirect_product` and downward normal
extensions gives a good list of length `≤ C_step * M_dyad * n + 1`. -/
private lemma kernel_quotient_dyadic_good_list
    (hGG : GabberGalilBound)
    {n M_dyad C_ext K_exp C_step : ℕ}
    (hC_ext : C_ext = extConst)
    (hK_exp : K_exp = 2 * syncExp)
    (hC_step : C_step = smallStepConst)
    (hdyad : ∀ (J : Finset ℕ) (b : ℕ → ℕ) (m : ℕ),
      (∑ j ∈ J, b j * 2 ^ (2 ^ j)) ≤ m →
      (∑ j ∈ J, b j * C_ext ^ (j + 1) * 2 ^ (K_exp * j)) ≤ M_dyad * m)
    (G : Subgroup (Equiv.Perm (Fin n)))
    (blocks : Finset (Finset (Fin n)))
    (hB_props : ∀ B ∈ blocks, 2 ≤ B.card ∧ B ⊆ movedPts G ∧ IsBlock G B)
    (hB_disj : ∀ B₁ ∈ blocks, ∀ B₂ ∈ blocks, B₁ ≠ B₂ → Disjoint B₁ B₂)
    {K : Type} [Group K] [Fintype K]
    (Q : blocks → Type) [∀ B, Group (Q B)] [∀ B, Fintype (Q B)]
    (qHom : ∀ B : blocks, K →* Q B)
    (hQ_log : ∀ B : blocks, Nat.log 2 (Fintype.card (Q B)) ≤ 65 * (Nat.clog 2 B.1.card) ^ 2)
    (D : Subgroup K) [D.Normal] [Fintype (K ⧸ D)]
    (hD_eq : D = ⨅ B : blocks, (qHom B).ker) :
    ∃ (mQ : ℕ) (SQ : Fin mQ → K ⧸ D),
      mQ ≤ C_step * M_dyad * n + 1 ∧ IsGoodList SQ := by
  let classOf (B : blocks) : ℕ := Nat.log 2 (Nat.log 2 B.1.card)
  let Jmax : ℕ := Nat.log 2 (Nat.log 2 n) + 1
  have hclass_le : ∀ B : blocks, classOf B < Jmax := by
    intro B
    have hBle : B.1.card ≤ n := by simpa using Finset.card_le_univ B.1
    have h1 : Nat.log 2 B.1.card ≤ Nat.log 2 n := Nat.log_mono_right hBle
    have h2 : Nat.log 2 (Nat.log 2 B.1.card) ≤ Nat.log 2 (Nat.log 2 n) := Nat.log_mono_right h1
    dsimp only [classOf, Jmax]
    omega
  let qBar (B : blocks) : (K ⧸ D) →* Q B :=
    QuotientGroup.lift D (qHom B) (fun _ hx => Subgroup.mem_iInf.mp (hD_eq.le hx) B)
  have hqBar_inj : (⨅ B : blocks, (qBar B).ker) = ⊥ := by
    ext q
    induction q using QuotientGroup.induction_on with
    | H k =>
      simp only [Subgroup.mem_iInf, MonoidHom.mem_ker, Subgroup.mem_bot, QuotientGroup.eq_one_iff,
        hD_eq]
      exact Iff.rfl
  let R (j : ℕ) : Subgroup (K ⧸ D) :=
    ⨅ (B : blocks) (_ : classOf B < j), (qBar B).ker
  have hR_norm : ∀ j, (R j).Normal := fun j =>
    Subgroup.normal_iInf_normal fun B =>
      Subgroup.normal_iInf_normal fun _ => MonoidHom.normal_ker (qBar B)
  have hR0 : R 0 = ⊤ := by ext q; simp [R]
  have hRlast : R Jmax = ⊥ := by
    rw [← hqBar_inj]
    ext q
    simp only [R, Subgroup.mem_iInf]
    exact ⟨fun h B => h B (hclass_le B), fun h B _ => h B⟩
  have hRanti : ∀ j, R (j + 1) ≤ R j := fun j q hq =>
    Subgroup.mem_iInf.mpr fun B => Subgroup.mem_iInf.mpr fun hB =>
      Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hq B) (by omega)
  let blkClass (j : ℕ) : Finset blocks := Finset.univ.filter fun B : blocks => classOf B = j
  let bCard (j : ℕ) : ℕ := (blkClass j).card
  have hzero : ∀ j, j < Jmax → bCard j = 0 → R j = R (j + 1) := by
    intro j _ hbj
    apply le_antisymm ?_ (hRanti j)
    intro q hq
    refine Subgroup.mem_iInf.mpr fun B => Subgroup.mem_iInf.mpr fun hB => ?_
    by_cases hlt : classOf B < j
    · exact Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hq B) hlt
    · exfalso
      have heq : classOf B = j := by omega
      have hmem : B ∈ blkClass j := Finset.mem_filter.mpr ⟨Finset.mem_univ B, heq⟩
      have hpos : 0 < bCard j := Finset.card_pos.mpr ⟨B, hmem⟩
      omega
  have hdown := dyadic_chain_downward_good_list hGG hC_ext R hR_norm hRlast hRanti bCard hzero
    (fun j hbj => dyadic_class_layer_good_list hGG hK_exp hC_step G blocks hB_props Q qBar
      hQ_log R (fun _ => rfl) j ((hR_norm (j + 1)).comap _) hbj)
  have h0 : R 0 = ⊥ ∨
      ∃ (m : ℕ) (S : Fin m → R 0),
        m ≤ ∑ i ∈ Finset.Ico 0 Jmax,
          C_ext ^ (i + 1) * (C_step * (bCard i * 2 ^ (K_exp * i))) ∧
        IsGoodList S := by
    have h := hdown Jmax le_rfl
    rwa [Nat.sub_self] at h
  rcases h0 with hbot | ⟨m₀, S₀, hm₀, hgood₀⟩
  · have : Subsingleton (K ⧸ D) := by
      refine ⟨fun a b => ?_⟩
      have h1 : a ∈ (⊥ : Subgroup (K ⧸ D)) := hbot ▸ (hR0.symm ▸ Subgroup.mem_top a)
      have h2 : b ∈ (⊥ : Subgroup (K ⧸ D)) := hbot ▸ (hR0.symm ▸ Subgroup.mem_top b)
      exact (Subgroup.mem_bot.mp h1).trans (Subgroup.mem_bot.mp h2).symm
    exact ⟨1, fun _ => 1, Nat.le_add_left 1 _, hasBias_mono hasBias_subsingleton (by norm_num)⟩
  · let eTop : R 0 ≃* (K ⧸ D) := (MulEquiv.subgroupCongr hR0).trans Subgroup.topEquiv
    refine ⟨m₀, fun t => eTop (S₀ t), ?_, hasBias_mulEquiv eTop hgood₀⟩
    have hlog2_eq : Nat.log 2 2 = 1 :=
      (Nat.log_eq_iff (Or.inr ⟨by norm_num, by norm_num⟩)).mpr ⟨by norm_num, by norm_num⟩
    have hdyad_sum : ∑ j ∈ Finset.Ico 0 Jmax, bCard j * 2 ^ (2 ^ j) ≤ n := by
      have hle_blk : ∀ j ∈ Finset.Ico 0 Jmax,
          bCard j * 2 ^ (2 ^ j) ≤ ∑ B ∈ blkClass j, B.1.card := by
        intro j _
        calc
          bCard j * 2 ^ (2 ^ j) = ∑ _B ∈ blkClass j, 2 ^ (2 ^ j) := by simp [bCard]
          _ ≤ ∑ B ∈ blkClass j, B.1.card := by
              refine Finset.sum_le_sum fun B hB => ?_
              have hcls : Nat.log 2 (Nat.log 2 B.1.card) = j := (Finset.mem_filter.mp hB).2
              have hB2 : 2 ≤ B.1.card := (hB_props B.1 B.2).1
              have hlogB_pos : 1 ≤ Nat.log 2 B.1.card := by
                have h := Nat.log_mono_right (b := 2) hB2
                omega
              have h1 : 2 ^ j ≤ Nat.log 2 B.1.card := by
                rw [← hcls]; exact Nat.pow_log_le_self 2 (by omega)
              have h2 : 2 ^ (2 ^ j) ≤ 2 ^ (Nat.log 2 B.1.card) :=
                Nat.pow_le_pow_right (by norm_num) h1
              exact h2.trans (Nat.pow_log_le_self 2 (by omega))
      calc
        ∑ j ∈ Finset.Ico 0 Jmax, bCard j * 2 ^ (2 ^ j)
            ≤ ∑ j ∈ Finset.Ico 0 Jmax, ∑ B ∈ blkClass j, B.1.card := Finset.sum_le_sum hle_blk
        _ = ∑ B : blocks, B.1.card := by
            rw [← Finset.sum_biUnion]
            · congr 1
              ext B
              simp only [Finset.mem_biUnion, Finset.mem_Ico, blkClass, Finset.mem_filter,
                Finset.mem_univ, true_and, iff_true]
              exact ⟨classOf B, ⟨Nat.zero_le _, hclass_le B⟩, rfl⟩
            · intro j₁ _ j₂ _ hne
              change Disjoint (blkClass j₁) (blkClass j₂)
              rw [Finset.disjoint_left]
              intro B h1 h2
              exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        _ = ∑ B ∈ blocks, B.card := Finset.sum_coe_sort blocks Finset.card
        _ = (blocks.biUnion id).card :=
              (Finset.card_biUnion fun B₁ hB₁ B₂ hB₂ hne => hB_disj B₁ hB₁ B₂ hB₂ hne).symm
        _ ≤ n := by simpa using Finset.card_le_univ (blocks.biUnion id)
    have hdyad_bound := hdyad (Finset.Ico 0 Jmax) bCard n hdyad_sum
    have hfactor : ∑ i ∈ Finset.Ico 0 Jmax,
        C_ext ^ (i + 1) * (C_step * (bCard i * 2 ^ (K_exp * i))) =
        C_step * ∑ i ∈ Finset.Ico 0 Jmax,
          bCard i * C_ext ^ (i + 1) * 2 ^ (K_exp * i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ =>
        mul_reassoc_dyad (C_ext ^ (i + 1)) C_step (bCard i) (2 ^ (K_exp * i))
    calc
      m₀ ≤ ∑ i ∈ Finset.Ico 0 Jmax,
            C_ext ^ (i + 1) * (C_step * (bCard i * 2 ^ (K_exp * i))) := hm₀
      _ = C_step * ∑ i ∈ Finset.Ico 0 Jmax,
            bCard i * C_ext ^ (i + 1) * 2 ^ (K_exp * i) := hfactor
      _ ≤ C_step * (M_dyad * n) := Nat.mul_le_mul_left _ hdyad_bound
      _ = C_step * M_dyad * n := (mul_assoc _ _ _).symm
      _ ≤ C_step * M_dyad * n + 1 := Nat.le_succ _

/-- **One-Level Block Kernel Theorem (`primitive.md` §§3–4):**
Under `GabberGalilBound`, `KassabovGridShiftKazhdan`, and `MarotiPrimitiveClassification`,
there is an absolute constant `oneLevelConst ≥ 1` such that for EVERY `n ≥ 1` and EVERY
`G : Subgroup (Equiv.Perm (Fin n))`, there exist `n' ≤ n / 2` and a homomorphism
`φ : G →* Equiv.Perm (Fin n')` whose kernel `φ.ker` has a good list of length
`≤ oneLevelConst * n`! -/
theorem one_level_block_kernel_good_list
    (hGG : GabberGalilBound)
    (hKass : KassabovGridShiftKazhdan)
    (hMar : MarotiPrimitiveClassification) :
    ∃ oneLevelConst : ℕ, 1 ≤ oneLevelConst ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (G : Subgroup (Equiv.Perm (Fin n))),
        ∃ (n' : ℕ) (φ : G →* Equiv.Perm (Fin n')),
          n' ≤ n / 2 ∧
          ∃ (m : ℕ) (S : Fin m → φ.ker),
            m ≤ oneLevelConst * n ∧ IsGoodList S := by
  obtain ⟨altConst, halt1, halt_prod⟩ := alt_product_good_list hGG hKass
  obtain ⟨M_dyad, hM_dyad1, hdyad⟩ := dyadic_block_cost_nat extConst (2 * syncExp)
  let oneLevelConst : ℕ := extConst * (2 * altConst + smallStepConst * M_dyad + 1)
  have hone1 : 1 ≤ oneLevelConst :=
    Nat.mul_pos (Nat.lt_of_lt_of_le (by norm_num) two_le_extConst) (Nat.succ_pos _)
  refine ⟨oneLevelConst, hone1, fun n hn G => ?_⟩
  obtain ⟨blocks, hblocks_card, hB_props, hB_disj, hB_cov, hB_inv, hB_prim⟩ :=
    minimal_block_decomposition G
  let φ := blockActionHom G blocks hB_inv
  let K := φ.ker
  refine ⟨blocks.card, φ, hblocks_card, ?_⟩
  have hK_fix := blockActionHom_ker_fix G blocks hB_inv
  let projK := blockKernelProj G blocks K hK_fix
  have hprojK_normal := blockKernelProj_range_normal G blocks K hK_fix
  have hprojK_inj := blockKernelProj_iInf_ker G blocks hB_cov K hK_fix
  choose Q instG instF qHom tAlt rAlt altHom hQ_log halt_size halt_dich halt_ker using
    fun B => block_small_or_alt_data hMar G blocks hB_props hB_prim projK hprojK_normal B
  let : ∀ B : blocks, Group (Q B) := instG
  let : ∀ B : blocks, Fintype (Q B) := instF
  let D : Subgroup K := ⨅ B : blocks, (qHom B).ker
  have : D.Normal := Subgroup.normal_iInf_normal (fun B => MonoidHom.normal_ker (qHom B))
  obtain ⟨mD, SD, hmD, hgoodD⟩ := kernel_alt_subdirect_good_list halt_prod G blocks hB_disj projK
    hprojK_inj Q qHom tAlt rAlt altHom halt_size halt_dich halt_ker D rfl
  obtain ⟨mQ, SQ, hmQ, hgoodQ⟩ := kernel_quotient_dyadic_good_list hGG rfl rfl rfl hdyad G blocks
    hB_props hB_disj Q qHom hQ_log D rfl
  obtain ⟨m_all, S_all, hm_all, hgood_all⟩ := normal_extension_good hGG D hgoodD hgoodQ
  refine ⟨m_all, S_all, ?_, hgood_all⟩
  calc
    m_all ≤ extConst * (mD + mQ) := hm_all
    _ ≤ extConst * (altConst * (1 + n) + (smallStepConst * M_dyad * n + 1)) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add hmD hmQ)
    _ ≤ extConst * (2 * (altConst * n) + smallStepConst * M_dyad * n + n) := by
        refine Nat.mul_le_mul_left _ ?_
        have h1 : altConst * (1 + n) ≤ 2 * (altConst * n) := by
          rw [mul_add, mul_one, two_mul]
          exact Nat.add_le_add_right (Nat.le_mul_of_pos_right altConst hn) _
        have h2 : smallStepConst * M_dyad * n + 1 ≤ smallStepConst * M_dyad * n + n :=
          Nat.add_le_add_left hn _
        calc
          altConst * (1 + n) + (smallStepConst * M_dyad * n + 1)
              ≤ 2 * (altConst * n) + (smallStepConst * M_dyad * n + n) := Nat.add_le_add h1 h2
          _ = 2 * (altConst * n) + smallStepConst * M_dyad * n + n := (add_assoc _ _ _).symm
    _ = oneLevelConst * n :=
        oneLevel_arith extConst altConst smallStepConst M_dyad n

end OneLevelTheorem

end PermExpanders
