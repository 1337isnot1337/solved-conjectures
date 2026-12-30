import Conjectures.SimpleElementaryGroupsRank.Extension
import Mathlib.Order.Prod.Lex.Basic

/-!
# Lemma 1: the wreath power of a wreath power

Let `𝕃` be a linear order with an order isomorphism `c` from `Λ × 𝕃` (lexicographic order) onto `𝕃`, and let
`D₀` be the data of a wreath power `H₀` along `𝕃`, which acts on `Ω = Om 𝕃 D₀`.  Then `Ω` is the set of the
functions of finite support from `Λ` to `Ω` (`omE`), and the indices for `𝕃` are the pairs of an index for `Λ`
with values in `Ω` and an index for `𝕃` (`idxE`).

For a group `A` of permutations of `Ω`, `NA c A` is the wreath power `N(A)` of `A` along `Λ` and `Θ c τ A` is the
group `N(A) ⋊ Q`, both as groups of permutations of `Ω`.  The groups `H0` and `W0` are `H₀` and its subgroup `W`
of all elements with labels in `V`, as groups of permutations.
-/

namespace ElementarySelfChiefFactor

open Set SimpleElementaryGroupsRank
open Equiv (Perm)

universe u

variable {B : Type u} [Group B] {Λ 𝕃 : Type} [LinearOrder Λ] [LinearOrder 𝕃] (D₀ : Base B)

/-- The action of the wreath power `H₀` on `Ω`. -/
noncomputable def perm₀ : NN 𝕃 D₀ →* Perm (Om 𝕃 D₀) := MulAction.toPermHom _ _

theorem perm₀_apply (g : NN 𝕃 D₀) (z : Om 𝕃 D₀) : perm₀ D₀ g z = g • z := rfl

theorem perm₀_injective : Function.Injective (perm₀ D₀ : NN 𝕃 D₀ →* _) := MulAction.toPerm_injective

/-- The group `H₀`, as a group of permutations. -/
noncomputable def H0 (𝕃 : Type) [LinearOrder 𝕃] (D₀ : Base B) : Subgroup (Perm (Om 𝕃 D₀)) := (perm₀ D₀).range

/-- The group `W`, as a group of permutations. -/
noncomputable def W0 (𝕃 : Type) [LinearOrder 𝕃] (D₀ : Base B) : Subgroup (Perm (Om 𝕃 D₀)) :=
  (NN.wU 𝕃 D₀).map (perm₀ D₀)

theorem W0_le_H0 : W0 𝕃 D₀ ≤ H0 𝕃 D₀ := Subgroup.map_le_range _ _

theorem perm₀_mem_W0 {g : NN 𝕃 D₀} : perm₀ D₀ g ∈ W0 𝕃 D₀ ↔ ∀ i, g i ∈ D₀.U := by
  constructor
  · rintro ⟨h, hh, h'⟩
    rw [← perm₀_injective D₀ h']; exact hh
  · exact fun h => ⟨g, h, rfl⟩

theorem fix_W0 {σ : Perm (Om 𝕃 D₀)} (h : σ ∈ W0 𝕃 D₀) : σ 0 = 0 := by
  obtain ⟨g, hg, rfl⟩ := h
  refine Om.ext fun l => ?_
  rw [perm₀_apply, NN.smul_apply]
  exact D₀.fix _ (hg _)

variable [Nonempty 𝕃]

/-- The data of the wreath power of the group of all permutations of `Ω`. -/
@[reducible] noncomputable def DT (𝕃 : Type) [LinearOrder 𝕃] [Nonempty 𝕃] (D₀ : Base B) :
    Base (Perm (Om 𝕃 D₀)) where
  Z := Om 𝕃 D₀
  trans := ⟨fun z w => by
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (NN 𝕃 D₀) z w
    exact ⟨perm₀ D₀ g, hg⟩⟩
  o := 0
  U := W0 𝕃 D₀
  fix _ h := fix_W0 D₀ h

variable (c : Λ ×ₗ 𝕃 ≃o 𝕃) {D₀}

/-- The level `λ l ∈ 𝕃`. -/
def cc (k : Λ) (l : 𝕃) : 𝕃 := c (toLex (k, l))

omit [Nonempty 𝕃] in
theorem exists_cc (m : 𝕃) : ∃ k l, m = cc c k l :=
  ⟨(ofLex (c.symm m)).1, (ofLex (c.symm m)).2, (c.apply_symm_apply m).symm⟩

omit [Nonempty 𝕃] in
theorem cc_lt {k k' : Λ} {l l' : 𝕃} : cc c k l < cc c k' l' ↔ k < k' ∨ k = k' ∧ l < l' := by
  rw [cc, cc, c.lt_iff_lt, Prod.Lex.lt_iff]
  rfl

omit [Nonempty 𝕃] in
theorem cc_injective {k k' : Λ} {l l' : 𝕃} (h : cc c k l = cc c k' l') : k = k' ∧ l = l' := by
  have := toLex.injective (c.injective h)
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

/-- The function `l ↦ z (λ l)`. -/
def spl (z : Om 𝕃 D₀) (k : Λ) : Om 𝕃 D₀ :=
  ⟨fun l => z (cc c k l), z.fin.preimage fun _ _ _ _ h => (cc_injective c h).2⟩

/-- Formula (1): `Ω` is the set of functions of finite support from `Λ` to `Ω`. -/
def omE : Om 𝕃 D₀ ≃ Om Λ (DT 𝕃 D₀) where
  toFun z := ⟨spl c z, (z.fin.image fun m => (ofLex (c.symm m)).1).subset fun k hk => by
    by_contra h
    refine hk (Om.ext fun l => by_contra fun hl => h ⟨cc c k l, hl, ?_⟩)
    simp [cc]⟩
  invFun w := ⟨fun m => w.val (ofLex (c.symm m)).1 (ofLex (c.symm m)).2, by
    refine (w.fin.biUnion fun k _ => (w.val k).fin.image fun l => cc c k l).subset fun m hm => ?_
    refine mem_iUnion₂.2 ⟨(ofLex (c.symm m)).1, fun h => hm ?_, (ofLex (c.symm m)).2, hm,
      c.apply_symm_apply m⟩
    rw [h]; rfl⟩
  left_inv z := Om.ext fun m => congrArg z (c.apply_symm_apply m)
  right_inv w := Om.ext fun k => Om.ext fun l => by
    change w.val (ofLex (c.symm (cc c k l))).1 (ofLex (c.symm (cc c k l))).2 = _
    simp [cc]

theorem omE_apply (z : Om 𝕃 D₀) (k : Λ) (l : 𝕃) : (omE c z).val k l = z (cc c k l) := rfl

theorem omE_symm_apply (w : Om Λ (DT 𝕃 D₀)) (k : Λ) (l : 𝕃) : (omE c).symm w (cc c k l) = w.val k l := by
  rw [← omE_apply, Equiv.apply_symm_apply]

/-- The index for `𝕃` that corresponds to a pair of indices. -/
noncomputable def pr (i : Idx Λ (DT 𝕃 D₀)) (j : Idx 𝕃 D₀) : Idx 𝕃 D₀ :=
  .mk' (cc c i.lev j.lev) ((omE c).symm (Om.upd i.s i.lev j.s))

theorem pr_mk' (z : Om 𝕃 D₀) (k : Λ) (l : 𝕃) :
    pr c (.mk' k (omE c z)) (.mk' l ((omE c z).val k)) = .mk' (cc c k l) z := by
  refine Idx.mk'_eq.2 fun m hm => ?_
  obtain ⟨k', l', rfl⟩ := exists_cc c m
  rw [omE_symm_apply]
  rcases (cc_lt c).1 hm with h | ⟨h, h'⟩
  · have h : k < k' := h
    change (Om.upd (Om.res k (omE c z)) k _ : Om Λ (DT 𝕃 D₀)) k' l' = _
    rw [Om.upd_ne _ h.ne', Om.res_of_lt h]; rfl
  · have h : k = k' := h
    subst h
    change (Om.upd (Om.res k (omE c z)) k _ : Om Λ (DT 𝕃 D₀)) k l' = _
    rw [Om.upd_same]
    exact Om.res_of_lt (show l < l' from h') _

/-- The indices for `𝕃` are the pairs `(i, j)`, where `i` is an index for `Λ` with values in `Ω` and `j` is an
index for `𝕃`. -/
noncomputable def idxE : Idx Λ (DT 𝕃 D₀) × Idx 𝕃 D₀ ≃ Idx 𝕃 D₀ where
  toFun p := pr c p.1 p.2
  invFun m := (.mk' (ofLex (c.symm m.lev)).1 (omE c m.s),
    .mk' (ofLex (c.symm m.lev)).2 ((omE c m.s).val (ofLex (c.symm m.lev)).1))
  left_inv := by
    rintro ⟨i, j⟩
    have h1 : ofLex (c.symm (pr c i j).lev) = (i.lev, j.lev) := by simp [pr, cc]
    refine Prod.ext ?_ ?_
    · change Idx.mk' (ofLex (c.symm (pr c i j).lev)).1 _ = i
      rw [h1]
      conv_rhs => rw [← Idx.mk'_self i]
      refine Idx.mk'_eq.2 fun k hk => Om.ext fun l => ?_
      change Om.res (cc c i.lev j.lev) _ (cc c k l) = _
      have hk : i.lev < k := hk
      rw [Om.res_of_lt ((cc_lt c).2 (.inl hk)), omE_symm_apply]
      exact congrArg (fun z : Om 𝕃 D₀ => z l) (Om.upd_ne _ hk.ne' _)
    · change Idx.mk' (ofLex (c.symm (pr c i j).lev)).2 ((omE c _).val
        (ofLex (c.symm (pr c i j).lev)).1) = j
      rw [h1]
      conv_rhs => rw [← Idx.mk'_self j]
      refine Idx.mk'_eq.2 fun l hl => ?_
      change Om.res (cc c i.lev j.lev) _ (cc c i.lev l) = _
      rw [Om.res_of_lt ((cc_lt c).2 (.inr ⟨rfl, hl⟩)), omE_symm_apply]
      exact congrArg (fun z : Om 𝕃 D₀ => z l) (Om.upd_same _ _ _)
  right_inv m := by
    refine (pr_mk' c m.s _ _).trans ?_
    conv_rhs => rw [← Idx.mk'_self m]
    exact congrArg (fun k => Idx.mk' k m.s) (c.apply_symm_apply m.lev)

theorem pr_injective (i : Idx Λ (DT 𝕃 D₀)) : Function.Injective (pr c i) := fun j j' h =>
  congrArg Prod.snd ((idxE c).injective (a₁ := (i, j)) (a₂ := (i, j')) h)

/-- The label of `g ∈ H₀` at an index for `Λ`, as an element of `H₀`. -/
noncomputable def lab (g : NN 𝕃 D₀) (i : Idx Λ (DT 𝕃 D₀)) : NN 𝕃 D₀ :=
  ⟨fun j => g (pr c i j), g.fin.preimage (pr_injective c i).injOn⟩

theorem lab_apply (g : NN 𝕃 D₀) (i : Idx Λ (DT 𝕃 D₀)) (j : Idx 𝕃 D₀) : lab c g i j = g (pr c i j) := rfl

/-- An element of `H₀`, given by labels at the indices for `Λ`. -/
noncomputable def splN (g : NN 𝕃 D₀) : NN Λ (DT 𝕃 D₀) :=
  ⟨fun i => perm₀ D₀ (lab c g i), by
    refine (g.fin.image fun m => ((idxE c).symm m).1).subset fun i hi => ?_
    by_contra h
    refine hi ((perm₀_mem_W0 D₀).2 fun j => by_contra fun hj => h ⟨pr c i j, hj, ?_⟩)
    exact congrArg Prod.fst ((idxE c).symm_apply_apply (i, j))⟩

theorem splN_apply (g : NN 𝕃 D₀) (i : Idx Λ (DT 𝕃 D₀)) : splN c g i = perm₀ D₀ (lab c g i) := rfl

/-- The action of the wreath power along `Λ` on `Ω`. -/
noncomputable def permN : NN Λ (DT 𝕃 D₀) →* Perm (Om 𝕃 D₀) :=
  (omE c).symm.permCongrHom.toMonoidHom.comp (MulAction.toPermHom _ _)

theorem permN_apply (g : NN Λ (DT 𝕃 D₀)) (z : Om 𝕃 D₀) : permN c g z = (omE c).symm (g • omE c z) := rfl

/-- The formula in the proof of Lemma 1: `g ∈ H₀` acts on `Ω` as the element of the wreath power along `Λ`
with the labels `lab c g`. -/
theorem permN_splN (g : NN 𝕃 D₀) : permN c (splN c g) = perm₀ D₀ g := by
  ext z m
  obtain ⟨k, l, rfl⟩ := exists_cc c m
  rw [permN_apply, omE_symm_apply, perm₀_apply]
  change (lab c g (.mk' k (omE c z)) • (omE c z).val k) l = _
  rw [NN.smul_apply, NN.smul_apply, lab_apply, pr_mk']
  rfl

/-- The group `N(A)` as a group of permutations of `Ω`. -/
noncomputable def NA (A : Subgroup (Perm (Om 𝕃 D₀))) : Subgroup (Perm (Om 𝕃 D₀)) :=
  (NN.lv fun _ => A : Subgroup (NN Λ (DT 𝕃 D₀))).map (permN c)

theorem exists_splN {x : NN Λ (DT 𝕃 D₀)} (hx : ∀ i, x i ∈ H0 𝕃 D₀) : ∃ g, x = splN c g := by
  choose y hy using hx
  have hf : {m | y ((idxE c).symm m).1 ((idxE c).symm m).2 ∉ D₀.U}.Finite := by
    refine (x.fin.biUnion fun i _ => (y i).fin.image fun j => pr c i j).subset fun m hm => ?_
    refine mem_iUnion₂.2 ⟨((idxE c).symm m).1, fun h => hm ?_, ((idxE c).symm m).2, hm,
      (idxE c).apply_symm_apply m⟩
    have h : x ((idxE c).symm m).1 ∈ W0 𝕃 D₀ := h
    rw [← hy] at h
    exact (perm₀_mem_W0 D₀).1 h _
  refine ⟨⟨_, hf⟩, NN.ext fun i => ?_⟩
  rw [splN_apply, ← hy]
  congr 1
  refine NN.ext fun j => ?_
  change y i j = y ((idxE c).symm (pr c i j)).1 ((idxE c).symm (pr c i j)).2
  rw [show (idxE c).symm (pr c i j) = (i, j) from (idxE c).symm_apply_apply (i, j)]

/-- **Lemma 1**, second part: `N(H₀) = H₀`. -/
theorem NA_H0 : NA c (H0 𝕃 D₀) = H0 𝕃 D₀ := by
  ext σ
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨g, rfl⟩ := exists_splN c hx
    exact ⟨g, (permN_splN c g).symm⟩
  · rintro ⟨g, rfl⟩
    exact ⟨splN c g, fun i => ⟨_, rfl⟩, permN_splN c g⟩

/-- **Lemma 1**, first part, without the topology: the elements of a wreath power along `Λ` with all labels in
`W` form the group `W`. -/
theorem NA_W0 : NA c (W0 𝕃 D₀) = W0 𝕃 D₀ := by
  ext σ
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨g, rfl⟩ := exists_splN c fun i => W0_le_H0 D₀ (hx i)
    rw [permN_splN, perm₀_mem_W0]
    intro m
    obtain ⟨⟨i, j⟩, rfl⟩ := (idxE c).surjective m
    exact (perm₀_mem_W0 D₀).1 (hx i) j
  · rintro ⟨g, hg, rfl⟩
    exact ⟨splN c g, fun i => (perm₀_mem_W0 D₀).2 fun j => hg _, permN_splN c g⟩

/-! ### The groups `Θ(A)` -/

variable {Q : Type} [Group Q] (τ : Q →* (Λ ≃o Λ))

/-- The action of `N ⋊ Q` on `Ω`. -/
noncomputable def permH : HH (DT 𝕃 D₀) τ →* Perm (Om 𝕃 D₀) :=
  (omE c).symm.permCongrHom.toMonoidHom.comp permHH

variable {τ}

theorem permH_injective (hτ : Function.Injective τ) : Function.Injective (permH c τ (D₀ := D₀)) := by
  have := faithful_hh (D := DT 𝕃 D₀) hτ
  have h1 : Function.Injective (permHH : HH (DT 𝕃 D₀) τ →* _) := fun x y h =>
    FaithfulSMul.eq_of_smul_eq_smul (α := Om Λ (DT 𝕃 D₀)) fun z => congrArg (fun σ => σ z) h
  exact (omE c).symm.permCongrHom.injective.comp h1

theorem permH_inl (g : NN Λ (DT 𝕃 D₀)) : permH c τ (SemidirectProduct.inl g) = permN c g := by
  ext1 z
  exact congrArg (omE c).symm (inl_smul g _)

variable (τ)

/-- The elements of `N ⋊ Q` with labels in `A`. -/
def SA (A : Subgroup (Perm (Om 𝕃 D₀))) : Subgroup (HH (DT 𝕃 D₀) τ) where
  carrier := {x | ∀ i, x.left i ∈ A}
  one_mem' _ := A.one_mem
  mul_mem' {x y} hx hy i := by
    rw [SemidirectProduct.mul_left, NN.mul_apply]
    exact A.mul_mem (hx _) (hy _)
  inv_mem' {x} hx i := by
    rw [SemidirectProduct.inv_left]
    change (x.left⁻¹ : NN _ _) _ ∈ A
    rw [NN.inv_apply]
    exact A.inv_mem (hx _)

/-- The group `Θ(A) = N(A) ⋊ Q`, as a group of permutations of `Ω`. -/
noncomputable def Θ (A : Subgroup (Perm (Om 𝕃 D₀))) : Subgroup (Perm (Om 𝕃 D₀)) := (SA τ A).map (permH c τ)

theorem Θ_mono {A A' : Subgroup (Perm (Om 𝕃 D₀))} (h : A ≤ A') : Θ c τ A ≤ Θ c τ A' :=
  Subgroup.map_mono fun _ hx i => h (hx i)

theorem NA_le_Θ (A : Subgroup (Perm (Om 𝕃 D₀))) : NA c A ≤ Θ c τ A := by
  rintro _ ⟨g, hg, rfl⟩
  exact ⟨SemidirectProduct.inl g, hg, permH_inl c g⟩

theorem H0_le_Θ {A : Subgroup (Perm (Om 𝕃 D₀))} (h : H0 𝕃 D₀ ≤ A) : H0 𝕃 D₀ ≤ Θ c τ A :=
  (NA_H0 c).symm.le.trans ((NA_le_Θ c τ _).trans (Θ_mono c τ h))

/-- The groups `H n`. -/
noncomputable def Hn (D₀ : Base B) : ℕ → Subgroup (Perm (Om 𝕃 D₀))
  | 0 => H0 𝕃 D₀
  | n + 1 => Θ c τ (Hn D₀ n)

theorem H0_le_Hn : ∀ n, H0 𝕃 D₀ ≤ Hn c τ D₀ n
  | 0 => le_rfl
  | n + 1 => H0_le_Θ c τ (H0_le_Hn n)

theorem Hn_mono : Monotone (Hn c τ D₀) := by
  refine monotone_nat_of_le_succ fun n => ?_
  induction n with
  | zero => exact H0_le_Hn c τ 1
  | succ n ih => exact Θ_mono c τ ih

/-- The group `H`, the union of the groups `H n`. -/
noncomputable def Hω (D₀ : Base B) : Subgroup (Perm (Om 𝕃 D₀)) := ⨆ n, Hn c τ D₀ n

theorem mem_Hω {σ : Perm (Om 𝕃 D₀)} : σ ∈ Hω c τ D₀ ↔ ∃ n, σ ∈ Hn c τ D₀ n :=
  Subgroup.mem_iSup_of_directed (Hn_mono c τ).directed_le

theorem H0_le_Hω : H0 𝕃 D₀ ≤ Hω c τ D₀ := le_iSup (Hn c τ D₀) 0

/-- `Θ(H) = H`, the algebraic part of **Lemma 2**. -/
theorem Θ_Hω : Θ c τ (Hω c τ D₀) = Hω c τ D₀ := by
  refine le_antisymm ?_ (iSup_le fun n => ?_)
  · rintro _ ⟨x, hx, rfl⟩
    have h1 : ∀ i, ∃ n, x.left i ∈ Hn c τ D₀ n := fun i => (mem_Hω c τ).1 (hx i)
    choose n hn using h1
    obtain ⟨N, hN⟩ := (x.left.fin.image n).bddAbove
    refine (mem_Hω c τ).2 ⟨N + 1, x, fun i => ?_, rfl⟩
    by_cases hi : x.left i ∈ W0 𝕃 D₀
    · exact H0_le_Hn c τ N (W0_le_H0 D₀ hi)
    · exact Hn_mono c τ (hN ⟨i, hi, rfl⟩) (hn i)
  · exact (Hn_mono c τ n.le_succ).trans (Θ_mono c τ (le_iSup (Hn c τ D₀) n))

end ElementarySelfChiefFactor
