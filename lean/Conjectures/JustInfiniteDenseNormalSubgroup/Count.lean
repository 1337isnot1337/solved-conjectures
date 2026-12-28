import Conjectures.JustInfiniteDenseNormalSubgroup.Layers
import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Lemma 1 and the count of products of conjugates

`Par.exists_invariants` is Lemma 1 of the written proof.  It gives, for at most `n` elements of
`W ⋊ L`, a subgroup that contains them and a large quotient of the layer `V` on which this subgroup
acts trivially.  `ncard_conj_pow_mul_le` is the count at the end of Section 4.
-/

open scoped Pointwise

namespace JustInfiniteDenseNormalSubgroup

/-- Finitely many elements of an elementary abelian group with an action of `H` lie in a small
subgroup that is invariant under a given subgroup of `H`. -/
theorem exists_small_invariant {H A : Type} [Group H] [Finite H] [AddCommGroup A] [Finite A]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) A] (ρ : H →* AddMonoid.End A) (H₁ : Subgroup H)
    {c : ℕ} (a : Fin c → A) :
    ∃ T : AddSubgroup A, (∀ i, a i ∈ T) ∧ (∀ h ∈ H₁, ∀ t ∈ T, ρ h t ∈ T) ∧
      Nat.card T ≤ p ^ (c * Nat.card H₁) := by
  classical
  have := Fintype.ofFinite H₁
  let f : Fin c × H₁ → A := fun x => ρ x.2 (a x.1)
  let T := Submodule.span (ZMod p) (Set.range f)
  refine ⟨T.toAddSubgroup, fun i => ?_, fun h hh t ht => ?_, ?_⟩
  · refine Submodule.subset_span ⟨(i, 1), ?_⟩
    exact act_one ρ (a i)
  · let g : A →ₗ[ZMod p] A := (ρ h).toZModLinearMap p
    have : T ≤ T.comap g := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨⟨i, k⟩, rfl⟩
      refine Submodule.subset_span ⟨(i, ⟨h, hh⟩ * k), ?_⟩
      exact act_mul ρ h k (a i)
    exact this ht
  · change Nat.card T ≤ _
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
    refine Nat.pow_le_pow_right (Fact.out : p.Prime).pos ((finrank_range_le_card f).trans ?_)
    rw [Fintype.card_prod, Fintype.card_fin, Nat.card_eq_fintype_card]

/-- A fiber of a surjective homomorphism is small if the target is large. -/
theorem ncard_fiber_mul_le {A J : Type} [AddCommGroup A] [Finite A] [AddCommGroup J]
    (Φ : A →+ J) (hΦ : Function.Surjective Φ) (w : J) :
    {v | Φ v = w}.ncard * Nat.card J ≤ Nat.card A := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_prod]
  refine Nat.card_le_card_of_injective
    (fun x : {v | Φ v = w} × J => x.1.1 + Function.surjInv hΦ x.2) ?_
  rintro ⟨⟨v, hv⟩, j⟩ ⟨⟨v', hv'⟩, j'⟩ h
  simp only at h
  have h1 := congrArg Φ h
  rw [map_add, map_add, Function.surjInv_eq hΦ, Function.surjInv_eq hΦ, hv, hv'] at h1
  have h2 : j = j' := add_left_cancel h1
  subst h2
  simpa using h

section Products

variable {H A J : Type} [Group H] [AddCommGroup A] [AddCommGroup J] {ρ : H →* AddMonoid.End A}

theorem map_vec_list_prod (H₂ : Subgroup H) (Φ : A →+ J) (hΦ : ∀ g ∈ H₂, ∀ v, Φ (ρ g v) = Φ v)
    (l : List (SD ρ)) (hl : ∀ x ∈ l, x.grp ∈ H₂) :
    Φ l.prod.vec = (l.map fun x => Φ x.vec).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.prod_cons, SD.mul_vec, map_add, hΦ _ (hl x (by simp)),
      ih fun y hy => hl y (by simp [hy])]
    simp

theorem conj_vec (k a : SD ρ) :
    (k * a * k⁻¹).vec = k.vec + ρ k.grp a.vec - ρ (k.grp * a.grp * k.grp⁻¹) k.vec := by
  simp only [SD.mul_vec, SD.inv_vec, SD.mul_grp, map_neg, act_mul, sub_eq_add_neg]

/-- The count at the end of Section 4: let every `c`-tuple in `H` lie in a subgroup `H₂` that acts
trivially on a quotient of `A` with at least `K` elements.  Then the products of `c` conjugates of
elements of a set with at most `n` elements form a small part of `A ⋊ H`. -/
theorem ncard_conj_pow_mul_le [Finite H] [Finite A] {c n K : ℕ}
    (hK : ∀ y : Fin c → H, ∃ H₂ : Subgroup H, (∀ i, y i ∈ H₂) ∧ ∃ (J : Type) (_ : AddCommGroup J)
      (Φ : A →+ J), Function.Surjective Φ ∧ (∀ g ∈ H₂, ∀ v, Φ (ρ g v) = Φ v) ∧ K ≤ Nat.card J)
    (E : Set (SD ρ)) (hE : E.ncard ≤ n) :
    ({x | ∃ a ∈ E, ∃ k, x = k * a * k⁻¹} ^ c).ncard * K ≤ (n * Nat.card H) ^ c * Nat.card A := by
  classical
  have := Fintype.ofFinite E
  have := Fintype.ofFinite H
  let Y : (Fin c → E × H) → Set (SD ρ) := fun e =>
    {x | ∃ v : Fin c → A, x = (List.ofFn fun i =>
      (⟨v i, (e i).2⟩ : SD ρ) * (e i).1 * (⟨v i, (e i).2⟩ : SD ρ)⁻¹).prod}
  have hY : ∀ e, (Y e).ncard * K ≤ Nat.card A := by
    intro e
    obtain ⟨H₂, hH₂, J, _, Φ, hs, hinv, hJ⟩ :=
      hK fun i => (e i).2 * (e i).1.1.grp * (e i).2⁻¹
    let g₀ : H := (List.ofFn fun i => (e i).2 * (e i).1.1.grp * (e i).2⁻¹).prod
    let w₀ : J := (List.ofFn fun i => Φ (ρ (e i).2 (e i).1.1.vec)).sum
    have hsub : Y e ⊆ (fun v => (⟨v, g₀⟩ : SD ρ)) '' {v | Φ v = w₀} := by
      rintro x ⟨v, rfl⟩
      refine ⟨_, ?_, SD.ext rfl ?_⟩
      · change Φ _ = w₀
        rw [map_vec_list_prod H₂ Φ hinv]
        · rw [List.map_ofFn]
          simp only [w₀]
          congr 2
          funext i
          simp only [Function.comp_apply, conj_vec]
          rw [map_sub, map_add, hinv _ (hH₂ i)]
          abel
        · intro x hx
          obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp hx
          exact hH₂ i
      · change g₀ = SD.proj ρ _
        rw [map_list_prod, List.map_ofFn]
        rfl
    calc (Y e).ncard * K ≤ {v | Φ v = w₀}.ncard * Nat.card J := by
          refine Nat.mul_le_mul ?_ hJ
          exact (Set.ncard_le_ncard hsub).trans (Set.ncard_image_le (Set.toFinite _))
      _ ≤ _ := ncard_fiber_mul_le Φ hs w₀
  have hcov : {x | ∃ a ∈ E, ∃ k, x = k * a * k⁻¹} ^ c ⊆ ⋃ e, Y e := by
    intro x hx
    obtain ⟨f, rfl⟩ := Set.mem_pow.mp hx
    choose a ha k hk using fun i => (f i).2
    refine Set.mem_iUnion.mpr ⟨fun i => (⟨a i, ha i⟩, (k i).grp), fun i => (k i).vec, ?_⟩
    congr 2
    funext i
    exact hk i
  have hidx : Fintype.card (Fin c → E × H) ≤ (n * Nat.card H) ^ c := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, ← Nat.card_eq_fintype_card,
      ← Nat.card_eq_fintype_card (α := H), Nat.card_coe_set_eq]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hE) _
  calc _ ≤ (∑ e, (Y e).ncard) * K := Nat.mul_le_mul_right _
        ((Set.ncard_le_ncard hcov).trans (Set.ncard_iUnion_le_of_fintype _))
    _ = ∑ e, (Y e).ncard * K := Finset.sum_mul _ _ _
    _ ≤ ∑ _e : Fin c → E × H, Nat.card A := Finset.sum_le_sum fun e _ => hY e
    _ = Fintype.card (Fin c → E × H) * Nat.card A := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hidx

end Products

namespace Par

variable {S : Stage} (P : Par S)

/-- Lemma 1 of the written proof.  Let `y` be a family of at most `n` elements of `W ⋊ L`.  If `κ`
is large compared to `β = |G| q ^ (n |G|)`, then the family lies in a subgroup that acts trivially
on a quotient of `V` which is a vector space of dimension at least `|U| / β`. -/
theorem exists_invariants {n c : ℕ} (hc : c ≤ n)
    (hκ : n * (P.q ^ (n * Nat.card S.G) * Nat.card S.G) < P.κ) (y : Fin c → SD P.ρW) :
    ∃ H₂ : Subgroup (SD P.ρW), (∀ i, y i ∈ H₂) ∧ ∃ (I : Type) (_ : Finite I)
      (Φ : P.V →+ (I → ZMod P.s)), Function.Surjective Φ ∧
        (∀ g ∈ H₂, ∀ v, Φ (P.ρV g v) = Φ v) ∧
        Nat.card P.U ≤ P.q ^ (n * Nat.card S.G) * Nat.card S.G * Nat.card I := by
  classical
  set β := P.q ^ (n * Nat.card S.G) * Nat.card S.G with hβ
  obtain ⟨TU, hTU, hTUi, hTUc⟩ := exists_small_invariant (p := P.q) P.ρU ⊤ fun i => (y i).grp.vec
  let L₁ : Subgroup (SD P.ρU) :=
    { carrier := {l | l.vec ∈ TU}
      one_mem' := TU.zero_mem
      mul_mem' := fun {a b} ha hb => TU.add_mem ha (hTUi _ trivial _ hb)
      inv_mem' := fun {a} ha => TU.neg_mem (hTUi _ trivial _ ha) }
  have hL₁ : Nat.card L₁ ≤ β := by
    have h1 : Nat.card L₁ ≤ Nat.card (TU × S.G) :=
      Nat.card_le_card_of_injective (fun l => (⟨l.1.vec, l.2⟩, l.1.grp)) fun l l' h => by
        rw [Prod.mk.injEq, Subtype.mk.injEq] at h
        exact Subtype.ext (SD.ext h.1 h.2)
    rw [Nat.card_prod] at h1
    refine h1.trans (Nat.mul_le_mul_right _ (hTUc.trans ?_))
    rw [Subgroup.card_top]
    exact Nat.pow_le_pow_right P.hq.out.pos (Nat.mul_le_mul_right _ hc)
  obtain ⟨T, hT, hTi, hTc⟩ := exists_small_invariant (p := P.r) P.ρW L₁ fun i => (y i).vec
  -- a nonzero functional that vanishes on `T`
  obtain ⟨x₀, hx₀⟩ : ∃ x : P.Ξ, ∀ t ∈ T, x.1 t = 0 := by
    let T' : Submodule (ZMod P.r) P.W := AddSubgroup.toZModSubmodule P.r T
    have hlt : T' < ⊤ := by
      rw [lt_top_iff_ne_top]
      intro h
      have h1 : Nat.card T = Nat.card P.W := by
        have : T = ⊤ := by
          rw [eq_top_iff]
          intro w _
          have : w ∈ T' := h ▸ Submodule.mem_top
          exact this
        rw [this, AddSubgroup.card_top]
      rw [Nat.card_fun, Nat.card_zmod] at h1
      rw [h1] at hTc
      have h2 := (Nat.pow_le_pow_iff_right P.hr.out.one_lt).mp hTc
      rw [Nat.card_prod, Nat.card_fin] at h2
      have h3 : c * Nat.card L₁ ≤ n * β := Nat.mul_le_mul hc hL₁
      have h4 : P.κ ≤ Nat.card S.G * P.κ := Nat.le_mul_of_pos_left _ Nat.card_pos
      omega
    obtain ⟨f, hf, hf'⟩ := T'.exists_le_ker_of_lt_top hlt
    exact ⟨⟨f.toAddMonoidHom, fun h => hf (LinearMap.ext fun w => DFunLike.congr_fun h w)⟩,
      fun t ht => hf' ht⟩
  let H₂ : Subgroup (SD P.ρW) :=
    { carrier := {g | g.vec ∈ T ∧ g.grp ∈ L₁}
      one_mem' := ⟨T.zero_mem, L₁.one_mem⟩
      mul_mem' := fun {a b} ha hb => ⟨T.add_mem ha.1 (hTi _ ha.2 _ hb.1), L₁.mul_mem ha.2 hb.2⟩
      inv_mem' := fun {a} ha =>
        ⟨T.neg_mem (hTi _ (L₁.inv_mem ha.2) _ ha.1), L₁.inv_mem ha.2⟩ }
  -- the orbits of `L₁` on `U`
  let R : Setoid P.U :=
    { r := fun u u' => ∃ l ∈ L₁, affPerm P.ρU l u = u'
      iseqv :=
        ⟨fun u => ⟨1, L₁.one_mem, by rw [map_one]; rfl⟩,
         fun {u u'} ⟨l, hl, h⟩ => ⟨l⁻¹, L₁.inv_mem hl, by
          rw [← h, ← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl⟩,
         fun {u u' u''} ⟨l, hl, h⟩ ⟨l', hl', h'⟩ => ⟨l' * l, L₁.mul_mem hl' hl, by
          rw [map_mul, Equiv.Perm.mul_apply, h, h']⟩⟩ }
  let cl : P.U → Quotient R := Quotient.mk R
  have hcl : ∀ l ∈ L₁, ∀ u, cl (affPerm P.ρU l u) = cl u := fun l hl u =>
    (Quotient.sound ⟨l, hl, rfl⟩ : cl u = cl _).symm
  let _ := Fintype.ofFinite (P.Ξ × P.U)
  let _ := Fintype.ofFinite P.U
  let _ := Fintype.ofFinite L₁
  let good : P.Ξ × P.U → Quotient R → Prop := fun z o => (∀ t ∈ T, z.1.1 t = 0) ∧ cl z.2 = o
  have hgood : ∀ l ∈ L₁, ∀ z o, good (P.σV l z) o ↔ good z o := by
    intro l hl z o
    refine and_congr ⟨fun h t ht => ?_, fun h t ht => h _ (hTi _ (L₁.inv_mem hl) _ ht)⟩ ?_
    · have := h _ (hTi l hl t ht)
      change z.1.1 (P.ρW l⁻¹ (P.ρW l t)) = 0 at this
      rwa [act_inv_self] at this
    · rw [show (P.σV l z).2 = affPerm P.ρU l z.2 from rfl, hcl l hl]
  let Φ : P.V →+ (Quotient R → ZMod P.s) :=
    { toFun := fun v o => ∑ z, if good z o then v z else 0
      map_zero' := by funext o; simp
      map_add' := fun v w => by
        funext o
        simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun z _ => ?_
        split_ifs <;> simp }
  refine ⟨H₂, fun i => ⟨hT i, hTU i⟩, Quotient R, inferInstance, Φ, ?_, ?_, ?_⟩
  · intro j
    refine ⟨fun z => if z = (x₀, (cl z.2).out) then j (cl z.2) else 0, ?_⟩
    funext o
    have ho : cl o.out = o := Quotient.out_eq o
    change (∑ z, if good z o then (if z = (x₀, (cl z.2).out) then j (cl z.2) else 0) else 0) = j o
    rw [Finset.sum_eq_single (x₀, o.out)]
    · rw [ite_eq_left ⟨hx₀, ho⟩]
      simp only [ho, ite_true]
    · intro z _ hz
      by_cases h : good z o
      · rw [ite_eq_left h, ite_eq_right]
        rw [h.2]
        exact hz
      · rw [ite_eq_right h]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro g hg v
    funext o
    change (∑ z, if good z o then P.ρV g v z else 0) = ∑ z, if good z o then v z else 0
    refine Eq.trans ?_ (Equiv.sum_comp (P.σV g.grp⁻¹) fun z => if good z o then v z else 0)
    refine Finset.sum_congr rfl fun z _ => ?_
    have h1 := hgood _ (L₁.inv_mem hg.2) z o
    by_cases h : good z o
    · rw [ite_eq_left h, ite_eq_left (h1.mpr h), ρV_apply, h.1 _ hg.1,
        AddChar.map_zero_eq_one, one_mul]
    · rw [ite_eq_right h, ite_eq_right fun h' => h (h1.mp h')]
  · let _ := Fintype.ofFinite (Quotient R)
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← Finset.card_univ,
      ← Finset.card_univ]
    refine Finset.card_le_mul_card_image_of_maps_to (f := cl) (fun _ _ => Finset.mem_univ _) β
      fun o _ => ?_
    refine le_trans ?_ hL₁
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    refine (Finset.card_le_card (t := Finset.univ.image
      fun l : L₁ => affPerm P.ρU l o.out) fun u hu => ?_).trans Finset.card_image_le
    have hu' : cl o.out = cl u := (Quotient.out_eq o).trans (Finset.mem_filter.mp hu).2.symm
    obtain ⟨l, hl, h⟩ := Quotient.exact hu'
    exact Finset.mem_image.mpr ⟨⟨l, hl⟩, Finset.mem_univ _, h⟩

end Par

end JustInfiniteDenseNormalSubgroup
