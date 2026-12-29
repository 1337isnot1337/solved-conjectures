import Conjectures.FreeProPPerfectAutomorphisms.Hom
import Mathlib.GroupTheory.RegularWreathProduct
import Mathlib.Topology.Algebra.Group.Pointwise

/-!
# Subgroups of index p in a free pro-p group

Let `V` be an open subgroup of index `p` in a free pro-`p` group `U`, and let `t, x_i` be a basis
of `U` with all `x_i` in `V`.  Then `V` is free pro-`p` on `t ^ p` and the conjugates
`t ^ c * x_i * t ^ (-c)` with `0 ≤ c < p` (`IsSchreier.isFreeProP`).  The lifting property is proved
with a homomorphism from `U` to a wreath product.

The subgroup is given by a continuous homomorphism `j : V → U` that is an open embedding.
-/

open scoped Pointwise

namespace FreeProPPerfectAutomorphisms

variable {p : ℕ} [hp : Fact p.Prime]
variable {U V : Type} [Group U] [TopologicalSpace U] [Group V] [TopologicalSpace V]

/-- `j` identifies `V` with an open subgroup of index `p` in `U`. -/
structure IsIndexP (p : ℕ) (j : V →ₜ* U) : Prop where
  emb : Topology.IsOpenEmbedding j
  index : j.toMonoidHom.range.index = p

/-- An open embedding is an isomorphism onto its range. -/
noncomputable def embEquiv {j : V →ₜ* U} (hj : Topology.IsOpenEmbedding j) :
    V ≃ₜ* j.toMonoidHom.range :=
  ContinuousMulEquiv.mk' (N := j.toMonoidHom.range) hj.isEmbedding.toHomeomorph
    fun v w => Subtype.ext (map_mul j v w)

theorem embEquiv_apply {j : V →ₜ* U} (hj : Topology.IsOpenEmbedding j) (v : V) :
    (embEquiv hj v : U) = j v := rfl

omit hp in
theorem ProP.of_emb (hU : ProP p U) {j : V →ₜ* U} (hj : Topology.IsOpenEmbedding j) : ProP p V :=
  (hU.of_isOpen (U := j.toMonoidHom.range) hj.isOpen_range).congr (embEquiv hj).symm

namespace IsIndexP

variable {j : V →ₜ* U}

/-- The kernel of a surjection to `ℤ/p`. -/
theorem exists_hom (hj : IsIndexP p j) (hU : ProP p U) :
    ∃ χ : U →ₜ* Multiplicative (ZMod p), (∀ g, χ g = 1 ↔ g ∈ j.toMonoidHom.range) ∧
      Function.Surjective χ :=
  hU.exists_hom hj.emb.isOpen_range hj.index

theorem pow_mem (hj : IsIndexP p j) (hU : ProP p U) (u : U) : u ^ p ∈ j.toMonoidHom.range := by
  obtain ⟨χ, h1, -⟩ := hj.exists_hom hU
  rw [← h1, map_pow]
  change (p • (χ u).toAdd : ZMod p) = 0
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

theorem conj_mem (hj : IsIndexP p j) (hU : ProP p U) {v : U} (hv : v ∈ j.toMonoidHom.range)
    (u : U) : u * v * u⁻¹ ∈ j.toMonoidHom.range :=
  (hU.normal_of_index hj.emb.isOpen_range hj.index).conj_mem v hv u

/-- A basis element outside `V`. -/
theorem notMem (hj : IsIndexP p j) {ι : Type} {x : Option ι → U} (hx : IsFreeProP p x)
    (hV : ∀ i, x (some i) ∈ j.toMonoidHom.range) : x none ∉ j.toMonoidHom.range := by
  intro h
  have := hx.proP.toProfin
  have h1 := hx.generates j.toMonoidHom.range
    (Subgroup.isClosed_of_isOpen _ hj.emb.isOpen_range) (Option.rec h hV)
  have h2 := hj.index
  rw [h1, Subgroup.index_top] at h2
  exact hp.1.one_lt.ne h2

theorem dvd_of_pow_mem (hj : IsIndexP p j) (hU : ProP p U) {t : U}
    (ht : t ∉ j.toMonoidHom.range) {n : ℕ} (h : t ^ n ∈ j.toMonoidHom.range) : p ∣ n := by
  obtain ⟨χ, h1, -⟩ := hj.exists_hom hU
  rw [← h1, map_pow] at h
  rw [← h1] at ht
  have h2 : (n : ZMod p) * (χ t).toAdd = 0 := by rw [← nsmul_eq_mul]; exact h
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact (ZMod.natCast_eq_zero_iff n p).1 h3
  · exact absurd h3 ht

end IsIndexP

/-- The property of being the Schreier family of `V` for a basis `x` of `U`: the elements
`t ^ p` and `t ^ c * x_i * t ^ (-c)`, where `t = x none`. -/
structure IsSchreier (j : V →ₜ* U) {ι : Type} (x : Option ι → U)
    (z : Option (ι × ZMod p) → V) : Prop where
  base : j (z none) = x none ^ p
  conj : ∀ i c, j (z (some (i, c))) = x none ^ c.val * x (some i) * (x none ^ c.val)⁻¹

theorem IsIndexP.exists_isSchreier {j : V →ₜ* U} (hj : IsIndexP p j) (hU : ProP p U) {ι : Type}
    {x : Option ι → U} (hV : ∀ i, x (some i) ∈ j.toMonoidHom.range) :
    ∃ z : Option (ι × ZMod p) → V, IsSchreier j x z := by
  choose a ha using fun q : ι × ZMod p =>
    hj.conj_mem hU (hV q.1) (x none ^ q.2.val)
  obtain ⟨b, hb⟩ := hj.pow_mem hU (x none)
  exact ⟨fun o => o.elim b a, hb, fun i c => ha (i, c)⟩

variable {ι : Type} {x : Option ι → U} {z : Option (ι × ZMod p) → V} {j : V →ₜ* U}

theorem IsSchreier.generates (hx : IsFreeProP p x) (hj : IsIndexP p j)
    (hV : ∀ i, x (some i) ∈ j.toMonoidHom.range) (hz : IsSchreier j x z) : Generates z := by
  have hU := hx.proP
  have := hU.toProfin
  have := (hU.of_emb (j := j) hj.emb).toProfin
  refine Generates.of_isTopologicallyGenerated ?_
  set T := (Subgroup.closure (Set.range z)).topologicalClosure with hT
  have hTc : IsClosed (T : Set V) := Subgroup.isClosed_topologicalClosure _
  have hzT : ∀ o, z o ∈ T := fun o => Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨o, rfl⟩)
  let t := x none
  let N : Subgroup U := T.map j.toMonoidHom
  have hNc : IsClosed (N : Set U) := (hTc.isCompact.image j.continuous_toFun).isClosed
  have hzN : ∀ o, j (z o) ∈ N := fun o => ⟨_, hzT o, rfl⟩
  have htp : t ^ p ∈ N := hz.base ▸ hzN none
  -- conjugation by `t` preserves `N`
  have hconj : ∀ n ∈ N, t * n * t⁻¹ ∈ N := by
    have h1 : T ≤ (N.comap (MulAut.conj t).toMonoidHom).comap j.toMonoidHom := by
      refine Subgroup.topologicalClosure_minimal _ ?_ ?_
      · rw [Subgroup.closure_le]
        rintro _ ⟨o, rfl⟩
        change t * j (z o) * t⁻¹ ∈ N
        rcases o with _ | ⟨i, c⟩
        · rw [hz.base]
          have : t * x none ^ p * t⁻¹ = t ^ p := by
            change t * t ^ p * t⁻¹ = t ^ p
            rw [← pow_succ', pow_succ, mul_inv_cancel_right]
          rwa [this]
        · rw [hz.conj]
          have h2 : t * (x none ^ c.val * x (some i) * (x none ^ c.val)⁻¹) * t⁻¹ =
              t ^ (c.val + 1) * x (some i) * (t ^ (c.val + 1))⁻¹ := by
            change t * (t ^ c.val * x (some i) * (t ^ c.val)⁻¹) * t⁻¹ = _
            rw [pow_succ']; group
          rw [h2]
          by_cases hc : c.val + 1 < p
          · have := hzN (some (i, ((c.val + 1 : ℕ) : ZMod p)))
            rwa [hz.conj, ZMod.val_cast_of_lt hc] at this
          · have hc' : c.val + 1 = p := le_antisymm (ZMod.val_lt c) (not_lt.1 hc)
            rw [hc']
            have h3 := hzN (some (i, 0))
            rw [hz.conj, ZMod.val_zero] at h3
            simp only [pow_zero, one_mul, inv_one, mul_one] at h3
            exact N.mul_mem (N.mul_mem htp h3) (N.inv_mem htp)
      · exact hNc.preimage ((continuous_const.mul j.continuous_toFun).mul continuous_const)
    rintro _ ⟨v, hv, rfl⟩
    exact h1 hv
  have hconjn : ∀ c : ℕ, ∀ n ∈ N, t ^ c * n * (t ^ c)⁻¹ ∈ N := by
    intro c
    induction c with
    | zero => intro n hn; simpa using hn
    | succ c ih =>
      intro n hn
      have := hconj _ (ih n hn)
      rw [pow_succ']
      convert this using 1
      group
  have hnorm : Subgroup.zpowers t ≤ Subgroup.normalizer (N : Set U) := by
    rw [Subgroup.zpowers_le, Subgroup.mem_normalizer_iff]
    refine fun n => ⟨hconj n, fun h => ?_⟩
    have h1 := hconjn (p - 1) _ h
    have h2 : t ^ (p - 1) * (t * n * t⁻¹) * (t ^ (p - 1))⁻¹ = t ^ p * n * (t ^ p)⁻¹ := by
      have : t ^ p = t ^ (p - 1) * t := by rw [← pow_succ]; congr 1; have := hp.1.pos; omega
      rw [this]; group
    rw [h2] at h1
    have h3 := N.mul_mem (N.mul_mem (N.inv_mem htp) h1) htp
    convert h3 using 1
    group
  have hS : ((Subgroup.zpowers t ⊔ N : Subgroup U) : Set U) =
      ⋃ c : Fin p, (fun n => t ^ (c : ℕ) * n) '' (N : Set U) := by
    rw [Subgroup.coe_mul_of_left_le_normalizer_right _ _ hnorm]
    ext u
    simp only [Set.mem_mul, Set.mem_iUnion, Set.mem_image, SetLike.mem_coe]
    constructor
    · rintro ⟨_, ⟨m, rfl⟩, n, hn, rfl⟩
      have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.2 hp.1.ne_zero
      have h1 := Int.emod_nonneg m hp0
      have h2 := Int.emod_lt_of_pos m (Nat.cast_pos.2 hp.1.pos : (0 : ℤ) < p)
      refine ⟨⟨(m % p).toNat, by omega⟩, (t ^ p) ^ (m / p) * n,
        N.mul_mem (N.zpow_mem htp _) hn, ?_⟩
      change t ^ (m % p).toNat * ((t ^ p) ^ (m / p) * n) = t ^ m * n
      rw [← zpow_natCast t (m % p).toNat, Int.toNat_of_nonneg h1, ← zpow_natCast t p, ← zpow_mul,
        ← mul_assoc, ← zpow_add, Int.emod_add_mul_ediv]
    · rintro ⟨c, n, hn, rfl⟩
      exact ⟨_, ⟨(c : ℕ), zpow_natCast t c⟩, n, hn, rfl⟩
  have hSc : IsClosed ((Subgroup.zpowers t ⊔ N : Subgroup U) : Set U) := by
    rw [hS]
    exact isClosed_iUnion_of_finite fun c => (Homeomorph.mulLeft (t ^ (c : ℕ))).isClosedMap _ hNc
  have hStop : Subgroup.zpowers t ⊔ N = ⊤ := by
    refine hx.generates _ hSc (Option.rec ?_ fun i => ?_)
    · exact Subgroup.mem_sup_left (Subgroup.mem_zpowers t)
    · refine Subgroup.mem_sup_right ?_
      have h3 := hzN (some (i, 0))
      rw [hz.conj, ZMod.val_zero] at h3
      simpa using h3
  rw [eq_top_iff]
  intro v _
  have hv : j v ∈ ((Subgroup.zpowers t ⊔ N : Subgroup U) : Set U) := by
    rw [hStop]; exact Subgroup.mem_top _
  rw [hS] at hv
  obtain ⟨c, n, hn, h1⟩ := Set.mem_iUnion.1 hv
  have h2 : N ≤ j.toMonoidHom.range := by rintro _ ⟨w, _, rfl⟩; exact ⟨w, rfl⟩
  have h3 : t ^ (c : ℕ) ∈ j.toMonoidHom.range := by
    have : t ^ (c : ℕ) = j v * n⁻¹ := by rw [← h1]; simp
    rw [this]
    exact Subgroup.mul_mem _ ⟨v, rfl⟩ (Subgroup.inv_mem _ (h2 hn))
  have h4 := hj.dvd_of_pow_mem hU (hj.notMem hx hV) h3
  have h5 : (c : ℕ) = 0 := Nat.eq_zero_of_dvd_of_lt h4 c.2
  simp only [h5, pow_zero, one_mul] at h1
  obtain ⟨w, hw, h6⟩ := hn
  have : w = v := hj.emb.injective (h6.trans h1)
  exact this ▸ hw

section Lift

open RegularWreathProduct

variable {P : Type} [Group P]

/-- The image of `t` in the wreath product. -/
def wrT (a : P) : P ≀ᵣ Multiplicative (ZMod p) :=
  ⟨fun y => if y = Multiplicative.ofAdd 1 then a else 1, Multiplicative.ofAdd 1⟩

/-- The image of `x_i` in the wreath product. -/
def wrX (f : ZMod p → P) : P ≀ᵣ Multiplicative (ZMod p) := ⟨fun y => f (-y.toAdd), 1⟩

theorem wrT_pow_right (a : P) (n : ℕ) :
    (wrT (p := p) a ^ n).right = Multiplicative.ofAdd (n : ZMod p) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, mul_right, ih, wrT, ← ofAdd_add, Nat.cast_succ]

theorem wrT_pow_left (a : P) (n : ℕ) (hn : n < p) : (wrT (p := p) a ^ n).left 1 = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_left, Pi.mul_apply, ih (by omega), wrT_pow_right, one_mul, wrT]
    refine ite_eq_right fun h => ?_
    have h1 : -(n : ZMod p) = 1 := by simpa using congrArg Multiplicative.toAdd h
    have h2 : ((n + 1 : ℕ) : ZMod p) = 0 := by rw [Nat.cast_succ, ← h1]; ring
    exact absurd (Nat.le_of_dvd (Nat.succ_pos n) ((ZMod.natCast_eq_zero_iff _ _).1 h2)) (by omega)

theorem wrT_pow_p (a : P) : (wrT (p := p) a ^ p).left 1 = a := by
  obtain ⟨n, hn⟩ : ∃ n, p = n + 1 := ⟨p - 1, by have := hp.1.pos; omega⟩
  have h1 : (wrT (p := p) a ^ (n + 1)).left 1 = a := by
    rw [pow_succ, mul_left, Pi.mul_apply, wrT_pow_left a n (by omega), wrT_pow_right, one_mul, wrT]
    refine ite_eq_left ?_
    have h2 : ((n + 1 : ℕ) : ZMod p) = 0 := by rw [← hn]; exact ZMod.natCast_self p
    have h3 : -(n : ZMod p) = 1 := by rw [Nat.cast_succ] at h2; linear_combination -h2
    exact congrArg Multiplicative.ofAdd (by simpa using h3)
  rwa [← hn] at h1

theorem wr_conj (a : P) (f : ZMod p → P) (c : ℕ) (hc : c < p) :
    (wrT a ^ c * wrX f * (wrT a ^ c)⁻¹).left 1 = f c := by
  have h1 := wrT_pow_left (p := p) a c hc
  have h2 := wrT_pow_right (p := p) a c
  simp only [mul_left, mul_right, Pi.mul_apply, inv_left, h2]
  simp [wrX, h1]

end Lift

/-- **Schreier basis.** Let `x` be a basis of the free pro-`p` group `U`, with `x (some i)` in the
open subgroup `V` of index `p`.  Then the elements `t ^ p` and `t ^ c * x_i * t ^ (-c)`,
`0 ≤ c < p`, where `t = x none`, are a basis of `V`. -/
theorem IsSchreier.isFreeProP (hx : IsFreeProP p x) (hj : IsIndexP p j)
    (hV : ∀ i, x (some i) ∈ j.toMonoidHom.range) (hz : IsSchreier j x z) : IsFreeProP p z := by
  have hU := hx.proP
  have := hU.toProfin
  refine IsFreeProP.of_finite (hU.of_emb (j := j) hj.emb) (hz.generates hx hj hV) fun P _ _ _ _ hP f => ?_
  let W := RegularWreathProduct P (Multiplicative (ZMod p))
  let _ : TopologicalSpace W := ⊥
  have : DiscreteTopology W := ⟨rfl⟩
  have hW : IsPGroup p W := by
    obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 hP
    have h1 : Nat.card (Multiplicative (ZMod p)) = p := Nat.card_zmod p
    refine IsPGroup.iff_card.2 ⟨n * p + 1, ?_⟩
    rw [RegularWreathProduct.card, hn, h1, pow_succ, pow_mul]
  let g : ι → ZMod p → P := fun i y => f (some (i, y))
  obtain ⟨Φ, hΦ, -⟩ := hx.lift W (ProP.of_finite hW)
    fun o => o.elim (wrT (f none)) fun i => wrX (g i)
  -- elements of `V` have trivial image in `ℤ/p`
  have hright : ∀ v, (Φ (j v)).right = 1 := by
    obtain ⟨χ, h1, -⟩ := hj.exists_hom hU
    let ρ : U →ₜ* Multiplicative (ZMod p) :=
      { RegularWreathProduct.rightHom.comp Φ.toMonoidHom with
        continuous_toFun := (continuous_of_discreteTopology
          (f := (RegularWreathProduct.rightHom : W →* _))).comp Φ.continuous_toFun }
    have h2 : CHom.ofHom χ = (χ (x none)).toAdd • CHom.ofHom ρ := by
      refine hx.chom_ext (Option.rec ?_ fun i => ?_)
      · have : ρ (x none) = Multiplicative.ofAdd 1 := by
          change (Φ (x none)).right = _
          rw [hΦ]; rfl
        change (χ (x none)).toAdd = (χ (x none)).toAdd * (ρ (x none)).toAdd
        rw [this, toAdd_ofAdd, mul_one]
      · have h3 : ρ (x (some i)) = 1 := by
          change (Φ (x (some i))).right = _
          rw [hΦ]; rfl
        have h4 : χ (x (some i)) = 1 := (h1 _).2 (hV i)
        change (χ (x (some i))).toAdd = (χ (x none)).toAdd * (ρ (x (some i))).toAdd
        rw [h3, h4, toAdd_one, mul_zero]
    intro v
    have h3 : (χ (j v)).toAdd = (χ (x none)).toAdd * (ρ (j v)).toAdd :=
      congrFun (congrArg Subtype.val h2) (j v)
    rw [show χ (j v) = 1 from (h1 _).2 ⟨v, rfl⟩, toAdd_one] at h3
    rcases mul_eq_zero.1 h3.symm with h4 | h4
    · exact absurd ((h1 _).1 h4) (hj.notMem hx hV)
    · exact h4
  let φ : V →* P := MonoidHom.mk' (fun v => (Φ (j v)).left 1) fun v w => by
    rw [map_mul, map_mul, RegularWreathProduct.mul_left, Pi.mul_apply, hright, inv_one, one_mul]
  refine ⟨⟨φ, ?_⟩, ?_⟩
  · exact (continuous_of_discreteTopology (f := fun w : W => w.left 1)).comp
      (Φ.continuous_toFun.comp j.continuous_toFun)
  · rintro (_ | ⟨i, c⟩)
    · change (Φ (j (z none))).left 1 = _
      rw [hz.base, map_pow, hΦ]
      exact wrT_pow_p _
    · change (Φ (j (z (some (i, c))))).left 1 = _
      rw [hz.conj, map_mul, map_mul, map_inv, map_pow, hΦ, hΦ]
      refine (wr_conj _ _ _ (ZMod.val_lt c)).trans ?_
      change f (some (i, ((c.val : ℕ) : ZMod p))) = _
      rw [ZMod.natCast_zmod_val]

end FreeProPPerfectAutomorphisms
