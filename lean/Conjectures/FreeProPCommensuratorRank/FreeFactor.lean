import Conjectures.FreeProPPerfectAutomorphisms.Adapted
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.StdBasis

/-!
# Free factors of open subgroups

Facts 1, 2 and 3 of the written proof, for a free pro-`p` group `F` of finite rank.

`HasPart p W c s` says that the family `c` is part of a basis, with `s` further elements, of an open
subgroup of `F` that is contained in `W`.

* `schreier_step`, `HasPart.step`, `HasPart.iterate`: Fact 3.
* `hasPart_of_dual`, `exists_hasPart_of_generates`: Fact 2, Lubotzky's pro-`p` form of a theorem of
  M. Hall.
* `torsion_free`: a free pro-`p` group of finite rank is torsion-free.
-/

namespace FreeProPCommensuratorRank

open FreeProPPerfectAutomorphisms

variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F]

/-- `c` is part of a basis, with `s` other elements, of an open subgroup of `F` inside `W`. -/
def HasPart (p : ℕ) (W : Subgroup F) {ι : Type} (c : ι → F) (s : ℕ) : Prop :=
  ∃ U : Subgroup F, IsOpen (U : Set F) ∧ U ≤ W ∧ ∃ z : ι ⊕ Fin s → U,
    IsFreeProP p z ∧ ∀ i, (z (Sum.inl i) : F) = c i

omit hp in
/-- A part of a basis, given by an embedding of the index set. -/
theorem HasPart.of_embedding {W U : Subgroup F} (hU : IsOpen (U : Set F)) (hUW : U ≤ W)
    {σ ι : Type} [Finite σ] {z : σ → U} (hz : IsFreeProP p z) (e : ι ↪ σ) {c : ι → F}
    (hc : ∀ i, (z (e i) : F) = c i) {s : ℕ} (hs : Nat.card σ = Nat.card ι + s) :
    HasPart p W c s := by
  classical
  have : Finite ι := Finite.of_injective e e.injective
  have h1 : Nat.card σ = Nat.card ι + Nat.card ((Set.range e)ᶜ : Set σ) := by
    rw [← Nat.card_congr (Equiv.Set.sumCompl (Set.range e)), Nat.card_sum,
      Nat.card_congr (Equiv.ofInjective e e.injective)]
  have h2 : Nat.card ((Set.range e)ᶜ : Set σ) = s := by omega
  let q : ι ⊕ Fin s ≃ σ :=
    ((Equiv.ofInjective e e.injective).sumCongr (Finite.equivFinOfCardEq h2).symm).trans
      (Equiv.Set.sumCompl (Set.range e))
  exact ⟨U, hU, hUW, _, hz.reindex q, hc⟩

/-- **Fact 3, one step.** The Schreier basis for the subgroup of index `p` of `U` that belongs to
the basis element `t = z none`. -/
theorem schreier_step {σ : Type} {U : Subgroup F} (hU : IsOpen (U : Set F)) {z : Option σ → U}
    (hz : IsFreeProP p z) :
    ∃ W : Subgroup F, IsOpen (W : Set F) ∧ W ≤ U ∧ W.relIndex U = p ∧
      ∃ w : Option (σ × ZMod p) → W,
      IsFreeProP p w ∧ (w none : F) = (z none : F) ^ p ∧
      ∀ s c, (w (some (s, c)) : F) =
        (z none : F) ^ c.val * z (some s) * ((z none : F) ^ c.val)⁻¹ := by
  classical
  let f : CHom U (ZMod p) := hz.coord.symm (Pi.single none 1)
  have hf0 : f.1 (z none) = 1 := by simp [f, hz.coord_symm_apply]
  have hf1 : ∀ s, f.1 (z (some s)) = 0 := fun s => by simp [f, hz.coord_symm_apply]
  let M : Subgroup U := (CHom.toHom f).toMonoidHom.ker
  have hM : ∀ u, u ∈ M ↔ f.1 u = 0 := fun u => Iff.rfl
  have hMo : IsOpen (M : Set U) :=
    (isOpen_discrete ({1} : Set (Multiplicative (ZMod p)))).preimage
      (CHom.toHom f).continuous_toFun
  have hMi : M.index = p := by
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.2, Subgroup.card_top]
    · exact Nat.card_zmod p
    · intro a
      refine ⟨z none ^ a.toAdd.val, ?_⟩
      change Multiplicative.ofAdd (f.1 (z none ^ a.toAdd.val)) = a
      rw [CHom.map_pow, hf0, mul_one, ZMod.natCast_zmod_val, ofAdd_toAdd]
  have hj := isIndexP_incl hMo hMi
  have hV : ∀ i, z (some i) ∈ (incl M).toMonoidHom.range := fun i => ⟨⟨_, (hM _).2 (hf1 i)⟩, rfl⟩
  obtain ⟨w, hw⟩ := hj.exists_isSchreier hz.proP hV
  have hb := hw.isFreeProP hz hj hV
  have he : Topology.IsOpenEmbedding ((incl U).comp (incl M)) :=
    hU.isOpenEmbedding_subtypeVal.comp hj.emb
  refine ⟨((incl U).comp (incl M)).toMonoidHom.range, he.isOpen_range, ?_, ?_, _, hb.map (embEquiv he),
    ?_, fun s c => ?_⟩
  · rintro _ ⟨u, rfl⟩
    exact (u : U).2
  · have h1 : ((incl U).comp (incl M)).toMonoidHom.range = M.map U.subtype := by
      ext v
      constructor
      · rintro ⟨w, rfl⟩
        exact ⟨w, w.2, rfl⟩
      · rintro ⟨w, h, rfl⟩
        exact ⟨⟨w, h⟩, rfl⟩
    rw [h1, Subgroup.relIndex, Subgroup.subgroupOf, Subgroup.comap_map_eq_self_of_injective
      U.subtype_injective, hMi]
  · exact congrArg Subtype.val hw.base
  · exact congrArg Subtype.val (hw.conj s c)

/-- **Fact 3.** For every `k` the open subgroup `U` with basis `t, x_s` has an open subgroup of
index `p ^ k` with the basis `t ^ p ^ k` and `t ^ j * x_s * t ^ (-j)`, `0 ≤ j < p ^ k`. -/
theorem fact3 {σ : Type} {U : Subgroup F} (hU : IsOpen (U : Set F)) {z : Option σ → U}
    (hz : IsFreeProP p z) (k : ℕ) :
    ∃ W : Subgroup F, IsOpen (W : Set F) ∧ W ≤ U ∧ W.relIndex U = p ^ k ∧
      ∃ w : Option (σ × Fin (p ^ k)) → W,
        IsFreeProP p w ∧ (w none : F) = (z none : F) ^ p ^ k ∧
        ∀ s j, (w (some (s, j)) : F) =
          (z none : F) ^ (j : ℕ) * z (some s) * ((z none : F) ^ (j : ℕ))⁻¹ := by
  induction k with
  | zero =>
    refine ⟨U, hU, le_rfl, by simp, _,
      hz.reindex (Equiv.optionCongr ((Equiv.prodCongr (Equiv.refl σ)
        (finCongr (pow_zero p))).trans (Equiv.prodUnique σ (Fin 1)))), ?_, fun s j => ?_⟩
    · change (z none : F) = _
      rw [pow_zero, pow_one]
    · have h1 : (j : ℕ) = 0 := Nat.lt_one_iff.1 (j.2.trans_eq (pow_zero p))
      change (z (some s) : F) = _
      rw [h1, pow_zero, one_mul, inv_one, mul_one]
  | succ k ih =>
    obtain ⟨W, hW, hWU, hi, w, hw, h0, h1⟩ := ih
    obtain ⟨W', hW', hle, hi', w', hw', h0', h1'⟩ := schreier_step hW hw
    let c : Fin p ≃ ZMod p :=
      { toFun := fun a => ((a : ℕ) : ZMod p)
        invFun := fun a => ⟨a.val, ZMod.val_lt a⟩
        left_inv := fun a => Fin.ext (ZMod.val_cast_of_lt a.2)
        right_inv := fun a => ZMod.natCast_zmod_val a }
    let e : Fin (p ^ (k + 1)) ≃ Fin (p ^ k) × ZMod p :=
      ((finCongr (pow_succ' p k)).trans finProdFinEquiv.symm).trans
        ((Equiv.prodComm _ _).trans (Equiv.prodCongr (Equiv.refl _) c))
    have he : ∀ j : Fin (p ^ (k + 1)), (j : ℕ) = p ^ k * (e j).2.val + (e j).1 := by
      intro j
      obtain ⟨⟨a, b⟩, h⟩ := finProdFinEquiv.surjective (finCongr (pow_succ' p k) j)
      have h1 : e j = (b, c a) := by
        change ((Equiv.prodComm _ _).trans (Equiv.prodCongr (Equiv.refl _) c))
          (finProdFinEquiv.symm (finCongr (pow_succ' p k) j)) = _
        rw [← h, Equiv.symm_apply_apply]
        rfl
      have h2 : (j : ℕ) = b + p ^ k * a := (congrArg Fin.val h).symm
      have h3 : (c a).val = a := ZMod.val_cast_of_lt a.2
      rw [h1, h2, h3, add_comm]
    refine ⟨W', hW', hle.trans hWU, ?_, _,
      hw'.reindex (Equiv.optionCongr ((Equiv.prodCongr (Equiv.refl σ) e).trans
        (Equiv.prodAssoc _ _ _).symm)), ?_, fun s j => ?_⟩
    · rw [← Subgroup.relIndex_mul_relIndex _ _ _ hle hWU, hi, hi', pow_succ']
    · change (w' none : F) = _
      rw [h0', h0, ← pow_mul, pow_succ]
    · change (w' (some ((s, (e j).1), (e j).2)) : F) = _
      rw [h1', h0, h1, he j, pow_add (z none : F), pow_mul (z none : F), mul_inv_rev]
      simp only [mul_assoc]

omit hp in
/-- An extra basis element as the distinguished element `none`. -/
theorem HasPart.exists_option {W : Subgroup F} {ι : Type} {c : ι → F} {s : ℕ}
    (h : HasPart p W c (s + 1)) : ∃ U : Subgroup F, IsOpen (U : Set F) ∧ U ≤ W ∧
      ∃ z : Option (ι ⊕ Fin s) → U, IsFreeProP p z ∧ ∀ i, (z (some (Sum.inl i)) : F) = c i := by
  obtain ⟨U, hU, hUW, z, hz, hc⟩ := h
  let q : Option (ι ⊕ Fin s) ≃ ι ⊕ Fin (s + 1) :=
    { toFun := fun o => o.elim (Sum.inr 0) (Sum.map id Fin.succ)
      invFun := Sum.elim (fun i => some (Sum.inl i))
        (Fin.cases none fun k => some (Sum.inr k))
      left_inv := by rintro (_ | i | k) <;> simp
      right_inv := by
        rintro (i | k)
        · simp
        · refine Fin.cases ?_ (fun k => ?_) k <;> simp }
  exact ⟨U, hU, hUW, _, hz.reindex q, fun i => hc i⟩

/-- **Fact 3 for index `p`.** -/
theorem HasPart.step {W : Subgroup F} {ι : Type} [Finite ι] {c : ι → F} {s : ℕ}
    (h : HasPart p W c (s + 1)) :
    ∃ s', HasPart p W c (s' + 1) ∧ Nat.card ι + s' = p * (Nat.card ι + s) := by
  obtain ⟨U, hU, hUW, z, hz, hc⟩ := h.exists_option
  obtain ⟨U', hU', hle, -, w, hw, -, hw1⟩ := schreier_step hU hz
  have h1 : Nat.card ι + s ≤ p * (Nat.card ι + s) := Nat.le_mul_of_pos_left _ hp.1.pos
  refine ⟨p * (Nat.card ι + s) - Nat.card ι, ?_, by omega⟩
  refine HasPart.of_embedding hU' (hle.trans hUW) hw
    ⟨fun i => some (Sum.inl i, 0), fun i j hij => by simpa using hij⟩ (fun i => ?_) ?_
  · change (w (some (Sum.inl i, 0)) : F) = c i
    rw [hw1, ← hc]; simp
  · rw [Finite.card_option, Nat.card_prod, Nat.card_sum, Nat.card_zmod, Nat.card_fin, mul_comm]
    omega

/-- **Fact 3.** If `c` is part of a basis of `U` and there are other basis elements, then `c` is
part of a basis of open subgroups of `U` of larger rank. -/
theorem HasPart.iterate {W : Subgroup F} {ι : Type} [Finite ι] {c : ι → F} {s : ℕ}
    (h : HasPart p W c (s + 1)) (n : ℕ) :
    ∃ s', HasPart p W c (s' + 1) ∧ Nat.card ι + s' = p ^ n * (Nat.card ι + s) := by
  induction n with
  | zero => exact ⟨s, h, by simp⟩
  | succ n ih =>
    obtain ⟨s', h1, h2⟩ := ih
    obtain ⟨s'', h3, h4⟩ := h1.step
    exact ⟨s'', h3, by rw [h4, h2, pow_succ]; ring⟩

/-! ### Rank and torsion -/

/-- The rank of a free pro-`p` group is well defined. -/
theorem card_unique {ι κ : Type} [Finite ι] [Finite κ]
    {x : ι → F} {y : κ → F} (hx : IsFreeProP p x) (hy : IsFreeProP p y) :
    Nat.card ι = Nat.card κ := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  have h := (hx.coord (k := ZMod p).symm.trans hy.coord).finrank_eq
  rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card] at h
  rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]

omit hp in
theorem index_ne_zero_of_isOpen [Profin F] {U : Subgroup F} (hU : IsOpen (U : Set F)) :
    U.index ≠ 0 := by
  have := U.quotient_finite_of_isOpen hU
  exact Subgroup.index_ne_zero_of_finite

/-- The index of an open subgroup of a pro-`p` group is a power of `p`. -/
theorem index_eq_pow (hF : ProP p F) {U : Subgroup F}
    (hU : IsOpen (U : Set F)) : ∃ k, U.index = p ^ k := by
  have := hF.toProfin
  obtain ⟨N, hN⟩ := exists_openNormal_le hU U.one_mem
  have := N.toSubgroup.quotient_finite_of_isOpen N.isOpen'
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 (hF.isPGroup N)
  have h1 : U.index ∣ p ^ n := hn ▸ Subgroup.index_dvd_of_le (H := N.toSubgroup) hN
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp.1).1 h1
  exact ⟨k, hk⟩

/-- **Fact 1, Schreier's formula.** An open subgroup has index `p ^ k`, and all its bases have
`1 + p ^ k * (d - 1)` elements. -/
theorem card_basis_of_isOpen {m : ℕ} {x : Fin (m + 1) → F} (hx : IsFreeProP p x) {U : Subgroup F}
    (hU : IsOpen (U : Set F)) :
    ∃ k, U.index = p ^ k ∧ (∃ z : Fin (p ^ k * m + 1) → U, IsFreeProP p z) ∧
      ∀ {σ : Type} [Finite σ] {z : σ → U}, IsFreeProP p z → Nat.card σ = p ^ k * m + 1 := by
  obtain ⟨k, hk⟩ := index_eq_pow hx.proP hU
  have h1 : (incl U).toMonoidHom.range.index = p ^ k := by
    rw [← hk]; congr 1; exact U.range_subtype
  obtain ⟨y, hy⟩ := exists_basis_of_isOpenEmbedding _ hx (j := incl U)
    hU.isOpenEmbedding_subtypeVal h1
  exact ⟨k, hk, ⟨y, hy⟩, fun hz => (card_unique hz hy).trans (Nat.card_fin _)⟩

theorem HasPart.card_eq {m : ℕ} {x : Fin (m + 1) → F} (hx : IsFreeProP p x) {W : Subgroup F}
    {ι : Type} [Finite ι] {c : ι → F} {s : ℕ} (h : HasPart p W c s) :
    ∃ k, Nat.card ι + s = p ^ k * m + 1 := by
  obtain ⟨U, hU, -, z, hz, -⟩ := h
  obtain ⟨k, -, -, h1⟩ := card_basis_of_isOpen hx hU
  exact ⟨k, by simpa [Nat.card_sum] using h1 hz⟩

/-- If the `n`-th powers of two basis elements are equal for some `n ≠ 0`, the elements are equal.
-/
theorem eq_of_basis_pow_eq {ι : Type} {x : ι → F}
    (hx : IsFreeProP p x) {i j : ι} {n : ℕ} (hn : n ≠ 0) (h : x i ^ n = x j ^ n) : i = j := by
  classical
  by_contra hij
  have h1 := congrArg (hx.coord.symm (Pi.single i (1 : ℤ_[p]))).1 h
  rw [CHom.map_pow, CHom.map_pow, hx.coord_symm_apply, hx.coord_symm_apply,
    Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hij), mul_one, mul_zero] at h1
  exact hn (Nat.cast_eq_zero.1 h1)

/-- Basis elements have infinite order. -/
theorem basis_pow_ne_one {ι : Type} {x : ι → F}
    (hx : IsFreeProP p x) (i : ι) {n : ℕ} (hn : n ≠ 0) : x i ^ n ≠ 1 := by
  classical
  intro h
  have h1 := congrArg (hx.coord.symm (Pi.single i (1 : ℤ_[p]))).1 h
  rw [CHom.map_pow, hx.coord_symm_apply, Pi.single_eq_same, mul_one, CHom.map_one] at h1
  exact hn (Nat.cast_eq_zero.1 h1)

/-! ### Lubotzky's theorem -/

/-- Linearly independent homomorphisms to `ℤ/p` take arbitrary values simultaneously. -/
theorem exists_values {ι : Type} [Finite ι] {b : ι → CHom F (ZMod p)}
    (hb : LinearIndependent (ZMod p) b) (v : ι → ZMod p) : ∃ u : F, ∀ i, (b i).1 u = v i := by
  classical
  have := Fintype.ofFinite ι
  let S : Submodule (ZMod p) (ι → ZMod p) :=
    { carrier := Set.range fun u i => (b i).1 u
      add_mem' := by
        rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
        exact ⟨u * v, funext fun i => CHom.map_mul (b i) u v⟩
      zero_mem' := ⟨1, funext fun i => CHom.map_one (b i)⟩
      smul_mem' := by
        rintro a _ ⟨u, rfl⟩
        refine ⟨u ^ a.val, funext fun i => ?_⟩
        change (b i).1 (u ^ a.val) = a * (b i).1 u
        rw [CHom.map_pow, ZMod.natCast_zmod_val] }
  have hS : S = ⊤ := by
    by_contra hne
    obtain ⟨f, hf0, hf⟩ := S.exists_le_ker_of_lt_top (lt_top_iff_ne_top.2 hne)
    refine hf0 ?_
    have h1 : ∑ i, f (Pi.single i 1) • b i = 0 := by
      refine CHom.ext fun u => ?_
      have h2 : f (fun i => (b i).1 u) = 0 := hf ⟨u, rfl⟩
      rw [LinearMap.pi_apply_eq_sum_univ] at h2
      have h3 : (∑ i, f (Pi.single i 1) • b i).1 u = ∑ i, f (Pi.single i 1) * (b i).1 u := by
        rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]; rfl
      rw [h3]
      refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h2
      rw [smul_eq_mul, mul_comm]
      congr 2
      ext j
      simp [Pi.single_apply, eq_comm]
    have h2 := Fintype.linearIndependent_iff.1 hb _ h1
    refine LinearMap.pi_ext' fun i => LinearMap.ext_ring ?_
    simpa using h2 i
  obtain ⟨u, hu⟩ : v ∈ S := hS ▸ Submodule.mem_top
  exact ⟨u, congrFun hu⟩

/-- A family in a free pro-`p` group of finite rank with dual homomorphisms to `ℤ/p` is part of a
basis. -/
theorem exists_basis_of_dual {σ : Type} [Finite σ] {x : σ → F} (hx : IsFreeProP p x) {ι : Type}
    [Finite ι] [DecidableEq ι] {c : ι → F} {χ : ι → CHom F (ZMod p)}
    (hχ : ∀ i j, (χ i).1 (c j) = if i = j then 1 else 0) :
    ∃ s, ∃ z : ι ⊕ Fin s → F, IsFreeProP p z ∧ ∀ i, z (Sum.inl i) = c i := by
  classical
  have := Fintype.ofFinite ι
  have hfin : Module.Finite (ZMod p) (CHom F (ZMod p)) := Module.Finite.equiv hx.coord.symm
  -- `χ` is linearly independent
  have hli : LinearIndependent (ZMod p) χ := by
    refine Fintype.linearIndependent_iff.2 fun a ha j => ?_
    have h1 : (∑ i, a i • χ i).1 (c j) = ∑ i, a i * (χ i).1 (c j) := by
      rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]; rfl
    rw [ha] at h1
    simpa [hχ] using h1.symm
  let b := Module.Basis.sumExtend hli
  have : Finite (ι ⊕ Module.Basis.sumExtendIndex hli) := Module.Finite.finite_basis b
  have : Finite (Module.Basis.sumExtendIndex hli) :=
    Finite.of_injective (Sum.inr : _ → ι ⊕ Module.Basis.sumExtendIndex hli) Sum.inr_injective
  have := Fintype.ofFinite (Module.Basis.sumExtendIndex hli)
  have hbχ : ∀ i, b (Sum.inl i) = χ i := fun i => by
    simp only [b, Module.Basis.sumExtend, Module.Basis.reindex_apply, Module.Basis.extend_apply_self]
    rfl
  choose d hd using fun k => exists_values b.linearIndependent
    (Pi.single (Sum.inr k : ι ⊕ Module.Basis.sumExtendIndex hli) (1 : ZMod p))
  have hcard : Nat.card (ι ⊕ Module.Basis.sumExtendIndex hli) = Nat.card σ := by
    have := Fintype.ofFinite σ
    have h1 := Module.finrank_eq_card_basis b
    have h2 := (hx.coord (k := ZMod p)).finrank_eq
    rw [Module.finrank_fintype_fun_eq_card] at h2
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← h1, h2]
  let e₁ : ι ⊕ Module.Basis.sumExtendIndex hli ≃ σ := (Finite.card_eq.1 hcard).some
  have hy : IsFreeProP p (Sum.elim c d) := by
    refine (hx.reindex e₁).of_chom fun f hf => ?_
    have hrep : ∀ u, f.1 u = ∑ k, b.repr f k * (b k).1 u := fun u => by
      conv_lhs => rw [← b.sum_repr f]
      rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]; rfl
    have h1 : ∀ k, b.repr f (Sum.inr k) = 0 := fun k => by
      have h2 := hf (Sum.inr k)
      rw [Sum.elim_inr, hrep] at h2
      simpa [hd, Pi.single_apply] using h2
    have h2 : ∀ j, b.repr f (Sum.inl j) = 0 := fun j => by
      have h3 := hf (Sum.inl j)
      rw [Sum.elim_inl, hrep, Fintype.sum_sum_type] at h3
      simpa [h1, hbχ, hχ] using h3
    refine CHom.ext fun u => ?_
    rw [hrep, Fintype.sum_sum_type]
    simp only [h1, h2, zero_mul, Finset.sum_const_zero, add_zero]
    rfl
  exact ⟨_, _, hy.reindex ((Equiv.refl ι).sumCongr (Finite.equivFin _).symm), fun i => rfl⟩

/-- A homomorphism from a closed subgroup `C` to `ℤ/p` extends to `C ⊔ N` if it vanishes on
`C ⊓ N`, for an open normal subgroup `N`. -/
theorem exists_extension [IsTopologicalGroup F] {C : Subgroup F} (N : OpenNormalSubgroup F)
    (χ : CHom C (ZMod p)) (h : ∀ u : C, (u : F) ∈ N.toSubgroup → χ.1 u = 0) :
    ∃ χ' : CHom (C ⊔ N.toSubgroup : Subgroup F) (ZMod p), ∀ (u : C) (hu : (u : F) ∈ C ⊔ N.toSubgroup),
      χ'.1 ⟨u, hu⟩ = χ.1 u := by
  let q : C →* F ⧸ N.toSubgroup := (QuotientGroup.mk' N.toSubgroup).comp C.subtype
  let g : q.range →* Multiplicative (ZMod p) :=
    q.rangeRestrict.liftOfSurjective q.rangeRestrict_surjective ⟨(CHom.toHom χ).toMonoidHom, by
      intro u hu
      rw [MonoidHom.ker_rangeRestrict, MonoidHom.mem_ker] at hu
      exact congrArg Multiplicative.ofAdd (h u ((QuotientGroup.eq_one_iff _).1 hu))⟩
  have hg : ∀ u : C, g (q.rangeRestrict u) = CHom.toHom χ u := fun u =>
    MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _
  have hle : C ⊔ N.toSubgroup ≤ q.range.comap (QuotientGroup.mk' N.toSubgroup) := by
    refine sup_le (fun u hu => ⟨⟨u, hu⟩, rfl⟩) fun u hu => ?_
    rw [Subgroup.mem_comap, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff u).2 hu]
    exact q.range.one_mem
  let r : (C ⊔ N.toSubgroup : Subgroup F) →* q.range :=
    ((QuotientGroup.mk' N.toSubgroup).comp (C ⊔ N.toSubgroup).subtype).codRestrict q.range
      fun u => hle u.2
  have hc : Continuous (g.comp r) := by
    refine continuous_of_ker_open (Subgroup.isOpen_mono
      (H₁ := N.toSubgroup.comap (C ⊔ N.toSubgroup).subtype) (fun u hu => ?_)
      (N.isOpen'.preimage continuous_subtype_val))
    have h1 : r u = 1 := Subtype.ext ((QuotientGroup.eq_one_iff (u : F)).2 hu)
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, h1, map_one]
  refine ⟨CHom.ofHom ⟨g.comp r, hc⟩, fun u hu => ?_⟩
  exact congrArg Multiplicative.toAdd (hg u)

/-- **Fact 2, for elements that are independent modulo the Frattini subgroup.** Let `C` be a closed
subgroup of `F` and let `c` be a finite family in `C` that has dual homomorphisms `C → ℤ/p`.  Then
`c` is part of a basis of an open subgroup of `F`, inside any given open `W` that contains `C`. -/
theorem hasPart_of_dual {m : ℕ} {x : Fin (m + 1) → F} (hx : IsFreeProP p x) {C W : Subgroup F}
    (hW : IsOpen (W : Set F)) (hCW : C ≤ W) {ι : Type} [Finite ι] [DecidableEq ι] {c : ι → C}
    {χ : ι → CHom C (ZMod p)} (hχ : ∀ i j, (χ i).1 (c j) = if i = j then 1 else 0) :
    ∃ s, HasPart p W (fun i => (c i : F)) s := by
  have := hx.proP.toProfin
  have h1 : IsOpen (⋂ i, {u : C | (χ i).1 u = 0}) := isOpen_iInter_of_finite fun i =>
    (isOpen_discrete ({0} : Set (ZMod p))).preimage (χ i).2.1
  obtain ⟨O, hO, hOC⟩ := isOpen_induced_iff.1 h1
  have h2 : (1 : C) ∈ ((↑) : C → F) ⁻¹' O := by
    rw [hOC]
    exact Set.mem_iInter.2 fun i => CHom.map_one (χ i)
  obtain ⟨N, hN⟩ := exists_openNormal_le (hO.inter hW) ⟨h2, W.one_mem⟩
  have hvan : ∀ i, ∀ u : C, (u : F) ∈ N.toSubgroup → (χ i).1 u = 0 := fun i u hu => by
    have h3 : u ∈ ((↑) : C → F) ⁻¹' O := (hN hu).1
    rw [hOC] at h3
    exact Set.mem_iInter.1 h3 i
  choose χ' hχ' using fun i => exists_extension N (χ i) (hvan i)
  have hU : IsOpen ((C ⊔ N.toSubgroup : Subgroup F) : Set F) :=
    Subgroup.isOpen_mono (le_sup_right : N.toSubgroup ≤ _) N.isOpen'
  have hcU : ∀ i, (c i : F) ∈ C ⊔ N.toSubgroup := fun i => Subgroup.mem_sup_left (c i).2
  obtain ⟨k, -, ⟨y, hy⟩, -⟩ := card_basis_of_isOpen hx hU
  obtain ⟨s, z, hz, hzc⟩ := exists_basis_of_dual hy (c := fun i => ⟨c i, hcU i⟩) (χ := χ')
    fun i j => (hχ' i (c j) (hcU j)).trans (hχ i j)
  exact ⟨s, ⟨_, hU, sup_le hCW fun u hu => (hN hu).2, z, hz,
    fun i => congrArg Subtype.val (hzc i)⟩⟩

/-- A finitely generated pro-`p` group is generated by a family with dual homomorphisms to `ℤ/p`,
whose size is at most that of any given generating family. -/
theorem exists_dual_generators (hF : ProP p F) {n : ℕ} {y : Fin n → F} (hy : Generates y) :
    ∃ r ≤ n, ∃ (c : Fin r → F) (χ : Fin r → CHom F (ZMod p)), Generates c ∧
      ∀ i j, (χ i).1 (c j) = if i = j then 1 else 0 := by
  let ev : CHom F (ZMod p) →ₗ[ZMod p] (Fin n → ZMod p) :=
    { toFun := fun f i => f.1 (y i), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hev : Function.Injective ev := fun f g h => by
    have h1 := hy.hom_ext (φ := CHom.toHom f) (ψ := CHom.toHom g) fun i =>
      congrArg Multiplicative.ofAdd (congrFun h i)
    exact CHom.ext fun u => congrArg Multiplicative.toAdd (DFunLike.congr_fun h1 u)
  have hfin : Module.Finite (ZMod p) (CHom F (ZMod p)) := Module.Finite.of_injective ev hev
  have hr : Module.finrank (ZMod p) (CHom F (ZMod p)) ≤ n := by
    simpa using LinearMap.finrank_le_finrank_of_injective hev
  let b := Module.finBasis (ZMod p) (CHom F (ZMod p))
  choose c hc using fun j => exists_values b.linearIndependent (fun i => if i = j then 1 else 0)
  refine ⟨_, hr, c, b, fun T hT hcT => ?_, fun i j => hc j i⟩
  refine hF.eq_top_of_chom hT fun f hf => ?_
  have h1 : ∀ j, b.repr f j = 0 := fun j => by
    have h2 := hf _ (hcT j)
    rw [← b.sum_repr f, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply] at h2
    have h3 : ∑ k, b.repr f k * (b k).1 (c j) = 0 := h2
    simpa [hc] using h3
  exact b.repr.injective (Finsupp.ext fun j => by rw [h1, map_zero, Finsupp.zero_apply])

omit hp in
theorem proP_of_isClosed (hF : ProP p F) {C : Subgroup F} (hC : IsClosed (C : Set F)) :
    ProP p C := by
  have := hF.toProfin
  have := Profin.of_isClosed hC
  exact hF.of_injective (incl C) Subtype.val_injective

/-- **Fact 2 (Lubotzky, Theorem 3.2).** Let `C` be a closed subgroup of the free pro-`p` group `F`
of finite rank, generated by `n` elements.  Then `C` is generated by a family `c` of at most `n`
elements that is part of a basis of an open subgroup of `F`. -/
theorem exists_hasPart_of_generates {m : ℕ} {x : Fin (m + 1) → F} (hx : IsFreeProP p x)
    {C W : Subgroup F} (hC : IsClosed (C : Set F)) (hW : IsOpen (W : Set F)) (hCW : C ≤ W) {n : ℕ}
    {y : Fin n → C} (hy : Generates y) :
    ∃ r ≤ n, ∃ c : Fin r → C, Generates c ∧ ∃ s, HasPart p W (fun i => (c i : F)) s := by
  obtain ⟨r, hr, c, χ, hc, hχ⟩ := exists_dual_generators (proP_of_isClosed hx.proP hC) hy
  obtain ⟨s, hs⟩ := hasPart_of_dual hx hW hCW hχ
  exact ⟨r, hr, c, hc, s, hs⟩

/-- The closed subgroup generated by a family. -/
def cl [IsTopologicalGroup F] {ι : Type} (c : ι → F) : Subgroup F :=
  (Subgroup.closure (Set.range c)).topologicalClosure

section Cl

variable [IsTopologicalGroup F] {ι : Type} {c : ι → F}

omit hp in
theorem isClosed_cl : IsClosed (cl c : Set F) := Subgroup.isClosed_topologicalClosure _

omit hp in
theorem mem_cl (i : ι) : c i ∈ cl c :=
  Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨i, rfl⟩)

omit hp in
theorem cl_le {T : Subgroup F} (hT : IsClosed (T : Set F)) (h : ∀ i, c i ∈ T) : cl c ≤ T := by
  refine Subgroup.topologicalClosure_minimal _ ?_ hT
  rw [Subgroup.closure_le]
  rintro _ ⟨i, rfl⟩
  exact h i

omit hp in
theorem generates_cl : Generates (fun i => (⟨c i, mem_cl i⟩ : cl c)) := by
  intro T hT h
  have h1 : IsClosed ((T.map (cl c).subtype : Subgroup F) : Set F) := by
    rw [Subgroup.coe_map]
    exact (isClosed_cl (c := c)).isClosedEmbedding_subtypeVal.isClosedMap _ hT
  rw [eq_top_iff]
  rintro ⟨u, hu⟩ -
  obtain ⟨v, hv, rfl⟩ := cl_le h1 (fun i => ⟨_, h i, rfl⟩) hu
  exact hv

omit hp in
theorem cl_eq_of_generates {C : Subgroup F} (hC : IsClosed (C : Set F)) {c : ι → C}
    (hc : Generates c) : cl (fun i => (c i : F)) = C := by
  refine le_antisymm (cl_le hC fun i => (c i).2) fun u hu => ?_
  have h1 := hc ((cl fun i => (c i : F)).comap C.subtype)
    (isClosed_cl.preimage continuous_subtype_val) fun i => mem_cl (c := fun i => (c i : F)) i
  exact (h1 ▸ Subgroup.mem_top _ : (⟨u, hu⟩ : C) ∈ (cl fun i => (c i : F)).comap C.subtype)

end Cl

/-- A finite basis of a closed subgroup of `F` is part of a basis of an open subgroup of `F`. -/
theorem hasPart_of_basis {m : ℕ} {x : Fin (m + 1) → F} (hx : IsFreeProP p x) {C : Subgroup F}
    {ι : Type} [Finite ι] {c : ι → C} (hc : IsFreeProP p c) :
    ∃ s, HasPart p ⊤ (fun i => (c i : F)) s := by
  classical
  exact hasPart_of_dual hx isOpen_univ le_top (χ := fun i => hc.coord.symm (Pi.single i 1))
    fun i j => by rw [hc.coord_symm_apply, Pi.single_apply]; simp only [eq_comm]

/-- A nontrivial element is part of a basis of an open subgroup, inside any given open subgroup that
contains it. -/
theorem hasPart_singleton {m : ℕ} {x : Fin (m + 1) → F} (hx : IsFreeProP p x) {W : Subgroup F}
    (hW : IsOpen (W : Set F)) {u : F} (hu : u ≠ 1) (huW : u ∈ W) :
    ∃ s, HasPart p W (fun _ : Fin 1 => u) s := by
  have := hx.proP.toProfin
  let c : Fin 1 → F := fun _ => u
  have hC := proP_of_isClosed hx.proP (isClosed_cl (c := c))
  have hgen := generates_cl (c := c)
  have := hC.toProfin
  obtain ⟨f, hf⟩ : ∃ f : CHom (cl c) (ZMod p), f.1 ⟨u, mem_cl (c := c) 0⟩ ≠ 0 := by
    by_contra h
    push Not at h
    have h1 := hC.eq_top_of_chom (T := ⊥) (by simp) fun f _ => by
      have h2 := hgen.hom_ext (φ := CHom.toHom f) (ψ := CHom.toHom 0) fun i =>
        congrArg Multiplicative.ofAdd (h f)
      exact CHom.ext fun v => congrArg Multiplicative.toAdd (DFunLike.congr_fun h2 v)
    have h2 : (⟨u, mem_cl (c := c) 0⟩ : cl c) ∈ (⊥ : Subgroup (cl c)) := h1 ▸ Subgroup.mem_top _
    exact hu (congrArg Subtype.val (Subgroup.mem_bot.1 h2))
  obtain ⟨s, hs⟩ := hasPart_of_dual hx hW (C := cl c)
    (cl_le (Subgroup.isClosed_of_isOpen _ hW) fun _ => huW)
    (c := fun _ : Fin 1 => ⟨u, mem_cl (c := c) 0⟩)
    (χ := fun _ => (f.1 ⟨u, mem_cl (c := c) 0⟩)⁻¹ • f) (fun i j => by
      rw [ite_eq_left (Subsingleton.elim i j)]
      exact inv_mul_cancel₀ hf)
  exact ⟨s, hs⟩

/-- **Fact 1.** A free pro-`p` group of finite rank is torsion-free. -/
theorem torsion_free {m : ℕ} {x : Fin (m + 1) → F}
    (hx : IsFreeProP p x) {u : F} (hu : u ≠ 1) {n : ℕ} (hn : n ≠ 0) : u ^ n ≠ 1 := by
  obtain ⟨s, U, -, -, z, hz, hzu⟩ :=
    hasPart_singleton hx (W := ⊤) isOpen_univ hu (Subgroup.mem_top u)
  intro h
  refine basis_pow_ne_one hz (Sum.inl 0) hn (Subtype.ext ?_)
  change (z (Sum.inl 0) : F) ^ n = 1
  rw [hzu, h]

omit hp in
/-- A closed subgroup that is generated by a part of a basis is free pro-`p` on this part. -/
theorem HasPart.isFreeProP {W C : Subgroup F} (hF : ProP p F) (hC : IsClosed (C : Set F)) {ι : Type}
    {c : ι → C} (hc : Generates c) {s : ℕ} (h : HasPart p W (fun i => (c i : F)) s) :
    IsFreeProP p c := by
  have := hF.toProfin
  obtain ⟨U, hU, -, z, hz, hzc⟩ := h
  have hCU : C ≤ U := by
    rw [← cl_eq_of_generates hC hc]
    exact cl_le (Subgroup.isClosed_of_isOpen _ hU) fun i => by
      have h1 := (z (Sum.inl i)).2
      rwa [hzc i] at h1
  refine ⟨proP_of_isClosed hF hC, fun H _ _ hH f => ?_⟩
  have := hH.toProfin
  obtain ⟨φ, hφ, -⟩ := hz.lift H hH (Sum.elim f 1)
  refine ⟨φ.comp ⟨Subgroup.inclusion hCU, continuous_inclusion hCU⟩, fun i => ?_, fun ψ hψ => ?_⟩
  · have h1 : Subgroup.inclusion hCU (c i) = z (Sum.inl i) := Subtype.ext (hzc i).symm
    exact (congrArg φ h1).trans (hφ (Sum.inl i))
  · refine hc.hom_ext fun i => (hψ i).trans ?_
    have h1 : Subgroup.inclusion hCU (c i) = z (Sum.inl i) := Subtype.ext (hzc i).symm
    exact ((congrArg φ h1).trans (hφ (Sum.inl i))).symm

/-- **Fact 2, infinite index.** The closed subgroup generated by a part of a basis of an open
subgroup has infinite index if and only if there are other basis elements. -/
theorem HasPart.index_eq_zero_iff [Profin F] {W : Subgroup F} {ι : Type} {c : ι → F} {s : ℕ}
    (h : HasPart p W c s) : (cl c).index = 0 ↔ s ≠ 0 := by
  classical
  obtain ⟨U, hU, -, z, hz, hzc⟩ := h
  constructor
  · rintro h rfl
    have h1 : U ≤ cl c := by
      have h2 := hz.generates ((cl c).comap U.subtype)
        (isClosed_cl.preimage continuous_subtype_val) (by
          rintro (i | k)
          · change (z (Sum.inl i) : F) ∈ cl c
            rw [hzc]; exact mem_cl i
          · exact k.elim0)
      intro u hu
      exact (h2 ▸ Subgroup.mem_top _ : (⟨u, hu⟩ : U) ∈ (cl c).comap U.subtype)
    exact index_ne_zero_of_isOpen (Subgroup.isOpen_mono h1 hU) h
  · intro hs
    by_contra h
    let k : Fin s := ⟨0, Nat.pos_of_ne_zero hs⟩
    obtain ⟨n, hn, -, hm⟩ := Subgroup.exists_pow_mem_of_index_ne_zero h (z (Sum.inr k) : F)
    let f : CHom U ℤ_[p] := hz.coord.symm (Pi.single (Sum.inr k) 1)
    let T : Subgroup U := (CHom.toHom f).toMonoidHom.ker
    have hT : IsClosed ((T.map U.subtype : Subgroup F) : Set F) := by
      rw [Subgroup.coe_map]
      refine (Subgroup.isClosed_of_isOpen _ hU).isClosedEmbedding_subtypeVal.isClosedMap _ ?_
      exact (isClosed_singleton (x := (0 : ℤ_[p]))).preimage f.2.1
    have h1 : cl c ≤ T.map U.subtype := cl_le hT fun i => by
      refine ⟨z (Sum.inl i), ?_, hzc i⟩
      change f.1 (z (Sum.inl i)) = 0
      simp [f, hz.coord_symm_apply]
    obtain ⟨v, hv, h2⟩ := h1 hm
    have h3 : v = z (Sum.inr k) ^ n := Subtype.ext h2
    have h4 : f.1 v = 0 := hv
    rw [h3, CHom.map_pow, hz.coord_symm_apply, Pi.single_eq_same, mul_one] at h4
    exact hn.ne' (Nat.cast_eq_zero.1 h4)

/-- An element that commutes with an open subgroup is trivial, if the rank is at least 2. -/
theorem eq_one_of_commute {m : ℕ} (hm : m ≠ 0) {x : Fin (m + 1) → F} (hx : IsFreeProP p x)
    {U : Subgroup F} (hU : IsOpen (U : Set F)) {u : F} (h : ∀ v ∈ U, u * v = v * u) : u = 1 := by
  have := hx.proP.toProfin
  by_contra hu
  obtain ⟨s, hs⟩ := hasPart_singleton hx (W := ⊤) isOpen_univ hu (Subgroup.mem_top u)
  obtain ⟨k, hk⟩ := hs.card_eq hx
  have hs0 : s ≠ 0 := by
    rintro rfl
    have : p ^ k * m ≠ 0 := mul_ne_zero (pow_ne_zero _ hp.1.ne_zero) hm
    rw [Nat.card_fin] at hk
    omega
  obtain ⟨V, hV, -, z, hz, hzu⟩ := hs
  let e : Option (Fin s) ≃ Fin 1 ⊕ Fin s :=
    { toFun := fun o => o.elim (Sum.inl 0) Sum.inr
      invFun := Sum.elim (fun _ => none) some
      left_inv := by rintro (_ | i) <;> rfl
      right_inv := by
        rintro (i | i)
        · exact congrArg Sum.inl (Subsingleton.elim _ _)
        · rfl }
  obtain ⟨W, -, -, -, w, hw, -, hw1⟩ := schreier_step hV (hz.reindex e)
  let i : Fin s := ⟨0, Nat.pos_of_ne_zero hs0⟩
  obtain ⟨n, hn, -, hm⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (index_ne_zero_of_isOpen hU)
    (z (Sum.inr i) : F)
  have h0 : (w (some (i, 0)) : F) = z (Sum.inr i) := by rw [hw1]; simp [e]
  have h1 : (w (some (i, 1)) : F) = u * z (Sum.inr i) * u⁻¹ := by
    have : (1 : ZMod p).val = 1 := ZMod.val_one'' hp.1.one_lt.ne'
    rw [hw1, this, pow_one]
    change (z (Sum.inl 0) : F) * z (Sum.inr i) * (z (Sum.inl 0) : F)⁻¹ = _
    rw [hzu]
  have h2 : w (some (i, 0)) ^ n = w (some (i, 1)) ^ n := by
    refine Subtype.ext ?_
    change (w (some (i, 0)) : F) ^ n = (w (some (i, 1)) : F) ^ n
    rw [h0, h1, conj_pow, h _ hm, mul_inv_cancel_right]
  have h3 := eq_of_basis_pow_eq hw hn.ne' h2
  exact zero_ne_one (congrArg Prod.snd (Option.some_injective _ h3))

end FreeProPCommensuratorRank
