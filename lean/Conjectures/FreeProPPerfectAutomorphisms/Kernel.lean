import Conjectures.FreeProPPerfectAutomorphisms.Extension
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.RingTheory.IntegralDomain

/-!
# The subgroup `SComm(F)`

We show, for a free pro-`p` group `F` of finite rank at least 2 and an open subgroup `U`:

* the class of an automorphism of `U` lies in `SComm(F)` if its determinant is 1 modulo `p`
  (`toComm_mem_of_eq_one`), and also if it is `-1` modulo `p` when `p` is odd and the rank
  of `F` is even (`toComm_mem_of_eq_neg_one`);
* every element of `Comm(F)` is the product of an element of `SComm(F)` and the class of an
  automorphism of an open subgroup (`exists_mul_toComm`).
-/

namespace FreeProPPerfectAutomorphisms

open Polynomial

variable {p : ℕ} [hp : Fact p.Prime]
variable {U V F : Type} [Group U] [TopologicalSpace U] [Group V] [TopologicalSpace V]
  [Group F] [TopologicalSpace F]

/-- The determinant modulo `p` is the reduction of the determinant over `ℤ_p`. -/
theorem detHom_zmod {κ : Type} [Finite κ] {x : κ → U} (hx : IsFreeProP p x) (α : U ≃ₜ* U) :
    detHom U (ZMod p) α = residue (detHom U ℤ_[p] α) := by
  classical
  have := Fintype.ofFinite κ
  refine Units.ext ?_
  change _ = PadicInt.toZMod (detHom U ℤ_[p] α : ℤ_[p])
  rw [hx.detHom_eq_matrix, hx.detHom_eq_matrix, RingHom.map_det]
  congr 1
  ext i j
  let f := hx.coord.symm (Pi.single j (1 : ℤ_[p]))
  let g : CHom U (ZMod p) := ⟨fun u => PadicInt.toZMod (f.1 u), continuous_toZMod.comp f.2.1,
    fun u v => (congrArg _ (CHom.map_mul f u v)).trans (map_add _ _ _)⟩
  have : hx.coord.symm (Pi.single j (1 : ZMod p)) = g := hx.chom_ext fun l => by
    rw [hx.coord_symm_apply]
    change _ = PadicInt.toZMod (f.1 (x l))
    rw [hx.coord_symm_apply]
    by_cases h : l = j
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  change (hx.coord.symm (Pi.single j (1 : ZMod p))).1 (α (x i)) = PadicInt.toZMod (f.1 (α (x i)))
  rw [this]

/-- A `p`-adic unit that is 1 modulo `p` has a `(p-1)`-st root that is 1 modulo `p`. -/
theorem exists_root {a : ℤ_[p]ˣ} (ha : residue a = 1) :
    ∃ l : ℤ_[p]ˣ, l ^ (p - 1) = a ∧ residue l = 1 := by
  have hlt : ∀ z : ℤ_[p], ‖z‖ < 1 ↔ PadicInt.toZMod z = 0 := fun z => by
    rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
      Ideal.mem_span_singleton, PadicInt.norm_lt_one_iff_dvd]
  have ha' : PadicInt.toZMod (a : ℤ_[p]) = 1 := congrArg Units.val ha
  let P : ℤ_[p][X] := X ^ (p - 1) - C (a : ℤ_[p])
  have hP : ∀ z, P.eval z = z ^ (p - 1) - a := fun z => by simp [P]
  have hd : P.derivative.eval 1 = (p : ℤ_[p]) - 1 := by
    rw [derivative_sub, derivative_X_pow, derivative_C]
    simp [Nat.cast_sub hp.1.one_le]
  have hnd : ‖P.derivative.eval 1‖ = 1 := by
    rw [hd]
    refine le_antisymm (PadicInt.norm_le_one _) (not_lt.1 fun h => ?_)
    rw [hlt, map_sub, map_natCast, ZMod.natCast_self, map_one, zero_sub, neg_eq_zero] at h
    exact one_ne_zero h
  obtain ⟨z, hz, hz1, -⟩ := hensels_lemma (F := P) (a := (1 : ℤ_[p])) (by
    change ‖P.eval 1‖ < ‖P.derivative.eval 1‖ ^ 2
    rw [hnd, hP, one_pow, one_pow, hlt, map_sub, map_one, ha', sub_self])
  change P.eval z = 0 at hz
  change ‖z - 1‖ < ‖P.derivative.eval 1‖ at hz1
  rw [hnd, hlt, map_sub, map_one, sub_eq_zero] at hz1
  rw [hP, sub_eq_zero] at hz
  have hu : IsUnit z := by
    refine isUnit_of_mul_isUnit_left (y := z ^ (p - 1)) ?_ |>.elim fun u hu => ⟨u, hu⟩
    rw [hz]
    by_contra h
    have h1 : z * a ∈ RingHom.ker (PadicInt.toZMod : ℤ_[p] →+* ZMod p) := by
      rw [PadicInt.ker_toZMod]; exact h
    rw [RingHom.mem_ker, map_mul, hz1, ha', one_mul] at h1
    exact one_ne_zero h1
  exact ⟨hu.unit, Units.ext hz, Units.ext hz1⟩

/-- Left multiplication by units, as a homomorphism to the permutations of `ℤ/p`. -/
def mulLeftHom (p : ℕ) : (ZMod p)ˣ →* Equiv.Perm (ZMod p) where
  toFun a := Units.mulLeft a
  map_one' := by ext; simp
  map_mul' a b := by ext; simp [mul_assoc]

/-- Multiplication by a generator of `(ℤ/p)ˣ` is an odd permutation of `ℤ/p`. -/
theorem exists_mulSign_eq_neg_one (hp2 : p ≠ 2) : ∃ a : (ZMod p)ˣ, mulSign a = -1 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hp3 : 2 < p := lt_of_le_of_ne hp.1.two_le (Ne.symm hp2)
  have hg1 : g ≠ 1 := by
    rintro rfl
    have h1 : ∀ a : (ZMod p)ˣ, a = 1 := fun a => by simpa using hg a
    have h2 : Fintype.card (ZMod p)ˣ = 1 := Fintype.card_eq_one_iff.2 ⟨1, h1⟩
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hp.1] at h2
    omega
  refine ⟨g, ?_⟩
  let σ : Equiv.Perm (ZMod p) := Units.mulLeft g
  have hσ : ∀ y, σ y = g * y := fun _ => rfl
  have hsup : ∀ y, σ y ≠ y ↔ y ≠ 0 := fun y => by
    rw [hσ]
    refine not_congr ⟨fun h => ?_, fun h => by rw [h, mul_zero]⟩
    by_contra hy
    exact hg1 (Units.ext (mul_right_cancel₀ hy (h.trans (one_mul y).symm)))
  have hcyc : σ.IsCycle := by
    refine ⟨1, (hsup 1).2 one_ne_zero, fun y hy => ?_⟩
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 (hg (Units.mk0 y ((hsup y).1 hy)))
    refine ⟨n, ?_⟩
    have h1 : σ ^ n = mulLeftHom p (g ^ n) := (map_zpow (mulLeftHom p) g n).symm
    rw [h1]
    change ((g ^ n : (ZMod p)ˣ) : ZMod p) * 1 = y
    rw [hn, mul_one]; rfl
  have hcard : σ.support.card = p - 1 := by
    have : σ.support = Finset.univ.erase 0 := by
      ext y
      rw [Equiv.Perm.mem_support, hsup]
      simp
    rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  change Equiv.Perm.sign σ = -1
  rw [hcyc.sign, hcard]
  have : Even (p - 1) := hp.1.even_sub_one hp2
  rw [this.neg_one_pow]

/-! ### Automorphisms whose class lies in `SComm(F)` -/

section Aut

/-- The classes of the automorphisms of `U` with determinant `a` lie in `SComm(F)`. -/
def Small (hU : IsOpen ((U' : Subgroup F) : Set F)) (a : ℤ_[p]ˣ) : Prop :=
  ∀ α : U' ≃ₜ* U', detHom U' ℤ_[p] α = a → toComm hU α ∈ SComm F p

variable {U V : Subgroup F}

theorem small_of_exists (hU : IsOpen (U : Set F)) {α : U ≃ₜ* U} (h : toComm hU α ∈ SComm F p) :
    Small (p := p) hU (detHom U ℤ_[p] α) := fun β hβ => by
  have h1 : β * α⁻¹ ∈ SAut U p := by
    rw [mem_SAut, map_mul, map_inv, hβ, mul_inv_cancel]
  have h2 := mul_mem (toComm_mem_SComm hU h1) h
  rwa [← map_mul, inv_mul_cancel_right] at h2

theorem Small.mul {hU : IsOpen (U : Set F)} {a b : ℤ_[p]ˣ} (ha : Small hU a) (hb : Small hU b)
    (hex : ∃ β : U ≃ₜ* U, detHom U ℤ_[p] β = b) : Small hU (a * b) := fun α hα => by
  obtain ⟨β, hβ⟩ := hex
  have h1 := mul_mem (ha (α * β⁻¹) (by rw [map_mul, map_inv, hα, hβ, mul_inv_cancel_right]))
    (hb β hβ)
  rwa [← map_mul, inv_mul_cancel_right] at h1

omit hp in
theorem toComm_restr [Fact p.Prime] (hVU : V ≤ U) (hU : IsOpen (U : Set F)) (hV : IsOpen (V : Set F))
    {α : U ≃ₜ* U} {β : V ≃ₜ* V} (h : IsRestr (inclLe hVU) (inclLe hVU) α β) :
    toComm hV β = toComm hU α :=
  Quotient.sound (LocalIso.equiv_of_rel fun u _ ⟨h1, h2⟩ =>
    ⟨hVU h1, (congrArg Subtype.val (h ⟨u, h1⟩)).symm.trans h2⟩)

/-- Every unit is the determinant of an automorphism. -/
theorem exists_detHom_eq {W : Type} [Group W] [TopologicalSpace W] {n : ℕ} {z : Fin (n + 1) → W}
    (hz : IsFreeProP p z) (a : ℤ_[p]ˣ) : ∃ β : W ≃ₜ* W, detHom W ℤ_[p] β = a := by
  obtain ⟨β, h1, h2⟩ := hz.exists_scale 0 a
  exact ⟨β, Units.ext (hz.detHom_scale h1 h2)⟩

/-- The sign `±1` as a `p`-adic unit. -/
noncomputable def signPadic (p : ℕ) [Fact p.Prime] : ℤˣ →* ℤ_[p]ˣ := Units.map (Int.castRingHom ℤ_[p])

variable {n : ℕ} {y : Option (Fin (n + 1)) → U}

theorem small_pow (hVU : V ≤ U) (hU : IsOpen (U : Set F)) (hV : IsOpen (V : Set F))
    (hi : IsIndexP p (inclLe hVU)) (hy : IsFreeProP p y)
    (hyV : ∀ i, y (some i) ∈ (inclLe hVU).toMonoidHom.range) (l : ℤ_[p]ˣ) :
    Small hV (l ^ (p - 1) * signPadic p (mulSign (residue l) ^ (n + 1))) := by
  obtain ⟨α, hα1, hα2⟩ := hy.exists_scale none l
  have := hy.proP.toProfin
  obtain ⟨β, hβ1, hβ2⟩ := hy.exists_scale (some 0) l
  have hα2' : ∀ i, α (y (some i)) = y (some i) := fun i => hα2 _ (by simp)
  obtain ⟨α', hα'⟩ := exists_isRestr_of_basis hi hi hy hyV α fun i => by rw [hα2']; exact hyV i
  obtain ⟨β', hβ'⟩ := exists_isRestr_of_basis hi hi hy hyV β fun i => by
    by_cases h : i = 0
    · rw [h, hβ1]
      exact ppow_mem hy.proP (Subgroup.isClosed_of_isOpen _ hi.emb.isOpen_range) (hyV 0) _
    · rw [hβ2 _ fun h1 => h (Option.some_injective _ h1)]; exact hyV i
  have hdα : detHom U ℤ_[p] α = l := Units.ext (hy.detHom_scale hα1 hα2)
  have hdβ : detHom U ℤ_[p] β = l := Units.ext (hy.detHom_scale hβ1 hβ2)
  have hdα' : detHom V ℤ_[p] α' = l * signPadic p (mulSign (residue l) ^ (n + 1)) :=
    Units.ext (by
      rw [detHom_restr_scale_none hy hi hyV hα' hα1 hα2', Fintype.card_fin]
      rfl)
  have hdβ' : detHom V ℤ_[p] β' = l ^ p :=
    Units.ext (detHom_restr_scale_some hy hi hyV hβ' hβ1 hβ2)
  have hmem : toComm hV (β' * α'⁻¹) ∈ SComm F p := by
    rw [map_mul, map_inv, toComm_restr (p := p) hVU hU hV hα', toComm_restr (p := p) hVU hU hV hβ',
      ← map_inv, ← map_mul]
    refine toComm_mem_SComm hU ?_
    rw [mem_SAut, map_mul, map_inv, hdα, hdβ, mul_inv_cancel]
  have h := small_of_exists hV hmem
  rw [map_mul, map_inv, hdα', hdβ', mul_inv, ← mul_assoc, ← map_inv] at h
  convert h using 2
  · rw [eq_mul_inv_iff_mul_eq, ← pow_succ, Nat.sub_add_cancel hp.1.one_le]
  · rw [Int.units_inv_eq_self]

theorem small_of_pow (hVU : V ≤ U) (hU : IsOpen (U : Set F)) (hV : IsOpen (V : Set F))
    (hi : IsIndexP p (inclLe hVU)) (hy : IsFreeProP p y)
    (hyV : ∀ i, y (some i) ∈ (inclLe hVU).toMonoidHom.range) {a : ℤ_[p]ˣ} (h : Small hV (a ^ p)) :
    Small hU a := by
  have := hy.proP.toProfin
  obtain ⟨β, hβ1, hβ2⟩ := hy.exists_scale (some 0) a
  obtain ⟨β', hβ'⟩ := exists_isRestr_of_basis hi hi hy hyV β fun i => by
    by_cases h : i = 0
    · rw [h, hβ1]
      exact ppow_mem hy.proP (Subgroup.isClosed_of_isOpen _ hi.emb.isOpen_range) (hyV 0) _
    · rw [hβ2 _ fun h1 => h (Option.some_injective _ h1)]; exact hyV i
  have h1 := h β' (Units.ext (detHom_restr_scale_some hy hi hyV hβ' hβ1 hβ2))
  rw [toComm_restr (p := p) hVU hU hV hβ'] at h1
  have h2 := small_of_exists hU h1
  rwa [show detHom U ℤ_[p] β = a from Units.ext (hy.detHom_scale hβ1 hβ2)] at h2

/-- An open subgroup of rank at least 2 has a subgroup of index `p` with an adapted basis. -/
theorem exists_sub {n : ℕ} {z : Fin (n + 2) → U} (hz : IsFreeProP p z) (hU : IsOpen (U : Set F)) :
    ∃ (V : Subgroup F) (hVU : V ≤ U) (_ : IsOpen (V : Set F)) (_ : IsIndexP p (inclLe hVU))
      (y : Option (Fin (n + 1)) → U), IsFreeProP p y ∧
      ∀ i, y (some i) ∈ (inclLe hVU).toMonoidHom.range := by
  have hUP := hz.proP
  have := hUP.toProfin
  have hbot : (⊥ : Subgroup U) ≠ ⊤ := fun h => by
    have h1 : z 0 ∈ (⊥ : Subgroup U) := h ▸ Subgroup.mem_top _
    have h2 : (hz.coord.symm fun _ => (1 : ZMod p)).1 (z 0) = 1 := hz.coord_symm_apply _ _
    rw [Subgroup.mem_bot.1 h1, CHom.map_one] at h2
    exact zero_ne_one h2
  obtain ⟨M, -, hMo, hM⟩ := hUP.exists_index (T := ⊥) (by simp) hbot
  have hrel : (M.map U.subtype).relIndex U = p := by
    change ((M.map U.subtype).subgroupOf U).index = p
    rw [Subgroup.subgroupOf, Subgroup.comap_map_eq_self_of_injective U.subtype_injective, hM]
  have hV := hU.isOpenEmbedding_subtypeVal.isOpenMap _ hMo
  have hi := isIndexP_inclLe (Subgroup.map_subtype_le M) hV hrel
  obtain ⟨y, hy, hyV⟩ := exists_adapted (hz.reindex (finSuccEquiv (n + 1)).symm) hi
  exact ⟨M.map U.subtype, Subgroup.map_subtype_le M, hV, hi, y, hy, hyV⟩

theorem small_of_residue_eq_one {n : ℕ} {z : Fin (n + 2) → U} (hz : IsFreeProP p z)
    (hU : IsOpen (U : Set F)) {a : ℤ_[p]ˣ} (ha : residue a = 1) : Small hU a := by
  obtain ⟨V, hVU, hV, hi, y, hy, hyV⟩ := exists_sub hz hU
  refine small_of_pow hVU hU hV hi hy hyV ?_
  obtain ⟨l, hl, hl1⟩ := exists_root (a := a ^ p) (by rw [map_pow, ha, one_pow])
  have h := small_pow hVU hU hV hi hy hyV l
  rwa [hl, hl1, map_one, one_pow, map_one, mul_one] at h

theorem small_of_residue_eq_neg_one (hp2 : p ≠ 2) {n : ℕ} (hn : Even (n + 2)) {z : Fin (n + 2) → U}
    (hz : IsFreeProP p z) (hU : IsOpen (U : Set F)) {a : ℤ_[p]ˣ} (ha : residue a = -1) :
    Small hU a := by
  obtain ⟨V, hVU, hV, hi, y, hy, hyV⟩ := exists_sub hz hU
  refine small_of_pow hVU hU hV hi hy hyV ?_
  obtain ⟨b, hb⟩ := exists_mulSign_eq_neg_one hp2
  obtain ⟨l, rfl⟩ := residue_surjective b
  have hn' : Odd (n + 1) := by
    rcases Nat.even_or_odd (n + 1) with h | h
    · exact absurd hn (Nat.not_even_iff_odd.2 h.add_one)
    · exact h
  have h := small_pow hVU hU hV hi hy hyV l
  rw [hb, hn'.neg_one_pow] at h
  set c := l ^ (p - 1) * signPadic p (-1) with hc
  have hrc : residue c = -1 := by
    have h1 : residue (signPadic p (-1)) = -1 := Units.ext (by
      change PadicInt.toZMod (((-1 : ℤ) : ℤ_[p])) = _
      simp)
    rw [hc, map_mul, map_pow, h1, ZMod.units_pow_card_sub_one_eq_one, one_mul]
  obtain ⟨w, hw⟩ := exists_basis_of_isOpenEmbedding _ hz hi.emb rfl
  have hVs : ∀ {b : ℤ_[p]ˣ}, residue b = 1 → Small hV b := by
    intro b hb
    obtain ⟨l, hl, hl1⟩ := exists_root hb
    have h := small_pow hVU hU hV hi hy hyV l
    rwa [hl, hl1, map_one, one_pow, map_one, mul_one] at h
  have h2 := (hVs (b := a ^ p * c⁻¹) (by
    rw [map_mul, map_inv, map_pow, ha, hrc, (hp.1.odd_of_ne_two hp2).neg_one_pow,
      mul_inv_cancel])).mul h (exists_detHom_eq hw c)
  rwa [inv_mul_cancel_right] at h2

end Aut

/-! ### Isomorphisms between subgroups of the same index -/

/-- The index of an open subgroup of a pro-`p` group divides a power of `p`. -/
theorem ProP.index_dvd (hF : ProP p F) {U : Subgroup F} (hU : IsOpen (U : Set F)) :
    ∃ k, U.index ∣ p ^ k := by
  have := hF.toProfin
  obtain ⟨N, hN⟩ := exists_openNormal_le hU (one_mem U)
  have := N.toSubgroup.quotient_finite_of_isOpen N.isOpen'
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.1 (hF.isPGroup N)
  exact ⟨k, hk ▸ Subgroup.index_dvd_of_le hN⟩

theorem ProP.index_ne_zero (hF : ProP p F) {U : Subgroup F} (hU : IsOpen (U : Set F)) :
    U.index ≠ 0 := by
  obtain ⟨k, hk⟩ := hF.index_dvd hU
  exact fun h => pow_ne_zero k hp.1.ne_zero (Nat.eq_zero_of_zero_dvd (h ▸ hk))

section Rank

variable {m : ℕ} {x : Fin (m + 2) → F}

theorem exists_basis_index (hx : IsFreeProP p x) {U : Subgroup F} (hU : IsOpen (U : Set F)) :
    ∃ z : Fin (U.index * (m + 1) + 1) → U, IsFreeProP p z :=
  exists_basis_of_isOpenEmbedding _ hx (j := incl U) hU.isOpenEmbedding_subtypeVal (by
    congr 1; exact U.range_subtype)

/-- Isomorphic open subgroups have the same index. -/
theorem index_eq_of_iso (hx : IsFreeProP p x) {A B : Subgroup F} (hA : IsOpen (A : Set F))
    (hB : IsOpen (B : Set F)) (e : A ≃ₜ* B) : A.index = B.index := by
  obtain ⟨z, hz⟩ := exists_basis_index hx hA
  obtain ⟨w, hw⟩ := exists_basis_index hx hB
  have h := rank_unique (hz.map e) hw
  exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos m) (Nat.succ_injective h)

/-- Open subgroups have rank at least 2, and even rank if `p` is odd and the rank of `F` is even. -/
theorem exists_basis_two (hx : IsFreeProP p x) {U : Subgroup F} (hU : IsOpen (U : Set F)) :
    ∃ n, ∃ z : Fin (n + 2) → U, IsFreeProP p z ∧ (p ≠ 2 → Even (m + 2) → Even (n + 2)) := by
  obtain ⟨z, hz⟩ := exists_basis_index hx hU
  obtain ⟨n, hn⟩ : ∃ n, U.index * (m + 1) = n + 1 :=
    Nat.exists_eq_succ_of_ne_zero (mul_ne_zero (hx.proP.index_ne_zero hU) (Nat.succ_ne_zero m))
  revert z
  rw [hn]
  refine fun z hz => ⟨n, z, hz, fun hp2 hm => ?_⟩
  obtain ⟨k, hk⟩ := hx.proP.index_dvd hU
  have h1 : Odd U.index := ((hp.1.odd_of_ne_two hp2).pow).of_dvd_nat hk
  have h2 : Odd (m + 1) := by
    rcases Nat.even_or_odd (m + 1) with h | h
    · exact absurd hm (Nat.not_even_iff_odd.2 h.add_one)
    · exact h
  have h3 := h1.mul h2
  rw [hn] at h3
  exact h3.add_one

end Rank

/-- `A` and `A'` are isomorphic by an element of `SComm(F)`. -/
def Conj (p : ℕ) [Fact p.Prime] (A A' : Subgroup F) : Prop :=
  ∃ φ : LocalIso F, φ.src = A ∧ φ.tgt = A' ∧ commOf φ ∈ SComm F p

theorem Conj.refl {A : Subgroup F} (hA : IsOpen (A : Set F)) : Conj p A A :=
  ⟨LocalIso.ofAut hA 1, rfl, rfl, by
    have h : commOf (LocalIso.ofAut hA 1) = toComm hA 1 := rfl
    rw [h, map_one]; exact one_mem _⟩

theorem Conj.trans {A B C : Subgroup F} (h : Conj p A B) (h' : Conj p B C) : Conj p A C := by
  obtain ⟨⟨A', B', hA, hB, e⟩, rfl, rfl, h1⟩ := h
  obtain ⟨⟨B'', C', hB', hC, e'⟩, h2, rfl, h3⟩ := h'
  change B'' = B' at h2
  subst h2
  refine ⟨⟨A', C', hA, hC, e.trans e'⟩, rfl, rfl, ?_⟩
  have h4 : commOf (⟨A', C', hA, hC, e.trans e'⟩ : LocalIso F) =
      commOf ⟨B'', C', hB', hC, e'⟩ * commOf ⟨A', B'', hA, hB, e⟩ := by
    rw [commOf_mul]
    refine commOf_eq ?_
    rintro u _ ⟨h, h'⟩
    exact LocalIso.comp_rel.2 ⟨e ⟨u, h⟩, ⟨h, rfl⟩, (e ⟨u, h⟩).2, h'⟩
  rw [h4]
  exact mul_mem h3 h1

/-- Two open subgroups of the same index are isomorphic by an element of `SComm(F)`. -/
theorem conj_of_index_eq {m : ℕ} {x : Fin (m + 2) → F} (hx : IsFreeProP p x) (N : ℕ) :
    ∀ {U A A' : Subgroup F}, IsOpen (U : Set F) → IsOpen (A : Set F) → IsOpen (A' : Set F) →
      A ≤ U → A' ≤ U → A.index = A'.index → A'.relIndex U = N → Conj p A A' := by
  have hF := hx.proP
  have := hF.toProfin
  have heq : ∀ {U A A' : Subgroup F}, IsOpen (U : Set F) → A ≤ U → A' ≤ U → A.index = A'.index →
      A = U → A' = U := by
    rintro U A A' hU - hA' h rfl
    have h1 := Subgroup.relIndex_mul_index hA'
    rw [← h] at h1
    have h2 : A'.relIndex A = 1 := Nat.eq_of_mul_eq_mul_right
      (Nat.pos_of_ne_zero (hF.index_ne_zero hU)) (h1.trans (one_mul _).symm)
    exact le_antisymm hA' (Subgroup.relIndex_eq_one.1 h2)
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro U A A' hU hA hA' hAU hAU' hind hN
  by_cases hAe : A = U
  · rw [heq hU hAU hAU' hind hAe, hAe]
    exact Conj.refl hU
  have hAe' : A' ≠ U := fun h => hAe (heq hU hAU' hAU hind.symm h)
  obtain ⟨M, hAM, hMU, hM, hMi⟩ := exists_between hF hU hA (lt_of_le_of_ne hAU hAe)
  obtain ⟨M', hAM', hMU', hM', hMi'⟩ := exists_between hF hU hA' (lt_of_le_of_ne hAU' hAe')
  have hi := isIndexP_inclLe hMU hM hMi
  have hi' := isIndexP_inclLe hMU' hM' hMi'
  obtain ⟨n, z, hz, -⟩ := exists_basis_two hx hU
  obtain ⟨y, hy, hyM⟩ := exists_adapted (hz.reindex (finSuccEquiv (n + 1)).symm) hi
  obtain ⟨y', hy', hyM'⟩ := exists_adapted (hz.reindex (finSuccEquiv (n + 1)).symm) hi'
  -- an automorphism of `U` with determinant 1 that maps `M` to `M'`
  obtain ⟨σ₀, hσ₀⟩ := hy.exists_aut_of_basis hy'
  obtain ⟨β, hβ1, hβ2⟩ := hy'.exists_scale (some 0) (detHom U ℤ_[p] σ₀)⁻¹
  have hσ : β * σ₀ ∈ SAut U p := by
    rw [mem_SAut, map_mul, show detHom U ℤ_[p] β = _ from Units.ext (hy'.detHom_scale hβ1 hβ2),
      inv_mul_cancel]
  have := hy.proP.toProfin
  obtain ⟨γ, hγ⟩ := exists_isRestr_of_basis hi hi' hy hyM (β * σ₀) fun i => by
    rw [aut_mul_apply, hσ₀]
    by_cases h : i = 0
    · rw [h, hβ1]
      exact ppow_mem hy'.proP (Subgroup.isClosed_of_isOpen _ hi'.emb.isOpen_range) (hyM' 0) _
    · rw [hβ2 _ fun h1 => h (Option.some_injective _ h1)]; exact hyM' i
  -- the image of `A`
  let φ := LocalIso.comp (LocalIso.ofAut hU (β * σ₀)) (LocalIso.ofAut hA 1)
  have hsrc : φ.src = A := by
    ext u
    constructor
    · intro hu
      obtain ⟨v, hv⟩ := φ.exists_rel hu
      obtain ⟨w, h1, h2⟩ := LocalIso.comp_rel.1 hv
      exact ((LocalIso.ofAut_one_rel hA).1 h1).1
    · intro hu
      have : φ.Rel u ((β * σ₀) ⟨u, hAU hu⟩) :=
        LocalIso.comp_rel.2 ⟨u, (LocalIso.ofAut_one_rel hA).2 ⟨hu, rfl⟩, hAU hu, rfl⟩
      exact this.1
  have hle : φ.tgt ≤ M' := fun v hv => by
    obtain ⟨u, hu⟩ := φ.inv.exists_rel hv
    obtain ⟨w, h1, h2, h3⟩ := LocalIso.comp_rel.1 (LocalIso.inv_rel.1 hu)
    obtain ⟨h4, rfl⟩ := (LocalIso.ofAut_one_rel hA).1 h1
    have h5 := hγ ⟨u, hAM h4⟩
    rw [← h3]
    change (((β * σ₀) ⟨u, h2⟩ : U) : F) ∈ M'
    rw [show (⟨u, h2⟩ : U) = inclLe hMU ⟨u, hAM h4⟩ from rfl, ← h5]
    exact (γ ⟨u, hAM h4⟩).2
  have hφ : Conj p A φ.tgt := ⟨φ, hsrc, rfl, by
    have h1 : commOf φ = toComm hU (β * σ₀) * toComm hA 1 := rfl
    rw [h1, map_one, mul_one]
    exact toComm_mem_SComm hU hσ⟩
  have hidx : φ.tgt.index = A'.index := by
    rw [← index_eq_of_iso hx φ.isOpen_src φ.isOpen_tgt φ.iso, hsrc, hind]
  refine hφ.trans (ih (A'.relIndex M') ?_ hM' φ.isOpen_tgt hA' hle hAM' hidx rfl)
  rw [← hN, ← Subgroup.relIndex_mul_relIndex A' M' U hAM' hMU', hMi']
  exact lt_mul_of_one_lt_right (Nat.pos_of_ne_zero (relIndex_ne_zero hA')) hp.1.one_lt

/-- Every element of `Comm(F)` is the product of an element of `SComm(F)` and the class of an
automorphism of an open subgroup. -/
theorem exists_mul_toComm {m : ℕ} {x : Fin (m + 2) → F} (hx : IsFreeProP p x) (c : Comm F) :
    ∃ g ∈ SComm F p, ∃ (U : Subgroup F) (hU : IsOpen (U : Set F)) (α : U ≃ₜ* U),
      c = g * toComm hU α := by
  obtain ⟨⟨A, B, hA, hB, e⟩⟩ := c
  obtain ⟨⟨A', B', hA', hB', e'⟩, h1, h2, h3⟩ := conj_of_index_eq hx _ isOpen_univ hA hB le_top
    le_top (index_eq_of_iso hx hA hB e) rfl
  change A' = A at h1
  change B' = B at h2
  subst h1 h2
  refine ⟨_, h3, A', hA, e.trans e'.symm, ?_⟩
  refine Quotient.sound (LocalIso.equiv_of_rel fun u v ⟨h, h'⟩ =>
    LocalIso.comp_rel.2 ⟨e'.symm (e ⟨u, h⟩), ⟨h, rfl⟩, (e'.symm (e ⟨u, h⟩)).2, ?_⟩)
  exact (congrArg Subtype.val (e'.apply_symm_apply (e ⟨u, h⟩))).trans h'

/-! ### Automorphisms with determinant `±1` modulo `p` -/

/-- [BELRVW, Proposition 7.14]: an automorphism of an open subgroup with determinant 1 modulo `p`
lies in `SComm(F)`. -/
theorem toComm_mem_of_eq_one {m : ℕ} {x : Fin (m + 2) → F} (hx : IsFreeProP p x) {U : Subgroup F}
    (hU : IsOpen (U : Set F)) {α : U ≃ₜ* U} (h : detHom U (ZMod p) α = 1) :
    toComm hU α ∈ SComm F p := by
  obtain ⟨n, z, hz, -⟩ := exists_basis_two hx hU
  exact small_of_residue_eq_one hz hU ((detHom_zmod hz α).symm.trans h) α rfl

theorem toComm_mem_of_eq_neg_one (hp2 : p ≠ 2) {m : ℕ} (hm : Even (m + 2)) {x : Fin (m + 2) → F}
    (hx : IsFreeProP p x) {U : Subgroup F} (hU : IsOpen (U : Set F)) {α : U ≃ₜ* U}
    (h : detHom U (ZMod p) α = -1) : toComm hU α ∈ SComm F p := by
  obtain ⟨n, z, hz, hn⟩ := exists_basis_two hx hU
  exact small_of_residue_eq_neg_one hp2 (hn hp2 hm) hz hU ((detHom_zmod hz α).symm.trans h) α rfl

end FreeProPPerfectAutomorphisms
