import Conjectures.FreeProPPerfectAutomorphisms.Kernel
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
# Theorem B and Corollary C

The quotient `Comm(F) / SComm(F)` for a free pro-`p` group `F` of finite rank `d ≥ 2`.
-/

namespace FreeProPPerfectAutomorphisms

variable {p : ℕ} [hp : Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F]

section General

variable {A : Type} [CommGroup A] {q : (ZMod p)ˣ →* A}

/-- A homomorphism as in Lemmas 2 and 3 is trivial on `SComm(F)`. -/
theorem SComm_le_ker {d : ℕ} {x : Fin (d + 1) → F} (hx : IsFreeProP p x) {D : Comm F →* A}
    (hD : ∀ (U : Subgroup F) (hU : IsOpen (U : Set F)) (α : U ≃ₜ* U),
      D (toComm hU α) = q (detHom U (ZMod p) α)) : SComm F p ≤ D.ker := by
  refine iSup_le fun U => iSup_le fun hU => ?_
  rintro _ ⟨α, hα, rfl⟩
  obtain ⟨z, hz⟩ := exists_basis_of_isOpenEmbedding _ hx (j := incl U)
    hU.isOpenEmbedding_subtypeVal rfl
  rw [MonoidHom.mem_ker, hD, detHom_zmod hz, mem_SAut.1 hα, map_one, map_one]

theorem ker_eq_SComm {m : ℕ} {x : Fin (m + 2) → F} (hx : IsFreeProP p x) {D : Comm F →* A}
    (hD : ∀ (U : Subgroup F) (hU : IsOpen (U : Set F)) (α : U ≃ₜ* U),
      D (toComm hU α) = q (detHom U (ZMod p) α))
    (hq : ∀ (U : Subgroup F) (hU : IsOpen (U : Set F)) (α : U ≃ₜ* U),
      q (detHom U (ZMod p) α) = 1 → toComm hU α ∈ SComm F p) : D.ker = SComm F p := by
  have hle := SComm_le_ker hx hD
  refine le_antisymm (fun c hc => ?_) hle
  obtain ⟨g, hg, U, hU, α, rfl⟩ := exists_mul_toComm hx c
  rw [MonoidHom.mem_ker, map_mul, hle hg, one_mul, hD] at hc
  exact mul_mem hg (hq U hU α hc)

theorem surjective_of_det {d : ℕ} {x : Fin (d + 1) → F} (hx : IsFreeProP p x) {D : Comm F →* A}
    (hD : ∀ (U : Subgroup F) (hU : IsOpen (U : Set F)) (α : U ≃ₜ* U),
      D (toComm hU α) = q (detHom U (ZMod p) α)) (hq : Function.Surjective q) :
    Function.Surjective D := by
  intro a
  obtain ⟨b, rfl⟩ := hq a
  obtain ⟨l, rfl⟩ := residue_surjective b
  have hT : IsOpen ((⊤ : Subgroup F) : Set F) := isOpen_univ
  obtain ⟨z, hz⟩ := exists_basis_of_isOpenEmbedding _ hx (j := incl (⊤ : Subgroup F))
    hT.isOpenEmbedding_subtypeVal rfl
  obtain ⟨α, hα⟩ := exists_detHom_eq hz l
  exact ⟨toComm hT α, by rw [hD, detHom_zmod hz, hα]⟩

theorem exists_quotient_equiv {m : ℕ} {x : Fin (m + 2) → F} (hx : IsFreeProP p x)
    {D : Comm F →* A} (hD : ∀ (U : Subgroup F) (hU : IsOpen (U : Set F)) (α : U ≃ₜ* U),
      D (toComm hU α) = q (detHom U (ZMod p) α))
    (hq : ∀ (U : Subgroup F) (hU : IsOpen (U : Set F)) (α : U ≃ₜ* U),
      q (detHom U (ZMod p) α) = 1 → toComm hU α ∈ SComm F p) (hs : Function.Surjective q) :
    ∃ _ : (SComm F p).Normal, ∃ e : Comm F ⧸ SComm F p ≃* A,
      ∀ (U : Subgroup F) (hU : IsOpen (U : Set F)) (α : U ≃ₜ* U),
        e (toComm hU α : Comm F) = q (detHom U (ZMod p) α) := by
  have hk := ker_eq_SComm hx hD hq
  have hN : (SComm F p).Normal := hk ▸ inferInstance
  exact ⟨hN, (QuotientGroup.quotientMulEquivOfEq hk.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective D (surjective_of_det hx hD hs)), hD⟩

end General

/-- **Theorem B, `p = 2`.**  `SComm(F)` is the whole group `Comm(F)`. -/
theorem theoremB_two {d : ℕ} (hd : 2 ≤ d) {x : Fin d → F} (hx : IsFreeProP 2 x) :
    SComm F 2 = ⊤ := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
  refine eq_top_iff.2 fun c _ => ?_
  obtain ⟨g, hg, U, hU, α, rfl⟩ := exists_mul_toComm hx c
  have h1 : ∀ a : (ZMod 2)ˣ, a = 1 := by decide
  exact mul_mem hg (toComm_mem_of_eq_one hx hU (h1 _))

/-- **Theorem B, `p` and `d` odd.**  `SComm(F)` is normal in `Comm(F)` and the determinant modulo `p`
induces an isomorphism from the quotient to `(ℤ/p)ˣ`. -/
theorem theoremB_odd (hp2 : p ≠ 2) {d : ℕ} (hd : 2 ≤ d) (hodd : Odd d) {x : Fin d → F}
    (hx : IsFreeProP p x) :
    ∃ _ : (SComm F p).Normal, ∃ e : Comm F ⧸ SComm F p ≃* (ZMod p)ˣ,
      ∀ (U : Subgroup F) (hU : IsOpen (U : Set F)) (α : U ≃ₜ* U),
        e (toComm hU α : Comm F) = detHom U (ZMod p) α := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
  obtain ⟨D, hD⟩ := lemma3 hp2 hodd hx
  exact exists_quotient_equiv (q := MonoidHom.id _) hx hD
    (fun U hU α h => toComm_mem_of_eq_one hx hU h) Function.surjective_id

theorem modSign_surjective (p : ℕ) : Function.Surjective (modSign p) :=
  QuotientGroup.mk'_surjective _

/-- **Theorem B, `p` odd and `d` even.**  `SComm(F)` is normal in `Comm(F)` and the determinant
modulo `p` induces an isomorphism from the quotient to `(ℤ/p)ˣ / {±1}`. -/
theorem theoremB_even (hp2 : p ≠ 2) {d : ℕ} (hd : 2 ≤ d) (heven : Even d) {x : Fin d → F}
    (hx : IsFreeProP p x) :
    ∃ _ : (SComm F p).Normal, ∃ e : Comm F ⧸ SComm F p ≃* UnitsModSign p,
      ∀ (U : Subgroup F) (hU : IsOpen (U : Set F)) (α : U ≃ₜ* U),
        e (toComm hU α : Comm F) = modSign p (detHom U (ZMod p) α) := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
  obtain ⟨D, hD⟩ := lemma2 hp2 hx
  refine exists_quotient_equiv hx hD (fun U hU α h => ?_) (modSign_surjective p)
  rcases modSign_eq_one_iff.1 h with h | h
  · exact toComm_mem_of_eq_one hx hU h
  · exact toComm_mem_of_eq_neg_one hp2 heven hx hU h

theorem card_unitsModSign (hp2 : p ≠ 2) : Nat.card (UnitsModSign p) = (p - 1) / 2 := by
  have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.zpowers (-1 : (ZMod p)ˣ))
  have hne : (-1 : (ZMod p)ˣ) ≠ 1 := fun h => by
    have h2 : (-1 : ZMod p) = 1 := congrArg Units.val h
    have : Fact (2 < p) := ⟨lt_of_le_of_ne hp.1.two_le (Ne.symm hp2)⟩
    exact ZMod.neg_one_ne_one h2
  rw [Nat.card_zpowers, orderOf_eq_prime (p := 2) (by simp) hne, Nat.card_eq_fintype_card,
    ZMod.card_units_eq_totient, Nat.totient_prime hp.1] at h1
  change p - 1 = Nat.card (UnitsModSign p) * 2 at h1
  omega

/-- The quotient `Comm(F) / SComm(F)` is cyclic of order `p - 1` if `d` is odd, and of order
`(p - 1) / 2` if `p` is odd and `d` is even. -/
theorem quotient_isCyclic (hp2 : p ≠ 2) {d : ℕ} (hd : 2 ≤ d) {x : Fin d → F}
    (hx : IsFreeProP p x) : ∃ _ : (SComm F p).Normal, IsCyclic (Comm F ⧸ SComm F p) ∧
      Nat.card (Comm F ⧸ SComm F p) = if Odd d then p - 1 else (p - 1) / 2 := by
  by_cases h : Odd d
  · obtain ⟨hN, e, -⟩ := theoremB_odd hp2 hd h hx
    refine ⟨hN, isCyclic_of_surjective e.symm e.symm.surjective, ?_⟩
    rw [ite_eq_left h, Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime hp.1]
  · obtain ⟨hN, e, -⟩ := theoremB_even hp2 hd (Nat.not_odd_iff_even.1 h) hx
    refine ⟨hN, isCyclic_of_surjective (e.symm.toMonoidHom.comp (modSign p))
      (e.symm.surjective.comp (modSign_surjective p)), ?_⟩
    rw [ite_eq_right h, Nat.card_congr e.toEquiv, card_unitsModSign hp2]

/-! ### Corollary C -/

/-- The monolith of a group: the intersection of its nontrivial normal subgroups. -/
def monolith (G : Type) [Group G] : Subgroup G := ⨅ N ∈ {N : Subgroup G | N.Normal ∧ N ≠ ⊥}, N

theorem monolith_le {G : Type} [Group G] {N : Subgroup G} (hN : N.Normal) (h : N ≠ ⊥) :
    monolith G ≤ N := iInf₂_le N ⟨hN, h⟩

/-- `SComm(F)` is not trivial. -/
theorem SComm_ne_bot {d : ℕ} (hd : 2 ≤ d) {x : Fin d → F} (hx : IsFreeProP p x) :
    SComm F p ≠ ⊥ := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
  have hF := hx.proP
  have := hF.toProfin
  have hT : IsOpen ((⊤ : Subgroup F) : Set F) := isOpen_univ
  obtain ⟨n, z, hz, -⟩ := exists_basis_two hx hT
  -- the automorphism `z_1 ↦ z_1 * z_0`
  obtain ⟨α, hα⟩ := hz.exists_aut (y := fun i => if i = 1 then z 1 * z 0 else z i) fun f hf => by
    have h0 : f.1 (z 0) = 0 := by simpa using hf 0
    refine hz.chom_ext fun i => ?_
    have h := hf i
    by_cases hi : i = 1
    · simp only [hi, ite_true] at h
      rw [CHom.map_mul, h0, add_zero] at h
      rw [hi]; exact h
    · simpa [hi] using h
  have hdet : α ∈ SAut (⊤ : Subgroup F) p := by
    refine Units.ext ?_
    rw [hz.detHom_eq_matrix]
    have hM : (Matrix.of fun i j => (hz.coord.symm (Pi.single j (1 : ℤ_[p]))).1 (α (z i))) =
        Matrix.transvection 1 0 1 := by
      ext i j
      rw [Matrix.of_apply, hα]
      by_cases hi : i = 1
      · subst hi
        rw [ite_eq_left rfl, CHom.map_mul, hz.coord_symm_apply, hz.coord_symm_apply]
        simp [Matrix.transvection, Matrix.one_apply, Matrix.single_apply, Pi.single_apply, eq_comm]
      · rw [ite_eq_right hi, hz.coord_symm_apply]
        simp [Matrix.transvection, Matrix.one_apply, Pi.single_apply, Ne.symm hi]
    rw [hM, Matrix.det_transvection_of_ne _ _ (by simp)]
    rfl
  intro hbot
  have h1 := toComm_mem_SComm hT hdet
  rw [hbot, Subgroup.mem_bot, ← map_one (toComm hT)] at h1
  obtain ⟨W, hW, h2⟩ := Quotient.exact h1
  obtain ⟨k, hk⟩ := hz.proP.exists_pow_mem (N := W.subgroupOf ⊤)
    (hW.preimage continuous_subtype_val) (z 1)
  obtain ⟨v, ⟨h3, h4⟩, ⟨h5, h6⟩⟩ := h2 _ hk
  have h7 : α (z 1 ^ p ^ k) = z 1 ^ p ^ k := Subtype.ext (h4.trans h6.symm)
  have h8 := congrArg (hz.coord.symm (Pi.single 0 (1 : ℤ_[p]))).1 h7
  rw [map_pow, hα, CHom.map_pow, CHom.map_pow, ite_eq_left rfl, CHom.map_mul, hz.coord_symm_apply,
    hz.coord_symm_apply] at h8
  simp [hp.1.ne_zero] at h8

/-- **Corollary C.**  Let `p ≥ 5`, or `p = 3` and `d` odd.  Then `SComm(F)` is a normal subgroup of
`Comm(F)` whose quotient is a nontrivial finite abelian group.  So `Comm(F)` is not simple, and it is
larger than its monolith. -/
theorem corollaryC {d : ℕ} (hd : 2 ≤ d) (h : 5 ≤ p ∨ p = 3 ∧ Odd d) {x : Fin d → F}
    (hx : IsFreeProP p x) :
    (∃ _ : (SComm F p).Normal, Nontrivial (Comm F ⧸ SComm F p) ∧ Finite (Comm F ⧸ SComm F p) ∧
      ∀ a b : Comm F ⧸ SComm F p, a * b = b * a) ∧
      ¬ IsSimpleGroup (Comm F) ∧ monolith (Comm F) ≠ ⊤ := by
  have hp2 : p ≠ 2 := by rintro rfl; omega
  obtain ⟨hN, hc, hcard⟩ := quotient_isCyclic hp2 hd hx
  have h1 : 1 < Nat.card (Comm F ⧸ SComm F p) := by
    rw [hcard]
    split_ifs with ho
    · have := hp.1.two_le; omega
    · rcases h with h | h
      · omega
      · exact absurd h.2 ho
  have hfin : Finite (Comm F ⧸ SComm F p) := Nat.finite_of_card_ne_zero (by omega)
  have hnt : Nontrivial (Comm F ⧸ SComm F p) := Finite.one_lt_card_iff_nontrivial.1 h1
  have hne : SComm F p ≠ ⊤ := fun h2 => by
    rw [← Subgroup.index_eq_one] at h2
    exact h1.ne' h2
  have hb := SComm_ne_bot hd hx
  refine ⟨⟨hN, hnt, hfin, fun a b => ?_⟩, fun hs => ?_, fun hm => ?_⟩
  · exact (IsCyclic.commGroup (α := Comm F ⧸ SComm F p)).mul_comm a b
  · exact (hN.eq_bot_or_eq_top).elim hb hne
  · exact hne (top_le_iff.1 (hm ▸ monolith_le hN hb))

/-! ### Zolotarev's lemma -/

/-- The sign of multiplication by `a` on `ℤ/p` is the Legendre symbol. -/
theorem mulSign_eq_legendreSym (hp2 : p ≠ 2) (a : ℤ) (u : (ZMod p)ˣ) (hu : (u : ZMod p) = a) :
    ((mulSign u : ℤˣ) : ℤ) = legendreSym p a := by
  have h0 : (a : ZMod p) ≠ 0 := hu ▸ u.ne_zero
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hg1 : mulSign g = -1 := by
    obtain ⟨b, hb⟩ := exists_mulSign_eq_neg_one hp2
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hg b)
    refine (Int.units_eq_one_or _).resolve_left fun h => ?_
    rw [map_zpow, h, one_zpow] at hb
    exact absurd hb (by decide)
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 (hg u)
  rcases Int.even_or_odd n with ⟨k, hk⟩ | hk
  · have h1 : mulSign u = 1 := by rw [← hn, map_zpow, hg1, Even.neg_one_zpow ⟨k, hk⟩]
    rw [h1, (legendreSym.eq_one_iff p h0).2 ⟨((g ^ k : (ZMod p)ˣ) : ZMod p), ?_⟩]
    · rfl
    · rw [← hu, ← hn, hk, zpow_add, Units.val_mul]
  · have h1 : mulSign u = -1 := by rw [← hn, map_zpow, hg1, hk.neg_one_zpow]
    rw [h1, (legendreSym.eq_neg_one_iff p).2 ?_]
    · rfl
    · rintro ⟨r, hr⟩
      have hr0 : r ≠ 0 := by rintro rfl; exact h0 (by rw [hr, mul_zero])
      have h2 : u = Units.mk0 r hr0 * Units.mk0 r hr0 := Units.ext (hu.trans hr)
      rw [h2, map_mul, Int.units_mul_self] at h1
      exact absurd h1 (by decide)

end FreeProPPerfectAutomorphisms
