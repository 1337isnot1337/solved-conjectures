import Conjectures.InnerAutomorphismsNotClosed.PartialBasis
import Mathlib.LinearAlgebra.Projection
import Mathlib.Basic.Denumerable

/-!
# Coordinates on vector spaces of countable dimension

The linear algebra in the proof of Lemma 6, carried out in the dual space.  A family `ev` of linear
functionals on a space `V` is a system of coordinates (`Coords ev`) if `v ↦ (ev i v)_i` is a bijection
from `V` to the space of families with finite support.
-/

namespace InnerAutomorphismsNotClosed

variable {k : Type} [Field k] {V : Type} [AddCommGroup V] [Module k V]

/-- The functionals `ev i` are a system of coordinates. -/
structure Coords {ι : Type} (ev : ι → V →ₗ[k] k) : Prop where
  fin : ∀ v, {i | ev i v ≠ 0}.Finite
  inj : ∀ v, (∀ i, ev i v = 0) → v = 0
  surj : ∀ c : ι → k, {i | c i ≠ 0}.Finite → ∃ v, ∀ i, ev i v = c i

/-- On an infinite space of countable dimension over a finite field, a nonzero functional is one of
the coordinates of a system indexed by any given countable infinite set. -/
theorem exists_coords_one [Finite k] [Countable V] [Infinite V] {ι : Type} [Countable ι] [Infinite ι]
    (i₀ : ι) {φ : V →ₗ[k] k} (hφ : φ ≠ 0) : ∃ ev : ι → V →ₗ[k] k, Coords ev ∧ ev i₀ = φ := by
  classical
  obtain ⟨v, hv⟩ : ∃ v, φ v ≠ 0 := by
    by_contra h
    push Not at h
    exact hφ (LinearMap.ext h)
  obtain ⟨κ, hκ, e, he⟩ := exists_coordinates (σ := Unit) (fun _ => φ) (fun _ => (φ v)⁻¹ • v)
    fun _ _ => by simp [hv]
  have hκi : Infinite κ := by
    by_contra h
    rw [not_infinite_iff_finite] at h
    have h1 : Finite (Unit ⊕ κ →₀ k) := Finite.of_injective _ DFunLike.coe_injective
    exact not_finite_iff_infinite.2 ‹Infinite V› (Finite.of_equiv _ e.symm.toEquiv)
  have : Infinite {i : ι // i ≠ i₀} := (Set.finite_singleton i₀).infinite_compl.to_subtype
  obtain ⟨q⟩ : Nonempty ({i : ι // i ≠ i₀} ≃ κ) :=
    nonempty_equiv_of_countable
  let r : ι ≃ Unit ⊕ κ :=
    { toFun := fun i => if h : i = i₀ then Sum.inl () else Sum.inr (q ⟨i, h⟩)
      invFun := Sum.elim (fun _ => i₀) fun j => q.symm j
      left_inv := fun i => by
        by_cases h : i = i₀
        · simp [h]
        · simp [h]
      right_inv := fun j => by
        rcases j with j | j
        · simp
        · simp [(q.symm j).2] }
  have hr : r i₀ = Sum.inl () := by simp [r]
  refine ⟨fun i => (Finsupp.lapply (r i)).comp e.toLinearMap, ⟨fun w => ?_, fun w hw => ?_,
    fun c hc => ?_⟩, LinearMap.ext fun w => ?_⟩
  · refine ((e w).support.finite_toSet.preimage r.injective.injOn).subset fun i hi => ?_
    exact Finsupp.mem_support_iff.2 hi
  · refine e.injective (Finsupp.ext fun j => ?_)
    rw [map_zero]
    have := hw (r.symm j)
    simpa using this
  · refine ⟨e.symm (Finsupp.ofSupportFinite (c ∘ r.symm) ?_), fun i => ?_⟩
    · refine (hc.preimage r.symm.injective.injOn).subset fun j hj => hj
    · change e (e.symm _) (r i) = c i
      rw [LinearEquiv.apply_symm_apply]
      exact congrArg c (r.symm_apply_apply i)
  · change e w (r i₀) = φ w
    rw [hr, he]

theorem exists_coords [Finite k] [Countable V] [Infinite V] {ι : Type} [Countable ι] [Infinite ι] :
    ∃ ev : ι → V →ₗ[k] k, Coords ev := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have : ∃ φ : V →ₗ[k] k, φ ≠ 0 := by
    by_contra h
    push Not at h
    exact hv ((Module.forall_dual_apply_eq_zero_iff k v).1 fun φ => by rw [h φ]; rfl)
  obtain ⟨φ, hφ⟩ := this
  obtain ⟨ev, h, -⟩ := exists_coords_one (Classical.arbitrary ι) hφ
  exact ⟨ev, h⟩

/-- The coordinates on `V⁺`: the indices are `(n, i)` and `(m, i)` with `n ∈ ℤ`, `m ∈ ℕ` and
`i ∈ {0, 1, 2}`.  The coordinates on the subspace `P` are given. -/
theorem exists_coords_plus [Finite k] [Countable V] (P : Submodule k V) {evP : ℕ → P →ₗ[k] k}
    (hP : Coords evP) [Infinite (V ⧸ P)] {φ : V →ₗ[k] k} (hφ : φ ≠ 0) (hφP : ∀ v ∈ P, φ v = 0) :
    ∃ ev : (ℤ ⊕ ℕ) × Fin 3 → V →ₗ[k] k, Coords ev ∧ ev (Sum.inl 0, 2) = φ ∧
      (∀ v ∈ P, ∀ n i, ev (Sum.inl n, i) v = 0) ∧
      ∀ v : P, ∀ m i, ev (Sum.inr m, i) v = evP m v := by
  classical
  obtain ⟨Q, hQ⟩ := P.exists_isCompl
  let e := (Submodule.prodEquivOfIsCompl P Q hQ).symm
  have heP : ∀ v (hv : v ∈ P), e v = ((⟨v, hv⟩ : P), (0 : Q)) := fun v hv =>
    Submodule.prodEquivOfIsCompl_symm_apply_left P Q hQ ⟨v, hv⟩
  have hsum : ∀ v, ((e v).1 : V) + (e v).2 = v := fun v =>
    (Submodule.prodEquivOfIsCompl P Q hQ).apply_symm_apply v
  let πP : V →ₗ[k] P := (LinearMap.fst k P Q).comp e.toLinearMap
  let πQ : V →ₗ[k] Q := (LinearMap.snd k P Q).comp e.toLinearMap
  have : Infinite Q := Infinite.of_injective _ (Submodule.quotientEquivOfIsCompl P Q hQ).injective
  have hφQ : φ.domRestrict Q ≠ 0 := fun h => hφ (LinearMap.ext fun v => by
    rw [← hsum v, map_add, hφP _ (e v).1.2]
    have := LinearMap.congr_fun h (e v).2
    rw [LinearMap.domRestrict_apply] at this
    rw [this]; exact add_zero 0)
  obtain ⟨evQ, hQc, hQ0⟩ := exists_coords_one (k := k) (V := Q)
    (ι := (ℤ × Fin 3) ⊕ (ℕ × {i : Fin 3 // i ≠ 2})) (Sum.inl (0, 2)) hφQ
  let ev : (ℤ ⊕ ℕ) × Fin 3 → V →ₗ[k] k := fun j => match j with
    | (Sum.inl n, i) => (evQ (Sum.inl (n, i))).comp πQ
    | (Sum.inr m, i) => (evP m).comp πP +
        if h : i ≠ 2 then (evQ (Sum.inr (m, ⟨i, h⟩))).comp πQ else 0
  have h1 : ∀ n i v, ev (Sum.inl n, i) v = evQ (Sum.inl (n, i)) (πQ v) := fun _ _ _ => rfl
  have h2 : ∀ m v, ev (Sum.inr m, 2) v = evP m (πP v) := fun m v => by
    change evP m (πP v) + (dite _ _ _ : V →ₗ[k] k) v = _
    rw [dite_eq_right (by simp), LinearMap.zero_apply, add_zero]
  have h3 : ∀ m i (hi : i ≠ 2) v, ev (Sum.inr m, i) v =
      evP m (πP v) + evQ (Sum.inr (m, ⟨i, hi⟩)) (πQ v) := fun m i hi v => by
    change evP m (πP v) + (dite _ _ _ : V →ₗ[k] k) v = _
    rw [dite_eq_left hi]; rfl
  refine ⟨ev, ⟨fun v => ?_, fun v hv => ?_, fun c hc => ?_⟩, ?_, ?_, ?_⟩
  · let f : (ℤ ⊕ ℕ) × Fin 3 → ((ℤ × Fin 3) ⊕ (ℕ × {i : Fin 3 // i ≠ 2})) ⊕ (ℕ × Fin 3) := fun j =>
      match j with
      | (Sum.inl n, i) => Sum.inl (Sum.inl (n, i))
      | (Sum.inr m, i) => Sum.inr (m, i)
    have h4 : ((Set.range fun n : ℤ × Fin 3 => ((Sum.inl n.1, n.2) : (ℤ ⊕ ℕ) × Fin 3)) ∩
        {j | ev j v ≠ 0}).Finite := by
      refine ((hQc.fin (πQ v)).image fun j => j.elim (fun n => ((Sum.inl n.1, n.2) : (ℤ ⊕ ℕ) × Fin 3))
        fun m => (Sum.inr m.1, m.2.1)).subset ?_
      rintro _ ⟨⟨n, rfl⟩, h⟩
      exact ⟨Sum.inl n, h, rfl⟩
    have h5 : ((fun j : ℕ × Fin 3 => ((Sum.inr j.1, j.2) : (ℤ ⊕ ℕ) × Fin 3)) ''
        ({m | evP m (πP v) ≠ 0} ×ˢ Set.univ)).Finite :=
      ((hP.fin (πP v)).prod Set.finite_univ).image _
    have h6 := (hQc.fin (πQ v)).image fun j => j.elim (fun n => ((Sum.inl n.1, n.2) : (ℤ ⊕ ℕ) × Fin 3))
        fun m => (Sum.inr m.1, m.2.1)
    refine ((h4.union h5).union h6).subset ?_
    rintro ⟨n | m, i⟩ hj
    · exact Or.inl (Or.inl ⟨⟨(n, i), rfl⟩, hj⟩)
    · by_cases hi : i = 2
      · subst hi
        refine Or.inl (Or.inr ⟨(m, 2), ⟨?_, trivial⟩, rfl⟩)
        have := hj
        rwa [Set.mem_ofPred_eq, h2] at this
      · by_cases h7 : evP m (πP v) = 0
        · refine Or.inr ⟨Sum.inr (m, ⟨i, hi⟩), ?_, rfl⟩
          have := hj
          rwa [Set.mem_ofPred_eq, h3 _ _ hi, h7, zero_add] at this
        · exact Or.inl (Or.inr ⟨(m, i), ⟨h7, trivial⟩, rfl⟩)
  · have h4 : πP v = 0 := hP.inj _ fun m => by rw [← h2]; exact hv (Sum.inr m, 2)
    have h5 : πQ v = 0 := hQc.inj _ fun j => by
      rcases j with ⟨n, i⟩ | ⟨m, i, hi⟩
      · rw [← h1]; exact hv (Sum.inl n, i)
      · have := hv (Sum.inr m, i)
        rwa [h3 _ _ hi, h4, map_zero, zero_add] at this
    rw [← hsum v, show (e v).1 = 0 from h4, show (e v).2 = 0 from h5]; simp
  · obtain ⟨a, ha⟩ := hP.surj (fun m => c (Sum.inr m, 2))
      (hc.preimage (f := fun m : ℕ => ((Sum.inr m, 2) : (ℤ ⊕ ℕ) × Fin 3)) fun _ _ _ _ h => by simpa using h)
    obtain ⟨b, hb⟩ := hQc.surj (fun j => j.elim (fun n => c (Sum.inl n.1, n.2))
      fun m => c (Sum.inr m.1, m.2.1) - c (Sum.inr m.1, 2)) (by
        have h4 := hc.preimage (f := fun n : ℤ × Fin 3 => ((Sum.inl n.1, n.2) : (ℤ ⊕ ℕ) × Fin 3))
          fun x _ y _ h => by
            obtain ⟨x1, x2⟩ := x; obtain ⟨y1, y2⟩ := y; simpa using h
        have h5 := hc.preimage (f := fun m : ℕ × {i : Fin 3 // i ≠ 2} =>
          ((Sum.inr m.1, m.2.1) : (ℤ ⊕ ℕ) × Fin 3)) fun x _ y _ h => by
            obtain ⟨x1, x2⟩ := x; obtain ⟨y1, y2⟩ := y
            simp only [Prod.mk.injEq, Sum.inr.injEq] at h
            exact Prod.ext h.1 (Subtype.ext h.2)
        have h6 := (hc.preimage (f := fun m : ℕ => ((Sum.inr m, 2) : (ℤ ⊕ ℕ) × Fin 3))
          fun _ _ _ _ h => by simpa using h).prod (Set.finite_univ (α := {i : Fin 3 // i ≠ 2}))
        refine ((h4.image Sum.inl).union ((h5.union h6).image Sum.inr)).subset ?_
        rintro (n | m) h
        · exact Or.inl ⟨n, h, rfl⟩
        · refine Or.inr ⟨m, ?_, rfl⟩
          by_cases h7 : c (Sum.inr m.1, 2) = 0
          · left
            have : c (Sum.inr m.1, m.2.1) - c (Sum.inr m.1, 2) ≠ 0 := h
            rwa [h7, sub_zero] at this
          · exact Or.inr ⟨h7, trivial⟩)
    have hv : e ((a : V) + b) = (a, b) := by
      rw [show (a : V) + b = Submodule.prodEquivOfIsCompl P Q hQ (a, b) by simp]
      exact LinearEquiv.symm_apply_apply _ _
    have hvP : πP ((a : V) + b) = a := congrArg Prod.fst hv
    have hvQ : πQ ((a : V) + b) = b := congrArg Prod.snd hv
    refine ⟨a + b, ?_⟩
    rintro ⟨n | m, i⟩
    · rw [h1, hvQ, hb]; rfl
    · by_cases hi : i = 2
      · subst hi; rw [h2, hvP, ha]
      · rw [h3 _ _ hi, hvP, hvQ, ha, hb]
        change c _ + (c _ - c _) = _
        ring
  · refine LinearMap.ext fun v => ?_
    rw [h1, hQ0, LinearMap.domRestrict_apply]
    conv_rhs => rw [← hsum v, map_add, hφP _ (e v).1.2, zero_add]
    rfl
  · intro v hv n i
    rw [h1, show πQ v = 0 from congrArg Prod.snd (heP v hv), map_zero]
  · intro v m i
    have h4 : πP v = v := congrArg Prod.fst (heP v v.2)
    by_cases hi : i = 2
    · rw [hi, h2, h4]
    · rw [h3 _ _ hi, show πQ v = 0 from congrArg Prod.snd (heP v v.2), map_zero, add_zero, h4]

/-- Coordinates on the two eigenspaces of an involution give coordinates on the whole space that are
permuted by the involution. -/
theorem exists_coords_involution (h2 : (2 : k) ≠ 0) (T : V →ₗ[k] V) (hT : ∀ v, T (T v) = v)
    {Vp Vm : Submodule k V} (hp : ∀ v, v ∈ Vp ↔ T v = v) (hm : ∀ v, v ∈ Vm ↔ T v = -v) {κ : Type}
    {ep : κ → Vp →ₗ[k] k} {em : κ → Vm →ₗ[k] k} (hep : Coords ep) (hem : Coords em) :
    ∃ ev : κ × ℤˣ → V →ₗ[k] k, Coords ev ∧ (∀ j b v, ev (j, -b) v = ev (j, b) (T v)) ∧
      (∀ j b (v : Vp), ev (j, b) v = ep j v) ∧ ∀ j (v : Vm), ev (j, 1) v = em j v := by
  let πp : V →ₗ[k] Vp := ((2 : k)⁻¹ • (LinearMap.id + T)).codRestrict Vp fun v => by
    rw [hp]; simp [hT, add_comm]
  let πm : V →ₗ[k] Vm := ((2 : k)⁻¹ • (LinearMap.id - T)).codRestrict Vm fun v => by
    rw [hm]; simp [hT, ← smul_neg]
  have hpv : ∀ v, (πp v : V) = (2 : k)⁻¹ • (v + T v) := fun _ => rfl
  have hmv : ∀ v, (πm v : V) = (2 : k)⁻¹ • (v - T v) := fun _ => rfl
  have hhalf : ∀ v : V, (2 : k)⁻¹ • (v + v) = v := fun v => by
    rw [← two_smul k v, smul_smul, inv_mul_cancel₀ h2, one_smul]
  have hsum : ∀ v, (πp v : V) + πm v = v := fun v => by
    rw [hpv, hmv, ← smul_add, add_add_sub_cancel, hhalf]
  have hpp : ∀ v : Vp, πp v = v := fun v => Subtype.ext (by rw [hpv, (hp _).1 v.2, hhalf])
  have hpm : ∀ v : Vm, πp v = 0 := fun v => Subtype.ext (by
    rw [hpv, (hm _).1 v.2, add_neg_cancel, smul_zero]; rfl)
  have hmm : ∀ v : Vm, πm v = v := fun v => Subtype.ext (by
    rw [hmv, (hm _).1 v.2, sub_neg_eq_add, hhalf])
  have hmp : ∀ v : Vp, πm v = 0 := fun v => Subtype.ext (by
    rw [hmv, (hp _).1 v.2, sub_self, smul_zero]; rfl)
  have hpT : ∀ v, πp (T v) = πp v := fun v => Subtype.ext (by rw [hpv, hpv, hT, add_comm])
  have hmT : ∀ v, πm (T v) = -πm v := fun v => Subtype.ext (by
    rw [Submodule.coe_neg, hmv, hmv, hT, ← smul_neg, neg_sub])
  let ev : κ × ℤˣ → V →ₗ[k] k := fun j =>
    (ep j.1).comp πp + (((j.2 : ℤˣ) : ℤ) : k) • (em j.1).comp πm
  have hev : ∀ j b v, ev (j, b) v = ep j (πp v) + ((b : ℤ) : k) * em j (πm v) := fun _ _ _ => rfl
  refine ⟨ev, ⟨fun v => ?_, fun v hv => ?_, fun c hc => ?_⟩, fun j b v => ?_, fun j b v => ?_,
    fun j v => ?_⟩
  · refine (((hep.fin (πp v)).union (hem.fin (πm v))).prod (Set.finite_univ (α := ℤˣ))).subset ?_
    rintro ⟨j, b⟩ hj
    refine ⟨?_, trivial⟩
    by_contra h
    rw [Set.mem_union, not_or] at h
    refine hj ?_
    rw [hev, not_not.1 h.1, not_not.1 h.2, mul_zero, add_zero]
  · have h3 : ∀ j, ep j (πp v) + em j (πm v) = 0 ∧ ep j (πp v) - em j (πm v) = 0 := fun j => by
      have e1 := hv (j, 1)
      have e2 := hv (j, -1)
      rw [hev] at e1 e2
      constructor
      · simpa using e1
      · simpa [sub_eq_add_neg] using e2
    have h4 : πp v = 0 := hep.inj _ fun j => by
      have : (2 : k) * ep j (πp v) = 0 := by linear_combination (h3 j).1 + (h3 j).2
      exact (mul_eq_zero.1 this).resolve_left h2
    have h5 : πm v = 0 := hem.inj _ fun j => by
      have := (h3 j).1; rwa [h4, map_zero, zero_add] at this
    rw [← hsum v, h4, h5]; simp
  · have f1 := hc.preimage (f := fun j : κ => (j, (1 : ℤˣ))) fun _ _ _ _ h => by simpa using h
    have f2 := hc.preimage (f := fun j : κ => (j, (-1 : ℤˣ))) fun _ _ _ _ h => by simpa using h
    obtain ⟨a, ha⟩ := hep.surj (fun j => 2⁻¹ * (c (j, 1) + c (j, -1))) ((f1.union f2).subset fun j hj => by
      by_contra h
      rw [Set.mem_union, not_or] at h
      refine hj ?_
      rw [not_not.1 h.1, not_not.1 h.2]; simp)
    obtain ⟨b, hb⟩ := hem.surj (fun j => 2⁻¹ * (c (j, 1) - c (j, -1))) ((f1.union f2).subset fun j hj => by
      by_contra h
      rw [Set.mem_union, not_or] at h
      refine hj ?_
      rw [not_not.1 h.1, not_not.1 h.2]; simp)
    refine ⟨a + b, ?_⟩
    rintro ⟨j, s⟩
    rw [hev, map_add πp, map_add πm, hpp, hpm, hmp, hmm, add_zero, zero_add, ha, hb]
    rcases Int.units_eq_one_or s with rfl | rfl
    · simp only [Units.val_one, Int.cast_one, one_mul]
      field_simp; ring
    · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul]
      field_simp; ring
  · rw [hev, hev, hpT, hmT, map_neg]; push_cast; ring
  · rw [hev, hpp, hmp, map_zero, mul_zero, add_zero]
  · rw [hev, hpm, hmm, map_zero, zero_add]; simp

theorem infinite_of_fin {α : Type} (h : ∀ M : ℕ, ∃ f : Fin M → α, Function.Injective f) :
    Infinite α := by
  by_contra hα
  rw [not_infinite_iff_finite] at hα
  obtain ⟨f, hf⟩ := h (Nat.card α + 1)
  have := Nat.card_le_card_of_injective f hf
  rw [Nat.card_fin] at this
  exact absurd this (Nat.not_succ_le_self _)

/-- The coordinates that are used for Lemma 6.  Here `T` is an involution on `V`, `P` is a subspace
on which `T` is the identity, `g` is a system of coordinates on `P` and `φ` is a functional that
vanishes on `P` but not on the eigenspaces of `T`. -/
theorem exists_coords_involution' [Finite k] [Countable V] (h2 : (2 : k) ≠ 0) (T : V →ₗ[k] V)
    (hT : ∀ v, T (T v) = v) (P : Submodule k V) (hPT : ∀ v ∈ P, T v = v) (g : ℕ → V →ₗ[k] k)
    (gfin : ∀ v ∈ P, {m | g m v ≠ 0}.Finite) (ginj : ∀ v ∈ P, (∀ m, g m v = 0) → v = 0)
    (gsurj : ∀ c : ℕ → k, {m | c m ≠ 0}.Finite → ∃ v ∈ P, ∀ m, g m v = c m)
    (φ : V →ₗ[k] k) (hφP : ∀ v ∈ P, φ v = 0) (hφp : ∃ v, T v = v ∧ φ v ≠ 0)
    (hφm : ∃ v, T v = -v ∧ φ v ≠ 0)
    (hp : ∀ M : ℕ, ∃ v : Fin M → V, (∀ i, T (v i) = v i) ∧ ∀ i j, v i - v j ∈ P → i = j)
    (hm : ∀ M : ℕ, ∃ v : Fin M → V, (∀ i, T (v i) = -v i) ∧ Function.Injective v) :
    ∃ ev : ((ℤ ⊕ ℕ) × Fin 3) × ℤˣ → V →ₗ[k] k, Coords ev ∧
      (∀ j b v, ev (j, -b) v = ev (j, b) (T v)) ∧ ev ((Sum.inl 0, 2), 1) = φ ∧
      (∀ v ∈ P, ∀ n i b, ev ((Sum.inl n, i), b) v = 0) ∧
      ∀ v ∈ P, ∀ m i b, ev ((Sum.inr m, i), b) v = g m v := by
  let Vp : Submodule k V := LinearMap.ker (T - LinearMap.id)
  let Vm : Submodule k V := LinearMap.ker (T + LinearMap.id)
  have hVp : ∀ v, v ∈ Vp ↔ T v = v := fun v => by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
  have hVm : ∀ v, v ∈ Vm ↔ T v = -v := fun v => by
    rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply, add_eq_zero_iff_eq_neg]
  let P' : Submodule k Vp := P.comap Vp.subtype
  let evP : ℕ → P' →ₗ[k] k := fun m => (g m).comp (Vp.subtype.comp P'.subtype)
  have hP : Coords evP := by
    refine ⟨fun v => gfin v.1.1 v.2, fun v h => Subtype.ext (Subtype.ext (ginj v.1.1 v.2 h)),
      fun c hc => ?_⟩
    obtain ⟨v, hv, h⟩ := gsurj c hc
    exact ⟨⟨⟨v, (hVp v).2 (hPT v hv)⟩, hv⟩, h⟩
  have : Infinite Vm := infinite_of_fin fun M => by
    obtain ⟨v, h3, h4⟩ := hm M
    exact ⟨fun i => ⟨v i, (hVm _).2 (h3 i)⟩, fun i j h => h4 (congrArg Subtype.val h)⟩
  have : Infinite (Vp ⧸ P') := infinite_of_fin fun M => by
    obtain ⟨v, h3, h4⟩ := hp M
    exact ⟨fun i => Submodule.Quotient.mk ⟨v i, (hVp _).2 (h3 i)⟩,
      fun i j h => h4 i j ((Submodule.Quotient.eq P').1 h)⟩
  have : Countable Vp := Subtype.countable
  have : Countable Vm := Subtype.countable
  obtain ⟨a, ha1, ha2⟩ := hφp
  obtain ⟨b, hb1, hb2⟩ := hφm
  obtain ⟨ep, h3, h4, h5, h6⟩ := exists_coords_plus P' hP (φ := φ.comp Vp.subtype)
    (fun h => ha2 (LinearMap.congr_fun h ⟨a, (hVp a).2 ha1⟩)) fun v hv => hφP v hv
  obtain ⟨em, h7, h8⟩ := exists_coords_one ((Sum.inl 0, 2) : (ℤ ⊕ ℕ) × Fin 3)
    (φ := φ.comp Vm.subtype) (fun h => hb2 (LinearMap.congr_fun h ⟨b, (hVm b).2 hb1⟩))
  obtain ⟨ev, h9, h10, h11, h12⟩ := exists_coords_involution h2 T hT hVp hVm h3 h7
  refine ⟨ev, h9, h10, LinearMap.ext fun v => ?_, fun v hv n i b => ?_, fun v hv m i b => ?_⟩
  · have h14 : v = (2 : k)⁻¹ • (v + T v) + (2 : k)⁻¹ • (v - T v) := by
      rw [← smul_add, add_add_sub_cancel, ← two_smul k v, smul_smul, inv_mul_cancel₀ h2, one_smul]
    have h15 : (2 : k)⁻¹ • (v + T v) ∈ Vp := Vp.smul_mem _ ((hVp _).2 (by
      rw [map_add, hT, add_comm]))
    have h16 : (2 : k)⁻¹ • (v - T v) ∈ Vm := Vm.smul_mem _ ((hVm _).2 (by
      rw [map_sub, hT, neg_sub]))
    have h17 := h11 (Sum.inl 0, 2) 1 ⟨_, h15⟩
    have h18 := h12 (Sum.inl 0, 2) ⟨_, h16⟩
    rw [h4] at h17
    rw [h8] at h18
    conv_lhs => rw [h14, map_add, h17, h18]
    conv_rhs => rw [h14, map_add]
    rfl
  · exact (h11 (Sum.inl n, i) b ⟨v, (hVp v).2 (hPT v hv)⟩).trans (h5 _ hv _ _)
  · exact (h11 (Sum.inr m, i) b ⟨v, (hVp v).2 (hPT v hv)⟩).trans
      (h6 ⟨⟨v, (hVp v).2 (hPT v hv)⟩, hv⟩ _ _)

end InnerAutomorphismsNotClosed
