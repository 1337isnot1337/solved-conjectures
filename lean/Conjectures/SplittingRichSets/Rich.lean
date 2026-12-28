import Conjectures.SplittingRichSets.Families
import Mathlib.Algebra.Group.Submonoid.Membership
import Mathlib.Algebra.Group.WithOne.Basic
import Mathlib.Algebra.GroupWithZero.WithZero
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Fold
import Mathlib.SetTheory.Cardinal.Free

/-!
# Combinatorially rich and thick sets in a commutative semigroup

Definitions, covers of the semigroup by solution sets `{x | s + x = t}`, and the avoidance of small
sets of points (Sections 1 to 3 of the written proof). Cancellation is never assumed.
-/

open Cardinal Set

universe u

namespace SplittingRichSets

variable {S : Type u} [AddCommSemigroup S]

/-- The element `a + ∑ t ∈ H, f t` of a commutative semigroup, which need not have a zero. -/
def shiftSum {ρ : Type*} (a : S) (f : ρ → S) (H : Finset ρ) : S := H.fold (· + ·) a f

/-- `T` is thick: it contains a translate of each nonempty finite set. -/
def Thick (T : Set S) : Prop := ∀ F : Finset S, F.Nonempty → ∃ a, ∀ x ∈ F, a + x ∈ T

/-- Every `R` by `k` array has a nonempty set `H` of rows whose column sums all land in `A` after
a common shift `a`. -/
def RowBound (A : Set S) (k R : ℕ) : Prop :=
  ∀ x : Fin R → Fin k → S, ∃ (a : S) (H : Finset (Fin R)), H.Nonempty ∧
    ∀ j, shiftSum a (fun t => x t j) H ∈ A

/-- `A` is combinatorially rich (CR). -/
def IsCR (A : Set S) : Prop := ∀ k, 1 ≤ k → ∃ R, 1 ≤ R ∧ RowBound A k R

variable (S) in
/-- The least cardinality `μ` of a thick set. -/
noncomputable def thickNumber : Cardinal.{u} := sInf {c | ∃ T : Set S, Thick T ∧ #T = c}

/-! ### Shifted sums -/

section shiftSum

variable {ρ : Type*}

/-- `shiftSum` is the usual sum in the monoid obtained by adjoining a zero. -/
theorem coe_shiftSum (a : S) (f : ρ → S) (H : Finset ρ) :
    ((shiftSum a f H : S) : WithZero S) = a + ∑ t ∈ H, (f t : WithZero S) := by
  classical
  induction H using Finset.induction_on with
  | empty => simp [shiftSum]
  | insert t H ht ih =>
    rw [shiftSum, Finset.fold_insert ht, Finset.sum_insert ht, WithZero.coe_add, ← shiftSum, ih]
    abel

theorem shiftSum_insert [DecidableEq ρ] (a : S) (f : ρ → S) {t : ρ} {H : Finset ρ} (ht : t ∉ H) :
    shiftSum a f (insert t H) = f t + shiftSum a f H := Finset.fold_insert ht

theorem shiftSum_eq_iff {a b : S} {f g : ρ → S} {H K : Finset ρ} :
    shiftSum a f H = shiftSum b g K ↔
      (a : WithZero S) + ∑ t ∈ H, (f t : WithZero S) = b + ∑ t ∈ K, (g t : WithZero S) := by
  rw [← coe_shiftSum, ← coe_shiftSum, WithZero.coe_inj]

theorem shiftSum_add (a : S) (d f : ρ → S) (H : Finset ρ) :
    shiftSum a (fun t => d t + f t) H = shiftSum (shiftSum a d H) f H := by
  rw [shiftSum_eq_iff, coe_shiftSum]
  simp only [WithZero.coe_add, Finset.sum_add_distrib]
  abel

theorem shiftSum_union [DecidableEq ρ] (a : S) (f : ρ → S) {H K : Finset ρ} (h : Disjoint H K) :
    shiftSum a f (H ∪ K) = shiftSum (shiftSum a f H) f K := by
  rw [shiftSum_eq_iff, coe_shiftSum, Finset.sum_union h]
  abel

theorem shiftSum_shift (a b : S) (f : ρ → S) (H : Finset ρ) :
    shiftSum (b + a) f H = b + shiftSum a f H := by
  rw [← WithZero.coe_inj, WithZero.coe_add, coe_shiftSum, coe_shiftSum, WithZero.coe_add]
  abel

end shiftSum

/-! ### Elementary properties -/

theorem RowBound.mono {A B : Set S} (h : A ⊆ B) {k R : ℕ} (hA : RowBound A k R) :
    RowBound B k R := fun x => by
  obtain ⟨a, H, hH, h1⟩ := hA x
  exact ⟨a, H, hH, fun j => h (h1 j)⟩

theorem IsCR.mono {A B : Set S} (h : A ⊆ B) (hA : IsCR A) : IsCR B := fun k hk => by
  obtain ⟨R, hR, h1⟩ := hA k hk
  exact ⟨R, hR, h1.mono h⟩

theorem IsCR.nonempty [Nonempty S] {A : Set S} (h : IsCR A) : A.Nonempty := by
  obtain ⟨R, -, h1⟩ := h 1 le_rfl
  obtain ⟨a, H, -, h2⟩ := h1 fun _ _ => Classical.arbitrary S
  exact ⟨_, h2 0⟩

theorem not_isCR_empty [Nonempty S] : ¬ IsCR (∅ : Set S) := fun h => not_nonempty_empty h.nonempty

theorem Thick.isCR {T : Set S} (h : Thick T) : IsCR T := fun k hk => by
  classical
  refine ⟨1, le_rfl, fun x => ?_⟩
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  obtain ⟨a, ha⟩ := h (Finset.univ.image (x 0)) (Finset.univ_nonempty.image _)
  refine ⟨a, {0}, Finset.singleton_nonempty _, fun j => ?_⟩
  rw [shiftSum, Finset.fold_singleton, add_comm]
  exact ha _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))

/-- In an infinite semigroup it is enough to test arrays with distinct columns. -/
theorem rowBound_iff_injective [Infinite S] {A : Set S} {k R : ℕ} (hR : 1 ≤ R) :
    RowBound A k R ↔ ∀ x : Fin R → Fin k → S, (Function.Injective fun j t => x t j) →
      ∃ (a : S) (H : Finset (Fin R)), H.Nonempty ∧ ∀ j, shiftSum a (fun t => x t j) H ∈ A := by
  classical
  refine ⟨fun h x _ => h x, fun h x => ?_⟩
  have : Nonempty (Fin R) := ⟨⟨0, hR⟩⟩
  obtain ⟨t, ht, hc⟩ := Infinite.exists_superset_card_eq
    (Finset.univ.image fun (j : Fin k) (t : Fin R) => x t j) k
    (Finset.card_image_le.trans (by simp))
  let e : t ≃ Fin k := t.equivFinOfCardEq hc
  obtain ⟨a, H, hH, h1⟩ := h (fun i j => (e.symm j).1 i) fun j j' hj =>
    e.symm.injective (Subtype.ext hj)
  refine ⟨a, H, hH, fun j => ?_⟩
  have := h1 (e ⟨fun t => x t j, ht (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩)
  simpa using this

/-- Tests with entries in a thick set suffice. -/
theorem RowBound.of_thick {T A : Set S} (hT : Thick T) {k R : ℕ} (hk : 1 ≤ k)
    (h : ∀ x : Fin R → Fin k → T, ∃ (a : S) (H : Finset (Fin R)), H.Nonempty ∧
      ∀ j, shiftSum a (fun t => (x t j : S)) H ∈ A) : RowBound A k R := fun x => by
  classical
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  choose d hd using fun t => hT (Finset.univ.image (x t)) (Finset.univ_nonempty.image _)
  obtain ⟨a, H, hH, h1⟩ := h fun t j =>
    ⟨d t + x t j, hd t _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩
  exact ⟨shiftSum a d H, H, hH, fun j => by rw [← shiftSum_add]; exact h1 j⟩

/-! ### The thick number and covers by solution sets -/

theorem thick_univ : Thick (univ : Set S) := fun _ hF => ⟨hF.choose, fun _ _ => mem_univ _⟩

variable (S) in
theorem exists_thick : ∃ T : Set S, Thick T ∧ #T = thickNumber S :=
  csInf_mem (s := {c | ∃ T : Set S, Thick T ∧ #T = c}) ⟨_, univ, thick_univ, rfl⟩

theorem Thick.thickNumber_le {T : Set S} (h : Thick T) : thickNumber S ≤ #T :=
  csInf_le' ⟨T, h, rfl⟩

variable (S) in
theorem thickNumber_le_mk : thickNumber S ≤ #S := by
  simpa using (thick_univ (S := S)).thickNumber_le

/-- The solution sets `{x | s + x = t}`, `(s, t) ∈ C`, cover the semigroup. -/
def Covers (C : Set (S × S)) : Prop := ∀ x, ∃ p ∈ C, p.1 + x = p.2

theorem Thick.covers {T : Set S} (h : Thick T) : Covers (T ×ˢ T) := fun x => by
  classical
  obtain ⟨a, ha⟩ := h {x, x + x} (by simp)
  refine ⟨(a + x, a + (x + x)), ⟨ha _ (by simp), ha _ (by simp)⟩, ?_⟩
  exact add_assoc a x x

/-- A finite cover gives a finite translate of the whole semigroup. -/
theorem Covers.exists_finite_range [Nonempty S] {C : Set (S × S)} (hC : Covers C)
    (hf : C.Finite) : ∃ w : S, (range (w + ·)).Finite := by
  classical
  lift C to Finset (S × S) using hf
  obtain ⟨p₀, hp₀, -⟩ := hC (Classical.arbitrary S)
  have hp₀ : p₀ ∈ C := hp₀
  refine ⟨shiftSum p₀.1 Prod.fst (C.erase p₀), ?_⟩
  have hw : ((shiftSum p₀.1 Prod.fst (C.erase p₀) : S) : WithZero S) =
      ∑ p ∈ C, (p.1 : WithZero S) := by
    rw [coe_shiftSum, Finset.add_sum_erase C (fun p => (p.1 : WithZero S)) hp₀]
  refine Set.Finite.of_finite_image ((C.finite_toSet.image fun p =>
    (p.2 : WithZero S) + ∑ q ∈ C.erase p, (q.1 : WithZero S)).subset ?_)
    (f := ((↑) : S → WithZero S)) WithZero.coe_injective.injOn
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
  obtain ⟨p, hp, hpx⟩ := hC x
  refine ⟨p, hp, ?_⟩
  beta_reduce
  rw [WithZero.coe_add, hw, ← Finset.add_sum_erase C (fun p => (p.1 : WithZero S)) hp, ← hpx,
    WithZero.coe_add]
  abel

theorem thick_range_add (w : S) : Thick (range (w + ·)) := fun _ _ => ⟨w, fun x _ => ⟨x, rfl⟩⟩

theorem Covers.exists_thick {C : Set (S × S)} (hC : Covers C) (hi : ℵ₀ ≤ #C) :
    ∃ T : Set S, Thick T ∧ #T ≤ #C := by
  classical
  let G : Set (WithZero S) := (fun p : S × S => (p.1 : WithZero S)) '' C ∪
    (fun p : S × S => (p.2 : WithZero S)) '' C
  refine ⟨{x | (x : WithZero S) ∈ AddSubmonoid.closure G}, fun F hF => ?_, ?_⟩
  · choose p hp hpx using hC
    obtain ⟨x₀, hx₀⟩ := hF
    refine ⟨shiftSum (p x₀).1 (fun x => (p x).1) (F.erase x₀), fun x hx => ?_⟩
    have hw : ((shiftSum (p x₀).1 (fun x => (p x).1) (F.erase x₀) : S) : WithZero S) =
        ∑ x ∈ F, ((p x).1 : WithZero S) := by
      rw [coe_shiftSum, Finset.add_sum_erase F (fun x => ((p x).1 : WithZero S)) hx₀]
    have : ((shiftSum (p x₀).1 (fun x => (p x).1) (F.erase x₀) + x : S) : WithZero S) =
        (p x).2 + ∑ y ∈ F.erase x, ((p y).1 : WithZero S) := by
      rw [WithZero.coe_add, hw, ← Finset.add_sum_erase F (fun x => ((p x).1 : WithZero S)) hx,
        ← hpx x, WithZero.coe_add]
      abel
    rw [mem_ofPred_eq, this]
    exact add_mem (AddSubmonoid.subset_closure (Or.inr ⟨_, hp x, rfl⟩))
      (sum_mem fun y _ => AddSubmonoid.subset_closure (Or.inl ⟨_, hp y, rfl⟩))
  · have hG : #G ≤ #C := (mk_union_le _ _).trans
      ((add_le_add mk_image_le mk_image_le).trans_eq (add_eq_self hi))
    have h1 : #(AddSubmonoid.closure G : Set (WithZero S)) ≤ #C := by
      rw [AddSubmonoid.closure_eq_mrange, AddMonoidHom.coe_mrange]
      exact mk_range_le.trans ((mk_list_le_max G).trans (max_le hi hG))
    exact (mk_preimage_of_injective _ _ WithZero.coe_injective).trans h1

/-- A thick set with fewer than `τ` elements exists if and only if fewer than `τ` solution sets
cover the semigroup (Section 2). -/
theorem thickNumber_lt_iff [Nonempty S] {τ : Cardinal.{u}} (hτ : ℵ₀ ≤ τ) :
    thickNumber S < τ ↔ ∃ C : Set (S × S), Covers C ∧ #C < τ := by
  constructor
  · intro h
    obtain ⟨T, hT, hc⟩ := SplittingRichSets.exists_thick S
    refine ⟨_, hT.covers, ?_⟩
    rw [mk_setProd, hc]
    exact mul_lt_of_lt hτ h h
  · rintro ⟨C, hC, h⟩
    rcases lt_or_ge #C ℵ₀ with hf | hi
    · obtain ⟨w, hw⟩ := hC.exists_finite_range (lt_aleph0_iff_set_finite.1 hf)
      exact ((thick_range_add w).thickNumber_le.trans_lt
        (lt_aleph0_iff_set_finite.2 hw)).trans_le hτ
    · obtain ⟨T, hT, hc⟩ := hC.exists_thick hi
      exact (hT.thickNumber_le.trans hc).trans_lt h

/-! ### Avoiding small sets -/

/-- Fewer than `μ` equations `s + u = q` can be violated simultaneously. -/
theorem exists_avoid [Nonempty S] (hμ : ℵ₀ ≤ thickNumber S) (C : Set (S × S))
    (hC : #C < thickNumber S) : ∃ u, ∀ p ∈ C, p.1 + u ≠ p.2 := by
  by_contra! h
  exact lt_irrefl _ ((thickNumber_lt_iff hμ).2 ⟨C, h, hC⟩)

/-- The choice of the row shifts `u` in Section 3. -/
theorem exists_rowShifts [Nonempty S] (hμ : ℵ₀ ≤ thickNumber S) {B : Set S}
    (hB : #B < thickNumber S) {ρ : Type} [Finite ρ] {k : ℕ} (x : ρ → Fin k → S) :
    ∃ u : ρ → S, ∀ H : Finset ρ, H.Nonempty → ∀ b ∈ B, ∀ c ∈ B, ∀ i j,
      shiftSum b (fun t => x t j + u t) H ≠ shiftSum c (fun t => x t i) H := by
  classical
  have := Fintype.ofFinite ρ
  suffices h : ∀ P : Finset ρ, ∃ u : ρ → S, ∀ H ⊆ P, H.Nonempty → ∀ b ∈ B, ∀ c ∈ B, ∀ i j,
      shiftSum b (fun t => x t j + u t) H ≠ shiftSum c (fun t => x t i) H by
    obtain ⟨u, hu⟩ := h Finset.univ
    exact ⟨u, fun H => hu H (Finset.subset_univ H)⟩
  intro P
  induction P using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => Classical.arbitrary S, fun H hH hne =>
      absurd (Finset.subset_empty.1 hH) hne.ne_empty⟩
  | insert t₀ P ht₀ ih =>
    obtain ⟨u, hu⟩ := ih
    let J := (B × B) × ULift.{u} ((Fin k × Fin k) × Finset ρ)
    let g : J → S × S := fun q =>
      (shiftSum (q.1.1.1 + x t₀ q.2.down.1.2) (fun t => x t q.2.down.1.2 + u t)
        (q.2.down.2.erase t₀), shiftSum q.1.2.1 (fun t => x t q.2.down.1.1) q.2.down.2)
    have hJ : #(range g) < thickNumber S := by
      refine mk_range_le.trans_lt ?_
      simp only [J, mk_prod, lift_id]
      exact mul_lt_of_lt hμ (mul_lt_of_lt hμ hB hB) ((lt_aleph0_of_finite _).trans_le hμ)
    obtain ⟨v, hv⟩ := exists_avoid hμ _ hJ
    refine ⟨Function.update u t₀ v, fun H hH hne b hb c hc i j heq => ?_⟩
    have hcongr : ∀ K : Finset ρ, t₀ ∉ K →
        shiftSum b (fun t => x t j + Function.update u t₀ v t) K =
          shiftSum b (fun t => x t j + u t) K := fun K hK =>
      Finset.fold_congr fun t ht => by
        rw [Function.update_of_ne (ne_of_mem_of_not_mem ht hK)]
    by_cases ht : t₀ ∈ H
    · have hs : ∑ t ∈ H.erase t₀, ((x t j + Function.update u t₀ v t : S) : WithZero S) =
          ∑ t ∈ H.erase t₀, ((x t j + u t : S) : WithZero S) :=
        Finset.sum_congr rfl fun t ht' => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase ht')]
      refine hv _ ⟨((⟨b, hb⟩, ⟨c, hc⟩), ⟨((i, j), H)⟩), rfl⟩ ?_
      simp only [g]
      rw [← heq, ← WithZero.coe_inj, WithZero.coe_add, coe_shiftSum, coe_shiftSum,
        ← Finset.add_sum_erase H _ ht, Function.update_self, WithZero.coe_add, WithZero.coe_add,
        hs]
      abel
    · refine hu H (fun t h => ?_) hne b hb c hc i j ((hcongr H ht).symm.trans heq)
      exact (Finset.mem_insert.1 (hH h)).resolve_left fun h' => ht (h' ▸ h)

/-- Deleting fewer than `μ` points from `A` does not affect the row bound beyond doubling the number
of columns (Section 3). -/
theorem RowBound.sdiff [Nonempty S] (hμ : ℵ₀ ≤ thickNumber S) {A B : Set S}
    (hB : #B < thickNumber S) {k R : ℕ} (hA : RowBound A (k + k) R) : RowBound (A \ B) k R := by
  intro x
  obtain ⟨u, hu⟩ := exists_rowShifts hμ hB x
  obtain ⟨a, H, hH, h⟩ := hA fun t => Fin.append (x t) fun j => x t j + u t
  have h1 : ∀ j, shiftSum a (fun t => x t j) H ∈ A := fun j => by
    simpa only [Fin.append_left] using h (Fin.castAdd k j)
  have h2 : ∀ j, shiftSum a (fun t => x t j + u t) H ∈ A := fun j => by
    simpa only [Fin.append_right] using h (Fin.natAdd k j)
  by_cases hc : ∀ j, shiftSum a (fun t => x t j) H ∉ B
  · exact ⟨a, H, hH, fun j => ⟨h1 j, hc j⟩⟩
  · push Not at hc
    obtain ⟨i, hi⟩ := hc
    refine ⟨shiftSum a u H, H, hH, fun j => ?_⟩
    have he : shiftSum (shiftSum a u H) (fun t => x t j) H =
        shiftSum a (fun t => x t j + u t) H := by
      rw [← shiftSum_add]; simp only [add_comm]
    rw [he]
    refine ⟨h2 j, fun hj => hu H hH _ hi _ hj i j ?_⟩
    rw [shiftSum_eq_iff, coe_shiftSum, coe_shiftSum]
    simp only [WithZero.coe_add, Finset.sum_add_distrib]
    abel

/-- Below the thick number, deleting points does not destroy richness. -/
theorem IsCR.sdiff [Nonempty S] (hμ : ℵ₀ ≤ thickNumber S) {A B : Set S} (hA : IsCR A)
    (hB : #B < thickNumber S) : IsCR (A \ B) := fun k hk => by
  obtain ⟨R, hR, h⟩ := hA (k + k) (by omega)
  exact ⟨R, hR, h.sdiff hμ hB⟩

/-- The arrays with entries in `T` that have `k` columns and `R k` rows, for some `k ≥ 1`. -/
abbrev Tests (T : Set S) (R : ℕ → ℕ) : Type u := Σ k : {k // 1 ≤ k}, Fin (R k) → Fin k → T

omit [AddCommSemigroup S] in
theorem mk_tests_le {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) {T : Set S} (hT : #T = μ) (R : ℕ → ℕ) :
    #(Tests T R) ≤ μ := by
  rw [mk_sigma]
  refine (sum_le_lift_mk_mul_iSup _).trans (mul_le_of_le hμ ?_ (ciSup_le' fun k => ?_))
  · exact lift_le_aleph0.2 (mk_le_aleph0) |>.trans hμ
  · rw [mk_pi, prod_const, mk_pi, prod_const, hT]
    simp only [lift_uzero, mk_fin, lift_natCast]
    exact (power_le_power_right (power_nat_le hμ)).trans (power_nat_le hμ)

/-- `W` is the set of values of a witness for the test `q`. -/
def IsWitness {T : Set S} {R : ℕ → ℕ} (q : Tests T R) (W : Set S) : Prop :=
  ∃ (a : S) (H : Finset (Fin (R q.1))), H.Nonempty ∧
    W = range fun j => shiftSum a (fun t => (q.2 t j : S)) H

theorem RowBound.exists_witness {A T : Set S} {R : ℕ → ℕ} (q : Tests T R)
    (hA : RowBound A q.1 (R q.1)) :
    ∃ W : Set S, W.Finite ∧ W.Nonempty ∧ W ⊆ A ∧ IsWitness q W := by
  obtain ⟨a, H, hH, h⟩ := hA fun t j => q.2 t j
  have : Nonempty (Fin q.1) := ⟨⟨0, q.1.2⟩⟩
  exact ⟨_, finite_range _, range_nonempty _, by rintro _ ⟨j, rfl⟩; exact h j, a, H, hH, rfl⟩

/-- A set containing witnesses for all tests is CR, with the prescribed row bounds. -/
theorem rowBound_of_witnesses {T : Set S} (hT : Thick T) {R : ℕ → ℕ} {A : Set S}
    (h : ∀ q : Tests T R, ∃ W ⊆ A, IsWitness q W) {k : ℕ} (hk : 1 ≤ k) : RowBound A k (R k) := by
  refine RowBound.of_thick hT hk fun x => ?_
  obtain ⟨_, hWA, a, H, hH, rfl⟩ := h ⟨⟨k, hk⟩, x⟩
  exact ⟨a, H, hH, fun j => hWA ⟨j, rfl⟩⟩

/-- For infinite `μ` a CR set has a CR subset with at most `μ` elements and the same row bounds. -/
theorem exists_small_subset (hμ : ℵ₀ ≤ thickNumber S) {A : Set S} (R : ℕ → ℕ)
    (hA : ∀ k, 1 ≤ k → RowBound A k (R k)) :
    ∃ A' ⊆ A, #A' ≤ thickNumber S ∧ ∀ k, 1 ≤ k → RowBound A' k (R k) := by
  obtain ⟨T, hT, hc⟩ := SplittingRichSets.exists_thick S
  choose W h1 h2 h3 h4 using fun q : Tests T R => (hA q.1 q.1.2).exists_witness q
  refine ⟨⋃ q, W q, iUnion_subset h3, ?_, fun k hk =>
    rowBound_of_witnesses hT (fun q => ⟨W q, subset_iUnion W q, h4 q⟩) hk⟩
  have := mk_biUnion_le_of_le hμ univ W (mk_univ.trans_le (mk_tests_le hμ hc R)) fun q _ =>
    (lt_aleph0_iff_set_finite.2 (h1 q)).le.trans hμ
  simpa using this

/-- Pairwise disjoint finite witnesses, indexed by pairs, such that every transversal choice of
second indices gives a CR set (Section 4). -/
theorem exists_grid [Nonempty S] (hμ : ℵ₀ ≤ thickNumber S) {Ξ : Type u} (hΞ : #Ξ = thickNumber S)
    {A : Set S} (R : ℕ → ℕ) (hA : ∀ k, 1 ≤ k → RowBound A (k + k) (R k)) :
    ∃ W : Ξ × Ξ → Set S, (∀ p, (W p).Finite ∧ (W p).Nonempty ∧ W p ⊆ A) ∧
      (Pairwise fun p q => Disjoint (W p) (W q)) ∧
      ∀ f : Ξ → Ξ, ∀ k, 1 ≤ k → RowBound (⋃ i, W (i, f i)) k (R k) := by
  obtain ⟨T, hT, hc⟩ := SplittingRichSets.exists_thick S
  have : Infinite Ξ := infinite_iff.2 (hΞ ▸ hμ)
  have hne : Nonempty (Tests T R) := by
    obtain ⟨a, ha⟩ := hT {Classical.arbitrary S} (Finset.singleton_nonempty _)
    exact ⟨⟨⟨1, le_rfl⟩, fun _ _ => ⟨_, ha _ (Finset.mem_singleton_self _)⟩⟩⟩
  obtain ⟨g⟩ := (mk_tests_le hμ hc R).trans_eq hΞ.symm
  let e : Ξ → Tests T R := Function.invFun g
  have he : Function.Surjective e := Function.invFun_surjective g.injective
  obtain ⟨W, h1, h2⟩ := grid (Ξ := Ξ) (fun i W => IsWitness (e i) W) A fun i B hB => by
    obtain ⟨W, a, b, c, d⟩ := ((hA (e i).1 (e i).1.2).sdiff hμ (hΞ ▸ hB)).exists_witness (e i)
    exact ⟨W, a, b, c.trans sdiff_subset, d, disjoint_left.2 fun x hx => (c hx).2⟩
  refine ⟨W, fun p => ⟨(h1 p).1, (h1 p).2.1, (h1 p).2.2.1⟩, h2, fun f k hk => ?_⟩
  refine rowBound_of_witnesses hT (fun q => ?_) hk
  obtain ⟨i, rfl⟩ := he q
  exact ⟨_, subset_iUnion (fun i => W (i, f i)) i, (h1 (i, f i)).2.2.2⟩

end SplittingRichSets
