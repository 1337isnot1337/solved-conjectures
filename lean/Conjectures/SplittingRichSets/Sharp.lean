import Conjectures.SplittingRichSets.Finite
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.ZMod.Basic

/-!
# The semigroups that show sharpness

The product of the finite subsets of `U` under union, of `ℕ × Y` with the addition that keeps the
argument of larger first coordinate, and of the integers (Section 7).
-/

open Cardinal Set

universe u

namespace SplittingRichSets

/-- The elements of the product semigroup of Section 7. The point `o` is the label of a tie. -/
@[ext] structure Sharp (U Y : Type u) (o : Y) where
  /-- the finite subset of `U` -/
  fin : Finset U
  /-- the level, a first coordinate in `ℕ × Y` -/
  lev : ℕ
  /-- the label, a second coordinate in `ℕ × Y` -/
  lab : Y
  /-- the integer coordinate -/
  int : ℤ

namespace Sharp

variable {U Y : Type u} {o : Y}

open Classical in
noncomputable instance : Add (Sharp U Y o) where
  add a b := ⟨a.fin ∪ b.fin, max a.lev b.lev,
    if a.lev < b.lev then b.lab else if b.lev < a.lev then a.lab else o, a.int + b.int⟩

open Classical in
theorem add_def (a b : Sharp U Y o) : a + b = ⟨a.fin ∪ b.fin, max a.lev b.lev,
    if a.lev < b.lev then b.lab else if b.lev < a.lev then a.lab else o, a.int + b.int⟩ := rfl

open Classical in
noncomputable instance : AddCommSemigroup (Sharp U Y o) where
  add_assoc a b c := by
    simp only [add_def, Sharp.mk.injEq]
    refine ⟨Finset.union_assoc _ _ _, max_assoc _ _ _, ?_, add_assoc _ _ _⟩
    split_ifs <;> first | rfl | omega
  add_comm a b := by
    simp only [add_def, Sharp.mk.injEq]
    refine ⟨Finset.union_comm _ _, max_comm _ _, ?_, add_comm _ _⟩
    split_ifs <;> first | rfl | omega

/-- The elements as quadruples. -/
def equivProd : Sharp U Y o ≃ Finset U × ℕ × Y × ℤ where
  toFun p := (p.fin, p.lev, p.lab, p.int)
  invFun q := ⟨q.1, q.2.1, q.2.2.1, q.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem mk_lab_le [Infinite U] {ν : Cardinal.{u}} (hU : #U ≤ ν) {Z : Set Y} (hZ : #Z ≤ ν) :
    #{p : Sharp U Y o | p.lab ∈ Z} ≤ ν := by
  have hν : ℵ₀ ≤ ν := (aleph0_le_mk U).trans hU
  have h1 : #{p : Sharp U Y o | p.lab ∈ Z} ≤ #(Finset U × ℕ × Z × ℤ) :=
    mk_le_of_injective (f := fun p => (p.1.fin, p.1.lev, ⟨p.1.lab, p.2⟩, p.1.int)) fun p q h => by
      simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
      exact Subtype.ext (Sharp.ext h.1 h.2.1 h.2.2.1 h.2.2.2)
  refine h1.trans ?_
  simp only [mk_prod, mk_finset_of_infinite, mk_nat, mk_int, lift_aleph0, lift_uzero, lift_id]
  exact mul_le_of_le hν hU (mul_le_of_le hν hν (mul_le_of_le hν hZ hν))

theorem mk_eq [Infinite U] (h : #U ≤ #Y) : #(Sharp U Y o) = #Y := by
  refine le_antisymm ?_ (mk_le_of_injective (f := fun y : Y => (⟨∅, 0, y, 0⟩ : Sharp U Y o))
    fun y z h => congrArg Sharp.lab h)
  have := mk_lab_le (o := o) h (Z := Set.univ) mk_univ.le
  simpa using this

section shiftSum

variable {ρ : Type*} (a : Sharp U Y o) (f g : ρ → Sharp U Y o) (H : Finset ρ)

theorem int_shiftSum : (shiftSum a f H).int = a.int + ∑ t ∈ H, (f t).int := by
  classical
  induction H using Finset.induction_on with
  | empty => simp [shiftSum]
  | insert t H ht ih =>
    rw [shiftSum_insert _ _ ht, Finset.sum_insert ht, add_def]
    simp only [ih]
    ring

theorem le_lev_shiftSum {t : ρ} (ht : t ∈ H) : (f t).lev ≤ (shiftSum a f H).lev := by
  classical
  rw [← Finset.insert_erase ht, shiftSum_insert _ _ (Finset.notMem_erase t H), add_def]
  exact le_max_left _ _

theorem shiftSum_of_lt (h : ∀ t, (f t).lev < a.lev) :
    (shiftSum a f H).lev = a.lev ∧ (shiftSum a f H).lab = a.lab := by
  classical
  induction H using Finset.induction_on with
  | empty => simp [shiftSum]
  | insert t H ht ih =>
    rw [shiftSum_insert _ _ ht, add_def]
    have := h t
    simp only [ih.1, ih.2, this, ite_true]
    exact ⟨max_eq_right this.le, trivial⟩

theorem lab_shiftSum_congr (h : ∀ t, (f t).lev = (g t).lev ∧ (f t).lab = (g t).lab) :
    (shiftSum a f H).lev = (shiftSum a g H).lev ∧
      (shiftSum a f H).lab = (shiftSum a g H).lab := by
  classical
  induction H using Finset.induction_on with
  | empty => simp [shiftSum]
  | insert t H ht ih =>
    rw [shiftSum_insert _ _ ht, shiftSum_insert _ _ ht, add_def, add_def]
    simp only [ih.1, ih.2, (h t).1, (h t).2, true_and]

end shiftSum

theorem thick_lab (y : Y) : Thick {p : Sharp U Y o | p.lab = y} := fun F _ => by
  refine ⟨⟨∅, F.sup lev + 1, y, 0⟩, fun x hx => ?_⟩
  have : x.lev < F.sup lev + 1 := Nat.lt_succ_of_le (Finset.le_sup (f := lev) hx)
  have h' : ¬ F.sup lev + 1 < x.lev := by omega
  simp only [mem_ofPred_eq, add_def, h', this, ite_true, ite_false]

/-- The points with label `y` and integer coordinate divisible by `n` form a CR set. -/
theorem isCR_lab_dvd (y : Y) (n : ℕ) (hn : n ≠ 0) :
    IsCR {p : Sharp U Y o | p.lab = y ∧ (n : ℤ) ∣ p.int} := fun k _ => by
  have : NeZero n := ⟨hn⟩
  refine ⟨Fintype.card (Fin k → ZMod n), Fintype.card_pos, fun x => ?_⟩
  obtain ⟨i, j, hij, hj, h⟩ := exists_pair_eq le_rfl fun m => fun c : Fin k =>
    ∑ t ∈ (interval 0 m : Finset (Fin (Fintype.card (Fin k → ZMod n)))), ((x t c).int : ZMod n)
  let N := Finset.univ.sup fun t => Finset.univ.sup fun c => (x t c).lev
  have hN : ∀ t c, (x t c).lev < N + 1 := fun t c => Nat.lt_succ_of_le
    ((Finset.le_sup (f := fun c => (x t c).lev) (Finset.mem_univ c)).trans
      (Finset.le_sup (f := fun t => Finset.univ.sup fun c => (x t c).lev) (Finset.mem_univ t)))
  refine ⟨⟨∅, N + 1, y, 0⟩, interval i j, interval_nonempty hij hj, fun c => ⟨?_, ?_⟩⟩
  · exact (shiftSum_of_lt _ _ _ fun t => hN t c).2
  · have h1 := congrFun h c
    rw [(interval_split hij.le).1, Finset.sum_union (interval_split hij.le).2, left_eq_add] at h1
    rw [int_shiftSum, zero_add, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sum]
    exact h1

theorem thickNumber_eq [Infinite U] : thickNumber (Sharp U Y o) = #U := by
  classical
  refine le_antisymm ((thick_lab o).thickNumber_le.trans
    (mk_lab_le le_rfl (Z := {o}) ((mk_singleton o).trans_le (one_le_aleph0.trans
      (aleph0_le_mk U))))) ?_
  obtain ⟨T, hT, hc⟩ := exists_thick (Sharp U Y o)
  rw [← hc]
  by_contra! h
  let W : T → Set U := fun p => p.1.fin
  have hW : (⋃ p, W p) = Set.univ := eq_univ_of_forall fun x => by
    obtain ⟨a, ha⟩ := hT {⟨{x}, 0, o, 0⟩} (Finset.singleton_nonempty _)
    refine mem_iUnion.2 ⟨⟨_, ha _ (Finset.mem_singleton_self _)⟩, ?_⟩
    simp [W, add_def]
  have h2 : #(⋃ p, W p : Set U) ≤ max #T ℵ₀ := by
    have := mk_biUnion_le_of_le (le_max_right #T ℵ₀) Set.univ W (mk_univ.trans_le (le_max_left _ _))
      fun p _ => (lt_aleph0_iff_set_finite.2 p.1.fin.finite_toSet).le.trans (le_max_right _ _)
    simpa using this
  rw [hW, mk_univ] at h2
  rcases lt_or_ge #T ℵ₀ with hf | hi
  · have h3 : (⋃ p, W p).Finite := by
      have : Finite T := lt_aleph0_iff_finite.1 hf
      exact finite_iUnion fun p => p.1.fin.finite_toSet
    rw [hW] at h3
    exact infinite_univ h3
  · rw [max_eq_left hi] at h2
    exact h2.not_gt h

/-- If `A` contains at least `τ` disjoint CR sets and the deletion of at most `τ` points destroys
its richness, its optimum is `τ`. -/
theorem destructionNumber_of_family [Nonempty (Sharp U Y o)] {A B : Set (Sharp U Y o)}
    {τ : Cardinal.{u}} {𝒟 : Set (Set (Sharp U Y o))} (h𝒟 : DisjointFamily IsCR A 𝒟)
    (hc : τ ≤ #𝒟) (hB : B ⊆ A) (hB' : ¬ IsCR (A \ B)) (hBτ : #B ≤ τ) :
    destructionNumber A = τ :=
  le_antisymm ((destructionNumber_le hB hB').trans hBτ) (hc.trans h𝒟.mk_le_destructionNumber)

instance : Nonempty (Sharp U Y o) := ⟨⟨∅, 0, o, 0⟩⟩

/-- All infinite values from `μ` to the size of the set occur, among thick sets of any size. -/
theorem exists_thick_with_optimum [Infinite U] {τ l : Cardinal.{u}} (h1 : #U ≤ τ) (h2 : τ ≤ l)
    (h3 : l ≤ #Y) :
    ∃ A : Set (Sharp U Y o), Thick A ∧ #A = l ∧ destructionNumber A = τ := by
  obtain ⟨Y₁, hY₁⟩ := le_mk_iff_exists_set.1 h3
  obtain ⟨Y₀, hY₀₁, hY₀⟩ := le_mk_iff_exists_subset.1 (hY₁ ▸ h2)
  have hτ : ℵ₀ ≤ τ := (aleph0_le_mk U).trans h1
  let B : Set (Sharp U Y o) := {p | p.lab ∈ Y₀}
  let A : Set (Sharp U Y o) := {p | p.lab ∈ Y₀ ∨ p.lev = 1 ∧ p.lab ∈ Y₁}
  have hBA : B ⊆ A := fun p hp => Or.inl hp
  have hne : Nonempty Y₀ := mk_ne_zero_iff.1 (hY₀ ▸ (aleph0_pos.trans_le hτ).ne')
  have hsub : ∀ y : Y₀, {p : Sharp U Y o | p.lab = y} ⊆ A := fun y p hp =>
    Or.inl (show p.lab ∈ Y₀ from (show p.lab = y from hp) ▸ y.2)
  refine ⟨A, fun F hF => ?_, le_antisymm ?_ ?_, ?_⟩
  · obtain ⟨a, ha⟩ := thick_lab (hne.some : Y) F hF
    exact ⟨a, fun x hx => hsub _ (ha x hx)⟩
  · refine (mk_le_mk_of_subset ?_).trans (mk_lab_le (o := o) (h1.trans h2) hY₁.le)
    rintro p (hp | hp)
    · exact hY₀₁ hp
    · exact hp.2
  · rw [← hY₁]
    exact mk_le_of_injective (f := fun y : Y₁ => (⟨⟨∅, 1, y, 0⟩, Or.inr ⟨rfl, y.2⟩⟩ : A))
      fun y z h => Subtype.ext (congrArg (fun p : A => p.1.lab) h)
  · have hfam := DisjointFamily.of_index (I := Y₀) (P := IsCR) (A := A)
      (fun y => {p : Sharp U Y o | p.lab = y}) (fun y => ⟨hsub y, (thick_lab _).isCR⟩)
      (fun y => ⟨⟨∅, 0, y, 0⟩, rfl⟩)
      (fun y z hyz => disjoint_left.2 fun p hp hp' => hyz (Subtype.ext (hp.symm.trans hp')))
    refine destructionNumber_of_family hfam.1 (hfam.2.trans hY₀).ge hBA (fun h => ?_)
      (mk_lab_le h1 hY₀.le)
    obtain ⟨R, -, h⟩ := h 1 le_rfl
    obtain ⟨a, H, ⟨t, ht⟩, h⟩ := h fun _ _ => ⟨∅, 2, o, 0⟩
    have h4 := le_lev_shiftSum a (fun _ => (⟨∅, 2, o, 0⟩ : Sharp U Y o)) H ht
    rcases (h 0).1 with h5 | h5
    · exact (h 0).2 h5
    · rw [h5.1] at h4
      exact absurd h4 (by simp)

/-- A set of countable cofinality graded by small pieces. -/
theorem exists_grading {τ : Cardinal.{u}} (hτ : ℵ₀ ≤ τ) (hcof : τ.ord.cof = ℵ₀) {Z : Type u}
    (hZ : #Z = τ) : ∃ g : Z → ℕ, ∀ n, #{z | g z ≤ n} < τ := by
  classical
  have e : Z ≃ τ.ord.ToType := Classical.choice (Cardinal.eq.1 (by rw [hZ, mk_ord_toType]))
  obtain ⟨s, hs, hsc⟩ := Order.exists_cof_eq τ.ord.ToType
  rw [Ordinal.cof_toType, hcof] at hsc
  obtain ⟨d⟩ := Cardinal.eq.1 (hsc.trans (show ℵ₀ = #(ULift.{u} ℕ) by simp))
  let c : ℕ → τ.ord.ToType := fun n => d.symm ⟨n⟩
  have hc : ∀ x, ∃ n, x ≤ c n := fun x => by
    obtain ⟨y, hy, hxy⟩ := hs x
    refine ⟨(d ⟨y, hy⟩).down, hxy.trans (le_of_eq ?_)⟩
    exact (congrArg Subtype.val (d.symm_apply_apply ⟨y, hy⟩)).symm
  refine ⟨fun z => Nat.find (hc (e z)), fun n => ?_⟩
  have : Nonempty τ.ord.ToType := mk_ne_zero_iff.1 (by
    rw [mk_ord_toType]; exact (aleph0_pos.trans_le hτ).ne')
  obtain ⟨M, hM⟩ := ((Finset.range (n + 1)).image c).exists_le
  have h1 : #(Iic M) < τ := by
    rw [← Iio_insert]
    refine mk_insert_le.trans_lt (add_lt_of_lt hτ ?_ (one_lt_aleph0.trans_le hτ))
    have := Cardinal.mk_Iio_lt M (by rw [mk_ord_toType, Ordinal.type_toType])
    rwa [mk_ord_toType] at this
  refine lt_of_le_of_lt ?_ h1
  refine mk_le_of_injective (f := fun z => (⟨e z.1, ?_⟩ : Iic M)) fun z w h =>
    Subtype.ext (e.injective (congrArg Subtype.val h))
  refine (Nat.find_spec (hc (e z.1))).trans (hM _ (Finset.mem_image_of_mem _ ?_))
  exact Finset.mem_range.2 (Nat.lt_succ_of_le z.2)

/-- Above `μ`, an optimum of countable cofinality need not be attained with a common two-column
row bound. -/
theorem exists_without_common_bound [Infinite U] {τ : Cardinal.{u}} (h1 : #U < τ) (h2 : τ ≤ #Y)
    (hcof : τ.ord.cof = ℵ₀) :
    ∃ A : Set (Sharp U Y o), IsCR A ∧ #A = τ ∧ destructionNumber A = τ ∧
      ∀ 𝒟, DisjointFamily IsCR A 𝒟 → #𝒟 = τ → ¬ ∃ R, ∀ D ∈ 𝒟, RowBound D 2 R := by
  have hτ : ℵ₀ ≤ τ := (aleph0_le_mk U).trans h1.le
  obtain ⟨Z, hZ⟩ := le_mk_iff_exists_set.1 h2
  obtain ⟨g, hg⟩ := exists_grading hτ hcof hZ
  let G : Z → Set (Sharp U Y o) := fun y => {p | p.lab = y ∧ ((g y + 1 : ℕ) : ℤ) ∣ p.int}
  have hG : ∀ y, IsCR (G y) := fun y => isCR_lab_dvd _ _ (Nat.succ_ne_zero _)
  let A : Set (Sharp U Y o) := ⋃ y, G y
  have hfam := DisjointFamily.of_index (P := IsCR) (A := A) G
    (fun y => ⟨subset_iUnion G y, hG y⟩) (fun y => ⟨⟨∅, 0, y, 0⟩, rfl, dvd_zero _⟩)
    (fun y z hyz => disjoint_left.2 fun p hp hp' => hyz (Subtype.ext (hp.1.symm.trans hp'.1)))
  have hAτ : #A ≤ τ := by
    refine (mk_le_mk_of_subset ?_).trans (mk_lab_le (o := o) h1.le hZ.le)
    exact iUnion_subset fun y p hp => (show p.lab ∈ Z from hp.1 ▸ y.2)
  have hne : Nonempty Z := mk_ne_zero_iff.1 (hZ ▸ (aleph0_pos.trans_le hτ).ne')
  have hopt : destructionNumber A = τ := destructionNumber_of_family hfam.1 (hfam.2.trans hZ).ge
    subset_rfl (by simpa using not_isCR_empty) hAτ
  refine ⟨A, (hG hne.some).mono (subset_iUnion G _), le_antisymm hAτ ?_, hopt, ?_⟩
  · exact hopt.ge.trans (destructionNumber_le subset_rfl (by simpa using not_isCR_empty))
  · rintro 𝒟 h𝒟 hc ⟨R, hR⟩
    let Z' : Set Y := Subtype.val '' {z : Z | g z ≤ R}
    have hZ' : #Z' < τ := mk_image_le.trans_lt (hg R)
    have hsmall : #{p : Sharp U Y o | p.lab ∈ Z'} < τ :=
      (mk_lab_le (le_max_left _ _) (le_max_right #U #Z')).trans_lt (max_lt h1 hZ')
    refine hsmall.not_ge (hc.symm.trans_le (h𝒟.mk_le fun D hD => ?_))
    obtain ⟨a, H, hH, h⟩ := hR D hD fun _ j => ⟨∅, 0, o, (j.val : ℤ)⟩
    refine ⟨_, h 0, ?_⟩
    have hA : ∀ j, _ := fun j => mem_iUnion.1 ((h𝒟.1 D hD).1 (h j))
    obtain ⟨y, hy, hy'⟩ := hA 0
    obtain ⟨z, hz, hz'⟩ := hA 1
    have hlab := (lab_shiftSum_congr a (fun _ => (⟨∅, 0, o, ((0 : Fin 2).val : ℤ)⟩ : Sharp U Y o))
      (fun _ => ⟨∅, 0, o, ((1 : Fin 2).val : ℤ)⟩) H fun t => ⟨rfl, rfl⟩).2
    obtain rfl : y = z := Subtype.ext (hy.symm.trans (hlab.trans hz))
    refine ⟨y, ?_, hy.symm⟩
    rw [int_shiftSum] at hy' hz'
    have hd := dvd_sub hz' hy'
    simp only [Fin.val_one, Fin.val_zero, Nat.cast_one, Nat.cast_zero, Finset.sum_const,
      mul_zero, add_zero, add_sub_cancel_left, nsmul_eq_mul, mul_one] at hd
    have h5 := Nat.le_of_dvd hH.card_pos (Int.natCast_dvd_natCast.1 hd)
    have h6 : H.card ≤ R := by simpa using H.card_le_univ
    exact (show g y ≤ R by omega)

end Sharp

end SplittingRichSets
