import Conjectures.L1SumsPackingConstant.Basic
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.SetTheory.Cardinal.Finsupp
import Mathlib.SetTheory.Ordinal.Basic
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic

/-!
# The space `ℓ₁(ι)` and the transfinite recursion

`L1 ι` is Mathlib's `ℓ₁` space of real families on an index type `ι`. This module proves that
norms add when an unused coordinate is changed, that finitely supported rational families are
dense, and the recursion that both upper bounds use. The recursion runs over a well-order of `ι`
whose initial segments have smaller cardinality than `ι`.
-/

open Cardinal Set

namespace L1SumsPackingConstant

universe u v

/-- The real Banach space `ℓ₁(ι)`. -/
abbrev L1 (ι : Type*) := lp (fun _ : ι => ℝ) 1

section L1

variable {ι : Type u}

/-- The set of nonzero coordinates. -/
def supp (y : L1 ι) : Set ι := Function.support (y : ι → ℝ)

theorem mem_supp {y : L1 ι} {β : ι} : β ∈ supp y ↔ y β ≠ 0 := Iff.rfl

theorem notMem_supp {y : L1 ι} {β : ι} : β ∉ supp y ↔ y β = 0 := by
  simp [mem_supp]

theorem supp_zero : supp (0 : L1 ι) = ∅ := by
  ext; simp [mem_supp]

theorem supp_add (x y : L1 ι) : supp (x + y) ⊆ supp x ∪ supp y := by
  intro β h
  by_contra hc
  simp only [mem_union, not_or, notMem_supp] at hc
  exact notMem_supp.2 (by simp [hc.1, hc.2]) h

theorem supp_neg (x : L1 ι) : supp (-x) = supp x := by
  ext; simp [mem_supp]

theorem l1_norm_eq (y : L1 ι) : ‖y‖ = ∑' i, ‖y i‖ := by
  rw [lp.norm_eq_tsum_rpow (by simp) y]; simp

theorem l1_summable (y : L1 ι) : Summable fun i => ‖y i‖ := by
  simpa using (lp.hasSum_norm (by simp) y).summable

variable [DecidableEq ι]

/-- The multiple `a • e_β` of a unit vector of `ℓ₁(ι)`. -/
noncomputable def unit (β : ι) (a : ℝ) : L1 ι := lp.single 1 β a

theorem unit_apply_self (β : ι) (a : ℝ) : unit β a β = a := by simp [unit]

theorem unit_apply_ne {β i : ι} (h : i ≠ β) (a : ℝ) : unit β a i = 0 := by
  simp [unit, h]

theorem zsmul_unit (n : ℤ) (β : ι) (a : ℝ) : n • unit β a = unit β (n * a) := by
  ext i
  by_cases h : i = β
  · subst h
    simp [unit_apply_self]
  · simp [unit_apply_ne h]

/-- Norms add if the coordinate `β` of `y` is zero. -/
theorem norm_unit_add {y : L1 ι} {β : ι} (h : y β = 0) (a : ℝ) :
    ‖unit β a + y‖ = |a| + ‖y‖ := by
  rw [l1_norm_eq, l1_norm_eq, (l1_summable (unit β a + y)).tsum_eq_add_tsum_ite β]
  congr 1
  · simp [unit_apply_self, h]
  · refine tsum_congr fun i => ?_
    by_cases hi : i = β
    · simp [hi, h]
    · simp [hi, unit_apply_ne hi]

/-- The norm of `d + n • (q + a • e_β)` if `d` and `q` do not use the coordinate `β`. -/
theorem norm_add_zsmul {d q : L1 ι} {β : ι} (hd : d β = 0) (hq : q β = 0) (n : ℤ) (a : ℝ) :
    ‖d + n • (q + unit β a)‖ = |(n : ℝ)| * |a| + ‖n • q + d‖ := by
  have h : d + n • (q + unit β a) = unit β (n * a) + (n • q + d) := by
    rw [smul_add, zsmul_unit]; abel
  have h0 : (n • q + d) β = 0 := by
    change n • q β + d β = 0
    rw [hq, hd, smul_zero, add_zero]
  rw [h, norm_unit_add h0, abs_mul]

theorem supp_add_unit (y : L1 ι) (β : ι) (a : ℝ) : supp (y + unit β a) ⊆ insert β (supp y) := by
  refine (supp_add _ _).trans ?_
  rintro i (hi | hi)
  · exact Or.inr hi
  · refine Or.inl ?_
    by_contra h
    exact notMem_supp.2 (unit_apply_ne h a) hi

/-- A finitely supported rational family as an element of `ℓ₁(ι)`. -/
noncomputable def ofRat : (ι →₀ ℚ) →+ L1 ι :=
  Finsupp.liftAddHom fun β => (lp.singleAddMonoidHom (E := fun _ : ι => ℝ) 1 β).comp
    (Rat.castHom ℝ).toAddMonoidHom

theorem ofRat_single (β : ι) (q : ℚ) : ofRat (Finsupp.single β q) = unit β (q : ℝ) := by
  simp [ofRat, unit]

theorem ofRat_supp (g : ι →₀ ℚ) : (supp (ofRat g)).Finite := by
  induction g using Finsupp.induction_linear with
  | zero => simp [supp_zero]
  | add f g hf hg => rw [map_add]; exact (hf.union hg).subset (supp_add _ _)
  | single β q =>
    rw [ofRat_single]
    have := supp_add_unit 0 β (q : ℝ)
    rw [zero_add, supp_zero] at this
    exact ((finite_empty).insert β).subset this

theorem dense_ofRat : DenseRange (ofRat : (ι →₀ ℚ) → L1 ι) := by
  have h1 : ∀ (β : ι) (r : ℝ), unit β r ∈ (ofRat (ι := ι)).range.topologicalClosure := by
    intro β r
    have hc : Continuous fun r : ℝ => unit β r :=
      (lp.isometry_single (E := fun _ : ι => ℝ) (p := 1) β).continuous
    have : MapsTo (fun r : ℝ => unit β r) (closure (range ((↑) : ℚ → ℝ)))
        (closure ((ofRat (ι := ι)).range : Set (L1 ι))) := by
      refine MapsTo.closure ?_ hc
      rintro _ ⟨q, rfl⟩
      exact ⟨Finsupp.single β q, ofRat_single β q⟩
    exact this (Rat.denseRange_cast r)
  intro y
  have h2 : y ∈ (ofRat (ι := ι)).range.topologicalClosure := by
    have hs := lp.hasSum_single (E := fun _ : ι => ℝ) (p := 1) (by simp) y
    refine (AddSubgroup.isClosed_topologicalClosure _).mem_of_tendsto hs ?_
    exact Filter.Eventually.of_forall fun s => sum_mem fun i _ => h1 i (y i)
  exact h2

end L1

/-- An infinite type `ι` maps onto all pairs of a finitely supported rational family on `ι` and an
element of a type with at most `#ι` elements. -/
theorem exists_surjective_pairs {ι : Type u} [Infinite ι] {T : Type v} [Nonempty T]
    (h : lift.{u} #T ≤ lift.{v} #ι) :
    ∃ g : ι → (ι →₀ ℚ) × T, Function.Surjective g := by
  have h1 : lift.{u} #((ι →₀ ℚ) × T) ≤ lift.{max u v} #ι := by
    have h2 : #(ι →₀ ℚ) = #ι := by simp
    have h3 : ℵ₀ ≤ lift.{v} #ι := by simp
    rw [mk_prod, h2, lift_mul, lift_lift, lift_lift]
    refine (mul_le_mul' le_rfl ?_).trans (mul_eq_self ?_).le
    · exact h.trans_eq (congrFun lift_umax.{u, v}.symm #ι)
    · simp
  obtain ⟨e⟩ := lift_mk_le'.1 h1
  exact ⟨Function.invFun e, Function.invFun_surjective e.injective⟩

/-- If a 2-separated subgroup comes within distance `c` of every point of a dense family, then
`gammaStar` is at most `c`. -/
theorem gammaStar_le_of_dense {X : Type*} [NormedAddCommGroup X] {κ : Type*} {c : ℝ} (hc : 0 < c)
    (Q : κ → X) (hQ : ∀ x, ∀ ε > 0, ∃ i, ‖x - Q i‖ ≤ ε) (D : AddSubgroup X)
    (hD : ∀ x ∈ D, x ≠ 0 → 2 ≤ ‖x‖) (h : ∀ i, ∃ d ∈ D, ‖Q i - d‖ ≤ c) :
    gammaStar X ≤ ENNReal.ofReal c := by
  refine gammaStar_le hc D (twoSeparated_subgroup hD) fun ε hε x => ?_
  obtain ⟨i, hi⟩ := hQ x ε hε
  obtain ⟨d, hd, hdc⟩ := h i
  refine ⟨d, hd, ?_⟩
  have := norm_sub_le_norm_sub_add_norm_sub x (Q i) d
  linarith

/-- The cardinality step of the recursion. Fewer than `#ι` finite subsets of an infinite type
`ι` and one more finite set do not cover `ι`. -/
theorem exists_fresh {ι : Type u} [Infinite ι] {J : Set ι} (hJ : #J < #ι) (A : ι → Set ι)
    (hA : ∀ j, (A j).Finite) (B : Set ι) (hB : B.Finite) :
    ∃ β, β ∉ B ∧ ∀ j ∈ J, β ∉ A j := by
  by_contra! hc
  have hcov : (univ : Set ι) ⊆ B ∪ ⋃ j ∈ J, A j := by
    intro β _
    by_cases h : β ∈ B
    · exact Or.inl h
    · obtain ⟨j, hj, h⟩ := hc β h
      exact Or.inr (mem_biUnion hj h)
  have hι : ℵ₀ ≤ #ι := aleph0_le_mk ι
  have h1 : #(⋃ j ∈ J, A j : Set ι) < #ι := by
    rcases J.finite_or_infinite with hf | hf
    · exact (hf.biUnion fun j _ => hA j).lt_aleph0.trans_le hι
    · have : Infinite J := hf.to_subtype
      refine (mk_biUnion_le A J).trans_lt ?_
      refine (mul_le_mul_right (ciSup_le' fun j : J => (hA j).lt_aleph0.le) _).trans_lt ?_
      rwa [mul_aleph0_eq (aleph0_le_mk J)]
  have h2 := (mk_le_mk_of_subset hcov).trans (mk_union_le _ _)
  rw [mk_univ] at h2
  exact absurd h2 (not_le.2 (add_lt_of_lt hι (hB.lt_aleph0.trans_le hι) h1))

/-- **The recursion.** `Good` is a property of subgroups that holds for the trivial subgroup and
passes to directed unions. Suppose that a good subgroup and a point `q` at distance at least `R`
from it, with a common unused index `β`, always allow a new generator at distance at most `R`
from `q`. Then for every family `Q` of `#ι` points with finite supports there is a good subgroup
that comes within distance `R` of every `Q i`. -/
theorem exists_good_subgroup {X : Type v} [NormedAddCommGroup X] {ι : Type u} [Infinite ι]
    (sp : X → Set ι) (sp0 : sp 0 = ∅) (sp_add : ∀ x y, sp (x + y) ⊆ sp x ∪ sp y)
    (sp_neg : ∀ x, sp (-x) = sp x) (Good : AddSubgroup X → Prop) (bot : Good ⊥)
    (dir : ∀ c : Set (AddSubgroup X), c.Nonempty → DirectedOn (· ≤ ·) c → (∀ D ∈ c, Good D) →
      Good (sSup c))
    (R : ℝ)
    (step : ∀ (D : AddSubgroup X) (q : X) (β : ι), Good D → (∀ d ∈ D, R ≤ ‖q - d‖) →
      β ∉ sp q → (∀ d ∈ D, β ∉ sp d) →
      ∃ P, sp P ⊆ insert β (sp q) ∧ ‖q - P‖ ≤ R ∧ Good (D ⊔ AddSubgroup.zmultiples P))
    (Q : ι → X) (hQ : ∀ i, (sp (Q i)).Finite) :
    ∃ D : AddSubgroup X, Good D ∧ ∀ i, ∃ d ∈ D, ‖Q i - d‖ ≤ R := by
  classical
  obtain ⟨_, _, hord⟩ := exists_ord_eq_type_lt ι
  -- the condition on the next generator `P`, given the subgroup `D` of the earlier ones
  let Ok : AddSubgroup X → ι → X → Prop := fun D i P =>
    (sp P).Finite ∧ Good (D ⊔ AddSubgroup.zmultiples P) ∧
      ∃ d ∈ D ⊔ AddSubgroup.zmultiples P, ‖Q i - d‖ ≤ R
  let F : (i : ι) → ((j : ι) → j < i → X) → X := fun i ih =>
    if h : ∃ P, Ok (AddSubgroup.closure {x | ∃ j, ∃ hj : j < i, ih j hj = x}) i P
    then h.choose else 0
  let P : ι → X := wellFounded_lt.fix F
  let E : ι → AddSubgroup X := fun i => AddSubgroup.closure (P '' Iio i)
  have hP : ∀ i, (∃ p, Ok (E i) i p) → Ok (E i) i (P i) := by
    intro i h
    have hE : AddSubgroup.closure {x | ∃ j, ∃ _ : j < i, P j = x} = E i := by
      congr 1; ext x; simp
    have h1 : P i = F i fun j _ => P j := wellFounded_lt.fix_eq F i
    rw [← hE] at h ⊢
    rw [h1]
    simp only [F]
    rw [dite_eq_left h]
    exact h.choose_spec
  let D : ι → AddSubgroup X := fun i => AddSubgroup.closure (P '' Iic i)
  have hDE : ∀ i, E i ⊔ AddSubgroup.zmultiples (P i) = D i := by
    intro i
    rw [AddSubgroup.zmultiples_eq_closure, ← AddSubgroup.closure_union]
    congr 1
    rw [← image_singleton, ← image_union, Iio_union_right]
  have hDmono : Monotone D := fun i j hij =>
    AddSubgroup.closure_mono (image_mono (Iic_subset_Iic.2 hij))
  -- a union of the subgroups `D j` over a nonempty set of indices is good
  have hun : ∀ J : Set ι, J.Nonempty → (∀ j ∈ J, Good (D j)) → Good (sSup (D '' J)) := by
    intro J hJ hg
    refine dir _ (hJ.image D) ?_ (by rintro _ ⟨j, hj, rfl⟩; exact hg j hj)
    exact (hDmono.isChain_image (fun a _ b _ _ => le_total a b)).directedOn
  have main : ∀ i, Ok (E i) i (P i) := by
    intro i
    induction i using WellFoundedLT.induction with
    | _ i ih =>
    refine hP i ?_
    have hEg : Good (E i) := by
      rcases (Iio i).eq_empty_or_nonempty with h | h
      · simp only [E, h, image_empty, AddSubgroup.closure_empty]; exact bot
      · have h1 : E i = sSup (D '' Iio i) := by
          apply le_antisymm
          · refine (AddSubgroup.closure_le _).2 ?_
            rintro _ ⟨j, hj, rfl⟩
            exact (le_sSup (mem_image_of_mem D hj) : D j ≤ _)
              (AddSubgroup.subset_closure (mem_image_of_mem P self_mem_Iic))
          · refine sSup_le ?_
            rintro _ ⟨j, hj, rfl⟩
            exact AddSubgroup.closure_mono (image_mono (Iic_subset_Iio.2 hj))
        rw [h1]
        refine hun _ h fun j hj => ?_
        rw [← hDE]; exact (ih j hj).2.1
    by_cases hcov : ∃ d ∈ E i, ‖Q i - d‖ ≤ R
    · refine ⟨0, by simp [sp0], ?_, ?_⟩
      · simpa using hEg
      · simpa using hcov
    · push Not at hcov
      obtain ⟨β, hβ, hβ'⟩ := exists_fresh (mk_Iio_lt i hord)
        (fun j => if j < i then sp (P j) else ∅)
        (fun j => by split_ifs with h; exacts [(ih j h).1, finite_empty])
        (sp (Q i)) (hQ i)
      have hβE : ∀ d ∈ E i, β ∉ sp d := by
        intro d hd
        induction hd using AddSubgroup.closure_induction with
        | mem x hx =>
          obtain ⟨j, hj, rfl⟩ := hx
          simpa [mem_Iio.1 hj] using hβ' j hj
        | zero => simp [sp0]
        | add x y _ _ hx hy => exact fun h => (sp_add x y h).elim hx hy
        | neg x _ hx => rwa [sp_neg]
      obtain ⟨p, hp1, hp2, hp3⟩ := step (E i) (Q i) β hEg (fun d hd => (hcov d hd).le) hβ hβE
      exact ⟨p, ((hQ i).insert β).subset hp1, hp3, p,
        (le_sup_right : _ ≤ E i ⊔ _) (AddSubgroup.mem_zmultiples p), hp2⟩
  refine ⟨sSup (D '' univ), hun _ univ_nonempty fun j _ => ?_, fun i => ?_⟩
  · rw [← hDE]; exact (main j).2.1
  · obtain ⟨d, hd, hdR⟩ := (main i).2.2
    rw [hDE] at hd
    exact ⟨d, (le_sSup (mem_image_of_mem D (mem_univ i)) : D i ≤ _) hd, hdR⟩

end L1SumsPackingConstant
