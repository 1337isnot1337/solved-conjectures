import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The chain of vertex sets

`exists_chain` is the chain `∅ = S 0 ⊆ S 1 ⊆ ...` of Step 2, written with a level `a i` for every
vertex: `S c` is the set of the vertices of level less than `c`.  `gr U S T` is the image of
`U ∩ ℂ^(S ∪ T)` under the restriction to `T`.
-/

open Finset Module

namespace BoundedDegreeComplementRigidity

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The vertices of level less than `c`. -/
def below (a : V → ℕ) (c : ℕ) : Finset V := univ.filter fun i => a i < c

/-- The vertices of level `c`. -/
def block (a : V → ℕ) (c : ℕ) : Finset V := univ.filter fun i => a i = c

@[simp] theorem mem_below {a : V → ℕ} {c : ℕ} {i : V} : i ∈ below a c ↔ a i < c := by simp [below]

@[simp] theorem mem_block {a : V → ℕ} {c : ℕ} {i : V} : i ∈ block a c ↔ a i = c := by simp [block]

theorem below_succ (a : V → ℕ) (c : ℕ) : below a (c + 1) = below a c ∪ block a c := by
  ext i; simp only [mem_below, mem_union, mem_block]; omega

theorem disjoint_below_block (a : V → ℕ) (c : ℕ) : Disjoint (below a c) (block a c) := by
  rw [Finset.disjoint_left]; intro i; simp only [mem_below, mem_block]; omega

theorem exists_chain_aux (g : Finset V → ℝ) (hg : Monotone g) (n : ℕ) :
    ∀ A : Finset V, #(univ \ A) = n → ∀ r : ℝ, 0 ≤ r →
      (∀ T, Disjoint A T → g (A ∪ T) - g A ≤ r * #T) →
      ∃ (a : V → ℕ) (μ : ℕ → ℝ), Antitone μ ∧ (∀ c, 0 ≤ μ c ∧ μ c ≤ r) ∧
        (∀ c, ∀ T ⊆ block a c \ A, g (A ∪ below a c ∪ T) - g (A ∪ below a c) ≤ μ c * #T) ∧
        ∀ c, g (A ∪ below a (c + 1)) - g (A ∪ below a c) = μ c * #(block a c \ A) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro A hA r hr hT
    by_cases hAu : A = univ
    · subst hAu
      refine ⟨fun _ => 0, fun _ => 0, fun _ _ _ => le_rfl, fun _ => ⟨le_rfl, hr⟩, fun c T hT => ?_,
        fun c => ?_⟩
      · have : T = ∅ := by
          rw [← subset_empty]; refine hT.trans ?_
          rw [sdiff_eq_empty_iff_subset.2 (subset_univ _)]
        simp [this]
      · have hu : ∀ S : Finset V, univ ∪ S = univ := fun S => union_eq_left.2 (subset_univ S)
        rw [hu, hu]; simp
    · have hne : (((univ \ A).powerset).filter fun T => T.Nonempty).Nonempty := by
        refine ⟨univ \ A, mem_filter.2 ⟨mem_powerset_self _, ?_⟩⟩
        rw [sdiff_nonempty]
        exact fun h => hAu (univ_subset_iff.1 h)
      obtain ⟨T, hTm, hmax⟩ := exists_max_image _ (fun T => (g (A ∪ T) - g A) / #T) hne
      obtain ⟨hT1, hT2⟩ := mem_filter.1 hTm
      rw [mem_powerset] at hT1
      have hAT : Disjoint A T := disjoint_of_subset_right hT1 disjoint_sdiff
      have hTc : (0 : ℝ) < #T := by exact_mod_cast hT2.card_pos
      set r₀ := (g (A ∪ T) - g A) / #T with hr₀
      have hr0 : 0 ≤ r₀ := div_nonneg (sub_nonneg.2 (hg subset_union_left)) hTc.le
      have hr0r : r₀ ≤ r := (div_le_iff₀ hTc).2 (hT T hAT)
      have heq : g (A ∪ T) - g A = r₀ * #T := (div_mul_cancel₀ _ hTc.ne').symm
      have hall : ∀ T', Disjoint A T' → g (A ∪ T') - g A ≤ r₀ * #T' := by
        intro T' hT'
        rcases T'.eq_empty_or_nonempty with rfl | hne'
        · simp
        · have h1 := hmax T' (mem_filter.2 ⟨mem_powerset.2 (fun i hi => mem_sdiff.2
            ⟨mem_univ _, fun h => Finset.disjoint_left.1 hT' h hi⟩), hne'⟩)
          exact (div_le_iff₀ (by exact_mod_cast hne'.card_pos)).1 h1
      obtain ⟨a, μ, h1, h2, h3, h4⟩ := ih #(univ \ (A ∪ T)) (by
        rw [← hA]
        refine card_lt_card ⟨sdiff_subset_sdiff subset_rfl subset_union_left, fun h => ?_⟩
        obtain ⟨i, hi⟩ := hT2
        have := h (hT1 hi)
        simp [hi] at this) (A ∪ T) rfl r₀ hr0 (by
          intro T' hT'
          rw [disjoint_union_left] at hT'
          have h1 := hall (T ∪ T') (disjoint_union_right.2 ⟨hAT, hT'.1⟩)
          rw [card_union_of_disjoint hT'.2, ← union_assoc] at h1
          push_cast at h1
          linarith)
      let a' : V → ℕ := fun i => if i ∈ T then 0 else a i + 1
      let μ' : ℕ → ℝ := fun c => Nat.casesOn c r₀ μ
      have e0 : below a' 0 = ∅ := by ext i; simp
      have e1 : ∀ c, A ∪ below a' (c + 1) = (A ∪ T) ∪ below a c := by
        intro c; ext i
        by_cases hi : i ∈ T <;> simp [a', hi]
      have e2 : block a' 0 \ A = T := by
        ext i
        by_cases hi : i ∈ T
        · have : i ∉ A := fun h => Finset.disjoint_left.1 hAT h hi
          simp [a', hi, this]
        · simp [a', hi]
      have e3 : ∀ c, block a' (c + 1) \ A = block a c \ (A ∪ T) := by
        intro c; ext i
        by_cases hi : i ∈ T <;> simp [a', hi]
      refine ⟨a', μ', antitone_nat_of_succ_le fun c => ?_, fun c => ?_, fun c => ?_, fun c => ?_⟩
      · cases c with
        | zero => exact (h2 0).2
        | succ c => exact h1 (Nat.le_succ c)
      · cases c with
        | zero => exact ⟨hr0, hr0r⟩
        | succ c => exact ⟨(h2 c).1, (h2 c).2.trans hr0r⟩
      · cases c with
        | zero =>
          intro T' hT'
          rw [e0, union_empty]
          exact hall T' (disjoint_of_subset_right hT' disjoint_sdiff)
        | succ c =>
          intro T' hT'
          rw [e1]
          exact h3 c T' (by rwa [← e3])
      · cases c with
        | zero =>
          rw [e0, union_empty, e1, e2]
          have : below a 0 = ∅ := by ext i; simp
          rw [this, union_empty]
          exact heq
        | succ c => rw [e1, e1, e3]; exact h4 c

/-- The chain of Step 2 for a monotone function `g` with `g S ≤ |S|`: the slopes `μ c` decrease, and
on the block of level `c` the quotient of `g` is at most `μ c`, with equality for the whole
block. -/
theorem exists_chain (g : Finset V → ℝ) (hg : Monotone g) (h0 : g ∅ = 0) (h1 : ∀ S, g S ≤ #S) :
    ∃ (a : V → ℕ) (μ : ℕ → ℝ), Antitone μ ∧ (∀ c, 0 ≤ μ c ∧ μ c ≤ 1) ∧
      (∀ c, ∀ T ⊆ block a c, g (below a c ∪ T) - g (below a c) ≤ μ c * #T) ∧
      ∀ c, g (below a (c + 1)) - g (below a c) = μ c * #(block a c) := by
  obtain ⟨a, μ, h⟩ := exists_chain_aux g hg _ ∅ rfl 1 zero_le_one (fun T _ => by
    rw [empty_union, h0, sub_zero, one_mul]; exact h1 T)
  simp only [empty_union, sdiff_empty] at h
  exact ⟨a, μ, h⟩

/-! ## Vectors with given support -/

section Field

variable {K : Type*} [Field K]

/-- The vectors supported on `S`. -/
def Csub (K : Type*) [Field K] (S : Finset V) : Submodule K (V → K) where
  carrier := {x | ∀ i ∉ S, x i = 0}
  add_mem' ha hb := fun i hi => by rw [Pi.add_apply, ha i hi, hb i hi, add_zero]
  zero_mem' := fun _ _ => rfl
  smul_mem' c a ha := fun i hi => by rw [Pi.smul_apply, ha i hi, smul_zero]

theorem mem_Csub {S : Finset V} {x : V → K} : x ∈ Csub K S ↔ ∀ i ∉ S, x i = 0 := Iff.rfl

theorem Csub_mono {S T : Finset V} (h : S ⊆ T) : Csub K S ≤ Csub K T :=
  fun _ hx i hi => hx i fun h' => hi (h h')

theorem Csub_empty : Csub K (∅ : Finset V) = ⊥ := by
  rw [Submodule.eq_bot_iff]; exact fun x hx => funext fun i => hx i (notMem_empty i)

theorem Csub_univ : Csub K (univ : Finset V) = ⊤ := by
  rw [Submodule.eq_top_iff']; exact fun x i hi => absurd (mem_univ i) hi

/-- The restriction to the coordinates in `T`. -/
def res (K : Type*) [Field K] (T : Finset V) : (V → K) →ₗ[K] (V → K) where
  toFun x i := if i ∈ T then x i else 0
  map_add' x y := by funext i; by_cases h : i ∈ T <;> simp [h]
  map_smul' c x := by funext i; by_cases h : i ∈ T <;> simp [h]

theorem res_apply (T : Finset V) (x : V → K) (i : V) : res K T x i = if i ∈ T then x i else 0 := rfl

/-- If the vectors of `U` that vanish on `I` lie in `U'`, then `dim U ≤ |I| + dim U'`. -/
theorem finrank_le_card_add {U U' : Submodule K (V → K)} (I : Finset V)
    (h : ∀ x ∈ U, (∀ i ∈ I, x i = 0) → x ∈ U') : finrank K U ≤ #I + finrank K U' := by
  let f : U →ₗ[K] (I → K) := (LinearMap.funLeft K K ((↑) : I → V)).domRestrict U
  have h1 := LinearMap.finrank_range_add_finrank_ker f
  have h2 : finrank K (LinearMap.range f) ≤ #I := by
    refine (Submodule.finrank_le _).trans ?_
    rw [finrank_fintype_fun_eq_card, Fintype.card_coe]
  have h3 : finrank K (LinearMap.ker f) ≤ finrank K U' := by
    refine LinearMap.finrank_le_finrank_of_injective
      (f := (U.subtype.comp (LinearMap.ker f).subtype).codRestrict U' fun x => ?_) ?_
    · exact h _ x.1.2 fun i hi => congrFun (LinearMap.mem_ker.1 x.2) ⟨i, hi⟩
    · intro x y hxy
      exact Subtype.ext (Subtype.ext (congrArg (fun z : U' => (z : V → K)) hxy))
  omega

theorem finrank_Csub_le (S : Finset V) : finrank K (Csub K S) ≤ #S := by
  have := finrank_le_card_add (U := Csub K S) (U' := ⊥) S fun x hx h => by
    rw [Submodule.mem_bot]
    funext i
    by_cases hi : i ∈ S
    · exact h i hi
    · exact hx i hi
  simpa using this

/-- The part of `U` on the block `T` above `S`. -/
def gr (U : Submodule K (V → K)) (S T : Finset V) : Submodule K (V → K) :=
  (U ⊓ Csub K (S ∪ T)).map (res K T)

theorem gr_le (U : Submodule K (V → K)) (S T : Finset V) : gr U S T ≤ Csub K T := by
  rintro _ ⟨x, -, rfl⟩ i hi
  rw [res_apply, ite_eq_right hi]

theorem gr_mono {U U' : Submodule K (V → K)} (h : U ≤ U') (S T : Finset V) :
    gr U S T ≤ gr U' S T := Submodule.map_mono (inf_le_inf_right _ h)

theorem finrank_gr (U : Submodule K (V → K)) {S T : Finset V} (hST : Disjoint S T) :
    finrank K (gr U S T) + finrank K (U ⊓ Csub K S : Submodule K (V → K)) =
      finrank K (U ⊓ Csub K (S ∪ T) : Submodule K (V → K)) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker
    ((res K T).domRestrict (U ⊓ Csub K (S ∪ T)))
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h1
  rw [← h1]
  congr 1
  have h2 : U ⊓ Csub K S ≤ U ⊓ Csub K (S ∪ T) := inf_le_inf_left _ (Csub_mono subset_union_left)
  have h3 : (LinearMap.ker (res K T)).comap (U ⊓ Csub K (S ∪ T)).subtype =
      (U ⊓ Csub K S).comap (U ⊓ Csub K (S ∪ T)).subtype := by
    ext x
    simp only [Submodule.mem_comap, LinearMap.mem_ker, Submodule.subtype_apply]
    constructor
    · intro hx
      refine ⟨x.2.1, fun i hi => ?_⟩
      by_cases hiT : i ∈ T
      · have := congrFun hx i
        rwa [res_apply, ite_eq_left hiT] at this
      · exact x.2.2 i (by simp [hi, hiT])
    · intro hx
      funext i
      rw [res_apply]
      split_ifs with hiT
      · exact hx.2 i fun h => Finset.disjoint_left.1 hST h hiT
      · rfl
  rw [h3]
  exact (Submodule.comapSubtypeEquivOfLe h2).finrank_eq.symm

theorem gr_inf_le (U : Submodule K (V → K)) {S T T' : Finset V} (hT : T' ⊆ T) :
    gr U S T ⊓ Csub K T' ≤ gr U S T' := by
  rintro _ ⟨⟨x, hx, rfl⟩, hy⟩
  refine ⟨x, ⟨hx.1, fun i hi => ?_⟩, funext fun i => ?_⟩
  · simp only [mem_union, not_or] at hi
    by_cases hiT : i ∈ T
    · have := hy i hi.2
      rwa [res_apply, ite_eq_left hiT] at this
    · exact hx.2 i (by simp [hi.1, hiT])
  · rw [res_apply, res_apply]
    by_cases hi : i ∈ T'
    · rw [ite_eq_left hi, ite_eq_left (hT hi)]
    · rw [ite_eq_right hi]
      have := hy i hi
      rw [res_apply] at this
      exact this.symm

/-- The dimension of `U` is the sum of the dimensions of its parts. -/
theorem sum_finrank_gr (U : Submodule K (V → K)) (a : V → ℕ) (m : ℕ) :
    ∑ c ∈ range m, finrank K (gr U (below a c) (block a c)) =
      finrank K (U ⊓ Csub K (below a m) : Submodule K (V → K)) := by
  induction m with
  | zero =>
    have : below a 0 = ∅ := by ext i; simp
    rw [this, Csub_empty, inf_bot_eq, finrank_bot, range_zero, sum_empty]
  | succ m ih =>
    rw [sum_range_succ, ih, below_succ, ← finrank_gr U (disjoint_below_block a m), add_comm]

end Field

end BoundedDegreeComplementRigidity
