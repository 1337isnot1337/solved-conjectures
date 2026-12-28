import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Systems of signed sum relations

A family `v` of `r` subsets of `ι` gives `r` linear relations on independent variables indexed by
`ι`. We bound the number of solutions through the rank of the indicator vectors, and the number of
subsets whose indicator lies in the span of the family.
-/

namespace GriffithsRestrictedSums

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The indicator vector of a finite set. -/
def ind (D : Finset ι) : ι → ℚ := fun i => if i ∈ D then 1 else 0

omit [Fintype ι] in
lemma ind_inj {D E : Finset ι} (h : ind D = ind E) : D = E := by
  ext i
  have := congrFun h i
  unfold ind at this
  split_ifs at this <;> simp_all

/-- A subspace has a set of coordinates that parametrize it. -/
lemma exists_coords (H : Submodule ℚ (ι → ℚ)) : ∃ C : Finset ι, C.card = Module.finrank ℚ H ∧
    (∀ h ∈ H, (∀ c ∈ C, h c = 0) → h = 0) ∧
    ∀ c ∈ C, ∃ h ∈ H, (∀ c' ∈ C, c' ≠ c → h c' = 0) ∧ h c ≠ 0 := by
  classical
  let S : Finset (Finset ι) := univ.filter fun C => ∀ h ∈ H, (∀ c ∈ C, h c = 0) → h = 0
  have hS : S.Nonempty := ⟨univ, by
    simp only [S, mem_filter, mem_univ, true_and, true_implies]
    exact fun h _ hz => funext fun i => hz i⟩
  obtain ⟨C, hC, hmin⟩ := exists_min_image S card hS
  have hinj := (mem_filter.1 hC).2
  have hsurj : ∀ c ∈ C, ∃ h ∈ H, (∀ c' ∈ C, c' ≠ c → h c' = 0) ∧ h c ≠ 0 := by
    intro c hc
    by_contra hcon
    push Not at hcon
    have : C.erase c ∈ S := by
      refine mem_filter.2 ⟨mem_univ _, fun h hh hz => hinj h hh fun c' hc' => ?_⟩
      by_cases hcc : c' = c
      · subst hcc
        exact hcon h hh fun c'' h1 h2 => hz c'' (mem_erase.2 ⟨h2, h1⟩)
      · exact hz c' (mem_erase.2 ⟨hcc, hc'⟩)
    have h1 := hmin _ this
    have h2 := card_erase_lt_of_mem hc
    omega
  refine ⟨C, ?_, hinj, hsurj⟩
  let f : H →ₗ[ℚ] ({c // c ∈ C} → ℚ) :=
    { toFun := fun h c => h.1 c
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have f1 : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro h hz
    exact Subtype.ext (hinj h.1 h.2 fun c hc => congrFun hz ⟨c, hc⟩)
  have f2 : Function.Surjective f := by
    choose! e he1 he2 he3 using hsurj
    intro y
    refine ⟨∑ c : {c // c ∈ C}, (y c / e c c) • (⟨e c, he1 c c.2⟩ : H), ?_⟩
    funext c'
    rw [map_sum, Finset.sum_apply, sum_eq_single c']
    · simp only [map_smul, Pi.smul_apply, smul_eq_mul]
      exact div_mul_cancel₀ _ (he3 c' c'.2)
    · intro c _ hne
      simp only [map_smul, Pi.smul_apply, smul_eq_mul]
      have : f ⟨e c, he1 c c.2⟩ c' = 0 :=
        he2 c c.2 c' c'.2 fun h => hne (Subtype.ext h.symm)
      rw [this, mul_zero]
    · intro h; exact absurd (mem_univ _) h
  have := (LinearEquiv.ofBijective f ⟨f1, f2⟩).finrank_eq
  rw [this]
  simp

/-- The span of a family of indicators. -/
def spn {r : ℕ} (v : Fin r → Finset ι) : Submodule ℚ (ι → ℚ) :=
  Submodule.span ℚ (Set.range fun k => ind (v k))

/-- The rank of a family of finite sets. -/
noncomputable def rk {r : ℕ} (v : Fin r → Finset ι) : ℕ := Module.finrank ℚ (spn v)

omit [Fintype ι] in
lemma rk_le {r : ℕ} (v : Fin r → Finset ι) : rk v ≤ r := by
  have := finrank_range_le_card (R := ℚ) (fun k => ind (v k))
  rw [Fintype.card_fin] at this
  exact this

/-- At most `2 ^ r` indicators lie in the span of `r` indicators. -/
lemma card_in_span {r : ℕ} (v : Fin r → Finset ι) [DecidablePred fun D => ind D ∈ spn v] :
    (univ.filter fun D : Finset ι => ind D ∈ spn v).card ≤ 2 ^ r := by
  obtain ⟨C, hC, hinj, _⟩ := exists_coords (spn v)
  calc _ ≤ C.powerset.card := by
        refine card_le_card_of_injOn (· ∩ C) (fun D _ => by simp) fun D hD E hE h => ?_
        have hD := (mem_filter.1 (mem_coe.1 hD)).2
        have hE := (mem_filter.1 (mem_coe.1 hE)).2
        refine ind_inj (sub_eq_zero.1 (hinj _ (Submodule.sub_mem _ hD hE) fun c hc => ?_))
        have h1 : c ∈ D ↔ c ∈ E := by
          have := congrArg (c ∈ ·) h
          simpa [hc] using this
        simp [ind, h1]
    _ = 2 ^ C.card := card_powerset _
    _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) (hC.trans_le (rk_le v))

omit [Fintype ι] in
lemma spn_le_cons {r : ℕ} (v : Fin r → Finset ι) (w : Finset ι) :
    spn v ≤ spn (Fin.cons w v : Fin (r + 1) → Finset ι) :=
  Submodule.span_mono (by rintro _ ⟨k, rfl⟩; exact ⟨k.succ, by simp⟩)

lemma rk_le_cons {r : ℕ} (v : Fin r → Finset ι) (w : Finset ι) :
    rk v ≤ rk (Fin.cons w v : Fin (r + 1) → Finset ι) :=
  Submodule.finrank_mono (spn_le_cons v w)

lemma rk_lt_cons {r : ℕ} (v : Fin r → Finset ι) (w : Finset ι) (h : ind w ∉ spn v) :
    rk v + 1 ≤ rk (Fin.cons w v : Fin (r + 1) → Finset ι) := by
  refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (spn_le_cons v w) fun e => h ?_)
  rw [e]
  exact Submodule.subset_span ⟨0, by simp⟩

/-- Number of solutions of the relations given by `v` when every value has at most `τ` preimages:
the residual data `a i` takes `τ` values and, together with the signed value, determines the
choice. -/
lemma card_solutions {r Λ τ : ℕ} (v : Fin r → Finset ι) (x : ι → Fin Λ → ℤ) (a : ι → Fin Λ → Fin τ)
    (ha : ∀ i y y', x i y = x i y' → a i y = a i y' → y = y') :
    (univ.filter fun ω : ι → Fin Λ => ∀ k, ∑ i ∈ v k, x i (ω i) = 0).card ≤
      Λ ^ (Fintype.card ι - rk v) * τ ^ rk v := by
  obtain ⟨C, hC, _, hsurj⟩ := exists_coords (spn v)
  have key : (univ.filter fun ω : ι → Fin Λ => ∀ k, ∑ i ∈ v k, x i (ω i) = 0).card ≤
      Fintype.card (({i // i ∉ C} → Fin Λ) × ({i // i ∈ C} → Fin τ)) := by
    rw [← card_univ]
    refine card_le_card_of_injOn (fun ω => (fun i => ω i, fun i => a i (ω i)))
      (fun _ _ => mem_coe.2 (mem_univ _)) fun ω hω ω' hω' h => ?_
    have hω := (mem_filter.1 (mem_coe.1 hω)).2
    have hω' := (mem_filter.1 (mem_coe.1 hω')).2
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have off : ∀ i, i ∉ C → ω i = ω' i := fun i hi => congrFun h1 ⟨i, hi⟩
    let z : ι → ℚ := fun i => (x i (ω i) - x i (ω' i) : ℤ)
    have hz : ∀ i, i ∉ C → z i = 0 := fun i hi => by simp [z, off i hi]
    have orth : ∀ h ∈ spn v, ∑ i, h i * z i = 0 := by
      intro h hh
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hh
      · rintro _ ⟨k, rfl⟩
        have : ∑ i, ind (v k) i * z i = ((∑ i ∈ v k, x i (ω i) - ∑ i ∈ v k, x i (ω' i) : ℤ) : ℚ) := by
          simp only [ind, ite_mul, one_mul, zero_mul, sum_ite_mem, univ_inter, z]
          push_cast
          rw [sum_sub_distrib]
        rw [this, hω k, hω' k]; simp
      · simp
      · intro a b _ _ h1 h2
        simp only [Pi.add_apply, add_mul, sum_add_distrib, h1, h2, add_zero]
      · intro c a _ h1
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum, h1, mul_zero]
    funext i
    by_cases hi : i ∈ C
    · obtain ⟨e, he, he1, he2⟩ := hsurj i hi
      have h3 := orth e he
      rw [sum_eq_single i] at h3
      · have h4 : z i = 0 := (mul_eq_zero.1 h3).resolve_left he2
        have h5 : x i (ω i) = x i (ω' i) := by
          have : ((x i (ω i) - x i (ω' i) : ℤ) : ℚ) = 0 := h4
          have := Int.cast_eq_zero.1 this
          omega
        exact ha i _ _ h5 (congrFun h2 ⟨i, hi⟩)
      · intro b _ hb
        by_cases hbC : b ∈ C
        · rw [he1 b hbC hb, zero_mul]
        · rw [hz b hbC, mul_zero]
      · intro h; exact absurd (mem_univ _) h
    · exact off i hi
  refine key.trans (le_of_eq ?_)
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_subtype_compl]
  simp only [Fintype.card_coe]
  rw [hC]; rfl

end GriffithsRestrictedSums
