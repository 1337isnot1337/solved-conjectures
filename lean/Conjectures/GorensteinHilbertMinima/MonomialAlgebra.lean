import Conjectures.GorensteinHilbertMinima.PurePowers

/-!
# Gorenstein algebras from order ideals

Let `O` be a finite order ideal of monomials of degree less than `e`. The functional that is one on
the monomials `z_T * y ^ (e - 1 - deg T) * T` for `T ∈ O`, with a new variable `y` and a new
variable `z_T` for each `T`, has rank `C r + C (e - r)` in degree `r`, where `C a` counts the
members of `O` of degree at most `a`.
-/

namespace GorensteinHilbertMinima

open Module Submodule

universe u

variable {k : Type u} [Field k] {v : ℕ} (O : Finset (Fin v → ℕ))

/-- The variables `z_T`, the variable `y` and the original variables. -/
abbrev Vars : Type := O ⊕ (Unit ⊕ Fin v)

variable {O}

/-- The monomial with exponents `z` at the `z_T`, exponent `c` at `y` and exponents `m` at the
original variables. -/
def mon (z : O → ℕ) (c : ℕ) (m : Fin v → ℕ) : Vars O → ℕ := Sum.elim z (Sum.elim (fun _ ↦ c) m)

lemma exists_mon (α : Vars O → ℕ) : ∃ z c m, α = mon z c m := by
  refine ⟨fun T ↦ α (Sum.inl T), α (Sum.inr (Sum.inl ())), fun i ↦ α (Sum.inr (Sum.inr i)), ?_⟩
  funext s
  rcases s with s | s | s <;> rfl

lemma mon_inj {z z' : O → ℕ} {c c' : ℕ} {m m' : Fin v → ℕ} :
    mon z c m = mon z' c' m' ↔ z = z' ∧ c = c' ∧ m = m' := by
  constructor
  · intro h
    exact ⟨funext fun T ↦ congrFun h (Sum.inl T), congrFun h (Sum.inr (Sum.inl ())),
      funext fun i ↦ congrFun h (Sum.inr (Sum.inr i))⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

lemma mon_add (z z' : O → ℕ) (c c' : ℕ) (m m' : Fin v → ℕ) :
    mon z c m + mon z' c' m' = mon (z + z') (c + c') (m + m') := by
  funext s
  rcases s with s | s | s <;> rfl

lemma mdeg_mon (z : O → ℕ) (c : ℕ) (m : Fin v → ℕ) : mdeg (mon z c m) = mdeg z + c + deg m := by
  simp [mdeg, mon, deg, add_assoc]

lemma mdeg_single (T : O) : mdeg (Pi.single T 1 : O → ℕ) = 1 := by
  classical
  simp [mdeg]

lemma single_add_eq_single {T T' : O} {z : O → ℕ} :
    (Pi.single T 1 : O → ℕ) + z = Pi.single T' 1 ↔ T' = T ∧ z = 0 := by
  constructor
  · intro h
    have h1 := congrFun h T
    have h2 : T' = T := by
      by_contra hne
      rw [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hne)] at h1
      omega
    subst h2
    exact ⟨rfl, by simpa using h⟩
  · rintro ⟨rfl, rfl⟩
    exact add_zero _

variable (O) in
open Classical in
/-- The functional of an order ideal. -/
noncomputable def idealFun (k : Type u) [Field k] (e : ℕ) (α : Vars O → ℕ) : k :=
  if ∃ T : O, α = mon (Pi.single T 1) (e - 1 - deg T.1) T.1 then 1 else 0

lemma mdeg_idealFun {e : ℕ} (he : ∀ T ∈ O, deg T < e) (α : Vars O → ℕ)
    (h : idealFun O k e α ≠ 0) : mdeg α = e := by
  by_cases h1 : ∃ T : O, α = mon (Pi.single T 1) (e - 1 - deg T.1) T.1
  · obtain ⟨T, rfl⟩ := h1
    rw [mdeg_mon, mdeg_single]
    have := he T.1 T.2
    omega
  · exact absurd (ite_eq_right h1) h

/-- A family of functions with a dual family of points is linearly independent. -/
lemma linearIndependent_of_points {P X : Type*} [Fintype P] [DecidableEq P] (w : P → X → k)
    (c : P → X) (h : ∀ p q, w p (c q) = if p = q then 1 else 0) : LinearIndependent k w := by
  refine Fintype.linearIndependent_iff.2 fun a ha q ↦ ?_
  have h1 := congrFun ha (c q)
  simpa [Finset.sum_apply, h] using h1

variable (O) in
/-- The number of members of degree at most `a`. -/
def cntLE (a : ℕ) : ℕ := (O.filter fun T ↦ deg T ≤ a).card

/-- **The Hilbert function of the functional of an order ideal.** -/
theorem hilb_idealFun (hO : IsLowerSet (O : Set (Fin v → ℕ))) {e : ℕ} (he : ∀ T ∈ O, deg T < e)
    {r : ℕ} (hr : 1 ≤ r) (hre : r < e) :
    hilb (idealFun O k e) r = cntLE O r + cntLE O (e - r) := by
  classical
  let P := (O.filter fun T ↦ deg T ≤ r) ⊕ (O.filter fun T ↦ deg T ≤ e - r)
  have hmem : ∀ {a : ℕ} (T : (O.filter fun T ↦ deg T ≤ a)), T.1 ∈ O ∧ deg T.1 ≤ a :=
    fun T ↦ Finset.mem_filter.1 T.2
  let a : P → Vars O → ℕ := Sum.elim (fun T ↦ mon 0 (r - deg T.1) T.1)
    fun T ↦ mon (Pi.single ⟨T.1, (hmem T).1⟩ 1) (r - 1) 0
  let c : P → Vars O → ℕ := Sum.elim (fun T ↦ mon (Pi.single ⟨T.1, (hmem T).1⟩ 1) (e - 1 - r) 0)
    fun T ↦ mon 0 (e - r - deg T.1) T.1
  have hac : ∀ p q, row (idealFun O k e) (a p) (c q) = if p = q then 1 else 0 := by
    intro p q
    rw [row, idealFun]
    congr 1
    rw [eq_iff_iff]
    rcases p with T | T <;> rcases q with T' | T'
    · simp only [a, c, Sum.elim_inl, mon_add, mon_inj, zero_add, add_zero]
      constructor
      · rintro ⟨S, h1, h2, h3⟩
        have h4 : S = ⟨T'.1, (hmem T').1⟩ := ((single_add_eq_single (z := 0)).1 h1).1
        exact congrArg Sum.inl (Subtype.ext (h3.trans (congrArg Subtype.val h4)))
      · intro h
        obtain rfl : T = T' := by injection h
        refine ⟨⟨T.1, (hmem T).1⟩, rfl, ?_, rfl⟩
        have := (hmem T).2
        simp only
        omega
    · simp only [a, c, Sum.elim_inl, Sum.elim_inr, mon_add, mon_inj, add_zero, reduceCtorEq,
        iff_false, not_exists]
      rintro S ⟨h1, -⟩
      have := congrFun h1 S
      simp at this
    · simp only [a, c, Sum.elim_inl, Sum.elim_inr, mon_add, mon_inj, reduceCtorEq,
        iff_false, not_exists]
      rintro S ⟨h1, -⟩
      have h2 := congrFun (single_add_eq_single.1 h1).2 ⟨T'.1, (hmem T').1⟩
      simp at h2
    · simp only [a, c, Sum.elim_inr, mon_add, mon_inj, zero_add, add_zero]
      constructor
      · rintro ⟨S, h1, h2, h3⟩
        have h4 : S = ⟨T.1, (hmem T).1⟩ := ((single_add_eq_single (z := 0)).1 h1).1
        exact congrArg Sum.inr (Subtype.ext (h3.trans (congrArg Subtype.val h4))).symm
      · intro h
        obtain rfl : T = T' := by injection h
        refine ⟨⟨T.1, (hmem T).1⟩, rfl, ?_, rfl⟩
        have := (hmem T).2
        simp only
        omega
  have hli := linearIndependent_of_points (fun p ↦ row (idealFun O k e) (a p)) c hac
  have hspan : span k (row (idealFun O k e) '' {α | mdeg α = r})
      = span k (Set.range fun p ↦ row (idealFun O k e) (a p)) := by
    apply le_antisymm
    · rw [span_le]
      rintro _ ⟨α, hα, rfl⟩
      obtain ⟨z, b, m, rfl⟩ := exists_mon α
      rw [Set.mem_ofPred_eq, mdeg_mon] at hα
      by_cases h : ∃ β, ∃ T : O, mon z b m + β = mon (Pi.single T 1) (e - 1 - deg T.1) T.1
      · obtain ⟨β, T, hT⟩ := h
        obtain ⟨z', b', m', rfl⟩ := exists_mon β
        rw [mon_add, mon_inj] at hT
        obtain ⟨h1, h2, h3⟩ := hT
        by_cases hz : z = 0
        · subst hz
          have h4 : m ∈ O := hO (fun i ↦ by rw [← h3]; exact Nat.le_add_right _ _) T.2
          have h5 : mdeg (0 : O → ℕ) = 0 := by simp [mdeg]
          rw [h5] at hα
          refine subset_span ⟨Sum.inl ⟨m, Finset.mem_filter.2 ⟨h4, by omega⟩⟩, ?_⟩
          simp only [a, Sum.elim_inl]
          rw [show r - deg m = b by omega]
        · have hzT : z = Pi.single T 1 := by
            funext S
            by_cases hS : S = T
            · subst hS
              obtain ⟨S', hS'⟩ := Function.ne_iff.1 hz
              have h5 : S' = S := by
                by_contra hne
                have := congrFun h1 S'
                rw [Pi.add_apply, Pi.single_eq_of_ne hne] at this
                rw [Pi.zero_apply] at hS'
                omega
              subst h5
              have := congrFun h1 S'
              rw [Pi.add_apply, Pi.single_eq_same] at this
              rw [Pi.zero_apply] at hS'
              rw [Pi.single_eq_same]
              omega
            · have := congrFun h1 S
              rw [Pi.add_apply, Pi.single_eq_of_ne hS] at this
              rw [Pi.single_eq_of_ne hS]
              omega
          subst hzT
          rw [mdeg_single] at hα
          have h4 : m' ∈ O := hO (fun i ↦ by rw [← h3]; exact Nat.le_add_left _ _) T.2
          have h5 : deg T.1 = deg m + deg m' := by
            rw [← h3]
            exact Finset.sum_add_distrib
          have h6 := he T.1 T.2
          refine subset_span ⟨Sum.inr ⟨m', Finset.mem_filter.2 ⟨h4, by omega⟩⟩, ?_⟩
          funext β
          obtain ⟨z₁, b₁, m₁, rfl⟩ := exists_mon β
          simp only [a, Sum.elim_inr, row, idealFun, mon_add, mon_inj, zero_add,
            single_add_eq_single]
          congr 1
          rw [eq_iff_iff]
          constructor
          · rintro ⟨S, ⟨rfl, h7⟩, h8, rfl⟩
            refine ⟨T, ⟨rfl, h7⟩, ?_, h3⟩
            simp only at h8
            omega
          · rintro ⟨S, ⟨rfl, h7⟩, h8, h9⟩
            have h10 : m₁ = m' := add_left_cancel (h9.trans h3.symm)
            subst h10
            refine ⟨⟨m₁, h4⟩, ⟨rfl, h7⟩, ?_, rfl⟩
            simp only
            omega
      · have : row (idealFun O k e) (mon z b m) = 0 := by
          funext β
          rw [row, idealFun, ite_eq_right fun h' ↦ h ⟨β, h'⟩]
          rfl
        rw [this]
        exact zero_mem _
    · rw [span_le]
      rintro _ ⟨p, rfl⟩
      refine subset_span ⟨a p, ?_, rfl⟩
      rcases p with T | T
      · have := (hmem T).2
        have h5 : mdeg (0 : O → ℕ) = 0 := by simp [mdeg]
        simp only [a, Sum.elim_inl, Set.mem_ofPred_eq, mdeg_mon, h5]
        omega
      · have h5 : deg (0 : Fin v → ℕ) = 0 := by simp [deg]
        simp only [a, Sum.elim_inr, Set.mem_ofPred_eq, mdeg_mon, mdeg_single, h5]
        omega
  rw [hilb, hspan, finrank_span_eq_card hli, Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
  rfl

lemma isRank_cntLE (hO : IsLowerSet (O : Set (Fin v → ℕ))) {e : ℕ} (he : ∀ T ∈ O, deg T < e) :
    IsRank k e fun r ↦ cntLE O r + cntLE O (e - r) :=
  ⟨Vars O, inferInstance, idealFun O k e, mdeg_idealFun he, fun _ hr hre ↦ hilb_idealFun hO he hr hre⟩

end GorensteinHilbertMinima
