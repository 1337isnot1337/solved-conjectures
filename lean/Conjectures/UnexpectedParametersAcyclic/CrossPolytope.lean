import Mathlib.Data.Fintype.Option
import Conjectures.UnexpectedParametersAcyclic.Cones

/-!
# The join of an edge with the boundary of a cross-polytope
-/

namespace UnexpectedParametersAcyclic

open Finset MvPolynomial HollebenSkeletonQuestions

/-- The boundary of the `s`-dimensional cross-polytope. Its vertices `(i, true)` and `(i, false)`
are opposite to each other, and a face contains no two opposite vertices. -/
def crossPolytope (s : ℕ) : PreAbstractSimplicialComplex (Fin s × Bool) where
  faces := {t | t.Nonempty ∧ ∀ i, ¬ ((i, true) ∈ t ∧ (i, false) ∈ t)}
  isRelLowerSet_faces := fun _ hs =>
    ⟨hs.1, fun _ hts ht => ⟨ht, fun i h => hs.2 i ⟨hts h.1, hts h.2⟩⟩⟩

/-- The join of an edge with the boundary of the `s`-dimensional cross-polytope. -/
abbrev edgeJoin (s : ℕ) : PreAbstractSimplicialComplex (Bool ⊕ (Fin s × Bool)) :=
  join (⊤ : PreAbstractSimplicialComplex Bool) (crossPolytope s)

variable {s : ℕ}

theorem isFace_crossPolytope {t : Finset (Fin s × Bool)} :
    IsFace (crossPolytope s) t ↔ ∀ i, ¬ ((i, true) ∈ t ∧ (i, false) ∈ t) := by
  rcases t.eq_empty_or_nonempty with rfl | ht
  · simp [IsFace]
  · exact ⟨fun h => (h.resolve_left ht.ne_empty).2, fun h => .inr ⟨ht, h⟩⟩

theorem isFace_top {α : Type*} (t : Finset α) : IsFace ⊤ t := by
  rcases t.eq_empty_or_nonempty with rfl | ht
  · exact .inl rfl
  · exact .inr ht

theorem isFace_edgeJoin {t : Finset (Bool ⊕ (Fin s × Bool))} :
    IsFace (edgeJoin s) t ↔ ∀ i, ¬ (.inr (i, true) ∈ t ∧ .inr (i, false) ∈ t) := by
  rw [isFace_join, isFace_crossPolytope]
  simp [isFace_top]

/-! ### Homology -/

/-- The faces of the cross-polytope with coordinates in `I`. -/
def crossFamily (I : Finset (Fin s)) : Set (Finset (Bool ⊕ (Fin s × Bool))) :=
  {t | (∀ b, .inl b ∉ t) ∧ (∀ i b, .inr (i, b) ∈ t → i ∈ I) ∧
    ∀ i, ¬ (.inr (i, true) ∈ t ∧ .inr (i, false) ∈ t)}

theorem down_crossFamily (I : Finset (Fin s)) : Down (crossFamily I) := fun _ hs _ hts =>
  ⟨fun b h => hs.1 b (hts h), fun i b h => hs.2.1 i b (hts h),
    fun i h => hs.2.2 i ⟨hts h.1, hts h.2⟩⟩

theorem cmUpTo_crossFamily {K : Type*} [Field K]
    {ε : Bool ⊕ (Fin s × Bool) → Finset (Bool ⊕ (Fin s × Bool)) → K} (hε : Inc ε)
    (I : Finset (Fin s)) : CMUpTo ε (crossFamily I) #I := by
  induction I using Finset.induction_on with
  | empty => intro σ _ j hj; simp at hj
  | insert i I hi ih =>
    rw [card_insert_of_notMem hi]
    have hl : ∀ b, lnk (crossFamily (insert i I)) {.inr (i, b)} = crossFamily I := fun b => by
      ext t
      rw [mem_lnk_singleton]
      simp only [crossFamily, Set.mem_ofPred_eq, mem_insert, reduceCtorEq, false_or,
        Sum.inr.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        refine ⟨h2, fun i' b' h => (h3 i' b' (.inr h)).resolve_left ?_, fun i' h =>
          h4 i' ⟨.inr h.1, .inr h.2⟩⟩
        rintro rfl
        cases b <;> cases b' <;> first | exact h1 h | exact h4 i' (by simp [h])
      · rintro ⟨h2, h3, h4⟩
        refine ⟨fun h => hi (h3 i b h), h2, fun i' b' h => h.imp (·.1) (h3 i' b'), fun i' h => ?_⟩
        by_cases he : i' = i
        · subst he
          rcases h with ⟨h5 | h5, h6 | h6⟩
          · exact absurd (h5.2.trans h6.2.symm) (by simp)
          · exact hi (h3 _ _ h6)
          · exact hi (h3 _ _ h5)
          · exact h4 _ ⟨h5, h6⟩
        · simp only [he, false_and, false_or] at h
          exact h4 i' h
    refine CMUpTo.of_del_lnk hε (down_crossFamily _) (v := .inr (i, true)) ?_ ?_
    · refine CMUpTo.cone hε (v := .inr (i, false)) ?_ ?_
      · rintro t ⟨⟨h1, h2, h3⟩, h4⟩
        refine ⟨⟨by simpa using h1, fun i' b' h => ?_, fun i' h => ?_⟩, by simpa using h4⟩
        · rcases mem_insert.mp h with h | h
          · simp only [Sum.inr.injEq, Prod.mk.injEq] at h
            exact h.1 ▸ mem_insert_self _ _
          · exact h2 i' b' h
        · simp only [mem_insert, Sum.inr.injEq, Prod.mk.injEq, Bool.true_eq_false, and_false,
            false_or, and_true] at h
          rcases h with ⟨h5, rfl | h6⟩
          · exact h4 h5
          · exact h3 i' ⟨h5, h6⟩
      · have : lnk (del (crossFamily (insert i I)) (.inr (i, true))) {.inr (i, false)} =
            crossFamily I := by
          rw [← hl false]
          ext t
          rw [mem_lnk_singleton, mem_lnk_singleton]
          refine and_congr_right fun _ => ⟨fun h => h.1, fun h => ⟨h, fun h' => ?_⟩⟩
          exact h.2.2 i ⟨h', mem_insert_self _ _⟩
        rwa [this]
    · rwa [hl true]

theorem cohenMacaulay_edgeJoin (K : Type*) [Field K] (s : ℕ) : CohenMacaulay K (edgeJoin s) := by
  obtain ⟨ε, hε⟩ : ∃ ε : Bool ⊕ (Fin s × Bool) → Finset (Bool ⊕ (Fin s × Bool)) → K, Inc ε :=
    ⟨_, inc_orderSign (LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective)⟩
  rw [cohenMacaulay_iff hε]
  have h1 : lnk (lnk (faces (edgeJoin s)) {.inl true}) {.inl false} = crossFamily univ := by
    ext t
    rw [mem_lnk_singleton, mem_lnk_singleton]
    simp only [faces, Set.mem_ofPred_eq, isFace_edgeJoin, crossFamily, mem_insert, mem_univ,
      Bool.forall_bool, reduceCtorEq, false_or, Sum.inl.injEq, Bool.true_eq_false, implies_true,
      true_and]
    tauto
  have h2 : CMUpTo ε (faces (edgeJoin s)) (s + 1 + 1) := by
    refine CMUpTo.cone hε (v := .inl true) (isCone_join_top true _).insert_mem
      (CMUpTo.cone hε (v := .inl false) (fun t ht => ?_) ?_)
    · obtain ⟨h3, h4⟩ := mem_lnk_singleton.mp ht
      refine mem_lnk_singleton.mpr ⟨by simpa using h3, ?_⟩
      rw [insert_comm]
      exact (isCone_join_top false _).insert_mem _ h4
    · rw [h1]
      simpa using cmUpTo_crossFamily hε (univ : Finset (Fin s))
  refine h2.cmFamily fun t ht => ?_
  -- a face has at most one vertex for each coordinate
  have h3 : t ⊆ {.inl true, .inl false} ∪ (univ : Finset (Fin s)).image fun i =>
      if .inr (i, true) ∈ t then .inr (i, true) else .inr (i, false) := by
    intro x hx
    rcases x with b | ⟨i, b⟩
    · cases b <;> simp
    · refine mem_union_right _ (mem_image.mpr ⟨i, mem_univ _, ?_⟩)
      cases b
      · rw [ite_eq_right fun h => isFace_edgeJoin.mp ht i ⟨h, hx⟩]
      · rw [ite_eq_left hx]
  have h4 := (card_le_card h3).trans (card_union_le _ _)
  have h5 := card_image_le (s := (univ : Finset (Fin s))) (f := fun i =>
    if Sum.inr (i, true) ∈ t then (Sum.inr (i, true) : Bool ⊕ (Fin s × Bool)) else .inr (i, false))
  rw [card_univ, Fintype.card_fin] at h5
  have h6 : #({.inl true, .inl false} : Finset (Bool ⊕ (Fin s × Bool))) ≤ 2 := card_le_two
  omega

/-! ### Numbers of faces -/

/-- The faces of the cross-polytope as functions from the coordinates. -/
theorem faceSum_crossPolytope {R : Type*} [CommSemiring R] (s : ℕ) (x y : R) :
    faceSum (crossPolytope s) (fun j => x ^ j * y ^ (s - j)) = (y + 2 * x) ^ s := by
  classical
  have h1 : y + 2 * x = ∑ o : Option Bool, o.elim y fun _ => x := by
    rw [Fintype.sum_option]; simp [two_mul]
  have h2 : (y + 2 * x) ^ s = ∑ g : Fin s → Option Bool, ∏ i, (g i).elim y fun _ => x := by
    rw [h1, ← Fintype.piFinset_univ,
      ← prod_univ_sum (fun _ : Fin s => (univ : Finset (Option Bool)))
        fun _ o => o.elim y fun _ => x, prod_const, card_univ, Fintype.card_fin]
  rw [h2, faceSum]
  let F : (Fin s → Option Bool) → Finset (Fin s × Bool) := fun g => {p | g p.1 = some p.2}
  let G : Finset (Fin s × Bool) → Fin s → Option Bool := fun t i =>
    if (i, true) ∈ t then some true else if (i, false) ∈ t then some false else none
  symm
  refine sum_bij' (fun g _ => F g) (fun t _ => G t) ?_ ?_ ?_ ?_ ?_
  · intro g _
    refine mem_filter.mpr ⟨mem_univ _, isFace_crossPolytope.mpr fun i h => ?_⟩
    simp only [F, mem_filter, mem_univ, true_and] at h
    simp [h.1] at h
  · intro t _; exact mem_univ _
  · intro g _
    funext i
    simp only [G, F, mem_filter, mem_univ, true_and]
    rcases g i with _ | b
    · simp
    · cases b <;> simp
  · intro t ht
    have ht' := isFace_crossPolytope.mp (mem_filter.mp ht).2
    ext ⟨i, b⟩
    have := ht' i
    simp only [G, F, mem_filter, mem_univ, true_and]
    cases b <;> split_ifs <;> simp_all
  · intro g _
    have h3 : #(F g) = #{i : Fin s | (g i).isSome} := by
      refine card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro p hp
        simp only [F, mem_filter, mem_univ, true_and] at hp ⊢
        simp [hp]
      · rintro ⟨i, b⟩ hp ⟨i', b'⟩ hp' (rfl : i = i')
        simp only [F, mem_filter, mem_univ, true_and] at hp hp'
        rw [hp] at hp'
        simpa using hp'
      · intro i hi
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (mem_filter.mp hi).2
        exact ⟨(i, b), by simpa [F] using hb, rfl⟩
    have h4 : ∀ i, (g i).elim y (fun _ => x) = if (g i).isSome then x else y := fun i => by
      rcases g i with _ | b <;> simp
    rw [prod_congr rfl fun i _ => h4 i, prod_ite, prod_const, prod_const, ← h3]
    congr 2
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin s)))
      (fun i => ((g i).isSome : Prop))
    rw [card_univ, Fintype.card_fin, ← h3] at this
    omega

theorem card_le_of_crossPolytope {t : Finset (Fin s × Bool)} (ht : IsFace (crossPolytope s) t) :
    #t ≤ s := by
  have h : Set.InjOn Prod.fst (t : Set (Fin s × Bool)) := by
    rintro ⟨i, b⟩ h ⟨i', b'⟩ h' (rfl : i = i')
    have := isFace_crossPolytope.mp ht i
    cases b <;> cases b'
    exacts [rfl, absurd ⟨h', h⟩ this, absurd ⟨h, h'⟩ this, rfl]
  rw [← card_image_of_injOn h]
  simpa using card_le_univ (t.image Prod.fst)

theorem card_le_of_edgeJoin {t : Finset (Bool ⊕ (Fin s × Bool))} (ht : t ∈ edgeJoin s) :
    #t ≤ s + 1 + 1 := by
  have h1 := card_le_of_crossPolytope ht.2.2
  have h2 := card_le_univ t.toLeft
  rw [Fintype.card_bool] at h2
  have := card_toLeft_add_card_toRight (u := t)
  omega

theorem dim_edgeJoin (s : ℕ) : dim (edgeJoin s) = s + 1 := by
  refine dim_eq (fun t ht => card_le_of_edgeJoin ht) ?_
  refine ⟨(univ : Finset Bool).disjSum (univ.image fun i : Fin s => (i, true)), ?_, ?_⟩
  · refine (isFace_edgeJoin.mpr fun i h => ?_).resolve_left ?_
    · simp at h
    · exact Nonempty.ne_empty ⟨.inl true, by simp⟩
  · rw [card_disjSum, card_image_of_injective _ fun i j h => by simpa using h]
    simp; omega

theorem hPolynomial_edgeJoin (s : ℕ) :
    hPolynomial (edgeJoin s) (s + 1) = (1 + Polynomial.X) ^ s := by
  classical
  rw [hPolynomial_eq_faceSum fun t ht => card_le_of_edgeJoin ht, faceSum_join, faceSum_top]
  have h1 : ∀ i ≤ 2, faceSum (crossPolytope s) (fun j => (Polynomial.X ^ (i + j) *
      (1 - Polynomial.X) ^ (s + 1 + 1 - (i + j)) : Polynomial ℤ)) =
        Polynomial.X ^ i * (1 - Polynomial.X) ^ (2 - i) * (1 + Polynomial.X) ^ s := fun i hi => by
    have h2 := faceSum_crossPolytope s (Polynomial.X : Polynomial ℤ) (1 - Polynomial.X)
    rw [show (1 : Polynomial ℤ) - Polynomial.X + 2 * Polynomial.X = 1 + Polynomial.X by ring] at h2
    rw [← h2]
    simp only [faceSum]
    rw [mul_sum]
    refine sum_congr rfl fun t ht => ?_
    have h3 := card_le_of_crossPolytope (mem_filter.mp ht).2
    rw [show s + 1 + 1 - (i + #t) = 2 - i + (s - #t) by omega, pow_add, pow_add]
    ring
  rw [Fintype.card_bool, sum_congr rfl fun i hi => by
    rw [h1 i (by have := mem_range.mp hi; omega)]]
  simp only [sum_range_succ, sum_range_zero, Nat.choose_zero_right, Nat.choose_one_right,
    Nat.choose_self, nsmul_eq_mul]
  push_cast
  ring

theorem natDegree_hPolynomial_edgeJoin (s : ℕ) :
    (hPolynomial (edgeJoin s) (s + 1)).natDegree = s := by
  rw [hPolynomial_edgeJoin, Polynomial.natDegree_pow, add_comm, ← Polynomial.C_1,
    Polynomial.natDegree_X_add_C, mul_one]

theorem faceCount_eq_coeff {V : Type*} [Fintype V] (Δ : PreAbstractSimplicialComplex V) (j : ℕ) :
    faceCount Δ j = (faceSum Δ fun k => (Polynomial.X ^ k : Polynomial ℕ)).coeff j := by
  classical
  rw [faceSum, Polynomial.finsetSum_coeff, faceCount, Set.ncard_eq_toFinset_card']
  simp only [Polynomial.coeff_X_pow, sum_boole, filter_filter]
  norm_cast
  congr 1
  ext t
  simp [eq_comm]

theorem faceCount_crossPolytope (s j : ℕ) :
    faceCount (crossPolytope s) j = 2 ^ j * s.choose j := by
  have h := faceSum_crossPolytope s (Polynomial.X : Polynomial ℕ) 1
  simp only [one_pow, mul_one] at h
  rw [faceCount_eq_coeff, h, add_pow, Polynomial.finsetSum_coeff]
  have h1 : ∀ m, ((1 : Polynomial ℕ) ^ m * (2 * Polynomial.X) ^ (s - m) *
      (s.choose m : Polynomial ℕ)).coeff j =
      if j = s - m then 2 ^ (s - m) * s.choose m else 0 := fun m => by
    rw [one_pow, one_mul, mul_pow, ← Polynomial.C_ofNat, ← Polynomial.C_pow,
      ← Polynomial.C_eq_natCast, Polynomial.coeff_mul_C, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow]
    split_ifs <;> simp
  simp only [h1]
  rcases Nat.lt_or_ge s j with hj | hj
  · rw [Nat.choose_eq_zero_of_lt hj, mul_zero]
    exact sum_eq_zero fun m _ => ite_eq_right (by omega)
  · rw [sum_eq_single (s - j)]
    · rw [ite_eq_left (by omega), Nat.sub_sub_self hj, Nat.choose_symm hj]
    · intro m hm hne
      have := mem_range.mp hm
      exact ite_eq_right (by omega)
    · intro h; exact absurd (mem_range.mpr (by omega)) h

theorem faceCount_edgeJoin (s j : ℕ) : faceCount (edgeJoin s) (j + 2) =
    faceCount (crossPolytope s) (j + 2) + 2 * faceCount (crossPolytope s) (j + 1) +
      faceCount (crossPolytope s) j := by
  have h1 : ∀ i, faceSum (crossPolytope s) (fun k => (Polynomial.X ^ (i + k) : Polynomial ℕ)) =
      Polynomial.X ^ i * faceSum (crossPolytope s) fun k => (Polynomial.X ^ k : Polynomial ℕ) :=
    fun i => by simp only [faceSum, pow_add, mul_sum]
  rw [faceCount_eq_coeff, faceSum_join, faceSum_top, Fintype.card_bool]
  simp only [sum_range_succ, sum_range_zero, h1]
  simp [Polynomial.coeff_X_pow_mul', faceCount_eq_coeff]

theorem faceCount_edgeJoin_lt (n : ℕ) :
    faceCount (edgeJoin (n + 2)) (n + 3) < faceCount (edgeJoin (n + 2)) (n + 2) := by
  rw [faceCount_edgeJoin (n + 2) (n + 1), faceCount_edgeJoin (n + 2) n]
  simp only [faceCount_crossPolytope]
  rw [Nat.choose_eq_zero_of_lt (by omega : n + 2 < n + 1 + 2), Nat.choose_self,
    show (n + 2).choose (n + 1) = n + 2 from Nat.choose_succ_self_right (n + 1)]
  have h2 : 1 ≤ (n + 2).choose n := Nat.choose_pos (by omega)
  have h3 : 2 ^ n * 1 ≤ 2 ^ n * (n + 2).choose n := Nat.mul_le_mul_left _ h2
  have h4 : 0 < 2 ^ n := by positivity
  simp only [pow_succ]
  nlinarith [Nat.zero_le (2 ^ n * n)]

/-! ### The system of parameters -/

/-- The elements `L`, `x_i + x_i'` and `v ^ 2`. -/
noncomputable def edgeSystem (K : Type*) [Field K] (s : ℕ) :
    Fin (s + 1 + 1) → MvPolynomial (Bool ⊕ (Fin s × Bool)) K :=
  Fin.cons (sumX _ K) (Fin.snoc (fun i : Fin s => X (.inr (i, true)) + X (.inr (i, false)))
    (X (.inl true) ^ 2))

/-- The degrees `1`, `1, …, 1` and `2`. -/
def edgeDegrees (s : ℕ) : Fin (s + 1 + 1) → ℕ := Fin.cons 1 (Fin.snoc (fun _ : Fin s => 1) 2)

/-- The system of parameters of the join of an edge with the boundary of a cross-polytope. -/
theorem isUnexpected_edgeJoin (K : Type*) [Field K] {s : ℕ} (hs : 2 ≤ s) :
    IsUnexpected (edgeJoin s) (s + 1) 2 (s + 1) (edgeDegrees s) (edgeSystem K s) := by
  have hL : sumX _ K ∈ parameterIdeal (edgeJoin s) (edgeSystem K s) := by
    have := mem_parameterIdeal (Δ := edgeJoin s) (edgeSystem K s) 0
    simpa [edgeSystem] using this
  have hx : ∀ i : Fin s, X (.inr (i, true)) + X (.inr (i, false)) ∈
      parameterIdeal (edgeJoin s) (edgeSystem K s) := fun i => by
    have := mem_parameterIdeal (Δ := edgeJoin s) (edgeSystem K s) i.castSucc.succ
    simpa only [edgeSystem, Fin.cons_succ, Fin.snoc_castSucc] using this
  have hv : X (.inl true) ^ 2 ∈ parameterIdeal (edgeJoin s) (edgeSystem K s) := by
    have := mem_parameterIdeal (Δ := edgeJoin s) (edgeSystem K s) (Fin.last s).succ
    simpa only [edgeSystem, Fin.cons_succ, Fin.snoc_last] using this
  have hpow : ∀ x, X x ^ 2 ∈ parameterIdeal (edgeJoin s) (edgeSystem K s) := by
    rintro (b | ⟨i, b⟩)
    · cases b
      · -- the second vertex of the edge is the negative of the first
        have h1 : (X (.inl true) + X (.inl false) : MvPolynomial (Bool ⊕ (Fin s × Bool)) K) ∈
            parameterIdeal (edgeJoin s) (edgeSystem K s) := by
          have h2 : (X (.inl true) + X (.inl false) : MvPolynomial (Bool ⊕ (Fin s × Bool)) K) =
              sumX _ K - ∑ i : Fin s, (X (.inr (i, true)) + X (.inr (i, false))) := by
            rw [sumX, Fintype.sum_sum_type, Fintype.sum_prod_type]; simp
          rw [h2]
          exact Ideal.sub_mem _ hL (Ideal.sum_mem _ fun i _ => hx i)
        have h3 : (X (.inl false) ^ 2 : MvPolynomial (Bool ⊕ (Fin s × Bool)) K) =
            (X (.inl false) - X (.inl true)) * (X (.inl true) + X (.inl false)) +
              X (.inl true) ^ 2 := by ring
        rw [h3]
        exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h1) hv
      · exact hv
    · have h1 : ({.inr (i, true), .inr (i, false)} : Finset (Bool ⊕ (Fin s × Bool))) ∉
          edgeJoin s := fun h => isFace_edgeJoin.mp (.inr h) i (by simp)
      have h2 := X_sq_sub_mem (K := K) (Δ := edgeJoin s) (v := .inr (i, b))
        (S := {.inr (i, true), .inr (i, false)}) (by cases b <;> simp) (by
          intro u hu hne
          rcases mem_insert.mp hu with rfl | hu
          · cases b
            · rwa [pair_comm]
            · exact absurd rfl hne
          · obtain rfl := mem_singleton.mp hu
            cases b
            · exact absurd rfl hne
            · exact h1)
      rw [sum_pair (by simp)] at h2
      have h3 := Ideal.add_mem _ (le_parameterIdeal (edgeSystem K s) h2)
        (Ideal.mul_mem_left _ (X (.inr (i, b))) (hx i))
      rwa [sub_add_cancel] at h3
  refine ⟨?_, finite_quotient hpow, ?_, hL, hpow, ?_⟩
  · intro i
    refine Fin.cases ⟨by simpa [edgeSystem, edgeDegrees] using sumX_isHomogeneous _ K,
      by simp [edgeDegrees]⟩ (fun i => ?_) i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [edgeSystem, edgeDegrees, Fin.cons_succ, Fin.snoc_last]
      exact ⟨by simpa using (isHomogeneous_X K (Sum.inl true)).pow 2, by omega⟩
    · simp only [edgeSystem, edgeDegrees, Fin.cons_succ, Fin.snoc_castSucc]
      exact ⟨(isHomogeneous_X K _).add (isHomogeneous_X K _), one_pos⟩
  · rw [natDegree_hPolynomial_edgeJoin, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    simp only [edgeDegrees, Fin.cons_succ, Fin.snoc_castSucc, Fin.snoc_last, Fin.cons_zero]
    simp; omega
  · rw [ite_eq_right (Nat.succ_ne_zero s), powerDim_two, powerDim_two]
    obtain ⟨n, rfl⟩ : ∃ n, s = n + 2 := ⟨s - 2, by omega⟩
    exact (faceCount_edgeJoin_lt n).le

end UnexpectedParametersAcyclic
