import Conjectures.PolynomialJSets.Countable
import Conjectures.PolynomialJSets.Forbidden
import Mathlib.Algebra.MvPolynomial.Cardinal
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
import Mathlib.SetTheory.Cardinal.Pigeonhole

/-!
# Failure of the splitting properties in an uncountable semigroup

This module proves the theorem of Section 1 of `SPLITTING.md`. The ring is `ℤ[X_ξ : ξ ∈ κ]` and the
semigroup consists of the polynomials with positive constant term.
-/

namespace PolynomialJSets

open MvPolynomial

section Construction

variable {κ : Type}

/-- The semigroup of all integer polynomials with positive constant term. -/
def posConst (κ : Type) : Set (MvPolynomial κ ℤ) := {s | 0 < constantCoeff s}

theorem mem_posConst {s : MvPolynomial κ ℤ} : s ∈ posConst κ ↔ 0 < constantCoeff s := Iff.rfl

theorem isAmbient_posConst (κ : Type) : IsAmbient (posConst κ) where
  add_mem s hs t ht := by
    have h1 : 0 < constantCoeff s := hs
    have h2 : 0 < constantCoeff t := ht
    change 0 < constantCoeff (s + t)
    rw [map_add]; omega
  zero_notMem h := by
    have : 0 < constantCoeff (0 : MvPolynomial κ ℤ) := h
    simp at this
  diff d := by
    refine ⟨d + C (|constantCoeff d| + 1), ?_, C (|constantCoeff d| + 1), ?_, by ring⟩
    · rw [mem_posConst, map_add, constantCoeff_C]
      have := neg_abs_le (constantCoeff d)
      omega
    · rw [mem_posConst, constantCoeff_C]; positivity

/-- There is a map to polynomials in countably many variables whose fibers consist of polynomials
that agree up to a permutation of the variables. -/
theorem exists_type_map (κ : Type) [Infinite κ] : ∃ τ : MvPolynomial κ ℤ → MvPolynomial ℕ ℤ,
    ∀ q q', τ q = τ q' → ∃ e : κ ≃ κ, rename e q = q' := by
  classical
  let g : ℕ ↪ κ := Infinite.natEmbedding κ
  have h : ∀ q : MvPolynomial κ ℤ, ∃ (e : κ ≃ κ) (r : MvPolynomial ℕ ℤ), rename g r = rename e q := by
    intro q
    let n := q.vars.card
    let x : Fin n ↪ κ := q.vars.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
    let y : Fin n ↪ κ := Fin.valEmbedding.trans g
    obtain ⟨e, he⟩ := (Equiv.Perm.isMultiplyPretransitive κ n).exists_smul_eq x y
    obtain ⟨r, hr⟩ := exists_rename_eq_of_vars_subset_range (rename e q) g g.injective (by
      intro z hz
      obtain ⟨v, hv, rfl⟩ := mem_vars_rename _ _ hz
      have h1 := congrArg (fun f : Fin n ↪ κ => f (q.vars.equivFin ⟨v, hv⟩)) he
      refine ⟨(q.vars.equivFin ⟨v, hv⟩ : Fin n), ?_⟩
      have h2 : e (x (q.vars.equivFin ⟨v, hv⟩)) = y (q.vars.equivFin ⟨v, hv⟩) := h1
      have h3 : x (q.vars.equivFin ⟨v, hv⟩) = v := by simp [x]
      rw [h3] at h2
      exact h2.symm)
    exact ⟨e, r, hr⟩
  choose e τ hτ using h
  refine ⟨τ, fun q q' hq => ⟨(e q).trans (e q').symm, ?_⟩⟩
  have h1 : rename (e q) q = rename (e q') q' := by rw [← hτ, ← hτ, hq]
  have h2 := congrArg (rename (e q').symm) h1
  rw [rename_rename, rename_rename, Equiv.symm_comp_self, rename_id_apply] at h2
  exact h2

/-- The set (2) of `SPLITTING.md`: all positive integers, and the polynomials with positive constant
term whose type and constant term form a pair in `R`. -/
def typedSet (τ : MvPolynomial κ ℤ → MvPolynomial ℕ ℤ) (R : Set (MvPolynomial ℕ ℤ × ℤ)) :
    Set (MvPolynomial κ ℤ) :=
  {s | 0 < constantCoeff s ∧ (nc s = 0 ∨ (τ (nc s), constantCoeff s) ∈ R)}

theorem nc_C_add (a : ℤ) (q : MvPolynomial κ ℤ) : nc (C a + q) = nc q := by
  rw [nc, nc, map_add, constantCoeff_C, C_add]; ring

/-- The set passes every `J_p` test. -/
theorem isJp_typedSet (τ : MvPolynomial κ ℤ → MvPolynomial ℕ ℤ)
    (hτ : ∀ q q', τ q = τ q' → ∃ e : κ ≃ κ, rename e q = q') (B : Set (MvPolynomial ℕ ℤ × ℤ))
    (hB : ∀ R : Finset (MvPolynomial ℕ ℤ × ℤ), Allowed (R : Set (MvPolynomial ℕ ℤ × ℤ)) →
      ∀ N : ℕ, ∃ a : ℤ, (N : ℤ) ≤ a ∧ ∀ z ∈ R, (z.1, a + z.2) ∈ B) :
    IsJp (posConst κ) (typedSet τ B) := by
  classical
  intro F Q _ _ hFS hQ
  let ι := {x // x ∈ Q ×ˢ F}
  let P : ι → Polynomial (MvPolynomial κ ℤ) := fun i => i.1.1
  let f : ι → ℕ → MvPolynomial κ ℤ := fun i => i.1.2
  obtain ⟨H, hH, hbad⟩ := exists_not_bad P (fun i => (hQ _ (Finset.mem_product.1 i.2).1).2) f
    (fun i n => hFS _ (Finset.mem_product.1 i.2).2 n)
  let val : ι → MvPolynomial κ ℤ := fun i => (P i).eval (∑ h ∈ H, f i h)
  let R : Finset (MvPolynomial ℕ ℤ × ℤ) :=
    ((Finset.univ : Finset ι).filter fun i => nc (val i) ≠ 0).image
      fun i => (τ (nc (val i)), constantCoeff (val i))
  have hR : Allowed (R : Set (MvPolynomial ℕ ℤ × ℤ)) := by
    rintro ρ b t ht u hu ⟨h1, h2⟩
    have pick : ∀ z : ℤ, (ρ, z) ∈ (R : Set (MvPolynomial ℕ ℤ × ℤ)) →
        ∃ i, nc (val i) ≠ 0 ∧ τ (nc (val i)) = ρ ∧ constantCoeff (val i) = z := by
      intro z hz
      obtain ⟨i, hi, h⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
      exact ⟨i, (Finset.mem_filter.1 hi).2, congrArg Prod.fst h, congrArg Prod.snd h⟩
    choose K hK1 hK2 hK3 using fun k => pick _ (h1 k)
    choose K' hK1' hK2' hK3' using fun k => pick _ (h2 k)
    exact hbad (K, K') ⟨⟨b, t, ht, u, hu, hK3, hK3'⟩,
      hτ _ _ ((hK2 3).trans (hK2' 3).symm), hK1' 3⟩
  obtain ⟨a, ha, haB⟩ := hB R hR (∑ i, (constantCoeff (val i)).natAbs + 1)
  refine ⟨C a, by rw [mem_posConst, constantCoeff_C]; omega, H, hH, ?_⟩
  intro p hp g hg
  let i : ι := ⟨(p, g), Finset.mem_product.2 ⟨hp, hg⟩⟩
  change C a + val i ∈ typedSet τ B
  have h1 : (constantCoeff (val i)).natAbs ≤ ∑ i, (constantCoeff (val i)).natAbs :=
    Finset.single_le_sum (f := fun i => (constantCoeff (val i)).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
  refine ⟨by rw [map_add, constantCoeff_C]; omega, ?_⟩
  rw [nc_C_add, map_add, constantCoeff_C]
  by_cases h : nc (val i) = 0
  · exact Or.inl h
  · exact Or.inr (haB _ (Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩, rfl⟩))

/-- The countable set `D_ξ` of `SPLITTING.md`. -/
def slice (ξ : κ) : Set (MvPolynomial κ ℤ) :=
  {s | ∃ a : ℤ, 0 < a ∧ ∃ t ∈ E₀, s = C a + C (t : ℤ) * X ξ}

theorem countable_slice (ξ : κ) : (slice ξ).Countable := by
  refine (Set.countable_range fun z : ℤ × ℕ => (C z.1 + C (z.2 : ℤ) * X ξ : MvPolynomial κ ℤ)).mono ?_
  rintro s ⟨a, -, t, -, rfl⟩
  exact ⟨(a, t), rfl⟩

theorem slice_eq {ξ η : κ} {s : MvPolynomial κ ℤ} (h : s ∈ slice ξ) (h' : s ∈ slice η) : ξ = η := by
  classical
  obtain ⟨a, -, t, ht, rfl⟩ := h
  obtain ⟨b, -, u, hu, he⟩ := h'
  by_contra hne
  have h1 := congrArg (eval fun i => if i = ξ then (1 : ℤ) else 0) he
  have h2 := congrArg constantCoeff he
  have := FSum_pos ht
  simp [Ne.symm hne] at h1 h2
  omega

/-- Every `J_p`-subset of the typed set meets every slice. -/
theorem meets_slice (τ : MvPolynomial κ ℤ → MvPolynomial ℕ ℤ) (B : Set (MvPolynomial ℕ ℤ × ℤ))
    (hB : Allowed B) (A : Set (MvPolynomial κ ℤ)) (hA : A ⊆ typedSet τ B)
    (hJ : IsJp (posConst κ) A) (ξ : κ) : (A ∩ slice ξ).Nonempty := by
  classical
  let f₀ : ℕ → MvPolynomial κ ℤ := fun n => C (M (2 * n) : ℤ)
  let f₁ : ℕ → MvPolynomial κ ℤ := fun n => C (M (2 * n + 1) : ℤ)
  let q : Fin 4 → Polynomial (MvPolynomial κ ℤ) :=
    ![Polynomial.X, 2 * Polynomial.X, Polynomial.X + Polynomial.X ^ 2,
      Polynomial.X + Polynomial.X ^ 3]
  have Mpos : ∀ n, (0 : ℤ) < M n := fun n => by have := four_le_M n; omega
  obtain ⟨a, ha, H, hH, h⟩ := hJ {f₀, f₁}
    (insert (Polynomial.C (X ξ) * Polynomial.X) (Finset.univ.image q)) (by simp) (by simp)
    (by
      intro f hf n
      rcases Finset.mem_insert.1 hf with rfl | hf
      · rw [mem_posConst, constantCoeff_C]; exact Mpos _
      · rw [Finset.mem_singleton.1 hf]
        rw [mem_posConst, constantCoeff_C]; exact Mpos _)
    (by
      intro P hP
      refine ⟨Set.mem_univ _, ?_⟩
      rcases Finset.mem_insert.1 hP with rfl | hP
      · simp
      · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hP
        fin_cases k <;> simp [q])
  have sum0 : ∑ h ∈ H, f₀ h = C ((∑ h ∈ H, M (2 * h) : ℕ) : ℤ) := by
    rw [Nat.cast_sum, map_sum]
  have sum1 : ∑ h ∈ H, f₁ h = C ((∑ h ∈ H, M (2 * h + 1) : ℕ) : ℤ) := by
    rw [Nat.cast_sum, map_sum]
  have ht : ∑ h ∈ H, M (2 * h) ∈ E₀ := by
    refine ⟨H.image (2 * ·), hH.image _, ?_, ?_⟩
    · intro i hi
      obtain ⟨n, -, rfl⟩ := Finset.mem_image.1 hi
      exact even_two_mul n
    · rw [Finset.sum_image fun x _ y _ hxy => by omega]
  have hu : ∑ h ∈ H, M (2 * h + 1) ∈ E₁ := by
    refine ⟨H.image (2 * · + 1), hH.image _, ?_, ?_⟩
    · intro i hi
      obtain ⟨n, -, rfl⟩ := Finset.mem_image.1 hi
      exact odd_two_mul_add_one n
    · rw [Finset.sum_image fun x _ y _ hxy => by omega]
  have evq : ∀ (k : Fin 4) (t : ℕ), (q k).eval (C (t : ℤ)) = C (G t k) := by
    intro k t
    fin_cases k <;> simp [q, G]
  -- the shift is an integer
  have hnc : nc a = 0 := by
    by_contra hne
    have key : ∀ k (t : ℕ), a + C (G t k) ∈ A → (τ (nc a), constantCoeff a + G t k) ∈ B := by
      intro k t hk
      obtain ⟨-, h1⟩ := hA hk
      rw [add_comm, nc_C_add, map_add, constantCoeff_C, add_comm (G t k)] at h1
      exact h1.resolve_left hne
    refine hB (τ (nc a)) (constantCoeff a) _ ht _ hu ⟨fun k => key k _ ?_, fun k => key k _ ?_⟩
    · have := h (q k) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))) f₀
        (by simp)
      rwa [sum0, evq] at this
    · have := h (q k) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))) f₁
        (by simp)
      rwa [sum1, evq] at this
  have h5 := h _ (Finset.mem_insert_self _ _) f₀ (by simp)
  refine ⟨_, h5, constantCoeff a, ha, _, ht, ?_⟩
  rw [sum0, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, ← sub_eq_zero.1 hnc,
    mul_comm]

end Construction

open Cardinal

/-- A set that meets every slice in an index set of size `ℵ₂` has at least `ℵ₂` elements. -/
theorem aleph_two_le {κ : Type} (A : Set (MvPolynomial κ ℤ)) (T : Set κ)
    (h : ∀ ξ ∈ T, (A ∩ slice ξ).Nonempty) : #T ≤ #A := by
  choose p hp using fun ξ : T => h ξ.1 ξ.2
  refine mk_le_of_injective (f := fun ξ : T => (⟨p ξ, (hp ξ).1⟩ : A)) fun ξ η he => ?_
  have he' : p ξ = p η := congrArg Subtype.val he
  exact Subtype.ext (slice_eq (hp ξ).2 (he' ▸ (hp η).2))

/-- **The uncountable theorem of `SPLITTING.md`.** There are an integral domain `D`, a semigroup `S`
in Zhang's setting with `ℵ₂` elements, and a `J_p`-set `A ⊆ S` with `ℵ₂` elements such that `A` has
no uncountable family of pairwise disjoint `J_p`-subsets, and no uncountable family of `J_p`-subsets
with pairwise intersections of cardinality less than `ℵ₂`. Moreover every `J_p`-subset of `A` has
`ℵ₂` elements. -/
theorem uncountable_counterexample : ∃ (D : Type) (_ : CommRing D) (_ : IsDomain D) (S A : Set D),
    IsAmbient S ∧ #S = ℵ_ 2 ∧ A ⊆ S ∧ #A = ℵ_ 2 ∧ IsJp S A ∧
    (∀ C ⊆ A, IsJp S C → #C = ℵ_ 2) ∧
    (¬ ∃ U : Set (Set D), ℵ₀ < #U ∧ (∀ C ∈ U, C ⊆ A ∧ IsJp S C) ∧
      ∀ C ∈ U, ∀ C' ∈ U, C ≠ C' → Disjoint C C') ∧
    ¬ ∃ U : Set (Set D), ℵ₀ < #U ∧ (∀ C ∈ U, C ⊆ A ∧ IsJp S C) ∧
      ∀ C ∈ U, ∀ C' ∈ U, C ≠ C' → #(C ∩ C' : Set D) < ℵ_ 2 := by
  classical
  let κ : Type := (ℵ_ 2 : Cardinal.{0}).out
  have hκ : #κ = ℵ_ 2 := mk_out _
  have : Infinite κ := infinite_iff.2 (hκ ▸ aleph0_le_aleph 2)
  have : Countable (MvPolynomial ℕ ℤ) := by
    rw [← mk_le_aleph0_iff]
    refine cardinalMk_le_max.trans ?_
    simp
  obtain ⟨τ, hτ⟩ := exists_type_map κ
  obtain ⟨B, hB, hB'⟩ := exists_typed (MvPolynomial ℕ ℤ)
  let A := typedSet τ B
  have hJ : IsJp (posConst κ) A := isJp_typedSet τ hτ B hB'
  have hD : #(MvPolynomial κ ℤ) ≤ ℵ_ 2 := by
    refine cardinalMk_le_max.trans ?_
    rw [hκ, mk_int]
    exact max_le (max_le (aleph0_le_aleph 2) le_rfl) (aleph0_le_aleph 2)
  have size : ∀ C ⊆ A, IsJp (posConst κ) C → #C = ℵ_ 2 := by
    intro C hC hCJ
    refine le_antisymm ((mk_set_le C).trans hD) ?_
    have := aleph_two_le C Set.univ fun ξ _ => meets_slice τ B hB C hC hCJ ξ
    rwa [mk_univ, hκ] at this
  have hAS : A ⊆ posConst κ := fun s hs => hs.1
  have main : ¬ ∃ U : Set (Set (MvPolynomial κ ℤ)), ℵ₀ < #U ∧
      (∀ C ∈ U, C ⊆ A ∧ IsJp (posConst κ) C) ∧
      ∀ C ∈ U, ∀ C' ∈ U, C ≠ C' → #(C ∩ C' : Set (MvPolynomial κ ℤ)) < ℵ_ 2 := by
    rintro ⟨U, hU, hUJ, hUd⟩
    obtain ⟨V, hVU, hV⟩ := le_mk_iff_exists_subset.1 (aleph_one_le_iff.2 hU)
    -- for each index two members of `V` share a point of the slice
    have pair : ∀ ξ : κ, ∃ p : V × V, p.1 ≠ p.2 ∧ ((p.1.1 ∩ p.2.1) ∩ slice ξ).Nonempty := by
      intro ξ
      choose x hx using fun C : V => meets_slice τ B hB C.1 (hUJ _ (hVU C.2)).1
        (hUJ _ (hVU C.2)).2 ξ
      by_contra hno
      have hinj : Function.Injective fun C : V => (⟨x C, (hx C).2⟩ : slice ξ) := by
        intro C C' h
        by_contra hne
        have h' : x C = x C' := congrArg Subtype.val h
        exact hno ⟨(C, C'), hne, x C, ⟨(hx C).1, h' ▸ (hx C').1⟩, (hx C).2⟩
      have h1 := mk_le_of_injective hinj
      have h2 : #(slice ξ) ≤ ℵ₀ := le_aleph0_iff_set_countable.2 (countable_slice ξ)
      rw [hV] at h1
      exact absurd (h1.trans h2) (not_le.2 aleph0_lt_aleph_one)
    choose p hp1 hp2 using pair
    have hVV : #(V × V) = ℵ_ 1 := by
      rw [← mul_def, hV, mul_eq_self (aleph0_le_aleph 1)]
    have h12 : Order.succ (ℵ_ 1 : Cardinal.{0}) = ℵ_ 2 := by
      rw [succ_aleph]; congr 1; exact one_add_one_eq_two
    obtain ⟨c, hc⟩ := infinite_pigeonhole_card_lt p
      (by rw [hVV, hκ, ← h12]; exact Order.lt_succ _) (hκ ▸ aleph0_le_aleph 2)
    rw [hVV] at hc
    have hc' : ℵ_ 2 ≤ #(p ⁻¹' {c}) := h12 ▸ Order.succ_le_of_lt hc
    have h3 := aleph_two_le (c.1.1 ∩ c.2.1) (p ⁻¹' {c}) fun ξ hξ => by
      have : p ξ = c := hξ
      exact this ▸ hp2 ξ
    have hne : c.1 ≠ c.2 := by
      obtain ⟨ξ⟩ : Nonempty (p ⁻¹' {c}) :=
        mk_ne_zero_iff.1 (((aleph0_pos.trans_le (aleph0_le_aleph 2)).trans_le hc').ne')
      have h4 : p ξ.1 = c := ξ.2
      exact h4 ▸ hp1 ξ.1
    exact absurd (hc'.trans h3) (not_le.2 (hUd _ (hVU c.1.2) _ (hVU c.2.2)
      fun h => hne (Subtype.ext h)))
  refine ⟨MvPolynomial κ ℤ, inferInstance, inferInstance, posConst κ, A, isAmbient_posConst κ, ?_,
    hAS, size A subset_rfl hJ, hJ, size, ?_, main⟩
  · refine le_antisymm ((mk_set_le _).trans hD) ?_
    rw [← size A subset_rfl hJ]
    exact mk_le_mk_of_subset hAS
  · rintro ⟨U, hU, hUJ, hUd⟩
    refine main ⟨U, hU, hUJ, fun C hC C' hC' hne => ?_⟩
    rw [Set.disjoint_iff_inter_eq_empty.1 (hUd C hC C' hC' hne), mk_eq_zero]
    exact aleph0_pos.trans_le (aleph0_le_aleph 2)

/-- The hypothesis of the second transfer assertion holds for `ℵ₂`: a set of size `ℵ₂` contains `ℵ₂`
many pairwise disjoint subsets of size `ℵ₂`. -/
theorem exists_disjoint_subsets (κ : Type) (hκ : #κ = ℵ_ 2) : ∃ V : κ → Set κ,
    (∀ i, #(V i) = ℵ_ 2) ∧ ∀ i j, i ≠ j → Disjoint (V i) (V j) := by
  have h : #(κ × κ) = #κ := by
    rw [← mul_def, hκ, mul_eq_self (aleph0_le_aleph 2)]
  obtain ⟨e⟩ := Cardinal.eq.1 h
  refine ⟨fun i => Set.range fun j => e (i, j), fun i => ?_, fun i j hij => ?_⟩
  · rw [mk_range_eq _ fun a b hab => (Prod.ext_iff.1 (e.injective hab)).2, hκ]
  · rw [Set.disjoint_left]
    rintro x ⟨a, rfl⟩ ⟨b, hb⟩
    exact hij (Prod.ext_iff.1 (e.injective hb)).1.symm

end PolynomialJSets
