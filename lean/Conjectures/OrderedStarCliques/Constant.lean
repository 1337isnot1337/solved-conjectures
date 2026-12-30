import Conjectures.OrderedStarCliques.Triples
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# The constant `c(s, q)`
-/

namespace OrderedStarCliques

open Finset FullStarMatching

open scoped Classical in
/-- `c(s, q)`: the largest number of triples on `s` vertices without `F_{P,q}`. -/
noncomputable def cMax (s q : ℕ) : ℕ :=
  ((univ : Finset (Finset (Finset (Fin s)))).filter fun H =>
    IsTripleSystem H ∧ ¬ ContainsFP q H).sup card

theorem card_le_cMax {s q : ℕ} {H : Finset (Finset (Fin s))} (h1 : IsTripleSystem H)
    (h2 : ¬ ContainsFP q H) : H.card ≤ cMax s q := by
  classical
  exact le_sup (f := card) (mem_filter.2 ⟨mem_univ _, h1, h2⟩)

theorem not_containsFP_empty {V : Type*} [DecidableEq V] {q : ℕ} (hq : 2 ≤ q) :
    ¬ ContainsFP q (∅ : Finset (Finset V)) := by
  rintro ⟨w, b, -, -, -, h⟩
  exact notMem_empty _ (h ⟨0, by omega⟩ ⟨1, by omega⟩ one_pos)

theorem exists_eq_cMax {s q : ℕ} (hq : 2 ≤ q) :
    ∃ H : Finset (Finset (Fin s)), IsTripleSystem H ∧ ¬ ContainsFP q H ∧ H.card = cMax s q := by
  classical
  obtain ⟨H, hH, h⟩ := exists_mem_eq_sup
    ((univ : Finset (Finset (Finset (Fin s)))).filter fun H => IsTripleSystem H ∧ ¬ ContainsFP q H)
    ⟨∅, mem_filter.2 ⟨mem_univ _, fun e he => absurd he (notMem_empty _), not_containsFP_empty hq⟩⟩ card
  exact ⟨H, (mem_filter.1 hH).2.1, (mem_filter.1 hH).2.2, h.symm⟩

section transport
variable {U V : Type*} [DecidableEq U] [DecidableEq V] {f : U → V} {t : ℕ}

theorem ContainsFP.image {H : Finset (Finset U)} (hf : Function.Injective f) (h : ContainsFP t H) :
    ContainsFP t (H.image (Finset.image f)) := by
  obtain ⟨w, b, h1, h2, h3, h4⟩ := h
  refine ⟨f ∘ w, f ∘ b, hf.comp h1, hf.comp h2, fun i j h => h3 i j (hf h), fun i j hij => ?_⟩
  exact mem_image.2 ⟨_, h4 i j hij, by simp [image_insert]⟩

theorem ContainsFP.of_image {H : Finset (Finset U)} (hf : Function.Injective f) (ht : 2 ≤ t)
    (h : ContainsFP t (H.image (Finset.image f))) : ContainsFP t H := by
  obtain ⟨w, b, h1, h2, h3, h4⟩ := h
  have hr : ∀ e ∈ H.image (Finset.image f), ∀ v ∈ e, ∃ u, f u = v := by
    intro e he v hv
    obtain ⟨g, -, rfl⟩ := mem_image.1 he
    obtain ⟨u, -, hu⟩ := mem_image.1 hv; exact ⟨u, hu⟩
  have hw : ∀ j, ∃ u, f u = w j := by
    intro j
    rcases Nat.eq_zero_or_pos j.val with h | h
    · refine hr _ (h4 ⟨0, by omega⟩ ⟨1, by omega⟩ one_pos) _ ?_
      have : j = ⟨0, by omega⟩ := Fin.ext h
      rw [this]; simp
    · exact hr _ (h4 ⟨0, by omega⟩ j h) _ (by simp)
  have hb : ∀ i, ∃ u, f u = b i := fun i =>
    hr _ (h4 i ⟨i.val + 1, by omega⟩ (Nat.lt_succ_self _)) _ (by simp)
  choose w' hw' using hw
  choose b' hb' using hb
  refine ⟨w', b', fun i j h => h1 (by rw [← hw', ← hw', h]), fun i j h => h2 (by rw [← hb', ← hb', h]),
    fun i j h => h3 i j (by rw [← hw', ← hb', h]), fun i j hij => ?_⟩
  obtain ⟨e, he, hee⟩ := mem_image.1 (h4 i j hij)
  have : e = {b' i, w' ⟨i.val, by omega⟩, w' j} := by
    apply image_injective hf
    rw [hee]; simp [image_insert, hw', hb']
  rwa [← this]

end transport

section onSet
variable {V : Type*} [DecidableEq V] {A : Finset V} {s q : ℕ}

theorem exists_param (hA : A.card = s) : ∃ f : Fin s → V, Function.Injective f ∧ univ.image f = A := by
  let e : Fin s ≃ A := (Fintype.equivFinOfCardEq (by simpa using hA)).symm
  refine ⟨fun i => (e i).1, Subtype.val_injective.comp e.injective, ?_⟩
  ext v
  simp only [mem_image, mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ => hi ▸ (e i).2, fun hv => ⟨e.symm ⟨v, hv⟩, by simp⟩⟩

theorem card_le_cMax_of_subset (hA : A.card = s) {H₀ : Finset (Finset V)} (h1 : IsTripleSystem H₀)
    (hs : ∀ e ∈ H₀, e ⊆ A) (h2 : ¬ ContainsFP q H₀) : H₀.card ≤ cMax s q := by
  classical
  obtain ⟨f, hf, hfA⟩ := exists_param hA
  let H₁ : Finset (Finset (Fin s)) := univ.filter fun e => e.image f ∈ H₀
  have h3 : H₁.image (Finset.image f) = H₀ := by
    ext e
    constructor
    · intro he; obtain ⟨g, hg, rfl⟩ := mem_image.1 he; exact (mem_filter.1 hg).2
    · intro he
      obtain ⟨g, -, rfl⟩ := subset_image_iff.1 ((hs e he).trans hfA.ge)
      exact mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, he⟩)
  rw [← h3, card_image_of_injective _ (image_injective hf)]
  refine card_le_cMax (fun e he => ?_) fun h => h2 (h3 ▸ h.image hf)
  rw [← card_image_of_injective e hf]; exact h1 _ (mem_filter.1 he).2

theorem exists_extremal_on (hq : 2 ≤ q) (hA : A.card = s) : ∃ H₀ : Finset (Finset V),
    IsTripleSystem H₀ ∧ (∀ e ∈ H₀, e ⊆ A) ∧ ¬ ContainsFP q H₀ ∧ H₀.card = cMax s q := by
  obtain ⟨f, hf, hfA⟩ := exists_param hA
  obtain ⟨H, h1, h2, h3⟩ := exists_eq_cMax (s := s) hq
  refine ⟨H.image (Finset.image f), ?_, ?_, fun h => h2 (h.of_image hf hq), ?_⟩
  · intro e he; obtain ⟨g, hg, rfl⟩ := mem_image.1 he
    rw [card_image_of_injective _ hf]; exact h1 g hg
  · intro e he; obtain ⟨g, hg, rfl⟩ := mem_image.1 he
    rw [← hfA]; exact image_subset_image (subset_univ _)
  · rw [card_image_of_injective _ (image_injective hf), h3]

end onSet

/-- On fewer than `2 q - 1` vertices all triples are allowed. -/
theorem cMax_eq_choose {s q : ℕ} (hs : s < 2 * q - 1) : cMax s q = s.choose 3 := by
  classical
  apply le_antisymm
  · refine Finset.sup_le fun H hH => ?_
    have h1 := (mem_filter.1 hH).2.1
    calc H.card ≤ ((univ : Finset (Fin s)).powersetCard 3).card :=
          card_le_card fun e he => mem_powersetCard.2 ⟨subset_univ _, h1 e he⟩
      _ = _ := by simp
  · have h1 : ((univ : Finset (Fin s)).powersetCard 3).card = s.choose 3 := by simp
    rw [← h1]
    refine card_le_cMax (fun e he => (mem_powersetCard.1 he).2) ?_
    rintro ⟨w, b, hw, hb, hd, -⟩
    have h2 : Function.Injective (Sum.elim w b) := hw.sumElim hb fun j i h => hd i j h.symm
    have := Fintype.card_le_of_injective _ h2
    simp only [Fintype.card_sum, Fintype.card_fin] at this
    omega

/-! ### The finite computation of `c(s, q)` -/

/-- The triples of the copy of `F_{P,q}` with vertices `w`, `b`. -/
def copyFP {V : Type*} [DecidableEq V] {q : ℕ} (w : Fin q → V) (b : Fin (q - 1) → V) :
    Finset (Finset V) :=
  ((univ : Finset (Fin (q - 1) × Fin q)).filter fun z => z.1.val < z.2.val).image fun z =>
    {b z.1, w ⟨z.1.val, by omega⟩, w z.2}

open scoped Classical in
/-- All copies of `F_{P,q}` on the vertex set `Fin s`, as sets of triples. -/
noncomputable def copies (s q : ℕ) : Finset (Finset (Finset (Fin s))) :=
  univ.filter fun J => ∃ (w : Fin q → Fin s) (b : Fin (q - 1) → Fin s), Function.Injective w ∧
    Function.Injective b ∧ (∀ i j, b i ≠ w j) ∧ J = copyFP w b

theorem containsFP_iff_copies {s q : ℕ} {H : Finset (Finset (Fin s))} :
    ContainsFP q H ↔ ∃ J ∈ copies s q, J ⊆ H := by
  classical
  constructor
  · rintro ⟨w, b, h1, h2, h3, h4⟩
    refine ⟨copyFP w b, mem_filter.2 ⟨mem_univ _, w, b, h1, h2, h3, rfl⟩, ?_⟩
    refine image_subset_iff.2 fun z hz => h4 z.1 z.2 (mem_filter.1 hz).2
  · rintro ⟨J, hJ, hJH⟩
    obtain ⟨-, w, b, h1, h2, h3, rfl⟩ := mem_filter.1 hJ
    refine ⟨w, b, h1, h2, h3, fun i j hij => hJH (mem_image.2 ⟨(i, j), ?_, rfl⟩)⟩
    exact mem_filter.2 ⟨mem_univ _, hij⟩

theorem copies_triple {s q : ℕ} {J : Finset (Finset (Fin s))} (hJ : J ∈ copies s q) :
    J ⊆ (univ : Finset (Fin s)).powersetCard 3 := by
  classical
  obtain ⟨-, w, b, h1, -, h3, rfl⟩ := mem_filter.1 hJ
  refine image_subset_iff.2 fun z hz => mem_powersetCard.2 ⟨subset_univ _, card_eq_three.2
    ⟨_, _, _, h3 _ _, h3 _ _, fun h => ?_, rfl⟩⟩
  have := congrArg Fin.val (h1 h)
  have := (mem_filter.1 hz).2
  simp only at *; omega

open Polynomial in
/-- The polynomial from inclusion and exclusion over sets of copies. -/
noncomputable def copyPoly (s q : ℕ) : ℤ[X] :=
  ∑ D ∈ (copies s q).powerset, (-1) ^ D.card *
    (X ^ (D.biUnion id).card * (1 + X) ^ (s.choose 3 - (D.biUnion id).card))

open Polynomial in
theorem sum_between {α : Type*} [DecidableEq α] {U T : Finset α} (hU : U ⊆ T) :
    ∑ H ∈ T.powerset with U ⊆ H, (X : ℤ[X]) ^ H.card = X ^ U.card * (1 + X) ^ (T.card - U.card) := by
  have h1 : ∑ K ∈ (T \ U).powerset, (X : ℤ[X]) ^ K.card = (1 + X) ^ (T.card - U.card) := by
    rw [← card_sdiff_of_subset hU, add_comm, ← sum_pow_mul_eq_add_pow]
    exact sum_congr rfl fun K _ => by rw [one_pow, mul_one]
  rw [← h1, mul_sum]
  symm
  refine sum_nbij' (fun K => U ∪ K) (fun H => H \ U) ?_ ?_ ?_ ?_ ?_
  · intro K hK
    exact mem_filter.2 ⟨mem_powerset.2 (union_subset hU ((mem_powerset.1 hK).trans sdiff_subset)),
      subset_union_left⟩
  · intro H hH
    exact mem_powerset.2 (sdiff_subset_sdiff (mem_powerset.1 (mem_filter.1 hH).1) subset_rfl)
  · intro K hK
    exact union_sdiff_cancel_left (disjoint_of_subset_right (mem_powerset.1 hK) disjoint_sdiff)
  · intro H hH; exact union_sdiff_of_subset (mem_filter.1 hH).2
  · intro K hK
    rw [card_union_of_disjoint (disjoint_of_subset_right (mem_powerset.1 hK) disjoint_sdiff), pow_add]

open Polynomial in
/-- The polynomial counts the avoiding systems by size. -/
theorem copyPoly_eq (s q : ℕ) : copyPoly s q =
    ∑ H ∈ ((univ : Finset (Fin s)).powersetCard 3).powerset with ∀ J ∈ copies s q, ¬ J ⊆ H,
      (X : ℤ[X]) ^ H.card := by
  classical
  set T := (univ : Finset (Fin s)).powersetCard 3 with hT
  have hTc : T.card = s.choose 3 := by simp [hT]
  have h1 : copyPoly s q = ∑ D ∈ (copies s q).powerset, (-1) ^ D.card *
      ∑ H ∈ T.powerset, if D.biUnion id ⊆ H then (X : ℤ[X]) ^ H.card else 0 := by
    refine sum_congr rfl fun D hD => ?_
    rw [← sum_filter, sum_between, hTc]
    exact biUnion_subset.2 fun J hJ => copies_triple (mem_powerset.1 hD hJ)
  rw [h1]
  simp_rw [mul_sum]
  rw [sum_comm, sum_filter]
  refine sum_congr rfl fun H _ => ?_
  have h2 : ∑ D ∈ (copies s q).powerset, (-1 : ℤ[X]) ^ D.card *
      (if D.biUnion id ⊆ H then X ^ H.card else 0) =
      (∑ D ∈ ((copies s q).filter (· ⊆ H)).powerset, (-1 : ℤ[X]) ^ D.card) * X ^ H.card := by
    rw [sum_mul]
    have h3 : ((copies s q).filter (· ⊆ H)).powerset =
        (copies s q).powerset.filter fun D => D.biUnion id ⊆ H := by
      ext D
      simp only [mem_powerset, mem_filter, biUnion_subset, id]
      exact ⟨fun h => ⟨fun J hJ => (mem_filter.1 (h hJ)).1, fun J hJ => (mem_filter.1 (h hJ)).2⟩,
        fun h J hJ => mem_filter.2 ⟨h.1 hJ, h.2 J hJ⟩⟩
    rw [h3, sum_filter]
    exact sum_congr rfl fun D _ => by split_ifs <;> simp
  rw [h2]
  have h4 : (∑ D ∈ ((copies s q).filter (· ⊆ H)).powerset, (-1 : ℤ[X]) ^ D.card) =
      if (copies s q).filter (· ⊆ H) = ∅ then 1 else 0 := by
    have := congrArg (Int.cast : ℤ → ℤ[X])
      (sum_powerset_neg_one_pow_card (x := (copies s q).filter (· ⊆ H)))
    push_cast at this
    exact this
  rw [h4]
  by_cases h5 : (copies s q).filter (· ⊆ H) = ∅
  · rw [ite_eq_left h5, ite_eq_left fun J hJ => filter_eq_empty_iff.1 h5 hJ, one_mul]
  · rw [ite_eq_right h5, ite_eq_right fun h => h5 (filter_eq_empty_iff.2 fun J hJ => h J hJ), zero_mul]

open Polynomial in
/-- `c(s, q)` is the degree of the inclusion and exclusion polynomial. -/
theorem cMax_eq_natDegree {s q : ℕ} (hq : 2 ≤ q) : cMax s q = (copyPoly s q).natDegree := by
  classical
  rw [copyPoly_eq]
  set F := ((univ : Finset (Fin s)).powersetCard 3).powerset.filter fun H =>
    ∀ J ∈ copies s q, ¬ J ⊆ H with hF
  have hmem : ∀ H, H ∈ F ↔ IsTripleSystem H ∧ ¬ ContainsFP q H := by
    intro H
    rw [hF, mem_filter, mem_powerset, containsFP_iff_copies]
    push Not
    refine and_congr_left fun _ => ⟨fun h e he => (mem_powersetCard.1 (h he)).2,
      fun h e he => mem_powersetCard.2 ⟨subset_univ _, h e he⟩⟩
  apply le_antisymm
  · refine le_natDegree_of_ne_zero ?_
    obtain ⟨H, h1, h2, h3⟩ := exists_eq_cMax (s := s) hq
    rw [finsetSum_coeff]
    simp_rw [coeff_X_pow]
    rw [sum_boole, Nat.cast_ne_zero]
    exact (card_pos.2 ⟨H, mem_filter.2 ⟨(hmem H).2 ⟨h1, h2⟩, h3.symm⟩⟩).ne'
  · refine natDegree_sum_le_of_forall_le _ _ fun H hH => ?_
    rw [natDegree_X_pow]
    exact card_le_cMax ((hmem H).1 hH).1 ((hmem H).1 hH).2

end OrderedStarCliques
