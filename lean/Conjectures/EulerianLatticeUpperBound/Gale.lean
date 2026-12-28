import Conjectures.EulerianLatticeUpperBound.Cyclic
import Conjectures.EulerianLatticeUpperBound.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Face numbers of cyclic polytopes

Faces are described by sets of natural numbers below `n`.  For facets this gives Gale's evenness
condition.  From it follow the bound `f_{d-1} ≤ 2 (n choose ⌊d/2⌋)`, the numbers of facets for
`d = 5`, and the estimates in dimension at most four that are used in Proposition 3.
-/

namespace EulerianLatticeUpperBound

open Finset

/-- `IsFace` for a set of natural numbers below `n`. -/
def FaceN (d n : ℕ) (A : Finset ℕ) : Prop :=
  ∃ p : Polynomial ℝ, p.natDegree ≤ d ∧
    ∀ x < n, 0 ≤ p.eval (x : ℝ) ∧ (p.eval (x : ℝ) = 0 ↔ x ∈ A)

open scoped Classical in
/-- The faces of `C(d, n)` with `m` vertices. -/
noncomputable def Faces (d n m : ℕ) : Finset (Finset ℕ) := {A ∈ (range n).powersetCard m | FaceN d n A}

lemma mem_Faces {d n m : ℕ} {A : Finset ℕ} :
    A ∈ Faces d n m ↔ A ⊆ range n ∧ #A = m ∧ FaceN d n A := by
  classical
  rw [Faces, mem_filter, mem_powersetCard, and_assoc]

lemma cyclicF_card (d n k : ℕ) (hk : k < d) : cyclicF d n k = #(Faces d n (k + 1)) := by
  classical
  rw [cyclicF_eq d n k hk, Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine card_bij (fun T _ => T.map Fin.valEmbedding) ?_ ?_ ?_
  · intro T hT
    obtain ⟨h1, p, h2, h3⟩ := (mem_filter.1 hT).2
    refine mem_Faces.2 ⟨fun x hx => ?_, by rw [card_map, h1], p, h2, fun x hx => ?_⟩
    · obtain ⟨i, -, rfl⟩ := mem_map.1 hx
      exact mem_range.2 i.2
    · refine ⟨(h3 ⟨x, hx⟩).1, (h3 ⟨x, hx⟩).2.trans ?_⟩
      simp only [mem_map, Fin.valEmbedding_apply]
      exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨i, h, e⟩ => by subst e; exact h⟩
  · intro T _ T' _ h
    exact map_injective _ h
  · intro A hA
    obtain ⟨h1, h2, p, h3, h4⟩ := mem_Faces.1 hA
    have e : (univ.filter fun i : Fin n => i.val ∈ A).map Fin.valEmbedding = A := by
      ext x
      simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply]
      exact ⟨fun ⟨i, h, e⟩ => e ▸ h, fun h => ⟨⟨x, mem_range.1 (h1 h)⟩, h, rfl⟩⟩
    refine ⟨_, mem_filter.2 ⟨mem_univ _, ?_, p, h3, fun i => ?_⟩, e⟩
    · rw [← card_map Fin.valEmbedding, e, h2]
    · simpa using h4 i.val i.2

/-! ### Small faces -/

/-- All sets of at most `d / 2` vertices are faces. -/
lemma faceN_small (d n : ℕ) (A : Finset ℕ) (h : 2 * #A ≤ d) : FaceN d n A := by
  refine ⟨∏ a ∈ A, (Polynomial.X - Polynomial.C (a : ℝ)) ^ 2, ?_, fun x _ => ?_⟩
  · refine (Polynomial.natDegree_prod_le _ _).trans ?_
    simp only [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, sum_const, smul_eq_mul]
    omega
  · simp only [Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C]
    refine ⟨prod_nonneg fun _ _ => sq_nonneg _, ?_⟩
    rw [prod_eq_zero_iff]
    constructor
    · rintro ⟨a, ha, h⟩
      have : (x : ℝ) = a := by simpa [sub_eq_zero] using h
      rwa [Nat.cast_injective this]
    · intro hx; exact ⟨x, hx, by simp⟩

/-- `f_k(C(d, n)) = (n choose k + 1)` for `2 (k + 1) ≤ d`. -/
theorem cyclicF_small (d n k : ℕ) (h : 2 * (k + 1) ≤ d) : cyclicF d n k = n.choose (k + 1) := by
  rw [cyclicF_card d n k (by omega)]
  have : Faces d n (k + 1) = (range n).powersetCard (k + 1) := by
    ext A
    rw [mem_Faces, mem_powersetCard]
    exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h' => ⟨h'.1, h'.2, faceN_small d n A (by omega)⟩⟩
  rw [this, card_powersetCard, card_range]

lemma cyclicF_le_choose (d n k : ℕ) (hk : k < d) : cyclicF d n k ≤ n.choose (k + 1) := by
  classical
  rw [cyclicF_card d n k hk, Faces]
  refine (card_filter_le _ _).trans ?_
  rw [card_powersetCard, card_range]

/-! ### Gale's evenness condition -/

/-- The number of members of `A` above `x`. -/
def above (A : Finset ℕ) (x : ℕ) : ℕ := #{t ∈ A | x < t}

lemma above_succ (A : Finset ℕ) (x : ℕ) :
    above A x = above A (x + 1) + if x + 1 ∈ A then 1 else 0 := by
  unfold above
  by_cases h : x + 1 ∈ A
  · have e : A.filter (fun t => x < t) = insert (x + 1) (A.filter fun t => x + 1 < t) := by
      ext t; simp only [mem_filter, mem_insert]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases h3 : t = x + 1
        · exact Or.inl h3
        · exact Or.inr ⟨h1, by omega⟩
      · rintro (rfl | h1)
        · exact ⟨h, by omega⟩
        · exact ⟨h1.1, by omega⟩
    rw [e, card_insert_of_notMem (by simp)]; simp [h]
  · have e : A.filter (fun t => x < t) = A.filter fun t => x + 1 < t := by
      ext t; simp only [mem_filter]
      constructor
      · rintro ⟨h1, h2⟩
        have : t ≠ x + 1 := by rintro rfl; exact h h1
        exact ⟨h1, by omega⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
    rw [e]; simp [h]

lemma prod_sign (A : Finset ℕ) (x : ℕ) (hx : x ∉ A) :
    ∃ c : ℝ, 0 < c ∧ ∏ a ∈ A, ((x : ℝ) - a) = c * (-1) ^ above A x := by
  classical
  refine ⟨∏ a ∈ A, |(x : ℝ) - a|, prod_pos fun a ha => abs_pos.2 ?_, ?_⟩
  · rw [sub_ne_zero]; intro h; exact hx (Nat.cast_injective h ▸ ha)
  · rw [above, ← prod_const, prod_filter, ← prod_mul_distrib]
    refine prod_congr rfl fun a _ => ?_
    split_ifs with h
    · have : (x : ℝ) < a := by exact_mod_cast h
      rw [abs_of_neg (by linarith)]; ring
    · have : (a : ℝ) ≤ x := by exact_mod_cast not_lt.1 h
      rw [abs_of_nonneg (by linarith)]; ring

/-- A polynomial vanishing on `A` is divisible by the product of the linear factors. -/
lemma factor (A : Finset ℕ) (d : ℕ) (p : Polynomial ℝ) (hp : p.natDegree ≤ d) (hA : #A ≤ d)
    (h : ∀ a ∈ A, p.eval (a : ℝ) = 0) :
    ∃ r : Polynomial ℝ, r.natDegree ≤ d - #A ∧
      ∀ x : ℝ, p.eval x = (∏ a ∈ A, (x - (a : ℝ))) * r.eval x := by
  have hdvd : (∏ a ∈ A, (Polynomial.X - Polynomial.C (a : ℝ))) ∣ p := by
    refine Finset.prod_dvd_of_coprime ?_ fun a ha => Polynomial.dvd_iff_isRoot.2 (h a ha)
    intro a _ b _ hab
    exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      (sub_ne_zero.2 fun h => hab (Nat.cast_injective h)).isUnit
  obtain ⟨r, hr⟩ := hdvd
  refine ⟨r, ?_, fun x => by rw [hr]; simp [Polynomial.eval_prod]⟩
  by_cases hr0 : r = 0
  · simp [hr0]
  have hm : (∏ a ∈ A, (Polynomial.X - Polynomial.C (a : ℝ))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun a _ => Polynomial.monic_X_sub_C _
  rw [hr, hm.natDegree_mul' hr0,
    Polynomial.natDegree_prod_of_monic _ _ fun a _ => Polynomial.monic_X_sub_C _] at hp
  simp only [Polynomial.natDegree_X_sub_C, sum_const, smul_eq_mul, mul_one] at hp
  omega

/-- **Gale's evenness condition**, in the form: a set `A` of `d` parameters spans a facet only if
the numbers of members of `A` above the parameters outside `A` all have the same parity. -/
lemma gale {d n : ℕ} {A : Finset ℕ} (h : A ∈ Faces d n d) :
    ∃ ε < 2, ∀ x < n, x ∉ A → above A x % 2 = ε := by
  obtain ⟨h1, h2, p, h3, h4⟩ := mem_Faces.1 h
  obtain ⟨r, hr, he⟩ := factor A d p h3 h2.le fun a ha => (h4 a (mem_range.1 (h1 ha))).2.2 ha
  obtain ⟨c, rfl⟩ : ∃ c, r = Polynomial.C c :=
    ⟨_, Polynomial.eq_C_of_natDegree_le_zero (by omega)⟩
  simp only [Polynomial.eval_C] at he
  have key : ∀ x < n, x ∉ A → 0 < (-1 : ℝ) ^ above A x * c := by
    intro x hx hxA
    obtain ⟨b, hb, e⟩ := prod_sign A x hxA
    have h5 : 0 < p.eval (x : ℝ) :=
      lt_of_le_of_ne (h4 x hx).1 fun h => hxA ((h4 x hx).2.1 h.symm)
    rw [he, e, mul_assoc] at h5
    exact (mul_pos_iff_of_pos_left hb).1 h5
  rcases lt_or_ge 0 c with hc | hc
  · refine ⟨0, by omega, fun x hx hxA => ?_⟩
    have := key x hx hxA
    rcases Nat.even_or_odd (above A x) with h | h
    · exact Nat.even_iff.1 h
    · rw [h.neg_one_pow] at this; linarith
  · refine ⟨1, by omega, fun x hx hxA => ?_⟩
    have := key x hx hxA
    rcases Nat.even_or_odd (above A x) with h | h
    · rw [h.neg_one_pow] at this; linarith
    · exact Nat.odd_iff.1 h

/-- Every other member of `A`, starting with the second largest one. -/
def odds (A : Finset ℕ) : Finset ℕ := {t ∈ A | above A t % 2 = 1}

lemma card_odds (A : Finset ℕ) : #(odds A) = #A / 2 := by
  induction A using Finset.induction_on_min with
  | empty => simp [odds]
  | insert a s ha ih =>
    have hs : a ∉ s := fun h => lt_irrefl _ (ha a h)
    have h1 : ∀ t ∈ s, above (insert a s) t = above s t := by
      intro t ht
      rw [above, above, filter_insert, ite_eq_right (ha t ht).not_gt]
    have h2 : above (insert a s) a = #s := by
      rw [above, filter_insert, ite_eq_right (lt_irrefl a), filter_true_of_mem ha]
    have h3 : (s.filter fun t => above (insert a s) t % 2 = 1) = odds s :=
      filter_congr fun t ht => by rw [h1 t ht]
    rw [odds, filter_insert, h2, h3, card_insert_of_notMem hs]
    split_ifs with h
    · have h4 : a ∉ odds s := fun h => hs (mem_filter.1 h).1
      rw [card_insert_of_notMem h4, ih]; omega
    · rw [ih]; omega

lemma above_zero {A : Finset ℕ} (h : 0 ∈ A) : above A 0 + 1 = #A := by
  have : A.filter (fun t => 0 < t) = A.erase 0 := by
    ext t; simp only [mem_filter, mem_erase]; exact ⟨fun h => ⟨by omega, h.1⟩, fun h => ⟨h.2, by omega⟩⟩
  rw [above, this, card_erase_add_one h]

lemma above_zero' {A : Finset ℕ} (h : 0 ∉ A) : above A 0 = #A := by
  rw [above, filter_true_of_mem]
  intro t ht
  exact Nat.pos_of_ne_zero (by rintro rfl; exact h ht)

lemma above_last {n : ℕ} {A : Finset ℕ} (h : A ⊆ range n) : above A (n - 1) = 0 := by
  rw [above, card_eq_zero, filter_eq_empty_iff]
  intro t ht
  have := mem_range.1 (h ht); omega

lemma lt_of_above {n : ℕ} {A : Finset ℕ} (h : A ⊆ range n) {t : ℕ} (ht : above A t % 2 = 1) :
    t + 1 < n := by
  have : 0 < above A t := by omega
  obtain ⟨u, hu⟩ := card_pos.1 this
  obtain ⟨h1, h2⟩ := mem_filter.1 hu
  have := mem_range.1 (h h1); omega

/-- A set of even type is determined by its odd members. -/
lemma recon0 {n : ℕ} {A : Finset ℕ} (h : ∀ x < n, x ∉ A → above A x % 2 = 0) (t : ℕ) (ht : t < n) :
    t ∈ A ↔ t ∈ odds A ∨ (∃ u ∈ odds A, u + 1 = t) ∨ (t = 0 ∧ #A % 2 = 1) := by
  have hs := above_succ A
  constructor
  · intro htA
    by_cases h1 : above A t % 2 = 1
    · exact Or.inl (mem_filter.2 ⟨htA, h1⟩)
    · rcases t with _ | t
      · have := above_zero htA
        exact Or.inr (Or.inr ⟨rfl, by omega⟩)
      · have h2 := hs t
        rw [ite_eq_left htA] at h2
        refine Or.inr (Or.inl ⟨t, mem_filter.2 ⟨?_, by omega⟩, rfl⟩)
        by_contra h3
        have := h t (by omega) h3
        omega
  · rintro (h1 | ⟨u, hu, rfl⟩ | ⟨rfl, h1⟩)
    · exact (mem_filter.1 h1).1
    · by_contra h3
      have h2 := hs u
      rw [ite_eq_right h3] at h2
      have := h _ ht h3
      have := (mem_filter.1 hu).2
      omega
    · by_contra h3
      have := h 0 ht h3
      rw [above_zero' h3] at this; omega

/-- A set of odd type is determined by its odd members. -/
lemma recon1 {n : ℕ} {A : Finset ℕ} (hA : A ⊆ range n)
    (h : ∀ x < n, x ∉ A → above A x % 2 = 1) (t : ℕ) (ht : t < n) :
    t ∈ A ↔ t ∈ odds A ∨ t + 1 ∈ odds A ∨ t = n - 1 := by
  have hs := above_succ A
  constructor
  · intro htA
    by_cases h1 : above A t % 2 = 1
    · exact Or.inl (mem_filter.2 ⟨htA, h1⟩)
    · by_cases h2 : t = n - 1
      · exact Or.inr (Or.inr h2)
      · have h3 : t + 1 ∈ A := by
          by_contra h3
          have h4 := hs t
          rw [ite_eq_right h3] at h4
          have := h _ (by omega) h3
          omega
        have h4 := hs t
        rw [ite_eq_left h3] at h4
        exact Or.inr (Or.inl (mem_filter.2 ⟨h3, by omega⟩))
  · rintro (h1 | h1 | rfl)
    · exact (mem_filter.1 h1).1
    · by_contra h3
      obtain ⟨h4, h5⟩ := mem_filter.1 h1
      have h2 := hs t
      rw [ite_eq_left h4] at h2
      have := h _ ht h3
      omega
    · by_contra h3
      have := h _ ht h3
      rw [above_last hA] at this; omega

/-- Inequality (2) of the written proof in the form that is used: `C(d, n)` has at most
`2 (n choose ⌊d/2⌋)` facets. -/
theorem cyclicF_facets_le (d n : ℕ) (hd : 1 ≤ d) : cyclicF d n (d - 1) ≤ 2 * n.choose (d / 2) := by
  classical
  rw [cyclicF_card d n (d - 1) (by omega), show d - 1 + 1 = d by omega]
  have hcov : Faces d n d ⊆
      ((Faces d n d).filter fun A => ∀ x < n, x ∉ A → above A x % 2 = 0) ∪
      ((Faces d n d).filter fun A => ∀ x < n, x ∉ A → above A x % 2 = 1) := by
    intro A hA
    obtain ⟨ε, hε, h⟩ := gale hA
    have hc : ε = 0 ∨ ε = 1 := by omega
    rcases hc with rfl | rfl
    · exact mem_union_left _ (mem_filter.2 ⟨hA, h⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨hA, h⟩)
  have hmap : ∀ A ∈ Faces d n d, odds A ∈ (range n).powersetCard (d / 2) := by
    intro A hA
    obtain ⟨h1, h2, -⟩ := mem_Faces.1 hA
    exact mem_powersetCard.2 ⟨(filter_subset _ _).trans h1, by rw [card_odds, h2]⟩
  have hle : ∀ ε < 2, #((Faces d n d).filter fun A => ∀ x < n, x ∉ A → above A x % 2 = ε) ≤
      n.choose (d / 2) := by
    intro ε hε
    have : n.choose (d / 2) = #((range n).powersetCard (d / 2)) := by
      rw [card_powersetCard, card_range]
    rw [this]
    refine card_le_card_of_injOn odds (fun A hA => hmap A (mem_filter.1 hA).1) ?_
    intro A hA B hB hAB
    obtain ⟨hA, hA'⟩ := mem_filter.1 hA
    obtain ⟨hB, hB'⟩ := mem_filter.1 hB
    obtain ⟨a1, a2, -⟩ := mem_Faces.1 hA
    obtain ⟨b1, b2, -⟩ := mem_Faces.1 hB
    ext t
    by_cases ht : t < n
    · have hc : ε = 0 ∨ ε = 1 := by omega
      rcases hc with rfl | rfl
      · rw [recon0 hA' t ht, recon0 hB' t ht, hAB, a2, b2]
      · rw [recon1 a1 hA' t ht, recon1 b1 hB' t ht, hAB]
    · exact ⟨fun h => absurd (mem_range.1 (a1 h)) ht, fun h => absurd (mem_range.1 (b1 h)) ht⟩
  calc #(Faces d n d) ≤ _ := card_le_card hcov
    _ ≤ _ := card_union_le _ _
    _ ≤ 2 * n.choose (d / 2) := by
      have := hle 0 (by omega); have := hle 1 (by omega); omega

end EulerianLatticeUpperBound
