import Conjectures.GridWeakLefschetz.Numerics
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Fintype.Sum

/-!
# Lemma 4 as a matching

With `a = A + 2` and `s m = (a - 1) * m + r`, the multiset `M` consists of the numbers
`1, …, s e` and `s 0, …, s (e - 1)`, and the multiset `L` of `a` copies of each number
`s e - e + 2 * u` with `0 ≤ u ≤ e`. The proof of the main theorem uses the counting form
`card_threshold_le`.
-/

namespace GridWeakLefschetz

/-- The elements of the multiset `M`. -/
def cokerValue (A r e : ℕ) : Fin ((A + 1) * e + r) ⊕ Fin e → ℕ :=
  Sum.elim (fun l => l + 1) fun m => (A + 1) * m + r

/-- The elements of the multiset `L`. -/
def boxValue (A r e : ℕ) (c : Fin (A + 2) × Fin (e + 1)) : ℕ := (A + 1) * e + r - e + 2 * c.2

/-- The position of an element of `M` in the array `s p - c`. -/
def cokerIndex (A r e : ℕ) : Fin ((A + 1) * e + r) ⊕ Fin e → ℕ × ℕ :=
  Sum.elim (fun l => (e - ((A + 1) * e + r - 1 - l) / (A + 1), ((A + 1) * e + r - 1 - l) % (A + 1)))
    fun m => (m + 1, A + 1)

theorem cokerIndex_spec {A r e : ℕ} (h2 : r ≤ A + 1)
    (z : Fin ((A + 1) * e + r) ⊕ Fin e) :
    (cokerIndex A r e z).1 ≤ e ∧ (cokerIndex A r e z).2 < A + 2 ∧
      cokerValue A r e z + (cokerIndex A r e z).2 = (A + 1) * (cokerIndex A r e z).1 + r := by
  rcases z with l | m
  · simp only [cokerIndex, cokerValue, Sum.elim_inl]
    have hl := l.2
    have e1 := Nat.div_add_mod ((A + 1) * e + r - 1 - l) (A + 1)
    have e2 := Nat.mod_lt ((A + 1) * e + r - 1 - l) (show 0 < A + 1 by omega)
    have e3 : ((A + 1) * e + r - 1 - l) / (A + 1) < e + 1 := by
      rw [Nat.div_lt_iff_lt_mul (show 0 < A + 1 by omega)]
      have : (e + 1) * (A + 1) = (A + 1) * e + (A + 1) := by ring
      omega
    generalize ((A + 1) * e + r - 1 - l) % (A + 1) = w at *
    generalize ((A + 1) * e + r - 1 - l) / (A + 1) = c at *
    obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_le (show c ≤ e by omega)
    have e4 : (A + 1) * e = (A + 1) * c + (A + 1) * p := by rw [hp, mul_add]
    rw [show e - c = p by omega]
    omega
  · simp only [cokerIndex, cokerValue, Sum.elim_inr]
    have := m.2
    have e1 : (A + 1) * ((m : ℕ) + 1) = (A + 1) * m + (A + 1) := by ring
    omega

theorem cokerIndex_injective {A r e : ℕ} (h2 : r ≤ A + 1) :
    Function.Injective (cokerIndex A r e) := by
  intro z w h
  have hz := (cokerIndex_spec h2 z).2.2
  have hw := (cokerIndex_spec h2 w).2.2
  rw [h] at hz
  have hv : cokerValue A r e z = cokerValue A r e w := by omega
  have hmod : ∀ l : Fin ((A + 1) * e + r), (cokerIndex A r e (Sum.inl l)).2 < A + 1 :=
    fun l => Nat.mod_lt _ (show 0 < A + 1 by omega)
  rcases z with l | m <;> rcases w with l' | m'
  · simp only [cokerValue, Sum.elim_inl] at hv
    exact congrArg _ (Fin.ext (by omega))
  · have := hmod l
    rw [h] at this
    exact absurd this (lt_irrefl _)
  · have := hmod l'
    rw [← h] at this
    exact absurd this (lt_irrefl _)
  · have := congrArg Prod.fst h
    simp only [cokerIndex, Sum.elim_inr] at this
    exact congrArg _ (Fin.ext (by omega))

/-- **Lemma 4.** There is an injective map from `M` to `L` that sends every element to an element
that is at least as large, and exactly `a - r` elements of `L` are not in its image. -/
theorem exists_matching {A r e : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ A + 1) :
    ∃ f : Fin ((A + 1) * e + r) ⊕ Fin e → Fin (A + 2) × Fin (e + 1), Function.Injective f ∧
      (∀ z, cokerValue A r e z ≤ boxValue A r e (f z)) ∧
      (Finset.univ.filter fun c => ∀ z, f z ≠ c).card = A + 2 - r := by
  classical
  have hall := (Finset.all_card_le_biUnion_card_iff_exists_injective
    fun z => Finset.univ.filter fun c => cokerValue A r e z ≤ boxValue A r e c).1 (by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    obtain ⟨z0, hz0, hmin⟩ := s.exists_min_image (cokerValue A r e) hs
    have hpos : 0 < cokerValue A r e z0 := by
      rcases z0 with l | m <;> simp only [cokerValue, Sum.elim_inl, Sum.elim_inr] <;> omega
    obtain ⟨x, hx⟩ := Nat.exists_eq_add_of_le' hpos
    have e1 : s.card ≤ _ := Finset.card_le_card_of_injOn (cokerIndex A r e)
      (t := (Finset.range (e + 1) ×ˢ Finset.range (A + 2)).filter
        fun p => x + p.2 < (A + 1) * p.1 + r) (by
        intro z hz
        obtain ⟨g1, g2, g3⟩ := cokerIndex_spec h2 z
        have := hmin z hz
        simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range, Set.mem_ofPred_eq]
        omega) (cokerIndex_injective h2).injOn
    refine (e1.trans (card_threshold_le A r e x)).trans ?_
    refine le_trans ?_ (Finset.card_le_card (Finset.subset_biUnion_of_mem _ hz0))
    have e5 : ∀ T : Finset ℕ, (A + 2) * T.card = (Finset.range (A + 2) ×ˢ T).card := fun T => by
      rw [Finset.card_product, Finset.card_range]
    rw [e5]
    refine Finset.card_le_card_of_injOn
      (fun p => (Fin.ofNat (A + 2) p.1, Fin.ofNat (e + 1) (e - p.2))) ?_ ?_
    · rintro ⟨c, m⟩ hp
      simp only [Finset.coe_product, Finset.coe_filter, Finset.coe_range, Set.mem_prod,
        Set.mem_Iio, Finset.mem_range, Set.mem_ofPred_eq] at hp
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
      rw [boxValue, Fin.val_ofNat, Nat.mod_eq_of_lt (show e - m < e + 1 by omega), hx]
      obtain ⟨-, hm, hp⟩ := hp
      obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (show m ≤ e by omega)
      rw [Nat.add_sub_cancel_left] at hp ⊢
      have e2 : (A + 2) * u = A * u + 2 * u := by ring
      have e3 : (A + 1) * (m + u) = A * m + A * u + (m + u) := by ring
      omega
    · rintro ⟨c, m⟩ hp ⟨c', m'⟩ hp' h
      simp only [Finset.coe_product, Finset.coe_filter, Finset.coe_range, Set.mem_prod,
        Set.mem_Iio, Finset.mem_range, Set.mem_ofPred_eq] at hp hp'
      have g1 := congrArg (fun p => (p.1 : ℕ)) h
      have g2 := congrArg (fun p => (p.2 : ℕ)) h
      simp only [Fin.val_ofNat] at g1 g2
      rw [Nat.mod_eq_of_lt hp.1, Nat.mod_eq_of_lt hp'.1] at g1
      rw [Nat.mod_eq_of_lt (show e - m < e + 1 by omega),
        Nat.mod_eq_of_lt (show e - m' < e + 1 by omega)] at g2
      exact Prod.ext g1 (by dsimp only; omega))
  obtain ⟨f, hf, hle⟩ := hall
  refine ⟨f, hf, fun z => (Finset.mem_filter.1 (hle z)).2, ?_⟩
  have e1 : (Finset.univ.filter fun c => ∀ z, f z ≠ c) = (Finset.univ.image f)ᶜ := by
    ext c
    simp
  rw [e1, Finset.card_compl, Finset.card_image_of_injective _ hf]
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
  have e2 : (A + 2) * (e + 1) = (A + 1) * e + e + (A + 2) := by ring
  omega

end GridWeakLefschetz
