import Conjectures.ErdosNathansonSimultaneousOrders.Generic
import Conjectures.ErdosNathansonSimultaneousOrders.Tools

/-!
# The fixed shift for finite deletions (`stage.md`)
-/

namespace ErdosNathansonSimultaneousOrders

open Finset Filter

set_option maxHeartbeats 1000000 in
/-- Two large elements `a1`, `a2` and, for each small set `I` of old or new special elements,
`w + 2` disjoint groups of `|I| + 2` new entries with sum `a1 + a2 + ∑ I`, keeping `G` Sidon. -/
theorem exists_shift {R : Set ℕ} {α : ℝ} (hthin : Thin R α) (hα : 0 ≤ α) (hα1 : α < 1)
    (O G : Finset ℕ) (hOG : O ⊆ G) (hG : Sidon (↑G : Set ℕ)) (w B : ℕ) :
    ∃ (a1 a2 : ℕ) (Z : Finset ℕ), a1 ≠ a2 ∧ B < a1 ∧ B < a2 ∧ a1 ∉ R ∧ a2 ∉ R ∧
      (∀ z ∈ Z, B < z ∧ z ∉ R) ∧ Disjoint G (insert a1 (insert a2 Z)) ∧
      Sidon (↑(G ∪ insert a1 (insert a2 Z)) : Set ℕ) ∧
      Z.card ≤ 2 ^ (O.card + 2) * (w + 2) * (w + 3) ∧
      ∀ I ⊆ insert a1 (insert a2 O), I.Nonempty → I.card ≤ w + 1 →
        ∃ H : Fin (w + 2) → Finset ℕ, (∀ i j, i ≠ j → Disjoint (H i) (H j)) ∧
          ∀ i, H i ⊆ Z ∧ (H i).card = I.card + 2 ∧ ∑ x ∈ H i, x = a1 + a2 + ∑ x ∈ I, x := by
  classical
  set Nz := 2 ^ (O.card + 2) * (w + 2) with hNz
  set Lz := Nz * (w + 3) with hLz
  set g0 := G.card + 2 with hg0
  set Cz := Lz * Lz + Lz + (g0 + Lz) ^ 4 with hCz
  set C1 := Cz * (g0 + 1) with hC1
  set Kc := 8 * (w + 3) ^ 2 with hKc
  have hKc0 : 0 < Kc := Nat.mul_pos (by norm_num) (pow_pos (by omega) _)
  obtain ⟨V0, hV0⟩ := eventually_atTop.1 (eventually_cnt_small hthin hα (n := 1)
    (by rw [Nat.cast_one, one_mul]; exact hα1) 2 C1 4 Kc hKc0)
  set D := B + V0 + (G.sup id + 1) * (G.sup id + 1) with hD
  set B0 := 100 * (w + 3) * D with hB0
  obtain ⟨a1, ha1, ha1R, ha1G, hS1⟩ := exists_new hthin hα hα1 G hG B0
  obtain ⟨a2, ha2, ha2R, ha2G, hS2⟩ := exists_new hthin hα hα1 _ hS1 B0
  have ha12 : a1 ≠ a2 := fun h => ha2G (h ▸ mem_insert_self _ _)
  have ha2G' : a2 ∉ G := fun h => ha2G (mem_insert_of_mem h)
  set Old := insert a2 (insert a1 G) with hOld
  have hOldc : Old.card ≤ g0 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right (card_insert_le _ _) 1)
  set V := a1 + a2 with hV
  have hDB : D ≤ B0 := by
    rw [hB0]; exact Nat.le_mul_of_pos_left _ (by positivity)
  have hVD : 2 * (w + 3) * (100 * D) ≤ 2 * V := by
    have e : 2 * (w + 3) * (100 * D) = 2 * B0 := by rw [hB0]; ring
    omega
  have hGD : G.sup id < D ∧ (G.sup id + 1) * (G.sup id + 1) ≤ D ∧ B ≤ D ∧ V0 ≤ D := by
    have : G.sup id + 1 ≤ (G.sup id + 1) * (G.sup id + 1) := Nat.le_mul_self _
    omega
  obtain ⟨hGD1, hGD2, hBD, hV0D⟩ := hGD
  have hVV0 : V0 ≤ V := by omega
  have hBa1 : B < a1 := by omega
  have hBa2 : B < a2 := by omega
  have hsmall := hV0 V hVV0
  rw [pow_one] at hsmall
  -- the groups
  set IS := (insert a1 (insert a2 O)).powerset.filter (fun I => I.Nonempty ∧ I.card ≤ w + 1)
    with hIS
  set IC := IS ×ˢ (univ : Finset (Fin (w + 2))) with hIC
  set mz := IC.card with hmz
  set gz : Fin mz ≃ IC := IC.equivFin.symm with hgz
  set kz : Fin mz → ℕ := fun j => (gz j).1.1.card + 2 with hkz
  set sz : Fin mz → ℕ := fun j => V + ∑ x ∈ (gz j).1.1, x with hsz
  have hIm : ∀ j, (gz j).1.1 ∈ IS := fun j => (mem_product.1 (gz j).2).1
  have hk3 : ∀ j, 3 ≤ kz j := by
    intro j
    have := (mem_filter.1 (hIm j)).2.1.card_pos
    simp only [hkz]; omega
  have hkK : ∀ j, kz j ≤ w + 3 := by
    intro j
    have := (mem_filter.1 (hIm j)).2.2
    simp only [hkz]; omega
  have hmzc : mz ≤ Nz := by
    rw [hmz, hIC, card_product, card_univ, Fintype.card_fin, hNz]
    refine Nat.mul_le_mul_right _ ((card_filter_le _ _).trans ?_)
    rw [card_powerset]
    exact Nat.pow_le_pow_right two_pos
      ((card_insert_le _ _).trans (Nat.add_le_add_right (card_insert_le _ _) 1))
  set Lab := Σ j : Fin mz, Fin (kz j) with hLab
  have hLabc : Fintype.card Lab ≤ Lz := by
    show Fintype.card (Σ j : Fin mz, Fin (kz j)) ≤ _
    rw [Fintype.card_sigma]
    refine (sum_le_card_nsmul _ _ (w + 3) fun j _ => ?_).trans ?_
    · rw [Fintype.card_fin]; exact hkK j
    · rw [card_univ, Fintype.card_fin, smul_eq_mul]; exact Nat.mul_le_mul_right _ hmzc
  set δ : Lab → Lab → ℤ := fun l l' => if l = l' then 1 else 0 with hδ
  set TI := (Lab × Lab) ⊕ Lab ⊕ (Fin 4 → Old ⊕ Lab) with hTI
  set lam : TI → Lab → ℤ := Sum.elim (fun p l => δ p.1 l - δ p.2 l)
    (Sum.elim (fun l0 l => δ l0 l)
      (fun τ l => (if τ 0 = Sum.inr l then 1 else 0) + (if τ 1 = Sum.inr l then 1 else 0) -
        (if τ 2 = Sum.inr l then 1 else 0) - (if τ 3 = Sum.inr l then 1 else 0))) with hlam
  set oldv : Old ⊕ Lab → ℤ := Sum.elim (fun x => ((x : ℕ) : ℤ)) (fun _ => 0) with holdv
  set RV := (range (4 * V + 1)).filter (· ∈ R) with hRV
  set Vz : TI → Finset ℤ := Sum.elim (fun _ => {0})
    (Sum.elim (fun _ => (Old ∪ RV).image (fun x : ℕ => (x : ℤ)))
      (fun τ => {oldv (τ 2) + oldv (τ 3) - oldv (τ 0) - oldv (τ 1)})) with hVz
  set Tests : Finset TI := univ.filter fun t => Nonuniform (lam t) with hTests
  have hRVc : RV.card = cnt R (4 * V) := card_filter_range_eq_cnt R _
  have hVc : ∀ t, (Vz t).card ≤ (g0 + 1) * (cnt R (4 * V) + 1) := by
    intro t
    have e : (g0 + 1) * (cnt R (4 * V) + 1) = g0 * cnt R (4 * V) + g0 + cnt R (4 * V) + 1 := by
      ring
    rcases t with p | l | τ
    · simp only [hVz, Sum.elim_inl, card_singleton]; omega
    · simp only [hVz, Sum.elim_inr, Sum.elim_inl]
      refine card_image_le.trans ((card_union_le _ _).trans ?_)
      omega
    · simp only [hVz, Sum.elim_inr, card_singleton]; omega
  have hTIc : Fintype.card TI ≤ Cz := by
    show Fintype.card ((Lab × Lab) ⊕ Lab ⊕ (Fin 4 → Old ⊕ Lab)) ≤ _
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_sum, Fintype.card_coe, Fintype.card_fin, hCz, add_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul hLabc hLabc) (Nat.add_le_add hLabc
      (Nat.pow_le_pow_left (Nat.add_le_add hOldc hLabc) 4))
  have hTsum : ∑ t ∈ Tests, (Vz t).card < V / Kc - 2 := by
    have h1 : ∑ t ∈ Tests, (Vz t).card ≤ C1 * (cnt R (4 * V) + 1) := by
      refine (sum_le_card_nsmul _ _ _ fun t _ => hVc t).trans ?_
      rw [smul_eq_mul, hC1, mul_assoc]
      exact Nat.mul_le_mul_right _ ((card_le_univ _).trans hTIc)
    omega
  have hgbig : ∀ j, 8 * (w + 3) ^ 2 * 1 * (V / Kc - 2 + 2) ≤ sz j := by
    intro j
    have h2 : V / Kc - 2 + 2 = V / Kc := by omega
    rw [h2, mul_one, ← hKc]
    exact (Nat.mul_div_le V Kc).trans (Nat.le_add_right _ _)
  obtain ⟨val, hvsum, -, hvbd, hvT⟩ := exists_groups (M := V / Kc - 2) (Q := 1) (c := 0)
    (K := w + 3) one_pos kz sz (fun j => by have := hk3 j; omega) hkK
    (fun j => by simp [Nat.ModEq, Nat.mod_one]) hgbig Tests lam Vz
    (fun t ht => (mem_filter.1 ht).2) hTsum
  have hT : ∀ t, Nonuniform (lam t) → ∑ l, lam t l * (val l : ℤ) ∉ Vz t := fun t ht =>
    hvT t (mem_filter.2 ⟨mem_univ _, ht⟩)
  -- every group has at least three entries
  have third : ∀ (j : Fin mz) (i1 i2 : Fin (kz j)), ∃ i, i ≠ i1 ∧ i ≠ i2 := by
    intro j i1 i2
    have h : ({i1, i2} : Finset (Fin (kz j))).card < (univ : Finset (Fin (kz j))).card := by
      rw [card_univ, Fintype.card_fin]
      exact lt_of_le_of_lt card_le_two (hk3 j)
    obtain ⟨i, -, hi⟩ := exists_mem_notMem_of_card_lt_card h
    rw [mem_insert, mem_singleton, not_or] at hi
    exact ⟨i, hi⟩
  have hne : ∀ (j : Fin mz) (i i' : Fin (kz j)), i ≠ i' → (⟨j, i⟩ : Lab) ≠ ⟨j, i'⟩ :=
    fun j i i' h e => h (eq_of_heq (Sigma.ext_iff.1 e).2)
  -- sizes
  have hsum_le : ∀ j, sz j ≤ 3 * V := by
    intro j
    have h1 : ∑ x ∈ (gz j).1.1, x ≤ ∑ x ∈ insert a1 (insert a2 O), x :=
      sum_le_sum_of_subset (mem_powerset.1 (mem_filter.1 (hIm j)).1)
    have h2 : ∑ x ∈ insert a1 (insert a2 O), x ≤ a1 + a2 + ∑ x ∈ O, x := by
      have e : ∀ (a : ℕ) (s : Finset ℕ), ∑ x ∈ insert a s, x ≤ a + ∑ x ∈ s, x := by
        intro a s
        by_cases h : a ∈ s
        · rw [insert_eq_of_mem h]; omega
        · rw [sum_insert h]
      have := e a1 (insert a2 O)
      have := e a2 O
      omega
    have h3 : ∑ x ∈ O, x ≤ G.sup id * G.sup id + G.sup id := by
      refine (sum_le_sum_of_subset (f := fun x => x) (show O ⊆ range (G.sup id + 1) from
        fun x hx => mem_range.2 (Nat.lt_succ_of_le (le_sup (f := id) (hOG hx))))).trans ?_
      refine (sum_le_card_nsmul _ _ (G.sup id) fun x hx =>
        Nat.le_of_lt_succ (mem_range.1 hx)).trans ?_
      rw [card_range, smul_eq_mul]
      rw [Nat.succ_eq_add_one]
      exact le_of_eq (by ring)
    have h4 : ∑ x ∈ O, x ≤ V := by
      have h5 : (G.sup id + 1) * (G.sup id + 1) ≤ a1 + a2 := by omega
      have e : (G.sup id + 1) * (G.sup id + 1) =
          G.sup id * G.sup id + G.sup id + G.sup id + 1 := by ring
      omega
    simp only [hsz]; omega
  have hvle : ∀ l : Lab, val l ≤ 3 * V := by
    rintro ⟨j, i⟩
    refine le_trans ?_ (hsum_le j)
    rw [← hvsum j]
    exact single_le_sum (f := fun i => val ⟨j, i⟩) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have hvbig : ∀ l : Lab, B < val l ∧ G.sup id < val l := by
    rintro ⟨j, i⟩
    have h1 : V ≤ 2 * (w + 3) * val ⟨j, i⟩ :=
      ((Nat.le_add_right _ _).trans (hvbd j i).1).trans
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hkK j)))
    have h2 : 100 * D ≤ val ⟨j, i⟩ * 2 := by
      refine Nat.le_of_mul_le_mul_left (c := 2 * (w + 3)) (hVD.trans ?_) (by omega)
      have e : 2 * (w + 3) * (val ⟨j, i⟩ * 2) = 2 * (2 * (w + 3) * val ⟨j, i⟩) := by ring
      omega
    omega
  have hsumδ : ∀ l0 : Lab, ∑ l, δ l0 l * (val l : ℤ) = val l0 := by
    intro l0
    rw [Fintype.sum_eq_single l0 fun l h => by simp [hδ, Ne.symm h]]
    simp [hδ]
  have hvR : ∀ l : Lab, val l ∉ R ∧ val l ∉ Old := by
    intro l
    obtain ⟨i, hi, -⟩ := third l.1 l.2 l.2
    have hnu : Nonuniform (lam (Sum.inr (Sum.inl l))) := by
      refine ⟨l.1, l.2, i, ?_⟩
      have h3 : l ≠ ⟨l.1, i⟩ := hne l.1 l.2 i hi.symm
      simp only [hlam, Sum.elim_inr, Sum.elim_inl, hδ, Sigma.eta, ite_true, ite_eq_right h3]
      exact one_ne_zero
    have h := hT _ hnu
    have e : ∑ l', lam (Sum.inr (Sum.inl l)) l' * (val l' : ℤ) = val l := hsumδ l
    have e' : Vz (Sum.inr (Sum.inl l)) = (Old ∪ RV).image (fun x : ℕ => (x : ℤ)) := rfl
    rw [e, e'] at h
    refine ⟨fun hR => h (mem_image_of_mem _ (mem_union_right _ (mem_filter.2 ⟨?_, hR⟩))),
      fun hO => h (mem_image_of_mem _ (mem_union_left _ hO))⟩
    have := hvle l
    exact mem_range.2 (by omega)
  have hvinj : Function.Injective val := by
    intro l l' h
    by_contra hll
    obtain ⟨i, hi, hi'⟩ : ∃ i : Fin (kz l.1), i ≠ l.2 ∧ (⟨l.1, i⟩ : Lab) ≠ l' := by
      obtain ⟨j', i'⟩ := l'
      by_cases hj : l.1 = j'
      · subst hj
        obtain ⟨i, h1, h2⟩ := third l.1 l.2 i'
        exact ⟨i, h1, hne _ _ _ h2⟩
      · obtain ⟨i, h1, -⟩ := third l.1 l.2 l.2
        exact ⟨i, h1, fun e => hj (Sigma.ext_iff.1 e).1⟩
    have hnu : Nonuniform (lam (Sum.inl (l, l'))) := by
      refine ⟨l.1, l.2, i, ?_⟩
      have h3 : l ≠ ⟨l.1, i⟩ := hne l.1 l.2 i hi.symm
      simp only [hlam, Sum.elim_inl, hδ, Sigma.eta, ite_true, ite_eq_right h3,
        ite_eq_right (Ne.symm hll), ite_eq_right hi'.symm]
      norm_num
    refine hT _ hnu ?_
    have e : ∑ x, lam (Sum.inl (l, l')) x * (val x : ℤ) = (val l : ℤ) - val l' := by
      simp only [hlam, Sum.elim_inl, sub_mul, sum_sub_distrib, hsumδ]
    have e' : Vz (Sum.inl (l, l')) = {0} := rfl
    rw [e, e', mem_singleton, h, sub_self]
  set Z := (univ : Finset Lab).image val with hZ
  have hOldZ : G ∪ insert a1 (insert a2 Z) = Old ∪ Z := by
    ext z
    simp only [hOld, mem_union, mem_insert]
    tauto
  have hSid : Sidon (↑(Old ∪ Z) : Set ℕ) := by
    intro a ha d hd c hc e he hsum
    by_contra hcon
    rw [not_or] at hcon
    have h1 : a ≠ c := fun h => hcon.1 ⟨h, by omega⟩
    have h2 : a ≠ e := fun h => hcon.2 ⟨h, by omega⟩
    have h3 : d ≠ c := fun h => hcon.2 ⟨by omega, h⟩
    have h4 : d ≠ e := fun h => hcon.1 ⟨by omega, h⟩
    set value : Old ⊕ Lab → ℕ := Sum.elim (fun x => (x : ℕ)) val with hvalue
    have hmem : ∀ z ∈ Old ∪ Z, ∃ t : Old ⊕ Lab, value t = z := by
      intro z hz
      rcases mem_union.1 hz with h | h
      · exact ⟨Sum.inl ⟨z, h⟩, rfl⟩
      · obtain ⟨l, -, rfl⟩ := mem_image.1 h
        exact ⟨Sum.inr l, rfl⟩
    obtain ⟨t0, e0⟩ := hmem a ha
    obtain ⟨t1, e1⟩ := hmem d hd
    obtain ⟨t2, e2⟩ := hmem c hc
    obtain ⟨t3, e3⟩ := hmem e he
    have n02 : t0 ≠ t2 := fun h => h1 (by rw [← e0, ← e2, h])
    have n03 : t0 ≠ t3 := fun h => h2 (by rw [← e0, ← e3, h])
    have n12 : t1 ≠ t2 := fun h => h3 (by rw [← e1, ← e2, h])
    have n13 : t1 ≠ t3 := fun h => h4 (by rw [← e1, ← e3, h])
    by_cases hlab : ∃ l, t0 = Sum.inr l ∨ t1 = Sum.inr l ∨ t2 = Sum.inr l ∨ t3 = Sum.inr l
    swap
    · -- four old elements
      push Not at hlab
      have hold : ∀ t : Old ⊕ Lab, (∀ l, t ≠ Sum.inr l) → value t ∈ Old := by
        rintro (x | l) h
        · exact x.2
        · exact (h l rfl).elim
      have m0 := e0 ▸ hold t0 fun l => (hlab l).1
      have m1 := e1 ▸ hold t1 fun l => (hlab l).2.1
      have m2 := e2 ▸ hold t2 fun l => (hlab l).2.2.1
      have m3 := e3 ▸ hold t3 fun l => (hlab l).2.2.2
      rcases hS2 a m0 d m1 c m2 e m3 hsum with ⟨h, -⟩ | ⟨h, -⟩
      exacts [h1 h, h2 h]
    obtain ⟨l, hl⟩ := hlab
    set τ : Fin 4 → Old ⊕ Lab := ![t0, t1, t2, t3] with hτ
    set lm := lam (Sum.inr (Sum.inr τ)) with hlm
    have hlmv : ∀ l, lm l = (if t0 = Sum.inr l then 1 else 0) + (if t1 = Sum.inr l then 1 else 0) -
        (if t2 = Sum.inr l then 1 else 0) - (if t3 = Sum.inr l then 1 else 0) := fun l => rfl
    have hlm0 : lm l ≠ 0 := by
      rw [hlmv]
      have off : ∀ s t : Old ⊕ Lab, s ≠ t → s = Sum.inr l → t ≠ Sum.inr l :=
        fun s t h hs ht => h (hs.trans ht.symm)
      rcases hl with h | h | h | h
      · rw [ite_eq_left h, ite_eq_right (off _ _ n02 h), ite_eq_right (off _ _ n03 h)]
        split <;> omega
      · rw [ite_eq_left h, ite_eq_right (off _ _ n12 h), ite_eq_right (off _ _ n13 h)]
        split <;> omega
      · rw [ite_eq_right (off _ _ n02.symm h), ite_eq_right (off _ _ n12.symm h), ite_eq_left h]
        split <;> omega
      · rw [ite_eq_right (off _ _ n03.symm h), ite_eq_right (off _ _ n13.symm h), ite_eq_left h]
        split <;> omega
    have hnu : Nonuniform lm := by
      by_contra hu
      have huni : ∀ i, lm ⟨l.1, i⟩ = lm l := by
        intro i
        by_contra h
        exact hu ⟨l.1, i, l.2, h⟩
      -- three entries of the group cannot sit on one side of two
      obtain ⟨i1, hi1, -⟩ := third l.1 l.2 l.2
      obtain ⟨i2, hi2, hi2'⟩ := third l.1 l.2 i1
      have l01 : l ≠ ⟨l.1, i1⟩ := hne l.1 l.2 i1 hi1.symm
      have l02 : l ≠ ⟨l.1, i2⟩ := hne l.1 l.2 i2 hi2.symm
      have l12 : (⟨l.1, i1⟩ : Lab) ≠ ⟨l.1, i2⟩ := hne l.1 i1 i2 hi2'.symm
      have key : ∀ x y : Old ⊕ Lab, (x = Sum.inr l ∨ y = Sum.inr l) →
          (x = Sum.inr ⟨l.1, i1⟩ ∨ y = Sum.inr ⟨l.1, i1⟩) →
          (x = Sum.inr ⟨l.1, i2⟩ ∨ y = Sum.inr ⟨l.1, i2⟩) → False := by
        intro x y a b c
        have inj : ∀ p q : Lab, p ≠ q → ∀ z : Old ⊕ Lab, z = Sum.inr p → z = Sum.inr q → False :=
          fun p q h z h1 h2 => h (Sum.inr.inj (h1.symm.trans h2))
        rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c
        all_goals first
          | exact inj _ _ l01 _ a b | exact inj _ _ l02 _ a c | exact inj _ _ l12 _ b c
      have pos : ∀ p : Lab, 0 < lm p → t0 = Sum.inr p ∨ t1 = Sum.inr p := by
        intro p hp
        by_contra h
        rw [not_or] at h
        rw [hlmv, ite_eq_right h.1, ite_eq_right h.2] at hp
        split at hp <;> split at hp <;> omega
      have neg : ∀ p : Lab, lm p < 0 → t2 = Sum.inr p ∨ t3 = Sum.inr p := by
        intro p hp
        by_contra h
        rw [not_or] at h
        rw [hlmv, ite_eq_right h.1, ite_eq_right h.2] at hp
        split at hp <;> split at hp <;> omega
      rcases lt_or_gt_of_ne hlm0 with h | h
      · exact key t2 t3 (neg _ h) (neg _ (by rw [huni]; exact h)) (neg _ (by rw [huni]; exact h))
      · exact key t0 t1 (pos _ h) (pos _ (by rw [huni]; exact h)) (pos _ (by rw [huni]; exact h))
    refine hT (Sum.inr (Sum.inr τ)) hnu ?_
    have hsplit : ∀ t : Old ⊕ Lab,
        (∑ l, (if t = Sum.inr l then 1 else 0) * (val l : ℤ)) + oldv t = value t := by
      rintro (x | l)
      · simp [holdv, hvalue]
      · rw [Fintype.sum_eq_single l fun x h => by simp [Ne.symm h]]
        simp [holdv, hvalue]
    have hV' : Vz (Sum.inr (Sum.inr τ)) = {oldv t2 + oldv t3 - oldv t0 - oldv t1} := rfl
    rw [hV', mem_singleton, ← hlm]
    simp only [hlmv, sub_mul, add_mul, sum_sub_distrib, sum_add_distrib]
    have a0 := hsplit t0
    have a1' := hsplit t1
    have a2' := hsplit t2
    have a3 := hsplit t3
    rw [e0] at a0
    rw [e1] at a1'
    rw [e2] at a2'
    rw [e3] at a3
    have : (a : ℤ) + d = c + e := by exact_mod_cast hsum
    omega
  have hZOld : ∀ z ∈ Z, z ∉ Old := by
    intro z hz
    obtain ⟨l, -, rfl⟩ := mem_image.1 hz
    exact (hvR l).2
  refine ⟨a1, a2, Z, ha12, hBa1, hBa2, ha1R, ha2R, fun z hz => ?_, ?_, hOldZ ▸ hSid, ?_, ?_⟩
  · obtain ⟨l, -, rfl⟩ := mem_image.1 hz
    exact ⟨(hvbig l).1, (hvR l).1⟩
  · refine disjoint_left.2 fun z hzG h => ?_
    rcases mem_insert.1 h with rfl | h
    · exact ha1G hzG
    rcases mem_insert.1 h with rfl | h
    · exact ha2G' hzG
    exact hZOld z h (mem_insert_of_mem (mem_insert_of_mem hzG))
  · refine card_image_le.trans ?_
    rw [card_univ]
    exact hLabc.trans (le_of_eq (by rw [hLz, hNz]))
  · intro I hI hne' hcard
    have hIS' : I ∈ IS := mem_filter.2 ⟨mem_powerset.2 hI, hne', hcard⟩
    set j : Fin (w + 2) → Fin mz := fun i => gz.symm ⟨(I, i), mem_product.2 ⟨hIS', mem_univ _⟩⟩
      with hj
    have hgj : ∀ i, (gz (j i)).1 = (I, i) := fun i => by simp [hj]
    refine ⟨fun i => (univ : Finset (Fin (kz (j i)))).image fun e => val ⟨j i, e⟩,
      fun i i' hii => ?_, fun i => ⟨?_, ?_, ?_⟩⟩
    · refine disjoint_left.2 fun z hz hz' => ?_
      obtain ⟨e, -, rfl⟩ := mem_image.1 hz
      obtain ⟨e', -, he'⟩ := mem_image.1 hz'
      have h := (Sigma.ext_iff.1 (hvinj he')).1
      have := congrArg (fun p : IC => p.1.2) (gz.symm.injective h)
      exact hii this.symm
    · intro z hz
      obtain ⟨e, -, rfl⟩ := mem_image.1 hz
      exact mem_image_of_mem _ (mem_univ _)
    · rw [card_image_of_injective _ (fun e e' h =>
        eq_of_heq (Sigma.ext_iff.1 (hvinj h)).2), card_univ, Fintype.card_fin]
      simp only [hkz, hgj]
    · rw [sum_image fun e _ e' _ h => eq_of_heq (Sigma.ext_iff.1 (hvinj h)).2, hvsum]
      simp only [hsz, hgj, hV]

end ErdosNathansonSimultaneousOrders
