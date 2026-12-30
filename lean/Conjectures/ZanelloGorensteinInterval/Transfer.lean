import Conjectures.ZanelloGorensteinInterval.Defs
import Conjectures.ZanelloGorensteinInterval.Necessity

/-!
# Necessity in the transfer theorem

Every Gorenstein realization of a transferred vector gives a level algebra with the Hilbert function
`v`. If the two copies of `v` meet in the middle degree, this needs a bound on the number of
variables.
-/

namespace ZanelloGorensteinInterval

open MvPolynomial Module Submodule
open ZanelloLevelInterval (Pol Fun Form con con_mul hilbertFunction pull IsSystem Der der_le
  con_mem_der der_mono finrank_pol IsLevelHilbert isLevelHilbert_of_isSystem pull_mem der_zero
  finite_of_le_form der_le_form)
open ZanelloLevelFirstHalf (rk)
open GorensteinFourSI (kerIdeal part finite_of_le_pol hilbertFunction_symm der_span_singleton
  kerIdeal_isHomogeneous)
open GorensteinHilbertMinima (divs growthFrom)

variable {K : Type*} [Field K] {r t c e d : ℕ} {v : ℕ → ℕ}

theorem copies_eq_zero {l : ℕ} (h : l < 3) (h' : e + 3 < d - l) : copies e d v l = 0 := by
  rw [copies, ite_eq_right (by omega), ite_eq_right (by omega)]

theorem copies_eq {j : ℕ} (hj : j ≤ e) (h : e + 3 < d - (3 + j)) : copies e d v (3 + j) = v j := by
  rw [copies, ite_eq_left (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left, add_zero]

theorem transferVec_eq (hd : c + e + 3 = d) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (h : a + b = d) :
    transferVec r t e d v a = coeffDim r t c a + coeffDim r t c b + copies e d v a := by
  rw [transferVec, ite_eq_left (by omega), coeffEntry, coeffEntry, ite_eq_left (by omega),
    ite_eq_left (by omega), show d - e - 3 = c by omega, show d - a = b by omega]

/-- A Gorenstein realization of a transferred vector gives an ideal with the Hilbert function of the
coefficient ring and a form for which the pairing of the pieces of the ideal has the prescribed
ranks. -/
theorem exists_pairing (hr : 3 ≤ r) (ht : 1 ≤ t) (hc : 4 ≤ c) (hd : c + e + 3 = d)
    (hh : IsGorensteinHilbert K d (transferVec r t e d v)) :
    ∃ (P : Fun (Fin (r + t + 1)) K) (I : Ideal (MvPolynomial (Fin (r + t + 1)) K)),
      P ∈ Form _ K d ∧ (∀ l ≤ c + e + 2, hilbertFunction I l = coeffDim r t c l) ∧
        ∀ a b, 1 ≤ a → 1 ≤ b → a + b = d → rk P (part I a) (part I b) = copies e d v a := by
  obtain ⟨n, I, hI, hIh⟩ := hh
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  have hdivs : ∀ l ≤ c + e + 2, divs l (c + e + 2 - l) (coeffDim r' t c (c + e + 2)) =
      coeffDim r' t c l := fun l hl => by
    have := divs_coeffDim (r := r') (t := t) (c := c) (l := l) (n := c + e + 2 - l) (by omega) ht
    rwa [Nat.add_sub_cancel' hl] at this
  have hsum : ∀ l ≤ c + e + 2, ∀ n, n = l + 1 → ∑ a ∈ Finset.range n,
      divs a (d - 1 - a) (coeffDim r' t c (c + e + 2)) = coeffDim (r' + 1) t c l := by
    rintro l hl n rfl
    rw [← sum_coeffDim ht]
    refine Finset.sum_congr rfl fun a ha => ?_
    have := Finset.mem_range.1 ha
    rw [show d - 1 - a = c + e + 2 - a by omega, hdivs a (by omega)]
  have h1 := hdivs 2 (by omega)
  have h2 := divs_two_pred (r := r') (t := t) (c := c) (m := e + 3) (by omega) ht (by omega)
    (by omega)
  rw [show c - 1 + (e + 3) = c + e + 2 by omega] at h2
  have hpos : 1 ≤ coeffDim r' t c (c + e + 2) := by
    rcases Nat.eq_zero_or_pos (coeffDim r' t c (c + e + 2)) with h3 | h3
    · rw [h3] at h2 h1
      have h4 := hdivs 0 (by omega)
      rw [h3, GorensteinHilbertMinima.divs_zero_right, coeffDim_zero] at h4
      omega
    · exact h3
  have h3 := divs_le_self 2 (c + e + 2 - 2) (coeffDim r' t c (c + e + 2) - 1)
  obtain ⟨W, hW, hsq, hWdim, hWC⟩ := initial_drop (q := coeffDim r' t c (c + e + 2)) hI (by omega)
    (by rw [show d - 3 = c + e + 2 - 2 by omega]; omega)
    (by rw [show d - 3 = c + e + 2 - 2 by omega]; omega)
    (by
      have h4 := hsum (c + e + 2) le_rfl d (by omega)
      rw [hIh, transferVec_eq hd le_rfl (b := c + e + 2) (by omega) (by omega),
        copies_eq_zero (by omega) (by omega), h4, hsum 1 (by omega) 2 rfl]
      omega)
    (by
      have h4 := hsum (c + e + 1) (by omega) (d - 1) (by omega)
      rw [hIh, transferVec_eq hd (by omega) (b := c + e + 1) (by omega) (by omega),
        copies_eq_zero (by omega) (by omega), h4, hsum 2 (by omega) 3 rfl]
      omega)
  obtain ⟨Φ, hΦ, h0, rfl⟩ := exists_form hI
  have h5 := hsum (c + e + 2) le_rfl d (by omega)
  obtain ⟨θ, W', hS, hC⟩ := exists_squareZero (k := r' + 1 + t + 1) (C := coeffDim (r' + 1) t c)
    hΦ h0 (by omega) hW hsq (by
      rw [hWdim, hIh, transferVec_eq hd le_rfl (b := c + e + 2) (by omega) (by omega),
        copies_eq_zero (by omega) (by omega), h5, coeffDim_one]
      omega) (coeffDim_zero _ _ _) (by rw [coeffDim_one]; omega)
    (fun l hl => by rw [hWC l hl, hsum l (by omega) _ rfl])
  refine ⟨pull θ Φ, coeffAnn θ Φ W', pull_mem hS.linear hΦ, fun l hl => hC l (by omega),
    fun a b ha hb hab => ?_⟩
  have h6 := hS.hilbertFunction_eq hΦ hab ha hb
  rw [hIh, transferVec_eq hd ha hb hab, hC a (by omega), hC b (by omega)] at h6
  omega

/-- The contractions of the family have the dimensions prescribed by `v`, in the degrees that belong
to one copy only. -/
theorem finrank_der_family {P : Fun (Fin (r + t + 1)) K}
    {I : Ideal (MvPolynomial (Fin (r + t + 1)) K)} (ht : 1 ≤ t) (hc : 4 ≤ c)
    (hd : c + e + 3 = d) (hP : P ∈ Form _ K d)
    (hI : ∀ l ≤ c + e + 2, hilbertFunction I l = coeffDim r t c l)
    {g : MvPolynomial (Fin (r + t + 1)) K} (hg : g ∈ part I 3) (hg0 : g ≠ 0) {m j : ℕ}
    (hj : m + j = e) (hjc : 3 + j < c) :
    finrank K (Der m (family P g (part I c))) = rk P (part I (3 + j)) (part I (c + m)) := by
  rw [part_add hI (by omega) ht (by omega), add_comm 3 j,
    part_eq_of_lt hI hg hg0 (by omega) ht (by omega),
    rk_mulBy_eq hP hg.1 inf_le_left (by omega : 3 + c + (m + j) = d)]

theorem isLevelHilbert_of_family {P : Fun (Fin (r + t + 1)) K}
    {g : MvPolynomial (Fin (r + t + 1)) K} {X : Submodule K (MvPolynomial (Fin (r + t + 1)) K)}
    (ht : 1 ≤ t) (hve : v e = t) (hv : ∀ j, e < j → v j = 0) (hF : family P g X ≤ Form _ K e)
    (h : ∀ m j, m + j = e → finrank K (Der m (family P g X)) = v j) : IsLevelHilbert K e v := by
  refine isLevelHilbert_of_isSystem ⟨hF, fun h0 => ?_, h, hv⟩
  have h1 := h 0 e (zero_add e)
  rw [der_zero, h0, finrank_bot] at h1
  omega

/-- **Necessity in the transfer theorem.** -/
theorem level_of_transfer (hr : 3 ≤ r) (ht : 1 ≤ t) (he : 1 ≤ e) (hd : 2 * e + 7 ≤ d)
    (hve : v e = t) (hv : ∀ j, e < j → v j = 0)
    (hh : IsGorensteinHilbert K d (transferVec r t e d v)) : IsLevelHilbert K e v := by
  obtain ⟨c, hdc⟩ : ∃ c, c + e + 3 = d := ⟨d - e - 3, by omega⟩
  obtain ⟨P, I, hP, hI, hrk⟩ := exists_pairing hr ht (by omega) hdc hh
  obtain ⟨g, hg, hg0⟩ := exists_cubic hI (by omega) ht
  refine isLevelHilbert_of_family (P := P) (g := g) (X := part I c) ht hve hv
    (family_le hP hg.1 inf_le_left (by omega)) fun m j hj => ?_
  rw [finrank_der_family ht (by omega) hdc hP hI hg hg0 hj (by omega),
    hrk _ _ (by omega) (by omega) (by omega), copies_eq (by omega) (by omega)]

/-- **Necessity when the copies meet** in degree `e + 3`. The function `growthFrom e (2 e - 1)` is
the iterated Macaulay bound from degree `e` to degree `2 e - 1`. -/
theorem level_of_transfer_overlap (hr : 3 ≤ r) (ht : 1 ≤ t) (he : 2 ≤ e) (hd : 2 * e + 6 = d)
    (hve : v e = t) (hv : ∀ j, e < j → v j = 0)
    (h11 : (t - 1) * v (e - 1) + growthFrom e (2 * e - 1) (2 * t) < v 1)
    (hh : IsGorensteinHilbert K d (transferVec r t e d v)) : IsLevelHilbert K e v := by
  have hdc : e + 3 + e + 3 = d := by omega
  obtain ⟨P, I, hP, hI, hrk⟩ := exists_pairing hr ht (by omega) hdc hh
  obtain ⟨g, hg, hg0⟩ := exists_cubic hI (by omega) ht
  have hFe : family P g (part I (e + 3)) ≤ Form _ K e :=
    family_le hP hg.1 inf_le_left (by omega)
  have hder : ∀ m j, m + j = e → j < e →
      finrank K (Der m (family P g (part I (e + 3)))) = v j := fun m j hj hje => by
    rw [finrank_der_family ht (by omega) hdc hP hI hg hg0 hj (by omega),
      hrk _ _ (by omega) (by omega) (by omega), copies_eq (by omega) (by omega)]
  have f0 := finite_of_le_form hFe
  -- the middle pairing
  have hmid := hrk (e + 3) (e + 3) (by omega) (by omega) (by omega)
  rw [copies, ite_eq_left (by omega), ite_eq_left (by omega), show d - (e + 3) - 3 = e by omega,
    Nat.add_sub_cancel, hve] at hmid
  have hYX := mulBy_pol_le hg e
  have hXe : part I (e + 3) ≤ Pol _ K (3 + e) := by
    rw [add_comm 3 e]
    exact inf_le_left
  obtain ⟨h1, h2⟩ := middle_bounds hP hg.1 hg0 hXe hYX (by omega)
  rw [hmid] at h1 h2
  have h3 : finrank K (part I (e + 3)) = finrank K (Pol (Fin (r + t + 1)) K e) + t := by
    have h4 := finrank_part hI (l := e + 3) (by omega)
    have h5 := coeffDim_add_self (r := r) (t := t) (c := e + 3) (by omega) ht
    rw [Nat.add_sub_cancel] at h5
    rw [finrank_pol, Fintype.card_fin]
    omega
  -- the part of the family that comes from the multiples of the cubic
  let Q : Fun (Fin (r + t + 1)) K := con (g * g) P
  have hQ : Q ∈ Form _ K (e + e) :=
    ZanelloLevelInterval.con_mem hP (ZanelloLevelFirstHalf.mul_mem_pol hg.1 hg.1) (by omega)
  have hB : family P g ((Pol _ K e).map (mulBy g)) = Der e (span K {Q}) := by
    rw [der_span_singleton, family, ← Submodule.map_comp]
    congr 1
    refine LinearMap.ext fun s => ?_
    change con (g * (g * s)) P = con s (con (g * g) P)
    rw [← con_mul s, show g * (g * s) = s * (g * g) by ring]
  have hBF : family P g ((Pol _ K e).map (mulBy g)) ≤ family P g (part I (e + 3)) := map_mono hYX
  have hBe := hBF.trans hFe
  have h6 := finrank_mono (R := K) hBF
  rcases Nat.eq_zero_or_pos (finrank K (family P g ((Pol _ K e).map (mulBy g)))) with hb | hb
  · refine isLevelHilbert_of_family (P := P) (g := g) (X := part I (e + 3)) ht hve hv hFe
      fun m j hj => ?_
    rcases Nat.lt_or_ge j e with hje | hje
    · exact hder m j hj hje
    · obtain rfl : m = 0 := by omega
      obtain rfl : j = e := by omega
      rw [der_zero, hve]
      omega
  · exfalso
    -- the linear forms from the multiples of the cubic
    have h7 : finrank K (Der (e - 1) (family P g ((Pol _ K e).map (mulBy g)))) ≤
        growthFrom e (2 * e - 1) (2 * t) := by
      have h8 : Der (e - 1) (family P g ((Pol _ K e).map (mulBy g))) ≤
          Der (e - 1 + e) (span K {Q}) := by
        rw [hB]
        refine der_le.2 fun u hu G hG => ?_
        rw [der_span_singleton] at hG
        obtain ⟨s, hs, rfl⟩ := hG
        change con u (con s Q) ∈ _
        rw [← con_mul]
        exact con_mem_der (ZanelloLevelFirstHalf.mul_mem_pol hu hs) (mem_span_singleton_self Q)
      have f1 : FiniteDimensional K (Der (e - 1 + e) (span K {Q})) := finite_of_le_form
        (der_le_form (j := 1) ((span_singleton_le_iff_mem _ _).2 hQ) (by omega))
      refine (finrank_mono h8).trans ?_
      rw [← hilbertFunction_kerIdeal hQ (by omega : e - 1 + e + 1 = e + e),
        hilbertFunction_symm hQ (by omega : 1 + (e + (e - 1)) = e + e),
        show 2 * e - 1 = e + (e - 1) by omega]
      refine hilbertFunction_le_growthFrom (kerIdeal_isHomogeneous hQ) (by omega) ?_
      rw [hilbertFunction_kerIdeal hQ rfl, ← hB]
      omega
    -- the remaining forms
    obtain ⟨Z', hZ', hsup, hinf⟩ : ∃ Z' ≤ family P g (part I (e + 3)),
        family P g ((Pol _ K e).map (mulBy g)) ⊔ Z' = family P g (part I (e + 3)) ∧
          family P g ((Pol _ K e).map (mulBy g)) ⊓ Z' = ⊥ := by
      obtain ⟨Z, hZ⟩ := Submodule.exists_isCompl (family P g ((Pol _ K e).map (mulBy g)))
      refine ⟨Z ⊓ family P g (part I (e + 3)), inf_le_right, ?_, ?_⟩
      · rw [← sup_inf_assoc_of_le Z hBF, hZ.sup_eq_top, top_inf_eq]
      · rw [eq_bot_iff, ← hZ.inf_eq_bot]
        exact inf_le_inf le_rfl inf_le_left
    have f2 : FiniteDimensional K Z' := finiteDimensional_of_le hZ'
    have f3 := finite_of_le_form hBe
    have f4 : Module.Free K Z' := Module.Free.of_divisionRing K Z'
    have h9 := finrank_sup_add_finrank_inf_eq (family P g ((Pol _ K e).map (mulBy g))) Z'
    rw [hsup, hinf, finrank_bot] at h9
    classical
    let s : Finset (Fun (Fin (r + t + 1)) K) :=
      Finset.univ.image fun i => (finBasis K Z' i : Fun (Fin (r + t + 1)) K)
    have hs : span K (s : Set (Fun (Fin (r + t + 1)) K)) = Z' := by
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
      have h10 := congrArg (Submodule.map Z'.subtype) (finBasis K Z').span_eq
      rwa [map_subtype_top, map_span, ← Set.range_comp] at h10
    have hsc : s.card ≤ t - 1 := by
      have := Finset.card_image_le (s := (Finset.univ : Finset (Fin (finrank K Z'))))
        (f := fun i => (finBasis K Z' i : Fun (Fin (r + t + 1)) K))
      rw [Finset.card_univ, Fintype.card_fin] at this
      change s.card ≤ _ at this
      omega
    have h10 := finrank_der_sup_le hBe (m := e - 1) (j := 1) (M := v (e - 1)) (by omega) s
      (fun G hG => by
        have hG' : G ∈ family P g (part I (e + 3)) := hZ' (hs ▸ subset_span hG)
        refine ⟨hFe hG', ?_⟩
        rw [← hilbertFunction_kerIdeal (hFe hG') (by omega : e - 1 + 1 = e),
          hilbertFunction_symm (hFe hG') (by omega : 1 + (e - 1) = e),
          hilbertFunction_kerIdeal (hFe hG') (by omega : 1 + (e - 1) = e),
          ← hder 1 (e - 1) (by omega) (by omega)]
        have f4 := finite_of_le_form (der_le_form hFe (by omega : 1 + (e - 1) = e))
        exact finrank_mono (der_mono 1 ((span_singleton_le_iff_mem _ _).2 hG')))
    rw [hs, hsup, hder (e - 1) 1 (by omega) (by omega)] at h10
    have h11' := Nat.mul_le_mul_right (v (e - 1)) hsc
    omega

end ZanelloGorensteinInterval
