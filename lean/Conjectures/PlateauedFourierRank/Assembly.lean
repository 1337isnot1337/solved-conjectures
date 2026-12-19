import Conjectures.PlateauedFourierRank.Tensor

/-!
# Assembling the component bounds (formulas (6), (8) and (9) of the proof)
-/


open Module Finset

noncomputable section

open Classical

namespace PlateauedFourierRank

variable {G : Type} [AddCommGroup G] [Module (ZMod 2) G] [Fintype G]

local notation "V" => Dual (ZMod 2) G

/-! ### Formula (6) -/

theorem finrank_sup_le_of_T (X Y Tt : Submodule (ZMod 2) G) (hT : Tt ≤ X) :
    finrank (ZMod 2) ↥(X ⊔ Y) ≤ finrank (ZMod 2) X + finrank (ZMod 2) (Submodule.map Tt.mkQ Y) := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq X Y
  have h2 := LinearMap.finrank_range_add_finrank_ker (Tt.mkQ.domRestrict Y)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, Submodule.ker_mkQ] at h2
  have h3 : finrank (ZMod 2) ↥(Submodule.comap Y.subtype Tt) = finrank (ZMod 2) ↥(Y ⊓ Tt) := by
    rw [← Submodule.finrank_map_subtype_eq Y, Submodule.map_comap_subtype]
  have h4 : finrank (ZMod 2) ↥(Y ⊓ Tt) ≤ finrank (ZMod 2) ↥(X ⊓ Y) :=
    Submodule.finrank_mono (fun z hz => ⟨hT hz.2, hz.1⟩)
  omega

theorem rank_bound_aux (a : G → ℤ) (s : Finset (Finset G)) (X : Submodule (ZMod 2) G)
    (hX : ∀ C ∈ s, T a C ≤ X) :
    finrank (ZMod 2) ↥(X ⊔ s.sup (fun C => Submodule.span (ZMod 2) (C : Set G))) ≤
      finrank (ZMod 2) X + ∑ C ∈ s, hdim a C := by
  induction s using Finset.induction_on generalizing X with
  | empty => rw [Finset.sup_empty, sup_bot_eq, Finset.sum_empty, add_zero]
  | insert C s hCs ih =>
    rw [Finset.sup_insert, ← sup_assoc, Finset.sum_insert hCs]
    have := ih (X ⊔ Submodule.span (ZMod 2) (C : Set G))
      (fun C' hC' => le_trans (hX C' (Finset.mem_insert_of_mem hC')) le_sup_left)
    have h2 := finrank_sup_le_of_T X (Submodule.span (ZMod 2) (C : Set G)) (T a C)
      (hX C (Finset.mem_insert_self C s))
    have h2' : finrank (ZMod 2) ↥(X ⊔ Submodule.span (ZMod 2) (C : Set G)) ≤
        finrank (ZMod 2) X + hdim a C := h2
    omega

variable {a : G → ℤ} (hspan : Spans a) (hper : HasPeriods a)

variable (a) in
/-- `T = ∑_C T_C`. -/
def Ttot : Submodule (ZMod 2) G := (comps a).sup (T a)

include hspan hper in
/-- Formula (6). -/
theorem rank_bound : finrank (ZMod 2) G ≤ finrank (ZMod 2) (Ttot a) + ∑ C ∈ comps a, hdim a C := by
  have hle : Submodule.span (ZMod 2) (supp a : Set G) ≤
      Ttot a ⊔ (comps a).sup (fun C => Submodule.span (ZMod 2) (C : Set G)) := by
    rw [Submodule.span_le]
    intro z hz
    have hz' : a z ≠ 0 := mem_supp.mp hz
    by_cases hz0 : z = 0
    · subst hz0; exact Submodule.zero_mem _
    obtain ⟨C, hC, hmem⟩ := mem_comp_or_T hspan hper hz' hz0
    rcases hmem with h | h
    · apply Submodule.mem_sup_right
      have := Finset.le_sup (f := fun C : Finset G => Submodule.span (ZMod 2) (C : Set G))
        (mem_comps.mpr hC)
      exact this (Submodule.subset_span h)
    · apply Submodule.mem_sup_left
      have := Finset.le_sup (f := T a) (mem_comps.mpr hC)
      exact this h
  have h1 := rank_bound_aux a (comps a) (Ttot a) (fun C hC => Finset.le_sup (f := T a) hC)
  have h2 := Submodule.finrank_mono hle
  rw [hspan, finrank_top] at h2
  omega

/-! ### Base points and the numbers attached to a component -/

/-- A chosen base point of a nonempty component. -/
def bp (C : Finset G) : G := if h : C.Nonempty then h.choose else 0

omit [Module (ZMod 2) G] [Fintype G] in
theorem bp_mem {C : Finset G} (h : C.Nonempty) : bp C ∈ C := by
  unfold bp; rw [dite_eq_left h]; exact h.choose_spec

theorem card_fs_eq_pow (W : Submodule (ZMod 2) G) : (fs W).card = 2 ^ finrank (ZMod 2) W := by
  have h1 : (fs W).card = Fintype.card W := by
    rw [Fintype.card_subtype]; rfl
  rw [h1, card_eq_pow_finrank (K := ZMod 2), ZMod.card]

theorem card_V_eq : Fintype.card V = 2 ^ finrank (ZMod 2) G := by
  rw [card_eq_pow_finrank (K := ZMod 2), ZMod.card, Subspace.dual_finrank_eq]

variable {C : Finset G} (hC : IsComp a C)

include hspan hper hC in
theorem IsComp.card_E :
    ((fs (T a C)).card : ℤ) * (univ.filter (Eset a C (bp C))).card = Fintype.card V := by
  have hx0 := bp_mem hC.nonempty
  have key : ∑ φ : V, ∑ t ∈ fs (T a C), lam a (bp C) t * sgn (φ t) =
      ∑ φ : V, (if Eset a C (bp C) φ then ((fs (T a C)).card : ℤ) else 0) :=
    Finset.sum_congr rfl (fun φ _ => hC.indicator hspan hper hx0 φ)
  rw [Finset.sum_comm] at key
  simp_rw [← Finset.mul_sum, sum_dual_sgn] at key
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul] at key
  rw [mul_comm, ← key]
  simp only [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq' (fs (T a C)) 0, ite_eq_left (mem_fs.mpr (T a C).zero_mem),
    lam_zero _ (hC.supp hx0).1, one_mul]

include hspan hper hC in
theorem IsComp.sum_E_sgn {x : G} (hx : x ∉ T a C) :
    ∑ φ ∈ univ.filter (Eset a C (bp C)), sgn (φ x) = 0 := by
  have hx0 := bp_mem hC.nonempty
  have hT : (0 : ℤ) < (fs (T a C)).card := by exact_mod_cast fs_card_pos _
  have key : ((fs (T a C)).card : ℤ) * ∑ φ ∈ univ.filter (Eset a C (bp C)), sgn (φ x) =
      ∑ φ : V, (∑ t ∈ fs (T a C), lam a (bp C) t * sgn (φ t)) * sgn (φ x) := by
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun φ _ => ?_)
    rw [hC.indicator hspan hper hx0 φ]
    split_ifs <;> ring
  have key2 : ∑ φ : V, (∑ t ∈ fs (T a C), lam a (bp C) t * sgn (φ t)) * sgn (φ x) = 0 := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero (fun t ht => ?_)
    have : ∀ φ : V, lam a (bp C) t * sgn (φ t) * sgn (φ x) = lam a (bp C) t * sgn (φ (t + x)) := by
      intro φ; rw [map_add, sgn_add]; ring
    simp_rw [this, ← Finset.mul_sum, sum_dual_sgn]
    rw [ite_eq_right, mul_zero]
    intro h
    exact hx (by rw [← eq_of_add_eq_zero' h]; exact mem_fs.mp ht)
  rw [key2] at key
  rcases mul_eq_zero.mp key with h | h
  · linarith
  · exact h

include hspan hper hC in
theorem IsComp.sum_E_Apart :
    ∑ φ ∈ univ.filter (Eset a C (bp C)), ∑ x ∈ C, a x * sgn (φ x) = 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero (fun x hx => ?_)
  rw [← Finset.mul_sum, hC.sum_E_sgn hspan hper (hC.not_mem_T hspan hper hx), mul_zero]

/-- Arithmetic step behind formula (8). -/
theorem arith8 (h p c : ℕ) (hc : c < p) (hh : (h + 1).choose 2 ≤ p * p - c * c) : h + c + 1 ≤ 2 * p := by
  have e : 2 * (h + 1).choose 2 = (h + 1) * h := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel]
    have : 2 ∣ (h + 1) * h := by
      rcases Nat.even_or_odd h with ⟨k, hk⟩ | ⟨k, hk⟩ <;> subst hk
      · exact ⟨(k + k + 1) * k, by ring⟩
      · exact ⟨(k + 1) * (2 * k + 1), by ring⟩
    omega
  have hcc : c * c ≤ p * p := Nat.mul_le_mul hc.le hc.le
  by_contra hlt
  push Not at hlt
  have h1 : (h + 1) * h ≤ 2 * (p * p - c * c) := by omega
  have h2 : (h : ℤ) ≥ 2 * p - c := by omega
  have h3 : ((h + 1) * h : ℕ) ≤ (2 * (p * p - c * c) : ℕ) := h1
  have h4 : (((h + 1) * h : ℕ) : ℤ) ≤ ((2 * (p * p - c * c) : ℕ) : ℤ) := by exact_mod_cast h3
  push_cast [Nat.cast_sub hcc] at h4
  have hc' : (c : ℤ) < p := by exact_mod_cast hc
  nlinarith

include hspan hper hC in
/-- The constants of one component: `t = dim T_C`, `c_C`, and inequality (8). -/
theorem IsComp.constants (q : ℕ) (hsign : IsSign (2 ^ q) a) :
    finrank (ZMod 2) (T a C) < q ∧
      ∃ c : ℕ, c < 2 ^ (q - finrank (ZMod 2) (T a C)) ∧
        hdim a C + c + 1 ≤ 2 * 2 ^ (q - finrank (ZMod 2) (T a C)) ∧
        ∀ φ, Eset a C (bp C) φ → |bpart a C φ| = c * 2 ^ finrank (ZMod 2) (T a C) := by
  have hx0 := bp_mem hC.nonempty
  set t := finrank (ZMod 2) (T a C) with ht_def
  have hTc : (fs (T a C)).card = 2 ^ t := card_fs_eq_pow _
  have hEpos : (univ.filter (Eset a C (bp C))).Nonempty := by
    have h1 := hC.card_E hspan hper
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.card_empty, Nat.cast_zero, mul_zero] at h1
    have : (0 : ℤ) < Fintype.card V := by exact_mod_cast card_dual_pos
    linarith
  obtain ⟨φ1, hφ1⟩ := hEpos
  have hE1 : Eset a C (bp C) φ1 := (Finset.mem_filter.mp hφ1).2
  set S2 := ∑ x ∈ C, a x * a x with hS2
  have hpars : ∀ φ, Eset a C (bp C) φ →
      (2 : ℤ) ^ q * 2 ^ q = bpart a C φ * bpart a C φ + 2 ^ t * S2 := by
    intro φ hφ
    have := hC.coset_parseval hspan hper hx0 hsign hφ
    rw [hTc] at this
    push_cast at this
    exact this
  have hCS : (C.card : ℤ) ≤ S2 := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, hS2]
    refine Finset.sum_le_sum (fun x hx => ?_)
    have := (hC.supp hx).1
    push_cast
    rcases lt_or_gt_of_ne this with h | h <;> nlinarith
  have h2C : 2 * 2 ^ t ≤ C.card := by have := hC.two_le_card hspan hper; rwa [hTc] at this
  have hN := choose_le_card_image hC
  have hNC : (C.image (sq a C)).card * 2 ^ t ≤ C.card := by
    have := card_image_sq_mul_le (a := a) (C := C); rwa [hTc] at this
  set N := (C.image (sq a C)).card
  have hX : (0 : ℤ) < 2 ^ t := by positivity
  -- `t < q`
  have htq : t < q := by
    have e := hpars φ1 hE1
    have h2C' : (2 : ℤ) * 2 ^ t ≤ C.card := by exact_mod_cast h2C
    have hb : 0 ≤ bpart a C φ1 * bpart a C φ1 := mul_self_nonneg _
    have : (2 : ℤ) ^ t * 2 ^ t < 2 ^ q * 2 ^ q := by nlinarith
    have h' : (2 : ℤ) ^ t < 2 ^ q := by
      by_contra hn; push Not at hn
      have := mul_le_mul hn hn (by positivity) (by positivity)
      linarith
    have : (2 : ℕ) ^ t < 2 ^ q := by exact_mod_cast h'
    exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp this
  refine ⟨htq, ?_⟩
  set p := 2 ^ (q - t) with hp
  have hQ : (2 : ℤ) ^ q = 2 ^ t * p := by
    rw [hp]; push_cast; rw [← pow_add]; congr 1; omega
  -- divisibility of `bpart`
  have hdvd : (2 : ℤ) ^ t ∣ bpart a C φ1 := by
    have hsplit := hC.spec_split hspan hper φ1 (L a C).zero_mem
    rw [add_zero] at hsplit
    have hA0 : Apart a C φ1 0 = ∑ x ∈ C, a x * sgn (φ1 x) := by
      unfold Apart; simp
    have h1 := hC.dvd_Apart hspan hper hx0 hE1
    rw [hTc] at h1; push_cast at h1
    have h2 : (2 : ℤ) ^ t ∣ spec a φ1 := by
      rcases hsign φ1 with h | h <;> rw [h] <;> push_cast <;> rw [hQ]
      · exact dvd_mul_right _ _
      · exact (dvd_mul_right _ _).neg_right
    have : bpart a C φ1 = spec a φ1 - Apart a C φ1 0 := by rw [hsplit]; ring
    rw [this, hA0]
    exact dvd_sub h2 h1
  set c := (bpart a C φ1).natAbs / 2 ^ t with hc
  have hcX : (c : ℤ) * 2 ^ t = |bpart a C φ1| := by
    obtain ⟨k, hk⟩ := hdvd
    have hnat : (bpart a C φ1).natAbs = 2 ^ t * k.natAbs := by
      rw [hk, Int.natAbs_mul]; simp
    rw [hc, hnat, Nat.mul_div_cancel_left _ (by positivity), Int.abs_eq_natAbs, hnat]
    push_cast; ring
  have hall : ∀ φ, Eset a C (bp C) φ → |bpart a C φ| = c * 2 ^ t := by
    intro φ hφ
    have e1 := hpars φ hφ
    have e2 := hpars φ1 hE1
    have : bpart a C φ * bpart a C φ = bpart a C φ1 * bpart a C φ1 := by linarith
    rw [hcX]
    rcases mul_self_eq_mul_self_iff.mp this with h | h <;> rw [h]
    exact abs_neg _
  have hS : (2 : ℤ) ^ t * ((p : ℤ) * p - c * c) = S2 := by
    have e := hpars φ1 hE1
    have hb : bpart a C φ1 * bpart a C φ1 = (c * 2 ^ t) * (c * 2 ^ t) := by
      rw [hcX, ← abs_mul_abs_self]
    rw [hQ, hb] at e
    have h0 : (2 : ℤ) ^ t * ((2 : ℤ) ^ t * ((p : ℤ) * p - c * c) - S2) = 0 := by
      linear_combination e
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd h hX.ne'
    · linarith
  have h2C' : (2 : ℤ) * 2 ^ t ≤ C.card := by exact_mod_cast h2C
  have hpc : (0 : ℤ) < (p : ℤ) * p - c * c := by
    have : (0 : ℤ) < 2 ^ t * ((p : ℤ) * p - c * c) := by linarith
    exact pos_of_mul_pos_right this hX.le
  have hcp' : c < p := by
    have : c * c < p * p := by
      have : ((c * c : ℕ) : ℤ) < ((p * p : ℕ) : ℤ) := by push_cast; linarith
      exact_mod_cast this
    exact Nat.mul_self_lt_mul_self_iff.mp this
  refine ⟨c, hcp', ?_, hall⟩
  have hNC' : (N : ℤ) * 2 ^ t ≤ C.card := by exact_mod_cast hNC
  have hNp : (N : ℤ) ≤ (p : ℤ) * p - c * c := by
    have : (N : ℤ) * 2 ^ t ≤ ((p : ℤ) * p - c * c) * 2 ^ t := by linarith
    exact le_of_mul_le_mul_right this hX
  have hcp : c * c ≤ p * p := Nat.mul_le_mul hcp'.le hcp'.le
  have hNp' : N ≤ p * p - c * c := by
    have : ((N : ℕ) : ℤ) ≤ ((p * p - c * c : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub hcp]; exact hNp
    exact_mod_cast this
  exact arith8 _ _ _ hcp' (le_trans hN hNp')

/-! ### Disjointness of the active sets -/

theorem IsComp.not_mem_of_ne {C C' : Finset G} (hC : IsComp a C) (hC' : IsComp a C') (hne : C ≠ C')
    {x : G} (hx : x ∈ C) : x ∉ C' := fun h => hne (hC.eq_of_mem hC' hx h)

include hspan hper in
theorem spec_split2 {C C' : Finset G} (hC : IsComp a C) (hC' : IsComp a C') (hne : C ≠ C') (φ : V)
    {ψ ψ' : V} (hψ : ψ ∈ L a C) (hψ' : ψ' ∈ L a C') :
    spec a (φ + ψ + ψ') = (∑ x ∈ univ.filter (fun x => x ∉ C ∧ x ∉ C'), a x * sgn (φ x)) +
      Apart a C φ ψ + Apart a C' φ ψ' := by
  unfold spec Apart
  have hterm : ∀ x, a x * sgn ((φ + ψ + ψ') x) = a x * sgn (φ x) * sgn (ψ x) * sgn (ψ' x) := by
    intro x; simp only [LinearMap.add_apply, sgn_add]; ring
  simp_rw [hterm]
  rw [← Finset.sum_filter_add_sum_filter_not univ (· ∈ C)]
  rw [← Finset.sum_filter_add_sum_filter_not (univ.filter (· ∉ C)) (· ∈ C')]
  have e1 : univ.filter (· ∈ C) = C := by ext; simp
  have e2 : (univ.filter (· ∉ C)).filter (· ∈ C') = C' := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨hC'.not_mem_of_ne hC hne.symm h, h⟩⟩
  have e3 : (univ.filter (· ∉ C)).filter (fun x => ¬ x ∈ C') = univ.filter (fun x => x ∉ C ∧ x ∉ C') := by
    ext x; simp
  rw [e1, e2, e3]
  have s1 : ∑ x ∈ C, a x * sgn (φ x) * sgn (ψ x) * sgn (ψ' x) = ∑ x ∈ C, a x * sgn (φ x) * sgn (ψ x) := by
    refine Finset.sum_congr rfl (fun x hx => ?_)
    rw [hC'.kills_of_not_mem hspan hper (hC.supp hx).1 (hC.not_mem_of_ne hC' hne hx) ψ' hψ']; simp
  have s2 : ∑ x ∈ C', a x * sgn (φ x) * sgn (ψ x) * sgn (ψ' x) = ∑ x ∈ C', a x * sgn (φ x) * sgn (ψ' x) := by
    refine Finset.sum_congr rfl (fun x hx => ?_)
    rw [hC.kills_of_not_mem hspan hper (hC'.supp hx).1 (hC'.not_mem_of_ne hC hne.symm hx) ψ hψ]; simp
  have s3 : ∑ x ∈ univ.filter (fun x => x ∉ C ∧ x ∉ C'), a x * sgn (φ x) * sgn (ψ x) * sgn (ψ' x) =
      ∑ x ∈ univ.filter (fun x => x ∉ C ∧ x ∉ C'), a x * sgn (φ x) := by
    refine Finset.sum_congr rfl (fun x hx => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    by_cases hax : a x = 0
    · simp [hax]
    · rw [hC.kills_of_not_mem hspan hper hax hx.1 ψ hψ, hC'.kills_of_not_mem hspan hper hax hx.2 ψ' hψ']
      simp
  rw [s1, s2, s3]; ring

include hspan hper in
/-- The active sets `E_C` of distinct terminal components are disjoint (Section 5). -/
theorem Eset_disjoint {Q : ℕ} (hsign : IsSign Q a) {C C' : Finset G} (hC : IsComp a C) (hC' : IsComp a C')
    (hne : C ≠ C') {φ : V} (hE : Eset a C (bp C) φ) (hE' : Eset a C' (bp C') φ) : False := by
  obtain ⟨ψ1, hψ1, hA⟩ := hC.Apart_nonconst hspan hper (bp_mem hC.nonempty) hE
  obtain ⟨ψ2, hψ2, hB⟩ := hC'.Apart_nonconst hspan hper (bp_mem hC'.nonempty) hE'
  have s := fun ψ ψ' (h : ψ ∈ L a C) (h' : ψ' ∈ L a C') => spec_split2 hspan hper hC hC' hne φ h h'
  have v11 := hsign (φ + ψ1 + ψ2)
  have v01 := hsign (φ + 0 + ψ2)
  have v10 := hsign (φ + ψ1 + 0)
  have v00 := hsign (φ + 0 + 0)
  rw [s _ _ hψ1 hψ2] at v11
  rw [s _ _ (L a C).zero_mem hψ2] at v01
  rw [s _ _ hψ1 (L a C').zero_mem] at v10
  rw [s _ _ (L a C).zero_mem (L a C').zero_mem] at v00
  omega

/-! ### Formula (9) -/

include hspan hper in
theorem mean_bound (q : ℕ) (hsign : IsSign (2 ^ q) a) (cf : Finset G → ℕ)
    (hcf : ∀ C ∈ comps a, ∀ φ, Eset a C (bp C) φ → |bpart a C φ| = cf C * 2 ^ finrank (ZMod 2) (T a C))
    (htq : ∀ C ∈ comps a, finrank (ZMod 2) (T a C) ≤ q) :
    a 0 + ∑ C ∈ comps a, ((2 : ℤ) ^ (q - finrank (ZMod 2) (T a C)) - cf C) ≤ 2 ^ q := by
  have hV : (0 : ℤ) < Fintype.card V := by exact_mod_cast card_dual_pos
  have hspecQ : ∀ φ, spec a φ ≤ 2 ^ q := by
    intro φ; rcases hsign φ with h | h <;> rw [h] <;> push_cast <;> linarith [pow_pos (two_pos : (0:ℤ) < 2) q]
  -- pointwise inequality
  have hpt : ∀ φ : V, spec a φ + ∑ C ∈ comps a, (if Eset a C (bp C) φ then (2 : ℤ) ^ q - spec a φ else 0) ≤ 2 ^ q := by
    intro φ
    by_cases hex : ∃ C ∈ comps a, Eset a C (bp C) φ
    · obtain ⟨C0, hC0, hE0⟩ := hex
      rw [Finset.sum_eq_single C0]
      · rw [ite_eq_left hE0]; linarith
      · intro C hC hne
        rw [ite_eq_right]
        intro hE
        exact Eset_disjoint hspan hper hsign (mem_comps.mp hC) (mem_comps.mp hC0) hne hE hE0
      · intro h; exact absurd hC0 h
    · push Not at hex
      rw [Finset.sum_eq_zero (fun C hC => ite_eq_right (hex C hC)), add_zero]
      exact hspecQ φ
  have hsum := Finset.sum_le_sum (s := (univ : Finset V)) (fun φ _ => hpt φ)
  rw [Finset.sum_add_distrib, sum_spec, Finset.sum_comm] at hsum
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  -- each component
  have hcomp : ∀ C ∈ comps a, (Fintype.card V : ℤ) * ((2 : ℤ) ^ (q - finrank (ZMod 2) (T a C)) - cf C) ≤
      ∑ φ : V, (if Eset a C (bp C) φ then (2 : ℤ) ^ q - spec a φ else 0) := by
    intro C hC'
    have hC := mem_comps.mp hC'
    set t := finrank (ZMod 2) (T a C)
    set Ef := univ.filter (Eset a C (bp C))
    rw [← Finset.sum_filter]
    have hcardE := hC.card_E hspan hper
    rw [card_fs_eq_pow] at hcardE
    push_cast at hcardE
    have hsplit : ∀ φ ∈ Ef, spec a φ = bpart a C φ + ∑ x ∈ C, a x * sgn (φ x) := by
      intro φ _
      have := hC.spec_split hspan hper φ (L a C).zero_mem
      rw [add_zero] at this
      rw [this]; unfold Apart; simp
    rw [Finset.sum_sub_distrib, Finset.sum_congr rfl hsplit, Finset.sum_add_distrib,
      hC.sum_E_Apart hspan hper, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hb : ∑ φ ∈ Ef, bpart a C φ ≤ ∑ φ ∈ Ef, ((cf C : ℤ) * 2 ^ t) :=
      Finset.sum_le_sum (fun φ hφ => by
        rw [← hcf C hC' φ (Finset.mem_filter.mp hφ).2]; exact le_abs_self _)
    rw [Finset.sum_const, nsmul_eq_mul] at hb
    have hq : (2 : ℤ) ^ q = 2 ^ t * 2 ^ (q - t) := by
      rw [← pow_add]; congr 1; have := htq C hC'; omega
    rw [← hcardE, hq]
    nlinarith
  have := Finset.sum_le_sum hcomp
  rw [← Finset.mul_sum] at this
  have h2 : (Fintype.card V : ℤ) * (a 0 + ∑ C ∈ comps a, ((2 : ℤ) ^ (q - finrank (ZMod 2) (T a C)) - cf C)) ≤
      (Fintype.card V : ℤ) * 2 ^ q := by
    rw [mul_add]; linarith
  exact le_of_mul_le_mul_left h2 hV

end PlateauedFourierRank
