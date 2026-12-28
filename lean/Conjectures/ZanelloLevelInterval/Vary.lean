import Conjectures.ZanelloLevelInterval.Descend

/-!
# Varying the number of variables and the dimension of the derivatives
-/

namespace ZanelloLevelInterval

open MvPolynomial Module

variable {K : Type*} [Field K]

section Bounds

variable {σ : Type*} [Fintype σ] {W : Submodule K (Fun σ K)} {a t : ℕ}

theorem Full.le_quadrics (h : Full W a t) : a ≤ Nat.multichoose (Fintype.card σ) 2 := by
  have h1 := finrank_add_perp (der_le_form h.le_form (rfl : 1 + 2 = 3))
  rw [finrank_pol, h.der_eq] at h1
  omega

theorem Full.le_mul (h : Full W a t) : a ≤ t * Fintype.card σ := by
  have hfin := finite_of_le_form h.le_form
  obtain ⟨hle, rfl, rfl, -⟩ := h
  obtain ⟨F, -, hF⟩ := exists_basis_family W
  let Φ : (Fin (finrank K W) → Pol σ K 1) →ₗ[K] Fun σ K :=
    ∑ i, (con.flip (F i)) ∘ₗ (Pol σ K 1).subtype ∘ₗ LinearMap.proj i
  have h1 : Der 1 W ≤ LinearMap.range Φ := by
    intro G hG
    rw [← hF] at hG
    obtain ⟨g, hg, rfl⟩ := exists_sum_of_mem_der hG
    refine ⟨fun i => ⟨g i, hg i⟩, ?_⟩
    simp only [Φ, LinearMap.sum_apply]
    rfl
  have h2 : finrank K (Fin (finrank K W) → Pol σ K 1) = finrank K W * Fintype.card σ := by
    rw [finrank_pi_fintype]
    simp [finrank_pol, Nat.multichoose_one_right]
  rw [← h2]
  exact (Submodule.finrank_mono h1).trans (LinearMap.finrank_range_le Φ)

theorem Full.pos (h : Full W a t) (ht : 0 < t) : 0 < Fintype.card σ ∧ 0 < a := by
  have hW : W ≠ ⊥ := by
    rintro rfl
    have := h.finrank_eq
    rw [finrank_bot] at this
    omega
  have ha : 0 < a := by
    refine Nat.pos_of_ne_zero fun h0 => hW ?_
    have hfin := finite_of_le_form (der_le_form h.le_form (rfl : 1 + 2 = 3))
    have h1 : Der 1 W = ⊥ := Submodule.finrank_eq_zero.1 (h.der_eq.trans h0)
    rw [Submodule.eq_bot_iff]
    refine fun F hF => eq_zero_of_con_linear (j := 2) (h.le_form hF) fun l hl => ?_
    have h2 := con_mem_der hl hF
    rwa [h1, Submodule.mem_bot] at h2
  have h1 := h.le_mul
  exact ⟨Nat.pos_of_ne_zero fun h0 => by rw [h0] at h1; omega, ha⟩

end Bounds

/-- Every positive number of quadrics consists of all quadrics in `k` variables and at most `k + 1`
more. -/
theorem exists_index {p : ℕ} (hp : 1 ≤ p) :
    ∃ k u, 1 ≤ u ∧ u ≤ k + 1 ∧ p = Nat.multichoose k 2 + u := by
  induction p, hp using Nat.le_induction with
  | base => exact ⟨0, 1, le_rfl, le_rfl, by simp⟩
  | succ p _ ih =>
    obtain ⟨k, u, h3, h4, h5⟩ := ih
    rcases Nat.lt_or_ge u (k + 1) with h6 | h6
    · exact ⟨k, u + 1, by omega, by omega, by omega⟩
    · refine ⟨k + 1, 1, le_rfl, by omega, ?_⟩
      have h7 : Nat.multichoose (k + 1) 2 = Nat.multichoose k 2 + (k + 1) := by
        rw [Nat.multichoose_succ_succ, Nat.multichoose_one_right]
      omega

/-- **Removing one variable.** -/
theorem Full.descend [Infinite K] (h2 : (2 : K) ≠ 0) {n a t : ℕ} (ht : 0 < t)
    {W : Submodule K (Fun (Fin (n + 1)) K)} (h : Full W a t) (ha : a ≤ Nat.multichoose n 2)
    (hat : a ≤ t * n) : ∃ W' : Submodule K (Fun (Fin n) K), Full W' a t := by
  have s1 : Nat.multichoose (n + 1) 2 = Nat.multichoose n 2 + (n + 1) := by
    rw [Nat.multichoose_succ_succ, Nat.multichoose_one_right]
  rcases restrict_or_bound h2 h (by omega) with ⟨a', ha', W', hW'⟩ | ⟨E, hE, hEa, hEt⟩
  · exact hW'.raise ha' (by rwa [Fintype.card_fin]) (by rwa [Fintype.card_fin])
  · rcases Nat.lt_or_ge a t with hlt | hge
    swap
    · exact exists_full_of_le ht hge (by omega) hat ha
    -- `n` variables: one distinguished, the quadrics in the others
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := by
      refine ⟨n - 1, ?_⟩
      have : 0 < n := Nat.pos_of_ne_zero fun h0 => by rw [h0] at hat; omega
      omega
    have s2 : Nat.multichoose (m + 1) 2 = Nat.multichoose m 2 + (m + 1) := by
      rw [Nat.multichoose_succ_succ, Nat.multichoose_one_right]
    obtain ⟨k, u, hu1, huk, hku⟩ : ∃ k u, 1 ≤ u ∧ u ≤ k + 1 ∧
        a = m + 1 + (Nat.multichoose k 2 + u) := by
      obtain ⟨k, u, h3, h4, h5⟩ := exists_index (p := a - (m + 1)) (by omega)
      exact ⟨k, u, h3, h4, by omega⟩
    have hkm : k < m := by
      by_contra h3
      have h4 : Nat.multichoose m 2 ≤ Nat.multichoose k 2 := multichoose_mono (not_lt.1 h3) 2
      omega
    have hcub := card_cubics_le _ E k (u - 1) rfl hE (by omega) (by omega)
    have hu2 : Nat.multichoose (u - 1) 2 ≤ Nat.multichoose u 2 := multichoose_mono (by omega) 2
    let y : Fin (m + 1) := 0
    obtain ⟨S', hS', hS'c⟩ := Finset.exists_subset_card_eq (s := Finset.univ.erase y) (n := k + 1)
      (by rw [Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ, Fintype.card_fin]
          omega)
    obtain ⟨E', h3, h4, h5, -, -⟩ := exists_quadric_set hS'c hu1 huk
    obtain ⟨Q, T, hQ, hT, hT3, hTQ, hyT⟩ := exists_cone (y := y) (E := E') fun q hq =>
      ⟨(h3 q hq).1, by
        by_contra h0
        exact Finset.notMem_erase y _ (hS' ((h3 q hq).2 y h0))⟩
    rw [Fintype.card_fin, h4, ← hku] at hQ
    let T₀ : Finset (Fin (m + 1) →₀ ℕ) :=
      Finset.univ.image fun x => Finsupp.single y 2 + Finsupp.single x 1
    have hT₀ : T₀ ⊆ T := by
      intro q hq
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 hq
      exact hyT x
    have hT₀c : T₀.card ≤ t := by
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨T₁, h6, h7, h8⟩ := Finset.exists_subsuperset_card_eq hT₀ hT₀c (by omega)
    obtain ⟨a', h9, W', hW'⟩ := full_of_monomials (K := K) (Q := Q) (T := T₁)
      (fun q hq => hT3 q (h7 hq)) (fun q hq => hTQ q (h7 hq)) y
      fun x => h6 (Finset.mem_image_of_mem _ (Finset.mem_univ x))
    rw [h8] at hW'
    exact hW'.raise (by omega) (by rwa [Fintype.card_fin]) (by rwa [Fintype.card_fin])

theorem Full.descend_to [Infinite K] (h2 : (2 : K) ≠ 0) {n m a t : ℕ} (ht : 0 < t)
    {W : Submodule K (Fun (Fin n) K)} (h : Full W a t) (hmn : m ≤ n)
    (ha : a ≤ Nat.multichoose m 2) (hat : a ≤ t * m) :
    ∃ W' : Submodule K (Fun (Fin m) K), Full W' a t := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction d with
  | zero => exact ⟨W, h⟩
  | succ d ih =>
    obtain ⟨W', hW'⟩ := Full.descend (n := m + d) h2 ht h
      (ha.trans (multichoose_mono (Nat.le_add_right m d) 2))
      (hat.trans (Nat.mul_le_mul_left _ (Nat.le_add_right m d)))
    exact ih hW' (Nat.le_add_right m d)

/-- When there are more variables than derivatives, the number of variables can be lowered to any
value above the number of derivatives, with an arbitrary final number of derivatives. -/
theorem Full.descend_small [Infinite K] (h2 : (2 : K) ≠ 0) {n r a a' t : ℕ} (ht : 0 < t)
    {W : Submodule K (Fun (Fin n) K)} (h : Full W a' t) (ha : a' ≤ a) (har : a < r) (hrn : r ≤ n) :
    ∃ W' : Submodule K (Fun (Fin r) K), Full W' a t := by
  have hr2 : r ≤ Nat.multichoose r 2 := by
    have := two_mul_multichoose r
    nlinarith
  have hrt : r ≤ t * r := Nat.le_mul_of_pos_left _ ht
  obtain ⟨W', hW'⟩ := h.descend_to h2 ht hrn (by omega) (by omega)
  exact hW'.raise ha (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)

/-- The set of attained cubic vectors. -/
def Att (K : Type*) [Field K] (r a t : ℕ) : Prop :=
  0 < t ∧ ∃ W : Submodule K (Fun (Fin r) K), Full W a t

theorem Att.bounds {r a t : ℕ} (h : Att K r a t) :
    0 < t ∧ 0 < r ∧ 0 < a ∧ a ≤ t * r ∧ a ≤ Nat.multichoose r 2 := by
  obtain ⟨ht, W, hW⟩ := h
  have h1 := hW.pos ht
  have h2 := hW.le_mul
  have h3 := hW.le_quadrics
  rw [Fintype.card_fin] at h1 h2 h3
  exact ⟨ht, h1.1, h1.2, h2, h3⟩

theorem interval_middle [Infinite K] {r a₁ a₂ a t : ℕ} (h₁ : Att K r a₁ t) (h₂ : Att K r a₂ t)
    (h1 : a₁ ≤ a) (h2 : a ≤ a₂) : Att K r a t := by
  obtain ⟨ht, W, hW⟩ := h₁
  obtain ⟨-, -, -, h3, h4⟩ := h₂.bounds
  exact ⟨ht, hW.raise h1 (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)⟩

theorem interval_variables [Infinite K] (h2 : (2 : K) ≠ 0) {r₁ r₂ r a t : ℕ} (h₁ : Att K r₁ a t)
    (h₂ : Att K r₂ a t) (h3 : r₁ ≤ r) (h4 : r ≤ r₂) : Att K r a t := by
  obtain ⟨ht, W, hW⟩ := h₂
  obtain ⟨-, -, -, h5, h6⟩ := h₁.bounds
  exact ⟨ht, hW.descend_to h2 ht h4 (h6.trans (multichoose_mono h3 2))
    (h5.trans (Nat.mul_le_mul_left _ h3))⟩

/-- The type varies in an interval when there are at most as many variables as derivatives. -/
theorem interval_type_of_le [Infinite K] {r a t₁ t₂ t : ℕ} (hra : r ≤ a) (h₁ : Att K r a t₁)
    (h₂ : Att K r a t₂) (h1 : t₁ ≤ t) (h2 : t ≤ t₂) : Att K r a t := by
  obtain ⟨ht₁, -, -, h3, h4⟩ := h₁.bounds
  have ht : 0 < t := by omega
  refine ⟨ht, ?_⟩
  rcases Nat.lt_or_ge a t with h5 | h5
  · obtain ⟨-, W, hW⟩ := h₂
    exact hW.between h5.le h2
  · exact exists_full_of_le ht h5 hra (h3.trans (Nat.mul_le_mul_right _ h1)) h4

end ZanelloLevelInterval
