import Conjectures.FullStarMatching.Punctured

/-!
# Noncollinear triples, and sizes near multiples of a plane

The constant in (10) is the number of noncollinear triples of a plane, or of a plane without one
point. If there is a plane of order `r`, the linear coefficient is the Turán number `t(s, r)` also
for `s = d r ^ 2` and `s = d r ^ 2 ± 1`.
-/

namespace FullStarMatching

open Finset
open scoped Classical

variable {P : Type*} [Fintype P] {r : ℕ}

/-- The sets of three points which lie on no line. -/
noncomputable def noncollinear (L : Finset (Finset P)) : Finset (Finset P) :=
  univ.filter fun e => e.card = 3 ∧ ∀ ℓ ∈ L, ¬ e ⊆ ℓ

theorem card_noncollinear_add {L : Finset (Finset P)} (h : IsAffinePlane r L) (X : Finset P) :
    ((noncollinear L).filter (· ⊆ X)).card + ∑ ℓ ∈ L, (ℓ ∩ X).card.choose 3 = X.card.choose 3 := by
  have h1 : ∑ ℓ ∈ L, (ℓ ∩ X).card.choose 3 =
      (L.biUnion fun ℓ => powersetCard 3 (ℓ ∩ X)).card := by
    rw [card_biUnion]
    · exact sum_congr rfl fun ℓ _ => (card_powersetCard _ _).symm
    · intro ℓ hℓ ℓ' hℓ' hne
      refine disjoint_left.2 ?_
      intro e he he'
      rw [mem_powersetCard] at he he'
      obtain ⟨p, hp, p', hp', hpp⟩ := one_lt_card.1 (show 1 < e.card by omega)
      exact hne ((h.join p p' hpp).unique
        ⟨hℓ, (mem_inter.1 (he.1 hp)).1, (mem_inter.1 (he.1 hp')).1⟩
        ⟨hℓ', (mem_inter.1 (he'.1 hp)).1, (mem_inter.1 (he'.1 hp')).1⟩)
  rw [h1, ← card_union_of_disjoint, ← card_powersetCard]
  · congr 1
    ext e
    simp only [noncollinear, mem_union, mem_filter, mem_univ, true_and, mem_biUnion,
      mem_powersetCard, subset_inter_iff]
    constructor
    · rintro (⟨⟨h2, -⟩, h3⟩ | ⟨ℓ, -, ⟨-, h3⟩, h2⟩) <;> exact ⟨h3, h2⟩
    · rintro ⟨h3, h2⟩
      by_cases h4 : ∃ ℓ ∈ L, e ⊆ ℓ
      · obtain ⟨ℓ, h5, h6⟩ := h4; exact Or.inr ⟨ℓ, h5, ⟨h6, h3⟩, h2⟩
      · push Not at h4; exact Or.inl ⟨⟨h2, h4⟩, h3⟩
  · rw [disjoint_left]
    intro e he he'
    obtain ⟨ℓ, h5, h6⟩ := mem_biUnion.1 he'
    exact (mem_filter.1 (mem_filter.1 he).1).2.2 ℓ h5
      ((mem_powersetCard.1 h6).1.trans inter_subset_left)

theorem card_lines (hr : 2 ≤ r) {L : Finset (Finset P)} (h : IsAffinePlane r L) :
    L.card = r * (r + 1) := by
  have h1 : ∑ p : P, (L.filter (p ∈ ·)).card = ∑ ℓ ∈ L, ℓ.card := by
    simp only [card_filter]
    rw [sum_comm]
    exact sum_congr rfl fun ℓ _ => by simp
  rw [sum_congr rfl fun p _ => card_lines_through hr h.points h.size h.join p,
    sum_congr rfl h.size, sum_const, sum_const, card_univ, h.points, smul_eq_mul, smul_eq_mul] at h1
  have hr0 : 0 < r := by omega
  nlinarith

/-- The constant of (10) counts the noncollinear triples of the plane. -/
theorem card_noncollinear (hr : 2 ≤ r) {L : Finset (Finset P)} (h : IsAffinePlane r L) :
    ((noncollinear L).card : ℝ) = planeTriples r := by
  have h1 := card_noncollinear_add h univ
  simp only [subset_univ, filter_true, inter_univ, card_univ, h.points] at h1
  rw [sum_congr rfl fun ℓ hℓ => by rw [h.size ℓ hℓ], sum_const, card_lines hr h, smul_eq_mul] at h1
  have h2 : (((noncollinear L).card + r * (r + 1) * r.choose 3 : ℕ) : ℝ) = ((r ^ 2).choose 3 : ℕ) := by
    rw [h1]
  rw [planeTriples]; push_cast at h2 ⊢; linarith

/-- The constant of (10) counts the noncollinear triples of the plane without the point `o`. -/
theorem card_noncollinear_punctured (hr : 2 ≤ r) {L : Finset (Finset P)} (h : IsAffinePlane r L)
    (o : P) : (((noncollinear L).filter (o ∉ ·)).card : ℝ) = puncturedTriples r := by
  have h1 := card_noncollinear_add h (univ.erase o)
  have h0 : ∀ e : Finset P, e ⊆ univ.erase o ↔ o ∉ e := by
    intro e; rw [subset_erase]; simp
  simp only [h0, card_erase_of_mem (mem_univ o), card_univ, h.points] at h1
  have h2 : ∀ ℓ ∈ L, (ℓ ∩ univ.erase o).card.choose 3 =
      if o ∈ ℓ then (r - 1).choose 3 else r.choose 3 := by
    intro ℓ hℓ
    rw [inter_erase, inter_univ]
    split_ifs with ho
    · rw [card_erase_of_mem ho, h.size ℓ hℓ]
    · rw [erase_eq_of_notMem ho, h.size ℓ hℓ]
  have h3 := card_filter_add_card_filter_not (s := L) (o ∈ ·)
  rw [card_lines_through hr h.points h.size h.join o, card_lines hr h] at h3
  rw [sum_congr rfl h2, sum_ite, sum_const, sum_const, smul_eq_mul, smul_eq_mul,
    card_lines_through hr h.points h.size h.join o] at h1
  have h4 : (((L.filter fun ℓ => ¬ o ∈ ℓ).card : ℕ) : ℝ) = (r + 1) * (r - 1) := by
    have : ((r + 1 + (L.filter fun ℓ => ¬ o ∈ ℓ).card : ℕ) : ℝ) = (r * (r + 1) : ℕ) := by rw [h3]
    push_cast at this; linarith
  have h5 := congrArg (Nat.cast (R := ℝ)) h1
  push_cast at h5
  rw [h4] at h5
  rw [puncturedTriples]; linarith

/-! ### Multiples of a plane -/

section Multiples

variable {s : ℕ} {b : P → P → Fin (r + 1)}

theorem two_mul_ne_dirGraph (hr : 2 ≤ r) (hb : IsDirections r b) (f : Fin s → P) (p₀ : P)
    (d e : ℝ) (hf : ∀ p, ((univ.filter fun a => f a = p).card : ℝ) = d + if p = p₀ then e else 0)
    (j : Fin (r + 1)) : (2 * ne (dirGraph b hb.symm f j) : ℝ) =
      s ^ 2 - (s * (r * d) + e * (r * d + e)) := by
  have h1 : (2 * ne (dirGraph b hb.symm f j) : ℝ) =
      ∑ a, ∑ c, if (dirGraph b hb.symm f j).Adj a c then 1 else 0 := by
    exact_mod_cast two_mul_ne (dirGraph b hb.symm f j)
  have h2 : ∀ p, ∑ c, (if f c ∈ Ln b p j then (1 : ℝ) else 0) =
      r * d + if p₀ ∈ Ln b p j then e else 0 := by
    intro p
    have e1 : ∑ c, (if f c ∈ Ln b p j then (1 : ℝ) else 0) =
        ∑ x ∈ Ln b p j, ((univ.filter fun a => f a = x).card : ℝ) := by
      simp only [card_filter]; push_cast
      rw [sum_comm]
      exact sum_congr rfl fun c _ => by simp
    have e2 : ((Ln b p j).card : ℝ) = r := by
      rw [card_Ln, hb.size]; norm_cast; omega
    rw [e1, sum_congr rfl fun x _ => hf x, sum_add_distrib, sum_const, nsmul_eq_mul, e2,
      sum_ite_eq']
  have h3 : ∀ a c, (if (dirGraph b hb.symm f j).Adj a c then (1 : ℝ) else 0) =
      1 - if f c ∈ Ln b (f a) j then 1 else 0 := by
    intro a c
    have k : (dirGraph b hb.symm f j).Adj a c ↔ ¬ f c ∈ Ln b (f a) j := by
      rw [mem_Ln]
      change f a ≠ f c ∧ b (f a) (f c) ≠ j ↔ _
      tauto
    simp only [k]; split_ifs <;> norm_num
  have h4 : ∀ a, p₀ ∈ Ln b (f a) j ↔ f a ∈ Ln b p₀ j := by
    intro a
    constructor
    · intro h; rw [← hb.Ln_eq h]; exact mem_Ln.2 (Or.inl rfl)
    · intro h; rw [← hb.Ln_eq h]; exact mem_Ln.2 (Or.inl rfl)
  have h5 : ∑ a, (if f a ∈ Ln b p₀ j then e else 0) = e * (r * d + e) := by
    have := h2 p₀
    rw [ite_eq_left (mem_Ln.2 (Or.inl rfl))] at this
    rw [← this, mul_sum]
    exact sum_congr rfl fun a _ => by split_ifs <;> simp
  rw [h1]
  simp only [h3, sum_sub_distrib, h2, sum_add_distrib, h4, h5, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

end Multiples

/-- If there is an affine plane of order `r`, then `ρ = t(s, r)` for `s = d r ^ 2` and
`s = d r ^ 2 ± 1`. -/
theorem rho_of_multiple {s d : ℕ} (hr : 2 ≤ r) (hp : PlaneExists r) (hd : 1 ≤ d)
    (hs : s = d * r ^ 2 ∨ s = d * r ^ 2 + 1 ∨ s = d * r ^ 2 - 1) :
    rho s (r + 1) = SimpleGraph.turanNumber s r := by
  obtain ⟨L, hL⟩ := hp
  obtain ⟨b, hb⟩ := hL.exists_directions hr
  have hr4 : 2 ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left hr 2
  have hdr : 1 * r ^ 2 ≤ d * r ^ 2 := Nat.mul_le_mul_right _ hd
  have hs1 : 1 ≤ s := by omega
  let f : Fin s → Fin (r ^ 2) := fun a => ⟨a.val % r ^ 2, Nat.mod_lt _ (by omega)⟩
  have hf : ∀ p, (univ.filter fun a => f a = p).card = s / r ^ 2 +
      if p.val < s % r ^ 2 then 1 else 0 := by
    intro p
    rw [← card_mod s (r ^ 2) p.val p.2]
    congr 1
  -- the balanced choice of points gives the Turán graph in every direction
  have key : ∀ (p₀ : Fin (r ^ 2)) (e : ℝ), (∀ p, ((univ.filter fun a => f a = p).card : ℝ) =
      d + if p = p₀ then e else 0) →
      (2 * SimpleGraph.turanNumber s r : ℝ) = s ^ 2 - (s * (r * d) + e * (r * d + e)) →
      rho s (r + 1) = SimpleGraph.turanNumber s r := by
    intro p₀ e h1 h2
    refine le_antisymm (rho_le_turan hs1 (by omega)) ?_
    have h3 := dirGraph_le_rho hs1 hr (by simp) hb f
    have h4 : ∀ j, (ne (dirGraph b hb.symm f j) : ℝ) = SimpleGraph.turanNumber s r := by
      intro j
      have := two_mul_ne_dirGraph hr hb f p₀ d e (fun p => by convert h1 p) j
      linarith
    simp only [h4, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
    have h5 : (0 : ℝ) < r + 1 := by positivity
    refine le_of_mul_le_mul_right ?_ h5
    push_cast at h3; linarith
  have hr0 : (r : ℝ) ≠ 0 := by positivity
  rcases hs with hs | hs | hs
  · refine key ⟨0, by omega⟩ 0 (fun p => ?_) ?_
    · rw [hf, hs, Nat.mul_div_cancel _ (by omega), Nat.mul_mod_left]; simp
    · have h1 := turanNumber_real (q := r) (by omega) (d * r) 0 (by omega)
      rw [show r * (d * r) + 0 = s by rw [hs]; ring] at h1
      have h2 : (s : ℝ) = d * r ^ 2 := by exact_mod_cast hs
      rw [h1, lam, h2]; push_cast; field_simp; ring
  · refine key ⟨0, by omega⟩ 1 (fun p => ?_) ?_
    · rw [hf, hs, Nat.add_comm (d * r ^ 2) 1, Nat.add_mul_div_right _ _ (by omega), Nat.add_mul_mod_self_right,
        Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      simp [Fin.ext_iff]
    · have h1 := turanNumber_real (q := r) (by omega) (d * r) 1 (by omega)
      rw [show r * (d * r) + 1 = s by rw [hs]; ring] at h1
      have h2 : (s : ℝ) = d * r ^ 2 + 1 := by exact_mod_cast hs
      rw [h1, lam, h2]; push_cast; field_simp; ring
  · obtain ⟨d, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
    have hs' : s = r ^ 2 - 1 + d * r ^ 2 := by rw [hs, add_mul]; omega
    refine key ⟨r ^ 2 - 1, by omega⟩ (-1) (fun p => ?_) ?_
    · rw [hf, hs', Nat.add_mul_div_right _ _ (by omega), Nat.add_mul_mod_self_right,
        Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      have hp := p.2
      by_cases h : p.val < r ^ 2 - 1
      · have h' : p.val ≠ r ^ 2 - 1 := h.ne
        simp [h, h', Fin.ext_iff]
      · have h' : p.val = r ^ 2 - 1 := by omega
        simp [h', Fin.ext_iff]
    · obtain ⟨t, rfl⟩ : ∃ t, r = t + 1 := ⟨r - 1, by omega⟩
      have h1 := turanNumber_real (q := t + 1) (by omega) (d * (t + 1) + t) t (by omega)
      have h3 : (t + 1) * (d * (t + 1) + t) + t = s := by
        rw [hs']
        have : (t + 1) ^ 2 - 1 = (t + 1) * t + t := by
          rw [Nat.sub_eq_iff_eq_add (by omega)]; ring
        rw [this]; ring
      rw [h3] at h1
      have h2 : (s : ℝ) = (t + 1) * (d * (t + 1) + t) + t := by exact_mod_cast h3.symm
      rw [h1, lam, h2]; push_cast; field_simp; ring

end FullStarMatching
