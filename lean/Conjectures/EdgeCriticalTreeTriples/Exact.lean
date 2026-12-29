import Conjectures.EdgeCriticalTreeTriples.ExactLower
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The exact maximum for the double broom, with uniqueness
-/

namespace EdgeCriticalTreeTriples

open Finset

section
variable {V : Type*} [Fintype V] [DecidableEq V] {W Y W' Y' : Finset V} {g g' : Fin 9 → V}

omit [Fintype V] in
/-- A layout splits the vertices into `W`, `Y` and nine further points. -/
noncomputable def Layout.equiv (L : Layout W Y g) : (W ⊕ Y) ⊕ Fin 9 ≃ V :=
  Equiv.ofBijective (Sum.elim (Sum.elim (↑) (↑)) g) (by
    constructor
    · rintro ((a | a) | i) ((b | b) | j) h <;>
        simp only [Sum.elim_inl, Sum.elim_inr] at h
      · rw [Subtype.ext h]
      · exact absurd b.2 (disjoint_left.1 L.disjoint (h ▸ a.2))
      · exact absurd (h ▸ a.2) (L.g_notMem j).1
      · exact absurd a.2 (disjoint_left.1 L.disjoint (h ▸ b.2))
      · rw [Subtype.ext h]
      · exact absurd (h ▸ a.2) (L.g_notMem j).2
      · exact absurd (h ▸ b.2) (L.g_notMem i).1
      · exact absurd (h ▸ b.2) (L.g_notMem i).2
      · rw [L.inj h]
    · intro v
      by_cases h : v ∈ Set.range g
      · obtain ⟨i, rfl⟩ := h; exact ⟨.inr i, rfl⟩
      · rcases mem_union.1 ((L.range v).1 h) with h | h
        exacts [⟨.inl (.inl ⟨v, h⟩), rfl⟩, ⟨.inl (.inr ⟨v, h⟩), rfl⟩])

lemma Layout.card_eq (L : Layout W Y g) : #Y + 11 = Fintype.card V := by
  have h := Fintype.card_congr L.equiv
  simp only [Fintype.card_sum, Fintype.card_coe, L.card, Fintype.card_fin] at h
  omega

lemma Layout.sq_le (L : Layout W Y g) : Fintype.card V ^ 2 - 41 ≤ #(exactSystem W Y g) := by
  have h2 := L.card_ge
  have h3 := L.card_eq
  rw [card_compl, L.card] at h2
  refine le_trans ?_ h2
  generalize #Y = m at *
  generalize Fintype.card V = n at *
  subst h3
  cases m with
  | zero => norm_num
  | succ m =>
    rw [Nat.add_sub_cancel, show m + 1 + 11 - 2 = m + 10 by omega]
    have : (m + 1 + 11) ^ 2 = m * m + 24 * m + 144 := by ring
    rw [this]
    have : (m + 1) * m = m * m + m := by ring
    omega

/-- Any two layouts differ by a permutation of the vertices. -/
lemma Layout.exists_perm (L : Layout W Y g) (L' : Layout W' Y' g') :
    ∃ σ : Equiv.Perm V, (∀ v ∈ W, σ v ∈ W') ∧ (∀ v ∈ Y, σ v ∈ Y') ∧ ∀ i, σ (g i) = g' i := by
  have eW : W ≃ W' := Fintype.equivOfCardEq (by simp [L.card, L'.card])
  have eY : Y ≃ Y' := Fintype.equivOfCardEq (by
    have := L.card_eq; have := L'.card_eq; simp only [Fintype.card_coe]; omega)
  refine ⟨L.equiv.symm.trans (((eW.sumCongr eY).sumCongr (Equiv.refl _)).trans L'.equiv),
    fun v hv => ?_, fun v hv => ?_, fun i => ?_⟩
  · have h : L.equiv.symm v = .inl (.inl ⟨v, hv⟩) := by rw [Equiv.symm_apply_eq]; rfl
    simp only [Equiv.trans_apply, h]; exact (eW ⟨v, hv⟩).2
  · have h : L.equiv.symm v = .inl (.inr ⟨v, hv⟩) := by rw [Equiv.symm_apply_eq]; rfl
    simp only [Equiv.trans_apply, h]; exact (eY ⟨v, hv⟩).2
  · have h : L.equiv.symm (g i) = .inr i := by rw [Equiv.symm_apply_eq]; rfl
    simp only [Equiv.trans_apply, h]; rfl

/-- The construction is carried to the construction. -/
lemma image_mem_exactSystem {σ : Equiv.Perm V} (hWW : #W = #W') (h1 : ∀ v ∈ W, σ v ∈ W')
    (h2 : ∀ v ∈ Y, σ v ∈ Y') (h3 : ∀ i, σ (g i) = g' i) {h : Finset V}
    (hh : h ∈ exactSystem W Y g) : h.image σ ∈ exactSystem W' Y' g' := by
  obtain ⟨hc, hh⟩ := mem_filter.1 hh
  refine mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, ?_⟩, ?_⟩
  · rw [card_image_of_injective _ σ.injective]; exact (mem_powersetCard.1 hc).2
  have hW' : W' = W.image σ := (eq_of_subset_of_card_le (image_subset_iff.2 h1)
    (by rw [card_image_of_injective _ σ.injective, hWW])).symm
  rcases hh with hh | ⟨w, hw, y, hy, y', hy', rfl⟩ | ⟨i, j, hij, y, hy, rfl⟩ | ⟨i, j, k, hcore, rfl⟩
  · exact .inl (by rw [hW']; exact image_subset_image hh)
  · exact .inr (.inl ⟨σ w, h1 w hw, σ y, h2 y hy, σ y', h2 y' hy', by simp [image_insert]⟩)
  · exact .inr (.inr (.inl ⟨i, j, hij, σ y, h2 y hy, by simp [image_insert, h3]⟩))
  · exact .inr (.inr (.inr ⟨i, j, k, hcore, by simp [image_insert, h3]⟩))

end

/-- A layout exists on every set of at least eleven points. -/
lemma exists_layout {n : ℕ} (hn : 11 ≤ n) :
    ∃ (W Y : Finset (Fin n)) (g : Fin 9 → Fin n), Layout W Y g := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  let W : Finset (Fin (11 + m)) := {v | v.val < 2}
  let Y : Finset (Fin (11 + m)) := {v | 11 ≤ v.val}
  let g : Fin 9 → Fin (11 + m) := fun i => ⟨i.val + 2, by omega⟩
  refine ⟨W, Y, g, ?_, ?_, ?_, ?_⟩
  · have : W = {⟨0, by omega⟩, ⟨1, by omega⟩} := by
      ext v; simp only [W, mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Fin.ext_iff]
      omega
    rw [this, card_pair (by simp [Fin.ext_iff])]
  · rw [disjoint_left]; intro v h h'
    simp only [W, Y, mem_filter, mem_univ, true_and] at h h'; omega
  · intro i j h
    simp only [g, Fin.ext_iff] at h ⊢; omega
  · intro v
    simp only [Set.mem_range, not_exists, g, Fin.ext_iff, W, Y, mem_union, mem_filter, mem_univ,
      true_and]
    constructor
    · intro h
      by_contra! hcon
      exact h ⟨v.val - 2, by omega⟩ (by simp only; omega)
    · intro h i; omega

/-- The construction gives `n² - 41` triples for every `n ≥ 11`. -/
theorem exTriples_doubleBroom_ge {n : ℕ} (hn : 11 ≤ n) : n ^ 2 - 41 ≤ exTriples n doubleBroom := by
  obtain ⟨W, Y, g, L⟩ := exists_layout hn
  simpa using L.sq_le.trans (card_le_exTriples L.free)

/-- **Theorem (exact maximum).** For all sufficiently large `n` the largest number of triples on
`n` vertices without a copy of the expanded double broom is `n² - 41`.  Every extremal system is
an `exactSystem`, and any two extremal systems differ by a permutation of the vertices. -/
theorem exTriples_doubleBroom_eq :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → exTriples n doubleBroom = n ^ 2 - 41 ∧
      (∀ H : Finset (Finset (Fin n)), ExpansionFree doubleBroom H ∧ #H = n ^ 2 - 41 ↔
        ∃ (W Y : Finset (Fin n)) (g : Fin 9 → Fin n), Layout W Y g ∧ H = exactSystem W Y g) ∧
      ∀ H H' : Finset (Finset (Fin n)), ExpansionFree doubleBroom H → ExpansionFree doubleBroom H' →
        #H = exTriples n doubleBroom → #H' = exTriples n doubleBroom →
        ∃ σ : Equiv.Perm (Fin n), H' = H.image (Finset.image σ) := by
  obtain ⟨n₀, h0⟩ := exists_exactSystem.{0}
  refine ⟨n₀ + 11, fun n hn => ?_⟩
  have h41 : 41 ≤ n ^ 2 := by nlinarith
  have hge := exTriples_doubleBroom_ge (show 11 ≤ n by omega)
  have key : ∀ H : Finset (Finset (Fin n)), ExpansionFree doubleBroom H → n ^ 2 - 41 ≤ #H →
      #H = n ^ 2 - 41 ∧ ∃ (W Y : Finset (Fin n)) (g : Fin 9 → Fin n), Layout W Y g ∧
        H = exactSystem W Y g := by
    intro H hH hle
    obtain ⟨h1, W, Y, g, a1, a2, a3, a4, a5⟩ := h0 (Fin n) (by rw [Fintype.card_fin]; omega) H hH
      (by rw [Fintype.card_fin]; omega)
    rw [Fintype.card_fin] at h1
    exact ⟨by omega, W, Y, g, ⟨a1, a2, a3, a4⟩, a5⟩
  have heq : exTriples n doubleBroom = n ^ 2 - 41 := by
    refine le_antisymm (exTriples_le fun H hH => ?_) hge
    by_contra! hcon
    exact absurd (key H hH hcon.le).1 hcon.ne'
  refine ⟨heq, fun H => ⟨fun h => (key H h.1 h.2.ge).2, ?_⟩, fun H H' hH hH' hc hc' => ?_⟩
  · rintro ⟨W, Y, g, L, rfl⟩
    exact ⟨L.free, (key _ L.free (by simpa using L.sq_le)).1⟩
  · rw [heq] at hc hc'
    obtain ⟨-, W, Y, g, L, rfl⟩ := key H hH hc.ge
    obtain ⟨-, W', Y', g', L', rfl⟩ := key H' hH' hc'.ge
    obtain ⟨σ, s1, s2, s3⟩ := L.exists_perm L'
    refine ⟨σ, (eq_of_subset_of_card_le (image_subset_iff.2 fun h hh =>
      image_mem_exactSystem (by rw [L.card, L'.card]) s1 s2 s3 hh) ?_).symm⟩
    rw [card_image_of_injective _ (image_injective σ.injective), hc, hc']

end EdgeCriticalTreeTriples
