import Conjectures.TreePartitionsPathwidth.Cuts
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# One bag

The choice of the cuts for one bag, and the decrease of the potential `A * w + log₂ (1 + r)`.
-/

namespace TreePartitionsPathwidth

open Finset
open scoped Classical

/-- The constant `A = 1 + log₂ (m + 1) / t_b`. -/
noncomputable def coeff (m b : ℕ) : ℝ := 1 + Real.logb 2 (m + 1) / t b

/-- The potential of a piece with bags of size at most `w` and with `r` special vertices. -/
noncomputable def pot (m b w r : ℕ) : ℝ := coeff m b * w + Real.logb 2 (1 + r)

lemma logb_nonneg (r : ℕ) : 0 ≤ Real.logb 2 (1 + r) :=
  Real.logb_nonneg (by norm_num) (by have : (0 : ℝ) ≤ r := Nat.cast_nonneg r; linarith)

lemma one_le_coeff (m b : ℕ) : 1 ≤ coeff m b := by
  have h := logb_nonneg m
  rw [add_comm] at h
  have : 0 ≤ Real.logb 2 (m + 1) / t b := div_nonneg h (Nat.cast_nonneg _)
  unfold coeff
  linarith

lemma coeff_mul (m b : ℕ) : coeff m b * t b = t b + Real.logb 2 (1 + m) := by
  have : (t b : ℝ) ≠ 0 := by exact_mod_cast (t_pos b).ne'
  unfold coeff
  rw [add_mul, div_mul_cancel₀ _ this, one_mul, add_comm (m : ℝ)]

lemma logb_le_of_le {r r' j : ℕ} (h : 1 + r' ≤ 2 ^ j * (1 + r)) :
    Real.logb 2 (1 + r') ≤ j + Real.logb 2 (1 + r) := by
  have h1 : (0 : ℝ) < 1 + r := by positivity
  have h2 : (0 : ℝ) < 1 + r' := by positivity
  have h3 : (1 + r' : ℝ) ≤ 2 ^ j * (1 + r) := by exact_mod_cast h
  have h4 := Real.logb_le_logb_of_le (b := 2) (by norm_num) h2 h3
  rwa [Real.logb_mul (by positivity) h1.ne', Real.logb_pow, Real.logb_self_eq_one (by norm_num),
    mul_one] at h4

/-- The decrease if every bag loses `t_b` vertices. -/
lemma pot_top {m b w w' r r' : ℕ} (hw : w' + t b ≤ w) (hr : r' ≤ m) :
    pot m b w' r' ≤ pot m b w r - 1 := by
  have h1 := one_le_coeff m b
  have h2 := coeff_mul m b
  have h3 := logb_nonneg r
  have h4 : Real.logb 2 (1 + r') ≤ Real.logb 2 (1 + m) := by
    simpa using logb_le_of_le (r := m) (r' := r') (j := 0) (by omega)
  have h5 : (w' : ℝ) + t b ≤ w := by exact_mod_cast hw
  have h6 : (1 : ℝ) ≤ t b := by exact_mod_cast t_pos b
  have h7 := mul_le_mul_of_nonneg_left h5 (zero_le_one.trans h1)
  unfold pot
  linarith

/-- The decrease if every bag loses `τ` vertices and there are few new special vertices. -/
lemma pot_mid {m b w w' r r' τ c₁ c₂ c₃ : ℕ} (hτ : 1 ≤ τ) (hw : w' + τ ≤ w) (h₁ : 4 * c₁ < 2 ^ τ)
    (h₂ : 4 * c₂ < 2 ^ τ) (h₃ : 4 * c₃ ≤ r) (hr : r' ≤ c₁ + c₂ + c₃) :
    pot m b w' r' ≤ pot m b w r - 1 := by
  have h1 := one_le_coeff m b
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hτ
  have h4 : 1 + r' ≤ 2 ^ j * (1 + r) := by
    rw [pow_succ] at h₁ h₂
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · omega
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj
      rw [pow_succ] at h₁ h₂ ⊢
      have := Nat.two_pow_pos i
      generalize 2 ^ i = a at *
      have : r ≤ a * r := Nat.le_mul_of_pos_left _ this
      rw [show a * 2 * (1 + r) = 2 * a + 2 * (a * r) by ring]
      omega
  have h5 := logb_le_of_le h4
  have h6 : (w' : ℝ) + (j + 1 : ℕ) ≤ w := by exact_mod_cast hw
  have h7 := mul_le_mul_of_nonneg_left h6 (zero_le_one.trans h1)
  push_cast at h7
  have h8 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  unfold pot
  nlinarith

/-- The decrease if only the number of special vertices goes down. -/
lemma pot_low {m b w r r' : ℕ} (hr : 1 ≤ r) (hr' : 4 * r' ≤ r) :
    pot m b w r' ≤ pot m b w r - 1 := by
  have h1 : (0 : ℝ) < 1 + r' := by positivity
  have h2 : (1 + r' : ℝ) * 2 ≤ 1 + r := by exact_mod_cast (by omega : (1 + r') * 2 ≤ 1 + r)
  have h4 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h2
  rw [Real.logb_mul h1.ne' (by norm_num), Real.logb_self_eq_one (by norm_num)] at h4
  unfold pot
  linarith

variable {V : Type*} {lo hi : V → ℕ} [Fintype V] {G : SimpleGraph V} {d : ℕ}

variable (lo hi) in
/-- The placed vertices of the piece `(U, p, q, R)`: those in the bags `p` and `q` and those in
`R`. -/
noncomputable def placed (U R : Finset V) (p q : ℕ) : Finset V :=
  U.filter fun v => lo v ≤ p ∨ q ≤ hi v ∨ v ∈ R

variable (lo hi) in
/-- The vertices of the piece `(U, p, q, R)` that still have to be placed. -/
noncomputable def rest (U R : Finset V) (p q : ℕ) : Finset V :=
  U.filter fun v => p < lo v ∧ hi v < q ∧ v ∉ R

omit [Fintype V] in
lemma mem_placed {U R : Finset V} {p q : ℕ} {v : V} :
    v ∈ placed lo hi U R p q ↔ v ∈ U ∧ (lo v ≤ p ∨ q ≤ hi v ∨ v ∈ R) := by simp [placed]

omit [Fintype V] in
lemma mem_rest {U R : Finset V} {p q : ℕ} {v : V} :
    v ∈ rest lo hi U R p q ↔ v ∈ U ∧ p < lo v ∧ hi v < q ∧ v ∉ R := by simp [rest]

/-- The choice of the set `X` of cuts and **Lemma 7**. The numbers of cuts differ from those in the
written proof. The bag of all vertices that meet a cut or have a placed neighbour has at most
`(32 * d + 2 * b) * m` vertices, and the potential of every cell is smaller by at least one. -/
lemma exists_cells (h : ∀ v, lo v ≤ hi v) (hadj : ∀ u v, G.Adj u v → lo u ≤ hi v)
    (hdeg : ∀ v, (univ.filter fun u => G.Adj v u).card ≤ d) (hd : 0 < d) {p q : ℕ} (hpq : p < q)
    {m w : ℕ} (b : ℕ) {U R : Finset V} (hU : ∀ v ∈ U, lo v ≤ q ∧ p ≤ hi v) (hR : R.card ≤ m)
    (hw : ∀ i, p ≤ i → i ≤ q → (bag lo hi U i).card ≤ w) (hwm : w ≤ m)
    (hbase : R.Nonempty ∨ ∀ i, p < i → i < q → ∃ v ∈ bag lo hi U i, lo v ≤ p ∨ q ≤ hi v) :
    ∃ X : Finset ℕ, (∀ x ∈ X, p ≤ x ∧ x ≤ q) ∧ p ∈ X ∧ q ∈ X ∧
      ((rest lo hi U R p q).filter fun v => (∃ x ∈ X, lo v ≤ x ∧ x ≤ hi v) ∨
        v ∈ nb G (placed lo hi U R p q)).card ≤ (32 * d + 2 * b) * m ∧
      ∀ x y, p ≤ x → x + 1 < y → y ≤ q → (∀ z ∈ X, ¬ (x < z ∧ z < y)) →
        ∃ w' ≤ w, (∀ i, x < i → i < y →
            (bag lo hi (U \ placed lo hi U R p q) i).card ≤ w') ∧
          ((rest lo hi U R p q ∩ nb G (placed lo hi U R p q)).filter
            fun v => x < lo v ∧ hi v < y).card ≤ m ∧
          pot m b w' ((rest lo hi U R p q ∩ nb G (placed lo hi U R p q)).filter
            fun v => x < lo v ∧ hi v < y).card ≤ pot m b w R.card - 1 := by
  set S := rest lo hi U R p q with hSdef
  set Q := placed lo hi U R p q with hQdef
  have hS : ∀ v ∈ S, p < lo v ∧ hi v < q := fun v hv => by
    have := mem_rest.1 hv; exact ⟨this.2.1, this.2.2.1⟩
  let T₁ := U.filter fun v => lo v ≤ p
  let T₂ := U.filter fun v => q ≤ hi v
  have hb₁ : ∀ i j, p < i → i ≤ j → j < q → bag lo hi T₁ j ⊆ bag lo hi T₁ i := by
    intro i j h1 h2 h3 v hv
    simp only [T₁, mem_bag, mem_filter] at hv ⊢
    exact ⟨hv.1, by omega, by omega⟩
  have hb₂ : ∀ i j, p < i → i ≤ j → j < q → bag lo hi T₂ i ⊆ bag lo hi T₂ j := by
    intro i j h1 h2 h3 v hv
    simp only [T₂, mem_bag, mem_filter] at hv ⊢
    exact ⟨hv.1, by omega, by omega⟩
  obtain ⟨Y₁, a1, a2, a3⟩ := exists_side h hadj hdeg hd hpq b T₁ S hS
    (fun i j h1 h2 h3 h4 => (le_total i j).elim (fun hij => Or.inr (hb₁ i j h1 hij h4))
      fun hij => Or.inl (hb₁ j i h3 hij h2))
    (exists_separates_anti fun i j h1 h2 h3 => card_le_card (hb₁ i j h1 h2 h3))
  obtain ⟨Y₂, b1, b2, b3⟩ := exists_side h hadj hdeg hd hpq b T₂ S hS
    (fun i j h1 h2 h3 h4 => (le_total i j).elim (fun hij => Or.inl (hb₂ i j h1 hij h4))
      fun hij => Or.inr (hb₂ j i h3 hij h2))
    (exists_separates_mono fun i j h1 h2 h3 => card_le_card (hb₂ i j h1 h2 h3))
  obtain ⟨Y₃, c1, c2, c3⟩ := exists_cuts lo hi h (S ∩ nb G Q) (N := 3 * d) (by omega) hpq
  obtain ⟨Y₄, d1, d2, d3⟩ := exists_cuts lo hi h (S ∩ nb G R) (N := 4 * d) (by omega) hpq
  have hQcard : (nb G Q).card ≤ 3 * d * m := by
    have h1 : Q ⊆ bag lo hi U p ∪ bag lo hi U q ∪ R := by
      intro v hv
      obtain ⟨hv, hv'⟩ := mem_placed.1 hv
      simp only [mem_union, mem_bag]
      rcases hv' with h1 | h1 | h1
      · exact Or.inl (Or.inl ⟨hv, h1, (hU v hv).2⟩)
      · exact Or.inl (Or.inr ⟨hv, (hU v hv).1, h1⟩)
      · exact Or.inr h1
    have h2 := card_le_card h1
    have h3 := card_union_le (bag lo hi U p ∪ bag lo hi U q) R
    have h4 := card_union_le (bag lo hi U p) (bag lo hi U q)
    have h5 := hw p le_rfl hpq.le
    have h6 := hw q hpq.le le_rfl
    refine (card_nb_le hdeg Q).trans ?_
    calc d * Q.card ≤ d * (3 * m) := Nat.mul_le_mul_left _ (by omega)
      _ = 3 * d * m := by ring
  let X₀ := Y₁ ∪ Y₂ ∪ Y₃ ∪ Y₄
  have hX₀ : ∀ z ∈ X₀, p < z ∧ z < q := by
    intro z hz
    simp only [X₀, mem_union] at hz
    rcases hz with ((hz | hz) | hz) | hz
    exacts [a1 z hz, b1 z hz, c1 z hz, d1 z hz]
  have hX₀c : X₀.card ≤ 29 * d + 2 * b := by
    have h1 := card_union_le (Y₁ ∪ Y₂ ∪ Y₃) Y₄
    have h2 := card_union_le (Y₁ ∪ Y₂) Y₃
    have h3 := card_union_le Y₁ Y₂
    simp only [X₀]
    omega
  refine ⟨insert p (insert q X₀), ?_, by simp, by simp, ?_, ?_⟩
  · intro x hx
    simp only [mem_insert] at hx
    rcases hx with rfl | rfl | hx
    · omega
    · omega
    · have := hX₀ x hx; omega
  · have h1 : (S.filter fun v => (∃ x ∈ insert p (insert q X₀), lo v ≤ x ∧ x ≤ hi v) ∨
        v ∈ nb G Q) ⊆ X₀.biUnion (bag lo hi U) ∪ nb G Q := by
      intro v hv
      obtain ⟨hv, hv'⟩ := mem_filter.1 hv
      rw [mem_union]
      refine hv'.imp ?_ id
      rintro ⟨x, hx, h1, h2⟩
      have := hS v hv
      simp only [mem_insert] at hx
      rcases hx with rfl | rfl | hx
      · omega
      · omega
      · exact mem_biUnion.2 ⟨x, hx, mem_bag.2 ⟨(mem_rest.1 hv).1, h1, h2⟩⟩
    refine (card_le_card h1).trans ((card_union_le _ _).trans ?_)
    have h2 : (X₀.biUnion (bag lo hi U)).card ≤ X₀.card * m :=
      card_biUnion_le_card_mul _ _ _ fun x hx =>
        (hw x (hX₀ x hx).1.le (hX₀ x hx).2.le).trans hwm
    have h3 := Nat.mul_le_mul_right m hX₀c
    calc _ ≤ (29 * d + 2 * b) * m + 3 * d * m := Nat.add_le_add (h2.trans h3) hQcard
      _ = (32 * d + 2 * b) * m := by ring
  · intro x y hx hxy hy hX
    have hX' : ∀ z ∈ X₀, ¬ (x < z ∧ z < y) := fun z hz => hX z (by simp [hz])
    have e1 := a3 x y hx hy fun z hz => hX' z (by simp [X₀, hz])
    have e2 := b3 x y hx hy fun z hz => hX' z (by simp [X₀, hz])
    have e3 := c3 x y hx hy fun z hz => hX' z (by simp [X₀, hz])
    have e4 := d3 x y hx hy fun z hz => hX' z (by simp [X₀, hz])
    have hr3 : 4 * ((S ∩ nb G R).filter fun v => x < lo v ∧ hi v < y).card ≤ R.card := by
      have h1 := e4.trans ((card_le_card inter_subset_right).trans (card_nb_le hdeg R))
      rw [mul_right_comm, mul_comm (4 * _)] at h1
      exact Nat.le_of_mul_le_mul_left h1 hd
    have hrm : ((S ∩ nb G Q).filter fun v => x < lo v ∧ hi v < y).card ≤ m :=
      Nat.le_of_mul_le_mul_left (e3.trans ((card_le_card inter_subset_right).trans hQcard))
        (by omega)
    have hsum : ((S ∩ nb G Q).filter fun v => x < lo v ∧ hi v < y).card ≤
        ((S ∩ nb G T₁).filter fun v => x < lo v ∧ hi v < y).card +
        ((S ∩ nb G T₂).filter fun v => x < lo v ∧ hi v < y).card +
        ((S ∩ nb G R).filter fun v => x < lo v ∧ hi v < y).card := by
      refine (card_le_card ?_).trans ((card_union_le _ _).trans
        (Nat.add_le_add_right (card_union_le _ _) _))
      intro v hv
      simp only [mem_filter, mem_inter, mem_union, mem_nb] at hv ⊢
      obtain ⟨⟨hv, u, hu, huv⟩, hv'⟩ := hv
      obtain ⟨hu, hu'⟩ := mem_placed.1 hu
      rcases hu' with h1 | h1 | h1
      · exact Or.inl (Or.inl ⟨⟨hv, u, by simp [T₁, hu, h1], huv⟩, hv'⟩)
      · exact Or.inl (Or.inr ⟨⟨hv, u, by simp [T₂, hu, h1], huv⟩, hv'⟩)
      · exact Or.inr ⟨⟨hv, u, h1, huv⟩, hv'⟩
    generalize ((S ∩ nb G Q).filter fun v => x < lo v ∧ hi v < y).card = r' at hrm hsum ⊢
    generalize ((S ∩ nb G T₁).filter fun v => x < lo v ∧ hi v < y).card = r₁ at e1 hsum
    generalize ((S ∩ nb G T₂).filter fun v => x < lo v ∧ hi v < y).card = r₂ at e2 hsum
    generalize ((S ∩ nb G R).filter fun v => x < lo v ∧ hi v < y).card = r₃ at hr3 hsum
    -- the bags lose the vertices of `T₁` and `T₂`
    have hloss : ∀ T, T ⊆ Q → ∀ τ, (∀ i, x < i → i < y → τ ≤ (bag lo hi T i).card) →
        τ ≤ w ∧ ∀ i, x < i → i < y → (bag lo hi (U \ Q) i).card ≤ w - τ := by
      intro T hT τ hτ
      have key : ∀ i, x < i → i < y → (bag lo hi (U \ Q) i).card + τ ≤ w := by
        intro i h1 h2
        refine le_trans ?_ (hw i (by omega) (by omega))
        refine (Nat.add_le_add_left (hτ i h1 h2) _).trans ?_
        rw [← card_union_of_disjoint]
        · refine card_le_card fun v hv => ?_
          simp only [mem_union, mem_bag, mem_sdiff] at hv ⊢
          rcases hv with hv | hv
          · exact ⟨hv.1.1, hv.2⟩
          · exact ⟨(mem_placed.1 (hT hv.1)).1, hv.2⟩
        · rw [disjoint_left]
          intro v hv hv'
          simp only [mem_bag, mem_sdiff] at hv hv'
          exact hv.1.2 (hT hv'.1)
      have h1 := key (x + 1) (by omega) hxy
      exact ⟨by omega, fun i h2 h3 => by have := key i h2 h3; omega⟩
    have hT₁ : T₁ ⊆ Q := fun v hv => by
      obtain ⟨h1, h2⟩ := mem_filter.1 hv
      exact mem_placed.2 ⟨h1, Or.inl h2⟩
    have hT₂ : T₂ ⊆ Q := fun v hv => by
      obtain ⟨h1, h2⟩ := mem_filter.1 hv
      exact mem_placed.2 ⟨h1, Or.inr (Or.inl h2)⟩
    have top : ∀ T, T ⊆ Q → (∀ i, x < i → i < y → t b ≤ (bag lo hi T i).card) →
        ∃ w' ≤ w, (∀ i, x < i → i < y → (bag lo hi (U \ Q) i).card ≤ w') ∧ r' ≤ m ∧
          pot m b w' r' ≤ pot m b w R.card - 1 := fun T hT hτ => by
      obtain ⟨h1, h2⟩ := hloss T hT _ hτ
      exact ⟨w - t b, by omega, h2, hrm, pot_top (by omega) hrm⟩
    have mid : ∀ T, T ⊆ Q → ∀ τ, 1 ≤ τ → (∀ i, x < i → i < y → τ ≤ (bag lo hi T i).card) →
        4 * r₁ < 2 ^ τ → 4 * r₂ < 2 ^ τ →
        ∃ w' ≤ w, (∀ i, x < i → i < y → (bag lo hi (U \ Q) i).card ≤ w') ∧ r' ≤ m ∧
          pot m b w' r' ≤ pot m b w R.card - 1 := fun T hT τ h0 hτ h3 h4 => by
      obtain ⟨h1, h2⟩ := hloss T hT _ hτ
      exact ⟨w - τ, by omega, h2, hrm, pot_mid h0 (by omega) h3 h4 hr3 hsum⟩
    rcases e1 with ⟨f1, f2⟩ | ⟨τ₁, f0, f1, f2⟩ | f1
    · rcases e2 with ⟨g1, g2⟩ | ⟨τ₂, g0, g1, g2⟩ | g1
      · have hne : R.Nonempty := by
          refine hbase.resolve_right fun h0 => ?_
          obtain ⟨v, hv, hv'⟩ := h0 (x + 1) (by omega) (by omega)
          obtain ⟨hv1, hv2⟩ := mem_bag.1 hv
          rcases hv' with h1 | h1
          · have : v ∈ bag lo hi T₁ (x + 1) := mem_bag.2 ⟨mem_filter.2 ⟨hv1, h1⟩, hv2⟩
            rw [f1 _ (by omega) hxy] at this
            simp at this
          · have : v ∈ bag lo hi T₂ (x + 1) := mem_bag.2 ⟨mem_filter.2 ⟨hv1, h1⟩, hv2⟩
            rw [g1 _ (by omega) hxy] at this
            simp at this
        have hpos := hne.card_pos
        have h0 := hloss ∅ (empty_subset _) 0 fun _ _ _ => Nat.zero_le _
        exact ⟨w, le_rfl, h0.2, hrm, pot_low hpos (by omega)⟩
      · exact mid T₂ hT₂ τ₂ g0 g1 (by rw [f2]; positivity) g2
      · exact top T₂ hT₂ g1
    · rcases e2 with ⟨g1, g2⟩ | ⟨τ₂, g0, g1, g2⟩ | g1
      · exact mid T₁ hT₁ τ₁ f0 f1 f2 (by rw [g2]; positivity)
      · rcases le_total τ₁ τ₂ with h1 | h1
        · exact mid T₂ hT₂ τ₂ g0 g1 (f2.trans_le (Nat.pow_le_pow_right (by norm_num) h1)) g2
        · exact mid T₁ hT₁ τ₁ f0 f1 f2 (g2.trans_le (Nat.pow_le_pow_right (by norm_num) h1))
      · exact top T₂ hT₂ g1
    · exact top T₁ hT₁ f1

end TreePartitionsPathwidth
