import Conjectures.ErdosPurdyTriangleShapes.Squares

/-!
# Columns of levels

The set `cols H D len` has for every `h` in the finite group `H` the points `h, h + D, …` of a
column of length `len h`.  Columns of lengths `f`, apart from one of length `f ± 1`, give the
extremal levels of the isosceles construction.
-/

namespace ErdosPurdyTriangleShapes

open Finset
open scoped Classical

variable {G : Type*} [AddCommGroup G] {H : AddSubgroup G} [Fintype H] {D : G}

/-- The columns with lengths `len`. -/
noncomputable def cols (H : AddSubgroup G) [Fintype H] (D : G) (len : H → ℕ) : Finset G :=
  (univ.sigma fun h : H => range (len h)).image fun t => t.2 • D + (t.1 : G)

section

variable (hD : ∀ k : ℤ, k • D ∈ H → k = 0) (len : H → ℕ)
include hD

omit [Fintype H] in
lemma cols_inj {i j : ℤ} {g h : H} (he : i • D + (g : G) = j • D + (h : G)) : i = j ∧ g = h := by
  have h1 : (i - j) • D = (h : G) - g := by
    rw [sub_zsmul]
    have : i • D = j • D + (h : G) - g := by rw [← he]; abel
    rw [this]; abel
  have h2 := hD _ (by rw [h1]; exact sub_mem h.2 g.2)
  refine ⟨by omega, Subtype.ext ?_⟩
  rw [h2, zero_zsmul] at h1
  exact (sub_eq_zero.1 h1.symm).symm

lemma mem_cols (i : ℤ) (h : H) : i • D + (h : G) ∈ cols H D len ↔ 0 ≤ i ∧ i < len h := by
  unfold cols
  rw [mem_image]
  constructor
  · rintro ⟨⟨g, j⟩, hj, he⟩
    have hj := (mem_range.1 (mem_sigma.1 hj).2 : j < len g)
    have he : (j : ℤ) • D + (g : G) = i • D + h := by rw [natCast_zsmul]; exact he
    obtain ⟨rfl, rfl⟩ := cols_inj hD he
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨⟨h, i.toNat⟩, mem_sigma.2 ⟨mem_univ _, mem_range.2 (by change i.toNat < len h; omega)⟩, ?_⟩
    change i.toNat • D + (h : G) = _
    rw [← natCast_zsmul, Int.toNat_of_nonneg h1]

/-- Counting a property over the columns. -/
lemma card_cols_filter (p : G → Prop) [DecidablePred p] : #{x ∈ cols H D len | p x} =
    ∑ h : H, #{i ∈ range (len h) | p (i • D + (h : G))} := by
  rw [← card_sigma]
  symm
  refine card_bij (fun t _ => t.2 • D + (t.1 : G)) ?_ ?_ ?_
  · rintro ⟨h, i⟩ ht
    obtain ⟨-, ht⟩ := mem_sigma.1 ht
    obtain ⟨h1, h2⟩ := mem_filter.1 ht
    exact mem_filter.2 ⟨mem_image.2 ⟨⟨h, i⟩, mem_sigma.2 ⟨mem_univ _, h1⟩, rfl⟩, h2⟩
  · rintro ⟨g, i⟩ _ ⟨h, j⟩ _ he
    have he : (i : ℤ) • D + (g : G) = (j : ℤ) • D + h := by
      rw [natCast_zsmul, natCast_zsmul]; exact he
    obtain ⟨h1, rfl⟩ := cols_inj hD he
    have h1 : i = j := by exact_mod_cast h1
    rw [h1]
  · intro x hx
    obtain ⟨h1, h2⟩ := mem_filter.1 hx
    obtain ⟨⟨h, i⟩, h3, rfl⟩ := mem_image.1 h1
    exact ⟨⟨h, i⟩, mem_sigma.2 ⟨mem_univ _, mem_filter.2 ⟨(mem_sigma.1 h3).2, h2⟩⟩, rfl⟩

lemma card_cols : #(cols H D len) = ∑ h : H, len h := by
  have := card_cols_filter hD len fun _ => True
  simpa using this

lemma defect_cols (θ : H) :
    defect (θ : G) (cols H D len) = ∑ h : H, (len h - len (h + θ)) := by
  unfold defect
  rw [card_cols_filter hD len]
  refine sum_congr rfl fun h _ => ?_
  have h1 : ∀ i : ℕ, i • D + (h : G) + θ ∉ cols H D len ↔ len (h + θ) ≤ i := by
    intro i
    have h2 := mem_cols hD len i (h + θ)
    rw [natCast_zsmul, AddSubgroup.coe_add, ← add_assoc] at h2
    rw [h2]; omega
  simp only [h1]
  have h3 : {i ∈ range (len h) | len (h + θ) ≤ i} = Ico (len (h + θ)) (len h) := by
    ext i; rw [mem_filter, mem_range, mem_Ico]; exact and_comm
  rw [h3, Nat.card_Ico]

lemma ctr_cols : ctr D (cols H D len) = ∑ h : H, (len h - 2) := by
  unfold ctr
  rw [card_cols_filter hD len]
  refine sum_congr rfl fun h _ => ?_
  have h1 : ∀ i : ℕ, (i • D + (h : G) + D ∈ cols H D len ∧ i • D + (h : G) - D ∈ cols H D len) ↔
      1 ≤ i ∧ i + 1 < len h := by
    intro i
    have h2 := mem_cols hD len (i + 1) h
    have h3 := mem_cols hD len (i - 1) h
    rw [show ((i : ℤ) + 1) • D + (h : G) = i • D + (h : G) + D by
      rw [add_zsmul, natCast_zsmul, one_zsmul]; abel] at h2
    rw [show ((i : ℤ) - 1) • D + (h : G) = i • D + (h : G) - D by
      rw [sub_zsmul, natCast_zsmul, one_zsmul]; abel] at h3
    rw [h2, h3]; omega
  simp only [h1]
  have h3 : {i ∈ range (len h) | 1 ≤ i ∧ i + 1 < len h} = Ico 1 (len h - 1) := by
    ext i; rw [mem_filter, mem_range, mem_Ico]; omega
  rw [h3, Nat.card_Ico]; omega

end

/-- Column lengths `f`, except `f + 1` or `f - 1` at the column of zero. -/
noncomputable def lens (H : AddSubgroup G) (f : ℕ) (s : ℤ) (h : H) : ℕ :=
  if h = 0 then ((f : ℤ) + s).toNat else f

/-- The data of the extremal levels. -/
lemma lens_data (hD : ∀ k : ℤ, k • D ∈ H → k = 0) {f : ℕ} (hf : 3 ≤ f) {s : ℤ}
    (hs : -1 ≤ s ∧ s ≤ 1) :
    (#(cols H D (lens H f s)) : ℤ) = f * Fintype.card H + s ∧
      (∀ θ : H, (defect (θ : G) (cols H D (lens H f s)) : ℤ) ≤ |s|) ∧
      (ctr D (cols H D (lens H f s)) : ℤ) = f * Fintype.card H + s - 2 * Fintype.card H := by
  have h0 : ∀ h : H, (lens H f s h : ℤ) = f + if h = 0 then s else 0 := by
    intro h; unfold lens; split_ifs <;> omega
  refine ⟨?_, fun θ => ?_, ?_⟩
  · rw [card_cols hD]
    push_cast
    simp only [h0]
    rw [sum_add_distrib, sum_const, card_univ, sum_ite_eq' univ, ite_eq_left (mem_univ _),
      nsmul_eq_mul, mul_comm]
  · rw [defect_cols hD]
    have h1 : ∀ h : H, ((lens H f s h - lens H f s (h + θ) : ℕ) : ℤ) ≤
        (if h = 0 then max s 0 else 0) + if h = -θ then max (-s) 0 else 0 := by
      intro h
      have a := h0 h
      have b := h0 (h + θ)
      by_cases c : h = 0 <;> by_cases d : h = -θ
      · rw [ite_eq_left c] at a; rw [ite_eq_left c, ite_eq_left d]
        have d' : h + θ = 0 := by rw [d, neg_add_cancel]
        rw [ite_eq_left d'] at b; omega
      · rw [ite_eq_left c] at a; rw [ite_eq_left c, ite_eq_right d]
        have d' : h + θ ≠ 0 := fun h0 => d (eq_neg_of_add_eq_zero_left h0)
        rw [ite_eq_right d'] at b; omega
      · rw [ite_eq_right c] at a; rw [ite_eq_right c, ite_eq_left d]
        have d' : h + θ = 0 := by rw [d, neg_add_cancel]
        rw [ite_eq_left d'] at b; omega
      · rw [ite_eq_right c] at a; rw [ite_eq_right c, ite_eq_right d]
        have d' : h + θ ≠ 0 := fun h0 => d (eq_neg_of_add_eq_zero_left h0)
        rw [ite_eq_right d'] at b; omega
    push_cast
    refine (sum_le_sum fun h _ => h1 h).trans ?_
    rw [sum_add_distrib, sum_ite_eq' univ, sum_ite_eq' univ, ite_eq_left (mem_univ _),
      ite_eq_left (mem_univ _)]
    rcases abs_cases s with h | h <;> omega
  · rw [ctr_cols hD]
    have h1 : ∀ h : H, ((lens H f s h - 2 : ℕ) : ℤ) = f - 2 + if h = 0 then s else 0 := by
      intro h; have a := h0 h; split_ifs at a ⊢ <;> omega
    push_cast
    simp only [h1]
    rw [sum_add_distrib, sum_const, card_univ, sum_ite_eq' univ, ite_eq_left (mem_univ _),
      nsmul_eq_mul]
    ring

/-- Consecutive points along a translation of infinite order. -/
noncomputable def path (b : G) (z : ℕ) : Finset G := (range z).image fun i => i • b

lemma path_data {b : G} (hb : ∀ k : ℕ, 0 < k → k • b ≠ 0) (z : ℕ) :
    #(path b z) = z ∧ defect b (path b z) ≤ 1 := by
  have hinj : Function.Injective fun i : ℕ => i • b := by
    intro i j hij
    have hij : i • b = j • b := hij
    rcases lt_trichotomy i j with h | h | h
    · refine absurd ?_ (hb (j - i) (by omega))
      have : j • b = (j - i) • b + i • b := by rw [← add_nsmul]; congr 1; omega
      rw [this] at hij; exact right_eq_add.1 hij
    · exact h
    · refine absurd ?_ (hb (i - j) (by omega))
      have : i • b = (i - j) • b + j • b := by rw [← add_nsmul]; congr 1; omega
      rw [this] at hij; exact right_eq_add.1 hij.symm
  refine ⟨by unfold path; rw [card_image_of_injective _ hinj, card_range], ?_⟩
  refine card_le_one.2 fun x hx y hy => ?_
  have red : ∀ x ∈ {x ∈ path b z | x + b ∉ path b z}, x = (z - 1) • b := by
    intro x hx
    obtain ⟨h1, h2⟩ := mem_filter.1 hx
    obtain ⟨i, hi, rfl⟩ := mem_image.1 h1
    have hi := mem_range.1 hi
    by_cases h : i + 1 < z
    · exact absurd (mem_image.2 ⟨i + 1, mem_range.2 h, succ_nsmul b i⟩) h2
    · have : i = z - 1 := by omega
      change i • b = _
      rw [this]
  rw [red x hx, red y hy]

end ErdosPurdyTriangleShapes
