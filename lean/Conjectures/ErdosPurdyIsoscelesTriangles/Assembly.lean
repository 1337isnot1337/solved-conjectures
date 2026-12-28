import Conjectures.ErdosPurdyIsoscelesTriangles.Extremal
import Conjectures.ErdosPurdyIsoscelesTriangles.Quasi

/-!
# The maximum in terms of the minimum loss, in a general Euclidean space
-/

namespace ErdosPurdyIsoscelesTriangles

open Finset
open scoped Classical RealInnerProductSpace

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {p : ℕ}

lemma support_card {P : Fin p → Submodule ℝ E} {W : Submodule ℝ E} {ρ : Fin p → ℝ}
    (h : Arr P W ρ) {S : Finset E} {o : E}
    (hS : ∀ z ∈ S, (∃ l, OnCirc o (P l) (ρ l) z) ∨ z - o ∈ W) :
    ∑ l, #(circ S o (P l) (ρ l)) + #(lin S o W) = #S := by
  conv_rhs => rw [support_eq hS]
  rw [card_union_of_disjoint (circles_line_disjoint h circ_on lin_on),
    card_circles (circles_disjoint h circ_on)]

lemma exists_card (hE : 1 ≤ Module.finrank ℝ E) (n : ℕ) : ∃ S : Finset E, #S = n := by
  have : Nontrivial E := (Module.finrank_pos_iff (R := ℝ)).1 (by omega)
  have : Infinite E := Module.Free.infinite ℝ E
  exact Infinite.exists_subset_card_eq E n

variable (E) in
theorem odd_value (hp : 0 < p) (hE : Module.finrank ℝ E = 2 * p + 1) :
    ∃ N, ∀ n ≥ N, ∀ L, IsLeast (oddLosses p n) L →
      IsGreatest {k : ℤ | ∃ S : Finset E, #S = n ∧ (cnt False S : ℤ) = k}
        ((n.choose 3 : ℤ) - L) := by
  obtain ⟨N₁, hN₁⟩ := odd_structure E hp hE False one_pos
  obtain ⟨N₂, hN₂⟩ := odd_min_large hp 4
  refine ⟨max N₁ N₂, fun n hn L hL => isGreatest_of ?_ fun S hS => ?_⟩
  · obtain ⟨c, m, hc, rfl, hmin⟩ := isLeast_odd hL
    obtain ⟨S, h1, h2, _⟩ := odd_build hE c (hN₂ n (le_of_max_le_right hn) c m hc hmin).2
    exact ⟨S, h1.trans hc, h2 False⟩
  · obtain ⟨S', hS', hext⟩ := exists_ext (E := E) False n ⟨S, hS⟩
    obtain ⟨P, W, o, ρ, hP, hW, hPW, hρ, hsup, _, _⟩ :=
      hN₁ S' (by rw [hS']; exact le_of_max_le_left hn) hext
    have h1 := odd_loss_ge hE hP hW hPW hρ False hsup
    rw [nc_line hW.le lin_on] at h1
    have h2 := support_card (arr_odd hE hP hW hPW hρ) hsup
    have h3 := hL.2 ⟨_, _, h2.trans hS', rfl⟩
    have h4 : (nc False S' S' S' : ℤ) ≤ nc False S S S := by
      exact_mod_cast hext.nc_le (hS.trans hS'.symm)
    have h5 : (0 : ℤ) ≤ if o ∈ S' then 6 * ∑ l, (#(circ S' o (P l) ρ) : ℤ) else 0 := by
      split_ifs
      · exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => Nat.cast_nonneg _)
      · exact le_rfl
    linarith

variable (E) in
/-- When midpoint triples count, the odd-dimensional formula is too small. -/
theorem odd_strict (hp : 0 < p) (hE : Module.finrank ℝ E = 2 * p + 1) :
    ∃ N, ∀ n ≥ N, ∀ L, IsLeast (oddLosses p n) L →
      ∃ S : Finset E, #S = n ∧ (n.choose 3 : ℤ) - L < cnt True S := by
  obtain ⟨N, hN⟩ := odd_min_large hp 6
  refine ⟨N, fun n hn L hL => ?_⟩
  obtain ⟨c, m, hc, rfl, hmin⟩ := isLeast_odd hL
  have hm := (hN n hn c m hc hmin).2
  obtain ⟨S, h1, _, h3⟩ := odd_build hE c (m := m) (by omega)
  refine ⟨S, h1.trans hc, ?_⟩
  have h4 := cnt_add_nc True S
  have h5 := h3 hm
  rw [h1, hc] at h4
  linarith

variable (E) in
/-- The center is absent from maximizing sets in odd dimension. -/
theorem odd_center (hp : 0 < p) (hE : Module.finrank ℝ E = 2 * p + 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ S : Finset E, N ≤ #S → IsExt False S →
      ∃ (P : Fin p → Submodule ℝ E) (W : Submodule ℝ E) (o : E) (ρ : ℝ),
        IsFrame P ∧ Module.finrank ℝ W = 1 ∧ (∀ l, P l ⟂ W) ∧ 0 < ρ ∧ o ∉ S ∧
        (∀ z ∈ S, (∃ l, OnCirc o (P l) ρ z) ∨ z - o ∈ W) ∧
        (∀ l, (alpha p / p - δ) * #S ≤ #(circ S o (P l) ρ)) ∧
        (1 - alpha p - δ) * #S ≤ #(lin S o W) := by
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hal := alpha_bounds hp
  set β : ℝ := 1 / (4 * (p : ℝ) ^ 2 + 2) with hβ
  have hβ0 : 0 < β := by positivity
  have hβ1 : 2 * β ≤ alpha p / p := by
    rw [hβ, mul_one_div, div_le_div_iff₀ (by positivity) (by linarith)]; nlinarith
  obtain ⟨N₁, hN₁⟩ := odd_structure E hp hE False (δ := min δ β) (lt_min hδ hβ0)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (4 / β)
  refine ⟨max N₁ N₂, fun S hS hext => ?_⟩
  obtain ⟨P, W, o, ρ, hP, hW, hPW, hρ, hsup, hc, hl⟩ := hN₁ S (le_of_max_le_left hS) hext
  have hS0 : (0 : ℝ) ≤ #S := Nat.cast_nonneg _
  have hS4 : 4 < β * #S := by
    have h1 : (N₂ : ℝ) ≤ #S := by exact_mod_cast le_of_max_le_right hS
    have h2 := hN₂.trans_le h1
    rw [div_lt_iff₀ hβ0] at h2; linarith
  have hd := min_le_left δ β
  have hd2 := min_le_right δ β
  have hm : 4 ≤ #(lin S o W) := by
    have h1 : β * #S ≤ (1 - alpha p - min δ β) * #S :=
      mul_le_mul_of_nonneg_right (by linarith) hS0
    have : (4 : ℝ) ≤ #(lin S o W) := by linarith
    exact_mod_cast this
  have hcpos : 1 ≤ #(circ S o (P ⟨0, hp⟩) ρ) := by
    have h1 : β * #S ≤ (alpha p / p - min δ β) * #S :=
      mul_le_mul_of_nonneg_right (by linarith) hS0
    have : (1 : ℝ) ≤ #(circ S o (P ⟨0, hp⟩) ρ) := by linarith [hc ⟨0, hp⟩]
    exact_mod_cast this
  refine ⟨P, W, o, ρ, hP, hW, hPW, hρ, fun ho => ?_, hsup, fun l =>
    (mul_le_mul_of_nonneg_right (by linarith) hS0).trans (hc l),
    (mul_le_mul_of_nonneg_right (by linarith) hS0).trans hl⟩
  have h1 := odd_loss_ge hE hP hW hPW hρ False hsup
  rw [nc_line hW.le lin_on, ite_eq_left ho] at h1
  have h2 := support_card (arr_odd hE hP hW hPW hρ) hsup
  obtain ⟨S', h3, h4, _⟩ := odd_build hE (fun l => #(circ S o (P l) ρ)) hm
  have h5 : (nc False S S S : ℤ) ≤ nc False S' S' S' := by
    exact_mod_cast hext.nc_le (h3.trans h2)
  have h6 : (1 : ℤ) ≤ ∑ l, (#(circ S o (P l) ρ) : ℤ) := by
    have h7 := single_le_sum (f := fun l => (#(circ S o (P l) ρ) : ℤ))
      (fun _ _ => Nat.cast_nonneg _) (mem_univ ⟨0, hp⟩)
    exact le_trans (by exact_mod_cast hcpos) h7
  linarith [h4 False]

variable (E) in
theorem even_value (hp : 2 ≤ p) (hE : Module.finrank ℝ E = 2 * p) (b : Prop) :
    ∃ N, ∀ n ≥ N, ∀ L,
      IsLeast {L | ∃ c : Fin p → ℕ, ∑ i, c i + 1 = n ∧ ∑ i, BB b (c i) = L} L →
      IsGreatest {k : ℤ | ∃ S : Finset E, #S = n ∧ (cnt b S : ℤ) = k} ((n.choose 3 : ℤ) - L) := by
  obtain ⟨N, hN⟩ := even_structure E hp hE b one_pos
  refine ⟨N, fun n hn L hL => isGreatest_of ?_ fun S hS => ?_⟩
  · obtain ⟨c, hc, rfl⟩ := hL.1
    obtain ⟨S, h1, h2⟩ := even_build (by omega) hE b c
    exact ⟨S, h1.trans hc, h2⟩
  · obtain ⟨S', hS', hext⟩ := exists_ext (E := E) b n ⟨S, hS⟩
    obtain ⟨P, o, ρ, _, _, _, _, _, h1, h2⟩ := hN S' (by rw [hS']; exact hn) hext
    have h3 := hL.2 ⟨_, h1.symm.trans hS', rfl⟩
    have h4 : (nc b S' S' S' : ℤ) ≤ nc b S S S := by
      exact_mod_cast hext.nc_le (hS.trans hS'.symm)
    linarith

/-! ### Upper bounds for the proportions -/

/-- Lower bounds for the circles and the line that sum to one give upper bounds. -/
lemma upper_of_lower {c : Fin p → ℝ} {m n x y δ : ℝ} (hp : 0 < p) (hxy : p * x + y = 1)
    (hsum : ∑ l, c l + m ≤ n) (hc : ∀ l, (x - δ) * n ≤ c l) (hm : (y - δ) * n ≤ m) :
    (∀ l, c l ≤ (x + p * δ) * n) ∧ m ≤ (y + p * δ) * n := by
  constructor
  · intro l
    have h1 := card_nsmul_le_sum (univ.erase l) c _ fun k _ => hc k
    have h2 := add_sum_erase univ c (mem_univ l)
    rw [card_erase_of_mem (mem_univ l), card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_sub hp] at h1
    push_cast at h1
    have h3 : n = (p * x + y) * n := by rw [hxy, one_mul]
    linarith
  · have h1 := card_nsmul_le_sum univ c _ fun k _ => hc k
    rw [card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have h3 : n = (p * x + y) * n := by rw [hxy, one_mul]
    linarith

/-! ### Adding the midpoint triples -/

/-- Counting midpoint triples adds at most `n²` triples. -/
lemma cnt_true_le (S : Finset E) : cnt False S ≤ cnt True S ∧
    cnt True S ≤ cnt False S + #S ^ 2 := by
  constructor
  · refine card_le_card fun T hT => ?_
    obtain ⟨h1, h2, _⟩ := mem_filter.1 hT
    exact mem_filter.2 ⟨h1, h2, Or.inl trivial⟩
  · have hsub : {T ∈ S.powersetCard 3 | Counted True T} ⊆ {T ∈ S.powersetCard 3 | Counted False T} ∪
        (S ×ˢ S).image fun t => {midpoint ℝ t.1 t.2, t.1, t.2} := by
      intro T hT
      obtain ⟨h1, h2, _⟩ := mem_filter.1 hT
      by_cases hc : Collinear ℝ (T : Set E)
      swap
      · exact mem_union_left _ (mem_filter.2 ⟨h1, h2, Or.inr hc⟩)
      refine mem_union_right _ ?_
      obtain ⟨hTS, hT3⟩ := mem_powersetCard.1 h1
      obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz, hd⟩ := h2
      have hTe : ({x, y, z} : Finset E) = T := eq_of_subset_of_card_le
        (by
          intro w hw
          simp only [mem_insert, mem_singleton] at hw
          rcases hw with rfl | rfl | rfl <;> assumption)
        (by rw [hT3, card_eq_three.2 ⟨x, y, z, hxy, hxz, hyz, rfl⟩])
      refine mem_image.2 ⟨(y, z), mem_product.2 ⟨hTS hy, hTS hz⟩, ?_⟩
      dsimp only
      rw [collinear_iff_of_mem (p₀ := x) hx] at hc
      obtain ⟨d, hd'⟩ := hc
      obtain ⟨r, hr⟩ := hd' y hy
      obtain ⟨s, hs⟩ := hd' z hz
      rw [vadd_eq_add] at hr hs
      rw [hr, hs, dist_comm, dist_comm x, dist_eq_norm, dist_eq_norm, add_sub_cancel_right,
        add_sub_cancel_right, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs] at hd
      have hd0 : ‖d‖ ≠ 0 := by
        intro h0
        rw [norm_eq_zero.1 h0, smul_zero, zero_add] at hr
        exact hxy hr.symm
      have hmid : midpoint ℝ y z = x := by
        rcases abs_eq_abs.1 (mul_right_cancel₀ hd0 hd) with h | h
        · exact absurd (by rw [hr, hs, h]) hyz
        · have e : -(s • d) + x + (s • d + x) = (2 : ℝ) • x := by rw [two_smul]; abel
          rw [midpoint_eq_smul_add, hr, hs, h, neg_smul, e, smul_smul]; norm_num
      rw [hmid, hTe]
    refine (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
    refine card_image_le.trans ?_
    rw [card_product, sq]

end ErdosPurdyIsoscelesTriangles
