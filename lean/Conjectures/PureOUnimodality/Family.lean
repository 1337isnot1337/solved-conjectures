import Conjectures.PureOUnimodality.Sequences

/-!
# Three variables, socle degree at least twelve

For `e ≥ 12` take all monomials of degree `e` in `x, y, z` in which `z` has exponent at most two, and
the monomial `x³y³z^(e-6)`. Then `h (e-3) = 3e+1`, `h (e-2) = 3e` and `h e = 3e+1`.
-/

namespace PureOUnimodality

open Finset

/-- The monomial `x^a y^b z^c`. -/
def tri (a b c : ℕ) : Multiset (Fin 3) :=
  Multiset.replicate a 0 + Multiset.replicate b 1 + Multiset.replicate c 2

theorem count_tri (a b c : ℕ) :
    (tri a b c).count 0 = a ∧ (tri a b c).count 1 = b ∧ (tri a b c).count 2 = c := by
  simp [tri, Multiset.count_replicate]

theorem card_tri (a b c : ℕ) : (tri a b c).card = a + b + c := by simp [tri]

theorem eq_tri (u : Multiset (Fin 3)) : u = tri (u.count 0) (u.count 1) (u.count 2) := by
  ext i
  obtain ⟨h0, h1, h2⟩ := count_tri (u.count 0) (u.count 1) (u.count 2)
  fin_cases i
  · exact h0.symm
  · exact h1.symm
  · exact h2.symm

theorem tri_le {a b c a' b' c' : ℕ} : tri a b c ≤ tri a' b' c' ↔ a ≤ a' ∧ b ≤ b' ∧ c ≤ c' := by
  obtain ⟨h0, h1, h2⟩ := count_tri a b c
  obtain ⟨h0', h1', h2'⟩ := count_tri a' b' c'
  rw [Multiset.le_iff_count, Fin.forall_fin_succ, Fin.forall_fin_two]
  change (tri a b c).count 0 ≤ (tri a' b' c').count 0 ∧ (tri a b c).count 1 ≤ (tri a' b' c').count 1 ∧
    (tri a b c).count 2 ≤ (tri a' b' c').count 2 ↔ _
  rw [h0, h1, h2, h0', h1', h2']

/-- The generators. -/
def family (e : ℕ) : Finset (Multiset (Fin 3)) :=
  insert (tri 3 3 (e - 6)) ((mon univ e).filter fun u => u.count 2 ≤ 2)

theorem family_homog {e : ℕ} (he : 12 ≤ e) : Homog (family e) e := fun w hw => by
  rcases mem_insert.1 hw with rfl | hw
  · rw [card_tri]; omega
  · exact (mem_mon.1 (mem_filter.1 hw).1).1

/-- The level `e - k` of the order ideal, for `k ≤ 3`. -/
theorem family_level {e k : ℕ} (he : 12 ≤ e) (hk : k ≤ 3) : sh^[k] (family e) =
    ((range (e - k + 1)).image (fun b => tri (e - k - b) b 0) ∪
      (range (e - k)).image (fun b => tri (e - k - 1 - b) b 1)) ∪
    ((range (e - k - 1)).image (fun b => tri (e - k - 2 - b) b 2) ∪
      ((range 4 ×ˢ range 4).filter fun t => 6 ≤ t.1 + t.2 + k).image
        (fun t => tri t.1 t.2 (e - k - t.1 - t.2))) := by
  ext u
  rw [show k = e - (e - k) by omega, mem_level (family_homog he) (Nat.sub_le _ _),
    show e - (e - (e - k)) = e - k by omega, show e - (e - k) = k by omega]
  simp only [mem_union, mem_image, mem_range, mem_filter, mem_product, Prod.exists]
  constructor
  · rintro ⟨h1, w, hw, h2⟩
    have h3 : w.count 2 ≤ 2 ∨ w = tri 3 3 (e - 6) := by
      rcases mem_insert.1 hw with rfl | hw
      · exact Or.inr rfl
      · exact Or.inl (mem_filter.1 hw).2
    rw [eq_tri u, card_tri] at h1
    have h4 := Multiset.count_le_of_le 2 h2
    by_cases h5 : u.count 2 ≤ 2
    · rcases (by omega : u.count 2 = 0 ∨ u.count 2 = 1 ∨ u.count 2 = 2) with h | h | h
      · refine Or.inl (Or.inl ⟨u.count 1, by omega, ?_⟩)
        conv_rhs => rw [eq_tri u]
        congr 1 <;> omega
      · refine Or.inl (Or.inr ⟨u.count 1, by omega, ?_⟩)
        conv_rhs => rw [eq_tri u]
        congr 1 <;> omega
      · refine Or.inr (Or.inl ⟨u.count 1, by omega, ?_⟩)
        conv_rhs => rw [eq_tri u]
        congr 1 <;> omega
    · obtain rfl := h3.resolve_left (by omega)
      rw [eq_tri u, tri_le] at h2
      refine Or.inr (Or.inr ⟨u.count 0, u.count 1, ⟨⟨by omega, by omega⟩, by omega⟩, ?_⟩)
      conv_rhs => rw [eq_tri u]
      congr 1; omega
  · have key : ∀ a b c, a + b + c = e - k → c ≤ 2 →
        (tri a b c).card = e - k ∧ ∃ w ∈ family e, tri a b c ≤ w := fun a b c h h2 =>
      ⟨by rw [card_tri, h], tri (a + k) b c, mem_insert_of_mem (mem_filter.2
        ⟨mem_mon.2 ⟨by rw [card_tri]; omega, fun _ _ => mem_univ _⟩,
          by rw [(count_tri _ _ _).2.2]; exact h2⟩), tri_le.2 ⟨by omega, le_rfl, le_rfl⟩⟩
    rintro ((⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩) | ⟨b, hb, rfl⟩ | ⟨a, b, ⟨⟨ha, hb⟩, h⟩, rfl⟩)
    · exact key _ _ _ (by omega) (by omega)
    · exact key _ _ _ (by omega) (by omega)
    · exact key _ _ _ (by omega) (by omega)
    · exact ⟨by rw [card_tri]; omega, _, mem_insert_self _ _, tri_le.2 (by omega)⟩

theorem tri_injective {a b c a' b' c' : ℕ} (h : tri a b c = tri a' b' c') :
    a = a' ∧ b = b' ∧ c = c' := by
  obtain ⟨h0, h1, h2⟩ := count_tri a b c
  obtain ⟨h0', h1', h2'⟩ := count_tri a' b' c'
  rw [← h] at h0' h1' h2'
  omega

theorem card_family_level {e k : ℕ} (he : 12 ≤ e) (hk : k ≤ 3) : (sh^[k] (family e)).card =
    3 * (e - k) + ((range 4 ×ˢ range 4).filter fun t : ℕ × ℕ => 6 ≤ t.1 + t.2 + k).card := by
  rw [family_level he hk, card_union_of_disjoint, card_union_of_disjoint, card_union_of_disjoint,
    card_image_of_injOn, card_image_of_injOn, card_image_of_injOn, card_image_of_injOn, card_range,
    card_range, card_range]
  · omega
  · rintro ⟨a, b⟩ - ⟨a', b'⟩ - h
    have := tri_injective h
    exact Prod.ext this.1 this.2.1
  · intro b _ b' _ h
    exact (tri_injective h).2.1
  · intro b _ b' _ h
    exact (tri_injective h).2.1
  · intro b _ b' _ h
    exact (tri_injective h).2.1
  · rw [Finset.disjoint_left]
    simp only [mem_image, mem_range, mem_filter, mem_product, Prod.exists]
    rintro _ ⟨b, -, rfl⟩ ⟨a', b', ⟨h1, -⟩, h⟩
    have := tri_injective h
    omega
  · rw [Finset.disjoint_left]
    simp only [mem_image]
    rintro _ ⟨b, -, rfl⟩ ⟨b', -, h⟩
    have := tri_injective h
    omega
  · rw [Finset.disjoint_left]
    simp only [mem_union, mem_image, mem_range, mem_filter, mem_product, Prod.exists]
    rintro _ (⟨b, -, rfl⟩ | ⟨b, -, rfl⟩) (⟨b', -, h⟩ | ⟨a', b', ⟨h1, -⟩, h⟩) <;>
      · have := tri_injective h
        omega

theorem family_vs {e : ℕ} (he : 12 ≤ e) : vs (family e) = univ := by
  ext i
  refine iff_of_true (mem_vs.2 ⟨tri 3 3 (e - 6), mem_insert_self _ _, ?_⟩) (mem_univ i)
  rw [← Multiset.count_pos]
  obtain ⟨h0, h1, h2⟩ := count_tri 3 3 (e - 6)
  fin_cases i
  · exact h0.symm ▸ Nat.succ_pos 2
  · exact h1.symm ▸ Nat.succ_pos 2
  · exact (by omega : 0 < (tri 3 3 (e - 6)).count 2)

/-- The dip of the family. -/
theorem family_dip {e : ℕ} (he : 12 ≤ e) : hfun (family e) e (e - 3) = 3 * e + 1 ∧
    hfun (family e) e (e - 2) = 3 * e ∧ hfun (family e) e e = 3 * e + 1 := by
  have h : ∀ k ≤ 3, hfun (family e) e (e - k) = 3 * (e - k) +
      ((range 4 ×ˢ range 4).filter fun t : ℕ × ℕ => 6 ≤ t.1 + t.2 + k).card := fun k hk => by
    rw [hfun, ite_eq_left (Nat.sub_le _ _), show e - (e - k) = k by omega, card_family_level he hk]
  refine ⟨(h 3 le_rfl).trans ?_, (h 2 (by norm_num)).trans ?_, (h 0 (by norm_num)).trans ?_⟩
  · rw [show ((range 4 ×ˢ range 4).filter fun t : ℕ × ℕ => 6 ≤ t.1 + t.2 + 3).card = 10 by decide]
    omega
  · rw [show ((range 4 ×ˢ range 4).filter fun t : ℕ × ℕ => 6 ≤ t.1 + t.2 + 2).card = 6 by decide]
    omega
  · rw [show ((range 4 ×ˢ range 4).filter fun t : ℕ × ℕ => 6 ≤ t.1 + t.2 + 0).card = 1 by decide]
    rfl

end PureOUnimodality
