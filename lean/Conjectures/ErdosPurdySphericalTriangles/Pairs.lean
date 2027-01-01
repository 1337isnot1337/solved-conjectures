import Conjectures.ErdosPurdySphericalTriangles.Removal
import Mathlib.Algebra.Order.Chebyshev

/-!
# Pairs of triangles in common classes

Section 8.2. If the strict triangles occupy few triples consisting of a shared site and two
classes, then many pairs share such a triple. Forbidden dot products remove only part of them.
-/

namespace ErdosPurdySphericalTriangles

open Finset

/-- An elementary absorption of the power `4/3` into the square and the first power. -/
theorem absorb {c g : ℝ} (hc : 0 ≤ c) (hg : 0 ≤ g) :
    c * g ^ ((4 : ℝ) / 3) ≤ g ^ 2 / 2 + c * (1 + 2 * c) * g := by
  set u := g ^ ((1 : ℝ) / 3) with hu
  have hu0 : 0 ≤ u := by positivity
  have e3 : u ^ 3 = g := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hg]; norm_num
  have e4 : g ^ ((4 : ℝ) / 3) = u ^ 4 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hg]; norm_num
  rw [e4, ← e3]
  rcases le_total (2 * c) (u ^ 2) with h | h
  · have : c * u ^ 4 ≤ u ^ 2 / 2 * u ^ 4 := by gcongr; linarith
    have h2 : 0 ≤ c * (1 + 2 * c) * u ^ 3 := by positivity
    nlinarith
  · have h1 : u ≤ 1 + 2 * c := by nlinarith [sq_nonneg (u - 1)]
    have : c * u ^ 4 ≤ c * ((1 + 2 * c) * u ^ 3) := by
      have : u ^ 4 = u * u ^ 3 := by ring
      rw [this]; gcongr
    have h2 : 0 ≤ (u ^ 3) ^ 2 / 2 := by positivity
    linarith

/-- Cauchy's inequality for the fibres of a map. -/
theorem cauchy_fibres {α β : Type*} [DecidableEq β] (S : Finset α) (f : α → β) :
    (S.card : ℝ) ^ 2 ≤
      (S.image f).card * ∑ b ∈ S.image f, ((S.filter fun a => f a = b).card : ℝ) ^ 2 := by
  have h : (S.card : ℝ) = ∑ b ∈ S.image f, ((S.filter fun a => f a = b).card : ℝ) := by
    exact_mod_cast card_eq_sum_card_image f S
  rw [h]
  exact sq_sum_le_card_mul_sum_sq

/-- Summation of a quadratic fibre estimate, after Cauchy's inequality. -/
theorem sum_fibres {α β : Type*} [DecidableEq β] (S : Finset α) (f : α → β) (Q : Finset (α × α))
    (hQ : ∀ p ∈ Q, p.1 ∈ S) (c : ℝ)
    (h : ∀ b ∈ S.image f, ((S.filter fun a => f a = b).card : ℝ) ^ 2 ≤
      2 * (Q.filter fun p => f p.1 = b).card + c * (S.filter fun a => f a = b).card) :
    (S.card : ℝ) ^ 2 ≤ (S.image f).card * (2 * Q.card + c * S.card) := by
  refine (cauchy_fibres S f).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  refine (sum_le_sum h).trans_eq ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  have e1 : ∑ b ∈ S.image f, ((S.filter fun a => f a = b).card : ℝ) = S.card := by
    exact_mod_cast (card_eq_sum_card_image f S).symm
  have e2 : ∑ b ∈ S.image f, ((Q.filter fun p => f p.1 = b).card : ℝ) = Q.card := by
    exact_mod_cast (card_eq_sum_card_fiberwise fun p hp => mem_image_of_mem f (hQ p hp)).symm
  rw [e1, e2]

open Classical in
/-- A bound for the pairs in `G` whose sites have a dot product in `F`. -/
theorem forbidden_bound {C : ℝ} (hC : 0 < C) (hF : FixedDotWith C) {K : ℕ} (F : Finset ℝ)
    (hFc : F.card ≤ K) {α : Type*} (G : Finset α) (f : α → Site) (hf : Set.InjOn f (G : Set α))
    (hS : ∀ a ∈ G, OnSphere (f a)) :
    (((G ×ˢ G).filter fun p => dot (f p.1) (f p.2) ∈ F).card : ℝ) ≤
      K * (C * ((G.card : ℝ) ^ ((4 : ℝ) / 3) + 2 * G.card)) := by
  have h1 : ((G ×ˢ G).filter fun p => dot (f p.1) (f p.2) ∈ F).card ≤
      ∑ c ∈ F, ((G.image f ×ˢ G.image f).filter fun p => dot p.1 p.2 = c).card := by
    refine le_trans ?_ card_biUnion_le
    refine card_le_card_of_injOn (fun p => (f p.1, f p.2)) ?_ ?_
    · rintro ⟨a, b⟩ h
      obtain ⟨h, h2⟩ := mem_filter.mp h
      obtain ⟨ha, hb⟩ := mem_product.mp h
      exact mem_biUnion.mpr ⟨_, h2, mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_image_of_mem _ ha, mem_image_of_mem _ hb⟩, rfl⟩⟩
    · rintro ⟨a, b⟩ h ⟨a', b'⟩ h' e
      obtain ⟨ha, hb⟩ := mem_product.mp (mem_filter.mp h).1
      obtain ⟨ha', hb'⟩ := mem_product.mp (mem_filter.mp h').1
      exact Prod.ext (hf ha ha' (congrArg Prod.fst e)) (hf hb hb' (congrArg Prod.snd e))
  have hs : ∀ p ∈ G.image f, OnSphere p := by
    intro p hp; obtain ⟨a, ha, rfl⟩ := mem_image.mp hp; exact hS a ha
  have hc : (G.image f).card = G.card := card_image_of_injOn hf
  have e : ((G.card : ℝ) * G.card) ^ ((2 : ℝ) / 3) = (G.card : ℝ) ^ ((4 : ℝ) / 3) := by
    rw [← pow_two, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  calc _ ≤ ∑ c ∈ F, (((G.image f ×ˢ G.image f).filter fun p => dot p.1 p.2 = c).card : ℝ) := by
        exact_mod_cast h1
    _ ≤ ∑ _c ∈ F, C * ((G.card : ℝ) ^ ((4 : ℝ) / 3) + 2 * G.card) := by
        refine sum_le_sum fun c _ => (hF c _ _ hs hs).trans_eq ?_
        rw [hc, e]; ring
    _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        have : (F.card : ℝ) ≤ K := by exact_mod_cast hFc
        gcongr

open Classical in
/-- The pairs of triangles counted by `J` in Section 8.2. The triangles share `y`, their first
sites have a common class and so do their third sites, and both dot products are allowed. -/
noncomputable def pairSet (S : Finset (Site × Site × Site)) (cls : Site → ℕ) (F F' : Finset ℝ) :
    Finset ((Site × Site × Site) × Site × Site × Site) :=
  (S ×ˢ S).filter fun p => p.1.2.1 = p.2.2.1 ∧ cls p.1.1 = cls p.2.1 ∧
    cls p.1.2.2 = cls p.2.2.2 ∧ dot p.1.1 p.2.1 ∉ F ∧ dot p.1.2.2 p.2.2.2 ∉ F'

open Classical in
/-- Among strict triangles with a common shared site, the pairs with both dot products allowed
control the square of the number of triangles. -/
theorem fibre_square {C : ℝ} (hC : 0 < C) (hF : FixedDotWith C) {K : ℕ} {k l s : ℝ}
    (hs : Shape k l) (F F' : Finset ℝ) (h1 : F.card ≤ K) (h2 : F'.card ≤ K) (y : Site)
    (G : Finset (Site × Site × Site)) (hG : ∀ t ∈ G, Strict k l s t.1 t.2.1 t.2.2 ∧ t.2.1 = y) :
    (G.card : ℝ) ^ 2 ≤
      2 * ((G ×ˢ G).filter fun p => dot p.1.1 p.2.1 ∉ F ∧ dot p.1.2.2 p.2.2.2 ∉ F').card
        + 2 * ((2 * K * C) * (1 + 2 * (2 * K * C)) + 2 * (2 * K * C)) * G.card := by
  have ix : Set.InjOn (fun t : Site × Site × Site => t.1) (G : Set (Site × Site × Site)) := by
    rintro ⟨x, y, z⟩ h ⟨x', y', z'⟩ h' e
    obtain ⟨g1, g2⟩ := hG _ h
    obtain ⟨g1', g2'⟩ := hG _ h'
    have ey := g2.trans g2'.symm
    dsimp only at e g1 g1' ey
    subst e; subst ey
    rw [g1.unique_z g1']
  have iz : Set.InjOn (fun t : Site × Site × Site => t.2.2) (G : Set (Site × Site × Site)) := by
    rintro ⟨x, y, z⟩ h ⟨x', y', z'⟩ h' e
    obtain ⟨g1, g2⟩ := hG _ h
    obtain ⟨g1', g2'⟩ := hG _ h'
    have ey := g2.trans g2'.symm
    dsimp only at e g1 g1' ey
    subst e; subst ey
    rw [g1.unique_x hs.l_pos g1']
  have f1 := forbidden_bound hC hF F h1 G _ ix fun t ht => (hG t ht).1.1.hx
  have f2 := forbidden_bound hC hF F' h2 G _ iz fun t ht => (hG t ht).1.1.hz
  have hcov : G ×ˢ G ⊆
      ((G ×ˢ G).filter fun p => dot p.1.1 p.2.1 ∉ F ∧ dot p.1.2.2 p.2.2.2 ∉ F') ∪
      (((G ×ˢ G).filter fun p => dot p.1.1 p.2.1 ∈ F) ∪
        ((G ×ˢ G).filter fun p => dot p.1.2.2 p.2.2.2 ∈ F')) := by
    rintro p h
    by_cases a1 : dot p.1.1 p.2.1 ∈ F
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨h, a1⟩))
    by_cases a2 : dot p.1.2.2 p.2.2.2 ∈ F'
    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨h, a2⟩))
    · exact mem_union_left _ (mem_filter.mpr ⟨h, a1, a2⟩)
  have hcard := (card_le_card hcov).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_union_le _ _) _))
  rw [card_product] at hcard
  have hcard' := (Nat.cast_le (α := ℝ)).mpr hcard
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_add] at hcard'
  have hc0 : 0 ≤ 2 * K * C := by positivity
  have ha := absorb hc0 (Nat.cast_nonneg (α := ℝ) G.card)
  have e : 2 * (K * (C * ((G.card : ℝ) ^ ((4 : ℝ) / 3) + 2 * G.card))) =
      (2 * K * C) * (G.card : ℝ) ^ ((4 : ℝ) / 3) + 2 * (2 * K * C) * G.card := by ring
  linarith

open Classical in
/-- Inequality (9), with explicit constants. The first factor is the number of occupied triples of a
shared site and two classes. -/
theorem pairs_lower {C : ℝ} (hC : 0 < C) (hF : FixedDotWith C) {K : ℕ} {k l s : ℝ}
    (hs : Shape k l) (S : Finset (Site × Site × Site)) (hS : ∀ x y z, (x, y, z) ∈ S →
      Strict k l s x y z) (cls : Site → ℕ) (F F' : Finset ℝ) (h1 : F.card ≤ K) (h2 : F'.card ≤ K) :
    (S.card : ℝ) ^ 2 ≤ (S.image fun t => (t.2.1, cls t.1, cls t.2.2)).card *
      (2 * (pairSet S cls F F').card
        + 2 * ((2 * K * C) * (1 + 2 * (2 * K * C)) + 2 * (2 * K * C)) * S.card) := by
  refine sum_fibres S _ (pairSet S cls F F')
    (fun p hp => (mem_product.mp (mem_filter.mp hp).1).1) _ ?_
  intro b _
  set G := S.filter fun t => (t.2.1, cls t.1, cls t.2.2) = b with hG
  have hGm : ∀ t ∈ G, Strict k l s t.1 t.2.1 t.2.2 ∧ t.2.1 = b.1 := by
    rintro ⟨x, y, z⟩ ht
    obtain ⟨h1, h2⟩ := mem_filter.mp ht
    exact ⟨hS _ _ _ h1, congrArg Prod.fst h2⟩
  refine (fibre_square hC hF hs F F' h1 h2 b.1 G hGm).trans ?_
  have hle : ((G ×ˢ G).filter fun p => dot p.1.1 p.2.1 ∉ F ∧ dot p.1.2.2 p.2.2.2 ∉ F').card ≤
      ((pairSet S cls F F').filter fun p => (p.1.2.1, cls p.1.1, cls p.1.2.2) = b).card := by
    refine card_le_card fun p h => ?_
    obtain ⟨h, a1, a2⟩ := mem_filter.mp h
    obtain ⟨ht, ht'⟩ := mem_product.mp h
    obtain ⟨g1, g2⟩ := mem_filter.mp ht
    obtain ⟨g1', g2'⟩ := mem_filter.mp ht'
    have e := g2.trans g2'.symm
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨g1, g1'⟩, (Prod.mk.inj e).1,
      (Prod.mk.inj (Prod.mk.inj e).2).1, (Prod.mk.inj (Prod.mk.inj e).2).2, a1, a2⟩, g2⟩
  have hle' := (Nat.cast_le (α := ℝ)).mpr hle
  linarith

end ErdosPurdySphericalTriangles
