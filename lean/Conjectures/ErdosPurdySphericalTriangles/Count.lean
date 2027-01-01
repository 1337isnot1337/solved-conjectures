import Conjectures.ErdosPurdySphericalTriangles.Pairs
import Conjectures.ErdosPurdySphericalTriangles.Lower

/-!
# The final count

Sections 8.3 and 8.4. The inputs of Sections 4 to 7 and the published theorem used in Section 1
are hypotheses. With `n = a⁷` the parameters are `M = ⌈a⁵⌉` classes and the richness threshold
`q = 2C + a³`.
-/

namespace ErdosPurdySphericalTriangles

open Finset

open Classical in
/-- The strict triangles of sign `s` on `P`. -/
noncomputable def strictSet (k l s : ℝ) (P : Finset Site) : Finset (Site × Site × Site) :=
  (P ×ˢ P ×ˢ P).filter fun t => Strict k l s t.1 t.2.1 t.2.2

theorem mem_strictSet {k l s : ℝ} {P : Finset Site} {x y z : Site} :
    (x, y, z) ∈ strictSet k l s P ↔ x ∈ P ∧ y ∈ P ∧ z ∈ P ∧ Strict k l s x y z := by
  classical
  simp [strictSet, and_assoc]

/-- Exchange of the first and third site. -/
def flip (t : Site × Site × Site) : Site × Site × Site := (t.2.2, t.2.1, t.1)

theorem flip_inj : Function.Injective flip := by
  rintro ⟨x, y, z⟩ ⟨x', y', z'⟩ h
  simp only [flip, Prod.mk.injEq] at h ⊢
  tauto

open Classical in
/-- The pairs in `pairSet` split into entries bad in one of the two directions and entries counted
by the incidence bound. -/
theorem pairSet_le {K m : ℕ} {k l s q B : ℝ} (hs : Shape k l) (hq : 0 ≤ q) {o : Site}
    {F Hts F' Hts' : Finset ℝ} {R R' : Set Site → Site → Site → Prop}
    (hR : BadCurves K k l s o F Hts R) (hR' : BadCurves K (k / l) (1 / l) (-s) o F' Hts' R')
    (P : Finset Site) (hP : ∀ p ∈ P, OnSphere p) (ho : o ∉ P) (cls : Site → ℕ)
    (hm : ∀ a ∈ P, (P.filter fun b => cls a = cls b).card ≤ m)
    (S : Finset (Site × Site × Site))
    (hS : ∀ x y z, (x, y, z) ∈ S → x ∈ P ∧ y ∈ P ∧ z ∈ P ∧ Strict k l s x y z)
    (h1 : ∀ x y z, (x, y, z) ∈ S → Survives K Hts o R P q x y)
    (h2 : ∀ x y z, (x, y, z) ∈ S → Survives K Hts' o R' P q z y)
    (hB : ∀ E : Finset (Site × Site × Site × Site × Site),
      (∀ x x' y z z', (x, x', y, z, z') ∈ E → Strict k l s x y z ∧ Strict k l s x' y z' ∧
        ¬ Bad k l s x x' y ∧ ¬ Bad (k / l) (1 / l) (-s) z z' y) →
      (E.image fun t => (t.1, t.2.1)).card ≤ P.card * m →
      (E.image fun t => (t.2.2.2.1, t.2.2.2.2)).card ≤ P.card * m → (E.card : ℝ) ≤ B) :
    ((pairSet S cls F F').card : ℝ) ≤
      2 * (K * (P.card * m) + 2 * (K * S.card + P.card * (K * (K * (K * m) ^ 2)))
        + K * (P.card * m) * q) + B := by
  set J := pairSet S cls F F' with hJ
  have hJm : ∀ t t', (t, t') ∈ J → t ∈ S ∧ t' ∈ S ∧ t.2.1 = t'.2.1 ∧ cls t.1 = cls t'.1 ∧
      cls t.2.2 = cls t'.2.2 ∧ dot t.1 t'.1 ∉ F ∧ dot t.2.2 t'.2.2 ∉ F' := by
    intro t t' h
    obtain ⟨h, h'⟩ := mem_filter.mp h
    exact ⟨(mem_product.mp h).1, (mem_product.mp h).2, h'⟩
  set J1 := J.filter fun p => Bad k l s p.1.1 p.2.1 p.1.2.1 with hJ1
  set J2 := J.filter fun p => Bad (k / l) (1 / l) (-s) p.1.2.2 p.2.2.2 p.1.2.1 with hJ2
  set J3 := J.filter fun p => ¬ Bad k l s p.1.1 p.2.1 p.1.2.1 ∧
    ¬ Bad (k / l) (1 / l) (-s) p.1.2.2 p.2.2.2 p.1.2.1 with hJ3
  have hcov : J ⊆ J1 ∪ J2 ∪ J3 := by
    intro p hp
    simp only [mem_union, hJ1, hJ2, hJ3, mem_filter]
    tauto
  have b1 : (J1.card : ℝ) ≤ K * (P.card * m) + 2 * (K * S.card + P.card * (K * (K * (K * m) ^ 2)))
      + K * (P.card * m) * q := by
    have hinj : Set.InjOn (fun p : (Site × Site × Site) × Site × Site × Site =>
        (p.1.1, p.2.1, p.1.2.1)) (J1 : Set _) := by
      rintro ⟨⟨x, y, z⟩, x', y', z'⟩ h ⟨⟨u, v, w⟩, u', v', w'⟩ h' e
      obtain ⟨a1, a2, a3, -⟩ := hJm _ _ (mem_filter.mp h).1
      obtain ⟨c1, c2, c3, -⟩ := hJm _ _ (mem_filter.mp h').1
      have i1 := (hS _ _ _ a1).2.2.2
      have i2 := (hS _ _ _ a2).2.2.2
      have j1 := (hS _ _ _ c1).2.2.2
      have j2 := (hS _ _ _ c2).2.2.2
      simp only [Prod.mk.injEq] at e
      dsimp only at a3 c3
      obtain ⟨rfl, rfl, rfl⟩ := e
      subst a3; subst c3
      rw [i1.unique_z j1, i2.unique_z j2]
    rw [← card_image_of_injOn hinj]
    refine bad_entries hq hR P hP ho cls hm S hS h1 _ ?_
    intro a b y h
    obtain ⟨⟨⟨x, y1, z⟩, x', y', z'⟩, h, e⟩ := mem_image.mp h
    obtain ⟨hj, hbad⟩ := mem_filter.mp h
    obtain ⟨a1, a2, a3, a4, -, a5, -⟩ := hJm _ _ hj
    simp only [Prod.mk.injEq] at e
    dsimp only at a3 a4 a5 hbad
    obtain ⟨rfl, rfl, rfl⟩ := e
    subst a3
    exact ⟨a4, a5, hbad, ⟨_, a1⟩, _, a2⟩
  have b2 : (J2.card : ℝ) ≤ K * (P.card * m) + 2 * (K * S.card + P.card * (K * (K * (K * m) ^ 2)))
      + K * (P.card * m) * q := by
    have hinj : Set.InjOn (fun p : (Site × Site × Site) × Site × Site × Site =>
        (p.1.2.2, p.2.2.2, p.1.2.1)) (J2 : Set _) := by
      rintro ⟨⟨x, y, z⟩, x', y', z'⟩ h ⟨⟨u, v, w⟩, u', v', w'⟩ h' e
      obtain ⟨a1, a2, a3, -⟩ := hJm _ _ (mem_filter.mp h).1
      obtain ⟨c1, c2, c3, -⟩ := hJm _ _ (mem_filter.mp h').1
      have i1 := (hS _ _ _ a1).2.2.2
      have i2 := (hS _ _ _ a2).2.2.2
      have j1 := (hS _ _ _ c1).2.2.2
      have j2 := (hS _ _ _ c2).2.2.2
      simp only [Prod.mk.injEq] at e
      dsimp only at a3 c3
      obtain ⟨rfl, rfl, rfl⟩ := e
      subst a3; subst c3
      rw [i1.unique_x hs.l_pos j1, i2.unique_x hs.l_pos j2]
    rw [← card_image_of_injOn hinj, ← card_image_of_injective S flip_inj]
    have hfm : ∀ x y z, (x, y, z) ∈ S.image flip → (z, y, x) ∈ S := by
      intro x y z h
      obtain ⟨⟨u, v, w⟩, hu, e⟩ := mem_image.mp h
      simp only [flip, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      exact hu
    refine bad_entries hq hR' P hP ho cls hm (S.image flip) ?_ ?_ _ ?_
    · intro x y z h
      obtain ⟨g1, g2, g3, g4⟩ := hS _ _ _ (hfm _ _ _ h)
      exact ⟨g3, g2, g1, g4.rev hs.l_pos⟩
    · intro x y z h; exact h2 _ _ _ (hfm _ _ _ h)
    intro a b y h
    obtain ⟨⟨⟨x, y1, z⟩, x', y', z'⟩, h, e⟩ := mem_image.mp h
    obtain ⟨hj, hbad⟩ := mem_filter.mp h
    obtain ⟨a1, a2, a3, -, a4, -, a5⟩ := hJm _ _ hj
    simp only [Prod.mk.injEq] at e
    dsimp only at a3 a4 a5 hbad
    obtain ⟨rfl, rfl, rfl⟩ := e
    subst a3
    exact ⟨a4, a5, hbad, ⟨x, mem_image.mpr ⟨_, a1, rfl⟩⟩, x', mem_image.mpr ⟨_, a2, rfl⟩⟩
  have b3 : (J3.card : ℝ) ≤ B := by
    have hinj : Set.InjOn (fun p : (Site × Site × Site) × Site × Site × Site =>
        (p.1.1, p.2.1, p.1.2.1, p.1.2.2, p.2.2.2)) (J3 : Set _) := by
      rintro ⟨⟨x, y, z⟩, x', y', z'⟩ h ⟨⟨u, v, w⟩, u', v', w'⟩ h' e
      obtain ⟨-, -, a3, -⟩ := hJm _ _ (mem_filter.mp h).1
      obtain ⟨-, -, c3, -⟩ := hJm _ _ (mem_filter.mp h').1
      simp only [Prod.mk.injEq] at e
      dsimp only at a3 c3
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := e
      subst a3; subst c3
      rfl
    have hclass : ∀ U : Finset (Site × Site),
        (∀ a b, (a, b) ∈ U → a ∈ P ∧ b ∈ P ∧ cls a = cls b) → U.card ≤ P.card * m := by
      intro U hU
      have : U.card ≤ ∑ a ∈ P, (P.filter fun b => cls a = cls b).card := by
        rw [← card_sigma]
        refine card_le_card_of_injOn (fun p => ⟨p.1, p.2⟩) ?_ ?_
        · rintro ⟨a, b⟩ h
          obtain ⟨g1, g2, g3⟩ := hU a b h
          exact mem_sigma.mpr ⟨g1, mem_filter.mpr ⟨g2, g3⟩⟩
        · rintro ⟨a, b⟩ - ⟨a', b'⟩ - h
          simpa using h
      refine this.trans ((sum_le_sum hm).trans ?_)
      rw [sum_const, smul_eq_mul]
    rw [← card_image_of_injOn hinj]
    have hmem : ∀ x x' y z z', (x, x', y, z, z') ∈ J3.image (fun p =>
        (p.1.1, p.2.1, p.1.2.1, p.1.2.2, p.2.2.2)) → (x, y, z) ∈ S ∧ (x', y, z') ∈ S ∧
        cls x = cls x' ∧ cls z = cls z' ∧ ¬ Bad k l s x x' y ∧
        ¬ Bad (k / l) (1 / l) (-s) z z' y := by
      intro x x' y z z' h
      obtain ⟨⟨⟨u, v, w⟩, u', v', w'⟩, h, e⟩ := mem_image.mp h
      obtain ⟨hj, hbad⟩ := mem_filter.mp h
      obtain ⟨a1, a2, a3, a4, a5, -⟩ := hJm _ _ hj
      simp only [Prod.mk.injEq] at e
      dsimp only at a3 a4 a5 hbad
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := e
      subst a3
      exact ⟨a1, a2, a4, a5, hbad⟩
    refine hB _ ?_ (hclass _ ?_) (hclass _ ?_)
    · intro x x' y z z' h
      obtain ⟨g1, g2, -, -, g3⟩ := hmem _ _ _ _ _ h
      exact ⟨(hS _ _ _ g1).2.2.2, (hS _ _ _ g2).2.2.2, g3⟩
    · intro a b h
      obtain ⟨⟨x, x', y, z, z'⟩, h, e⟩ := mem_image.mp h
      obtain ⟨g1, g2, g3, -⟩ := hmem _ _ _ _ _ h
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact ⟨(hS _ _ _ g1).1, (hS _ _ _ g2).1, g3⟩
    · intro a b h
      obtain ⟨⟨x, x', y, z, z'⟩, h, e⟩ := mem_image.mp h
      obtain ⟨g1, g2, -, g3, -⟩ := hmem _ _ _ _ _ h
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact ⟨(hS _ _ _ g1).2.2.1, (hS _ _ _ g2).2.2.1, g3⟩
  have hsum : (J.card : ℝ) ≤ J1.card + J2.card + J3.card := by
    exact_mod_cast (card_le_card hcov).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
  linarith

end ErdosPurdySphericalTriangles
