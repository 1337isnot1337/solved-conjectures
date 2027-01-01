import Conjectures.ErdosPurdySphericalTriangles.Curves
import Conjectures.ErdosPurdySphericalTriangles.DetConst
import Conjectures.ErdosPurdySphericalTriangles.ListBound
import Conjectures.ErdosPurdySphericalTriangles.Recursion

/-!
# The incidence bound from a partition step

Property 1 of Section 7 is derived from the list bound (6), a finiteness statement for lines of
rank one and a finiteness statement for isolated preimages. With the partition step of Section 7.1
as a further hypothesis, the recursion of Section 7.2 gives the incidence bound.
-/

namespace ErdosPurdySphericalTriangles

open Finset

/-- A choice of an orthonormal frame at every site of the unit sphere. -/
def FrameField (φ : Site → Fin 2 → Site) : Prop := ∀ y, OnSphere y → IsFrame y (φ y 0) (φ y 1)

theorem exists_frameField : ∃ φ, FrameField φ := by
  classical
  refine ⟨fun y => if h : OnSphere y then (exists_frame h).choose else fun _ => 0, fun y h => ?_⟩
  simp only [dite_eq_left h]
  exact (exists_frame h).choose_spec

/-- The relative matrix of Section 3 in the frames of `φ`. -/
noncomputable def relField (φ : Site → Fin 2 → Site) (k l s : ℝ) (a b y : Site) :
    Matrix (Fin 2) (Fin 2) ℝ := relAt k l s a b (φ a) (φ b) (φ y) y

/-- The finiteness assertion in the proof of (6). The good inputs whose relative matrix lies on
one affine line with a direction of rank one are bounded in number. -/
def LineStatement : Prop :=
  ∃ m : ℕ, ∀ k l, Shape k l → ∀ s : ℝ, (s = 1 ∨ s = -1) → ∀ φ, FrameField φ → ∀ a b,
    ∀ A N : Matrix (Fin 2) (Fin 2) ℝ, N ≠ 0 → N.det = 0 →
      AtMost m {y | (∃ z, Strict k l s a y z) ∧ (∃ w, Strict k l s b y w) ∧ ¬ Bad k l s a b y ∧
        ∃ t : ℝ, relField φ k l s a b y = A + t • N}

/-- The isolated-preimage assertion of Section 3. For prescribed outputs the number of full-rank
preimages of `Φ(a, b, y, v) = (G_a y, G_b y, G_a v, G_b v)` is bounded. -/
def PreimageStatement : Prop :=
  ∃ m : ℕ, ∀ k l, Shape k l → ∀ s : ℝ, (s = 1 ∨ s = -1) → ∀ φ, FrameField φ →
    ∀ z z' w w' : Site, AtMost m {q : Site × Site × Site × Site |
      Strict k l s q.1 q.2.2.1 z ∧ Strict k l s q.2.1 q.2.2.1 z' ∧
      Strict k l s q.1 q.2.2.2 w ∧ Strict k l s q.2.1 q.2.2.2 w' ∧
      (relField φ k l s q.1 q.2.1 q.2.2.1 - relField φ k l s q.1 q.2.1 q.2.2.2).det ≠ 0}

/-- A selection of incidences of points `(z, z')` with patches `(x, x')`, each of them good in both
directions. -/
def GoodSet (k l s : ℝ) (I : Finset ((Site × Site) × (Site × Site))) : Prop :=
  ∀ p ∈ I, ∃ y, Strict k l s p.2.1 y p.1.1 ∧ Strict k l s p.2.2 y p.1.2 ∧
    ¬ Bad k l s p.2.1 p.2.2 y ∧ ¬ Bad (k / l) (1 / l) (-s) p.1.1 p.1.2 y

open Classical in
/-- The partition step of Sections 6 and 7.1. The cell constant does not depend on the degree
`D`, and the constant of the boundary bound (8) may depend on it. -/
def PartitionStatement : Prop :=
  ∃ c : ℝ, 1 ≤ c ∧ ∀ D : ℕ, 1 ≤ D → ∃ K : ℝ, 0 ≤ K ∧ ∀ k l, Shape k l → ∀ s : ℝ,
    (s = 1 ∨ s = -1) → ∀ I, GoodSet k l s I → PartitionStep c K D I

open Classical in
/-- Property 1 of Section 7. -/
theorem weak_bound (hL : LineStatement) (hP : PreimageStatement) :
    ∃ c1 : ℝ, 0 ≤ c1 ∧ ∀ k l, Shape k l → ∀ s : ℝ, (s = 1 ∨ s = -1) → ∀ I, GoodSet k l s I →
      (I.card : ℝ) ≤ c1 * (ptCard I * √(paCard I) + paCard I) := by
  obtain ⟨r, hL⟩ := hL
  obtain ⟨K, hP⟩ := hP
  obtain ⟨φ, hφ⟩ := exists_frameField
  refine ⟨r + √(r * K), by positivity, fun k l hs s hsign I hI => ?_⟩
  have hsq : s ^ 2 = 1 := by rcases hsign with rfl | rfl <;> norm_num
  choose! Y hY using hI
  let S : Site × Site → Finset ((Site × Site) × (Site × Site)) := fun q => I.filter fun p => p.2 = q
  let L : (Site × Site) × (Site × Site) → Matrix (Fin 2) (Fin 2) ℝ :=
    fun p => relField φ k l s p.2.1 p.2.2 (Y p)
  let G : Site × Site → Finset (((Site × Site) × (Site × Site)) × ((Site × Site) × (Site × Site))) :=
    fun q => (S q ×ˢ S q).filter fun e => (L e.1 - L e.2).det ≠ 0
  -- the shared input determines the entry on a patch
  have hinj : ∀ p ∈ I, ∀ p' ∈ I, p.2 = p'.2 → Y p = Y p' → p = p' := by
    intro p hp p' hp' h2 hy
    obtain ⟨a1, a2, -, -⟩ := hY p hp
    obtain ⟨b1, b2, -, -⟩ := hY p' hp'
    rw [← h2, ← hy] at b1 b2
    exact Prod.ext (Prod.ext (a1.unique_z b1) (a2.unique_z b2)) h2
  have hq : ∀ q ∈ I.image Prod.snd, (S q).card ^ 2 ≤ r * ((S q).card + (G q).card) := by
    intro q hq
    obtain ⟨p0, hp0, rfl⟩ := mem_image.mp hq
    obtain ⟨h1, h2, -, -⟩ := hY p0 hp0
    have o1 := (hφ _ h1.1.hx).orient_sq h1.1.hx
    have o2 := (hφ _ h2.1.hx).orient_sq h2.1.hx
    refine (list_bound L (S p0.2)
      (δ := det3 p0.2.2 (φ p0.2.2 0) (φ p0.2.2 1) * det3 p0.2.1 (φ p0.2.1 0) (φ p0.2.1 1))
      ?_ ?_ r ?_).2
    · refine mul_ne_zero ?_ ?_ <;> intro h0
      · rw [h0] at o2; norm_num at o2
      · rw [h0] at o1; norm_num at o1
    · intro p hp
      obtain ⟨hp, he⟩ := mem_filter.mp hp
      obtain ⟨a1, a2, -, -⟩ := hY p hp
      simp only [L, relField, ← he]
      exact relAt_det hs.k_pos hs.l_pos hsq a1 a2 (hφ _ a1.1.hx) (hφ _ a2.1.hx) (hφ _ a1.1.hy)
    · intro A N hN hN0
      have hb := hL k l hs s hsign φ hφ p0.2.1 p0.2.2 A N hN hN0
      rw [← card_image_of_injOn (f := Y)]
      · refine hb.card_le _ fun y hy => ?_
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hy
        obtain ⟨hp, t, ht⟩ := mem_filter.mp hp
        obtain ⟨hp, he⟩ := mem_filter.mp hp
        obtain ⟨a1, a2, a3, -⟩ := hY p hp
        rw [he] at a1 a2 a3
        refine ⟨⟨_, a1⟩, ⟨_, a2⟩, a3, t, ?_⟩
        rw [← ht]; simp only [L, he]
      · intro p hp p' hp' h
        obtain ⟨hp, he⟩ := mem_filter.mp (mem_filter.mp hp).1
        obtain ⟨hp', he'⟩ := mem_filter.mp (mem_filter.mp hp').1
        exact hinj p hp p' hp' (he.trans he'.symm) h
  -- full-rank pairs over all patches
  have hg : ∑ q ∈ I.image Prod.snd, (G q).card ≤ K * ptCard I ^ 2 := by
    rw [← card_sigma]
    let f : (_ : Site × Site) × (((Site × Site) × (Site × Site)) × ((Site × Site) × (Site × Site))) →
      (Site × Site) × (Site × Site) := fun e => (e.2.1.1, e.2.2.1)
    have hm : ∀ e ∈ (I.image Prod.snd).sigma G, f e ∈ I.image Prod.fst ×ˢ I.image Prod.fst := by
      rintro ⟨q, e⟩ h
      have h1 := mem_product.mp (mem_filter.mp (mem_sigma.mp h).2).1
      exact mem_product.mpr ⟨mem_image.mpr ⟨_, (mem_filter.mp h1.1).1, rfl⟩,
        mem_image.mpr ⟨_, (mem_filter.mp h1.2).1, rfl⟩⟩
    refine (card_le_mul_card_image_of_maps_to hm K ?_).trans_eq ?_
    · rintro ⟨⟨z, z'⟩, ⟨w, w'⟩⟩ -
      rw [← card_image_of_injOn (f := fun e => (e.1.1, e.1.2, Y e.2.1, Y e.2.2))]
      · refine (hP k l hs s hsign φ hφ z z' w w').card_le _ fun u hu => ?_
        obtain ⟨⟨q, e, e'⟩, he, rfl⟩ := mem_image.mp hu
        obtain ⟨he, hf⟩ := mem_filter.mp he
        obtain ⟨he, hdet⟩ := mem_filter.mp (mem_sigma.mp he).2
        obtain ⟨m1, m2⟩ := mem_product.mp he
        obtain ⟨m1, e1⟩ := mem_filter.mp m1
        obtain ⟨m2, e2⟩ := mem_filter.mp m2
        obtain ⟨a1, a2, -, -⟩ := hY _ m1
        obtain ⟨b1, b2, -, -⟩ := hY _ m2
        simp only [f, Prod.mk.injEq] at hf
        dsimp only at e1 e2 m1 m2 a1 a2 b1 b2 hdet
        rw [e1] at a1 a2
        rw [e2] at b1 b2
        rw [hf.1] at a1 a2
        rw [hf.2] at b1 b2
        refine ⟨a1, a2, b1, b2, ?_⟩
        simpa only [L, e1, e2] using hdet
      · rintro ⟨q, e, e'⟩ he ⟨q1, d, d'⟩ hd h
        have he := mem_product.mp (mem_filter.mp (mem_sigma.mp (mem_filter.mp he).1).2).1
        have hd := mem_product.mp (mem_filter.mp (mem_sigma.mp (mem_filter.mp hd).1).2).1
        simp only [Prod.mk.injEq] at h
        obtain ⟨h1, h2, h3, h4⟩ := h
        obtain rfl : q = q1 := Prod.ext h1 h2
        obtain ⟨m1, e1⟩ := mem_filter.mp he.1
        obtain ⟨m2, e2⟩ := mem_filter.mp he.2
        obtain ⟨m3, e3⟩ := mem_filter.mp hd.1
        obtain ⟨m4, e4⟩ := mem_filter.mp hd.2
        obtain rfl : e = d := hinj _ m1 _ m3 (e1.trans e3.symm) h3
        obtain rfl : e' = d' := hinj _ m2 _ m4 (e2.trans e4.symm) h4
        rfl
    · rw [card_product, ptCard, pow_two]
  have hcard : I.card = ∑ q ∈ I.image Prod.snd, (S q).card :=
    card_eq_sum_card_fiberwise fun p hp => mem_image_of_mem _ hp
  have hcs : I.card ^ 2 ≤ paCard I * (r * (I.card + K * ptCard I ^ 2)) := by
    calc I.card ^ 2 = (∑ q ∈ I.image Prod.snd, (S q).card) ^ 2 := by rw [← hcard]
      _ ≤ (I.image Prod.snd).card * ∑ q ∈ I.image Prod.snd, (S q).card ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ ≤ (I.image Prod.snd).card * ∑ q ∈ I.image Prod.snd, r * ((S q).card + (G q).card) :=
          Nat.mul_le_mul_left _ (sum_le_sum hq)
      _ = paCard I * (r * (I.card + ∑ q ∈ I.image Prod.snd, (G q).card)) := by
          rw [← mul_sum, sum_add_distrib, ← hcard, paCard]
      _ ≤ _ := by gcongr
  have hcsR : (I.card : ℝ) ^ 2 ≤ paCard I * (r * (I.card + K * ptCard I ^ 2)) := by
    exact_mod_cast hcs
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = I.card := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = ptCard I := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = paCard I := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := hT ▸ Nat.cast_nonneg _
  have hm0 : 0 ≤ m := hm ▸ Nat.cast_nonneg _
  have hn0 : 0 ≤ n := hn ▸ Nat.cast_nonneg _
  rw [← hT, ← hm, ← hn] at hcsR
  rw [← hT, ← hm, ← hn]
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hb : T ≤ r * n + √(r * K) * (m * √n) := by
    have e : (√(r * K) * (m * √n)) ^ 2 = r * K * (m ^ 2 * n) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hn0]
    have h0 : 0 ≤ √(r * K) * (m * √n) := by positivity
    have h1 : 0 ≤ r * n := by positivity
    by_contra hc
    push Not at hc
    nlinarith
  have h1 : 0 ≤ r * (m * √n) := by positivity
  have h2 : 0 ≤ √(r * K) * n := by positivity
  nlinarith

/-- The incidence bound of Section 7 from its three remaining inputs. -/
theorem goodIncidence_of_pieces (hL : LineStatement) (hP : PreimageStatement)
    (hS : PartitionStatement) : GoodIncidenceStatement := by
  classical
  intro δ hδ
  obtain ⟨c1, hc1, hw⟩ := weak_bound hL hP
  obtain ⟨c, hc, hS⟩ := hS
  choose! K hK hS using hS
  obtain ⟨C, hC, h⟩ := recursion_bound hc hc1 hδ (fun D => max (K D) 0) fun D => le_max_right _ _
  refine ⟨C, hC, fun k l hs s hsign E hE N hN h1 h2 => ?_⟩
  let g : Site × Site × Site × Site × Site → (Site × Site) × (Site × Site) :=
    fun t => ((t.2.2.2.1, t.2.2.2.2), (t.1, t.2.1))
  have hinj : Set.InjOn g E := by
    rintro ⟨x, x', y, z, z'⟩ h ⟨u, u', v, w, w'⟩ h' he
    simp only [g, Prod.mk.injEq] at he
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := he
    have := (hE _ _ _ _ _ h).1.unique_y hs.k_pos (hE _ _ _ _ _ h').1
    rw [this]
  have hgood : GoodSet k l s (E.image g) := by
    intro p hp
    obtain ⟨⟨x, x', y, z, z'⟩, h, rfl⟩ := mem_image.mp hp
    exact ⟨y, hE _ _ _ _ _ h⟩
  have e1 : ptCard (E.image g) = (E.image fun t => (t.2.2.2.1, t.2.2.2.2)).card := by
    rw [ptCard, image_image]; rfl
  have e2 : paCard (E.image g) = (E.image fun t => (t.1, t.2.1)).card := by
    rw [paCard, image_image]; rfl
  have := h (GoodSet k l s) (fun I I' hI hG p hp => hG p (hI hp)) (hw k l hs s hsign)
    (fun D hD I hI => by
      have h := hS D hD k l hs s hsign I hI
      rw [max_eq_left (hK D hD)]
      convert h) (E.image g) hgood N hN (by rw [e1]; exact h2) (by rw [e2]; exact h1)
  rwa [card_image_of_injOn hinj] at this

end ErdosPurdySphericalTriangles
