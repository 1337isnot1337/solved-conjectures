import Mathlib.Tactic
import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Analysis.Complex.Angle
import Mathlib.Analysis.InnerProductSpace.PiL2


/-!
# Angle counts: definitions and existence of the limits

The counts of angles in a planar point set, their transfer to `ℂ`, and the
monotonicity of the least proportion in the number of points.
-/

open Filter Finset
open scoped Classical Topology Real

namespace ConwayCroftAngles

/-! ## Statement -/

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- No three distinct points of `P` are collinear. -/
def noThreeCollinear (P : Finset Plane) : Prop :=
  ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, a ≠ b → a ≠ c → b ≠ c →
    ¬ Collinear ℝ ({a, b, c} : Set Plane)

/-- The middle point is the vertex. Swapping the two distinct endpoints counts
the same angle twice in the filtered product. -/
noncomputable def angleCount (P : Finset Plane) (p : ℝ → Prop) : ℕ :=
  ((P.product (P.product P)).filter (fun t =>
    t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
      p (EuclideanGeometry.angle t.1 t.2.1 t.2.2))).card / 2

/-- The minimum count is attained at every size `n ≥ 3`, and its proportion among
all angles tends to `L`. -/
def IsLimitOfMinima (p : ℝ → Prop) (L : ℝ) : Prop :=
  ∃ m : ℕ → ℕ,
    (∀ n : ℕ, 3 ≤ n →
      IsLeast {k : ℕ | ∃ P : Finset Plane,
        P.card = n ∧ noThreeCollinear P ∧ angleCount P p = k} (m n)) ∧
    Tendsto (fun n : ℕ => (m n : ℝ) / (3 * (Nat.choose n 3 : ℝ))) atTop (𝓝 L)

/-! ## The same counts in `ℂ` -/

/-- The cross product of two vectors of the plane. -/
def cr (z w : ℂ) : ℝ := z.re * w.im - z.im * w.re

/-- No three distinct points of `Q` are collinear (cross product form). -/
def NC (Q : Finset ℂ) : Prop :=
  ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, a ≠ b → a ≠ c → b ≠ c → cr (b - a) (c - a) ≠ 0

/-- The angle at `v` with endpoints in `S` satisfies `p`. -/
def HasAt (p : ℝ → Prop) (v : ℂ) (S : Finset ℂ) : Prop :=
  ∃ a ∈ S, ∃ c ∈ S, a ≠ c ∧ p (EuclideanGeometry.angle a v c)

/-- The number of vertices of the triple `T` whose angle satisfies `p`. -/
noncomputable def w (p : ℝ → Prop) (T : Finset ℂ) : ℕ :=
  (T.filter (fun v => HasAt p v (T.erase v))).card

/-- The number of angles of `Q` satisfying `p`. -/
noncomputable def cnt (p : ℝ → Prop) (Q : Finset ℂ) : ℕ :=
  ∑ T ∈ Q.powersetCard 3, w p T

lemma cnt_le (p : ℝ → Prop) (Q : Finset ℂ) : cnt p Q ≤ 3 * Q.card.choose 3 := by
  calc cnt p Q ≤ ∑ _T ∈ Q.powersetCard 3, 3 := by
        refine sum_le_sum fun T hT => ?_
        exact (card_filter_le _ _).trans (mem_powersetCard.1 hT).2.le
    _ = 3 * Q.card.choose 3 := by simp [mul_comm]

lemma cnt_eq_sum_vertex (p : ℝ → Prop) (Q : Finset ℂ) :
    cnt p Q = ∑ v ∈ Q, (((Q.erase v).powersetCard 2).filter (HasAt p v)).card := by
  unfold cnt w
  rw [← card_sigma, ← card_sigma]
  refine card_bij' (fun x _ => ⟨x.2, x.1.erase x.2⟩) (fun y _ => ⟨insert y.1 y.2, y.1⟩)
    ?_ ?_ ?_ ?_
  · rintro ⟨T, v⟩ h
    simp only [mem_sigma, mem_powersetCard, mem_filter] at h ⊢
    obtain ⟨⟨hT, h3⟩, hv, hp⟩ := h
    refine ⟨hT hv, ⟨erase_subset_erase _ hT, ?_⟩, hp⟩
    rw [card_erase_of_mem hv, h3]
  · rintro ⟨v, S⟩ h
    simp only [mem_sigma, mem_powersetCard, mem_filter] at h ⊢
    obtain ⟨hv, ⟨hS, h2⟩, hp⟩ := h
    have hvS : v ∉ S := fun h => (mem_erase.1 (hS h)).1 rfl
    refine ⟨⟨insert_subset hv (hS.trans (erase_subset _ _)), ?_⟩, mem_insert_self _ _, ?_⟩
    · rw [card_insert_of_notMem hvS, h2]
    · rwa [erase_insert hvS]
  · rintro ⟨T, v⟩ h
    simp only [mem_sigma, mem_filter] at h
    simp [insert_erase h.2.1]
  · rintro ⟨v, S⟩ h
    simp only [mem_sigma, mem_powersetCard, mem_filter] at h
    have hvS : v ∉ S := fun hh => (mem_erase.1 (h.2.1.1 hh)).1 rfl
    simp [erase_insert hvS]

/-- The isometry from `ℂ` to the plane. -/
noncomputable def e : ℂ ≃ₗᵢ[ℝ] Plane := Complex.orthonormalBasisOneI.repr

lemma angle_e (a b c : ℂ) :
    EuclideanGeometry.angle (e a) (e b) (e c) = EuclideanGeometry.angle a b c :=
  e.toLinearIsometry.toAffineIsometry.angle_map a b c

lemma cr_eq_zero_iff {z u : ℂ} (hz : z ≠ 0) : cr z u = 0 ↔ ∃ r : ℝ, u = r • z := by
  constructor
  · intro h
    have h1 : u * (starRingEnd ℂ) z = ((u.re * z.re + u.im * z.im : ℝ) : ℂ) := by
      unfold cr at h
      apply Complex.ext
      · simp [Complex.mul_re]
      · simp [Complex.mul_im]
        linarith
    refine ⟨(u.re * z.re + u.im * z.im) / Complex.normSq z, ?_⟩
    have h2 : (Complex.normSq z : ℂ) ≠ 0 := by
      exact_mod_cast (Complex.normSq_pos.2 hz).ne'
    rw [Complex.real_smul, Complex.ofReal_div, ← h1, div_mul_eq_mul_div, eq_div_iff h2,
      ← Complex.mul_conj]
    ring
  · rintro ⟨r, rfl⟩
    simp [cr]
    ring

lemma collinear_iff_cr {a b c : ℂ} (hab : a ≠ b) :
    Collinear ℝ ({a, b, c} : Set ℂ) ↔ cr (b - a) (c - a) = 0 := by
  have hz : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  rw [cr_eq_zero_iff hz]
  constructor
  · intro h
    obtain ⟨v, hv⟩ := (collinear_iff_of_mem (Set.mem_insert a _)).1 h
    obtain ⟨r, hr⟩ := hv b (by simp)
    obtain ⟨s, hs⟩ := hv c (by simp)
    have hr' : b - a = r • v := by rw [hr]; simp
    have hs' : c - a = s • v := by rw [hs]; simp
    have hr0 : r ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at hr'
      exact hz hr'
    refine ⟨s / r, ?_⟩
    rw [hr', hs', smul_smul, div_mul_cancel₀ _ hr0]
  · rintro ⟨r, hr⟩
    refine (collinear_iff_of_mem (Set.mem_insert a _)).2 ⟨b - a, ?_⟩
    intro q hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨r, by rw [← hr]; simp⟩

lemma collinear_linear {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (f : V →ₗ[ℝ] W) {s : Set V} (h : Collinear ℝ s) : Collinear ℝ (f '' s) := by
  obtain ⟨p₀, v, hv⟩ := (collinear_iff_exists_forall_eq_smul_vadd s).1 h
  refine (collinear_iff_exists_forall_eq_smul_vadd _).2 ⟨f p₀, f v, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨r, rfl⟩ := hv q hq
  exact ⟨r, by simp⟩

lemma noThreeCollinear_image (Q : Finset ℂ) : noThreeCollinear (Q.image e) ↔ NC Q := by
  have key : ∀ a b c : ℂ, a ≠ b →
      (Collinear ℝ ({e a, e b, e c} : Set Plane) ↔ cr (b - a) (c - a) = 0) := by
    intro a b c hab
    rw [← collinear_iff_cr hab]
    have h1 : ({e a, e b, e c} : Set Plane) = e.toLinearEquiv.toLinearMap '' {a, b, c} := by
      simp [Set.image_insert_eq]
    have h2 : ({a, b, c} : Set ℂ) = e.symm.toLinearEquiv.toLinearMap '' {e a, e b, e c} := by
      simp [Set.image_insert_eq]
    constructor
    · intro h
      rw [h2]
      exact collinear_linear _ h
    · intro h
      rw [h1]
      exact collinear_linear _ h
  unfold noThreeCollinear NC
  simp only [forall_mem_image, ne_eq, e.injective.eq_iff]
  refine forall₂_congr fun a _ => forall₂_congr fun b _ => forall₂_congr fun c _ => ?_
  refine forall_congr' fun hab => ?_
  rw [key a b c hab]

lemma angleCount_image (Q : Finset ℂ) (p : ℝ → Prop) : angleCount (Q.image e) p = cnt p Q := by
  set F := (Q.product (Q.product Q)).filter (fun t =>
    t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
      p (EuclideanGeometry.angle t.1 t.2.1 t.2.2)) with hF
  have himg : ((Q.image e).product ((Q.image e).product (Q.image e))).filter (fun t =>
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
        p (EuclideanGeometry.angle t.1 t.2.1 t.2.2)) =
      F.image (Prod.map e (Prod.map e e)) := by
    simp only [product_eq_sprod]
    rw [← prodMap_image_product, ← prodMap_image_product, filter_image, hF]
    congr 1
    refine filter_congr fun t _ => ?_
    simp [Prod.map, e.injective.eq_iff, angle_e]
  unfold angleCount
  rw [himg, card_image_of_injective _ (e.injective.prodMap (e.injective.prodMap e.injective)),
    cnt_eq_sum_vertex]
  have h2 : F.card =
      2 * ∑ v ∈ Q, (((Q.erase v).powersetCard 2).filter (HasAt p v)).card := by
    rw [mul_comm, ← card_sigma]
    set G := Q.sigma (fun v => ((Q.erase v).powersetCard 2).filter (HasAt p v)) with hG
    have hmaps : ∀ t ∈ F, (⟨t.2.1, {t.1, t.2.2}⟩ : Σ _ : ℂ, Finset ℂ) ∈ G := by
      rintro ⟨a, v, c⟩ ht
      simp only [hF, product_eq_sprod, mem_filter, mem_product] at ht
      obtain ⟨⟨ha, hv, hc⟩, h1, h2, h3, hp⟩ := ht
      simp only [hG, mem_sigma, mem_filter, mem_powersetCard]
      refine ⟨hv, ⟨?_, card_pair h2⟩, a, by simp, c, by simp, h2, hp⟩
      intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · exact mem_erase.2 ⟨h1, ha⟩
      · rw [mem_singleton] at hx
        subst hx
        exact mem_erase.2 ⟨h3.symm, hc⟩
    rw [card_eq_sum_card_fiberwise hmaps, card_eq_sum_ones G, sum_mul]
    refine sum_congr rfl ?_
    rintro ⟨v, S⟩ hS
    simp only [hG, mem_sigma, mem_filter, mem_powersetCard] at hS
    obtain ⟨hv, ⟨hSQ, hS2⟩, a, ha, c, hc, hac, hp⟩ := hS
    have hS' : S = {a, c} := by
      symm
      apply eq_of_subset_of_card_le
      · exact insert_subset ha (singleton_subset_iff.2 hc)
      · rw [hS2, card_pair hac]
    have hav := mem_erase.1 (hSQ ha)
    have hcv := mem_erase.1 (hSQ hc)
    have : F.filter (fun t => (⟨t.2.1, {t.1, t.2.2}⟩ : Σ _ : ℂ, Finset ℂ) = ⟨v, S⟩) =
        {(a, v, c), (c, v, a)} := by
      ext ⟨x, y, z⟩
      simp only [mem_filter, mem_insert, mem_singleton, Sigma.mk.injEq, heq_eq_eq,
        Prod.mk.injEq]
      constructor
      · rintro ⟨ht, rfl, hxz⟩
        have hxz' : x ≠ z := by
          simp only [hF, mem_filter] at ht
          exact ht.2.2.1
        rw [hS'] at hxz
        have hx : x ∈ ({a, c} : Finset ℂ) := hxz ▸ mem_insert_self _ _
        have hz : z ∈ ({a, c} : Finset ℂ) := hxz ▸ mem_insert_of_mem (mem_singleton_self _)
        simp only [mem_insert, mem_singleton] at hx hz
        rcases hx with rfl | rfl <;> rcases hz with rfl | rfl <;> simp_all
      · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
        · refine ⟨?_, rfl, hS'.symm⟩
          simp only [hF, product_eq_sprod, mem_filter, mem_product]
          exact ⟨⟨hav.2, hv, hcv.2⟩, hav.1, hac, hcv.1.symm, hp⟩
        · refine ⟨?_, rfl, by rw [hS', pair_comm]⟩
          simp only [hF, product_eq_sprod, mem_filter, mem_product]
          refine ⟨⟨hcv.2, hv, hav.2⟩, hcv.1, hac.symm, hav.1.symm, ?_⟩
          rwa [EuclideanGeometry.angle_comm]
    rw [this, card_pair, one_mul]
    simp [Prod.ext_iff, hac]
  omega

lemma values_eq (p : ℝ → Prop) (n : ℕ) :
    {k : ℕ | ∃ P : Finset Plane, P.card = n ∧ noThreeCollinear P ∧ angleCount P p = k} =
      {k : ℕ | ∃ Q : Finset ℂ, Q.card = n ∧ NC Q ∧ cnt p Q = k} := by
  ext k
  constructor
  · rintro ⟨P, h1, h2, h3⟩
    have hP : (P.image e.symm).image e = P := by
      rw [image_image]
      simp [Function.comp_def]
    refine ⟨P.image e.symm, ?_, ?_, ?_⟩
    · rw [card_image_of_injective _ e.symm.injective, h1]
    · rwa [← noThreeCollinear_image, hP]
    · rw [← angleCount_image, hP, h3]
  · rintro ⟨Q, h1, h2, h3⟩
    refine ⟨Q.image e, ?_, (noThreeCollinear_image Q).2 h2, ?_⟩
    · rw [card_image_of_injective _ e.injective, h1]
    · rw [angleCount_image, h3]

/-! ## Elementary facts about triples -/

lemma cr_ne_of_angle {z u : ℂ} (hz : z ≠ 0) (hu : u ≠ 0)
    (h0 : 0 < InnerProductGeometry.angle z u) (h1 : InnerProductGeometry.angle z u < π) :
    cr z u ≠ 0 := by
  intro h
  obtain ⟨r, rfl⟩ := (cr_eq_zero_iff hz).1 h
  have hr : r ≠ 0 := by
    rintro rfl
    simp at hu
  rcases lt_or_gt_of_ne hr with hr | hr
  · rw [InnerProductGeometry.angle_eq_pi_iff.2 ⟨hz, r, hr, rfl⟩] at h1
    exact lt_irrefl _ h1
  · rw [InnerProductGeometry.angle_eq_zero_iff.2 ⟨hz, r, hr, rfl⟩] at h0
    exact lt_irrefl _ h0

lemma angle_def (a v c : ℂ) :
    EuclideanGeometry.angle a v c = InnerProductGeometry.angle (a - v) (c - v) := rfl

lemma angle_sum {a b c : ℂ} (h : b ≠ a) :
    EuclideanGeometry.angle a b c + EuclideanGeometry.angle b c a +
      EuclideanGeometry.angle c a b = π :=
  EuclideanGeometry.angle_add_angle_add_angle_eq_pi c h

lemma hasAt_pair (p : ℝ → Prop) (v a c : ℂ) (h : a ≠ c) :
    HasAt p v {a, c} ↔ p (EuclideanGeometry.angle a v c) := by
  constructor
  · rintro ⟨x, hx, y, hy, hxy, hp⟩
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · exact hp
    · rwa [EuclideanGeometry.angle_comm]
    · exact absurd rfl hxy
  · intro hp
    exact ⟨a, by simp, c, by simp, h, hp⟩

lemma w_triple (p : ℝ → Prop) {a b c : ℂ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    w p {a, b, c} = (if p (EuclideanGeometry.angle b a c) then 1 else 0) +
      (if p (EuclideanGeometry.angle a b c) then 1 else 0) +
      (if p (EuclideanGeometry.angle a c b) then 1 else 0) := by
  have ea : ({a, b, c} : Finset ℂ).erase a = {b, c} := by
    rw [erase_insert (by simp [hab, hac])]
  have eb : ({a, b, c} : Finset ℂ).erase b = {a, c} := by
    rw [insert_comm, erase_insert (by simp [hab.symm, hbc])]
  have ec : ({a, b, c} : Finset ℂ).erase c = {a, b} := by
    rw [show ({a, b, c} : Finset ℂ) = {c, a, b} by
      rw [pair_comm b c, insert_comm], erase_insert (by simp [hac.symm, hbc.symm])]
  unfold w
  rw [card_filter, sum_insert (by simp [hab, hac]), sum_insert (by simp [hbc]),
    sum_singleton, ea, eb, ec]
  simp only [hasAt_pair p a b c hbc, hasAt_pair p b a c hac, hasAt_pair p c a b hab]
  omega

/-! ## Invariance under translation -/

lemma w_image_add (p : ℝ → Prop) (T : Finset ℂ) (v : ℂ) : w p (T.image (· + v)) = w p T := by
  have hinj : Function.Injective (fun x : ℂ => x + v) := add_left_injective v
  unfold w
  rw [filter_image, card_image_of_injective _ hinj]
  congr 1
  refine filter_congr fun x _ => ?_
  have : (T.image (· + v)).erase (x + v) = (T.erase x).image (· + v) :=
    (image_erase hinj _ _).symm
  rw [this]
  unfold HasAt
  simp only [exists_mem_image, ne_eq, add_left_inj, angle_def, add_sub_add_right_eq_sub]

lemma cnt_image_add (p : ℝ → Prop) (Q : Finset ℂ) (v : ℂ) :
    cnt p (Q.image (· + v)) = cnt p Q := by
  have hinj : Function.Injective (fun x : ℂ => x + v) := add_left_injective v
  unfold cnt
  rw [powersetCard_eq_filter, powersetCard_eq_filter, powerset_image, filter_image,
    sum_image (fun x _ y _ h => image_injective hinj h)]
  refine sum_congr ?_ fun T _ => w_image_add p T v
  refine filter_congr fun T _ => ?_
  rw [card_image_of_injective _ hinj]

lemma cr_translate (a b c v : ℂ) :
    cr ((b + v) - (a + v)) ((c + v) - (a + v)) = cr (b - a) (c - a) := by
  rw [add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]

lemma NC_image_add {Q : Finset ℂ} (h : NC Q) (v : ℂ) : NC (Q.image (· + v)) := by
  intro a ha b hb c hc hab hac hbc
  obtain ⟨a, ha', rfl⟩ := mem_image.1 ha
  obtain ⟨b, hb', rfl⟩ := mem_image.1 hb
  obtain ⟨c, hc', rfl⟩ := mem_image.1 hc
  rw [cr_translate]
  exact h a ha' b hb' c hc' (by simpa using hab) (by simpa using hac) (by simpa using hbc)

/-! ## Existence of the limits -/

lemma parabola_NC (l : ℝ) (hl : l ≠ 0) (S : Finset ℝ) :
    NC (S.image (fun x : ℝ => (⟨x, l * x ^ 2⟩ : ℂ))) := by
  intro a ha b hb c hc hab hac hbc
  obtain ⟨x, -, rfl⟩ := mem_image.1 ha
  obtain ⟨y, -, rfl⟩ := mem_image.1 hb
  obtain ⟨z, -, rfl⟩ := mem_image.1 hc
  have h1 : y - x ≠ 0 := sub_ne_zero.2 (by rintro rfl; exact hab rfl)
  have h2 : z - x ≠ 0 := sub_ne_zero.2 (by rintro rfl; exact hac rfl)
  have h3 : z - y ≠ 0 := sub_ne_zero.2 (by rintro rfl; exact hbc rfl)
  have : cr ((⟨y, l * y ^ 2⟩ : ℂ) - ⟨x, l * x ^ 2⟩) (⟨z, l * z ^ 2⟩ - ⟨x, l * x ^ 2⟩)
      = l * ((y - x) * ((z - x) * (z - y))) := by
    simp [cr]
    ring
  rw [this]
  exact mul_ne_zero hl (mul_ne_zero h1 (mul_ne_zero h2 h3))

lemma exists_NC (n : ℕ) : ∃ Q : Finset ℂ, Q.card = n ∧ NC Q := by
  refine ⟨((range n).image (fun i : ℕ => (i : ℝ))).image (fun x : ℝ => (⟨x, 1 * x ^ 2⟩ : ℂ)),
    ?_, parabola_NC 1 one_ne_zero _⟩
  rw [card_image_of_injective, card_image_of_injective, card_range]
  · exact Nat.cast_injective
  · intro x y h
    exact congrArg Complex.re h

/-- The minimum count over `n` points. -/
noncomputable def minCount (p : ℝ → Prop) (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ Q : Finset ℂ, Q.card = n ∧ NC Q ∧ cnt p Q = k}

lemma minCount_isLeast (p : ℝ → Prop) (n : ℕ) :
    IsLeast {k : ℕ | ∃ Q : Finset ℂ, Q.card = n ∧ NC Q ∧ cnt p Q = k} (minCount p n) := by
  obtain ⟨Q, h1, h2⟩ := exists_NC n
  have hne : {k : ℕ | ∃ Q : Finset ℂ, Q.card = n ∧ NC Q ∧ cnt p Q = k}.Nonempty :=
    ⟨_, Q, h1, h2, rfl⟩
  exact ⟨Nat.sInf_mem hne, fun k hk => Nat.sInf_le hk⟩

lemma minCount_le {p : ℝ → Prop} {Q : Finset ℂ} {n : ℕ} (h1 : Q.card = n) (h2 : NC Q) :
    minCount p n ≤ cnt p Q :=
  (minCount_isLeast p n).2 ⟨Q, h1, h2, rfl⟩

/-- Every triple of an `n`-set lies in `C(n-3, l-3)` of its `l`-subsets. -/
lemma sum_cnt_powersetCard (p : ℝ → Prop) (P : Finset ℂ) {l : ℕ} (hl : 3 ≤ l) :
    ∑ Q ∈ P.powersetCard l, cnt p Q = (P.card - 3).choose (l - 3) * cnt p P := by
  have h1 : ∀ Q ∈ P.powersetCard l,
      cnt p Q = ∑ T ∈ P.powersetCard 3, if T ⊆ Q then w p T else 0 := by
    intro Q hQ
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext T
    simp only [mem_powersetCard, mem_filter]
    constructor
    · rintro ⟨h, h3⟩
      exact ⟨⟨h.trans (mem_powersetCard.1 hQ).1, h3⟩, h⟩
    · rintro ⟨⟨_, h3⟩, h⟩
      exact ⟨h, h3⟩
  rw [sum_congr rfl h1, sum_comm]
  unfold cnt
  rw [mul_sum]
  refine sum_congr rfl fun T hT => ?_
  obtain ⟨hTP, hT3⟩ := mem_powersetCard.1 hT
  rw [← sum_filter, sum_const, smul_eq_mul]
  congr 1
  have : ((P \ T).powersetCard (l - 3)).card = (P.card - 3).choose (l - 3) := by
    rw [card_powersetCard, card_sdiff_of_subset hTP, hT3]
  rw [← this]
  refine card_bij' (fun Q _ => Q \ T) (fun R _ => R ∪ T) ?_ ?_ ?_ ?_
  · intro Q hQ
    simp only [mem_filter, mem_powersetCard] at hQ ⊢
    obtain ⟨⟨hQP, hQl⟩, hTQ⟩ := hQ
    exact ⟨sdiff_subset_sdiff hQP (Subset.refl _), by rw [card_sdiff_of_subset hTQ, hQl, hT3]⟩
  · intro R hR
    simp only [mem_filter, mem_powersetCard] at hR ⊢
    obtain ⟨hR, hRl⟩ := hR
    have hd : Disjoint R T := disjoint_of_subset_left hR sdiff_disjoint
    refine ⟨⟨union_subset (hR.trans sdiff_subset) hTP, ?_⟩, subset_union_right⟩
    rw [card_union_of_disjoint hd, hRl, hT3]
    omega
  · intro Q hQ
    simp only [mem_filter] at hQ
    exact sdiff_union_of_subset hQ.2
  · intro R hR
    simp only [mem_powersetCard] at hR
    have hd : Disjoint R T := disjoint_of_subset_left hR.1 sdiff_disjoint
    exact union_sdiff_cancel_right hd

noncomputable def frac (p : ℝ → Prop) (n : ℕ) : ℝ :=
  (minCount p n : ℝ) / (3 * (n.choose 3 : ℝ))

lemma frac_mono_step (p : ℝ → Prop) {l n : ℕ} (hl : 3 ≤ l) (hn : l ≤ n) :
    frac p l ≤ frac p n := by
  obtain ⟨P, hP, hNC, hc⟩ := (minCount_isLeast p n).1
  have h1 : n.choose l * minCount p l ≤ (n - 3).choose (l - 3) * minCount p n := by
    have : ∑ Q ∈ P.powersetCard l, minCount p l ≤ ∑ Q ∈ P.powersetCard l, cnt p Q := by
      refine sum_le_sum fun Q hQ => ?_
      obtain ⟨hQP, hQl⟩ := mem_powersetCard.1 hQ
      refine minCount_le hQl ?_
      intro a ha b hb c hc'
      exact hNC a (hQP ha) b (hQP hb) c (hQP hc')
    rw [sum_cnt_powersetCard p P hl, hP, hc] at this
    simpa [hP] using this
  have h2 : n.choose l * l.choose 3 = n.choose 3 * (n - 3).choose (l - 3) := Nat.choose_mul hl
  have hA : 0 < (n - 3).choose (l - 3) := Nat.choose_pos (by omega)
  have hl3 : 0 < l.choose 3 := Nat.choose_pos hl
  have hn3 : 0 < n.choose 3 := Nat.choose_pos (hl.trans hn)
  have h3 : n.choose 3 * minCount p l ≤ l.choose 3 * minCount p n := by
    refine Nat.le_of_mul_le_mul_left ?_ hA
    calc (n - 3).choose (l - 3) * (n.choose 3 * minCount p l)
        = l.choose 3 * (n.choose l * minCount p l) := by
          rw [← mul_assoc, mul_comm ((n - 3).choose (l - 3)), ← h2]; ring
      _ ≤ l.choose 3 * ((n - 3).choose (l - 3) * minCount p n) := Nat.mul_le_mul_left _ h1
      _ = (n - 3).choose (l - 3) * (l.choose 3 * minCount p n) := by ring
  unfold frac
  have h4 : (n.choose 3 : ℝ) * minCount p l ≤ (l.choose 3 : ℝ) * minCount p n := by
    exact_mod_cast h3
  have h5 : (0 : ℝ) < l.choose 3 := by exact_mod_cast hl3
  have h6 : (0 : ℝ) < n.choose 3 := by exact_mod_cast hn3
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

lemma frac_le_one (p : ℝ → Prop) (n : ℕ) : frac p n ≤ 1 := by
  obtain ⟨P, hP, -, hc⟩ := (minCount_isLeast p n).1
  have h := cnt_le p P
  rw [hc, hP] at h
  unfold frac
  apply div_le_one_of_le₀ _ (by positivity)
  exact_mod_cast h

/-- The limit of the minimum proportion. -/
noncomputable def limFrac (p : ℝ → Prop) : ℝ := ⨆ n : ℕ, frac p (n + 3)

lemma tendsto_frac (p : ℝ → Prop) : Tendsto (frac p) atTop (𝓝 (limFrac p)) := by
  have hmono : Monotone fun n => frac p (n + 3) := fun a b hab =>
    frac_mono_step p (by omega) (by omega)
  have hbdd : BddAbove (Set.range fun n => frac p (n + 3)) :=
    ⟨1, by rintro _ ⟨n, rfl⟩; exact frac_le_one p _⟩
  exact (tendsto_add_atTop_iff_nat 3).1 (tendsto_atTop_ciSup hmono hbdd)

theorem isLimitOfMinima_limFrac (p : ℝ → Prop) : IsLimitOfMinima p (limFrac p) := by
  refine ⟨minCount p, fun n _ => ?_, tendsto_frac p⟩
  rw [values_eq]
  exact minCount_isLeast p n

theorem limit_unique {p : ℝ → Prop} {L : ℝ} (h : IsLimitOfMinima p L) : L = limFrac p := by
  obtain ⟨m, hm, ht⟩ := h
  refine tendsto_nhds_unique ht ((tendsto_frac p).congr' ?_)
  filter_upwards [eventually_ge_atTop 3] with n hn
  have h1 := hm n hn
  rw [values_eq] at h1
  unfold frac
  rw [h1.unique (minCount_isLeast p n)]

/-- The limiting least proportion of angles strictly greater than `α`. -/
noncomputable def F (α : ℝ) : ℝ := limFrac (fun θ => α < θ)

/-- The limiting least proportion of angles strictly less than `α`. -/
noncomputable def G (α : ℝ) : ℝ := limFrac (fun θ => θ < α)

/-! ## Limits of the elementary ratios -/

lemma tendsto_natDiv (a b : ℝ) :
    Tendsto (fun n : ℕ => (n - a : ℝ) / (n - b)) atTop (𝓝 1) := by
  have h : ∀ c : ℝ, Tendsto (fun n : ℕ => c / (n : ℝ)) atTop (𝓝 0) := fun c =>
    tendsto_const_div_atTop_nhds_zero_nat c
  have h1 : Tendsto (fun n : ℕ => (1 - a / (n : ℝ)) / (1 - b / (n : ℝ))) atTop
      (𝓝 ((1 - 0) / (1 - 0))) :=
    ((h a).const_sub 1).div ((h b).const_sub 1) (by norm_num)
  rw [sub_zero, div_one] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have : (n : ℝ) ≠ 0 := by positivity
  rw [one_sub_div this, one_sub_div this, div_div_div_cancel_right₀ this]

lemma tendsto_of_frac_le {p : ℝ → Prop} {g : ℕ → ℝ} {L : ℝ} {q : ℕ} (hq : 0 < q)
    (hg : Tendsto g atTop (𝓝 L)) (h : ∀ᶠ m in atTop, frac p (q * m) ≤ g m) : limFrac p ≤ L := by
  have h1 : Tendsto (fun m => frac p (q * m)) atTop (𝓝 (limFrac p)) :=
    (tendsto_frac p).comp (tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_left m hq) tendsto_id)
  exact le_of_tendsto_of_tendsto h1 hg h

lemma choose_three_cast (m : ℕ) :
    (m.choose 3 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) / 6 := by
  rw [Nat.cast_choose_eq_descPochhammer_div]
  simp [descPochhammer_succ_right, Nat.factorial]

end ConwayCroftAngles
