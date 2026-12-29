import Conjectures.CameronBiplaneExtremal.Orbits
import Mathlib.Data.Sym.Card

/-!
# The sets `Φ(w)`: Lemmas 2, 3 and 5

`Coords K F` fixes `ω ∈ F \ K` with `F = K ⊕ ω K` and the two coordinate maps. `fan C H w` is the
set `Φ(w) = {[w / (ω + b)] : b ∈ K}` of the written proof.
-/

namespace CameronBiplaneExtremal

open Finset

variable {K F : Type} [Field K] [Field F] [Algebra K F]

variable (K F) in
/-- An element `ω` with `F = K ⊕ ω K`, with the coordinate maps `p₀` and `p₁`. -/
structure Coords where
  /-- the element `ω` -/
  ω : F
  /-- the coordinate of `1` -/
  p₀ : F →ₗ[K] K
  /-- the coordinate of `ω` -/
  p₁ : F →ₗ[K] K
  dec : ∀ z, z = algebraMap K F (p₀ z) + algebraMap K F (p₁ z) * ω
  uniq : ∀ a b : K, algebraMap K F a + algebraMap K F b * ω = 0 → a = 0 ∧ b = 0

namespace Coords

variable (C : Coords K F)

lemma coord (a b : K) : C.p₀ (algebraMap K F a + algebraMap K F b * C.ω) = a ∧
    C.p₁ (algebraMap K F a + algebraMap K F b * C.ω) = b := by
  set z := algebraMap K F a + algebraMap K F b * C.ω
  have h := C.dec z
  have := C.uniq (a - C.p₀ z) (b - C.p₁ z) (by
    rw [map_sub, map_sub]
    linear_combination h)
  exact ⟨(sub_eq_zero.1 this.1).symm, (sub_eq_zero.1 this.2).symm⟩

lemma p₁_ω_add (b : K) : C.p₁ (C.ω + algebraMap K F b) = 1 := by
  have := (C.coord b 1).2
  rwa [map_one, one_mul, add_comm] at this

lemma ω_add_ne_zero (b : K) : C.ω + algebraMap K F b ≠ 0 := fun h => by
  have := C.p₁_ω_add b
  rw [h, map_zero] at this
  exact zero_ne_one this

lemma p₁_mul (k : K) (z : F) : C.p₁ (algebraMap K F k * z) = k * C.p₁ z := by
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]

lemma ext {y z : F} (h0 : C.p₀ y = C.p₀ z) (h1 : C.p₁ y = C.p₁ z) : y = z := by
  rw [C.dec y, C.dec z, h0, h1]

lemma p₁_eq_zero {z : F} (h : C.p₁ z = 0) : z = algebraMap K F (C.p₀ z) := by
  have := C.dec z
  rwa [h, map_zero, zero_mul, add_zero] at this

/-- For `z ∉ K` there is one `b'` for which `z (ω + b')` has the form `ω + b`. -/
def sol (z : F) : K := (1 - C.p₁ (z * C.ω)) / C.p₁ z

lemma p₁_mul_add (z : F) (b : K) :
    C.p₁ (z * (C.ω + algebraMap K F b)) = C.p₁ (z * C.ω) + b * C.p₁ z := by
  rw [mul_add, map_add, mul_comm z (algebraMap K F b), C.p₁_mul]

lemma eq_sol {z : F} (hz : ∀ k : K, z ≠ algebraMap K F k) {b b' : K}
    (h : C.ω + algebraMap K F b = z * (C.ω + algebraMap K F b')) : b' = C.sol z := by
  have h1 : C.p₁ z ≠ 0 := fun h => hz _ (C.p₁_eq_zero h)
  have := congrArg C.p₁ h
  rw [C.p₁_ω_add, C.p₁_mul_add] at this
  rw [sol, eq_div_iff h1]
  linear_combination -this

lemma sol_spec {z : F} (hz : ∀ k : K, z ≠ algebraMap K F k) :
    ∃ b : K, C.ω + algebraMap K F b = z * (C.ω + algebraMap K F (C.sol z)) := by
  have h1 : C.p₁ z ≠ 0 := fun h => hz _ (C.p₁_eq_zero h)
  refine ⟨C.p₀ (z * (C.ω + algebraMap K F (C.sol z))), ?_⟩
  have h2 : C.p₁ (z * (C.ω + algebraMap K F (C.sol z))) = 1 := by
    rw [C.p₁_mul_add, sol, div_mul_cancel₀ _ h1]; ring
  conv_rhs => rw [C.dec (z * (C.ω + algebraMap K F (C.sol z)))]
  rw [h2, map_one, one_mul, add_comm]

include C in
/-- Two vectors of `F` that are independent over `K` span `F`. -/
lemma span_pair {x y : F} (hx : x ≠ 0) (hxy : ∀ k : K, y ≠ algebraMap K F k * x) (z : F) :
    ∃ s t : K, z = algebraMap K F s * x + algebraMap K F t * y := by
  have hd : C.p₀ x * C.p₁ y - C.p₁ x * C.p₀ y ≠ 0 := by
    intro h
    by_cases h0 : C.p₀ x = 0
    · have h1 : C.p₁ x ≠ 0 := fun h1 => hx (by rw [C.dec x, h0, h1]; simp)
      refine hxy (C.p₁ y / C.p₁ x) ?_
      rw [← Algebra.smul_def]
      refine C.ext ?_ ?_
      · rw [map_smul, smul_eq_mul, h0, mul_zero]
        rw [h0, zero_mul, zero_sub, neg_eq_zero] at h
        exact (mul_eq_zero.1 h).resolve_left h1
      · rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ h1]
    · refine hxy (C.p₀ y / C.p₀ x) ?_
      rw [← Algebra.smul_def]
      refine C.ext ?_ ?_
      · rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ h0]
      · rw [map_smul, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff h0]
        linear_combination h
  set d := C.p₀ x * C.p₁ y - C.p₁ x * C.p₀ y with hdd
  refine ⟨(C.p₀ z * C.p₁ y - C.p₁ z * C.p₀ y) / d, (C.p₀ x * C.p₁ z - C.p₁ x * C.p₀ z) / d, ?_⟩
  rw [← Algebra.smul_def, ← Algebra.smul_def]
  refine C.ext ?_ ?_
  · rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, div_mul_eq_mul_div,
      div_mul_eq_mul_div, ← add_div, eq_div_iff hd, hdd]
    ring
  · rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, div_mul_eq_mul_div,
      div_mul_eq_mul_div, ← add_div, eq_div_iff hd, hdd]
    ring

end Coords

variable (C : Coords K F) {H : Subgroup Kˣ} [Fintype H] [DecidableEq F] [Fintype K]

variable (H) in
/-- The set `Φ(w) = {[w / (ω + b)] : b ∈ K}`. -/
def fan (w : F × F) : Finset (Finset (F × F)) :=
  univ.image fun b : K => orb H ((C.ω + algebraMap K F b)⁻¹ • w)

variable {C}

lemma orb_mem_fan {x w : F × F} : orb H x ∈ fan C H w ↔
    ∃ (h : H) (b : K), w = ((C.ω + algebraMap K F b) * el F h) • x := by
  simp only [fan, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨b, e⟩
    obtain ⟨h, hh⟩ := orb_eq_iff.1 e.symm
    exact ⟨h, b, by rw [mul_smul, ← hh, smul_smul, mul_inv_cancel₀ (C.ω_add_ne_zero b), one_smul]⟩
  · rintro ⟨h, b, rfl⟩
    refine ⟨b, ?_⟩
    rw [smul_smul, inv_mul_cancel_left₀ (C.ω_add_ne_zero b), ← smul_vec, orb_smul]

lemma exists_of_mem_fan {p : Finset (F × F)} {w : F × F} (h : p ∈ fan C H w) :
    ∃ x, orb H x = p := by
  obtain ⟨b, _, hb⟩ := mem_image.1 h
  exact ⟨_, hb⟩

lemma fan_smul (h : H) (w : F × F) : fan C H (el F h • w) = fan C H w := by
  refine image_congr fun b _ => ?_
  rw [smul_comm, ← smul_vec, orb_smul]

lemma fan_rep (w : F × F) : fan C H (rep (orb H w)) = fan C H w := by
  obtain ⟨h, hh⟩ := rep_orb (H := H) w
  rw [hh, fan_smul]

lemma fan_cl {w : F × F} {p : Finset (F × F)} (hp : p ∈ fan C H w) : cl p = slope w := by
  obtain ⟨b, _, rfl⟩ := mem_image.1 hp
  rw [cl_orb, slope_smul (inv_ne_zero (C.ω_add_ne_zero b))]

lemma fan_subset [Fintype F] {w : F × F} (hw : w ≠ 0) : fan C H w ⊆ points H := by
  intro p hp
  obtain ⟨b, _, rfl⟩ := mem_image.1 hp
  exact orb_mem_points (smul_ne_zero (inv_ne_zero (C.ω_add_ne_zero b)) hw)

lemma card_fan {w : F × F} (hw : w ≠ 0) : (fan C H w).card = Fintype.card K := by
  rw [fan, card_image_of_injective _ _, card_univ]
  intro b b' e
  obtain ⟨h, hh⟩ := orb_eq_iff.1 e
  rw [smul_smul] at hh
  have h1 := el_smul_left_cancel hw hh
  have h2 : C.ω + algebraMap K F b = el F h * (C.ω + algebraMap K F b') := by
    have a1 := C.ω_add_ne_zero b
    have a2 := C.ω_add_ne_zero b'
    field_simp at h1
    linear_combination h1
  have h3 := congrArg C.p₁ h2
  rw [el, C.p₁_mul, C.p₁_ω_add, C.p₁_ω_add, mul_one] at h3
  rw [el, ← h3, map_one, one_mul] at h2
  exact (algebraMap K F).injective (add_left_cancel h2)

omit [DecidableEq F] [Fintype K] [Fintype H] in
lemma el_mul_notMem {c : F} (hc : ∀ k : K, c ≠ algebraMap K F k) (h : H) :
    ∀ k : K, el F h * c ≠ algebraMap K F k := by
  intro k hk
  refine hc (((h : Kˣ) : K)⁻¹ * k) ?_
  rw [map_mul, ← hk, map_inv₀, ← el, inv_mul_cancel_left₀ (el_ne_zero h)]

/-- **Lemma 2 (i).** A pair of type 2 lies in `Φ(w)` for exactly `|H|` points `[w]`. -/
theorem lemma2_count [Fintype F] {x : F × F} (hx : x ≠ 0) {c : F}
    (hc : ∀ k : K, c ≠ algebraMap K F k) :
    ((points H).filter fun p => orb H x ∈ fan C H (rep p) ∧ orb H (c • x) ∈ fan C H (rep p)).card
      = Fintype.card H := by
  choose b hb using fun h : H => C.sol_spec (el_mul_notMem hc h)
  rw [← card_univ]
  symm
  refine card_bij (fun h _ => orb H ((C.ω + algebraMap K F (b h)) • x)) ?_ ?_ ?_
  · intro h _
    rw [mem_filter, fan_rep, orb_mem_fan, orb_mem_fan]
    refine ⟨orb_mem_points (smul_ne_zero (C.ω_add_ne_zero _) hx), ⟨1, b h, by rw [el_one, mul_one]⟩,
      h, C.sol (el F h * c), ?_⟩
    rw [hb, smul_smul]; congr 1; ring
  · intro h _ g _ e
    obtain ⟨k, hk⟩ := orb_eq_iff.1 e
    rw [smul_smul] at hk
    have h1 := el_smul_left_cancel hx hk
    have h2 := congrArg C.p₁ h1
    rw [el, C.p₁_mul, C.p₁_ω_add, C.p₁_ω_add, mul_one] at h2
    rw [el, ← h2, map_one, one_mul, hb, hb] at h1
    have hc0 : c ≠ 0 := by simpa using hc 0
    have h3 : el F g * (C.ω + algebraMap K F (C.sol (el F g * c)))
        = el F h * (C.ω + algebraMap K F (C.sol (el F h * c))) :=
      mul_right_cancel₀ hc0 (by linear_combination h1)
    have h4 := congrArg C.p₁ h3
    rw [el, el, C.p₁_mul, C.p₁_mul, C.p₁_ω_add, C.p₁_ω_add, mul_one, mul_one] at h4
    exact (Subtype.ext (Units.ext h4)).symm
  · intro p hp
    rw [mem_filter] at hp
    obtain ⟨hp, h1, h2⟩ := hp
    obtain ⟨w, hw, rfl⟩ := mem_points.1 hp
    rw [fan_rep, orb_mem_fan] at h1 h2
    obtain ⟨g₁, b₁, h1⟩ := h1
    obtain ⟨g₂, b₂, h2⟩ := h2
    refine ⟨g₁⁻¹ * g₂, mem_univ _, ?_⟩
    have h3 : (C.ω + algebraMap K F b₁) * el F g₁ = (C.ω + algebraMap K F b₂) * el F g₂ * c :=
      el_smul_left_cancel hx (by rw [← h1, h2, smul_smul])
    have h4 : C.ω + algebraMap K F b₁
        = el F (g₁⁻¹ * g₂) * c * (C.ω + algebraMap K F b₂) := by
      rw [el_mul, el_inv]
      have := el_ne_zero (F := F) g₁
      field_simp
      linear_combination h3
    have h5 := C.eq_sol (el_mul_notMem hc _) h4
    rw [hb, ← h5, ← h4]
    exact orb_eq_iff.2 ⟨g₁, by rw [h1, smul_smul, mul_comm]⟩

/-- **Lemma 2 (ii).** A pair of type 3 lies in no `Φ(w)`. -/
theorem lemma2_ray {x y w : F × F} (hx : x ≠ 0) {k : K}
    (hy : y = algebraMap K F k • x) (h1 : orb H x ∈ fan C H w) (h2 : orb H y ∈ fan C H w) :
    orb H x = orb H y := by
  subst hy
  rw [orb_mem_fan] at h1 h2
  obtain ⟨g₁, b₁, h1⟩ := h1
  obtain ⟨g₂, b₂, h2⟩ := h2
  have h3 : (C.ω + algebraMap K F b₁) * el F g₁
      = (C.ω + algebraMap K F b₂) * el F g₂ * algebraMap K F k :=
    el_smul_left_cancel hx (by rw [← h1, h2, smul_smul])
  have h4 : algebraMap K F ((g₁ : Kˣ) : K) * (C.ω + algebraMap K F b₁)
      = algebraMap K F (((g₂ : Kˣ) : K) * k) * (C.ω + algebraMap K F b₂) := by
    rw [map_mul]; simp only [el] at h3; linear_combination h3
  have h5 := congrArg C.p₁ h4
  rw [C.p₁_mul, C.p₁_mul, C.p₁_ω_add, C.p₁_ω_add, mul_one, mul_one] at h5
  refine orb_eq_iff.2 ⟨g₂⁻¹ * g₁, ?_⟩
  congr 1
  rw [el_mul, el_inv, el, el, h5, map_mul]
  have : algebraMap K F ((g₂ : Kˣ) : K) ≠ 0 := el_ne_zero (F := F) g₂
  field_simp

/-- **Lemma 2 (iii)**, first part. -/
theorem lemma2_inter {w w' : F × F} (hw : w ≠ 0) (hw' : w' ≠ 0) (h : orb H w ≠ orb H w') :
    (fan C H w ∩ fan C H w').card ≤ Fintype.card H ∧
      ((∃ k : K, w' = algebraMap K F k • w) → fan C H w ∩ fan C H w' = ∅) := by
  have key : ∀ p ∈ fan C H w ∩ fan C H w', ∃ e : F, w' = e • w ∧ ∃ (g : H) (b b' : K),
      p = orb H ((C.ω + algebraMap K F b)⁻¹ • w) ∧
        C.ω + algebraMap K F b' = el F g * e * (C.ω + algebraMap K F b) := by
    intro p hp
    rw [mem_inter] at hp
    obtain ⟨x, rfl⟩ := exists_of_mem_fan hp.1
    obtain ⟨g₁, b₁, h1⟩ := orb_mem_fan.1 hp.1
    obtain ⟨g₂, b₂, h2⟩ := orb_mem_fan.1 hp.2
    have hx : x ≠ 0 := by rintro rfl; exact hw (by rw [h1, smul_zero])
    obtain ⟨e, he⟩ := (slope_eq_iff_smul hw hw').1 ((fan_cl hp.1).symm.trans (fan_cl hp.2))
    refine ⟨e, he, g₂⁻¹ * g₁, b₁, b₂, ?_, ?_⟩
    · rw [h1, smul_smul, inv_mul_cancel_left₀ (C.ω_add_ne_zero _), ← smul_vec, orb_smul]
    · have h3 : (C.ω + algebraMap K F b₂) * el F g₂ = e * ((C.ω + algebraMap K F b₁) * el F g₁) :=
        el_smul_left_cancel hx (by rw [← h2, he, h1, smul_smul])
      rw [el_mul, el_inv]
      have := el_ne_zero (F := F) g₂
      field_simp
      linear_combination h3
  have hK : (∃ k : K, w' = algebraMap K F k • w) → fan C H w ∩ fan C H w' = ∅ := by
    rintro ⟨k, hk⟩
    rw [eq_empty_iff_forall_notMem]
    intro p hp
    obtain ⟨e, he, g, b, b', _, h1⟩ := key p hp
    have h2 : e = algebraMap K F k := el_smul_left_cancel hw (by rw [← he, hk])
    rw [h2, el, ← map_mul] at h1
    have h3 := congrArg C.p₁ h1
    rw [C.p₁_mul, C.p₁_ω_add, C.p₁_ω_add, mul_one] at h3
    refine h (orb_eq_iff.2 ⟨g⁻¹, ?_⟩)
    rw [hk, el_inv]
    congr 1
    refine eq_inv_of_mul_eq_one_right ?_
    rw [el, ← map_mul, ← h3, map_one]
  refine ⟨?_, hK⟩
  by_cases hc : ∃ k : K, w' = algebraMap K F k • w
  · rw [hK hc]; simp
  · push Not at hc
    by_cases hne : (fan C H w ∩ fan C H w').Nonempty
    · obtain ⟨p, hp⟩ := hne
      obtain ⟨e, he, -⟩ := key p hp
      have hek : ∀ k : K, e ≠ algebraMap K F k := fun k hk => hc k (by rw [he, hk])
      have hsub : fan C H w ∩ fan C H w' ⊆ univ.image fun g : H =>
          orb H ((C.ω + algebraMap K F (C.sol (el F g * e)))⁻¹ • w) := by
        intro p hp
        obtain ⟨e', he', g, b, b', hpb, h1⟩ := key p hp
        have : e' = e := el_smul_left_cancel hw (by rw [← he', he])
        subst this
        refine mem_image.2 ⟨g, mem_univ _, ?_⟩
        rw [hpb, C.eq_sol (el_mul_notMem hek g) h1]
      exact (card_le_card hsub).trans (card_image_le.trans_eq card_univ)
    · rw [not_nonempty_iff_eq_empty.1 hne]; simp

/-- **Lemma 3**, for an indexed set `S` of vectors: if for every `K`-linear functional `f` at most
`m` of the vectors `v i` have a multiple `h • v i`, `h ∈ H`, on the affine subspace `f = 1`, then
the union of the sets `Φ(v i)` meets every block `B_a` in at most `m` points. -/
theorem lemma3 [DecidableEq K] [Fintype F] {ι : Type*} (S : Finset ι) (v : ι → F × F) {m : ℕ}
    (hS : ∀ f : F × F →ₗ[K] K, (S.filter fun i => ∃ h : H, f (h • v i) = 1).card ≤ m)
    (a : F × F) : ((S.biUnion fun i => fan C H (v i)) ∩ blockB H a).card ≤ m := by
  let f : F × F →ₗ[K] K := C.p₁ ∘ₗ
    ((LinearMap.mulLeft K a.1).comp (LinearMap.fst K F F)
      + (LinearMap.mulLeft K a.2).comp (LinearMap.snd K F F))
  have hf : ∀ x, f x = C.p₁ (dot a x) := fun x => rfl
  have hsub : (S.biUnion fun i => fan C H (v i)) ∩ blockB H a
      ⊆ (S.filter fun i => ∃ h : H, f (h • v i) = 1).biUnion fun i =>
        fan C H (v i) ∩ blockB H a := by
    intro p hp
    obtain ⟨h1, h2⟩ := mem_inter.1 hp
    obtain ⟨i, hi, hpi⟩ := mem_biUnion.1 h1
    refine mem_biUnion.2 ⟨i, mem_filter.2 ⟨hi, ?_⟩, mem_inter.2 ⟨hpi, h2⟩⟩
    obtain ⟨x, rfl⟩ := exists_of_mem_fan hpi
    obtain ⟨g, b, h3⟩ := orb_mem_fan.1 hpi
    obtain ⟨g', h4⟩ := orb_mem_blockB.1 h2
    refine ⟨(g * g')⁻¹, ?_⟩
    rw [hf, smul_vec, h3, smul_smul, dot_smul, h4, el_inv, el_mul]
    rw [← C.p₁_ω_add b]
    congr 1
    have := el_ne_zero (F := F) g
    have := el_ne_zero (F := F) g'
    field_simp
  refine (card_le_card hsub).trans ((card_biUnion_le_card_mul _ _ 1 fun i _ => ?_).trans
    (by rw [mul_one]; exact hS f))
  rw [card_le_one]
  intro p hp p' hp'
  rw [mem_inter] at hp hp'
  obtain ⟨x, rfl⟩ := exists_of_mem_fan hp.1
  obtain ⟨x', rfl⟩ := exists_of_mem_fan hp'.1
  exact lemma1_class (by rw [← cl_orb (H := H), ← cl_orb (H := H) x', fan_cl hp.1, fan_cl hp'.1])
    hp.2 hp'.2

include C in
omit [DecidableEq F] in
/-- **Lemma 5**, in the plane `F` over `K`: `D` indexes at most `k` different one-dimensional
`K`-subspaces of `F`, spanned by `e i`, and `|H|³ k² < 2 (r - 1)`. Then there are nonzero multiples
`y i = t i • e i` such that every affine line that misses `0` (the set `f = 1` for a functional `f`)
contains at most two of the points `h • y i`. -/
theorem lemma5 [DecidableEq K] {ι : Type} [DecidableEq ι] (D : Finset ι) (e : ι → F)
    (he : ∀ i ∈ D, e i ≠ 0)
    (hind : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → ∀ k : K, e j ≠ algebraMap K F k * e i)
    (hcard : Fintype.card H ^ 3 * D.card ^ 2 < 2 * (Fintype.card K - 1)) :
    ∃ t : ι → Kˣ, ∀ f : F →ₗ[K] K,
      (D.filter fun i => ∃ h : H,
        f (algebraMap K F (t i : K) * e i) = ((h : Kˣ) : K)).card ≤ 2 := by
  classical
  suffices h : ∀ D' ⊆ D, ∃ t : ι → Kˣ, ∀ f : F →ₗ[K] K,
      (D'.filter fun i => ∃ h : H,
        f (algebraMap K F (t i : K) * e i) = ((h : Kˣ) : K)).card ≤ 2 from
    h D Subset.rfl
  intro D'
  induction D' using Finset.induction_on with
  | empty => intro _; exact ⟨1, by simp⟩
  | insert i₀ D' hi₀ ih =>
    intro hD
    obtain ⟨t, ht⟩ := ih ((subset_insert _ _).trans hD)
    have hi₀D : i₀ ∈ D := hD (mem_insert_self _ _)
    have hD' : D' ⊆ D := (subset_insert _ _).trans hD
    -- coordinates of `e i₀` with respect to two treated vectors
    have hco : ∀ p : ι × ι, ∃ s : K × K, p.1 ∈ D' → p.2 ∈ D' → p.1 ≠ p.2 →
        e i₀ = algebraMap K F s.1 * (algebraMap K F (t p.1 : K) * e p.1)
          + algebraMap K F s.2 * (algebraMap K F (t p.2 : K) * e p.2) := by
      rintro ⟨i, j⟩
      by_cases h : i ∈ D' ∧ j ∈ D' ∧ i ≠ j
      · obtain ⟨hi, hj, hij⟩ := h
        obtain ⟨α, β, h⟩ := C.span_pair (he i (hD' hi)) (hind i (hD' hi) j (hD' hj) hij) (e i₀)
        refine ⟨(α / t i, β / t j), fun _ _ _ => ?_⟩
        have h1 : algebraMap K F (t i : K) ≠ 0 := by simp
        have h2 : algebraMap K F (t j : K) ≠ 0 := by simp
        rw [h, map_div₀, map_div₀]
        field_simp
      · exact ⟨0, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h⟩
    choose s hs using hco
    -- one ordered pair for every two-element set of treated vectors
    let bad : Finset K := ((D'.offDiag.image Sym2.mk.uncurry).image Quot.out
        ×ˢ (univ : Finset (H × H × H))).image fun z =>
      ((z.2.1 : Kˣ) : K) / ((s z.1).1 * ((z.2.2.1 : Kˣ) : K) + (s z.1).2 * ((z.2.2.2 : Kˣ) : K))
    have hbad : bad.card < (univ.image fun u : Kˣ => (u : K)).card := by
      rw [card_image_of_injective _ Units.val_injective, card_univ, Fintype.card_units]
      have h1 : bad.card ≤ D'.card.choose 2 * Fintype.card H ^ 3 := by
        refine card_image_le.trans ?_
        rw [card_product, card_univ, Fintype.card_prod, Fintype.card_prod, pow_succ', sq]
        refine Nat.mul_le_mul_right _ (card_image_le.trans_eq ?_)
        exact Sym2.card_image_offDiag _
      have h2 : 2 * D'.card.choose 2 ≤ D.card ^ 2 := by
        rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd, sq]
        exact Nat.mul_le_mul (card_le_card hD') ((Nat.sub_le _ _).trans (card_le_card hD'))
      refine lt_of_mul_lt_mul_left (a := 2) (lt_of_le_of_lt ?_ hcard) (by norm_num)
      calc 2 * bad.card ≤ 2 * (D'.card.choose 2 * Fintype.card H ^ 3) := by gcongr
        _ = Fintype.card H ^ 3 * (2 * D'.card.choose 2) := by ring
        _ ≤ _ := by gcongr
    obtain ⟨u', hu', hub⟩ := exists_mem_notMem_of_card_lt_card hbad
    obtain ⟨u, _, rfl⟩ := mem_image.1 hu'
    refine ⟨Function.update t i₀ u, fun f => ?_⟩
    have hupd : ∀ i ∈ D', Function.update t i₀ u i = t i := fun i hi =>
      Function.update_of_ne (ne_of_mem_of_not_mem hi hi₀) _ _
    have hfilt : (D'.filter fun i => ∃ h : H,
        f (algebraMap K F (Function.update t i₀ u i : K) * e i) = ((h : Kˣ) : K))
        = D'.filter fun i => ∃ h : H, f (algebraMap K F (t i : K) * e i) = ((h : Kˣ) : K) :=
      filter_congr fun i hi => by rw [hupd i hi]
    rw [filter_insert, hfilt]
    split_ifs with h₀
    · obtain ⟨h₀, hh₀⟩ := h₀
      rw [Function.update_self] at hh₀
      by_contra! h3
      have h4 : 1 < (D'.filter fun i => ∃ h : H,
          f (algebraMap K F (t i : K) * e i) = ((h : Kˣ) : K)).card := by
        have := card_insert_le i₀ (D'.filter fun i => ∃ h : H,
          f (algebraMap K F (t i : K) * e i) = ((h : Kˣ) : K))
        omega
      obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.1 h4
      obtain ⟨a, ha, b, hb, hab, hout⟩ : ∃ a ∈ D'.filter fun i => ∃ h : H,
          f (algebraMap K F (t i : K) * e i) = ((h : Kˣ) : K), ∃ b ∈ D'.filter fun i => ∃ h : H,
          f (algebraMap K F (t i : K) * e i) = ((h : Kˣ) : K), a ≠ b ∧
          (Quot.out s(i, j) : ι × ι) = (a, b) := by
        have h5 : Sym2.mk.uncurry (Quot.out s(i, j) : ι × ι) = s(i, j) := Quot.out_eq _
        rcases h6 : (Quot.out s(i, j) : ι × ι) with ⟨a, b⟩
        rw [h6] at h5
        rcases Sym2.eq_iff.1 h5 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨a, hi, b, hj, hij, rfl⟩
        · exact ⟨a, hj, b, hi, hij.symm, rfl⟩
      have hmem : (a, b) ∈ (D'.offDiag.image Sym2.mk.uncurry).image Quot.out :=
        mem_image.2 ⟨s(i, j), mem_image.2 ⟨(i, j), mem_offDiag.2
          ⟨(mem_filter.1 hi).1, (mem_filter.1 hj).1, hij⟩, rfl⟩, hout⟩
      obtain ⟨ha, g, hg⟩ := mem_filter.1 ha
      obtain ⟨hb, g', hg'⟩ := mem_filter.1 hb
      refine hub (mem_image.2 ⟨((a, b), (h₀, g, g')),
        mem_product.2 ⟨hmem, mem_univ _⟩, ?_⟩)
      have h5 := congrArg f (hs (a, b) ha hb hab)
      simp only [← Algebra.smul_def, map_add, map_smul, smul_eq_mul] at h5 hg hg' hh₀ ⊢
      rw [hg, hg'] at h5
      rw [← h5, ← hh₀]
      have h6 : f (e i₀) ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hh₀
        exact (h₀ : Kˣ).ne_zero hh₀.symm
      field_simp
    · exact ht f

end CameronBiplaneExtremal
