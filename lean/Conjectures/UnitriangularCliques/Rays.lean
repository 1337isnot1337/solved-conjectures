import Conjectures.UnitriangularCliques.Hyperbola
import Conjectures.UnitriangularCliques.Ovoid

/-!
# Two good sections cannot share a ray

Let `I` be a pairwise nonorthogonal set of vectors, and let `p ∈ I`. If the sections of `I` by the
polar planes of `z` and `z + κ p` are both close to conics, then two points of `I` on matched lines
of the two planes are orthogonal, which is impossible.
-/

namespace UnitriangularCliques

open Finset

universe u

variable {F : Type u} [Field F]

/-! ### Symplectic frames -/

/-- A symplectic basis `z, x, p, y`. -/
structure Frame (z x p y : Fin 4 → F) : Prop where
  zx : symp z x = 1
  zp : symp z p = 0
  zy : symp z y = 0
  px : symp p x = 0
  py : symp p y = 1
  xy : symp x y = 0

theorem exists_frame {z p : Fin 4 → F} (hp : p ≠ 0) (hz : ∀ c : F, z ≠ c • p)
    (hzp : symp z p = 0) : ∃ x y, Frame z x p y := by
  have key : ∀ a b : Fin 4 → F, b ≠ 0 → (∀ c : F, a ≠ c • b) → ∃ x, symp a x = 1 ∧ symp b x = 0 := by
    intro a b hb hab
    obtain ⟨u, hu⟩ := exists_symp_ne_zero hb
    let c := symp a u / symp b u
    obtain ⟨v, hv⟩ := exists_symp_ne_zero (x := a + (-c) • b) (by
      intro h; apply hab c
      rw [neg_smul, ← sub_eq_add_neg, sub_eq_zero] at h; exact h)
    let v' := v - (symp b v / symp b u) • u
    have h1 : symp b v' = 0 := by
      simp only [v', symp_sub_right, symp_smul_right]; field_simp; ring
    have h2 : symp a v' ≠ 0 := by
      have h3 : symp a v' = symp (a + (-c) • b) v := by
        simp only [v', c, symp_sub_right, symp_smul_right, symp_add_left, symp_smul_left]
        field_simp; ring
      rw [h3]; exact hv
    exact ⟨(symp a v')⁻¹ • v', by rw [symp_smul_right, inv_mul_cancel₀ h2],
      by rw [symp_smul_right, h1, mul_zero]⟩
  have hz0 : z ≠ 0 := by
    intro h; exact hz 0 (by rw [h, zero_smul])
  obtain ⟨x, hx, hx'⟩ := key z p hp hz
  obtain ⟨y, hy, hy'⟩ := key p z hz0 (by
    intro c hc
    have hc0 : c ≠ 0 := by rintro rfl; exact hp (by rw [hc, zero_smul])
    exact hz c⁻¹ (by rw [hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]))
  refine ⟨x + (-symp x y) • p, y, ⟨?_, hzp, hy', ?_, hy, ?_⟩⟩
  · rw [symp_add_right, symp_smul_right, hx, hzp, mul_zero, add_zero]
  · rw [symp_add_right, symp_smul_right, hx', symp_self, mul_zero, add_zero]
  · rw [symp_add_left, symp_smul_left, hy, mul_one, add_neg_cancel]

theorem Frame.expand {z x p y : Fin 4 → F} (h : Frame z x p y) (v : Fin 4 → F) :
    v = symp v x • z + symp v y • p + symp z v • x + symp p v • y := by
  let T : (Fin 4 → F) →ₗ[F] (Fin 4 → F) :=
    { toFun := fun a => a 3 • z + a 1 • p + a 0 • x + a 2 • y
      map_add' := fun a b => by simp only [Pi.add_apply, add_smul]; abel
      map_smul' := fun c a => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, smul_add] }
  have hT : ∀ a, T a = a 3 • z + a 1 • p + a 0 • x + a 2 • y := fun _ => rfl
  have e1 : symp x z = -1 := by rw [symp_neg_swap, h.zx]
  have e2 : symp p z = 0 := by rw [symp_neg_swap, h.zp, neg_zero]
  have e3 : symp y z = 0 := by rw [symp_neg_swap, h.zy, neg_zero]
  have e4 : symp x p = 0 := by rw [symp_neg_swap, h.px, neg_zero]
  have e5 : symp y p = -1 := by rw [symp_neg_swap, h.py]
  have e6 : symp y x = 0 := by rw [symp_neg_swap, h.xy, neg_zero]
  have h1 : ∀ a, symp (T a) x = a 3 ∧ symp (T a) y = a 1 ∧ symp z (T a) = a 0 ∧
      symp p (T a) = a 2 := by
    intro a
    simp only [hT, symp_add_left, symp_add_right, symp_smul_left, symp_smul_right, symp_self, h.zx,
      h.zp, h.zy, h.px, h.py, h.xy, e2, e6]
    simp
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    obtain ⟨h2, h3, h4, h5⟩ := h1 a
    have hz : ∀ b : Fin 4 → F, symp 0 b = 0 ∧ symp b 0 = 0 := fun b => by simp [symp]
    rw [ha] at h2 h3 h4 h5
    ext i
    fin_cases i
    · exact h4.symm.trans (hz _).2
    · exact h3.symm.trans (hz _).1
    · exact h5.symm.trans (hz _).2
    · exact h2.symm.trans (hz _).1
  obtain ⟨a, rfl⟩ := LinearMap.injective_iff_surjective.1 hinj v
  obtain ⟨h2, h3, h4, h5⟩ := h1 a
  rw [h2, h3, h4, h5, hT]

/-! ### The section by a polar plane in coordinates -/

/-- The points of `I` in the polar plane of `z` which lie on a line of that plane with two further
points of `I`. -/
def NonSimple (I : Finset (Fin 4 → F)) (z v : Fin 4 → F) : Prop :=
  v ∈ I ∧ symp z v = 0 ∧ ∃ a ∈ I, ∃ b ∈ I, a ≠ v ∧ b ≠ v ∧ a ≠ b ∧ symp z a = 0 ∧ symp z b = 0 ∧
    b ∈ Submodule.span F {v, a}

/-- The affine coordinates in the polar plane of `z`. -/
def coord (x p y v : Fin 4 → F) : F × F := (symp v x / symp p v, symp v y / symp p v)

section Coord

variable {I : Finset (Fin 4 → F)} {z x p y : Fin 4 → F}

theorem Frame.eq_smul (h : Frame z x p y) {v : Fin 4 → F} (hv : symp z v = 0)
    (hpv : symp p v ≠ 0) :
    v = symp p v • ((coord x p y v).1 • z + (coord x p y v).2 • p + y) := by
  conv_lhs => rw [h.expand v, hv, zero_smul, add_zero]
  simp only [coord, smul_add, smul_smul]
  rw [mul_div_cancel₀ _ hpv, mul_div_cancel₀ _ hpv]

theorem mem_span_of_affine {n : F × F → Fin 4 → F} (hn : ∀ a, n a = a.1 • z + a.2 • p + y)
    {v v' v'' : Fin 4 → F} {d d' d'' l : F} {a a' a'' : F × F} (hv : v = d • n a) (hd : d ≠ 0)
    (hv' : v' = d' • n a') (hd' : d' ≠ 0) (hv'' : v'' = d'' • n a'')
    (h1 : a''.1 = a.1 + l * (a'.1 - a.1)) (h2 : a''.2 = a.2 + l * (a'.2 - a.2)) :
    v'' ∈ Submodule.span F {v, v'} := by
  rw [Submodule.mem_span_pair]
  refine ⟨d'' * (1 - l) * d⁻¹, d'' * l * d'⁻¹, ?_⟩
  rw [hv, hv', hv'', smul_smul, smul_smul, mul_assoc, mul_assoc _ d'⁻¹, inv_mul_cancel₀ hd,
    inv_mul_cancel₀ hd', hn, hn, hn, h1, h2]
  module

variable (hI : (I : Set (Fin 4 → F)).Pairwise fun a b => symp a b ≠ 0) (hp : p ∈ I)

include hI hp in
theorem symp_p_ne_zero {v : Fin 4 → F} (hv : v ∈ I) (h : v ≠ p) : symp p v ≠ 0 :=
  hI hp hv h.symm

include hI hp in
theorem coord_snd_inj (h : Frame z x p y) {v v' : Fin 4 → F} (hv : v ∈ I) (hv' : v' ∈ I)
    (hvp : v ≠ p) (hvp' : v' ≠ p) (hz : symp z v = 0) (hz' : symp z v' = 0)
    (e : (coord x p y v).2 = (coord x p y v').2) : v = v' := by
  by_contra hne
  apply hI hv hv' hne
  have e2 : symp p z = 0 := by rw [symp_neg_swap, h.zp, neg_zero]
  have e3 : symp y z = 0 := by rw [symp_neg_swap, h.zy, neg_zero]
  have e5 : symp y p = -1 := by rw [symp_neg_swap, h.py]
  rw [h.eq_smul hz (symp_p_ne_zero hI hp hv hvp), h.eq_smul hz' (symp_p_ne_zero hI hp hv' hvp')]
  simp only [symp_add_left, symp_add_right, symp_smul_left, symp_smul_right, symp_self, h.zp, h.zy,
    h.py, e2, e3, e5]
  rw [e]; ring

include hI hp in
theorem coord_fst_inj (h : Frame z x p y) (hps : ¬ NonSimple I z p) {v v' : Fin 4 → F}
    (hv : v ∈ I) (hv' : v' ∈ I) (hvp : v ≠ p) (hvp' : v' ≠ p) (hz : symp z v = 0)
    (hz' : symp z v' = 0) (e : (coord x p y v).1 = (coord x p y v').1) : v = v' := by
  by_contra hne
  apply hps
  refine ⟨hp, h.zp, v, hv, v', hv', hvp, hvp', hne, hz, hz', ?_⟩
  have h1 := symp_p_ne_zero hI hp hv hvp
  rw [Submodule.mem_span_pair]
  refine ⟨symp p v' * ((coord x p y v').2 - (coord x p y v).2), symp p v' * (symp p v)⁻¹, ?_⟩
  conv_rhs => rw [h.eq_smul hz' (symp_p_ne_zero hI hp hv' hvp')]
  have e1 : (symp p v)⁻¹ • v = (coord x p y v).1 • z + (coord x p y v).2 • p + y := by
    refine (congrArg ((symp p v)⁻¹ • ·) (h.eq_smul hz h1)).trans ?_
    rw [smul_smul, inv_mul_cancel₀ h1, one_smul]
  rw [mul_smul, mul_smul, e1, e]
  module

/-- The section without the point `p`. -/
noncomputable def sect [DecidableEq F] (I : Finset (Fin 4 → F)) (z p : Fin 4 → F) :
    Finset (Fin 4 → F) := (I.filter fun v => symp z v = 0).erase p

theorem mem_sect [DecidableEq F] {v : Fin 4 → F} :
    v ∈ sect I z p ↔ v ≠ p ∧ v ∈ I ∧ symp z v = 0 := by
  rw [sect, mem_erase, mem_filter]

include hI hp in
theorem simple_coord [DecidableEq F] (h : Frame z x p y) (hps : ¬ NonSimple I z p)
    {v : Fin 4 → F} (hv : v ∈ sect I z p) (hvs : ¬ NonSimple I z v) :
    Simple ((sect I z p).image (coord x p y)) (coord x p y v) := by
  obtain ⟨hvp, hvI, hvz⟩ := mem_sect.1 hv
  intro a ha b hb hav hbv hab
  obtain ⟨s, hs, rfl⟩ := mem_image.1 ha
  obtain ⟨s', hs', rfl⟩ := mem_image.1 hb
  obtain ⟨hsp, hsI, hsz⟩ := mem_sect.1 hs
  obtain ⟨hsp', hsI', hsz'⟩ := mem_sect.1 hs'
  by_contra hne
  apply hvs
  have hsv : s ≠ v := fun e => hav (by rw [e])
  have hsv' : s' ≠ v := fun e => hbv (by rw [e])
  refine ⟨hvI, hvz, s, hsI, s', hsI', hsv, hsv', fun e => hne (by rw [e]), hsz, hsz', ?_⟩
  have h1 : (coord x p y v).1 - (coord x p y s).1 ≠ 0 := sub_ne_zero.2 fun e =>
    hsv (coord_fst_inj hI hp h hps hsI hvI hsp hvp hsz hvz e.symm)
  have h2 : (coord x p y v).1 - (coord x p y s').1 ≠ 0 := sub_ne_zero.2 fun e =>
    hsv' (coord_fst_inj hI hp h hps hsI' hvI hsp' hvp hsz' hvz e.symm)
  refine mem_span_of_affine (z := z) (p := p) (y := y)
    (n := fun a => a.1 • z + a.2 • p + y) (fun _ => rfl)
    (l := ((coord x p y v).1 - (coord x p y s').1) / ((coord x p y v).1 - (coord x p y s).1))
    (h.eq_smul hvz (symp_p_ne_zero hI hp hvI hvp)) (symp_p_ne_zero hI hp hvI hvp)
    (h.eq_smul hsz (symp_p_ne_zero hI hp hsI hsp)) (symp_p_ne_zero hI hp hsI hsp)
    (h.eq_smul hsz' (symp_p_ne_zero hI hp hsI' hsp')) ?_ ?_
  · field_simp; ring
  · rw [slp, slp, div_eq_div_iff h1 h2] at hab
    field_simp
    linear_combination hab

end Coord

/-! ### Sections close to a conic -/

section Good

variable [Fintype F]

open Classical in
/-- The section of `I` by the polar plane of `z` is large and has few points on trisecants. -/
def Good (I : Finset (Fin 4 → F)) (z : Fin 4 → F) : Prop :=
  ∃ t : ℕ, (I.filter fun v => symp z v = 0).card + t = Fintype.card F + 1 ∧
    (4 * t) ^ 8 ≤ Fintype.card F ∧
    100 * (I.filter fun v => NonSimple I z v).card ≤ Fintype.card F

theorem numeric_cube {q t : ℕ} (ht : (4 * t) ^ 8 ≤ q) : 17 * (t : ℝ) ^ 3 ≤ √q := by
  refine Real.le_sqrt_of_sq_le ?_
  rcases Nat.eq_zero_or_pos t with rfl | h
  · simp
  · have h1 : (17 * t ^ 3) ^ 2 ≤ (4 * t) ^ 8 := by
      calc (17 * t ^ 3) ^ 2 = 289 * t ^ 6 := by ring
        _ ≤ 65536 * t ^ 8 := Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_right h (by norm_num))
        _ = _ := by ring
    exact_mod_cast h1.trans ht

/-- Coordinates of a good section: almost all points lie on a hyperbola. -/
theorem exists_section_hyperbola : ∃ Q : ℕ, ∀ (F : Type u) [Field F] [Fintype F] [DecidableEq F],
    (2 : F) ≠ 0 → Q ≤ Fintype.card F → ∀ (I : Finset (Fin 4 → F)) (z x p y : Fin 4 → F),
    (I : Set (Fin 4 → F)).Pairwise (fun a b => symp a b ≠ 0) → p ∈ I → Frame z x p y →
    Good I z → ¬ NonSimple I z p →
    ∃ (x₀ y₀ N : F) (A : Finset (F × F)), N ≠ 0 ∧ (∀ b ∈ A, (b.1 - x₀) * (b.2 - y₀) = N) ∧
      (∀ b ∈ A, ∃ v ∈ sect I z p, coord x p y v = b) ∧
      (Fintype.card F : ℝ) - Fintype.card F / 100 - √(Fintype.card F) ≤ A.card := by
  classical
  obtain ⟨Q, hQ⟩ := exists_hyperbola.{u}
  refine ⟨max Q 100, fun F _ _ _ h2 hq I z x p y hI hp h hz hps => ?_⟩
  obtain ⟨t, ht, htq, hns⟩ := hz
  replace ht : (I.filter fun v => symp z v = 0).card + t = Fintype.card F + 1 := by convert ht
  have hq100 := (le_max_right _ _).trans hq
  have hpz : p ∈ I.filter fun v => symp z v = 0 := mem_filter.2 ⟨hp, h.zp⟩
  have hmem : ∀ v ∈ (sect I z p : Set (Fin 4 → F)), v ≠ p ∧ v ∈ I ∧ symp z v = 0 := fun v hv =>
    mem_sect.1 (mem_coe.1 hv)
  let S := (sect I z p).image (coord x p y)
  let A := ((sect I z p).filter fun v => ¬ NonSimple I z v).image (coord x p y)
  have hinj : Set.InjOn (coord x p y) (sect I z p : Set (Fin 4 → F)) := by
    intro a ha b hb e
    obtain ⟨h1, h3, h4⟩ := hmem a ha
    obtain ⟨h5, h6, h7⟩ := hmem b hb
    exact coord_snd_inj hI hp h h3 h6 h1 h5 h4 h7 (congrArg Prod.snd e)
  have hSc : S.card + t = Fintype.card F := by
    have h1 : 0 < (I.filter fun v => symp z v = 0).card := card_pos.2 ⟨p, hpz⟩
    rw [card_image_of_injOn hinj, sect, card_erase_of_mem hpz]
    omega
  have hAc : S.card ≤ A.card + (I.filter fun v => NonSimple I z v).card := by
    rw [card_image_of_injOn hinj, card_image_of_injOn (hinj.mono (coe_subset.2 (filter_subset _ _))),
      ← card_filter_add_card_filter_not (s := sect I z p) (fun v => ¬ NonSimple I z v)]
    refine Nat.add_le_add_left (card_le_card fun v hv => ?_) _
    obtain ⟨h1, h3⟩ := mem_filter.1 hv
    exact mem_filter.2 ⟨(mem_sect.1 h1).2.1, not_not.1 h3⟩
  have hnum := numeric_cube htq
  have hscR : (S.card : ℝ) + t = Fintype.card F := by exact_mod_cast hSc
  have hAcR : (S.card : ℝ) ≤ A.card + (I.filter fun v => NonSimple I z v).card := by
    exact_mod_cast hAc
  have hnsR : 100 * ((I.filter fun v => NonSimple I z v).card : ℝ) ≤ Fintype.card F := by
    exact_mod_cast hns
  have ht3 : (t : ℝ) ≤ t ^ 3 := by exact_mod_cast Nat.le_self_pow (by norm_num) t
  have hqR : (100 : ℝ) ≤ Fintype.card F := by exact_mod_cast hq100
  have hsq : √(Fintype.card F : ℝ) * √(Fintype.card F) = Fintype.card F :=
    Real.mul_self_sqrt (Nat.cast_nonneg _)
  have h10 : (10 : ℝ) ≤ √(Fintype.card F) := by
    rw [show (10 : ℝ) = √(10 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num; exact hq100)
  obtain ⟨x₀, y₀, N, A', hN, hA', hcard, hyp⟩ := hQ F h2 ((le_max_left _ _).trans hq) S A t
    (by
      intro a ha b hb e
      obtain ⟨v, hv, rfl⟩ := mem_image.1 (mem_coe.1 ha)
      obtain ⟨v', hv', rfl⟩ := mem_image.1 (mem_coe.1 hb)
      obtain ⟨h1, h3, h4⟩ := mem_sect.1 hv
      obtain ⟨h5, h6, h7⟩ := mem_sect.1 hv'
      rw [coord_fst_inj hI hp h hps h3 h6 h1 h5 h4 h7 e])
    (by
      intro a ha b hb e
      obtain ⟨v, hv, rfl⟩ := mem_image.1 (mem_coe.1 ha)
      obtain ⟨v', hv', rfl⟩ := mem_image.1 (mem_coe.1 hb)
      obtain ⟨h1, h3, h4⟩ := mem_sect.1 hv
      obtain ⟨h5, h6, h7⟩ := mem_sect.1 hv'
      rw [coord_snd_inj hI hp h h3 h6 h1 h5 h4 h7 e])
    hSc (image_subset_image (filter_subset _ _))
    (by
      intro b hb
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hb
      obtain ⟨hv, hv'⟩ := mem_filter.1 hv
      exact simple_coord hI hp h hps hv hv') htq (by
      have : 3 * (Fintype.card F : ℝ) ≤ 4 * A.card := by nlinarith
      exact_mod_cast this)
  refine ⟨x₀, y₀, N, A', hN, hyp, fun b hb => ?_, ?_⟩
  · obtain ⟨v, hv, rfl⟩ := mem_image.1 (hA' hb)
    exact ⟨v, (mem_filter.1 hv).1, rfl⟩
  · have hcR : (A.card : ℝ) ≤ A'.card + 16 * (t : ℝ) ^ 3 := by exact_mod_cast hcard
    linarith

omit [Fintype F] in
/-- A pencil of parallel lines and a hyperbola. -/
theorem exists_point_on_line (h2 : (2 : F) ≠ 0) {κ N x₀ y₀ θ : F} (hκ : κ ≠ 0) (hN : N ≠ 0)
    (h : IsSquare ((θ - (y₀ - κ * x₀)) ^ 2 + 4 * κ * N)) :
    ∃ b : F × F, (b.1 - x₀) * (b.2 - y₀) = N ∧ b.2 - κ * b.1 = θ ∧ b.1 ≠ x₀ := by
  obtain ⟨r, hr⟩ := h
  have h1 : (((-(θ - (y₀ - κ * x₀)) + r) / (2 * κ) + x₀) - x₀) *
      ((κ * ((-(θ - (y₀ - κ * x₀)) + r) / (2 * κ) + x₀) + θ) - y₀) = N := by
    field_simp
    refine mul_left_cancel₀ h2 ?_
    linear_combination -2 * hr
  refine ⟨((-(θ - (y₀ - κ * x₀)) + r) / (2 * κ) + x₀,
    κ * ((-(θ - (y₀ - κ * x₀)) + r) / (2 * κ) + x₀) + θ), h1, by ring, ?_⟩
  intro h3
  change _ + x₀ = x₀ at h3
  rw [h3, sub_self, zero_mul] at h1
  exact hN h1.symm

/-- Few lines of a parallel pencil which are secants of a hyperbola miss a large subset of it. -/
theorem card_missed_le [DecidableEq F] (h2 : (2 : F) ≠ 0) {κ N x₀ y₀ : F} (hκ : κ ≠ 0)
    (hN : N ≠ 0) (A : Finset (F × F)) (hA : ∀ b ∈ A, (b.1 - x₀) * (b.2 - y₀) = N) (Z : Finset F)
    (hZ : ∀ θ ∈ Z, IsSquare ((θ - (y₀ - κ * x₀)) ^ 2 + 4 * κ * N)) :
    (Z.filter fun θ => ¬ ∃ b ∈ A, b.2 - κ * b.1 = θ).card + A.card ≤ Fintype.card F := by
  classical
  let Z' := Z.filter fun θ => ¬ ∃ b ∈ A, b.2 - κ * b.1 = θ
  have hch : ∀ θ, ∃ b : F × F, θ ∈ Z' → (b.1 - x₀) * (b.2 - y₀) = N ∧ b.2 - κ * b.1 = θ := by
    intro θ
    by_cases h : θ ∈ Z'
    · obtain ⟨b, h3, h4, -⟩ := exists_point_on_line h2 hκ hN (hZ θ (mem_filter.1 h).1)
      exact ⟨b, fun _ => ⟨h3, h4⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose b hb using hch
  have hinj : Set.InjOn b Z' := by
    intro θ hθ θ' hθ' e
    rw [← (hb θ hθ).2, ← (hb θ' hθ').2, e]
  have hdisj : Disjoint (Z'.image b) A := by
    rw [disjoint_left]
    intro c hc hcA
    obtain ⟨θ, hθ, rfl⟩ := mem_image.1 hc
    exact (mem_filter.1 hθ).2 ⟨b θ, hcA, (hb θ hθ).2⟩
  have hall : ∀ c ∈ Z'.image b ∪ A, (c.1 - x₀) * (c.2 - y₀) = N := by
    intro c hc
    rcases mem_union.1 hc with hc | hc
    · obtain ⟨θ, hθ, rfl⟩ := mem_image.1 hc; exact (hb θ hθ).1
    · exact hA c hc
  have hfst : Set.InjOn Prod.fst ((Z'.image b ∪ A : Finset (F × F)) : Set (F × F)) := by
    intro c hc d hd e
    have h3 := hall c hc
    have h4 := hall d hd
    have h5 : c.1 - x₀ ≠ 0 := by
      intro h0; rw [h0, zero_mul] at h3; exact hN h3.symm
    refine Prod.ext e ?_
    rw [← e, ← h3] at h4
    exact (sub_left_injective (mul_left_cancel₀ h5 h4)).symm
  have h3 := card_le_univ ((Z'.image b ∪ A).image Prod.fst)
  rwa [card_image_of_injOn hfst, card_union_of_disjoint hdisj, card_image_of_injOn hinj] at h3

/-- **Two good sections do not share a ray.** -/
theorem no_common_ray : ∃ Q : ℕ, ∀ (F : Type u) [Field F] [Fintype F],
    (2 : F) ≠ 0 → Q ≤ Fintype.card F → ∀ (I : Finset (Fin 4 → F)) (z p : Fin 4 → F) (κ : F),
    (I : Set (Fin 4 → F)).Pairwise (fun a b => symp a b ≠ 0) → p ∈ I → p ≠ 0 → κ ≠ 0 →
    (∀ c : F, z ≠ c • p) → symp z p = 0 → Good I z → ¬ NonSimple I z p →
    Good I (z + κ • p) → ¬ NonSimple I (z + κ • p) p → False := by
  classical
  obtain ⟨Q, hQ⟩ := exists_section_hyperbola.{u}
  obtain ⟨K, hK, hsq⟩ := exists_common_squares.{u}
  obtain ⟨Q', hQ'⟩ := exists_nat_gt ((10 * (K + 7)) ^ 2)
  refine ⟨max Q Q', fun F _ _ h2 hq I z p κ hI hp hp0 hκ hz hzp hgz hsz hgw hsw => ?_⟩
  obtain ⟨x, y, h⟩ := exists_frame hp0 hz hzp
  have h' : Frame (z + κ • p) x p (y + (-κ) • x) := by
    have e6 : symp x x = 0 := symp_self x
    refine ⟨?_, ?_, ?_, h.px, ?_, ?_⟩
    · rw [symp_add_left, symp_smul_left, h.zx, h.px]; ring
    · rw [symp_add_left, symp_smul_left, h.zp, symp_self]; ring
    · rw [symp_add_left, symp_smul_left, symp_add_right, symp_add_right, symp_smul_right,
        symp_smul_right, h.zy, h.zx, h.py, h.px]; ring
    · rw [symp_add_right, symp_smul_right, h.py, h.px]; ring
    · rw [symp_add_right, symp_smul_right, h.xy, e6]; ring
  have hqQ := (le_max_left _ _).trans hq
  obtain ⟨x₀, y₀, N, A, hN, hA, hAv, hAc⟩ := hQ F h2 hqQ I z x p y hI hp h hgz hsz
  obtain ⟨x₁, y₁, N', A', hN', hA', hAv', hAc'⟩ := hQ F h2 hqQ I _ x p _ hI hp h' hgw hsw
  have h4 : (4 : F) ≠ 0 := by
    rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  obtain ⟨Z, hZ, hZc⟩ := hsq F h2 (y₀ - κ * x₀) (4 * κ * N) (y₁ - (-κ) * x₁) (4 * (-κ) * N')
    (mul_ne_zero (mul_ne_zero h4 hκ) hN) (mul_ne_zero (mul_ne_zero h4 (neg_ne_zero.2 hκ)) hN')
  have h5 := card_missed_le h2 hκ hN A hA Z fun θ hθ => (hZ θ hθ).1.2
  have h6 := card_missed_le h2 (neg_ne_zero.2 hκ) hN' A' hA' Z fun θ hθ => (hZ θ hθ).2.2
  have hex : ∃ θ ∈ Z, (∃ b ∈ A, b.2 - κ * b.1 = θ) ∧ ∃ b ∈ A', b.2 - -κ * b.1 = θ := by
    by_contra! hcon
    have h7 : Z ⊆ (Z.filter fun θ => ¬ ∃ b ∈ A, b.2 - κ * b.1 = θ) ∪
        Z.filter fun θ => ¬ ∃ b ∈ A', b.2 - -κ * b.1 = θ := by
      intro θ hθ
      by_cases h8 : ∃ b ∈ A, b.2 - κ * b.1 = θ
      · refine mem_union_right _ (mem_filter.2 ⟨hθ, ?_⟩)
        rintro ⟨b, hb, hb'⟩
        exact hcon θ hθ h8 b hb hb'
      · exact mem_union_left _ (mem_filter.2 ⟨hθ, h8⟩)
    have h8 := (card_le_card h7).trans (card_union_le _ _)
    have h9 : (Z.card : ℝ) + A.card + A'.card ≤ 2 * Fintype.card F := by
      have : Z.card + A.card + A'.card ≤ 2 * Fintype.card F := by omega
      exact_mod_cast this
    have h10 : (Q' : ℝ) ≤ Fintype.card F := by exact_mod_cast (le_max_right _ _).trans hq
    have h11 : 10 * (K + 7) < √(Fintype.card F : ℝ) := by
      rw [Real.lt_sqrt (by positivity)]; linarith
    have h12 : √(Fintype.card F : ℝ) * √(Fintype.card F) = Fintype.card F :=
      Real.mul_self_sqrt (Nat.cast_nonneg _)
    nlinarith
  obtain ⟨θ, -, ⟨b, hb, hbθ⟩, b', hb', hbθ'⟩ := hex
  obtain ⟨v, hv, rfl⟩ := hAv b hb
  obtain ⟨v', hv', rfl⟩ := hAv' b' hb'
  obtain ⟨hvp, hvI, hvz⟩ := mem_sect.1 hv
  obtain ⟨hvp', hvI', hvz'⟩ := mem_sect.1 hv'
  have hpv := symp_p_ne_zero hI hp hvI hvp
  have hpv' := symp_p_ne_zero hI hp hvI' hvp'
  have hne : v ≠ v' := by
    rintro rfl
    rw [symp_add_left, symp_smul_left, hvz, zero_add] at hvz'
    exact mul_ne_zero hκ hpv hvz'
  apply hI hvI hvI' hne
  have e2 : symp p z = 0 := by rw [symp_neg_swap, h.zp, neg_zero]
  have e3 : symp y z = 0 := by rw [symp_neg_swap, h.zy, neg_zero]
  have e5 : symp y p = -1 := by rw [symp_neg_swap, h.py]
  have e6 : symp y x = 0 := by rw [symp_neg_swap, h.xy, neg_zero]
  rw [h.eq_smul hvz hpv, h'.eq_smul hvz' hpv']
  simp only [symp_add_left, symp_add_right, symp_smul_left, symp_smul_right, symp_self, h.zp, h.zy,
    h.zx, h.px, h.py, e2, e3, e5, e6]
  linear_combination (symp p v * symp p v') * (hbθ - hbθ')

end Good

end UnitriangularCliques
