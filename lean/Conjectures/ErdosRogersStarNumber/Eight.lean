import Conjectures.ErdosRogersStarNumber.Blocks
import Conjectures.ErdosRogersStarNumber.Lattice
import Mathlib.Algebra.Module.ZLattice.Basic

/-!
# The eight-dimensional blocks

Each block of a site is a point of the lattice or a selected center.
-/

open Set Metric Topology Pointwise Filter

namespace ErdosRogersStarNumber

namespace Eight

/-- One block of eight coordinates. -/
abbrev V := EuclideanSpace ℝ (Fin 8)

/-- The vector with the given doubled coordinates. -/
noncomputable def toV (u : Pt) : V := WithLp.toLp 2 fun j => (u j : ℝ) / 2

@[simp] theorem toV_apply (u : Pt) (j : Fin 8) : toV u j = (u j : ℝ) / 2 := rfl

theorem toV_injective : Function.Injective toV := by
  intro u v h
  funext j
  have := congrArg (fun x : V => x j) h
  simp only [toV_apply] at this
  exact_mod_cast (div_left_inj' (two_ne_zero)).1 this

theorem toV_zero : toV 0 = 0 := by ext j; simp

theorem toV_add (u v : Pt) : toV (u + v) = toV u + toV v := by ext j; simp; ring

theorem toV_neg (u : Pt) : toV (-u) = -toV u := by ext j; simp; ring

theorem toV_sub (u v : Pt) : toV (u - v) = toV u - toV v := by ext j; simp; ring

theorem inner_toV (u v : Pt) : inner ℝ (toV u) (toV v) = (dot u v : ℝ) / 4 := by
  rw [PiLp.inner_apply, dot, Int.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [toV_apply, RCLike.inner_apply, conj_trivial]
  push_cast; ring

theorem norm_toV (u : Pt) : ‖toV u‖ ^ 2 = (nsq u : ℝ) / 4 := by
  rw [← real_inner_self_eq_norm_sq, inner_toV]; rfl

/-- The lattice. -/
def A : Set V := {x | ∃ u, Lat u ∧ toV u = x}

/-- The centers of the selected classes. -/
def Ctr (s : Finset (Fin 135)) : Set V :=
  {x | ∃ c ∈ s, ∃ u, Lat u ∧ toV u + (1 / 2 : ℝ) • toV (fr c 0) = x}

theorem Ctr_mono {s t : Finset (Fin 135)} (h : s ⊆ t) : Ctr s ⊆ Ctr t := by
  rintro x ⟨c, hc, hx⟩
  exact ⟨c, h hc, hx⟩

theorem half_double (w : Pt) : (1 / 2 : ℝ) • toV (w + w) = toV w := by
  rw [toV_add]; module

/-- The sixteen lattice points next to a center. -/
theorem near {c : Fin 135} {u : Pt} (hu : Lat u) (k : Fin 8) :
    toV u + (1 / 2 : ℝ) • toV (fr c 0) + (1 / 2 : ℝ) • toV (fr c k) ∈ A ∧
      toV u + (1 / 2 : ℝ) • toV (fr c 0) - (1 / 2 : ℝ) • toV (fr c k) ∈ A := by
  obtain ⟨w, hw, h⟩ := fr_cong c 0 k
  constructor
  · refine ⟨u + w + fr c k, (hu.add hw).add (fr_lat c k), ?_⟩
    rw [h, toV_add, toV_add, toV_add, toV_add]; module
  · refine ⟨u + w, hu.add hw, ?_⟩
    rw [h, toV_add, toV_add, toV_add]; module

/-- The difference of a lattice point and a center is half a vector of the class. -/
theorem sub_center {c : Fin 135} {u a : Pt} (hu : Lat u) (ha : Lat a) :
    ∃ g, Lat g ∧ (∀ k, Cong g (fr c k)) ∧
      toV a - (toV u + (1 / 2 : ℝ) • toV (fr c 0)) = (1 / 2 : ℝ) • toV g := by
  refine ⟨-fr c 0 + ((a - u) + (a - u)), (fr_lat c 0).neg.add ((ha.sub hu).add (ha.sub hu)),
    fun k => ?_, ?_⟩
  · have h1 : Cong (-fr c 0 + ((a - u) + (a - u))) (fr c 0) :=
      ⟨-fr c 0 + (a - u), (fr_lat c 0).neg.add (ha.sub hu), by abel⟩
    exact h1.trans (fr_cong c 0 k)
  · simp only [toV_add, toV_neg, toV_sub]; module

theorem norm_half (g : Pt) : ‖(1 / 2 : ℝ) • toV g‖ ^ 2 = (nsq g : ℝ) / 16 := by
  rw [norm_smul, mul_pow, norm_toV]; norm_num; ring

/-- Lattice points and centers have distance at least one. -/
theorem one_le_dist {s : Finset (Fin 135)} {a b : V} (ha : a ∈ A) (hb : b ∈ Ctr s) :
    1 ≤ ‖a - b‖ ^ 2 := by
  obtain ⟨a, ha, rfl⟩ := ha
  obtain ⟨c, -, u, hu, rfl⟩ := hb
  obtain ⟨g, -, hg, h⟩ := sub_center (c := c) hu ha
  rw [h, norm_half]
  have := sixteen_le (fr_lat c 0) (fr_nsq c 0) (hg 0)
  have : (16 : ℝ) ≤ nsq g := by exact_mod_cast this
  linarith

theorem disjoint (s : Finset (Fin 135)) {x : V} (h : x ∈ A) (h' : x ∈ Ctr s) : False := by
  have := one_le_dist h h'
  norm_num at this

/-- The frame spans. -/
theorem eq_zero_of_frame (c : Fin 135) {x : V} (h : ∀ k, inner ℝ (toV (fr c k)) x = 0) :
    x = 0 := by
  have h1 : ∀ k, toV (fr c k) ≠ 0 := fun k hk => by
    have := norm_toV (fr c k)
    rw [hk, fr_nsq] at this
    norm_num at this
  have h2 : LinearIndependent ℝ fun k => toV (fr c k) :=
    linearIndependent_of_ne_zero_of_inner_eq_zero h1 fun k l hkl => by
      change inner ℝ (toV (fr c k)) (toV (fr c l)) = 0
      rw [inner_toV, fr_orthogonal c hkl]; simp
  let b := basisOfLinearIndependentOfCardEqFinrank h2 (by simp)
  have h3 : innerₛₗ ℝ x = 0 := b.ext fun k => by
    rw [coe_basisOfLinearIndependentOfCardEqFinrank, innerₛₗ_apply_apply, real_inner_comm, h k]
    rfl
  have h4 := LinearMap.congr_fun h3 x
  rw [innerₛₗ_apply_apply] at h4
  exact inner_self_eq_zero.1 h4

/-- Half steps to the neighbours of a center: the vectors `± f / 2` with `f` in the frame. -/
noncomputable def steps (c : Fin 135) : Finset V :=
  (Finset.univ : Finset (Fin 8 × Bool)).image fun x =>
    if x.2 then (1 / 2 : ℝ) • toV (fr c x.1) else -((1 / 2 : ℝ) • toV (fr c x.1))

theorem card_steps (c : Fin 135) : (steps c).card ≤ 16 := Finset.card_image_le

theorem neg_mem_steps {c : Fin 135} {x : V} (h : x ∈ steps c) : -x ∈ steps c := by
  obtain ⟨⟨k, s⟩, -, rfl⟩ := Finset.mem_image.1 h
  refine Finset.mem_image.2 ⟨(k, !s), Finset.mem_univ _, ?_⟩
  cases s <;> simp

/-- The nearest lattice points of a center. -/
theorem mem_steps {c : Fin 135} {u a : Pt} (hu : Lat u) (ha : Lat a)
    (h : ‖toV a - (toV u + (1 / 2 : ℝ) • toV (fr c 0))‖ ^ 2 ≤ 1) :
    toV a - (toV u + (1 / 2 : ℝ) • toV (fr c 0)) ∈ steps c := by
  obtain ⟨g, hgl, hg, he⟩ := sub_center (c := c) hu ha
  rw [he, norm_half] at h
  rw [he]
  have h16 : nsq g = 16 := by
    have h1 := sixteen_le (fr_lat c 0) (fr_nsq c 0) (hg 0)
    have h2 : (nsq g : ℝ) ≤ 16 := by linarith
    have h3 : nsq g ≤ 16 := by exact_mod_cast h2
    omega
  by_contra hn
  have h4 : ∀ k, inner ℝ (toV (fr c k)) (toV g) = 0 := by
    intro k
    rcases orthogonal_of_cong (fr_lat c k) (fr_nsq c k) h16 (hg k) with h5 | h5 | h5
    · exact absurd (Finset.mem_image.2 ⟨(k, true), Finset.mem_univ _, by simp [h5]⟩) hn
    · exact absurd (Finset.mem_image.2 ⟨(k, false), Finset.mem_univ _,
        by simp [h5, toV_neg]⟩) hn
    · rw [inner_toV, dot_comm, h5]; simp
  have h5 := eq_zero_of_frame c h4
  have h6 := norm_toV g
  rw [h5, h16] at h6
  norm_num at h6

/-- If a center is as close to `x` as all its neighbours allow, then `x` is the center. -/
theorem eq_center {c : Fin 135} {u : Pt} (hu : Lat u) {x : V}
    (h : ∀ a ∈ A, ‖toV u + (1 / 2 : ℝ) • toV (fr c 0) - x‖ ^ 2 + 1 ≤ ‖a - x‖ ^ 2) :
    x = toV u + (1 / 2 : ℝ) • toV (fr c 0) := by
  obtain ⟨b, hb⟩ : ∃ b, b = toV u + (1 / 2 : ℝ) • toV (fr c 0) := ⟨_, rfl⟩
  rw [← hb] at h ⊢
  have key : ∀ k, inner ℝ (toV (fr c k)) (b - x) = 0 := by
    intro k
    obtain ⟨h1, h2⟩ := near (c := c) hu k
    rw [← hb] at h1 h2
    have h3 := h _ h1
    have h4 := h _ h2
    rw [add_sub_right_comm, norm_add_sq_real, norm_half, fr_nsq, real_inner_smul_right,
      real_inner_comm] at h3
    rw [sub_right_comm, norm_sub_sq_real (b - x), norm_half, fr_nsq, real_inner_smul_right,
      real_inner_comm] at h4
    push_cast at h3 h4
    linarith
  exact (sub_eq_zero.1 (eq_zero_of_frame c key)).symm

/-! ### The keep choices -/

/-- The candidate differences of two lattice blocks: shortest in the class, largest for the signed
linear form among the shortest ones, and not in a selected class. -/
def Keep (s : Finset (Fin 135)) (ℓ : V → ℝ) : Set V :=
  {x | ∃ d, toV d = x ∧ Lat d ∧ (∀ c ∈ s, cl d ≠ cl (fr c 0)) ∧
    ∀ e, Lat e → Cong e d → nsq d ≤ nsq e ∧ (nsq e = nsq d → ℓ (toV e) ≤ ℓ (toV d))}

theorem encard_Keep (s : Finset (Fin 135)) {ℓ : V → ℝ}
    (hℓ : ∀ d e, ℓ (toV d) = ℓ (toV e) → d = e) :
    (Keep s ℓ).encard ≤ ((256 - s.card : ℕ) : ℕ∞) := by
  classical
  set D : Set Pt := {d | Lat d ∧ (∀ c ∈ s, cl d ≠ cl (fr c 0)) ∧
    ∀ e, Lat e → Cong e d → nsq d ≤ nsq e ∧ (nsq e = nsq d → ℓ (toV e) ≤ ℓ (toV d))} with hD
  have h1 : Keep s ℓ = toV '' D := by
    ext x
    constructor
    · rintro ⟨d, rfl, h⟩; exact ⟨d, h, rfl⟩
    · rintro ⟨d, h, rfl⟩; exact ⟨d, rfl, h⟩
  have h2 : InjOn cl D := by
    rintro d ⟨hd, -, h⟩ e ⟨he, -, h'⟩ hde
    have hc := cong_of_cl hd he hde
    obtain ⟨a1, a2⟩ := h e he hc.symm
    obtain ⟨b1, b2⟩ := h' d hd hc
    have hn : nsq e = nsq d := le_antisymm b1 a1
    exact hℓ _ _ (le_antisymm (b2 hn.symm) (a2 hn))
  have h3 : cl '' D ⊆ ((Finset.univ \ s.image fun c => cl (fr c 0) : Finset (Fin 8 → Bool)) :
      Set (Fin 8 → Bool)) := by
    rintro _ ⟨d, ⟨-, hd, -⟩, rfl⟩
    simp only [Finset.coe_sdiff, Finset.coe_univ, Finset.coe_image, Set.mem_sdiff, mem_univ, true_and,
      mem_image, not_exists, not_and]
    exact fun c hc h => hd c hc h.symm
  rw [h1, toV_injective.encard_image, ← h2.encard_image]
  refine (encard_le_encard h3).trans ?_
  rw [encard_coe_eq_coe_finsetCard, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_image_of_injective _ cl_fr_injective]
  simp

theorem zero_mem_Keep (s : Finset (Fin 135)) {ℓ : V → ℝ} : (0 : V) ∈ Keep s ℓ := by
  refine ⟨0, toV_zero, lat_zero, fun c _ h => cl_fr_ne_zero c h.symm, fun e _ _ => ?_⟩
  have h0 : nsq 0 = 0 := by simp [nsq, dot]
  refine ⟨by rw [h0]; exact nsq_nonneg e, fun h => ?_⟩
  rw [nsq_eq_zero (h.trans h0)]

end Eight

end ErdosRogersStarNumber
