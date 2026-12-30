import Conjectures.ErdosRogersStarNumber.Zonotope
import Mathlib.Basic.Sign.Basic
import Mathlib.Data.Fin.Tuple.Basic

/-!
# The brick tiling

Lebesgue's brick tiling by unit cubes attains the bound `2 ^ (d + 1) - 1` in every dimension.
-/

open Set Metric Topology MeasureTheory Filter Pointwise

namespace ErdosRogersStarNumber

namespace Brick

/-- The coordinate before `i`, or zero for the first coordinate. -/
def prev {d : ℕ} (x : Fin d → ℝ) (i : Fin d) : ℝ :=
  if h : (i : ℕ) = 0 then 0 else x ⟨i - 1, by omega⟩

/-- The recursion `x_i = n_i + x_{i-1} / 2` with integers `n_i`, starting from zero. -/
def IsCenter {d : ℕ} (x : Fin d → ℝ) : Prop := ∀ i, ∃ n : ℤ, x i = n + prev x i / 2

variable {d : ℕ}

theorem prev_sub (x y : Fin d → ℝ) (i : Fin d) : prev (x - y) i = prev x i - prev y i := by
  unfold prev; split_ifs <;> simp

theorem IsCenter.sub {x y : Fin d → ℝ} (hx : IsCenter x) (hy : IsCenter y) : IsCenter (x - y) := by
  intro i
  obtain ⟨n, hn⟩ := hx i
  obtain ⟨m, hm⟩ := hy i
  refine ⟨n - m, ?_⟩
  rw [prev_sub, Pi.sub_apply, hn, hm]
  push_cast; ring

theorem IsCenter.zero : IsCenter (0 : Fin d → ℝ) := fun i => ⟨0, by unfold prev; split_ifs <;> simp⟩

theorem IsCenter.add {x y : Fin d → ℝ} (hx : IsCenter x) (hy : IsCenter y) : IsCenter (x + y) := by
  have := hx.sub (IsCenter.zero.sub hy)
  rwa [zero_sub, sub_neg_eq_add] at this

theorem prev_castSucc (x : Fin (d + 1) → ℝ) (i : Fin d) :
    prev x i.castSucc = prev (Fin.init x) i := by
  unfold prev
  by_cases h : (i : ℕ) = 0
  · rw [dite_eq_left (show ((i.castSucc : Fin (d + 1)) : ℕ) = 0 from h), dite_eq_left h]
  · rw [dite_eq_right (show ¬ ((i.castSucc : Fin (d + 1)) : ℕ) = 0 from h), dite_eq_right h]
    rfl

theorem isCenter_succ {x : Fin (d + 1) → ℝ} :
    IsCenter x ↔ IsCenter (Fin.init x) ∧ ∃ n : ℤ, x (Fin.last d) = n + prev x (Fin.last d) / 2 := by
  constructor
  · refine fun h => ⟨fun i => ?_, h _⟩
    obtain ⟨n, hn⟩ := h i.castSucc
    exact ⟨n, by rw [← prev_castSucc]; exact hn⟩
  · rintro ⟨h1, h2⟩ i
    induction i using Fin.lastCases with
    | last => exact h2
    | cast i =>
      obtain ⟨n, hn⟩ := h1 i
      exact ⟨n, by rw [prev_castSucc]; exact hn⟩

theorem prev_snoc (x : Fin d → ℝ) (a b : ℝ) :
    prev (Fin.snoc x a : Fin (d + 1) → ℝ) (Fin.last d) =
      prev (Fin.snoc x b : Fin (d + 1) → ℝ) (Fin.last d) := by
  unfold prev
  split_ifs with h
  · rfl
  · have h1 : (⟨(Fin.last d : ℕ) - 1, by have := (Fin.last d).2; omega⟩ : Fin (d + 1)) =
        Fin.castSucc ⟨d - 1, by simp at h; omega⟩ := by ext; simp
    rw [h1, Fin.snoc_castSucc, Fin.snoc_castSucc]

/-- Rounding successively gives a center near each point. -/
theorem exists_center (z : Fin d → ℝ) : ∃ x, IsCenter x ∧ ∀ i, |z i - x i| ≤ 1 / 2 := by
  induction d with
  | zero => exact ⟨0, .zero, fun i => i.elim0⟩
  | succ d ih =>
    obtain ⟨x, hx, hz⟩ := ih (Fin.init z)
    set a := prev (Fin.snoc x 0 : Fin (d + 1) → ℝ) (Fin.last d) / 2 with ha
    refine ⟨Fin.snoc x (round (z (Fin.last d) - a) + a), isCenter_succ.2 ⟨?_, ?_⟩, fun i => ?_⟩
    · rwa [Fin.init_snoc]
    · exact ⟨round (z (Fin.last d) - a), by rw [Fin.snoc_last, prev_snoc x _ 0]⟩
    · induction i using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last, ← sub_sub, sub_right_comm]
        exact abs_sub_round _
      | cast i => rw [Fin.snoc_castSucc]; exact hz i

/-- The first nonzero coordinate of a center is a nonzero integer. -/
theorem eq_zero_of_lt {x : Fin d → ℝ} (hx : IsCenter x) (h : ∀ i, |x i| < 1) : x = 0 := by
  have h1 : ∀ k : ℕ, ∀ i : Fin d, (i : ℕ) = k → x i = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro i hi
      obtain ⟨n, hn⟩ := hx i
      have h2 : prev x i = 0 := by
        unfold prev
        split_ifs with h0
        · rfl
        · exact ih (k - 1) (by omega) _ (by change (i : ℕ) - 1 = _; omega)
      rw [h2, zero_div, add_zero] at hn
      have h3 := h i
      rw [hn] at h3 ⊢
      have h4 : |n| < 1 := by exact_mod_cast h3
      rw [Int.abs_lt_one_iff.1 h4, Int.cast_zero]
  funext i
  exact h1 i i rfl

/-- If the last coordinate vanishes and all coordinates are at most one, then all vanish. -/
theorem eq_zero_of_last {x : Fin (d + 1) → ℝ} (hx : IsCenter x) (h : ∀ i, |x i| ≤ 1)
    (h0 : x (Fin.last d) = 0) : x = 0 := by
  have h1 : ∀ k : ℕ, ∀ i : Fin (d + 1), (i : ℕ) + k = d → x i = 0 := by
    intro k
    induction k with
    | zero => intro i hi; rwa [show i = Fin.last d from Fin.ext (by simpa using hi)]
    | succ k ih =>
      intro i hi
      have h2 := ih ⟨i + 1, by omega⟩ (by change (i : ℕ) + 1 + k = d; omega)
      obtain ⟨n, hn⟩ := hx ⟨i + 1, by omega⟩
      have h3 : prev x ⟨i + 1, by omega⟩ = x i := by
        unfold prev
        rw [dite_eq_right (by simp)]
        rfl
      rw [h2, h3] at hn
      have h4 := abs_le.1 (h i)
      have h5 : ((-1 : ℤ) : ℝ) < n := by push_cast; linarith [h4.2]
      have h6 : (n : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [h4.1]
      rw [Int.cast_lt] at h5 h6
      rw [show n = 0 by omega, Int.cast_zero] at hn
      linarith
  funext i
  exact h1 (d - i) i (by omega)

/-- There are at most `2 ^ (d + 1) - 1` centers in the cube of side two about the origin. -/
theorem encard_le (d : ℕ) :
    {x : Fin d → ℝ | IsCenter x ∧ ∀ i, |x i| ≤ 1}.encard + 1 ≤ ((2 ^ (d + 1) : ℕ) : ℕ∞) := by
  induction d with
  | zero =>
    have : {x : Fin 0 → ℝ | IsCenter x ∧ ∀ i, |x i| ≤ 1} ⊆ {0} := fun x _ => Subsingleton.elim _ _
    calc _ ≤ ({0} : Set (Fin 0 → ℝ)).encard + 1 := by gcongr
      _ = _ := by rw [encard_singleton]; rfl
  | succ d ih =>
    set S := {x : Fin d → ℝ | IsCenter x ∧ ∀ i, |x i| ≤ 1}
    let f : (Fin (d + 1) → ℝ) → (Fin d → ℝ) × SignType :=
      fun x => (Fin.init x, SignType.sign (x (Fin.last d)))
    have hmap : MapsTo f {x : Fin (d + 1) → ℝ | IsCenter x ∧ ∀ i, |x i| ≤ 1}
        (insert (0, 0) (((·, 1) '' S) ∪ ((·, -1) '' S))) := by
      rintro x ⟨hx, hx1⟩
      have h1 : Fin.init x ∈ S := ⟨(isCenter_succ.1 hx).1, fun i => hx1 i.castSucc⟩
      rcases lt_trichotomy (x (Fin.last d)) 0 with h | h | h
      · exact Or.inr (Or.inr ⟨_, h1, by simp [f, sign_neg h]⟩)
      · refine Or.inl ?_
        have := eq_zero_of_last hx hx1 h
        subst this
        exact Prod.ext rfl (by simp [f])
      · exact Or.inr (Or.inl ⟨_, h1, by simp [f, sign_pos h]⟩)
    have hinj : InjOn f {x : Fin (d + 1) → ℝ | IsCenter x ∧ ∀ i, |x i| ≤ 1} := by
      rintro x ⟨hx, hx1⟩ y ⟨hy, hy1⟩ hxy
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hxy
      have h3 : Fin.init (x - y) = 0 := by
        funext i
        have := congr_fun h1 i
        exact sub_eq_zero.2 this
      have h4 : |x (Fin.last d) - y (Fin.last d)| < 1 := by
        have hx2 := abs_le.1 (hx1 (Fin.last d))
        have hy2 := abs_le.1 (hy1 (Fin.last d))
        have h2 : SignType.sign (x (Fin.last d)) = SignType.sign (y (Fin.last d)) := h2
        rw [abs_lt]
        rcases lt_trichotomy (x (Fin.last d)) 0 with h | h | h
        · rw [sign_neg h, eq_comm, sign_eq_neg_one_iff] at h2
          constructor <;> linarith
        · rw [h, sign_zero, eq_comm, sign_eq_zero_iff] at h2
          rw [h, h2]; norm_num
        · rw [sign_pos h, eq_comm, sign_eq_one_iff] at h2
          constructor <;> linarith
      refine sub_eq_zero.1 (eq_zero_of_lt (hx.sub hy) fun i => ?_)
      induction i using Fin.lastCases with
      | last => exact h4
      | cast i =>
        have := congr_fun h3 i
        rw [show (x - y) i.castSucc = 0 from this, abs_zero]; exact one_pos
    have h6 : ∀ s : SignType, ((·, s) '' S).encard ≤ S.encard := fun s => encard_image_le _ _
    calc _ ≤ S.encard + S.encard + 1 + 1 := by
          gcongr
          refine (encard_le_encard_of_injOn hmap hinj).trans ((encard_insert_le _ _).trans ?_)
          gcongr
          exact (encard_union_le _ _).trans (add_le_add (h6 _) (h6 _))
      _ = (S.encard + 1) + (S.encard + 1) := by ring
      _ ≤ ((2 ^ (d + 1) : ℕ) : ℕ∞) + ((2 ^ (d + 1) : ℕ) : ℕ∞) := add_le_add ih ih
      _ = _ := by rw [← Nat.cast_add]; congr 1; ring

end Brick

open Brick

/-- The cube of side one about the origin. -/
def brickTile (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ i, |x i| ≤ 1 / 2}

/-- The brick centers: `x_i = n_i + x_{i-1} / 2` with integers `n_i`, starting from zero. -/
def brickCenters (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) := {x | IsCenter fun i => x i}

theorem brickTile_isZonotope (d : ℕ) : IsZonotope (brickTile d) := by
  refine ⟨d, fun i => -EuclideanSpace.single i (1 / 2), fun i => EuclideanSpace.single i (1 / 2), ?_⟩
  ext x
  rw [Set.mem_finsetSum]
  have hseg : ∀ i : Fin d, ∀ u : EuclideanSpace ℝ (Fin d),
      u ∈ segment ℝ (-EuclideanSpace.single i (1 / 2 : ℝ)) (EuclideanSpace.single i (1 / 2)) ↔
        ∃ c : ℝ, |c| ≤ 1 / 2 ∧ u = EuclideanSpace.single i c := by
    intro i u
    rw [segment_eq_image']
    constructor
    · rintro ⟨θ, ⟨h0, h1⟩, rfl⟩
      refine ⟨θ - 1 / 2, abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩
      ext j
      by_cases h : j = i <;> simp [h]
      ring
    · rintro ⟨c, hc, rfl⟩
      rw [abs_le] at hc
      refine ⟨c + 1 / 2, ⟨by linarith, by linarith⟩, ?_⟩
      ext j
      by_cases h : j = i <;> simp [h]
      ring
  constructor
  · intro hx
    refine ⟨fun i => EuclideanSpace.single i (x i), fun {i} _ => (hseg i _).2 ⟨x i, hx i, rfl⟩, ?_⟩
    ext j
    simp
  · rintro ⟨g, hg, rfl⟩ j
    have h1 : ∀ i, ∃ c : ℝ, |c| ≤ 1 / 2 ∧ g i = EuclideanSpace.single i c := fun i =>
      (hseg i _).1 (hg (Finset.mem_univ i))
    choose c hc hgc using h1
    have h2 : (∑ i, g i) j = c j := by
      simp [hgc]
    rw [h2]; exact hc j

theorem interior_brickTile {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ interior (brickTile d))
    (i : Fin d) : |x i| < 1 / 2 := by
  have hopen : IsOpenMap fun x : EuclideanSpace ℝ (Fin d) => x i :=
    (isOpenMap_eval i).comp (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.isOpenMap
  have h1 : (fun x : EuclideanSpace ℝ (Fin d) => x i) '' interior (brickTile d) ⊆
      interior (Icc (-(1 / 2)) (1 / 2)) := by
    refine interior_maximal ?_ (hopen _ isOpen_interior)
    rintro _ ⟨y, hy, rfl⟩
    exact abs_le.1 (interior_subset hy i)
  rw [interior_Icc] at h1
  exact abs_lt.2 (h1 ⟨x, hx, rfl⟩)

theorem brick_tiling (d : ℕ) : IsTranslativeTiling (brickTile d) (brickCenters d) where
  isCompact := (brickTile_isZonotope d).isPolytope.isCompact
  convex := (brickTile_isZonotope d).isPolytope.convex
  nonempty_interior := by
    have hopen : IsOpen {x : EuclideanSpace ℝ (Fin d) | ∀ i, |x i| < 1 / 2} := by
      simp only [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const
    have hsub : {x : EuclideanSpace ℝ (Fin d) | ∀ i, |x i| < 1 / 2} ⊆ brickTile d :=
      fun x hx i => (hx i).le
    exact ⟨0, interior_maximal hsub hopen (by simp)⟩
  cover z := by
    obtain ⟨x, hx, hz⟩ := exists_center fun i => z i
    exact ⟨WithLp.toLp 2 x, hx, mem_tileAt.2 hz⟩
  disjoint x hx y hy hxy := by
    rw [Set.disjoint_left]
    intro p h1 h2
    rw [interior_tileAt, mem_tileAt] at h1 h2
    refine hxy (sub_eq_zero.1 ?_)
    have h3 := eq_zero_of_lt (IsCenter.sub hx hy) fun i => by
      have h4 := abs_lt.1 (interior_brickTile h1 i)
      have h5 := abs_lt.1 (interior_brickTile h2 i)
      simp only [PiLp.sub_apply] at h4 h5
      simp only [Pi.sub_apply]
      rw [abs_lt]; constructor <;> linarith
    ext i
    exact congr_fun h3 i

/-- **Sharpness.** In every dimension the brick tiling by unit cubes attains the bound: every tile
meets exactly `2 ^ (d + 1) - 1` tiles, itself included. -/
theorem brick_star {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ brickCenters d) :
    (starVectors (brickTile d) (brickCenters d) x).encard = ((2 ^ (d + 1) - 1 : ℕ) : ℕ∞) := by
  obtain ⟨s, H, hs, -, -, hle, -⟩ := zonotope_contacts (brick_tiling d) (brickTile_isZonotope d) hx
  rw [finrank_euclideanSpace_fin] at hle
  have h1 : (starVectors (brickTile d) (brickCenters d) x).encard ≤
      {u : Fin d → ℝ | IsCenter u ∧ ∀ i, |u i| ≤ 1}.encard := by
    refine encard_le_encard_of_injOn (f := fun y i => y i - x i) ?_ ?_
    · rintro y ⟨hy, p, h1, h2⟩
      refine ⟨IsCenter.sub hy hx, fun i => ?_⟩
      have h4 := abs_le.1 (mem_tileAt.1 h1 i)
      have h5 := abs_le.1 (mem_tileAt.1 h2 i)
      simp only [PiLp.sub_apply] at h4 h5
      change |y i - x i| ≤ 1
      rw [abs_le]; constructor <;> linarith
    · intro y _ y' _ h
      ext i
      exact sub_left_injective (congr_fun h i)
  have h2 := (add_le_add_left h1 1).trans (encard_le d)
  rw [hs] at h2 ⊢
  rw [Nat.cast_inj]
  have h3 : s + 1 ≤ 2 ^ (d + 1) := by exact_mod_cast h2
  omega

end ErdosRogersStarNumber
