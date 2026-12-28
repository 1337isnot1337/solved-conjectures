import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Small cells in the norm of the symmetric convex hull

`exists_cells` partitions a finite family `S` of vectors that spans `ℝ^D` (or has fewer than `D`
members) into at most `(1 + 4 / ε)^D` cells such that every linear functional which is at most `A`
in absolute value on `S` changes by at most `ε * A` inside a cell.  The proof is the volume
argument of Section 4 of the written proof.  The open ball of radius `r` for the norm with unit ball
`conv (S ∪ -S)` is `hullBall v r`.
-/

namespace PachSelectionConstant

open MeasureTheory Set
open scoped Pointwise

variable {ι : Type*} [Fintype ι] {D : ℕ}

/-- The combinations `∑ c s • v s` with `∑ |c s| < r`. -/
def hullBall (v : ι → Fin D → ℝ) (r : ℝ) : Set (Fin D → ℝ) :=
  (fun c : ι → ℝ => ∑ s, c s • v s) '' {c | ∑ s, |c s| < r}

theorem hullBall_add {v : ι → Fin D → ℝ} {r r' : ℝ} {x y : Fin D → ℝ} (hx : x ∈ hullBall v r)
    (hy : y ∈ hullBall v r') : x + y ∈ hullBall v (r + r') := by
  obtain ⟨c, hc, rfl⟩ := hx
  obtain ⟨c', hc', rfl⟩ := hy
  refine ⟨c + c', ?_, by simp [add_smul, Finset.sum_add_distrib]⟩
  refine lt_of_le_of_lt ?_ (add_lt_add (show ∑ s, |c s| < r from hc)
    (show ∑ s, |c' s| < r' from hc'))
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun s _ => abs_add_le _ _

theorem hullBall_neg {v : ι → Fin D → ℝ} {r : ℝ} {x : Fin D → ℝ} (hx : x ∈ hullBall v r) :
    -x ∈ hullBall v r := by
  obtain ⟨c, hc, rfl⟩ := hx
  exact ⟨-c, by simpa using hc, by simp⟩

theorem hullBall_zero_mem (v : ι → Fin D → ℝ) {r : ℝ} (hr : 0 < r) : 0 ∈ hullBall v r :=
  ⟨0, by simpa using hr, by simp⟩

theorem hullBall_smul (v : ι → Fin D → ℝ) {r : ℝ} (hr : 0 < r) :
    hullBall v r = r • hullBall v 1 := by
  ext x
  rw [mem_smul_set]
  constructor
  · rintro ⟨c, hc, rfl⟩
    refine ⟨_, ⟨r⁻¹ • c, ?_, rfl⟩, ?_⟩
    · simp only [mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 hr),
        ← Finset.mul_sum] at hc ⊢
      rw [inv_mul_lt_iff₀ hr]; simpa using hc
    · simp [Finset.smul_sum, smul_smul, hr.ne']
  · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
    refine ⟨r • c, ?_, ?_⟩
    · simp only [mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hr,
        ← Finset.mul_sum] at hc ⊢
      nlinarith
    · simp [Finset.smul_sum, smul_smul]

theorem isOpen_hullBall {v : ι → Fin D → ℝ} (hv : Submodule.span ℝ (range v) = ⊤) (r : ℝ) :
    IsOpen (hullBall v r) := by
  let L : (ι → ℝ) →ₗ[ℝ] (Fin D → ℝ) := Fintype.linearCombination ℝ v
  have hL : Function.Surjective L := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, hv]
  have hopen : IsOpen {c : ι → ℝ | ∑ s, |c s| < r} := isOpen_lt (by fun_prop) continuous_const
  exact L.isOpenMap_of_finiteDimensional hL _ hopen

theorem volume_hullBall_lt_top (v : ι → Fin D → ℝ) (r : ℝ) : volume (hullBall v r) < ⊤ := by
  have hc : Continuous fun c : ι → ℝ => ∑ s, c s • v s := by fun_prop
  refine lt_of_le_of_lt (measure_mono (image_mono fun c hc => ?_))
    ((isCompact_closedBall (0 : ι → ℝ) |r|).image hc).measure_lt_top
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (abs_nonneg r)]
  intro s
  exact ((Finset.single_le_sum (f := fun s => |c s|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ s)).trans (le_of_lt hc)).trans (le_abs_self r)

theorem abs_dotProduct_le {v : ι → Fin D → ℝ} {r : ℝ} {x : Fin D → ℝ} (hx : x ∈ hullBall v r)
    (w : Fin D → ℝ) {A : ℝ} (hA : 0 ≤ A) (h : ∀ s, |v s ⬝ᵥ w| ≤ A) : |x ⬝ᵥ w| ≤ r * A := by
  obtain ⟨c, hc, rfl⟩ := hx
  beta_reduce
  rw [sum_dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ s, |c s • v s ⬝ᵥ w| ≤ ∑ s, |c s| * A := Finset.sum_le_sum fun s _ => by
        rw [smul_dotProduct, smul_eq_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left (h s) (abs_nonneg _)
    _ ≤ r * A := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (le_of_lt hc) hA

/-- The packing bound: points with pairwise distance at least `ε / 2` in the unit ball. -/
theorem card_packing_le {v : ι → Fin D → ℝ} (hv : Submodule.span ℝ (range v) = ⊤) {ε : ℝ}
    (hε : 0 < ε) (P : Finset ι)
    (hP : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → v p - v q ∉ hullBall v (ε / 2)) :
    (P.card : ℝ) ≤ (1 + 4 / ε) ^ D := by
  have hopen := isOpen_hullBall hv
  set V := volume (hullBall v 1) with hV
  have hV0 : V ≠ 0 := ((hopen 1).measure_pos _ ⟨0, hullBall_zero_mem v one_pos⟩).ne'
  have hVt : V ≠ ⊤ := (volume_hullBall_lt_top v 1).ne
  have hscale : ∀ r : ℝ, 0 < r → volume (hullBall v r) = ENNReal.ofReal (r ^ D) * V := by
    intro r hr
    rw [hullBall_smul v hr, Measure.addHaar_smul]
    simp [abs_of_pos (pow_pos hr D), hV]
  have h1 : volume (⋃ p ∈ P, (fun x => -v p + x) ⁻¹' hullBall v (ε / 4)) =
      P.card * (ENNReal.ofReal ((ε / 4) ^ D) * V) := by
    rw [measure_biUnion_finset]
    · simp only [measure_preimage_add, hscale (ε / 4) (by positivity), Finset.sum_const,
        nsmul_eq_mul]
    · intro p hp q hq hpq
      rw [Function.onFun, Set.disjoint_left]
      intro x hx hy
      refine hP p hp q hq hpq ?_
      have := hullBall_add hy (hullBall_neg hx)
      have e : -v q + x + -(-v p + x) = v p - v q := by abel
      rwa [e, show ε / 4 + ε / 4 = ε / 2 by ring] at this
    · intro p _
      exact ((hopen _).preimage (by fun_prop)).measurableSet
  have h2 : volume (⋃ p ∈ P, (fun x => -v p + x) ⁻¹' hullBall v (ε / 4)) ≤
      ENNReal.ofReal ((1 + ε / 4) ^ D) * V := by
    rw [← hscale _ (by positivity)]
    refine measure_mono fun x hx => ?_
    obtain ⟨p, -, hx⟩ := mem_iUnion₂.1 hx
    obtain ⟨c, hc, hcx⟩ := hx
    classical
    refine ⟨Pi.single p 1 + c, ?_, ?_⟩
    · have h3 : ∑ s, |(Pi.single p 1 : ι → ℝ) s| = 1 := by
        rw [Finset.sum_eq_single p] <;> simp +contextual
      calc ∑ s, |(Pi.single p 1 + c : ι → ℝ) s| ≤
            ∑ s, (|(Pi.single p 1 : ι → ℝ) s| + |c s|) :=
            Finset.sum_le_sum fun s _ => abs_add_le _ _
        _ < 1 + ε / 4 := by
            rw [Finset.sum_add_distrib, h3]
            exact add_lt_add_right hc 1
    · have h3 : ∑ s, (Pi.single p 1 : ι → ℝ) s • v s = v p := by
        rw [Finset.sum_eq_single p] <;> simp +contextual
      simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, h3] at hcx ⊢
      rw [hcx]; abel
  rw [h1, ← mul_assoc] at h2
  have h3 := (ENNReal.mul_le_mul_iff_left hV0 hVt).1 h2
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
  have e : (1 + 4 / ε) ^ D = (1 + ε / 4) ^ D / (ε / 4) ^ D := by
    rw [← div_pow]; congr 1; field_simp; ring
  rw [e, le_div_iff₀ (by positivity)]
  exact h3

/-- Cells of diameter at most `ε`, given by a map `c` to representatives. -/
theorem exists_cells {α : Type*} [DecidableEq α] (S : Finset α) (v : α → Fin D → ℝ)
    (hS : S.card < D ∨ Submodule.span ℝ (v '' S) = ⊤) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ c : α → α, ((S.image c).card : ℝ) ≤ (1 + 4 / ε) ^ D ∧
      ∀ (w : Fin D → ℝ) (A : ℝ), (∀ s ∈ S, |v s ⬝ᵥ w| ≤ A) → ∀ a ∈ S, ∀ b ∈ S, c a = c b →
        |(v a - v b) ⬝ᵥ w| ≤ ε * A := by
  classical
  rcases hS with hS | hS
  · refine ⟨id, ?_, fun w A h a ha b _ hab => ?_⟩
    · rw [Finset.image_id]
      have h1 : (S.card : ℝ) ≤ D := by exact_mod_cast hS.le
      have h2 := one_add_mul_le_pow (a := 4 / ε) (by have : 0 < 4 / ε := by positivity
                                                     linarith) D
      have h3 : (1 : ℝ) ≤ 4 / ε := by rw [one_le_div hε]; linarith
      nlinarith [(Nat.cast_nonneg D : (0 : ℝ) ≤ D)]
    · rw [show a = b from hab, sub_self, zero_dotProduct, abs_zero]
      exact mul_nonneg hε.le ((abs_nonneg _).trans (h a ha))
  let u : S → Fin D → ℝ := fun s => v s
  have hu : Submodule.span ℝ (range u) = ⊤ := by
    rw [← hS]; congr 1; ext x; simp [u]
  obtain ⟨P, hP, hmax⟩ := Finset.exists_max_image
    ((Finset.univ : Finset (Finset S)).filter fun P =>
      ∀ p ∈ P, ∀ q ∈ P, p ≠ q → u p - u q ∉ hullBall u (ε / 2)) Finset.card
    ⟨∅, by simp⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP hmax
  have hnear : ∀ a : S, ∃ p ∈ P, u a - u p ∈ hullBall u (ε / 2) := by
    intro a
    by_contra hc
    push Not at hc
    have ha : a ∉ P := fun ha => hc a ha (by
      rw [sub_self]; exact hullBall_zero_mem u (by positivity))
    have := hmax (insert a P) (by
      intro p hp q hq hpq hmem
      rcases Finset.mem_insert.1 hp with rfl | hp'
      · rcases Finset.mem_insert.1 hq with rfl | hq'
        · exact hpq rfl
        · exact hc q hq' hmem
      · rcases Finset.mem_insert.1 hq with rfl | hq'
        · refine hc p hp' ?_
          have := hullBall_neg hmem
          rwa [neg_sub] at this
        · exact hP p hp' q hq' hpq hmem)
    rw [Finset.card_insert_of_notMem ha] at this
    omega
  choose r hrP hr using hnear
  refine ⟨fun a => if h : a ∈ S then r ⟨a, h⟩ else a, ?_, fun w A h a ha b hb hab => ?_⟩
  · refine le_trans ?_ (card_packing_le hu hε P hP)
    have h1 : S.image (fun a => if h : a ∈ S then (r ⟨a, h⟩ : α) else a) ⊆
        P.image Subtype.val := by
      intro x hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
      rw [dite_eq_left ha]
      exact Finset.mem_image_of_mem _ (hrP _)
    exact_mod_cast (Finset.card_le_card h1).trans Finset.card_image_le
  · beta_reduce at hab
    rw [dite_eq_left ha, dite_eq_left hb] at hab
    have hab' : r ⟨a, ha⟩ = r ⟨b, hb⟩ := Subtype.ext hab
    have hA : 0 ≤ A := (abs_nonneg _).trans (h a ha)
    have h1 := hullBall_add (hr ⟨a, ha⟩) (hullBall_neg (hr ⟨b, hb⟩))
    rw [hab'] at h1
    have e : u ⟨a, ha⟩ - u (r ⟨b, hb⟩) + -(u ⟨b, hb⟩ - u (r ⟨b, hb⟩)) = v a - v b := by
      simp only [u]; abel
    rw [e, add_halves] at h1
    exact abs_dotProduct_le h1 w hA fun s => h s s.2

end PachSelectionConstant
