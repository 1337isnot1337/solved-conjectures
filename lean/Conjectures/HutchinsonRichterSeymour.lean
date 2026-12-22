import Conjectures.WidthSurfaceGirth
import Conjectures.WidthSurfacePad

/-!
# Hutchinson, Richter and Seymour's question on a uniform width

Hutchinson, Richter and Seymour asked whether one width suffices to make all Eulerian
triangulations of all closed orientable surfaces four-colorable. No width does. For all `k ≥ 5`
and `r ≥ 3` and every sufficiently large genus there is a triangulation of width exactly `r` and
chromatic number exactly `k`, all of whose degrees are divisible by six.
-/

namespace WidthSurface

open Classical in
/-- Every width at least three and every chromatic number at least five occur together in every
sufficiently large genus, with bounded degrees that are divisible by six. -/
theorem prescribed_width_and_chromatic_number {k r g d : ℕ} (hk : 5 ≤ k) (hr : 3 ≤ r)
    (hd : d = ⌈16 * (k : ℝ) * Real.log (2 * Real.exp 1 * k)⌉₊) (hg : 9 * d ^ r ≤ g) :
    ∃ (V : Type) (_ : Finite V) (T : Triangulation V), T.HasGenus g ∧ T.HasWidth r ∧
      T.graph.chromaticNumber = k ∧ ∀ v, 6 ∣ Nat.card (T.graph.neighborSet v) ∧
        Nat.card (T.graph.neighborSet v) ≤ 24 * d + 84 := by
  have hd' : 16 * (k : ℝ) * Real.log (2 * Real.exp 1 * k) ≤ d := by
    rw [hd]; exact Nat.le_ceil _
  have hd0 : 7 ≤ d := by
    have hl := log_base hk
    have hk' : (5 : ℝ) ≤ k := by exact_mod_cast hk
    have : (7 : ℝ) ≤ d := by nlinarith
    exact_mod_cast this
  obtain ⟨G, h1, h2, h3⟩ := exists_graph hk hr hd'
  have he := pairs_le G h3
  have hp : d ^ (r - 1) * d = d ^ r := by rw [← pow_succ]; congr 1; omega
  have hdr : d ≤ d ^ r := Nat.le_self_pow (by omega) d
  have he' : (pairs G).card ≤ 8 * d ^ r := by
    rw [← hp]
    have : 4 * d ^ (r - 1) * (4 * d) = 2 * (8 * (d ^ (r - 1) * d)) := by ring
    omega
  obtain ⟨V, hV, T, a, b, c, e⟩ := exists_triangulation (D := 4 * d) hk hr
    (pad G (g - 7 - (pairs G).card)) (pad_noShort h1) (pad_chromatic (by omega) h2)
    (pad_degree (by omega) h3)
  rw [pad_pairs, show (pairs G).card + (g - 7 - (pairs G).card) + 7 = g by omega] at a
  refine ⟨V, hV, T, a, b, c, fun v => ⟨(e v).1, (e v).2.trans ?_⟩⟩
  exact max_le (by omega) (by omega)

/-- No width makes all Eulerian triangulations of closed orientable surfaces four-colorable. -/
theorem no_uniform_width : ¬ ∃ w : ℕ, ∀ (V : Type) [Finite V] (T : Triangulation V) (r : ℕ),
    w ≤ r → T.HasWidth r → (∀ v, Even (Nat.card (T.graph.neighborSet v))) →
      T.graph.Colorable 4 := by
  rintro ⟨w, h⟩
  obtain ⟨V, hV, T, _, h2, h3, h4⟩ := prescribed_width_and_chromatic_number (k := 5)
    (r := max 3 w) le_rfl (le_max_left _ _) rfl le_rfl
  have := h V T _ (le_max_right _ _) h2 fun v => (by decide : Even 6).trans_dvd (h4 v).1
  rw [← SimpleGraph.chromaticNumber_le_iff_colorable, h3] at this
  exact absurd (by exact_mod_cast this : (5 : ℕ) ≤ 4) (by omega)

end WidthSurface
