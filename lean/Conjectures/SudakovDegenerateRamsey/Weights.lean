import Conjectures.SudakovDegenerateRamsey.Layers
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Monoid

/-!
# Weights and the special set

A weight is propagated along the edges, so that it changes by a bounded factor along an edge. The
vertices of large weight are closed up in decreasing order of their weight. This controls both the
number of earlier neighbours and the number of earlier vertices.
-/

namespace SudakovDegenerateRamsey

open Finset SimpleGraph Filter
open EvenPathPackings (DegenerateLE)

open scoped Classical Topology

noncomputable section

set_option linter.unusedSectionVars false

variable {W : Type*} [Fintype W] {H : SimpleGraph W} {d : ℕ}

/-- **Propagation of weights.** On a set `R` of vertices of degree at most `M`, a weight `z` has a
majorant `y` with at most twice the sum, such that `y` changes at most by the factor `2M` along an
edge. -/
lemma exists_weight (R : Finset W) {M : ℕ} (hM : 1 ≤ M) (hdeg : ∀ v ∈ R, #(nb H v univ) ≤ M)
    {z : W → ℝ} (hz : ∀ v, 0 ≤ z v) :
    ∃ y : W → ℝ, (∀ v ∈ R, z v ≤ y v) ∧ (∀ v ∈ R, ∀ w ∈ R, H.Adj v w → y w ≤ 2 * M * y v) ∧
      ∑ v ∈ R, y v ≤ 2 * ∑ v ∈ R, z v := by
  have hM' : (0 : ℝ) < 2 * M := by positivity
  let T : (W → ℝ) → W → ℝ := fun y v => z v + (∑ w ∈ nb H v R, y w) / (2 * M)
  let Y : ℕ → W → ℝ := fun k => T^[k] 0
  have hY0 : Y 0 = 0 := rfl
  have hYs : ∀ k, Y (k + 1) = T (Y k) := fun k => Function.iterate_succ_apply' _ _ _
  have hpos : ∀ k v, 0 ≤ Y k v := by
    intro k
    induction k with
    | zero => intro v; rw [hY0]; exact le_rfl
    | succ k ih => intro v; rw [hYs]; exact add_nonneg (hz v) (div_nonneg (sum_nonneg fun w _ => ih w) hM'.le)
  have hmono : ∀ v, Monotone fun k => Y k v := by
    have h1 : ∀ k v, Y k v ≤ Y (k + 1) v := by
      intro k
      induction k with
      | zero => intro v; rw [hY0]; exact hpos 1 v
      | succ k ih =>
        intro v; rw [hYs k, hYs (k + 1)]
        have := sum_le_sum fun w (_ : w ∈ nb H v R) => ih w
        simp only [T]; gcongr
    exact fun v => monotone_nat_of_le_succ fun k => h1 k v
  have hsum : ∀ k, ∑ v ∈ R, Y k v ≤ 2 * ∑ v ∈ R, z v := by
    intro k
    have hz0 : 0 ≤ ∑ v ∈ R, z v := sum_nonneg fun v _ => hz v
    induction k with
    | zero => rw [hY0]; simpa using hz0
    | succ k ih =>
      have h1 : ∑ v ∈ R, ∑ w ∈ nb H v R, Y k w ≤ M * ∑ w ∈ R, Y k w := by
        have h2 : ∑ v ∈ R, ∑ w ∈ nb H v R, Y k w = ∑ w ∈ R, ∑ v ∈ nb H w R, Y k w :=
          sum_comm' fun v w => by simp only [mem_nb]; rw [H.adj_comm]; tauto
        rw [h2, mul_sum]
        refine sum_le_sum fun w hw => ?_
        rw [sum_const, nsmul_eq_mul]
        have h3 := (card_le_card (nb_mono H w (subset_univ R))).trans (hdeg w hw)
        have := hpos k w
        gcongr
      rw [hYs]
      simp only [T]
      rw [sum_add_distrib, ← sum_div]
      have h3 : (∑ v ∈ R, ∑ w ∈ nb H v R, Y k w) / (2 * M) ≤ ∑ v ∈ R, z v := by
        rw [div_le_iff₀ hM']
        have : (M : ℝ) * ∑ w ∈ R, Y k w ≤ M * (2 * ∑ v ∈ R, z v) := by gcongr
        linarith
      linarith
  have hbdd : ∀ v ∈ R, BddAbove (Set.range fun k => Y k v) := fun v hv =>
    ⟨2 * ∑ v ∈ R, z v, by
      rintro _ ⟨k, rfl⟩
      exact (single_le_sum (fun v _ => hpos k v) hv).trans (hsum k)⟩
  refine ⟨fun v => ⨆ k, Y k v, fun v hv => ?_, fun v hv w hw hvw => ?_, ?_⟩
  · refine le_trans ?_ (le_ciSup (hbdd v hv) 1)
    rw [hYs, hY0]; simp [T]
  · refine ciSup_le fun k => ?_
    have h1 : Y (k + 1) v ≤ ⨆ k, Y k v := le_ciSup (hbdd v hv) (k + 1)
    have h2 : Y k w / (2 * M) ≤ Y (k + 1) v := by
      rw [hYs]
      have h3 : Y k w ≤ ∑ w ∈ nb H v R, Y k w :=
        single_le_sum (fun w _ => hpos k w) (mem_nb.mpr ⟨hw, hvw⟩)
      have h4 := div_le_div_of_nonneg_right h3 hM'.le
      have h5 := hz v
      simp only [T]; linarith
    rw [div_le_iff₀ hM'] at h2
    calc Y k w ≤ Y (k + 1) v * (2 * M) := h2
      _ ≤ (⨆ k, Y k v) * (2 * M) := by gcongr
      _ = _ := by ring
  · exact le_of_tendsto' (tendsto_finsetSum R fun v hv =>
      tendsto_atTop_ciSup (hmono v) (hbdd v hv)) hsum

/-- **The special set.** The set `X` of vertices of large weight is closed up in decreasing order of
the weight. In the resulting order `pos` every vertex of `E` has at most `5d` earlier neighbours,
and `pos v` times the weight of `v` is at most twice the total weight of `X`. -/
lemma exists_special (hH : DegenerateLE H d) (hd : 1 ≤ d) (R : Finset W) {lam : W → ℝ}
    (hpos : ∀ v, 0 ≤ lam v) (X : Finset W) (hXR : X ⊆ R)
    (hX : ∀ v ∈ R, v ∉ X → ∀ x ∈ X, lam v ≤ lam x) :
    ∃ (E : Finset W) (pos : W → ℕ), X ⊆ E ∧ E ⊆ R ∧ Set.InjOn pos E ∧ (∀ v ∈ E, pos v < #E) ∧
      (∀ v ∈ E, #{w ∈ E | H.Adj v w ∧ pos w < pos v} ≤ 5 * d) ∧
      (∀ v ∈ E, pos v * lam v ≤ 2 * ∑ x ∈ X, lam x) ∧
      (∀ v ∈ R, v ∉ E → #(nb H v E) < 4 * d) := by
  obtain ⟨ρ, ρ1, ρ2, ρ3⟩ := exists_rank hH
  have key : ∀ k, ∀ X : Finset W, #X = k → X ⊆ R → (∀ v ∈ R, v ∉ X → ∀ x ∈ X, lam v ≤ lam x) →
      ∃ (E : Finset W) (pos : W → ℕ), X ⊆ E ∧ E ⊆ R ∧ Set.InjOn pos E ∧ (∀ v ∈ E, pos v < #E) ∧
        (∀ v ∈ E, #{w ∈ E | H.Adj v w ∧ pos w < pos v} ≤ 5 * d) ∧
        (∀ v ∈ E, pos v * lam v ≤ 2 * ∑ x ∈ X, lam x) ∧
        (∀ v ∈ R, v ∉ E → #(nb H v E) < 4 * d) ∧ 8 * d * #E ≤ degsum H E + 8 * d * k := by
    intro k
    induction k with
    | zero =>
      intro X hX0 _ _
      rw [card_eq_zero] at hX0
      subst hX0
      exact ⟨∅, fun _ => 0, by simp, by simp, by simp, by simp, by simp, by simp,
        fun v _ _ => by simp [nb]; omega, by simp⟩
    | succ k ih =>
      intro X hXk hXR hX
      obtain ⟨x, hx, hmin⟩ := exists_min_image X lam (card_pos.mp (by omega))
      have hX' : ∀ v ∈ R, v ∉ X.erase x → ∀ y ∈ X.erase x, lam v ≤ lam y := by
        intro v hvR hv y hy
        by_cases hvx : v = x
        · rw [hvx]; exact hmin y (mem_of_mem_erase hy)
        · exact hX v hvR (fun h => hv (mem_erase.mpr ⟨hvx, h⟩)) y (mem_of_mem_erase hy)
      obtain ⟨E, pos, e1, e2, e3, e4, e5, e6, e7, e8⟩ := ih (X.erase x)
        (by rw [card_erase_of_mem hx]; omega) ((erase_subset _ _).trans hXR) hX'
      have hsum : ∑ y ∈ X.erase x, lam y ≤ ∑ y ∈ X, lam y :=
        sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun v _ _ => hpos v
      have hins : 8 * d * #(insert x E) ≤ degsum H (insert x E) + 8 * d * (k + 1) := by
        by_cases hxE : x ∈ E
        · rw [insert_eq_of_mem hxE]; nlinarith
        · rw [card_insert_of_notMem hxE, degsum_insert H hxE]; nlinarith
      obtain ⟨E', f1, f2, f3, f4⟩ := exists_closure H d (R := R)
        (insert_subset (hXR hx) e2) hins
      have hEE' : E ⊆ E' := (subset_insert _ _).trans f1
      have hcardE' := card_closure_le hH hd f3
      set rkn : W → ℕ := fun v => #{w ∈ E' \ E | ρ w < ρ v}
      have hrkn : ∀ v ∈ E' \ E, rkn v < #(E' \ E) := fun v hv =>
        card_lt_card ⟨filter_subset _ _, fun h => by
          have := (mem_filter.mp (h hv)).2; omega⟩
      have hrmono : ∀ v ∈ E' \ E, ∀ w, ρ v < ρ w → rkn v < rkn w := fun v hv w hvw =>
        card_lt_card ⟨fun u hu => mem_filter.mpr ⟨(mem_filter.mp hu).1,
          (mem_filter.mp hu).2.trans hvw⟩, fun h => by
          have := (mem_filter.mp (h (mem_filter.mpr ⟨hv, hvw⟩))).2; omega⟩
      have hcs := card_sdiff_add_card_eq_card hEE'
      have hnew : ∀ v, v ∉ E → (if v ∈ E then pos v else #E + rkn v) = #E + rkn v :=
        fun v hv => ite_eq_right hv
      have hold : ∀ v, v ∈ E → (if v ∈ E then pos v else #E + rkn v) = pos v :=
        fun v hv => ite_eq_left hv
      refine ⟨E', fun v => if v ∈ E then pos v else #E + rkn v, ?_, f2, ?_, ?_, ?_, ?_, f4, f3⟩
      · intro y hy
        by_cases hyx : y = x
        · rw [hyx]; exact f1 (mem_insert_self _ _)
        · exact hEE' (e1 (mem_erase.mpr ⟨hyx, hy⟩))
      · intro v hv w hw hvw
        simp only at hvw
        by_cases hvE : v ∈ E <;> by_cases hwE : w ∈ E
        · rw [hold v hvE, hold w hwE] at hvw; exact e3 hvE hwE hvw
        · rw [hold v hvE, hnew w hwE] at hvw; have := e4 v hvE; omega
        · rw [hnew v hvE, hold w hwE] at hvw; have := e4 w hwE; omega
        · rw [hnew v hvE, hnew w hwE] at hvw
          have hv' : v ∈ E' \ E := mem_sdiff.mpr ⟨hv, hvE⟩
          have hw' : w ∈ E' \ E := mem_sdiff.mpr ⟨hw, hwE⟩
          rcases lt_trichotomy (ρ v) (ρ w) with h | h | h
          · have := hrmono v hv' w h; omega
          · exact ρ1 h
          · have := hrmono w hw' v h; omega
      · intro v hv
        simp only
        by_cases hvE : v ∈ E
        · rw [hold v hvE]; exact (e4 v hvE).trans_le (card_le_card hEE')
        · rw [hnew v hvE]; have := hrkn v (mem_sdiff.mpr ⟨hv, hvE⟩); omega
      · intro v hv
        simp only
        by_cases hvE : v ∈ E
        · refine (card_le_card fun w hw => ?_).trans (e5 v hvE)
          obtain ⟨_, h1, h2⟩ := mem_filter.mp hw
          rw [hold v hvE] at h2
          by_cases hwE : w ∈ E
          · rw [hold w hwE] at h2; exact mem_filter.mpr ⟨hwE, h1, h2⟩
          · rw [hnew w hwE] at h2; have := e4 v hvE; omega
        · have h1 := e7 v (f2 hv) hvE
          have h2 := ρ3 v
          have h3 : ({w ∈ E' | H.Adj v w ∧ (if w ∈ E then pos w else #E + rkn w) <
              if v ∈ E then pos v else #E + rkn v} : Finset W) ⊆
              nb H v E ∪ ({w | H.Adj v w ∧ ρ w < ρ v} : Finset W) := by
            intro w hw
            obtain ⟨hwE', h1, h2⟩ := mem_filter.mp hw
            by_cases hwE : w ∈ E
            · exact mem_union_left _ (mem_nb.mpr ⟨hwE, h1⟩)
            · rw [hnew v hvE, hnew w hwE] at h2
              refine mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h1, ?_⟩)
              by_contra hcon
              rcases (not_lt.mp hcon).lt_or_eq with h | h
              · have := hrmono v (mem_sdiff.mpr ⟨hv, hvE⟩) w h; omega
              · rw [ρ1 h] at h1; exact H.irrefl h1
          have h4 := (card_le_card h3).trans (card_union_le _ _)
          omega
      · intro v hv
        simp only
        by_cases hvE : v ∈ E
        · rw [hold v hvE]; have := e6 v hvE; linarith
        · rw [hnew v hvE]
          have h1 : #E + rkn v ≤ 2 * (k + 1) := by
            have := hrkn v (mem_sdiff.mpr ⟨hv, hvE⟩); omega
          have h2 : lam v ≤ lam x := by
            by_cases hvX : v ∈ X
            · by_cases hvx : v = x
              · rw [hvx]
              · exact absurd (e1 (mem_erase.mpr ⟨hvx, hvX⟩)) hvE
            · exact hX v (f2 hv) hvX x hx
          have h3 : ((k + 1 : ℕ) : ℝ) * lam x ≤ ∑ y ∈ X, lam y := by
            rw [← hXk, ← nsmul_eq_mul, ← sum_const]
            exact sum_le_sum fun y hy => hmin y hy
          calc ((#E + rkn v : ℕ) : ℝ) * lam v ≤ (2 * (k + 1) : ℕ) * lam x :=
                mul_le_mul (by exact_mod_cast h1) h2 (hpos v) (Nat.cast_nonneg _)
            _ = 2 * ((k + 1 : ℕ) * lam x) := by push_cast; ring
            _ ≤ _ := by linarith
  obtain ⟨E, pos, h1, h2, h3, h4, h5, h6, h7, -⟩ := key _ X rfl hXR hX
  exact ⟨E, pos, h1, h2, h3, h4, h5, h6, h7⟩

end

end SudakovDegenerateRamsey
