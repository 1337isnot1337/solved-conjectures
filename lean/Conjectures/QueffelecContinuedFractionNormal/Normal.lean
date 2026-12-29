import Conjectures.QueffelecContinuedFractionNormal.Key
import Conjectures.QueffelecContinuedFractionNormal.Step
import Mathlib.Topology.Order.IntermediateValue

/-!
# From controlled words to a normal continued fraction

An irrational point between the endpoints of a cylinder starts with the word of the cylinder. If
its continued fraction is a concatenation of long words with small prefix discrepancy, then the
continued fraction is normal.
-/

namespace QueffelecContinuedFractionNormal

open Filter Topology Set

theorem ev_rat (W : List ℕ) (q : ℚ) : ∃ q' : ℚ, ev W q = q' := by
  induction W with
  | nil => exact ⟨q, rfl⟩
  | cons a W ih =>
    obtain ⟨r, hr⟩ := ih
    exact ⟨(a + r)⁻¹, by rw [ev_cons, hr]; push_cast; rfl⟩

/-- An irrational point between the two endpoints of a word lies in the cylinder of the word. -/
theorem mem_cyl_of_Icc {W : List ℕ} (hW : Pos W) {x : ℝ} (hx : Irrational x)
    (h : x ∈ Icc (ev W 0) (ev W 1)) : x ∈ cyl W := by
  have hc : ContinuousOn (ev W) (Icc 0 1) := by
    have h1 : ContinuousOn (fun t : ℝ => (num W + num' W * t) / (den W + den' W * t)) (Icc 0 1) := by
      refine ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht => ?_
      have h1 : (0 : ℝ) < den W := by exact_mod_cast den_pos hW
      have := ht.1
      positivity
    exact h1.congr fun t ht => ev_eq hW ht.1
  obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc zero_le_one hc h
  have hti : Irrational t := by
    rintro ⟨q, rfl⟩
    obtain ⟨q', hq'⟩ := ev_rat W q
    exact hx ⟨q', hq'.symm⟩
  rw [cyl_eq hW]
  exact ⟨t, ⟨lt_of_le_of_ne ht.1 hti.ne_zero.symm, lt_of_le_of_ne ht.2 hti.ne_one, hti⟩, rfl⟩

theorem partialQuotient_eq {x : ℝ} (hx : x ∈ Irr) (i : ℕ) : partialQuotient x i = cf x i := by
  rw [partialQuotient, cf, Int.fract_eq_self.2 ⟨hx.1.le, hx.2.1⟩]

theorem occurs_iff {x : ℝ} (hx : x ∈ Irr) {k : ℕ} (w : Fin k → ℕ) (i : ℕ) :
    Occurs x w i ↔ pre (gauss^[i] x) (List.ofFn w).length = List.ofFn w := by
  rw [List.length_ofFn]
  constructor
  · intro h
    refine List.ext_getElem (by simp) fun n h1 h2 => ?_
    have := h ⟨n, by simpa using h1⟩
    rw [partialQuotient_eq hx, cf_add] at this
    simpa [pre] using this
  · intro h j
    have h1 := congrArg (fun l => l[j.val]?) h
    rw [partialQuotient_eq hx, cf_add]
    simpa [pre] using h1

theorem normalCF_of_disc {x : ℝ} (hx : x ∈ Irr) (h : ∀ w, Pos w → w ≠ [] →
    Tendsto (fun n : ℕ => disc w (pre x n) / n) atTop (𝓝 0)) : NormalCF x := by
  classical
  intro k hk w hw
  set u := List.ofFn w with hu
  have hup : Pos u := by
    intro a ha
    obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 ha
    exact hw j
  have hu0 : u ≠ [] := by
    intro h0
    have : u.length = k := by simp [hu]
    rw [h0] at this
    simp at this; omega
  have h1 := h u hup hu0
  have h3 : Tendsto (fun n : ℕ => (u.length : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h4 := h1.add_const (gm u)
  have h5 := (h1.add h3).add_const (gm u)
  rw [zero_add] at h4
  rw [zero_add, zero_add] at h5
  have hg : gm u = |Real.log (1 + endpoint w 1) - Real.log (1 + endpoint w 0)| / Real.log 2 := rfl
  rw [← hg]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h4 h5 ?_ ?_ <;>
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    obtain ⟨b1, b2⟩ := cnt_pre_bounds (w := u) x n
    have e : ((Finset.range n).filter fun i => Occurs x w i) =
        (Finset.range n).filter fun i => pre (gauss^[i] x) u.length = u :=
      Finset.filter_congr fun i _ => occurs_iff hx w i
    rw [disc, length_pre]
    have b1' : (cnt u (pre x n) : ℝ) ≤ ((Finset.range n).filter fun i => Occurs x w i).card := by
      rw [e]; exact_mod_cast b1
    have b2' : (((Finset.range n).filter fun i => Occurs x w i).card : ℝ) ≤
        cnt u (pre x n) + u.length := by
      rw [e]; exact_mod_cast b2
    have e2 : (cnt u (pre x n) - n * gm u : ℝ) / n = cnt u (pre x n) / n - gm u := by
      field_simp
    rw [e2]
    first
    | (rw [sub_add_cancel]; gcongr)
    | (rw [sub_add_eq_add_sub, sub_add_cancel, ← add_div]; gcongr)

/-- The tests of stage `j`: nonempty words of length at most `j` with letters from `1` to `j`. -/
def tests (j : ℕ) : Finset (List ℕ) :=
  ((Finset.range (j + 1)).biUnion fun k =>
    (Fintype.piFinset fun _ : Fin k => Finset.Icc 1 j).image List.ofFn).filter fun w => w ≠ []

theorem mem_tests {j : ℕ} {w : List ℕ} :
    w ∈ tests j ↔ w ≠ [] ∧ w.length ≤ j ∧ ∀ a ∈ w, 1 ≤ a ∧ a ≤ j := by
  simp only [tests, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
    Fintype.mem_piFinset, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨k, hk, f, hf, rfl⟩, h0⟩
    refine ⟨h0, by rw [List.length_ofFn]; omega, fun a ha => ?_⟩
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 ha
    exact hf i
  · rintro ⟨h0, h1, h2⟩
    exact ⟨⟨w.length, by omega, w.get, fun i => h2 _ (List.get_mem _ _), List.ofFn_get w⟩, h0⟩

theorem tests_ok (j : ℕ) : ∀ w ∈ tests j, Pos w ∧ w ≠ [] ∧ w.reverse ∈ tests j := by
  intro w hw
  rw [mem_tests] at hw ⊢
  exact ⟨fun a ha => (hw.2.2 a ha).1, hw.1, by simpa using hw.1, by simpa using hw.2.1,
    fun a ha => hw.2.2 a (List.mem_reverse.1 ha)⟩

theorem mem_tests_of_sum {w : List ℕ} (hw : Pos w) (h0 : w ≠ []) {j : ℕ} (hj : w.length + w.sum ≤ j) :
    w ∈ tests j :=
  mem_tests.2 ⟨h0, by omega, fun a ha => ⟨hw a ha, by have := List.le_sum_of_mem ha; omega⟩⟩

theorem exists_stage {L : ℕ → ℕ} (hL : ∀ n, ∃ i, n ≤ i ∧ n < L i) {J n : ℕ} (h : L J ≤ n) :
    ∃ j, J ≤ j ∧ L j ≤ n ∧ n < L (j + 1) := by
  classical
  have hex : ∃ i, J ≤ i ∧ n < L i := by
    obtain ⟨i, h1, h2⟩ := hL (max J n)
    exact ⟨i, by omega, by omega⟩
  have h1 := Nat.find_spec hex
  have h0 : Nat.find hex ≠ J := by
    intro h2; rw [h2] at h1; omega
  refine ⟨Nat.find hex - 1, by omega, ?_, by rw [Nat.sub_add_cancel (by omega)]; exact h1.2⟩
  have := Nat.find_min hex (by omega : Nat.find hex - 1 < _)
  by_contra hc
  exact this ⟨by omega, by omega⟩

/-- Concatenations of long controlled words give normal continued fractions. -/
theorem normal_of_ctl {x : ℝ} (hx : x ∈ Irr) {W B : ℕ → List ℕ} {K : ℕ → ℕ}
    (hpre : ∀ j, pre x (W j).length = W j) (hs : ∀ j, W (j + 1) = W j ++ B j)
    (hB : ∀ j, Ctl (tests j) (1 / (j + 1)) (K j) (B j))
    (hl : ∀ j, (j + 1) * ((W j).length + K j + K (j + 1) + j + 1) ≤ (B j).length) : NormalCF x := by
  refine normalCF_of_disc hx fun w hw h0 => ?_
  have hlen : ∀ j, (W (j + 1)).length = (W j).length + (B j).length := fun j => by
    rw [hs, List.length_append]
  have hgrow : ∀ j, j + 1 ≤ (B j).length := fun j => by
    refine le_trans ?_ (hl j)
    exact (Nat.le_mul_of_pos_right _ (by omega))
  have hlj : ∀ j, j ≤ (W j).length := by
    intro j
    induction j with
    | zero => omega
    | succ j ih => have := hlen j; have := hgrow j; omega
  have hbd : ∀ j, w.length + w.sum ≤ j → ((W j).length : ℝ) + K j + K (j + 1) + w.length ≤
      (B j).length / (j + 1) := by
    intro j hj
    rw [le_div_iff₀ (by positivity)]
    have h1 : ((j + 1 : ℝ)) * ((W j).length + K j + K (j + 1) + j + 1) ≤ (B j).length := by
      exact_mod_cast hl j
    have h2 : (w.length : ℝ) ≤ j := by exact_mod_cast (by omega : w.length ≤ j)
    have h3 : ((W j).length + K j + K (j + 1) + w.length : ℝ) * (j + 1) ≤
        ((W j).length + K j + K (j + 1) + j + 1) * (j + 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hD : ∀ j, w.length + w.sum ≤ j →
      |disc w (W (j + 1))| ≤ 2 * ((B j).length / (j + 1)) := by
    intro j hj
    have h1 := abs_disc_append w (W j) (B j)
    have h2 := abs_disc_le hw (W j)
    have h3 := hB j (B j) (List.prefix_refl _) w (mem_tests_of_sum hw h0 hj)
    have h4 := hbd j hj
    have h5 : (0 : ℝ) ≤ K (j + 1) := by positivity
    rw [← hs] at h1
    rw [abs_le] at h1 h2 h3 ⊢
    have h6 : 1 / ((j : ℝ) + 1) * (B j).length = (B j).length / (j + 1) := by ring
    rw [h6] at h3
    constructor <;> linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨J0, hJ0⟩ := exists_nat_gt (4 / ε)
  set J := J0 + (w.length + w.sum) with hJ
  refine ⟨(W (J + 1)).length, fun n hn => ?_⟩
  obtain ⟨i, hi1, hi2, hi3⟩ := exists_stage (L := fun j => (W j).length)
    (fun n => ⟨n + 1, by omega, by have := hlj (n + 1); omega⟩) hn
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ i)
  have hn0 : (0 : ℝ) < n := by
    have := hlj (j + 1)
    exact_mod_cast (by omega : 0 < n)
  obtain ⟨Y, hY⟩ : W (j + 1) <+: pre x n := by
    rw [← hpre (j + 1), ← take_pre x hi2]; exact List.take_prefix _ _
  have hYB : Y <+: B (j + 1) := by
    have h1 : W (j + 1) ++ Y <+: W (j + 1) ++ B (j + 1) := by
      rw [hY, ← hs, ← hpre (j + 1 + 1), ← take_pre x hi3.le]; exact List.take_prefix _ _
    exact (List.prefix_append_right_inj _).1 h1
  have hYn : (W (j + 1)).length + Y.length = n := by
    rw [← List.length_append, hY, length_pre]
  have hYn' : ((W (j + 1)).length : ℝ) + Y.length = n := by exact_mod_cast hYn
  have a1 := abs_disc_append w (W (j + 1)) Y
  have a2 := hD j (by omega)
  have a3 := hB (j + 1) Y hYB w (mem_tests_of_sum hw h0 (by omega))
  have a4 := hbd j (by omega)
  have a5 : ((B j).length : ℝ) / (j + 1) ≤ (W (j + 1)).length / (j + 1) := by
    have : ((B j).length : ℝ) ≤ (W (j + 1)).length := by
      exact_mod_cast (by rw [hlen]; omega : (B j).length ≤ (W (j + 1)).length)
    gcongr
  have a6 : 1 / (((j + 1 : ℕ) : ℝ) + 1) * Y.length ≤ Y.length / (j + 1) := by
    rw [one_div_mul_eq_div]
    push_cast
    gcongr
    linarith
  have a7 : ((W (j + 1)).length : ℝ) / (j + 1) + Y.length / (j + 1) = n / (j + 1) := by
    rw [← add_div, hYn']
  have a8 : (0 : ℝ) ≤ (W j).length := by positivity
  have a9 : (0 : ℝ) ≤ K j := by positivity
  have a10 : (0 : ℝ) ≤ Y.length / (j + 1) := by positivity
  rw [hY] at a1
  have a11 : |disc w (pre x n)| ≤ 4 * (n / (j + 1)) := by
    rw [abs_le] at a1 a2 a3 ⊢
    constructor <;> linarith
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hn0, div_lt_iff₀ hn0]
  refine a11.trans_lt ?_
  rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
  have b1 : (J0 : ℝ) ≤ j := by exact_mod_cast (by omega : J0 ≤ j)
  rw [div_lt_iff₀ hε] at hJ0
  have b2 : 4 < ε * (j + 1) := by nlinarith
  calc 4 * (n : ℝ) < ε * (j + 1) * n := by gcongr
    _ = _ := by ring

end QueffelecContinuedFractionNormal
