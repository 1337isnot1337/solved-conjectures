import Conjectures.LimitShapeChain
import Conjectures.LimitShapeSearch

/-!
# The lower certificate

A tile is bad if some path from it to the boundary of its box is cheap compared with a gauge. If
the probability of a bad tile is below an explicit bound, then passage times are at least almost
the gauge.
-/

namespace LimitShapes

open MeasureTheory ProbabilityTheory Filter Topology AhlbergHoffman AhlbergHoffman.Shape
open scoped NNReal ENNReal

/-- A subadditive homogeneous function on the lattice between multiples of the sup norm. -/
structure IsGauge (h : ℤ × ℤ → ℚ≥0) (a b : ℚ≥0) : Prop where
  add_le : ∀ x y, h (x + y) ≤ h x + h y
  nsmul : ∀ (n : ℕ) x, h (n • x) = n * h x
  lower : ∀ x, a * supNorm x ≤ h x
  upper : ∀ x, h x ≤ b * supNorm x

/-- All lists of at most `n` steps. -/
def stepLists : ℕ → List (List Step)
  | 0 => [[]]
  | n + 1 => [] :: (stepLists n).flatMap fun l =>
      [(true, true), (true, false), (false, true), (false, false)].map fun s => s :: l

theorem mem_stepLists : ∀ {n : ℕ} {l : List Step}, l.length ≤ n → l ∈ stepLists n
  | 0, l, h => by simp [stepLists, List.length_eq_zero_iff.1 (Nat.le_zero.1 h)]
  | n + 1, [], _ => by simp [stepLists]
  | n + 1, s :: l, h => by
    refine List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨l, mem_stepLists (by simpa using h), ?_⟩)
    rcases s with ⟨_ | _, _ | _⟩ <;> simp

/-- The lattice points of `[0, L)²`. -/
def square (L : ℕ) : List (ℤ × ℤ) :=
  (List.range L).flatMap fun a : ℕ => (List.range L).map fun b : ℕ => ((a : ℤ), (b : ℤ))

theorem mem_square {L : ℕ} {x : ℤ × ℤ} (h : InTile L 0 x) : x ∈ square L := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, sub_zero] at h1 h2 h3 h4
  simp only [square, List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨x.1.toNat, by omega, x.2.toNat, by omega, by ext <;> simp <;> omega⟩

/-- The costs of all short paths from a tile to the boundary of its box, with thresholds. -/
def lowList (h : ℤ × ℤ → ℚ≥0) (ρ : ℚ≥0) (L M : ℕ) : List (Cost × ℚ≥0) :=
  (square L).flatMap fun x => ((stepLists ((2 * (M * L) + 1) ^ 2)).filter fun l =>
    decide ((∀ y ∈ verts x l, supNorm y ≤ M * L) ∧ supNorm (pathEnd x l) = M * L)).map fun l =>
      (pathCost x l, ρ * L * h (tile L (pathEnd x l)))

theorem mem_lowList {h : ℤ × ℤ → ℚ≥0} {ρ : ℚ≥0} {L M : ℕ} {y : Cost × ℚ≥0}
    (hy : y ∈ lowList h ρ L M) : ∃ x l, InTile L 0 x ∧ (∀ y ∈ verts x l, supNorm y ≤ M * L) ∧
      supNorm (pathEnd x l) = M * L ∧ y = (pathCost x l, ρ * L * h (tile L (pathEnd x l))) := by
  simp only [lowList, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq] at hy
  obtain ⟨x, hx, l, ⟨-, h1, h2⟩, rfl⟩ := hy
  refine ⟨x, l, ?_, h1, h2, rfl⟩
  simp only [square, List.mem_flatMap, List.mem_map, List.mem_range] at hx
  obtain ⟨a, ha, b, hb, rfl⟩ := hx
  simp only [InTile, Prod.fst_zero, Prod.snd_zero]
  omega

section

variable (h : ℤ × ℤ → ℚ≥0) (ρ : ℚ≥0) (L M : ℕ)

/-- Some path from tile `z` to the boundary of its box is cheap. -/
def Bad (ω : Config) (z : ℤ × ℤ) : Prop :=
  Low (castList (lowList h ρ L M)) (coord (shift (L • z) ω))

variable {h ρ L M}

theorem le_cost_of_not_bad (hL : 0 < L) {ω : Config} {z x : ℤ × ℤ} {l : List Step}
    (hx : InTile L z x) (hv : ∀ y ∈ verts x l, supNorm (y - L • z) ≤ M * L)
    (he : supNorm (pathEnd x l - L • z) = M * L) (hb : ¬ Bad h ρ L M ω z) :
    ((ρ * L * h (tile L (pathEnd x l) - z) : ℚ≥0) : ℝ≥0) ≤ (pathCost x l).eval (coord ω) := by
  by_contra hlt
  refine hb (low_castList_iff.2 ?_)
  set x' := x - L • z with hx'
  have hxe : x = x' + L • z := by simp [hx']
  obtain ⟨p, hp1, hp2⟩ := exists_walk (shift (L • z) ω) l x'
  obtain ⟨l', h1, h2, h3, h4⟩ := exists_steps p.bypass
  have hverts : ∀ y ∈ verts x' l, supNorm y ≤ M * L := by
    intro y hy
    have := hv (y + L • z) (by rw [hxe, verts_add]; exact List.mem_map_of_mem hy)
    simpa using this
  have hsub : ∀ y ∈ verts x' l', supNorm y ≤ M * L := fun y hy =>
    hverts y (by rw [h2] at hy; rw [← hp2]; exact p.support_bypass_subset_support hy)
  have hendx : pathEnd x l = pathEnd x' l + L • z := by rw [hxe, pathEnd_add]
  have hend' : pathEnd x' l' = pathEnd x l - L • z := by rw [h1, hendx, add_sub_cancel_right]
  have hlen : l'.length ≤ (2 * (M * L) + 1) ^ 2 := by
    rw [← card_box, h3]
    have hn := p.bypass_isPath.support_nodup
    have : p.bypass.support.toFinset ⊆ box (M * L) := fun y hy =>
      mem_box (hsub y (by rw [h2]; exact List.mem_toFinset.1 hy))
    have := Finset.card_le_card this
    rw [List.toFinset_card_of_nodup hn, SimpleGraph.Walk.length_support] at this
    omega
  have htile : tile L (pathEnd x' l') = tile L (pathEnd x l) - z := by
    rw [hend']
    have := tile_add hL (pathEnd x l - L • z) z
    rw [sub_add_cancel] at this
    rw [this, add_sub_cancel_right]
  refine ⟨(pathCost x' l', ρ * L * h (tile L (pathEnd x' l'))), ?_, ?_⟩
  · refine List.mem_flatMap.2 ⟨x', mem_square ?_, List.mem_map.2 ⟨l', ?_, rfl⟩⟩
    · obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hx
      simp only [InTile, hx', Prod.fst_zero, Prod.snd_zero, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd]
      simp only [nsmul_eq_mul]
      omega
    · refine List.mem_filter.2 ⟨mem_stepLists hlen, decide_eq_true ⟨hsub, ?_⟩⟩
      rw [hend', he]
  · rw [htile]
    refine le_trans ?_ (not_le.1 hlt).le
    rw [h4]
    have hle : walkCost (shift (L • z) ω) p.bypass ≤ walkCost (shift (L • z) ω) p :=
      (p.darts_bypass_sublist_darts.map _).sum_le_sum (by simp)
    exact hle.trans_eq (by rw [hp1, eval_pathCost_shift, ← hxe])

/-- The edges in the box around a tile. -/
def boxEdges (L M : ℕ) (z : ℤ × ℤ) : Set Edge :=
  {e | ∀ u ∈ (e : Sym2 (ℤ × ℤ)), supNorm (u - L • z) ≤ M * L}

theorem dependsOn_bad (z : ℤ × ℤ) :
    DependsOn (· ∈ {ω | Bad h ρ L M ω z}) (boxEdges L M z) := by
  have h0 : DependsOn (fun ω : Config => Low (castList (lowList h ρ L M)) (coord ω))
      {e : Edge | ∀ u ∈ (e : Sym2 (ℤ × ℤ)), supNorm u ≤ M * L} := by
    intro ω ω' hω
    refine propext ?_
    simp only [low_castList_iff]
    refine exists_congr fun y => and_congr_right fun hy => ?_
    obtain ⟨x, l, -, hv, -, rfl⟩ := mem_lowList hy
    have hw : (pathCost x l).eval (coord ω) = (pathCost x l).eval (coord ω') :=
      Cost.eval_congr _ fun e he => hω (toEdge e) fun u hu => hv _ (mem_edges_pathCost he u hu)
    simp only [hw]
  have h1 := h0.comp_shift (L • z)
  refine h1.mono ?_
  rintro _ ⟨e, he, rfl⟩ u hu
  rw [Bridge.coe_edgeShift, Sym2.mem_map] at hu
  obtain ⟨v, hv, rfl⟩ := hu
  simpa using he v hv

theorem measurableSet_bad (z : ℤ × ℤ) : MeasurableSet {ω | Bad h ρ L M ω z} := by
  have h1 : Measurable (shift (L • z)) := by
    have : (shift (L • z) : Config → Config) = fun ω e => ω (Bridge.edgeShift (L • z) e) :=
      funext fun ω => funext fun e => shift_apply_apply _ _ _
    rw [this]
    exact Measurable.of_eval fun e => measurable_pi_apply _
  exact h1 (measurableSet_low _)

/-- Boxes around distinct tiles with the same residues modulo `2M + 1` have no common edge. -/
theorem disjoint_boxEdges (hL : 0 < L) {z z' : ℤ × ℤ} (hne : z ≠ z')
    (h1 : z.1 % (2 * M + 1) = z'.1 % (2 * M + 1)) (h2 : z.2 % (2 * M + 1) = z'.2 % (2 * M + 1)) :
    Disjoint (boxEdges L M z) (boxEdges L M z') := by
  refine Set.disjoint_left.2 fun e he he' => ?_
  obtain ⟨u, hu⟩ : ∃ u, u ∈ (e : Sym2 (ℤ × ℤ)) := by
    induction (e : Sym2 (ℤ × ℤ)) using Sym2.ind with
    | _ a b => exact ⟨a, Sym2.mem_mk_left a b⟩
  have a1 := supNorm_le_iff.1 (he u hu)
  have a2 := supNorm_le_iff.1 (he' u hu)
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd] at a1 a2
  simp only [nsmul_eq_mul, Nat.cast_mul] at a1 a2
  have hL' : (0 : ℤ) < L := by exact_mod_cast hL
  have key : ∀ a b : ℤ, a % (2 * M + 1) = b % (2 * M + 1) → (L : ℤ) * a - L * b ≤ 2 * (M * L) →
      (L : ℤ) * b - L * a ≤ 2 * (M * L) → a = b := by
    intro a b hab h3 h4
    obtain ⟨c, hc⟩ : (2 * (M : ℤ) + 1) ∣ b - a := Int.ModEq.dvd hab
    have h5 : (L : ℤ) * (b - a) = L * ((2 * M + 1) * c) := by rw [hc]
    have h6 : (L : ℤ) * ((2 * M + 1) * c) < L * (2 * M + 1) := by nlinarith
    have h7 : (L : ℤ) * (-(2 * M + 1)) < L * ((2 * M + 1) * c) := by nlinarith
    have h8 := lt_of_mul_lt_mul_left h6 hL'.le
    have h9 := lt_of_mul_lt_mul_left h7 hL'.le
    have hM : (0 : ℤ) < 2 * M + 1 := by positivity
    have c1 : c < 1 := by nlinarith
    have c2 : -1 < c := by nlinarith
    have : c = 0 := by omega
    rw [this, mul_zero] at hc
    omega
  exact hne (Prod.ext (key _ _ h1 (by linarith [a1.1.1, a2.1.2]) (by linarith [a2.1.1, a1.1.2]))
    (key _ _ h2 (by linarith [a1.2.1, a2.2.2]) (by linarith [a2.2.1, a1.2.2])))

section Prob

variable (ν : Measure ℝ≥0) [IsProbabilityMeasure ν]

theorem law_bad (z : ℤ × ℤ) :
    law ν {ω | Bad h ρ L M ω z} = lowProb ν (lowList h ρ L M) :=
  (measurePreserving_shift (isIIDWeights_law ν) (L • z)).measure_preimage
    (measurableSet_low _).nullMeasurableSet

theorem law_all_bad (hL : 0 < L) (T : Finset (ℤ × ℤ))
    (hT : ∀ z ∈ T, ∀ z' ∈ T, z.1 % (2 * M + 1 : ℤ) = z'.1 % (2 * M + 1) ∧
      z.2 % (2 * M + 1 : ℤ) = z'.2 % (2 * M + 1)) :
    law ν (⋂ z ∈ T, {ω | Bad h ρ L M ω z}) = lowProb ν (lowList h ρ L M) ^ T.card := by
  rw [measure_biInter_eq_prod (isIIDWeights_law ν) T (S := boxEdges L M)
    (fun z hz z' hz' hne => disjoint_boxEdges hL hne (hT z hz z' hz').1 (hT z hz z' hz').2)
    (fun z _ => measurableSet_cylinderEvents_of_dependsOn (measurableSet_bad z)
      (dependsOn_bad z))]
  simp [law_bad]

end Prob

end

end LimitShapes
