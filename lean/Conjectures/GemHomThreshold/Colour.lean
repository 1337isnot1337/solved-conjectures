import Conjectures.GemHomThreshold.Upper

/-!
# The upper bound for large graphs

Every gem-free graph with `n ≥ n₀(ε)` vertices and minimum degree at least `(2/5 + ε)n` is
4-colourable.
-/

namespace GemHomThreshold

open Finset

section

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The deletion argument in Step 1. If a triangle-free `G' ≤ G` has few edges less than `G`, then
`G` has a partition into two parts with few edges inside the parts. -/
theorem partition_of_triangleFree {n d s : ℝ} (hn : n = Fintype.card V) (hn0 : 0 < n)
    (hs : 0 < s) (hs1 : s ≤ 1 / 10) (hd : 2 / 5 + 3 * s < d) (hdeg : d * n ≤ G.minDegree)
    {G' : SimpleGraph V} [DecidableRel G'.Adj] (hle : G' ≤ G)
    (hcard : (G.edgeFinset.card - G'.edgeFinset.card : ℝ) < s ^ 2 * n ^ 2)
    (hfree : G'.CliqueFree 3) : ∃ c : V → Bool, (mono G c : ℝ) ≤ 6 * s * n ^ 2 := by
  have hdegle : ∀ v, G'.degree v ≤ G.degree v := fun v => SimpleGraph.degree_le_of_le hle
  have hsum : ∑ v, ((G.degree v : ℝ) - G'.degree v) ≤ 2 * (s ^ 2 * n ^ 2) := by
    have h1 : (∑ v, (G.degree v : ℝ)) = 2 * G.edgeFinset.card := by
      exact_mod_cast G.sum_degrees_eq_twice_card_edges
    have h2 : (∑ v, (G'.degree v : ℝ)) = 2 * G'.edgeFinset.card := by
      exact_mod_cast G'.sum_degrees_eq_twice_card_edges
    rw [sum_sub_distrib, h1, h2]
    linarith
  -- the vertices that lose many edges
  let D : Finset V := univ.filter fun v => s * n < (G.degree v : ℝ) - G'.degree v
  have hD : (D.card : ℝ) ≤ 2 * s * n := by
    have h1 : (D.card : ℝ) * (s * n) ≤ ∑ v, ((G.degree v : ℝ) - G'.degree v) := by
      rw [← nsmul_eq_mul]
      refine (card_nsmul_le_sum _ _ _ fun v hv => (mem_filter.1 hv).2.le).trans
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ => ?_)
      have : (G'.degree v : ℝ) ≤ G.degree v := by exact_mod_cast hdegle v
      linarith
    have h2 : 0 < s * n := by positivity
    refine le_of_mul_le_mul_right ?_ h2
    linarith
  let W : Set V := {v | v ∉ D}
  let H := G'.induce W
  have hHdeg : ∀ v : W, (2 / 5 : ℝ) * n < H.degree v := by
    intro v
    have h1 : G'.degree v ≤ H.degree v + D.card := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
      have : G'.neighborFinset v ⊆ (H.neighborFinset v).image Subtype.val ∪ D := by
        intro u hu
        rw [SimpleGraph.mem_neighborFinset] at hu
        by_cases huD : u ∈ D
        · exact mem_union_right _ huD
        · refine mem_union_left _ (mem_image.2 ⟨⟨u, huD⟩, ?_, rfl⟩)
          rw [SimpleGraph.mem_neighborFinset]
          exact hu
      exact (card_le_card this).trans ((card_union_le _ _).trans (by gcongr; exact card_image_le))
    have h2 : (G'.degree v : ℝ) ≤ H.degree v + D.card := by exact_mod_cast h1
    have h3 : ¬ s * n < (G.degree v : ℝ) - G'.degree v := fun h =>
      v.2 (mem_filter.2 ⟨mem_univ _, h⟩)
    have h4 : (G.minDegree : ℝ) ≤ G.degree v := by exact_mod_cast G.minDegree_le_degree v
    have h5 : (2 / 5 + 3 * s) * n < d * n := by gcongr
    linarith
  have hcolH : H.Colorable 2 := by
    rcases isEmpty_or_nonempty W with hW | hW
    · exact .of_isEmpty 2
    refine SimpleGraph.colorable_of_cliqueFree_lt_minDegree
      (hfree.comap ⟨(SimpleGraph.Embedding.induce W).toCopy⟩) ?_
    obtain ⟨v, hv⟩ := H.exists_minimal_degree_vertex
    have h1 := hHdeg v
    rw [← hv] at h1
    have h2 : (Fintype.card W : ℝ) ≤ n := by
      rw [hn]; exact_mod_cast Fintype.card_subtype_le _
    refine Nat.div_lt_of_lt_mul ?_
    have : (2 : ℝ) * Fintype.card W < 5 * H.minDegree := by linarith
    exact_mod_cast this
  obtain ⟨col⟩ := hcolH
  let c : V → Bool := fun v => if h : v ∈ W then decide (col ⟨v, h⟩ = 0) else true
  refine ⟨c, ?_⟩
  have hsame : ∀ v, ((same G c v).card : ℝ) ≤
      ((G.degree v : ℝ) - G'.degree v) + D.card + if v ∈ D then n else 0 := by
    intro v
    have hv0 : (0 : ℝ) ≤ (G.degree v : ℝ) - G'.degree v := by
      have : (G'.degree v : ℝ) ≤ G.degree v := by exact_mod_cast hdegle v
      linarith
    by_cases hv : v ∈ D
    · have : ((same G c v).card : ℝ) ≤ n := by rw [hn]; exact_mod_cast card_le_univ _
      rw [ite_eq_left hv]
      have : (0 : ℝ) ≤ D.card := Nat.cast_nonneg _
      linarith
    · rw [ite_eq_right hv, add_zero]
      have hsub : same G c v ⊆ (G.neighborFinset v \ G'.neighborFinset v) ∪ D := by
        intro u hu
        simp only [same, mem_filter, mem_univ, true_and] at hu
        by_cases huD : u ∈ D
        · exact mem_union_right _ huD
        refine mem_union_left _ (mem_sdiff.2 ⟨by simpa using hu.1, fun h => ?_⟩)
        rw [SimpleGraph.mem_neighborFinset] at h
        have hne : col ⟨v, hv⟩ ≠ col ⟨u, huD⟩ := col.valid (show H.Adj ⟨v, hv⟩ ⟨u, huD⟩ from h)
        have h2 := hu.2
        have hvW : v ∈ W := hv
        have huW : u ∈ W := huD
        simp only [c, dite_eq_left huW, dite_eq_left hvW, decide_eq_decide] at h2
        omega
      have h1 := (card_le_card hsub).trans (card_union_le _ _)
      have h2 : G'.neighborFinset v ⊆ G.neighborFinset v := fun u hu => by
        rw [SimpleGraph.mem_neighborFinset] at hu ⊢; exact hle hu
      rw [card_sdiff_of_subset h2, SimpleGraph.card_neighborFinset_eq_degree,
        SimpleGraph.card_neighborFinset_eq_degree] at h1
      have h3 : ((same G c v).card : ℝ) ≤ ((G.degree v - G'.degree v : ℕ) : ℝ) + D.card := by
        exact_mod_cast h1
      rwa [Nat.cast_sub (hdegle v)] at h3
  calc (mono G c : ℝ) = ∑ v, ((same G c v).card : ℝ) := by unfold mono; push_cast; rfl
    _ ≤ _ := sum_le_sum fun v _ => hsame v
    _ = ∑ v, ((G.degree v : ℝ) - G'.degree v) + n * D.card + D.card * n := by
        rw [sum_add_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← hn,
          sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
    _ ≤ 2 * (s ^ 2 * n ^ 2) + n * (2 * s * n) + (2 * s * n) * n := by gcongr
    _ ≤ 6 * s * n ^ 2 := by nlinarith [mul_pos hs (pow_pos hn0 2)]

/-- Steps 2 to 4 for a partition with the fewest edges inside the parts. -/
theorem same_card_le_one (hG : gem.Free G) {n ε : ℝ} (hn : n = Fintype.card V) (hε : 0 < ε)
    (hε1 : ε < 1 / 10) (hnε : 10 / ε ≤ n) (hdeg : (2 / 5 + ε) * n ≤ G.minDegree)
    (c : V → Bool) (hmin : ∀ c', mono G c ≤ mono G c') (hc : (mono G c : ℝ) ≤ ε ^ 2 / 5 * n ^ 2)
    (v : V) : (same G c v).card ≤ 1 := by
  have hnε' : 10 ≤ n * ε := (div_le_iff₀ hε).1 hnε
  have hn0 : 0 < n := by nlinarith
  have hdegv : ∀ u, (2 / 5 + ε) * n ≤ (same G c u).card + (other G c u).card := by
    intro u
    have h1 : (G.minDegree : ℝ) ≤ G.degree u := by exact_mod_cast G.minDegree_le_degree u
    rw [← same_add_other G c u] at h1
    push_cast at h1
    linarith
  have hother : ∀ u, ((other G c u).card : ℝ) ≤ (part c (!c u)).card := fun u => by
    exact_mod_cast card_le_card (other_subset G c u)
  have hparts : ∀ b, ((part c b).card : ℝ) + (part c (!b)).card = n := fun b => by
    rw [hn]; exact_mod_cast card_part c b
  -- a large part has a vertex with few neighbours in it
  have havg : ∀ b, ∀ t > 0, t * n ≤ (part c b).card →
      (2 / 5 + ε - ε ^ 2 / 5 / t) * n ≤ (part c (!b)).card := by
    intro b t ht hb
    have hpos : (0 : ℝ) < (part c b).card := lt_of_lt_of_le (by positivity) hb
    obtain ⟨u, hu, hle⟩ := exists_same_le G c b (card_pos.1 (by exact_mod_cast hpos))
    have hle' : ((part c b).card : ℝ) * (same G c u).card ≤ mono G c := by exact_mod_cast hle
    have h1 : t * n * (same G c u).card ≤ ε ^ 2 / 5 * n ^ 2 :=
      (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _)).trans (hle'.trans hc)
    have h2 : ((same G c u).card : ℝ) ≤ ε ^ 2 / 5 / t * n := by
      refine le_of_mul_le_mul_left (h1.trans_eq ?_) (show 0 < t * n by positivity)
      field_simp
    have h3 := hdegv u
    have h4 := hother u
    rw [(by simpa [part] using hu : c u = b)] at h4
    linarith
  -- Step 2: both parts are large
  have hlarge : ∀ b, (2 / 5 + ε - ε ^ 2 / 2) * n ≤ (part c b).card := by
    have aux : ∀ b, 1 / 2 * n ≤ (part c b).card →
        (2 / 5 + ε - ε ^ 2 / 2) * n ≤ (part c b).card ∧
        (2 / 5 + ε - ε ^ 2 / 2) * n ≤ (part c (!b)).card := by
      intro b hb
      have h1 := havg b _ (by norm_num) hb
      have h2 : (2 / 5 : ℝ) * n ≤ (part c (!b)).card := by
        refine le_trans ?_ h1
        gcongr
        nlinarith
      have h3 := havg (!b) _ (by norm_num) h2
      rw [Bool.not_not] at h3
      refine ⟨le_trans (by gcongr ?_ * n; linarith) h3, le_trans (by gcongr ?_ * n; nlinarith) h1⟩
    intro b
    by_cases hb : 1 / 2 * n ≤ (part c b).card
    · exact (aux b hb).1
    · have := hparts b
      have := (aux (!b) (by linarith)).2
      rwa [Bool.not_not] at this
  -- Step 3: every vertex has few neighbours in its own part
  have hthree : ∀ u, ((same G c u).card : ℝ) < ε * n := by
    intro u
    by_contra! hx
    have hxy : ((same G c u).card : ℝ) ≤ (other G c u).card := by
      exact_mod_cast same_le_other G c hmin u
    have hcount : ∀ (b : Bool) (S T : Finset V), (∀ w ∈ S, G.Adj u w ∧ c w = b) →
        (∀ w ∈ T, G.Adj u w ∧ c w = !b) → ε * n ≤ S.card →
        (2 / 5 + ε) * n - (ε / 5 * n + 1 / ε) ≤ (part c (!b)).card - T.card := by
      intro b S T hS hT hSn
      have h1 := step_three_count G c hG u hS hT G.minDegree_le_degree
      have h2 : (S.card : ℝ) * G.minDegree + S.card * T.card ≤
          mono G c + Fintype.card V + S.card * (part c (!b)).card := by exact_mod_cast h1
      rw [← hn] at h2
      have hS0 : (0 : ℝ) < S.card := lt_of_lt_of_le (by positivity) hSn
      have h3 : (ε / 5 * n + 1 / ε) * (ε * n) = ε ^ 2 / 5 * n ^ 2 + n := by field_simp
      have h4 : (ε / 5 * n + 1 / ε) * (ε * n) ≤ (ε / 5 * n + 1 / ε) * S.card := by gcongr
      have h5 : (S.card : ℝ) * ((2 / 5 + ε) * n) ≤ S.card * G.minDegree := by gcongr
      refine le_of_mul_le_mul_left ?_ hS0
      linarith
    have h1 := hcount (c u) (same G c u) (other G c u) (fun w hw => (mem_filter.1 hw).2)
      (fun w hw => ⟨(mem_filter.1 hw).2.1, Bool.eq_not.2 (mem_filter.1 hw).2.2⟩) hx
    have h2 := hcount (!c u) (other G c u) (same G c u)
      (fun w hw => ⟨(mem_filter.1 hw).2.1, Bool.eq_not.2 (mem_filter.1 hw).2.2⟩)
      (fun w hw => by simpa using (mem_filter.1 hw).2) (hx.trans hxy)
    rw [Bool.not_not] at h2
    have h3 := hdegv u
    have h4 := hparts (c u)
    have h5 : 1 / ε ≤ n / 10 := by rw [div_le_iff₀ hε]; linarith
    have h6 : 0 < ε * n := by positivity
    linarith
  -- Step 4
  by_contra! hv
  obtain ⟨u, hu, u', hu', hne⟩ := one_lt_card.1 hv
  simp only [same, mem_filter, mem_univ, true_and] at hu hu'
  let P := part c (!c v)
  have hsub : ∀ w, c w = c v → other G c w ⊆ P := fun w hw => by
    have := other_subset G c w
    rwa [hw] at this
  have h1 := card_union_add_card_inter (other G c u) (other G c u')
  have h2 := card_union_add_card_inter (other G c u ∩ other G c u') (other G c v)
  have h3 : (other G c u ∪ other G c u').card ≤ P.card :=
    card_le_card (union_subset (hsub u hu.2) (hsub u' hu'.2))
  have h4 : ((other G c u ∩ other G c u') ∪ other G c v).card ≤ P.card :=
    card_le_card (union_subset (inter_subset_left.trans (hsub u hu.2)) (hsub v rfl))
  have h5 : ((other G c u).card : ℝ) + (other G c u').card + (other G c v).card ≤
      2 * P.card + ((other G c u ∩ other G c u') ∩ other G c v).card := by
    norm_cast; omega
  have h6 : (1 : ℝ) < ((other G c u ∩ other G c u') ∩ other G c v).card := by
    have a1 := hdegv u
    have a2 := hdegv u'
    have a3 := hdegv v
    have b1 := hthree u
    have b2 := hthree u'
    have b3 := hthree v
    have c1 := hparts (c v)
    have c2 := hlarge (c v)
    have c3 : ε ^ 2 * n ≤ 1 / 10 * (n * ε) := by
      have := mul_le_mul_of_nonneg_right hε1.le (show 0 ≤ n * ε by positivity)
      linarith
    change _ + (P.card : ℝ) = n at c1
    linarith
  obtain ⟨b, hb, b', hb', hbb⟩ := one_lt_card.1 (by exact_mod_cast h6)
  simp only [other, mem_inter, mem_filter, mem_univ, true_and] at hb hb'
  refine (gem_free_iff G).1 hG ⟨v, u, b, u', b', hu.1, hb.2.1, hu'.1, hb'.2.1, hb.1.1.1,
    hb.1.2.1.symm, hb'.1.2.1, hne, hbb, ?_⟩
  rintro rfl
  exact hb'.2.2 hu.2

end

/-- For `0 < ε < 1/10`, all large gem-free graphs with minimum degree at least `(2/5 + ε)n` are
4-colourable. -/
theorem colorable_of_small {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1 / 10) : ∃ n₀ : ℕ, ∀ (V : Type)
    [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj], gem.Free G → n₀ ≤ Fintype.card V →
      (2 / 5 + ε) * Fintype.card V ≤ G.minDegree → G.Colorable 4 := by
  classical
  let s : ℝ := ε ^ 2 / 30
  have hs : 0 < s := by positivity
  have hs1 : s < ε / 300 := by simp only [s]; nlinarith
  have hrem := SimpleGraph.triangleRemovalBound_pos (ε := s ^ 2) (by positivity)
  obtain ⟨n₁, hn₁⟩ := exists_nat_gt (1 / SimpleGraph.triangleRemovalBound (s ^ 2))
  obtain ⟨n₂, hn₂⟩ := exists_nat_ge (10 / ε)
  refine ⟨max n₁ n₂, fun V _ G _ hG hV hdeg => ?_⟩
  have hV1 : (n₁ : ℝ) ≤ Fintype.card V := by exact_mod_cast (le_max_left _ _).trans hV
  have hV2 : (n₂ : ℝ) ≤ Fintype.card V := by exact_mod_cast (le_max_right _ _).trans hV
  have hn0 : (0 : ℝ) < Fintype.card V :=
    lt_of_lt_of_le (by positivity) (hn₂.trans hV2)
  -- Step 1
  have htri : ((G.cliqueFinset 3).card : ℝ) <
      SimpleGraph.triangleRemovalBound (s ^ 2) * Fintype.card V ^ 3 := by
    have h1 : ((G.cliqueFinset 3).card : ℝ) ≤ Fintype.card V ^ 2 := by
      exact_mod_cast card_triangles G hG
    have h2 := (div_lt_iff₀ hrem).1 (hn₁.trans_le hV1)
    refine h1.trans_lt ?_
    have h3 := mul_lt_mul_of_pos_right h2 (pow_pos hn0 2)
    linarith
  obtain ⟨G', hle, _, hcard, hfree⟩ := SimpleGraph.triangle_removal htri
  obtain ⟨c₀, hc₀⟩ := partition_of_triangleFree G rfl hn0 hs (by linarith)
    (show 2 / 5 + 3 * s < 2 / 5 + ε by linarith) hdeg hle (by push_cast at hcard; exact hcard) hfree
  obtain ⟨c, -, hmin⟩ := exists_min_image (univ : Finset (V → Bool)) (mono G) univ_nonempty
  have hc : (mono G c : ℝ) ≤ ε ^ 2 / 5 * (Fintype.card V : ℝ) ^ 2 := by
    have h1 : (mono G c : ℝ) ≤ mono G c₀ := by exact_mod_cast hmin c₀ (mem_univ _)
    refine h1.trans (hc₀.trans (le_of_eq ?_))
    simp only [s]
    ring
  exact colorable_four G c (same_card_le_one G hG rfl hε hε1 (hn₂.trans hV2) hdeg c
    (fun c' => hmin c' (mem_univ _)) hc)

/-- For every `ε > 0`, every sufficiently large gem-free graph with minimum degree at least
`(2/5 + ε)n` is 4-colourable. -/
theorem large_gem_free_colorable {ε : ℝ} (hε : 0 < ε) : ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj], gem.Free G → n₀ ≤ Fintype.card V →
      (2 / 5 + ε) * Fintype.card V ≤ G.minDegree → G.Colorable 4 := by
  obtain ⟨n₀, h⟩ := colorable_of_small (ε := min ε (1 / 20)) (by positivity)
    (lt_of_le_of_lt (min_le_right _ _) (by norm_num))
  refine ⟨n₀, fun V _ G _ hG hV hdeg => h V G hG hV (le_trans ?_ hdeg)⟩
  gcongr
  exact min_le_left _ _

end GemHomThreshold
