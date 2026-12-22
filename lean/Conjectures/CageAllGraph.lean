import Conjectures.CageAllBasic
import Conjectures.CageGraphResult

/-! Section 1 graph reductions for all four fixed-degree Moore problems under a fixed
additive gap. They give regularity, trivial diagonal entries up to any fixed radius,
nonnegative error matrices with bounded row sums and uniform bounds on `P_j(A)`. -/

namespace MooreGap.Cage.All
open Finset SimpleGraph Filter
open scoped Classical
noncomputable section

private theorem geom_sum_ge_pow {d h : ℕ} (hh : 1 ≤ h) :
    (d - 1) ^ (h - 1) ≤ ∑ j ∈ range h, (d - 1) ^ j := by
  exact single_le_sum (f := fun j => (d - 1) ^ j) (fun _ _ => Nat.zero_le _)
    (mem_range.mpr (by omega))

private theorem pow_eventually_gt (d : ℕ) (hd : 3 ≤ d) (C : ℝ) :
    ∀ᶠ h : ℕ in atTop, C < ((d - 1 : ℕ) : ℝ) ^ (h - 1) := by
  have hz : (1 : ℝ) < ((d - 1 : ℕ) : ℝ) := by
    have : 2 ≤ d - 1 := by omega
    exact_mod_cast (show 1 < d - 1 by omega)
  have h1 := (tendsto_pow_atTop_atTop_of_one_lt hz).comp (tendsto_sub_atTop_nat 1)
  exact h1.eventually_gt_atTop C

/-- Fixed-degree regularity for odd girth under any constant additive gap `C`. -/
theorem regular_of_odd_girth {d : ℕ} (hd : 3 ≤ d) (C : ℝ) :
    ∀ᶠ h : ℕ in atTop, ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, d ≤ G.degree v) → ↑(2 * h + 1 : ℕ) ≤ G.egirth →
      (Fintype.card V : ℝ) < (Walk.M d h : ℝ) + C →
      G.IsRegularOfDegree d := by
  filter_upwards [eventually_ge_atTop 2, pow_eventually_gt d hd C] with h hh hC
    V _ _ _ G _ mind girth near u
  by_contra ne
  have bigger : d + 1 ≤ G.degree u := (mind u).lt_of_ne (Ne.symm ne)
  have low := ((Nat.add_le_add_left (Nat.mul_le_mul_right _ bigger) 1).trans
    (Walk.volume_min mind h u)).trans (Walk.volume_girth girth u)
  rw [add_mul, one_mul] at low
  have hgeom := geom_sum_ge_pow (d := d) (by omega : 1 ≤ h)
  have lowR : (Walk.M d h : ℝ) + ((d - 1 : ℕ) : ℝ) ^ (h - 1) ≤ (Fintype.card V : ℝ) := by
    have : Walk.M d h + (d - 1) ^ (h - 1) ≤ Fintype.card V := by
      unfold Walk.M
      omega
    exact_mod_cast this
  linarith

/-- Fixed-degree regularity for ordinary diameter under any constant additive gap `C`. -/
theorem regular_of_diam {d : ℕ} (hd : 3 ≤ d) (C : ℝ) :
    ∀ᶠ h : ℕ in atTop, ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d) → G.ediam ≤ ↑h →
      (Walk.M d h : ℝ) < (Fintype.card V : ℝ) + C →
      G.IsRegularOfDegree d := by
  filter_upwards [eventually_ge_atTop 2, pow_eventually_gt d hd C] with h hh hC
    V _ _ _ G _ maxd diam near u
  by_contra ne
  have smaller : G.degree u + 1 ≤ d := (maxd u).lt_of_ne ne
  have low := (Walk.volume_diam diam u).trans (Walk.volume_max maxd h u)
  have extra := Nat.mul_le_mul_right (∑ j ∈ range h, (d - 1) ^ j) smaller
  rw [add_mul, one_mul] at extra
  have hgeom := geom_sum_ge_pow (d := d) (by omega : 1 ≤ h)
  have highR : (Fintype.card V : ℝ) + ((d - 1 : ℕ) : ℝ) ^ (h - 1) ≤ (Walk.M d h : ℝ) := by
    have : Fintype.card V + (d - 1) ^ (h - 1) ≤ Walk.M d h := by
      unfold Walk.M
      omega
    exact_mod_cast this
  linarith

/-- Short-cycle / unique-walk exclusion in the ordinary diameter case at fixed degree `d ≥ 3`
and growing diameter `h`: if two distinct reduced walks of length `≤ j` join `u` and `v`,
then prepending all reduced walks of length `k` away from `{p.snd, q.snd}` creates at least
`(d - 1)^k` redundant walks of length `≤ h` whenever `j + k + 1 ≤ h`. -/
theorem diam_unique_short {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d h j k : ℕ}
    (hd : 3 ≤ d) (reg : G.IsRegularOfDegree d) (diam : G.ediam ≤ ↑h)
    (hlen : j + k + 1 ≤ h)
    (near : (Walk.M d h : ℝ) < (Fintype.card V : ℝ) + ((d - 1 : ℕ) : ℝ) ^ k)
    (u v : V) : (Walk.ball G j u v).card ≤ 1 := by
  apply card_le_one.mpr
  intro p hp q hq
  by_contra ne
  have one : 1 ≤ d := by omega
  let S := ((G.neighborFinset u).erase p.snd).erase q.snd
  have hS : 0 < S.card := by
    have : d - 2 ≤ S.card := by
      rw [← reg u, ← card_neighborFinset_eq_degree, show 2 = 1 + 1 from rfl, ← Nat.sub_sub]
      apply le_trans _ pred_card_le_card_erase
      exact Nat.sub_le_sub_right pred_card_le_card_erase _
    omega
  obtain ⟨w, hw⟩ := card_pos.mp hS
  obtain ⟨qdiff, hw⟩ := mem_erase.mp hw
  obtain ⟨pdiff, adj⟩ := mem_erase.mp hw
  have e : G.Adj u w := (G.mem_neighborFinset _ _).mp adj
  obtain ⟨lp, rp⟩ := Walk.mem_ball.mp hp
  obtain ⟨lq, rq⟩ := Walk.mem_ball.mp hq
  -- For each vertex `x`, every walk `t ∈ Walk.away G k u w x` prepends onto BOTH `p` and `q`
  -- to give `2 * tailCount` distinct walks in `Walk.ball G h x v`.
  have fiber_bound (x : V) :
      1 + Walk.tailCount G k u w x ≤ (Walk.ball G h v x).card := by
    by_cases hpos : (Walk.away G k u w x).Nonempty
    · rw [Walk.ball_symm one reg h v x]
      -- Construct two disjoint injections from `Walk.away G k u w x` into `Walk.ball G h x v`
      let fp : G.Walk w x → G.Walk x v := fun t => t.reverse.append (p.cons e.symm)
      let fq : G.Walk w x → G.Walk x v := fun t => t.reverse.append (q.cons e.symm)
      -- Here `t` starts at `w` avoiding `u`, so `t.reverse` ends at `w` avoiding `u`,
      -- and appending `p.cons e.symm : G.Walk w v` (whose first edge is `w -> u -> p.snd`)
      -- is reduced and has length `t.length + p.length + 1 ≤ k + j + 1 ≤ h`.
      have mem_p (t : G.Walk w x) (ht : t ∈ Walk.away G k u w x) :
          fp t ∈ Walk.ball G h x v := by
        obtain ⟨⟨lt, rt⟩, hfst⟩ := Walk.mem_away.mp ht
        refine Walk.mem_ball.mpr ⟨?_, ?_⟩
        · simp only [fp, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse,
            SimpleGraph.Walk.length_cons]
          omega
        · exact Graph.reverse_extend ⟨pdiff.symm, rp⟩ rt
            (by rw [SimpleGraph.Walk.snd_cons]; exact hfst)
      have mem_q (t : G.Walk w x) (ht : t ∈ Walk.away G k u w x) :
          fq t ∈ Walk.ball G h x v := by
        obtain ⟨⟨lt, rt⟩, hfst⟩ := Walk.mem_away.mp ht
        refine Walk.mem_ball.mpr ⟨?_, ?_⟩
        · simp only [fq, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse,
            SimpleGraph.Walk.length_cons]
          omega
        · exact Graph.reverse_extend ⟨qdiff.symm, rq⟩ rt
            (by rw [SimpleGraph.Walk.snd_cons]; exact hfst)
      have inj_p : Set.InjOn fp (Walk.away G k u w x) := by
        intro t1 ht1 t2 ht2 heq
        have l1 := (Walk.mem_away.mp ht1).1
        have l2 := (Walk.mem_away.mp ht2).1
        -- `t1.reverse.length = k = t2.reverse.length`
        have hrev : t1.reverse = t2.reverse :=
          (Graph.split_walk (by simp [l1, l2]) heq).1
        simpa using congrArg SimpleGraph.Walk.reverse hrev
      have inj_q : Set.InjOn fq (Walk.away G k u w x) := by
        intro t1 ht1 t2 ht2 heq
        have l1 := (Walk.mem_away.mp ht1).1
        have l2 := (Walk.mem_away.mp ht2).1
        have hrev : t1.reverse = t2.reverse :=
          (Graph.split_walk (by simp [l1, l2]) heq).1
        simpa using congrArg SimpleGraph.Walk.reverse hrev
      have disj : Disjoint ((Walk.away G k u w x).image fp) ((Walk.away G k u w x).image fq) := by
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        obtain ⟨t1, ht1, rfl⟩ := mem_image.mp hy1
        obtain ⟨t2, ht2, heq⟩ := mem_image.mp hy2
        have l1 := (Walk.mem_away.mp ht1).1
        have l2 := (Walk.mem_away.mp ht2).1
        have htail : q.cons e.symm = p.cons e.symm :=
          (Graph.split_walk (by simp [l1, l2]) heq).2
        exact ne (by simpa using htail.symm)
      have hsub : (Walk.away G k u w x).image fp ∪ (Walk.away G k u w x).image fq ⊆
          Walk.ball G h x v := by
        intro y hy
        rcases mem_union.mp hy with hy | hy
        · obtain ⟨t, ht, rfl⟩ := mem_image.mp hy; exact mem_p t ht
        · obtain ⟨t, ht, rfl⟩ := mem_image.mp hy; exact mem_q t ht
      have hcard := card_le_card hsub
      rw [card_union_of_disjoint disj, card_image_of_injOn inj_p, card_image_of_injOn inj_q] at hcard
      have hcpos : 1 ≤ (Walk.away G k u w x).card := card_pos.mpr hpos
      change 1 + (Walk.away G k u w x).card ≤ _
      omega
    · rw [Walk.tailCount, not_nonempty_iff_eq_empty.mp hpos, card_empty, add_zero]
      exact Walk.diam_one_le diam v x
  have low : Fintype.card V + ∑ x, Walk.tailCount G k u w x ≤ Walk.volume G h v := by
    calc
      _ = ∑ x : V, (1 + Walk.tailCount G k u w x) := by simp [sum_add_distrib]
      _ ≤ _ := sum_le_sum fun x _ => fiber_bound x
  rw [Walk.volume_regular reg] at low
  have htail := Walk.tail_min (d := d) (fun x => (reg x).ge) k e
  have hnat : Walk.M d h < Fintype.card V + (d - 1) ^ k := by exact_mod_cast near
  omega

/-- Case 1 (Odd girth) Section 1 reduction for fixed degree `d ≥ 3` and constant gap `C`. -/
theorem error_of_odd_girth {d : ℕ} (hd : 3 ≤ d) (C : ℝ) (r : ℕ) :
    ∀ᶠ h : ℕ in atTop, ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, d ≤ G.degree v) → ↑(2 * h + 1 : ℕ) ≤ G.egirth →
      (Fintype.card V : ℝ) < (Walk.M d h : ℝ) + C →
      Nonempty (ErrorData G d h r C 1) := by
  filter_upwards [regular_of_odd_girth hd C, eventually_ge_atTop (max 2 (r + 1))]
    with h hreg hh V _ _ _ G _ mind girth near
  have reg := hreg G mind girth near
  have one : 1 ≤ d := by omega
  have hMle : Walk.M d h ≤ Fintype.card V := Walk.moore_girth mind girth
  have hB : Walk.B G h = Walk.P ((d : ℝ) - 1) (G.adjMatrix ℝ) h +
      Walk.P ((d : ℝ) - 1) (G.adjMatrix ℝ) (h - 1) := by
    have hh1 : 1 ≤ h := by omega
    simpa only [Nat.sub_add_cancel hh1] using Walk.polynomial one reg (h - 1)
  refine Nonempty.intro ?_
  refine
    { regular := reg
      s := h
      b := 1
      a := fun _ => -1
      E := E_odd G d h
      form := .odd
      symm := E_odd_isSymm G d h
      comm := E_odd_comm reg h
      nonneg := fun u v => ?_
      integ := E_odd_integ one reg h
      row_sum_le := fun u => ?_
      entry_bound := fun j hj u v => ?_
      diag_trivial := fun j hj u => ?_ }
  · have hle : Walk.B G h u v ≤ 1 := Nat.cast_le_one.mpr (Walk.girth_le_one girth u v)
    change 0 ≤ (1 : ℝ) - Walk.P ((d : ℝ) - 1) (G.adjMatrix ℝ) h u v -
      Walk.P ((d : ℝ) - 1) (G.adjMatrix ℝ) (h - 1) u v
    have hBe := congrFun (congrFun hB u) v
    rw [Matrix.add_apply] at hBe
    linarith
  · have hsum : ∑ v, E_odd G d h u v = (Fintype.card V : ℝ) - (Walk.M d h : ℝ) := by
      have hsub : ∀ v, E_odd G d h u v = 1 - Walk.B G h u v := by
        intro v
        have hBe := congrFun (congrFun hB u) v
        rw [Matrix.add_apply] at hBe
        change (1 : ℝ) - _ - _ = _
        linarith
      simp_rw [hsub, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one,
        Walk.sum_ball reg h u]
    rw [hsum]
    linarith
  · refine ⟨P_nonneg one reg j u v, ?_⟩
    rw [EvenWalk.row_poly one reg]
    have hsub : (EvenWalk.row G j u v).card ≤ (Walk.ball G j u v).card :=
      card_le_card (EvenWalk.row_sub j u v)
    have hg1 : (Walk.ball G j u v).card ≤ 1 :=
      Walk.girth_le_one ((Nat.cast_le.mpr (by omega : 2 * j + 1 ≤ 2 * h + 1)).trans girth) u v
    exact_mod_cast hsub.trans hg1
  · exact Walk.diagonal (k := r + 1) one reg (fun l hl w =>
      Walk.girth_le_one ((Nat.cast_le.mpr (by omega : 2 * l + 1 ≤ 2 * h + 1)).trans girth) w w)
      j (by omega) u

/-- Case 2 (Even girth) Section 1 reduction for fixed degree `d ≥ 3` and constant gap `C`. -/
theorem error_of_even_girth {d : ℕ} (hd : 3 ≤ d) (C : ℝ) (r : ℕ) :
    ∀ᶠ h : ℕ in atTop, ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, d ≤ G.degree v) → ↑(2 * h : ℕ) ≤ G.egirth →
      (Fintype.card V : ℝ) < 2 * (EvenWalk.T d (h - 1) : ℝ) + C →
      Nonempty (ErrorData G d h r ((d : ℝ) * C) 1) := by
  have hz : (1 : ℝ) < (d : ℝ) - 1 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hslack : ∀ᶠ h : ℕ in atTop, C ≤ Graph.slack d (h - 1) := by
    have hgrow : Tendsto (fun h : ℕ => ((h - 1 : ℕ) : ℝ) + 1) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp (tendsto_sub_atTop_nat 1)).atTop_add tendsto_const_nhds
    have hdiv : Tendsto (fun h : ℕ => (((h - 1 : ℕ) : ℝ) + 1) / 2048) atTop atTop :=
      hgrow.atTop_div_const (by norm_num)
    exact ((tendsto_rpow_atTop_of_base_gt_one _ hz).comp hdiv).eventually_ge_atTop C
  filter_upwards [hslack, eventually_ge_atTop (max 9 (r + 1))]
    with h hCs hh V _ _ _ G _ mind girth near
  have one : 1 ≤ d := by omega
  have hm : 8 ≤ h - 1 := by omega
  have h2m : 2 * ((h - 1) + 1) = 2 * h := by omega
  have girth' : ↑(2 * ((h - 1) + 1) : ℕ) ≤ G.egirth := by rwa [h2m]
  have near' : (Fintype.card V : ℝ) < 2 * (EvenWalk.T d (h - 1) : ℝ) + Graph.slack d (h - 1) :=
    lt_of_lt_of_le near (add_le_add_right hCs _)
  have reg := Graph.regular_of_girth hd hm mind girth' near'
  refine Nonempty.intro ?_
  refine
    { regular := reg
      s := h - 1
      b := 0
      a := fun x => -((d : ℝ) + x)
      E := E_even G d h
      form := .even
      symm := E_even_isSymm G d h
      comm := E_even_comm reg h
      nonneg := fun u v => ?_
      integ := E_even_integ one reg h
      row_sum_le := fun u => ?_
      entry_bound := fun j hj u v => ?_
      diag_trivial := fun j hj u => Graph.diag_girth one reg girth' j (by omega) u }
  · change 0 ≤ (d : ℝ) * 1 - Graph.Q G d (h - 1) u v
    rw [mul_one, sub_nonneg]
    exact Graph.le_girth one reg girth' u v
  · have hsum : ∑ v, E_even G d h u v =
        (d : ℝ) * ((Fintype.card V : ℝ) - 2 * (EvenWalk.T d (h - 1) : ℝ)) := by
      simp only [E_even, Matrix.sub_apply, Matrix.smul_apply, allOnes, Matrix.of_apply,
        smul_eq_mul, mul_one, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
        Graph.sum_Q one reg]
      ring
    rw [hsum]
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg d)
  · refine ⟨P_nonneg one reg j u v, ?_⟩
    rw [EvenWalk.row_poly one reg]
    exact_mod_cast EvenWalk.single girth' u v j (by omega)

/-- Case 3 (Diameter) Section 1 reduction for fixed degree `d ≥ 3` and constant gap `C`. -/
theorem error_of_diam {d : ℕ} (hd : 3 ≤ d) (C : ℝ) (r : ℕ) :
    ∀ᶠ h : ℕ in atTop, ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d) → G.ediam ≤ ↑h →
      (Walk.M d h : ℝ) < (Fintype.card V : ℝ) + C →
      Nonempty (ErrorData G d h r C (C + 1)) := by
  have hz : (1 : ℝ) < ((d - 1 : ℕ) : ℝ) := by
    have : 2 ≤ d - 1 := by omega
    exact_mod_cast (show 1 < d - 1 by omega)
  obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hz).eventually_gt_atTop C).exists
  filter_upwards [regular_of_diam hd C, eventually_ge_atTop (max 2 (r + k + 2))]
    with h hreg hh V _ _ _ G _ maxd diam near
  have reg := hreg G maxd diam near
  have one : 1 ≤ d := by omega
  have hB : Walk.B G h = Walk.P ((d : ℝ) - 1) (G.adjMatrix ℝ) h +
      Walk.P ((d : ℝ) - 1) (G.adjMatrix ℝ) (h - 1) := by
    have hh1 : 1 ≤ h := by omega
    simpa only [Nat.sub_add_cancel hh1] using Walk.polynomial one reg (h - 1)
  have hE_eq : ∀ u v, E_diam G d h u v = Walk.B G h u v - 1 := by
    intro u v
    have hBe := congrFun (congrFun hB u) v
    rw [Matrix.add_apply] at hBe
    change _ + _ - (1 : ℝ) = _
    linarith
  have hnn : ∀ u v, 0 ≤ E_diam G d h u v := fun u v => by
    rw [hE_eq, sub_nonneg]
    exact Nat.one_le_cast.mpr (Walk.diam_one_le diam u v)
  have hrow : ∀ u, ∑ v, E_diam G d h u v ≤ C := fun u => by
    simp_rw [hE_eq, sum_sub_distrib, Walk.sum_ball reg h u, sum_const, card_univ,
      nsmul_eq_mul, mul_one]
    linarith
  refine Nonempty.intro ?_
  refine
    { regular := reg
      s := h
      b := 1
      a := fun _ => 1
      E := E_diam G d h
      form := .diam
      symm := E_diam_isSymm G d h
      comm := E_diam_comm reg h
      nonneg := hnn
      integ := E_diam_integ one reg h
      row_sum_le := hrow
      entry_bound := fun j hj u v => ?_
      diag_trivial := fun j hj u => ?_ }
  · refine ⟨P_nonneg one reg j u v, ?_⟩
    have hP_le_B : Walk.P ((d : ℝ) - 1) (G.adjMatrix ℝ) j u v ≤ Walk.B G h u v := by
      rw [EvenWalk.row_poly one reg]
      change ((EvenWalk.row G j u v).card : ℝ) ≤ ((Walk.ball G h u v).card : ℝ)
      have sub : Walk.ball G j u v ⊆ Walk.ball G h u v := by
        intro t ht
        obtain ⟨ht, rt⟩ := Walk.mem_ball.mp ht
        exact Walk.mem_ball.mpr ⟨by omega, rt⟩
      exact_mod_cast card_le_card ((EvenWalk.row_sub j u v).trans sub)
    have hE_le : E_diam G d h u v ≤ C :=
      (single_le_sum (fun w _ => hnn u w) (mem_univ v)).trans (hrow u)
    rw [hE_eq] at hE_le
    linarith
  · exact Walk.diagonal (k := r + 1) one reg (fun l hl w =>
      diam_unique_short hd reg diam (by omega : l + k + 1 ≤ h)
        (near.trans (add_lt_add_right hk _)) w w) j (by omega) u

/-- Case 4 (Bipartite diameter) Section 1 reduction for fixed degree `d ≥ 3` and constant gap `C ≥ 0`. -/
theorem error_of_bip_diam {d : ℕ} (hd : 3 ≤ d) {C : ℝ} (hC : 0 ≤ C) (r : ℕ) :
    ∀ᶠ h : ℕ in atTop, ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d) → G.IsBipartite → G.ediam ≤ ↑h →
      2 * (EvenWalk.T d (h - 1) : ℝ) < (Fintype.card V : ℝ) + C →
      Nonempty (ErrorData G d h r (C / 2) (2 * (C / 2 + 1))) := by
  have hz : (1 : ℝ) < (d : ℝ) - 1 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hslack : ∀ᶠ h : ℕ in atTop, C ≤ Graph.slack d (h - 1) := by
    have hgrow : Tendsto (fun h : ℕ => ((h - 1 : ℕ) : ℝ) + 1) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp (tendsto_sub_atTop_nat 1)).atTop_add tendsto_const_nhds
    have hdiv : Tendsto (fun h : ℕ => (((h - 1 : ℕ) : ℝ) + 1) / 2048) atTop atTop :=
      hgrow.atTop_div_const (by norm_num)
    exact ((tendsto_rpow_atTop_of_base_gt_one _ hz).comp hdiv).eventually_ge_atTop C
  filter_upwards [hslack, eventually_ge_atTop (max 9 (r + 1))]
    with h hCs hh V _ _ _ G _ maxd bip diam near
  obtain ⟨c⟩ := bip
  have one : 1 ≤ d := by omega
  have hm : 8 ≤ h - 1 := by omega
  have hh1 : (h - 1) + 1 = h := by omega
  have diam' : G.ediam ≤ ↑((h - 1) + 1 : ℕ) := by rwa [hh1]
  have near' : 2 * (EvenWalk.T d (h - 1) : ℝ) <
      (Fintype.card V : ℝ) + Graph.slack d (h - 1) :=
    lt_of_lt_of_le near (add_le_add_right hCs _)
  have reg := Graph.regular_of_diam hd hm maxd c diam' near'
  have hnn : ∀ u v, 0 ≤ E_bip G d h c u v := EvenWalk.E_diam one reg c diam'
  have hrow : ∀ u, ∑ v, E_bip G d h c u v ≤ C / 2 := fun u => by
    rw [E_bip, EvenWalk.sum_E one reg c (h - 1) (-1) u]
    linarith
  have htop : ∀ u v, Walk.P ((d : ℝ) - 1) (G.adjMatrix ℝ) (h - 1) u v ≤ C / 2 + 1 := by
    intro u v
    have hE_le : E_bip G d h c u v ≤ C / 2 :=
      (single_le_sum (fun w _ => hnn u w) (mem_univ v)).trans (hrow u)
    have hJ_le : EvenWalk.J c (h - 1) u v ≤ 1 := by
      simp only [EvenWalk.J, Matrix.of_apply]
      split <;> norm_num
    change (-1 : ℝ) * (EvenWalk.J c (h - 1) u v -
      Walk.P ((d : ℝ) - 1) (G.adjMatrix ℝ) (h - 1) u v) ≤ C / 2 at hE_le
    linarith
  refine Nonempty.intro ?_
  refine
    { regular := reg
      s := h - 1
      b := 0
      a := fun _ => 1
      E := E_bip G d h c
      form := .bip c
      symm := E_bip_isSymm G d h c
      comm := E_bip_comm reg h c
      nonneg := hnn
      integ := E_bip_integ one reg h c
      row_sum_le := hrow
      entry_bound := fun j hj u v => ?_
      diag_trivial := fun j hj u => Graph.diag_diam hd hm reg c diam' near' j (by omega) u }
  refine ⟨P_nonneg one reg j u v, ?_⟩
  by_cases hpar : Even j ↔ Even (h - 1)
  · have hsub : (EvenWalk.row G j u v).card ≤ (EvenWalk.row G (h - 1) u v).card := by
      apply card_le_card
      intro p hp
      obtain ⟨hl, hr, hep⟩ := EvenWalk.mem_row.mp hp
      exact EvenWalk.mem_row.mpr ⟨hl.trans (by omega), hr, hep.trans hpar⟩
    have hle : Walk.P ((d : ℝ) - 1) (G.adjMatrix ℝ) j u v ≤
        Walk.P ((d : ℝ) - 1) (G.adjMatrix ℝ) (h - 1) u v := by
      rw [EvenWalk.row_poly one reg, EvenWalk.row_poly one reg]
      exact_mod_cast hsub
    have hle2 := hle.trans (htop u v)
    linarith
  · -- Opposite parity: `j + 1` has the SAME parity as `h - 1` and `j + 1 ≤ h - 1`.
    have hpar' : Even (j + 1) ↔ Even (h - 1) := by
      rw [Nat.even_add_one]
      tauto
    have hsucc : ∀ w v', Walk.P ((d : ℝ) - 1) (G.adjMatrix ℝ) (j + 1) w v' ≤ C / 2 + 1 := by
      intro w v'
      have hsub : (EvenWalk.row G (j + 1) w v').card ≤ (EvenWalk.row G (h - 1) w v').card := by
        apply card_le_card
        intro p hp
        obtain ⟨hl, hr, hep⟩ := EvenWalk.mem_row.mp hp
        exact EvenWalk.mem_row.mpr ⟨hl.trans (by omega), hr, hep.trans hpar'⟩
      have hle : Walk.P ((d : ℝ) - 1) (G.adjMatrix ℝ) (j + 1) w v' ≤
          Walk.P ((d : ℝ) - 1) (G.adjMatrix ℝ) (h - 1) w v' := by
        rw [EvenWalk.row_poly one reg, EvenWalk.row_poly one reg]
        exact_mod_cast hsub
      exact hle.trans (htop w v')
    have hstep := P_entry_succ_bound (by omega) reg hsucc u v
    have hfrac : ((d : ℝ) / ((d : ℝ) - 1)) ≤ 2 := by
      have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
      rw [div_le_iff₀ (by linarith)]
      linarith
    exact hstep.trans (mul_le_mul_of_nonneg_right hfrac (by linarith))

end
end MooreGap.Cage.All
