import Conjectures.WiredMinimalSpanningForestEnds.Intervals

/-!
# Quasi-transitive graphs

Two facts that the written proof takes from the literature are proved here. A graph with bounded
degrees and positive Cheeger constant has exponential growth. A connected locally finite
quasi-transitive graph whose automorphism group is not unimodular has a positive Cheeger constant
(Soardi and Woess for transitive graphs, Salvatori for quasi-transitive graphs).

The proof of the second fact is a direct count. If `y` is in the orbit `O` of `x` and
`|Stab(x) y| = a`, `|Stab(y) x| = b`, then the images of the pair `(x, y)` form a directed graph on
`O` in which all vertices have out-degree `a` and in-degree `b`. If `a ≠ b`, then for every finite
set many of these pairs have exactly one end in the set.
-/

open Set Filter

namespace WiredMinimalSpanningForestEnds

variable {V : Type*} {G : SimpleGraph V} {d : ℕ}

/-- The automorphism group has finitely many orbits of vertices. -/
def QuasiTransitive (G : SimpleGraph V) : Prop :=
  ∃ F : Finset V, ∀ v, ∃ g : G ≃g G, g v ∈ F

/-- The orbit of `y` under the stabilizer of `x` in the automorphism group. -/
def stabilizerOrbit (G : SimpleGraph V) (x y : V) : Set V := {z | ∃ g : G ≃g G, g x = x ∧ g y = z}

/-- The automorphism group is unimodular: `|Stab(x) y| = |Stab(y) x|` for all vertices `x, y` in the
same orbit. -/
def Unimodular (G : SimpleGraph V) : Prop :=
  ∀ x y, (∃ g : G ≃g G, g x = y) → (stabilizerOrbit G x y).ncard = (stabilizerOrbit G y x).ncard

/-- Exponential growth: `liminf |B(x, n)| ^ (1 / n) > 1` for all vertices `x`. That is, for some
`a > 1` the ball of radius `n` has at least `a ^ n` vertices for all large `n`. -/
def ExponentialGrowth (G : SimpleGraph V) : Prop :=
  ∀ x, ∃ a : ℝ, 1 < a ∧ ∀ᶠ n : ℕ in atTop, a ^ n ≤ ({y | G.dist x y ≤ n} : Set V).ncard

/-! ## Balls -/

lemma dist_map (g : G ≃g G) (x y : V) (hc : G.Connected) : G.dist (g x) (g y) = G.dist x y := by
  have h : ∀ (g : G ≃g G) (x y : V), G.dist (g x) (g y) ≤ G.dist x y := fun g x y ↦ by
    obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist x y
    rw [← hp, ← SimpleGraph.Walk.length_map g.toHom p]
    exact SimpleGraph.dist_le _
  refine le_antisymm (h g x y) ?_
  simpa using h g.symm (g x) (g y)

lemma ball_finite_and_card_le (hc : G.Connected) (hd : DegreeLE G d) (x : V) (n : ℕ) :
    {y | G.dist x y ≤ n}.Finite ∧ {y | G.dist x y ≤ n}.ncard ≤ (d + 1) ^ n := by
  classical
  induction n with
  | zero =>
    have : {y | G.dist x y ≤ 0} = {x} := by
      ext y
      simp [hc.dist_eq_zero_iff, eq_comm]
    change {y | G.dist x y ≤ 0}.Finite ∧ {y | G.dist x y ≤ 0}.ncard ≤ _
    rw [this]
    simp
  | succ n ih =>
    obtain ⟨hf, hcard⟩ := ih
    let N : V → Finset V := fun v ↦ (hd v).1.toFinset
    have hN : ∀ v, (N v).card ≤ d := fun v ↦ by
      rw [← ncard_eq_toFinset_card _ (hd v).1]
      exact (hd v).2
    let B : Finset V := hf.toFinset ∪ hf.toFinset.biUnion N
    have hsub : {y | G.dist x y ≤ n + 1} ⊆ (B : Set V) := by
      intro y hy
      by_cases hle : G.dist x y ≤ n
      · exact Finset.mem_coe.2 (Finset.mem_union_left _ (hf.mem_toFinset.2 hle))
      obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist y x
      cases p with
      | nil => simp at hle
      | @cons _ v _ hv p =>
        have h1 : G.dist x v ≤ n := by
          have h1 := SimpleGraph.dist_le p
          have h2 : G.dist x y ≤ n + 1 := hy
          rw [SimpleGraph.Walk.length_cons, SimpleGraph.dist_comm] at hp
          rw [SimpleGraph.dist_comm]
          omega
        exact Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_biUnion.2
          ⟨v, hf.mem_toFinset.2 h1, (hd v).1.mem_toFinset.2 hv.symm⟩))
    refine ⟨B.finite_toSet.subset hsub, (ncard_le_ncard hsub B.finite_toSet).trans ?_⟩
    rw [ncard_coe_finset]
    rw [ncard_eq_toFinset_card _ hf] at hcard
    calc B.card ≤ hf.toFinset.card + hf.toFinset.card * d :=
          (Finset.card_union_le _ _).trans (Nat.add_le_add_left
            (Finset.card_biUnion_le_card_mul _ _ _ fun v _ ↦ hN v) _)
      _ = hf.toFinset.card * (d + 1) := by ring
      _ ≤ (d + 1) ^ (n + 1) := by rw [pow_succ]; exact Nat.mul_le_mul_right _ hcard

lemma edgeBoundary_finite (hG : LocallyFinite G) (W : Finset V) :
    (edgeBoundary G W).Finite := by
  refine (((finite_touching hG W).image Subtype.val)).subset ?_
  rintro _ ⟨x, hx, y, -, h, rfl⟩
  exact ⟨⟨s(x, y), h⟩, ⟨x, hx, Sym2.mem_mk_left _ _⟩, rfl⟩

/-! ## Exponential growth -/

/-- A connected graph with bounded degrees and positive Cheeger constant has exponential growth. -/
theorem exponentialGrowth_of_cheeger_pos (hc : G.Connected) (hd : DegreeLE G d)
    (hh : 0 < cheeger G) : ExponentialGrowth G := by
  classical
  intro x
  have hd0 : (0 : ℝ) < d + 1 := by positivity
  refine ⟨1 + cheeger G / (d + 1), by linarith [div_pos hh hd0], Eventually.of_forall fun n ↦ ?_⟩
  have hfin := fun n ↦ (ball_finite_and_card_le hc hd x n).1
  induction n with
  | zero =>
    rw [pow_zero, Nat.one_le_cast]
    exact (ncard_pos (hfin 0)).2 ⟨x, by simp⟩
  | succ n ih =>
    set B := (hfin n).toFinset with hB
    set B' := (hfin (n + 1)).toFinset with hB'
    have hsub : B ⊆ B' := by
      intro y hy
      have : G.dist x y ≤ n := (hfin n).mem_toFinset.1 hy
      exact (hfin (n + 1)).mem_toFinset.2 (this.trans (Nat.le_succ n))
    have hbd : (edgeBoundary G B).ncard ≤ (B' \ B).card * d := by
      let I : V → Finset G.edgeSet := fun v ↦ (finite_incident hd.locallyFinite v).toFinset
      have hI : ∀ v, (I v).card ≤ d := fun v ↦ by
        rw [← ncard_eq_toFinset_card _ (finite_incident hd.locallyFinite v)]
        exact ncard_incident_le hd v
      have hsub : edgeBoundary G B ⊆
          (((B' \ B).biUnion I).image Subtype.val : Finset (Sym2 V)) := by
        rintro _ ⟨u, hu, v, hv, h, rfl⟩
        have hu' : G.dist x u ≤ n := (hfin n).mem_toFinset.1 hu
        have hv' : G.dist x v ≤ n + 1 := by
          have h1 := hc.dist_triangle (u := x) (v := u) (w := v)
          rw [SimpleGraph.dist_eq_one_iff_adj.2 h] at h1
          omega
        refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨⟨s(u, v), h⟩, Finset.mem_biUnion.2
          ⟨v, Finset.mem_sdiff.2 ⟨(hfin (n + 1)).mem_toFinset.2 hv', hv⟩, ?_⟩, rfl⟩)
        exact (finite_incident hd.locallyFinite v).mem_toFinset.2 (Sym2.mem_mk_right _ _)
      refine (ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
      rw [ncard_coe_finset]
      exact Finset.card_image_le.trans (Finset.card_biUnion_le_card_mul _ _ _ fun v _ ↦ hI v)
    have h1 := cheeger_mul_card_le (G := G) B
    have h2 : ((edgeBoundary G B).ncard : ℝ) ≤ ((B'.card : ℝ) - B.card) * d := by
      have h3 : ((B' \ B).card : ℝ) = B'.card - B.card := by
        rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)]
      rw [← h3]
      exact_mod_cast hbd
    have hle : (B.card : ℝ) ≤ B'.card := by exact_mod_cast Finset.card_le_card hsub
    have h4 : cheeger G / (d + 1) * B.card ≤ B'.card - B.card := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hd0]
      nlinarith
    rw [ncard_eq_toFinset_card _ (hfin n), ← hB] at ih
    rw [ncard_eq_toFinset_card _ (hfin (n + 1)), ← hB', pow_succ]
    have h5 : 0 ≤ 1 + cheeger G / (d + 1) := by have := div_pos hh hd0; linarith
    calc _ ≤ (B.card : ℝ) * (1 + cheeger G / (d + 1)) := mul_le_mul_of_nonneg_right ih h5
      _ ≤ _ := by linarith

/-! ## Quasi-transitive graphs -/

/-- A locally finite quasi-transitive graph has bounded degrees. -/
lemma QuasiTransitive.exists_degreeLE (hQ : QuasiTransitive G) (hG : LocallyFinite G) :
    ∃ d, DegreeLE G d := by
  obtain ⟨F, hF⟩ := hQ
  refine ⟨F.sup fun v ↦ (G.neighborSet v).ncard, fun v ↦ ⟨hG v, ?_⟩⟩
  obtain ⟨g, hg⟩ := hF v
  refine le_trans ?_ (Finset.le_sup (f := fun v ↦ (G.neighborSet v).ncard) hg)
  rw [← ncard_image_of_injective _ g.injective]
  refine ncard_le_ncard ?_ (hG _)
  rintro _ ⟨y, hy, rfl⟩
  exact g.map_adj_iff.2 hy

/-- The vertices of `W` at distance at most `R` from the complement of `W` are few compared with
the edges in `∂W`. -/
private lemma card_near_le (hc : G.Connected) (hd : DegreeLE G d) (R : ℕ) (W N : Finset V)
    (hN : ∀ u ∈ N, u ∈ W ∧ ∃ v ∉ W, G.dist u v ≤ R) :
    N.card ≤ (edgeBoundary G W).ncard * (2 * (d + 1) ^ R) := by
  classical
  have hf := edgeBoundary_finite hd.locallyFinite W
  have hball := fun x ↦ (ball_finite_and_card_le hc hd x R)
  let B : Sym2 V → Finset V := fun e ↦ e.toFinset.biUnion fun v ↦ (hball v).1.toFinset
  have hB : ∀ e, (B e).card ≤ 2 * (d + 1) ^ R := fun e ↦ by
    refine (Finset.card_biUnion_le_card_mul _ _ ((d + 1) ^ R) fun v _ ↦ ?_).trans
      (Nat.mul_le_mul_right _ ?_)
    · rw [← ncard_eq_toFinset_card _ (hball v).1]
      exact (hball v).2
    · induction e with
      | _ a b => rw [Sym2.toFinset_mk_eq]; exact Finset.card_le_two
  have hsub : N ⊆ hf.toFinset.biUnion B := by
    intro u hu
    obtain ⟨huW, v, hvW, huv⟩ := hN u hu
    obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist u v
    obtain ⟨e, hed, h1, h2⟩ := p.exists_boundary_dart (W : Set V) huW hvW
    refine Finset.mem_biUnion.2 ⟨s(e.fst, e.snd), hf.mem_toFinset.2
      ⟨e.fst, h1, e.snd, h2, e.adj, rfl⟩, Finset.mem_biUnion.2 ⟨e.fst, by simp, ?_⟩⟩
    refine (hball _).1.mem_toFinset.2 (show G.dist e.fst u ≤ R from ?_)
    rw [SimpleGraph.dist_comm]
    have hs := p.dart_fst_mem_support_of_mem_darts hed
    exact ((SimpleGraph.dist_le _).trans (p.length_takeUntil_le_length hs)).trans (hp.trans_le huv)
  refine (Finset.card_le_card hsub).trans ?_
  rw [ncard_eq_toFinset_card _ hf]
  exact Finset.card_biUnion_le_card_mul _ _ _ fun e _ ↦ hB e

/-- **Soardi–Woess, Salvatori.** A connected locally finite quasi-transitive graph whose
automorphism group is not unimodular has a positive Cheeger constant. -/
theorem cheeger_pos_of_not_unimodular (hc : G.Connected) (hG : LocallyFinite G)
    (hQ : QuasiTransitive G) (hU : ¬ Unimodular G) : 0 < cheeger G := by
  classical
  obtain ⟨d, hd⟩ := hQ.exists_degreeLE hG
  unfold Unimodular at hU
  push Not at hU
  obtain ⟨x, y, ⟨g₀, hg₀⟩, hab⟩ := hU
  set a := (stabilizerOrbit G x y).ncard with ha
  set b := (stabilizerOrbit G y x).ncard with hb
  -- the directed graph of the images of the pair `(x, y)`
  let E : V → V → Prop := fun u v ↦ ∃ g : G ≃g G, g x = u ∧ g y = v
  let O : V → Prop := fun u ↦ ∃ g : G ≃g G, g x = u
  have hEO : ∀ {u v}, E u v → O u ∧ O v := by
    rintro _ _ ⟨g, rfl, rfl⟩
    exact ⟨⟨g, rfl⟩, ⟨g₀.trans g, by simp [hg₀]⟩⟩
  have hEd : ∀ {u v}, E u v → G.dist u v ≤ G.dist x y := by
    rintro _ _ ⟨g, rfl, rfl⟩
    exact (dist_map g x y hc).le
  have hout : ∀ u, O u → {v | E u v}.Finite ∧ {v | E u v}.ncard = a := by
    rintro _ ⟨g, rfl⟩
    have h : {v | E (g x) v} = g '' stabilizerOrbit G x y := by
      ext v
      constructor
      · rintro ⟨k, h1, rfl⟩
        exact ⟨g.symm (k y), ⟨k.trans g.symm, by simp [h1], by simp⟩, by simp⟩
      · rintro ⟨_, ⟨k, h1, rfl⟩, rfl⟩
        exact ⟨k.trans g, by simp [h1], by simp⟩
    refine ⟨(ball_finite_and_card_le hc hd (g x) (G.dist x y)).1.subset fun v hv ↦ hEd hv, ?_⟩
    rw [h, ncard_image_of_injective _ g.injective]
  have hin : ∀ v, O v → {u | E u v}.Finite ∧ {u | E u v}.ncard = b := by
    rintro v ⟨g', hg'⟩
    obtain ⟨g, rfl⟩ : ∃ g : G ≃g G, g y = v :=
      ⟨g₀.symm.trans g', by rw [← hg', ← hg₀]; simp⟩
    have h : {u | E u (g y)} = g '' stabilizerOrbit G y x := by
      ext v
      constructor
      · rintro ⟨k, rfl, h1⟩
        exact ⟨g.symm (k x), ⟨k.trans g.symm, by simp [h1], by simp⟩, by simp⟩
      · rintro ⟨_, ⟨k, h1, rfl⟩, rfl⟩
        exact ⟨k.trans g, by simp, by simp [h1]⟩
    refine ⟨(ball_finite_and_card_le hc hd (g y) (G.dist x y)).1.subset fun v hv ↦ ?_, ?_⟩
    · change G.dist (g y) v ≤ _
      rw [SimpleGraph.dist_comm]
      exact hEd hv
    · rw [h, ncard_image_of_injective _ g.injective]
  -- every vertex is close to the orbit
  obtain ⟨R, hR⟩ : ∃ R, ∀ w, ∃ o, O o ∧ G.dist w o ≤ R := by
    obtain ⟨F, hF⟩ := hQ
    refine ⟨F.sup fun f ↦ G.dist f x, fun w ↦ ?_⟩
    obtain ⟨g, hg⟩ := hF w
    refine ⟨g.symm x, ⟨g.symm, rfl⟩, ?_⟩
    rw [← dist_map g w _ hc, g.apply_symm_apply]
    exact Finset.le_sup (f := fun f ↦ G.dist f x) hg
  set D := G.dist x y with hD
  let K : ℕ := 2 * (d + 1) ^ R + (d + 1) ^ R * ((a + b) * (2 * (d + 1) ^ D))
  -- the main count
  have hcount : ∀ W : Finset V, W.card ≤ (edgeBoundary G W).ncard * K := by
    intro W
    let A : Finset V := {u ∈ W | O u}
    let N : Finset V := {u ∈ W | ∃ v ∉ W, G.dist u v ≤ D}
    have hN : N.card ≤ (edgeBoundary G W).ncard * (2 * (d + 1) ^ D) :=
      card_near_le hc hd D W N fun u hu ↦ Finset.mem_filter.1 hu
    have split : ∀ (E' : V → V → Prop) (c : ℕ), (∀ u v, E' u v → O v) →
        (∀ u v, E' u v → G.dist u v ≤ D) →
        (∀ u, O u → {v | E' u v}.Finite ∧ {v | E' u v}.ncard = c) →
        ∑ u ∈ A, (A.bipartiteAbove E' u).card ≤ A.card * c ∧
        A.card * c ≤ ∑ u ∈ A, (A.bipartiteAbove E' u).card + N.card * c := by
      intro E' c h1 h2 h3
      have hle : ∀ u ∈ A, (A.bipartiteAbove E' u).card ≤ c := fun u hu ↦ by
        obtain ⟨hf, hcard⟩ := h3 u (Finset.mem_filter.1 hu).2
        rw [← hcard, ← ncard_coe_finset]
        exact ncard_le_ncard (fun v hv ↦ (Finset.mem_filter.1 hv).2) hf
      refine ⟨Finset.sum_le_card_nsmul _ _ _ hle, ?_⟩
      have hge : ∀ u ∈ A, c ≤ (A.bipartiteAbove E' u).card + if u ∈ N then c else 0 := by
        intro u hu
        split_ifs with huN
        · exact Nat.le_add_left _ _
        obtain ⟨hf, hcard⟩ := h3 u (Finset.mem_filter.1 hu).2
        rw [← hcard, ← ncard_coe_finset, add_zero]
        refine ncard_le_ncard (fun v hv ↦ ?_) (Finset.finite_toSet _)
        refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨?_, h1 u v hv⟩, hv⟩)
        by_contra hvW
        exact huN (Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hu).1, v, hvW, h2 u v hv⟩)
      calc A.card * c = ∑ _u ∈ A, c := by simp
        _ ≤ _ := Finset.sum_le_sum hge
        _ ≤ _ := by
          rw [Finset.sum_add_distrib]
          refine Nat.add_le_add_left ?_ _
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
          exact Nat.mul_le_mul_right _ (Finset.card_le_card fun u hu ↦ (Finset.mem_filter.1 hu).2)
    have s1 := split E a (fun u v h ↦ (hEO h).2) (fun u v h ↦ hEd h) hout
    have s2 := split (fun u v ↦ E v u) b (fun u v h ↦ (hEO h).1)
      (fun u v h ↦ by rw [SimpleGraph.dist_comm]; exact hEd h) hin
    have hsum : ∑ u ∈ A, (A.bipartiteAbove E u).card =
        ∑ u ∈ A, (A.bipartiteAbove (fun u v ↦ E v u) u).card :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow E
    rw [← hsum] at s2
    have hA : A.card ≤ N.card * (a + b) := by
      rcases lt_or_gt_of_ne hab with h | h
      · have h1 : A.card * (a + 1) ≤ A.card * b := Nat.mul_le_mul_left _ h
        have h2 : N.card * (a + b) = N.card * a + N.card * b := mul_add _ _ _
        have h3 : A.card * (a + 1) = A.card * a + A.card := by ring
        omega
      · have h1 : A.card * (b + 1) ≤ A.card * a := Nat.mul_le_mul_left _ h
        have h2 : N.card * (a + b) = N.card * a + N.card * b := mul_add _ _ _
        have h3 : A.card * (b + 1) = A.card * b + A.card := by ring
        omega
    let N' : Finset V := {u ∈ W | ∃ v ∉ W, G.dist u v ≤ R}
    have hN' : N'.card ≤ (edgeBoundary G W).ncard * (2 * (d + 1) ^ R) :=
      card_near_le hc hd R W N' fun u hu ↦ Finset.mem_filter.1 hu
    have hball := fun x ↦ (ball_finite_and_card_le hc hd x R)
    have hcov : W ⊆ N' ∪ A.biUnion fun o ↦ (hball o).1.toFinset := by
      intro w hw
      obtain ⟨o, ho, hwo⟩ := hR w
      by_cases hoW : o ∈ W
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.2
          ⟨o, Finset.mem_filter.2 ⟨hoW, ho⟩, (hball o).1.mem_toFinset.2 ?_⟩)
        change G.dist o w ≤ R
        rwa [SimpleGraph.dist_comm]
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hw, o, hoW, hwo⟩)
    have hW : W.card ≤ N'.card + A.card * (d + 1) ^ R := by
      refine (Finset.card_le_card hcov).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_left (Finset.card_biUnion_le_card_mul _ _ _ fun o _ ↦ ?_) _))
      rw [← ncard_eq_toFinset_card _ (hball o).1]
      exact (hball o).2
    calc W.card ≤ N'.card + A.card * (d + 1) ^ R := hW
      _ ≤ (edgeBoundary G W).ncard * (2 * (d + 1) ^ R) +
          ((edgeBoundary G W).ncard * (2 * (d + 1) ^ D) * (a + b)) * (d + 1) ^ R := by
        gcongr
        exact hA.trans (Nat.mul_le_mul_right _ hN)
      _ = _ := by ring
  have hK : (0 : ℝ) < K := by
    have : 0 < K := by positivity
    exact_mod_cast this
  have : Nonempty {W : Finset V // W.Nonempty} := ⟨⟨{x}, by simp⟩⟩
  refine (inv_pos.2 hK).trans_le (le_ciInf fun W ↦ ?_)
  rw [inv_eq_one_div, div_le_div_iff₀ hK (by exact_mod_cast W.2.card_pos), one_mul]
  exact_mod_cast hcount W

end WiredMinimalSpanningForestEnds
