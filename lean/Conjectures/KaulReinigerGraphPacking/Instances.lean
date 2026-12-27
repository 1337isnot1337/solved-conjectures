import Conjectures.KaulReinigerGraphPacking.Connected
import Conjectures.KaulReinigerGraphPacking.LeafMain

/-!
Every exceptional family is inhabited, the join example of the degree note, and the small-sum
ratios for the disjoint cliques.
-/

open Finset

namespace KaulReinigerGraphPacking

open SimpleGraph Filter Asymptotics
open scoped Classical Topology

noncomputable section

/-! ## The forest exceptions are inhabited -/

lemma cliques_isCliqueUnion (k b : ℕ) : IsCliqueUnion (cliques k b) b := by
  refine ⟨fun p => by convert cliques_degree k b p, fun p q r hpq hqr hpr => ?_⟩
  rw [cliques_adj] at hpq hqr ⊢
  exact ⟨hpr, hpq.2.trans hqr.2⟩

lemma cliques_maxDegree {k : ℕ} (hk : 1 ≤ k) (b : ℕ) : (cliques k b).maxDegree = b := by
  have : NeZero k := ⟨by omega⟩
  have : Nonempty (Fin k × Fin (b + 1)) := ⟨(0, 0)⟩
  obtain ⟨p, hp⟩ := (cliques k b).exists_maximal_degree_vertex
  rw [hp]
  convert cliques_degree k b p

/-- For all `b ≥ 1`, `k ≥ 2` the family `StarException` has a member with `G = k K_{b+1}`; at
`b = 2`, `k = 2` this is `2 K_3` against `K_{1,3} ∪ K_2`. -/
theorem exists_starException (b k : ℕ) (hb : 1 ≤ b) (hk : 2 ≤ k) :
    ∃ (G : SimpleGraph (Fin k × Fin (b + 1))) (H : SimpleGraph (Fin (k * (b + 1)))),
      StarException G H ∧ ¬ Packs G H ∧
        topSum H G.maxDegree + G.maxDegree = k * (b + 1) := by
  set n := k * (b + 1) with hn
  have hn2 : 2 * (b + 1) ≤ n := Nat.mul_le_mul_right _ hk
  set m := n - 2 * b + 1 with hm
  obtain ⟨H, hH⟩ : ∃ H : SimpleGraph (Fin n), H = fromRel fun i j =>
      (i.val = 0 ∧ 1 ≤ j.val ∧ j.val ≤ m) ∨
        (m + 1 ≤ i.val ∧ (i.val - (m + 1)) % 2 = 0 ∧ j.val = i.val + 1) := ⟨_, rfl⟩
  have Hadj : ∀ i j : Fin n, H.Adj i j ↔
      (i.val = 0 ∧ 1 ≤ j.val ∧ j.val ≤ m) ∨ (j.val = 0 ∧ 1 ≤ i.val ∧ i.val ≤ m) ∨
      (m + 1 ≤ i.val ∧ (i.val - (m + 1)) % 2 = 0 ∧ j.val = i.val + 1) ∨
      (m + 1 ≤ j.val ∧ (j.val - (m + 1)) % 2 = 0 ∧ i.val = j.val + 1) := by
    intro i j
    rw [hH, fromRel_adj, Ne, Fin.ext_iff]
    omega
  set c : Fin n := ⟨0, by omega⟩ with hc
  have dc : H.degree c = m := by
    have e : H.neighborFinset c = (univ.filter (fun j : Fin n => j.val < m + 1)).erase c := by
      ext j
      rw [mem_neighborFinset, Hadj, mem_erase, mem_filter, Ne, Fin.ext_iff]
      simp only [hc, mem_univ, true_and]
      omega
    rw [← card_neighborFinset_eq_degree, e, card_erase_of_mem (by simp [hc]),
      Fin.card_filter_val_lt]
    omega
  have d1 : ∀ x, x ≠ c → H.degree x = 1 := by
    intro x hx
    rw [Ne, Fin.ext_iff] at hx
    simp only [hc] at hx
    have hxn := x.isLt
    obtain ⟨y, hy⟩ : ∃ y : Fin n, y.val =
        if x.val ≤ m then 0 else if (x.val - (m + 1)) % 2 = 0 then x.val + 1 else x.val - 1 := by
      have lt : (if x.val ≤ m then 0
          else if (x.val - (m + 1)) % 2 = 0 then x.val + 1 else x.val - 1) < n := by
        split_ifs <;> omega
      exact ⟨⟨_, lt⟩, rfl⟩
    have e : H.neighborFinset x = {y} := by
      ext j
      have := j.isLt
      rw [mem_neighborFinset, Hadj, mem_singleton, Fin.ext_iff]
      split_ifs at hy <;> omega
    rw [← card_neighborFinset_eq_degree, e, card_singleton]
  have hG := cliques_maxDegree (k := k) (by omega) b
  have hcard : Fintype.card (Fin n) = Fintype.card (Fin k × Fin (b + 1)) := by simp [hn]
  have S : StarException (cliques k b) H := by
    refine ⟨by rw [hG]; exact cliques_isCliqueUnion k b, ?_, c, ?_, ?_⟩
    · rw [hG, Fintype.card_fin]; exact hn2
    · rw [hG, Fintype.card_fin]; convert dc
    · intro x hx; convert d1 x hx
  refine ⟨cliques k b, H, S, StarException.not_packs hcard S, ?_⟩
  have h := exception_topSum (G := cliques k b) (H := H)
    (by rw [Fintype.card_fin]; omega) (Or.inr S)
  rwa [Fintype.card_fin] at h

/-- The clique alternative of `MatchingException`, for every `b ≥ 1`. -/
theorem exists_matchingException_clique (b : ℕ) (hb : 1 ≤ b) :
    ∃ G H : SimpleGraph (Fin b × Fin 2), MatchingException G H ∧ ¬ Packs G H := by
  obtain ⟨K, hK⟩ := exists_subset_card_eq (s := (univ : Finset (Fin b × Fin 2))) (n := b + 1)
    (by simp; omega)
  have hΔ := cliqueOn_maxDegree hK.2
  have h : MatchingException (cliqueOn K) (cliques b 1) := by
    refine ⟨fun x => by convert cliques_degree b 1 x, ?_, Or.inl ⟨K, ?_⟩⟩
    · rw [hΔ]; simp [mul_comm]
    · rw [hΔ]
      exact ⟨fun p hp q hq hpq => cliqueOn_adj.mpr ⟨hpq, hp, hq⟩, hK.2⟩
  exact ⟨_, _, h, h.not_packs⟩

/-- The `K_{b,b}` alternative of `MatchingException`, for every odd `b`. -/
theorem exists_matchingException_bipartite (b : ℕ) (hb : Odd b) :
    ∃ G H : SimpleGraph (Fin b × Fin 2),
      IsBalancedBipartite G b ∧ MatchingException G H ∧ ¬ Packs G H := by
  have hb1 : 1 ≤ b := hb.pos
  obtain ⟨G, hG⟩ : ∃ G : SimpleGraph (Fin b × Fin 2), G = fromRel fun p q => p.2 ≠ q.2 :=
    ⟨_, rfl⟩
  have Gadj : ∀ p q : Fin b × Fin 2, G.Adj p q ↔ p.2 ≠ q.2 := by
    intro p q
    rw [hG, fromRel_adj]
    exact ⟨fun h => h.2.elim id Ne.symm, fun h => ⟨fun e => h (e ▸ rfl), Or.inl h⟩⟩
  set X : Finset (Fin b × Fin 2) := univ.filter (fun p => p.2 = 0) with hX
  have card_side : ∀ t : Fin 2, (univ.filter (fun p : Fin b × Fin 2 => p.2 = t)).card = b := by
    intro t
    have e : univ.filter (fun p : Fin b × Fin 2 => p.2 = t)
        = (univ : Finset (Fin b)).map ⟨fun i => (i, t), fun i j h => (Prod.mk.inj h).1⟩ := by
      ext ⟨i, j⟩
      simp only [mem_filter, mem_univ, true_and, Finset.mem_map]
      constructor
      · rintro rfl
        exact ⟨i, rfl⟩
      · rintro ⟨a, h⟩
        exact (congrArg Prod.snd h).symm
    rw [e, card_map, card_univ, Fintype.card_fin]
  have bip : IsBalancedBipartite G b := by
    refine ⟨X, card_side 0, fun p q => ?_⟩
    rw [Gadj]
    simp only [hX, mem_filter, mem_univ, true_and]
    have : ∀ s t : Fin 2, s ≠ t ↔ ¬ (s = 0 ↔ t = 0) := by decide
    exact this _ _
  have deg : ∀ p, G.degree p = b := by
    intro p
    have two : ∀ s t : Fin 2, s ≠ t ↔ t = 1 - s := by decide
    have e : G.neighborFinset p = univ.filter (fun q : Fin b × Fin 2 => q.2 = 1 - p.2) := by
      ext q
      rw [mem_neighborFinset, Gadj, mem_filter]
      simp only [mem_univ, true_and]
      exact two _ _
    rw [← card_neighborFinset_eq_degree, e, card_side]
  have hΔ : G.maxDegree = b := by
    have : Nonempty (Fin b × Fin 2) := ⟨(⟨0, hb1⟩, 0)⟩
    obtain ⟨p, hp⟩ := G.exists_maximal_degree_vertex
    rw [hp]
    convert deg p
  have h : MatchingException G (cliques b 1) := by
    refine ⟨fun x => by convert cliques_degree b 1 x, ?_, Or.inr ?_⟩
    · rw [hΔ]; simp [mul_comm]
    · rw [hΔ]; exact ⟨hb, bip⟩
  exact ⟨G, _, bip, h, h.not_packs⟩

/-! ## The matching side of the degree-sum classification -/

/-- The join of a clique on `X` with the independent set `Y`; all other vertices isolated. -/
def joinExample {α : Type*} (X Y : Finset α) : SimpleGraph α :=
  SimpleGraph.fromRel fun p q => p ∈ X ∧ (q ∈ X ∨ q ∈ Y)

/-- **The join example of the degree note.** A `d`-clique joined to `n - 2d + 1` independent
vertices, with `d - 1` isolated vertices, against a perfect matching: it has degeneracy `d`,
maximum degree `n - d`, lies in `MatchingSideException`, attains equality and does not pack. -/
theorem join_matchingSide (d m : ℕ) (hd : 1 ≤ d) (hdm : d ≤ m) :
    ∃ G H : SimpleGraph (Fin m × Fin 2), MatchingSideException G H d ∧ degeneracy H = d ∧
      H.maxDegree = 2 * m - d ∧ topSum H G.maxDegree + topSum G d = 2 * m ∧ ¬ Packs G H := by
  have hn : Fintype.card (Fin m × Fin 2) = 2 * m := by simp [mul_comm]
  obtain ⟨X, -, hX⟩ := exists_subset_card_eq (s := (univ : Finset (Fin m × Fin 2))) (n := d)
    (by rw [card_univ]; omega)
  obtain ⟨Y, hYs, hY⟩ := exists_subset_card_eq (s := Xᶜ) (n := 2 * m - 2 * d + 1)
    (by rw [card_compl]; omega)
  have hXY : Disjoint X Y :=
    disjoint_left.mpr fun x hx hxY => (mem_compl.mp (hYs hxY)) hx
  set H := joinExample X Y with hH
  have Hadj : ∀ p q, H.Adj p q ↔
      p ≠ q ∧ ((p ∈ X ∧ (q ∈ X ∨ q ∈ Y)) ∨ (q ∈ X ∧ (p ∈ X ∨ p ∈ Y))) := by
    intro p q
    rw [hH, joinExample, fromRel_adj]
  have dX : ∀ x ∈ X, H.degree x = 2 * m - d := by
    intro x hx
    have e : H.neighborFinset x = (X ∪ Y).erase x := by
      ext q
      rw [mem_neighborFinset, Hadj, mem_erase, mem_union, ne_comm]
      tauto
    rw [← card_neighborFinset_eq_degree, e, card_erase_of_mem (mem_union_left _ hx),
      card_union_of_disjoint hXY]
    omega
  have dO : ∀ y ∉ X, H.degree y ≤ d := by
    intro y hy
    rw [← card_neighborFinset_eq_degree, ← hX]
    refine card_le_card fun q hq => ?_
    rw [mem_neighborFinset, Hadj] at hq
    tauto
  have hΔ : H.maxDegree = 2 * m - d := by
    apply le_antisymm
    · refine maxDegree_le_of_forall_degree_le _ _ fun p => ?_
      by_cases hp : p ∈ X
      · exact (dX p hp).le
      · exact (dO p hp).trans (by omega)
    · obtain ⟨x, hx⟩ := card_pos.mp (show 0 < X.card by omega)
      rw [← dX x hx]
      exact H.degree_le_maxDegree x
  have degen : IsDegenerate H d := by
    intro s hs
    by_cases h : ∃ y ∈ s, y ∉ X
    · obtain ⟨y, hy, hyX⟩ := h
      exact ⟨y, hy, (filter_adj_card_le_degree H s y).trans (dO y hyX)⟩
    · push Not at h
      obtain ⟨x, hx⟩ := hs
      refine ⟨x, hx, ?_⟩
      rw [← hX]
      exact card_le_card fun q hq => h q (mem_filter.mp hq).1
  have hdeg : degeneracy H = d := by
    refine le_antisymm (degeneracy_le degen) ?_
    obtain ⟨y0, hy0⟩ := card_pos.mp (show 0 < Y.card by omega)
    obtain ⟨z, hz, hc⟩ := isDegenerate_degeneracy H (X ∪ Y) ⟨y0, mem_union_right _ hy0⟩
    refine le_trans ?_ hc
    by_cases hzX : z ∈ X
    · have e : (X ∪ Y).filter (H.Adj z) = (X ∪ Y).erase z := by
        ext q
        rw [mem_filter, mem_erase, Hadj, mem_union, ne_comm]
        tauto
      rw [e, card_erase_of_mem hz, card_union_of_disjoint hXY]
      omega
    · rw [← hX]
      refine card_le_card fun q hq => mem_filter.mpr ⟨mem_union_left _ hq, ?_⟩
      have hzY : z ∈ Y := (mem_union.mp hz).resolve_left hzX
      exact (Hadj _ _).mpr ⟨fun e => hzX (e ▸ hq), Or.inr ⟨hq, Or.inr hzY⟩⟩
  have S : MatchingSideException (cliques m 1) H d := by
    refine ⟨fun p => by convert cliques_degree m 1 p, hd, by omega, ?_, Or.inr
      ⟨X, Y, hX, ?_, hXY, ?_, ?_⟩⟩
    · rw [hn]; convert hΔ
    · exact fun x hx y hy hne => (Hadj _ _).mpr ⟨hne, Or.inl ⟨hx, Or.inl hy⟩⟩
    · rw [hn]; exact hY
    · exact fun x hx y hy => (Hadj _ _).mpr
        ⟨fun e => disjoint_left.mp hXY hx (e ▸ hy), Or.inl ⟨hx, Or.inr hy⟩⟩
  have hGΔ := cliques_maxDegree (k := m) (by omega) 1
  have S1 : topSum H 1 = 2 * m - d := by
    have : Nonempty (Fin m × Fin 2) := ⟨(⟨0, by omega⟩, 0)⟩
    rw [topSum_one]; convert hΔ
  have S2 : topSum (cliques m 1) d = d := by
    have key : ∀ s : Finset (Fin m × Fin 2), ∑ p ∈ s, (cliques m 1).degree p = s.card := by
      intro s
      rw [card_eq_sum_ones]
      exact sum_congr rfl fun p _ => by convert cliques_degree m 1 p
    refine le_antisymm (topSum_le _ fun s hs => (key s).le.trans hs) ?_
    have h := le_topSum (cliques m 1) (s := X) (k := d) hX.le
    rwa [key, hX] at h
  refine ⟨cliques m 1, H, S, hdeg, hΔ, ?_, S.not_packs⟩
  rw [hGΔ, S1, S2]
  omega

/-- The complete bipartite alternative of `MatchingSideException` is inhabited for every odd
`d ≤ m` (order `2 m`, so that `n - d` is odd as well). -/
theorem exists_matchingSide_bipartite (d m : ℕ) (hd : Odd d) (hdm : d ≤ m) :
    ∃ G H : SimpleGraph (Fin m × Fin 2), IsDegenerate H d ∧ MatchingSideException G H d ∧
      ¬ Packs G H := by
  have hd1 : 1 ≤ d := hd.pos
  have hn : Fintype.card (Fin m × Fin 2) = 2 * m := by simp [mul_comm]
  obtain ⟨X, -, hX⟩ := exists_subset_card_eq (s := (univ : Finset (Fin m × Fin 2))) (n := d)
    (by rw [card_univ]; omega)
  have hXc : Xᶜ.card = 2 * m - d := by rw [card_compl, hn, hX]
  obtain ⟨H, hH⟩ : ∃ H : SimpleGraph (Fin m × Fin 2), H = fromRel fun p q => p ∈ X ∧ q ∉ X :=
    ⟨_, rfl⟩
  have Hadj : ∀ p q, H.Adj p q ↔ (p ∈ X ∧ q ∉ X) ∨ (q ∈ X ∧ p ∉ X) := by
    intro p q
    rw [hH, fromRel_adj]
    exact ⟨fun h => h.2, fun h => ⟨fun e => by subst e; tauto, h⟩⟩
  have dX : ∀ x ∈ X, H.degree x = 2 * m - d := by
    intro x hx
    have e : H.neighborFinset x = Xᶜ := by
      ext q
      rw [mem_neighborFinset, Hadj, mem_compl]
      tauto
    rw [← card_neighborFinset_eq_degree, e, hXc]
  have dO : ∀ y ∉ X, H.degree y ≤ d := by
    intro y hy
    rw [← card_neighborFinset_eq_degree, ← hX]
    refine card_le_card fun q hq => ?_
    rw [mem_neighborFinset, Hadj] at hq
    tauto
  have hΔ : H.maxDegree = 2 * m - d := by
    apply le_antisymm
    · refine maxDegree_le_of_forall_degree_le _ _ fun p => ?_
      by_cases hp : p ∈ X
      · exact (dX p hp).le
      · exact (dO p hp).trans (by omega)
    · obtain ⟨x, hx⟩ := card_pos.mp (show 0 < X.card by omega)
      rw [← dX x hx]
      exact H.degree_le_maxDegree x
  have degen : IsDegenerate H d := by
    intro s hs
    by_cases h : ∃ y ∈ s, y ∉ X
    · obtain ⟨y, hy, hyX⟩ := h
      exact ⟨y, hy, (filter_adj_card_le_degree H s y).trans (dO y hyX)⟩
    · push Not at h
      obtain ⟨x, hx⟩ := hs
      refine ⟨x, hx, ?_⟩
      rw [← hX]
      exact card_le_card fun q hq => h q (mem_filter.mp hq).1
  have S : MatchingSideException (cliques m 1) H d := by
    refine ⟨fun p => by convert cliques_degree m 1 p, hd1, by omega, ?_, Or.inl
      ⟨X, hX, hd, ?_, fun x hx y hy => (Hadj _ _).mpr (Or.inl ⟨hx, hy⟩)⟩⟩
    · rw [hn]; convert hΔ
    · rw [hn]
      obtain ⟨j, hj⟩ := hd
      exact ⟨m - j - 1, by omega⟩
  exact ⟨cliques m 1, H, degen, S, S.not_packs⟩

/-! ## The disjoint cliques: both small sums, and the added term -/

lemma tendsto_log_mul_const_div (C : ℝ) :
    Tendsto (fun b : ℕ => C * (Real.log b / b) + 1 / (b : ℝ)) atTop (𝓝 0) := by
  simpa using (tendsto_log_div_nat.const_mul C).add
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))

/-- The last assertion of the truncation note with all its parts: on the non-packing pairs
`(cliqueOn (K b), cliques b b²)` both assumptions of the logarithmic test are `o(n)`, and so is
`u(d τ)` for every `u(t) = o(t)`. -/
theorem cliques_all_small {base : ℝ} (hbase : 1 < base) (u : ℕ → ℝ)
    (hu : u =o[atTop] fun t => (t : ℝ))
    (K : (b : ℕ) → Finset (Fin b × Fin (b ^ 2 + 1))) (hK : ∀ b, 2 ≤ b → (K b).card = b + 1) :
    Tendsto (fun b : ℕ => (topSum (cliques b (b ^ 2))
        ⌈Real.logb base (cliqueOn (K b)).maxDegree⌉₊ : ℝ) / (b * (b ^ 2 + 1) : ℕ))
        atTop (𝓝 0) ∧
    Tendsto (fun b : ℕ => (topSum (cliqueOn (K b)) (degeneracy (cliques b (b ^ 2))) : ℝ)
        / (b * (b ^ 2 + 1) : ℕ)) atTop (𝓝 0) ∧
    Tendsto (fun b : ℕ => u (degeneracy (cliques b (b ^ 2)) * degeneracyOn (cliqueOn (K b))
        (bigSet (cliqueOn (K b)) (degeneracy (cliques b (b ^ 2))))) / (b * (b ^ 2 + 1) : ℕ))
        atTop (𝓝 0) ∧
    ∀ b, 2 ≤ b → ¬ Packs (cliqueOn (K b)) (cliques b (b ^ 2)) := by
  have hb0 : 0 < Real.log base := Real.log_pos hbase
  have hinv : Tendsto (fun b : ℕ => (1 : ℝ) / b) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  refine ⟨?_, ?_, ?_, fun b hb => cliques_not_packs (hK b hb)⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_log_mul_const_div (1 / Real.log base))
      (Eventually.of_forall fun b => by positivity) ?_
    filter_upwards [eventually_ge_atTop 2] with b hb
    have hbR : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
    rw [cliqueOn_maxDegree (hK b hb)]
    set r := ⌈Real.logb base b⌉₊ with hr
    have h1 : topSum (cliques b (b ^ 2)) r * b ≤ r * (b * (b ^ 2 + 1)) := by
      refine (Nat.mul_le_mul_right b (cliques_topSum b (b ^ 2) r)).trans ?_
      have : r * b ^ 2 * b = r * (b * b ^ 2) := by ring
      rw [this]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_succ _))
    have h2 : (topSum (cliques b (b ^ 2)) r : ℝ) / (b * (b ^ 2 + 1) : ℕ) ≤ r / b := by
      rw [div_le_div_iff₀ (by positivity) hbR]
      exact_mod_cast h1
    have h3 : (r : ℝ) ≤ Real.logb base b + 1 := by
      refine (Nat.ceil_lt_add_one (Real.logb_nonneg hbase ?_)).le
      exact_mod_cast (show 1 ≤ b by omega)
    refine h2.trans ((div_le_div_of_nonneg_right h3 hbR.le).trans_eq ?_)
    rw [Real.logb]
    ring
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hinv.const_mul (2 : ℝ))
      (Eventually.of_forall fun b => by positivity) ?_
    filter_upwards [eventually_ge_atTop 2] with b hb
    have hbR : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
    have h1 : topSum (cliqueOn (K b)) (degeneracy (cliques b (b ^ 2))) * b
        ≤ 2 * (b * (b ^ 2 + 1)) := by
      refine (Nat.mul_le_mul_right b (cliqueOn_topSum (hK b hb))).trans ?_
      have h4 : b + 1 ≤ 2 * b := by omega
      calc (b + 1) * b * b ≤ 2 * b * b * b :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h4)
        _ = 2 * (b * b ^ 2) := by ring
        _ ≤ 2 * (b * (b ^ 2 + 1)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_succ _))
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hbR]
    exact_mod_cast h1
  · refine (tendsto_o_cliques u hu).congr' ?_
    filter_upwards [eventually_ge_atTop 2] with b hb
    have h4 : b + 1 < b ^ 2 := by
      have : 2 * b ≤ b ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ hb
      omega
    rw [degeneracyOn_bigSet_cliques (by omega) h4 (hK b hb), degeneracy_cliques (by omega),
      mul_comm (b ^ 2) b]

end

end KaulReinigerGraphPacking
