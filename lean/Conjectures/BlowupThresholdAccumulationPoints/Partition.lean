import Conjectures.BlowupThresholdAccumulationPoints.Stability

/-!
# Step 1 of the upper bound: the optimal partition

Among all partitions into `m` parts one takes a partition with the fewest edges inside the parts.
Stability then gives the properties collected in `Setup`.
-/

namespace BlowupThresholdAccumulationPoints

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Moving one vertex to another part. -/
lemma sum_nb_update (c : V → Fin m) (v : V) {j : Fin m} (hj : j ≠ c v) :
    ∑ u, #(nb G (Function.update c v j) (Function.update c v j u) u) + 2 * #(nb G c (c v) v) =
      ∑ u, #(nb G c (c u) u) + 2 * #(nb G c j v) := by
  set c' := Function.update c v j with hc'
  have hv : c' v = j := Function.update_self _ _ _
  have hu : ∀ u, u ≠ v → c' u = c u := fun u h => Function.update_of_ne h _ _
  have h1 : #(nb G c' (c' v) v) = #(nb G c j v) := by
    congr 1; ext x
    simp only [nb, Finset.mem_filter, Finset.mem_univ, true_and, hv]
    refine and_congr_left fun h => ?_
    rw [hu x h.ne']
  have h2 : ∀ u, u ≠ v → #(nb G c' (c' u) u) + (if c u = c v ∧ G.Adj v u then 1 else 0) =
      #(nb G c (c u) u) + (if c u = j ∧ G.Adj v u then 1 else 0) := by
    intro u h
    rw [hu u h]
    have e1 : nb G c' (c u) u = (nb G c (c u) u).erase v ∪
        (if c u = j ∧ G.Adj v u then {v} else ∅) := by
      ext x
      by_cases hx : x = v
      · subst hx
        simp only [nb, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, hv,
          Finset.mem_erase, ne_eq, not_true, false_and, false_or]
        split_ifs with h3
        · simp [h3.1, h3.2.symm]
        · simp only [Finset.notMem_empty, iff_false]
          exact fun h4 => h3 ⟨h4.1.symm, h4.2.symm⟩
      · simp only [nb, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, hu x hx,
          Finset.mem_erase, ne_eq, hx, not_false_eq_true]
        split_ifs <;> simp [hx]
    have e2 : #(nb G c' (c u) u) = #((nb G c (c u) u).erase v) +
        (if c u = j ∧ G.Adj v u then 1 else 0) := by
      rw [e1, Finset.card_union_of_disjoint]
      · split_ifs <;> simp
      · split_ifs <;> simp
    have e3 : #((nb G c (c u) u).erase v) + (if c u = c v ∧ G.Adj v u then 1 else 0) =
        #(nb G c (c u) u) := by
      split_ifs with h3
      · refine Finset.card_erase_add_one (Finset.mem_filter.2 ⟨Finset.mem_univ _, h3.1.symm, ?_⟩)
        exact h3.2.symm
      · rw [Finset.erase_eq_of_notMem, add_zero]
        exact fun h4 => h3 ⟨(Finset.mem_filter.1 h4).2.1.symm, (Finset.mem_filter.1 h4).2.2.symm⟩
    omega
  have h3 : ∀ i, ∑ u ∈ univ.erase v, (if c u = i ∧ G.Adj v u then 1 else 0) = #(nb G c i v) := by
    intro i
    rw [← Finset.card_filter]
    congr 1; ext x
    simp only [nb, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h.2.ne', h⟩⟩
  have h4 := Finset.sum_congr (rfl : univ.erase v = univ.erase v)
    fun u hu' => h2 u (Finset.ne_of_mem_erase hu')
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h3, h3] at h4
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v),
    ← Finset.add_sum_erase _ (fun u => #(nb G c (c u) u)) (Finset.mem_univ v), h1]
  omega

/-- In a partition with the fewest edges inside the parts, every vertex has at most as many
neighbours in its own part as in any other part. -/
lemma exists_cut (G : SimpleGraph V) [DecidableRel G.Adj] (c0 : V → Fin m) :
    ∃ c : V → Fin m, ∑ v, #(nb G c (c v) v) ≤ ∑ v, #(nb G c0 (c0 v) v) ∧
      ∀ v j, #(nb G c (c v) v) ≤ #(nb G c j v) := by
  obtain ⟨c, -, hc⟩ := Finset.exists_min_image (univ : Finset (V → Fin m))
    (fun c => ∑ v, #(nb G c (c v) v)) ⟨c0, Finset.mem_univ _⟩
  refine ⟨c, hc c0 (Finset.mem_univ _), fun v j => ?_⟩
  by_cases hj : j = c v
  · rw [hj]
  · have h1 := sum_nb_update (G := G) c v hj
    have h2 := hc (Function.update c v j) (Finset.mem_univ _)
    omega

omit [DecidableEq V] in
/-- The vertices outside the part of `v` are neighbours of `v` or are counted by `miss`. -/
lemma degree_add_miss (c : V → Fin m) (v : V) :
    G.degree v + #(miss G c v) + #{x | c x = c v} = Fintype.card V + #(nb G c (c v) v) := by
  have h1 := Finset.card_filter_add_card_filter_not (s := G.neighborFinset v) (fun x => c x = c v)
  have h2 := Finset.card_filter_add_card_filter_not (s := (univ : Finset V)) (fun x => c x = c v)
  have h3 := Finset.card_filter_add_card_filter_not
    (s := ({x | ¬ c x = c v} : Finset V)) (fun x => G.Adj v x)
  have h4 : ({x ∈ G.neighborFinset v | c x = c v} : Finset V) = nb G c (c v) v := by
    ext x; simp [nb, and_comm]
  have h5 : ({x ∈ G.neighborFinset v | ¬ c x = c v} : Finset V) =
      {x ∈ ({x | ¬ c x = c v} : Finset V) | G.Adj v x} := by
    ext x; simp [and_comm]
  have h6 : ({x ∈ ({x | ¬ c x = c v} : Finset V) | ¬ G.Adj v x} : Finset V) = miss G c v := by
    ext x; simp [miss]
  rw [SimpleGraph.card_neighborFinset_eq_degree, h4, h5] at h1
  rw [h6] at h3
  rw [Finset.card_univ] at h2
  omega

/-- **Step 1.** The partition with the fewest edges inside the parts has the properties in
`Setup`, if those edges are few and the minimum degree is large. -/
theorem setup_of_partition {c : V → Fin m} (hm : 2 ≤ m) {β ξ η n : ℝ} (hξ : 0 < ξ) (hξβ : ξ ≤ β)
    (hη : 0 < η) (hη1 : 5 * η ≤ ξ ^ 2) (hβ1 : β ≤ 1) (hn : (Fintype.card V : ℝ) = n) (hn0 : 0 < n)
    (hdeg : ∀ v, ((m - 1 : ℝ) / m - η) * n ≤ G.degree v)
    (hsum : ∑ v, (#(nb G c (c v) v) : ℝ) ≤ η * n ^ 2)
    (hcut : ∀ v j, #(nb G c (c v) v) ≤ #(nb G c j v)) :
    Setup G c {v | β * n ≤ (#(nb G c (c v) v) : ℝ)} β ξ n := by
  have hβ : 0 < β := hξ.trans_le hξβ
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hξ2 : ξ ^ 2 ≤ β ^ 2 := pow_le_pow_left₀ hξ.le hξβ 2
  have hηβ : η ≤ β := by nlinarith
  have hμ : (m - 1 : ℝ) / m = 1 - 1 / m := by field_simp
  have hid : ∀ v, (G.degree v : ℝ) + #(miss G c v) + #({x | c x = c v} : Finset V) =
      n + #(nb G c (c v) v) := fun v => by
    rw [← hn]; exact_mod_cast degree_add_miss (G := G) c v
  let s : Fin m → ℝ := fun j => (#({x | c x = j} : Finset V) : ℝ)
  have hs1 : ∑ j, s j = n := by
    rw [← hn, ← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := c) (t := univ)
      fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)]
    push_cast; rfl
  have hs2 : ∑ v, s (c v) = ∑ j, s j ^ 2 := by
    rw [← Finset.sum_fiberwise (s := (univ : Finset V)) (g := c)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_congr rfl fun v hv => by rw [(Finset.mem_filter.1 hv).2], Finset.sum_const,
      nsmul_eq_mul, sq]
  have hs3 : ∑ j, (s j - n / m) ^ 2 = ∑ j, s j ^ 2 - n ^ 2 / m := by
    have : ∀ j, (s j - n / m) ^ 2 = s j ^ 2 - 2 * (n / m) * s j + (n / m) ^ 2 := fun j => by ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hs1,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp; ring
  -- the sum of the identity over all vertices
  have hdsum : ((m - 1 : ℝ) / m - η) * n * n ≤ ∑ v, (G.degree v : ℝ) := by
    have := Finset.card_nsmul_le_sum (univ : Finset V) (fun v => (G.degree v : ℝ)) _
      fun v _ => hdeg v
    rw [Finset.card_univ, nsmul_eq_mul, hn] at this
    linarith
  have htot : ∑ v, (G.degree v : ℝ) + ∑ v, (#(miss G c v) : ℝ) + ∑ j, s j ^ 2 =
      n * n + ∑ v, (#(nb G c (c v) v) : ℝ) := by
    rw [← hs2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      Finset.sum_congr rfl fun v _ => hid v, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, hn]
  have hmiss0 : 0 ≤ ∑ v, (#(miss G c v) : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hsq0 : 0 ≤ ∑ j, (s j - n / m) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have e1 : ((m - 1 : ℝ) / m - η) * n * n = n * n - n ^ 2 / m - η * n ^ 2 := by rw [hμ]; ring
  have hsq : ∑ j, (s j - n / m) ^ 2 ≤ 2 * η * n ^ 2 := by linarith
  have hmiss : ∑ v, (#(miss G c v) : ℝ) ≤ 2 * η * n ^ 2 := by linarith
  have hsize : ∀ j, |s j - n / m| ≤ β * n := by
    intro j
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    refine (Finset.single_le_sum (f := fun j => (s j - n / m) ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ j)).trans (hsq.trans ?_)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hlo : ∀ j, (1 / m - β) * n ≤ s j := fun j => by
    have := (abs_le.1 (hsize j)).1
    have e : (1 / m - β) * n = n / m - β * n := by ring
    linarith
  have hhi : ∀ j, s j ≤ (1 / m + β) * n := fun j => by
    have := (abs_le.1 (hsize j)).2
    have e : (1 / m + β) * n = n / m + β * n := by ring
    linarith
  refine ⟨hn0, hβ, hξ, fun v => ?_, hlo, hhi, fun v hv j => ?_, fun v hv => ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (by linarith) hn0.le).trans (hdeg v)
  · exact (Finset.mem_filter.1 hv).2.trans (by exact_mod_cast hcut v j)
  · have h1 : (#(nb G c (c v) v) : ℝ) < β * n := by simpa using hv
    have h2 := hid v
    have h3 := hlo (c v)
    have h4 := hdeg v
    rw [hμ] at h4
    have h5 : η * n ≤ β * n := mul_le_mul_of_nonneg_right hηβ hn0.le
    change _ + _ + s (c v) = _ at h2
    linarith
  · set B : Finset V := {v | v ∈ ({v | β * n ≤ (#(nb G c (c v) v) : ℝ)} : Finset V) ∨
      ξ * n < #(miss G c v)} with hB
    have h1 : (#B : ℝ) * (ξ * n) ≤ ∑ v ∈ B, ((#(nb G c (c v) v) : ℝ) + #(miss G c v)) := by
      rw [← nsmul_eq_mul]
      refine Finset.card_nsmul_le_sum _ _ _ fun v hv => ?_
      have h0 : (0 : ℝ) ≤ #(nb G c (c v) v) := Nat.cast_nonneg _
      have h0' : (0 : ℝ) ≤ #(miss G c v) := Nat.cast_nonneg _
      have h5 : ξ * n ≤ β * n := mul_le_mul_of_nonneg_right hξβ hn0.le
      rcases (Finset.mem_filter.1 hv).2 with h | h
      · have := (Finset.mem_filter.1 h).2
        linarith
      · linarith
    have h2 : ∑ v ∈ B, ((#(nb G c (c v) v) : ℝ) + #(miss G c v)) ≤ 3 * η * n ^ 2 := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun _ _ _ => by positivity).trans ?_
      rw [Finset.sum_add_distrib]; linarith
    have h3 : 3 * η * n ^ 2 ≤ ξ * n * (ξ * n) := by
      have : 3 * η * n ^ 2 ≤ ξ ^ 2 * n ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    exact le_of_mul_le_mul_right (h1.trans (h2.trans h3)) (by positivity)

end BlowupThresholdAccumulationPoints
