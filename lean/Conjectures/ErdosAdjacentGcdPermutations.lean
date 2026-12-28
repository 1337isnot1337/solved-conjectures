import Conjectures.ErdosAdjacentGcdPermutations.Examples
import Conjectures.ErdosAdjacentGcdPermutations.Attain

/-!
# Adjacent gcds in permutations of the positive integers

For a permutation `a` of the positive integers put `g a i = gcd (a i) (a (i + 1))` and
`L a = liminf g a i / i`, and let `gam` be the supremum of `L a` over all permutations.  Erdős,
Freud and Hegyvári suggested that `1 / 2` is the sharp upper bound for `L a`.

* `counterexamples`: there are permutations with `L a = 108 / 215` and `L b = 125 / 248`, both
  greater than `1 / 2`.
* `L_le_upper`: every permutation has `L a ≤ 13 / 24`.
* `finite_approximation`: bounds for `gam` from a finite minimization, with an explicit bound for
  their difference that tends to zero.
* `exists_L_eq_gam`: one permutation attains `gam`.

The submodules contain the joining construction (`Join`, `Basic`), the densities (`Density`,
`Scale`), the two families of blocks (`Family`, `Examples`), Appendix A (`Weights`, `ListIneq`,
`Upper`) and Appendix B (`Finite`, `Lower`, `UpperFinite`, `Glue`, `Attain`).
-/

namespace ErdosAdjacentGcdPermutations

open Filter Topology
open scoped ENNReal

/-- **Main theorem.**  Two permutations of the positive integers whose adjacent gcds have liminf
ratio `108 / 215` and `125 / 248`.  Both have `gcd = 8` at position `18`, so neither satisfies
`g i > i / 2` at every position. -/
theorem counterexamples : ∃ a b : Equiv.Perm ℕ+,
    L a = 108 / 215 ∧ L b = 125 / 248 ∧ (1 / 2 : ℝ≥0∞) < 108 / 215 ∧
      (108 / 215 : ℝ≥0∞) < 125 / 248 ∧ g a 18 = 8 ∧ g b 18 = 8 := by
  obtain ⟨a, ha, ha'⟩ := exists_first
  obtain ⟨b, hb, hb'⟩ := exists_second
  refine ⟨a, b, ha, hb, ?_, ?_, ha', hb'⟩
  · rw [ENNReal.div_lt_iff (by simp) (by simp), ← ENNReal.toReal_lt_toReal (by simp)
      (by finiteness)]
    norm_num
  · rw [← ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)]
    norm_num

/-- The liminf of the second permutation written out in full. -/
theorem exact_liminf : ∃ a : Equiv.Perm ℕ+,
    liminf (fun i : ℕ+ =>
      (Nat.gcd (a i : ℕ) (a (i + 1) : ℕ) : ℝ≥0∞) / ((i : ℕ) : ℝ≥0∞)) atTop =
      (125 : ℝ≥0∞) / 248 := by
  obtain ⟨b, hb, -⟩ := exists_second
  exact ⟨b, hb⟩

/-- One permutation, fixed before `c`, satisfies `g i > c * i` for all large `i`, for every real
`c < 125 / 248`. -/
theorem eventually_gcd_gt : ∃ b : Equiv.Perm ℕ+, ∀ c : ℝ, c < 125 / 248 →
    ∃ I : ℕ+, ∀ i ≥ I, c * ((i : ℕ) : ℝ) < Nat.gcd (b i : ℕ) (b (i + 1) : ℕ) := by
  obtain ⟨b, hb, -⟩ := exists_second
  refine ⟨b, fun c hc => eventually_atTop.1 (eventually_of_lt_L ?_)⟩
  have e : (125 / 248 : ℝ≥0∞) = ENNReal.ofReal (125 / 248) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  rw [hb, e]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 hc

/-- The suggested value `1 / 2` is not an upper bound for all permutations. -/
theorem not_forall_le_half : ¬ ∀ a : Equiv.Perm ℕ+, L a ≤ 1 / 2 := by
  obtain ⟨a, -, ha, -, h, -⟩ := counterexamples
  exact fun h' => absurd (ha ▸ h' a) (not_le.2 h)

/-- The bounds of the main theorem and Appendix A for the supremum. -/
theorem gam_bounds : 125 / 248 ≤ gam ∧ gam ≤ 13 / 24 := by
  obtain ⟨b, hb, -⟩ := exists_second
  exact ⟨hb ▸ le_iSup L b, iSup_le L_le_upper⟩

/-- **Appendix B.1.**  For `j ≥ 2` and `M ≥ 1`, the finite minimization over partitions of the
`j`-smooth numbers up to `M` bounds `gam` on both sides.  Some `M ≥ 1` has `tauB j M ≤ 1 / j`, and
for every such `M` the two bounds differ by at most `2 / (j (1 - 1/j)) + 2 / (j (1 - 1/j)²)`. -/
theorem finite_approximation (j : ℕ) (hj : 2 ≤ j) :
    (∀ M, 1 ≤ M → ENNReal.ofReal (1 / CB j M) ≤ gam ∧
      gam ≤ ENNReal.ofReal ((1 + 2 / j) / QB j M) ∧
      1 - tauB j M ≤ QB j M ∧ QB j M ≤ 2 * (1 - tauB j M)) ∧
    (∃ M, 1 ≤ M ∧ tauB j M ≤ 1 / j) ∧
    ∀ M, 1 ≤ M → tauB j M ≤ 1 / j →
      (1 + 2 / j) / QB j M - 1 / CB j M ≤
        2 / (j * (1 - 1 / j)) + 2 / (j * (1 - 1 / j) ^ 2) :=
  ⟨fun _ hM => ⟨lower_bound j hM, upper_bound (by omega) hM, le_QB j _, QB_le j _⟩,
    exists_tauB_le (by omega), fun _ hM hτ => (interval_width hj hM hτ).2⟩

/-- The bound for the difference in `finite_approximation` tends to zero. -/
theorem width_tendsto : Tendsto (fun j : ℕ =>
    2 / ((j : ℝ) * (1 - 1 / j)) + 2 / (j * (1 - 1 / j) ^ 2)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun j : ℕ => 1 - 1 / (j : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).const_sub 1
  have h2 := tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)
  have h3 := (h2.div h1 one_ne_zero).add (h2.div (h1.pow 2) (by norm_num))
  simpa [div_div] using h3

open Filter Topology Finset

/-- **Appendix B.2 for blocks given as lists.**  The lists `B i` partition the positive integers,
the label `t i` is at most the smallest adjacent gcd of `B i`, and finitely many labels lie below
each cutoff.  If the sum of `|B i| + 1` over `t i ≤ u` is at most `(D + ε) u` for all large `u`,
some permutation has `L ≥ 1 / D`. -/
theorem realize_lists {ι : Type*} (B : ι → List ℕ) (t : ι → ℕ) (hne : ∀ i, B i ≠ [])
    (hnd : ∀ i, (B i).Nodup) (hpos : ∀ i, ∀ n ∈ B i, 0 < n)
    (hpart : ∀ n, 0 < n → ∃! i, n ∈ B i) (ht : ∀ i, t i ≤ blockGcd (B i))
    (hfin : ∀ u, {i | t i ≤ u}.Finite) {D : ℝ} (hD : 0 < D)
    (hH : ∀ D' > D, ∀ᶠ u : ℕ in atTop,
      ((∑ i ∈ (hfin u).toFinset, ((B i).length + 1) : ℕ) : ℝ) ≤ D' * u) :
    ∃ π : Equiv.Perm ℕ+, ENNReal.ofReal (1 / D) ≤ L π := by
  classical
  have hι : Nonempty ι := ⟨(hpart 1 one_pos).choose⟩
  choose! b hb hbu using hpart
  have hbe : ∀ i, ∀ n ∈ B i, b n = i := fun i n hn => (hbu n (hpos i n hn) i hn).symm
  have hch := fun i => (le_blockGcd (d := blockGcd (B i)) (hne i) (hpos i)).1 le_rfl
  let nx : ℕ → ℕ := fun n => if n = 0 then 0 else (B (b n))[(B (b n)).idxOf n + 1]?.getD 0
  have hnx : ∀ n, nx n ≠ 0 → 0 < n ∧ ∃ h : (B (b n)).idxOf n + 1 < (B (b n)).length,
      nx n = (B (b n))[(B (b n)).idxOf n + 1] := by
    intro n hn
    have h0 : n ≠ 0 := fun h => hn (by simp [nx, h])
    by_cases h : (B (b n)).idxOf n + 1 < (B (b n)).length
    · exact ⟨by omega, h, by simp [nx, h0, h]⟩
    · exact absurd (by simp [nx, List.getElem?_eq_none (not_lt.1 h)]) hn
  have hblk : ∀ n, nx n ≠ 0 → b (nx n) = b n := by
    intro n hn
    obtain ⟨-, h, e⟩ := hnx n hn
    exact hbe _ _ (e ▸ List.getElem_mem h)
  have hidx : ∀ n, nx n ≠ 0 → (B (b (nx n))).idxOf (nx n) = (B (b n)).idxOf n + 1 := by
    intro n hn
    rw [hblk n hn]
    obtain ⟨-, h, e⟩ := hnx n hn
    rw [e, (hnd _).idxOf_getElem]
  have hgcd : ∀ n, nx n ≠ 0 → blockGcd (B (b n)) ≤ Nat.gcd n (nx n) := by
    intro n hn
    obtain ⟨-, h, e⟩ := hnx n hn
    have h2 := List.isChain_iff_getElem.1 (hch (b n)).1 _ h
    rw [List.getElem_idxOf] at h2
    rw [e]
    exact h2
  let P : Part :=
    { nxt := nx
      lab := fun n => t (b n)
      rk := fun n => (B (b n)).idxOf n
      zero := by simp [nx]
      inj := by
        intro m n h e
        have h' : nx n ≠ 0 := e ▸ h
        have h1 := hidx m h
        have h2 := hidx n h'
        have h3 : b m = b n := by rw [← hblk m h, ← hblk n h', e]
        rw [e, h2, h3] at h1
        exact ((List.idxOf_inj (hb n (hnx n h').1)).1 (by omega)).symm
      rk_nxt := hidx
      lab_nxt := fun n h => by rw [hblk n h]
      gcd_ge := fun n _ h => (ht _).trans (hgcd n h)
      lab_le := fun n hn => (ht _).trans ((hch _).2 n (hb n hn))
      fin := fun u => by
        refine ((hfin u).biUnion fun i _ => (B i).toFinset.finite_toSet).subset fun n hn => ?_
        exact Set.mem_biUnion (x := b n) hn.2 (by simpa using hb n hn.1) }
  have hlow : ∀ u, P.low u = (hfin u).toFinset.biUnion fun i => (B i).toFinset := by
    intro u
    ext n
    simp only [Part.mem_low, mem_biUnion, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
      List.mem_toFinset]
    constructor
    · exact fun h => ⟨b n, h.2, hb n h.1⟩
    · rintro ⟨i, h1, h2⟩
      exact ⟨hpos i n h2, by change t (b n) ≤ u; rwa [hbe i n h2]⟩
  have hw : ∀ i, ∑ n ∈ (B i).toFinset, P.w n = (B i).length + 1 := by
    intro i
    have hc : (B i).IsChain fun x y => nx x = y := by
      refine List.isChain_iff_getElem.2 fun k hk => ?_
      have h1 : (B i).idxOf (B i)[k] = k := (hnd i).idxOf_getElem k (by omega)
      have h2 := hpos i _ (List.getElem_mem (Nat.lt_of_succ_lt hk))
      have h3 := hbe i _ (List.getElem_mem (Nat.lt_of_succ_lt hk))
      simp [nx, h1, h2.ne', h3, hk]
    have hl : ∀ s, (B i).getLast? = some s → nx s = 0 := by
      intro s hs
      rw [List.getLast?_eq_getElem?] at hs
      obtain ⟨h1, rfl⟩ := List.getElem?_eq_some_iff.1 hs
      have h2 : (B i).idxOf (B i)[(B i).length - 1] = (B i).length - 1 :=
        (hnd i).idxOf_getElem _ h1
      have h3 := hbe i _ (List.getElem_mem h1)
      have h4 : (B i).length - 1 + 1 = (B i).length := by omega
      simp [nx, h2, h3, h4]
    obtain ⟨x, B', hx⟩ := List.exists_cons_of_ne_nil (hne i)
    have := chain_cost nx (fun _ => 1) (B i).toFinset
      (fun h => absurd (hpos i 0 (List.mem_toFinset.1 h)) (lt_irrefl 0))
      (fun s hs _ => ⟨rfl, by
        exact_mod_cast Nat.gcd_pos_of_pos_left _ (hpos i s (List.mem_toFinset.1 hs))⟩) B' x
    rw [← hx] at this
    have h1 := (this (fun s hs => List.mem_toFinset.2 hs) hc hl).1
    rw [← List.sum_toFinset _ (hnd i)] at h1
    simp only [div_one] at h1
    exact_mod_cast h1
  refine P.realize hD fun D' hD' => (hH D' hD').mono fun u hu => ?_
  have h1 : P.H u = ∑ i ∈ (hfin u).toFinset, ((B i).length + 1) := by
    rw [Part.H, hlow, sum_biUnion]
    · exact sum_congr rfl fun i _ => hw i
    · intro i _ k _ hik
      refine Finset.disjoint_left.2 fun n h1 h2 => hik ?_
      rw [← hbe i n (List.mem_toFinset.1 h1), hbe k n (List.mem_toFinset.1 h2)]
  rw [h1]
  exact hu

/-- The suggested value is not the supremum. -/
theorem half_lt_gam : (1 / 2 : ℝ≥0∞) < gam := by
  obtain ⟨a, -, ha, -, h, -⟩ := counterexamples
  exact lt_of_lt_of_le h (ha ▸ le_iSup L a)

end ErdosAdjacentGcdPermutations
