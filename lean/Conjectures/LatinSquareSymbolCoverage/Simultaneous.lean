import Conjectures.LatinSquareSymbolCoverage.Completion
import Conjectures.LatinSquareSymbolCoverage.Core

/-!
# The lemma and the simultaneous lower bounds

Both are conditional on `BarberKuhnLoOsthusTaylor`.
-/

namespace LatinSquareSymbolCoverage

open Finset Filter
open scoped Topology

/-- `m = ⌊n / log n⌋`, the number of marked labels in each class. -/
noncomputable def markCount (n : ℕ) : ℕ := ⌊(n : ℝ) / Real.log n⌋₊

lemma tendsto_log_nat : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- The elementary estimates on `m` for large `n`. -/
lemma eventually_markCount : ∀ᶠ n : ℕ in atTop,
    1000 ≤ Real.log n ∧ (markCount n : ℝ) * Real.log n ≤ n ∧
      (n : ℝ) ≤ 2 * (markCount n : ℝ) * Real.log n ∧ 300 * markCount n ≤ n ∧
      4 * Real.log n ^ 2 ≤ n := by
  filter_upwards [tendsto_log_nat.eventually_ge_atTop 1000,
    eventually_one_add_log_pow_le 2 (c := 1 / 4) (by norm_num), eventually_gt_atTop 0]
    with n hl hs hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set l := Real.log n with hlg
  have hl0 : 0 < l := by linarith
  have h1 : (markCount n : ℝ) ≤ n / l := Nat.floor_le (div_nonneg hn'.le hl0.le)
  have h2 : (n : ℝ) / l < markCount n + 1 := Nat.lt_floor_add_one _
  rw [le_div_iff₀ hl0] at h1
  rw [div_lt_iff₀ hl0] at h2
  have h4 : 4 * l ^ 2 ≤ n := by
    have : l ^ 2 ≤ (1 + l) ^ 2 := pow_le_pow_left₀ hl0.le (by linarith) 2
    linarith
  have h5 : 2 * l ≤ n := by
    have := mul_le_mul_of_nonneg_left (show 1 ≤ 2 * l by linarith) hl0.le
    linarith
  refine ⟨hl, h1, ?_, ?_, h4⟩
  · linarith
  · have h6 := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) (markCount n))
    have h7 : (300 : ℝ) * markCount n ≤ n := by
      have := Nat.cast_nonneg (α := ℝ) (markCount n)
      linarith
    exact_mod_cast h7

lemma three_eighths_le : (3 : ℝ) / 8 ≤ 1 - Real.exp (-(1 / 2)) := by
  have h1 : (8 / 5 : ℝ) ≤ Real.exp (1 / 2) := by
    have h2 : (8 / 5 : ℝ) ^ 2 ≤ Real.exp (1 / 2) ^ 2 := by
      rw [← Real.exp_nat_mul]
      have : ((2 : ℕ) : ℝ) * (1 / 2) = 1 := by norm_num
      rw [this]
      exact le_trans (by norm_num) Real.exp_one_gt_d9.le
    exact (sq_le_sq₀ (by norm_num) (Real.exp_nonneg _)).1 h2
  have h3 : Real.exp (-(1 / 2)) ≤ 5 / 8 := by
    rw [Real.exp_neg]
    exact (inv_anti₀ (by norm_num) h1).trans_eq (by norm_num)
  linarith

/-- **The lemma** (`RECTANGLES.md`), assuming the decomposition theorem. With `m = ⌊n / log n⌋`
there is, for every large `n`, one probability distribution on Latin squares of order `n` such
that each fixed rectangle in each of the three orientations with `a, b ≤ m` and `ab ≤ n log n`
misses fewer than `B / 4` labels with probability at most `2 exp (-B / 16)`, where
`B = m exp (-(ab + n) / (n - 11 m))`. -/
theorem random_square_lemma (hB : BarberKuhnLoOsthusTaylor) : ∀ᶠ n : ℕ in atTop,
    ∃ w : Square n → ℝ, (∀ L, 0 ≤ w L) ∧ ∑ L, w L = 1 ∧ (∀ L, w L ≠ 0 → IsLatin L) ∧
      ∀ (k : Fin 3) (X Y : Finset (Fin n)), X.card ≤ markCount n → Y.card ≤ markCount n →
        (X.card : ℝ) * Y.card ≤ n * Real.log n →
        ∀ B : ℝ, B = markCount n
            * Real.exp (-(((X.card : ℝ) * Y.card + n) / (n - 11 * markCount n))) →
          ∑ L ∈ univ.filter (fun L => ((missedIn L k X Y).card : ℝ) < B / 4), w L
            ≤ 2 * Real.exp (-B / 16) := by
  classical
  obtain ⟨n0, hcomp⟩ := exists_completion hB
  filter_upwards [eventually_markCount, eventually_ge_atTop (2 * n0),
    eventually_gt_atTop 0] with n hm hn0 hnpos
  obtain ⟨hl, hml, -, h300, hl2⟩ := hm
  set m := markCount n with hmdef
  have hn' : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hmn : m ≤ n := by omega
  -- the turns
  have hmem : ∀ (j : Fin 3) (p : Turn n), p ∈ marked n m j ↔ p.1 = j ∧ p.2.val < m := by
    intro j p
    simp only [marked, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq]
    constructor
    · rintro ⟨v, hv, rfl⟩; exact ⟨rfl, hv⟩
    · rintro ⟨rfl, hv⟩; exact ⟨p.2, hv, rfl⟩
  have hnd : ∀ j : Fin 3, (marked n m j).Nodup := fun j =>
    ((List.nodup_finRange n).filter _).map fun a b e => (Prod.mk.inj e).2
  have hlenj : ∀ j : Fin 3, (marked n m j).length ≤ m := by
    intro j
    rw [marked, List.length_map,
      ← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
    have : (((List.finRange n).filter fun v => decide (v.val < m)).toFinset).card
        ≤ (range m).card :=
      card_le_card_of_injOn (fun v => v.val) (fun v hv => by
        have := (List.mem_filter.1 (List.mem_toFinset.1 hv)).2
        exact mem_range.2 (of_decide_eq_true this)) Fin.val_injective.injOn
    simpa using this
  set all : List (Turn n) := marked n m 0 ++ marked n m 1 ++ marked n m 2 with hall
  have hallmem : ∀ p : Turn n, p ∈ all ↔ p.2.val < m := by
    intro p
    have h3 : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
    simp only [hall, List.mem_append, hmem]
    constructor
    · rintro ((⟨-, h⟩ | ⟨-, h⟩) | ⟨-, h⟩) <;> exact h
    · intro h
      rcases h3 p.1 with e | e | e
      · exact Or.inl (Or.inl ⟨e, h⟩)
      · exact Or.inl (Or.inr ⟨e, h⟩)
      · exact Or.inr ⟨e, h⟩
  have hdisj : ∀ i j : Fin 3, i ≠ j → List.Disjoint (marked n m i) (marked n m j) :=
    fun i j hij p hp hp' => hij (((hmem i p).1 hp).1.symm.trans ((hmem j p).1 hp').1)
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have hallnd : all.Nodup :=
    ((hnd 0).append (hnd 1) (hdisj 0 1 h01)).append (hnd 2)
      (List.disjoint_append_left.2 ⟨hdisj 0 2 h02, hdisj 1 2 h12⟩)
  have halllen : all.length ≤ 3 * m := by
    rw [hall, List.length_append, List.length_append]
    have := hlenj 0; have := hlenj 1; have := hlenj 2
    omega
  have h9m : 3 * (3 * m) ≤ n := by omega
  -- the distribution
  obtain ⟨L0, hL0⟩ := exists_isLatin n
  let complete : Triples n → Square n := fun T =>
    if h : ∃ L : Square n, IsLatin L ∧ ∀ t ∈ T, L (t 0) (t 1) = t 2 then h.choose else L0
  have hlatin : ∀ T, IsLatin (complete T) := by
    intro T
    simp only [complete]
    split
    · next h => exact h.choose_spec.1
    · exact hL0
  have hext : ∀ U, Inv all U → ∀ t ∈ U, complete U (t 0) (t 1) = t 2 := by
    intro U hU
    have h := hcomp n m (by omega) h300 all U hU halllen (fun p hp => (hallmem p).1 hp)
      (fun k v hv => (hallmem _).2 hv)
    simp only [complete, dite_eq_left h]
    exact h.choose_spec.2
  let w : Square n → ℝ := fun L => run all ∅ fun T => if complete T = L then 1 else 0
  have hsum : ∀ S : Finset (Square n),
      ∑ L ∈ S, w L = run all ∅ fun T => if complete T ∈ S then 1 else 0 := by
    intro S
    simp only [w]
    rw [← run_sum]
    refine congrArg _ (funext fun T => ?_)
    rw [sum_ite_eq]
  have hnil : Inv ([] : List (Turn n)) ∅ := inv_nil
  refine ⟨w, fun L => ?_, ?_, fun L hL => ?_, fun k X Y hX hY hab B hBdef => ?_⟩
  · have h1 := run_mono (ts := all) hnil (by simpa using hallnd)
      (f := fun _ => (0 : ℝ)) (g := fun T => if complete T = L then 1 else 0)
      (fun U _ _ _ => by split <;> norm_num)
    rwa [run_const hnil (by simpa using hallnd) (by rw [List.nil_append]; omega)] at h1
  · rw [hsum]
    simp only [mem_univ, ite_true]
    exact run_const hnil (by simpa using hallnd) (by rw [List.nil_append]; omega) 1
  · by_contra hbad
    refine hL ?_
    have h1 : (fun T => if complete T = L then (1 : ℝ) else 0) = fun _ => 0 :=
      funext fun T => ite_eq_right fun h => hbad (by rw [← h]; exact hlatin T)
    simp only [w, h1]
    exact run_const hnil (by simpa using hallnd) (by rw [List.nil_append]; omega) 0
  -- the estimate for one rectangle
  rw [hsum]
  simp only [mem_filter, mem_univ, true_and]
  set D : ℕ := n - 10 * m with hDdef
  have hD2 : 2 ≤ D := by
    have : (1000 : ℝ) ≤ n := by
      have := Real.log_le_sub_one_of_pos hn'
      linarith
    have : 1000 ≤ n := by exact_mod_cast this
    omega
  have hD0 : 0 < D := by omega
  have hroom : D + 3 * (3 * m) + m ≤ n := by omega
  have hmD : m + 1 ≤ D := by
    have : (1000 : ℝ) ≤ n := by
      have := Real.log_le_sub_one_of_pos hn'
      linarith
    have : 1000 ≤ n := by exact_mod_cast this
    omega
  have hDR : (D : ℝ) = n - 10 * m := by
    rw [hDdef, Nat.cast_sub (by omega)]
    push_cast; ring
  -- split the turns at the target class
  obtain ⟨ts1, ts3, hsplit, h1k, h3k⟩ : ∃ ts1 ts3, all = ts1 ++ marked n m k ++ ts3 ∧
      (∀ p ∈ ts1, p.1 ≠ k) ∧ (∀ p ∈ ts3, p.1 ≠ k) := by
    have h3 : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
    have ne : ∀ (i j : Fin 3), i ≠ j → ∀ p ∈ marked n m i, p.1 ≠ j := fun i j hij p hp =>
      ((hmem i p).1 hp).1 ▸ hij
    rcases h3 k with rfl | rfl | rfl
    · refine ⟨[], marked n m 1 ++ marked n m 2, by rw [List.nil_append, hall, List.append_assoc],
        fun p hp => absurd hp List.not_mem_nil, fun p hp => ?_⟩
      rcases List.mem_append.1 hp with hp | hp
      exacts [ne 1 0 h01.symm p hp, ne 2 0 h02.symm p hp]
    · exact ⟨marked n m 0, marked n m 2, rfl, ne 0 1 h01, ne 2 1 h12.symm⟩
    · refine ⟨marked n m 0 ++ marked n m 1, [], by rw [List.append_nil], fun p hp => ?_,
        fun p hp => absurd hp List.not_mem_nil⟩
      rcases List.mem_append.1 hp with hp | hp
      exacts [ne 0 2 h02 p hp, ne 1 2 h12 p hp]
  set u := (fresh ts1 (k + 1) X).card with hu
  set v := (fresh ts1 (k + 2) Y).card with hv
  set a := X.card with ha
  set b := Y.card with hb
  have hua : u ≤ a := card_filter_le _ _
  have hvb : v ≤ b := card_filter_le _ _
  have huv : u * v ≤ a * b := Nat.mul_le_mul hua hvb
  set e := a * b - u * v with he
  set cc : ℝ := 1 - Real.exp (-(1 / 2)) with hcc
  have hcc38 : 3 / 8 ≤ cc := three_eighths_le
  have hcc0 : 0 ≤ cc := le_trans (by norm_num) hcc38
  have hcc1 : cc ≤ 1 := sub_le_self _ (Real.exp_nonneg _)
  set q : ℝ := (1 - (v : ℝ) / D) ^ u with hq
  have hvD : v ≤ D := by omega
  have hq0 : 0 ≤ q := pow_nonneg (coeff_nonneg hvD) _
  set μ : ℝ := m * Real.exp (-(((e : ℝ) + n) / D)) with hμ
  have hμ0 : 0 ≤ μ := mul_nonneg (Nat.cast_nonneg _) (Real.exp_nonneg _)
  -- `B ≤ μ q ≤ μ`
  have hBμq : B ≤ μ * q := by
    have h1 : Real.exp (-((u : ℝ) * v / (D - v))) ≤ q := by
      have hDv : (0 : ℝ) < D - v := by
        have : (v : ℝ) + 1 ≤ D := by exact_mod_cast (show v + 1 ≤ D by omega)
        linarith
      have hD' : (0 : ℝ) < D := by exact_mod_cast hD0
      have h2 : Real.exp (-((v : ℝ) / (D - v))) ≤ 1 - (v : ℝ) / D := by
        have h3 : (0 : ℝ) < 1 - (v : ℝ) / D := by
          rw [sub_pos, div_lt_one hD']; linarith
        rw [← Real.le_log_iff_exp_le h3]
        refine le_trans (le_of_eq ?_) (Real.one_sub_inv_le_log_of_pos h3)
        have h4 : (1 : ℝ) - v / D = (D - v) / D := by
          rw [sub_div, div_self hD'.ne']
        have h5 := hDv.ne'
        rw [h4, inv_div]
        field_simp
        ring
      refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (Real.exp_nonneg _) h2 u)
      rw [← Real.exp_nat_mul]
      congr 1; ring
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 hμ0)
    rw [hBdef, hμ, mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Nat.cast_nonneg _)
    rw [← neg_add, neg_le_neg_iff]
    have hvm : (v : ℝ) ≤ m := by exact_mod_cast (show v ≤ m by omega)
    have hDv : (0 : ℝ) < D - v := by
      have : (v : ℝ) + 1 ≤ D := by exact_mod_cast (show v + 1 ≤ D by omega)
      linarith
    have hD11 : (0 : ℝ) < n - 11 * m := by
      have : (300 : ℝ) * m ≤ n := by exact_mod_cast h300
      linarith
    have hD11v : (n : ℝ) - 11 * m ≤ D - v := by rw [hDR]; linarith
    have heR : (e : ℝ) + u * v = a * b := by
      exact_mod_cast (show e + u * v = a * b by omega)
    have h5 : ((e : ℝ) + n) / D ≤ (e + n) / (D - v) :=
      div_le_div_of_nonneg_left (by positivity) hDv (sub_le_self _ (Nat.cast_nonneg _))
    have h6 : ((e : ℝ) + n) / (D - v) + u * v / (D - v) = (a * b + n) / (D - v) := by
      rw [← add_div, ← heR]; ring_nf
    have h7 : ((a : ℝ) * b + n) / (D - v) ≤ (a * b + n) / (n - 11 * m) :=
      div_le_div_of_nonneg_left (by positivity) hD11 hD11v
    linarith
  have hq1 : q ≤ 1 := pow_le_one₀ (coeff_nonneg hvD)
    (sub_le_self _ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
  have hBμ : B ≤ μ := hBμq.trans (mul_le_of_le_one_right hμ0 hq1)
  have hB0 : 0 ≤ B := by rw [hBdef]; positivity
  -- invariant bookkeeping
  have hnd' : (ts1 ++ marked n m k ++ ts3).Nodup := hsplit ▸ hallnd
  have hlen' : (ts1 ++ marked n m k ++ ts3).length ≤ 3 * m := hsplit ▸ halllen
  have hnd1 : (ts1 ++ marked n m k).Nodup := (List.nodup_append.1 hnd').1
  have hlen1 : (ts1 ++ marked n m k).length ≤ 3 * m := by
    rw [List.length_append] at hlen'; omega
  have hndts1 : ts1.Nodup := (List.nodup_append.1 hnd1).1
  have hlents1 : ts1.length ≤ 3 * m := by rw [List.length_append] at hlen1; omega
  set g : Triples n → ℝ := fun T =>
    if ((missedIn (complete T) k X Y).card : ℝ) < B / 4 then 1 else 0 with hg
  set zs : List (Fin n) := (List.finRange n).filter fun v => decide (v.val < m) with hzs
  have hmarked : marked n m k = zs.map fun z => (k, z) := rfl
  have hzsunhit : ∀ T : Triples n, zs.toFinset ∩ unhit m k X Y T = unhit m k X Y T := by
    intro T
    refine inter_eq_right.2 fun z hz => List.mem_toFinset.2 (List.mem_filter.2
      ⟨List.mem_finRange _, decide_eq_true (mem_filter.1 hz).2.1⟩)
  have hunhit0 : (unhit m k X Y (∅ : Triples n)).card = m := by
    have : unhit m k X Y (∅ : Triples n)
        = (univ : Finset (Fin m)).map ⟨Fin.castLE hmn, Fin.castLE_injective hmn⟩ := by
      ext z
      simp only [unhit, Finset.mem_filter, Finset.mem_univ, true_and, notMem_empty,
        IsEmpty.forall_iff, implies_true, and_true, Finset.mem_map, Function.Embedding.coeFn_mk]
      exact ⟨fun hz => ⟨⟨z.val, hz⟩, Fin.ext rfl⟩, fun ⟨a, ha⟩ => ha ▸ a.isLt⟩
    rw [this, card_map, card_univ, Fintype.card_fin]
  -- the turns after the start of the target class
  have htail : ∀ T1, Inv ts1 T1 →
      run (marked n m k) T1 (fun T2 => run ts3 T2 g)
        ≤ Real.exp (1 / 2 * (μ / 2)) * phi (1 / 2) D 0 (unhit m k X Y T1).card
          + Real.exp (-B / 16) := by
    intro T1 hT1
    set j := (unhit m k X Y T1).card with hj
    have hphi0 : phi (1 / 2) D 0 j = Real.exp (-(1 / 2) * j) := phi_zero _ _ _
    have hcomb : Real.exp (1 / 2 * (μ / 2)) * phi (1 / 2) D 0 j
        = Real.exp (1 / 2 * (μ / 2 - j)) := by
      rw [hphi0, ← Real.exp_add]; congr 1; ring
    rw [hcomb]
    have h9 : 3 * (ts1 ++ marked n m k).length ≤ n := by omega
    have hg1 : ∀ T, g T ≤ 1 := fun T => by
      simp only [hg]; split <;> norm_num
    have htrivial : run (marked n m k) T1 (fun T2 => run ts3 T2 g) ≤ 1 := by
      rw [← run_append]
      have hmk : (ts1 ++ (marked n m k ++ ts3)).Nodup := by rwa [← List.append_assoc]
      refine (run_mono hT1 hmk fun U _ _ _ => hg1 U).trans_eq (run_const hT1 hmk ?_ 1)
      rw [← List.append_assoc]; omega
    rcases le_or_gt (j : ℝ) (μ / 2) with hsmall | hbig
    · refine htrivial.trans (le_add_of_le_of_nonneg (Real.one_le_exp ?_) (Real.exp_nonneg _))
      linarith
    refine le_add_of_nonneg_of_le (Real.exp_nonneg _) ?_
    -- many targets left: each is missed with probability at least `q`
    have h1 : run (marked n m k) T1 (fun T2 => run ts3 T2 g)
        ≤ run (marked n m k) T1 (fun T2 => Real.exp (1 / 2 * (B / 4))
            * Real.exp (-(1 / 2) * (zs.toFinset ∩ unhit m k X Y T2).card)) := by
      refine run_mono hT1 hnd1 fun T2 hT2 _ _ => ?_
      rw [hzsunhit, ← Real.exp_add]
      have h9' : 3 * (ts1 ++ marked n m k ++ ts3).length ≤ n := by omega
      rcases lt_or_ge ((unhit m k X Y T2).card : ℝ) (B / 4) with h | h
      · refine (run_mono hT2 hnd' (g := fun _ => (1 : ℝ)) fun U _ _ _ => hg1 U).trans ?_
        rw [run_const hT2 hnd' h9']
        exact Real.one_le_exp (by linarith)
      have h0 : run ts3 T2 g ≤ run ts3 T2 (fun _ => (0 : ℝ)) := by
        refine run_mono hT2 hnd' fun U hU hsub hnew => ?_
        rw [← hsplit] at hU
        simp only [hg]
        refine le_of_eq (ite_eq_right fun hlt => ?_)
        refine absurd hlt (not_lt.2 (h.trans ?_))
        -- every unhit target is missed by the completed square
        have hsubset : unhit m k X Y T2 ⊆ missedIn (complete U) k X Y := by
          intro z hz
          obtain ⟨-, hzm, hz⟩ := mem_filter.1 hz
          refine Finset.mem_sdiff.2 ⟨Finset.mem_univ _, fun himg => ?_⟩
          obtain ⟨p, hp, hpz⟩ := mem_image.1 himg
          obtain ⟨hpX, hpY⟩ := (Finset.mem_filter.1 hp).2
          have hzall : (k, z) ∈ all := (hallmem _).2 hzm
          have hkk : k + 1 ≠ k := (fin3_ne k).1
          obtain ⟨t, ht, e1, e2⟩ := hU.full _ hzall (k + 1) hkk (coord (complete U) (k + 1) p)
          change t k = z at e1
          have htL := hext U hU t ht
          have hcoord : ∀ i : Fin 3, coord (complete U) i (t 0, t 1) = t i := by
            intro i
            fin_cases i <;> simp [coord, htL]
          have hpt : p = (t 0, t 1) := by
            refine coord_determines (hlatin U) hkk ?_ ?_
            · rw [hcoord]; exact e2.symm
            · rw [hcoord, e1, hpz]
          have htT2 : t ∈ T2 := by
            by_contra hnot
            obtain ⟨p', hp', e3⟩ := hnew t ht hnot
            have hp'z : p' = (k, z) := by
              have hne := h3k p' hp'
              have hmem' : p' ∈ all := hsplit ▸ List.mem_append_right _ hp'
              have hzmk : (k, z) ∈ marked n m k := (hmem k _).2 ⟨rfl, hzm⟩
              obtain ⟨t', ht', e4, e5⟩ := hT2.full (k, z) (List.mem_append_right _ hzmk)
                p'.1 hne p'.2
              have : t = t' := hU.latin t ht t' (by
                by_contra hnot'
                exact hnot' (by
                  have h2 : T2 ⊆ U := hsub
                  exact h2 ht')) k p'.1 (Ne.symm hne) (e1.trans e4.symm) (e3.trans e5.symm)
              exact absurd (this ▸ ht') hnot
            exact h3k p' hp' (congrArg Prod.fst hp'z)
          refine hz t htT2 e1 ?_ ?_
          · rw [← hcoord, ← hpt]; exact hpX
          · rw [← hcoord, ← hpt]; exact hpY
        exact_mod_cast card_le_card hsubset
      rw [run_const hT2 hnd' h9'] at h0
      exact h0.trans (Real.exp_nonneg _)
    refine h1.trans ?_
    rw [run_mul_left, hmarked]
    have hfu : (fresh ts1 (k + 1) X).card ≤ u := le_rfl
    have hfv : (fresh ts1 (k + 2) Y).card ≤ v := le_rfl
    have h2 := run_target (X := X) (Y := Y) (m := m) (k := k) (c := 3 * m) (D := D) hD0 hroom h9m
      (u := u) (v := v) (by omega) hvD (t := 1 / 2) (by norm_num) zs ts1 T1 hT1
      (hmarked ▸ hnd1) (hmarked ▸ hlen1) hfu hfv
    rw [hzsunhit, ← hj, ← hcc, ← hq] at h2
    refine (mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg _)).trans ?_
    have h3 : (1 - cc * q) ^ j ≤ Real.exp (-(cc * q) * j) := by
      rw [mul_comm (-(cc * q)), Real.exp_nat_mul]
      refine pow_le_pow_left₀ (sub_nonneg.2 ?_) ?_ j
      · exact (mul_le_mul hcc1 hq1 hq0 zero_le_one).trans_eq (one_mul 1)
      · have := Real.add_one_le_exp (-(cc * q)); linarith
    refine (mul_le_mul_of_nonneg_left h3 (Real.exp_nonneg _)).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h4 : 3 / 8 * (B / 2) ≤ cc * q * j := by
      have h5 : B / 2 ≤ q * j := by
        have := mul_le_mul_of_nonneg_left hbig.le hq0
        linarith
      rw [mul_assoc]
      exact mul_le_mul hcc38 h5 (by linarith) hcc0
    linarith
  -- the turns before the target class
  have hbefore : run ts1 ∅ (fun T1 => phi (1 / 2) D 0 (unhit m k X Y T1).card)
      ≤ phi (1 / 2) D e m := by
    have h := run_before (m := m) (k := k) (X := X) (Y := Y) (c := 3 * m) (D := D) hD0 hroom
      (by omega) h9m hX hY (t := 1 / 2) (by norm_num) ts1 [] ∅ 0 hnil (by simpa using hndts1)
      (by simpa using hlents1) (by simpa using h1k)
    have hop : openPairs ([] : List (Turn n)) k X Y - openPairs ([] ++ ts1) k X Y = e := by
      simp [openPairs, fresh, he, ha, hb, hu, hv]
    rwa [hop, Nat.zero_add, hunhit0] at h
  have hphi : phi (1 / 2) D e m ≤ Real.exp (-(cc * μ)) := by
    refine (phi_le_exp (by norm_num) D e m hD2 hmD).trans (Real.exp_le_exp.2 (neg_le_neg ?_))
    rw [← hcc, hμ, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hcc0
    have hD1 : (0 : ℝ) < D - 1 := by
      have : (2 : ℝ) ≤ D := by exact_mod_cast hD2
      linarith
    have hD' : (0 : ℝ) < D := by exact_mod_cast hD0
    have h1 : Real.exp (-(1 / ((D : ℝ) - 1))) ≤ 1 - 1 / (D : ℝ) := by
      have h3 : (0 : ℝ) < 1 - 1 / (D : ℝ) := by
        rw [sub_pos, div_lt_one hD']; linarith
      rw [← Real.le_log_iff_exp_le h3]
      refine le_trans (le_of_eq ?_) (Real.one_sub_inv_le_log_of_pos h3)
      have h4 : (1 : ℝ) - 1 / D = (D - 1) / D := by rw [sub_div, div_self hD'.ne']
      rw [h4, inv_div]
      field_simp
      ring
    have h2 : Real.exp (-((e : ℝ) / (D - 1))) ≤ (1 - 1 / (D : ℝ)) ^ e := by
      refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (Real.exp_nonneg _) h1 e)
      rw [← Real.exp_nat_mul]
      congr 1; ring
    have h5 : (e : ℝ) / (D - 1) ≤ (e + n) / D := by
      rw [div_le_div_iff₀ hD1 hD']
      have h6 : (e : ℝ) ≤ n * Real.log n := by
        refine le_trans ?_ hab
        exact_mod_cast (show e ≤ a * b from Nat.sub_le _ _)
      have h7 : Real.log n ≤ D - 1 := by
        have hm300 : (300 : ℝ) * m ≤ n := by exact_mod_cast h300
        have h8 : 4 * Real.log n ≤ n := by
          have := mul_le_mul_of_nonneg_left hl (show 0 ≤ Real.log n by linarith)
          linarith
        rw [hDR]; linarith
      have h8 := mul_le_mul_of_nonneg_left h7 hn'.le
      linarith
    have h9 := (Real.exp_le_exp.2 (neg_le_neg h5)).trans h2
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right h9 (Nat.cast_nonneg _)
  -- assemble
  have htotal : run all ∅ g ≤ Real.exp (1 / 2 * (μ / 2)) * phi (1 / 2) D e m
      + Real.exp (-B / 16) := by
    rw [hsplit, run_append, run_append]
    have h9 : 3 * ([] ++ ts1 : List (Turn n)).length ≤ n := by rw [List.nil_append]; omega
    have h1 := run_mono (ts := ts1) hnil (by simpa using hndts1)
      (f := fun T1 => run (marked n m k) T1 fun T2 => run ts3 T2 g)
      (g := fun T1 => Real.exp (1 / 2 * (μ / 2)) * phi (1 / 2) D 0 (unhit m k X Y T1).card
        + Real.exp (-B / 16)) (fun T1 hT1 _ _ => htail T1 (by simpa using hT1))
    refine h1.trans ?_
    rw [run_add, run_mul_left, run_const hnil (by simpa using hndts1) h9]
    exact add_le_add (mul_le_mul_of_nonneg_left hbefore (Real.exp_nonneg _)) le_rfl
  refine htotal.trans ?_
  have h1 : Real.exp (1 / 2 * (μ / 2)) * phi (1 / 2) D e m ≤ Real.exp (-B / 16) := by
    refine (mul_le_mul_of_nonneg_left hphi (Real.exp_nonneg _)).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_right hcc38 hμ0
    linarith
  linarith

end LatinSquareSymbolCoverage
