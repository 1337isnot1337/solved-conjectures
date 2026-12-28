import Conjectures.TournamentRank.Construction
import Conjectures.TournamentRank.Integers
import Conjectures.TournamentRank.Lower
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Sublinear rank with pairwise distinct positive integers

Open Problem 16 of Balachandran, Mathew and Mishra asks for a constant `c > 0` such that every
symmetric zero-diagonal real matrix with `M i j ∈ {a i, a j}` for `i ≠ j` has rank at least `c n`,
for `n` distinct positive reals `a i`. There is none, even for integers.

* `exists_rank_le`: for every `ε > 0` and all large `n` there are `n` distinct positive integers and
  such a matrix of rank at most `ε n`.
* `no_linear_rank_bound`: the question has a negative answer.
* `minRank_isLittleO_iff`: with labels bounded by `A n ≥ n`, the minimum rank is `o(n)` if and only
  if `A n / n → ∞`.
* `card_le_mul_rank` (in `Lower`): with at most `G < n` label values the rank is at least `n / G`.
-/

open Matrix Filter Asymptotics
open scoped Topology

namespace TournamentRank

/-- The labels `b i * s x` with consecutive large integers `s x` are distinct. -/
theorem products_injective {g m N : ℕ} {W : Type*} {b : Fin g → ℕ} (hb : StrictMono b)
    (hpos : ∀ i, 0 < b i) (hbm : ∀ i, b i ≤ m) {e : W → ℕ} (he : Function.Injective e)
    (heN : ∀ x, e x < N) :
    Function.Injective fun p : Fin g × W => b p.1 * (m * N + 1 + e p.2) := by
  have hlt : ∀ (i j : Fin g) (x y : W), i < j →
      b i * (m * N + 1 + e x) < b j * (m * N + 1 + e y) := by
    intro i j x y hij
    have h1 : b i + 1 ≤ b j := hb hij
    have h2 : b i * e x ≤ m * N := Nat.mul_le_mul (hbm i) (heN x).le
    calc b i * (m * N + 1 + e x) = b i * (m * N + 1) + b i * e x := by ring
      _ < b i * (m * N + 1) + (m * N + 1) := by omega
      _ = (b i + 1) * (m * N + 1) := by ring
      _ ≤ b j * (m * N + 1 + e y) := Nat.mul_le_mul h1 (Nat.le_add_right _ _)
  rintro ⟨i, x⟩ ⟨j, y⟩ h
  simp only at h
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact absurd h (hlt i j x y hij).ne
  · have h1 := Nat.eq_of_mul_eq_mul_left (hpos i) h
    have h2 : e x = e y := by omega
    rw [he h2]
  · exact absurd h (hlt j i y x hij).ne'

/-- The construction for given parameters, before the choice of the order `n`. The number of
tournament vertices is `N = r * 4 ^ (m * h)`. -/
theorem exists_block_matrix {g m : ℕ} {b : Fin g → ℕ} (hb : StrictMono b)
    (hpos : ∀ i, 0 < b i) (hdvd : ∀ i j, i < j → b j - b i ∣ b j) (hbm : ∀ i, b i ≤ m)
    (r h : ℕ) :
    ∃ (a : Fin g × (Fin r × (Fin m × Fin h → Fin 4)) → ℕ) (M : Matrix _ _ ℝ),
      Function.Injective a ∧ (∀ p, 0 < a p) ∧
      (∀ p, a p ≤ m * ((m + 1) * (r * 4 ^ (m * h)))) ∧ Admissible (fun p => (a p : ℝ)) M ∧
      (M.rank : ℝ) ≤ (r * 4 ^ (m * h) : ℝ) * (2 + 4 * (g * g * m) * (3 / 4) ^ h) := by
  have hcard : Fintype.card (Fin r × (Fin m × Fin h → Fin 4)) = r * 4 ^ (m * h) := by simp
  let E := Fintype.equivFinOfCardEq hcard
  let e : Fin r × (Fin m × Fin h → Fin 4) → ℕ := fun x => E x
  have he : Function.Injective e := Fin.val_injective.comp E.injective
  have heN : ∀ x, e x < r * 4 ^ (m * h) := fun x => (E x).2
  have hmult : ∀ i j, mult b i j ≤ m := fun i j => (Nat.div_le_self _ _).trans (hbm j)
  have hrank : ∀ t, (ind (CopyArc r m h t)).rank ≤ r * (3 ^ h * 4 ^ (m * h) / 4 ^ h) := by
    intro t
    refine (rank_copyArc_le r m h t).trans (Nat.mul_le_mul_left _ ?_)
    rw [Nat.le_div_iff_mul_le (by positivity), prod_innerDim]
  obtain ⟨M, hM, hMr⟩ := exists_admissible_of_arcs
    (fun x => m * (r * 4 ^ (m * h)) + 1 + e x) he hb hdvd hmult (copyArc_refl r m h)
    (copyArc_disjoint r m h) (copyArc_antisymm r m h) hrank
  refine ⟨_, M, products_injective hb hpos hbm he heN, fun p => ?_, fun p => ?_, hM, ?_⟩
  · exact Nat.mul_pos (hpos _) (by omega)
  · refine Nat.mul_le_mul (hbm _) ?_
    have := heN p.2
    rw [add_mul, one_mul]
    omega
  · rw [hcard] at hMr
    have h1 : ((3 ^ h * 4 ^ (m * h) / 4 ^ h : ℕ) : ℝ) ≤ 4 ^ (m * h) * (3 / 4) ^ h := by
      refine Nat.cast_div_le.trans (le_of_eq ?_)
      push_cast
      rw [div_pow]
      ring
    have h2 : (M.rank : ℝ) ≤ 2 * (r * 4 ^ (m * h)) +
        4 * (g * g * m) * (r * ((3 ^ h * 4 ^ (m * h) / 4 ^ h : ℕ) : ℝ)) := by
      exact_mod_cast hMr
    calc (M.rank : ℝ) ≤ 2 * (r * 4 ^ (m * h)) +
          4 * (g * g * m) * (r * (4 ^ (m * h) * (3 / 4) ^ h)) := by
          refine h2.trans ?_
          gcongr
      _ = _ := by ring

/-- For every `ε > 0` there is a constant `C` such that for all large `n` some admissible matrix
whose labels are `n` distinct positive integers at most `C n` has rank at most `ε n`. -/
theorem exists_rank_le_of_height {ε : ℝ} (hε : 0 < ε) : ∃ C n₀ : ℕ, ∀ n ≥ n₀,
    ∃ (a : Fin n → ℕ) (M : Matrix (Fin n) (Fin n) ℝ), Function.Injective a ∧
      (∀ i, 0 < a i ∧ a i ≤ C * n) ∧ Admissible (fun i => (a i : ℝ)) M ∧
      (M.rank : ℝ) ≤ ε * n := by
  obtain ⟨g, hg⟩ := exists_nat_gt (8 / ε)
  have hg0 : (0 : ℝ) < g := (by positivity : (0 : ℝ) < 8 / ε).trans hg
  have hgε : 8 < ε * g := by rwa [div_lt_iff₀' hε] at hg
  have hgn : 0 < g := by exact_mod_cast hg0
  obtain ⟨b, hb, hpos, hdvd⟩ := exists_difference_divisors g
  obtain ⟨m, hbm⟩ : ∃ m, ∀ i, b i ≤ m :=
    ⟨∑ i, b i, fun i => Finset.single_le_sum (fun j _ => Nat.zero_le (b j)) (Finset.mem_univ i)⟩
  obtain ⟨h, hh⟩ := exists_pow_lt_of_lt_one
    (show (0 : ℝ) < 1 / (2 * (g * g * m + 1)) by positivity) (show (3 / 4 : ℝ) < 1 by norm_num)
  have hsmall : 4 * ((g : ℝ) * g * m) * (3 / 4) ^ h ≤ 2 := by
    rw [lt_div_iff₀ (by positivity)] at hh
    have : (0 : ℝ) < (3 / 4) ^ h := by positivity
    nlinarith
  let q := g * 4 ^ (m * h)
  have hq : 0 < q := by positivity
  refine ⟨m * ((m + 1) * 2), q, fun n hn => ?_⟩
  let r := n / q + 1
  have hr1 : n ≤ r * q := by
    have h1 := Nat.div_add_mod n q
    have h2 := Nat.mod_lt n hq
    have h3 : r * q = q * (n / q) + q := by simp only [r]; ring
    omega
  have hr2 : r * q ≤ 2 * n := by
    have h1 := Nat.div_mul_le_self n q
    have h3 : r * q = n / q * q + q := by simp only [r]; ring
    omega
  have hN : g * (r * 4 ^ (m * h)) = r * q := by simp only [q]; ring
  obtain ⟨a, M, ha, hapos, hale, hM, hMr⟩ := exists_block_matrix hb hpos hdvd hbm r h
  have hcard : Fintype.card (Fin n) ≤
      Fintype.card (Fin g × (Fin r × (Fin m × Fin h → Fin 4))) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun]
    rwa [hN]
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hcard
  refine ⟨fun i => a (f i), M.submatrix f f, ha.comp f.injective, fun i => ⟨hapos _, ?_⟩,
    hM.submatrix f.injective, ?_⟩
  · refine (hale _).trans ?_
    have h1 : r * 4 ^ (m * h) ≤ 2 * n :=
      (Nat.le_mul_of_pos_left _ hgn).trans (hN.le.trans hr2)
    calc m * ((m + 1) * (r * 4 ^ (m * h))) ≤ m * ((m + 1) * (2 * n)) := by gcongr
      _ = m * ((m + 1) * 2) * n := by ring
  · have h1 : ((M.submatrix f f).rank : ℝ) ≤ M.rank := by exact_mod_cast Matrix.rank_submatrix_le M f f
    have h2 : (g : ℝ) * (r * 4 ^ (m * h)) ≤ 2 * n := by exact_mod_cast hN.le.trans hr2
    have h3 : (0 : ℝ) ≤ r * 4 ^ (m * h) := by positivity
    have h4 : (M.rank : ℝ) ≤ (r * 4 ^ (m * h)) * 4 :=
      hMr.trans (mul_le_mul_of_nonneg_left (by linarith) h3)
    have h5 : (r * 4 ^ (m * h) : ℝ) * 8 ≤ (r * 4 ^ (m * h)) * (ε * g) :=
      mul_le_mul_of_nonneg_left hgε.le h3
    have h6 := mul_le_mul_of_nonneg_left h2 hε.le
    linarith

/-- **Main theorem.** For every `ε > 0` and all large `n` there are `n` distinct positive integers
`a i` and a symmetric zero-diagonal real matrix with `M i j ∈ {a i, a j}` for `i ≠ j` whose rank is
at most `ε n`. -/
theorem exists_rank_le {ε : ℝ} (hε : 0 < ε) : ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∃ (a : Fin n → ℕ) (M : Matrix (Fin n) (Fin n) ℝ), Function.Injective a ∧ (∀ i, 0 < a i) ∧
      M.IsSymm ∧ (∀ i, M i i = 0) ∧ (∀ i j, i ≠ j → M i j = a i ∨ M i j = a j) ∧
      (M.rank : ℝ) ≤ ε * n := by
  obtain ⟨C, n₀, h⟩ := exists_rank_le_of_height hε
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨a, M, ha, hpos, hM, hr⟩ := h n hn
  exact ⟨a, M, ha, fun i => (hpos i).1, hM.symm, hM.diag, hM.entry, hr⟩

/-- Open Problem 16 of Balachandran, Mathew and Mishra has a negative answer: no constant `c > 0`
bounds the rank below by `c n` for all lists of `n` distinct positive reals. -/
theorem no_linear_rank_bound : ¬ ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (a : Fin n → ℝ),
    Function.Injective a → (∀ i, 0 < a i) → ∀ M : Matrix (Fin n) (Fin n) ℝ, M.IsSymm →
      (∀ i, M i i = 0) → (∀ i j, i ≠ j → M i j = a i ∨ M i j = a j) → c * n ≤ M.rank := by
  rintro ⟨c, hc, h⟩
  obtain ⟨n₀, hn⟩ := exists_rank_le (half_pos hc)
  obtain ⟨a, M, ha, hpos, hs, hd, he, hr⟩ := hn (n₀ + 1) (Nat.le_succ _)
  have h1 := h _ (fun i => (a i : ℝ)) (Nat.cast_injective.comp ha)
    (fun i => Nat.cast_pos.2 (hpos i)) M hs hd he
  have h2 : (0 : ℝ) < c * (n₀ + 1 : ℕ) := by positivity
  linarith

/-! ### The minimum rank and the height criterion -/

/-- The ranks of the admissible matrices on `n` distinct positive integers at most `A`. -/
def rankSet (n A : ℕ) : Set ℕ :=
  {k | ∃ (a : Fin n → ℕ) (M : Matrix (Fin n) (Fin n) ℝ), Function.Injective a ∧
    (∀ i, 0 < a i ∧ a i ≤ A) ∧ Admissible (fun i => (a i : ℝ)) M ∧ M.rank = k}

/-- The minimum rank of an admissible matrix on `n` distinct positive integers at most `A`. It is
used only for `n ≤ A`, where `rankSet n A` is nonempty. -/
noncomputable def minRank (n A : ℕ) : ℕ := sInf (rankSet n A)

/-- The minimum rank over all lists of `n` distinct positive integers. -/
noncomputable def minRankInt (n : ℕ) : ℕ := sInf (⋃ A, rankSet n A)

theorem rankSet_nonempty {n A : ℕ} (h : n ≤ A) : (rankSet n A).Nonempty := by
  refine ⟨_, fun i => i + 1, of fun i j => if i = j then 0 else (((max i j : Fin n) : ℕ) : ℝ) + 1,
    fun i j hij => Fin.ext (by simpa using hij),
    fun i => ⟨Nat.succ_pos _, (Nat.succ_le_of_lt i.2).trans h⟩,
    ⟨?_, ?_, ?_⟩, rfl⟩
  · ext i j
    simp [eq_comm, max_comm]
  · intro i
    simp
  · intro i j hij
    rcases le_total i j with h | h
    · right
      simp [hij, h]
    · left
      simp [hij, h]

theorem minRank_mem {n A : ℕ} (h : n ≤ A) : minRank n A ∈ rankSet n A :=
  Nat.sInf_mem (rankSet_nonempty h)

theorem minRankInt_mem (n : ℕ) : minRankInt n ∈ ⋃ A, rankSet n A :=
  Nat.sInf_mem ((rankSet_nonempty le_rfl).mono (Set.subset_iUnion _ n))

/-- The main theorem in the notation of the written proof: the minimum rank is `o(n)`. -/
theorem minRankInt_isLittleO : (fun n => (minRankInt n : ℝ)) =o[atTop] fun n => (n : ℝ) := by
  refine isLittleO_iff.2 fun ε hε => ?_
  obtain ⟨C, n₀, h⟩ := exists_rank_le_of_height hε
  filter_upwards [eventually_ge_atTop n₀] with n hn
  obtain ⟨a, M, ha, hpos, hM, hr⟩ := h n hn
  have h1 : minRankInt n ≤ M.rank :=
    Nat.sInf_le (Set.mem_iUnion.2 ⟨C * n, a, M, ha, hpos, hM, rfl⟩)
  rw [Real.norm_natCast, Real.norm_natCast]
  exact (Nat.cast_le.2 h1).trans hr

/-- **Corollary.** Let `A n ≥ n`. The minimum rank over the admissible matrices on `n` distinct
positive integers at most `A n` is `o(n)` if and only if `A n / n → ∞`. -/
theorem minRank_isLittleO_iff {A : ℕ → ℕ} (hA : ∀ n, n ≤ A n) :
    ((fun n => (minRank n (A n) : ℝ)) =o[atTop] fun n => (n : ℝ)) ↔
      Tendsto (fun n => (A n : ℝ) / n) atTop atTop := by
  constructor
  · intro ho
    refine tendsto_atTop.2 fun K => ?_
    obtain ⟨t, ht⟩ := pow_unbounded_of_one_lt (2 * K) (one_lt_two : (1 : ℝ) < 2)
    have hε : (0 : ℝ) < 1 / (4 * (t + 1)) := by positivity
    filter_upwards [isLittleO_iff.1 ho hε, eventually_gt_atTop (4 * t)] with n hn hnt
    by_contra hlt
    push Not at hlt
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le _).trans_lt hnt
    rw [div_lt_iff₀ hn0] at hlt
    obtain ⟨a, M, ha, hpos, hM, hr⟩ := minRank_mem (hA n)
    have h1 := card_le_of_labels_le ha (fun i => (hpos i).1) (fun i => (hpos i).2) hM t
    rw [hr, Fintype.card_fin] at h1
    have h2 : (n : ℝ) ≤ t * (minRank n (A n) + 1) + ((A n / 2 ^ t : ℕ) : ℝ) := by
      exact_mod_cast h1
    have h3 : ((A n / 2 ^ t : ℕ) : ℝ) ≤ n / 2 := by
      refine Nat.cast_div_le.trans ?_
      push_cast
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    rw [Real.norm_natCast, Real.norm_natCast, one_div, ← div_eq_inv_mul,
      le_div_iff₀ (by positivity)] at hn
    have h4 : (4 * t : ℝ) < n := by exact_mod_cast hnt
    have h5 : (0 : ℝ) ≤ minRank n (A n) := Nat.cast_nonneg _
    nlinarith
  · intro ht
    refine isLittleO_iff.2 fun ε hε => ?_
    obtain ⟨C, n₀, h⟩ := exists_rank_le_of_height hε
    filter_upwards [eventually_ge_atTop n₀, eventually_gt_atTop 0,
      tendsto_atTop.1 ht (C : ℝ)] with n hn hn0 hC
    obtain ⟨a, M, ha, hpos, hM, hr⟩ := h n hn
    have hCA : C * n ≤ A n := by
      rw [le_div_iff₀ (by exact_mod_cast hn0)] at hC
      exact_mod_cast hC
    have h1 : minRank n (A n) ≤ M.rank :=
      Nat.sInf_le ⟨a, M, ha, fun i => ⟨(hpos i).1, (hpos i).2.trans hCA⟩, hM, rfl⟩
    rw [Real.norm_natCast, Real.norm_natCast]
    exact (Nat.cast_le.2 h1).trans hr

end TournamentRank
