import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Infsep

/-!
# Sets of nearly full measure that avoid two-summand patterns

For a finite `P ⊂ ℝ` with at least two points let `R(P)` be its diameter divided by the smallest
distance between distinct points (`spread P`).  Suppose `X ⊂ ℝ` has finite subsets `P` with
`|P| → ∞` along which `log R(P) = o(|P|² / log |P|)` (`HasSpreadBlocks X`), and let `Y ⊂ ℝ` be
any infinite set.  For every `η > 0` there is a compact `E ⊆ [0, 1]` of Lebesgue measure greater
than `1 - η` that contains no translate of `t (X + Y)` or `t (X - Y)` for any real `t ≠ 0`
(`exists_compact_avoiding_sumsets`).  The written proof is
`results/erdos-120-similarity/SUMSETS.md`.

This is a partial result on the Erdős similarity problem.  The problem for an arbitrary infinite
set, and for a sum of two arbitrary infinite sets, stays open, and nothing here applies to a
summand by itself.

The proof follows the written argument.  The probability over independent uniform integers is a
count of functions.

* `card_not_dense`: for a fixed dilation, few digit vectors `r` give a frequency
  `∑ (r j + 1) / (B b_j)` whose phases on the offsets `b_l` are not `2 / L`-dense modulo one.
* `dense_of_phaseCell_eq`: finitely many dilations represent all dilations in `[1, 2]`, for every
  digit vector at once.
* `exists_assignment`: the union bound over independent draws, one draw for each interval.
* `exists_budget`: the hypothesis on `R(P)` makes the union bound succeed.
* `exists_frequencies`, `volume_iUnion_arcs_le`, `exists_open_of_block`: a small open set meets
  every copy in `[0, 1]` with dilation in `[1, 2]`.

One simplification: a copy inside `E` lies in `[0, 1]`, so the deleted set only has to meet the
copies that lie in `[0, 1]`, and finitely many intervals covering `[0, 1]` suffice for each
factor-two range of dilations.  The frequencies are repeated periodically over the intervals, but
the deleted set itself is not periodic, and no averaging over translates is needed.
-/

open MeasureTheory Set Filter Topology Pointwise

namespace Erdos120Sumsets

/-! ### One random frequency -/

/-- Some integer multiple `r + 1 ∈ {1, …, B}` of a step `σ ≥ 1 / B` brings a given phase within
`σ` of an integer. -/
lemma exists_digit {B : ℕ} (hB : 0 < B) {σ : ℝ} (hσ : 1 / (B : ℝ) ≤ σ) (φ : ℝ) :
    ∃ r : Fin B, ∃ n : ℤ, |φ + ((r : ℝ) + 1) * σ - n| ≤ σ := by
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have hσ0 : 0 < σ := lt_of_lt_of_le (by positivity) hσ
  have h0 := Int.fract_nonneg (-φ)
  have h1 := Int.fract_lt_one (-φ)
  have h2 := Int.floor_add_fract (-φ)
  set θ := Int.fract (-φ)
  have hq : 0 ≤ θ / σ := by positivity
  have hf := Nat.floor_le hq
  have hf' := Nat.lt_floor_add_one (θ / σ)
  rw [le_div_iff₀ hσ0] at hf
  rw [div_lt_iff₀ hσ0] at hf'
  have hBσ : 1 ≤ σ * B := by rwa [div_le_iff₀ hB'] at hσ
  refine ⟨⟨⌊θ / σ⌋₊, ?_⟩, -⌊-φ⌋, ?_⟩
  · rw [Nat.floor_lt hq, div_lt_iff₀ hσ0]
    nlinarith
  · push_cast
    rw [abs_le]
    constructor <;> nlinarith

open scoped Classical in
/-- Successive conditioning, as a count: reveal the integers from the last index to the first.
At each index at least one of the `B` values brings the partial sum close to the target. -/
lemma card_no_partial_hit {B : ℕ} (hB : 0 < B) (τ : ℝ) :
    ∀ (k : ℕ) (c : Fin k → Fin k → ℝ), (∀ i, 1 / (B : ℝ) ≤ c i i) →
      (Finset.univ.filter fun r : Fin k → Fin B => ∀ i, ∀ n : ℤ,
        c i i < |(∑ j, if i ≤ j then c i j * ((r j : ℝ) + 1) else 0) - τ - n|).card
        ≤ (B - 1) ^ k := by
  classical
  intro k
  induction k with
  | zero => intro c _; exact (Finset.card_le_univ _).trans (by simp)
  | succ k ih =>
    intro c hc
    have ih' := ih (fun i j => c i.succ j.succ) (fun i => hc i.succ)
    set T := Finset.univ.filter fun r : Fin k → Fin B => ∀ i, ∀ n : ℤ,
        c i.succ i.succ <
          |(∑ j, if i ≤ j then c i.succ j.succ * ((r j : ℝ) + 1) else 0) - τ - n|
    refine (Finset.card_le_mul_card_image_of_maps_to (t := T)
      (f := fun r : Fin (k + 1) → Fin B => (Fin.tail r : Fin k → Fin B))
      ?_ (B - 1) ?_).trans ?_
    · intro r hr
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      intro i n
      have := hr i.succ n
      simpa [Fin.sum_univ_succ, Fin.tail, Fin.succ_le_succ_iff] using this
    · intro r' _
      obtain ⟨d, n, hd⟩ := exists_digit hB (hc 0)
        ((∑ j : Fin k, c 0 j.succ * ((r' j : ℝ) + 1)) - τ)
      have hcard : (Finset.univ.erase d).card = B - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      rw [← hcard]
      refine Finset.card_le_card_of_injOn (fun r => r 0) ?_ ?_
      · intro r hr
        simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
          Set.mem_ofPred_eq] at hr
        obtain ⟨hr, rfl⟩ := hr
        have h := hr 0 n
        simp only [Finset.coe_erase, Finset.coe_univ, Set.mem_sdiff, Set.mem_univ,
          Set.mem_singleton_iff, true_and]
        rintro rfl
        refine absurd hd (not_le.2 (h.trans_eq ?_))
        simp only [Fin.sum_univ_succ, Fin.zero_le, ite_true, Fin.tail]
        congr 1
        ring
      · intro r hr s hs h
        simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
          Set.mem_ofPred_eq] at hr hs
        rw [← Fin.cons_self_tail r, ← Fin.cons_self_tail s, hr.2, hs.2]
        simp only at h
        rw [h]
    · rw [pow_succ']
      exact Nat.mul_le_mul_left _ ih'

/-- The random frequency `∑ (r j + 1) / (B b_j)`; the values `r j + 1` run through `1, …, B`. -/
noncomputable def freq {k B : ℕ} (b : Fin k → ℝ) (r : Fin k → Fin B) : ℝ :=
  ∑ j, ((r j : ℝ) + 1) / (B * b j)

/-- The phases `freq b r * s * b l` come within `ε` of every point modulo one. -/
def PhaseDense {k B : ℕ} (b : Fin k → ℝ) (ε s : ℝ) (r : Fin k → Fin B) : Prop :=
  ∀ φ : ℝ, ∃ l, ∃ n : ℤ, |freq b r * s * b l - φ - n| ≤ ε

lemma freq_mul {k B : ℕ} (b : Fin k → ℝ) (r : Fin k → Fin B) (s : ℝ) (i : Fin k) :
    freq b r * s * b i = ∑ j, s * b i / (B * b j) * ((r j : ℝ) + 1) := by
  rw [freq, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The counting form of the random frequency lemma. -/
lemma card_not_dense {k L : ℕ} (hL : 0 < L) (b : Fin k → ℝ) (hb : ∀ i, 0 < b i)
    (hsep : ∀ i j, j < i → b i * (4 * L * k) ≤ b j) {s : ℝ} (hs : s ∈ Icc (1 : ℝ) 2) :
    {r : Fin k → Fin (4 * L) | ¬ PhaseDense b (2 / L) s r}.ncard ≤ L * (4 * L - 1) ^ k := by
  classical
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  set B := 4 * L with hB
  have hB0 : 0 < B := by omega
  have hBr : (B : ℝ) = 4 * L := by rw [hB]; push_cast; ring
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB0
  let c : Fin k → Fin k → ℝ := fun i j => s * b i / (B * b j)
  have hcc : ∀ i, c i i = s / B := fun i => by
    have := (hb i).ne'
    simp only [c]; field_simp
  let S : ℝ → Finset (Fin k → Fin B) := fun τ => Finset.univ.filter fun r => ∀ i, ∀ n : ℤ,
        c i i < |(∑ j, if i ≤ j then c i j * ((r j : ℝ) + 1) else 0) - τ - n|
  have hsub : {r : Fin k → Fin B | ¬ PhaseDense b (2 / L) s r} ⊆
      ((Finset.range L).biUnion fun u => S (u / L) : Finset _) := by
    intro r hr
    by_contra hnot
    refine hr fun φ => ?_
    simp only [Finset.coe_biUnion, Set.mem_iUnion, not_exists] at hnot
    have h0 := Int.fract_nonneg φ
    have h1 := Int.fract_lt_one φ
    have h2 := Int.floor_add_fract φ
    set θ := Int.fract φ
    have hq : 0 ≤ θ * L := by positivity
    have hf := Nat.floor_le hq
    have hf' := Nat.lt_floor_add_one (θ * L)
    set u := ⌊θ * L⌋₊
    have hu : u < L := by
      rw [Nat.floor_lt hq]; nlinarith
    have hS := hnot u (by simpa using hu)
    simp only [S, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, not_forall,
      not_lt] at hS
    obtain ⟨i, n, hi⟩ := hS
    have hkpos : (0 : ℝ) < k := by exact_mod_cast (Nat.zero_le _).trans_lt i.2
    rw [hcc] at hi
    have hsB : s / B ≤ 1 / (2 * L) := by
      rw [hBr, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hs.2]
    have htail : |freq b r * s * b i -
        ∑ j, (if i ≤ j then c i j * ((r j : ℝ) + 1) else 0)| ≤ 1 / (2 * L) := by
      rw [freq_mul, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have : ∀ j ∈ (Finset.univ : Finset (Fin k)),
          |s * b i / (B * b j) * ((r j : ℝ) + 1) -
            (if i ≤ j then c i j * ((r j : ℝ) + 1) else 0)| ≤ 1 / (2 * L) / k := by
        intro j _
        split_ifs with hij
        · simp only [c, sub_self, abs_zero]; positivity
        · have hbj := hb j
          have hbi := hb i
          have hrj : (r j : ℝ) + 1 ≤ B := by exact_mod_cast (r j).2
          have hs0 : 0 < s := by linarith [hs.1]
          rw [sub_zero, abs_of_nonneg (by positivity)]
          calc s * b i / (B * b j) * ((r j : ℝ) + 1) ≤ s * b i / (B * b j) * B := by gcongr
            _ = s * b i / b j := by field_simp
            _ ≤ 2 * b i / b j := by gcongr; exact hs.2
            _ ≤ 1 / (2 * L) / k := by
              rw [div_div, div_le_div_iff₀ hbj (by positivity)]
              have := hsep i j (not_le.1 hij)
              nlinarith
      refine (Finset.sum_le_sum this).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      apply le_of_eq; field_simp
    refine ⟨i, n - ⌊φ⌋, ?_⟩
    have hgrid : |(u : ℝ) / L - θ| ≤ 1 / L := by
      have e : (u : ℝ) / L - θ = (u - θ * L) / L := by field_simp
      rw [e, abs_div, abs_of_pos hL']
      gcongr
      rw [abs_le]; constructor <;> linarith
    have e : freq b r * s * b i - φ - ((n - ⌊φ⌋ : ℤ) : ℝ) =
        (freq b r * s * b i - ∑ j, (if i ≤ j then c i j * ((r j : ℝ) + 1) else 0)) +
        ((∑ j, (if i ≤ j then c i j * ((r j : ℝ) + 1) else 0)) - u / L - n) + (u / L - θ) := by
      push_cast; linarith
    rw [e]
    refine (abs_add_three _ _ _).trans ?_
    have : (2 : ℝ) / L = 1 / (2 * L) + 1 / (2 * L) + 1 / L := by field_simp; norm_num
    rw [this]
    exact add_le_add (add_le_add htail (hi.trans hsB)) hgrid
  calc _ ≤ (((Finset.range L).biUnion fun u => S (u / L) : Finset _) : Set _).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = ((Finset.range L).biUnion fun u => S (u / L)).card := Set.ncard_coe_finset _
    _ ≤ (Finset.range L).card * (B - 1) ^ k := by
        refine Finset.card_biUnion_le_card_mul _ _ _ fun u _ => ?_
        refine card_no_partial_hit hB0 _ k c fun i => ?_
        rw [hcc]; gcongr; exact hs.1
    _ = L * (B - 1) ^ k := by rw [Finset.card_range]

/-! ### Finitely many dilation tests -/

/-- The cell of the phase matrix `s b_i / (B b_j)` modulo one, each circle cut into `Q` arcs. -/
noncomputable def phaseCell {k : ℕ} (B Q : ℕ) (hQ : 0 < Q) (b : Fin k → ℝ) (s : ℝ) :
    Fin k → Fin k → Fin Q := fun i j =>
  ⟨⌊Int.fract (s * b i / (B * b j)) * Q⌋₊, by
    have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
    have h0 := Int.fract_nonneg (s * b i / (B * b j))
    have h1 := Int.fract_lt_one (s * b i / (B * b j))
    rw [Nat.floor_lt (by positivity)]
    nlinarith⟩

/-- Dilations in the same phase cell have close phases for every draw, since the digits are
integers. -/
lemma dense_of_phaseCell_eq {k B Q L : ℕ} (hQ : 0 < Q) (hL : 0 < L) (hQL : Q = L * B * k)
    (b : Fin k → ℝ) {s s' : ℝ}
    (h : phaseCell B Q hQ b s = phaseCell B Q hQ b s') {r : Fin k → Fin B}
    (hr : PhaseDense b (2 / L) s' r) : PhaseDense b (3 / L) s r := by
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hB : (0 : ℝ) < B := by
    exact_mod_cast Nat.pos_of_ne_zero (by rintro rfl; simp [hQL] at hQ)
  have hk : (0 : ℝ) < k := by
    exact_mod_cast Nat.pos_of_ne_zero (by intro hk; simp [hQL, hk] at hQ)
  have key : ∀ i j, |Int.fract (s * b i / (B * b j)) - Int.fract (s' * b i / (B * b j))|
      ≤ 1 / Q := by
    intro i j
    have hij := congrArg Fin.val (congrFun (congrFun h i) j)
    simp only [phaseCell] at hij
    have a0 := Int.fract_nonneg (s * b i / (B * b j))
    have a0' := Int.fract_nonneg (s' * b i / (B * b j))
    set x := Int.fract (s * b i / (B * b j))
    set y := Int.fract (s' * b i / (B * b j))
    have h1 := Nat.floor_le (show 0 ≤ x * Q by positivity)
    have h2 := Nat.lt_floor_add_one (x * Q)
    have h3 := Nat.floor_le (show 0 ≤ y * Q by positivity)
    have h4 := Nat.lt_floor_add_one (y * Q)
    rw [hij] at h1 h2
    rw [le_div_iff₀ hQ']
    calc |x - y| * Q = |(x - y) * Q| := by rw [abs_mul, abs_of_pos hQ']
      _ ≤ 1 := by rw [abs_le]; constructor <;> nlinarith
  intro φ
  obtain ⟨l, n, hl⟩ := hr φ
  refine ⟨l, n + ∑ j, (⌊s * b l / (B * b j)⌋ - ⌊s' * b l / (B * b j)⌋) * ((r j : ℤ) + 1), ?_⟩
  have e : freq b r * s * b l - φ -
      ((n + ∑ j, (⌊s * b l / (B * b j)⌋ - ⌊s' * b l / (B * b j)⌋) * ((r j : ℤ) + 1) : ℤ) : ℝ) =
      (freq b r * s' * b l - φ - n) +
      ∑ j, (Int.fract (s * b l / (B * b j)) - Int.fract (s' * b l / (B * b j)))
        * ((r j : ℝ) + 1) := by
    have : ∑ j, (Int.fract (s * b l / (B * b j)) - Int.fract (s' * b l / (B * b j)))
        * ((r j : ℝ) + 1) = ∑ j, s * b l / (B * b j) * ((r j : ℝ) + 1)
          - ∑ j, s' * b l / (B * b j) * ((r j : ℝ) + 1)
          - ∑ j, ((⌊s * b l / (B * b j)⌋ : ℝ) - ⌊s' * b l / (B * b j)⌋) * ((r j : ℝ) + 1) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Int.self_sub_floor, ← Int.self_sub_floor]; ring
    rw [this, freq_mul, freq_mul]
    push_cast
    ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have hsum : |∑ j, (Int.fract (s * b l / (B * b j)) - Int.fract (s' * b l / (B * b j)))
        * ((r j : ℝ) + 1)| ≤ 1 / L := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ j ∈ (Finset.univ : Finset (Fin k)),
        |(Int.fract (s * b l / (B * b j)) - Int.fract (s' * b l / (B * b j)))
        * ((r j : ℝ) + 1)| ≤ 1 / Q * B := by
      intro j _
      have hrj : (r j : ℝ) + 1 ≤ B := by exact_mod_cast (r j).2
      rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (r j : ℝ) + 1 by positivity)]
      exact mul_le_mul (key l j) hrj (by positivity) (by positivity)
    refine (Finset.sum_le_sum this).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hQL]
    push_cast
    apply le_of_eq; field_simp
  have : (3 : ℝ) / L = 2 / L + 1 / L := by ring
  rw [this]
  exact add_le_add hl hsum

/-! ### The union bound over independent draws -/

/-- If there are few tests, some assignment of independent draws passes all of them. Each test `e`
looks at the draws in the distinct places `g e i` and fails when all of them lie in `S e`. -/
lemma exists_assignment {C D ι α : Type*} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D]
    [Fintype ι] [Fintype α] (g : ι → α → C) (hg : ∀ e, Function.Injective (g e))
    (S : ι → Finset D) (N : ℕ) (hS : ∀ e, (S e).card ≤ N)
    (h : Fintype.card ι * N ^ Fintype.card α < Fintype.card D ^ Fintype.card α) :
    ∃ ω : C → D, ∀ e, ∃ i, ω (g e i) ∉ S e := by
  classical
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨e₀⟩⟩
  · exact ⟨fun _ => Classical.arbitrary D, fun e => hι.elim e⟩
  by_contra hcon
  push Not at hcon
  have hαC : Fintype.card α ≤ Fintype.card C := Fintype.card_le_of_injective _ (hg e₀)
  let F : ι → Finset (C → D) := fun e =>
    Fintype.piFinset fun c => if c ∈ Finset.univ.image (g e) then S e else Finset.univ
  have hF : ∀ e, (F e).card ≤
      N ^ Fintype.card α * Fintype.card D ^ (Fintype.card C - Fintype.card α) := by
    intro e
    have him : (Finset.univ.image (g e)).card = Fintype.card α := by
      rw [Finset.card_image_of_injective _ (hg e), Finset.card_univ]
    rw [Fintype.card_piFinset]
    have : ∀ c, (if c ∈ Finset.univ.image (g e) then S e else Finset.univ).card =
        if c ∈ Finset.univ.image (g e) then (S e).card else Fintype.card D := by
      intro c; split_ifs <;> simp
    simp_rw [this]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, Finset.filter_mem_eq_inter,
      Finset.univ_inter, him, Finset.filter_not, Finset.filter_mem_eq_inter, Finset.univ_inter,
      ← Finset.compl_eq_univ_sdiff, Finset.card_compl, him]
    gcongr
    exact hS e
  have hcover : (Finset.univ : Finset (C → D)) ⊆ Finset.univ.biUnion F := by
    intro ω _
    obtain ⟨e, he⟩ := hcon ω
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, F, Fintype.mem_piFinset]
    refine ⟨e, fun c => ?_⟩
    split_ifs with hc
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hc
      exact he i
    · exact Finset.mem_univ _
  have h1 := (Finset.card_le_card hcover).trans (Finset.card_biUnion_le_card_mul _ _ _
    fun e _ => hF e)
  rw [Finset.card_univ, Fintype.card_fun, Finset.card_univ, ← mul_assoc] at h1
  have hDpos : 0 < Fintype.card D ^ (Fintype.card C - Fintype.card α) :=
    pow_pos Fintype.card_pos _
  have h2 := Nat.mul_lt_mul_of_pos_right h hDpos
  rw [← pow_add, Nat.add_sub_cancel' hαC] at h2
  exact absurd h1 (not_le.2 h2)

/-! ### Length of the deleted arcs -/

lemma volume_arcs_le {lam ε u v : ℝ} (hlam : 0 < lam) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2)
    (huv : u ≤ v) :
    volume {w | w ∈ Ioo u v ∧ ∃ n : ℤ, |lam * w - n| < ε} ≤
      ENNReal.ofReal ((lam * (v - u) + 2) * (2 * ε / lam)) := by
  have hsub : {w | w ∈ Ioo u v ∧ ∃ n : ℤ, |lam * w - n| < ε} ⊆
      ⋃ n ∈ Finset.Icc ⌈lam * u - ε⌉ ⌊lam * v + ε⌋, Ioo ((n - ε) / lam) ((n + ε) / lam) := by
    rintro w ⟨⟨h1, h2⟩, n, hn⟩
    rw [abs_lt] at hn
    simp only [Set.mem_iUnion, Finset.mem_Icc, exists_prop, Int.ceil_le, Int.le_floor, Set.mem_Ioo]
    refine ⟨n, ⟨by nlinarith, by nlinarith⟩, ?_, ?_⟩
    · rw [div_lt_iff₀ hlam]; linarith
    · rw [lt_div_iff₀ hlam]; linarith
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  have : ∀ n : ℤ, volume (Ioo ((n - ε) / lam) ((n + ε) / lam)) = ENNReal.ofReal (2 * ε / lam) := by
    intro n
    rw [Real.volume_Ioo]; congr 1; ring
  simp_rw [this]
  rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have h0 : 0 ≤ lam * (v - u) + 2 := by
    have := mul_nonneg hlam.le (sub_nonneg.2 huv); linarith
  have h1 := Int.floor_le (lam * v + ε)
  have h2 := Int.le_ceil (lam * u - ε)
  rcases le_total 0 (⌊lam * v + ε⌋ + 1 - ⌈lam * u - ε⌉) with h | h
  · have e : ((⌊lam * v + ε⌋ + 1 - ⌈lam * u - ε⌉).toNat : ℝ) =
        ((⌊lam * v + ε⌋ + 1 - ⌈lam * u - ε⌉ : ℤ) : ℝ) := by
      exact_mod_cast congrArg (Int.cast (R := ℝ)) (Int.toNat_of_nonneg h)
    rw [e]; push_cast; linarith
  · rw [Int.toNat_of_nonpos h]; simpa using h0

/-! ### Rapidly decreasing offsets in `Y` -/

lemma exists_side {Y : Set ℝ} (hY : Y.Infinite) (hb : Bornology.IsBounded Y) :
    ∃ y₀ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ ε > 0, ∃ b, 0 < b ∧ b < ε ∧ y₀ + σ * b ∈ Y := by
  obtain ⟨y₀, -, hy₀⟩ := hY.exists_accPt_of_subset_isCompact hb.isCompact_closure subset_closure
  rw [accPt_iff_nhds] at hy₀
  refine ⟨y₀, ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨ε₁, h₁, H₁⟩ := hcon 1 (Or.inl rfl)
  obtain ⟨ε₂, h₂, H₂⟩ := hcon (-1) (Or.inr rfl)
  obtain ⟨y, ⟨hy, hyY⟩, hne⟩ := hy₀ (Ioo (y₀ - ε₂) (y₀ + ε₁))
    (Ioo_mem_nhds (by linarith) (by linarith))
  rcases lt_or_gt_of_ne hne with h | h
  · exact H₂ (y₀ - y) (by linarith) (by linarith [hy.1]) (by convert hyY using 1; ring)
  · exact H₁ (y - y₀) (by linarith) (by linarith [hy.2]) (by convert hyY using 1; ring)

lemma exists_offsets {q : ℝ → Prop} (hq : ∀ ε > 0, ∃ b, 0 < b ∧ b < ε ∧ q b) {κ : ℝ}
    (hκ : 0 < κ) : ∀ (k : ℕ) (β : ℝ), 0 < β → ∃ b : Fin k → ℝ,
      (∀ i, 0 < b i ∧ b i ≤ β ∧ q (b i)) ∧ ∀ i j, j < i → b i * κ ≤ b j := by
  intro k
  induction k with
  | zero => exact fun β _ => ⟨fun _ => 0, fun i => i.elim0, fun i => i.elim0⟩
  | succ k ih =>
    intro β hβ
    obtain ⟨b₀, h0, h1, h2⟩ := hq β hβ
    obtain ⟨b, hb, hsep⟩ := ih (min β (b₀ / κ)) (lt_min hβ (by positivity))
    refine ⟨Fin.cons b₀ b, ?_, ?_⟩
    · intro i
      refine Fin.cases ⟨h0, h1.le, h2⟩ (fun i => ?_) i
      exact ⟨(hb i).1, (hb i).2.1.trans (min_le_left _ _), (hb i).2.2⟩
    · intro i j
      refine Fin.cases (fun h => absurd h (Fin.not_lt_zero _)) (fun i => ?_) i
      refine Fin.cases (fun _ => ?_) (fun j h => hsep i j (Fin.succ_lt_succ_iff.1 h)) j
      have := (hb i).2.1.trans (min_le_right _ _)
      rwa [le_div_iff₀ hκ] at this

/-! ### The numerical budget -/

/-- For fixed `L`, once `m` is large and `log R ≤ ε m² / log m`, some number `k` of offsets makes
the expected number of failed tests less than one. -/
lemma exists_budget {L : ℕ} (hL : 8 ≤ L) :
    ∃ ε > (0 : ℝ), ∃ M : ℕ, ∀ m : ℕ, M ≤ m → ∀ R : ℝ, 1 ≤ R →
      Real.log R ≤ ε * (m : ℝ) ^ 2 / Real.log m →
      ∃ k : ℕ, 1 ≤ k ∧
        280 * R ^ 2 * ((L * (4 * L) * k : ℕ) : ℝ) ^ (k * k) *
          ((L * (4 * L - 1) ^ k : ℕ) : ℝ) ^ m < (((4 * L) ^ k : ℕ) : ℝ) ^ m := by
  have hLr : (8 : ℝ) ≤ L := by exact_mod_cast hL
  set B : ℝ := 4 * L with hBdef
  have hB32 : (32 : ℝ) ≤ B := by linarith
  have hB0 : 0 < B := by linarith
  set C : ℝ := 8 * B with hC
  have hC0 : 0 < C := by positivity
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  refine ⟨1 / (16 * B * C), by positivity, ?_⟩
  have hlim : Tendsto (fun m : ℕ => (m : ℝ) / Real.log m) atTop atTop := by
    have h := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    have h' : Tendsto (fun m : ℕ => Real.log m / (m : ℝ)) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨h, ?_⟩
      filter_upwards [eventually_ge_atTop 2] with m hm
      have : (1 : ℝ) < m := by exact_mod_cast hm
      exact div_pos (Real.log_pos this) (by linarith)
    refine h'.inv_tendsto_nhdsGT_zero.congr fun m => ?_
    simp
  have hev : ∀ᶠ m : ℕ in atTop, C * (8 * B * Real.log L + 48 * B + 2) ≤ (m : ℝ) / Real.log m :=
    hlim.eventually_ge_atTop _
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hev.and
    ((eventually_ge_atTop 3).and (eventually_ge_atTop (L * (4 * L)))))
  refine ⟨M, fun m hm R hR hRm => ?_⟩
  obtain ⟨h1, h3, h4⟩ := hM m hm
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast h3
  have hm0 : (0 : ℝ) < m := by linarith
  set ℓ := Real.log m with hℓ
  have hℓ1 : 1 ≤ ℓ := by
    rw [hℓ, Real.le_log_iff_exp_le hm0]
    linarith [Real.exp_one_lt_d9]
  have hℓ0 : 0 < ℓ := by linarith
  set x : ℝ := m / ℓ / C with hx
  have hxbig : 8 * B * Real.log L + 48 * B + 2 ≤ x := by
    rw [hx, le_div_iff₀ hC0]; linarith
  have hx0 : 0 ≤ x := by positivity
  have hkx := Nat.floor_le hx0
  have hkx' := Nat.lt_floor_add_one x
  set k := ⌊x⌋₊ with hk
  have hBL : 0 ≤ B * Real.log L := by positivity
  have hkbig : 8 * B * Real.log L + 48 * B + 1 ≤ (k : ℝ) := by linarith
  have hk1 : (1 : ℝ) ≤ k := by nlinarith
  have hk0 : (0 : ℝ) < k := by linarith
  have hkhalf : x / 2 ≤ k := by nlinarith
  have hxm : x * (C * ℓ) = m := by rw [hx]; field_simp
  have hkm : (k : ℝ) ≤ m := by
    have : 1 ≤ C * ℓ := by nlinarith
    nlinarith
  refine ⟨k, by exact_mod_cast hk1, ?_⟩
  -- logarithms of the four factors
  have hR0 : 0 < R := by linarith
  have hlogR : 2 * Real.log R ≤ m * k / (4 * B) := by
    have e : 1 / (16 * B * C) * (m : ℝ) ^ 2 / ℓ = m * x / (16 * B) := by rw [hx]; field_simp
    rw [e] at hRm
    calc 2 * Real.log R ≤ 2 * (m * x / (16 * B)) := by linarith
      _ = m * (x / 2) / (4 * B) := by ring
      _ ≤ _ := by gcongr
  have hlogQ : (k : ℝ) * k * Real.log ((L * (4 * L) * k : ℕ) : ℝ) ≤ m * k / (4 * B) := by
    have hQm : ((L * (4 * L) * k : ℕ) : ℝ) ≤ (m : ℝ) * m := by
      have : ((L * (4 * L) : ℕ) : ℝ) ≤ m := by exact_mod_cast h4
      push_cast at this ⊢
      gcongr
    have hQ0 : (0 : ℝ) < ((L * (4 * L) * k : ℕ) : ℝ) := by push_cast; positivity
    have h5 : Real.log ((L * (4 * L) * k : ℕ) : ℝ) ≤ 2 * ℓ := by
      refine (Real.log_le_log hQ0 hQm).trans (le_of_eq ?_)
      rw [Real.log_mul hm0.ne' hm0.ne']; ring
    calc (k : ℝ) * k * Real.log ((L * (4 * L) * k : ℕ) : ℝ) ≤ k * x * (2 * ℓ) := by gcongr
      _ = k * (x * (C * ℓ)) / (4 * B) := by rw [hC]; field_simp; ring
      _ = _ := by rw [hxm]; ring
  have hB1 : ((4 * L - 1 : ℕ) : ℝ) = B - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; rfl
  have hlogB : Real.log (B - 1) ≤ Real.log B - 1 / B := by
    have h6 := Real.log_le_sub_one_of_pos (show 0 < (B - 1) / B by
      apply div_pos <;> linarith)
    rw [Real.log_div (by linarith) hB0.ne'] at h6
    have : (B - 1) / B - 1 = -(1 / B) := by field_simp; ring
    linarith
  have hlog280 : Real.log 280 < 6 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have : Real.exp 6 = Real.exp 1 ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    calc (280 : ℝ) < 2.7 ^ 6 := by norm_num
      _ ≤ _ := by gcongr; linarith [Real.exp_one_gt_d9]
  have hmk : (m : ℝ) * (8 * B * Real.log L + 48 * B + 1) ≤ m * k := by gcongr
  have hmL : (m : ℝ) * Real.log L + 6 * m ≤ m * k / (8 * B) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hL0 : (0 : ℝ) < L := by linarith
  have hBm : 0 < B - 1 := by linarith
  have hkL : (0 : ℝ) < ((L * (4 * L) * k : ℕ) : ℝ) := by push_cast; positivity
  rw [show ((L * (4 * L - 1) ^ k : ℕ) : ℝ) = L * (B - 1) ^ k by push_cast [hB1]; rfl,
    show (((4 * L) ^ k : ℕ) : ℝ) = B ^ k by push_cast; rfl]
  rw [← Real.log_lt_log_iff (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow,
    Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  push_cast at hlogQ ⊢
  have h7 : (m : ℝ) * (Real.log L + k * Real.log (B - 1)) ≤
      m * Real.log L + m * (k * Real.log B) - m * k / B := by
    calc _ ≤ (m : ℝ) * (Real.log L + k * (Real.log B - 1 / B)) := by gcongr
      _ = _ := by ring
  have h8 : (m : ℝ) * k / B = 4 * (m * k / (4 * B)) := by field_simp
  have h9 : (m : ℝ) * k / (4 * B) = 2 * (m * k / (8 * B)) := by field_simp; norm_num
  have h10 : 0 < (m : ℝ) * k / (8 * B) := by positivity
  linarith

/-! ### Diameter divided by minimum separation -/

/-- `R(P)`: the diameter of `P` divided by the smallest distance between distinct points. -/
noncomputable def spread (P : Finset ℝ) : ℝ :=
  Metric.diam (P : Set ℝ) / Set.infsep (P : Set ℝ)

lemma coe_nontrivial {P : Finset ℝ} (hP : 2 ≤ P.card) : (P : Set ℝ).Nontrivial :=
  Finset.one_lt_card_iff_nontrivial.1 hP

lemma infsep_pos' {P : Finset ℝ} (hP : 2 ≤ P.card) : 0 < Set.infsep (P : Set ℝ) :=
  (Finset.infsep_pos_iff_nontrivial P).2 (coe_nontrivial hP)

lemma infsep_le_diam {P : Finset ℝ} (hP : 2 ≤ P.card) :
    Set.infsep (P : Set ℝ) ≤ Metric.diam (P : Set ℝ) := by
  obtain ⟨x, hx, y, hy, hxy⟩ := coe_nontrivial hP
  exact (Set.infsep_le_dist_of_mem hx hy hxy).trans
    (Metric.dist_le_diam_of_mem P.finite_toSet.isBounded hx hy)

lemma one_le_spread {P : Finset ℝ} (hP : 2 ≤ P.card) : 1 ≤ spread P := by
  rw [spread, le_div_iff₀ (infsep_pos' hP), one_mul]
  exact infsep_le_diam hP

/-- Any bounds on the diameter and on the separation bound the spread. -/
lemma spread_le {P : Finset ℝ} (hP : 2 ≤ P.card) {d δ : ℝ} (hδ : 0 < δ)
    (hd : ∀ x ∈ P, ∀ y ∈ P, |x - y| ≤ d) (hs : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → δ ≤ |x - y|) :
    spread P ≤ d / δ := by
  obtain ⟨x, hx, -⟩ := coe_nontrivial hP
  have hd0 : 0 ≤ d := (abs_nonneg _).trans (hd x hx x hx)
  have h1 : Metric.diam (P : Set ℝ) ≤ d :=
    Metric.diam_le_of_forall_dist_le hd0 fun x hx y hy => hd x hx y hy
  have h2 : δ ≤ Set.infsep (P : Set ℝ) :=
    (coe_nontrivial hP).le_infsep fun x hx y hy hxy => hs x hx y hy hxy
  exact div_le_div₀ hd0 h1 hδ h2

/-! ### One factor-two range of dilations -/

/-- The rounded position, in units of `h`, of the point of a copy that comes from `p`. -/
noncomputable def cellPos (h : ℝ) (T : ℕ) (p₀ : ℝ) (A : ℤ) (K : ℕ) (p : ℝ) : ℝ :=
  (A : ℝ) / 4 + (1 + (K : ℝ) / T) * ((p - p₀) / h)

/-- Distinct points of the block visit distinct intervals, also modulo `M`. -/
lemma interval_injective {P : Finset ℝ} {d δ h R : ℝ} (hδ : 0 < δ)
    (hdiam : ∀ p ∈ P, ∀ q ∈ P, |p - q| ≤ d)
    (hsepP : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → δ ≤ |p - q|) (hh : h = δ / 2) (hdh : d / h = 2 * R)
    {T M : ℕ} (hT0 : (0 : ℝ) < T) (hM1 : 4 * R + 2 ≤ M) (p₀ : ℝ) (A : ℤ) (K : ℕ) (hK : K ≤ T) :
    Function.Injective fun p : P => ((⌊cellPos h T p₀ A K p⌋ : ℤ) : ZMod M) := by
  have hh0 : 0 < h := by linarith
  intro p q hpq
  by_contra hne
  have hne' : (p : ℝ) ≠ q := fun h => hne (Subtype.ext h)
  have hK0 : (0 : ℝ) ≤ (K : ℝ) / T := by positivity
  have hK1 : (K : ℝ) / T ≤ 1 := by
    rw [div_le_one hT0]; exact_mod_cast hK
  have e : cellPos h T p₀ A K p - cellPos h T p₀ A K q = (1 + (K : ℝ) / T) * ((p - q) / h) := by
    simp only [cellPos]; ring
  have habs : |cellPos h T p₀ A K p - cellPos h T p₀ A K q| =
      (1 + (K : ℝ) / T) * (|(p : ℝ) - q| / h) := by
    rw [e, abs_mul, abs_div, abs_of_pos hh0, abs_of_nonneg (by linarith)]
  have hup : |cellPos h T p₀ A K p - cellPos h T p₀ A K q| ≤ 4 * R := by
    rw [habs]
    calc _ ≤ 2 * (d / h) := by
          gcongr
          · linarith
          · exact hdiam p p.2 q q.2
      _ = 4 * R := by rw [hdh]; ring
  have hlow : 2 ≤ |cellPos h T p₀ A K p - cellPos h T p₀ A K q| := by
    rw [habs]
    have : 2 ≤ |(p : ℝ) - q| / h := by
      rw [le_div_iff₀ hh0, hh]; linarith [hsepP p p.2 q q.2 hne']
    nlinarith
  have hfl : (M : ℤ) ∣ ⌊cellPos h T p₀ A K p⌋ - ⌊cellPos h T p₀ A K q⌋ :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 hpq.symm
  have f1 := Int.floor_le (cellPos h T p₀ A K p)
  have f2 := Int.lt_floor_add_one (cellPos h T p₀ A K p)
  have f3 := Int.floor_le (cellPos h T p₀ A K q)
  have f4 := Int.lt_floor_add_one (cellPos h T p₀ A K q)
  have hlt : |⌊cellPos h T p₀ A K p⌋ - ⌊cellPos h T p₀ A K q⌋| < (M : ℤ) := by
    have : |((⌊cellPos h T p₀ A K p⌋ - ⌊cellPos h T p₀ A K q⌋ : ℤ) : ℝ)| < M := by
      rw [abs_le] at hup
      push_cast
      rw [abs_lt]; constructor <;> linarith [hup.1, hup.2]
    exact_mod_cast this
  have hz := Int.eq_zero_of_abs_lt_dvd hfl hlt
  have hz' : (⌊cellPos h T p₀ A K p⌋ : ℝ) = ⌊cellPos h T p₀ A K q⌋ := by
    exact_mod_cast sub_eq_zero.1 hz
  have : |cellPos h T p₀ A K p - cellPos h T p₀ A K q| < 1 := by
    rw [abs_lt]; constructor <;> linarith
  linarith

/-- Finitely many frequencies, repeated periodically, serve every position and every dilation in
`[1, 2]`: some point of the block lands in an interval whose frequency spreads out the phases of
the offsets. -/
lemma exists_frequencies {P : Finset ℝ} (hP : 2 ≤ P.card) {L k : ℕ} (hL : 8 ≤ L) (hk : 1 ≤ k)
    (hbudget : 280 * spread P ^ 2 * ((L * (4 * L) * k : ℕ) : ℝ) ^ (k * k) *
          ((L * (4 * L - 1) ^ k : ℕ) : ℝ) ^ P.card < (((4 * L) ^ k : ℕ) : ℝ) ^ P.card)
    {h : ℝ} (hh : h = Set.infsep (P : Set ℝ) / 2) {p₀ : ℝ} (hp₀ : p₀ ∈ P)
    (b : Fin k → ℝ) (hb0 : ∀ i, 0 < b i) (hbL : ∀ i, b i ≤ h / (8 * L))
    (hbsep : ∀ i j, j < i → b i * (4 * L * k) ≤ b j) :
    ∃ lam : ℤ → ℝ, (∀ j, 2 / h ≤ lam j) ∧ ∀ t ∈ Icc (1 : ℝ) 2, ∀ z : ℝ, ∃ p ∈ P, ∃ j : ℤ,
      (j : ℝ) * h - h / 2 ≤ z + t * (p - p₀) ∧ z + t * (p - p₀) ≤ (j + 1) * h + h / 2 ∧
      ∀ φ : ℝ, ∃ l, ∃ n : ℤ, |lam j * t * b l - φ - n| ≤ 3 / L := by
  classical
  have hLr : (8 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : 0 < L := by omega
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hδ := infsep_pos' hP
  have hδd := infsep_le_diam hP
  have hR1 := one_le_spread hP
  have hdR : Metric.diam (P : Set ℝ) = spread P * Set.infsep (P : Set ℝ) := by
    rw [spread, div_mul_cancel₀ _ hδ.ne']
  have hdiam : ∀ p ∈ P, ∀ q ∈ P, |p - q| ≤ Metric.diam (P : Set ℝ) := fun p hp q hq =>
    Metric.dist_le_diam_of_mem P.finite_toSet.isBounded hp hq
  have hsepP : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → Set.infsep (P : Set ℝ) ≤ |p - q| :=
    fun p hp q hq hpq => Set.infsep_le_dist_of_mem hp hq hpq
  set R := spread P
  set d := Metric.diam (P : Set ℝ)
  set δ := Set.infsep (P : Set ℝ)
  have hh0 : 0 < h := by linarith
  have hdh : d / h = 2 * R := by rw [hh, hdR]; field_simp
  -- the parameters
  obtain ⟨B, hB⟩ : ∃ B, B = 4 * L := ⟨_, rfl⟩
  have hBr : (B : ℝ) = 4 * L := by rw [hB]; push_cast; ring
  have hB0 : 0 < B := by omega
  obtain ⟨Q, hQdef⟩ : ∃ Q, Q = L * B * k := ⟨_, rfl⟩
  have hQ : 0 < Q := by rw [hQdef]; positivity
  obtain ⟨T, hT⟩ : ∃ T, T = ⌈8 * R⌉₊ := ⟨_, rfl⟩
  have hT1 : 8 * R ≤ T := by rw [hT]; exact Nat.le_ceil _
  have hT2 : (T : ℝ) < 8 * R + 1 := by rw [hT]; exact Nat.ceil_lt_add_one (by linarith)
  have hT0 : (0 : ℝ) < T := by linarith
  obtain ⟨M, hM⟩ : ∃ M, M = ⌈4 * R⌉₊ + 2 := ⟨_, rfl⟩
  have hM1 : 4 * R + 2 ≤ M := by rw [hM]; push_cast; linarith [Nat.le_ceil (4 * R)]
  have hM2 : (M : ℝ) ≤ 4 * R + 3 := by
    rw [hM]; push_cast; linarith [Nat.ceil_lt_add_one (show 0 ≤ 4 * R by linarith)]
  have : NeZero M := ⟨by omega⟩
  have : NeZero B := ⟨by omega⟩
  have hinj : ∀ (A : ℤ) (K : ℕ), K ≤ T →
      Function.Injective fun p : P => ((⌊cellPos h T p₀ A K p⌋ : ℤ) : ZMod M) :=
    interval_injective hδ hdiam hsepP hh hdh hT0 hM1 p₀
  -- representatives of the phase cells
  let rep : (Fin k → Fin k → Fin Q) → ℝ := fun v =>
    if hv : ∃ s ∈ Icc (1 : ℝ) 2, phaseCell B Q hQ b s = v then hv.choose else 1
  have hrep : ∀ v, rep v ∈ Icc (1 : ℝ) 2 := by
    intro v
    by_cases hv : ∃ s ∈ Icc (1 : ℝ) 2, phaseCell B Q hQ b s = v
    · simp only [rep, dite_eq_left hv]; exact hv.choose_spec.1
    · simp only [rep, dite_eq_right hv]; norm_num
  have hrep' : ∀ s ∈ Icc (1 : ℝ) 2,
      phaseCell B Q hQ b s = phaseCell B Q hQ b (rep (phaseCell B Q hQ b s)) := by
    intro s hs
    have hv : ∃ s' ∈ Icc (1 : ℝ) 2, phaseCell B Q hQ b s' = phaseCell B Q hQ b s := ⟨s, hs, rfl⟩
    simp only [rep, dite_eq_left hv]; exact hv.choose_spec.2.symm
  -- a successful assignment
  obtain ⟨ω, hω⟩ := exists_assignment (C := ZMod M) (D := Fin k → Fin B)
    (ι := (Fin (4 * M) × Fin (T + 1)) × (Fin k → Fin k → Fin Q)) (α := P)
    (fun e p => ((⌊cellPos h T p₀ ((e.1.1 : ℕ) : ℤ) e.1.2 p⌋ : ℤ) : ZMod M))
    (fun e => hinj _ _ (Nat.lt_succ_iff.1 e.1.2.2))
    (fun e => Finset.univ.filter fun r => ¬ PhaseDense b (2 / L) (rep e.2) r)
    (L * (4 * L - 1) ^ k)
    (fun e => by
      have := card_not_dense hL0 b hb0 hbsep (hrep e.2)
      subst hB
      rw [← Set.ncard_coe_finset]
      simpa using this)
    (by
      have hcount : (((4 * M) * (T + 1) : ℕ) : ℝ) ≤ 280 * R ^ 2 := by
        push_cast
        calc 4 * (M : ℝ) * (T + 1) ≤ 4 * (7 * R) * (10 * R) := by gcongr <;> linarith
          _ = 280 * R ^ 2 := by ring
      simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_coe]
      rw [← pow_mul, hQdef, hB]
      have h3 : (((4 * M) * (T + 1) : ℕ) : ℝ) * ((L * (4 * L) * k : ℕ) : ℝ) ^ (k * k) *
          ((L * (4 * L - 1) ^ k : ℕ) : ℝ) ^ P.card < (((4 * L) ^ k : ℕ) : ℝ) ^ P.card :=
        lt_of_le_of_lt (by gcongr) hbudget
      exact_mod_cast h3)
  let lam : ℤ → ℝ := fun j => freq b (ω (j : ZMod M))
  refine ⟨lam, fun j => ?_, fun t ht z => ?_⟩
  · have hterm : ∀ i ∈ (Finset.univ : Finset (Fin k)),
        0 ≤ (((ω (j : ZMod M) i : ℕ) : ℝ) + 1) / (B * b i) := fun i _ => by
      have := hb0 i; positivity
    have h0 := Finset.single_le_sum hterm (Finset.mem_univ ⟨0, hk⟩)
    refine le_trans ?_ h0
    have h1 := hb0 ⟨0, hk⟩
    rw [div_le_div_iff₀ hh0 (by positivity), hBr]
    have h2 := hbL ⟨0, hk⟩
    rw [le_div_iff₀ (by positivity)] at h2
    have h3 : (0 : ℝ) ≤ ((ω (j : ZMod M) ⟨0, hk⟩ : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  · let A : ℤ := ⌊4 * z / h⌋
    let K : ℕ := ⌊(t - 1) * T⌋₊
    have htT : 0 ≤ (t - 1) * T := mul_nonneg (by linarith [ht.1]) hT0.le
    have hK1 : (K : ℝ) ≤ (t - 1) * T := Nat.floor_le htT
    have hK2 : (t - 1) * T < K + 1 := Nat.lt_floor_add_one _
    have hKT : K < T + 1 := by
      have : (K : ℝ) < T + 1 := by nlinarith [ht.2]
      exact_mod_cast this
    have hA1 : (A : ℝ) ≤ 4 * z / h := Int.floor_le _
    have hA2 : 4 * z / h < A + 1 := Int.lt_floor_add_one _
    have hM0 : (0 : ℤ) < 4 * M := by have := NeZero.pos M; omega
    have hAm0 := Int.emod_nonneg A hM0.ne'
    have hAm1 := Int.emod_lt_of_pos A hM0
    have hAdiv := Int.emod_add_mul_ediv A (4 * M)
    let A' : Fin (4 * M) := ⟨(A % (4 * M)).toNat, by omega⟩
    have hA' : (((A' : ℕ) : ℤ)) = A % (4 * M) := Int.toNat_of_nonneg hAm0
    obtain ⟨p, hp⟩ := hω ((A', ⟨K, hKT⟩), phaseCell B Q hQ b t)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hp
    have hlist : ((⌊cellPos h T p₀ ((A' : ℕ) : ℤ) K p⌋ : ℤ) : ZMod M) =
        ((⌊cellPos h T p₀ A K p⌋ : ℤ) : ZMod M) := by
      have e : cellPos h T p₀ A K p = cellPos h T p₀ ((A' : ℕ) : ℤ) K p +
          ((M * (A / (4 * M)) : ℤ) : ℝ) := by
        have : (A : ℝ) = ((((A' : ℕ) : ℤ) : ℤ) : ℝ) + 4 * M * ((A / (4 * M) : ℤ) : ℝ) := by
          rw [hA']; exact_mod_cast hAdiv.symm
        simp only [cellPos]
        rw [this]; push_cast; ring
      rw [e, Int.floor_add_intCast]
      push_cast
      simp
    rw [hlist] at hp
    have hgood := dense_of_phaseCell_eq hQ hL0 hQdef b (hrep' t ht) hp
    set j := ⌊cellPos h T p₀ A K p⌋ with hj
    have hj1 : (j : ℝ) ≤ cellPos h T p₀ A K p := Int.floor_le _
    have hj2 : cellPos h T p₀ A K p < j + 1 := Int.lt_floor_add_one _
    -- the true position differs little from the rounded one
    have hclose : |(z + t * (p - p₀)) / h - cellPos h T p₀ A K p| ≤ 1 / 2 := by
      have e : (z + t * (p - p₀)) / h - cellPos h T p₀ A K p =
          (4 * z / h - A) / 4 + (((t - 1) * T - K) * (((p : ℝ) - p₀) / h / T)) := by
        simp only [cellPos]; field_simp; ring
      rw [e]
      have h1 : |(4 * z / h - A) / 4| ≤ 1 / 4 := by
        rw [abs_le]; constructor <;> linarith
      have h2 : |((t - 1) * T - K) * (((p : ℝ) - p₀) / h / T)| ≤ 1 / 4 := by
        rw [abs_mul, abs_div, abs_div, abs_of_pos hh0, abs_of_pos hT0]
        have h3 : |(t - 1) * T - K| ≤ 1 := by rw [abs_le]; constructor <;> linarith
        have h4 : |(p : ℝ) - p₀| / h / T ≤ 1 / 4 := by
          rw [div_le_iff₀ hT0]
          calc _ ≤ d / h := by gcongr; exact hdiam p p.2 p₀ hp₀
            _ ≤ _ := by rw [hdh]; linarith
        calc _ ≤ 1 * (1 / 4 : ℝ) := by gcongr
          _ = _ := by ring
      linarith [abs_add_le ((4 * z / h - A) / 4) (((t - 1) * T - K) * (((p : ℝ) - p₀) / h / T))]
    have hW : |z + t * (p - p₀) - cellPos h T p₀ A K p * h| ≤ h / 2 := by
      have e : z + t * (p - p₀) - cellPos h T p₀ A K p * h =
          ((z + t * (p - p₀)) / h - cellPos h T p₀ A K p) * h := by field_simp
      rw [e, abs_mul, abs_of_pos hh0]; nlinarith
    rw [abs_le] at hW
    have hj1' : (j : ℝ) * h ≤ cellPos h T p₀ A K p * h := by gcongr
    have hj2' : cellPos h T p₀ A K p * h < (j + 1) * h := by gcongr
    exact ⟨p, p.2, j, by linarith [hW.1], by linarith [hW.2], hgood⟩

/-- The part of the `j`-th enlarged interval that is deleted. -/
def arcs (h : ℝ) (L : ℕ) (lam : ℤ → ℝ) (j : ℤ) : Set ℝ :=
  {w | w ∈ Ioo (((j : ℝ) - 1) * h) ((j + 2) * h) ∧ ∃ n : ℤ, |lam j * w - n| < 4 / L}

lemma isOpen_arcs (h : ℝ) (L : ℕ) (lam : ℤ → ℝ) (j : ℤ) : IsOpen (arcs h L lam j) := by
  have : arcs h L lam j = Ioo (((j : ℝ) - 1) * h) ((j + 2) * h) ∩
      ⋃ n : ℤ, {w | |lam j * w - n| < 4 / L} := by
    ext w; simp [arcs]
  rw [this]
  refine isOpen_Ioo.inter (isOpen_iUnion fun n => ?_)
  exact isOpen_lt (by fun_prop) continuous_const

lemma volume_iUnion_arcs_le {h : ℝ} (hh0 : 0 < h) (hh2 : h ≤ 1) {L : ℕ} (hL : 8 ≤ L)
    {lam : ℤ → ℝ} (hlam : ∀ j, 2 / h ≤ lam j) :
    volume (⋃ j ∈ Finset.Icc (-1 : ℤ) ⌈1 / h⌉, arcs h L lam j) ≤ ENNReal.ofReal (200 / L) := by
  have hLr : (8 : ℝ) ≤ L := by exact_mod_cast hL
  have harc : ∀ j, volume (arcs h L lam j) ≤ ENNReal.ofReal (32 * h / L) := by
    intro j
    have hl := hlam j
    have hl0 : 0 < lam j := lt_of_lt_of_le (by positivity) hl
    refine (volume_arcs_le hl0 (by positivity) ?_ ?_).trans (ENNReal.ofReal_le_ofReal ?_)
    · rw [div_le_iff₀ (by positivity)]; linarith
    · nlinarith
    · rw [div_le_iff₀ hh0] at hl
      have e : (lam j * ((j + 2) * h - (j - 1) * h) + 2) * (2 * (4 / L) / lam j) =
          (3 * h + 2 / lam j) * 8 / L := by field_simp; ring
      rw [e]
      have : 2 / lam j ≤ h := by rw [div_le_iff₀ hl0]; linarith
      calc (3 * h + 2 / lam j) * 8 / L ≤ (3 * h + h) * 8 / L := by gcongr
        _ = 32 * h / L := by ring
  refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun j _ => harc j).trans ?_)
  rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hc0 : 0 ≤ ⌈1 / h⌉ := Int.ceil_nonneg (by positivity)
  have e : ((⌈1 / h⌉ + 1 - (-1)).toNat : ℝ) = (⌈1 / h⌉ : ℝ) + 2 := by
    have := Int.toNat_of_nonneg (show 0 ≤ ⌈1 / h⌉ + 1 - (-1) by omega)
    have := congrArg (Int.cast (R := ℝ)) this
    push_cast at this ⊢
    linarith
  rw [e]
  have hc := Int.ceil_lt_add_one (1 / h)
  calc ((⌈1 / h⌉ : ℝ) + 2) * (32 * h / L) ≤ (1 / h + 1 + 2) * (32 * h / L) := by gcongr
    _ = 32 * (1 + 3 * h) / L := by field_simp; ring
    _ ≤ 200 / L := by gcongr; linarith

/-- The key step for one finite block `P` whose size and spread meet the numerical budget. -/
lemma exists_open_of_block {P : Finset ℝ} (hP : 2 ≤ P.card) {Y : Set ℝ} (hY : Y.Infinite)
    (hYb : Bornology.IsBounded Y) {L k : ℕ} (hL : 8 ≤ L) (hk : 1 ≤ k)
    (hbudget : 280 * spread P ^ 2 * ((L * (4 * L) * k : ℕ) : ℝ) ^ (k * k) *
          ((L * (4 * L - 1) ^ k : ℕ) : ℝ) ^ P.card < (((4 * L) ^ k : ℕ) : ℝ) ^ P.card)
    (hd1 : Metric.diam (P : Set ℝ) ≤ 1) :
    ∃ H : Set ℝ, IsOpen H ∧ volume H ≤ ENNReal.ofReal (200 / L) ∧
      ∀ t ∈ Icc (1 : ℝ) 2, ∀ x : ℝ, (∀ p ∈ P, ∀ y ∈ Y, x + t * (p + y) ∈ Icc (0 : ℝ) 1) →
        ∃ p ∈ P, ∃ y ∈ Y, x + t * (p + y) ∈ H := by
  have hLr : (8 : ℝ) ≤ L := by exact_mod_cast hL
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hδ := infsep_pos' hP
  have hδd := infsep_le_diam hP
  obtain ⟨h, hh⟩ : ∃ h, h = Set.infsep (P : Set ℝ) / 2 := ⟨_, rfl⟩
  have hh0 : 0 < h := by linarith
  obtain ⟨p₀, hp₀⟩ : P.Nonempty := Finset.card_pos.1 (by omega)
  -- the offsets
  obtain ⟨y₀, σ, hσ, hside⟩ := exists_side hY hYb
  obtain ⟨b, hb, hbsep⟩ := exists_offsets hside (κ := 4 * L * k) (by positivity) k
    (h / (8 * L)) (by positivity)
  have hb0 : ∀ i, 0 < b i := fun i => (hb i).1
  have hbh4 : ∀ i, b i ≤ h / 8 := fun i => by
    refine (hb i).2.1.trans ?_
    gcongr; linarith
  obtain ⟨lam, hlam, hhit⟩ := exists_frequencies hP hL hk hbudget hh hp₀ b hb0
    (fun i => (hb i).2.1) hbsep
  refine ⟨⋃ j ∈ Finset.Icc (-1 : ℤ) ⌈1 / h⌉, arcs h L lam j,
    isOpen_biUnion fun j _ => isOpen_arcs h L lam j,
    volume_iUnion_arcs_le hh0 (by linarith) hL hlam, fun t ht x hcopy => ?_⟩
  have ht0 : 0 < t := by linarith [ht.1]
  obtain ⟨p, hp, j, hj1, hj2, hgood⟩ := hhit t ht (x + t * (p₀ + y₀))
  set z := x + t * (p₀ + y₀) with hz
  -- hit the arcs of the chosen interval
  obtain ⟨l, n, hl⟩ := hgood (-(σ * (lam j * (z + t * (p - p₀)))))
  obtain ⟨hbl0, -, hblY⟩ := hb l
  have hbl := hbh4 l
  have hw : x + t * (p + (y₀ + σ * b l)) = z + t * (p - p₀) + σ * (t * b l) := by
    rw [hz]; ring
  refine ⟨p, hp, y₀ + σ * b l, hblY, ?_⟩
  have hmem := hcopy p hp _ hblY
  rw [hw] at hmem ⊢
  have hσabs : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hoff : |σ * (t * b l)| ≤ h / 4 := by
    rw [abs_mul, hσabs, one_mul, abs_of_pos (by positivity)]
    nlinarith [ht.2]
  set W := z + t * (p - p₀) with hWdef
  set u := σ * (t * b l) with hu
  rw [abs_le] at hoff
  have hI : W + u ∈ Ioo (((j : ℝ) - 1) * h) ((j + 2) * h) := by
    constructor <;> linarith [hoff.1, hoff.2]
  have hhit' : ∃ n' : ℤ, |lam j * (W + u) - n'| < 4 / L := by
    have h34 : (3 : ℝ) / L < 4 / L := by gcongr; norm_num
    rcases hσ with rfl | rfl
    · refine ⟨n, lt_of_le_of_lt (le_of_eq_of_le (congrArg abs ?_) hl) h34⟩
      simp only [hu]; ring
    · refine ⟨-n, lt_of_le_of_lt (le_of_eq_of_le ?_ hl) h34⟩
      rw [← abs_neg]
      congr 1
      simp only [hu]; push_cast; ring
  simp only [Set.mem_iUnion, exists_prop, Finset.mem_Icc]
  refine ⟨j, ⟨?_, ?_⟩, hI, hhit'⟩
  · have h1 : 0 < ((j : ℝ) + 2) * h := lt_of_le_of_lt hmem.1 hI.2
    have h2 : 0 < (j : ℝ) + 2 := pos_of_mul_pos_left h1 hh0.le
    have h3 : (0 : ℤ) < j + 2 := by exact_mod_cast h2
    omega
  · have h1 : ((j : ℝ) - 1) * h < 1 := lt_of_lt_of_le hI.1 hmem.2
    rw [← lt_div_iff₀ hh0] at h1
    have h2 : ((j - 1 : ℤ) : ℝ) < ⌈1 / h⌉ := by push_cast; exact h1.trans_le (Int.le_ceil _)
    have h3 : j - 1 < ⌈1 / h⌉ := by exact_mod_cast h2
    omega

/-! ### The hypothesis on the first summand -/

/-- The hypothesis of the theorem: `X` has finite subsets `P` with `|P| → ∞` along which
`log R(P) = o(|P|² / log |P|)`. -/
def HasSpreadBlocks (X : Set ℝ) : Prop :=
  ∃ P : ℕ → Finset ℝ, (∀ n, (P n : Set ℝ) ⊆ X) ∧ (∀ n, 2 ≤ (P n).card) ∧
    Tendsto (fun n => (P n).card) atTop atTop ∧
    (fun n => Real.log (spread (P n))) =o[atTop]
      fun n => ((P n).card : ℝ) ^ 2 / Real.log (P n).card

/-- The sequence form of the hypothesis is equivalent to its `ε`, `M` form. -/
theorem hasSpreadBlocks_iff {X : Set ℝ} :
    HasSpreadBlocks X ↔ ∀ ε > (0 : ℝ), ∀ M : ℕ, ∃ P : Finset ℝ, (P : Set ℝ) ⊆ X ∧ M ≤ P.card ∧
      2 ≤ P.card ∧ Real.log (spread P) ≤ ε * (P.card : ℝ) ^ 2 / Real.log P.card := by
  constructor
  · rintro ⟨P, hX, h2, hlim, ho⟩ ε hε M
    obtain ⟨n, hn1, hn2⟩ := ((ho.def hε).and (hlim.eventually_ge_atTop M)).exists
    refine ⟨P n, hX n, hn2, h2 n, ?_⟩
    have hlog : 0 ≤ Real.log (P n).card := Real.log_natCast_nonneg _
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at hn1
    rw [mul_div_assoc]
    exact (le_abs_self _).trans hn1
  · intro H
    have H' : ∀ n : ℕ, ∃ P : Finset ℝ, (P : Set ℝ) ⊆ X ∧ n ≤ P.card ∧ 2 ≤ P.card ∧
        Real.log (spread P) ≤ 1 / ((n : ℝ) + 1) * (P.card : ℝ) ^ 2 / Real.log P.card :=
      fun n => H _ (by positivity) n
    choose P hX hn h2 hlog using H'
    refine ⟨P, hX, h2, tendsto_atTop_mono hn tendsto_id, ?_⟩
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_le_const hc]
      with n hn'
    have h0 : 0 ≤ Real.log (P n).card := Real.log_natCast_nonneg _
    rw [Real.norm_of_nonneg (Real.log_nonneg (one_le_spread (h2 n))),
      Real.norm_of_nonneg (by positivity)]
    refine (hlog n).trans ?_
    rw [mul_div_assoc]
    gcongr

lemma HasSpreadBlocks.nonempty {X : Set ℝ} (hX : HasSpreadBlocks X) : X.Nonempty := by
  obtain ⟨P, hPX, h2, -⟩ := hX
  obtain ⟨p, hp⟩ : (P 0).Nonempty := Finset.card_pos.1 (by have := h2 0; omega)
  exact ⟨p, hPX 0 hp⟩

/-- The hypothesis is invariant under nonzero dilations. -/
lemma HasSpreadBlocks.smul {X : Set ℝ} (hX : HasSpreadBlocks X) {a : ℝ} (ha : a ≠ 0) :
    HasSpreadBlocks (a • X) := by
  classical
  rw [hasSpreadBlocks_iff] at hX ⊢
  intro ε hε M
  obtain ⟨P, hPX, hM, h2, hlog⟩ := hX ε hε M
  have hcard : (P.image (a * ·)).card = P.card :=
    Finset.card_image_of_injective _ (mul_right_injective₀ ha)
  have ha' : 0 < |a| := abs_pos.2 ha
  have hδ := infsep_pos' h2
  have hle : spread (P.image (a * ·)) ≤ spread P := by
    have := spread_le (P := P.image (a * ·)) (by omega)
      (d := |a| * Metric.diam (P : Set ℝ)) (δ := |a| * Set.infsep (P : Set ℝ)) (by positivity)
      (by
        simp only [Finset.mem_image]
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
        rw [← mul_sub, abs_mul]
        gcongr
        exact Metric.dist_le_diam_of_mem P.finite_toSet.isBounded hx hy)
      (by
        simp only [Finset.mem_image]
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
        rw [← mul_sub, abs_mul]
        gcongr
        exact Set.infsep_le_dist_of_mem hx hy fun h => hxy (by rw [h]))
    rwa [mul_div_mul_left _ _ ha'.ne'] at this
  refine ⟨P.image (a * ·), ?_, by omega, by omega, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
    exact Set.smul_mem_smul_set (hPX hx)
  · rw [hcard]
    refine (Real.log_le_log ?_ hle).trans hlog
    linarith [one_le_spread (P := P.image (a * ·)) (by omega)]

/-! ### Removing all copies -/

/-- A small open set meets every copy in `[0, 1]` with dilation factor in `[1, 2]`. -/
lemma exists_open_unit {X Y : Set ℝ} (hX : HasSpreadBlocks X) (hY : Y.Infinite) {L : ℕ}
    (hL : 8 ≤ L) :
    ∃ H : Set ℝ, IsOpen H ∧ volume H ≤ ENNReal.ofReal (200 / L) ∧
      ∀ t ∈ Icc (1 : ℝ) 2, ∀ x : ℝ, (∀ p ∈ X, ∀ y ∈ Y, x + t * (p + y) ∈ Icc (0 : ℝ) 1) →
        ∃ p ∈ X, ∃ y ∈ Y, x + t * (p + y) ∈ H := by
  by_cases hYb : Bornology.IsBounded Y
  swap
  · refine ⟨∅, isOpen_empty, by simp, fun t ht x hcopy => absurd ?_ hYb⟩
    obtain ⟨p, hp⟩ := hX.nonempty
    have ht0 : 0 < t := by linarith [ht.1]
    refine (Metric.isBounded_Icc ((0 - x) / t - p) ((1 - x) / t - p)).subset fun y hy => ?_
    have h := hcopy p hp y hy
    constructor
    · have : (0 - x) / t ≤ p + y := by rw [div_le_iff₀ ht0]; linarith [h.1]
      linarith
    · have : p + y ≤ (1 - x) / t := by rw [le_div_iff₀ ht0]; linarith [h.2]
      linarith
  obtain ⟨ε, hε, M, hM⟩ := exists_budget hL
  obtain ⟨P, hPX, hPM, hP, hlog⟩ := hasSpreadBlocks_iff.1 hX ε hε M
  obtain ⟨k, hk, hbudget⟩ := hM P.card hPM _ (one_le_spread hP) hlog
  by_cases hd : Metric.diam (P : Set ℝ) ≤ 1
  · obtain ⟨H, hH, hHv, hHt⟩ := exists_open_of_block hP hY hYb hL hk hbudget hd
    refine ⟨H, hH, hHv, fun t ht x hcopy => ?_⟩
    obtain ⟨p, hp, h⟩ := hHt t ht x fun p hp => hcopy p (hPX hp)
    exact ⟨p, hPX hp, h⟩
  · refine ⟨∅, isOpen_empty, by simp, fun t ht x hcopy => absurd ?_ hd⟩
    obtain ⟨y, hy⟩ := hY.nonempty
    refine Metric.diam_le_of_forall_dist_le zero_le_one fun p hp q hq => ?_
    have h1 := hcopy p (hPX hp) y hy
    have h2 := hcopy q (hPX hq) y hy
    have h3 : t * |p - q| ≤ 1 := by
      calc t * |p - q| = |t * (p - q)| := by
            rw [abs_mul, abs_of_pos (show 0 < t by linarith [ht.1])]
        _ ≤ 1 := by rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    rw [Real.dist_eq]
    nlinarith [ht.1, abs_nonneg (p - q)]

/-- **Two infinite summands in the Erdős similarity problem.** Suppose `X` has finite subsets `P`
with `|P| → ∞` along which `log R(P) = o(|P|² / log |P|)`, and let `Y` be any infinite set of
reals. For every `η > 0` one compact `E ⊆ [0, 1]` of Lebesgue measure greater than `1 - η`
contains no translate of `t (X + Y)` or `t (X - Y)`, for any real `t ≠ 0`. -/
theorem exists_compact_avoiding_sumsets {X Y : Set ℝ} (hX : HasSpreadBlocks X)
    (hY : Y.Infinite) {η : ℝ} (hη : 0 < η) :
    ∃ E : Set ℝ, E ⊆ Icc 0 1 ∧ IsCompact E ∧ 1 - η < (volume E).toReal ∧
      ∀ t : ℝ, t ≠ 0 → ∀ x : ℝ,
        ¬ (x +ᵥ t • (X + Y)) ⊆ E ∧ ¬ (x +ᵥ t • (X - Y)) ⊆ E := by
  -- the scale, the sign of the dilation and the choice between `Y` and `-Y`
  let a : ℤ × Bool × Bool → ℝ := fun i => (if i.2.1 then 1 else -1) * 2 ^ i.1
  let Y' : Bool → Set ℝ := fun s => if s then Y else -Y
  have ha : ∀ i, a i ≠ 0 := fun i =>
    mul_ne_zero (by split_ifs <;> norm_num) (zpow_ne_zero _ two_ne_zero)
  have hY' : ∀ s, (Y' s).Infinite := by
    intro s
    cases s
    · simpa [Y'] using hY.image neg_injective.injOn
    · simpa [Y'] using hY
  obtain ⟨ε, hε, hsum⟩ := ENNReal.exists_pos_sum_of_countable
    (ENNReal.ofReal_pos.2 hη).ne' (ℤ × Bool × Bool)
  have hL : ∀ i, ∃ L : ℕ, 8 ≤ L ∧ ENNReal.ofReal (200 / L) ≤ ε i := by
    intro i
    have hi : (0 : ℝ) < ε i := hε i
    obtain ⟨L, hL⟩ := exists_nat_ge (max 8 (200 / (ε i : ℝ)))
    have h8 : (8 : ℝ) ≤ L := (le_max_left _ _).trans hL
    refine ⟨L, by exact_mod_cast h8, ?_⟩
    rw [ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top, ENNReal.coe_toReal,
      div_le_iff₀ (by linarith)]
    have := (le_max_right _ _).trans hL
    rw [div_le_iff₀ hi] at this
    linarith
  choose L hL8 hLε using hL
  have hH := fun i : ℤ × Bool × Bool =>
    exists_open_unit (hX.smul (ha i)) (Y := a i • Y' i.2.2)
      ((hY' i.2.2).image (mul_right_injective₀ (ha i)).injOn) (hL8 i)
  choose H hHo hHv hHt using hH
  have key : ∀ (s : Bool) (t : ℝ), t ≠ 0 → ∀ x : ℝ,
      ¬ (∀ p ∈ X, ∀ y ∈ Y' s, x + t * (p + y) ∈ Icc (0 : ℝ) 1 \ ⋃ i, H i) := by
    intro s t ht x hcopy
    obtain ⟨n, hn1, hn2⟩ := exists_mem_Ico_zpow (abs_pos.2 ht) (one_lt_two (α := ℝ))
    have h2n : (0 : ℝ) < 2 ^ n := by positivity
    obtain ⟨σ, hσ⟩ : ∃ σ : Bool, t = |t| * (if σ then 1 else -1) := by
      rcases lt_or_gt_of_ne ht with h | h
      · exact ⟨false, by simp [abs_of_neg h]⟩
      · exact ⟨true, by simp [abs_of_pos h]⟩
    have hscale : t = |t| / 2 ^ n * a (n, σ, s) := by
      simp only [a]
      rw [show |t| / 2 ^ n * ((if σ then 1 else -1) * 2 ^ n) = |t| * (if σ then 1 else -1) by
        field_simp]
      exact hσ
    set u := |t| / 2 ^ n with hu
    have hu12 : u ∈ Icc (1 : ℝ) 2 := by
      rw [zpow_add_one₀ two_ne_zero] at hn2
      constructor
      · rw [hu, le_div_iff₀ h2n]; linarith
      · rw [hu, div_le_iff₀ h2n]; linarith
    have hpt : ∀ p y : ℝ, x + u * (a (n, σ, s) * p + a (n, σ, s) * y) = x + t * (p + y) := by
      intro p y
      rw [hscale]; ring
    obtain ⟨p', hp', y', hy', hmem⟩ := hHt (n, σ, s) u hu12 x (by
      rintro _ ⟨p, hp, rfl⟩ _ ⟨y, hy, rfl⟩
      have := (hcopy p hp y hy).1
      rw [← hpt] at this
      exact this)
    obtain ⟨p, hp, rfl⟩ := hp'
    obtain ⟨y, hy, rfl⟩ := hy'
    refine (hcopy p hp y hy).2 (Set.mem_iUnion.2 ⟨(n, σ, s), ?_⟩)
    rw [← hpt]
    exact hmem
  refine ⟨Icc 0 1 \ ⋃ i, H i, Set.sdiff_subset, isCompact_Icc.diff (isOpen_iUnion hHo), ?_, ?_⟩
  · have hU : volume (⋃ i, H i) < ENNReal.ofReal η :=
      (measure_iUnion_le H).trans_lt
        ((ENNReal.tsum_le_tsum fun i => (hHv i).trans (hLε i)).trans_lt hsum)
    have hUfin : volume (⋃ i, H i) ≠ ⊤ := (hU.trans ENNReal.ofReal_lt_top).ne
    have hEfin : volume (Icc (0 : ℝ) 1 \ ⋃ i, H i) ≠ ⊤ :=
      ((measure_mono Set.sdiff_subset).trans_lt (by simp)).ne
    have h1 : volume (Icc (0 : ℝ) 1) ≤ volume (Icc (0 : ℝ) 1 \ ⋃ i, H i) + volume (⋃ i, H i) :=
      (measure_mono (by intro w hw; by_cases h : w ∈ ⋃ i, H i <;> simp_all)).trans
        (measure_union_le _ _)
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hEfin, hUfin⟩) h1
    rw [ENNReal.toReal_add hEfin hUfin, Real.volume_Icc, sub_zero,
      ENNReal.toReal_ofReal zero_le_one] at h2
    have h3 := (ENNReal.lt_ofReal_iff_toReal_lt hUfin).1 hU
    linarith
  · intro t ht x
    constructor
    · intro hsub
      refine key true t ht x fun p hp y hy => hsub ?_
      have hy' : y ∈ Y := by simpa [Y'] using hy
      exact Set.vadd_mem_vadd_set (Set.smul_mem_smul_set (Set.add_mem_add hp hy'))
    · intro hsub
      refine key false t ht x fun p hp y hy => hsub ?_
      have hy' : -y ∈ Y := by simpa [Y'] using hy
      have := Set.vadd_mem_vadd_set (a := x)
        (Set.smul_mem_smul_set (a := t) (Set.sub_mem_sub hp hy'))
      simpa [sub_neg_eq_add] using this

/-! ### Examples of the first summand -/

/-- A decreasing sequence in `[0, 1]` whose first `m` terms are separated by `g m`, where
`-log (g m) = o(m² / log m)`, satisfies the hypothesis. -/
lemma hasSpreadBlocks_of_seq {f g : ℕ → ℝ} (hg : ∀ m, 0 < g m)
    (hf : ∀ n, 1 ≤ n → f n ∈ Icc (0 : ℝ) 1)
    (hgap : ∀ m i j, 1 ≤ i → i < j → j ≤ m → g m ≤ f i - f j)
    (hlog : ∀ ε > 0, ∀ᶠ m : ℕ in atTop, -Real.log (g m) ≤ ε * (m : ℝ) ^ 2 / Real.log m) :
    HasSpreadBlocks {x | ∃ n : ℕ, 1 ≤ n ∧ x = f n} := by
  classical
  rw [hasSpreadBlocks_iff]
  intro ε hε M
  obtain ⟨m, hm, hmM, hm2⟩ := ((hlog ε hε).and
    ((eventually_ge_atTop M).and (eventually_ge_atTop 2))).exists
  have habs : ∀ i ∈ Finset.Icc 1 m, ∀ j ∈ Finset.Icc 1 m, i ≠ j → g m ≤ |f i - f j| := by
    intro i hi j hj hij
    rw [Finset.mem_Icc] at hi hj
    rcases lt_or_gt_of_ne hij with h | h
    · exact (hgap m i j hi.1 h hj.2).trans (le_abs_self _)
    · rw [abs_sub_comm]
      exact (hgap m j i hj.1 h hi.2).trans (le_abs_self _)
  have hcard : ((Finset.Icc 1 m).image f).card = m := by
    rw [Finset.card_image_of_injOn, Nat.card_Icc, Nat.add_sub_cancel]
    intro i hi j hj hij
    by_contra hne
    have := habs i hi j hj hne
    rw [hij, sub_self, abs_zero] at this
    linarith [hg m]
  refine ⟨(Finset.Icc 1 m).image f, ?_, by omega, by omega, ?_⟩
  · intro x hx
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    exact ⟨n, (Finset.mem_Icc.1 hn).1, rfl⟩
  · rw [hcard]
    refine le_trans ?_ hm
    have h1 : spread ((Finset.Icc 1 m).image f) ≤ 1 / g m := by
      refine spread_le (by omega) (hg m) ?_ ?_
      · simp only [Finset.mem_image]
        rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
        have h1 := hf i (Finset.mem_Icc.1 hi).1
        have h2 := hf j (Finset.mem_Icc.1 hj).1
        rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
      · simp only [Finset.mem_image]
        rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ hij
        exact habs i hi j hj fun h => hij (by rw [h])
    have h0 := one_le_spread (P := (Finset.Icc 1 m).image f) (by omega)
    refine (Real.log_le_log (by linarith) h1).trans (le_of_eq ?_)
    rw [one_div, Real.log_inv]

/-- The reciprocal factorials satisfy the hypothesis. -/
theorem hasSpreadBlocks_factorial :
    HasSpreadBlocks {x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ x = 1 / (n.factorial : ℝ)} := by
  refine hasSpreadBlocks_of_seq (g := fun m => 1 / (m.factorial : ℝ)) (fun m => by positivity)
    (fun n _ => ⟨by positivity, ?_⟩) ?_ ?_
  · rw [div_le_one (by positivity)]
    exact_mod_cast Nat.one_le_iff_ne_zero.2 n.factorial_ne_zero
  · intro m i j hi hij hjm
    have h1 : (1 : ℝ) / j.factorial ≤ 1 / (i + 1).factorial := by
      gcongr
      exact hij
    have h2 : (1 : ℝ) / m.factorial ≤ 1 / (i + 1).factorial := by
      gcongr
      omega
    have h3 : (1 : ℝ) / i.factorial = (i + 1) * (1 / (i + 1).factorial) := by
      rw [Nat.factorial_succ]; push_cast
      have := i.factorial_ne_zero
      field_simp
    have h4 : (0 : ℝ) < 1 / (i + 1).factorial := by positivity
    have h5 : (1 : ℝ) ≤ i := by exact_mod_cast hi
    rw [h3]
    nlinarith
  · intro ε hε
    have ho := (Real.isLittleO_pow_log_id_atTop (n := 2)).comp_tendsto
      (tendsto_natCast_atTop_atTop (R := ℝ))
    filter_upwards [ho.def hε, eventually_ge_atTop 2] with m hm hm2
    have hm1 : (1 : ℝ) < m := by exact_mod_cast hm2
    have hl := Real.log_pos hm1
    simp only [Function.comp, id, Real.norm_eq_abs] at hm
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)] at hm
    rw [one_div, Real.log_inv, neg_neg, le_div_iff₀ hl]
    have h1 : Real.log (m.factorial : ℝ) ≤ m * Real.log m := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le_pow m)
    calc Real.log (m.factorial : ℝ) * Real.log m ≤ m * Real.log m * Real.log m := by gcongr
      _ = m * Real.log m ^ 2 := by ring
      _ ≤ m * (ε * m) := by gcongr
      _ = ε * (m : ℝ) ^ 2 := by ring

/-- The sequences `2 ^ (-n ^ α)` satisfy the hypothesis for every fixed `1 ≤ α < 2`. -/
theorem hasSpreadBlocks_two_rpow {α : ℝ} (h1 : 1 ≤ α) (h2 : α < 2) :
    HasSpreadBlocks {x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ x = (2 : ℝ) ^ (-(n : ℝ) ^ α)} := by
  have hα : 0 ≤ α := by linarith
  refine hasSpreadBlocks_of_seq (f := fun n => (2 : ℝ) ^ (-(n : ℝ) ^ α))
    (g := fun m => (2 : ℝ) ^ (-(m : ℝ) ^ α)) (fun m => by positivity)
    (fun n _ => ⟨by positivity, ?_⟩) ?_ ?_
  · refine Real.rpow_le_one_of_one_le_of_nonpos one_le_two ?_
    have : (0 : ℝ) ≤ (n : ℝ) ^ α := by positivity
    linarith
  · intro m i j _ hij hjm
    have hstep : (2 : ℝ) ^ (-((i + 1 : ℕ) : ℝ) ^ α) ≤ 2 ^ (-(i : ℝ) ^ α) / 2 := by
      have h : (i : ℝ) ^ α + 1 ^ α ≤ ((i : ℝ) + 1) ^ α := by
        exact_mod_cast NNReal.add_rpow_le_rpow_add (i : NNReal) 1 h1
      rw [Real.one_rpow] at h
      calc (2 : ℝ) ^ (-((i + 1 : ℕ) : ℝ) ^ α) ≤ 2 ^ (-(i : ℝ) ^ α - 1) := by
            refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
            push_cast; linarith
        _ = _ := by rw [Real.rpow_sub two_pos, Real.rpow_one]
    have hmono : ∀ {r s : ℕ}, r ≤ s → (2 : ℝ) ^ (-(s : ℝ) ^ α) ≤ 2 ^ (-(r : ℝ) ^ α) := by
      intro r s hrs
      refine Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg ?_)
      gcongr
    have h3 := hmono (show i + 1 ≤ j from hij)
    have h4 := hmono (show i + 1 ≤ m by omega)
    linarith
  · intro ε hε
    have ho := (isLittleO_log_rpow_atTop (show 0 < 2 - α by linarith)).comp_tendsto
      (tendsto_natCast_atTop_atTop (R := ℝ))
    filter_upwards [ho.def hε, eventually_ge_atTop 2] with m hm hm2
    have hm1 : (1 : ℝ) < m := by exact_mod_cast hm2
    have hl := Real.log_pos hm1
    simp only [Function.comp, Real.norm_eq_abs] at hm
    rw [abs_of_pos hl, abs_of_nonneg (by positivity)] at hm
    rw [Real.log_rpow two_pos, le_div_iff₀ hl]
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have hlog2' : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hmα : (m : ℝ) ^ α * (m : ℝ) ^ (2 - α) = (m : ℝ) ^ 2 := by
      rw [← Real.rpow_add (by linarith), ← Real.rpow_natCast]; norm_num
    calc -(-(m : ℝ) ^ α * Real.log 2) * Real.log m = (m : ℝ) ^ α * Real.log 2 * Real.log m := by
          ring
      _ ≤ (m : ℝ) ^ α * 1 * (ε * (m : ℝ) ^ (2 - α)) := by gcongr
      _ = ε * (m : ℝ) ^ 2 := by rw [← hmα]; ring

/-- For any infinite `Y`, a compact set of nearly full measure in `[0, 1]` contains no nonconstant
affine image of `{1 / n! : n ≥ 1} + Y`, nor of the corresponding difference set. -/
theorem exists_compact_avoiding_factorial_sumsets {Y : Set ℝ} (hY : Y.Infinite) {η : ℝ}
    (hη : 0 < η) :
    ∃ E : Set ℝ, E ⊆ Icc 0 1 ∧ IsCompact E ∧ 1 - η < (volume E).toReal ∧
      ∀ t : ℝ, t ≠ 0 → ∀ x : ℝ,
        ¬ (x +ᵥ t • ({x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ x = 1 / (n.factorial : ℝ)} + Y)) ⊆ E ∧
        ¬ (x +ᵥ t • ({x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ x = 1 / (n.factorial : ℝ)} - Y)) ⊆ E :=
  exists_compact_avoiding_sumsets hasSpreadBlocks_factorial hY hη

/-- The same conclusion with `{2 ^ (-n ^ α) : n ≥ 1}` as first summand, for `1 ≤ α < 2`. -/
theorem exists_compact_avoiding_two_rpow_sumsets {α : ℝ} (h1 : 1 ≤ α) (h2 : α < 2) {Y : Set ℝ}
    (hY : Y.Infinite) {η : ℝ} (hη : 0 < η) :
    ∃ E : Set ℝ, E ⊆ Icc 0 1 ∧ IsCompact E ∧ 1 - η < (volume E).toReal ∧
      ∀ t : ℝ, t ≠ 0 → ∀ x : ℝ,
        ¬ (x +ᵥ t • ({x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ x = (2 : ℝ) ^ (-(n : ℝ) ^ α)} + Y)) ⊆ E ∧
        ¬ (x +ᵥ t • ({x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ x = (2 : ℝ) ^ (-(n : ℝ) ^ α)} - Y)) ⊆ E :=
  exists_compact_avoiding_sumsets (hasSpreadBlocks_two_rpow h1 h2) hY hη

end Erdos120Sumsets
