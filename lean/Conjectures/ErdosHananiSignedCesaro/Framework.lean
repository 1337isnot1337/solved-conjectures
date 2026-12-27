import Mathlib.Data.Nat.Nth
import Mathlib.Tactic

/-!
# Signed Cesàro sums: definitions and the gluing theorem

A sequence is assembled from finite blocks, separated by stretches of unit terms.  If on every
block a clipped affine weight makes all signed sums nearly even, then every finite signed Cesàro
limit is an even integer (`Blocks.limit_even`).  If one signing keeps the sums of partial sums of
every block small, then every even integer is such a limit (`Blocks.attain`).
-/

namespace ErdosHananiSignedCesaro

open Filter Finset Topology

/-- A choice of signs.  The value at index `0` is not used by any of the sums below. -/
def IsSign (ε : ℕ → ℝ) : Prop := ∀ j, ε j = -1 ∨ ε j = 1

/-- The signed partial sum `s_k = ∑_{j=1}^k ε_j a_j`. -/
def partialSum (a ε : ℕ → ℝ) (k : ℕ) : ℝ := ∑ j ∈ Icc 1 k, ε j * a j

/-- The sum of partial sums `F_n = ∑_{k=1}^n s_k`. -/
def sumPartial (a ε : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ Icc 1 n, partialSum a ε k

/-- The Cesàro mean `F_n / n`. -/
noncomputable def cesaroMean (a ε : ℕ → ℝ) (N : ℕ) : ℝ := sumPartial a ε N / (N : ℝ)

/-- `SC(a)`: the finite limits of the Cesàro means over all choices of signs. -/
def cesaroAttainable (a : ℕ → ℝ) : Set ℝ :=
  {t | ∃ ε : ℕ → ℝ, IsSign ε ∧ Tendsto (cesaroMean a ε) atTop (𝓝 t)}

/-- The set `2ℤ` inside `ℝ`. -/
def evenIntegers : Set ℝ := Set.range (fun z : ℤ => 2 * (z : ℝ))

/-- Blocks of natural numbers, placed at the positions `N k + 1, …, N k + len k`. -/
structure Blocks where
  N : ℕ → ℕ
  len : ℕ → ℕ
  b : ℕ → ℕ → ℕ
  N_even : ∀ k, Even (N k)
  len_even : ∀ k, Even (len k)
  N_zero : 4 ≤ N 0
  growth : ∀ k, 4 * N k ≤ N (k + 1)
  le_len : ∀ k, N k ≤ len k
  len_le : ∀ k, len k ≤ N k + 2

namespace Blocks

variable (B : Blocks)

/-- Position `j` lies in block `k`. -/
def Mem (k j : ℕ) : Prop := B.N k < j ∧ j ≤ B.N k + B.len k

open Classical in
/-- The glued sequence: block entries on the blocks, `1` elsewhere, and `0` at index `0`. -/
noncomputable def seq (j : ℕ) : ℕ :=
  if j = 0 then 0 else
    if h : ∃ k, B.Mem k j then B.b h.choose (j - B.N h.choose - 1) else 1

lemma four_le (k : ℕ) : 4 ≤ B.N k := by
  induction k with
  | zero => exact B.N_zero
  | succ k ih => have := B.growth k; omega

lemma strictMono_N : StrictMono B.N :=
  strictMono_nat_of_lt_succ fun k => by
    have := B.growth k; have := B.four_le k; omega

lemma self_le_N (k : ℕ) : k ≤ B.N k := B.strictMono_N.id_le k

lemma end_add_four (k : ℕ) : B.N k + B.len k + 4 ≤ B.N (k + 1) := by
  have := B.growth k; have := B.len_le k; have := B.four_le k; omega

lemma end_le_of_lt {k l : ℕ} (h : k < l) : B.N k + B.len k + 4 ≤ B.N l :=
  (B.end_add_four k).trans (B.strictMono_N.monotone h)

lemma mem_unique {k l j : ℕ} (hk : B.Mem k j) (hl : B.Mem l j) : k = l := by
  unfold Mem at hk hl
  rcases lt_trichotomy k l with h | h | h
  · have := B.end_le_of_lt h; omega
  · exact h
  · have := B.end_le_of_lt h; omega

lemma seq_mem {k j : ℕ} (h : B.Mem k j) : B.seq j = B.b k (j - B.N k - 1) := by
  have hj : j ≠ 0 := by unfold Mem at h; omega
  have he : ∃ k, B.Mem k j := ⟨k, h⟩
  have hc : he.choose = k := B.mem_unique he.choose_spec h
  simp only [seq, ite_eq_right hj, dite_eq_left he, hc]

lemma seq_block {k i : ℕ} (h : i < B.len k) : B.seq (B.N k + 1 + i) = B.b k i := by
  have hm : B.Mem k (B.N k + 1 + i) := by unfold Mem; omega
  rw [B.seq_mem hm]
  congr 1
  omega

lemma seq_unit {j : ℕ} (hj : j ≠ 0) (h : ∀ k, ¬ B.Mem k j) : B.seq j = 1 := by
  have he : ¬ ∃ k, B.Mem k j := fun ⟨k, hk⟩ => h k hk
  simp only [seq, ite_eq_right hj, dite_eq_right he]

lemma seq_zero : B.seq 0 = 0 := by simp [seq]

lemma not_mem_of_between {k j : ℕ} (h1 : B.N k + B.len k < j) (h2 : j ≤ B.N (k + 1)) (l : ℕ) :
    ¬ B.Mem l j := by
  intro h
  unfold Mem at h
  rcases lt_trichotomy l k with hl | rfl | hl
  · have := B.end_le_of_lt hl; omega
  · omega
  · have := B.strictMono_N.monotone (show k + 1 ≤ l by omega); omega

lemma not_mem_of_le_first {j : ℕ} (h : j ≤ B.N 0) (l : ℕ) : ¬ B.Mem l j := by
  intro hm
  unfold Mem at hm
  have := B.strictMono_N.monotone (show 0 ≤ l by omega)
  omega

/-- The real sequence attached to the blocks. -/
noncomputable def rseq (j : ℕ) : ℝ := (B.seq j : ℝ)

/-! ### Parity of the prefix before a block -/

lemma sum_seq_block (k : ℕ) :
    ∑ j ∈ Ioc (B.N k) (B.N k + B.len k), B.seq j = ∑ i ∈ range (B.len k), B.b k i := by
  have h : Ioc (B.N k) (B.N k + B.len k) = Ico (B.N k + 1) (B.N k + 1 + B.len k) := by
    ext j; simp only [mem_Ioc, mem_Ico]; omega
  rw [h, sum_Ico_eq_sum_range, show B.N k + 1 + B.len k - (B.N k + 1) = B.len k by omega]
  exact sum_congr rfl fun i hi => B.seq_block (mem_range.mp hi)

lemma sum_seq_unit {u v : ℕ} (h : ∀ j ∈ Ioc u v, ∀ k, ¬ B.Mem k j) :
    ∑ j ∈ Ioc u v, B.seq j = v - u := by
  rw [sum_congr rfl (g := fun _ => 1), sum_const, Nat.card_Ioc, smul_eq_mul, mul_one]
  intro j hj
  exact B.seq_unit (by have := (mem_Ioc.mp hj).1; omega) (h j hj)

lemma even_prefix (heven : ∀ k, Even (∑ i ∈ range (B.len k), B.b k i)) (k : ℕ) :
    Even (∑ j ∈ Ioc 0 (B.N k), B.seq j) := by
  induction k with
  | zero =>
    rw [B.sum_seq_unit fun j hj => B.not_mem_of_le_first (mem_Ioc.mp hj).2]
    exact B.N_even 0
  | succ k ih =>
    have h4 := B.end_add_four k
    rw [← sum_Ioc_consecutive B.seq (Nat.zero_le (B.N k + B.len k))
        (show B.N k + B.len k ≤ B.N (k + 1) by omega),
      ← sum_Ioc_consecutive B.seq (Nat.zero_le (B.N k)) (Nat.le_add_right _ _),
      B.sum_seq_block, B.sum_seq_unit fun j hj =>
        B.not_mem_of_between (mem_Ioc.mp hj).1 (mem_Ioc.mp hj).2]
    refine (ih.add (heven k)).add ?_
    exact (Nat.even_sub (by omega)).mpr
      (iff_of_true (B.N_even _) ((B.N_even k).add (B.len_even k)))

end Blocks

/-! ### Signed sums of even totals -/

lemma even_signed_sum (s : Finset ℕ) (ε : ℕ → ℝ) (hε : IsSign ε) (c : ℕ → ℤ)
    (h : Even (∑ i ∈ s, c i)) : ∃ z : ℤ, ∑ i ∈ s, ε i * (c i : ℝ) = 2 * (z : ℝ) := by
  have key : ∀ i, ∃ w : ℤ, ε i * (c i : ℝ) = (c i : ℝ) + 2 * (w : ℝ) := by
    intro i
    rcases hε i with h | h
    · exact ⟨-c i, by rw [h]; push_cast; ring⟩
    · exact ⟨0, by rw [h]; simp⟩
  choose w hw using key
  obtain ⟨m, hm⟩ := h
  refine ⟨m + ∑ i ∈ s, w i, ?_⟩
  have h' : ∑ i ∈ s, (c i : ℝ) = 2 * (m : ℝ) := by
    rw [← Int.cast_sum, hm]; push_cast; ring
  rw [sum_congr rfl fun i _ => hw i, sum_add_distrib, h', ← mul_sum]
  push_cast
  ring

/-! ### The clipped affine weight -/

/-- Clipping to the unit interval. -/
noncomputable def clip (x : ℝ) : ℝ := min 1 (max 0 x)

lemma clip_eq (x : ℝ) : clip x = max 0 x - max 0 (x - 1) := by
  unfold clip
  rcases le_total x 0 with h | h
  · rw [max_eq_left h, max_eq_left (by linarith), min_eq_right zero_le_one]; ring
  · rcases le_total x 1 with h1 | h1
    · rw [max_eq_right h, max_eq_left (by linarith), min_eq_right h1]; ring
    · rw [max_eq_right h, max_eq_right (by linarith), min_eq_left h1]; ring

lemma clip_of_one_le {x : ℝ} (h : 1 ≤ x) : clip x = 1 := by
  unfold clip; rw [min_eq_left (le_max_of_le_right h)]

lemma clip_of_nonpos {x : ℝ} (h : x ≤ 0) : clip x = 0 := by
  unfold clip; rw [max_eq_left h, min_eq_right zero_le_one]

lemma clip_of_mem {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : clip x = x := by
  unfold clip; rw [max_eq_right h0, min_eq_right h1]

/-- Second differences of a convex ramp are nonnegative. -/
lemma ramp_second (x h : ℝ) : 0 ≤ max 0 x - 2 * max 0 (x - h) + max 0 (x - 2 * h) := by
  have h1 : max 0 (x - h) ≤ (max 0 x + max 0 (x - 2 * h)) / 2 := by
    apply max_le
    · have := le_max_left (0 : ℝ) x
      have := le_max_left (0 : ℝ) (x - 2 * h)
      linarith
    · have := le_max_right (0 : ℝ) x
      have := le_max_right (0 : ℝ) (x - 2 * h)
      linarith
  linarith

lemma ramp_diff (x : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    0 ≤ max 0 x - max 0 (x - h) ∧ max 0 x - max 0 (x - h) ≤ h := by
  constructor
  · have := max_le_max (le_refl (0 : ℝ)) (show x - h ≤ x by linarith)
    linarith
  · have h1 : max 0 x ≤ max 0 (x - h) + h := by
      apply max_le
      · have := le_max_left (0 : ℝ) (x - h); linarith
      · have := le_max_right (0 : ℝ) (x - h); linarith
    linarith

/-- The total variation of the increments of a clipped affine sequence. -/
lemma clip_variation (A h : ℝ) (hh : 0 ≤ h) (φ : ℕ → ℝ)
    (hφ : ∀ j, φ j = clip (A - h * j)) (u m : ℕ) :
    ∑ j ∈ Ico u (u + m), |(φ j - φ (j + 1)) - (φ (j + 1) - φ (j + 2))| ≤ 2 * h := by
  have part : ∀ A' : ℝ, ∀ ψ : ℕ → ℝ, (∀ j, ψ j = max 0 (A' - h * j)) →
      (∀ j, 0 ≤ (ψ j - ψ (j + 1)) - (ψ (j + 1) - ψ (j + 2))) ∧
      ∑ j ∈ Ico u (u + m), ((ψ j - ψ (j + 1)) - (ψ (j + 1) - ψ (j + 2))) ≤ h := by
    intro A' ψ hψ
    have e1 : ∀ j : ℕ, ψ (j + 1) = max 0 (A' - h * j - h) := by
      intro j; rw [hψ]; congr 1; push_cast; ring
    have e2 : ∀ j : ℕ, ψ (j + 2) = max 0 (A' - h * j - 2 * h) := by
      intro j; rw [hψ]; congr 1; push_cast; ring
    constructor
    · intro j
      have := ramp_second (A' - h * j) h
      rw [← hψ, ← e1, ← e2] at this
      linarith
    · have tel : ∀ n : ℕ, ∑ j ∈ Ico u (u + n), ((ψ j - ψ (j + 1)) - (ψ (j + 1) - ψ (j + 2)))
          = (ψ u - ψ (u + 1)) - (ψ (u + n) - ψ (u + n + 1)) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [show u + (n + 1) = u + n + 1 by ring, sum_Ico_succ_top (by omega), ih]
          ring
      rw [tel]
      have d : ∀ j : ℕ, 0 ≤ ψ j - ψ (j + 1) ∧ ψ j - ψ (j + 1) ≤ h := by
        intro j
        rw [e1, hψ]
        exact ramp_diff _ hh
      have := (d u).2
      have := (d (u + m)).1
      linarith
  obtain ⟨p1, s1⟩ := part A (fun j => max 0 (A - h * j)) (fun _ => rfl)
  obtain ⟨p2, s2⟩ := part (A - 1) (fun j => max 0 (A - 1 - h * j)) (fun _ => rfl)
  have hsplit : ∀ j : ℕ, φ j = max 0 (A - h * j) - max 0 (A - 1 - h * j) := by
    intro j
    rw [hφ, clip_eq]
    congr 2
    ring
  refine le_trans (sum_le_sum (g := fun j =>
    ((max 0 (A - h * (j : ℕ)) - max 0 (A - h * ((j + 1 : ℕ) : ℝ)))
        - (max 0 (A - h * ((j + 1 : ℕ) : ℝ)) - max 0 (A - h * ((j + 2 : ℕ) : ℝ))))
      + ((max 0 (A - 1 - h * (j : ℕ)) - max 0 (A - 1 - h * ((j + 1 : ℕ) : ℝ)))
        - (max 0 (A - 1 - h * ((j + 1 : ℕ) : ℝ)) - max 0 (A - 1 - h * ((j + 2 : ℕ) : ℝ)))))
    fun j _ => ?_) ?_
  · have q1 := p1 j
    have q2 := p2 j
    rw [hsplit j, hsplit (j + 1), hsplit (j + 2), abs_le]
    constructor <;> linarith
  · rw [sum_add_distrib]
    linarith

/-! ### Smoothed partial sums converge -/

/-- Summation by parts against weights that vanish at both ends. -/
lemma sum_parts (F w : ℕ → ℝ) (u v : ℕ) (huv : u ≤ v) (hu : w (u + 1) = 0) (hv : w (v + 1) = 0) :
    ∑ j ∈ Ioc u v, (F j - F (j - 1)) * w j = ∑ j ∈ Ioc u v, F j * (w j - w (j + 1)) := by
  have key : ∀ n, ∑ j ∈ Ioc u (u + n), (F j - F (j - 1)) * w j
      = ∑ j ∈ Ioc u (u + n), F j * (w j - w (j + 1)) + F (u + n) * w (u + n + 1)
        - F u * w (u + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show u + (n + 1) = u + n + 1 by ring,
        sum_Ioc_succ_top (by omega), sum_Ioc_succ_top (by omega), ih, Nat.add_sub_cancel]
      ring
  have := key (v - u)
  rw [show u + (v - u) = v by omega] at this
  rw [this, hu, hv]
  ring

/-- If the Cesàro means tend to `t`, then so do the sums of `s_j` against weights of total mass
one (stated through the sum of `j (w_j - w_{j+1})`), supported in `(N, 2N]`, whose increments have total variation at most `6 / N`. -/
lemma smoothed_tendsto (F : ℕ → ℝ) (t : ℝ) (hF : Tendsto (fun n => F n / (n : ℝ)) atTop (𝓝 t))
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (w : ℕ → ℕ → ℝ)
    (hlow : ∀ k, w k (N k) = 0) (hhigh : ∀ k, w k (2 * N k + 1) = 0)
    (hmass' : ∀ k, ∑ j ∈ Ioc (N k - 1) (2 * N k), (j : ℝ) * (w k j - w k (j + 1)) = 1)
    (hvar : ∀ k, ∑ j ∈ Ioc (N k - 1) (2 * N k), |w k j - w k (j + 1)| ≤ 6 / (N k : ℝ)) :
    Tendsto (fun k => ∑ j ∈ Ioc (N k - 1) (2 * N k), (F j - F (j - 1)) * w k j) atTop (𝓝 t) := by
  rw [Metric.tendsto_atTop]
  intro e he
  have h := Metric.tendsto_atTop.mp hF (e / 24) (by positivity)
  obtain ⟨n0, hn0⟩ := h
  obtain ⟨k0, hk0⟩ := eventually_atTop.mp (hN.eventually_ge_atTop (n0 + 1))
  refine ⟨k0, fun k hk => ?_⟩
  have hNk := hk0 k hk
  have hNpos : (0 : ℝ) < N k := by exact_mod_cast (show 0 < N k by omega)
  have hr : ∀ j ∈ Ioc (N k - 1) (2 * N k), |F j - t * j| ≤ e / 24 * (2 * N k) := by
    intro j hj
    rw [mem_Ioc] at hj
    have hjpos : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
    have h1 := hn0 j (by omega)
    rw [Real.dist_eq, div_sub' (ne_of_gt hjpos), abs_div, abs_of_pos hjpos,
      div_lt_iff₀ hjpos] at h1
    rw [mul_comm t]
    refine h1.le.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact_mod_cast hj.2
  have heq : ∑ j ∈ Ioc (N k - 1) (2 * N k), (F j - F (j - 1)) * w k j - t
      = ∑ j ∈ Ioc (N k - 1) (2 * N k), (F j - t * j) * (w k j - w k (j + 1)) := by
    rw [sum_parts F (w k) (N k - 1) (2 * N k) (by omega)
      (by rw [show N k - 1 + 1 = N k by omega]; exact hlow k) (hhigh k)]
    have : ∑ j ∈ Ioc (N k - 1) (2 * N k), t * (j : ℝ) * (w k j - w k (j + 1)) = t := by
      simp only [mul_assoc]
      rw [← mul_sum, hmass', mul_one]
    conv_lhs => arg 2; rw [← this]
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  rw [Real.dist_eq, heq]
  calc _ ≤ ∑ j ∈ Ioc (N k - 1) (2 * N k), e / 24 * (2 * N k) * |w k j - w k (j + 1)| := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hr j hj) (abs_nonneg _)
    _ ≤ e / 24 * (2 * N k) * (6 / N k) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (hvar k) (by positivity)
    _ = e / 2 := by field_simp; ring
    _ < e := by linarith

/-! ### Exclusion of all other limits -/

namespace Blocks

variable (B : Blocks)

/-- **Exclusion.**  Suppose every block has even total, and on block `k` the entries multiplied by
the clipped affine weight `clip (α k - β k * i / N k)` are within total error `δ k → 0` of integers
`e k i` with even sum.  Then every finite signed Cesàro limit is an even integer. -/
theorem limit_even (heven : ∀ k, Even (∑ i ∈ range (B.len k), B.b k i))
    (α β : ℕ → ℝ) (hα : ∀ k, 1 ≤ α k) (hαβ : ∀ k, α k ≤ β k) (hβ : ∀ k, β k ≤ 3)
    (e : ℕ → ℕ → ℤ) (he : ∀ k, Even (∑ i ∈ range (B.len k), e k i))
    (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0))
    (herr : ∀ k, ∑ i ∈ range (B.len k),
      |(B.b k i : ℝ) * clip (α k - β k * i / B.N k) - e k i| ≤ δ k)
    {t : ℝ} (ht : t ∈ cesaroAttainable B.rseq) : t ∈ evenIntegers := by
  obtain ⟨ε, hε, hlim⟩ := ht
  have hNpos : ∀ k, (0 : ℝ) < B.N k := fun k => by
    exact_mod_cast (show 0 < B.N k by have := B.four_le k; omega)
  set φ : ℕ → ℕ → ℝ := fun k j => clip (α k - β k * ((j : ℝ) - B.N k - 1) / B.N k) with hφ
  have hβ0 : ∀ k, 0 ≤ β k := fun k => by linarith [hα k, hαβ k]
  have φ_one : ∀ k j, j ≤ B.N k + 1 → φ k j = 1 := by
    intro k j hj
    refine clip_of_one_le ?_
    have h1 : (j : ℝ) - B.N k - 1 ≤ 0 := by
      have : (j : ℝ) ≤ B.N k + 1 := by exact_mod_cast hj
      linarith
    have h2 : β k * ((j : ℝ) - B.N k - 1) / B.N k ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (hβ0 k) h1) (hNpos k).le
    linarith [hα k]
  have φ_zero : ∀ k j, 2 * B.N k + 1 ≤ j → φ k j = 0 := by
    intro k j hj
    refine clip_of_nonpos ?_
    have h1 : (B.N k : ℝ) ≤ (j : ℝ) - B.N k - 1 := by
      have : (2 * B.N k + 1 : ℝ) ≤ j := by exact_mod_cast hj
      linarith
    have h2 : β k ≤ β k * ((j : ℝ) - B.N k - 1) / B.N k := by
      rw [le_div_iff₀ (hNpos k)]
      exact mul_le_mul_of_nonneg_left h1 (hβ0 k)
    linarith [hαβ k]
  set w : ℕ → ℕ → ℝ := fun k j => φ k j - φ k (j + 1) with hw
  have hwlow : ∀ k j, j ≤ B.N k → w k j = 0 := by
    intro k j hj
    simp only [hw]
    rw [φ_one k j (by omega), φ_one k (j + 1) (by omega), sub_self]
  have hwhigh : ∀ k, w k (2 * B.N k + 1) = 0 := by
    intro k
    simp only [hw]
    rw [φ_zero k _ le_rfl, φ_zero k _ (by omega), sub_self]
  -- telescoping of the weights
  have tel : ∀ k u v, u ≤ v → ∑ j ∈ Ioc u v, w k j = φ k (u + 1) - φ k (v + 1) := by
    intro k u v huv
    induction v, huv using Nat.le_induction with
    | base => simp
    | succ v huv ih => rw [sum_Ioc_succ_top huv, ih]; simp only [hw]; ring
  have h4 : ∀ k, 4 ≤ B.N k := B.four_le
  have hmass : ∀ k, ∑ j ∈ Ioc (B.N k - 1) (2 * B.N k), w k j = 1 := by
    intro k
    have := h4 k
    rw [tel k _ _ (by omega), φ_one k _ (by omega), φ_zero k _ le_rfl, sub_zero]
  have hvar : ∀ k, ∑ j ∈ Ioc (B.N k - 1) (2 * B.N k), |w k j - w k (j + 1)|
      ≤ 6 / (B.N k : ℝ) := by
    intro k
    have := h4 k
    have h1 : Ioc (B.N k - 1) (2 * B.N k) = Ico (B.N k) (B.N k + (B.N k + 1)) := by
      ext j; simp only [mem_Ioc, mem_Ico]; omega
    rw [h1]
    have h2 := clip_variation (α k + β k * (B.N k + 1) / B.N k) (β k / B.N k)
      (div_nonneg (hβ0 k) (hNpos k).le) (φ k) (fun j => by
        simp only [hφ]
        congr 1
        ring) (B.N k) (B.N k + 1)
    refine h2.trans ?_
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith [hβ k]) (hNpos k).le
  have hmass' : ∀ k, ∑ j ∈ Ioc (B.N k - 1) (2 * B.N k), (j : ℝ) * (w k j - w k (j + 1)) = 1 := by
    intro k
    have := h4 k
    rw [← sum_parts (fun j => (j : ℝ)) (w k) (B.N k - 1) (2 * B.N k) (by omega)
      (by rw [show B.N k - 1 + 1 = B.N k by omega]; exact hwlow k _ le_rfl) (hwhigh k), ← hmass k]
    refine sum_congr rfl fun j hj => ?_
    rw [mem_Ioc] at hj
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    ring
  have hsm := smoothed_tendsto (sumPartial B.rseq ε) t hlim B.N B.strictMono_N.tendsto_atTop w
    (fun k => hwlow k _ le_rfl) hwhigh hmass' hvar
  -- the smoothed sums are nearly even integers
  set V : ℕ → ℝ := fun k =>
    ∑ j ∈ Ioc (B.N k - 1) (2 * B.N k), (sumPartial B.rseq ε j - sumPartial B.rseq ε (j - 1)) * w k j
    with hV
  have hpsum : ∀ n, sumPartial B.rseq ε n - sumPartial B.rseq ε (n - 1)
      = if n = 0 then 0 else partialSum B.rseq ε n := by
    intro n
    cases n with
    | zero => simp
    | succ n =>
      simp only [sumPartial, Nat.add_sub_cancel, Nat.succ_ne_zero, ite_false]
      rw [sum_Icc_succ_top (by omega)]
      ring
  have habel : ∀ (ψ : ℕ → ℝ) n, ∑ j ∈ Ioc 0 n, ε j * B.rseq j * ψ j
      = ∑ j ∈ Ioc 0 n, partialSum B.rseq ε j * (ψ j - ψ (j + 1))
        + partialSum B.rseq ε n * ψ (n + 1) := by
    intro ψ n
    induction n with
    | zero => simp [partialSum]
    | succ n ih =>
      have hs : partialSum B.rseq ε (n + 1)
          = partialSum B.rseq ε n + ε (n + 1) * B.rseq (n + 1) := by
        simp only [partialSum]
        rw [sum_Icc_succ_top (by omega)]
      rw [sum_Ioc_succ_top (Nat.zero_le _), sum_Ioc_succ_top (Nat.zero_le _), ih, hs]
      ring
  have hVnear : ∀ k, ∃ z : ℤ, |V k - 2 * (z : ℝ)| ≤ δ k := by
    intro k
    have := h4 k
    have hV1 : V k = ∑ j ∈ Ioc 0 (2 * B.N k), ε j * B.rseq j * φ k j := by
      rw [habel, φ_zero k _ le_rfl, mul_zero, add_zero,
        ← sum_Ioc_consecutive _ (Nat.zero_le (B.N k - 1)) (show B.N k - 1 ≤ 2 * B.N k by omega),
        sum_eq_zero (s := Ioc 0 (B.N k - 1)), zero_add]
      · refine sum_congr rfl fun j hj => ?_
        rw [mem_Ioc] at hj
        rw [hpsum, ite_eq_right (by omega)]
      · intro j hj
        rw [mem_Ioc] at hj
        have := hwlow k j (by omega)
        simp only [hw] at this
        rw [this, mul_zero]
    have hV2 : V k = partialSum B.rseq ε (B.N k)
        + ∑ i ∈ range (B.len k), ε (B.N k + 1 + i) * ((B.b k i : ℝ) * φ k (B.N k + 1 + i)) := by
      rw [hV1, ← sum_Ioc_consecutive _ (Nat.zero_le (B.N k)) (show B.N k ≤ 2 * B.N k by omega)]
      congr 1
      · refine sum_congr (by ext j; simp only [mem_Ioc, mem_Icc]; omega) fun j hj => ?_
        rw [mem_Icc] at hj
        rw [φ_one k j (by omega), mul_one]
      · have e1 : Ioc (B.N k) (2 * B.N k) = Ico (B.N k + 1) (B.N k + 1 + B.N k) := by
          ext j; simp only [mem_Ioc, mem_Ico]; omega
        rw [e1, sum_Ico_eq_sum_range,
          show B.N k + 1 + B.N k - (B.N k + 1) = B.N k by omega]
        have hsub : range (B.N k) ⊆ range (B.len k) := range_subset_range.mpr (B.le_len k)
        rw [← sum_subset hsub]
        · refine sum_congr rfl fun i hi => ?_
          have hi' : i < B.len k := lt_of_lt_of_le (mem_range.mp hi) (B.le_len k)
          rw [rseq, B.seq_block hi', mul_assoc]
        · intro i _ hi
          rw [mem_range, not_lt] at hi
          rw [φ_zero k _ (by omega), mul_zero, mul_zero]
    have hpar : ∃ z : ℤ, partialSum B.rseq ε (B.N k) = 2 * (z : ℝ) := by
      have h := even_signed_sum (Ioc 0 (B.N k)) ε hε (fun j => (B.seq j : ℤ))
        (by rw [← Nat.cast_sum]; exact (Int.even_coe_nat _).mpr (B.even_prefix heven k))
      obtain ⟨z, hz⟩ := h
      refine ⟨z, ?_⟩
      rw [← hz, partialSum]
      refine sum_congr (by ext j; simp only [mem_Ioc, mem_Icc]; omega) fun j _ => ?_
      simp [rseq]
    obtain ⟨z1, hz1⟩ := hpar
    obtain ⟨z2, hz2⟩ := even_signed_sum (range (B.len k)) (fun i => ε (B.N k + 1 + i))
      (fun i => hε _) (e k) (he k)
    refine ⟨z1 + z2, ?_⟩
    have hdiff : V k - 2 * ((z1 + z2 : ℤ) : ℝ) = ∑ i ∈ range (B.len k),
        ε (B.N k + 1 + i) * ((B.b k i : ℝ) * φ k (B.N k + 1 + i) - e k i) := by
      simp only [mul_sub, sum_sub_distrib]
      rw [hV2, hz1, hz2]
      push_cast
      ring
    rw [hdiff]
    refine (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_sum fun i _ => ?_) (herr k))
    have h1 : |ε (B.N k + 1 + i)| = 1 := by
      rcases hε (B.N k + 1 + i) with h | h <;> simp [h]
    rw [abs_mul, h1, one_mul]
    have h2 : φ k (B.N k + 1 + i) = clip (α k - β k * i / B.N k) := by
      simp only [hφ]
      congr 3
      push_cast
      ring
    rw [h2]
  choose z hz using hVnear
  have hlimV : Tendsto (fun k => 2 * (z k : ℝ)) atTop (𝓝 t) := by
    have h0 : Tendsto (fun k => V k - 2 * (z k : ℝ)) atTop (𝓝 0) :=
      squeeze_zero_norm (fun k => (Real.norm_eq_abs _).le.trans (hz k)) hδ
    have h1 := hsm.sub h0
    rw [sub_zero] at h1
    refine h1.congr fun k => ?_
    simp only [hV]
    ring
  have hclosed : IsClosed evenIntegers := by
    have : evenIntegers = (fun x : ℝ => 2 * x) '' Set.range (fun n : ℤ => (n : ℝ)) := by
      rw [← Set.range_comp]; rfl
    rw [this]
    exact (Homeomorph.mulLeft₀ (2 : ℝ) two_ne_zero).isClosedMap _
      Int.isClosedEmbedding_coe_real.isClosed_range
  exact hclosed.mem_of_tendsto hlimV (Eventually.of_forall fun k => ⟨z k, rfl⟩)

/-! ### Attainment of every even integer -/

/-- The partial sums of the alternating unit stretches: `1, 0, -1, 0, …`. -/
def chi (j : ℕ) : ℝ := if j % 4 = 1 then 1 else if j % 4 = 3 then -1 else 0

lemma chi_even {j : ℕ} (h : Even j) : chi j = 0 := by
  rw [Nat.even_iff] at h
  unfold chi
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

lemma chi_sum (u : ℕ) : ∑ j ∈ Ioc 0 u, chi j = if u % 4 = 1 ∨ u % 4 = 2 then 1 else 0 := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le _), ih]
    have h : u % 4 = 0 ∨ u % 4 = 1 ∨ u % 4 = 2 ∨ u % 4 = 3 := by omega
    rcases h with h | h | h | h <;> simp [chi, Nat.add_mod, h]

lemma abs_chi_Ioc {u v : ℕ} (h : u ≤ v) : |∑ j ∈ Ioc u v, chi j| ≤ 1 := by
  have := sum_Ioc_consecutive chi (Nat.zero_le u) h
  have h1 := chi_sum u
  have h2 := chi_sum v
  have h3 : ∑ j ∈ Ioc u v, chi j = ∑ j ∈ Ioc 0 v, chi j - ∑ j ∈ Ioc 0 u, chi j := by
    linarith
  rw [h3, h1, h2, abs_le]
  split_ifs <;> constructor <;> norm_num

/-- Signed partial sum inside block `k` after its first `m` entries. -/
def blockSum (B : Blocks) (η : ℕ → ℕ → ℝ) (k m : ℕ) : ℝ := ∑ i ∈ range m, η k i * (B.b k i : ℝ)

/-- **Attainment.**  Suppose that block `k` has a signing with total sum zero whose sums of partial
sums are bounded by `C k = o(N k)` at every point of the block.  Then every even integer is a
signed Cesàro limit of the glued sequence. -/
theorem attain (η : ℕ → ℕ → ℝ) (hη : ∀ k i, η k i = -1 ∨ η k i = 1)
    (htot : ∀ k, blockSum B η k (B.len k) = 0) (C : ℕ → ℝ)
    (hC : ∀ k L, L ≤ B.len k → |∑ m ∈ range L, blockSum B η k (m + 1)| ≤ C k)
    (hCN : Tendsto (fun k => C k / B.N k) atTop (𝓝 0)) (z : ℤ) :
    2 * (z : ℝ) ∈ cesaroAttainable B.rseq := by
  classical
  have h4 : ∀ k, 4 ≤ B.N k := B.four_le
  -- the partial sums of the signing
  set s : ℕ → ℝ := fun j =>
    if h : ∃ k, B.Mem k j then blockSum B η h.choose (j - B.N h.choose) else chi j with hs
  have s_mem : ∀ k j, B.Mem k j → s j = blockSum B η k (j - B.N k) := by
    intro k j h
    have he : ∃ k, B.Mem k j := ⟨k, h⟩
    have hc : he.choose = k := B.mem_unique he.choose_spec h
    simp only [hs, dite_eq_left he, hc]
  have s_unit : ∀ j, (∀ k, ¬ B.Mem k j) → s j = chi j := by
    intro j h
    have he : ¬ ∃ k, B.Mem k j := fun ⟨k, hk⟩ => h k hk
    simp only [hs, dite_eq_right he]
  have s_start : ∀ k, s (B.N k) = 0 := by
    intro k
    rw [s_unit _ fun l h => ?_, chi_even (B.N_even k)]
    unfold Mem at h
    rcases lt_trichotomy l k with hl | rfl | hl
    · have := B.end_le_of_lt hl; omega
    · omega
    · have := B.strictMono_N hl; omega
  have s_zero : s 0 = 0 := by
    rw [s_unit 0 fun l h => by unfold Mem at h; omega, chi_even Even.zero]
  -- the signing
  set ε : ℕ → ℝ := fun j =>
    if j = 0 then 1
    else if h : ∃ k, B.Mem k j then η h.choose (j - B.N h.choose - 1) else s j - s (j - 1) with hεd
  have ε_mem : ∀ k i, i < B.len k → ε (B.N k + 1 + i) = η k i := by
    intro k i hi
    have h : B.Mem k (B.N k + 1 + i) := by unfold Mem; omega
    have he : ∃ l, B.Mem l (B.N k + 1 + i) := ⟨k, h⟩
    have hc : he.choose = k := B.mem_unique he.choose_spec h
    simp only [hεd, ite_eq_right (show B.N k + 1 + i ≠ 0 by omega), dite_eq_left he, hc]
    congr 1
    omega
  have ε_unit : ∀ j, j ≠ 0 → (∀ k, ¬ B.Mem k j) → ε j = s j - s (j - 1) := by
    intro j hj h
    have he : ¬ ∃ k, B.Mem k j := fun ⟨k, hk⟩ => h k hk
    simp only [hεd, ite_eq_right hj, dite_eq_right he]
  have unit_val : ∀ j, j ≠ 0 → (∀ k, ¬ B.Mem k j) → ε j = chi j - chi (j - 1) ∧
      (j % 2 = 1 → ε j = chi j) ∧ (j % 2 = 0 → ε j = -chi (j - 1)) := by
    intro j hj h
    have hprev : s (j - 1) = chi (j - 1) := by
      by_cases hm : ∃ k, B.Mem k (j - 1)
      · obtain ⟨k, hk⟩ := hm
        have hk' := hk
        unfold Mem at hk'
        have hend : j - 1 = B.N k + B.len k := by
          by_contra hne
          exact h k (by unfold Mem; omega)
        rw [s_mem k _ hk, hend, Nat.add_sub_cancel_left, htot, chi_even]
        exact (B.N_even k).add (B.len_even k)
      · exact s_unit _ fun k hk => hm ⟨k, hk⟩
    have h1 : ε j = chi j - chi (j - 1) := by rw [ε_unit j hj h, s_unit j h, hprev]
    refine ⟨h1, fun ho => ?_, fun he => ?_⟩
    · rw [h1, chi_even (j := j - 1) (Nat.even_iff.mpr (by omega)), sub_zero]
    · rw [h1, chi_even (j := j) (Nat.even_iff.mpr he), zero_sub]
  have chi_odd : ∀ j, j % 2 = 1 → chi j = -1 ∨ chi j = 1 := by
    intro j hj
    have h : j % 4 = 1 ∨ j % 4 = 3 := by omega
    rcases h with h | h <;> simp [chi, h]
  have hsign : IsSign ε := by
    intro j
    by_cases hj : j = 0
    · right; simp [hεd, hj]
    by_cases hm : ∃ k, B.Mem k j
    · obtain ⟨k, hk⟩ := hm
      unfold Mem at hk
      obtain ⟨i, rfl⟩ : ∃ i, j = B.N k + 1 + i := ⟨j - B.N k - 1, by omega⟩
      rw [ε_mem k i (by omega)]
      exact hη k i
    have h : ∀ k, ¬ B.Mem k j := fun k hk => hm ⟨k, hk⟩
    obtain ⟨_, ho, he⟩ := unit_val j hj h
    rcases Nat.mod_two_eq_zero_or_one j with h2 | h2
    · rw [he h2]
      rcases chi_odd (j - 1) (by omega) with c | c <;> simp [c]
    · rw [ho h2]
      exact chi_odd j h2
  -- the signed terms are the increments of `s`
  have hinc : ∀ n, ε (n + 1) * B.rseq (n + 1) = s (n + 1) - s n := by
    intro n
    by_cases hm : ∃ k, B.Mem k (n + 1)
    · obtain ⟨k, hk⟩ := hm
      have hk' := hk
      unfold Mem at hk'
      obtain ⟨i, rfl⟩ : ∃ i, n = B.N k + i := ⟨n - B.N k, by omega⟩
      have hi : i < B.len k := by omega
      have h1 : s (B.N k + i) = blockSum B η k i := by
        rcases Nat.eq_zero_or_pos i with rfl | hpos
        · rw [Nat.add_zero, s_start]; simp [blockSum]
        · rw [s_mem k _ (by unfold Mem; omega), Nat.add_sub_cancel_left]
      rw [s_mem k _ hk, h1, show B.N k + i + 1 - B.N k = i + 1 by omega,
        show B.N k + i + 1 = B.N k + 1 + i by ring, ε_mem k i hi, rseq, B.seq_block hi]
      simp only [blockSum]
      rw [sum_range_succ]
      ring
    · have h : ∀ k, ¬ B.Mem k (n + 1) := fun k hk => hm ⟨k, hk⟩
      rw [ε_unit _ (by omega) h, rseq, B.seq_unit (by omega) h, Nat.add_sub_cancel]
      simp
  have hpartial : ∀ n, partialSum B.rseq ε n = s n := by
    intro n
    induction n with
    | zero => simp [partialSum, s_zero]
    | succ n ih =>
      simp only [partialSum] at ih ⊢
      rw [sum_Icc_succ_top (by omega), ih, hinc]
      ring
  have hF : ∀ n, sumPartial B.rseq ε n = ∑ j ∈ Ioc 0 n, s j := by
    intro n
    rw [sumPartial]
    refine sum_congr (by ext j; simp only [mem_Ioc, mem_Icc]; omega) fun j _ => hpartial j
  -- bound for the sum of partial sums
  have hcount : ∀ n, ∃ K, ∀ k, k < K ↔ B.N k < n := by
    intro n
    have hex : ∃ k, n ≤ B.N k := ⟨n, B.self_le_N n⟩
    refine ⟨Nat.find hex, fun k => ⟨fun h => not_le.mp (Nat.find_min hex h), fun h => ?_⟩⟩
    by_contra hk
    have := B.strictMono_N.monotone (not_lt.mp hk)
    have := Nat.find_spec hex
    omega
  choose K hK using hcount
  have hbound : ∀ n, |sumPartial B.rseq ε n| ≤ 1 + ∑ k ∈ range (K n), (C k + 1) := by
    intro n
    set blk : ℕ → Finset ℕ := fun k => Ioc (B.N k) (min n (B.N k + B.len k)) with hblk
    have hdisj : (range (K n) : Set ℕ).PairwiseDisjoint blk := by
      intro k _ l _ hkl
      refine disjoint_left.mpr fun j hj hj' => hkl ?_
      simp only [hblk, mem_Ioc, le_min_iff] at hj hj'
      exact B.mem_unique (j := j) ⟨hj.1, hj.2.2⟩ ⟨hj'.1, hj'.2.2⟩
    have hsub : (range (K n)).biUnion blk ⊆ Ioc 0 n := by
      intro j hj
      obtain ⟨k, _, hj⟩ := mem_biUnion.mp hj
      simp only [hblk, mem_Ioc, le_min_iff] at hj ⊢
      omega
    have hdecomp : ∑ j ∈ Ioc 0 n, (s j - chi j)
        = ∑ k ∈ range (K n), ∑ j ∈ blk k, (s j - chi j) := by
      rw [← sum_biUnion hdisj, sum_subset hsub]
      intro j hj hnot
      rw [s_unit, sub_self]
      intro k hk
      unfold Mem at hk
      rw [mem_Ioc] at hj
      refine hnot (mem_biUnion.mpr ⟨k, mem_range.mpr ((hK n k).mpr (by omega)), ?_⟩)
      simp only [hblk, mem_Ioc, le_min_iff]
      omega
    have hblock : ∀ k ∈ range (K n), |∑ j ∈ blk k, (s j - chi j)| ≤ C k + 1 := by
      intro k hk
      have hkn : B.N k < n := (hK n k).mp (mem_range.mp hk)
      have hle : B.N k ≤ min n (B.N k + B.len k) := le_min hkn.le (Nat.le_add_right _ _)
      rw [sum_sub_distrib]
      refine (abs_sub _ _).trans (add_le_add ?_ (abs_chi_Ioc hle))
      set L := min n (B.N k + B.len k) - B.N k with hL
      have hLlen : L ≤ B.len k := by omega
      have h1 : ∑ j ∈ blk k, s j = ∑ m ∈ range L, blockSum B η k (m + 1) := by
        have e1 : blk k = Ico (B.N k + 1) (B.N k + 1 + L) := by
          ext j; simp only [hblk, mem_Ioc, mem_Ico]; omega
        rw [e1, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
        refine sum_congr rfl fun m hm => ?_
        rw [mem_range] at hm
        rw [s_mem k _ (by unfold Mem; omega)]
        congr 1
        omega
      rw [h1]
      exact hC k L hLlen
    have hsplit : sumPartial B.rseq ε n
        = ∑ j ∈ Ioc 0 n, chi j + ∑ j ∈ Ioc 0 n, (s j - chi j) := by
      rw [hF, sum_sub_distrib]; ring
    rw [hsplit]
    refine (abs_add_le _ _).trans (add_le_add (abs_chi_Ioc (Nat.zero_le _)) ?_)
    rw [hdecomp]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum hblock)
  -- the Cesàro means of this signing tend to zero
  have hC0 : ∀ k, 0 ≤ C k := fun k => by
    have := hC k 0 (Nat.zero_le _)
    simpa using this
  have hsumN : ∀ m, ∑ k ∈ range (m + 1), (B.N k : ℝ) ≤ 2 * B.N m := by
    intro m
    induction m with
    | zero =>
      have : (0 : ℝ) ≤ B.N 0 := Nat.cast_nonneg _
      simp only [zero_add, sum_range_one]
      linarith
    | succ m ih =>
      have h : (4 : ℝ) * B.N m ≤ B.N (m + 1) := by exact_mod_cast B.growth m
      have : (0 : ℝ) ≤ B.N m := Nat.cast_nonneg _
      rw [sum_range_succ]
      linarith
  have hlim0 : Tendsto (cesaroMean B.rseq ε) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro e he
    have hsmall : ∀ᶠ k in atTop, C k + 1 ≤ e / 4 * B.N k := by
      have h1 : Tendsto (fun k => (B.N k : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp B.strictMono_N.tendsto_atTop
      filter_upwards [hCN.eventually (gt_mem_nhds (show (0 : ℝ) < e / 8 by positivity)),
        h1.eventually_ge_atTop (8 / e)] with k hk hk'
      have hpos : (0 : ℝ) < B.N k := by exact_mod_cast (show 0 < B.N k by have := h4 k; omega)
      rw [div_lt_iff₀ hpos] at hk
      rw [div_le_iff₀ he] at hk'
      nlinarith
    obtain ⟨k0, hk0⟩ := eventually_atTop.mp hsmall
    set c0 := 1 + ∑ k ∈ range k0, (C k + 1) with hc0
    have hc0pos : 0 ≤ c0 := by
      have : 0 ≤ ∑ k ∈ range k0, (C k + 1) := sum_nonneg fun k _ => by have := hC0 k; linarith
      linarith
    obtain ⟨n0, hn0⟩ := exists_nat_gt (c0 * 2 / e)
    refine ⟨n0 + 1, fun n hn => ?_⟩
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have htail : ∑ k ∈ range (K n), (C k + 1)
        ≤ ∑ k ∈ range k0, (C k + 1) + e / 2 * n := by
      have h1 : ∑ k ∈ range (K n), (C k + 1)
          ≤ ∑ k ∈ range k0, (C k + 1) + ∑ k ∈ range (K n), e / 4 * B.N k := by
        rw [← sum_filter_add_sum_filter_not (range (K n)) (fun k => k < k0)]
        refine add_le_add ?_ ?_
        · refine sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun k _ _ => by
            have := hC0 k; linarith
          exact mem_range.mpr (mem_filter.mp hk).2
        · refine (sum_le_sum fun k hk => ?_).trans
            (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun k _ _ => by positivity)
          exact hk0 k (not_lt.mp (mem_filter.mp hk).2)
      have h2 : ∑ k ∈ range (K n), e / 4 * (B.N k : ℝ) ≤ e / 2 * n := by
        rw [← mul_sum]
        rcases Nat.eq_zero_or_pos (K n) with h0 | h0
        · rw [h0, sum_range_zero, mul_zero]; positivity
        · obtain ⟨m, hm⟩ : ∃ m, K n = m + 1 := ⟨K n - 1, by omega⟩
          have hmn : (B.N m : ℝ) ≤ n := by exact_mod_cast ((hK n m).mp (by omega)).le
          rw [hm]
          have := mul_le_mul_of_nonneg_left ((hsumN m).trans
            (mul_le_mul_of_nonneg_left hmn (by norm_num : (0 : ℝ) ≤ 2)))
            (show 0 ≤ e / 4 by positivity)
          linarith
      linarith
    have hlt : c0 < e / 2 * n := by
      have h1 : c0 * 2 / e < n := hn0.trans (by exact_mod_cast (show n0 < n by omega))
      rw [div_lt_iff₀ he] at h1
      linarith
    rw [Real.dist_eq, sub_zero, cesaroMean, abs_div, abs_of_pos hnpos, div_lt_iff₀ hnpos]
    have := hbound n
    linarith
  -- change finitely many unit signs
  have hflip : ∀ (h : ℕ) (σ : ℝ), σ = -1 ∨ σ = 1 → ∃ T : Finset ℕ, T.card = h ∧
      ∀ j ∈ T, j ≠ 0 ∧ (∀ k, ¬ B.Mem k j) ∧ ε j = -σ := by
    intro h σ hσ
    have pick : ∀ k, ∃ j, B.N k + B.len k < j ∧ j ≤ B.N (k + 1) ∧ ε j = -σ := by
      intro k
      have h1 := B.end_add_four k
      set a := B.N k + B.len k with ha
      have haeven : a % 2 = 0 := Nat.even_iff.mp ((B.N_even k).add (B.len_even k))
      have hv : ∀ j, a < j → j ≤ B.N (k + 1) → j % 2 = 1 → ε j = chi j := by
        intro j hj1 hj2 hj3
        exact (unit_val j (by omega) (B.not_mem_of_between (by omega) hj2)).2.1 hj3
      have h13 : (chi (a + 1) = 1 ∧ chi (a + 3) = -1) ∨
          (chi (a + 1) = -1 ∧ chi (a + 3) = 1) := by
        have h : a % 4 = 0 ∨ a % 4 = 2 := by omega
        rcases h with h | h
        · left; simp [chi, Nat.add_mod, h]
        · right; simp [chi, Nat.add_mod, h]
      have v1 := hv (a + 1) (by omega) (by omega) (by omega)
      have v3 := hv (a + 3) (by omega) (by omega) (by omega)
      rcases h13 with ⟨c1, c3⟩ | ⟨c1, c3⟩ <;> rcases hσ with rfl | rfl
      · exact ⟨a + 1, by omega, by omega, by rw [v1, c1, neg_neg]⟩
      · exact ⟨a + 3, by omega, by omega, by rw [v3, c3]⟩
      · exact ⟨a + 3, by omega, by omega, by rw [v3, c3, neg_neg]⟩
      · exact ⟨a + 1, by omega, by omega, by rw [v1, c1]⟩
    choose j hj1 hj2 hj3 using pick
    have hmono : StrictMono j := strictMono_nat_of_lt_succ fun k => by
      have := hj2 k; have := hj1 (k + 1); omega
    refine ⟨(range h).image j, ?_, fun x hx => ?_⟩
    · rw [card_image_of_injective _ hmono.injective, card_range]
    · obtain ⟨k, _, rfl⟩ := mem_image.mp hx
      exact ⟨by have := hj1 k; omega, B.not_mem_of_between (hj1 k) (hj2 k), hj3 k⟩
  obtain ⟨σ, hσ, h, hz⟩ : ∃ σ : ℝ, (σ = -1 ∨ σ = 1) ∧ ∃ h : ℕ, (z : ℝ) = σ * h := by
    rcases Int.natAbs_eq z with h | h
    · exact ⟨1, Or.inr rfl, z.natAbs, by
        conv_lhs => rw [h]
        rw [Int.cast_natCast, one_mul]⟩
    · exact ⟨-1, Or.inl rfl, z.natAbs, by
        conv_lhs => rw [h]
        rw [Int.cast_neg, Int.cast_natCast, neg_one_mul]⟩
  obtain ⟨T, hTc, hT⟩ := hflip h σ hσ
  set ε' : ℕ → ℝ := fun j => if j ∈ T then σ else ε j with hε'
  refine ⟨ε', fun j => ?_, ?_⟩
  · simp only [hε']
    split_ifs
    · exact hσ
    · exact hsign j
  set M := T.sup id with hM
  have hTM : ∀ n, M ≤ n → T ⊆ Icc 1 n := by
    intro n hn j hj
    have h1 : j ≤ M := le_sup (f := id) hj
    have h2 := (hT j hj).1
    rw [mem_Icc]
    omega
  have hchange : ∀ n, M ≤ n → partialSum B.rseq ε' n = partialSum B.rseq ε n + 2 * z := by
    intro n hn
    have h1 : ∀ j ∈ Icc 1 n, ε' j * B.rseq j
        = ε j * B.rseq j + if j ∈ T then 2 * σ else 0 := by
      intro j _
      simp only [hε']
      split_ifs with hj
      · obtain ⟨h0, hu, hv⟩ := hT j hj
        rw [rseq, B.seq_unit h0 hu, hv]
        push_cast
        ring
      · ring
    simp only [partialSum]
    rw [sum_congr rfl h1, sum_add_distrib, sum_ite_mem,
      inter_eq_right.mpr (hTM n hn), sum_const, hTc, nsmul_eq_mul, hz]
    ring
  set c := sumPartial B.rseq ε' M - sumPartial B.rseq ε M - 2 * z * M with hc
  have hmean : ∀ n, M ≤ n → sumPartial B.rseq ε' n = sumPartial B.rseq ε n + 2 * z * n + c := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => rw [hc]; ring
    | succ n hn ih =>
      have e1 : ∀ δ : ℕ → ℝ, sumPartial B.rseq δ (n + 1)
          = sumPartial B.rseq δ n + partialSum B.rseq δ (n + 1) := fun δ => by
        simp only [sumPartial]
        rw [sum_Icc_succ_top (by omega)]
      rw [e1, e1, ih, hchange (n + 1) (by omega)]
      push_cast
      ring
  have hfinal : Tendsto (fun n : ℕ => cesaroMean B.rseq ε n + 2 * z + c / n) atTop
      (𝓝 (0 + 2 * z + 0)) :=
    (hlim0.add_const _).add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  rw [zero_add, add_zero] at hfinal
  refine hfinal.congr' ?_
  filter_upwards [eventually_ge_atTop (max M 1)] with n hn
  have hnpos : (n : ℝ) ≠ 0 := by
    exact_mod_cast (show n ≠ 0 by have := le_max_right M 1; omega)
  simp only [cesaroMean]
  rw [hmean n ((le_max_left _ _).trans hn)]
  field_simp

end Blocks
/-! ### The support of a glued sequence -/

/-- `a` is an `L(δ, {n_i})` series: `a` vanishes off the range of the strictly increasing sequence
of positive indices `n`, and is at least `δ > 0` on it. -/
def IsLSeries (δ : ℝ) (a : ℕ → ℝ) (n : ℕ → ℕ) : Prop :=
  0 < δ ∧ StrictMono n ∧ (∀ i, 0 < n i) ∧
    (∀ j, 0 ≤ a j) ∧ (∀ i, δ ≤ a (n i)) ∧
    ∀ j, j ∉ Set.range n → a j = 0

namespace Blocks

variable (B : Blocks)

lemma seq_start (k : ℕ) : B.seq (B.N k) = 1 := by
  have := B.four_le k
  refine B.seq_unit (by omega) fun l h => ?_
  unfold Mem at h
  rcases lt_trichotomy l k with hl | rfl | hl
  · have := B.end_le_of_lt hl; omega
  · omega
  · have := B.strictMono_N hl; omega

lemma infinite_support : {j | B.seq j ≠ 0}.Infinite :=
  Set.infinite_of_forall_exists_gt fun a =>
    ⟨B.N (a + 1), by simp [B.seq_start], by have := B.self_le_N (a + 1); omega⟩

/-- The positions of the nonzero terms, in increasing order. -/
lemma exists_support : ∃ n : ℕ → ℕ, IsLSeries 1 B.rseq n ∧ Tendsto n atTop atTop ∧
    (∀ i, B.seq (n i) ≠ 0) ∧ ∀ i m, n i < m → B.seq m ≠ 0 → n (i + 1) ≤ m := by
  classical
  have hinf : {j | B.seq j ≠ 0}.Infinite := B.infinite_support
  have hmono := Nat.nth_strictMono hinf
  have hmem : ∀ i, B.seq (Nat.nth (fun j => B.seq j ≠ 0) i) ≠ 0 :=
    fun i => Nat.nth_mem_of_infinite hinf i
  have hrange := Nat.range_nth_of_infinite hinf
  refine ⟨Nat.nth (fun j => B.seq j ≠ 0), ⟨one_pos, hmono, fun i => ?_, fun j => ?_,
    fun i => ?_, fun j hj => ?_⟩, hmono.tendsto_atTop, hmem, fun i m him hm => ?_⟩
  · exact Nat.pos_of_ne_zero fun h => hmem i (by rw [h, B.seq_zero])
  · exact Nat.cast_nonneg _
  · simp only [rseq]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (hmem i)
  · rw [hrange] at hj
    simp only [Set.mem_ofPred_eq, not_not] at hj
    simp [rseq, hj]
  · have : m ∈ Set.range (Nat.nth (fun j => B.seq j ≠ 0)) := by rw [hrange]; exact hm
    obtain ⟨l, rfl⟩ := this
    exact hmono.monotone (hmono.lt_iff_lt.mp him)

end Blocks
end ErdosHananiSignedCesaro
