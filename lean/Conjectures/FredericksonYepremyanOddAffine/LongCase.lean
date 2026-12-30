import Conjectures.FredericksonYepremyanOddAffine.Kernel
import Conjectures.FredericksonYepremyanOddAffine.Multipartite

/-!
# Odd circuits from minimal length at least three

Section 5 of `results/frederickson-yepremyan-odd-affine/PROOF.md`: Proposition 5.1
(`proposition_5_1`). The hypergraph of the written proof is encoded by the labels `lab`: edge `j` uses
the vertex `(i, lab i j)` of part `i` of a complete `l`-partite copy. Vertices of the copy outside the
hypergraph get coefficient zero.
-/

namespace FredericksonYepremyanOddAffine

open Finset
open scoped Classical

/-! ### The hypergraph and its alternating vertex sums -/

/-- The label in part `i` of edge `j` (parts and edges are numbered from `0`), for `r` edges and
excess `d`. Parts `0` and `1` carry the path, part `2` the overlap of edges `0` and `2`, and the
further parts the overlaps of edges `0` and `1`; when `d = l - 2` one more overlap is added in part
`1` (`r = 4`) or in part `2` (`r ≥ 5`). -/
def lab (r l d : ℕ) (i j : ℕ) : ℕ :=
  if i = 0 then j / 2
  else if i = 1 then (if r = 4 ∧ d = l - 2 ∧ j = 3 then 0 else (j + 1) / 2)
  else if i = 2 then (if j = 2 then 0 else if 5 ≤ r ∧ d = l - 2 ∧ j = 4 then 3 else j)
  else if i < 3 + min d (l - 3) ∧ j = 1 then 0 else j

theorem lab_le {r l d i j : ℕ} : lab r l d i j ≤ j := by
  unfold lab
  split_ifs <;> omega

section altsum

variable {F : Type*} [Field F]

/-- The alternating sum of the edges through the vertex with label `a` in part `i`. -/
def altSum (F : Type*) [Field F] (r l d i a : ℕ) : F :=
  ∑ j ∈ range r, if lab r l d i j = a then (-1 : F) ^ j else 0

/-- The number of labels below `k` with nonzero alternating sum. -/
noncomputable def nz (F : Type*) [Field F] (r l d k i : ℕ) : ℕ :=
  ((range k).filter fun a => altSum F r l d i a ≠ 0).card

theorem sum_half (r a : ℕ) : ∑ j ∈ range r, (if j / 2 = a then (-1 : F) ^ j else 0) =
    if 2 * a + 1 = r then 1 else 0 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ, ih]
    rcases Nat.even_or_odd' r with ⟨m, rfl | rfl⟩
    · rw [Even.neg_one_pow (even_two_mul m)]
      split_ifs <;> first | omega | simp
    · rw [Odd.neg_one_pow (odd_two_mul_add_one m)]
      split_ifs <;> first | omega | simp

theorem sum_half_succ (r a : ℕ) (hr : 1 ≤ r) :
    ∑ j ∈ range r, (if (j + 1) / 2 = a then (-1 : F) ^ j else 0) =
      if a = 0 then 1 else if 2 * a = r then -1 else 0 := by
  induction r, hr using Nat.le_induction with
  | base =>
    simp only [range_one, sum_singleton, pow_zero]
    split_ifs <;> first | omega | simp
  | succ r hr ih =>
    rw [sum_range_succ, ih]
    rcases Nat.even_or_odd' r with ⟨m, rfl | rfl⟩
    · rw [Even.neg_one_pow (even_two_mul m)]
      split_ifs <;> first | omega | simp
    · rw [Odd.neg_one_pow (odd_two_mul_add_one m)]
      split_ifs <;> first | omega | simp

theorem altSum_zero (r l d a : ℕ) : altSum F r l d 0 a = if 2 * a + 1 = r then 1 else 0 := by
  rw [← sum_half (F := F)]
  simp [altSum, lab]

theorem altSum_one {r l d a : ℕ} (hr : 1 ≤ r) (h : ¬ (r = 4 ∧ d = l - 2)) :
    altSum F r l d 1 a = if a = 0 then 1 else if 2 * a = r then -1 else 0 := by
  rw [← sum_half_succ (F := F) r a hr]
  refine sum_congr rfl fun j _ => ?_
  have : ¬ (r = 4 ∧ d = l - 2 ∧ j = 3) := fun h' => h ⟨h'.1, h'.2.1⟩
  simp [lab, this]

theorem altSum_one_special {r l d a : ℕ} (hr : r = 4) (hd : d = l - 2) :
    altSum F r l d 1 a = 0 := by
  subst hr
  rcases a with _ | _ | a <;> norm_num [altSum, lab, hd, sum_range_succ]

theorem nz_zero_one {r l d k : ℕ} (hr : 3 ≤ r) (hrk : r ≤ k) (h : ¬ (r = 4 ∧ d = l - 2)) :
    nz F r l d k 0 + nz F r l d k 1 = 2 := by
  have h0 : ((range k).filter fun a => altSum F r l d 0 a ≠ 0) =
      if r % 2 = 1 then {r / 2} else ∅ := by
    ext a
    simp only [mem_filter, mem_range, altSum_zero]
    split_ifs <;> simp <;> omega
  have h1 : ((range k).filter fun a => altSum F r l d 1 a ≠ 0) =
      if r % 2 = 1 then {0} else {0, r / 2} := by
    ext a
    simp only [mem_filter, mem_range, altSum_one (F := F) (by omega : 1 ≤ r) h]
    split_ifs <;> simp <;> omega
  unfold nz
  rw [h0, h1]
  split_ifs
  · simp
  · rw [card_empty, card_pair (by omega)]

theorem nz_zero_one_special {r l d k : ℕ} (hr : r = 4) (hd : d = l - 2) :
    nz F r l d k 0 + nz F r l d k 1 = 0 := by
  unfold nz
  rw [filter_eq_empty_iff.2 fun a _ => ?_, filter_eq_empty_iff.2 fun a _ => ?_]
  · simp
  · rw [altSum_one_special hr hd]; simp
  · rw [altSum_zero, ite_eq_right (by omega)]; simp

/-- The alternating sum at `a` when only the edges `b₁, b₂` are relabelled. -/
theorem altSum_merge {r l d i a b₁ b₂ a₁ a₂ : ℕ} (hb : b₁ ≠ b₂) (hb₁ : b₁ < r)
    (hlab : ∀ j < r, lab r l d i j = if j = b₁ then a₁ else if j = b₂ then a₂ else j) :
    altSum F r l d i a = (if a < r ∧ a ≠ b₁ ∧ a ≠ b₂ then (-1 : F) ^ a else 0) +
      (if a₁ = a then (-1 : F) ^ b₁ else 0) + (if b₂ < r ∧ a₂ = a then (-1 : F) ^ b₂ else 0) := by
  have h : ∀ j ∈ range r, (if lab r l d i j = a then (-1 : F) ^ j else 0) =
      (if j = a then (if j ≠ b₁ ∧ j ≠ b₂ then (-1 : F) ^ j else 0) else 0) +
      (if j = b₁ then (if a₁ = a then (-1 : F) ^ j else 0) else 0) +
      (if j = b₂ then (if a₂ = a then (-1 : F) ^ j else 0) else 0) := by
    intro j hj
    rw [hlab j (mem_range.1 hj)]
    by_cases h1 : j = b₁
    · subst h1; simp [hb]
    · by_cases h2 : j = b₂
      · subst h2; simp [h1]
      · simp [h1, h2]
  unfold altSum
  rw [sum_congr rfl h, sum_add_distrib, sum_add_distrib, sum_ite_eq', sum_ite_eq', sum_ite_eq']
  simp only [mem_range, hb₁, ite_true]
  by_cases h1 : a < r <;> by_cases h2 : b₂ < r <;> simp [h1, h2]

theorem nz_two {r l d k : ℕ} (h2 : (2 : F) ≠ 0) (hr : 3 ≤ r) (hrk : r ≤ k)
    (h : ¬ (5 ≤ r ∧ d = l - 2)) : nz F r l d k 2 + 1 = r := by
  have hs : ((range k).filter fun a => altSum F r l d 2 a ≠ 0) = (range r).erase 2 := by
    ext a
    rw [mem_filter, mem_erase, mem_range, mem_range,
      altSum_merge (b₁ := 2) (b₂ := r) (a₁ := 0) (a₂ := 0) (by omega) (by omega)
        (fun j hj => by
          have h' : ¬ (5 ≤ r ∧ d = l - 2 ∧ j = 4) := fun h' => h ⟨h'.1, h'.2.1⟩
          simp [lab, h', hj.ne])]
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp [h2, one_add_one_eq_two, show 0 < r by omega, show 0 < k by omega,
        show ¬ 0 = r by omega]
    · have : ¬ (0 = a) := by omega
      simp [this]
      omega
  unfold nz
  rw [hs, card_erase_of_mem (mem_range.2 (by omega)), card_range]
  omega

theorem nz_two_special {r l d k : ℕ} (h2 : (2 : F) ≠ 0) (hr : 5 ≤ r) (hrk : r ≤ k)
    (hd : d = l - 2) : nz F r l d k 2 + 3 = r := by
  have hs : ((range k).filter fun a => altSum F r l d 2 a ≠ 0) = range r \ {2, 3, 4} := by
    ext a
    rw [mem_filter, mem_sdiff, mem_range, mem_range,
      altSum_merge (b₁ := 2) (b₂ := 4) (a₁ := 0) (a₂ := 3) (by omega) (by omega)
        (fun j hj => by simp [lab, hr, hd])]
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp [h2, one_add_one_eq_two, show 0 < r by omega, show 0 < k by omega]
    · have h0 : ¬ (0 = a) := by omega
      by_cases h3 : a = 3
      · subst h3
        norm_num [show 3 < r by omega, show 4 < r by omega]
      · have h3' : ¬ (3 = a) := fun h => h3 h.symm
        simp [h0, h3, h3']
        omega
  unfold nz
  rw [hs, card_sdiff_of_subset (by intro x hx; simp at hx; rw [mem_range]; omega), card_range]
  simp
  omega

theorem nz_rest {r l d k i : ℕ} (hr : 3 ≤ r) (hrk : r ≤ k) :
    nz F r l d k (i + 3) + (if i < min d (l - 3) then 2 else 0) = r := by
  by_cases hi : i < min d (l - 3)
  · have hs : ((range k).filter fun a => altSum F r l d (i + 3) a ≠ 0) = range r \ {0, 1} := by
      ext a
      rw [mem_filter, mem_sdiff, mem_range, mem_range,
        altSum_merge (b₁ := 1) (b₂ := r) (a₁ := 0) (a₂ := 0) (by omega) (by omega)
          (fun j hj => by
            have h' : i + 3 < 3 + min d (l - 3) := by omega
            have h1 : i + 3 ≠ 1 := by omega
            have h2 : i + 3 ≠ 2 := by omega
            simp only [lab, h', h1, h2, hj.ne]
            simp)]
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · simp [show 0 < r by omega, show ¬ 0 = r by omega]
      · have h0 : ¬ (0 = a) := by omega
        simp [h0]
        omega
    unfold nz
    rw [hs, card_sdiff_of_subset (by intro x hx; simp at hx; rw [mem_range]; omega), card_range]
    simp [hi]
    omega
  · have hs : ((range k).filter fun a => altSum F r l d (i + 3) a ≠ 0) = range r := by
      ext a
      have : altSum F r l d (i + 3) a = if a < r then (-1 : F) ^ a else 0 := by
        unfold altSum
        rw [sum_congr rfl (g := fun j => if j = a then (-1 : F) ^ j else 0), sum_ite_eq']
        · simp
        · intro j _
          have h' : ¬ (i + 3 < 3 + min d (l - 3)) := by omega
          have h1 : i + 3 ≠ 1 := by omega
          have h2 : i + 3 ≠ 2 := by omega
          simp only [lab, h', h1, h2]
          simp
      rw [mem_filter, mem_range, mem_range, this]
      simp
      omega
    unfold nz
    rw [hs, card_range]
    simp [hi]

/-- The count of surviving vertices of the hypergraph: with the `r l` new entries they are
`2 k + 1`. -/
theorem sum_nz {r l d k : ℕ} (h2 : (2 : F) ≠ 0) (hl : 3 ≤ l) (hr : 3 ≤ r) (hrk : r ≤ k)
    (hd : d ≤ l - 2) (hd4 : d = l - 2 → 4 ≤ r) (hrd : r * (l - 1) = k + d) :
    ∑ i ∈ range l, nz F r l d k i + r * l = 2 * k + 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 3 := ⟨l - 3, by omega⟩
  have h01 : ∑ i ∈ range (m + 3), nz F r (m + 3) d k i =
      ∑ i ∈ range m, nz F r (m + 3) d k (i + 3) + nz F r (m + 3) d k 2 +
        (nz F r (m + 3) d k 0 + nz F r (m + 3) d k 1) := by
    rw [sum_range_succ', sum_range_succ', sum_range_succ']
    ring
  have hrest : ∑ i ∈ range m, nz F r (m + 3) d k (i + 3) + 2 * min d m = r * m := by
    have h1 : ∑ i ∈ range m, (nz F r (m + 3) d k (i + 3) + if i < min d m then 2 else 0) =
        ∑ i ∈ range m, r := sum_congr rfl fun i _ => nz_rest (l := m + 3) hr hrk
    have h3 : (range m).filter (fun i => i < min d m) = range (min d m) := by
      ext i; simp
    rw [sum_add_distrib, ← sum_filter, h3, sum_const, sum_const, card_range, card_range,
      smul_eq_mul, smul_eq_mul] at h1
    rw [mul_comm r m, ← h1, mul_comm 2]
  have hrd' : r * m + 2 * r = k + d := by
    rw [← hrd, show m + 3 - 1 = m + 2 by omega]; ring
  have hrl : r * (m + 3) = r * m + 3 * r := by ring
  rw [h01, hrl]
  generalize r * m = x at *
  by_cases hs : d = m + 3 - 2
  · have h4 := hd4 hs
    rcases Nat.lt_or_ge r 5 with h5 | h5
    · have hr4 : r = 4 := by omega
      have e1 := nz_zero_one_special (F := F) (k := k) hr4 hs
      have e2 := nz_two (F := F) (l := m + 3) (d := d) h2 hr hrk (by omega)
      omega
    · have e1 := nz_zero_one (F := F) (l := m + 3) (d := d) hr hrk (by omega)
      have e2 := nz_two_special (F := F) h2 h5 hrk hs
      omega
  · have e1 := nz_zero_one (F := F) (l := m + 3) (d := d) hr hrk (by omega)
    have e2 := nz_two (F := F) (l := m + 3) (d := d) h2 hr hrk (by omega)
    omega

/-- The path vertices force alternating coefficients. -/
theorem alternating {r l d k : ℕ} (hrk : r ≤ k) (hr : 3 ≤ r) (hl : 2 ≤ l) (c : ℕ → F)
    (hc : ∀ i < l, ∀ a < k, altSum F r l d i a = 0 →
      ∑ j ∈ range r, (if lab r l d i j = a then c j else 0) = 0) :
    ∀ j < r, c j = (-1) ^ j * c 0 := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have ihj := ih (by omega)
    have hsum : c j + c (j + 1) = 0 := by
      rcases Nat.even_or_odd' j with ⟨m, rfl | rfl⟩
      · have h1 := hc 0 (by omega) m (by omega) (by
          rw [altSum_zero, ite_eq_right (by omega)])
        rw [sum_eq_add (2 * m) (2 * m + 1) (by omega)] at h1
        · simpa [lab, show (2 * m + 1) / 2 = m by omega] using h1
        · intro j' _ hj'
          have : ¬ (j' / 2 = m) := by omega
          simp [lab, this]
        · intro h; exact absurd (mem_range.2 (by omega)) h
        · intro h; exact absurd (mem_range.2 (by omega)) h
      · have hl1 : ∀ j', lab r l d 1 j' = m + 1 ↔ j' = 2 * m + 1 ∨ j' = 2 * m + 1 + 1 := by
          intro j'
          simp only [lab, one_ne_zero, ite_false, ite_true]
          split_ifs <;> first | omega | (simp; omega)
        have h1 := hc 1 (by omega) (m + 1) (by omega) (by
          by_cases hs : r = 4 ∧ d = l - 2
          · exact altSum_one_special hs.1 hs.2
          · rw [altSum_one (by omega) hs, ite_eq_right (by omega), ite_eq_right (by omega)])
        rw [sum_eq_add (2 * m + 1) (2 * m + 1 + 1) (by omega)] at h1
        · rwa [ite_eq_left ((hl1 _).2 (Or.inl rfl)), ite_eq_left ((hl1 _).2 (Or.inr rfl))] at h1
        · intro j' _ hj'
          rw [ite_eq_right]
          rw [hl1]; tauto
        · intro h; exact absurd (mem_range.2 (by omega)) h
        · intro h; exact absurd (mem_range.2 (by omega)) h
    rw [pow_succ]
    linear_combination hsum - ihj

end altsum

theorem two_ne_zero_of_odd {F : Type*} [Field F] [Fintype F] (hq : Odd (Fintype.card F)) :
    (2 : F) ≠ 0 := by
  intro h2
  have h1 : (Fintype.card F : F) = 0 := by simp
  obtain ⟨m, hm⟩ := hq
  rw [hm] at h1
  push_cast at h1
  rw [h2, zero_mul, zero_add] at h1
  exact one_ne_zero h1

variable {F : Type*} [Field F]
variable {V : Type*} [AddCommGroup V] [Module F V]

/-- **Proposition 5.1.** Let `q = |F|` be odd, `k ≥ 6`, `s = ⌊k / 2⌋`, `D = 2 k ^ 2`,
`δ = q ^ (-(s + D + 1))` and `3 ≤ l ≤ s`. If the set `Rh` of `(δ, lam)`-robust vectors has weight at
least `β |B| ^ l` and `|B| > q ^ (l k) / c_{l,k}(β)`, then `B` contains a `(2 k + 1)`-circuit. -/
theorem proposition_5_1 [Fintype F] [Fintype V] (hq : Odd (Fintype.card F)) {k : ℕ} (hk : 6 ≤ k)
    {l : ℕ} (hl : 3 ≤ l) (hls : l ≤ k / 2) {lam : Fin l → F} (hlam : ∀ i, lam i ≠ 0) {δ : ℝ}
    (hδ : δ = ((Fintype.card F : ℝ) ^ (k / 2 + 2 * k ^ 2 + 1))⁻¹) {B Rh : Finset V}
    (hrob : ∀ z ∈ Rh, Robust δ lam B z) {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hw : β * (B.card : ℝ) ^ l ≤ weight lam B Rh)
    (hB : (Fintype.card F : ℝ) ^ (l * k) / cConst l k β < B.card) :
    HasCircuit F B (2 * k + 1) := by
  have h2 := two_ne_zero_of_odd hq
  -- the parameters `r` and `d`
  obtain ⟨r, d, hrd, hdl⟩ : ∃ r d, r * (l - 1) = k + d ∧ d ≤ l - 2 := by
    have hpos : 0 < l - 1 := by omega
    have h1 := Nat.div_add_mod (k + (l - 2)) (l - 1)
    have h3 := Nat.mod_lt (k + (l - 2)) hpos
    refine ⟨(k + (l - 2)) / (l - 1), (l - 2) - (k + (l - 2)) % (l - 1), ?_, by omega⟩
    rw [mul_comm]
    omega
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 3 := ⟨l - 3, by omega⟩
  have hrd' : r * (m + 2) = k + d := by rw [← hrd]; rfl
  have hr3 : 3 ≤ r := by
    by_contra h
    have : r * (m + 2) ≤ 2 * (m + 2) := Nat.mul_le_mul_right _ (by omega)
    omega
  have hd4 : d = m + 3 - 2 → 4 ≤ r := by
    intro h
    by_contra h'
    have : r * (m + 2) ≤ 3 * (m + 2) := Nat.mul_le_mul_right _ (by omega)
    omega
  have hrk : r ≤ k := by
    by_contra h
    have : (k + 1) * (m + 2) ≤ r * (m + 2) := Nat.mul_le_mul_right _ (by omega)
    have h3 : (k + 1) * (m + 2) = k * m + 2 * k + m + 2 := by ring
    have h4 : 0 ≤ k * m := Nat.zero_le _
    omega
  -- the independent copy
  obtain ⟨U, hU, hUind⟩ := lemma_4_1_independent (F := F) (by omega : 1 ≤ m + 3) (by omega : 1 ≤ k) B
    hβ hβ1 (solSet lam B Rh) (fun x hx => (mem_solSet.1 hx).1) hw hB
  obtain ⟨hUB, hUE⟩ := mem_copies.1 hU
  let u : Fin (m + 3) × Fin k → V := fun p => U p.1 p.2
  have hu0 : ∀ α : Fin (m + 3) × Fin k → F, ∑ t, α t • u t = 0 → α = 0 := fun α h =>
    funext (Fintype.linearIndependent_iff.1 hUind α h)
  let e : Fin r → Fin (m + 3) → Fin k := fun j i =>
    ⟨lab r (m + 3) d i j, lt_of_le_of_lt lab_le (by omega)⟩
  let θ : Fin r → Fin (m + 3) × Fin k → F := fun j p => if e j p.1 = p.2 then lam p.1 else 0
  have hz : ∀ j, ∑ t, θ j t • u t = ∑ i, lam i • U i (e j i) := by
    intro j
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    simp [θ, u, ite_smul]
  have hz0 : ∀ j, ∑ t, θ j t • u t ≠ 0 := by
    intro j h
    have h1 := congrFun (hu0 _ h) (0, e j 0)
    simp only [θ, ite_true, Pi.zero_apply] at h1
    exact hlam 0 h1
  have hzR : ∀ j, Robust δ lam B (∑ t, θ j t • u t) := by
    intro j
    rw [hz]
    exact hrob _ (mem_solSet.1 (hUE (e j))).2
  have hq1 : (1 : ℝ) ≤ Fintype.card F := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card F)
  have hδ' : δ ≤ ((Fintype.card F : ℝ) ^ (m + 3 + 2 * k ^ 2 + 1))⁻¹ := by
    rw [hδ]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hq1 (by omega))
  have hdim : Module.finrank F (Submodule.span F (Set.range u)) + (r - 1) * (m + 3) ≤ 2 * k ^ 2 := by
    have h1 := finrank_range_le_card (R := F) u
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h1
    have h3 : (m + 3) * k ≤ k * k := Nat.mul_le_mul_right _ (by omega)
    have h4 : (r - 1) * (m + 3) ≤ k * k := Nat.mul_le_mul (by omega) (by omega)
    have h5 : 2 * k ^ 2 = k * k + k * k := by ring
    change Module.finrank F (Submodule.span F (Set.range u)) ≤ _ at h1
    omega
  obtain ⟨Y, hYB, hY⟩ := remark_4_3 (by omega : 2 ≤ m + 3) hlam hδ' u θ hzR hdim
  -- the alternating relation
  let cs : Fin r → F := fun j => (-1) ^ (j : ℕ)
  let Rs := assemble lam θ 0 cs
  have hinl : ∀ (c : ℕ → F) (i : Fin (m + 3)) (a : Fin k),
      assemble lam θ 0 (fun j => c j) (Sum.inl (i, a)) =
        - lam i * ∑ j ∈ range r, if lab r (m + 3) d i j = a then c j else 0 := by
    intro c i a
    rw [assemble_inl, ← Fin.sum_univ_eq_sum_range (fun j => if lab r (m + 3) d i j = a then c j else 0),
      mul_sum, Pi.zero_apply, zero_sub, ← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    simp only [θ, e, Fin.ext_iff]
    split_ifs <;> ring
  have hRsl : ∀ i a, Rs (Sum.inl (i, a)) = - lam i * altSum F r (m + 3) d i a := fun i a =>
    hinl (fun j => (-1) ^ j) i a
  have hRsr : ∀ j i, Rs (Sum.inr (j, i)) = (-1) ^ (j : ℕ) * lam i := fun j i =>
    assemble_inr _ _ _ _ _ _
  have hRs0 : Rs ≠ 0 := by
    intro h
    have := congrFun h (Sum.inr (⟨0, by omega⟩, 0))
    rw [hRsr] at this
    simp [hlam] at this
  have hRsrel : ∑ x, Rs x • combined u Y x = 0 := by
    rw [sum_assemble hY]
    simp
  have hinj : Function.Injective u := hUind.injective
  have hcirc := isCircuit_of_relation (lemma_4_2_a (by omega) hlam hinj hz0 hY) hRs0 hRsrel (by
    intro R hR hR0
    obtain ⟨⟨α, c⟩, ⟨hα, hRc, -⟩, -⟩ := lemma_4_2_b (by omega) hlam hY R hR
    obtain rfl : α = 0 := hu0 α hα
    let c' : ℕ → F := fun j => if h : j < r then c ⟨j, h⟩ else 0
    have hcc : c = fun j : Fin r => c' j := by funext j; simp [c']
    have halt := alternating (F := F) (l := m + 3) (d := d) hrk hr3 (by omega) c' (by
      intro i hi a ha h0
      have h1 := hR0 (Sum.inl (⟨i, hi⟩, ⟨a, ha⟩)) (by rw [hRsl, h0, mul_zero])
      have h3 : R = assemble lam θ 0 fun j : Fin r => c' j := by rw [← hcc]; exact hRc
      rw [h3, hinl] at h1
      exact (mul_eq_zero.1 h1).resolve_left (neg_ne_zero.2 (hlam _)))
    refine ⟨c' 0, ?_⟩
    funext x
    have h3 : R = assemble lam θ 0 c := hRc
    have h4 : c = c' 0 • cs := by
      rw [hcc]
      funext j
      rw [halt j j.2]
      simp [cs, mul_comm]
    rw [h3, h4]
    rcases x with t | ⟨j, i⟩
    · simp only [Rs, Pi.smul_apply, assemble_inl, smul_eq_mul, Pi.zero_apply, zero_sub, mul_neg,
        mul_sum, mul_assoc]
    · simp only [Rs, Pi.smul_apply, assemble_inr, smul_eq_mul, mul_assoc])
  refine ⟨_, ?_, hcirc.2.trans ?_, hcirc.1⟩
  · intro v hv
    obtain ⟨x, -, rfl⟩ := mem_image.1 hv
    rcases x with t | ⟨j, i⟩
    · exact hUB _ _
    · exact hYB _ _
  · rw [← sum_nz (F := F) h2 hl hr3 hrk hdl hd4 hrd, card_filter, Fintype.sum_sum_type,
      Fintype.sum_prod_type, Fintype.sum_prod_type]
    congr 1
    · rw [← Fin.sum_univ_eq_sum_range (fun i => nz F r (m + 3) d k i)]
      refine sum_congr rfl fun i _ => ?_
      unfold nz
      rw [card_filter, ← Fin.sum_univ_eq_sum_range
        (fun a => if altSum F r (m + 3) d i a ≠ 0 then 1 else 0)]
      refine sum_congr rfl fun a _ => ?_
      simp [hRsl, hlam]
    · simp [hRsr, hlam]

end FredericksonYepremyanOddAffine
