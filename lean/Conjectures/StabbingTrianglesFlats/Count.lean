import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Counting in tournaments with blocks

This is the combinatorial part of Section 5 of `results/stabbing-triangles-flats/PROOF.md`.
The number `B i j` stands for the determinant of the projected points `i` and `j`, `V` for the
set of remaining indices and `bl` for the block of an index. `card_cyclic_le` bounds the number
of triples with cyclic signs, and `exists_shallow` finds a halfplane with few points.
-/

namespace StabbingTrianglesFlats

open Finset

/-- The sign pattern of Proposition 3: the determinants are antisymmetric, nonzero for
different indices of `V`, and their signs depend only on the blocks. -/
structure SignPattern (B : ℕ → ℕ → ℝ) (V : Finset ℕ) (bl : ℕ → ℕ) : Prop where
  anti : ∀ i j, B j i = -B i j
  mono : Monotone bl
  ne : ∀ i ∈ V, ∀ j ∈ V, i < j → B i j ≠ 0
  sign : ∀ i ∈ V, ∀ j ∈ V, i < j → ∀ i' ∈ V, ∀ j' ∈ V, i' < j' → bl i = bl i' → bl j = bl j' →
    (0 < B i j ↔ 0 < B i' j')

/-- The three determinants of a triple have the same sign. -/
def Cyc (B : ℕ → ℕ → ℝ) (u v w : ℕ) : Prop :=
  (0 < B u v ∧ 0 < B v w ∧ 0 < B w u) ∨ (B u v < 0 ∧ B v w < 0 ∧ B w u < 0)

namespace SignPattern

variable {B : ℕ → ℕ → ℝ} {V : Finset ℕ} {bl : ℕ → ℕ}

lemma ne' (h : SignPattern B V bl) {i j : ℕ} (hi : i ∈ V) (hj : j ∈ V) (hij : i ≠ j) :
    B i j ≠ 0 := by
  rcases lt_or_gt_of_ne hij with h' | h'
  · exact h.ne i hi j hj h'
  · rw [h.anti]; exact neg_ne_zero.2 (h.ne j hj i hi h')

lemma neg (h : SignPattern B V bl) : SignPattern (fun i j => -B i j) V bl where
  anti i j := by rw [h.anti i j]
  mono := h.mono
  ne i hi j hj hij := neg_ne_zero.2 (h.ne i hi j hj hij)
  sign i hi j hj hij i' hi' j' hj' hij' h1 h2 := by
    have e := h.sign i hi j hj hij i' hi' j' hj' hij' h1 h2
    have n1 := h.ne i hi j hj hij
    have n2 := h.ne i' hi' j' hj' hij'
    rw [neg_pos, neg_pos, ← not_le, ← not_le, not_iff_not, n1.symm.le_iff_lt, n2.symm.le_iff_lt]
    exact e

/-- Two indices of one block see an index of another block with the same sign. -/
lemma same_block (h : SignPattern B V bl) {u v w : ℕ} (hu : u ∈ V) (hv : v ∈ V) (hw : w ∈ V)
    (huv : bl u = bl v) (hw' : bl w ≠ bl u) : 0 < B u w ↔ 0 < B v w := by
  rcases lt_or_gt_of_ne hw' with h' | h'
  · have h1 : w < u := lt_of_not_ge fun hh => absurd (h.mono hh) (not_le.2 h')
    have h2 : w < v := lt_of_not_ge fun hh => absurd (h.mono hh) (not_le.2 (huv ▸ h'))
    have e := h.neg.sign w hw u hu h1 w hw v hv h2 rfl huv
    rwa [← h.anti, ← h.anti] at e
  · have h1 : u < w := lt_of_not_ge fun hh => absurd (h.mono hh) (not_le.2 h')
    have h2 : v < w := lt_of_not_ge fun hh => absurd (h.mono hh) (not_le.2 (huv ▸ h'))
    exact h.sign u hu w hw h1 v hv w hw h2 huv rfl

/-- The vertices of a cyclic triple lie in three different blocks. -/
lemma cyc_blocks (h : SignPattern B V bl) {u v w : ℕ} (hu : u ∈ V) (hv : v ∈ V) (hw : w ∈ V)
    (huv : u ≠ v) (hvw : v ≠ w) (hc : Cyc B u v w) :
    bl u ≠ bl v ∧ bl v ≠ bl w ∧ bl w ≠ bl u := by
  have two : ∀ {u v w : ℕ}, u ∈ V → v ∈ V → w ∈ V → Cyc B u v w → bl u = bl v →
      bl w = bl u := by
    intro u v w hu hv hw hc e
    by_contra hne
    have h1 := h.same_block hu hv hw e hne
    have h2 := h.anti u w
    rcases hc with ⟨-, c1, c2⟩ | ⟨-, c1, c2⟩
    · have := h1.2 c1; linarith
    · have := h1.1 (by linarith); linarith
  have three : ¬ (bl u = bl v ∧ bl v = bl w) := by
    rintro ⟨e1, e2⟩
    have up : ∀ x ∈ V, ∀ y ∈ V, x < y → bl x = bl u → bl y = bl u → ∀ x' ∈ V, ∀ y' ∈ V,
        y' < x' → bl x' = bl u → bl y' = bl u → ¬ (0 < B x y ↔ 0 < B x' y') := by
      intro x hx y hy hxy bx by' x' hx' y' hy' hxy' bx' by'' hiff
      have s := h.sign x hx y hy hxy y' hy' x' hx' hxy' (bx.trans by''.symm)
        (by'.trans bx'.symm)
      have a := h.anti x' y'
      have n := h.ne y' hy' x' hx' hxy'
      rcases lt_or_gt_of_ne n with n | n
      · have := s.1 (hiff.2 (by linarith)); linarith
      · have := hiff.1 (s.2 n); linarith
    have i1 : 0 < B u v ↔ 0 < B v w := by
      rcases hc with c | c
      · exact iff_of_true c.1 c.2.1
      · exact iff_of_false (not_lt.2 c.1.le) (not_lt.2 c.2.1.le)
    have i2 : 0 < B v w ↔ 0 < B w u := by
      rcases hc with c | c
      · exact iff_of_true c.2.1 c.2.2
      · exact iff_of_false (not_lt.2 c.2.1.le) (not_lt.2 c.2.2.le)
    have bv := e1.symm
    have bw := (e1.trans e2).symm
    rcases lt_or_gt_of_ne huv with a | a <;> rcases lt_or_gt_of_ne hvw with b | b
    · exact up v hv w hw b bv bw w hw u hu (a.trans b) bw rfl i2
    · exact up u hu v hv a rfl bv v hv w hw b bv bw i1
    · exact up v hv w hw b bv bw u hu v hv a rfl bv i1.symm
    · exact up w hw u hu (b.trans a) bw rfl v hv w hw b bv bw i2.symm
  have rot : ∀ {u v w : ℕ}, Cyc B u v w → Cyc B v w u := by
    unfold Cyc; tauto
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
  · have := two hu hv hw hc e
    exact three ⟨e, e.symm.trans this.symm⟩
  · have := two hv hw hu (rot hc) e
    exact three ⟨this, e⟩
  · have := two hw hu hv (rot (rot hc)) e
    exact three ⟨(this.trans e).symm, this⟩

/-- The signs between different blocks, and zero within a block. -/
noncomputable def eps (B : ℕ → ℕ → ℝ) (bl : ℕ → ℕ) (u v : ℕ) : ℝ :=
  if bl u = bl v then 0 else if 0 < B u v then 1 else -1

lemma eps_anti (h : SignPattern B V bl) {u v : ℕ} (hu : u ∈ V) (hv : v ∈ V) :
    eps B bl v u = -eps B bl u v := by
  unfold eps
  by_cases e : bl u = bl v
  · simp [e]
  · have hne := h.ne' hu hv fun e' => e (by rw [e'])
    have ha := h.anti u v
    rw [ite_eq_right_iff.2 fun e' => absurd e'.symm e, ite_eq_right_iff.2 fun e' => absurd e' e]
    rcases lt_or_gt_of_ne hne with h' | h'
    · have h1 : 0 < B v u := by linarith
      simp [h1, h'.not_gt]
    · have h1 : ¬ 0 < B v u := by linarith
      simp [h1, h']

open Classical in
/-- The pointwise inequality behind the count. -/
lemma pointwise (h : SignPattern B V bl) {u v w : ℕ} (hu : u ∈ V) (hv : v ∈ V) (hw : w ∈ V) :
    (if u ≠ v ∧ v ≠ w ∧ w ≠ u ∧ Cyc B u v w then (4 : ℝ) else 0) ≤
      1 - (if bl u = bl v ∧ bl v = bl w then 1 else 0) + eps B bl u v * eps B bl v w +
        eps B bl v w * eps B bl w u + eps B bl w u * eps B bl u v := by
  have val : ∀ x y, bl x ≠ bl y → eps B bl x y = 1 ∨ eps B bl x y = -1 := by
    intro x y e
    unfold eps
    rw [ite_eq_right_iff.2 fun e' => absurd e' e]
    split_ifs <;> simp
  have zero : ∀ x y, bl x = bl y → eps B bl x y = 0 := fun x y e => by simp [eps, e]
  have two : ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V, bl x = bl y → bl z ≠ bl x →
      eps B bl y z * eps B bl z x = -1 := by
    intro x hx y hy z hz e hne
    have e1 : eps B bl y z = eps B bl x z := by
      have := h.same_block hx hy hz e hne
      simp only [eps, e, this]
    rw [h.eps_anti hx hz, e1]
    rcases val x z hne.symm with h' | h' <;> rw [h'] <;> norm_num
  split_ifs with h1 h2 h2
  · exact absurd h2.1 (h.cyc_blocks hu hv hw h1.1 h1.2.1 h1.2.2.2).1
  · obtain ⟨b1, b2, b3⟩ := h.cyc_blocks hu hv hw h1.1 h1.2.1 h1.2.2.2
    rcases h1.2.2.2 with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩
    · simp only [eps, b1, b2, b3, c1, c2, c3, ite_true, ite_false]; norm_num
    · simp only [eps, b1, b2, b3, c1.not_gt, c2.not_gt, c3.not_gt, ite_false]; norm_num
  · rw [zero u v h2.1, zero v w h2.2]; norm_num
  · by_cases b1 : bl u = bl v
    · have := two u hu v hv w hw b1 fun e => h2 ⟨b1, (e.trans b1).symm⟩
      rw [zero u v b1, this]; norm_num
    by_cases b2 : bl v = bl w
    · have := two v hv w hw u hu b2 b1
      rw [zero v w b2, this]; norm_num
    by_cases b3 : bl w = bl u
    · have := two w hw u hu v hv b3 fun e => b2 e
      rw [zero w u b3, this]; norm_num
    rcases val u v b1 with e1 | e1 <;> rcases val v w b2 with e2 | e2 <;>
      rcases val w u b3 with e3 | e3 <;> rw [e1, e2, e3] <;> norm_num

open Classical in
/-- **The count of cyclic triples.** Among `m` indices in at most `M` blocks, at most
`(m³ / 4) (1 - 1 / M²)` ordered triples are cyclic. -/
lemma card_cyclic_ordered (h : SignPattern B V bl) {M : ℕ}
    (hbl : ∀ v ∈ V, bl v < M) :
    4 * (((V ×ˢ V ×ˢ V).filter fun t => t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 ∧
      Cyc B t.1 t.2.1 t.2.2).card : ℝ) ≤ (V.card : ℝ) ^ 3 * (1 - 1 / (M : ℝ) ^ 2) := by
  set E := eps B bl
  have h1 : 4 * (((V ×ˢ V ×ˢ V).filter fun t => t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 ∧
      Cyc B t.1 t.2.1 t.2.2).card : ℝ) = ∑ u ∈ V, ∑ v ∈ V, ∑ w ∈ V,
        (if u ≠ v ∧ v ≠ w ∧ w ≠ u ∧ Cyc B u v w then (4 : ℝ) else 0) := by
    rw [card_filter]
    push_cast
    rw [mul_sum, sum_product]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_product]
    exact sum_congr rfl fun v _ => sum_congr rfl fun w _ => by simp only [mul_ite, mul_one,
      mul_zero]
  have hneg : ∑ v ∈ V, (∑ u ∈ V, E u v) * (∑ w ∈ V, E v w) ≤ 0 := by
    refine sum_nonpos fun v hv => ?_
    have : ∑ u ∈ V, E u v = -∑ w ∈ V, E v w := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun u hu => h.eps_anti hv hu
    rw [this]
    nlinarith [sq_nonneg (∑ w ∈ V, E v w)]
  have s1 : ∑ u ∈ V, ∑ v ∈ V, ∑ w ∈ V, E u v * E v w =
      ∑ v ∈ V, (∑ u ∈ V, E u v) * (∑ w ∈ V, E v w) := by
    rw [sum_comm]
    exact sum_congr rfl fun v _ => by rw [sum_mul_sum]
  have s2 : ∑ u ∈ V, ∑ v ∈ V, ∑ w ∈ V, E v w * E w u =
      ∑ v ∈ V, (∑ u ∈ V, E u v) * (∑ w ∈ V, E v w) := by
    rw [← s1]
    calc _ = ∑ v ∈ V, ∑ u ∈ V, ∑ w ∈ V, E v w * E w u := sum_comm
      _ = _ := sum_congr rfl fun v _ => sum_comm
  have s3 : ∑ u ∈ V, ∑ v ∈ V, ∑ w ∈ V, E w u * E u v =
      ∑ v ∈ V, (∑ u ∈ V, E u v) * (∑ w ∈ V, E v w) := by
    refine sum_congr rfl fun u _ => ?_
    rw [sum_comm, sum_mul_sum]
  have s4 : ((V.card : ℝ)) ^ 3 / (M : ℝ) ^ 2 ≤
      ∑ u ∈ V, ∑ v ∈ V, ∑ w ∈ V, (if bl u = bl v ∧ bl v = bl w then (1 : ℝ) else 0) := by
    have e : ∑ u ∈ V, ∑ v ∈ V, ∑ w ∈ V, (if bl u = bl v ∧ bl v = bl w then (1 : ℝ) else 0) =
        ∑ I ∈ range M, (((V.filter fun u => bl u = I).card : ℝ)) ^ 3 := by
      have e1 : ∀ I, (((V.filter fun u => bl u = I).card : ℝ)) ^ 3 =
          ∑ u ∈ V, ∑ v ∈ V, ∑ w ∈ V, (if bl u = I then (1 : ℝ) else 0) *
            (if bl v = I then 1 else 0) * (if bl w = I then 1 else 0) := by
        intro I
        have : ((V.filter fun u => bl u = I).card : ℝ) =
            ∑ u ∈ V, if bl u = I then (1 : ℝ) else 0 := by simp
        rw [this, pow_three, sum_mul]
        refine sum_congr rfl fun u _ => ?_
        rw [sum_mul_sum, mul_sum]
        refine sum_congr rfl fun v _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun w _ => by ring
      simp_rw [e1]
      refine Eq.symm (sum_comm.trans ?_)
      refine sum_congr rfl fun u hu => ?_
      rw [sum_comm]
      refine sum_congr rfl fun v _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun w _ => ?_
      rw [sum_eq_single (bl u)]
      · by_cases a : bl u = bl v
        · by_cases b : bl v = bl w
          · simp [a, b]
          · simp [a, b, Ne.symm b]
        · simp [a, Ne.symm a]
      · intro I _ hI
        simp [hI.symm]
      · intro h'
        exact absurd (mem_range.2 (hbl u hu)) h'
    have e2 : ∑ I ∈ range M, ((V.filter fun u => bl u = I).card : ℝ) = V.card := by
      have := card_eq_sum_card_fiberwise (f := bl) (s := V) (t := range M)
        fun v hv => by simpa using hbl v hv
      rw [this]; push_cast; rfl
    rw [e, ← e2]
    have := pow_sum_div_card_le_sum_pow (s := range M)
      (f := fun I => ((V.filter fun u => bl u = I).card : ℝ)) (fun _ _ => by positivity) 2
    simpa using this
  have hall : ∑ u ∈ V, ∑ v ∈ V, ∑ w ∈ V, (1 : ℝ) = (V.card : ℝ) ^ 3 := by
    simp; ring
  rw [h1]
  refine (sum_le_sum fun u hu => sum_le_sum fun v hv => sum_le_sum fun w hw =>
    h.pointwise hu hv hw).trans ?_
  simp only [sum_add_distrib, sum_sub_distrib]
  rw [hall]
  have s1' := s1.trans_le hneg
  have s2' := s2.trans_le hneg
  have s3' := s3.trans_le hneg
  have : (V.card : ℝ) ^ 3 * (1 - 1 / (M : ℝ) ^ 2) =
    (V.card : ℝ) ^ 3 - (V.card : ℝ) ^ 3 / (M : ℝ) ^ 2 := by ring
  rw [this]
  linarith

/-- The same count for sets of three indices. -/
lemma card_cyclic_le (h : SignPattern B V bl) {M : ℕ}
    (hbl : ∀ v ∈ V, bl v < M) (𝒯 : Finset (Finset ℕ)) (h𝒯 : ∀ T ∈ 𝒯, T ⊆ V ∧ T.card = 3)
    (hcyc : ∀ u v w, u ≠ v → v ≠ w → w ≠ u → {u, v, w} ∈ 𝒯 → Cyc B u v w) :
    (𝒯.card : ℝ) ≤ (V.card : ℝ) ^ 3 / 24 * (1 - 1 / (M : ℝ) ^ 2) := by
  classical
  have h1 := h.card_cyclic_ordered hbl
  set P := (V ×ˢ V ×ˢ V).filter fun t => t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 ∧
      Cyc B t.1 t.2.1 t.2.2
  have h2 : 6 * 𝒯.card ≤ P.card := by
    let P' := P.filter fun t => ({t.1, t.2.1, t.2.2} : Finset ℕ) ∈ 𝒯
    have hP' : 6 * 𝒯.card ≤ P'.card := by
      rw [card_eq_sum_card_fiberwise (f := fun t => ({t.1, t.2.1, t.2.2} : Finset ℕ)) (s := P')
        (t := 𝒯) fun t ht => (mem_filter.1 ht).2, mul_comm, ← smul_eq_mul]
      refine card_nsmul_le_sum _ _ _ fun T hT => ?_
      obtain ⟨hTV, hT3⟩ := h𝒯 T hT
      obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.1 hT3
      have hx : x ∈ V := hTV (by simp)
      have hy : y ∈ V := hTV (by simp)
      have hz : z ∈ V := hTV (by simp)
      have hsub : ({(x, y, z), (x, z, y), (y, x, z), (y, z, x), (z, x, y), (z, y, x)} :
          Finset (ℕ × ℕ × ℕ)) ⊆
          P'.filter fun t => ({t.1, t.2.1, t.2.2} : Finset ℕ) = {x, y, z} := by
        have mem : ∀ u v w, u ∈ V → v ∈ V → w ∈ V → u ≠ v → v ≠ w → w ≠ u →
            ({u, v, w} : Finset ℕ) = {x, y, z} →
            (u, v, w) ∈ P'.filter fun t => ({t.1, t.2.1, t.2.2} : Finset ℕ) = {x, y, z} := by
          intro u v w hu hv hw a b c e
          have hT' : ({u, v, w} : Finset ℕ) ∈ 𝒯 := e ▸ hT
          simp only [P', P, mem_filter, mem_product]
          exact ⟨⟨⟨⟨hu, hv, hw⟩, a, b, c, hcyc u v w a b c hT'⟩, hT'⟩, e⟩
        intro t ht
        simp only [mem_insert, mem_singleton] at ht
        rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> refine mem _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        all_goals first
          | assumption
          | rfl
          | (apply Ne.symm; assumption)
          | (ext k; simp only [mem_insert, mem_singleton]; tauto)
      refine le_trans (le_of_eq ?_) (card_le_card hsub)
      have hyx := hxy.symm
      have hzx := hxz.symm
      have hzy := hyz.symm
      simp [card_insert_of_notMem, *]
    exact hP'.trans (card_le_card (filter_subset _ _))
  have h3 : 6 * (𝒯.card : ℝ) ≤ P.card := by exact_mod_cast h2
  linarith

/-! ## A halfplane with few points -/

/-- An index of a block that sees the rest of its block on the negative side. -/
lemma exists_extreme (h : SignPattern B V bl) {I : Finset ℕ} (hIV : I ⊆ V) (hI : I.Nonempty)
    (hbI : ∀ i ∈ I, ∀ j ∈ I, bl i = bl j) : ∃ u ∈ I, ∀ i ∈ I, i ≠ u → B u i < 0 := by
  have h0 := I.min'_mem hI
  have h1 := I.max'_mem hI
  by_cases hs : ∃ i ∈ I, i ≠ I.min' hI ∧ 0 < B (I.min' hI) i
  · obtain ⟨i, hi, hne, hpos⟩ := hs
    refine ⟨_, h1, fun k hk hk' => ?_⟩
    have a1 : I.min' hI < i := lt_of_le_of_ne (I.min'_le i hi) hne.symm
    have a2 : k < I.max' hI := lt_of_le_of_ne (I.le_max' k hk) hk'
    have := (h.sign _ (hIV h0) i (hIV hi) a1 k (hIV hk) _ (hIV h1) a2 (hbI _ h0 _ hk)
      (hbI _ hi _ h1)).1 hpos
    rw [h.anti k]; linarith
  · push Not at hs
    refine ⟨_, h0, fun k hk hk' => lt_of_le_of_ne (hs k hk hk') ?_⟩
    exact h.ne' (hIV h0) (hIV hk) hk'.symm

open Classical in
/-- Some index `u` and one of the two sides of the line through `u` and the origin contain few
indices. -/
lemma exists_shallow (h : SignPattern B V bl) {M : ℕ} (hM : 0 < M) (hbl : ∀ v ∈ V, bl v < M)
    (hV : V.Nonempty) : ∃ u ∈ V, ∃ s : ℝ, s ≠ 0 ∧
      ((V.filter fun v => 0 ≤ s * B u v).card : ℝ) ≤ V.card / 2 * (1 - 1 / M) + 1 := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hV' : (0 : ℝ) < V.card := by exact_mod_cast hV.card_pos
  obtain ⟨b, -, hb⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to (M := ℝ) (s := V)
    (t := range M) (f := bl) (b := V.card / M) (fun v hv => by simpa using hbl v hv)
    ⟨0, by simpa using hM⟩ (by simp; field_simp; exact le_rfl)
  set I := V.filter fun v => bl v = b
  set W := V.filter fun v => ¬ bl v = b
  have hIW : (I.card : ℝ) + W.card = V.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := V) fun v => bl v = b
  have hI : I.Nonempty := by
    rw [← card_pos]
    have : (0 : ℝ) < I.card := lt_of_lt_of_le (by positivity) hb
    exact_mod_cast this
  have hIV : I ⊆ V := filter_subset _ _
  have hbI : ∀ i ∈ I, ∀ j ∈ I, bl i = bl j := fun i hi j hj =>
    (mem_filter.1 hi).2.trans (mem_filter.1 hj).2.symm
  obtain ⟨i, hi⟩ := hI
  have half : ∀ B' : ℕ → ℕ → ℝ, SignPattern B' V bl → ∃ u ∈ V,
      ((V.filter fun v => 0 ≤ B' u v).card : ℝ) ≤ (W.filter fun v => 0 < B' i v).card + 1 := by
    intro B' h'
    obtain ⟨u, hu, hneg⟩ := h'.exists_extreme hIV ⟨i, hi⟩ hbI
    refine ⟨u, hIV hu, ?_⟩
    have hsub : (V.filter fun v => 0 ≤ B' u v) ⊆ insert u (W.filter fun v => 0 < B' i v) := by
      intro v hv
      rw [mem_filter] at hv
      rw [mem_insert]
      by_cases hvu : v = u
      · exact Or.inl hvu
      · right
        have hvI : v ∉ I := fun hvI => absurd hv.2 (not_le.2 (hneg v hvI hvu))
        have hvb : ¬ bl v = b := fun e => hvI (mem_filter.2 ⟨hv.1, e⟩)
        have hpos : 0 < B' u v := lt_of_le_of_ne hv.2 (h'.ne' (hIV hu) hv.1 (Ne.symm hvu)).symm
        refine mem_filter.2 ⟨mem_filter.2 ⟨hv.1, hvb⟩, ?_⟩
        exact (h'.same_block (hIV hu) (hIV hi) hv.1 (hbI u hu i hi)
          fun e => hvb (e.trans (mem_filter.1 hu).2)).1 hpos
    exact_mod_cast (card_le_card hsub).trans (card_insert_le _ _)
  have hsum : ((W.filter fun v => 0 < B i v).card : ℝ) + (W.filter fun v => 0 < -B i v).card ≤
      W.card := by
    rw [← Nat.cast_add, ← card_union_of_disjoint]
    · exact_mod_cast card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
    · rw [disjoint_filter]; intro v _ h1 h2; linarith
  have hW : (W.card : ℝ) ≤ V.card * (1 - 1 / M) := by
    have : (V.card : ℝ) * (1 - 1 / M) = V.card - V.card / M := by ring
    rw [this]; linarith
  rcases le_total ((W.filter fun v => 0 < B i v).card : ℝ)
    (W.filter fun v => 0 < -B i v).card with hle | hle
  · obtain ⟨u, hu, hcard⟩ := half B h
    refine ⟨u, hu, 1, one_ne_zero, ?_⟩
    simp only [one_mul]
    linarith
  · obtain ⟨u, hu, hcard⟩ := half _ h.neg
    refine ⟨u, hu, -1, by norm_num, ?_⟩
    simp only [neg_mul, one_mul]
    linarith

end SignPattern

/-- Few sets of three indices meet a small set of indices. -/
lemma card_touching_le (n : ℕ) (X : Finset ℕ) (𝒯 : Finset (Finset ℕ))
    (h𝒯 : ∀ T ∈ 𝒯, T ⊆ range n ∧ T.card = 3 ∧ ∃ x ∈ X, x ∈ T) :
    (𝒯.card : ℝ) ≤ X.card * ((n : ℝ) ^ 2 / 2) := by
  classical
  have hsub : 𝒯 ⊆ X.biUnion fun x => 𝒯.filter fun T => x ∈ T := by
    intro T hT
    obtain ⟨-, -, x, hx, hxT⟩ := h𝒯 T hT
    exact mem_biUnion.2 ⟨x, hx, mem_filter.2 ⟨hT, hxT⟩⟩
  have h1 : ∀ x ∈ X, (𝒯.filter fun T => x ∈ T).card ≤ n.choose 2 := by
    intro x _
    rw [← card_range n, ← card_powersetCard 2 (range n)]
    refine card_le_card_of_injOn (fun T => T.erase x) ?_ ?_
    · intro T hT
      simp only [mem_coe, mem_filter] at hT
      obtain ⟨a, b, -⟩ := h𝒯 T hT.1
      simp only [mem_coe, mem_powersetCard]
      exact ⟨(erase_subset _ _).trans a, by rw [card_erase_of_mem hT.2, b]⟩
    · intro T hT T' hT' e
      simp only [mem_coe, mem_filter] at hT hT'
      simp only at e
      rw [← insert_erase hT.2, e, insert_erase hT'.2]
  have h2 : 𝒯.card ≤ X.card * n.choose 2 :=
    (card_le_card hsub).trans (card_biUnion_le_card_mul _ _ _ h1)
  have h3 : ((n.choose 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
    rw [Nat.cast_choose_two]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  calc (𝒯.card : ℝ) ≤ X.card * (n.choose 2 : ℕ) := by exact_mod_cast h2
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)

end StabbingTrianglesFlats
