import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.GroupTheory.Index
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The Turán density of a graph with a growing common stem

Formalization of the construction in `results/turan-augmented-pentagon/PROOF.md`.
-/

namespace TuranAugmentedPentagon

open Finset

/-! ## Ranks in a finite linearly ordered set -/

section Rank
variable {α : Type*} [LinearOrder α]

/-- The number of elements of `F` below `v` (the 0-indexed position of `v` in `F`). -/
def rk (F : Finset α) (v : α) : ℕ := (F.filter (· < v)).card

lemma rk_lt_card {F : Finset α} {v : α} (hv : v ∈ F) : rk F v < F.card := by
  unfold rk
  apply card_lt_card
  refine ⟨filter_subset _ _, fun h => ?_⟩
  have := h hv
  simp at this

lemma rk_lt_rk {F : Finset α} {v w : α} (hv : v ∈ F) (hvw : v < w) : rk F v < rk F w := by
  unfold rk
  apply card_lt_card
  refine ⟨fun z hz => ?_, fun h => ?_⟩
  · simp only [mem_filter] at hz ⊢; exact ⟨hz.1, hz.2.trans hvw⟩
  · have := h (mem_filter.2 ⟨hv, hvw⟩); simp at this

lemma rk_injOn (F : Finset α) {v w : α} (hv : v ∈ F) (hw : w ∈ F) (h : rk F v = rk F w) :
    v = w := by
  rcases lt_trichotomy v w with hlt | heq | hgt
  · exact absurd h (rk_lt_rk hv hlt).ne
  · exact heq
  · exact absurd h (rk_lt_rk hw hgt).ne'

lemma rk_surj (F : Finset α) {m : ℕ} (hm : m < F.card) : ∃ v ∈ F, rk F v = m := by
  have hmaps : ∀ v (hv : v ∈ F), rk F v ∈ range F.card := fun v hv => mem_range.2 (rk_lt_card hv)
  obtain ⟨v, hv, h⟩ := surj_on_of_inj_on_of_card_le (fun v _ => rk F v) hmaps
    (fun a b ha hb h => rk_injOn F ha hb h) (by simp) m (mem_range.2 hm)
  exact ⟨v, hv, h.symm⟩

lemma card_filter_rk_eq_one (F : Finset α) {m : ℕ} (hm : m < F.card) :
    (F.filter (fun v => rk F v = m)).card = 1 := by
  obtain ⟨v, hv, hvm⟩ := rk_surj F hm
  rw [card_eq_one]
  refine ⟨v, ?_⟩
  ext z
  simp only [mem_filter, mem_singleton]
  constructor
  · rintro ⟨hz, hzm⟩; exact rk_injOn F hz hv (hzm.trans hvm.symm)
  · rintro rfl; exact ⟨hv, hvm⟩

lemma rk_succ_of_consec {F : Finset α} {u w : α} (hu : u ∈ F) (huw : u < w)
    (hc : ∀ z ∈ F, ¬ (u < z ∧ z < w)) : rk F w = rk F u + 1 := by
  unfold rk
  have : F.filter (· < w) = insert u (F.filter (· < u)) := by
    ext z; simp only [mem_filter, mem_insert]
    constructor
    · rintro ⟨hz, hzw⟩
      rcases lt_trichotomy z u with h | h | h
      · exact Or.inr ⟨hz, h⟩
      · exact Or.inl h
      · exact absurd ⟨h, hzw⟩ (hc z hz)
    · rintro (rfl | ⟨hz, hzu⟩)
      · exact ⟨hu, huw⟩
      · exact ⟨hz, hzu.trans huw⟩
  rw [this, card_insert_of_notMem (by simp)]

/-! ## Section 2 of the proof: the ordered-set lemma -/

/-- Telescoping along a chain of consecutive elements. -/
theorem chain (F : Finset α) (B : ℕ → α → ZMod 2)
    (hB : ∀ u ∈ F, ∀ w ∈ F, u < w → (∀ z ∈ F, ¬ (u < z ∧ z < w)) →
      B (rk F u + 1) u + B (rk F u + 1) w = 1) :
    ∀ k : ℕ, ∀ u ∈ F, ∀ w ∈ F, u < w → (F.filter (fun z => u < z ∧ z < w)).card = k →
      B (rk F u + 1) u + B (rk F w) w +
        ∑ z ∈ F.filter (fun z => u < z ∧ z < w), (1 + B (rk F z) z + B (rk F z + 1) z) = 1 := by
  intro k
  induction k with
  | zero =>
    intro u hu w hw huw hk
    rw [card_eq_zero] at hk
    have hc : ∀ z ∈ F, ¬ (u < z ∧ z < w) := by
      intro z hz h
      have : z ∈ F.filter (fun z => u < z ∧ z < w) := mem_filter.2 ⟨hz, h⟩
      rw [hk] at this; simp at this
    rw [hk, sum_empty, add_zero, rk_succ_of_consec hu huw hc]
    exact hB u hu w hw huw hc
  | succ k ih =>
    intro u hu w hw huw hk
    set J := F.filter (fun z => u < z ∧ z < w) with hJ
    have hJne : J.Nonempty := by rw [← card_pos, hk]; omega
    set z0 := J.max' hJne
    have hz0J : z0 ∈ J := max'_mem J hJne
    have hz0F : z0 ∈ F := (mem_filter.1 hz0J).1
    have huz0 : u < z0 := (mem_filter.1 hz0J).2.1
    have hz0w : z0 < w := (mem_filter.1 hz0J).2.2
    have hc : ∀ z ∈ F, ¬ (z0 < z ∧ z < w) := by
      rintro z hz ⟨h1, h2⟩
      have : z ∈ J := mem_filter.2 ⟨hz, huz0.trans h1, h2⟩
      exact absurd (le_max' J z this) (not_le.2 h1)
    have hJ' : F.filter (fun z => u < z ∧ z < z0) = J.erase z0 := by
      ext z; simp only [mem_filter, mem_erase, hJ]
      constructor
      · rintro ⟨hz, h1, h2⟩; exact ⟨h2.ne, hz, h1, h2.trans hz0w⟩
      · rintro ⟨hne, hz, h1, h2⟩
        exact ⟨hz, h1, lt_of_le_of_ne (le_max' J z (mem_filter.2 ⟨hz, h1, h2⟩)) hne⟩
    have hcard : (F.filter (fun z => u < z ∧ z < z0)).card = k := by
      rw [hJ', card_erase_of_mem hz0J, hk]; rfl
    have h1 := ih u hu z0 hz0F huz0 hcard
    rw [hJ'] at h1
    have h2 := hB z0 hz0F w hw hz0w hc
    rw [rk_succ_of_consec hz0F hz0w hc, ← add_sum_erase J _ hz0J]
    have h22 : (2 : ZMod 2) = 0 := rfl
    linear_combination h1 + h2 + h22

/-- The coloring of Section 2, relative to the fixed set `S`. -/
def col (S : Finset α) (B : ℕ → α → ZMod 2) (v : α) : ZMod 2 :=
  B (rk S v + 1) v + ∑ s ∈ S.filter (· < v), (1 + B (rk S s + 1) s + B (rk S s + 2) s)

/-- The condition `(1)` on a finite set `F`: consecutive elements are separated by the
binary function indexed by the (1-indexed) position of the smaller one. -/
def Alternates (F : Finset α) (B : ℕ → α → ZMod 2) : Prop :=
  ∀ u ∈ F, ∀ w ∈ F, u < w → (∀ z ∈ F, ¬ (u < z ∧ z < w)) →
    B (rk F u + 1) u + B (rk F u + 1) w = 1

theorem col_add_of_lt (S : Finset α) (B : ℕ → α → ZMod 2) {x y : α} (hx : x ∉ S) (hy : y ∉ S)
    (hxy : x < y) (hB : Alternates (insert x (insert y S)) B) :
    col S B x + col S B y = 1 := by
  set F := insert x (insert y S) with hF
  have hxF : x ∈ F := mem_insert_self _ _
  have hyF : y ∈ F := mem_insert_of_mem (mem_insert_self _ _)
  have hrx : rk F x = rk S x := by
    unfold rk; congr 1; ext z
    simp only [hF, mem_filter, mem_insert]
    constructor
    · rintro ⟨(rfl | rfl | hz), hzx⟩
      · exact absurd hzx (lt_irrefl _)
      · exact absurd (hzx.trans hxy) (lt_irrefl _)
      · exact ⟨hz, hzx⟩
    · rintro ⟨hz, hzx⟩; exact ⟨Or.inr (Or.inr hz), hzx⟩
  have hry : rk F y = rk S y + 1 := by
    unfold rk
    have : F.filter (· < y) = insert x (S.filter (· < y)) := by
      ext z; simp only [hF, mem_filter, mem_insert]
      constructor
      · rintro ⟨(rfl | rfl | hz), hzy⟩
        · exact Or.inl rfl
        · exact absurd hzy (lt_irrefl _)
        · exact Or.inr ⟨hz, hzy⟩
      · rintro (rfl | ⟨hz, hzy⟩)
        · exact ⟨Or.inl rfl, hxy⟩
        · exact ⟨Or.inr (Or.inr hz), hzy⟩
    rw [this, card_insert_of_notMem (by simp [hx])]
  have hrs : ∀ s ∈ S, x < s → s < y → rk F s = rk S s + 1 := by
    intro s hs hxs hsy
    unfold rk
    have : F.filter (· < s) = insert x (S.filter (· < s)) := by
      ext z; simp only [hF, mem_filter, mem_insert]
      constructor
      · rintro ⟨(rfl | rfl | hz), hzs⟩
        · exact Or.inl rfl
        · exact absurd (hzs.trans hsy) (lt_irrefl _)
        · exact Or.inr ⟨hz, hzs⟩
      · rintro (rfl | ⟨hz, hzs⟩)
        · exact ⟨Or.inl rfl, hxs⟩
        · exact ⟨Or.inr (Or.inr hz), hzs⟩
    rw [this, card_insert_of_notMem (by simp [hx])]
  have hJ : F.filter (fun z => x < z ∧ z < y) = S.filter (fun z => x < z ∧ z < y) := by
    ext z; simp only [hF, mem_filter, mem_insert]
    constructor
    · rintro ⟨(rfl | rfl | hz), h1, h2⟩
      · exact absurd h1 (lt_irrefl _)
      · exact absurd h2 (lt_irrefl _)
      · exact ⟨hz, h1, h2⟩
    · rintro ⟨hz, h⟩; exact ⟨Or.inr (Or.inr hz), h⟩
  have hch := chain F B hB _ x hxF y hyF hxy rfl
  rw [hrx, hry, hJ] at hch
  have hsum : ∑ z ∈ S.filter (fun z => x < z ∧ z < y), (1 + B (rk F z) z + B (rk F z + 1) z) =
      ∑ z ∈ S.filter (fun z => x < z ∧ z < y), (1 + B (rk S z + 1) z + B (rk S z + 2) z) := by
    apply sum_congr rfl
    intro z hz
    simp only [mem_filter] at hz
    rw [hrs z hz.1 hz.2.1 hz.2.2]
  rw [hsum] at hch
  have hsplit : S.filter (· < y) = S.filter (· < x) ∪ S.filter (fun z => x < z ∧ z < y) := by
    ext z; simp only [mem_filter, mem_union]
    constructor
    · rintro ⟨hz, hzy⟩
      rcases lt_trichotomy z x with h | h | h
      · exact Or.inl ⟨hz, h⟩
      · exact absurd (h ▸ hz) hx
      · exact Or.inr ⟨hz, h, hzy⟩
    · rintro (⟨hz, h⟩ | ⟨hz, _, h⟩)
      · exact ⟨hz, h.trans hxy⟩
      · exact ⟨hz, h⟩
  have hdisj : Disjoint (S.filter (· < x)) (S.filter (fun z => x < z ∧ z < y)) := by
    rw [disjoint_left]
    intro z h1 h2
    simp only [mem_filter] at h1 h2
    exact absurd (h1.2.trans h2.2.1) (lt_irrefl _)
  unfold col
  rw [hsplit, sum_union hdisj]
  have h22 : (2 : ZMod 2) = 0 := rfl
  linear_combination hch +
    (∑ s ∈ S.filter (· < x), (1 + B (rk S s + 1) s + B (rk S s + 2) s)) * h22

theorem col_ne (S : Finset α) (B : ℕ → α → ZMod 2) {x y : α} (hx : x ∉ S) (hy : y ∉ S)
    (hxy : x ≠ y) (hB : Alternates (insert x (insert y S)) B) :
    col S B x ≠ col S B y := by
  have key : col S B x + col S B y = 1 := by
    rcases lt_or_gt_of_ne hxy with h | h
    · exact col_add_of_lt S B hx hy h hB
    · rw [insert_comm] at hB
      rw [add_comm]; exact col_add_of_lt S B hy hx h hB
  intro h
  rw [h] at key
  have : ∀ a : ZMod 2, a + a ≠ 1 := by decide
  exact this _ key

end Rank

lemma iteT {c : Prop} [Decidable c] {β : Sort*} (h : c) (a b : β) :
    (if c then a else b) = a := by simp [h]

lemma iteF {c : Prop} [Decidable c] {β : Sort*} (h : ¬ c) (a b : β) :
    (if c then a else b) = b := by simp [h]

/-! ## Factorial digits -/

lemma fact_digits_lt (d : ℕ → ℕ) (hd : ∀ p, d p ≤ p) :
    ∀ t, ∑ p ∈ Ico 1 t, p.factorial * d p < t.factorial := by
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · simp
    rw [sum_Ico_succ_top (by omega), Nat.factorial_succ]
    have := hd t
    nlinarith [Nat.factorial_pos t]

lemma fact_digits_inj (d d' : ℕ → ℕ) (hd : ∀ p, d p ≤ p) (hd' : ∀ p, d' p ≤ p) :
    ∀ t, ∑ p ∈ Ico 1 t, p.factorial * d p = ∑ p ∈ Ico 1 t, p.factorial * d' p →
      ∀ p ∈ Ico 1 t, d p = d' p := by
  intro t
  induction t with
  | zero => intro _ p hp; simp at hp
  | succ t ih =>
    intro h p hp
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · simp at hp
    rw [sum_Ico_succ_top (by omega), sum_Ico_succ_top (by omega)] at h
    have hs := fact_digits_lt d hd t
    have hs' := fact_digits_lt d' hd' t
    have hf := Nat.factorial_pos t
    have hmod : ∑ p ∈ Ico 1 t, p.factorial * d p = ∑ p ∈ Ico 1 t, p.factorial * d' p := by
      have e1 := congrArg (· % t.factorial) h
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt hs'] at e1
      exact e1
    have hdt : d t = d' t := by
      rw [hmod] at h
      have := Nat.add_left_cancel h
      exact Nat.eq_of_mul_eq_mul_left hf this
    rcases (mem_Ico.1 hp) with ⟨hp1, hp2⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hp2 with hlt | heq
    · exact ih hmod p (mem_Ico.2 ⟨hp1, hlt⟩)
    · rw [heq]; exact hdt

/-! ## The construction (Sections 3 and 4) -/

section Construction
variable {n q : ℕ}

/-- The vertices of `E` in bin `i`. -/
def binPart (β : Fin n → Fin q) (E : Finset (Fin n)) (i : Fin q) : Finset (Fin n) :=
  E.filter (fun v => β v = i)

/-- The load `k_i(E)` of bin `i`. -/
def load (β : Fin n → Fin q) (E : Finset (Fin n)) (i : Fin q) : ℕ := (binPart β E i).card

/-- `N_j(E)`: the bins containing at least `j` vertices of `E` (so `N_0` is every bin). -/
def N (β : Fin n → Fin q) (j : ℕ) (E : Finset (Fin n)) : Finset (Fin q) :=
  univ.filter (fun i => j ≤ load β E i)

/-- The 0-indexed position of `v` inside its own bin of `E`. -/
def pos (β : Fin n → Fin q) (E : Finset (Fin n)) (v : Fin n) : ℕ := rk (binPart β E (β v)) v

/-- The vertices `x_{i,p}, x_{i,p+1}` (1-indexed positions) of the bins `i ∈ N_{p+1}(E)`. -/
def testVerts (β : Fin n → Fin q) (p : ℕ) (E : Finset (Fin n)) : Finset (Fin n) :=
  E.filter (fun v => p + 1 ≤ load β E (β v) ∧ (pos β E v = p - 1 ∨ pos β E v = p))

/-- The transversals `z ∈ ∏_{i ∈ I} {x_{i,p}, x_{i,p+1}}`, `I = N_{p+1}(E)`, represented as the
sets of selected vertices. -/
def transversals (β : Fin n → Fin q) (p : ℕ) (E : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  (testVerts β p E).powerset.filter (fun Z => ∀ i ∈ N β (p + 1) E, (binPart β Z i).card = 1)

/-- A choice of all random bits: `f p a Z` is the bit `f_{p,I,a}(z)` of the transversal `Z`
(the bin set `I` is determined by `Z`). -/
abbrev Bits (n : ℕ) := ℕ → ℕ → Finset (Fin n) → ZMod 2

/-- Test `a` passes for `E` at position `p` (equation (2)). -/
def Pass (f : Bits n) (β : Fin n → Fin q) (p a : ℕ) (E : Finset (Fin n)) : Prop :=
  (N β (p + 1) E).Nonempty ∧ ∑ Z ∈ transversals β p E, f p a Z = 1

instance (f : Bits n) (β : Fin n → Fin q) (p a : ℕ) (E : Finset (Fin n)) :
    Decidable (Pass f β p a E) := by
  unfold Pass; infer_instance

/-- The passing indices `a ∈ {0, …, p}`. -/
def passSet (f : Bits n) (β : Fin n → Fin q) (p : ℕ) (E : Finset (Fin n)) : Finset ℕ :=
  (range (p + 1)).filter (fun a => Pass f β p a E)

/-- `d_p(E)`: the least passing index, or zero if none passes. -/
def digit (f : Bits n) (β : Fin n → Fin q) (p : ℕ) (E : Finset (Fin n)) : ℕ :=
  if h : (passSet f β p E).Nonempty then (passSet f β p E).min' h else 0

/-- `G(E) = ∑_{p=1}^{r-1} p! d_p(E)`. -/
def G (f : Bits n) (β : Fin n → Fin q) (r : ℕ) (E : Finset (Fin n)) : ℕ :=
  ∑ p ∈ Icc 1 (r - 1), p.factorial * digit f β p E

/-- The number of pairs `(a, b) ∈ A × B` with `a < b`. -/
def cnt (A B : Finset (Fin q)) : ℕ := ((A ×ˢ B).filter (fun x => x.1 < x.2)).card

/-- `H(E) = ∑_{t=1}^r (-1)^t t! |{(a,b) ∈ N_{t-1}(E) × N_t(E) : a < b}|`. -/
def H (β : Fin n → Fin q) (r : ℕ) (E : Finset (Fin n)) : ℤ :=
  ∑ t ∈ Icc 1 r, (-1 : ℤ) ^ t * (t.factorial : ℤ) * (cnt (N β (t - 1) E) (N β t E) : ℤ)

/-- The caps `B_j^* = ⌊16 r / (2^j j!)⌋` for `0 ≤ j ≤ r`, and `B_{r+1}^* = 0`. -/
def Bstar (r j : ℕ) : ℕ := if j ≤ r then 16 * r / (2 ^ j * j.factorial) else 0

/-- `R_t = 2 t! B_{t-1}^* + (t+1)! B_{t+1}^*`. -/
def R (r t : ℕ) : ℕ := 2 * t.factorial * Bstar r (t - 1) + (t + 1).factorial * Bstar r (t + 1)

/-- Left end of the `t`-th interval (of length `2 R_t + 1`). -/
def Lft (r t : ℕ) : ℕ := ∑ s ∈ Ico 1 t, (2 * R r s + 1)

/-- The modulus `M = ∑_{t=1}^r (2 R_t + 1)`. -/
def M (r : ℕ) : ℕ := Lft r (r + 1)

/-- The midpoint `b_t` of the `t`-th interval. -/
def mid (r t : ℕ) : ℕ := Lft r t + R r t

/-- The integer `H(E) + G(E) + ∑_t b_t |N_t(E)|` whose residue is the checksum (5). -/
def V (f : Bits n) (β : Fin n → Fin q) (r : ℕ) (E : Finset (Fin n)) : ℤ :=
  H β r E + (G f β r E : ℤ) + ∑ t ∈ Icc 1 r, (mid r t : ℤ) * ((N β t E).card : ℤ)

/-- The checksum `C(E)`, as the residue in `{0, …, M-1}`. -/
def checksum (f : Bits n) (β : Fin n → Fin q) (r : ℕ) (E : Finset (Fin n)) : ℤ :=
  V f β r E % (M r : ℤ)

/-- The caps `|N_j(E)| ≤ B_j^*` for `1 ≤ j ≤ r` (level zero is automatic). -/
def Caps (β : Fin n → Fin q) (r : ℕ) (E : Finset (Fin n)) : Prop :=
  ∀ j ∈ Icc 1 r, (N β j E).card ≤ Bstar r j

/-- Some test passes at every position `1 ≤ p < r` with `N_{p+1}(E)` nonempty. -/
def Tests (f : Bits n) (β : Fin n → Fin q) (r : ℕ) (E : Finset (Fin n)) : Prop :=
  ∀ p ∈ Icc 1 (r - 1), (N β (p + 1) E).Nonempty → (passSet f β p E).Nonempty

instance (β : Fin n → Fin q) (r : ℕ) (E : Finset (Fin n)) : Decidable (Caps β r E) := by
  unfold Caps; infer_instance

instance (f : Bits n) (β : Fin n → Fin q) (r : ℕ) (E : Finset (Fin n)) :
    Decidable (Tests f β r E) := by
  unfold Tests; infer_instance

/-- The residue class `c` of eligible `r`-sets. -/
def family (f : Bits n) (β : Fin n → Fin q) (r : ℕ) (c : ℤ) : Finset (Finset (Fin n)) :=
  (powersetCard r univ).filter (fun E => Caps β r E ∧ Tests f β r E ∧ checksum f β r E = c)

/-! ### Basic structural lemmas -/

lemma mem_binPart {β : Fin n → Fin q} {E : Finset (Fin n)} {i : Fin q} {v : Fin n} :
    v ∈ binPart β E i ↔ v ∈ E ∧ β v = i := mem_filter

lemma binPart_insert_ne {β : Fin n → Fin q} {D : Finset (Fin n)} {y : Fin n} {j : Fin q}
    (h : β y ≠ j) : binPart β (insert y D) j = binPart β D j := by
  unfold binPart; simp [filter_insert, h]

lemma binPart_insert_eq {β : Fin n → Fin q} {D : Finset (Fin n)} {y : Fin n} :
    binPart β (insert y D) (β y) = insert y (binPart β D (β y)) := by
  unfold binPart; simp [filter_insert]

lemma load_insert_ne {β : Fin n → Fin q} {D : Finset (Fin n)} {y : Fin n} {j : Fin q}
    (h : β y ≠ j) : load β (insert y D) j = load β D j := by
  unfold load; rw [binPart_insert_ne h]

lemma load_insert_eq {β : Fin n → Fin q} {D : Finset (Fin n)} {y : Fin n} (hy : y ∉ D) :
    load β (insert y D) (β y) = load β D (β y) + 1 := by
  unfold load; rw [binPart_insert_eq, card_insert_of_notMem]
  intro h; exact hy (mem_binPart.1 h).1

lemma load_le_card (β : Fin n → Fin q) (E : Finset (Fin n)) (i : Fin q) : load β E i ≤ E.card :=
  card_filter_le _ _

lemma mem_N {β : Fin n → Fin q} {j : ℕ} {E : Finset (Fin n)} {i : Fin q} :
    i ∈ N β j E ↔ j ≤ load β E i := by simp [N]

lemma N_mono {β : Fin n → Fin q} {j : ℕ} {D E : Finset (Fin n)} (h : D ⊆ E) :
    N β j D ⊆ N β j E := by
  intro i hi
  rw [mem_N] at hi ⊢
  exact hi.trans (card_le_card (filter_subset_filter _ h))

lemma N_eq_empty {β : Fin n → Fin q} {j : ℕ} {D : Finset (Fin n)} (h : D.card < j) :
    N β j D = ∅ := by
  ext i; simp only [mem_N, notMem_empty, iff_false, not_le]
  exact (load_le_card β D i).trans_lt h

lemma N_zero (β : Fin n → Fin q) (E : Finset (Fin n)) : N β 0 E = univ := by
  ext i; simp [mem_N]

lemma N_insert_ne {β : Fin n → Fin q} {D : Finset (Fin n)} {y : Fin n} (hy : y ∉ D) {s : ℕ}
    (hs : s ≠ load β D (β y) + 1) : N β s (insert y D) = N β s D := by
  ext j; simp only [mem_N]
  by_cases hj : β y = j
  · subst hj; rw [load_insert_eq hy]; omega
  · rw [load_insert_ne hj]

lemma N_insert_eq {β : Fin n → Fin q} {D : Finset (Fin n)} {y : Fin n} (hy : y ∉ D) :
    N β (load β D (β y) + 1) (insert y D) = insert (β y) (N β (load β D (β y) + 1) D) := by
  ext j; simp only [mem_N, mem_insert]
  by_cases hj : β y = j
  · subst hj; rw [load_insert_eq hy]; simp
  · rw [load_insert_ne hj]; constructor
    · intro h; exact Or.inr h
    · rintro (h | h)
      · exact absurd h.symm hj
      · exact h

lemma notMem_N_load {β : Fin n → Fin q} {D : Finset (Fin n)} {i : Fin q} :
    i ∉ N β (load β D i + 1) D := by simp [mem_N]

lemma mem_N_load {β : Fin n → Fin q} {D : Finset (Fin n)} {i : Fin q} :
    i ∈ N β (load β D i) D := by simp [mem_N]

lemma mem_testVerts {β : Fin n → Fin q} {p : ℕ} {E : Finset (Fin n)} {v : Fin n} :
    v ∈ testVerts β p E ↔ v ∈ binPart β E (β v) ∧ p + 1 ≤ (binPart β E (β v)).card ∧
      (rk (binPart β E (β v)) v = p - 1 ∨ rk (binPart β E (β v)) v = p) := by
  rw [testVerts, mem_filter]
  simp only [mem_binPart, pos, load, and_true]

/-- Agreement off a bin forces equal levels. -/
lemma N_congr {β : Fin n → Fin q} {E E' : Finset (Fin n)} {i : Fin q}
    (hagree : ∀ j, j ≠ i → binPart β E j = binPart β E' j) (hk : load β E i = load β E' i)
    (s : ℕ) : N β s E = N β s E' := by
  ext j; simp only [mem_N]
  by_cases hj : j = i
  · subst hj; rw [hk]
  · unfold load; rw [hagree j hj]

lemma digit_congr {f : Bits n} {β : Fin n → Fin q} {p : ℕ} {E E' : Finset (Fin n)}
    (h1 : N β (p + 1) E = N β (p + 1) E') (h2 : testVerts β p E = testVerts β p E') :
    digit f β p E = digit f β p E' := by
  have : passSet f β p E = passSet f β p E' := by
    have hp : ∀ a, Pass f β p a E ↔ Pass f β p a E' := by
      intro a; simp only [Pass, transversals, h1, h2]
    ext a; rw [passSet, passSet, mem_filter, mem_filter, hp]
  simp only [digit, this]

/-- Digits at positions `p ≥ k_i` only see the bins other than `i`. -/
lemma digit_congr_off {f : Bits n} {β : Fin n → Fin q} {p : ℕ} {E E' : Finset (Fin n)}
    {i : Fin q} (hagree : ∀ j, j ≠ i → binPart β E j = binPart β E' j)
    (hE : load β E i ≤ p) (hE' : load β E' i ≤ p) :
    digit f β p E = digit f β p E' := by
  apply digit_congr
  · ext j; simp only [mem_N]
    by_cases hj : j = i
    · subst hj; omega
    · unfold load; rw [hagree j hj]
  · ext v
    rw [mem_testVerts, mem_testVerts]
    by_cases hv : β v = i
    · rw [hv]
      unfold load at hE hE'
      constructor
      · rintro ⟨_, h, _⟩; omega
      · rintro ⟨_, h, _⟩; omega
    · rw [hagree _ hv]

lemma digit_le (f : Bits n) (β : Fin n → Fin q) (p : ℕ) (E : Finset (Fin n)) :
    digit f β p E ≤ p := by
  unfold digit
  split_ifs with h
  · have := (mem_filter.1 (min'_mem _ h)).1
    rw [mem_range] at this
    omega
  · exact Nat.zero_le _

lemma pass_digit {f : Bits n} {β : Fin n → Fin q} {p : ℕ} {E : Finset (Fin n)}
    (h : (passSet f β p E).Nonempty) : Pass f β p (digit f β p E) E := by
  unfold digit
  simp only [h, ↓reduceDIte]
  have := min'_mem _ h
  simp only [passSet, mem_filter] at this
  exact this.2

/-- The lower digits `∑_{p<t} p! d_p`. -/
def lowG (f : Bits n) (β : Fin n → Fin q) (t : ℕ) (E : Finset (Fin n)) : ℕ :=
  ∑ p ∈ Ico 1 t, p.factorial * digit f β p E

/-- The upper digits `∑_{t ≤ p ≤ r-1} p! d_p`. -/
def highG (f : Bits n) (β : Fin n → Fin q) (r t : ℕ) (E : Finset (Fin n)) : ℕ :=
  ∑ p ∈ (Icc 1 (r - 1)).filter (fun p => t ≤ p), p.factorial * digit f β p E

lemma G_split (f : Bits n) (β : Fin n → Fin q) {r t : ℕ} (ht : t ≤ r) (E : Finset (Fin n)) :
    G f β r E = lowG f β t E + highG f β r t E := by
  unfold G lowG highG
  rw [← sum_filter_add_sum_filter_not (Icc 1 (r - 1)) (fun p => t ≤ p)]
  rw [add_comm]
  congr 1
  apply sum_congr _ (fun _ _ => rfl)
  ext p; simp only [mem_filter, mem_Icc, mem_Ico, not_le]
  omega

lemma lowG_lt (f : Bits n) (β : Fin n → Fin q) (t : ℕ) (E : Finset (Fin n)) :
    lowG f β t E < t.factorial :=
  fact_digits_lt (fun p => digit f β p E) (fun p => digit_le f β p E) t

lemma highG_congr {f : Bits n} {β : Fin n → Fin q} {r t : ℕ} {E E' : Finset (Fin n)}
    (h : ∀ p, t ≤ p → digit f β p E = digit f β p E') :
    highG f β r t E = highG f β r t E' := by
  unfold highG
  apply sum_congr rfl
  intro p hp
  rw [h p (mem_filter.1 hp).2]


/-! ### The alternating count `H` (equation (4)) -/

lemma cnt_eq_sum (A B : Finset (Fin q)) :
    cnt A B = ∑ a ∈ A, ∑ b ∈ B, if a < b then 1 else 0 := by
  unfold cnt; rw [card_filter, sum_product]

lemma cnt_insert_right {A B : Finset (Fin q)} {i : Fin q} (hi : i ∉ B) :
    cnt A (insert i B) = cnt A B + (A.filter (· < i)).card := by
  rw [cnt_eq_sum, cnt_eq_sum, card_filter, ← sum_add_distrib]
  apply sum_congr rfl; intro a _; rw [sum_insert hi, add_comm]

lemma cnt_insert_left {A B : Finset (Fin q)} {i : Fin q} (hi : i ∉ A) :
    cnt (insert i A) B = cnt A B + (B.filter (i < ·)).card := by
  rw [cnt_eq_sum, cnt_eq_sum, sum_insert hi, card_filter, add_comm]

/-- Equation (4): the change of `H` when a vertex is inserted into a bin reaching size `t`. -/
lemma H_insert {β : Fin n → Fin q} {r t : ℕ} {D : Finset (Fin n)} {y : Fin n} (hy : y ∉ D)
    (ht : t = load β D (β y) + 1) (htr : t ≤ r)
    (hγ : t + 1 ≤ r ∨ N β (t + 1) D = ∅) :
    H β r (insert y D) - H β r D =
      (-1 : ℤ) ^ t * ((t.factorial : ℤ) * ((N β (t - 1) D).filter (· < β y)).card -
        ((t + 1).factorial : ℤ) * ((N β (t + 1) D).filter (β y < ·)).card) := by
  set α := ((N β (t - 1) D).filter (· < β y)).card
  set γ := ((N β (t + 1) D).filter (β y < ·)).card
  unfold H
  rw [← sum_sub_distrib]
  have key : ∀ s ∈ Icc 1 r,
      (-1 : ℤ) ^ s * (s.factorial : ℤ) * (cnt (N β (s - 1) (insert y D)) (N β s (insert y D)) : ℤ)
        - (-1 : ℤ) ^ s * (s.factorial : ℤ) * (cnt (N β (s - 1) D) (N β s D) : ℤ) =
      (if s = t then (-1 : ℤ) ^ t * (t.factorial : ℤ) * (α : ℤ) else 0) +
      (if s = t + 1 then (-1 : ℤ) ^ (t + 1) * ((t + 1).factorial : ℤ) * (γ : ℤ) else 0) := by
    intro s hs
    have hs1 : 1 ≤ s := (mem_Icc.1 hs).1
    by_cases h1 : s = t
    · subst h1
      have e1 : N β (s - 1) (insert y D) = N β (s - 1) D := N_insert_ne hy (by omega)
      have e2 : N β s (insert y D) = insert (β y) (N β s D) := by rw [ht]; exact N_insert_eq hy
      have hi : β y ∉ N β s D := by rw [ht]; exact notMem_N_load
      rw [e1, e2, cnt_insert_right hi, iteT rfl, iteF (by omega)]
      push_cast; ring
    by_cases h2 : s = t + 1
    · subst h2
      have e1 : N β (t + 1 - 1) (insert y D) = insert (β y) (N β t D) := by
        rw [Nat.add_sub_cancel, ht]; exact N_insert_eq hy
      have e1' : N β (t + 1 - 1) D = N β t D := by rw [Nat.add_sub_cancel]
      have e2 : N β (t + 1) (insert y D) = N β (t + 1) D := N_insert_ne hy (by omega)
      have hi : β y ∉ N β t D := by rw [ht]; exact notMem_N_load
      rw [e1, e1', e2, cnt_insert_left hi, iteF h1, iteT rfl]
      push_cast; ring
    · have e1 : N β (s - 1) (insert y D) = N β (s - 1) D := N_insert_ne hy (by omega)
      have e2 : N β s (insert y D) = N β s D := N_insert_ne hy (by omega)
      rw [e1, e2, iteF h1, iteF h2]; ring
  rw [sum_congr rfl key, sum_add_distrib, sum_ite_eq', sum_ite_eq']
  have htI : t ∈ Icc 1 r := mem_Icc.2 ⟨by omega, htr⟩
  rw [iteT htI]
  by_cases h : t + 1 ∈ Icc 1 r
  · rw [iteT h, pow_succ]; ring
  · rw [iteF h]
    have hγ0 : γ = 0 := by
      rcases hγ with h' | h'
      · exact absurd (mem_Icc.2 ⟨by omega, h'⟩) h
      · simp [γ, h']
    rw [hγ0]; push_cast; ring

/-! ### The change of the checksum integer `V` -/

lemma V_insert {f : Bits n} {β : Fin n → Fin q} {r t : ℕ} {D : Finset (Fin n)} {y : Fin n}
    (hy : y ∉ D) (ht : t = load β D (β y) + 1) (htr : t ≤ r)
    (hγ : t + 1 ≤ r ∨ N β (t + 1) D = ∅) :
    V f β r (insert y D) - V f β r D =
      (mid r t : ℤ) +
      (-1 : ℤ) ^ t * ((t.factorial : ℤ) * ((N β (t - 1) D).filter (· < β y)).card -
        ((t + 1).factorial : ℤ) * ((N β (t + 1) D).filter (β y < ·)).card) +
      ((lowG f β t (insert y D) : ℤ) - (lowG f β t D : ℤ)) := by
  have hH := H_insert hy ht htr hγ
  have hG1 := G_split f β htr (insert y D)
  have hG2 := G_split f β htr D
  have hhigh : highG f β r t (insert y D) = highG f β r t D := by
    apply highG_congr
    intro p hp
    apply digit_congr_off (i := β y)
    · intro j hj; exact binPart_insert_ne (Ne.symm hj)
    · rw [load_insert_eq hy]; omega
    · omega
  have hsum : ∑ s ∈ Icc 1 r, (mid r s : ℤ) * ((N β s (insert y D)).card : ℤ) -
      ∑ s ∈ Icc 1 r, (mid r s : ℤ) * ((N β s D).card : ℤ) = (mid r t : ℤ) := by
    rw [← sum_sub_distrib]
    rw [sum_eq_single t]
    · have e : N β t (insert y D) = insert (β y) (N β t D) := by rw [ht]; exact N_insert_eq hy
      have hi : β y ∉ N β t D := by rw [ht]; exact notMem_N_load
      rw [e, card_insert_of_notMem hi]; push_cast; ring
    · intro s _ hs
      rw [N_insert_ne hy (by omega)]; ring
    · intro h; exact absurd (mem_Icc.2 ⟨by omega, htr⟩) h
  unfold V
  rw [hG1, hG2, hhigh]
  push_cast
  linear_combination hH + hsum

/-! ### Interval bookkeeping -/

lemma Lft_succ (r : ℕ) {t : ℕ} (ht : 1 ≤ t) : Lft r (t + 1) = Lft r t + (2 * R r t + 1) := by
  unfold Lft; rw [sum_Ico_succ_top ht]

lemma Lft_mono (r : ℕ) {t t' : ℕ} (h : t ≤ t') : Lft r t ≤ Lft r t' := by
  unfold Lft
  apply sum_le_sum_of_subset
  intro s hs; simp only [mem_Ico] at hs ⊢; omega

lemma Lft_add_lt_M {r t : ℕ} (ht1 : 1 ≤ t) (htr : t ≤ r) : Lft r t + 2 * R r t < M r := by
  have := Lft_succ r ht1
  have := Lft_mono r (show t + 1 ≤ r + 1 by omega)
  unfold M; omega

lemma Bstar_zero (r : ℕ) : Bstar r 0 = 16 * r := by simp [Bstar]

/-- The bound `|Δ(H+G)| ≤ R_t` and the resulting position of the increment in interval `t`. -/
lemma V_insert_bounds {f : Bits n} {β : Fin n → Fin q} {r : ℕ} (hr : 1 ≤ r)
    (hq : q ≤ 16 * r) {D : Finset (Fin n)} (hD : D.card + 1 = r) {y : Fin n} (hy : y ∉ D)
    (hc : Caps β r (insert y D)) :
    let t := load β D (β y) + 1
    (Lft r t : ℤ) ≤ V f β r (insert y D) - V f β r D ∧
      V f β r (insert y D) - V f β r D ≤ (Lft r t : ℤ) + 2 * R r t := by
  intro t
  have htr : t ≤ r := by
    have := load_le_card β D (β y); omega
  have hDE : D ⊆ insert y D := subset_insert _ _
  have hγ : t + 1 ≤ r ∨ N β (t + 1) D = ∅ := by
    by_cases h : t + 1 ≤ r
    · exact Or.inl h
    · exact Or.inr (N_eq_empty (by omega))
  have hV := V_insert (f := f) hy rfl htr hγ
  set α := ((N β (t - 1) D).filter (· < β y)).card
  set γ := ((N β (t + 1) D).filter (β y < ·)).card
  -- bounds on α and γ
  have hα : α ≤ Bstar r (t - 1) := by
    refine (card_filter_le _ _).trans ?_
    by_cases h0 : t - 1 = 0
    · rw [h0, N_zero, card_univ, Fintype.card_fin, Bstar_zero]; exact hq
    · exact (card_le_card (N_mono hDE)).trans (hc _ (mem_Icc.2 ⟨by omega, by omega⟩))
  have hγb : γ ≤ Bstar r (t + 1) := by
    rcases hγ with h | h
    · exact (card_filter_le _ _).trans
        ((card_le_card (N_mono hDE)).trans (hc _ (mem_Icc.2 ⟨by omega, h⟩)))
    · simp [γ, h]
  have hB1 : 1 ≤ Bstar r (t - 1) := by
    by_cases h0 : t - 1 = 0
    · rw [h0, Bstar_zero]; omega
    · have hmem : β y ∈ N β (t - 1) (insert y D) := by
        rw [mem_N, load_insert_eq hy]; omega
      exact Nat.lt_of_lt_of_le (card_pos.2 ⟨_, hmem⟩) (hc _ (mem_Icc.2 ⟨by omega, by omega⟩))
  have hlow1 := lowG_lt f β t (insert y D)
  have hlow2 := lowG_lt f β t D
  have hft : (1 : ℤ) ≤ t.factorial := by exact_mod_cast Nat.factorial_pos t
  have hft1 : (0 : ℤ) ≤ (t + 1).factorial := by positivity
  have hRdef : (R r t : ℤ) = 2 * (t.factorial : ℤ) * Bstar r (t - 1) +
      ((t + 1).factorial : ℤ) * Bstar r (t + 1) := by
    unfold R; push_cast; ring
  have hmid : (mid r t : ℤ) = Lft r t + R r t := by unfold mid; push_cast; ring
  have hαz : (α : ℤ) ≤ Bstar r (t - 1) := by exact_mod_cast hα
  have hγz : (γ : ℤ) ≤ Bstar r (t + 1) := by exact_mod_cast hγb
  have hB1z : (1 : ℤ) ≤ Bstar r (t - 1) := by exact_mod_cast hB1
  have hl1 : (lowG f β t (insert y D) : ℤ) < t.factorial := by exact_mod_cast hlow1
  have hl2 : (lowG f β t D : ℤ) < t.factorial := by exact_mod_cast hlow2
  have hl1' : (0 : ℤ) ≤ lowG f β t (insert y D) := by positivity
  have hl2' : (0 : ℤ) ≤ lowG f β t D := by positivity
  have hα0 : (0 : ℤ) ≤ α := by positivity
  have hγ0 : (0 : ℤ) ≤ γ := by positivity
  have e1 : (t.factorial : ℤ) * α ≤ t.factorial * Bstar r (t - 1) :=
    mul_le_mul_of_nonneg_left hαz (by positivity)
  have e2 : ((t + 1).factorial : ℤ) * γ ≤ (t + 1).factorial * Bstar r (t + 1) :=
    mul_le_mul_of_nonneg_left hγz hft1
  have e3 : (t.factorial : ℤ) ≤ t.factorial * Bstar r (t - 1) := by
    nlinarith
  have e4 : (0 : ℤ) ≤ (t.factorial : ℤ) * α := by positivity
  have e5 : (0 : ℤ) ≤ ((t + 1).factorial : ℤ) * γ := by positivity
  rcases neg_one_pow_eq_or ℤ t with hs | hs <;> rw [hV, hs, hmid] <;> constructor <;>
    linarith

lemma core_arith {s T T1 a a' g g' l1 l2 L δ m : ℤ} (hs : s = 1 ∨ s = -1) (hT : 1 ≤ T)
    (hT1 : 0 ≤ T1) (ha : a + 1 ≤ a') (hg : g' ≤ g) (hl1 : 0 ≤ l1) (hl1' : l1 < T)
    (hl2 : 0 ≤ l2) (hl2' : l2 < T)
    (e1 : δ = m + s * (T * a - T1 * g) + (l1 - L))
    (e2 : δ = m + s * (T * a' - T1 * g') + (l2 - L)) : False := by
  have k1 : T * (a' - a) ≥ T * 1 := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have k2 : T1 * (g - g') ≥ 0 := mul_nonneg hT1 (by linarith)
  rcases hs with rfl | rfl <;> nlinarith

/-- **Section 4.** Two extensions of a common `(r-1)`-set with equal checksum use one bin. -/
theorem separation {f : Bits n} {β : Fin n → Fin q} {r : ℕ} (hr : 1 ≤ r) (hq : q ≤ 16 * r)
    {D : Finset (Fin n)} (hD : D.card + 1 = r) {y y' : Fin n} (hy : y ∉ D) (hy' : y' ∉ D)
    (hc : Caps β r (insert y D)) (hc' : Caps β r (insert y' D))
    (hV : V f β r (insert y D) % (M r : ℤ) = V f β r (insert y' D) % (M r : ℤ)) :
    β y = β y' := by
  -- positions of the two increments
  have hb := V_insert_bounds (f := f) hr hq hD hy hc
  have hb' := V_insert_bounds (f := f) hr hq hD hy' hc'
  simp only at hb hb'
  set t := load β D (β y) + 1 with ht
  set t' := load β D (β y') + 1 with ht'
  have htr : t ≤ r := by have := load_le_card β D (β y); omega
  have htr' : t' ≤ r := by have := load_le_card β D (β y'); omega
  set δ := V f β r (insert y D) - V f β r D with hδ
  set δ' := V f β r (insert y' D) - V f β r D with hδ'
  have hlt := Lft_add_lt_M (r := r) (t := t) (by omega) htr
  have hlt' := Lft_add_lt_M (r := r) (t := t') (by omega) htr'
  have hmod : δ % (M r : ℤ) = δ' % (M r : ℤ) := by
    rw [hδ, hδ', Int.sub_emod, hV, ← Int.sub_emod]
  have hδeq : δ = δ' := by
    have h1 : δ % (M r : ℤ) = δ := Int.emod_eq_of_lt (by omega) (by omega)
    have h2 : δ' % (M r : ℤ) = δ' := Int.emod_eq_of_lt (by omega) (by omega)
    rw [← h1, ← h2, hmod]
  have htt : t = t' := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := Lft_succ r (t := t) (by omega)
      have := Lft_mono r (show t + 1 ≤ t' by omega)
      omega
    · have := Lft_succ r (t := t') (by omega)
      have := Lft_mono r (show t' + 1 ≤ t by omega)
      omega
  -- same level: compare the alternating counts
  have hγ : t + 1 ≤ r ∨ N β (t + 1) D = ∅ := by
    by_cases h : t + 1 ≤ r
    · exact Or.inl h
    · exact Or.inr (N_eq_empty (by omega))
  have hV1 := V_insert (f := f) hy rfl htr hγ
  have hV2 := V_insert (f := f) (t := t) hy' (htt.trans ht') htr hγ
  rw [← hδ] at hV1
  rw [← hδ', ← hδeq] at hV2
  -- the key comparison
  have core : ∀ (i i' : Fin q) (z z' : Fin n), load β D i + 1 = t → i < i' →
      δ = (mid r t : ℤ) +
        (-1 : ℤ) ^ t * ((t.factorial : ℤ) * ((N β (t - 1) D).filter (· < i)).card -
        ((t + 1).factorial : ℤ) * ((N β (t + 1) D).filter (i < ·)).card) +
        ((lowG f β t (insert z D) : ℤ) - (lowG f β t D : ℤ)) →
      δ = (mid r t : ℤ) +
        (-1 : ℤ) ^ t * ((t.factorial : ℤ) * ((N β (t - 1) D).filter (· < i')).card -
        ((t + 1).factorial : ℤ) * ((N β (t + 1) D).filter (i' < ·)).card) +
        ((lowG f β t (insert z' D) : ℤ) - (lowG f β t D : ℤ)) → False := by
    intro i i' z z' hi hii' e1 e2
    have hα : ((N β (t - 1) D).filter (· < i)).card + 1 ≤
        ((N β (t - 1) D).filter (· < i')).card := by
      have hiN : i ∈ N β (t - 1) D := by rw [mem_N]; omega
      have : insert i ((N β (t - 1) D).filter (· < i)) ⊆ (N β (t - 1) D).filter (· < i') := by
        intro a ha
        rw [mem_insert] at ha
        rcases ha with rfl | ha
        · exact mem_filter.2 ⟨hiN, hii'⟩
        · exact mem_filter.2 ⟨(mem_filter.1 ha).1, (mem_filter.1 ha).2.trans hii'⟩
      have := card_le_card this
      rwa [card_insert_of_notMem (by simp)] at this
    have hγ' : ((N β (t + 1) D).filter (i' < ·)).card ≤
        ((N β (t + 1) D).filter (i < ·)).card := by
      apply card_le_card
      intro b hb
      exact mem_filter.2 ⟨(mem_filter.1 hb).1, hii'.trans (mem_filter.1 hb).2⟩
    exact core_arith (neg_one_pow_eq_or ℤ t) (by exact_mod_cast Nat.factorial_pos t)
      (by positivity) (by exact_mod_cast hα) (by exact_mod_cast hγ') (by positivity)
      (by exact_mod_cast lowG_lt f β t _) (by positivity) (by exact_mod_cast lowG_lt f β t _)
      e1 e2
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact core (β y) (β y') y y' rfl h hV1 hV2
  · exact core (β y') (β y) y' y (by omega) h hV2 hV1

/-! ### Splitting the test sum inside one bin (end of Section 3) -/

/-- Transversals of the bins of `N_{p+1}(E)` other than `i`. -/
def restTrans (β : Fin n → Fin q) (p : ℕ) (E : Finset (Fin n)) (i : Fin q) :
    Finset (Finset (Fin n)) :=
  ((testVerts β p E).filter (fun v => β v ≠ i)).powerset.filter
    (fun Z => ∀ j ∈ N β (p + 1) E, j ≠ i → (binPart β Z j).card = 1)

lemma binPart_erase_ne {β : Fin n → Fin q} {Z : Finset (Fin n)} {u : Fin n} {j : Fin q}
    (h : β u ≠ j) : binPart β (Z.erase u) j = binPart β Z j := by
  ext v; simp only [mem_binPart, mem_erase]
  constructor
  · rintro ⟨⟨_, hv⟩, hj⟩; exact ⟨hv, hj⟩
  · rintro ⟨hv, hj⟩; exact ⟨⟨fun h' => h (h' ▸ hj), hv⟩, hj⟩

lemma binPart_eq_empty_of {β : Fin n → Fin q} {Z : Finset (Fin n)} {i : Fin q}
    (h : ∀ v ∈ Z, β v ≠ i) : binPart β Z i = ∅ := by
  ext v; simp only [mem_binPart, notMem_empty, iff_false, not_and]
  exact h v

lemma transversal_sum_split {β : Fin n → Fin q} {p : ℕ} {E : Finset (Fin n)} {i : Fin q}
    (hp : 1 ≤ p) (hi : i ∈ N β (p + 1) E) {u w : Fin n} (hu : u ∈ binPart β E i)
    (hw : w ∈ binPart β E i) (hru : rk (binPart β E i) u = p - 1)
    (hrw : rk (binPart β E i) w = p) (h : Finset (Fin n) → ZMod 2) :
    ∑ Z ∈ transversals β p E, h Z =
      ∑ Z ∈ restTrans β p E i, h (insert u Z) + ∑ Z ∈ restTrans β p E i, h (insert w Z) := by
  have hbu : β u = i := (mem_binPart.1 hu).2
  have hbw : β w = i := (mem_binPart.1 hw).2
  have huw : u ≠ w := by intro e; rw [e] at hru; omega
  have hload : p + 1 ≤ (binPart β E i).card := mem_N.1 hi
  -- the test vertices in bin `i` are exactly `u` and `w`
  have hTV : ∀ v, β v = i → (v ∈ testVerts β p E ↔ v = u ∨ v = w) := by
    intro v hv
    rw [mem_testVerts, hv]
    constructor
    · rintro ⟨hvE, _, h1 | h1⟩
      · exact Or.inl (rk_injOn _ hvE hu (h1.trans hru.symm))
      · exact Or.inr (rk_injOn _ hvE hw (h1.trans hrw.symm))
    · rintro (rfl | rfl)
      · exact ⟨hu, hload, Or.inl hru⟩
      · exact ⟨hw, hload, Or.inr hrw⟩
  have huT : u ∈ testVerts β p E := (hTV u hbu).2 (Or.inl rfl)
  have hwT : w ∈ testVerts β p E := (hTV w hbw).2 (Or.inr rfl)
  have hnotin : ∀ Z ∈ restTrans β p E i, ∀ v ∈ Z, β v ≠ i := by
    intro Z hZ v hv
    simp only [restTrans, mem_filter, mem_powerset] at hZ
    exact (mem_filter.1 (hZ.1 hv)).2
  -- generic bijection for a chosen vertex `a ∈ {u, w}`
  have gen : ∀ a, β a = i → a ∈ testVerts β p E →
      ∀ P : Finset (Fin n) → Prop, [DecidablePred P] →
      (∀ Z ∈ transversals β p E, P Z ↔ a ∈ Z) →
      ∑ Z ∈ (transversals β p E).filter P, h Z = ∑ Z ∈ restTrans β p E i, h (insert a Z) := by
    intro a hba haT P _ hP
    apply sum_nbij' (fun Z => Z.erase a) (fun Z => insert a Z)
    · intro Z hZ
      have hZ' := mem_filter.1 hZ
      have haZ : a ∈ Z := (hP Z hZ'.1).1 hZ'.2
      have hZT := hZ'.1
      simp only [transversals, mem_filter, mem_powerset] at hZT
      simp only [restTrans, mem_filter, mem_powerset]
      refine ⟨?_, ?_⟩
      · intro v hv
        rw [mem_erase] at hv
        refine mem_filter.2 ⟨hZT.1 hv.2, fun hvi => ?_⟩
        have h1 := hZT.2 i hi
        rw [card_eq_one] at h1
        obtain ⟨b, hb⟩ := h1
        have hav : a ∈ binPart β Z i := mem_binPart.2 ⟨haZ, hba⟩
        have hvv : v ∈ binPart β Z i := mem_binPart.2 ⟨hv.2, hvi⟩
        rw [hb, mem_singleton] at hav hvv
        exact hv.1 (hvv.trans hav.symm)
      · intro j hj hji
        rw [binPart_erase_ne (by rw [hba]; exact Ne.symm hji)]
        exact hZT.2 j hj
    · intro Z hZ
      have hZ' := hZ
      simp only [restTrans, mem_filter, mem_powerset] at hZ'
      have hmemT : insert a Z ∈ transversals β p E := by
        simp only [transversals, mem_filter, mem_powerset]
        refine ⟨insert_subset haT (fun v hv => (mem_filter.1 (hZ'.1 hv)).1), ?_⟩
        intro j hj
        by_cases hji : j = i
        · subst hji
          rw [← hba, binPart_insert_eq, hba, binPart_eq_empty_of (hnotin Z hZ)]
          simp
        · rw [binPart_insert_ne (by rw [hba]; exact Ne.symm hji)]
          exact hZ'.2 j hj hji
      exact mem_filter.2 ⟨hmemT, (hP _ hmemT).2 (mem_insert_self _ _)⟩
    · intro Z hZ
      have hZ' := mem_filter.1 hZ
      exact insert_erase ((hP Z hZ'.1).1 hZ'.2)
    · intro Z hZ
      apply erase_insert
      intro haZ; exact hnotin Z hZ a haZ hba
    · intro Z hZ
      have hZ' := mem_filter.1 hZ
      rw [insert_erase ((hP Z hZ'.1).1 hZ'.2)]
  rw [← sum_filter_add_sum_filter_not (transversals β p E) (fun Z => u ∈ Z)]
  congr 1
  · exact gen u hbu huT _ (fun Z _ => Iff.rfl)
  · apply gen w hbw hwT
    intro Z hZ
    have hZT := hZ
    simp only [transversals, mem_filter, mem_powerset] at hZT
    have h1 := hZT.2 i hi
    rw [card_eq_one] at h1
    obtain ⟨b, hb⟩ := h1
    have hbZ : b ∈ binPart β Z i := by rw [hb]; exact mem_singleton_self b
    have hbi := (mem_binPart.1 hbZ)
    have hbw' : b = u ∨ b = w := (hTV b hbi.2).1 (hZT.1 hbi.1)
    constructor
    · intro hnu
      rcases hbw' with rfl | rfl
      · exact absurd hbi.1 hnu
      · exact hbi.1
    · intro hwZ huZ
      have h1 : u ∈ binPart β Z i := mem_binPart.2 ⟨huZ, hbu⟩
      have h2 : w ∈ binPart β Z i := mem_binPart.2 ⟨hwZ, hbw⟩
      rw [hb, mem_singleton] at h1 h2
      exact huw (h1.trans h2.symm)

lemma restTrans_congr {β : Fin n → Fin q} {p : ℕ} {E E' : Finset (Fin n)} {i : Fin q}
    (hagree : ∀ j, j ≠ i → binPart β E j = binPart β E' j)
    (hN : N β (p + 1) E = N β (p + 1) E') :
    restTrans β p E i = restTrans β p E' i := by
  have : (testVerts β p E).filter (fun v => β v ≠ i) =
      (testVerts β p E').filter (fun v => β v ≠ i) := by
    ext v
    simp only [mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      rw [mem_testVerts] at h1 ⊢; rwa [← hagree _ h2]
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      rw [mem_testVerts] at h1 ⊢; rwa [hagree _ h2]
  unfold restTrans
  rw [this, hN]

/-! ### Links of the residue classes are bipartite (Section 5) -/

/-- The link of an `(r-2)`-set `S`: pairs `xy` outside `S` with `S ∪ {x, y}` an edge. -/
def link (Hs : Finset (Finset (Fin n))) (S : Finset (Fin n)) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ x ∉ S ∧ y ∉ S ∧ insert x (insert y S) ∈ Hs
  symm := ⟨fun x y ⟨h1, h2, h3, h4⟩ => ⟨h1.symm, h3, h2, by rwa [insert_comm]⟩⟩
  loopless := ⟨fun x h => h.1 rfl⟩

lemma mem_family {f : Bits n} {β : Fin n → Fin q} {r : ℕ} {c : ℤ} {E : Finset (Fin n)} :
    E ∈ family f β r c ↔ E.card = r ∧ Caps β r E ∧ Tests f β r E ∧ checksum f β r E = c := by
  simp [family, mem_powersetCard]

lemma fact_le_M {β : Fin n → Fin q} {r t : ℕ} {E : Finset (Fin n)} {i : Fin q}
    (hr : 1 ≤ r) (hc : Caps β r E) (hi : load β E i = t) (ht1 : 1 ≤ t) (htr : t ≤ r) :
    t.factorial ≤ M r := by
  have hB1 : 1 ≤ Bstar r (t - 1) := by
    by_cases h0 : t - 1 = 0
    · rw [h0, Bstar_zero]; omega
    · have hmem : i ∈ N β (t - 1) E := by rw [mem_N]; omega
      exact Nat.lt_of_lt_of_le (card_pos.2 ⟨_, hmem⟩) (hc _ (mem_Icc.2 ⟨by omega, by omega⟩))
  have h1 := Lft_add_lt_M (r := r) ht1 htr
  have h2 : t.factorial ≤ R r t := by
    unfold R
    have := Nat.mul_le_mul_left (2 * t.factorial) hB1
    nlinarith
  omega

section Link
variable {f : Bits n} {β : Fin n → Fin q} {r : ℕ} {c : ℤ} {S : Finset (Fin n)}

/-- At a vertex of the link, all neighbors lie in one bin. -/
lemma link_nbrs_same_bin (hr : 2 ≤ r) (hq : q ≤ 16 * r) (hS : S.card = r - 2) {x y y' : Fin n}
    (h1 : (link (family f β r c) S).Adj x y) (h2 : (link (family f β r c) S).Adj x y') :
    β y = β y' := by
  obtain ⟨hxy, hx, hy, hE⟩ := h1
  obtain ⟨hxy', _, hy', hE'⟩ := h2
  rw [mem_family] at hE hE'
  have hD : (insert x S).card + 1 = r := by rw [card_insert_of_notMem hx]; omega
  have hyD : y ∉ insert x S := by simp [hy, Ne.symm hxy]
  have hyD' : y' ∉ insert x S := by simp [hy', Ne.symm hxy']
  rw [insert_comm] at hE hE'
  apply separation (f := f) (by omega) hq hD hyD hyD' hE.2.1 hE'.2.1
  have := hE.2.2.2; have := hE'.2.2.2
  unfold checksum at *
  omega

lemma load_insert_insert {x y : Fin n} {i : Fin q} (hx : β x = i) (hy : β y = i) (hxy : x ≠ y)
    (hxS : x ∉ S) (hyS : y ∉ S) : load β (insert x (insert y S)) i = load β S i + 2 := by
  subst hx
  rw [load_insert_eq (by simp [hxy, hxS]), ← hy, load_insert_eq hyS]

lemma binPart_insert_insert_ne {x y : Fin n} {i j : Fin q} (hx : β x = i) (hy : β y = i)
    (hj : j ≠ i) : binPart β (insert x (insert y S)) j = binPart β S j := by
  rw [binPart_insert_ne (by rw [hx]; exact Ne.symm hj),
    binPart_insert_ne (by rw [hy]; exact Ne.symm hj)]

lemma binPart_insert_insert_eq {x y : Fin n} {i : Fin q} (hx : β x = i) (hy : β y = i) :
    binPart β (insert x (insert y S)) i = insert x (insert y (binPart β S i)) := by
  subst hx
  rw [binPart_insert_eq, ← hy, binPart_insert_eq]

/-- The edges of a link inside one bin admit a proper 2-coloring (Sections 2, 3 and 5). -/
lemma link_bin_coloring (hr : 2 ≤ r) (i : Fin q) :
    ∃ cl : Fin n → ZMod 2, ∀ x y, (link (family f β r c) S).Adj x y → β x = i → β y = i →
      cl x ≠ cl y := by
  by_cases hex : ∃ x0 y0, (link (family f β r c) S).Adj x0 y0 ∧ β x0 = i ∧ β y0 = i
  swap
  · refine ⟨0, fun x y hxy hx hy => absurd ⟨x, y, hxy, hx, hy⟩ hex⟩
  obtain ⟨x0, y0, ⟨hxy0, hx0S, hy0S, hE0⟩, hx0, hy0⟩ := hex
  rw [mem_family] at hE0
  obtain ⟨hE0card, hE0caps, _, hE0c⟩ := hE0
  set E0 := insert x0 (insert y0 S) with hE0def
  set t := load β E0 i with ht
  have htS : t = load β S i + 2 := load_insert_insert hx0 hy0 hxy0 hx0S hy0S
  have htr : t ≤ r := by rw [← hE0card]; exact load_le_card _ _ _
  have hfactM : t.factorial ≤ M r := fact_le_M (by omega) hE0caps rfl (by omega) htr
  let Bf : ℕ → Fin n → ZMod 2 := fun p v =>
    ∑ Z ∈ restTrans β p E0 i, f p (digit f β p E0) (insert v Z)
  refine ⟨col (binPart β S i) Bf, ?_⟩
  intro x y hadj hx hy
  obtain ⟨hxy, hxS, hyS, hE⟩ := hadj
  rw [mem_family] at hE
  obtain ⟨hEcard, hEcaps, hEtests, hEc⟩ := hE
  set E := insert x (insert y S) with hEdef
  have hagree : ∀ j, j ≠ i → binPart β E j = binPart β E0 j := by
    intro j hj
    rw [binPart_insert_insert_ne hx hy hj, binPart_insert_insert_ne hx0 hy0 hj]
  have hload : load β E i = t := by
    rw [load_insert_insert hx hy hxy hxS hyS, htS]
  have hN : ∀ s, N β s E = N β s E0 := N_congr hagree (hload.trans ht)
  have hHeq : H β r E = H β r E0 := by simp only [H, hN]
  have hhigh : highG f β r t E = highG f β r t E0 := by
    apply highG_congr
    intro p hp
    exact digit_congr_off hagree (by omega) (by omega)
  have hVdiff : V f β r E - V f β r E0 = (lowG f β t E : ℤ) - lowG f β t E0 := by
    unfold V
    rw [hHeq, G_split f β htr E, G_split f β htr E0, hhigh]
    simp only [hN]
    push_cast; ring
  have hlowEq : lowG f β t E = lowG f β t E0 := by
    have hmod : ((lowG f β t E : ℤ) - lowG f β t E0) % (M r : ℤ) = 0 := by
      rw [← hVdiff, Int.sub_emod]
      unfold checksum at hEc hE0c
      rw [hEc, hE0c]; simp
    have h1 := lowG_lt f β t E
    have h2 := lowG_lt f β t E0
    have hdvd := Int.dvd_of_emod_eq_zero hmod
    obtain ⟨k, hk⟩ := hdvd
    have hM : (t.factorial : ℤ) ≤ M r := by exact_mod_cast hfactM
    have hk0 : k = 0 := by
      by_contra hk0
      rcases lt_or_gt_of_ne hk0 with hneg | hpos
      · have : (M r : ℤ) * k ≤ -(M r : ℤ) := by nlinarith
        have : (lowG f β t E : ℤ) < t.factorial := by exact_mod_cast h1
        have : (lowG f β t E0 : ℤ) < t.factorial := by exact_mod_cast h2
        have : (0 : ℤ) ≤ lowG f β t E := by positivity
        have : (0 : ℤ) ≤ lowG f β t E0 := by positivity
        linarith
      · have : (M r : ℤ) * k ≥ (M r : ℤ) := by nlinarith
        have : (lowG f β t E : ℤ) < t.factorial := by exact_mod_cast h1
        have : (lowG f β t E0 : ℤ) < t.factorial := by exact_mod_cast h2
        have : (0 : ℤ) ≤ lowG f β t E := by positivity
        have : (0 : ℤ) ≤ lowG f β t E0 := by positivity
        linarith
    rw [hk0, mul_zero] at hk
    omega
  have hlowDig : ∀ p ∈ Ico 1 t, digit f β p E = digit f β p E0 :=
    fact_digits_inj (fun p => digit f β p E) (fun p => digit f β p E0)
      (fun p => digit_le f β p E) (fun p => digit_le f β p E0) t hlowEq
  -- condition (1) inside bin `i`
  have hF : binPart β E i = insert x (insert y (binPart β S i)) := binPart_insert_insert_eq hx hy
  have hxS' : x ∉ binPart β S i := fun h => hxS (mem_binPart.1 h).1
  have hyS' : y ∉ binPart β S i := fun h => hyS (mem_binPart.1 h).1
  apply col_ne _ _ hxS' hyS' hxy
  rw [← hF]
  intro u hu w hw huw hcons
  set p := rk (binPart β E i) u + 1 with hp
  have hrw : rk (binPart β E i) w = p := rk_succ_of_consec hu huw hcons
  have hpt : p < t := by
    have := rk_lt_card hw
    unfold load at hload
    omega
  have hiN : i ∈ N β (p + 1) E := by rw [mem_N, hload]; omega
  have hpI : p ∈ Icc 1 (r - 1) := mem_Icc.2 ⟨by omega, by omega⟩
  have hpass := pass_digit (hEtests p hpI ⟨i, hiN⟩)
  have hsum := hpass.2
  rw [transversal_sum_split (by omega) hiN hu hw (by omega) hrw] at hsum
  rw [restTrans_congr hagree (hN (p + 1)), hlowDig p (mem_Ico.2 ⟨by omega, hpt⟩)] at hsum
  exact hsum

/-- **Section 5.** Every link of an `(r-2)`-set in a residue class is bipartite. -/
theorem link_colorable (hr : 2 ≤ r) (hq : q ≤ 16 * r) (hS : S.card = r - 2) :
    (link (family f β r c) S).Colorable 2 := by
  classical
  set L := link (family f β r c) S
  choose cb hcb using fun i => link_bin_coloring (f := f) (β := β) (c := c) (S := S) hr i
  let C : Fin n → ZMod 2 := fun x =>
    if h : ∃ y, L.Adj x y ∧ β y ≠ β x then (if β x < β h.choose then 0 else 1) else cb (β x) x
  have hsame : ∀ {x y y'}, L.Adj x y → L.Adj x y' → β y = β y' :=
    fun h1 h2 => link_nbrs_same_bin hr hq hS h1 h2
  have hvalid : ∀ {x y}, L.Adj x y → C x ≠ C y := by
    intro x y hxy
    by_cases hb : β x = β y
    · have hnx : ¬ ∃ y', L.Adj x y' ∧ β y' ≠ β x := by
        rintro ⟨y', h1, h2⟩; exact h2 ((hsame hxy h1).symm.trans hb.symm)
      have hny : ¬ ∃ x', L.Adj y x' ∧ β x' ≠ β y := by
        rintro ⟨x', h1, h2⟩; exact h2 ((hsame hxy.symm h1).symm.trans hb)
      simp only [C, hnx, hny, ↓reduceDIte]
      rw [← hb]; exact hcb (β x) x y hxy rfl hb.symm
    · have hx : ∃ y', L.Adj x y' ∧ β y' ≠ β x := ⟨y, hxy, Ne.symm hb⟩
      have hy : ∃ x', L.Adj y x' ∧ β x' ≠ β y := ⟨x, hxy.symm, hb⟩
      have e1 : β hx.choose = β y := hsame hx.choose_spec.1 hxy
      have e2 : β hy.choose = β x := hsame hy.choose_spec.1 hxy.symm
      simp only [C, hx, hy, ↓reduceDIte, e1, e2]
      rcases lt_or_gt_of_ne hb with h | h
      · simp [h, not_lt.2 h.le]
      · simp [h, not_lt.2 h.le]
  have := (SimpleGraph.Coloring.mk C hvalid).colorable
  rwa [ZMod.card] at this

end Link

end Construction

/-! ## Section 5: the averaging argument -/

section Count
variable {n r q : ℕ}

/-- The finite space of bit tables: `g (p, a, Z)` for positions `p < r`, indices `a < r`. -/
abbrev Omega (n r : ℕ) := Fin r × Fin r × Finset (Fin n) → ZMod 2

/-- A bit table as a function on all indices (zero outside the relevant range). -/
def fext (g : Omega n r) : Bits n := fun p a Z =>
  if h : p < r ∧ a < r then g (⟨p, h.1⟩, ⟨a, h.2⟩, Z) else 0

lemma fext_add (g h : Omega n r) (p a : ℕ) (Z : Finset (Fin n)) :
    fext (g + h) p a Z = fext g p a Z + fext h p a Z := by
  unfold fext; split_ifs <;> simp

/-- The vector of the `p + 1` parities at position `p`, as an additive map of the bit table. -/
def phi (β : Fin n → Fin q) (p : ℕ) (E : Finset (Fin n)) :
    Omega n r →+ (Fin (p + 1) → ZMod 2) where
  toFun g a := ∑ Z ∈ transversals β p E, fext g p a Z
  map_zero' := by ext a; simp [fext]
  map_add' g h := by ext a; simp [fext_add, sum_add_distrib]

lemma transversals_nonempty (β : Fin n → Fin q) (p : ℕ) (E : Finset (Fin n)) :
    (transversals β p E).Nonempty := by
  refine ⟨(testVerts β p E).filter (fun v => pos β E v = p - 1), ?_⟩
  simp only [transversals, mem_filter, mem_powerset]
  refine ⟨filter_subset _ _, ?_⟩
  intro j hj
  have hload := mem_N.1 hj
  have : binPart β ((testVerts β p E).filter (fun v => pos β E v = p - 1)) j =
      (binPart β E j).filter (fun v => rk (binPart β E j) v = p - 1) := by
    ext v
    simp only [mem_binPart, mem_filter]
    constructor
    · rintro ⟨⟨hT, hpos⟩, hβ⟩
      subst hβ
      exact ⟨mem_binPart.1 (mem_testVerts.1 hT).1, hpos⟩
    · rintro ⟨⟨hE, hβ⟩, hrk⟩
      subst hβ
      refine ⟨⟨mem_testVerts.2 ⟨mem_binPart.2 ⟨hE, rfl⟩, hload, Or.inl hrk⟩, hrk⟩, rfl⟩
  rw [this]
  exact card_filter_rk_eq_one _ (by unfold load at hload; omega)

lemma card_fail_mul (β : Fin n → Fin q) {p : ℕ} (hpr : p < r)
    (E : Finset (Fin n)) (hN : (N β (p + 1) E).Nonempty) :
    (univ.filter (fun g : Omega n r => ¬ (passSet (fext g) β p E).Nonempty)).card * 2 ^ (p + 1)
      = Fintype.card (Omega n r) := by
  set φ : Omega n r →+ (Fin (p + 1) → ZMod 2) := phi β p E
  have hset : univ.filter (fun g : Omega n r => ¬ (passSet (fext g) β p E).Nonempty) =
      univ.filter (fun g => φ g = 0) := by
    ext g
    rw [mem_filter, mem_filter]
    simp only [mem_univ, true_and]
    rw [not_nonempty_iff_eq_empty, passSet, filter_eq_empty_iff, funext_iff]
    have h01 : ∀ x : ZMod 2, ¬ x = 1 ↔ x = 0 := by decide
    constructor
    · intro h a
      have := h (mem_range.2 a.isLt)
      simp only [Pass, not_and] at this
      change ∑ Z ∈ transversals β p E, fext g p a Z = 0
      exact (h01 _).1 (this hN)
    · intro h a ha hpass
      have := h ⟨a, mem_range.1 ha⟩
      change ∑ Z ∈ transversals β p E, fext g p a Z = 0 at this
      have h2 := hpass.2
      rw [this] at h2
      exact absurd h2 (by decide)
  obtain ⟨Z0, hZ0⟩ := transversals_nonempty β p E
  have hsurj : ∀ s : Fin (p + 1) → ZMod 2, s ∈ Set.range φ := by
    intro s
    refine ⟨fun x => if x.2.2 = Z0 ∧ x.1.val = p then
      (if h : x.2.1.val < p + 1 then s ⟨x.2.1.val, h⟩ else 0) else 0, ?_⟩
    ext a
    have ha : a.val < r := by have := a.isLt; omega
    simp only [φ, phi, AddMonoidHom.coe_mk, ZeroHom.coe_mk, fext, hpr, ha, and_self,
      ↓reduceDIte, and_true, a.isLt]
    rw [sum_ite_eq' _ Z0, iteT hZ0]
  have hcard : Fintype.card (Omega n r) =
      ∑ s : Fin (p + 1) → ZMod 2, (univ.filter (fun g => φ g = s)).card := by
    rw [← card_univ]
    exact card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
  rw [hcard, hset]
  rw [sum_congr rfl (fun s _ => AddMonoidHom.card_fiber_eq_of_mem_range φ (hsurj s) (hsurj 0))]
  rw [sum_const, card_univ, smul_eq_mul]
  simp [ZMod.card, mul_comm]

lemma geom_half (m : ℕ) : ∑ p ∈ Icc 1 m, (1 / 2 : ℚ) ^ (p + 1) = 1 / 2 - (1 / 2) ^ (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_Icc_succ_top (by omega), ih]; ring

lemma geom_half' (m : ℕ) : ∑ p ∈ Icc 1 m, (1 / 2 : ℚ) ^ p = 1 - (1 / 2) ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_Icc_succ_top (by omega), ih]; ring

lemma geom_half_mul (m : ℕ) :
    ∑ p ∈ Icc 1 m, (p : ℚ) * (1 / 2 : ℚ) ^ p = 2 - (m + 2) * (1 / 2) ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_Icc_succ_top (by omega), ih]; push_cast; ring

/-- Conditionally on the bins, at least half of all bit tables pass the tests (Section 3). -/
lemma tests_count (β : Fin n → Fin q) (E : Finset (Fin n)) :
    Fintype.card (Omega n r) ≤ 2 * (univ.filter (fun g : Omega n r => Tests (fext g) β r E)).card := by
  set bad := univ.filter (fun g : Omega n r => ¬ Tests (fext g) β r E)
  set F : ℕ → Finset (Omega n r) := fun p => univ.filter (fun g : Omega n r =>
    (N β (p + 1) E).Nonempty ∧ ¬ (passSet (fext g) β p E).Nonempty)
  have hsub : bad ⊆ (Icc 1 (r - 1)).biUnion F := by
    intro g hg
    simp only [bad, mem_filter, mem_univ, true_and, Tests, not_forall] at hg
    obtain ⟨p, hp, hN, hpass⟩ := hg
    exact mem_biUnion.2 ⟨p, hp, mem_filter.2 ⟨mem_univ _, hN, hpass⟩⟩
  have hF : ∀ p ∈ Icc 1 (r - 1), (F p).card * 2 ^ (p + 1) ≤ Fintype.card (Omega n r) := by
    intro p hp
    have hp' := mem_Icc.1 hp
    by_cases hN : (N β (p + 1) E).Nonempty
    · have : F p = univ.filter (fun g : Omega n r => ¬ (passSet (fext g) β p E).Nonempty) := by
        ext g; simp [F, hN]
      rw [this, card_fail_mul β (by omega) E hN]
    · have : F p = ∅ := by ext g; simp [F, hN]
      simp [this]
  have hbad : (bad.card : ℚ) * 2 ≤ Fintype.card (Omega n r) := by
    have h1 : (bad.card : ℚ) ≤ ∑ p ∈ Icc 1 (r - 1), ((F p).card : ℚ) := by
      exact_mod_cast (card_le_card hsub).trans card_biUnion_le
    have h2 : ∀ p ∈ Icc 1 (r - 1), ((F p).card : ℚ) ≤
        (Fintype.card (Omega n r) : ℚ) * (1 / 2) ^ (p + 1) := by
      intro p hp
      have := hF p hp
      rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      exact_mod_cast this
    have h3 := sum_le_sum h2
    rw [← mul_sum, geom_half] at h3
    have : (0 : ℚ) ≤ (1 / 2) ^ (r - 1 + 1) := by positivity
    have h0 : (0 : ℚ) ≤ Fintype.card (Omega n r) := by positivity
    nlinarith
  have hbad' : bad.card * 2 ≤ Fintype.card (Omega n r) := by exact_mod_cast hbad
  have hsplit : (univ.filter (fun g : Omega n r => Tests (fext g) β r E)).card + bad.card =
      Fintype.card (Omega n r) := by
    rw [← card_univ]; exact card_filter_add_card_filter_not _
  omega

/-! ### The caps (Markov's inequality) -/

lemma card_prescribed (J : Finset (Fin n)) (i : Fin q) :
    (univ.filter (fun β : Fin n → Fin q => ∀ v ∈ J, β v = i)).card = q ^ (n - J.card) := by
  have : univ.filter (fun β : Fin n → Fin q => ∀ v ∈ J, β v = i) =
      Fintype.piFinset (fun v => if v ∈ J then ({i} : Finset (Fin q)) else univ) := by
    ext β
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h v
      by_cases hv : v ∈ J
      · rw [iteT hv]; exact mem_singleton.2 (h v hv)
      · rw [iteF hv]; exact mem_univ _
    · intro h v hv
      have := h v
      rw [iteT hv] at this
      exact mem_singleton.1 this
  rw [this, Fintype.card_piFinset]
  rw [show (∏ v, (if v ∈ J then ({i} : Finset (Fin q)) else univ).card) =
      ∏ v, (if v ∈ J then 1 else q) from prod_congr rfl (fun v _ => by split_ifs <;> simp)]
  rw [prod_ite]
  simp only [prod_const_one, prod_const, one_mul]
  rw [show (univ.filter (fun v => v ∉ J)) = Jᶜ by ext; simp, card_compl, Fintype.card_fin]

lemma choose_load_eq (β : Fin n → Fin q) (E : Finset (Fin n)) (i : Fin q) (j : ℕ) :
    (load β E i).choose j =
      ((powersetCard j E).filter (fun J => ∀ v ∈ J, β v = i)).card := by
  unfold load
  rw [← card_powersetCard]
  congr 1
  ext J
  simp only [mem_powersetCard, mem_filter, binPart]
  constructor
  · rintro ⟨hJ, hc⟩
    refine ⟨⟨fun v hv => (mem_filter.1 (hJ hv)).1, hc⟩, fun v hv => (mem_filter.1 (hJ hv)).2⟩
  · rintro ⟨⟨hJ, hc⟩, h⟩
    exact ⟨fun v hv => mem_filter.2 ⟨hJ hv, h v hv⟩, hc⟩

lemma card_N_le_sum_choose (β : Fin n → Fin q) (E : Finset (Fin n)) (j : ℕ) :
    (N β j E).card ≤ ∑ i, (load β E i).choose j := by
  calc (N β j E).card = ∑ i ∈ N β j E, 1 := by simp
    _ ≤ ∑ i ∈ N β j E, (load β E i).choose j := by
        apply sum_le_sum; intro i hi; exact Nat.choose_pos (mem_N.1 hi)
    _ ≤ ∑ i, (load β E i).choose j := sum_le_sum_of_subset (subset_univ _)

lemma sum_card_N_le (E : Finset (Fin n)) (j : ℕ) :
    ∑ β : Fin n → Fin q, (N β j E).card ≤ q * (E.card.choose j * q ^ (n - j)) := by
  calc ∑ β : Fin n → Fin q, (N β j E).card
      ≤ ∑ β : Fin n → Fin q, ∑ i, (load β E i).choose j :=
        sum_le_sum (fun β _ => card_N_le_sum_choose β E j)
    _ = ∑ i : Fin q, ∑ J ∈ powersetCard j E,
          (univ.filter (fun β : Fin n → Fin q => ∀ v ∈ J, β v = i)).card := by
        rw [sum_comm]
        apply sum_congr rfl; intro i _
        simp only [choose_load_eq, card_filter]
        rw [sum_comm]
    _ = ∑ i : Fin q, ∑ J ∈ powersetCard j E, q ^ (n - j) := by
        apply sum_congr rfl; intro i _
        apply sum_congr rfl; intro J hJ
        rw [card_prescribed, (mem_powersetCard.1 hJ).2]
    _ = q * (E.card.choose j * q ^ (n - j)) := by
        simp [sum_const, card_powersetCard]

lemma key_ineq {r j : ℕ} (hj : j ≤ r) :
    4 * r * r.choose j * 4 * 2 ^ j ≤ (4 * r) ^ j * (Bstar r j + 1) := by
  have hd : 0 < 2 ^ j * j.factorial := by positivity
  have hB : Bstar r j = 16 * r / (2 ^ j * j.factorial) := by simp [Bstar, hj]
  have h1 : 16 * r < (Bstar r j + 1) * (2 ^ j * j.factorial) := by
    rw [hB, add_mul, one_mul]
    exact Nat.lt_div_mul_add hd
  have h2 : r.choose j * j.factorial ≤ r ^ j := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow r j
  apply Nat.le_of_mul_le_mul_right _ hd
  calc 4 * r * r.choose j * 4 * 2 ^ j * (2 ^ j * j.factorial)
      = 16 * r * (r.choose j * j.factorial) * (2 ^ j * 2 ^ j) := by ring
    _ ≤ 16 * r * r ^ j * (2 ^ j * 2 ^ j) := by gcongr
    _ = (4 * r) ^ j * (16 * r) := by
        rw [mul_pow, show (4 : ℕ) ^ j = 2 ^ j * 2 ^ j by rw [← mul_pow]; norm_num]; ring
    _ ≤ (4 * r) ^ j * ((Bstar r j + 1) * (2 ^ j * j.factorial)) := by gcongr
    _ = (4 * r) ^ j * (Bstar r j + 1) * (2 ^ j * j.factorial) := by ring

lemma bad_level_count {E : Finset (Fin n)} (hE : E.card = r) (hrn : r ≤ n) {j : ℕ}
    (hj : j ∈ Icc 1 r) :
    (univ.filter (fun β : Fin n → Fin (4 * r) => Bstar r j < (N β j E).card)).card * (4 * 2 ^ j)
      ≤ (4 * r) ^ n := by
  have hj' := mem_Icc.1 hj
  set bad := univ.filter (fun β : Fin n → Fin (4 * r) => Bstar r j < (N β j E).card)
  have hmarkov : bad.card * (Bstar r j + 1) ≤ ∑ β : Fin n → Fin (4 * r), (N β j E).card := by
    calc bad.card * (Bstar r j + 1) = ∑ β ∈ bad, (Bstar r j + 1) := by simp
      _ ≤ ∑ β ∈ bad, (N β j E).card := by
          apply sum_le_sum; intro β hβ; exact (mem_filter.1 hβ).2
      _ ≤ ∑ β : Fin n → Fin (4 * r), (N β j E).card :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have hsum := sum_card_N_le (q := 4 * r) E j
  rw [hE] at hsum
  have hkey := key_ineq (r := r) hj'.2
  have hpow : (4 * r) ^ n = (4 * r) ^ j * (4 * r) ^ (n - j) := by
    rw [← pow_add]; congr 1; omega
  apply Nat.le_of_mul_le_mul_right _ (show 0 < Bstar r j + 1 by omega)
  calc bad.card * (4 * 2 ^ j) * (Bstar r j + 1)
      = (bad.card * (Bstar r j + 1)) * (4 * 2 ^ j) := by ring
    _ ≤ (4 * r * (r.choose j * (4 * r) ^ (n - j))) * (4 * 2 ^ j) := by
        exact Nat.mul_le_mul_right _ (hmarkov.trans hsum)
    _ = (4 * r * r.choose j * 4 * 2 ^ j) * (4 * r) ^ (n - j) := by ring
    _ ≤ ((4 * r) ^ j * (Bstar r j + 1)) * (4 * r) ^ (n - j) := by gcongr
    _ = (4 * r) ^ n * (Bstar r j + 1) := by rw [hpow]; ring

/-- At least three quarters of the bin assignments meet all caps. -/
lemma caps_count {E : Finset (Fin n)} (hE : E.card = r) (hrn : r ≤ n) :
    3 * Fintype.card (Fin n → Fin (4 * r)) ≤
      4 * (univ.filter (fun β : Fin n → Fin (4 * r) => Caps β r E)).card := by
  set bad := univ.filter (fun β : Fin n → Fin (4 * r) => ¬ Caps β r E)
  set F : ℕ → Finset (Fin n → Fin (4 * r)) :=
    fun j => univ.filter (fun β : Fin n → Fin (4 * r) => Bstar r j < (N β j E).card)
  have hsub : bad ⊆ (Icc 1 r).biUnion F := by
    intro β hβ
    simp only [bad, mem_filter, mem_univ, true_and, Caps, not_forall, not_le] at hβ
    obtain ⟨j, hj, h⟩ := hβ
    exact mem_biUnion.2 ⟨j, hj, mem_filter.2 ⟨mem_univ _, h⟩⟩
  have hcard : Fintype.card (Fin n → Fin (4 * r)) = (4 * r) ^ n := by simp
  have hbad : (bad.card : ℚ) * 4 ≤ (4 * r : ℚ) ^ n := by
    have h1 : (bad.card : ℚ) ≤ ∑ j ∈ Icc 1 r, ((F j).card : ℚ) := by
      exact_mod_cast (card_le_card hsub).trans card_biUnion_le
    have h2 : ∀ j ∈ Icc 1 r, ((F j).card : ℚ) ≤ ((4 * r : ℚ) ^ n / 4) * (1 / 2) ^ j := by
      intro j hj
      have := bad_level_count hE hrn hj
      have e : ((4 * r : ℚ) ^ n / 4) * (1 / 2) ^ j = (4 * r : ℚ) ^ n / (4 * 2 ^ j) := by
        rw [one_div, inv_pow]; field_simp
      rw [e, le_div_iff₀ (by positivity)]
      exact_mod_cast this
    have h3 := sum_le_sum h2
    rw [← mul_sum, geom_half'] at h3
    have : (0 : ℚ) ≤ (1 / 2) ^ r := by positivity
    have h0 : (0 : ℚ) ≤ (4 * r : ℚ) ^ n := by positivity
    nlinarith
  have hbad' : bad.card * 4 ≤ (4 * r) ^ n := by exact_mod_cast hbad
  have hsplit : (univ.filter (fun β : Fin n → Fin (4 * r) => Caps β r E)).card + bad.card =
      (4 * r) ^ n := by
    rw [← hcard, ← card_univ]; exact card_filter_add_card_filter_not _
  rw [hcard]
  omega

/-! ### The size of the modulus -/

lemma R_le (r t : ℕ) (ht : 1 ≤ t) :
    (R r t : ℚ) ≤ r * (64 * t + 8) * (1 / 2) ^ t := by
  have h1 : t.factorial * Bstar r (t - 1) * 2 ^ (t - 1) ≤ 16 * r * t := by
    by_cases h : t - 1 ≤ r
    · have hB : Bstar r (t - 1) = 16 * r / (2 ^ (t - 1) * (t - 1).factorial) := by
        simp [Bstar, h]
      have hdiv := Nat.div_mul_le_self (16 * r) (2 ^ (t - 1) * (t - 1).factorial)
      rw [← hB] at hdiv
      have hf : t.factorial = t * (t - 1).factorial := (Nat.mul_factorial_pred (by omega)).symm
      calc t.factorial * Bstar r (t - 1) * 2 ^ (t - 1)
          = t * (Bstar r (t - 1) * (2 ^ (t - 1) * (t - 1).factorial)) := by rw [hf]; ring
        _ ≤ t * (16 * r) := Nat.mul_le_mul_left _ hdiv
        _ = 16 * r * t := by ring
    · simp [Bstar, h]
  have h2 : (t + 1).factorial * Bstar r (t + 1) * 2 ^ (t + 1) ≤ 16 * r := by
    by_cases h : t + 1 ≤ r
    · have hB : Bstar r (t + 1) = 16 * r / (2 ^ (t + 1) * (t + 1).factorial) := by
        simp [Bstar, h]
      have hdiv := Nat.div_mul_le_self (16 * r) (2 ^ (t + 1) * (t + 1).factorial)
      rw [← hB] at hdiv
      calc (t + 1).factorial * Bstar r (t + 1) * 2 ^ (t + 1)
          = Bstar r (t + 1) * (2 ^ (t + 1) * (t + 1).factorial) := by ring
        _ ≤ 16 * r := hdiv
    · simp [Bstar, h]
  have h1q : ((t.factorial * Bstar r (t - 1) : ℕ) : ℚ) ≤ 32 * r * t * (1 / 2) ^ t := by
    have : (2 : ℚ) ^ t = 2 * 2 ^ (t - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity), this]
    have h1' : ((t.factorial * Bstar r (t - 1) * 2 ^ (t - 1) : ℕ) : ℚ) ≤ 16 * r * t := by
      exact_mod_cast h1
    push_cast at h1' ⊢
    nlinarith
  have h2q : (((t + 1).factorial * Bstar r (t + 1) : ℕ) : ℚ) ≤ 8 * r * (1 / 2) ^ t := by
    have : (2 : ℚ) ^ (t + 1) = 2 * 2 ^ t := by rw [pow_succ']
    rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    have h2' : (((t + 1).factorial * Bstar r (t + 1) * 2 ^ (t + 1) : ℕ) : ℚ) ≤ 16 * r := by
      exact_mod_cast h2
    push_cast at h2' ⊢
    rw [this] at h2'
    nlinarith
  unfold R
  push_cast at h1q h2q ⊢
  nlinarith

lemma M_le (r : ℕ) : M r ≤ 273 * r := by
  have hM : (M r : ℚ) = ∑ t ∈ Icc 1 r, (2 * (R r t : ℚ) + 1) := by
    unfold M Lft
    rw [show Ico 1 (r + 1) = Icc 1 r by ext; simp]
    push_cast; rfl
  have hb : ∀ t ∈ Icc 1 r, (2 * (R r t : ℚ) + 1) ≤
      (128 * r) * ((t : ℚ) * (1 / 2) ^ t) + (16 * r) * (1 / 2) ^ t + 1 := by
    intro t ht
    have := R_le r t (mem_Icc.1 ht).1
    nlinarith
  have h := sum_le_sum hb
  have e1 : ∑ t ∈ Icc 1 r, ((128 * r : ℚ) * ((t : ℚ) * (1 / 2) ^ t) + (16 * r) * (1 / 2) ^ t + 1)
      = (128 * r) * (2 - (r + 2) * (1 / 2) ^ r) + (16 * r) * (1 - (1 / 2) ^ r) + r := by
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, geom_half_mul, geom_half']
    simp
  rw [e1] at h
  have h0 : (0 : ℚ) ≤ (1 / 2) ^ r := by positivity
  have hr0 : (0 : ℚ) ≤ r := by positivity
  have : (M r : ℚ) ≤ 273 * r := by
    rw [hM]; nlinarith [mul_nonneg hr0 h0, mul_nonneg (mul_nonneg hr0 hr0) h0]
  exact_mod_cast this

lemma M_pos {r : ℕ} (hr : 1 ≤ r) : 0 < M r := by
  have := Lft_add_lt_M (r := r) (t := 1) le_rfl hr
  omega

end Count

/-! ## The main theorem -/

/-- **Main theorem (PROOF.md).** For all `n ≥ r ≥ 2` there is an `r`-uniform hypergraph on the
vertex set `Fin n`, all of whose links of `(r-2)`-sets are bipartite, with at least
`binom(n, r) / (728 r)` edges. -/
theorem exists_bipartite_links (n r : ℕ) (hr : 2 ≤ r) (hrn : r ≤ n) :
    ∃ Hs : Finset (Finset (Fin n)), (∀ E ∈ Hs, E.card = r) ∧
      (∀ S : Finset (Fin n), S.card = r - 2 → (link Hs S).Colorable 2) ∧
      n.choose r ≤ 728 * r * Hs.card := by
  classical
  -- eligible sets for a choice of bins and bits
  let A : (Fin n → Fin (4 * r)) × Omega n r → Finset (Finset (Fin n)) := fun x =>
    (powersetCard r univ).filter (fun E => Caps x.1 r E ∧ Tests (fext x.2) x.1 r E)
  -- double counting
  have hper : ∀ E ∈ powersetCard r (univ : Finset (Fin n)),
      3 * (Fintype.card (Fin n → Fin (4 * r)) * Fintype.card (Omega n r)) ≤
        8 * (univ.filter (fun x : (Fin n → Fin (4 * r)) × Omega n r =>
          Caps x.1 r E ∧ Tests (fext x.2) x.1 r E)).card := by
    intro E hE
    have hEc := (mem_powersetCard.1 hE).2
    have hcaps := caps_count hEc hrn
    have hsplit : (univ.filter (fun x : (Fin n → Fin (4 * r)) × Omega n r =>
          Caps x.1 r E ∧ Tests (fext x.2) x.1 r E)).card =
        ∑ β ∈ univ.filter (fun β : Fin n → Fin (4 * r) => Caps β r E),
          (univ.filter (fun g : Omega n r => Tests (fext g) β r E)).card := by
      rw [card_filter, ← univ_product_univ, sum_product]
      rw [sum_filter]
      apply sum_congr rfl; intro β _
      by_cases hβ : Caps β r E
      · rw [iteT hβ, card_filter]
        apply sum_congr rfl; intro g _
        by_cases hg : Tests (fext g) β r E
        · rw [iteT ⟨hβ, hg⟩, iteT hg]
        · rw [iteF (fun h => hg h.2), iteF hg]
      · rw [iteF hβ]
        apply sum_eq_zero; intro g _
        exact iteF (fun h => hβ h.1) _ _
    have htests : ∀ β ∈ univ.filter (fun β : Fin n → Fin (4 * r) => Caps β r E),
        Fintype.card (Omega n r) ≤
          2 * (univ.filter (fun g : Omega n r => Tests (fext g) β r E)).card :=
      fun β _ => tests_count β E
    have h2 := sum_le_sum htests
    rw [sum_const, smul_eq_mul, ← mul_sum, ← hsplit] at h2
    nlinarith
  have htot : (univ : Finset ((Fin n → Fin (4 * r)) × Omega n r)).card *
      (3 * n.choose r) ≤ ∑ x : (Fin n → Fin (4 * r)) × Omega n r, 8 * (A x).card := by
    have : ∑ x : (Fin n → Fin (4 * r)) × Omega n r, (A x).card =
        ∑ E ∈ powersetCard r (univ : Finset (Fin n)),
          (univ.filter (fun x : (Fin n → Fin (4 * r)) × Omega n r =>
            Caps x.1 r E ∧ Tests (fext x.2) x.1 r E)).card := by
      rw [sum_congr rfl (fun x _ => card_filter _ _), sum_comm]
      apply sum_congr rfl; intro E _; rw [card_filter]
    rw [← mul_sum, this]
    have h := sum_le_sum hper
    rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul] at h
    rw [card_univ, Fintype.card_prod]
    rw [← mul_sum] at h
    linarith
  obtain ⟨⟨β, g⟩, -, hx⟩ : ∃ x ∈ (univ : Finset ((Fin n → Fin (4 * r)) × Omega n r)),
      3 * n.choose r ≤ 8 * (A x).card := by
    by_contra hcon
    simp only [mem_univ, true_and, not_exists, not_le] at hcon
    have := sum_lt_sum_of_nonempty ⟨(fun _ => (⟨0, by omega⟩ : Fin (4 * r)), 0), mem_univ _⟩
      (fun x _ => hcon x)
    rw [sum_const, smul_eq_mul] at this
    omega
  -- pigeonhole over the residues of the checksum
  set f := fext g
  have hMpos : 0 < M r := M_pos (by omega)
  have hmaps : ∀ E ∈ A (β, g), checksum f β r E ∈ Ico (0 : ℤ) (M r) := by
    intro E _
    unfold checksum
    exact mem_Ico.2 ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
  have hIco : (Ico (0 : ℤ) (M r)).card = M r := by simp
  obtain ⟨c, -, hc⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to hmaps
    (nonempty_Ico.2 (by omega)) (b := ((A (β, g)).card : ℚ) / M r)
    (by rw [hIco, nsmul_eq_mul]; rw [mul_div_cancel₀]; exact_mod_cast hMpos.ne')
  have hfam : (A (β, g)).filter (fun E => checksum f β r E = c) = family f β r c := by
    ext E; simp [A, family, and_assoc, f]
  rw [hfam] at hc
  refine ⟨family f β r c, fun E hE => (mem_family.1 hE).1, ?_, ?_⟩
  · intro S hS
    exact link_colorable hr (by omega) hS
  · have hc' : (A (β, g)).card ≤ M r * (family f β r c).card := by
      rw [div_le_iff₀ (by exact_mod_cast hMpos)] at hc
      exact_mod_cast (by linarith : ((A (β, g)).card : ℚ) ≤ (M r : ℚ) * (family f β r c).card)
    have hM := M_le r
    have : M r * (family f β r c).card ≤ 273 * r * (family f β r c).card :=
      Nat.mul_le_mul_right _ hM
    have e : 3 * (728 * r * (family f β r c).card) = 8 * (273 * r * (family f β r c).card) := by
      ring
    omega

/-! ## Consequence: no copy of `F^{(r)}` for any non-bipartite `F` -/

/-- `Hs` contains a copy of the augmentation `F^{(r)}` (the graph `F` with the same `r - 2` new
vertices adjoined to every edge): the vertices of `F` and the `r - 2` stem vertices are mapped
injectively into `Fin n`, and the image of every edge of `F` together with the stem is an edge
of `Hs`. -/
def ContainsAugmentation {n : ℕ} (Hs : Finset (Finset (Fin n))) (r : ℕ) {W : Type*}
    (F : SimpleGraph W) : Prop :=
  ∃ φ : W ⊕ Fin (r - 2) → Fin n, Function.Injective φ ∧
    ∀ u v, F.Adj u v →
      insert (φ (Sum.inl u)) (insert (φ (Sum.inl v)) (univ.image (fun s => φ (Sum.inr s)))) ∈ Hs

/-- If all links of `(r-2)`-sets are bipartite, no non-bipartite `F` has its augmentation
`F^{(r)}` in `Hs`. -/
theorem not_containsAugmentation {n r : ℕ} {Hs : Finset (Finset (Fin n))}
    (hlink : ∀ S : Finset (Fin n), S.card = r - 2 → (link Hs S).Colorable 2)
    {W : Type*} (F : SimpleGraph W) (hF : ¬ F.Colorable 2) : ¬ ContainsAugmentation Hs r F := by
  rintro ⟨φ, hinj, hadj⟩
  set S := univ.image (fun s : Fin (r - 2) => φ (Sum.inr s)) with hSdef
  have hS : S.card = r - 2 := by
    have hi : Function.Injective (fun s : Fin (r - 2) => φ (Sum.inr s)) :=
      fun a b h => Sum.inr_injective (hinj h)
    rw [hSdef, card_image_of_injective _ hi]; simp
  apply hF
  refine (hlink S hS).of_hom ⟨fun w => φ (Sum.inl w), ?_⟩
  intro u v huv
  refine ⟨fun h => F.ne_of_adj huv (Sum.inl_injective (hinj h)), ?_, ?_, hadj u v huv⟩
  · intro h
    obtain ⟨s, _, hs⟩ := mem_image.1 h
    exact Sum.inr_ne_inl (hinj hs)
  · intro h
    obtain ⟨s, _, hs⟩ := mem_image.1 h
    exact Sum.inr_ne_inl (hinj hs)

/-- **Main theorem with its consequence.** For all `n ≥ r ≥ 2` there is an `r`-uniform
hypergraph on `Fin n` with at least `binom(n, r) / (728 r)` edges, all of whose `(r-2)`-links are
bipartite; consequently it contains no copy of `F^{(r)}` for any non-bipartite graph `F`
(in particular for `F = C_5` or any graph of chromatic number three). -/
theorem main_theorem (n r : ℕ) (hr : 2 ≤ r) (hrn : r ≤ n) :
    ∃ Hs : Finset (Finset (Fin n)), (∀ E ∈ Hs, E.card = r) ∧
      (∀ S : Finset (Fin n), S.card = r - 2 → (link Hs S).Colorable 2) ∧
      (∀ (W : Type*) (F : SimpleGraph W), ¬ F.Colorable 2 → ¬ ContainsAugmentation Hs r F) ∧
      (n.choose r : ℚ) / (728 * r) ≤ Hs.card := by
  obtain ⟨Hs, h1, h2, h3⟩ := exists_bipartite_links n r hr hrn
  refine ⟨Hs, h1, h2, fun W F hF => not_containsAugmentation h2 F hF, ?_⟩
  rw [div_le_iff₀ (by positivity)]
  have : ((n.choose r : ℕ) : ℚ) ≤ ((728 * r * Hs.card : ℕ) : ℚ) := by exact_mod_cast h3
  push_cast at this
  linarith

end TuranAugmentedPentagon

#print axioms TuranAugmentedPentagon.exists_bipartite_links
#print axioms TuranAugmentedPentagon.main_theorem
