import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Pi
import Mathlib.Dynamics.SymbolicDynamics.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Words with many free places and odd periods

This file builds the words of Section 4 of the written proof. A word of level `n` is a map
`ℤ → ZMod k` of which only the values on `[0, len k n)` matter. A word of level `n + 1` consists of
`cc k n` words of level `n`. The first `rr k n` of them are prescribed and contain every word of
level `n`; the others are arbitrary.

A *centred* sequence has a word of every level `n` on the window `[-aa k n, len k n - aa k n)`.
The two facts used later are

* `exists_centred_of_free`: centred sequences can be prescribed independently near all points of
  the sets `places k n m`, which have density at least `1 / (2 * len k n)` in intervals,
* `centred_recurrent`: every window of a centred sequence occurs in every centred sequence with
  bounded gaps, at positions in any prescribed residue class modulo a power of two.
-/

namespace IndependentPairsMinimal

open SymbolicDynamics.FullShift

/-- The length of the words of level `n`. -/
def len (k : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => (k ^ len k n * 2 ^ (n + 2) + 1) * len k n

/-- The number of prescribed blocks in a word of level `n + 1`. -/
def rr (k n : ℕ) : ℕ := k ^ len k n

/-- The number of blocks in a word of level `n + 1`. -/
def cc (k n : ℕ) : ℕ := rr k n * 2 ^ (n + 2) + 1

/-- The distance from the left end of the central window of level `n` to the origin. -/
def aa (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => aa k n + rr k n * len k n

lemma len_succ (k n : ℕ) : len k (n + 1) = cc k n * len k n := rfl

lemma aa_succ (k n : ℕ) : aa k (n + 1) = aa k n + rr k n * len k n := rfl

lemma len_pos (k n : ℕ) : 0 < len k n := by
  induction n with
  | zero => simp [len]
  | succ n ih => rw [len_succ]; exact Nat.mul_pos (Nat.succ_pos _) ih

lemma len_odd (k n : ℕ) : Odd (len k n) := by
  induction n with
  | zero => simp [len]
  | succ n ih =>
    rw [len_succ]
    refine Odd.mul ?_ ih
    exact ⟨rr k n * 2 ^ (n + 1), by rw [cc]; ring⟩

lemma rr_pos (k n : ℕ) [NeZero k] : 0 < rr k n := Nat.pow_pos (Nat.pos_of_ne_zero (NeZero.ne k))

lemma rr_add_two_le_cc (k n : ℕ) [NeZero k] : rr k n + 2 ≤ cc k n := by
  have h := rr_pos k n
  have h2 : 2 ≤ 2 ^ (n + 2) := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (n + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have := Nat.mul_le_mul_left (rr k n) h2
  rw [cc]
  omega

lemma len_dvd (k n m : ℕ) : len k n ∣ len k (n + m) := by
  induction m with
  | zero => simp
  | succ m ih => exact ih.trans (Dvd.intro_left _ (len_succ k (n + m)).symm)

lemma le_aa (k n : ℕ) [NeZero k] : n ≤ aa k n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := Nat.mul_pos (rr_pos k n) (len_pos k n)
    rw [aa_succ]; omega

lemma aa_add_lt_len (k n : ℕ) [NeZero k] : aa k n + n < len k n := by
  induction n with
  | zero => simp [aa, len]
  | succ n ih =>
    have := Nat.mul_le_mul_right (len k n) (rr_add_two_le_cc k n)
    have h := len_pos k n
    rw [aa_succ, len_succ]
    rw [Nat.add_mul] at this
    omega

variable {k : ℕ}

/-- `u` is a concatenation of `r` words from `B`, and it contains every word of `B`. -/
def IsUniversal (l r : ℕ) (B : Set (ℤ → ZMod k)) (u : ℤ → ZMod k) : Prop :=
  (∀ i : ℤ, 0 ≤ i → i < r → shift (i * l) u ∈ B) ∧
    ∀ w ∈ B, ∃ i : ℤ, 0 ≤ i ∧ i < r ∧ ∀ x : ℤ, 0 ≤ x → x < l → u (i * l + x) = w x

open scoped Classical in
/-- The concatenation of all words of `B`, in some order and possibly with repetitions. -/
noncomputable def univWord (l r : ℕ) (B : Set (ℤ → ZMod k)) : ℤ → ZMod k :=
  if h : ∃ u, IsUniversal l r B u then h.choose else 0

/-- The words of level `n`. -/
noncomputable def Blk (k : ℕ) : ℕ → Set (ℤ → ZMod k)
  | 0 => Set.univ
  | n + 1 => {w |
      (∀ x : ℤ, 0 ≤ x → x < rr k n * len k n → w x = univWord (len k n) (rr k n) (Blk k n) x) ∧
      ∀ i : ℤ, rr k n ≤ i → i < cc k n → shift (i * len k n) w ∈ Blk k n}

/-- Membership in `B` depends only on the values on `[0, l)`. -/
def IsLocal (l : ℕ) (B : Set (ℤ → ZMod k)) : Prop :=
  ∀ w ∈ B, ∀ w' : ℤ → ZMod k, (∀ x : ℤ, 0 ≤ x → x < l → w' x = w x) → w' ∈ B

lemma exists_isUniversal [NeZero k] {l : ℕ} (hl : 0 < l) {B : Set (ℤ → ZMod k)} (hB : B.Nonempty)
    (hloc : IsLocal l B) : ∃ u, IsUniversal l (k ^ l) B u := by
  classical
  obtain ⟨w₀, hw₀⟩ := hB
  let e : (Fin l → ZMod k) ≃ Fin (k ^ l) := Fintype.equivFinOfCardEq (by simp)
  let res : (ℤ → ZMod k) → Fin l → ZMod k := fun w j => w (j : ℕ)
  let pick : ℤ → ℤ → ZMod k := fun i =>
    if h : ∃ w ∈ B, ((e (res w) : ℕ) : ℤ) = i then h.choose else w₀
  have hpick : ∀ i, pick i ∈ B := by
    intro i
    by_cases h : ∃ w ∈ B, ((e (res w) : ℕ) : ℤ) = i
    · simp only [pick, dite_eq_left h]; exact h.choose_spec.1
    · simpa only [pick, dite_eq_right h] using hw₀
  have hl' : (0 : ℤ) < l := by exact_mod_cast hl
  have hval : ∀ i x : ℤ, 0 ≤ x → x < l →
      pick ((i * l + x) / l) ((i * l + x) % l) = pick i x := by
    intro i x h0 h1
    have h2 : (i * l + x) / l = i := by
      rw [add_comm, Int.add_mul_ediv_right _ _ hl'.ne', Int.ediv_eq_zero_of_lt h0 h1, zero_add]
    have h3 : (i * l + x) % l = x := by
      rw [add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt h0 h1]
    rw [h2, h3]
  refine ⟨fun x => pick (x / l) (x % l), ?_, ?_⟩
  · intro i _ _
    exact hloc _ (hpick i) _ fun x h0 h1 => hval i x h0 h1
  · intro w hw
    refine ⟨((e (res w) : ℕ) : ℤ), by positivity, by exact_mod_cast (e (res w)).2, ?_⟩
    intro x h0 h1
    refine (hval _ x h0 h1).trans ?_
    have h : ∃ w' ∈ B, ((e (res w') : ℕ) : ℤ) = ((e (res w) : ℕ) : ℤ) := ⟨w, hw, rfl⟩
    have h2 : res h.choose = res w := by
      apply e.injective
      apply Fin.ext
      exact_mod_cast h.choose_spec.2
    have h3 := congrFun h2 ⟨x.toNat, by omega⟩
    simp only [res, Int.toNat_of_nonneg h0] at h3
    simpa only [pick, dite_eq_left h] using h3

lemma isLocal_blk (n : ℕ) : IsLocal (len k n) (Blk k n) := by
  induction n with
  | zero => intro _ _ _ _; trivial
  | succ n ih =>
    intro w hw w' h
    have hl : (0 : ℤ) < len k n := by exact_mod_cast len_pos k n
    have hc : (len k (n + 1) : ℤ) = cc k n * len k n := by rw [len_succ]; push_cast; rfl
    have hrc : (rr k n : ℤ) ≤ cc k n := by
      have : rr k n ≤ cc k n := by
        rw [cc]; exact (Nat.le_mul_of_pos_right _ (by positivity)).trans (Nat.le_succ _)
      exact_mod_cast this
    refine ⟨fun x h0 h1 => ?_, fun i h0 h1 => ?_⟩
    · rw [h x h0 (by rw [hc]; nlinarith)]
      exact hw.1 x h0 h1
    · refine ih _ (hw.2 i h0 h1) _ fun x hx0 hx1 => ?_
      have hi : (0 : ℤ) ≤ i := le_trans (by positivity) h0
      exact h _ (by positivity) (by rw [hc]; nlinarith)

lemma blk_nonempty_and [NeZero k] (n : ℕ) : (Blk k n).Nonempty ∧
    IsUniversal (len k n) (rr k n) (Blk k n) (univWord (len k n) (rr k n) (Blk k n)) := by
  classical
  have key : ∀ n, (Blk k n).Nonempty →
      IsUniversal (len k n) (rr k n) (Blk k n) (univWord (len k n) (rr k n) (Blk k n)) := by
    intro n hn
    have h : ∃ u, IsUniversal (len k n) (rr k n) (Blk k n) u :=
      exists_isUniversal (len_pos k n) hn (isLocal_blk n)
    rw [univWord, dite_eq_left h]
    exact h.choose_spec
  suffices h : (Blk k n).Nonempty from ⟨h, key n h⟩
  induction n with
  | zero => exact ⟨0, trivial⟩
  | succ n ih =>
    obtain ⟨w₀, hw₀⟩ := ih
    have hl : (0 : ℤ) < len k n := by exact_mod_cast len_pos k n
    refine ⟨fun x => if x < rr k n * len k n then univWord (len k n) (rr k n) (Blk k n) x
      else w₀ (x % len k n), fun x _ h1 => ite_eq_left h1, fun i h0 _ => ?_⟩
    refine isLocal_blk n _ hw₀ _ fun x hx0 hx1 => ?_
    have : ¬ (i * len k n + x < rr k n * len k n) := by nlinarith
    simp only [shift_apply, ite_eq_right this]
    rw [add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt hx0 hx1]

lemma shift_shift (p q : ℤ) (w : ℤ → ZMod k) : shift q (shift p w) = shift (p + q) w :=
  (shift_add p q w).symm

/-- All blocks of a word of level `n + 1` are words of level `n`. -/
lemma blk_block [NeZero k] {n : ℕ} {w : ℤ → ZMod k} (hw : w ∈ Blk k (n + 1)) {i : ℤ} (h0 : 0 ≤ i)
    (h1 : i < cc k n) : shift (i * len k n) w ∈ Blk k n := by
  rcases le_or_gt (rr k n : ℤ) i with h | h
  · exact hw.2 i h h1
  · have hl : (0 : ℤ) < len k n := by exact_mod_cast len_pos k n
    refine isLocal_blk n _ ((blk_nonempty_and n).2.1 i h0 h) _ fun x hx0 hx1 => ?_
    exact hw.1 _ (by positivity) (by nlinarith)

/-- A word of level `n + m` is a concatenation of words of level `n`. -/
lemma blk_tile [NeZero k] (n m : ℕ) : ∀ {w : ℤ → ZMod k}, w ∈ Blk k (n + m) → ∀ {j : ℤ}, 0 ≤ j →
    j * len k n < len k (n + m) → shift (j * len k n) w ∈ Blk k n := by
  have hl : (0 : ℤ) < len k n := by exact_mod_cast len_pos k n
  induction m with
  | zero =>
    intro w hw j h0 h1
    have : j = 0 := by
      simp only [add_zero] at h1
      have : j < 1 := by by_contra h; nlinarith
      omega
    subst this
    simpa using hw
  | succ m ih =>
    intro w hw j h0 h1
    obtain ⟨d, hd⟩ := len_dvd k n m
    have hd0 : (0 : ℤ) < d := by
      have := len_pos k (n + m)
      rw [hd] at this
      exact_mod_cast Nat.pos_of_mul_pos_left this
    have hd' : (len k (n + m) : ℤ) = len k n * d := by exact_mod_cast hd
    have hc : (len k (n + (m + 1)) : ℤ) = cc k (n + m) * (len k n * d) := by
      rw [← hd', ← add_assoc, len_succ]; push_cast; rfl
    rw [hc] at h1
    have hj := Int.emod_add_mul_ediv j d
    have hm0 := Int.emod_nonneg j hd0.ne'
    have hm1 := Int.emod_lt_of_pos j hd0
    have h2 : j / d < cc k (n + m) := by
      apply Int.ediv_lt_of_lt_mul hd0
      by_contra h
      push Not at h
      nlinarith
    have h3 := ih (blk_block (n := n + m) hw (Int.ediv_nonneg h0 hd0.le) h2) hm0
      (by rw [hd']; nlinarith)
    rw [shift_shift] at h3
    convert h3 using 2
    rw [hd']
    linear_combination (-(len k n : ℤ)) * hj

/-! ### Filling the free blocks -/

/-- The word of level `n + m` that starts at `q`, whose free blocks of level `n` are given by `b`:
the block that starts at `p` is the restriction of `b p`. -/
noncomputable def fill (n : ℕ) (b : ℤ → ℤ → ZMod k) : ℕ → ℤ → ℤ → ZMod k
  | 0, q, x => b q x
  | m + 1, q, x =>
      if x - q < rr k (n + m) * len k (n + m) then
        univWord (len k (n + m)) (rr k (n + m)) (Blk k (n + m)) (x - q)
      else fill n b m (q + (x - q) / len k (n + m) * len k (n + m)) x

/-- The value of `fill` on a free block. -/
lemma fill_succ_free (n : ℕ) (b : ℤ → ℤ → ZMod k) (m : ℕ) (q i x : ℤ) (hi : rr k (n + m) ≤ i)
    (h0 : 0 ≤ x) (h1 : x < len k (n + m)) :
    fill n b (m + 1) q (q + i * len k (n + m) + x) =
      fill n b m (q + i * len k (n + m)) (q + i * len k (n + m) + x) := by
  have hl : (0 : ℤ) < len k (n + m) := by exact_mod_cast len_pos k (n + m)
  have e : q + i * len k (n + m) + x - q = x + i * len k (n + m) := by ring
  rw [fill, e, ite_eq_right (by nlinarith), Int.add_mul_ediv_right _ _ hl.ne',
    Int.ediv_eq_zero_of_lt h0 h1, zero_add]

lemma fill_blk [NeZero k] (n : ℕ) (b : ℤ → ℤ → ZMod k) (hb : ∀ q, shift q (b q) ∈ Blk k n)
    (m : ℕ) : ∀ q, shift q (fill n b m q) ∈ Blk k (n + m) := by
  induction m with
  | zero => exact hb
  | succ m ih =>
    intro q
    refine ⟨fun x _ h1 => ?_, fun i h0 _ => ?_⟩
    · rw [shift_apply, fill, add_sub_cancel_left]
      exact ite_eq_left h1
    · refine isLocal_blk (n + m) _ (ih (q + i * len k (n + m))) _ fun x hx0 hx1 => ?_
      simp only [shift_apply, ← add_assoc]
      exact fill_succ_free n b m q i x h0 hx0 hx1

/-- The central window of level `n`. -/
def InWindow (k n : ℕ) (x : ℤ) : Prop := -(aa k n : ℤ) ≤ x ∧ x < len k n - aa k n

lemma inWindow_of_abs [NeZero k] {n : ℕ} {x : ℤ} (h : |x| ≤ n) : InWindow k n x := by
  have h1 := le_aa k n
  have h2 := aa_add_lt_len k n
  rw [abs_le] at h
  constructor <;> omega

/-- The central windows of consecutive levels carry the same values. -/
lemma fill_coherent (n : ℕ) (b : ℤ → ℤ → ZMod k) (m : ℕ) {x : ℤ}
    (hx : InWindow k (n + m) x) :
    fill n b (m + 1) (-(aa k (n + (m + 1)) : ℤ)) x = fill n b m (-(aa k (n + m) : ℤ)) x := by
  have ha : (aa k (n + (m + 1)) : ℤ) = aa k (n + m) + rr k (n + m) * len k (n + m) := by
    rw [← add_assoc, aa_succ]; push_cast; rfl
  have h := fill_succ_free n b m (-(aa k (n + (m + 1)) : ℤ)) (rr k (n + m)) (x + aa k (n + m))
    le_rfl (by have := hx.1; omega) (by have := hx.2; omega)
  have e : -(aa k (n + (m + 1)) : ℤ) + rr k (n + m) * len k (n + m) = -(aa k (n + m) : ℤ) := by
    rw [ha]; ring
  rw [e] at h
  simpa using h

lemma InWindow.succ [NeZero k] {n : ℕ} {x : ℤ} (hx : InWindow k n x) : InWindow k (n + 1) x := by
  have := Nat.mul_le_mul_right (len k n) (rr_add_two_le_cc k n)
  rw [Nat.add_mul] at this
  obtain ⟨h1, h2⟩ := hx
  constructor
  · rw [aa_succ]; push_cast; have : (0 : ℤ) ≤ rr k n * len k n := by positivity
    omega
  · rw [aa_succ, len_succ]
    have h3 : (rr k n * len k n + 2 * len k n : ℤ) ≤ cc k n * len k n := by exact_mod_cast this
    push_cast
    have : (0 : ℤ) ≤ aa k n := by positivity
    omega

lemma fill_coherent_add [NeZero k] (n : ℕ) (b : ℤ → ℤ → ZMod k) (m j : ℕ) {x : ℤ}
    (hx : InWindow k (n + m) x) : InWindow k (n + (m + j)) x ∧
    fill n b (m + j) (-(aa k (n + (m + j)) : ℤ)) x = fill n b m (-(aa k (n + m) : ℤ)) x := by
  induction j with
  | zero => exact ⟨hx, rfl⟩
  | succ j ih => exact ⟨ih.1.succ, (fill_coherent n b (m + j) ih.1).trans ih.2⟩

/-- A sequence is centred if it carries a word of level `n` on the central window of level `n`,
for every `n`. -/
def Centred (w : ℤ → ZMod k) : Prop := ∀ n, shift (-(aa k n : ℤ)) w ∈ Blk k n

lemma centred_of_ge [NeZero k] (n : ℕ) {w : ℤ → ZMod k}
    (h : ∀ m, shift (-(aa k (n + m) : ℤ)) w ∈ Blk k (n + m)) : Centred w := by
  have step : ∀ N, shift (-(aa k (N + 1) : ℤ)) w ∈ Blk k (N + 1) →
      shift (-(aa k N : ℤ)) w ∈ Blk k N := by
    intro N hN
    have h1 := rr_add_two_le_cc k N
    have := blk_block hN (i := rr k N) (by positivity) (by exact_mod_cast (by omega))
    rw [shift_shift, aa_succ] at this
    convert this using 2
    push_cast; ring
  intro N
  rcases le_total n N with hN | hN
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hN
    exact h m
  · exact Nat.decreasingInduction (motive := fun N _ => shift (-(aa k N : ℤ)) w ∈ Blk k N)
      (fun N _ ih => step N ih) (h 0) hN

/-- The central windows of the words `fill n b m` fit together to a centred sequence. -/
lemma exists_centred_fill [NeZero k] (n : ℕ) (b : ℤ → ℤ → ZMod k)
    (hb : ∀ q, shift q (b q) ∈ Blk k n) : ∃ w : ℤ → ZMod k, Centred w ∧
      ∀ m x, InWindow k (n + m) x → w x = fill n b m (-(aa k (n + m) : ℤ)) x := by
  have key : ∀ m x, InWindow k (n + m) x →
      fill n b x.natAbs (-(aa k (n + x.natAbs) : ℤ)) x = fill n b m (-(aa k (n + m) : ℤ)) x := by
    intro m x hx
    have h1 := (fill_coherent_add n b m x.natAbs hx).2
    have h2 := (fill_coherent_add n b x.natAbs m
      (inWindow_of_abs (k := k) (n := n + x.natAbs) (x := x) (by push_cast; omega))).2
    rw [add_comm] at h2
    exact h2.symm.trans h1
  refine ⟨fun x => fill n b x.natAbs (-(aa k (n + x.natAbs) : ℤ)) x, ?_, key⟩
  refine centred_of_ge n fun m => ?_
  refine isLocal_blk (n + m) _ (fill_blk n b hb m (-(aa k (n + m) : ℤ))) _ fun x h0 h1 => ?_
  exact key m _ ⟨by omega, by omega⟩

/-! ### The free places -/

/-- The offsets of the free blocks of level `n` in a word of level `n + m`. -/
def freeOffsets (k n : ℕ) : ℕ → Finset ℤ
  | 0 => {0}
  | m + 1 => (Finset.Ico (rr k (n + m) : ℤ) (cc k (n + m)) ×ˢ freeOffsets k n m).image
      fun p => p.1 * len k (n + m) + p.2

lemma freeOffsets_bounds (k n m : ℕ) : ∀ f ∈ freeOffsets k n m,
    0 ≤ f ∧ f + len k n ≤ len k (n + m) := by
  induction m with
  | zero => simp [freeOffsets]
  | succ m ih =>
    intro f hf
    simp only [freeOffsets, Finset.mem_image, Finset.mem_product, Finset.mem_Ico,
      Prod.exists] at hf
    obtain ⟨i, f', ⟨⟨h1, h2⟩, h3⟩, rfl⟩ := hf
    obtain ⟨h4, h5⟩ := ih f' h3
    have hi : (0 : ℤ) ≤ i := le_trans (by positivity) h1
    have hc : (len k (n + (m + 1)) : ℤ) = cc k (n + m) * len k (n + m) := by
      rw [← add_assoc, len_succ]; push_cast; rfl
    refine ⟨by positivity, ?_⟩
    rw [hc]
    have : (0 : ℤ) ≤ len k (n + m) := by positivity
    nlinarith

lemma card_freeOffsets_succ (k n m : ℕ) :
    (freeOffsets k n (m + 1)).card = (cc k (n + m) - rr k (n + m)) * (freeOffsets k n m).card := by
  rw [freeOffsets, Finset.card_image_of_injOn, Finset.card_product, Int.card_Ico]
  · congr 1; omega
  · rintro ⟨i, f⟩ h ⟨i', f'⟩ h' heq
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at h h' heq
    have hl : (0 : ℤ) < len k (n + m) := by exact_mod_cast len_pos k (n + m)
    have hn : (0 : ℤ) < len k n := by exact_mod_cast len_pos k n
    have b := freeOffsets_bounds k n m f h.2
    have b' := freeOffsets_bounds k n m f' h'.2
    have e : i = i' := by
      have h1 : (i * len k (n + m) + f) / len k (n + m) = i := by
        rw [add_comm, Int.add_mul_ediv_right _ _ hl.ne', Int.ediv_eq_zero_of_lt b.1 (by omega),
          zero_add]
      have h2 : (i' * len k (n + m) + f') / len k (n + m) = i' := by
        rw [add_comm, Int.add_mul_ediv_right _ _ hl.ne', Int.ediv_eq_zero_of_lt b'.1 (by omega),
          zero_add]
      rw [← h1, ← h2, heq]
    subst e
    simpa using heq

/-- At least half of the blocks of level `n` stay free. -/
lemma card_freeOffsets_ge (k n m : ℕ) [NeZero k] :
    (len k (n + m) : ℝ) * (1 / 2 + (1 / 2) ^ (m + 1)) ≤ (freeOffsets k n m).card * len k n := by
  induction m with
  | zero => norm_num [freeOffsets]
  | succ m ih =>
    have hrc := rr_add_two_le_cc k (n + m)
    rw [card_freeOffsets_succ, Nat.cast_mul, Nat.cast_sub (by omega), ← add_assoc, len_succ,
      Nat.cast_mul]
    have hc : (cc k (n + m) : ℝ) = rr k (n + m) * 2 ^ (n + m + 2) + 1 := by
      rw [cc]; push_cast; rfl
    have hr : (0 : ℝ) ≤ rr k (n + m) := by positivity
    set h : ℝ := (1 / 2) ^ (m + 1) with hh
    have h0 : 0 < h := by positivity
    have h1 : h ≤ 1 / 2 := by
      rw [hh, pow_succ]
      have : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    have hpow : (rr k (n + m) : ℝ) ≤ h / 2 * cc k (n + m) := by
      have e : h / 2 * 2 ^ (m + 2) = 1 := by
        have h2 : (1 / 2 : ℝ) ^ (m + 2) * 2 ^ (m + 2) = 1 := by
          rw [← mul_pow]; norm_num
        rw [hh]
        calc (1 / 2 : ℝ) ^ (m + 1) / 2 * 2 ^ (m + 2) = (1 / 2 : ℝ) ^ (m + 2) * 2 ^ (m + 2) := by
              ring
          _ = 1 := h2
      have e2 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
      have e3 : h / 2 * (rr k (n + m) * 2 ^ (n + m + 2)) = rr k (n + m) * 2 ^ n := by
        calc h / 2 * (rr k (n + m) * 2 ^ (n + m + 2))
            = rr k (n + m) * 2 ^ n * (h / 2 * 2 ^ (m + 2)) := by ring
          _ = _ := by rw [e, mul_one]
      rw [hc, mul_add, e3]
      nlinarith
    have hL : (0 : ℝ) ≤ len k (n + m) := by positivity
    have hC : (0 : ℝ) ≤ cc k (n + m) - rr k (n + m) := by
      have : (rr k (n + m) : ℝ) ≤ cc k (n + m) := by exact_mod_cast (by omega)
      linarith
    have hstep : (cc k (n + m) : ℝ) * (1 / 2 + h / 2) ≤
        (cc k (n + m) - rr k (n + m)) * (1 / 2 + h) := by
      nlinarith
    have e : (1 / 2 : ℝ) ^ (m + 1 + 1) = h / 2 := by rw [hh]; ring
    rw [e]
    calc (cc k (n + m) : ℝ) * len k (n + m) * (1 / 2 + h / 2)
        = len k (n + m) * (cc k (n + m) * (1 / 2 + h / 2)) := by ring
      _ ≤ len k (n + m) * ((cc k (n + m) - rr k (n + m)) * (1 / 2 + h)) :=
          mul_le_mul_of_nonneg_left hstep hL
      _ = (cc k (n + m) - rr k (n + m)) * (len k (n + m) * (1 / 2 + h)) := by ring
      _ ≤ (cc k (n + m) - rr k (n + m)) * ((freeOffsets k n m).card * len k n) :=
          mul_le_mul_of_nonneg_left ih hC
      _ = _ := by ring

lemma fill_free (n : ℕ) (b : ℤ → ℤ → ZMod k) (m : ℕ) : ∀ q, ∀ f ∈ freeOffsets k n m, ∀ x : ℤ,
    0 ≤ x → x < len k n → fill n b m q (q + f + x) = b (q + f) (q + f + x) := by
  induction m with
  | zero => simp [freeOffsets, fill]
  | succ m ih =>
    intro q f hf x h0 h1
    simp only [freeOffsets, Finset.mem_image, Finset.mem_product, Finset.mem_Ico,
      Prod.exists] at hf
    obtain ⟨i, f', ⟨⟨h2, -⟩, h3⟩, rfl⟩ := hf
    have h4 := freeOffsets_bounds k n m f' h3
    have h5 := fill_succ_free n b m q i (f' + x) h2 (by omega) (by omega)
    have h6 := ih (q + i * len k (n + m)) f' h3 x h0 h1
    simp only [← add_assoc] at h5 h6 ⊢
    rw [h5, h6]

/-- The free places of level `n` in the central window of level `n + m`: the origins of the central
windows of level `n` that are placed on the free blocks. -/
def places (k n m : ℕ) : Finset ℤ :=
  (freeOffsets k n m).image fun f => aa k n - aa k (n + m) + f

lemma places_bounds {n m : ℕ} {d : ℤ} (hd : d ∈ places k n m) :
    (aa k n - aa k (n + m) : ℤ) ≤ d ∧ d < aa k n - aa k (n + m) + len k (n + m) := by
  simp only [places, Finset.mem_image] at hd
  obtain ⟨f, hf, rfl⟩ := hd
  have := freeOffsets_bounds k n m f hf
  have := len_pos k n
  omega

lemma card_places_ge (k n m : ℕ) [NeZero k] :
    (len k (n + m) : ℝ) / (2 * len k n) ≤ (places k n m).card := by
  rw [places, Finset.card_image_of_injective _ (add_right_injective _)]
  have h := card_freeOffsets_ge k n m
  have hl : (0 : ℝ) < len k n := by exact_mod_cast len_pos k n
  have h2 : (0 : ℝ) ≤ len k (n + m) * (1 / 2) ^ (m + 1) := by positivity
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- Centred sequences can be prescribed independently on the central windows of level `n` around
all free places. -/
theorem exists_centred_of_free [NeZero k] (n : ℕ) (v : ℤ → ℤ → ZMod k) (hv : ∀ d, Centred (v d)) :
    ∃ w : ℤ → ZMod k, Centred w ∧
      ∀ m, ∀ d ∈ places k n m, ∀ y, InWindow k n y → w (d + y) = v d y := by
  obtain ⟨w, hw, h⟩ := exists_centred_fill n (fun q x => v (q + aa k n) (x - (q + aa k n)))
    (fun q => by
      have : shift q (fun x => v (q + aa k n) (x - (q + aa k n))) =
          shift (-(aa k n : ℤ)) (v (q + aa k n)) := by
        funext x
        simp only [shift_apply]
        congr 1; ring
      rw [this]
      exact hv _ n)
  refine ⟨w, hw, fun m d hd y hy => ?_⟩
  simp only [places, Finset.mem_image] at hd
  obtain ⟨f, hf, rfl⟩ := hd
  have hb := freeOffsets_bounds k n m f hf
  obtain ⟨h1, h2⟩ := hy
  rw [h m _ ⟨by omega, by omega⟩]
  have h3 := fill_free n (fun q x => v (q + aa k n) (x - (q + aa k n))) m
    (-(aa k (n + m) : ℤ)) f hf (y + aa k n) (by omega) (by omega)
  have e1 : (aa k n - aa k (n + m) + f + y : ℤ) = -(aa k (n + m) : ℤ) + f + (y + aa k n) := by ring
  rw [e1, h3]
  congr 1 <;> ring_nf

/-- There is a centred sequence with any given letter at the origin. -/
theorem exists_centred_zero [NeZero k] (i : ZMod k) : ∃ w : ℤ → ZMod k, Centred w ∧ w 0 = i := by
  obtain ⟨w, hw, h⟩ := exists_centred_fill 0 (fun _ _ => i) (fun _ => trivial)
  exact ⟨w, hw, h 0 0 (by simp [InWindow, aa, len])⟩

/-- Every central window of a centred sequence `v` occurs in every centred sequence `w` with bounded
gaps, at positions in any prescribed residue class modulo a power of two. -/
theorem centred_recurrent [NeZero k] {v : ℤ → ZMod k} (hv : Centred v) (n M : ℕ) (c : ℤ) :
    ∃ L : ℤ, ∀ w : ℤ → ZMod k, Centred w → ∀ y : ℤ, ∃ p, y ≤ p ∧ p ≤ y + L ∧
      p ≡ c [ZMOD 2 ^ M] ∧ ∀ x, InWindow k n x → w (p + x) = v x := by
  obtain ⟨i, hi0, hi1, hi⟩ := (blk_nonempty_and n).2.2 _ (hv n)
  set l : ℤ := ((len k (n + 1) : ℕ) : ℤ) with hl
  have hlpos : 0 < l := by rw [hl]; exact_mod_cast len_pos k (n + 1)
  have hln : (0 : ℤ) < len k n := by exact_mod_cast len_pos k n
  refine ⟨2 ^ M * l, fun w hw y => ?_⟩
  -- the offset of the occurrence in every word of level `n + 1`
  set o : ℤ := i * len k n + aa k n with ho
  set m : ℕ := y.natAbs + (2 ^ M * l).natAbs + (2 * l).natAbs + o.natAbs with hm
  set A : ℤ := ((aa k (n + 1 + m) : ℕ) : ℤ) with hA
  have hA1 : (m : ℤ) ≤ A := by
    have := le_aa k (n + 1 + m); rw [hA]; exact_mod_cast (by omega)
  have hA2 : A + m < len k (n + 1 + m) := by
    have := aa_add_lt_len k (n + 1 + m); rw [hA]; exact_mod_cast (by omega)
  have hP : 0 < 2 ^ M * l := by positivity
  -- the first block that is far enough to the right
  set j₀ : ℤ := (y + A - o + l - 1) / l with hj₀
  have hj1 := Int.emod_add_mul_ediv (y + A - o + l - 1) l
  have hj2 := Int.emod_nonneg (y + A - o + l - 1) hlpos.ne'
  have hj3 := Int.emod_lt_of_pos (y + A - o + l - 1) hlpos
  rw [← hj₀] at hj1
  -- the block in the right residue class
  have hcop : IsCoprime l ((2 : ℤ) ^ M) := by
    apply IsCoprime.pow_right
    rw [hl]
    exact_mod_cast (Nat.isCoprime_iff_coprime.2 (Nat.coprime_two_right.2 (len_odd k (n + 1))))
  obtain ⟨s, t, hst⟩ := hcop
  set z : ℤ := c - (-A + j₀ * l + o) with hz
  set e : ℤ := (z * s) % 2 ^ M with he
  have he0 : 0 ≤ e := Int.emod_nonneg _ (by positivity)
  have he1 : e < 2 ^ M := Int.emod_lt_of_pos _ (by positivity)
  have he2 : e * l ≡ z [ZMOD 2 ^ M] := by
    have h1 : e ≡ z * s [ZMOD 2 ^ M] := Int.mod_modEq _ _
    refine (h1.mul_right l).trans ?_
    refine (Int.modEq_iff_dvd.2 ⟨z * t, ?_⟩)
    linear_combination (-z) * hst
  have he3 : e * l ≤ (2 ^ M - 1) * l := mul_le_mul_of_nonneg_right (by omega) hlpos.le
  have he4 : 0 ≤ e * l := by positivity
  have hyb : (y.natAbs : ℤ) + (2 ^ M * l).natAbs + (2 * l).natAbs + o.natAbs = m := by
    rw [hm]; push_cast; ring
  have hlo : l * j₀ = j₀ * l := mul_comm _ _
  have hsub : (2 ^ M - 1) * l = 2 ^ M * l - l := by ring
  have hadd : (j₀ + e) * l = j₀ * l + e * l := by ring
  refine ⟨-A + (j₀ + e) * l + o, by omega, by omega, ?_, fun x hx => ?_⟩
  · have := he2.add_left (-A + j₀ * l + o)
    convert this using 1
    · ring
    · rw [hz]; ring
  · have hge : 0 ≤ j₀ + e := by
      by_contra hcon
      have : (j₀ + e) * l ≤ -1 * l := mul_le_mul_of_nonneg_right (by omega) hlpos.le
      omega
    have hb := blk_tile (n + 1) m (hw (n + 1 + m)) hge (by rw [← hl]; omega)
    rw [shift_shift] at hb
    have h1 := hb.1 (i * len k n + (aa k n + x)) (by
      have := hx.1; have : 0 ≤ i * len k n := by positivity
      omega) (by
      have h2 := hx.2
      have : (i + 1) * len k n ≤ rr k n * len k n :=
        mul_le_mul_of_nonneg_right (by omega) hln.le
      have e : (i + 1) * (len k n : ℤ) = i * len k n + len k n := by ring
      omega)
    rw [hi (aa k n + x) (by have := hx.1; omega) (by have := hx.2; omega)] at h1
    simp only [shift_apply, neg_add_cancel_left] at h1
    rw [← h1]
    congr 1
    rw [ho, hA, hl]; ring

end IndependentPairsMinimal
