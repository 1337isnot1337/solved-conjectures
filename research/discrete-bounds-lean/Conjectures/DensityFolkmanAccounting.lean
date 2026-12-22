import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Slot counts and order on the selected leaves of a binary tree
-/

namespace DensityFolkman

open Finset

/-! ## 1. Path-edge accounting for senders and relays (`routing.md` §5) -/

/-- For any subset `S ⊆ Fin b`, the set of active slots in `Fin (b + 1)` hit by
at least one endpoint `{j, j + 1}` of `j ∈ S`. -/
def senderHitSlots {b : ℕ} (S : Finset (Fin b)) : Finset (Fin (b + 1)) :=
  S.image Fin.castSucc ∪ S.image Fin.succ

/-- Key path-endpoint bound (`routing.md` §5, `proof.md` §1):
if `S ⊆ Fin b` is nonempty, its endpoint union in `Fin (b + 1)` has cardinality
at least `S.card + 1`. -/
lemma card_senderHitSlots_ge_succ {b : ℕ} (S : Finset (Fin b)) (hS : S.Nonempty) :
    S.card + 1 ≤ (senderHitSlots S).card := by
  let m : Fin b := S.min' hS
  have hm_mem : m ∈ S := Finset.min'_mem S hS
  have hdisj : m.castSucc ∉ S.image Fin.succ := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨j, hj, hjeq⟩
    have hle : m ≤ j := Finset.min'_le S j hj
    have hval : j.1 + 1 = m.1 := congrArg Fin.val hjeq
    have : m.1 ≤ j.1 := hle
    omega
  have hsub : insert m.castSucc (S.image Fin.succ) ⊆ senderHitSlots S := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hm_mem)
    · exact Finset.mem_union_right _ hx'
  calc S.card + 1
      = (S.image Fin.succ).card + 1 := by
          rw [Finset.card_image_of_injective _ (Fin.succ_injective b)]
    _ = (insert m.castSucc (S.image Fin.succ)).card :=
          (Finset.card_insert_of_notMem hdisj).symm
    _ ≤ (senderHitSlots S).card := Finset.card_le_card hsub

/-- Sender active-mode bound: an active selection `A ⊆ Fin (b + 1)` disjoint from
`senderHitSlots S` has cardinality at most `b - S.card + (if S = ∅ then 1 else 0)`. -/
theorem sender_active_card_le {b : ℕ} (S : Finset (Fin b)) (A : Finset (Fin (b + 1)))
    (hdisj : Disjoint A (senderHitSlots S)) :
    A.card + S.card ≤ b + (if S.Nonempty then 0 else 1) := by
  have hsum : A.card + (senderHitSlots S).card ≤ b + 1 := by
    have hle : (A ∪ senderHitSlots S).card ≤ Fintype.card (Fin (b + 1)) :=
      Finset.card_le_univ _
    rw [Finset.card_union_of_disjoint hdisj, Fintype.card_fin] at hle
    exact hle
  by_cases hS : S.Nonempty
  · rw [ite_eq_left hS]
    have hhit := card_senderHitSlots_ge_succ S hS
    omega
  · rw [ite_eq_right hS]
    have h0 : S.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hS)
    omega

/-- In a relay with `b` ordinary units `Fin b` (unit `0` + positive units `1..b-1`)
and `b` active slots `Fin b`:
- unit `0` forbids active slot `0`
- unit `j ≥ 1` forbids active slots `j - 1` and `j`.
Equivalently, every unit `j ∈ S` forbids slot `j`, and every positive unit `j ∈ S`
also forbids slot `j - 1`. -/
def relayHitSlots {b : ℕ} (S : Finset (Fin b)) : Finset (Fin b) :=
  S ∪ (S.filter (fun j : Fin b => 0 < j.1)).image (fun j : Fin b => ⟨j.1 - 1, by omega⟩)

/-- Every unavailable unit `j ∈ S` excludes at least slot `j`, so `|relayHitSlots S| ≥ |S|`. -/
lemma card_relayHitSlots_ge {b : ℕ} (S : Finset (Fin b)) :
    S.card ≤ (relayHitSlots S).card :=
  Finset.card_le_card Finset.subset_union_left

/-- If `0 ∉ S` and `S` is nonempty, then `|relayHitSlots S| ≥ |S| + 1`. -/
lemma card_relayHitSlots_ge_succ_of_not_zero {b : ℕ} (hb : 0 < b)
    (S : Finset (Fin b)) (hS : S.Nonempty) (h0 : (⟨0, hb⟩ : Fin b) ∉ S) :
    S.card + 1 ≤ (relayHitSlots S).card := by
  let m : Fin b := S.min' hS
  have hm_mem : m ∈ S := Finset.min'_mem S hS
  have hm_pos : 0 < m.1 := by
    by_contra h
    have hzero : m.1 = 0 := by omega
    exact h0 (by convert hm_mem using 1; exact Fin.ext hzero.symm)
  let prev : Fin b := ⟨m.1 - 1, by omega⟩
  have hprev_not : prev ∉ S := by
    intro hmem
    have hle : m ≤ prev := Finset.min'_le S prev hmem
    have : m.1 ≤ m.1 - 1 := hle
    omega
  have hprev_hit : prev ∈ relayHitSlots S := by
    apply Finset.mem_union_right
    refine Finset.mem_image.mpr ⟨m, Finset.mem_filter.mpr ⟨hm_mem, hm_pos⟩, rfl⟩
  have hsub : insert prev S ⊆ relayHitSlots S := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hprev_hit
    · exact Finset.mem_union_left _ hx'
  calc S.card + 1
      = (insert prev S).card := (Finset.card_insert_of_notMem hprev_not).symm
    _ ≤ (relayHitSlots S).card := Finset.card_le_card hsub

/-- Relay active-mode bound (`routing.md` §5):
1. Always `A.card + S.card ≤ b`.
2. If triggered (`0 ∉ S`) and nonfull (`A.card < b`), then `A.card + S.card + 1 ≤ b`. -/
theorem relay_active_card_le {b : ℕ} (S A : Finset (Fin b))
    (hdisj : Disjoint A (relayHitSlots S)) :
    A.card + S.card ≤ b := by
  have hle : (A ∪ relayHitSlots S).card ≤ b := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (A ∪ relayHitSlots S)
  rw [Finset.card_union_of_disjoint hdisj] at hle
  have hhit := card_relayHitSlots_ge S
  omega

theorem relay_triggered_nonfull_active_le {b : ℕ} (hb : 0 < b)
    (S A : Finset (Fin b)) (hdisj : Disjoint A (relayHitSlots S))
    (h0 : (⟨0, hb⟩ : Fin b) ∉ S) (hnonfull : A.card < b) :
    A.card + S.card + 1 ≤ b := by
  by_cases hS : S.Nonempty
  · have hle : (A ∪ relayHitSlots S).card ≤ b := by
      simpa [Fintype.card_fin] using Finset.card_le_univ (A ∪ relayHitSlots S)
    rw [Finset.card_union_of_disjoint hdisj] at hle
    have hhit := card_relayHitSlots_ge_succ_of_not_zero hb S hS h0
    omega
  · have hScard : S.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hS)
    omega

/-- Relay triggered ordinary-mode bound (`routing.md` §5):
if ordinary slot `0` is forbidden by the incoming port and `0 ∉ S`, then any
ordinary selection `O ⊆ Fin b` disjoint from `insert 0 S` satisfies
`O.card + S.card + 1 ≤ b`. -/
theorem relay_triggered_ordinary_le {b : ℕ} (hb : 0 < b)
    (S O : Finset (Fin b)) (h0 : (⟨0, hb⟩ : Fin b) ∉ S)
    (hdisj : Disjoint O (insert ⟨0, hb⟩ S)) :
    O.card + S.card + 1 ≤ b := by
  have hle : (O ∪ insert ⟨0, hb⟩ S).card ≤ b := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (O ∪ insert ⟨0, hb⟩ S)
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_insert_of_notMem h0] at hle
  omega

/-! ## 2. Complete binary tree output ordering (`routing.md` §4) -/

/-- Ancestor node at depth `d < t` (from root `d = 0` down to height 1 at `d = t - 1`)
for a leaf `i : Fin (2 ^ t)`: its prefix is `i.1 / 2 ^ (t - d)` and its branch bit
at depth `d` is `(i.1 / 2 ^ (t - 1 - d)) % 2` (`0` = left, `1` = right). -/
def ancestorPrefix (t d : ℕ) (i : ℕ) : ℕ := i / 2 ^ (t - d)

def branchBit (t d : ℕ) (i : ℕ) : ℕ := (i / 2 ^ (t - 1 - d)) % 2

/-- Two distinct natural numbers `i < j < 2 ^ t` have a most significant
bit position `d < t` where they agree on all higher bits (`ancestorPrefix t d i = ancestorPrefix t d j`)
and `i` goes left (`branchBit t d i = 0`) while `j` goes right (`branchBit t d j = 1`). -/
lemma exists_lca_of_lt {t i j : ℕ} (hij : i < j) (hj : j < 2 ^ t) :
    ∃ d < t, ancestorPrefix t d i = ancestorPrefix t d j ∧
      branchBit t d i = 0 ∧ branchBit t d j = 1 := by
  induction t generalizing i j with
  | zero => simp at hj; omega
  | succ t ih =>
    have hpow : 2 ^ (t + 1) = 2 * 2 ^ t := by ring
    by_cases hsplit : i / 2 ^ t = j / 2 ^ t
    · -- Same half: descend into subtree of height `t`
      have hmod_lt : i % 2 ^ t < j % 2 ^ t := by
        have hi := Nat.div_add_mod i (2 ^ t)
        have hj' := Nat.div_add_mod j (2 ^ t)
        rw [hsplit] at hi
        omega
      have hj_mod : j % 2 ^ t < 2 ^ t := Nat.mod_lt j (by positivity)
      obtain ⟨d, hd, hpref, hbi, hbj⟩ := ih hmod_lt hj_mod
      refine ⟨d + 1, by omega, ?_, ?_, ?_⟩
      · simp only [ancestorPrefix, Nat.succ_sub_succ_eq_sub]
        -- `i = q * 2^t + (i % 2^t)` and `2^(t - d)` divides `2^t`
        have hdvd : 2 ^ (t - d) ∣ 2 ^ t := Nat.pow_dvd_pow 2 (Nat.sub_le t d)
        have hmul : 2 ^ t = 2 ^ (t - d) * 2 ^ d := by
          rw [← pow_add, Nat.sub_add_cancel (le_of_lt hd)]
        have hi_div : i / 2 ^ (t - d) = (i / 2 ^ t) * 2 ^ d + (i % 2 ^ t) / 2 ^ (t - d) := by
          have hi_eq : i = (i / 2 ^ t) * (2 ^ (t - d) * 2 ^ d) + i % 2 ^ t := by
            rw [← hmul, mul_comm]; exact (Nat.div_add_mod i (2 ^ t)).symm
          conv_lhs => rw [hi_eq]
          rw [show (i / 2 ^ t) * (2 ^ (t - d) * 2 ^ d) + i % 2 ^ t =
              i % 2 ^ t + (i / 2 ^ t * 2 ^ d) * 2 ^ (t - d) by ring]
          rw [Nat.add_mul_div_right _ _ (by positivity), add_comm]
        have hj_div : j / 2 ^ (t - d) = (j / 2 ^ t) * 2 ^ d + (j % 2 ^ t) / 2 ^ (t - d) := by
          have hj_eq : j = (j / 2 ^ t) * (2 ^ (t - d) * 2 ^ d) + j % 2 ^ t := by
            rw [← hmul, mul_comm]; exact (Nat.div_add_mod j (2 ^ t)).symm
          conv_lhs => rw [hj_eq]
          rw [show (j / 2 ^ t) * (2 ^ (t - d) * 2 ^ d) + j % 2 ^ t =
              j % 2 ^ t + (j / 2 ^ t * 2 ^ d) * 2 ^ (t - d) by ring]
          rw [Nat.add_mul_div_right _ _ (by positivity), add_comm]
        rw [hi_div, hj_div, hsplit]
        simpa [ancestorPrefix] using hpref
      · simp only [branchBit, show t + 1 - 1 - (d + 1) = t - 1 - d by omega]
        have hmul : 2 ^ t = 2 ^ (t - 1 - d) * 2 ^ (d + 1) := by
          rw [← pow_add]; congr 1; omega
        have hi_div : i / 2 ^ (t - 1 - d) =
            (i / 2 ^ t) * 2 ^ (d + 1) + (i % 2 ^ t) / 2 ^ (t - 1 - d) := by
          have hi_eq : i = (i / 2 ^ t) * (2 ^ (t - 1 - d) * 2 ^ (d + 1)) + i % 2 ^ t := by
            rw [← hmul, mul_comm]; exact (Nat.div_add_mod i (2 ^ t)).symm
          conv_lhs => rw [hi_eq]
          rw [show (i / 2 ^ t) * (2 ^ (t - 1 - d) * 2 ^ (d + 1)) + i % 2 ^ t =
              i % 2 ^ t + (i / 2 ^ t * 2 ^ (d + 1)) * 2 ^ (t - 1 - d) by ring]
          rw [Nat.add_mul_div_right _ _ (by positivity), add_comm]
        rw [hi_div, show (i / 2 ^ t) * 2 ^ (d + 1) = 2 * ((i / 2 ^ t) * 2 ^ d) by ring,
          Nat.mul_add_mod]
        exact hbi
      · simp only [branchBit, show t + 1 - 1 - (d + 1) = t - 1 - d by omega]
        have hmul : 2 ^ t = 2 ^ (t - 1 - d) * 2 ^ (d + 1) := by
          rw [← pow_add]; congr 1; omega
        have hj_div : j / 2 ^ (t - 1 - d) =
            (j / 2 ^ t) * 2 ^ (d + 1) + (j % 2 ^ t) / 2 ^ (t - 1 - d) := by
          have hj_eq : j = (j / 2 ^ t) * (2 ^ (t - 1 - d) * 2 ^ (d + 1)) + j % 2 ^ t := by
            rw [← hmul, mul_comm]; exact (Nat.div_add_mod j (2 ^ t)).symm
          conv_lhs => rw [hj_eq]
          rw [show (j / 2 ^ t) * (2 ^ (t - 1 - d) * 2 ^ (d + 1)) + j % 2 ^ t =
              j % 2 ^ t + (j / 2 ^ t * 2 ^ (d + 1)) * 2 ^ (t - 1 - d) by ring]
          rw [Nat.add_mul_div_right _ _ (by positivity), add_comm]
        rw [hj_div, show (j / 2 ^ t) * 2 ^ (d + 1) = 2 * ((j / 2 ^ t) * 2 ^ d) by ring,
          Nat.mul_add_mod]
        exact hbj
    · -- Split at root `d = 0`: `i / 2^t = 0` and `j / 2^t = 1`
      have hi_lt : i < 2 ^ (t + 1) := lt_trans hij hj
      have hi_le : i / 2 ^ t ≤ j / 2 ^ t := Nat.div_le_div_right (le_of_lt hij)
      have hj_le1 : j / 2 ^ t ≤ 1 := by
        have : j < 2 * 2 ^ t := by linarith
        exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by linarith))
      have hi0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ((lt_of_le_of_ne hi_le hsplit).trans_le hj_le1))
      have hj1 : j / 2 ^ t = 1 := by omega
      refine ⟨0, Nat.succ_pos t, ?_, ?_, ?_⟩
      · simp [ancestorPrefix, Nat.div_eq_of_lt hi_lt, Nat.div_eq_of_lt hj]
      · simp [branchBit, hi0]
      · simp [branchBit, hj1]

/-- Consistent binary-tree cuts on occupied outputs `O ⊆ Fin (2 ^ t)` with
messages `w : Fin (2 ^ t) → ℕ`: every occupied output carries cut values `c d p`
at ancestor `(d, p)` such that left descendants satisfy `w i ≤ c d p` and
right descendants satisfy `c d p < w i`. -/
def ValidTreeCuts {t : ℕ} (O : Finset (Fin (2 ^ t))) (w : Fin (2 ^ t) → ℕ)
    (c : ℕ → ℕ → ℕ) : Prop :=
  ∀ i ∈ O, ∀ d < t,
    (branchBit t d i.1 = 0 → w i ≤ c d (ancestorPrefix t d i.1)) ∧
    (branchBit t d i.1 = 1 → c d (ancestorPrefix t d i.1) < w i)

/-- Forward direction (`routing.md` §4): if `ValidTreeCuts O w c` holds, then `w`
is strictly increasing on `O` (and hence injective on `O`). -/
theorem strictMonoOn_of_validTreeCuts {t : ℕ} (O : Finset (Fin (2 ^ t)))
    (w : Fin (2 ^ t) → ℕ) (c : ℕ → ℕ → ℕ)
    (hvalid : ValidTreeCuts O w c) :
    ∀ i ∈ O, ∀ j ∈ O, i < j → w i < w j := by
  intro i hi j hj hij
  obtain ⟨d, hd, hpref, hbi, hbj⟩ := exists_lca_of_lt hij j.2
  have h1 : w i ≤ c d (ancestorPrefix t d i.1) := (hvalid i hi d hd).1 hbi
  have h2 : c d (ancestorPrefix t d j.1) < w j := (hvalid j hj d hd).2 hbj
  rw [hpref] at h1
  exact lt_of_le_of_lt h1 h2

/-- Converse direction (`routing.md` §4): any strictly increasing assignment of
positive messages `w` on `O ⊆ Fin (2 ^ t)` admits valid tree cuts (taking the
maximum message in the left subtree, or `0` if empty). -/
theorem exists_validTreeCuts_of_strictMono {t : ℕ} (O : Finset (Fin (2 ^ t)))
    (w : Fin (2 ^ t) → ℕ)
    (hpos : ∀ i ∈ O, 0 < w i)
    (hmono : ∀ i ∈ O, ∀ j ∈ O, i < j → w i < w j) :
    ∃ c : ℕ → ℕ → ℕ, ValidTreeCuts O w c := by
  let leftSet : ℕ → ℕ → Finset (Fin (2 ^ t)) := fun d p =>
    O.filter (fun i => ancestorPrefix t d i.1 = p ∧ branchBit t d i.1 = 0)
  let c : ℕ → ℕ → ℕ := fun d p =>
    if h : (leftSet d p).Nonempty then ((leftSet d p).image w).max' (h.image w) else 0
  refine ⟨c, ?_⟩
  intro i hi d hd
  constructor
  · intro hbi
    have hmem : i ∈ leftSet d (ancestorPrefix t d i.1) :=
      Finset.mem_filter.mpr ⟨hi, rfl, hbi⟩
    have hne : (leftSet d (ancestorPrefix t d i.1)).Nonempty := ⟨i, hmem⟩
    simp only [c, dite_eq_left hne]
    exact Finset.le_max' _ _ (Finset.mem_image_of_mem w hmem)
  · intro hbi
    by_cases hne : (leftSet d (ancestorPrefix t d i.1)).Nonempty
    · simp only [c, dite_eq_left hne]
      have hmax_mem := Finset.max'_mem ((leftSet d (ancestorPrefix t d i.1)).image w) (hne.image w)
      rcases Finset.mem_image.mp hmax_mem with ⟨l, hl, hwl⟩
      rw [← hwl]
      rcases Finset.mem_filter.mp hl with ⟨hlO, hlpref, hlbit⟩
      have hlt : l < i := by
        change l.1 < i.1
        have hstep : 2 ^ (t - d) = 2 * 2 ^ (t - 1 - d) := by
          have : t - d = (t - 1 - d) + 1 := by omega
          rw [this, pow_succ, mul_comm]
        have hl_div : l.1 / 2 ^ (t - 1 - d) = 2 * (l.1 / 2 ^ (t - d)) + branchBit t d l.1 := by
          simp only [branchBit]
          have : l.1 / 2 ^ (t - d) = (l.1 / 2 ^ (t - 1 - d)) / 2 := by
            rw [hstep, mul_comm, Nat.div_div_eq_div_mul]
          rw [this]
          exact (Nat.div_add_mod (l.1 / 2 ^ (t - 1 - d)) 2).symm
        have hi_div : i.1 / 2 ^ (t - 1 - d) = 2 * (i.1 / 2 ^ (t - d)) + branchBit t d i.1 := by
          simp only [branchBit]
          have : i.1 / 2 ^ (t - d) = (i.1 / 2 ^ (t - 1 - d)) / 2 := by
            rw [hstep, mul_comm, Nat.div_div_eq_div_mul]
          rw [this]
          exact (Nat.div_add_mod (i.1 / 2 ^ (t - 1 - d)) 2).symm
        have hlt_div : l.1 / 2 ^ (t - 1 - d) < i.1 / 2 ^ (t - 1 - d) := by
          have : l.1 / 2 ^ (t - d) = i.1 / 2 ^ (t - d) := hlpref
          omega
        by_contra hge
        push Not at hge
        have := Nat.div_le_div_right (c := 2 ^ (t - 1 - d)) hge
        omega
      exact hmono l hlO i hi hlt
    · simp only [c, dite_eq_right hne]
      exact hpos i hi

/-! ## 3. Abstract global accounting identity (`amplification.md` §4, `coloring.md` §4) -/

/-- Cancellation after charging the successful and failed targets. The bound
on the total is a hypothesis here. -/
theorem global_accounting_bound (A f u total : ℕ)
    (hu : u ≤ f)
    (hbound : total + u + (f - u) ≤ A + f) :
    total ≤ A := by
  omega

end DensityFolkman
