import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push

/-!
# Routing Network Accounting, Path Tracing, and Binary-Tree Output Ordering

Formalizes the deterministic accounting core of
`results/bollobas-erdos-tuza-maximum-sets/routing.md` §§2–5 and
`results/bollobas-erdos-tuza-maximum-sets/coloring.md` §4:

1. Path-edge unavailability lemma for senders (`routing.md` §5):
   If `S ⊆ Fin b` is a set of unavailable units (`s = S.card`), forbidding active
   slots `j` and `j + 1` in `Fin (b + 1)` leaves at most `b - s` available active
   slots when `s > 0`, and at most `b + 1` when `s = 0`.
2. Relay unavailability & triggered-nonfull lemma (`routing.md` §5):
   For `S ⊆ Fin b` (with unit `0` forbidding slot `0` and incoming ports, and unit
   `j ≥ 1` forbidding slots `j - 1` and `j`), a relay always contributes at most
   `b - s` in either mode; moreover, if triggered (`0 ∉ S` and ordinary slot `0`
   forbidden) and nonfull, it contributes at most `b - s - 1` in BOTH ordinary
   and active modes.
3. Complete binary tree output ordering (`routing.md` §4):
   - Forward direction: consistent ancestor cuts enforcing `w ≤ c` on left
     descendants and `w > c` on right descendants force strictly increasing
     messages across all occupied leaves.
   - Converse direction: any strictly increasing assignment of positive integers
     on a subset of leaves `Fin (2 ^ t)` admits ancestor cuts satisfying all
     left/right constraints.
4. Layered network path tracing (`routing.md` §3):
   Starting from every full sender, following unique-destination forward ports
   through columns `0..L` maps full senders injectively into the disjoint union
   of full outputs (carrying the sender's message) and triggered nonfull relays.
5. Global accounting inequality (`amplification.md` §4, `coloring.md` §4):
   `A + f - u - (f - u) = A`.
-/

namespace DensityFolkman

open Finset

/-! ## 1. Path-edge accounting for senders and relays (`routing.md` §5) -/

/-- For any subset `S ⊆ Fin b`, the set of active slots in `Fin (b + 1)` hit by
at least one endpoint `{j, j + 1}` of `j ∈ S`. -/
def senderHitSlots {b : ℕ} (S : Finset (Fin b)) : Finset (Fin (b + 1)) :=
  S.image Fin.castSucc ∪ S.image Fin.succ

/-- Key path-endpoint bound (`routing.md` §5):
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
  · simp only [hS, ↓reduceIte]
    have hhit := card_senderHitSlots_ge_succ S hS
    omega
  · simp only [hS, ↓reduceIte]
    have h0 : S.card = 0 :=
      Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hS)
    omega

/-- In a relay with `b` ordinary units `Fin b` (unit `0` + positive units `1..b-1`)
and `b` active slots `Fin b`:
- unit `0` forbids active slot `0`
- unit `j ≥ 1` forbids active slots `j - 1` and `j`. -/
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

/-- Relay active-mode bound (`routing.md` §5): always `A.card + S.card ≤ b`. -/
theorem relay_active_card_le {b : ℕ} (S A : Finset (Fin b))
    (hdisj : Disjoint A (relayHitSlots S)) :
    A.card + S.card ≤ b := by
  have hle : (A ∪ relayHitSlots S).card ≤ b := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (A ∪ relayHitSlots S)
  rw [Finset.card_union_of_disjoint hdisj] at hle
  have hhit := card_relayHitSlots_ge S
  omega

/-- Relay triggered-nonfull active-mode bound (`routing.md` §5):
if triggered (`0 ∉ S`) and nonfull (`A.card < b`), then `A.card + S.card + 1 ≤ b`. -/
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
  · have hScard : S.card = 0 :=
      Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hS)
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

/-- Ancestor node prefix at depth `d < t` for a leaf index `i < 2 ^ t`. -/
def ancestorPrefix (t d : ℕ) (i : ℕ) : ℕ := i / 2 ^ (t - d)

/-- Branch bit at depth `d < t` (`0` = left, `1` = right) for a leaf index `i < 2 ^ t`. -/
def branchBit (t d : ℕ) (i : ℕ) : ℕ := (i / 2 ^ (t - 1 - d)) % 2

/-- Two distinct natural numbers `i < j < 2 ^ t` have a unique most significant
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
    · have hmod_lt : i % 2 ^ t < j % 2 ^ t := by
        have hi := Nat.div_add_mod i (2 ^ t)
        have hj' := Nat.div_add_mod j (2 ^ t)
        rw [hsplit] at hi
        omega
      have hj_mod : j % 2 ^ t < 2 ^ t := Nat.mod_lt j (by positivity)
      obtain ⟨d, hd, hpref, hbi, hbj⟩ := ih hmod_lt hj_mod
      refine ⟨d + 1, by omega, ?_, ?_, ?_⟩
      · simp only [ancestorPrefix, Nat.succ_sub_succ_eq_sub]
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
    · have hi_lt : i < 2 ^ (t + 1) := lt_trans hij hj
      have hi_le : i / 2 ^ t ≤ j / 2 ^ t := Nat.div_le_div_right (le_of_lt hij)
      have hj_le1 : j / 2 ^ t ≤ 1 := by
        have : j < 2 * 2 ^ t := by linarith
        exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by linarith))
      have hlt_q : i / 2 ^ t < j / 2 ^ t := lt_of_le_of_ne hi_le hsplit
      have hi0 : i / 2 ^ t = 0 := Nat.lt_one_iff.mp (lt_of_lt_of_le hlt_q hj_le1)
      have hj1 : j / 2 ^ t = 1 :=
        le_antisymm hj_le1 (Nat.succ_le_of_lt (by rwa [hi0] at hlt_q))
      refine ⟨0, Nat.succ_pos t, ?_, ?_, ?_⟩
      · simp [ancestorPrefix, Nat.div_eq_of_lt hi_lt, Nat.div_eq_of_lt hj]
      · simp [branchBit, hi0]
      · simp [branchBit, hj1]

/-- Consistent binary-tree cuts on occupied outputs `O ⊆ Fin (2 ^ t)` with
messages `w : Fin (2 ^ t) → ℕ`. -/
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

/-- Injectivity corollary of `strictMonoOn_of_validTreeCuts`. -/
theorem injOn_of_validTreeCuts {t : ℕ} (O : Finset (Fin (2 ^ t)))
    (w : Fin (2 ^ t) → ℕ) (c : ℕ → ℕ → ℕ)
    (hvalid : ValidTreeCuts O w c) :
    Set.InjOn w (O : Set (Fin (2 ^ t))) := by
  intro i hi j hj heq
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact absurd heq (ne_of_lt (strictMonoOn_of_validTreeCuts O w c hvalid i hi j hj hlt))
  · rfl
  · exact absurd heq.symm (ne_of_lt (strictMonoOn_of_validTreeCuts O w c hvalid j hj i hi hgt))

/-- Converse direction (`routing.md` §4): any strictly increasing assignment of
positive messages `w` on `O ⊆ Fin (2 ^ t)` admits valid tree cuts. -/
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
    simp only [c, hne, ↓reduceDIte]
    exact Finset.le_max' _ _ (Finset.mem_image_of_mem w hmem)
  · intro hbi
    by_cases hne : (leftSet d (ancestorPrefix t d i.1)).Nonempty
    · simp only [c, hne, ↓reduceDIte]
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
    · simp only [c, hne, ↓reduceDIte]
      exact hpos i hi

/-! ## 3. Layered network path tracing and injective terminal charging (`routing.md` §3) -/

/-- Follow forward ports starting from a relay `r` in column `col` (at most `L - col` steps),
stopping at the first relay not in `isFull` or at the output column `L`. -/
def traceRelay {R : Type*} (L : ℕ) (isFull : R → Bool) (next : R → R) : ℕ → R → R
  | 0, r => r
  | fuel + 1, r => if isFull r then traceRelay L isFull next fuel (next r) else r

lemma traceRelay_spec {R : Type*} (L : ℕ) (col : R → ℕ)
    (isFull : R → Bool) (next : R → R) (msg : R → ℕ)
    (hcol_step : ∀ r, isFull r = true → col r < L → col (next r) = col r + 1)
    (hmsg_step : ∀ r, isFull r = true → col r < L → isFull (next r) = true →
      msg (next r) = msg r)
    (trig : R → Prop)
    (htrig_step : ∀ r, isFull r = true → col r < L → trig (next r)) :
    ∀ fuel r, col r + fuel = L → trig r →
      let t := traceRelay L isFull next fuel r
      trig t ∧
      ((col t = L ∧ isFull t = true ∧ msg t = msg r) ∨ isFull t = false) := by
  intro fuel
  induction fuel with
  | zero =>
    intro r hcol htrig
    simp only [traceRelay]
    cases hf : isFull r with
    | false => exact ⟨htrig, Or.inr (by simp)⟩
    | true => exact ⟨htrig, Or.inl ⟨by omega, by simp, by simp⟩⟩
  | succ k ih =>
    intro r hcol htrig
    simp only [traceRelay]
    cases hf : isFull r with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨htrig, Or.inr hf⟩
    | true =>
      simp only [↓reduceIte]
      have hlt : col r < L := by omega
      have hcol' : col (next r) + k = L := by
        have := hcol_step r hf hlt
        omega
      have htrig' : trig (next r) := htrig_step r hf hlt
      obtain ⟨ht_trig, ht_res⟩ := ih (next r) hcol' htrig'
      refine ⟨ht_trig, ?_⟩
      rcases ht_res with ⟨hL, hfull_t, hmsg_t⟩ | hfalse
      · cases hfn : isFull (next r) with
        | false =>
          exfalso
          cases k with
          | zero => simp [traceRelay, hfn] at hfull_t
          | succ k' => simp [traceRelay, hfn] at hfull_t
        | true =>
          exact Or.inl ⟨hL, hfull_t, hmsg_t.trans (hmsg_step r hf hlt hfn)⟩
      · exact Or.inr hfalse

/-- Non-merging injectivity (`routing.md` §3): if every relay has at most one
predecessor among full relays in the previous column, then `traceRelay` is
injective on any set of starting relays in the same column `col₀`. -/
lemma traceRelay_inj_same_col {R : Type*} (L : ℕ) (col : R → ℕ)
    (isFull : R → Bool) (next : R → R)
    (hcol_step : ∀ r, isFull r = true → col r < L → col (next r) = col r + 1)
    (hnext_inj : ∀ r₁ r₂, isFull r₁ = true → isFull r₂ = true →
      col r₁ < L → col r₂ < L → next r₁ = next r₂ → r₁ = r₂) :
    ∀ fuel r₁ r₂, col r₁ + fuel = L → col r₂ + fuel = L →
      traceRelay L isFull next fuel r₁ = traceRelay L isFull next fuel r₂ →
      r₁ = r₂ := by
  intro fuel
  induction fuel with
  | zero =>
    intro r₁ r₂ _ _ h
    simpa [traceRelay] using h
  | succ k ih =>
    intro r₁ r₂ hcol₁ hcol₂ heq
    have hcol_trace : ∀ f r, col r + f = L →
        col r ≤ col (traceRelay L isFull next f r) := by
      intro f
      induction f with
      | zero => intro r _; simp [traceRelay]
      | succ m ihm =>
        intro r hcm
        simp only [traceRelay]
        cases hf : isFull r with
        | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact le_rfl
        | true =>
          simp only [↓reduceIte]
          have hlt : col r < L := by omega
          have hstep := hcol_step r hf hlt
          have hle := ihm (next r) (by omega)
          omega
    simp only [traceRelay] at heq
    cases hf₁ : isFull r₁ with
    | false =>
      cases hf₂ : isFull r₂ with
      | false => simpa [hf₁, hf₂] using heq
      | true =>
        simp only [hf₁, hf₂, Bool.false_eq_true, ↓reduceIte] at heq
        have hlt₂ : col r₂ < L := by omega
        have hstep₂ := hcol_step r₂ hf₂ hlt₂
        have hle := hcol_trace k (next r₂) (by omega)
        rw [← heq] at hle
        omega
    | true =>
      cases hf₂ : isFull r₂ with
      | false =>
        simp only [hf₁, hf₂, Bool.false_eq_true, ↓reduceIte] at heq
        have hlt₁ : col r₁ < L := by omega
        have hstep₁ := hcol_step r₁ hf₁ hlt₁
        have hle := hcol_trace k (next r₁) (by omega)
        rw [heq] at hle
        omega
      | true =>
        simp only [hf₁, hf₂, ↓reduceIte] at heq
        have hlt₁ : col r₁ < L := by omega
        have hlt₂ : col r₂ < L := by omega
        have hstep₁ := hcol_step r₁ hf₁ hlt₁
        have hstep₂ := hcol_step r₂ hf₂ hlt₂
        have hnext_eq : next r₁ = next r₂ := ih (next r₁) (next r₂) (by omega) (by omega) heq
        exact hnext_inj r₁ r₂ hf₁ hf₂ hlt₁ hlt₂ hnext_eq

/-- Full sender-to-terminal charging theorem (`routing.md` §3, `coloring.md` §4):
Given full senders `S_full` sending injectively into column `0` relays, with
unique-destination forward ports among full relays and message propagation,
every full sender maps injectively to a triggered terminal relay that is either
a full output carrying that sender's message or a triggered nonfull relay.
Consequently `S_full.card ≤ (# distinct full outputs reached) + (# distinct triggered nonfull relays)`. -/
theorem full_senders_terminal_partition {Snd R : Type*} [DecidableEq Snd] [DecidableEq R]
    (L : ℕ) (S_full : Finset Snd) (dest : Snd → R) (smsg : Snd → ℕ)
    (col : R → ℕ) (isFull : R → Bool) (next : R → R) (rmsg : R → ℕ)
    (trig : R → Prop)
    (hdest_col : ∀ s ∈ S_full, col (dest s) = 0)
    (hdest_trig : ∀ s ∈ S_full, trig (dest s))
    (hdest_inj : Set.InjOn dest (S_full : Set Snd))
    (hdest_msg : ∀ s ∈ S_full, isFull (dest s) = true → rmsg (dest s) = smsg s)
    (hcol_step : ∀ r, isFull r = true → col r < L → col (next r) = col r + 1)
    (hmsg_step : ∀ r, isFull r = true → col r < L → isFull (next r) = true →
      rmsg (next r) = rmsg r)
    (htrig_step : ∀ r, isFull r = true → col r < L → trig (next r))
    (hnext_inj : ∀ r₁ r₂, isFull r₁ = true → isFull r₂ = true →
      col r₁ < L → col r₂ < L → next r₁ = next r₂ → r₁ = r₂) :
    ∃ (term : Snd → R),
      Set.InjOn term (S_full : Set Snd) ∧
      ∀ s ∈ S_full,
        trig (term s) ∧
        ((col (term s) = L ∧ isFull (term s) = true ∧ rmsg (term s) = smsg s) ∨
          isFull (term s) = false) := by
  let term : Snd → R := fun s => traceRelay L isFull next L (dest s)
  refine ⟨term, ?_, ?_⟩
  · intro s₁ hs₁ s₂ hs₂ heq
    have h1 : col (dest s₁) + L = L := by rw [hdest_col s₁ hs₁, zero_add]
    have h2 : col (dest s₂) + L = L := by rw [hdest_col s₂ hs₂, zero_add]
    have hdeq := traceRelay_inj_same_col L col isFull next hcol_step hnext_inj
      L (dest s₁) (dest s₂) h1 h2 heq
    exact hdest_inj hs₁ hs₂ hdeq
  · intro s hs
    have h1 : col (dest s) + L = L := by rw [hdest_col s hs, zero_add]
    obtain ⟨htrig, hres⟩ := traceRelay_spec L col isFull next rmsg
      hcol_step hmsg_step trig htrig_step L (dest s) h1 (hdest_trig s hs)
    refine ⟨htrig, ?_⟩
    rcases hres with ⟨hL, hfull_t, hmsg_t⟩ | hfalse
    · cases hf0 : isFull (dest s) with
      | false =>
        exfalso
        cases L with
        | zero => simp [traceRelay, hf0] at hfull_t
        | succ L' => simp [traceRelay, hf0] at hfull_t
      | true =>
        exact Or.inl ⟨hL, hfull_t, hmsg_t.trans (hdest_msg s hs hf0)⟩
    · exact Or.inr hfalse

/-! ## 4. Abstract global accounting identity (`amplification.md` §4, `coloring.md` §4) -/

/-- Abstract accounting theorem: `A + f - u - (f - u) = A`. -/
theorem global_accounting_bound (A f u total : ℕ)
    (hu : u ≤ f)
    (hbound : total + u + (f - u) ≤ A + f) :
    total ≤ A := by
  omega

end DensityFolkman
