import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

/-!
# Joining a labelled partition into one permutation

A partition of the positive integers into finite ordered blocks is stored through its successor
function.  The greedy joining procedure writes the blocks by increasing label and puts one
connector, taken from a reserved set of singletons, after every block.
-/

namespace ErdosAdjacentGcdPermutations

open Finset

/-- A partition of the positive integers into finite ordered blocks with labels.
`nxt n` is the entry after `n` in its block, or `0` when `n` is the last entry.  The rank `rk`
rules out cycles.  Labels are constant on blocks, are at most every adjacent gcd and every entry,
and only finitely many positive integers have a label below a given bound. -/
structure Part where
  nxt : ℕ → ℕ
  lab : ℕ → ℕ
  rk : ℕ → ℕ
  zero : nxt 0 = 0
  inj : ∀ m n, nxt m ≠ 0 → nxt m = nxt n → m = n
  rk_nxt : ∀ n, nxt n ≠ 0 → rk (nxt n) = rk n + 1
  lab_nxt : ∀ n, nxt n ≠ 0 → lab (nxt n) = lab n
  gcd_ge : ∀ n, 0 < n → nxt n ≠ 0 → lab n ≤ Nat.gcd n (nxt n)
  lab_le : ∀ n, 0 < n → lab n ≤ n
  fin : ∀ u, {n | 0 < n ∧ lab n ≤ u}.Finite

namespace Part

/-- An entry costs one position, and the last entry of a block pays for the connector as well. -/
def w (P : Part) (n : ℕ) : ℕ := if P.nxt n = 0 then 2 else 1

/-- The positive integers with label at most `u`. -/
noncomputable def low (P : Part) (u : ℕ) : Finset ℕ := (P.fin u).toFinset

/-- The total cost of the blocks with label at most `u`. -/
noncomputable def H (P : Part) (u : ℕ) : ℕ := ∑ n ∈ P.low u, P.w n

lemma mem_low (P : Part) {u n : ℕ} : n ∈ P.low u ↔ 0 < n ∧ P.lab n ≤ u := by
  simp [low]

lemma w_pos (P : Part) (n : ℕ) : 1 ≤ P.w n := by unfold w; split_ifs <;> omega

lemma w_le (P : Part) (n : ℕ) : P.w n ≤ 2 := by unfold w; split_ifs <;> omega

/-- `Z` is a reserved set of connectors: singleton blocks labelled by their value, with
arbitrarily large multiples of every positive integer. -/
structure Reserve (P : Part) (Z : Set ℕ) : Prop where
  pos : ∀ z ∈ Z, 0 < z
  last : ∀ z ∈ Z, P.nxt z = 0
  first : ∀ z ∈ Z, ∀ n, P.nxt n ≠ z
  lab : ∀ z ∈ Z, P.lab z = z
  supply : ∀ m N, 0 < m → ∃ z ∈ Z, N < z ∧ m ∣ z

/-- State of the joining procedure.  `pend = 0` when the last number written belongs to a block
written on purpose, and otherwise `pend` is the first entry of the block to be written next. -/
structure St where
  cur : ℕ
  pend : ℕ
  V : Finset ℕ
  C : Finset ℕ

/-- Label reached in a state. -/
def St.t (P : Part) (σ : St) : ℕ := if σ.pend = 0 then P.lab σ.cur else P.lab σ.pend

structure Inv (P : Part) (Z : Set ℕ) (i : ℕ) (σ : St) : Prop where
  pos : ∀ v ∈ σ.V ∪ σ.C, 0 < v
  CZ : ∀ c ∈ σ.C, c ∈ Z
  le : ∀ v ∈ σ.V, P.lab v ≤ σ.t P
  ge : ∀ n, 0 < n → n ∉ σ.V ∪ σ.C → σ.t P ≤ P.lab n
  pred : ∀ v, 0 < v → P.nxt v ≠ 0 → P.nxt v ∈ σ.V → v ∈ σ.V
  cost : i + 1 + (if σ.pend = 0 ∧ P.nxt σ.cur = 0 then 1 else 0) = ∑ v ∈ σ.V, P.w v
  cur0 : σ.pend = 0 → σ.cur ∈ σ.V
  nxt0 : σ.pend = 0 → P.nxt σ.cur ∉ σ.V
  succ : ∀ v ∈ σ.V, P.nxt v ≠ 0 → (σ.pend = 0 → v ≠ σ.cur) → P.nxt v ∈ σ.V
  cur1 : σ.pend ≠ 0 → σ.cur ∈ σ.C
  pend1 : σ.pend ≠ 0 → σ.pend ∉ σ.V ∪ σ.C ∧ (∀ n, P.nxt n ≠ σ.pend) ∧ σ.pend ∣ σ.cur

variable {P : Part} {Z : Set ℕ}

/-- The next block to write: an unwritten first entry with least label. -/
lemma exists_head (hZ : P.Reserve Z) (U : Finset ℕ)
    (hU : ∀ v ∈ U, P.nxt v ≠ 0 → P.nxt v ∈ U) :
    ∃ y, 0 < y ∧ y ∉ U ∧ (∀ n, P.nxt n ≠ y) ∧ ∀ n, 0 < n → n ∉ U → P.lab y ≤ P.lab n := by
  obtain ⟨z, -, hz, -⟩ := hZ.supply 1 (U.sup id) one_pos
  have hzU : z ∉ U := fun h => absurd (Finset.le_sup (f := id) h) (by simpa using hz)
  obtain ⟨y₀, ⟨h0, h1⟩, hmin⟩ := (measure P.lab).wf.has_min {n | 0 < n ∧ n ∉ U}
    ⟨z, by omega, hzU⟩
  obtain ⟨y, ⟨⟨hy0, hy1⟩, hy2⟩, hmin'⟩ := (measure P.rk).wf.has_min
    {n | (0 < n ∧ n ∉ U) ∧ P.lab n = P.lab y₀} ⟨y₀, ⟨h0, h1⟩, rfl⟩
  refine ⟨y, hy0, hy1, fun n hn => ?_, fun n hn hnU => ?_⟩
  · have hn0 : P.nxt n ≠ 0 := by omega
    have hnp : 0 < n := by
      rcases Nat.eq_zero_or_pos n with rfl | h
      · exact absurd P.zero hn0
      · exact h
    have h3 : n ∉ U := fun h => hy1 (hn ▸ hU n h hn0)
    refine hmin' n ⟨⟨hnp, h3⟩, ?_⟩ ?_
    · rw [← P.lab_nxt n hn0, hn, hy2]
    · change P.rk n < P.rk y
      have := P.rk_nxt n hn0
      rw [hn] at this
      omega
  · rw [hy2]
    exact not_lt.mp (hmin n ⟨hn, hnU⟩)

/-- What one step of the procedure guarantees. -/
def Rel (P : Part) (i : ℕ) (σ τ : St) : Prop :=
  τ.cur ∉ σ.V ∪ σ.C ∧ τ.V ∪ τ.C = insert τ.cur (σ.V ∪ σ.C) ∧
    (∃ t, t ≤ Nat.gcd σ.cur τ.cur ∧ i + 1 ≤ P.H t) ∧
    (σ.pend = 0 → P.nxt σ.cur ≠ 0 → τ.cur = P.nxt σ.cur)

lemma Inv.cost_le {i : ℕ} {σ : St} (h : Inv P Z i σ) : i + 1 ≤ P.H (σ.t P) := by
  have h1 := h.cost
  have h2 : ∑ v ∈ σ.V, P.w v ≤ P.H (σ.t P) := by
    refine Finset.sum_le_sum_of_subset fun v hv => ?_
    exact P.mem_low.2 ⟨h.pos v (mem_union_left _ hv), h.le v hv⟩
  omega

lemma exists_start (hZ : P.Reserve Z) : ∃ σ, Inv P Z 0 σ ∧ σ.V ∪ σ.C = {σ.cur} := by
  obtain ⟨y, h0, -, h2, h3⟩ := exists_head hZ ∅ (by simp)
  refine ⟨⟨y, 0, {y}, ∅⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by simp⟩
  · simpa using h0
  · simp
  · simp [St.t]
  · intro n hn _
    simpa [St.t] using h3 n hn (by simp)
  · intro v _ _ hv
    exact absurd (by simpa using hv) (h2 v)
  · simp only [true_and, sum_singleton, w]
    split_ifs <;> rfl
  · simp
  · simpa using h2 y
  · intro v hv _ h
    exact absurd (by simpa using hv) (h rfl)
  · simp
  · simp

lemma exists_step (hZ : P.Reserve Z) {i : ℕ} {σ : St} (h : Inv P Z i σ) :
    ∃ τ, Inv P Z (i + 1) τ ∧ Rel P i σ τ := by
  by_cases hp : σ.pend = 0
  · by_cases hn : P.nxt σ.cur = 0
    · -- end of a block: write a connector
      have hs : ∀ v ∈ σ.V, P.nxt v ≠ 0 → P.nxt v ∈ σ.V := fun v hv h0 =>
        h.succ v hv h0 fun _ hc => h0 (hc ▸ hn)
      obtain ⟨y, h0, h1, h2, h3⟩ := exists_head hZ (σ.V ∪ σ.C) (by
        intro v hv h0
        rcases mem_union.1 hv with hv | hv
        · exact mem_union_left _ (hs v hv h0)
        · exact absurd (hZ.last v (h.CZ v hv)) h0)
      have hc := h.pos _ (mem_union_left _ (h.cur0 hp))
      obtain ⟨z, hzZ, hz1, hz2⟩ := hZ.supply (σ.cur * y) (y + (σ.V ∪ σ.C).sup id)
        (Nat.mul_pos hc h0)
      have hzn : z ∉ σ.V ∪ σ.C := fun h' => by
        have := Finset.le_sup (f := id) h'
        simp only [id] at this
        omega
      have hty : σ.t P ≤ P.lab y := h.ge y h0 h1
      have hy0 : y ≠ 0 := by omega
      have ht : St.t P ⟨z, y, σ.V, insert z σ.C⟩ = P.lab y := by simp [St.t, hy0]
      have hsub : σ.V ∪ σ.C ⊆ σ.V ∪ insert z σ.C :=
        union_subset_union_right (subset_insert _ _)
      refine ⟨⟨z, y, σ.V, insert z σ.C⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
        hzn, union_insert _ _ _, ⟨σ.t P, ?_, h.cost_le⟩, fun _ h' => absurd hn h'⟩
      · intro v hv
        simp only [mem_union, mem_insert] at hv
        rcases hv with hv | rfl | hv
        · exact h.pos v (mem_union_left _ hv)
        · omega
        · exact h.pos v (mem_union_right _ hv)
      · intro c hc
        rcases mem_insert.1 hc with rfl | hc
        · exact hzZ
        · exact h.CZ c hc
      · intro v hv
        rw [ht]
        exact (h.le v hv).trans hty
      · intro n hn hnU
        rw [ht]
        exact h3 n hn fun h' => hnU (hsub h')
      · exact h.pred
      · have := h.cost
        simp only [hp, hn, and_self, ite_true] at this
        simp only [hy0, false_and, ite_false]
        omega
      · exact fun h' => absurd h' hy0
      · exact fun h' => absurd h' hy0
      · exact fun v hv h0 _ => hs v hv h0
      · exact fun _ => mem_insert_self _ _
      · refine fun _ => ⟨?_, h2, (Dvd.intro_left _ rfl).trans hz2⟩
        simp only [mem_union, mem_insert, not_or] at h1 ⊢
        exact ⟨h1.1, by omega, h1.2⟩
      · have h5 : σ.cur ∣ z := (Dvd.intro _ rfl).trans hz2
        simp only [Nat.gcd_eq_left h5, St.t, hp, ite_true]
        exact P.lab_le _ hc
    · -- continue inside a block
      have hcV := h.cur0 hp
      have hc := h.pos _ (mem_union_left _ hcV)
      set y := P.nxt σ.cur with hy
      have hyV : y ∉ σ.V := h.nxt0 hp
      have hyC : y ∉ σ.C := fun h' => hZ.first _ (h.CZ _ h') _ rfl
      have hlab : P.lab y = P.lab σ.cur := P.lab_nxt _ hn
      have hst : σ.t P = P.lab σ.cur := by simp [St.t, hp]
      have ht : St.t P ⟨y, 0, insert y σ.V, σ.C⟩ = P.lab σ.cur := by simp [St.t, hlab]
      have hsub : σ.V ∪ σ.C ⊆ insert y σ.V ∪ σ.C :=
        union_subset_union_left (subset_insert _ _)
      refine ⟨⟨y, 0, insert y σ.V, σ.C⟩, ⟨?_, h.CZ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
        ?_, insert_union _ _ _, ⟨σ.t P, ?_, h.cost_le⟩, fun _ _ => rfl⟩
      · intro v hv
        simp only [mem_union, mem_insert] at hv
        rcases hv with (rfl | hv) | hv
        · omega
        · exact h.pos v (mem_union_left _ hv)
        · exact h.pos v (mem_union_right _ hv)
      · intro v hv
        rw [ht]
        rcases mem_insert.1 hv with rfl | hv
        · exact hlab.le
        · exact hst ▸ h.le v hv
      · intro n hn hnU
        rw [ht, ← hst]
        exact h.ge n hn fun h' => hnU (hsub h')
      · intro v h0 h1 hv
        rcases mem_insert.1 hv with hv | hv
        · rw [P.inj v σ.cur h1 hv]
          exact mem_insert_of_mem hcV
        · exact mem_insert_of_mem (h.pred v h0 h1 hv)
      · have := h.cost
        simp only [hp, ← hy, hn, and_false, ite_false] at this
        rw [sum_insert hyV, ← this]
        simp only [true_and, w]
        split_ifs <;> omega
      · exact fun _ => mem_insert_self _ _
      · intro _ h'
        rcases eq_or_ne (P.nxt y) 0 with h0 | h0
        · rw [h0] at h'
          have := h.pos 0
          rcases mem_insert.1 h' with h' | h'
          · exact hn h'.symm
          · exact absurd (this (mem_union_left _ h')) (lt_irrefl _)
        · rcases mem_insert.1 h' with h' | h'
          · have := P.rk_nxt y h0
            rw [h'] at this
            omega
          · exact hyV (h.pred y (by omega) h0 h')
      · intro v hv h0 h1
        rcases mem_insert.1 hv with rfl | hv
        · exact absurd rfl (h1 rfl)
        · by_cases hvc : v = σ.cur
          · rw [hvc]
            exact mem_insert_self _ _
          · exact mem_insert_of_mem (h.succ v hv h0 fun _ => hvc)
      · exact fun h' => absurd rfl h'
      · exact fun h' => absurd rfl h'
      · simp [hyV, hyC]
      · rw [hst]
        exact P.gcd_ge _ hc hn
  · -- after a connector: start the pending block
    obtain ⟨h1, h2, h3⟩ := h.pend1 hp
    set y := σ.pend with hy
    have hst : σ.t P = P.lab y := by simp [St.t, ← hy, hp]
    have ht : St.t P ⟨y, 0, insert y σ.V, σ.C⟩ = P.lab y := by simp [St.t]
    have hyV : y ∉ σ.V := fun h' => h1 (mem_union_left _ h')
    have hsub : σ.V ∪ σ.C ⊆ insert y σ.V ∪ σ.C :=
      union_subset_union_left (subset_insert _ _)
    refine ⟨⟨y, 0, insert y σ.V, σ.C⟩, ⟨?_, h.CZ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      h1, insert_union _ _ _, ⟨σ.t P, ?_, h.cost_le⟩, fun h' => absurd h' hp⟩
    · intro v hv
      simp only [mem_union, mem_insert] at hv
      rcases hv with (rfl | hv) | hv
      · omega
      · exact h.pos v (mem_union_left _ hv)
      · exact h.pos v (mem_union_right _ hv)
    · intro v hv
      rw [ht]
      rcases mem_insert.1 hv with rfl | hv
      · exact le_rfl
      · exact hst ▸ h.le v hv
    · intro n hn hnU
      rw [ht, ← hst]
      exact h.ge n hn fun h' => hnU (hsub h')
    · intro v h0 h1' hv
      rcases mem_insert.1 hv with hv | hv
      · exact absurd hv (h2 v)
      · exact mem_insert_of_mem (h.pred v h0 h1' hv)
    · have := h.cost
      simp only [← hy, hp, false_and, ite_false] at this
      rw [sum_insert hyV, ← this]
      simp only [true_and, w]
      split_ifs <;> omega
    · exact fun _ => mem_insert_self _ _
    · intro _ h'
      rcases eq_or_ne (P.nxt y) 0 with h0 | h0
      · rw [h0] at h'
        rcases mem_insert.1 h' with h' | h'
        · exact hp h'.symm
        · exact absurd (h.pos 0 (mem_union_left _ h')) (lt_irrefl _)
      · rcases mem_insert.1 h' with h' | h'
        · exact h2 y h'
        · exact hyV (h.pred y (by omega) h0 h')
    · intro v hv h0 h1'
      rcases mem_insert.1 hv with rfl | hv
      · exact absurd rfl (h1' rfl)
      · exact mem_insert_of_mem (h.succ v hv h0 fun h' => absurd h' hp)
    · exact fun h' => absurd rfl h'
    · exact fun h' => absurd rfl h'
    · rw [hst]
      change _ ≤ Nat.gcd σ.cur y
      rw [Nat.gcd_eq_right h3]
      exact P.lab_le _ (by omega)

/-- What the joining procedure guarantees for the listing `a 0, a 1, …` that it produces.
Every edge has gcd at least some label `t` whose cost `H t` covers its one-based index.  The field
`before` describes the numbers written by the time that a non-connector `a i` is written: `V` holds
those written as part of a block and `C` the connectors. -/
structure Spec (P : Part) (Z : Set ℕ) (a : ℕ → ℕ) : Prop where
  inj : Function.Injective a
  pos : ∀ i, 0 < a i
  surj : ∀ n, 0 < n → ∃ i, a i = n
  edge : ∀ i, ∃ t, t ≤ Nat.gcd (a i) (a (i + 1)) ∧ i + 1 ≤ P.H t
  before : ∀ i, a i ∉ Z → ∃ V C : Finset ℕ, a i ∈ V ∧ (∀ c ∈ C, c ∈ Z) ∧
    (∀ v ∈ V, 0 < v ∧ P.lab v ≤ P.lab (a i)) ∧
    (∀ n, 0 < n → P.lab n < P.lab (a i) → n ∈ V ∪ C) ∧
    (∀ v, 0 < v → P.nxt v ≠ 0 → P.nxt v ∈ V → v ∈ V) ∧
    P.nxt (a i) ∉ V ∧ (P.nxt (a i) ≠ 0 → a (i + 1) = P.nxt (a i)) ∧
    i + 1 + (if P.nxt (a i) = 0 then 1 else 0) = ∑ v ∈ V, P.w v

/-- **Joining theorem.**  A labelled partition with a reserve of connectors can be joined into one
listing of the positive integers. -/
theorem join (hZ : P.Reserve Z) : ∃ a : ℕ → ℕ, P.Spec Z a := by
  classical
  choose! f hf using fun (i : ℕ) (σ : St) (h : Inv P Z i σ) => exists_step hZ h
  obtain ⟨σ₀, h₀, h₀'⟩ := exists_start hZ
  let s : ℕ → St := fun n => Nat.rec σ₀ (fun i σ => f i σ) n
  have hs : ∀ i, Inv P Z i (s i) := by
    intro i
    induction i with
    | zero => exact h₀
    | succ i ih => exact (hf i _ ih).1
  have hr : ∀ i, Rel P i (s i) (s (i + 1)) := fun i => (hf i _ (hs i)).2
  have hmono : ∀ i j, i ≤ j → (s i).V ∪ (s i).C ⊆ (s j).V ∪ (s j).C := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact subset_rfl
    | succ j _ ih => exact ih.trans ((hr j).2.1 ▸ subset_insert _ _)
  have hcur : ∀ i, (s i).cur ∈ (s i).V ∪ (s i).C := by
    intro i
    by_cases hp : (s i).pend = 0
    · exact mem_union_left _ ((hs i).cur0 hp)
    · exact mem_union_right _ ((hs i).cur1 hp)
  have hlt : ∀ i j, i < j → (s i).cur ≠ (s j).cur := by
    intro i j hij he
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    exact (hr k).1 (he ▸ hmono i k (by omega) (hcur i))
  have hall : ∀ i, ∀ n ∈ (s i).V ∪ (s i).C, ∃ j, (s j).cur = n := by
    intro i
    induction i with
    | zero =>
      intro n hn
      exact ⟨0, (mem_singleton.1 (h₀' ▸ hn)).symm⟩
    | succ i ih =>
      intro n hn
      rw [(hr i).2.1] at hn
      rcases mem_insert.1 hn with rfl | hn
      · exact ⟨i + 1, rfl⟩
      · exact ih n hn
  refine ⟨fun i => (s i).cur, ?_, fun i => (hs i).pos _ (hcur i), ?_, fun i => (hr i).2.2.1, ?_⟩
  · intro i j hij
    rcases lt_trichotomy i j with h | h | h
    · exact absurd hij (hlt i j h)
    · exact h
    · exact absurd hij.symm (hlt j i h)
  · intro n hn
    by_contra hne
    have hI := hs (P.H (P.lab n))
    have h1 := hI.cost
    have h2 := hI.ge n hn fun h => hne (hall _ n h)
    have h3 : ∑ v ∈ (s (P.H (P.lab n))).V, P.w v ≤ P.H (P.lab n) := by
      refine Finset.sum_le_sum_of_subset fun v hv => ?_
      exact P.mem_low.2 ⟨hI.pos v (mem_union_left _ hv), (hI.le v hv).trans h2⟩
    omega
  · intro i hi
    have hI := hs i
    have hp : (s i).pend = 0 := by
      by_contra hp
      exact hi (hI.CZ _ (hI.cur1 hp))
    have hst : (s i).t P = P.lab (s i).cur := by simp [St.t, hp]
    refine ⟨(s i).V, (s i).C, hI.cur0 hp, hI.CZ, fun v hv => ?_, fun n hn hlt => ?_, hI.pred,
      hI.nxt0 hp, fun h => (hr i).2.2.2 hp h, ?_⟩
    · exact ⟨hI.pos v (mem_union_left _ hv), hst ▸ hI.le v hv⟩
    · by_contra h
      change P.lab n < P.lab (s i).cur at hlt
      have := hI.ge n hn h
      omega
    · simpa [hp] using hI.cost

end Part

end ErdosAdjacentGcdPermutations
