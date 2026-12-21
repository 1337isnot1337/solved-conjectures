module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/AlgebraWordLevels.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66AlgebraWordTree

/-!
Section 4.2. Uniform lower and upper branch counts multiply along the tree.
These estimates do not require independence of successive targets.
-/

@[expose] public section

namespace Erdos66.Plane.WordTree

open Finset Remote

def levels (n : ℕ) := univ.filter (fun i : Fin 16 ↦ i.val < n)

@[simp] theorem mem_levels {n : ℕ} {i : Fin 16} : i ∈ levels n ↔ i.val < n := by
  simp [levels]

@[simp] theorem levels_zero : levels 0 = ∅ := by ext; simp

@[simp] theorem levels_full : levels 16 = univ := by
  ext i
  exact (mem_levels.trans (iff_true_intro i.isLt)).trans (iff_true_intro (mem_univ i)).symm

theorem levels_succ (i : Fin 16) : levels (i.val + 1) = insert i (levels i.val) := by
  ext j
  rw [mem_levels, mem_insert, mem_levels]
  omega

theorem levels_le (i : Fin 16) : levels (i.val + 1) = Iic i := by
  ext j
  rw [mem_levels, mem_Iic]
  omega

theorem prod_next (i : Fin 16) (a : Fin 16 → ℝ) :
    ∏ j ∈ levels (i.val + 1), a j = a i * ∏ j ∈ levels i.val, a j := by
  rw [levels_succ, prod_insert (by simp)]

variable {m : Fin 16 → ℕ} {F : Type*} [Field F] [DecidableEq F] [Fintype F]
    {n : ℕ} {i : Fin 16} {x : ChartWord m F} {Q : Selection m F}

namespace Process

variable (P : Process m F)

theorem next_lower (hq : Valid Q) {a : ℝ}
    (ha : ∀ h, h < m i → ∀ s, a ≤ ((Q i h s).card : ℝ)) :
    a * (P.nodes Q i.val).card ≤ ((P.nodes Q (i.val + 1)).card : ℝ) := by
  rw [P.next_card Q hq, Nat.cast_sum]
  calc
    _ = ∑ _ ∈ P.nodes Q i.val, a := by rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ _ := sum_le_sum fun _ _ ↦ ha _ (residue_lt _ _ _) _

theorem next_upper (hq : Valid Q) {b : ℝ}
    (hb : ∀ h, h < m i → ∀ s, ((Q i h s).card : ℝ) ≤ b) :
    ((P.nodes Q (i.val + 1)).card : ℝ) ≤ b * (P.nodes Q i.val).card := by
  rw [P.next_card Q hq, Nat.cast_sum]
  calc
    _ ≤ ∑ _ ∈ P.nodes Q i.val, b := sum_le_sum fun _ _ ↦ hb _ (residue_lt _ _ _) _
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]

theorem nodes_lower (hq : Valid Q) {a : Fin 16 → ℝ} (h0 : ∀ j, 0 ≤ a j)
    (ha : ∀ j h, h < m j → ∀ s, a j ≤ ((Q j h s).card : ℝ)) (hn : n ≤ 16) :
    ∏ j ∈ levels n, a j ≤ ((P.nodes Q n).card : ℝ) := by
  induction n with
  | zero => simp [zero_nodes]
  | succ n ih =>
    let j : Fin 16 := ⟨n, hn⟩
    change ∏ i ∈ levels (j.val + 1), a i ≤ ((P.nodes Q (j.val + 1)).card : ℝ)
    rw [prod_next]
    have hg := P.next_lower (i := j) (a := a j) hq (ha j)
    exact le_trans (mul_le_mul_of_nonneg_left (ih (by omega)) (h0 j)) hg

theorem nodes_upper (hq : Valid Q) {b : Fin 16 → ℝ} (h0 : ∀ j, 0 ≤ b j)
    (hb : ∀ j h, h < m j → ∀ s, ((Q j h s).card : ℝ) ≤ b j) (hn : n ≤ 16) :
    ((P.nodes Q n).card : ℝ) ≤ ∏ j ∈ levels n, b j := by
  induction n with
  | zero => simp [zero_nodes]
  | succ n ih =>
    let j : Fin 16 := ⟨n, hn⟩
    change ((P.nodes Q (j.val + 1)).card : ℝ) ≤ ∏ i ∈ levels (j.val + 1), b i
    rw [prod_next]
    have hg := P.next_upper (i := j) (b := b j) hq (hb j)
    exact le_trans hg (mul_le_mul_of_nonneg_left (ih (by omega)) (h0 j))

end Process

variable (A : Atlas m F)

def allRows : Selection m F := fun i h s ↦ (A i).rows h s

def fixedRows (b : Letters) : Selection m F :=
  fun i h s ↦ ((A i).rows h s).filter fun w ↦ (A i).code s w = (b.1 i, b.2 i)

def markedRows (j : Fin 16) : Selection m F :=
  fun i h s ↦ if i = j then (A i).repeated h s else (A i).rows h s

theorem valid_all : Valid (allRows A) := fun _ _ _ _ h ↦ (Chart.mem_rows.mp h).1

theorem valid_fixed (b : Letters) : Valid (fixedRows A b) :=
  fun _ _ _ _ h ↦ (Chart.mem_rows.mp (mem_filter.mp h).1).1

theorem valid_marked (j : Fin 16) : Valid (markedRows A j) := by
  intro i h s r hr
  unfold markedRows at hr
  split at hr
  · exact (Chart.mem_rows.mp (Chart.mem_repeated.mp hr).1).1
  · exact (Chart.mem_rows.mp hr).1

namespace Process

variable (P : Process m F)

theorem mem_all : x ∈ P.nodes (allRows A) 16 ↔ pair P.t P.N x ∈ wordPairs A P.f P.t P.N := by
  rw [mem_nodes, clip_full, and_iff_right rfl, pair_mem P.ht]
  exact ⟨fun h i ↦ h i i.isLt, fun h i _ ↦ h i⟩

theorem mem_fixed (b : Letters) :
    x ∈ P.nodes (fixedRows A b) 16 ↔
      pair P.t P.N x ∈ wordPairs A P.f P.t P.N ∧ codes A P.f (pair P.t P.N x) = b := by
  rw [mem_nodes, clip_full, and_iff_right rfl, pair_mem P.ht]
  constructor
  · intro h
    refine ⟨fun i ↦ (mem_filter.mp (h i i.isLt)).1, ?_⟩
    have he (i : Fin 16) : pairLetters A P.f (pair P.t P.N x) i = (b.1 i, b.2 i) := by
      rw [← entry_code]
      exact (mem_filter.mp (h i i.isLt)).2
    exact Prod.ext (funext fun i ↦ congrArg Prod.fst (he i))
      (funext fun i ↦ congrArg Prod.snd (he i))
  · rintro ⟨h, he⟩ i _
    refine mem_filter.mpr ⟨h i, ?_⟩
    rw [entry_code, pairLetters, he]

theorem image_all :
    (P.nodes (allRows A) 16).image (pair P.t P.N) = wordPairs A P.f P.t P.N := by
  ext w
  rw [mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (P.mem_all A).mp hx
  · intro hw
    exact ⟨w.1, (P.mem_all A).mpr (by rwa [← eq_pair P.ht hw]), (eq_pair P.ht hw).symm⟩

theorem image_fixed (b : Letters) :
    (P.nodes (fixedRows A b) 16).image (pair P.t P.N) =
      (wordPairs A P.f P.t P.N).filter fun w ↦ codes A P.f w = b := by
  ext w
  rw [mem_image, mem_filter]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (P.mem_fixed A b).mp hx
  · rintro ⟨hw, he⟩
    exact ⟨w.1, (P.mem_fixed A b).mpr (by rw [← eq_pair P.ht hw]; exact ⟨hw, he⟩),
      (eq_pair P.ht hw).symm⟩

end Process

end Erdos66.Plane.WordTree
