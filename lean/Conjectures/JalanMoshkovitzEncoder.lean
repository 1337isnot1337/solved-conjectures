import Conjectures.JalanMoshkovitzCore
import Conjectures.JalanMoshkovitzLossless
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.NormNum

/-!
# Jalan–Moshkovitz: Recursive Metric-Group Encoder Lemma

Unconditional Lean 4 formalization of `results/jalan-moshkovitz-abelian-bias/encoder.md`:
1. Metric abelian groups (`GroupLength A`), instantiated by both the circle phase distance
   `phaseDist` on `ℝ` and the discrete length on any abelian group.
2. Local lossless expansion estimate (`encoder_local_estimate`): if `k` entries have length
   `≥ t` and `s ≤ α n` entries have length `≥ t / (2 D)`, then `P_n x` has at least
   `d k - 2 η d s` outputs of length `≥ t / (2 D)`.
3. Spielman-style recursive integer matrices `C_n` with `n ≤ T(n) ≤ 2n` rows containing the
   identity, working simultaneously for all metric abelian groups.
4. Combined descent-and-return induction proving that any input with a coordinate of length
   `≥ τ` produces at least `δ T(n)` outputs of length `≥ τ / (2 D)^(2 ⌈log₂ n⌉)`.
-/

namespace JalanMoshkovitz

open scoped BigOperators

/-! ## 1. Metric abelian groups (group lengths) -/

/-- A symmetric subadditive length function on an additive abelian group `A` (`encoder.md`). -/
structure GroupLength (A : Type*) [AddCommGroup A] where
  len : A → ℝ
  nonneg : ∀ x, 0 ≤ len x
  zero : len 0 = 0
  neg : ∀ x, len (-x) = len x
  add_le : ∀ x y, len (x + y) ≤ len x + len y

namespace GroupLength

variable {A : Type*} [AddCommGroup A]

theorem sum_le (L : GroupLength A) {ι : Type*} (s : Finset ι) (f : ι → A) :
    L.len (∑ i ∈ s, f i) ≤ ∑ i ∈ s, L.len (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [L.zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (L.add_le _ _).trans (add_le_add le_rfl ih)

theorem sub_le (L : GroupLength A) (x y : A) : L.len x - L.len y ≤ L.len (x + y) := by
  have h := L.add_le (x + y) (-y)
  rw [add_neg_cancel_right, L.neg] at h
  linarith

/-- Circle length on `ℝ` (measuring distance to the nearest integer). -/
noncomputable def circle : GroupLength ℝ where
  len := phaseDist
  nonneg := phaseDist_nonneg
  zero := phaseDist_zero
  neg := phaseDist_neg
  add_le := phaseDist_add_le

/-- Discrete length (`0` on `0`, `1` on every nonzero element) on any abelian group. -/
def discrete (A : Type*) [AddCommGroup A] [DecidableEq A] : GroupLength A where
  len x := if x = 0 then 0 else 1
  nonneg x := by split_ifs <;> norm_num
  zero := by simp
  neg x := by simp
  add_le x y := by
    by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [hx, hy]
    · split_ifs <;> norm_num

end GroupLength

/-! ## 2. Local bipartite-sum estimate (`encoder.md`) -/

/-- Output-sum linear map `P_n` associated to a bipartite graph `G`. -/
def graphSum {n m d D : ℕ} {α η : ℝ} (G : LosslessGraph n m d D α η)
    {A : Type*} [AddCommGroup A] (x : Fin n → A) (y : Fin m) : A :=
  ∑ i ∈ Finset.univ.filter (fun i => y ∈ G.adj i), x i

/-- **Local estimate** (`encoder.md`): if `k` entries of `x` have length `≥ t > 0` and
    `s ≤ α n` entries have length `≥ t / (2 D)`, then at least `d k - 2 η d s` outputs of
    `P_n x` have length `≥ t / (2 D)`. -/
theorem encoder_local_estimate {n m d D : ℕ} {α η : ℝ} (hD : 2 ≤ D) (_hη : 0 ≤ η)
    (G : LosslessGraph n m d D α η)
    {A : Type*} [AddCommGroup A] (L : GroupLength A)
    (x : Fin n → A) {t : ℝ} (ht : 0 < t)
    (hs : ((Finset.univ.filter (fun i : Fin n => t / (2 * (D : ℝ)) ≤ L.len (x i))).card : ℝ) ≤
      α * (n : ℝ)) :
    let K := Finset.univ.filter (fun i : Fin n => t ≤ L.len (x i))
    let S := Finset.univ.filter (fun i : Fin n => t / (2 * (D : ℝ)) ≤ L.len (x i))
    (d : ℝ) * (K.card : ℝ) - 2 * η * (d : ℝ) * (S.card : ℝ) ≤
      ((Finset.univ.filter (fun y : Fin m => t / (2 * (D : ℝ)) ≤ L.len (graphSum G x y))).card : ℝ) := by
  classical
  dsimp only
  set K := Finset.univ.filter (fun i : Fin n => t ≤ L.len (x i))
  set S := Finset.univ.filter (fun i : Fin n => t / (2 * (D : ℝ)) ≤ L.len (x i))
  have hDpos : (0 : ℝ) < (D : ℝ) := by positivity
  have hKS : K ⊆ S := by
    intro i hi
    rw [Finset.mem_filter] at hi ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have h2D : (1 : ℝ) ≤ 2 * (D : ℝ) := by
      have : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
      linarith
    have hdiv : t / (2 * (D : ℝ)) ≤ t := div_le_self (le_of_lt ht) h2D
    exact hdiv.trans hi.2
  set NS := S.biUnion G.adj
  set U₁ := NS.filter (fun y => (S.filter (fun i => y ∈ G.adj i)).card = 1)
  set U₂ := NS \ U₁
  have hU₁_sub : U₁ ⊆ NS := Finset.filter_subset _ _
  have hcard_NS : U₁.card + U₂.card = NS.card :=
    (add_comm U₁.card U₂.card).trans (Finset.card_sdiff_add_card_eq_card hU₁_sub)
  -- Edge double counting from S to NS: ∑_{y ∈ NS} deg_S(y) = d * |S|
  have hedge_S : ∑ y ∈ NS, (S.filter (fun i => y ∈ G.adj i)).card = d * S.card := by
    have h1 : ∑ y ∈ NS, (S.filter (fun i => y ∈ G.adj i)).card =
        ∑ y ∈ NS, ∑ i ∈ S, if y ∈ G.adj i then 1 else 0 := by
      apply Finset.sum_congr rfl; intro y _; rw [Finset.card_filter]
    rw [h1, Finset.sum_comm]
    have h2 : ∀ i ∈ S, ∑ y ∈ NS, (if y ∈ G.adj i then 1 else 0) = d := by
      intro i hi
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      have hsub : G.adj i ⊆ NS := Finset.subset_biUnion_of_mem G.adj hi
      have hfilt : NS.filter (fun y => y ∈ G.adj i) = G.adj i := by
        ext y; simp only [Finset.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
      rw [hfilt, G.left_deg i]
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
  -- Every y ∈ U₂ has deg_S(y) ≥ 2 (since y ∈ NS gives deg_S(y) ≥ 1 and y ∉ U₁ gives ≠ 1)
  have hdeg_U₂ : ∀ y ∈ U₂, 2 ≤ (S.filter (fun i => y ∈ G.adj i)).card := by
    intro y hy
    have hyNS : y ∈ NS := (Finset.mem_sdiff.mp hy).1
    have hynot : y ∉ U₁ := (Finset.mem_sdiff.mp hy).2
    rcases Finset.mem_biUnion.mp hyNS with ⟨i, hiS, hiy⟩
    have hpos : 1 ≤ (S.filter (fun j => y ∈ G.adj j)).card :=
      Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hiS, hiy⟩⟩
    have hne1 : (S.filter (fun j => y ∈ G.adj j)).card ≠ 1 := by
      intro heq
      exact hynot (Finset.mem_filter.mpr ⟨hyNS, heq⟩)
    omega
  have hedge_split : d * S.card = U₁.card + ∑ y ∈ U₂, (S.filter (fun i => y ∈ G.adj i)).card := by
    rw [← hedge_S, ← Finset.union_sdiff_of_subset hU₁_sub, Finset.sum_union Finset.disjoint_sdiff]
    congr 1
    have h1 : ∀ y ∈ U₁, (S.filter (fun i => y ∈ G.adj i)).card = 1 :=
      fun y hy => (Finset.mem_filter.mp hy).2
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
  -- Bound U₂.card and the number of S-edges into U₂
  have hU₂_bound : U₁.card + 2 * U₂.card ≤ d * S.card := by
    rw [hedge_split]
    have hsum2 : 2 * U₂.card ≤ ∑ y ∈ U₂, (S.filter (fun i => y ∈ G.adj i)).card := by
      calc
        2 * U₂.card = ∑ _y ∈ U₂, 2 := by simp [mul_comm]
        _ ≤ ∑ y ∈ U₂, (S.filter (fun i => y ∈ G.adj i)).card := Finset.sum_le_sum hdeg_U₂
    omega
  have hloss := G.lossless S hs
  have hU₂_edges_le : ((∑ y ∈ U₂, (S.filter (fun i => y ∈ G.adj i)).card : ℕ) : ℝ) ≤
      2 * η * (d : ℝ) * (S.card : ℝ) := by
    have h1 : (NS.card : ℝ) + (U₂.card : ℝ) ≤ (d : ℝ) * (S.card : ℝ) := by
      have : NS.card + U₂.card ≤ d * S.card := by omega
      exact_mod_cast this
    have h2 : (U₁.card : ℝ) + (U₂.card : ℝ) = (NS.card : ℝ) := by exact_mod_cast hcard_NS
    have h3 : (d : ℝ) * (S.card : ℝ) = (U₁.card : ℝ) +
        ((∑ y ∈ U₂, (S.filter (fun i => y ∈ G.adj i)).card : ℕ) : ℝ) := by
      exact_mod_cast hedge_split
    nlinarith
  -- Edges from K into U₁ hit distinct outputs in U₁, and every such output has length ≥ t / (2 D)
  set GoodOut := U₁.filter (fun y => ∃ i ∈ K, y ∈ G.adj i)
  have hGoodOut_sub : GoodOut ⊆
      Finset.univ.filter (fun y : Fin m => t / (2 * (D : ℝ)) ≤ L.len (graphSum G x y)) := by
    intro y hy
    rw [Finset.mem_filter] at hy ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases hy.2 with ⟨i, hiK, hiy⟩
    have hiS : i ∈ S := hKS hiK
    set N_y := Finset.univ.filter (fun j : Fin n => y ∈ G.adj j)
    have hiNy : i ∈ N_y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiy⟩
    have hsplit_sum : graphSum G x y = x i + ∑ j ∈ N_y.erase i, x j := by
      unfold graphSum
      rw [← Finset.add_sum_erase _ _ hiNy]
    rw [hsplit_sum]
    have hrest_small : ∀ j ∈ N_y.erase i, L.len (x j) < t / (2 * (D : ℝ)) := by
      intro j hj
      have hjne : j ≠ i := (Finset.mem_erase.mp hj).1
      have hjy : y ∈ G.adj j := (Finset.mem_filter.mp (Finset.mem_erase.mp hj).2).2
      have hjnotS : j ∉ S := by
        intro hjS
        have hcard1 : (S.filter (fun r => y ∈ G.adj r)).card = 1 := (Finset.mem_filter.mp hy.1).2
        have hsub2 : ({i, j} : Finset (Fin n)) ⊆ S.filter (fun r => y ∈ G.adj r) := by
          intro r hr
          simp only [Finset.mem_insert, Finset.mem_singleton] at hr
          rcases hr with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨hiS, hiy⟩
          · exact Finset.mem_filter.mpr ⟨hjS, hjy⟩
        have h2le := Finset.card_le_card hsub2
        rw [Finset.card_pair hjne.symm, hcard1] at h2le
        omega
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hjnotS
      exact hjnotS
    have hrest_card : (N_y.erase i).card ≤ D - 1 := by
      have h1 : (N_y.erase i).card + 1 = N_y.card := Finset.card_erase_add_one hiNy
      have h2 : N_y.card ≤ D := G.right_deg y
      omega
    have hrest_len : L.len (∑ j ∈ N_y.erase i, x j) ≤ ((D - 1 : ℕ) : ℝ) * (t / (2 * (D : ℝ))) := by
      calc
        L.len (∑ j ∈ N_y.erase i, x j) ≤ ∑ j ∈ N_y.erase i, L.len (x j) := L.sum_le _ _
        _ ≤ ∑ _j ∈ N_y.erase i, (t / (2 * (D : ℝ))) :=
            Finset.sum_le_sum (fun j hj => le_of_lt (hrest_small j hj))
        _ = ((N_y.erase i).card : ℝ) * (t / (2 * (D : ℝ))) := by simp
        _ ≤ ((D - 1 : ℕ) : ℝ) * (t / (2 * (D : ℝ))) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hrest_card) (by positivity)
    have hxi : t ≤ L.len (x i) := (Finset.mem_filter.mp hiK).2
    have hsub := L.sub_le (x i) (∑ j ∈ N_y.erase i, x j)
    have hD1 : ((D - 1 : ℕ) : ℝ) = (D : ℝ) - 1 := by
      rw [Nat.cast_sub (show 1 ≤ D by omega), Nat.cast_one]
    rw [hD1] at hrest_len
    have halg : t - ((D : ℝ) - 1) * (t / (2 * (D : ℝ))) ≥ t / (2 * (D : ℝ)) := by
      have hDR : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
      have h1 : ((D : ℝ) - 1) * (t / (2 * (D : ℝ))) + t / (2 * (D : ℝ)) = t / 2 := by
        field_simp [ne_of_gt hDpos]; ring
      linarith
    linarith
  -- Count K-edges: d * |K| = ∑_{y ∈ GoodOut} deg_K(y) + ∑_{y ∈ U₂} deg_K(y) ≤ |GoodOut| + ∑_{y ∈ U₂} deg_S(y)
  have hedge_K : d * K.card ≤ GoodOut.card + ∑ y ∈ U₂, (S.filter (fun i => y ∈ G.adj i)).card := by
    have hK_all : d * K.card = ∑ y ∈ NS, (K.filter (fun i => y ∈ G.adj i)).card := by
      have h1 : ∑ y ∈ NS, (K.filter (fun i => y ∈ G.adj i)).card =
          ∑ y ∈ NS, ∑ i ∈ K, if y ∈ G.adj i then 1 else 0 := by
        apply Finset.sum_congr rfl; intro y _; rw [Finset.card_filter]
      rw [h1, Finset.sum_comm]
      have h2 : ∀ i ∈ K, ∑ y ∈ NS, (if y ∈ G.adj i then 1 else 0) = d := by
        intro i hi
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        have hsub : G.adj i ⊆ NS := Finset.subset_biUnion_of_mem G.adj (hKS hi)
        have hfilt : NS.filter (fun y => y ∈ G.adj i) = G.adj i := by
          ext y; simp only [Finset.mem_filter]
          exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
        rw [hfilt, G.left_deg i]
      rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hK_all, ← Finset.union_sdiff_of_subset hU₁_sub, Finset.sum_union Finset.disjoint_sdiff]
    apply Nat.add_le_add
    · have hU₁_K : ∑ y ∈ U₁, (K.filter (fun i => y ∈ G.adj i)).card ≤ GoodOut.card := by
        calc
          ∑ y ∈ U₁, (K.filter (fun i => y ∈ G.adj i)).card
              = ∑ y ∈ GoodOut, (K.filter (fun i => y ∈ G.adj i)).card := by
                rw [← Finset.sum_subset (Finset.filter_subset (fun y => ∃ i ∈ K, y ∈ G.adj i) U₁)]
                intro y hyU₁ hynot
                have hnone : ∀ i ∈ K, y ∉ G.adj i := by
                  intro i hi hiy
                  exact hynot (Finset.mem_filter.mpr ⟨hyU₁, ⟨i, hi, hiy⟩⟩)
                have hempty : K.filter (fun i => y ∈ G.adj i) = ∅ := by
                  ext i; simp; exact hnone i
                simp [hempty]
          _ ≤ ∑ _y ∈ GoodOut, 1 := by
                apply Finset.sum_le_sum; intro y hy
                have h1 : (K.filter (fun i => y ∈ G.adj i)).card ≤
                    (S.filter (fun i => y ∈ G.adj i)).card :=
                  Finset.card_le_card (Finset.filter_subset_filter _ hKS)
                have h2 : (S.filter (fun i => y ∈ G.adj i)).card = 1 :=
                  (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2
                omega
          _ = GoodOut.card := by simp
      exact hU₁_K
    · apply Finset.sum_le_sum; intro y _
      exact Finset.card_le_card (Finset.filter_subset_filter _ hKS)
  have hedge_K_R : (d : ℝ) * (K.card : ℝ) ≤
      (GoodOut.card : ℝ) + ((∑ y ∈ U₂, (S.filter (fun i => y ∈ G.adj i)).card : ℕ) : ℝ) := by
    exact_mod_cast hedge_K
  have hGoodOut_le : (GoodOut.card : ℝ) ≤
      ((Finset.univ.filter (fun y : Fin m => t / (2 * (D : ℝ)) ≤ L.len (graphSum G x y))).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hGoodOut_sub
  linarith

/-! ## 3. Spielman recursive integer matrices and spread lemma (`encoder.md`) -/

/-- Apply an integer matrix `M : Fin r → Fin c → ℤ` to a vector `x : Fin c → A`. -/
def matApply {r c : ℕ} {A : Type*} [AddCommGroup A]
    (M : Fin r → Fin c → ℤ) (x : Fin c → A) (i : Fin r) : A :=
  ∑ j : Fin c, (M i j) • x j

/-- Bundled integer encoder matrix with `rows` rows and `n` columns. -/
structure EncMat (n : ℕ) where
  rows : ℕ
  mat : Fin rows → Fin n → ℤ

/-- Base identity encoder matrix (`n` rows). -/
def encBase (n : ℕ) : EncMat n where
  rows := n
  mat i j := if i = j then 1 else 0

private theorem encBase_apply {A : Type*} [AddCommGroup A] (n : ℕ) (x : Fin n → A) (i : Fin n) :
    matApply (encBase n).mat x i = x i := by
  unfold matApply encBase
  have hsum : ∑ j : Fin n, (if i = j then (1 : ℤ) else 0) • x j =
      ∑ j : Fin n, if j = i then x j else 0 := by
    apply Finset.sum_congr rfl; intro j _
    by_cases h : j = i
    · subst h; simp
    · have h' : i ≠ j := Ne.symm h
      simp [h, h']
  rw [hsum, Finset.sum_ite_eq' Finset.univ i]
  simp

/-- Non-recursive Spielman combination step (`encoder.md`): stacks identity (`n` rows),
    middle matrix `prev.mat ∘ P_n` (`prev.rows` rows), and parity `P_{T(m)} ∘ prev.mat ∘ P_n`
    (`prev.rows / 4` rows). -/
def encCombine {n m d D : ℕ} {α η : ℝ}
    (G₁ : LosslessGraph n m d D α η)
    (prev : EncMat m)
    (G₂ : LosslessGraph prev.rows (prev.rows / 4) d D α η) : EncMat n where
  rows := (n + prev.rows) + prev.rows / 4
  mat :=
    let middle (r : Fin prev.rows) (j : Fin n) : ℤ := ∑ y ∈ G₁.adj j, prev.mat r y
    Fin.addCases
      (Fin.addCases
        (fun i j => if i = j then 1 else 0)
        (fun r j => middle r j))
      (fun r2 j => ∑ r1 ∈ Finset.univ.filter (fun r1 => r2 ∈ G₂.adj r1), middle r1 j)

private theorem encCombine_apply_sys {n m d D : ℕ} {α η : ℝ}
    (G₁ : LosslessGraph n m d D α η) (prev : EncMat m)
    (G₂ : LosslessGraph prev.rows (prev.rows / 4) d D α η)
    {A : Type*} [AddCommGroup A] (x : Fin n → A) (i : Fin n) :
    matApply (encCombine G₁ prev G₂).mat x
      (Fin.castAdd (prev.rows / 4) (Fin.castAdd prev.rows i)) = x i := by
  unfold matApply encCombine
  simp only [Fin.addCases_left]
  have hsum : ∑ j : Fin n, (if i = j then (1 : ℤ) else 0) • x j =
      ∑ j : Fin n, if j = i then x j else 0 := by
    apply Finset.sum_congr rfl; intro j _
    by_cases h : j = i
    · subst h; simp
    · have h' : i ≠ j := Ne.symm h
      simp [h, h']
  rw [hsum, Finset.sum_ite_eq' Finset.univ i]
  simp

private theorem encCombine_middle_aux {n m d D : ℕ} {α η : ℝ}
    (G₁ : LosslessGraph n m d D α η) (prev : EncMat m)
    {A : Type*} [AddCommGroup A] (x : Fin n → A) (r : Fin prev.rows) :
    ∑ j : Fin n, (∑ y ∈ G₁.adj j, prev.mat r y) • x j =
      matApply prev.mat (graphSum G₁ x) r := by
  unfold matApply graphSum
  simp_rw [Finset.sum_smul]
  have hlhs : ∑ j : Fin n, ∑ y ∈ G₁.adj j, prev.mat r y • x j =
      ∑ j : Fin n, ∑ y : Fin m, if y ∈ G₁.adj j then prev.mat r y • x j else 0 := by
    apply Finset.sum_congr rfl; intro j _
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [hlhs, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro y _
  rw [Finset.smul_sum, Finset.sum_filter]

private theorem encCombine_apply_mid {n m d D : ℕ} {α η : ℝ}
    (G₁ : LosslessGraph n m d D α η) (prev : EncMat m)
    (G₂ : LosslessGraph prev.rows (prev.rows / 4) d D α η)
    {A : Type*} [AddCommGroup A] (x : Fin n → A) (r : Fin prev.rows) :
    matApply (encCombine G₁ prev G₂).mat x
      (Fin.castAdd (prev.rows / 4) (Fin.natAdd n r)) =
      matApply prev.mat (graphSum G₁ x) r := by
  unfold matApply encCombine
  simp only [Fin.addCases_left, Fin.addCases_right]
  exact encCombine_middle_aux G₁ prev x r

private theorem encCombine_apply_par {n m d D : ℕ} {α η : ℝ}
    (G₁ : LosslessGraph n m d D α η) (prev : EncMat m)
    (G₂ : LosslessGraph prev.rows (prev.rows / 4) d D α η)
    {A : Type*} [AddCommGroup A] (x : Fin n → A) (r2 : Fin (prev.rows / 4)) :
    matApply (encCombine G₁ prev G₂).mat x (Fin.natAdd (n + prev.rows) r2) =
      graphSum G₂ (matApply prev.mat (graphSum G₁ x)) r2 := by
  unfold matApply encCombine graphSum
  simp only [Fin.addCases_right]
  have h1 : ∀ j : Fin n,
      (∑ r1 ∈ Finset.univ.filter (fun r1 => r2 ∈ G₂.adj r1), ∑ y ∈ G₁.adj j, prev.mat r1 y) • x j =
      ∑ r1 ∈ Finset.univ.filter (fun r1 => r2 ∈ G₂.adj r1), (∑ y ∈ G₁.adj j, prev.mat r1 y) • x j :=
    fun _ => Finset.sum_smul
  simp_rw [h1]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro r1 _
  exact encCombine_middle_aux G₁ prev x r1

/-- Fuel-based structural recursion building the Spielman encoder matrix (`encoder.md`).
    Structural recursion on `fuel` avoids `WellFounded.fix` overhead completely. -/
noncomputable def encBuildFuel {d D n₀ : ℕ} {α : ℝ} (hn₀ : 8 ≤ n₀)
    (F : ∀ n, n₀ ≤ n → LosslessGraph n (n / 4) d D α (1 / 256)) :
    (fuel n : ℕ) → EncMat n
  | 0, n => encBase n
  | fuel + 1, n =>
    if h : n < 8 * n₀ then encBase n
    else
      let prev := encBuildFuel hn₀ F fuel (n / 4)
      if hp : n₀ ≤ prev.rows then
        encCombine (F n (by omega)) prev (F prev.rows hp)
      else encBase n

private theorem encBuildFuel_rows_ge {d D n₀ : ℕ} {α : ℝ} (hn₀ : 8 ≤ n₀)
    (F : ∀ n, n₀ ≤ n → LosslessGraph n (n / 4) d D α (1 / 256)) :
    ∀ fuel n, n ≤ (encBuildFuel hn₀ F fuel n).rows
  | 0, _ => le_rfl
  | fuel + 1, n => by
    unfold encBuildFuel
    split_ifs with h1
    · exact le_rfl
    · dsimp only
      split_ifs with h2
      · dsimp [encCombine]; omega
      · exact le_rfl

private theorem encBuildFuel_rows_le {d D n₀ : ℕ} {α : ℝ} (hn₀ : 8 ≤ n₀)
    (F : ∀ n, n₀ ≤ n → LosslessGraph n (n / 4) d D α (1 / 256)) :
    ∀ fuel n, (encBuildFuel hn₀ F fuel n).rows ≤ 2 * n
  | 0, n => by dsimp [encBuildFuel, encBase]; omega
  | fuel + 1, n => by
    unfold encBuildFuel
    split_ifs with h1
    · dsimp [encBase]; omega
    · dsimp only
      split_ifs with h2
      · dsimp [encCombine]
        have ih := encBuildFuel_rows_le hn₀ F fuel (n / 4)
        omega
      · dsimp [encBase]; omega

private theorem encBuildFuel_eq_of_le {d D n₀ : ℕ} {α : ℝ} (hn₀ : 8 ≤ n₀)
    (F : ∀ n, n₀ ≤ n → LosslessGraph n (n / 4) d D α (1 / 256)) :
    ∀ fuel₁ fuel₂ n, n ≤ fuel₁ → n ≤ fuel₂ →
      encBuildFuel hn₀ F fuel₁ n = encBuildFuel hn₀ F fuel₂ n
  | 0, fuel₂, n, h1, _ => by
    have hn0 : n = 0 := by omega
    subst hn0
    cases fuel₂ with
    | zero => rfl
    | succ f₂ =>
      have hlt : 0 < 8 * n₀ := by omega
      simp [encBuildFuel, hlt]
  | fuel₁ + 1, 0, n, _, h2 => by
    have hn0 : n = 0 := by omega
    subst hn0
    have hlt : 0 < 8 * n₀ := by omega
    simp [encBuildFuel, hlt]
  | fuel₁ + 1, fuel₂ + 1, n, h1, h2 => by
    unfold encBuildFuel
    by_cases hlt : n < 8 * n₀
    · simp only [hlt, ↓reduceDIte]
    · simp only [hlt, ↓reduceDIte]
      have hm1 : n / 4 ≤ fuel₁ := by omega
      have hm2 : n / 4 ≤ fuel₂ := by omega
      have hprev := encBuildFuel_eq_of_le hn₀ F fuel₁ fuel₂ (n / 4) hm1 hm2
      generalize encBuildFuel hn₀ F fuel₁ (n / 4) = p₁ at hprev ⊢
      subst hprev
      rfl

/-- Canonical Spielman encoder matrix for input size `n`. -/
noncomputable def encBuild {d D n₀ : ℕ} {α : ℝ} (hn₀ : 8 ≤ n₀)
    (F : ∀ n, n₀ ≤ n → LosslessGraph n (n / 4) d D α (1 / 256)) (n : ℕ) : EncMat n :=
  encBuildFuel hn₀ F n n

private theorem encBuild_of_lt {d D n₀ : ℕ} {α : ℝ} (hn₀ : 8 ≤ n₀)
    (F : ∀ n, n₀ ≤ n → LosslessGraph n (n / 4) d D α (1 / 256)) {n : ℕ} (h : n < 8 * n₀) :
    encBuild hn₀ F n = encBase n := by
  unfold encBuild
  cases n with
  | zero => rfl
  | succ k => simp [encBuildFuel, h]

private theorem encBuild_of_ge {d D n₀ : ℕ} {α : ℝ} (hn₀ : 8 ≤ n₀)
    (F : ∀ n, n₀ ≤ n → LosslessGraph n (n / 4) d D α (1 / 256)) {n : ℕ} (hn : 8 * n₀ ≤ n) :
    have hTm : n₀ ≤ (encBuild hn₀ F (n / 4)).rows :=
      le_trans (by omega) (encBuildFuel_rows_ge hn₀ F (n / 4) (n / 4))
    encBuild hn₀ F n =
      encCombine (F n (by omega)) (encBuild hn₀ F (n / 4))
        (F (encBuild hn₀ F (n / 4)).rows hTm) := by
  have hTm : n₀ ≤ (encBuild hn₀ F (n / 4)).rows :=
    le_trans (by omega) (encBuildFuel_rows_ge hn₀ F (n / 4) (n / 4))
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  unfold encBuild
  unfold encBuildFuel
  have hnot : ¬ k + 1 < 8 * n₀ := by omega
  simp only [hnot, ↓reduceDIte]
  have hprev : encBuildFuel hn₀ F k ((k + 1) / 4) =
      encBuildFuel hn₀ F ((k + 1) / 4) ((k + 1) / 4) :=
    encBuildFuel_eq_of_le hn₀ F k ((k + 1) / 4) ((k + 1) / 4) (by omega) le_rfl
  generalize encBuildFuel hn₀ F k ((k + 1) / 4) = p₁ at hprev ⊢
  subst hprev
  change (if hp : n₀ ≤ (encBuild hn₀ F ((k + 1) / 4)).rows then _ else _) = _
  simp only [hTm, ↓reduceDIte]

private theorem encBuild_rows_ge {d D n₀ : ℕ} {α : ℝ} (hn₀ : 8 ≤ n₀)
    (F : ∀ n, n₀ ≤ n → LosslessGraph n (n / 4) d D α (1 / 256)) (n : ℕ) :
    n ≤ (encBuild hn₀ F n).rows :=
  encBuildFuel_rows_ge hn₀ F n n

private theorem encBuild_rows_le {d D n₀ : ℕ} {α : ℝ} (hn₀ : 8 ≤ n₀)
    (F : ∀ n, n₀ ≤ n → LosslessGraph n (n / 4) d D α (1 / 256)) (n : ℕ) :
    (encBuild hn₀ F n).rows ≤ 2 * n :=
  encBuildFuel_rows_le hn₀ F n n

private theorem encBuild_rows_ratio {d D n₀ : ℕ} {α : ℝ} (hn₀ : 8 ≤ n₀)
    (F : ∀ n, n₀ ≤ n → LosslessGraph n (n / 4) d D α (1 / 256)) {n : ℕ} (hn : 8 * n₀ ≤ n) :
    (encBuild hn₀ F n).rows ≤ 16 * (encBuild hn₀ F (n / 4)).rows := by
  have heq := encBuild_of_ge hn₀ F hn
  rw [heq]
  dsimp [encCombine]
  have hge := encBuild_rows_ge hn₀ F (n / 4)
  omega

/-- Helper: count transfer through `EncMat` equality. -/
private theorem matApply_count_congr {n : ℕ} {E₁ E₂ : EncMat n} (hE : E₁ = E₂)
    {A : Type*} [AddCommGroup A] (L : GroupLength A) (x : Fin n → A) (τ : ℝ) :
    (Finset.univ.filter (fun r : Fin E₁.rows => τ ≤ L.len (matApply E₁.mat x r))).card =
    (Finset.univ.filter (fun r : Fin E₂.rows => τ ≤ L.len (matApply E₂.mat x r))).card := by
  subst hE; rfl

/-- Systematic lower bound: any `EncMat` equal to `encBase` or `encCombine` preserves all
    `k` input coordinates of length `≥ t`. -/
private theorem encBuild_sys_count_ge {d D n₀ : ℕ} {α : ℝ} (hn₀ : 8 ≤ n₀)
    (F : ∀ n, n₀ ≤ n → LosslessGraph n (n / 4) d D α (1 / 256))
    {A : Type*} [AddCommGroup A] (L : GroupLength A)
    (a : ℕ) (x : Fin a → A) (t : ℝ) :
    (Finset.univ.filter (fun i : Fin a => t ≤ L.len (x i))).card ≤
      (Finset.univ.filter (fun r : Fin (encBuild hn₀ F a).rows =>
        t ≤ L.len (matApply (encBuild hn₀ F a).mat x r))).card := by
  classical
  by_cases hlt : a < 8 * n₀
  · rw [matApply_count_congr (encBuild_of_lt hn₀ F hlt)]
    have hEq : Finset.univ.filter (fun i : Fin a => t ≤ L.len (x i)) =
        Finset.univ.filter (fun r : Fin a =>
          t ≤ L.len (matApply (encBase a).mat x r)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, encBase_apply]
    exact le_of_eq (congrArg Finset.card hEq)
  · push Not at hlt
    rw [matApply_count_congr (encBuild_of_ge hn₀ F hlt)]
    set prev := encBuild hn₀ F (a / 4)
    have hTm : n₀ ≤ prev.rows := le_trans (by omega) (encBuild_rows_ge hn₀ F (a / 4))
    set G₁ := F a (by omega)
    set G₂ := F prev.rows hTm
    let emb : Fin a ↪ Fin (encCombine G₁ prev G₂).rows :=
      ⟨fun i => Fin.castAdd (prev.rows / 4) (Fin.castAdd prev.rows i),
       fun _ _ h => Fin.ext (by have := congrArg Fin.val h; simpa using this)⟩
    have hsub : (Finset.univ.filter (fun i : Fin a => t ≤ L.len (x i))).map emb ⊆
        Finset.univ.filter (fun r : Fin (encCombine G₁ prev G₂).rows =>
          t ≤ L.len (matApply (encCombine G₁ prev G₂).mat x r)) := by
      intro r hr
      rcases Finset.mem_map.mp hr with ⟨i, hi, rfl⟩
      rw [Finset.mem_filter] at hi ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      change t ≤ L.len (matApply (encCombine G₁ prev G₂).mat x
        (Fin.castAdd (prev.rows / 4) (Fin.castAdd prev.rows i)))
      rw [encCombine_apply_sys]
      exact hi.2
    have hcard := Finset.card_le_card hsub
    rwa [Finset.card_map] at hcard

/-- Combined descent-and-return induction for `encBuild` (`encoder.md`). -/
private theorem encoder_descent_return {d D n₀ : ℕ} {α : ℝ}
    (hd : 64 ≤ d) (hD : 2 ≤ D) (hn₀ : 8 ≤ n₀) (hα : 0 < α)
    (F : ∀ n, n₀ ≤ n → LosslessGraph n (n / 4) d D α (1 / 256))
    {A : Type*} [AddCommGroup A] (L : GroupLength A) :
    let δ : ℝ := min (1 / (8 * (n₀ : ℝ))) (α / 16)
    ∀ (a : ℕ) (x : Fin a → A) (t : ℝ) (k : ℕ),
      0 < t → 1 ≤ k →
      k ≤ (Finset.univ.filter (fun i : Fin a => t ≤ L.len (x i))).card →
      ∃ e_d e_u : ℕ,
        e_u ≤ e_d ∧
        2 ^ e_d * k ≤ a ∧
        δ * ((encBuild hn₀ F a).rows : ℝ) ≤
          ((Finset.univ.filter (fun r : Fin (encBuild hn₀ F a).rows =>
            t / (2 * (D : ℝ)) ^ (e_d + e_u) ≤ L.len (matApply (encBuild hn₀ F a).mat x r))).card : ℝ) := by
  classical
  dsimp only
  set δ : ℝ := min (1 / (8 * (n₀ : ℝ))) (α / 16)
  have hδ_le_n0 : δ ≤ 1 / (8 * (n₀ : ℝ)) := min_le_left _ _
  have hδ_le_α : δ ≤ α / 16 := min_le_right _ _
  have hDpos : (0 : ℝ) < (D : ℝ) := by positivity
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih_a =>
    intro x t k ht hk1 hk_le
    have hk_le_a : k ≤ a := hk_le.trans (by
      have := Finset.card_filter_le (Finset.univ : Finset (Fin a)) (fun i => t ≤ L.len (x i))
      simpa using this)
    induction hgap : a - k using Nat.strong_induction_on generalizing t k with
    | _ gap ih_k =>
      by_cases hdone : δ * ((encBuild hn₀ F a).rows : ℝ) ≤ (k : ℝ)
      · refine ⟨0, 0, le_rfl, by simpa using hk_le_a, ?_⟩
        simp only [add_zero, pow_zero, div_one]
        have hsys := encBuild_sys_count_ge hn₀ F L a x t
        have hR : (k : ℝ) ≤ ((Finset.univ.filter (fun r : Fin (encBuild hn₀ F a).rows =>
            t ≤ L.len (matApply (encBuild hn₀ F a).mat x r))).card : ℝ) := by
          exact_mod_cast hk_le.trans hsys
        exact hdone.trans hR
      · push Not at hdone
        have ha_ge : 8 * n₀ ≤ a := by
          by_contra hlt
          push Not at hlt
          have hTa : (encBuild hn₀ F a).rows = a := by rw [encBuild_of_lt hn₀ F hlt]; rfl
          rw [hTa] at hdone
          have h1 : δ * (a : ℝ) < 1 := by
            have haR : (a : ℝ) < 8 * (n₀ : ℝ) := by exact_mod_cast hlt
            have h2 : δ * (a : ℝ) < (1 / (8 * (n₀ : ℝ))) * (8 * (n₀ : ℝ)) := by
              calc
                δ * (a : ℝ) ≤ (1 / (8 * (n₀ : ℝ))) * (a : ℝ) :=
                  mul_le_mul_of_nonneg_right hδ_le_n0 (Nat.cast_nonneg a)
                _ < (1 / (8 * (n₀ : ℝ))) * (8 * (n₀ : ℝ)) :=
                  mul_lt_mul_of_pos_left haR (by positivity)
            have h3 : (1 / (8 * (n₀ : ℝ))) * (8 * (n₀ : ℝ)) = 1 := by
              field_simp [show (n₀ : ℝ) ≠ 0 by positivity]
            linarith
          have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
          linarith
        set t' : ℝ := t / (2 * (D : ℝ))
        have ht'_pos : 0 < t' := div_pos ht (by positivity)
        set s : ℕ := (Finset.univ.filter (fun i : Fin a => t' ≤ L.len (x i))).card
        by_cases hdouble : 2 * k ≤ s
        · have hs_le_a : s ≤ a := by
            have := Finset.card_filter_le (Finset.univ : Finset (Fin a)) (fun i => t' ≤ L.len (x i))
            simpa [s] using this
          have hgap' : a - s < gap := by omega
          obtain ⟨ed', eu', heu', hpow', hcnt'⟩ :=
            ih_k (a - s) hgap' t' s ht'_pos (by omega) le_rfl hs_le_a rfl
          refine ⟨ed' + 1, eu', by omega, ?_, ?_⟩
          · rw [pow_succ]; nlinarith
          · have hrew : t / (2 * (D : ℝ)) ^ (ed' + 1 + eu') = t' / (2 * (D : ℝ)) ^ (ed' + eu') := by
              dsimp [t']
              rw [show ed' + 1 + eu' = (ed' + eu') + 1 by omega, pow_succ, div_div, mul_comm]
            simpa only [hrew] using hcnt'
        · push Not at hdouble
          have hs_α : (s : ℝ) ≤ α * (a : ℝ) := by
            have hTa : ((encBuild hn₀ F a).rows : ℝ) ≤ 2 * (a : ℝ) := by
              exact_mod_cast encBuild_rows_le hn₀ F a
            have hsR : (s : ℝ) < 2 * (k : ℝ) := by exact_mod_cast hdouble
            nlinarith
          set m := a / 4
          have hm_lt : m < a := Nat.div_lt_self (by omega) (by norm_num)
          have hloc := encoder_local_estimate hD (by norm_num : (0 : ℝ) ≤ 1 / 256)
            (F a (by omega)) L x ht hs_α
          set y : Fin m → A := graphSum (F a (by omega)) x
          have hy_cnt : 2 * k ≤ (Finset.univ.filter (fun j : Fin m => t' ≤ L.len (y j))).card := by
            have hK_ge : (k : ℝ) ≤ ((Finset.univ.filter (fun i : Fin a => t ≤ L.len (x i))).card : ℝ) := by
              exact_mod_cast hk_le
            have hdR : (64 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
            have hsR : (s : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast le_of_lt hdouble
            have h1 : (2 : ℝ) * (k : ℝ) ≤
                (d : ℝ) * ((Finset.univ.filter (fun i : Fin a => t ≤ L.len (x i))).card : ℝ) -
                2 * (1 / 256 : ℝ) * (d : ℝ) * (s : ℝ) := by nlinarith
            have h2 : (2 : ℝ) * (k : ℝ) ≤
                ((Finset.univ.filter (fun j : Fin m => t' ≤ L.len (y j))).card : ℝ) :=
              h1.trans hloc
            exact_mod_cast h2
          obtain ⟨ed', eu', heu', hpow', hz_cnt⟩ :=
            ih_a m hm_lt y t' (2 * k) ht'_pos (by omega) hy_cnt
          set prev := encBuild hn₀ F m
          set z : Fin prev.rows → A := matApply prev.mat y
          set tz : ℝ := t' / (2 * (D : ℝ)) ^ (ed' + eu')
          have htz_pos : 0 < tz := div_pos ht'_pos (by positivity)
          set tz' : ℝ := tz / (2 * (D : ℝ))
          have htz'_eq : t / (2 * (D : ℝ)) ^ ((ed' + 1) + (eu' + 1)) = tz' := by
            dsimp [tz', tz, t']
            rw [show ed' + 1 + (eu' + 1) = (ed' + eu') + 2 by omega, pow_add, pow_two]
            field_simp [ne_of_gt hDpos]
          set kz := (Finset.univ.filter (fun r : Fin prev.rows => tz ≤ L.len (z r))).card
          set sz := (Finset.univ.filter (fun r : Fin prev.rows => tz' ≤ L.len (z r))).card
          have hpow_new : 2 ^ (ed' + 1) * k ≤ a := by
            have hm_le : m ≤ a := le_of_lt hm_lt
            rw [pow_succ]; nlinarith
          refine ⟨ed' + 1, eu' + 1, by omega, hpow_new, ?_⟩
          rw [htz'_eq]
          have hTm_ge : n₀ ≤ prev.rows := le_trans (by omega) (encBuild_rows_ge hn₀ F m)
          have hcomb := encBuild_of_ge hn₀ F ha_ge
          have hcnt_eq := matApply_count_congr hcomb L x tz'
          rw [hcnt_eq]
          set G₁ := F a (by omega)
          set G₂ := F prev.rows hTm_ge
          by_cases hsz : δ * ((encBuild hn₀ F a).rows : ℝ) ≤ (sz : ℝ)
          · let embMid : Fin prev.rows ↪ Fin (encCombine G₁ prev G₂).rows :=
              ⟨fun r => Fin.castAdd (prev.rows / 4) (Fin.natAdd a r),
               fun _ _ h => Fin.ext (by have := congrArg Fin.val h; simp at this; omega)⟩
            have hsub : (Finset.univ.filter (fun r : Fin prev.rows => tz' ≤ L.len (z r))).map embMid ⊆
                Finset.univ.filter (fun r : Fin (encCombine G₁ prev G₂).rows =>
                  tz' ≤ L.len (matApply (encCombine G₁ prev G₂).mat x r)) := by
              intro r hr
              rcases Finset.mem_map.mp hr with ⟨r1, hr1, rfl⟩
              rw [Finset.mem_filter] at hr1 ⊢
              refine ⟨Finset.mem_univ _, ?_⟩
              change tz' ≤ L.len (matApply (encCombine G₁ prev G₂).mat x
                (Fin.castAdd (prev.rows / 4) (Fin.natAdd a r1)))
              rw [encCombine_apply_mid]
              exact hr1.2
            have hcard := Finset.card_le_card hsub
            rw [Finset.card_map] at hcard
            exact hsz.trans (by exact_mod_cast hcard)
          · push Not at hsz
            have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
            have hratio : ((encBuild hn₀ F a).rows : ℝ) ≤ 16 * (prev.rows : ℝ) := by
              exact_mod_cast encBuild_rows_ratio hn₀ F ha_ge
            have hsz_α : (sz : ℝ) ≤ α * (prev.rows : ℝ) := calc
              (sz : ℝ) ≤ δ * ((encBuild hn₀ F a).rows : ℝ) := le_of_lt hsz
              _ ≤ δ * (16 * (prev.rows : ℝ)) := mul_le_mul_of_nonneg_left hratio (le_of_lt hδ_pos)
              _ = (16 * δ) * (prev.rows : ℝ) := by ring
              _ ≤ α * (prev.rows : ℝ) := mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
            have hsz_16kz : (sz : ℝ) ≤ 16 * (kz : ℝ) := calc
              (sz : ℝ) ≤ δ * ((encBuild hn₀ F a).rows : ℝ) := le_of_lt hsz
              _ ≤ δ * (16 * (prev.rows : ℝ)) := mul_le_mul_of_nonneg_left hratio (le_of_lt hδ_pos)
              _ = 16 * (δ * (prev.rows : ℝ)) := by ring
              _ ≤ 16 * (kz : ℝ) := mul_le_mul_of_nonneg_left hz_cnt (by norm_num)
            have hloc2 := encoder_local_estimate hD (by norm_num : (0 : ℝ) ≤ 1 / 256)
              G₂ L z htz_pos hsz_α
            have hp_ge : δ * ((encBuild hn₀ F a).rows : ℝ) ≤
                ((Finset.univ.filter (fun r2 : Fin (prev.rows / 4) =>
                  tz' ≤ L.len (graphSum G₂ z r2))).card : ℝ) := by
              have hdR : (64 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
              have h1 : 16 * (kz : ℝ) ≤
                  (d : ℝ) * (kz : ℝ) - 2 * (1 / 256 : ℝ) * (d : ℝ) * (sz : ℝ) := by
                have h2a : 2 * (1 / 256 : ℝ) * (d : ℝ) * (sz : ℝ) ≤ (1 / 8 : ℝ) * (d : ℝ) * (kz : ℝ) := calc
                  2 * (1 / 256 : ℝ) * (d : ℝ) * (sz : ℝ)
                      ≤ 2 * (1 / 256 : ℝ) * (d : ℝ) * (16 * (kz : ℝ)) :=
                        mul_le_mul_of_nonneg_left hsz_16kz (by positivity)
                  _ = (1 / 8 : ℝ) * (d : ℝ) * (kz : ℝ) := by ring
                have h3a : (16 : ℝ) * (kz : ℝ) ≤ (7 / 8 : ℝ) * (d : ℝ) * (kz : ℝ) :=
                  mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
                linarith
              have h2 : δ * ((encBuild hn₀ F a).rows : ℝ) ≤ 16 * (kz : ℝ) := calc
                δ * ((encBuild hn₀ F a).rows : ℝ)
                    ≤ δ * (16 * (prev.rows : ℝ)) := mul_le_mul_of_nonneg_left hratio (le_of_lt hδ_pos)
                _ = 16 * (δ * (prev.rows : ℝ)) := by ring
                _ ≤ 16 * (kz : ℝ) := mul_le_mul_of_nonneg_left hz_cnt (by norm_num)
              exact h2.trans (h1.trans hloc2)
            let embPar : Fin (prev.rows / 4) ↪ Fin (encCombine G₁ prev G₂).rows :=
              ⟨fun r2 => Fin.natAdd (a + prev.rows) r2,
               fun _ _ h => Fin.ext (by have := congrArg Fin.val h; simp at this; omega)⟩
            have hsub : (Finset.univ.filter (fun r2 : Fin (prev.rows / 4) =>
                  tz' ≤ L.len (graphSum G₂ z r2))).map embPar ⊆
                Finset.univ.filter (fun r : Fin (encCombine G₁ prev G₂).rows =>
                  tz' ≤ L.len (matApply (encCombine G₁ prev G₂).mat x r)) := by
              intro r hr
              rcases Finset.mem_map.mp hr with ⟨r2, hr2, rfl⟩
              rw [Finset.mem_filter] at hr2 ⊢
              refine ⟨Finset.mem_univ _, ?_⟩
              change tz' ≤ L.len (matApply (encCombine G₁ prev G₂).mat x
                (Fin.natAdd (a + prev.rows) r2))
              rw [encCombine_apply_par]
              exact hr2.2
            have hcard := Finset.card_le_card hsub
            rw [Finset.card_map] at hcard
            exact hp_ge.trans (by exact_mod_cast hcard)

/-- **Encoder Lemma** (`encoder.md`): there exist absolute constants `δ > 0`, `D ≥ 2`, row counts
    `T n` with `n ≤ T n ≤ 2 n`, and universal integer matrices `C n : Fin (T n) → Fin n → ℤ`
    such that for EVERY metric abelian group `(A, L)`, EVERY `n ≥ 1`, EVERY `x : Fin n → A`,
    and EVERY `τ > 0` with `∃ i, τ ≤ L.len (x i)`, at least `δ * T n` coordinates of `C n x`
    have length at least `τ / (2 D) ^ (2 ⌈log₂ n⌉)`. -/
theorem exists_universal_encoder :
    ∃ (δ : ℝ) (D : ℕ) (T : ℕ → ℕ) (C : ∀ n, Fin (T n) → Fin n → ℤ),
      0 < δ ∧ δ ≤ 1 ∧ 2 ≤ D ∧
      (∀ n, n ≤ T n ∧ T n ≤ 2 * n) ∧
      ∀ {A : Type*} [AddCommGroup A] (L : GroupLength A)
        (n : ℕ), 1 ≤ n → ∀ (x : Fin n → A) {τ : ℝ}, 0 < τ →
        (∃ i : Fin n, τ ≤ L.len (x i)) →
        δ * (T n : ℝ) ≤
          ((Finset.univ.filter (fun r : Fin (T n) =>
            τ / (2 * (D : ℝ)) ^ (2 * Nat.clog 2 n) ≤ L.len (matApply (C n) x r))).card : ℝ) := by
  obtain ⟨d, D, n₀, α, hd, hD, hn₀, hα, hF⟩ := exists_lossless_family
  let F : ∀ n, n₀ ≤ n → LosslessGraph n (n / 4) d D α (1 / 256) :=
    fun n hn => Classical.choice (hF n hn)
  set δ : ℝ := min (1 / (8 * (n₀ : ℝ))) (α / 16)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_le1 : δ ≤ 1 := (min_le_left _ _).trans (by
    rw [div_le_one (by positivity)]
    have : (8 : ℝ) ≤ (n₀ : ℝ) := by exact_mod_cast hn₀
    linarith)
  refine ⟨δ, D, fun n => (encBuild hn₀ F n).rows, fun n => (encBuild hn₀ F n).mat,
    hδ_pos, hδ_le1, hD,
    fun n => ⟨encBuild_rows_ge hn₀ F n, encBuild_rows_le hn₀ F n⟩, ?_⟩
  intro A _ L n _hn x τ hτ ⟨i₀, hi₀⟩
  have hk1 : 1 ≤ (Finset.univ.filter (fun i : Fin n => τ ≤ L.len (x i))).card :=
    Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
  obtain ⟨ed, eu, heu, hpow, hcnt⟩ :=
    encoder_descent_return hd hD hn₀ hα F L n x τ 1 hτ le_rfl hk1
  have hed_le : ed ≤ Nat.clog 2 n := by
    have h1 : 2 ^ ed ≤ n := by simpa using hpow
    have h2 : 2 ^ ed ≤ 2 ^ Nat.clog 2 n := h1.trans (Nat.le_pow_clog one_lt_two n)
    exact (Nat.pow_le_pow_iff_right one_lt_two).mp h2
  have hexp_le : ed + eu ≤ 2 * Nat.clog 2 n := by omega
  have hbase_ge1 : (1 : ℝ) ≤ 2 * (D : ℝ) := by
    have : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    linarith
  have hthresh_le : τ / (2 * (D : ℝ)) ^ (2 * Nat.clog 2 n) ≤ τ / (2 * (D : ℝ)) ^ (ed + eu) := by
    apply div_le_div_of_nonneg_left (le_of_lt hτ) (by positivity)
    exact pow_le_pow_right₀ hbase_ge1 hexp_le
  have hsub : Finset.univ.filter (fun r : Fin (encBuild hn₀ F n).rows =>
        τ / (2 * (D : ℝ)) ^ (ed + eu) ≤ L.len (matApply (encBuild hn₀ F n).mat x r)) ⊆
      Finset.univ.filter (fun r : Fin (encBuild hn₀ F n).rows =>
        τ / (2 * (D : ℝ)) ^ (2 * Nat.clog 2 n) ≤ L.len (matApply (encBuild hn₀ F n).mat x r)) := by
    intro r hr
    rw [Finset.mem_filter] at hr ⊢
    exact ⟨Finset.mem_univ _, hthresh_le.trans hr.2⟩
  exact hcnt.trans (by exact_mod_cast Finset.card_le_card hsub)

end JalanMoshkovitz
