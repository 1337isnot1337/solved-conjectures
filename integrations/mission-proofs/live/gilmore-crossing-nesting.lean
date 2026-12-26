import Definitions.Def_Prove2MeGilmoreWeightedMatchings

theorem ite_eq_left {α : Sort*} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := if_pos h
theorem ite_eq_right {α : Sort*} {p : Prop} [Decidable p] {a b : α} (h : ¬p) :
    (if p then a else b) = b := if_neg h
theorem dite_eq_left {α : Sort*} {p : Prop} [Decidable p] {a : p → α} {b : α} (h : p) :
    (dite p a fun _ => b) = a h := dif_pos h
theorem dite_eq_right {α : Sort*} {p : Prop} [Decidable p] {a : p → α} {b : α} (h : ¬p) :
    (dite p a fun _ => b) = b := dif_neg h

namespace List

theorem Pairwise.getElem_inj {α : Type*} {l : List α} (h : l.Pairwise (· ≠ ·)) {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) : l[i] = l[j] ↔ i = j := by
  exact List.Nodup.getElem_inj_iff h (hi := hi) (hj := hj)

end List


namespace GilmoreCrossingNesting

open Finset

variable {R : Type*} [CommSemiring R]

def quantum (r s : R) (h : ℕ) : R :=
  ∑ j ∈ Finset.range h, r^(h-1-j) * s^j

def rowTerm (μ y : R) (q : ℕ → R) (prev : ℕ → R) (n k j : ℕ) : R :=
  μ^(n-j) * prev (j-1) * y^(j-k) * ∏ v ∈ Finset.Ico k j, q v

def rowSum (μ y : R) (q : ℕ → R) (prev : ℕ → R) (n k : ℕ) : R :=
  ∑ j ∈ Finset.Icc k n, rowTerm μ y q prev n k j

theorem interval_split (k n : ℕ) (hkn : k ≤ n) :
    Finset.Icc k n = insert k (Finset.Icc (k+1) n) := by
  ext j
  simp only [Finset.mem_Icc, Finset.mem_insert]
  omega

theorem rowTerm_base (μ y : R) (q : ℕ → R) (prev : ℕ → R) (n k : ℕ) :
    rowTerm μ y q prev n k k = μ^(n-k) * prev (k-1) := by
  simp [rowTerm]

theorem rowTerm_step (μ y : R) (q : ℕ → R) (prev : ℕ → R)
    (n k j : ℕ) (hkj : k < j) :
    rowTerm μ y q prev n k j = y * q k * rowTerm μ y q prev n (k+1) j := by
  unfold rowTerm
  rw [Finset.prod_eq_prod_Ico_succ_bot hkj]
  have hd : j-k = (j-(k+1))+1 := by omega
  rw [hd, pow_succ]
  ring

theorem row_recurrence (μ y : R) (q : ℕ → R) (prev : ℕ → R)
    (n k : ℕ) (hkn : k ≤ n) :
    rowSum μ y q prev n k = y*q k*rowSum μ y q prev n (k+1) +
      μ^(n-k)*prev (k-1) := by
  unfold rowSum
  rw [interval_split k n hkn, Finset.sum_insert (by simp)]
  rw [rowTerm_base]
  rw [Finset.mul_sum]
  have he : (∑ j ∈ Finset.Icc (k+1) n, rowTerm μ y q prev n k j) =
      ∑ j ∈ Finset.Icc (k+1) n, y*q k*rowTerm μ y q prev n (k+1) j := by
    apply Finset.sum_congr rfl
    intro j hj
    apply rowTerm_step
    have h := Finset.mem_Icc.mp hj
    omega
  rw [← he]
  exact add_comm _ _

inductive Path : ℕ → ℕ → Type
  | empty : Path 0 0
  | up {u d : ℕ} : Path u d → Path (u+1) d
  | down {u d : ℕ} : Path u d → d < u → Path u (d+1)
  deriving DecidableEq

def Path.weight (μ y : R) (q : ℕ → R) : {u d : ℕ} → Path u d → R
  | _, _, .empty => 1
  | _, _, @Path.up u d p => p.weight μ y q * μ^d
  | _, _, @Path.down u d p _ => p.weight μ y q * y * q (u-d)

def paths : (u d : ℕ) → Finset (Path u d)
  | 0, 0 => {Path.empty}
  | 0, d+1 => ∅
  | u+1, 0 => (paths u 0).image Path.up
  | u+1, d+1 =>
      (paths u (d+1)).image Path.up ∪
      if h : d < u+1 then (paths (u+1) d).image (fun p => Path.down p h) else ∅
termination_by u d => u+d

theorem paths_complete (u d : ℕ) (p : Path u d) : p ∈ paths u d := by
  induction p with
  | empty => simp [paths]
  | @up u d p ih =>
    cases d with
    | zero => simp [paths, ih]
    | succ d => simp [paths, ih]
  | @down u d p h ih =>
    cases u with
    | zero => omega
    | succ u =>
      simp [paths, h, ih]

def pathSum (μ y : R) (q : ℕ → R) (u d : ℕ) : R :=
  ∑ p ∈ paths u d, p.weight μ y q

theorem pathSum_base (μ y : R) (q : ℕ → R) : pathSum μ y q 0 0 = 1 := by
  simp [pathSum, paths, Path.weight]

theorem pathSum_step (μ y : R) (q : ℕ → R) (u d : ℕ) (h : d < u+1) :
    pathSum μ y q (u+1) (d+1) =
      pathSum μ y q u (d+1) * μ^(d+1) +
      pathSum μ y q (u+1) d * y * q (u+1-d) := by
  unfold pathSum
  rw [paths, dite_eq_left h]
  rw [Finset.sum_union]
  · rw [Finset.sum_image, Finset.sum_image]
    · simp only [Path.weight, Finset.sum_mul]
    · intro a _ b _ he
      cases he
      rfl
    · intro a _ b _ he
      cases he
      rfl
  · apply Finset.disjoint_left.mpr
    intro p hp1 hp2
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hp1
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hp2
    cases hb

theorem Path.valid {u d : ℕ} (p : Path u d) : d ≤ u := by
  induction p with
  | empty => omega
  | up _ ih => omega
  | down _ h _ => omega

theorem paths_empty_of_excess (u d : ℕ) (h : u < d) : paths u d = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  have hv := p.valid
  omega

theorem pathSum_zero_of_excess (μ y : R) (q : ℕ → R) (u d : ℕ) (h : u < d) :
    pathSum μ y q u d = 0 := by
  simp [pathSum, paths_empty_of_excess u d h]

theorem pathSum_no_down (μ y : R) (q : ℕ → R) (u : ℕ) : pathSum μ y q u 0 = 1 := by
  induction u with
  | zero => exact pathSum_base μ y q
  | succ u ih =>
    unfold pathSum at *
    rw [paths, Finset.sum_image]
    · simp only [Path.weight, pow_zero, mul_one]
      exact ih
    · intro a _ b _ h
      cases h
      rfl

def pathEntry (μ y : R) (q : ℕ → R) (n k : ℕ) : R :=
  pathSum μ y q (n-1) (n-k)

theorem pathEntry_step (μ y : R) (q : ℕ → R) (n k : ℕ)
    (hn : 2 ≤ n) (hk : 1 ≤ k) (hkn : k < n) :
    pathEntry μ y q n k = y*q k*pathEntry μ y q n (k+1) +
      μ^(n-k)*pathEntry μ y q (n-1) (k-1) := by
  have h := pathSum_step μ y q (n-2) (n-k-1) (by omega)
  have h1 : n-2+1 = n-1 := by omega
  have h2 : n-k-1+1 = n-k := by omega
  have h3 : n-1-(n-k-1) = k := by omega
  have h4 : n-(k+1) = n-k-1 := by omega
  have h5 : (n-1)-1 = n-2 := by omega
  have h6 : (n-1)-(k-1) = n-k := by omega
  rw [h1, h2, h3] at h
  unfold pathEntry
  rw [h4, h5, h6]
  calc
    pathSum μ y q (n-1) (n-k) =
      pathSum μ y q (n-2) (n-k) * μ^(n-k) +
        pathSum μ y q (n-1) (n-k-1) * y * q k := h
    _ = _ := by ring

theorem pathEntry_diagonal (μ y : R) (q : ℕ → R) (n : ℕ) :
    pathEntry μ y q n n = 1 := by
  simp [pathEntry, pathSum_no_down]

theorem pathEntry_zero (μ y : R) (q : ℕ → R) (n : ℕ) (hn : 1 ≤ n) :
    pathEntry μ y q n 0 = 0 := by
  unfold pathEntry
  simp only [Nat.sub_zero]
  apply pathSum_zero_of_excess
  omega

theorem recurrence_unique (μ y : R) (q : ℕ → R) (M : ℕ → ℕ → R)
    (hdiag : ∀ n, 1 ≤ n → M n n = 1)
    (hzero : ∀ n, 1 ≤ n → M n 0 = 0)
    (hstep : ∀ n k, 2 ≤ n → 1 ≤ k → k < n →
      M n k = y*q k*M n (k+1) + μ^(n-k)*M (n-1) (k-1)) :
    ∀ n k, 1 ≤ n → 1 ≤ k → k ≤ n → M n k = pathEntry μ y q n k := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro k hn hk hkn
    have hrow : ∀ d k, d = n-k → 1 ≤ k → k ≤ n → M n k = pathEntry μ y q n k := by
      intro d
      induction d using Nat.strong_induction_on with
      | h d ihd =>
        intro k hd hk hkn
        by_cases heq : k = n
        · subst k
          rw [hdiag n hn, pathEntry_diagonal]
        · have hlt : k < n := by omega
          have hn2 : 2 ≤ n := by omega
          rw [hstep n k hn2 hk hlt, pathEntry_step μ y q n k hn2 hk hlt]
          have hnext : M n (k+1) = pathEntry μ y q n (k+1) :=
            ihd (n-(k+1)) (by omega) (k+1) rfl (by omega) (by omega)
          rw [hnext]
          by_cases hk1 : k = 1
          · subst k
            have hprev : M (n-1) 0 = 0 := hzero (n-1) (by omega)
            have hp : pathEntry μ y q (n-1) 0 = 0 := pathEntry_zero μ y q (n-1) (by omega)
            simp only [Nat.sub_self, hprev, hp]
          · have hprev := ih (n-1) (by omega) (k-1) (by omega) (by omega) (by omega)
            rw [hprev]
    exact hrow (n-k) k rfl hk hkn

theorem row_formula_implies_paths (μ y : R) (q : ℕ → R) (M : ℕ → ℕ → R)
    (hdiag : ∀ n, 1 ≤ n → M n n = 1)
    (hzero : ∀ n, 1 ≤ n → M n 0 = 0)
    (hformula : ∀ n k, 2 ≤ n → 1 ≤ k → k ≤ n →
      M n k = rowSum μ y q (M (n-1)) n k) :
    ∀ n k, 1 ≤ n → 1 ≤ k → k ≤ n → M n k = pathEntry μ y q n k := by
  apply recurrence_unique μ y q M hdiag hzero
  intro n k hn hk hkn
  rw [hformula n k hn hk (by omega), row_recurrence μ y q (M (n-1)) n k (by omega)]
  rw [hformula n (k+1) hn (by omega) (by omega)]

def bidiagonalInverseEntry (z : R) (q : ℕ → R) (a b : ℕ) : R :=
  if b ≤ a then z^(a-b) * ∏ v ∈ Finset.Ico (b+1) (a+1), q v else 0

theorem inverseEntry_above (z : R) (q : ℕ → R) (a b : ℕ) (h : a < b) :
    bidiagonalInverseEntry z q a b = 0 := by
  simp [bidiagonalInverseEntry, Nat.not_le_of_gt h]

theorem inverseEntry_diagonal (z : R) (q : ℕ → R) (a : ℕ) :
    bidiagonalInverseEntry z q a a = 1 := by
  simp [bidiagonalInverseEntry]

theorem inverseEntry_step (z : R) (q : ℕ → R) (a b : ℕ) (h : b < a) :
    bidiagonalInverseEntry z q a b = z*q (b+1)*bidiagonalInverseEntry z q a (b+1) := by
  unfold bidiagonalInverseEntry
  rw [ite_eq_left (by omega : b ≤ a), ite_eq_left (by omega : b+1 ≤ a)]
  rw [Finset.prod_eq_prod_Ico_succ_bot (by omega : b+1 < a+1)]
  have he : a-b = (a-(b+1))+1 := by omega
  rw [he, pow_succ]
  ring

def Labels : {u d : ℕ} → Path u d → Type
  | _, _, .empty => PUnit
  | _, _, .up p => Labels p
  | _, _, @Path.down u d p _ => Labels p × Fin (u-d)

@[instance_reducible] noncomputable def labelsFintype : {u d : ℕ} → (p : Path u d) → Fintype (Labels p)
  | _, _, .empty => by dsimp [Labels]; exact inferInstance
  | _, _, .up p => labelsFintype p
  | _, _, @Path.down u d p _ => by
      letI := labelsFintype p
      dsimp [Labels]
      exact inferInstance

noncomputable def labelsWeight (r s μ y : R) : {u d : ℕ} → (p : Path u d) → Labels p → R
  | _, _, .empty, _ => 1
  | _, _, @Path.up u d p, l => labelsWeight r s μ y p l * μ^d
  | _, _, @Path.down u d p _, l =>
      labelsWeight r s μ y p l.1 * y * r^(u-d-1-l.2.val) * s^l.2.val


theorem labels_sum (r s μ y : R) {u d : ℕ} (p : Path u d) :
    letI := labelsFintype p
    ∑ l : Labels p, labelsWeight r s μ y p l = p.weight μ y (quantum r s) := by
  induction p with
  | empty => change (∑ l : PUnit, (1 : R)) = 1; simp
  | @up u d p ih =>
    simp [Labels, labelsWeight, Path.weight, ← Finset.sum_mul, ih]
  | @down u d p h ih =>
    simp only [Labels, labelsWeight, Path.weight]
    let : Fintype (Labels p) := labelsFintype p
    rw [Fintype.sum_prod_type]
    simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [← Finset.sum_mul, ih]
    congr 1
    unfold quantum
    congr 1
    exact Fin.sum_univ_eq_sum_range (fun j => r^(u-d-1-j) * s^j) (u-d)



noncomputable def labelledPathSum (r s μ y : R) (u d : ℕ) : R :=
  ∑ p ∈ paths u d, letI := labelsFintype p; ∑ l : Labels p, labelsWeight r s μ y p l

theorem labelledPathSum_eq_pathSum (r s μ y : R) (u d : ℕ) :
    labelledPathSum r s μ y u d = pathSum μ y (quantum r s) u d := by
  unfold labelledPathSum pathSum
  apply Finset.sum_congr rfl
  intro p hp
  exact labels_sum r s μ y p


def openEndpoints : {u d : ℕ} → (p : Path u d) → Labels p → List ℕ
  | _, _, .empty, _ => []
  | _, _, @Path.up u d p, l => openEndpoints p l ++ [u+d]
  | _, _, @Path.down u d p _, l => (openEndpoints p l.1).eraseIdx l.2.val

theorem openEndpoints_length {u d : ℕ} (p : Path u d) (l : Labels p) :
    (openEndpoints p l).length = u-d := by
  induction p with
  | empty => simp [openEndpoints]
  | @up u d p ih =>
    change Labels p at l
    have hp := p.valid
    simp only [openEndpoints, List.length_append, List.length_singleton]
    rw [ih]
    omega
  | @down u d p h ih =>
    change Labels p × Fin (u-d) at l
    simp only [openEndpoints]
    have hl : l.2.val < (openEndpoints p l.1).length := by rw [ih]; exact l.2.isLt
    rw [List.length_eraseIdx_of_lt hl, ih]
    omega


def closedArcs : {u d : ℕ} → (p : Path u d) → Labels p → List (ℕ × ℕ)
  | _, _, .empty, _ => []
  | _, _, .up p, l => closedArcs p l
  | _, _, @Path.down u d p _, l =>
      ((openEndpoints p l.1).getD l.2.val 0, u+d) :: closedArcs p l.1

theorem closedArcs_length {u d : ℕ} (p : Path u d) (l : Labels p) :
    (closedArcs p l).length = d := by
  induction p with
  | empty => simp [closedArcs]
  | @up u d p ih =>
    change Labels p at l
    simp only [closedArcs]
    exact ih l
  | @down u d p h ih =>
    change Labels p × Fin (u-d) at l
    simp only [closedArcs, List.length_cons, ih]


def arcEndpoints (arcs : List (ℕ × ℕ)) : List ℕ := arcs.flatMap (fun e => [e.1, e.2])

theorem endpoints_partition {u d : ℕ} (p : Path u d) (l : Labels p) :
    ((openEndpoints p l) ++ arcEndpoints (closedArcs p l)).Perm (List.range (u+d)) := by
  induction p with
  | empty => simp [openEndpoints, closedArcs, arcEndpoints]
  | @up u d p ih =>
    change Labels p at l
    have hi := ih l
    simp only [openEndpoints, closedArcs]
    rw [show u+1+d = (u+d)+1 by omega, List.range_succ]
    have hp : ((openEndpoints p l ++ [u+d]) ++ arcEndpoints (closedArcs p l)).Perm
        ((openEndpoints p l ++ arcEndpoints (closedArcs p l)) ++ [u+d]) := by
      simp only [List.append_assoc]
      apply List.Perm.append_left
      exact List.perm_append_comm
    exact hp.trans (List.Perm.append_right _ hi)
  | @down u d p h ih =>
    change Labels p × Fin (u-d) at l
    have hi := ih l.1
    have hl : l.2.val < (openEndpoints p l.1).length := by
      rw [openEndpoints_length]
      exact l.2.isLt
    have he : (openEndpoints p l.1).getD l.2.val 0 = (openEndpoints p l.1)[l.2.val] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]
      rfl
    simp only [openEndpoints, closedArcs, arcEndpoints, List.flatMap_cons]
    rw [show u+(d+1) = (u+d)+1 by omega, List.range_succ, he]
    let L := (openEndpoints p l.1).eraseIdx l.2.val
    let x := (openEndpoints p l.1)[l.2.val]
    let A := (closedArcs p l.1).flatMap (fun e => [e.1, e.2])
    let t := u+d
    change (L ++ ([x,t] ++ A)).Perm (List.range (u+d) ++ [t])
    have h1 : (L ++ ([x,t] ++ A)).Perm (x :: (L ++ (t :: A))) := by
      simp
    have h2 : (L ++ (t :: A)).Perm ((L ++ A) ++ [t]) := by
      simpa only [List.append_assoc, List.singleton_append] using
        (List.Perm.append_left L (List.perm_append_comm (l₁ := [t]) (l₂ := A)))
    have h3 : (x :: (L ++ A)).Perm (openEndpoints p l.1 ++ A) := by
      have hp := List.getElem_cons_eraseIdx_perm hl
      exact List.Perm.append_right A hp
    have h4 : ((openEndpoints p l.1 ++ A) ++ [t]).Perm (List.range (u+d) ++ [t]) := by
      exact List.Perm.append_right [t] hi
    exact h1.trans ((h2.cons x).trans ((List.Perm.append_right [t] h3).trans h4))


theorem openEndpoints_before {u d : ℕ} (p : Path u d) (l : Labels p) :
    ∀ x ∈ openEndpoints p l, x < u+d := by
  induction p with
  | empty => simp [openEndpoints]
  | @up u d p ih =>
    change Labels p at l
    intro x hx
    simp only [openEndpoints, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · have hh := ih l x hx
      omega
    · omega
  | @down u d p h ih =>
    change Labels p × Fin (u-d) at l
    intro x hx
    simp only [openEndpoints] at hx
    have hh := ih l.1 x (List.mem_of_mem_eraseIdx hx)
    omega

theorem closedArcs_ordered {u d : ℕ} (p : Path u d) (l : Labels p) :
    ∀ e ∈ closedArcs p l, e.1 < e.2 := by
  induction p with
  | empty => simp [closedArcs]
  | @up u d p ih =>
    change Labels p at l
    exact ih l
  | @down u d p h ih =>
    change Labels p × Fin (u-d) at l
    intro e he
    simp only [closedArcs, List.mem_cons] at he
    rcases he with he | he
    · subst e
      have hl : l.2.val < (openEndpoints p l.1).length := by
        rw [openEndpoints_length]
        exact l.2.isLt
      have hm : (openEndpoints p l.1).getD l.2.val 0 ∈ openEndpoints p l.1 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]
        exact List.getElem_mem hl
      exact openEndpoints_before p l.1 _ hm
    · exact ih l.1 e he

theorem completePath_matching {u : ℕ} (p : Path u u) (l : Labels p) :
    (closedArcs p l).length = u ∧
      (arcEndpoints (closedArcs p l)).Perm (List.range (2*u)) ∧
      ∀ e ∈ closedArcs p l, e.1 < e.2 := by
  have hlen := openEndpoints_length p l
  have hempty : openEndpoints p l = [] := by
    apply List.eq_nil_of_length_eq_zero
    omega
  have hperm := endpoints_partition p l
  rw [hempty] at hperm
  simp only [List.nil_append] at hperm
  constructor
  · exact closedArcs_length p l
  · constructor
    · simpa [two_mul] using hperm
    · exact closedArcs_ordered p l


theorem openEndpoints_sorted {u d : ℕ} (p : Path u d) (l : Labels p) :
    (openEndpoints p l).Pairwise (· < ·) := by
  induction p with
  | empty => simp [openEndpoints]
  | @up u d p ih =>
    change Labels p at l
    simp only [openEndpoints, List.pairwise_append]
    refine ⟨ih l, by simp, ?_⟩
    intro x hx z hz
    simp only [List.mem_singleton] at hz
    subst z
    exact openEndpoints_before p l x hx
  | @down u d p h ih =>
    change Labels p × Fin (u-d) at l
    simp only [openEndpoints]
    exact (ih l.1).eraseIdx l.2.val


theorem closing_rank_order {u d : ℕ} (p : Path u d) (l : Labels p)
    (i j : Fin (u-d)) (hij : i < j) :
    (openEndpoints p l).getD i.val 0 < (openEndpoints p l).getD j.val 0 := by
  have hi : i.val < (openEndpoints p l).length := by rw [openEndpoints_length]; exact i.isLt
  have hj : j.val < (openEndpoints p l).length := by rw [openEndpoints_length]; exact j.isLt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  simp only [Option.getD_some]
  exact (List.pairwise_iff_getElem.mp (openEndpoints_sorted p l)) i.val j.val hi hj hij



private theorem filter_lt_getElem_length (xs : List ℕ) (i : ℕ) (hi : i < xs.length)
    (hs : xs.Pairwise (· < ·)) : (xs.filter (· < xs[i])).length = i := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, List.filter_cons, lt_self_iff_false]
      have hx : ∀ y ∈ xs, x < y := (List.pairwise_cons.mp hs).1
      have hf : xs.filter (· < x) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro y hy
        simpa using Nat.not_lt_of_ge (Nat.le_of_lt (hx y hy))
      simp [hf]
    | succ i =>
      have hi' : i < xs.length := by simpa using hi
      have hs' := (List.pairwise_cons.mp hs).2
      have hx : x < xs[i] := (List.pairwise_cons.mp hs).1 _ (List.getElem_mem hi')
      simp only [List.getElem_cons_succ, List.filter_cons]
      simp [hx, ih i hi' hs']

private theorem filter_gt_getElem_length (xs : List ℕ) (i : ℕ) (hi : i < xs.length)
    (hs : xs.Pairwise (· < ·)) : (xs.filter (xs[i] < ·)).length = xs.length - i - 1 := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, List.filter_cons, lt_self_iff_false]
      have hx : ∀ y ∈ xs, x < y := (List.pairwise_cons.mp hs).1
      have hf : xs.filter (x < ·) = xs := by
        apply List.filter_eq_self.mpr
        intro y hy
        simpa using hx y hy
      simp [hf]
    | succ i =>
      have hi' : i < xs.length := by simpa using hi
      have hs' := (List.pairwise_cons.mp hs).2
      have hx : ¬ xs[i] < x := Nat.not_lt_of_ge (Nat.le_of_lt ((List.pairwise_cons.mp hs).1 _ (List.getElem_mem hi')))
      simp only [List.getElem_cons_succ, List.filter_cons]
      simp [hx, ih i hi' hs']


theorem closing_rank_counts {u d : ℕ} (p : Path u d) (l : Labels p) (i : Fin (u-d)) :
    let xs := openEndpoints p l
    let x := xs.getD i.val 0
    (xs.filter (· < x)).length = i.val ∧
      (xs.filter (x < ·)).length = u-d-1-i.val := by
  have hi : i.val < (openEndpoints p l).length := by
    rw [openEndpoints_length]
    exact i.isLt
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  constructor
  · exact filter_lt_getElem_length _ _ hi (openEndpoints_sorted p l)
  · rw [filter_gt_getElem_length _ _ hi (openEndpoints_sorted p l), openEndpoints_length]
    omega



-- Inserting a new opener gives a sorted predecessor state, with a valid
-- closing index whose removal recovers the original open endpoints.
theorem predecessor_insert (xs : List ℕ) (x : ℕ) (hx : x ∉ xs)
    (hs : xs.Pairwise (· ≤ ·)) (hnodup : xs.Nodup) :
    ∃ (ys : List ℕ) (i : ℕ) (hi : i < ys.length),
      ys.Pairwise (· ≤ ·) ∧ ys.Perm (x :: xs) ∧ ys[i] = x ∧ ys.eraseIdx i = xs := by
  let ys := xs.orderedInsert (· ≤ ·) x
  have hperm : ys.Perm (x :: xs) := List.perm_orderedInsert _ _ _
  have hsorted : ys.Pairwise (· ≤ ·) := hs.orderedInsert x xs
  have hmem : x ∈ ys := hperm.mem_iff.mpr (by simp)
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem hmem
  have herase : ys.erase x = xs := by
    dsimp [ys]
    exact List.erase_orderedInsert (r := (· ≤ ·)) x xs
  have hn : ys.Nodup := by
    rw [hperm.nodup_iff]
    exact List.nodup_cons.mpr ⟨hx, hnodup⟩
  refine ⟨ys, i, hi, hsorted, hperm, he, ?_⟩
  rw [← hn.erase_getElem i hi, he, herase]


theorem decode_down_of_reachable {u d : ℕ} (p : Path u d) (l : Labels p) (h : d < u)
    (xs : List ℕ) (x : ℕ) (hx : x ∉ xs)
    (hs : xs.Pairwise (· ≤ ·)) (hnodup : xs.Nodup)
    (hp : (openEndpoints p l).Perm (x :: xs)) :
    ∃ labels : Labels (Path.down p h),
      openEndpoints (Path.down p h) labels = xs ∧
      closedArcs (Path.down p h) labels = (x, u+d) :: closedArcs p l := by
  obtain ⟨ys, i, hi, hys, hysp, hyse, hyserase⟩ := predecessor_insert xs x hx hs hnodup
  have hopen : openEndpoints p l = ys := by
    have hsopen : (openEndpoints p l).Pairwise (· ≤ ·) :=
      List.Pairwise.imp (fun h => Nat.le_of_lt h) (openEndpoints_sorted p l)
    exact List.Perm.eq_of_pairwise' hsopen hys (hp.trans hysp.symm)
  have hi' : i < u-d := by
    rw [← openEndpoints_length p l, hopen]
    exact hi
  refine ⟨(l, ⟨i, hi'⟩), ?_, ?_⟩
  · simpa [openEndpoints, hopen] using hyserase
  · simp only [closedArcs]
    rw [hopen, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    simp [hyse]


theorem labels_injective_for_path {u d : ℕ} (p : Path u d) :
    Function.Injective (fun l : Labels p => (openEndpoints p l, closedArcs p l)) := by
  induction p with
  | empty =>
    intro a b h
    cases a
    cases b
    rfl
  | @up u d p ih =>
    intro a b h
    change Labels p at a b
    apply ih
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [openEndpoints, closedArcs] at h1 h2
    have hopen : openEndpoints p a = openEndpoints p b := by simpa using h1
    exact Prod.ext hopen h2
  | @down u d p hvalid ih =>
    intro a b h
    change Labels p × Fin (u-d) at a b
    have ho := congrArg Prod.fst h
    have hc := congrArg Prod.snd h
    simp only [openEndpoints, closedArcs] at ho hc
    have hhead := (List.cons.inj hc).1
    have htail := (List.cons.inj hc).2
    have hselected := congrArg Prod.fst hhead
    have ha : a.2.val < (openEndpoints p a.1).length := by rw [openEndpoints_length]; exact a.2.isLt
    have hb : b.2.val < (openEndpoints p b.1).length := by rw [openEndpoints_length]; exact b.2.isLt
    have hgeta : (openEndpoints p a.1).getD a.2.val 0 = (openEndpoints p a.1)[a.2.val] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha]
      rfl
    have hgetb : (openEndpoints p b.1).getD b.2.val 0 = (openEndpoints p b.1)[b.2.val] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb]
      rfl
    change (openEndpoints p a.1).getD a.2.val 0 = (openEndpoints p b.1).getD b.2.val 0 at hselected
    rw [hgeta, hgetb] at hselected
    have hperm : (openEndpoints p a.1).Perm (openEndpoints p b.1) := by
      have hpa := List.getElem_cons_eraseIdx_perm ha
      have hpb := List.getElem_cons_eraseIdx_perm hb
      apply hpa.symm.trans
      rw [hselected, ho]
      exact hpb
    have hopen : openEndpoints p a.1 = openEndpoints p b.1 := by
      apply List.Perm.eq_of_pairwise (fun x y _ _ hxy hyx => Nat.le_antisymm hxy hyx)
        ((openEndpoints_sorted p a.1).imp (fun h => Nat.le_of_lt h))
        ((openEndpoints_sorted p b.1).imp (fun h => Nat.le_of_lt h)) hperm
    have hnodup : (openEndpoints p a.1).Nodup :=
      List.nodup_iff_pairwise_ne.mpr ((openEndpoints_sorted p a.1).imp (fun h => Nat.ne_of_lt h))
    have hidx : a.2 = b.2 := by
      apply Fin.ext
      have hb' : b.2.val < (openEndpoints p a.1).length := by rw [hopen]; exact hb
      have hsel' : (openEndpoints p a.1)[a.2.val] = (openEndpoints p a.1)[b.2.val] := by
        simpa only [hopen] using hselected
      exact (hnodup.getElem_inj (hi := ha) (hj := hb')).mp hsel'
    have hprev : a.1 = b.1 := ih (Prod.ext hopen htail)
    exact Prod.ext hprev hidx


theorem closedArcs_before {u d : ℕ} (p : Path u d) (l : Labels p) :
    ∀ e ∈ closedArcs p l, e.2 < u+d := by
  induction p with
  | empty => simp [closedArcs]
  | @up u d p ih =>
    change Labels p at l
    intro e he
    have hh := ih l e he
    omega
  | @down u d p h ih =>
    change Labels p × Fin (u-d) at l
    intro e he
    simp only [closedArcs, List.mem_cons] at he
    rcases he with rfl | he
    · simp
    · have hh := ih l.1 e he
      omega


def closingPositions : {u d : ℕ} → Path u d → List ℕ
  | _, _, .empty => []
  | _, _, .up p => closingPositions p
  | _, _, @Path.down u d p _ => (u+d) :: closingPositions p

theorem closingPositions_eq {u d : ℕ} (p : Path u d) (l : Labels p) :
    (closedArcs p l).map Prod.snd = closingPositions p := by
  induction p with
  | empty => rfl
  | @up u d p ih =>
    change Labels p at l
    exact ih l
  | @down u d p h ih =>
    change Labels p × Fin (u-d) at l
    simp only [closedArcs, List.map_cons, closingPositions]
    rw [ih]

theorem closingPositions_before {u d : ℕ} (p : Path u d) :
    ∀ t ∈ closingPositions p, t < u+d := by
  induction p with
  | empty => simp [closingPositions]
  | @up u d p ih =>
    intro t ht
    have hh := ih t ht
    omega
  | @down u d p h ih =>
    intro t ht
    simp only [closingPositions, List.mem_cons] at ht
    rcases ht with rfl | ht
    · omega
    · have hh := ih t ht
      omega


theorem closingPositions_injective {u d : ℕ} : Function.Injective (@closingPositions u d) := by
  intro p
  induction p with
  | empty =>
    intro p' h
    cases p'
    rfl
  | @up u d p ih =>
    intro p' h
    cases p' with
    | up p' =>
      simp only [closingPositions] at h
      have hp := ih h
      subst p'
      rfl
    | @down v e p' hd =>
      simp only [closingPositions] at h
      have hm : (u+1+e) ∈ closingPositions p := by
        rw [h]
        simp
      have hb := closingPositions_before p (u+1+e) hm
      omega
  | @down u d p hv ih =>
    intro p' h
    cases p' with
    | @up v e p' =>
      simp only [closingPositions] at h
      have hm : (v+1+d) ∈ closingPositions p' := by
        rw [← h]
        simp
      have hb := closingPositions_before p' (v+1+d) hm
      omega
    | down p' hd =>
      simp only [closingPositions, List.cons.injEq] at h
      have hp := ih h.2
      subst p'
      rfl


def DecoratedPath (u d : ℕ) := Σ p : Path u d, Labels p

def decodeState {u d : ℕ} (p : DecoratedPath u d) : List ℕ × List (ℕ × ℕ) :=
  (openEndpoints p.1 p.2, closedArcs p.1 p.2)

theorem decodeState_injective {u d : ℕ} : Function.Injective (@decodeState u d) := by
  rintro ⟨p, l⟩ ⟨p', l'⟩ h
  have hc := congrArg Prod.snd h
  change closedArcs p l = closedArcs p' l' at hc
  have hp : p = p' := by
    apply closingPositions_injective
    rw [← closingPositions_eq p l, ← closingPositions_eq p' l', hc]
  subst p'
  have hl : l = l' := labels_injective_for_path p h
  subst l'
  rfl


def decodeMatching {u : ℕ} (p : DecoratedPath u u) : List (ℕ × ℕ) := closedArcs p.1 p.2

theorem decodeMatching_injective {u : ℕ} : Function.Injective (@decodeMatching u) := by
  intro p q h
  apply decodeState_injective
  apply Prod.ext
  · have hp : openEndpoints p.1 p.2 = [] := by
      apply List.eq_nil_of_length_eq_zero
      rw [openEndpoints_length]
      omega
    have hq : openEndpoints q.1 q.2 = [] := by
      apply List.eq_nil_of_length_eq_zero
      rw [openEndpoints_length]
      omega
    change openEndpoints p.1 p.2 = openEndpoints q.1 q.2
    rw [hp, hq]
  · exact h


theorem closedArcs_sorted {u d : ℕ} (p : Path u d) (l : Labels p) :
    (closedArcs p l).Pairwise (fun a b => b.2 < a.2) := by
  induction p with
  | empty => simp [closedArcs]
  | @up u d p ih =>
    change Labels p at l
    exact ih l
  | @down u d p h ih =>
    change Labels p × Fin (u-d) at l
    simp only [closedArcs, List.pairwise_cons]
    constructor
    · intro e he
      exact closedArcs_before p l.1 e he
    · exact ih l.1


theorem decodeMatching_injective_up_to_perm {u : ℕ} (p q : DecoratedPath u u)
    (h : (decodeMatching p).Perm (decodeMatching q)) : p = q := by
  apply decodeMatching_injective
  apply List.Perm.eq_of_pairwise (le := fun a b : ℕ × ℕ => b.2 < a.2 ∨ (a.2 = b.2 ∧ a.1 ≤ b.1))
    (fun a b _ _ hab hba => by
      rcases hab with hab | ⟨h2, h1⟩ <;> rcases hba with hba | ⟨h2', h1'⟩
      · omega
      · omega
      · omega
      · apply Prod.ext <;> omega)
    ((closedArcs_sorted p.1 p.2).imp (fun h => Or.inl h))
    ((closedArcs_sorted q.1 q.2).imp (fun h => Or.inl h)) h


section Ring
variable {S : Type*} [CommSemiring S]


theorem remove_last_closed (t : ℕ) (opens : List ℕ) (arcs : List (ℕ × ℕ))
    (hpart : (opens ++ arcEndpoints arcs).Perm (List.range (t+1)))
    (hord : ∀ e ∈ arcs, e.1 < e.2) (hnot : t ∉ opens) :
    ∃ (x : ℕ) (rest : List (ℕ × ℕ)),
      arcs.Perm ((x,t)::rest) ∧ x < t ∧
      ((x::opens) ++ arcEndpoints rest).Perm (List.range t) := by
  have ht : t ∈ arcEndpoints arcs := by
    have hm : t ∈ opens ++ arcEndpoints arcs := hpart.mem_iff.mpr (by simp)
    exact (List.mem_append.mp hm).resolve_left hnot
  obtain ⟨e, he, het⟩ := List.mem_flatMap.mp ht
  have heord := hord e he
  have hebound : e.2 < t+1 := by
    have hem : e.2 ∈ opens ++ arcEndpoints arcs := by
      apply List.mem_append.mpr
      right
      apply List.mem_flatMap.mpr
      exact ⟨e, he, by simp⟩
    simpa using hpart.mem_iff.mp hem
  have he2 : e.2 = t := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at het
    rcases het with h | h
    · omega
    · exact h.symm
  have he1 : e.1 < t := by omega
  refine ⟨e.1, arcs.erase e, ?_, he1, ?_⟩
  · simpa [← he2, Prod.eta] using List.perm_cons_erase he
  · have hp := (List.perm_cons_erase he).flatMap (f := fun e : ℕ × ℕ => [e.1,e.2]) (fun _ _ => List.Perm.refl _)
    change (arcEndpoints arcs).Perm ([e.1,e.2] ++ arcEndpoints (arcs.erase e)) at hp
    have hfull := (hp.append_left opens).symm.trans hpart
    rw [List.range_succ] at hfull
    have hrearr : (e.2 :: ((e.1::opens) ++ arcEndpoints (arcs.erase e))).Perm
        (opens ++ ([e.1,e.2] ++ arcEndpoints (arcs.erase e))) := by
      have h₁ : (opens ++ e.1 :: e.2 :: arcEndpoints (arcs.erase e)).Perm
          (e.1 :: opens ++ e.2 :: arcEndpoints (arcs.erase e)) := List.perm_middle
      have h₂ : (e.1 :: opens ++ e.2 :: arcEndpoints (arcs.erase e)).Perm
          (e.1 :: e.2 :: opens ++ arcEndpoints (arcs.erase e)) :=
        (List.perm_middle (a := e.2)).cons e.1
      exact (h₁.trans (h₂.trans (List.Perm.swap e.2 e.1 _))).symm
    have hrange : (List.range t ++ [t]).Perm (e.2 :: List.range t) := by
      simpa only [he2, List.append_nil] using
        (List.perm_middle (a := t) (l₁ := List.range t) (l₂ := []))
    have h := (hrearr.trans (hfull.trans hrange)).cons_inv
    exact h


theorem remove_last_open (t : ℕ) (opens : List ℕ) (arcs : List (ℕ × ℕ))
    (hpart : (opens ++ arcEndpoints arcs).Perm (List.range (t+1)))
    (hs : opens.Pairwise (· < ·)) (ht : t ∈ opens) :
    ∃ rest, opens = rest ++ [t] ∧
      (rest ++ arcEndpoints arcs).Perm (List.range t) := by
  obtain ⟨pre, post, heq⟩ := List.append_of_mem ht
  have hpost : post = [] := by
    cases post with
    | nil => rfl
    | cons y ys =>
      have hsort : t < y := by
        have hp : (t :: y :: ys).Pairwise (· < ·) := by
          rw [heq, List.pairwise_append] at hs
          exact hs.2.1
        exact (List.pairwise_cons.mp hp).1 y (by simp)
      have hy : y ∈ opens ++ arcEndpoints arcs := by
        apply List.mem_append.mpr
        left
        rw [heq]
        simp
      have hybound : y < t+1 := by simpa using hpart.mem_iff.mp hy
      omega
  refine ⟨pre, ?_, ?_⟩
  · simpa [hpost] using heq
  · rw [heq, hpost] at hpart
    simp only [List.range_succ] at hpart
    have hleft : (t :: (pre ++ arcEndpoints arcs)).Perm
        ((pre ++ [t]) ++ arcEndpoints arcs) := by
      simpa [List.append_assoc] using
        (List.perm_middle (a := t) (l₁ := pre) (l₂ := arcEndpoints arcs)).symm
    have hright : (List.range t ++ [t]).Perm (t :: List.range t) := by
      simpa only [List.append_nil] using
        (List.perm_middle (a := t) (l₁ := List.range t) (l₂ := []))
    exact (hleft.trans (hpart.trans hright)).cons_inv


theorem sorted_nodup_lt (xs : List ℕ) (hs : xs.Pairwise (· ≤ ·)) (hn : xs.Nodup) :
    xs.Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem] at hs ⊢
  intro i j hi hj hij
  have hne : xs[i] ≠ xs[j] := by
    intro he
    have := (hn.getElem_inj (hi := hi) (hj := hj)).mp he
    omega
  have hle := hs i j hi hj hij
  omega

theorem state_surjective (u d : ℕ) (opens : List ℕ) (arcs : List (ℕ × ℕ))
    (hdu : d ≤ u) (hlen : opens.length = u-d) (hal : arcs.length = d)
    (hs : opens.Pairwise (· < ·))
    (hpart : (opens ++ arcEndpoints arcs).Perm (List.range (u+d)))
    (hord : ∀ e ∈ arcs, e.1 < e.2) :
    ∃ p : Path u d, ∃ l : Labels p,
      openEndpoints p l = opens ∧ (closedArcs p l).Perm arcs := by
  have hmain : ∀ n : ℕ, ∀ u d : ℕ, u+d=n → ∀ (opens : List ℕ) (arcs : List (ℕ × ℕ)),
      d ≤ u → opens.length = u-d → arcs.length = d → opens.Pairwise (· < ·) →
      (opens ++ arcEndpoints arcs).Perm (List.range (u+d)) →
      (∀ e ∈ arcs, e.1 < e.2) →
      ∃ p : Path u d, ∃ l : Labels p, openEndpoints p l = opens ∧ (closedArcs p l).Perm arcs := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro u d hun opens arcs hdu hlen hal hs hpart hord
      cases n with
      | zero =>
        have hu : u = 0 := by omega
        have hd : d = 0 := by omega
        have ho : opens = [] := List.eq_nil_of_length_eq_zero (by omega)
        have ha : arcs = [] := List.eq_nil_of_length_eq_zero (by omega)
        cases u with
        | succ u => omega
        | zero =>
          cases d with
          | succ d => omega
          | zero =>
            subst opens
            subst arcs
            exact ⟨Path.empty, PUnit.unit, rfl, List.Perm.refl _⟩
      | succ t =>
        have htime : u+d=t+1 := by omega
        have hpart' : (opens ++ arcEndpoints arcs).Perm (List.range (t+1)) := by simpa [htime] using hpart
        by_cases ht : t ∈ opens
        · obtain ⟨pre, hopen, hprev⟩ := remove_last_open t opens arcs hpart' hs ht
          cases u with
          | zero => omega
          | succ u =>
            have hdprev : d ≤ u := by rw [hopen] at hlen; simp at hlen; omega
            have hlenprev : pre.length = u-d := by rw [hopen] at hlen; simp at hlen; omega
            have hspre : pre.Pairwise (· < ·) := by
              rw [hopen, List.pairwise_append] at hs
              exact hs.1
            have hsum : u+d=t := by omega
            have hprev' : (pre ++ arcEndpoints arcs).Perm (List.range (u+d)) := by simpa [hsum] using hprev
            obtain ⟨p, l, hl, ha⟩ := ih t (by omega) u d hsum pre arcs hdprev hlenprev hal hspre hprev' hord
            refine ⟨Path.up p, l, ?_, ?_⟩
            · simp only [openEndpoints, hl, hopen, hsum]
            · simpa [closedArcs] using ha
        · obtain ⟨x, rest, harcs, hxlt, hprev⟩ := remove_last_closed t opens arcs hpart' hord ht
          cases d with
          | zero => have := harcs.length_eq; simp [hal] at this
          | succ d =>
            have hduprev : d < u := by omega
            have hsum : u+d=t := by omega
            have hnodupall : ((x::opens) ++ arcEndpoints rest).Nodup :=
              hprev.nodup_iff.mpr List.nodup_range
            have hncons : (x::opens).Nodup := hnodupall.of_append_left
            have hxnot : x ∉ opens := (List.nodup_cons.mp hncons).1
            have hnopen : opens.Nodup := (List.nodup_cons.mp hncons).2
            have hsle : opens.Pairwise (· ≤ ·) := List.Pairwise.imp (fun h => Nat.le_of_lt h) hs
            obtain ⟨ys, i, hi, hys, hysp, hyse, hyserase⟩ := predecessor_insert opens x hxnot hsle hnopen
            have hnys : ys.Nodup := hysp.nodup_iff.mpr hncons
            have hslt : ys.Pairwise (· < ·) := sorted_nodup_lt ys hys hnys
            have hlenprev : ys.length = u-d := by
              have hh := hysp.length_eq
              simp only [List.length_cons] at hh
              omega
            have halprev : rest.length = d := by
              have hh := harcs.length_eq
              simp only [List.length_cons] at hh
              omega
            have hprev' : (ys ++ arcEndpoints rest).Perm (List.range (u+d)) := by
              have hp := (hysp.append_right (arcEndpoints rest)).trans hprev
              simpa [hsum] using hp
            have hordprev : ∀ e ∈ rest, e.1 < e.2 := by
              intro e he
              apply hord e
              exact harcs.mem_iff.mpr (by simp [he])
            obtain ⟨p, l, hl, ha⟩ := ih t (by omega) u d hsum ys rest (by omega)
              hlenprev halprev hslt hprev' hordprev
            have hp : (openEndpoints p l).Perm (x::opens) := by rw [hl]; exact hysp
            obtain ⟨labels, hopen, hclosed⟩ := decode_down_of_reachable p l hduprev opens x
              hxnot hsle hnopen hp
            refine ⟨Path.down p hduprev, labels, hopen, ?_⟩
            rw [hclosed]
            exact (ha.cons (x,u+d)).trans (by simpa [hsum] using harcs.symm)
  exact hmain (u+d) u d rfl opens arcs hdu hlen hal hs hpart hord


theorem arcEndpoints_length (arcs : List (ℕ × ℕ)) :
    (arcEndpoints arcs).length = 2 * arcs.length := by
  induction arcs with
  | nil => rfl
  | cons e arcs ih => simp [arcEndpoints, List.flatMap_cons] at ih ⊢; omega

theorem decodeMatching_surjective {u : ℕ} (arcs : List (ℕ × ℕ))
    (hpart : (arcEndpoints arcs).Perm (List.range (2*u)))
    (hord : ∀ e ∈ arcs, e.1 < e.2) :
    ∃ p : DecoratedPath u u, (decodeMatching p).Perm arcs := by
  have hal : arcs.length = u := by
    have hh := hpart.length_eq
    rw [arcEndpoints_length, List.length_range] at hh
    omega
  have hp : ([] ++ arcEndpoints arcs).Perm (List.range (u+u)) := by simpa [two_mul] using hpart
  obtain ⟨p, l, ho, ha⟩ := state_surjective u u [] arcs (by omega) (by simp) hal (by simp) hp hord
  exact ⟨⟨p,l⟩, ha⟩


noncomputable def shiftedBlock (N i : ℕ) (μ y : S) (q : ℕ → S) : Matrix (Fin N) (Fin N) S :=
  fun a b => if a.val ≤ i then (if a = b then 1 else 0)
    else if b.val ≤ i then 0
    else bidiagonalInverseEntry (μ^i*y) q (a.val-(i+1)) (b.val-(i+1))

theorem shiftedBlock_row_fixed (N i : ℕ) (μ y : S) (q : ℕ → S)
    (a b : Fin N) (h : a.val ≤ i) :
    shiftedBlock N i μ y q a b = if a = b then 1 else 0 := by
  simp [shiftedBlock, h]

theorem shiftedBlock_above (N i : ℕ) (μ y : S) (q : ℕ → S)
    (a b : Fin N) (h : a.val < b.val) : shiftedBlock N i μ y q a b = 0 := by
  have hne : a ≠ b := by intro he; have := congrArg Fin.val he; omega
  by_cases ha : a.val ≤ i
  · simp [shiftedBlock, ha, hne]
  · have hb : ¬ b.val ≤ i := by omega
    have ht : a.val-(i+1) < b.val-(i+1) := by omega
    simp [shiftedBlock, ha, hb, inverseEntry_above (μ^i*y) q _ _ ht]

theorem shiftedBlock_diagonal (N i : ℕ) (μ y : S) (q : ℕ → S) (a : Fin N) :
    shiftedBlock N i μ y q a a = 1 := by
  by_cases ha : a.val ≤ i
  · simp [shiftedBlock, ha]
  · simp [shiftedBlock, ha, inverseEntry_diagonal]

noncomputable def blockProduct (N : ℕ) (μ y : S) (q : ℕ → S) : ℕ → Matrix (Fin N) (Fin N) S
  | 0 => 1
  | i+1 => shiftedBlock N i μ y q * blockProduct N μ y q i

theorem blockProduct_row_step_fixed (N i : ℕ) (μ y : S) (q : ℕ → S)
    (a b : Fin N) (h : a.val ≤ i) :
    blockProduct N μ y q (i+1) a b = blockProduct N μ y q i a b := by
  rw [blockProduct]
  simp [Matrix.mul_apply, shiftedBlock, h]

theorem blockProduct_row_stable (N i : ℕ) (μ y : S) (q : ℕ → S)
    (a b : Fin N) (h : a.val ≤ i) :
    blockProduct N μ y q (i+1) a b = blockProduct N μ y q (a.val+1) a b := by
  induction i with
  | zero =>
    have ha : a.val = 0 := by omega
    simp [ha]
  | succ i ih =>
    by_cases hi : a.val ≤ i
    · rw [blockProduct_row_step_fixed N (i+1) μ y q a b (by omega), ih hi]
    · have he : a.val = i+1 := by omega
      simp [he]

theorem blockProduct_above (N i : ℕ) (μ y : S) (q : ℕ → S)
    (a b : Fin N) (h : a.val < b.val) : blockProduct N μ y q i a b = 0 := by
  induction i generalizing a b with
  | zero =>
    have hne : a ≠ b := by intro he; have := congrArg Fin.val he; omega
    simp [blockProduct, hne]
  | succ i ih =>
    rw [blockProduct, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro x hx
    by_cases hax : a.val < x.val
    · rw [shiftedBlock_above N i μ y q a x hax, zero_mul]
    · have hxb : x.val < b.val := by omega
      rw [ih x b hxb, mul_zero]

theorem blockProduct_diagonal (N i : ℕ) (μ y : S) (q : ℕ → S) (a : Fin N) :
    blockProduct N μ y q i a a = 1 := by
  induction i with
  | zero => simp [blockProduct]
  | succ i ih =>
    rw [blockProduct, Matrix.mul_apply]
    calc
      (∑ x : Fin N, shiftedBlock N i μ y q a x * blockProduct N μ y q i x a) =
          shiftedBlock N i μ y q a a * blockProduct N μ y q i a a := by
        apply Finset.sum_eq_single a
        · intro x hx hne
          have hval : x.val ≠ a.val := by intro he; apply hne; exact Fin.ext he
          by_cases hax : a.val < x.val
          · rw [shiftedBlock_above N i μ y q a x hax, zero_mul]
          · have hxa : x.val < a.val := by omega
            rw [blockProduct_above N i μ y q x a hxa, mul_zero]
        · simp
      _ = 1 := by rw [shiftedBlock_diagonal, ih]; simp

theorem blockProduct_stable_step (N i : ℕ) (μ y : S) (q : ℕ → S) (h : N ≤ i) :
    blockProduct N μ y q (i+1) = blockProduct N μ y q i := by
  ext a b
  exact blockProduct_row_step_fixed N i μ y q a b (by have := a.isLt; omega)

theorem blockProduct_stable (N i : ℕ) (μ y : S) (q : ℕ → S) :
    blockProduct N μ y q (N+i) = blockProduct N μ y q N := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [show N+(i+1) = (N+i)+1 by omega,
      blockProduct_stable_step N (N+i) μ y q (by omega), ih]

theorem shiftedBlock_shift (N i : ℕ) (μ y : S) (q : ℕ → S) (a b : Fin N) :
    shiftedBlock (N+1) (i+1) μ y q a.succ b.succ = shiftedBlock N i μ (μ*y) q a b := by
  have hpow : μ^(i+1)*y = μ^i*(μ*y) := by rw [pow_succ]; ring
  have ha : (a.succ : Fin (N+1)).val ≤ i+1 ↔ a.val ≤ i := by simp
  have hb : (b.succ : Fin (N+1)).val ≤ i+1 ↔ b.val ≤ i := by simp
  have hsuba : (a.succ : Fin (N+1)).val - (i+1+1) = a.val-(i+1) := by simp
  have hsubb : (b.succ : Fin (N+1)).val - (i+1+1) = b.val-(i+1) := by simp
  simp only [shiftedBlock, ha, hb, Fin.succ_inj, hsuba, hsubb, hpow]

noncomputable def tailProduct (N : ℕ) (μ y : S) (q : ℕ → S) : ℕ → Matrix (Fin (N+1)) (Fin (N+1)) S
  | 0 => 1
  | i+1 => shiftedBlock (N+1) (i+1) μ y q * tailProduct N μ y q i

theorem shiftedBlock_succ_zero (N i : ℕ) (μ y : S) (q : ℕ → S) (a : Fin N) :
    shiftedBlock (N+1) (i+1) μ y q a.succ 0 = 0 := by
  simp [shiftedBlock, Fin.succ_ne_zero]

theorem tailProduct_shift (N i : ℕ) (μ y : S) (q : ℕ → S) (a b : Fin N) :
    tailProduct N μ y q i a.succ b.succ = blockProduct N μ (μ*y) q i a b := by
  induction i generalizing a b with
  | zero => simp [tailProduct, blockProduct, Matrix.one_apply, Fin.succ_inj]
  | succ i ih =>
    rw [tailProduct, blockProduct, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_succ]
    simp only [shiftedBlock_succ_zero, zero_mul, zero_add]
    apply Finset.sum_congr rfl
    intro x hx
    rw [shiftedBlock_shift, ih x b]

theorem blockProduct_split_head (N i : ℕ) (μ y : S) (q : ℕ → S) :
    blockProduct (N+1) μ y q (i+1) =
      tailProduct N μ y q i * shiftedBlock (N+1) 0 μ y q := by
  induction i with
  | zero => simp [blockProduct, tailProduct]
  | succ i ih =>
    rw [blockProduct, tailProduct, ih, Matrix.mul_assoc]

theorem shiftedBlock_zero_succ (N : ℕ) (μ y : S) (q : ℕ → S) (b : Fin N) :
    shiftedBlock (N+1) 0 μ y q 0 b.succ = 0 := by
  simp [shiftedBlock, Ne.symm (Fin.succ_ne_zero b)]

theorem shiftedBlock_zero_tail (N : ℕ) (μ y : S) (q : ℕ → S) (a b : Fin N) :
    shiftedBlock (N+1) 0 μ y q a.succ b.succ = bidiagonalInverseEntry y q a.val b.val := by
  simp [shiftedBlock]

theorem blockProduct_row_formula_scaled (N i : ℕ) (μ y : S) (q : ℕ → S) (a b : Fin N) :
    blockProduct (N+1) μ y q (i+1) a.succ b.succ =
      ∑ j : Fin N, blockProduct N μ (μ*y) q i a j * bidiagonalInverseEntry y q j.val b.val := by
  rw [blockProduct_split_head, Matrix.mul_apply, Fin.sum_univ_succ]
  simp only [shiftedBlock_zero_succ, mul_zero, zero_add]
  apply Finset.sum_congr rfl
  intro j hj
  rw [tailProduct_shift, shiftedBlock_zero_tail]

theorem inverseEntry_scale (z t : S) (q : ℕ → S) (a b : ℕ) :
    bidiagonalInverseEntry (t*z) q a b = t^(a-b) * bidiagonalInverseEntry z q a b := by
  unfold bidiagonalInverseEntry
  by_cases h : b ≤ a
  · simp only [h, ite_true, mul_pow]
    ring
  · simp [h]

theorem shiftedBlock_scale (N i : ℕ) (μ y t : S) (q : ℕ → S) (a b : Fin N) :
    shiftedBlock N i μ (t*y) q a b = t^(a.val-b.val) * shiftedBlock N i μ y q a b := by
  by_cases hab : a.val < b.val
  · rw [shiftedBlock_above _ _ _ _ _ _ _ hab, shiftedBlock_above _ _ _ _ _ _ _ hab, mul_zero]
  · by_cases ha : a.val ≤ i
    · rw [shiftedBlock_row_fixed N i μ (t*y) q a b ha, shiftedBlock_row_fixed N i μ y q a b ha]
      by_cases he : a = b
      · subst b; simp
      · simp [he]
    · by_cases hb : b.val ≤ i
      · simp [shiftedBlock, ha, hb]
      · have hsub : (a.val-(i+1))-(b.val-(i+1)) = a.val-b.val := by omega
        have hmul : μ^i*(t*y) = t*(μ^i*y) := by ring
        simp only [shiftedBlock, ha, hb, ite_false, hmul, inverseEntry_scale, hsub]

theorem blockProduct_scale (N i : ℕ) (μ y t : S) (q : ℕ → S) (a b : Fin N) :
    blockProduct N μ (t*y) q i a b = t^(a.val-b.val) * blockProduct N μ y q i a b := by
  induction i generalizing a b with
  | zero =>
    by_cases h : a = b
    · subst b; simp [blockProduct]
    · simp [blockProduct, h]
  | succ i ih =>
    rw [blockProduct, blockProduct, Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    rw [shiftedBlock_scale, ih]
    by_cases hax : a.val < x.val
    · rw [shiftedBlock_above N i μ y q a x hax]
      simp
    · by_cases hxb : x.val < b.val
      · rw [blockProduct_above N i μ y q x b hxb]
        simp
      · have hexp : (a.val-x.val) + (x.val-b.val) = a.val-b.val := by omega
        have hpow : t^(a.val-x.val)*t^(x.val-b.val) = t^(a.val-b.val) := by
          rw [← pow_add, hexp]
        calc
          t^(a.val-x.val) * shiftedBlock N i μ y q a x *
              (t^(x.val-b.val) * blockProduct N μ y q i x b) =
            (t^(a.val-x.val)*t^(x.val-b.val)) *
              (shiftedBlock N i μ y q a x * blockProduct N μ y q i x b) := by ring
          _ = _ := by rw [hpow]

noncomputable def matrixEntry (μ y : S) (q : ℕ → S) (n k : ℕ) : S :=
  if h : k ≤ n then blockProduct (n+1) μ y q (n+1) ⟨n, by omega⟩ ⟨k, by omega⟩ else 0

theorem matrixEntry_diagonal (μ y : S) (q : ℕ → S) (n : ℕ) : matrixEntry μ y q n n = 1 := by
  simp [matrixEntry, blockProduct_diagonal]

theorem shiftedBlock_column_zero (N i : ℕ) (μ y : S) (q : ℕ → S) (a : Fin N)
    (ha : a.val ≠ 0) : shiftedBlock N i μ y q a ⟨0, by have := a.isLt; omega⟩ = 0 := by
  by_cases h : a.val ≤ i
  · have hne : a ≠ (⟨0, by have := a.isLt; omega⟩ : Fin N) := by
      intro he
      have hv := congrArg Fin.val he
      simp only at hv
      exact ha hv
    simp [shiftedBlock, h, hne]
  · simp [shiftedBlock, h]

theorem blockProduct_column_zero (N i : ℕ) (μ y : S) (q : ℕ → S) (a : Fin N)
    (ha : a.val ≠ 0) : blockProduct N μ y q i a ⟨0, by have := a.isLt; omega⟩ = 0 := by
  induction i generalizing a with
  | zero =>
    have hne : a ≠ (⟨0, by have := a.isLt; omega⟩ : Fin N) := by
      intro he
      have hv := congrArg Fin.val he
      exact ha hv
    simp [blockProduct, hne]
  | succ i ih =>
    rw [blockProduct, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro j hj
    by_cases hj0 : j.val = 0
    · have he : j = (⟨0, by have := a.isLt; omega⟩ : Fin N) := Fin.ext hj0
      rw [he, shiftedBlock_column_zero N i μ y q a ha, zero_mul]
    · rw [ih j hj0, mul_zero]

theorem matrixEntry_zero (μ y : S) (q : ℕ → S) (n : ℕ) (hn : 1 ≤ n) :
    matrixEntry μ y q n 0 = 0 := by
  simp only [matrixEntry, Nat.zero_le, dite_eq_left]
  exact blockProduct_column_zero (n+1) (n+1) μ y q ⟨n, by omega⟩ (by simp; omega)

theorem matrixEntry_row_fin (μ y : S) (q : ℕ → S) (n k : ℕ)
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) :
    matrixEntry μ y q n k =
      ∑ j : Fin n, μ^((n-1)-j.val) * matrixEntry μ y q (n-1) j.val *
        bidiagonalInverseEntry y q j.val (k-1) := by
  let a : Fin n := ⟨n-1, by omega⟩
  let b : Fin n := ⟨k-1, by omega⟩
  have ha : a.succ = (⟨n, by omega⟩ : Fin (n+1)) := by apply Fin.ext; simp [a]; omega
  have hb : b.succ = (⟨k, by omega⟩ : Fin (n+1)) := by apply Fin.ext; simp [b]; omega
  unfold matrixEntry
  rw [dite_eq_left hkn, ← ha, ← hb, blockProduct_row_formula_scaled]
  apply Finset.sum_congr rfl
  intro j hj
  have hjle : j.val ≤ n-1 := by have := j.isLt; omega
  rw [dite_eq_left hjle, blockProduct_scale]
  cases n with
  | zero => omega
  | succ n => simp [a, b]

theorem matrixEntry_row_formula (μ y : S) (q : ℕ → S) (n k : ℕ)
    (hn : 2 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) :
    matrixEntry μ y q n k = rowSum μ y q (matrixEntry μ y q (n-1)) n k := by
  rw [matrixEntry_row_fin μ y q n k (by omega) hk hkn]
  let f : ℕ → S := fun j => μ^((n-1)-j) * matrixEntry μ y q (n-1) j *
    bidiagonalInverseEntry y q j (k-1)
  change (∑ j : Fin n, f j.val) = rowSum μ y q (matrixEntry μ y q (n-1)) n k
  rw [Fin.sum_univ_eq_sum_range]
  have hsub : Finset.Icc (k-1) (n-1) ⊆ Finset.range n := by
    intro j hj
    have h := Finset.mem_Icc.mp hj
    simp only [Finset.mem_range]
    omega
  have hrestrict : (∑ j ∈ Finset.Icc (k-1) (n-1), f j) = ∑ j ∈ Finset.range n, f j := by
    apply Finset.sum_subset hsub
    intro j hj hjnot
    have hjn := Finset.mem_range.mp hj
    have hjk : j < k-1 := by
      simp only [Finset.mem_Icc, not_and_or] at hjnot
      omega
    simp [f, inverseEntry_above y q j (k-1) hjk]
  rw [← hrestrict]
  unfold rowSum
  apply Finset.sum_bij (fun j _ => j+1)
  · intro j hj
    simp only [Finset.mem_Icc] at hj ⊢
    omega
  · intro a ha b hb h
    omega
  · intro j hj
    have hj' := Finset.mem_Icc.mp hj
    refine ⟨j-1, ?_, by omega⟩
    simp only [Finset.mem_Icc]
    omega
  · intro j hj
    have hj' := Finset.mem_Icc.mp hj
    have hjk : k-1 ≤ j := hj'.1
    have he1 : n-(j+1) = n-1-j := by omega
    have he2 : j+1-k = j-(k-1) := by omega
    have he3 : k-1+1 = k := by omega
    have he4 : (j+1)-1 = j := by omega
    simp only [f, rowTerm, bidiagonalInverseEntry, hjk, ite_true, he1, he2, he3, he4]
    ring

theorem matrixEntry_eq_pathEntry (μ y : S) (q : ℕ → S) (n k : ℕ)
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) :
    matrixEntry μ y q n k = pathEntry μ y q n k := by
  apply row_formula_implies_paths μ y q (matrixEntry μ y q)
  · intro n hn
    exact matrixEntry_diagonal μ y q n
  · exact matrixEntry_zero μ y q
  · exact matrixEntry_row_formula μ y q
  · exact hn
  · exact hk
  · exact hkn

theorem matrixEntry_eq_labelledPathSum (r s μ y : S) (n k : ℕ)
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) :
    matrixEntry μ y (quantum r s) n k = labelledPathSum r s μ y (n-1) (n-k) := by
  rw [matrixEntry_eq_pathEntry μ y (quantum r s) n k hn hk hkn,
    labelledPathSum_eq_pathSum]
  rfl

end Ring


-- Pair counts are computed with arcs in decreasing order of their right endpoint.
-- Pending counts track interactions with still-open arcs during the decoding.
def pointArcCount (F : ℕ → (ℕ × ℕ) → ℕ) (x : ℕ) (arcs : List (ℕ × ℕ)) : ℕ :=
  (arcs.map (F x)).sum

def pendingCount (F : ℕ → (ℕ × ℕ) → ℕ) (opens : List ℕ) (arcs : List (ℕ × ℕ)) : ℕ :=
  (opens.map (fun x => pointArcCount F x arcs)).sum

def pairCount (F : ℕ → (ℕ × ℕ) → ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | e::es => pointArcCount F e.1 es + pairCount F es

def stateCount (F : ℕ → (ℕ × ℕ) → ℕ) (opens : List ℕ) (arcs : List (ℕ × ℕ)) : ℕ :=
  pairCount F arcs + pendingCount F opens arcs

theorem pending_add_arc (F : ℕ → (ℕ × ℕ) → ℕ) (opens : List ℕ)
    (e : ℕ × ℕ) (arcs : List (ℕ × ℕ)) :
    pendingCount F opens (e::arcs) = (opens.map (fun x => F x e)).sum + pendingCount F opens arcs := by
  induction opens with
  | nil => simp [pendingCount]
  | cons x xs ih =>
    simp only [pendingCount, List.map_cons, List.sum_cons, pointArcCount] at *
    omega

theorem state_close (F : ℕ → (ℕ × ℕ) → ℕ) (opens : List ℕ)
    (arcs : List (ℕ × ℕ)) (i t : ℕ) (hi : i < opens.length) :
    let x := opens[i]
    stateCount F (opens.eraseIdx i) ((x,t)::arcs) =
      stateCount F opens arcs + ((opens.eraseIdx i).map (fun z => F z (x,t))).sum := by
  have hp := (List.getElem_cons_eraseIdx_perm hi).map (fun x => pointArcCount F x arcs)
  have heq := hp.sum_eq
  simp only [List.map_cons, List.sum_cons] at heq
  simp only [stateCount, pairCount, pending_add_arc]
  unfold pendingCount at *
  omega


def crossContribution (z : ℕ) (e : ℕ × ℕ) : ℕ := if e.1 < z ∧ z < e.2 then 1 else 0

def nestContribution (z : ℕ) (e : ℕ × ℕ) : ℕ := if z < e.1 then 1 else 0

def alignContribution (z : ℕ) (e : ℕ × ℕ) : ℕ := if e.2 < z then 1 else 0

theorem indicator_sum (xs : List ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (xs.map (fun x => if P x then 1 else 0)).sum = (xs.filter P).length := by
  induction xs with
  | nil => simp
  | cons x xs ih => by_cases hx : P x <;> simp [hx, ih, Nat.add_comm]

theorem sum_erase_of_zero (xs : List ℕ) (i : ℕ) (hi : i < xs.length)
    (f : ℕ → ℕ) (hz : f xs[i] = 0) :
    ((xs.eraseIdx i).map f).sum = (xs.map f).sum := by
  have he := ((List.getElem_cons_eraseIdx_perm hi).map f).sum_eq
  simp only [List.map_cons, List.sum_cons, hz, zero_add] at he
  exact he

theorem cross_open_sum (xs : List ℕ) (x t : ℕ) (hxs : ∀ z ∈ xs, z < t) :
    (xs.map (fun z => crossContribution z (x,t))).sum = (xs.filter (x < ·)).length := by
  have hmap : xs.map (fun z => crossContribution z (x,t)) =
      xs.map (fun z => if x < z then 1 else 0) := by
    apply List.map_congr_left
    intro z hz
    simp [crossContribution, hxs z hz]
  rw [hmap, indicator_sum]

theorem nest_open_sum (xs : List ℕ) (x t : ℕ) :
    (xs.map (fun z => nestContribution z (x,t))).sum = (xs.filter (· < x)).length := by
  simpa [nestContribution] using indicator_sum xs (fun z => z < x)

theorem align_open_sum (xs : List ℕ) (x t : ℕ) (hxs : ∀ z ∈ xs, z < t) :
    (xs.map (fun z => alignContribution z (x,t))).sum = 0 := by
  induction xs with
  | nil => simp
  | cons z zs ih =>
    have hz := hxs z (by simp)
    have hz' : ∀ v ∈ zs, v < t := fun v hv => hxs v (by simp [hv])
    have htail := ih hz'
    simp [alignContribution] at htail
    simp [alignContribution, Nat.not_lt_of_ge (Nat.le_of_lt hz), htail]


theorem state_down_counts {u d : ℕ} (p : Path u d) (l : Labels p) (h : d < u)
    (i : Fin (u-d)) :
    let p' := Path.down p h
    let l' : Labels p' := (l,i)
    stateCount crossContribution (openEndpoints p' l') (closedArcs p' l') =
      stateCount crossContribution (openEndpoints p l) (closedArcs p l) + (u-d-1-i.val) ∧
    stateCount nestContribution (openEndpoints p' l') (closedArcs p' l') =
      stateCount nestContribution (openEndpoints p l) (closedArcs p l) + i.val ∧
    stateCount alignContribution (openEndpoints p' l') (closedArcs p' l') =
      stateCount alignContribution (openEndpoints p l) (closedArcs p l) := by
  let xs := openEndpoints p l
  have hi : i.val < xs.length := by dsimp [xs]; rw [openEndpoints_length]; exact i.isLt
  have hi0 : i.val < (openEndpoints p l).length := hi
  have hget : xs.getD i.val 0 = xs[i.val] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rfl
  have hxs : ∀ z ∈ xs, z < u+d := openEndpoints_before p l
  have hx : xs[i.val] < u+d := hxs _ (List.getElem_mem hi)
  have hc : ((xs.eraseIdx i.val).map (fun z => crossContribution z (xs[i.val],u+d))).sum = u-d-1-i.val := by
    rw [sum_erase_of_zero xs i.val hi _ (by simp [crossContribution]), cross_open_sum xs _ _ hxs]
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi0] using (closing_rank_counts p l i).2
  have hn : ((xs.eraseIdx i.val).map (fun z => nestContribution z (xs[i.val],u+d))).sum = i.val := by
    rw [sum_erase_of_zero xs i.val hi _ (by simp [nestContribution]), nest_open_sum]
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi0] using (closing_rank_counts p l i).1
  have ha : ((xs.eraseIdx i.val).map (fun z => alignContribution z (xs[i.val],u+d))).sum = 0 := by
    apply align_open_sum
    intro z hz
    exact hxs z (List.mem_of_mem_eraseIdx hz)
  have hc' := state_close crossContribution xs (closedArcs p l) i.val (u+d) hi
  have hn' := state_close nestContribution xs (closedArcs p l) i.val (u+d) hi
  have ha' := state_close alignContribution xs (closedArcs p l) i.val (u+d) hi
  simp only [hc] at hc'
  simp only [hn] at hn'
  simp only [ha, Nat.add_zero] at ha'
  simpa [openEndpoints, closedArcs, xs, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi0] using And.intro hc' (And.intro hn' ha')


theorem state_open (F : ℕ → (ℕ × ℕ) → ℕ) (opens : List ℕ)
    (arcs : List (ℕ × ℕ)) (t : ℕ) :
    stateCount F (opens ++ [t]) arcs = stateCount F opens arcs + pointArcCount F t arcs := by
  simp [stateCount, pendingCount, Nat.add_assoc]

theorem pointArcCount_of_all (F : ℕ → (ℕ × ℕ) → ℕ) (arcs : List (ℕ × ℕ))
    (x c : ℕ) (h : ∀ e ∈ arcs, F x e = c) : pointArcCount F x arcs = arcs.length * c := by
  induction arcs with
  | nil => simp [pointArcCount]
  | cons e es ih =>
    have he := h e (by simp)
    have hes : ∀ e ∈ es, F x e = c := fun e he => h e (by simp [he])
    simp only [pointArcCount, List.map_cons, List.sum_cons] at *
    simp [he, ih hes, Nat.succ_mul, Nat.add_comm]

theorem state_up_counts {u d : ℕ} (p : Path u d) (l : Labels p) :
    let p' := Path.up p
    stateCount crossContribution (openEndpoints p' l) (closedArcs p' l) =
      stateCount crossContribution (openEndpoints p l) (closedArcs p l) ∧
    stateCount nestContribution (openEndpoints p' l) (closedArcs p' l) =
      stateCount nestContribution (openEndpoints p l) (closedArcs p l) ∧
    stateCount alignContribution (openEndpoints p' l) (closedArcs p' l) =
      stateCount alignContribution (openEndpoints p l) (closedArcs p l) + d := by
  have hb := closedArcs_before p l
  have ho := closedArcs_ordered p l
  have hc : pointArcCount crossContribution (u+d) (closedArcs p l) = 0 := by
    apply (pointArcCount_of_all _ _ _ 0 ?_).trans (by simp)
    intro e he
    have he' := hb e he
    simp [crossContribution, Nat.not_lt_of_ge (Nat.le_of_lt he')]
  have hn : pointArcCount nestContribution (u+d) (closedArcs p l) = 0 := by
    apply (pointArcCount_of_all _ _ _ 0 ?_).trans (by simp)
    intro e he
    have he' := hb e he
    have he'' := ho e he
    simp [nestContribution, show ¬ u+d < e.1 by omega]
  have ha : pointArcCount alignContribution (u+d) (closedArcs p l) = d := by
    rw [pointArcCount_of_all _ _ _ 1 (by
      intro e he
      simp [alignContribution, hb e he]), closedArcs_length]
    simp
  have hc' := state_open crossContribution (openEndpoints p l) (closedArcs p l) (u+d)
  have hn' := state_open nestContribution (openEndpoints p l) (closedArcs p l) (u+d)
  have ha' := state_open alignContribution (openEndpoints p l) (closedArcs p l) (u+d)
  simp only [hc, Nat.add_zero] at hc'
  simp only [hn, Nat.add_zero] at hn'
  rw [ha] at ha'
  simpa [openEndpoints, closedArcs] using And.intro hc' (And.intro hn' ha')


theorem labelsWeight_statistics {R : Type*} [CommSemiring R] (r s μ y : R)
    {u d : ℕ} (p : Path u d) (l : Labels p) :
    labelsWeight r s μ y p l =
      r^(stateCount crossContribution (openEndpoints p l) (closedArcs p l)) *
      s^(stateCount nestContribution (openEndpoints p l) (closedArcs p l)) *
      μ^(stateCount alignContribution (openEndpoints p l) (closedArcs p l)) * y^d := by
  induction p with
  | empty => simp [labelsWeight, openEndpoints, closedArcs, stateCount, pairCount, pendingCount]
  | @up u d p ih =>
    change Labels p at l
    have hs := state_up_counts p l
    simp only [labelsWeight, ih l, hs.1, hs.2.1, hs.2.2, pow_add]
    ring
  | @down u d p h ih =>
    change Labels p × Fin (u-d) at l
    have hs := state_down_counts p l.1 h l.2
    simp only [labelsWeight, ih l.1, hs.1, hs.2.1, hs.2.2, pow_add, pow_succ]
    ring


theorem complete_weight_statistics {R : Type*} [CommSemiring R] (r s μ y : R)
    {u : ℕ} (p : Path u u) (l : Labels p) :
    labelsWeight r s μ y p l =
      r^(pairCount crossContribution (closedArcs p l)) *
      s^(pairCount nestContribution (closedArcs p l)) *
      μ^(pairCount alignContribution (closedArcs p l)) * y^u := by
  have he : openEndpoints p l = [] := List.eq_nil_of_length_eq_zero (by
    rw [openEndpoints_length]; omega)
  simpa [he, stateCount, pendingCount] using labelsWeight_statistics r s μ y p l


@[instance_reducible] noncomputable def pathFintype (u d : ℕ) : Fintype (Path u d) :=
  Fintype.ofList (paths u d).toList (by intro p; simpa using paths_complete u d p)

@[instance_reducible] noncomputable def decoratedFintype (u d : ℕ) : Fintype (DecoratedPath u d) := by
  letI := pathFintype u d
  letI : (p : Path u d) → Fintype (Labels p) := labelsFintype
  change Fintype (Σ p : Path u d, Labels p)
  exact inferInstance

-- Canonical representatives list each matching by decreasing right endpoint.
noncomputable def matchingFinset (u : ℕ) : Finset (List (ℕ × ℕ)) := by
  classical
  letI := decoratedFintype u u
  exact (Finset.univ : Finset (DecoratedPath u u)).image decodeMatching

theorem mem_matchingFinset {u : ℕ} (arcs : List (ℕ × ℕ)) :
    arcs ∈ matchingFinset u ↔
      (arcEndpoints arcs).Perm (List.range (2*u)) ∧
      (∀ e ∈ arcs, e.1 < e.2) ∧
      arcs.Pairwise (fun a b => b.2 < a.2) := by
  classical
  constructor
  · intro h
    simp only [matchingFinset, Finset.mem_image, Finset.mem_univ, true_and] at h
    obtain ⟨⟨p,l⟩, rfl⟩ := h
    exact ⟨(completePath_matching p l).2.1, (completePath_matching p l).2.2, closedArcs_sorted p l⟩
  · rintro ⟨hpart, hord, hs⟩
    obtain ⟨⟨p,l⟩, hp⟩ := decodeMatching_surjective arcs hpart hord
    have heq : decodeMatching ⟨p,l⟩ = arcs := by
      apply List.Perm.eq_of_pairwise (le := fun a b => b.2 < a.2) ?_ (closedArcs_sorted p l) hs hp
      intro a b ha hb hab hba
      omega
    simp only [matchingFinset, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨⟨p,l⟩, heq⟩


noncomputable def matchingWeight {R : Type*} [CommSemiring R]
    (r s μ y : R) (u : ℕ) (arcs : List (ℕ × ℕ)) : R :=
  r^(pairCount crossContribution arcs) * s^(pairCount nestContribution arcs) *
    μ^(pairCount alignContribution arcs) * y^u

theorem matching_sum_eq_labelled {R : Type*} [CommSemiring R] (r s μ y : R) (u : ℕ) :
    ∑ arcs ∈ matchingFinset u, matchingWeight r s μ y u arcs = labelledPathSum r s μ y u u := by
  classical
  let : Fintype (Path u u) := pathFintype u u
  let : (p : Path u u) → Fintype (Labels p) := labelsFintype
  let : Fintype (DecoratedPath u u) := decoratedFintype u u
  unfold matchingFinset
  rw [Finset.sum_image (fun a _ b _ h => decodeMatching_injective h)]
  have hweight : ∀ p : DecoratedPath u u,
      matchingWeight r s μ y u (decodeMatching p) = labelsWeight r s μ y p.1 p.2 := by
    intro ⟨p,l⟩
    exact (complete_weight_statistics r s μ y p l).symm
  simp_rw [hweight]
  change (∑ x : Σ p : Path u u, Labels p, labelsWeight r s μ y x.1 x.2) = _
  rw [Fintype.sum_sigma']
  unfold labelledPathSum
  have huniv : (Finset.univ : Finset (Path u u)) = paths u u := by
    ext p
    simp [paths_complete]
  rw [huniv]


theorem gilmore_conjecture {R : Type*} [CommSemiring R] (r s μ y : R) (n : ℕ) (hn : 1 ≤ n) :
    matrixEntry μ y (quantum r s) n 1 =
      ∑ arcs ∈ matchingFinset (n-1), matchingWeight r s μ y (n-1) arcs := by
  rw [matrixEntry_eq_labelledPathSum r s μ y n 1 hn (by omega) (by omega)]
  exact (matching_sum_eq_labelled r s μ y (n-1)).symm


theorem contribution_semantics (e f : ℕ × ℕ)
    (he : e.1 < e.2) (hf : f.1 < f.2) (hclose : f.2 < e.2) :
    (crossContribution e.1 f = 1 ↔ f.1 < e.1 ∧ e.1 < f.2 ∧ f.2 < e.2) ∧
    (nestContribution e.1 f = 1 ↔ e.1 < f.1 ∧ f.1 < f.2 ∧ f.2 < e.2) ∧
    (alignContribution e.1 f = 1 ↔ f.1 < f.2 ∧ f.2 < e.1 ∧ e.1 < e.2) := by
  simp [crossContribution, nestContribution, alignContribution, he, hf, hclose]

theorem original_conjecture {R : Type*} [CommSemiring R] (r s : R) (n : ℕ) (hn : 1 ≤ n) :
    matrixEntry 1 1 (quantum r s) n 1 =
      ∑ arcs ∈ matchingFinset (n-1),
        r^(pairCount crossContribution arcs) * s^(pairCount nestContribution arcs) := by
  simpa [matchingWeight] using gilmore_conjecture r s (1 : R) 1 n hn


end GilmoreCrossingNesting

namespace Prove2MeGilmoreWeightedMatchings

variable {R : Type} [CommSemiring R]

open GilmoreCrossingNesting

private lemma quantum_eq_rsInteger (r s : R) (h : ℕ) :
    rsInteger r s h = quantum r s h := rfl

private lemma factor_eq_shiftedBlock (n i : ℕ) (r s mu : R) (a b : Fin (n+1)) :
    factor n i r s mu a b =
      shiftedBlock (n+1) i mu 1 (quantum r s) a b := by
  unfold factor shiftedBlock bidiagonalInverseEntry
  have hq : ∀ j, rsInteger r s j = quantum r s j := fun j => rfl
  by_cases ha : a.val ≤ i
  · have hnot : ¬ (i < a.val ∧ i < b.val) := by omega
    simp [ha, hnot]
  · have hia : i < a.val := by omega
    by_cases hb : b.val ≤ i
    · have hnot : ¬ (i < a.val ∧ i < b.val) := by omega
      have hne : a ≠ b := by intro h; subst b; omega
      simp [ha, hb, hnot, hne]
    · have hib : i < b.val := by omega
      simp only [ha, hb, hia, hib, and_self, ite_true, ite_false]
      by_cases hle : b.val ≤ a.val
      · have hle' : b.val - (i+1) ≤ a.val - (i+1) := by omega
        simp only [hle, hle', ite_true]
        have hI : Finset.Icc (b.val - i) (a.val - (i+1)) =
            Finset.Ico (b.val - (i+1) + 1) (a.val - (i+1) + 1) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
        rw [hI]
        simp_rw [hq]
        have hexp : (a.val - (i+1)) - (b.val - (i+1)) = a.val - b.val := by omega
        rw [hexp]
        simp
      · have hle' : ¬ b.val - (i+1) ≤ a.val - (i+1) := by omega
        simp [hle, hle']

private lemma foldl_shiftedBlock (N i : ℕ) (mu : R) (q : ℕ → R) :
    (List.range i).foldl (fun M j => shiftedBlock N j mu 1 q * M) 1 =
      blockProduct N mu 1 q i := by
  induction i with
  | zero => simp [blockProduct]
  | succ i ih =>
    rw [List.range_succ, List.foldl_append, ih]
    simp [blockProduct]

private lemma shiftedBlock_last_eq_one (n : ℕ) (mu : R) (q : ℕ → R) :
    shiftedBlock (n+1) n mu 1 q = 1 := by
  ext a b
  have ha : a.val ≤ n := by omega
  have hb : b.val ≤ n := by omega
  simp [shiftedBlock, ha, Matrix.one_apply]

private lemma blockProduct_last (n : ℕ) (mu : R) (q : ℕ → R) :
    blockProduct (n+1) mu 1 q (n+1) = blockProduct (n+1) mu 1 q n := by
  rw [blockProduct, shiftedBlock_last_eq_one, one_mul]

private lemma firstColumn_eq_matrixEntry (n : ℕ) (hn : 2 ≤ n) (r s mu : R) :
    firstColumn n hn r s mu =
      matrixEntry mu 1 (quantum r s) n 1 := by
  have hfold : (List.range n).foldl (fun M i => factor n i r s mu * M) 1 =
      blockProduct (n+1) mu 1 (quantum r s) n := by
    have h := foldl_shiftedBlock (n+1) n mu (quantum r s)
    have hf : (fun (M : Matrix (Fin (n+1)) (Fin (n+1)) R) i =>
        factor n i r s mu * M) =
        (fun (M : Matrix (Fin (n+1)) (Fin (n+1)) R) i =>
          shiftedBlock (n+1) i mu 1 (quantum r s) * M) := by
      funext M i
      congr 1
      ext a b
      exact factor_eq_shiftedBlock n i r s mu a b
    rw [hf]
    exact h
  unfold firstColumn matrixEntry
  rw [dite_eq_left (by omega : 1 ≤ n), hfold, blockProduct_last]


private noncomputable def largeEndpoints {N : ℕ} (f : Equiv.Perm (Fin N)) : List (Fin N) :=
  ((List.finRange N).reverse).filterMap (fun j =>
    if (f j).val < j.val then some j else none)

private lemma mem_largeEndpoints {N : ℕ} (f : Equiv.Perm (Fin N)) (j : Fin N) :
    j ∈ largeEndpoints f ↔ (f j).val < j.val := by
  unfold largeEndpoints
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨a, ha, hb⟩
    split_ifs at hb with h
    · cases hb; exact h
  · intro h
    refine ⟨j, List.mem_reverse.mpr (List.mem_finRange j), ?_⟩
    simp [h]

private lemma largeEndpoints_pairwise {N : ℕ} (f : Equiv.Perm (Fin N)) :
    List.Pairwise (fun a b : Fin N => b < a) (largeEndpoints f) := by
  unfold largeEndpoints
  refine List.Pairwise.filterMap (R := fun a b : Fin N => b < a) (f := fun j => if (f j).val < j.val then some j else none) ?_ ?_
  · intro a a' hR b hb b' hb'
    split_ifs at hb with ha
    · split_ifs at hb' with ha'
      · cases hb; cases hb'; exact hR
  · rw [List.pairwise_reverse]
    exact (List.sortedLT_finRange N).pairwise

private noncomputable def invList {N : ℕ} (f : Equiv.Perm (Fin N)) : List (ℕ × ℕ) :=
  (largeEndpoints f).map (fun j => ((f j).val, j.val))

private lemma mem_invList {N : ℕ} (f : Equiv.Perm (Fin N)) (e : ℕ × ℕ) :
    e ∈ invList f ↔ ∃ j : Fin N, (f j).val < j.val ∧ e = ((f j).val, j.val) := by
  unfold invList
  rw [List.mem_map]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, (mem_largeEndpoints f j).mp hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, (mem_largeEndpoints f j).mpr hj, rfl⟩

private lemma invList_ordered {N : ℕ} (f : Equiv.Perm (Fin N)) :
    ∀ e ∈ invList f, e.1 < e.2 := by
  intro e he
  rw [mem_invList] at he
  obtain ⟨j, hj, rfl⟩ := he
  exact hj

private lemma invList_pairwise {N : ℕ} (f : Equiv.Perm (Fin N)) :
    List.Pairwise (fun a b : ℕ × ℕ => b.2 < a.2) (invList f) := by
  unfold invList
  apply List.Pairwise.map
  · intro a b h
    exact h
  · exact largeEndpoints_pairwise f

private lemma arcEndpoints_invList {N : ℕ} (f : Equiv.Perm (Fin N)) :
    arcEndpoints (invList f) =
      (largeEndpoints f).flatMap (fun j => [(f j).val, j.val]) := by
  unfold arcEndpoints invList
  rw [List.flatMap_map]

private lemma endpoints_invList_nodup {N : ℕ} (f : Equiv.Perm (Fin N))
    (hff : ∀ i, f (f i) = i ∧ f i ≠ i) :
    (arcEndpoints (invList f)).Nodup := by
  rw [arcEndpoints_invList, List.nodup_flatMap]
  constructor
  · intro j hj
    simp
    intro h
    exact (hff j).2 (Fin.ext h)
  · refine List.Pairwise.imp_of_mem (l := largeEndpoints f) ?_ (largeEndpoints_pairwise f)
    intro a b haL hbL hba
    have hfa : (f a).val < a.val := (mem_largeEndpoints f a).mp haL
    have hfb : (f b).val < b.val := (mem_largeEndpoints f b).mp hbL
    change List.Disjoint [(f a).val, a.val] [(f b).val, b.val]
    rw [List.disjoint_left]
    intro x hx1 hx2
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx1 hx2
    rcases hx1 with hx1 | hx1 <;> rcases hx2 with hx2 | hx2
    · have hfab : f a = f b := Fin.ext (by rw [← hx1, hx2])
      have hab : a = b := f.injective hfab
      rw [hab] at hba
      exact absurd hba (lt_irrefl b)
    · have hfab : f a = b := Fin.ext (by rw [← hx1, hx2])
      have hbf : f b = a := by rw [← hfab, (hff a).1]
      have h1 : b.val < a.val := by simpa [hfab] using hfa
      have h2 : a.val < b.val := by simpa [hbf] using hfb
      omega
    · have hfba : f b = a := Fin.ext (by rw [← hx2, hx1])
      have h1 : a.val < b.val := by simpa [hfba] using hfb
      have h2 : b.val < a.val := hba
      omega
    · have hab : a = b := Fin.ext (by rw [← hx1, hx2])
      rw [hab] at hba
      exact absurd hba (lt_irrefl b)

private lemma endpoints_invList_perm {N : ℕ} (f : Equiv.Perm (Fin N))
    (hff : ∀ i, f (f i) = i ∧ f i ≠ i) :
    (arcEndpoints (invList f)).Perm (List.range N) := by
  have hnod := endpoints_invList_nodup f hff
  rw [List.perm_ext_iff_of_nodup hnod List.nodup_range]
  intro x
  rw [List.mem_range]
  constructor
  · intro hx
    rw [arcEndpoints_invList, List.mem_flatMap] at hx
    obtain ⟨j, hj, hxj⟩ := hx
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hxj
    rcases hxj with rfl | rfl
    · exact (f j).isLt
    · exact j.isLt
  · intro hx
    let i : Fin N := ⟨x, hx⟩
    have hne : f i ≠ i := (hff i).2
    have hneval : (f i).val ≠ i.val := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hneval with hlt | hgt
    · rw [arcEndpoints_invList, List.mem_flatMap]
      refine ⟨i, (mem_largeEndpoints f i).mpr hlt, ?_⟩
      simp [i]
    · let j : Fin N := f i
      have hjL : j ∈ largeEndpoints f := by
        rw [mem_largeEndpoints]
        have : f j = i := (hff i).1
        simp [j, this, hgt]
      rw [arcEndpoints_invList, List.mem_flatMap]
      refine ⟨j, hjL, ?_⟩
      have hfj : f j = i := (hff i).1
      simp [j, hfj, i]

private lemma invList_length {N : ℕ} (f : Equiv.Perm (Fin N))
    (hf : ∀ i, f (f i) = i ∧ f i ≠ i) :
    2 * (invList f).length = N := by
  have hp := endpoints_invList_perm f hf
  have hl := hp.length_eq
  rw [arcEndpoints_length, List.length_range] at hl
  simpa [two_mul] using hl


private def pairFactor (r s mu : R) (e g : ℕ × ℕ) : R :=
  if e.1 < g.1 then
    (if e.2 < g.1 then mu else if e.2 < g.2 then r else s)
  else
    (if g.2 < e.1 then mu else if g.2 < e.2 then r else s)

private lemma pairFactor_comm (r s mu : R) (e g : ℕ × ℕ) (h : e.1 ≠ g.1) :
    pairFactor r s mu e g = pairFactor r s mu g e := by
  unfold pairFactor
  by_cases h1 : e.1 < g.1
  · have h2 : ¬ g.1 < e.1 := by omega
    simp [h1, h2]
  · have h2 : g.1 < e.1 := by omega
    simp [h1, h2]

private lemma largeEndpoints_nodup {N : ℕ} (f : Equiv.Perm (Fin N)) :
    (largeEndpoints f).Nodup := by
  rw [List.nodup_iff_pairwise_ne]
  exact (largeEndpoints_pairwise f).imp (fun h hab => by
    subst hab
    exact lt_irrefl _ h)

private lemma invList_first_nodup {N : ℕ} (f : Equiv.Perm (Fin N)) :
    ((invList f).map Prod.fst).Nodup := by
  have h1 : ((largeEndpoints f).map f).Nodup :=
    (largeEndpoints_nodup f).map f.injective
  have h2 : (((largeEndpoints f).map f).map (fun i : Fin N => i.val)).Nodup :=
    h1.map (fun a b h => Fin.ext h)
  have he : (invList f).map Prod.fst =
      ((largeEndpoints f).map f).map (fun i : Fin N => i.val) := by
    simp [invList, List.map_map, Function.comp_def]
  rw [he]
  exact h2

private lemma invList_nodup {N : ℕ} (f : Equiv.Perm (Fin N)) :
    (invList f).Nodup := by
  exact List.Nodup.of_map Prod.fst (invList_first_nodup f)

private lemma pairFactor_spow (r s mu : R) (e g : ℕ × ℕ)
    (he : e.1 < e.2) (hg : g.1 < g.2) (hord : g.2 < e.2)
    (hne11 : e.1 ≠ g.1) (hne12 : e.1 ≠ g.2) (hne22 : e.2 ≠ g.2) :
    pairFactor r s mu e g =
      r ^ crossContribution e.1 g * s ^ nestContribution e.1 g *
        mu ^ alignContribution e.1 g := by
  unfold pairFactor crossContribution nestContribution alignContribution
  by_cases h1 : e.1 < g.1
  · have h2 : ¬ e.2 < g.1 := by omega
    have h3 : ¬ e.2 < g.2 := by omega
    have hc : ¬ (g.1 < e.1 ∧ e.1 < g.2) := by omega
    have hn : e.1 < g.1 := h1
    have ha : ¬ g.2 < e.1 := by omega
    simp [h1, h2, h3, hc, hn, ha]
  · have hg1e : g.1 < e.1 := by omega
    by_cases h2 : g.2 < e.1
    · have hc : ¬ (g.1 < e.1 ∧ e.1 < g.2) := by omega
      have hn : ¬ e.1 < g.1 := h1
      have ha : g.2 < e.1 := h2
      simp [h1, h2, hc, hn, ha]
    · have hex : e.1 < g.2 := by omega
      have hcc : g.1 < e.1 ∧ e.1 < g.2 := ⟨hg1e, hex⟩
      have hle : g.2 < e.2 := hord
      have hn : ¬ e.1 < g.1 := h1
      have ha : ¬ g.2 < e.1 := h2
      simp [h1, h2, hcc, hle, hn, ha]

private noncomputable def pairProduct (r s mu : R) : List (ℕ × ℕ) → R
  | [] => 1
  | e :: es => (es.map (fun g => pairFactor r s mu e g)).prod *
      pairProduct r s mu es

private lemma prod_pairFactor_eq (r s mu : R) (e : ℕ × ℕ) (es : List (ℕ × ℕ))
    (he : e.1 < e.2)
    (hord : ∀ g ∈ es, g.1 < g.2 ∧ g.2 < e.2)
    (hdist : ∀ g ∈ es, e.1 ≠ g.1 ∧ e.1 ≠ g.2 ∧ e.2 ≠ g.2) :
    (es.map (fun g => pairFactor r s mu e g)).prod =
      r ^ pointArcCount crossContribution e.1 es *
      s ^ pointArcCount nestContribution e.1 es *
      mu ^ pointArcCount alignContribution e.1 es := by
  induction es with
  | nil => simp [pointArcCount]
  | cons g gs ih =>
    have hg1 := hord g (by simp)
    have hgd := hdist g (by simp)
    have htail_ord : ∀ g' ∈ gs, g'.1 < g'.2 ∧ g'.2 < e.2 :=
      fun g' hg' => hord g' (by simp [hg'])
    have htail_dist : ∀ g' ∈ gs, e.1 ≠ g'.1 ∧ e.1 ≠ g'.2 ∧ e.2 ≠ g'.2 :=
      fun g' hg' => hdist g' (by simp [hg'])
    rw [List.map_cons, List.prod_cons, ih htail_ord htail_dist]
    simp only [pointArcCount, List.map_cons, List.sum_cons]
    rw [pairFactor_spow r s mu e g he hg1.1 hg1.2 hgd.1 hgd.2.1 hgd.2.2]
    simp only [pow_add]
    ring

private noncomputable def sourcePairWeight (r s mu : R) (L : List (ℕ × ℕ)) : R :=
  r ^ pairCount crossContribution L * s ^ pairCount nestContribution L *
    mu ^ pairCount alignContribution L

private lemma sourcePairWeight_pairProduct (r s mu : R) (L : List (ℕ × ℕ))
    (hord : List.Pairwise (fun a b : ℕ × ℕ => b.2 < a.2) L)
    (hnod : (arcEndpoints L).Nodup)
    (harcs : ∀ e ∈ L, e.1 < e.2) :
    sourcePairWeight r s mu L = pairProduct r s mu L := by
  induction L with
  | nil => simp [sourcePairWeight, pairCount, pairProduct]
  | cons e es ih =>
    have hpw := List.pairwise_cons.mp hord
    have htail_ord : List.Pairwise (fun a b : ℕ × ℕ => b.2 < a.2) es := hpw.2
    have he_ord : ∀ g ∈ es, g.2 < e.2 := fun g hg => hpw.1 g hg
    have he_arc : e.1 < e.2 := harcs e (by simp)
    have htail_arcs : ∀ g ∈ es, g.1 < g.2 := fun g hg => harcs g (by simp [hg])
    have hnod_e : (arcEndpoints (e :: es)).Nodup := hnod
    have hflat : arcEndpoints (e :: es) = [e.1, e.2] ++ arcEndpoints es := by
      simp [arcEndpoints]
    have hnod_all : ([e.1, e.2] ++ arcEndpoints es).Nodup := by
      rwa [← hflat]
    have hsplit := List.nodup_append.mp hnod_all
    have htail_nod : (arcEndpoints es).Nodup := hsplit.2.1
    have hdist : ∀ g ∈ es, e.1 ≠ g.1 ∧ e.1 ≠ g.2 ∧ e.2 ≠ g.2 := by
      intro g hg
      have hg1 : g.1 ∈ arcEndpoints es := by
        rw [arcEndpoints, List.mem_flatMap]
        exact ⟨g, hg, by simp⟩
      have hg2 : g.2 ∈ arcEndpoints es := by
        rw [arcEndpoints, List.mem_flatMap]
        exact ⟨g, hg, by simp⟩
      exact ⟨hsplit.2.2 e.1 (by simp) g.1 hg1,
        hsplit.2.2 e.1 (by simp) g.2 hg2,
        hsplit.2.2 e.2 (by simp) g.2 hg2⟩
    have hord_all : ∀ g ∈ es, g.1 < g.2 ∧ g.2 < e.2 :=
      fun g hg => ⟨htail_arcs g hg, he_ord g hg⟩
    have hprod := prod_pairFactor_eq r s mu e es he_arc hord_all hdist
    have ih' := ih htail_ord htail_nod htail_arcs
    unfold sourcePairWeight at ih' ⊢
    unfold pairProduct
    rw [hprod, ← ih']
    simp only [pairCount, pointArcCount]
    rw [pow_add, pow_add, pow_add]
    ring


private noncomputable def targetListWeight (r s mu : R) (L : List (ℕ × ℕ)) : R :=
  ∏ e ∈ L.toFinset, ∏ g ∈ L.toFinset.filter (fun g => e.1 < g.1),
    pairFactor r s mu e g

private lemma targetListWeight_cons (r s mu : R) (e : ℕ × ℕ) (es : List (ℕ × ℕ))
    (hfirst : ((e :: es).map Prod.fst).Nodup) :
    targetListWeight r s mu (e :: es) =
      (es.map (fun g => pairFactor r s mu e g)).prod *
        targetListWeight r s mu es := by
  let T := es.toFinset
  have hfirst' : (e.1 :: es.map Prod.fst).Nodup := by simpa using hfirst
  have hnd := List.nodup_cons.mp hfirst'
  have he_notin_map : e.1 ∉ es.map Prod.fst := hnd.1
  have htailfirst : (es.map Prod.fst).Nodup := hnd.2
  have hes : es.Nodup := List.Nodup.of_map Prod.fst htailfirst
  have he_notin_T : e ∉ T := by
    intro h
    rw [List.mem_toFinset] at h
    exact he_notin_map (List.mem_map.mpr ⟨e, h, rfl⟩)
  have hne_e : ∀ g ∈ T, g.1 ≠ e.1 := by
    intro g hg
    rw [List.mem_toFinset] at hg
    intro heq
    exact he_notin_map (List.mem_map.mpr ⟨g, hg, heq⟩)
  have hcons_to : (e :: es).toFinset = insert e T := List.toFinset_cons
  unfold targetListWeight
  rw [hcons_to, Finset.prod_insert he_notin_T]
  have hFe : (∏ g ∈ (insert e T).filter (fun g => e.1 < g.1),
      pairFactor r s mu e g) =
      ∏ g ∈ T.filter (fun g => e.1 < g.1), pairFactor r s mu e g := by
    have hf : (insert e T).filter (fun g : ℕ × ℕ => e.1 < g.1) =
        T.filter (fun g : ℕ × ℕ => e.1 < g.1) := by
      rw [Finset.filter_insert]
      simp
    rw [hf]
  have hFx : ∀ x ∈ T,
      (∏ g ∈ (insert e T).filter (fun g => x.1 < g.1),
        pairFactor r s mu x g) =
      (if x.1 < e.1 then pairFactor r s mu x e else 1) *
        (∏ g ∈ T.filter (fun g => x.1 < g.1), pairFactor r s mu x g) := by
    intro x hx
    by_cases hlt : x.1 < e.1
    · simp only [hlt, if_true]
      have hf : (insert e T).filter (fun g : ℕ × ℕ => x.1 < g.1) =
          insert e (T.filter (fun g : ℕ × ℕ => x.1 < g.1)) := by
        rw [Finset.filter_insert]
        simp [hlt]
      rw [hf, Finset.prod_insert]
      intro hmem
      exact he_notin_T (Finset.mem_of_mem_filter e hmem)
    · simp only [hlt, if_false, one_mul]
      have hf : (insert e T).filter (fun g : ℕ × ℕ => x.1 < g.1) =
          T.filter (fun g : ℕ × ℕ => x.1 < g.1) := by
        rw [Finset.filter_insert]
        simp [hlt]
      rw [hf]
  rw [hFe]
  have hprod_x : (∏ x ∈ T, ∏ g ∈ (insert e T).filter (fun g => x.1 < g.1),
      pairFactor r s mu x g) =
      (∏ x ∈ T, if x.1 < e.1 then pairFactor r s mu x e else 1) *
        (∏ x ∈ T, ∏ g ∈ T.filter (fun g => x.1 < g.1),
          pairFactor r s mu x g) := by
    calc
      (∏ x ∈ T, ∏ g ∈ (insert e T).filter (fun g => x.1 < g.1),
          pairFactor r s mu x g)
          = ∏ x ∈ T, ((if x.1 < e.1 then pairFactor r s mu x e else 1) *
              (∏ g ∈ T.filter (fun g => x.1 < g.1),
                pairFactor r s mu x g)) := by
            apply Finset.prod_congr rfl
            intro x hx
            exact hFx x hx
      _ = (∏ x ∈ T, if x.1 < e.1 then pairFactor r s mu x e else 1) *
            (∏ x ∈ T, ∏ g ∈ T.filter (fun g => x.1 < g.1),
              pairFactor r s mu x g) := by
            rw [Finset.prod_mul_distrib]
  rw [hprod_x]
  have hRest : (∏ x ∈ T, ∏ g ∈ T.filter (fun g => x.1 < g.1),
      pairFactor r s mu x g) = targetListWeight r s mu es := by
    unfold targetListWeight
    rfl
  rw [hRest]
  have hB : (∏ x ∈ T, if x.1 < e.1 then pairFactor r s mu x e else 1) =
      ∏ x ∈ T.filter (fun x => x.1 < e.1), pairFactor r s mu e x := by
    rw [← Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro x hx
    have hxT : x ∈ T := (Finset.mem_filter.mp hx).1
    exact (pairFactor_comm r s mu x e (hne_e x hxT))
  rw [hB]
  let U1 := T.filter (fun g : ℕ × ℕ => e.1 < g.1)
  let U2 := T.filter (fun g : ℕ × ℕ => g.1 < e.1)
  have hU : U1 ∪ U2 = T := by
    ext g
    simp only [U1, U2, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hg, _⟩ | ⟨hg, _⟩) <;> exact hg
    · intro hg
      have hne := hne_e g hg
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inr ⟨hg, hlt⟩
      · exact Or.inl ⟨hg, hgt⟩
  have hdis : Disjoint U1 U2 := by
    rw [Finset.disjoint_left]
    intro g hg1 hg2
    have h1 := (Finset.mem_filter.mp hg1).2
    have h2 := (Finset.mem_filter.mp hg2).2
    omega
  have hprodU : (∏ g ∈ T.filter (fun g => e.1 < g.1), pairFactor r s mu e g) *
      (∏ g ∈ T.filter (fun g => g.1 < e.1), pairFactor r s mu e g) =
      ∏ g ∈ T, pairFactor r s mu e g := by
    rw [← Finset.prod_union hdis, hU]
  have hList : (∏ g ∈ T, pairFactor r s mu e g) =
      (es.map (fun g => pairFactor r s mu e g)).prod := by
    rw [List.prod_toFinset (fun g => pairFactor r s mu e g) hes]
  rw [← mul_assoc, hprodU, hList]

private lemma targetListWeight_eq_prod (r s mu : R) (L : List (ℕ × ℕ)) :
    targetListWeight r s mu L =
      ∏ p ∈ ((L.toFinset.product L.toFinset).filter (fun p : (ℕ × ℕ) × (ℕ × ℕ) =>
          p.1.1 < p.2.1)), pairFactor r s mu p.1 p.2 := by
  unfold targetListWeight
  calc
    (∏ e ∈ L.toFinset, ∏ g ∈ L.toFinset.filter (fun g => e.1 < g.1),
        pairFactor r s mu e g)
        = ∏ e ∈ L.toFinset, ∏ g ∈ L.toFinset,
            (if e.1 < g.1 then pairFactor r s mu e g else 1) := by
          apply Finset.prod_congr rfl
          intro e he
          rw [Finset.prod_filter]
    _ = ∏ p ∈ L.toFinset.product L.toFinset,
          (if p.1.1 < p.2.1 then pairFactor r s mu p.1 p.2 else 1) := by
          rw [Finset.product_eq_sprod, Finset.prod_product]
    _ = ∏ p ∈ (L.toFinset.product L.toFinset).filter (fun p : (ℕ × ℕ) × (ℕ × ℕ) =>
          p.1.1 < p.2.1), pairFactor r s mu p.1 p.2 := by
          rw [Finset.product_eq_sprod, Finset.prod_filter]

private lemma pairProduct_eq_targetListWeight (r s mu : R) (L : List (ℕ × ℕ))
    (hfirst : (L.map Prod.fst).Nodup) :
    pairProduct r s mu L = targetListWeight r s mu L := by
  induction L with
  | nil => simp [pairProduct, targetListWeight]
  | cons e es ih =>
    have htail : (es.map Prod.fst).Nodup := by
      have h' : (e.1 :: es.map Prod.fst).Nodup := by simpa using hfirst
      exact (List.nodup_cons.mp h').2
    rw [pairProduct, targetListWeight_cons r s mu e es hfirst, ih htail]

private lemma weight_eq_targetListWeight {N : ℕ} (r s mu : R) (f : Equiv.Perm (Fin N))
    (hff : ∀ i, f (f i) = i ∧ f i ≠ i) :
    Prove2MeGilmoreWeightedMatchings.weight r s mu f = targetListWeight r s mu (invList f) := by
  let L := invList f
  let mapArc : Fin N → ℕ × ℕ := fun a => (a.val, (f a).val)
  have hmem : ∀ a : Fin N, a.val < (f a).val → mapArc a ∈ L.toFinset := by
    intro a ha
    rw [List.mem_toFinset]
    change mapArc a ∈ invList f
    rw [mem_invList]
    refine ⟨f a, ?_, ?_⟩
    · have hfa : f (f a) = a := (hff a).1
      change (f (f a)).val < (f a).val
      rw [hfa]
      exact ha
    · ext <;> simp [mapArc, (hff a).1]
  unfold Prove2MeGilmoreWeightedMatchings.weight
  rw [targetListWeight_eq_prod]
  refine Finset.prod_bij
    (fun ac hac => (mapArc ac.1, mapArc ac.2)) ?_ ?_ ?_ ?_
  · intro ac hac
    have hc : ac.1 < f ac.1 ∧ ac.2 < f ac.2 ∧ ac.1 < ac.2 := by
      simpa [Prove2MeGilmoreWeightedMatchings.arcs] using hac
    simp only [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product]
    refine ⟨⟨hmem ac.1 (by simpa using hc.1), hmem ac.2 (by simpa using hc.2.1)⟩, ?_⟩
    simpa [mapArc] using hc.2.2
  · intro a ha b hb heq
    have hfirst : mapArc a.1 = mapArc b.1 := congrArg Prod.fst heq
    have hsecond : mapArc a.2 = mapArc b.2 := congrArg Prod.snd heq
    apply Prod.ext
    · apply Fin.ext
      exact congrArg Prod.fst hfirst
    · apply Fin.ext
      exact congrArg Prod.fst hsecond
  · rintro ⟨e, g⟩ hp
    rw [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product] at hp
    obtain ⟨⟨he, hg⟩, hlt⟩ := hp
    rw [List.mem_toFinset] at he hg
    obtain ⟨je, hje, hee⟩ := (mem_invList f e).mp he
    obtain ⟨jg, hjg, hgg⟩ := (mem_invList f g).mp hg
    have he1lt : e.1 < N := by rw [hee]; exact (f je).isLt
    have hg1lt : g.1 < N := by rw [hgg]; exact (f jg).isLt
    let a : Fin N := ⟨e.1, he1lt⟩
    let b : Fin N := ⟨g.1, hg1lt⟩
    have ha_eq : f a = je := by
      apply Fin.ext
      have h1 : a = f je := by
        apply Fin.ext
        simp [a, hee]
      rw [h1]
      exact congrArg Fin.val (hff je).1
    have hb_eq : f b = jg := by
      apply Fin.ext
      have h1 : b = f jg := by
        apply Fin.ext
        simp [b, hgg]
      rw [h1]
      exact congrArg Fin.val (hff jg).1
    have h1 : e.1 < (f a).val := by
      rw [ha_eq]
      simpa [hee] using hje
    have h2 : g.1 < (f b).val := by
      rw [hb_eq]
      simpa [hgg] using hjg
    have h3 : a < b := by
      simpa [a, b] using hlt
    have hac : (a, b) ∈ Prove2MeGilmoreWeightedMatchings.arcs f := by
      simp only [arcs, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, ?_, h3⟩
      · exact Fin.lt_iff_val_lt_val.mpr h1
      · exact Fin.lt_iff_val_lt_val.mpr h2
    refine ⟨(a, b), hac, ?_⟩
    apply Prod.ext
    · apply Prod.ext
      · simp [mapArc, a]
      · show (f a).val = e.2
        rw [ha_eq]
        simp [hee]
    · apply Prod.ext
      · simp [mapArc, b]
      · show (f b).val = g.2
        rw [hb_eq]
        simp [hgg]
  · intro ac hac
    have hc : ac.1 < f ac.1 ∧ ac.2 < f ac.2 ∧ ac.1 < ac.2 := by
      simpa [Prove2MeGilmoreWeightedMatchings.arcs] using hac
    have hlt : ac.1.val < ac.2.val := by simpa using hc.2.2
    simp [mapArc, pairFactor, hlt]

private lemma endpoint_lt_of_mem {N : ℕ} (L : List (ℕ × ℕ))
    (hpart : (arcEndpoints L).Perm (List.range N)) {e : ℕ × ℕ} (he : e ∈ L) :
    e.1 < N ∧ e.2 < N := by
  have hmem : ∀ x ∈ [e.1, e.2], x < N := by
    intro x hx
    have hxarc : x ∈ arcEndpoints L := by
      rw [arcEndpoints, List.mem_flatMap]
      exact ⟨e, he, hx⟩
    exact List.mem_range.mp ((hpart.mem_iff).mp hxarc)
  exact ⟨hmem e.1 (by simp), hmem e.2 (by simp)⟩

private lemma matching_endpoint_disjoint {N : ℕ} (L : List (ℕ × ℕ))
    (hpart : (arcEndpoints L).Perm (List.range N))
    {e f : ℕ × ℕ} (he : e ∈ L) (hf : f ∈ L) (hne : e ≠ f) :
    List.Disjoint [e.1, e.2] [f.1, f.2] := by
  have hnod : (arcEndpoints L).Nodup :=
    (hpart.nodup_iff).mpr List.nodup_range
  have hflat : (L.flatMap (fun e => [e.1, e.2])).Nodup := by
    simpa [arcEndpoints] using hnod
  have hpw := (List.nodup_flatMap.mp hflat).2
  rw [List.pairwise_iff_getElem] at hpw
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hf
  have hij : i ≠ j := by
    intro h
    rcases h with rfl
    exact hne rfl
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact hpw i j hi hj hlt
  · exact (hpw j i hj hi hlt).symm

private lemma endpoint_exists_unique {N : ℕ} (L : List (ℕ × ℕ))
    (hpart : (arcEndpoints L).Perm (List.range N)) (x : Fin N) :
    ∃! e : ℕ × ℕ, e ∈ L ∧ (x.val = e.1 ∨ x.val = e.2) := by
  have hxmem : x.val ∈ arcEndpoints L := by
    apply (hpart.mem_iff).mpr
    exact List.mem_range.mpr x.isLt
  rw [arcEndpoints, List.mem_flatMap] at hxmem
  obtain ⟨e, he, hxe⟩ := hxmem
  have hxval : x.val = e.1 ∨ x.val = e.2 := by
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hxe
    exact hxe
  refine ⟨e, ⟨he, hxval⟩, ?_⟩
  rintro f ⟨hf, hxf⟩
  by_contra hne
  have hdis := matching_endpoint_disjoint L hpart he hf (Ne.symm hne)
  have hxe' : x.val ∈ [e.1, e.2] := by
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
    exact hxval
  have hxf' : x.val ∈ [f.1, f.2] := by
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
    exact hxf
  exact (List.disjoint_left.mp hdis hxe') hxf'

private noncomputable def uniqueArc {N : ℕ} (L : List (ℕ × ℕ))
    (hpart : (arcEndpoints L).Perm (List.range N)) (x : Fin N) : ℕ × ℕ :=
  Classical.choose (endpoint_exists_unique L hpart x)

private lemma uniqueArc_spec {N : ℕ} (L : List (ℕ × ℕ))
    (hpart : (arcEndpoints L).Perm (List.range N)) (x : Fin N) :
    uniqueArc L hpart x ∈ L ∧
      (x.val = (uniqueArc L hpart x).1 ∨ x.val = (uniqueArc L hpart x).2) :=
  (Classical.choose_spec (endpoint_exists_unique L hpart x)).1

private lemma uniqueArc_eq {N : ℕ} (L : List (ℕ × ℕ))
    (hpart : (arcEndpoints L).Perm (List.range N)) (x : Fin N)
    {f : ℕ × ℕ} (hf : f ∈ L) (hxf : x.val = f.1 ∨ x.val = f.2) :
    uniqueArc L hpart x = f :=
  ((Classical.choose_spec (endpoint_exists_unique L hpart x)).2 f ⟨hf, hxf⟩).symm

private noncomputable def partnerOf {N : ℕ} (L : List (ℕ × ℕ))
    (hpart : (arcEndpoints L).Perm (List.range N))
    (harcs : ∀ e ∈ L, e.1 < e.2) (x : Fin N) : Fin N :=
  if h : x.val = (uniqueArc L hpart x).1 then
    ⟨(uniqueArc L hpart x).2,
      (endpoint_lt_of_mem L hpart (uniqueArc_spec L hpart x).1).2⟩
  else
    ⟨(uniqueArc L hpart x).1,
      (endpoint_lt_of_mem L hpart (uniqueArc_spec L hpart x).1).1⟩

private lemma partnerOf_eq_left {N : ℕ} (L : List (ℕ × ℕ))
    (hpart : (arcEndpoints L).Perm (List.range N))
    (harcs : ∀ e ∈ L, e.1 < e.2) (x : Fin N)
    (h : x.val = (uniqueArc L hpart x).1) :
    (partnerOf L hpart harcs x).val = (uniqueArc L hpart x).2 := by
  unfold partnerOf
  simp [h]

private lemma partnerOf_eq_right {N : ℕ} (L : List (ℕ × ℕ))
    (hpart : (arcEndpoints L).Perm (List.range N))
    (harcs : ∀ e ∈ L, e.1 < e.2) (x : Fin N)
    (h : x.val = (uniqueArc L hpart x).2) :
    (partnerOf L hpart harcs x).val = (uniqueArc L hpart x).1 := by
  have he := uniqueArc_spec L hpart x
  have hord := harcs _ he.1
  have hne : x.val ≠ (uniqueArc L hpart x).1 := by omega
  unfold partnerOf
  simp [hne]

private lemma partnerOf_swap {N : ℕ} (L : List (ℕ × ℕ))
    (hpart : (arcEndpoints L).Perm (List.range N))
    (harcs : ∀ e ∈ L, e.1 < e.2) (x : Fin N) :
    partnerOf L hpart harcs (partnerOf L hpart harcs x) = x := by
  have he := uniqueArc_spec L hpart x
  have hord := harcs _ he.1
  rcases he.2 with hxleft | hxright
  · let y := partnerOf L hpart harcs x
    have hyval : y.val = (uniqueArc L hpart x).2 :=
      partnerOf_eq_left L hpart harcs x hxleft
    have huniq : uniqueArc L hpart y = uniqueArc L hpart x := by
      apply uniqueArc_eq L hpart y he.1
      exact Or.inr hyval
    have hyright : y.val = (uniqueArc L hpart y).2 := by
      rw [huniq]; exact hyval
    have hy := partnerOf_eq_right L hpart harcs y hyright
    rw [huniq] at hy
    apply Fin.ext
    change (partnerOf L hpart harcs y).val = x.val
    rw [hy, hxleft]
  · let y := partnerOf L hpart harcs x
    have hyval : y.val = (uniqueArc L hpart x).1 :=
      partnerOf_eq_right L hpart harcs x hxright
    have huniq : uniqueArc L hpart y = uniqueArc L hpart x := by
      apply uniqueArc_eq L hpart y he.1
      exact Or.inl hyval
    have hyleft : y.val = (uniqueArc L hpart y).1 := by
      rw [huniq]; exact hyval
    have hy := partnerOf_eq_left L hpart harcs y hyleft
    rw [huniq] at hy
    apply Fin.ext
    change (partnerOf L hpart harcs y).val = x.val
    rw [hy, hxright]

private lemma partnerOf_ne {N : ℕ} (L : List (ℕ × ℕ))
    (hpart : (arcEndpoints L).Perm (List.range N))
    (harcs : ∀ e ∈ L, e.1 < e.2) (x : Fin N) :
    partnerOf L hpart harcs x ≠ x := by
  have he := uniqueArc_spec L hpart x
  have hord := harcs _ he.1
  intro hpeq
  have hvals := congrArg Fin.val hpeq
  rcases he.2 with hxleft | hxright
  · have hy := partnerOf_eq_left L hpart harcs x hxleft
    omega
  · have hy := partnerOf_eq_right L hpart harcs x hxright
    omega

private noncomputable def permOfMatching {N : ℕ} (L : List (ℕ × ℕ))
    (hpart : (arcEndpoints L).Perm (List.range N))
    (harcs : ∀ e ∈ L, e.1 < e.2) : Equiv.Perm (Fin N) where
  toFun := partnerOf L hpart harcs
  invFun := partnerOf L hpart harcs
  left_inv := partnerOf_swap L hpart harcs
  right_inv := partnerOf_swap L hpart harcs

private lemma permOfMatching_involutive {N : ℕ} (L : List (ℕ × ℕ))
    (hpart : (arcEndpoints L).Perm (List.range N))
    (harcs : ∀ e ∈ L, e.1 < e.2) :
    ∀ i, permOfMatching L hpart harcs (permOfMatching L hpart harcs i) = i ∧
      permOfMatching L hpart harcs i ≠ i := by
  intro i
  exact ⟨partnerOf_swap L hpart harcs i, partnerOf_ne L hpart harcs i⟩

private lemma matchingL_nodup {N : ℕ} (L : List (ℕ × ℕ))
    (hpart : (arcEndpoints L).Perm (List.range N)) : L.Nodup := by
  have hnod : (arcEndpoints L).Nodup :=
    (hpart.nodup_iff).mpr List.nodup_range
  have hflat : (L.flatMap (fun e => [e.1, e.2])).Nodup := by
    simpa [arcEndpoints] using hnod
  have hpw := (List.nodup_flatMap.mp hflat).2
  apply List.nodup_iff_pairwise_ne.mpr
  refine hpw.imp ?_
  intro x y hdis hxy
  subst hxy
  have hdis' : List.Disjoint [x.1, x.2] [x.1, x.2] := hdis
  have hmem : x.1 ∈ [x.1, x.2] := by simp
  exact (List.disjoint_left.mp hdis' hmem) hmem

private lemma invList_permOfMatching {N : ℕ} (L : List (ℕ × ℕ))
    (hpart : (arcEndpoints L).Perm (List.range N))
    (harcs : ∀ e ∈ L, e.1 < e.2)
    (hpair : List.Pairwise (fun a b : ℕ × ℕ => b.2 < a.2) L) :
    invList (permOfMatching L hpart harcs) = L := by
  let f := permOfMatching L hpart harcs
  have hf_eq : ∀ x, f x = partnerOf L hpart harcs x := fun x => rfl
  have hperm : (invList f).Perm L := by
    have hLnod := matchingL_nodup L hpart
    rw [List.perm_ext_iff_of_nodup (invList_nodup f) hLnod]
    intro e
    constructor
    · intro he
      rw [mem_invList] at he
      obtain ⟨j, hj, rfl⟩ := he
      have hej := uniqueArc_spec L hpart j
      have hord := harcs _ hej.1
      have hfj := hf_eq j
      rcases hej.2 with hjleft | hjright
      · have hval : (f j).val = (uniqueArc L hpart j).2 := by
          rw [hfj]
          exact partnerOf_eq_left L hpart harcs j hjleft
        exfalso
        omega
      · have hval : (f j).val = (uniqueArc L hpart j).1 := by
          rw [hfj]
          exact partnerOf_eq_right L hpart harcs j hjright
        have huniq : uniqueArc L hpart j = ((f j).val, j.val) := by
          apply Prod.ext
          · rw [hval, hjright]
          · rw [hjright]
        rw [← huniq]
        exact hej.1
    · intro he
      have hlt := endpoint_lt_of_mem L hpart he
      have hord := harcs e he
      let b : Fin N := ⟨e.2, hlt.2⟩
      have hb_uniq : uniqueArc L hpart b = e := by
        apply uniqueArc_eq L hpart b he
        exact Or.inr rfl
      have hb_val : b.val = (uniqueArc L hpart b).2 := by
        rw [hb_uniq]
      have hfb_val : (f b).val = e.1 := by
        rw [hf_eq b]
        have h := partnerOf_eq_right L hpart harcs b hb_val
        rw [hb_uniq] at h
        exact h
      rw [mem_invList]
      refine ⟨b, ?_, ?_⟩
      · change (f b).val < b.val
        rw [hfb_val]
        exact hord
      · apply Prod.ext
        · exact hfb_val.symm
        · rfl
  apply List.Perm.eq_of_pairwise (le := fun a b : ℕ × ℕ => b.2 < a.2)
  · intro a b _ _ hab hba
    omega
  · exact invList_pairwise f
  · exact hpair
  · exact hperm
private lemma matchingWeight_one (r s mu : R) (u : ℕ) (L : List (ℕ × ℕ)) :
    GilmoreCrossingNesting.matchingWeight r s mu 1 u L = sourcePairWeight r s mu L := by
  unfold GilmoreCrossingNesting.matchingWeight sourcePairWeight
  simp

private lemma invList_mem_matchingFinset {u : ℕ} (f : Equiv.Perm (Fin (2*u)))
    (hff : ∀ i, f (f i) = i ∧ f i ≠ i) :
    invList f ∈ matchingFinset u := by
  rw [mem_matchingFinset]
  exact ⟨endpoints_invList_perm f hff, invList_ordered f, invList_pairwise f⟩

private lemma invList_injective_aux {N : ℕ} (f g : Equiv.Perm (Fin N))
    (hf : ∀ i, f (f i) = i ∧ f i ≠ i)
    (hg : ∀ i, g (g i) = i ∧ g i ≠ i)
    (heq : invList f = invList g) : f = g := by
  apply Equiv.ext
  intro i
  have hfi_ne : f i ≠ i := (hf i).2
  have hvalne : (f i).val ≠ i.val := fun h => hfi_ne (Fin.ext h)
  rcases lt_or_gt_of_ne hvalne with hlt | hgt
  · have hmem : ((f i).val, i.val) ∈ invList f := by
      rw [mem_invList]
      refine ⟨i, hlt, ?_⟩
      rfl
    rw [heq] at hmem
    obtain ⟨k, hk, hk_eq⟩ := (mem_invList g _).mp hmem
    have hkval : k.val = i.val := by
      have := congrArg Prod.snd hk_eq
      simpa using this.symm
    have hfirst : (g k).val = (f i).val := by
      have := congrArg Prod.fst hk_eq
      simpa using this.symm
    have hki : k = i := Fin.ext hkval
    subst hki
    exact (Fin.ext hfirst).symm
  · let j : Fin N := f i
    have hfj : f j = i := (hf i).1
    have hmem : (i.val, j.val) ∈ invList f := by
      rw [mem_invList]
      refine ⟨j, ?_, ?_⟩
      · change (f j).val < j.val
        rw [hfj]
        exact hgt
      · apply Prod.ext
        · change i.val = (f j).val
          rw [hfj]
        · rfl
    rw [heq] at hmem
    obtain ⟨k, hk, hk_eq⟩ := (mem_invList g _).mp hmem
    have hkval : k.val = j.val := by
      have := congrArg Prod.snd hk_eq
      simpa using this.symm
    have hfirst : (g k).val = i.val := by
      have := congrArg Prod.fst hk_eq
      simpa using this.symm
    have hkj : k = j := Fin.ext hkval
    subst hkj
    have hgj : g j = i := Fin.ext hfirst
    have hggj : g (g j) = j := (hg j).1
    rw [hgj] at hggj
    exact hggj.symm

private lemma weight_eq_sourceMatchingWeight {u : ℕ} (r s mu : R)
    (f : Equiv.Perm (Fin (2*u)))
    (hff : ∀ i, f (f i) = i ∧ f i ≠ i) :
    Prove2MeGilmoreWeightedMatchings.weight r s mu f =
      GilmoreCrossingNesting.matchingWeight r s mu 1 u (invList f) := by
  calc
    Prove2MeGilmoreWeightedMatchings.weight r s mu f
        = targetListWeight r s mu (invList f) :=
          weight_eq_targetListWeight r s mu f hff
    _ = pairProduct r s mu (invList f) :=
          (pairProduct_eq_targetListWeight r s mu (invList f)
            (invList_first_nodup f)).symm
    _ = sourcePairWeight r s mu (invList f) :=
          (sourcePairWeight_pairProduct r s mu (invList f)
            (invList_pairwise f) (endpoints_invList_nodup f hff)
            (invList_ordered f)).symm
    _ = GilmoreCrossingNesting.matchingWeight r s mu 1 u (invList f) :=
          (matchingWeight_one r s mu u (invList f)).symm

private lemma sum_weight_eq_matchingFinset (u : ℕ) (r s mu : R) :
    (∑ f ∈ Finset.univ.filter (fun f : Equiv.Perm (Fin (2*u)) =>
        ∀ i, f (f i) = i ∧ f i ≠ i),
      Prove2MeGilmoreWeightedMatchings.weight r s mu f) =
    ∑ L ∈ matchingFinset u,
      GilmoreCrossingNesting.matchingWeight r s mu 1 u L := by
  refine Finset.sum_bij (fun f hf => invList f) ?_ ?_ ?_ ?_
  · intro f hf
    have hff := (Finset.mem_filter.mp hf).2
    exact invList_mem_matchingFinset f hff
  · intro f1 hf1 f2 hf2 heq
    have hff1 := (Finset.mem_filter.mp hf1).2
    have hff2 := (Finset.mem_filter.mp hf2).2
    exact invList_injective_aux f1 f2 hff1 hff2 heq
  · intro L hL
    have hLmem := (mem_matchingFinset (u := u) (arcs := L)).mp hL
    obtain ⟨hpart, harcs, hpair⟩ := hLmem
    let f := permOfMatching L hpart harcs
    have hff : ∀ i, f (f i) = i ∧ f i ≠ i := permOfMatching_involutive L hpart harcs
    refine ⟨f, ?_, ?_⟩
    · rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ f, hff⟩
    · exact invList_permOfMatching L hpart harcs hpair
  · intro f hf
    have hff := (Finset.mem_filter.mp hf).2
    exact weight_eq_sourceMatchingWeight r s mu f hff

theorem weighted_first_column_proof (R : Type) [CommSemiring R] (n : ℕ) (hn : 2 ≤ n)
    (r s mu : R) :
    firstColumn n hn r s mu = matchingWeight (2*(n-1)) r s mu := by
  have hFC := firstColumn_eq_matrixEntry (R := R) n hn r s mu
  have hG := GilmoreCrossingNesting.gilmore_conjecture r s mu 1 n (by omega)
  have hS := sum_weight_eq_matchingFinset (n-1) r s mu
  unfold matchingWeight
  rw [hFC, hG]
  exact hS.symm

end Prove2MeGilmoreWeightedMatchings

theorem solution (R : Type) [CommSemiring R] (n : ℕ) (hn : 2 ≤ n) (r s mu : R) :
    Prove2MeGilmoreWeightedMatchings.firstColumn n hn r s mu =
      Prove2MeGilmoreWeightedMatchings.matchingWeight (2*(n-1)) r s mu :=
  Prove2MeGilmoreWeightedMatchings.weighted_first_column_proof R n hn r s mu
