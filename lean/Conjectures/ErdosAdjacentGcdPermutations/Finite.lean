import Conjectures.ErdosAdjacentGcdPermutations.ListIneq
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Data.Set.Finite.List

/-!
# The finite minimization of Appendix B.1

Partitions of a finite set of positive integers into ordered blocks are lists of lists.  They are
compared with the successor description of blocks used in the constructions.
-/

namespace ErdosAdjacentGcdPermutations

open Finset

/-- `ℬ` is a partition of `S` into nonempty ordered blocks (the order of the blocks themselves is
irrelevant). -/
structure IsPartition (S : Finset ℕ) (ℬ : List (List ℕ)) : Prop where
  ne : ∀ B ∈ ℬ, B ≠ []
  nodup : ℬ.flatten.Nodup
  mem : ∀ n, n ∈ ℬ.flatten ↔ n ∈ S

/-- The cost `∑ (|B| + 1) / d(B)`. -/
noncomputable def cost (ℬ : List (List ℕ)) : ℝ :=
  (ℬ.map fun B => ((B.length : ℝ) + 1) / (blockGcd B : ℝ)).sum

/-- The least cost of a partition of `S`. -/
noncomputable def minCost (S : Finset ℕ) : ℝ := sInf {x | ∃ ℬ, IsPartition S ℬ ∧ cost ℬ = x}

lemma cost_nonneg (ℬ : List (List ℕ)) : 0 ≤ cost ℬ := by
  refine List.sum_nonneg fun x hx => ?_
  obtain ⟨B, -, rfl⟩ := List.mem_map.1 hx
  positivity

lemma singletons_partition (S : Finset ℕ) : IsPartition S (S.toList.map fun s => [s]) := by
  have h : (S.toList.map fun s => [s]).flatten = S.toList := by
    induction S.toList with
    | nil => rfl
    | cons a l ih => simpa using ih
  refine ⟨fun B hB => ?_, by rw [h]; exact S.nodup_toList, fun n => by rw [h, Finset.mem_toList]⟩
  obtain ⟨s, -, rfl⟩ := List.mem_map.1 hB
  simp

lemma minCost_le {S : Finset ℕ} {ℬ : List (List ℕ)} (h : IsPartition S ℬ) : minCost S ≤ cost ℬ :=
  csInf_le ⟨0, by rintro _ ⟨ℬ, -, rfl⟩; exact cost_nonneg ℬ⟩ ⟨ℬ, h, rfl⟩

lemma length_le_flatten : ∀ (ℬ : List (List ℕ)), (∀ B ∈ ℬ, B ≠ []) → ℬ.length ≤ ℬ.flatten.length
  | [], _ => le_rfl
  | B :: ℬ, h => by
    have h1 := length_le_flatten ℬ fun B hB => h B (List.mem_cons_of_mem _ hB)
    have h2 := List.length_pos_iff.2 (h B List.mem_cons_self)
    simp only [List.length_cons, List.flatten_cons, List.length_append]
    omega

/-- The minimum in the definition of `minCost` is attained. -/
theorem exists_minCost (S : Finset ℕ) : ∃ ℬ, IsPartition S ℬ ∧ cost ℬ = minCost S := by
  have hfin : {ℬ | IsPartition S ℬ}.Finite := by
    have h1 : {B : List ℕ | (∀ n ∈ B, n ∈ (S : Set ℕ)) ∧ B.length ≤ #S}.Finite := by
      have := List.finite_length_le (S : Set ℕ) #S
      refine (this.image (List.map Subtype.val)).subset ?_
      rintro B ⟨h1, h2⟩
      exact ⟨B.attach.map fun x => ⟨x.1, h1 x.1 x.2⟩, by simpa using h2, by simp [Function.comp_def]⟩
    set T := {B : List ℕ | (∀ n ∈ B, n ∈ (S : Set ℕ)) ∧ B.length ≤ #S}
    have := h1.to_subtype
    have h2 := List.finite_length_le T #S
    refine (h2.image (List.map Subtype.val)).subset ?_
    intro ℬ hℬ
    have hlen : ℬ.flatten.length ≤ #S := by
      rw [← List.toFinset_card_of_nodup hℬ.nodup]
      exact card_le_card fun n hn => (hℬ.mem n).1 (List.mem_toFinset.1 hn)
    have h3 : ∀ B ∈ ℬ, B ∈ T := by
      intro B hB
      refine ⟨fun n hn => (hℬ.mem n).1 (List.mem_flatten.2 ⟨B, hB, hn⟩), ?_⟩
      exact ((List.sublist_flatten_of_mem hB).length_le).trans hlen
    refine ⟨ℬ.attach.map fun x => ⟨x.1, h3 x.1 x.2⟩, ?_, by simp [Function.comp_def]⟩
    simpa using (length_le_flatten ℬ hℬ.ne).trans hlen
  have hne : {x | ∃ ℬ, IsPartition S ℬ ∧ cost ℬ = x}.Nonempty :=
    ⟨_, _, singletons_partition S, rfl⟩
  exact Set.Nonempty.csInf_mem hne (hfin.image cost)

/-- Weight of an entry with successor `m`. -/
def wn (m : ℕ) : ℕ := if m = 0 then 2 else 1

/-! ### From successors to lists -/

/-- Successor data on a finite set give a partition into chains. -/
lemma exists_chains (nx rk : ℕ → ℕ) : ∀ (k : ℕ) (S : Finset ℕ), #S = k → 0 ∉ S →
    (∀ s ∈ S, nx s ≠ 0 → nx s ∈ S ∧ rk (nx s) = rk s + 1) →
    (∀ s ∈ S, ∀ t ∈ S, nx s ≠ 0 → nx s = nx t → s = t) →
    ∃ ℬ, IsPartition S ℬ ∧ ∀ B ∈ ℬ, B.IsChain (fun a b => nx a = b) ∧
      ∀ s, B.getLast? = some s → nx s = 0
  | 0, S, hk, _, _, _ => by
    rw [Finset.card_eq_zero] at hk
    subst hk
    exact ⟨[], ⟨by simp, by simp, by simp⟩, by simp⟩
  | k + 1, S, hk, h0, h1, h2 => by
    obtain ⟨x, hx, hmin⟩ := S.exists_min_image rk (Finset.card_pos.1 (by omega))
    have hpred : ∀ s ∈ S, nx s ≠ x := by
      intro s hs he
      have hx0 : x ≠ 0 := fun h => h0 (h ▸ hx)
      have := (h1 s hs (by omega)).2
      have h3 := hmin s hs
      rw [he] at this
      omega
    have hsub : ∀ s ∈ S.erase x, s ∈ S := fun s hs => (Finset.mem_erase.1 hs).2
    obtain ⟨ℬ, hℬ, hB⟩ := exists_chains nx rk k (S.erase x)
      (by rw [Finset.card_erase_of_mem hx]; omega) (fun h => h0 (hsub 0 h))
      (fun s hs hn => ⟨Finset.mem_erase.2 ⟨hpred s (hsub s hs), (h1 s (hsub s hs) hn).1⟩,
        (h1 s (hsub s hs) hn).2⟩)
      fun s hs t ht => h2 s (hsub s hs) t (hsub t ht)
    have hxB : x ∉ ℬ.flatten := fun h => (Finset.mem_erase.1 ((hℬ.mem x).1 h)).1 rfl
    have hmem : ∀ n, n ∈ S ↔ n = x ∨ n ∈ ℬ.flatten := by
      intro n
      rw [hℬ.mem, Finset.mem_erase]
      constructor
      · intro h
        by_cases hn : n = x
        · exact Or.inl hn
        · exact Or.inr ⟨hn, h⟩
      · rintro (rfl | h)
        · exact hx
        · exact h.2
    by_cases hnx : nx x = 0
    · refine ⟨[x] :: ℬ, ⟨?_, ?_, ?_⟩, ?_⟩
      · intro B h
        rcases List.mem_cons.1 h with rfl | h
        · simp
        · exact hℬ.ne B h
      · rw [List.flatten_cons, List.singleton_append]
        exact List.nodup_cons.2 ⟨hxB, hℬ.nodup⟩
      · intro n
        rw [List.flatten_cons, List.singleton_append, List.mem_cons, hmem]
      · intro B h
        rcases List.mem_cons.1 h with rfl | h
        · exact ⟨List.isChain_singleton x, fun s hs => by
            rw [List.getLast?_singleton, Option.some_inj] at hs
            rw [← hs, hnx]⟩
        · exact hB B h
    · have hy : nx x ∈ ℬ.flatten :=
        (hℬ.mem _).2 (Finset.mem_erase.2 ⟨hpred x hx, (h1 x hx hnx).1⟩)
      obtain ⟨B, hBm, hyB⟩ := List.mem_flatten.1 hy
      obtain ⟨B1, B2, hB12⟩ := List.append_of_mem hyB
      have hB1 : B1 = [] := by
        rcases B1.eq_nil_or_concat with h | ⟨B0, z, h⟩
        · exact h
        · rw [List.concat_eq_append] at h
          subst h
          exfalso
          have h3 := (hB B hBm).1
          rw [hB12, List.append_assoc] at h3
          have h4 : nx z = nx x := (List.isChain_cons_cons.1 (List.isChain_append.1 h3).2.1).1
          have hz : z ∈ ℬ.flatten := List.mem_flatten.2 ⟨B, hBm, by rw [hB12]; simp⟩
          have h5 := h2 z ((hmem z).2 (Or.inr hz)) x hx (h4 ▸ hnx) h4
          exact hxB (h5 ▸ hz)
      subst hB1
      rw [List.nil_append] at hB12
      obtain ⟨X, Y, hXY⟩ := List.append_of_mem hBm
      have hperm : (X ++ (x :: B) :: Y).flatten.Perm (x :: ℬ.flatten) := by
        rw [hXY]
        simp only [List.flatten_append, List.flatten_cons, List.cons_append]
        exact List.perm_middle
      refine ⟨X ++ (x :: B) :: Y, ⟨?_, ?_, ?_⟩, ?_⟩
      · intro B' h
        rcases List.mem_append.1 h with h | h
        · exact hℬ.ne B' (hXY ▸ List.mem_append_left _ h)
        · rcases List.mem_cons.1 h with rfl | h
          · simp
          · exact hℬ.ne B' (hXY ▸ List.mem_append_right _ (List.mem_cons_of_mem _ h))
      · exact hperm.nodup_iff.2 (List.nodup_cons.2 ⟨hxB, hℬ.nodup⟩)
      · intro n
        rw [hperm.mem_iff, List.mem_cons, hmem]
      · intro B' h
        rcases List.mem_append.1 h with h | h
        · exact hB B' (hXY ▸ List.mem_append_left _ h)
        · rcases List.mem_cons.1 h with rfl | h
          · obtain ⟨c1, c2⟩ := hB B hBm
            rw [hB12] at c1 c2 ⊢
            exact ⟨List.isChain_cons_cons.2 ⟨rfl, c1⟩, fun s hs => c2 s (by
              rwa [List.getLast?_cons_cons] at hs)⟩
          · exact hB B' (hXY ▸ List.mem_append_right _ (List.mem_cons_of_mem _ h))

lemma chain_cost (nx : ℕ → ℕ) (ℓ : ℕ → ℝ) (S : Finset ℕ) (h0 : 0 ∉ S)
    (h1 : ∀ s ∈ S, nx s ≠ 0 → ℓ (nx s) = ℓ s ∧ ℓ s ≤ Nat.gcd s (nx s)) :
    ∀ (B : List ℕ) (x : ℕ), (∀ s ∈ x :: B, s ∈ S) → (x :: B).IsChain (fun a b => nx a = b) →
      (∀ s, (x :: B).getLast? = some s → nx s = 0) →
      ((x :: B).map fun s => (wn (nx s) : ℝ) / ℓ s).sum = (((x :: B).length : ℝ) + 1) / ℓ x ∧
        (∀ s ∈ x :: B, ℓ s = ℓ x) ∧ (x :: B).IsChain (fun a b => ℓ x ≤ Nat.gcd a b)
  | [], x, _, _, h3 => by
    have := h3 x rfl
    simp [wn, this]
    norm_num
  | y :: B, x, h2, h3, h4 => by
    obtain ⟨h5, h6⟩ := List.isChain_cons_cons.1 h3
    have hx := h2 x List.mem_cons_self
    have hy := h2 y (by simp)
    have hy0 : nx x ≠ 0 := fun h => h0 (by rw [← h, h5]; exact hy)
    obtain ⟨h7, h8⟩ := h1 x hx hy0
    rw [h5] at h7 h8
    obtain ⟨h9, h10, h11⟩ := chain_cost nx ℓ S h0 h1 B y (fun s hs => h2 s (by simp [hs])) h6
      fun s hs => h4 s (by rwa [List.getLast?_cons_cons])
    refine ⟨?_, ?_, ?_⟩
    · rw [List.map_cons, List.sum_cons, h9, h7, wn, ite_eq_right hy0, ← add_div,
        List.length_cons (a := x)]
      push_cast
      ring
    · intro s hs
      rcases List.mem_cons.1 hs with rfl | hs
      · rfl
      · rw [h10 s hs, h7]
    · rw [← h7]
      exact List.isChain_cons_cons.2 ⟨h7 ▸ h8, h11⟩

/-- Successor data with labels cost at least `minCost`. -/
lemma minCost_le_of_succ {S : Finset ℕ} {nx rk : ℕ → ℕ} {ℓ : ℕ → ℝ} (h0 : 0 ∉ S)
    (h1 : ∀ s ∈ S, nx s ≠ 0 → nx s ∈ S ∧ rk (nx s) = rk s + 1 ∧ ℓ (nx s) = ℓ s ∧
      ℓ s ≤ Nat.gcd s (nx s))
    (h2 : ∀ s ∈ S, ∀ t ∈ S, nx s ≠ 0 → nx s = nx t → s = t)
    (h3 : ∀ s ∈ S, 0 < ℓ s ∧ ℓ s ≤ s) :
    minCost S ≤ ∑ s ∈ S, (wn (nx s) : ℝ) / ℓ s := by
  obtain ⟨ℬ, hℬ, hB⟩ := exists_chains nx rk _ S rfl h0
    (fun s hs hn => ⟨(h1 s hs hn).1, (h1 s hs hn).2.1⟩) h2
  refine (minCost_le hℬ).trans ?_
  have e1 : ∑ s ∈ S, (wn (nx s) : ℝ) / ℓ s =
      (ℬ.map fun B => (B.map fun s => (wn (nx s) : ℝ) / ℓ s).sum).sum := by
    have : S = ℬ.flatten.toFinset := by
      ext n
      rw [List.mem_toFinset, hℬ.mem]
    rw [this, List.sum_toFinset _ hℬ.nodup]
    clear * -
    induction ℬ with
    | nil => rfl
    | cons B ℬ ih => rw [List.flatten_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]
  rw [e1]
  refine List.sum_le_sum fun B hBm => ?_
  have hBS : ∀ s ∈ B, s ∈ S := fun s hs => (hℬ.mem s).1 (List.mem_flatten.2 ⟨B, hBm, hs⟩)
  obtain ⟨c1, c2⟩ := hB B hBm
  match B, hℬ.ne B hBm with
  | x :: B, _ =>
    obtain ⟨d1, d2, d3⟩ := chain_cost nx ℓ S h0
      (fun s hs hn => ⟨(h1 s hs hn).2.2.1, (h1 s hs hn).2.2.2⟩) B x hBS c1 c2
    rw [d1]
    have hx := h3 x (hBS x List.mem_cons_self)
    have hpos : ∀ b ∈ x :: B, 0 < b := fun b hb =>
      Nat.pos_of_ne_zero fun h => h0 (h ▸ hBS b hb)
    have h4 : ⌈ℓ x⌉₊ ≤ blockGcd (x :: B) := by
      refine (le_blockGcd (by simp) hpos).2 ⟨d3.imp fun a b h => Nat.ceil_le.2 h, fun b hb => ?_⟩
      exact Nat.ceil_le.2 (d2 b hb ▸ (h3 b (hBS b hb)).2)
    have h5 : ℓ x ≤ blockGcd (x :: B) := (Nat.le_ceil _).trans (by exact_mod_cast h4)
    exact div_le_div_of_nonneg_left (by positivity) hx.1 h5

/-! ### From lists to successors -/

/-- Successor data on a finite set of positive integers, with labels. -/
structure SPart (S : Finset ℕ) where
  nx : ℕ → ℕ
  lab : ℕ → ℕ
  rk : ℕ → ℕ
  mem : ∀ s ∈ S, nx s ≠ 0 → nx s ∈ S
  inj : ∀ s ∈ S, ∀ t ∈ S, nx s ≠ 0 → nx s = nx t → s = t
  rk_nx : ∀ s ∈ S, nx s ≠ 0 → rk (nx s) = rk s + 1
  lab_nx : ∀ s ∈ S, nx s ≠ 0 → lab (nx s) = lab s
  gcd_ge : ∀ s ∈ S, nx s ≠ 0 → lab s ≤ Nat.gcd s (nx s)
  lab_le : ∀ s ∈ S, lab s ≤ s
  lab_pos : ∀ s ∈ S, 0 < lab s

/-- The cost of successor data. -/
noncomputable def SPart.cost {S : Finset ℕ} (P : SPart S) : ℝ :=
  ∑ s ∈ S, (wn (P.nx s) : ℝ) / P.lab s

lemma exists_block_spart (B : List ℕ) (hB : B ≠ []) (hpos : ∀ b ∈ B, 0 < b) (hnd : B.Nodup) :
    ∃ P : SPart B.toFinset, P.cost = ((B.length : ℝ) + 1) / (blockGcd B : ℝ) := by
  have hchain := (le_blockGcd (d := blockGcd B) hB hpos).1 le_rfl
  let nx : ℕ → ℕ := fun s => B[B.idxOf s + 1]?.getD 0
  have hnx : ∀ s, nx s ≠ 0 → ∃ h : B.idxOf s + 1 < B.length, nx s = B[B.idxOf s + 1] := by
    intro s hs
    by_cases h : B.idxOf s + 1 < B.length
    · exact ⟨h, by simp [nx, h]⟩
    · exact absurd (by simp [nx, List.getElem?_eq_none (not_lt.1 h)]) hs
  have hidx : ∀ s, nx s ≠ 0 → B.idxOf (nx s) = B.idxOf s + 1 := by
    intro s hs
    obtain ⟨h, e⟩ := hnx s hs
    rw [e, hnd.idxOf_getElem]
  have hgcd : ∀ s ∈ B.toFinset, nx s ≠ 0 → blockGcd B ≤ Nat.gcd s (nx s) := by
    intro s hs h
    obtain ⟨h1, e⟩ := hnx s h
    have h2 := List.isChain_iff_getElem.1 hchain.1 (B.idxOf s) h1
    rw [List.getElem_idxOf] at h2
    rw [e]
    exact h2
  refine ⟨⟨nx, fun _ => blockGcd B, B.idxOf, ?_, ?_, fun s _ => hidx s, fun _ _ _ => rfl, hgcd, ?_,
    fun _ _ => blockGcd_pos hB hpos⟩, ?_⟩
  · intro s _ h
    obtain ⟨h, e⟩ := hnx s h
    rw [List.mem_toFinset, e]
    exact List.getElem_mem _
  · intro s hs t ht h e
    have h1 := hidx s h
    have h2 := hidx t (e ▸ h)
    rw [e, h2] at h1
    exact (List.idxOf_inj (List.mem_toFinset.1 ht)).1 (by omega) |>.symm
  · intro s hs
    exact hchain.2 s (List.mem_toFinset.1 hs)
  · have h0 : 0 ∉ B.toFinset := fun h => absurd (hpos 0 (List.mem_toFinset.1 h)) (lt_irrefl 0)
    have hch : B.IsChain fun a b => nx a = b := by
      refine List.isChain_iff_getElem.2 fun i hi => ?_
      have h1 : B.idxOf B[i] = i := hnd.idxOf_getElem i (by omega)
      simp [nx, h1, hi]
    have hlast : ∀ s, B.getLast? = some s → nx s = 0 := by
      intro s hs
      rw [List.getLast?_eq_getElem?] at hs
      obtain ⟨h1, rfl⟩ := List.getElem?_eq_some_iff.1 hs
      have h2 : B.idxOf B[B.length - 1] = B.length - 1 := hnd.idxOf_getElem _ h1
      have h3 : B.length - 1 + 1 = B.length := by omega
      simp [nx, h2, h3]
    change ∑ s ∈ B.toFinset, (wn (nx s) : ℝ) / (blockGcd B : ℝ) = _
    rw [List.sum_toFinset _ hnd]
    obtain ⟨x, B', hBx⟩ := List.exists_cons_of_ne_nil hB
    have := chain_cost nx (fun _ => (blockGcd B : ℝ)) B.toFinset h0
      (fun s hs h => ⟨rfl, by exact_mod_cast hgcd s hs h⟩) B' x
    rw [← hBx] at this
    exact (this (fun s hs => List.mem_toFinset.2 hs) hch hlast).1

/-- Successor data on disjoint sets can be combined. -/
lemma exists_union {S T : Finset ℕ} (hST : Disjoint S T) (P : SPart S) (R : SPart T) :
    ∃ U : SPart (S ∪ T), U.cost = P.cost + R.cost := by
  classical
  have hS : ∀ s ∈ S, s ∈ S := fun _ h => h
  have hT : ∀ s ∈ T, s ∉ S := fun s h h' => Finset.disjoint_left.1 hST h' h
  refine ⟨⟨fun s => if s ∈ S then P.nx s else R.nx s, fun s => if s ∈ S then P.lab s else R.lab s,
    fun s => if s ∈ S then P.rk s else R.rk s, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro s hs h
    rcases Finset.mem_union.1 hs with hs | hs
    · simp only [hs, ite_true] at h ⊢
      exact Finset.mem_union_left _ (P.mem s hs h)
    · simp only [hT s hs, ite_false] at h ⊢
      exact Finset.mem_union_right _ (R.mem s hs h)
  · intro s hs t ht h e
    rcases Finset.mem_union.1 hs with hs | hs <;> rcases Finset.mem_union.1 ht with ht | ht
    · simp only [hs, ht, ite_true] at h e
      exact P.inj s hs t ht h e
    · simp only [hs, hT t ht, ite_true, ite_false] at h e
      exact absurd (P.mem s hs h) (e ▸ hT _ (R.mem t ht (e ▸ h)))
    · simp only [ht, hT s hs, ite_true, ite_false] at h e
      exact absurd (P.mem t ht (e ▸ h)) (e ▸ hT _ (R.mem s hs h))
    · simp only [hT s hs, hT t ht, ite_false] at h e
      exact R.inj s hs t ht h e
  · intro s hs h
    rcases Finset.mem_union.1 hs with hs | hs
    · simp only [hs, ite_true] at h ⊢
      simp only [P.mem s hs h, ite_true, P.rk_nx s hs h]
    · simp only [hT s hs, ite_false] at h ⊢
      simp only [hT _ (R.mem s hs h), ite_false, R.rk_nx s hs h]
  · intro s hs h
    rcases Finset.mem_union.1 hs with hs | hs
    · simp only [hs, ite_true] at h ⊢
      simp only [P.mem s hs h, ite_true, P.lab_nx s hs h]
    · simp only [hT s hs, ite_false] at h ⊢
      simp only [hT _ (R.mem s hs h), ite_false, R.lab_nx s hs h]
  · intro s hs h
    rcases Finset.mem_union.1 hs with hs | hs
    · simp only [hs, ite_true] at h ⊢
      exact P.gcd_ge s hs h
    · simp only [hT s hs, ite_false] at h ⊢
      exact R.gcd_ge s hs h
  · intro s hs
    rcases Finset.mem_union.1 hs with hs | hs
    · simpa only [hs, ite_true] using P.lab_le s hs
    · simpa only [hT s hs, ite_false] using R.lab_le s hs
  · intro s hs
    rcases Finset.mem_union.1 hs with hs | hs
    · simpa only [hs, ite_true] using P.lab_pos s hs
    · simpa only [hT s hs, ite_false] using R.lab_pos s hs
  · simp only [SPart.cost]
    rw [Finset.sum_union hST]
    congr 1
    · exact Finset.sum_congr rfl fun s hs => by simp only [hs, ite_true]
    · exact Finset.sum_congr rfl fun s hs => by simp only [hT s hs, ite_false]

lemma exists_spart : ∀ (ℬ : List (List ℕ)) (S : Finset ℕ), IsPartition S ℬ → 0 ∉ S →
    ∃ P : SPart S, P.cost = cost ℬ
  | [], S, h, _ => by
    have : S = ∅ := Finset.eq_empty_of_forall_notMem fun n hn => by simpa using (h.mem n).2 hn
    subst this
    exact ⟨⟨id, id, id, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩,
      by simp [SPart.cost, cost]⟩
  | B :: ℬ, S, h, h0 => by
    have hnd := List.nodup_append.1 (List.flatten_cons ▸ h.nodup)
    have hS : S = B.toFinset ∪ ℬ.flatten.toFinset := by
      ext n
      rw [Finset.mem_union, List.mem_toFinset, List.mem_toFinset, ← h.mem, List.flatten_cons,
        List.mem_append]
    have hdisj : Disjoint B.toFinset ℬ.flatten.toFinset := by
      rw [Finset.disjoint_left]
      intro n h1 h2
      exact hnd.2.2 n (List.mem_toFinset.1 h1) n (List.mem_toFinset.1 h2) rfl
    subst hS
    obtain ⟨P, hP⟩ := exists_block_spart B (h.ne B List.mem_cons_self)
      (fun b hb => Nat.pos_of_ne_zero fun h => h0 (h ▸ Finset.mem_union_left _
        (List.mem_toFinset.2 hb))) hnd.1
    obtain ⟨R, hR⟩ := exists_spart ℬ ℬ.flatten.toFinset
      ⟨fun B hB => h.ne B (List.mem_cons_of_mem _ hB), hnd.2.1, fun n => List.mem_toFinset.symm⟩
      fun h => h0 (Finset.mem_union_right _ h)
    obtain ⟨U, hU⟩ := exists_union hdisj P R
    exact ⟨U, by rw [hU, hP, hR, cost, cost, List.map_cons, List.sum_cons]⟩

end ErdosAdjacentGcdPermutations
