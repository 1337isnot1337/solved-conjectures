import Conjectures.CompoundTraceMain

/-! An assignment algorithm for the support test. We match columns i of
the input matrix to rows j, minimizing the number of unsupported diagonal
positions. Each search either enlarges the matching or raises the dual
objective. The identity assignment bounds the latter by the matrix order. -/

namespace CompoundTrace
open Finset

namespace AssignmentSolver
variable {I : Type} [LinearOrder I] [Fintype I] {Q : I → I → ℚ}

structure State (I : Type) where
  e : Equiv.Perm I
  S : Finset I
  u : I → ℤ
  v : I → ℤ

variable {s : State I}

abbrev allowed (Q : I → I → ℚ) (i j : I) := j = i ∨ 0 < Q j i
def price (Q : I → I → ℚ) (i j : I) : ℤ := if 0 < Q j i then 0 else 1
abbrev tight (Q : I → I → ℚ) (s : State I) (i j : I) :=
  allowed Q i j ∧ s.u i + s.v j = price Q i j

structure Valid (Q : I → I → ℚ) (s : State I) : Prop where
  feasible : ∀ i j, allowed Q i j → s.u i + s.v j ≤ price Q i j
  matched : ∀ i ∈ s.S, tight Q s i (s.e i)

def rank (s : State I) : ℤ := s.S.card + ∑ i, (s.u i + s.v i)

omit [LinearOrder I] in
private theorem ceiling (h : Valid Q s) :
    rank s ≤ (s.S.card : ℤ) + Fintype.card I := by
  unfold rank
  apply add_le_add_right
  calc
    _ ≤ ∑ _i : I, (1:ℤ) := by
      apply sum_le_sum
      intro i _
      exact (h.feasible i i (.inl rfl)).trans (by unfold price; split <;> decide)
    _ = _ := by simp

omit [LinearOrder I] in
private theorem total (Q : I → I → ℚ) (f : Equiv.Perm I) :
    (∑ i, price Q i (f i)) + value Q f = (Fintype.card I:ℤ) := by
  have h : (value Q f:ℤ) = ∑ i, if 0 < Q (f i) i then (1:ℤ) else 0 := by
    simp [value]
  rw [h,← sum_add_distrib]
  calc
    _ = ∑ _i : I, (1:ℤ) := by
      apply sum_congr rfl
      intro i _
      unfold price
      split <;> decide
    _ = _ := by simp

omit [LinearOrder I] in
private theorem complete (h : Valid Q s) (full : ∀ i, i ∈ s.S) : Optimal Q s.e := by
  have hmatch (i : I) := h.matched i (full i)
  constructor
  · intro i
    simpa only [allowed,lift,Rat.cast_pos] using (hmatch i).1
  intro f hf
  have hle : ∑ i, price Q i (s.e i) ≤ ∑ i, price Q i (f i) := by
    calc
      _ = ∑ i, (s.u i + s.v (s.e i)) := sum_congr rfl (fun i _ => (hmatch i).2.symm)
      _ = ∑ i, (s.u i + s.v (f i)) := by
        rw [sum_add_distrib,sum_add_distrib,Equiv.sum_comp s.e s.v,Equiv.sum_comp f s.v]
      _ ≤ _ := sum_le_sum fun i _ => h.feasible i (f i)
        (by simpa only [allowed,lift,Rat.cast_pos] using hf i)
  have ha := total Q s.e
  have hb := total Q f
  omega

private def bump (s : State I) (A : Finset I) : State I :=
  {s with
    u := fun i => s.u i + if i ∈ A then 1 else 0
    v := fun j => s.v j - if s.e.symm j ∈ A ∩ s.S then 1 else 0}

omit [Fintype I] in
private theorem bump_valid (h : Valid Q s) {A : Finset I}
    (closed : ∀ x ∈ A, ∀ j, tight Q s x (s.e j) → j ∈ A ∩ s.S) :
    Valid Q (bump s A) := by
  constructor
  · intro x y hy
    have hle := h.feasible x y hy
    have hmem : x ∈ A → s.u x + s.v y = price Q x y → s.e.symm y ∈ A ∩ s.S := by
      intro hx he
      apply closed x hx
      rw [Equiv.apply_symm_apply]
      exact ⟨hy,he⟩
    dsimp only [bump]
    split_ifs with hx hy hy
    · omega
    · have hne := mt (hmem hx) hy
      omega
    · omega
    · omega
  intro i hi
  obtain ⟨ha,he⟩ := h.matched i hi
  refine ⟨ha,?_⟩
  change i ∈ s.S at hi
  simp only [bump,Equiv.symm_apply_apply,mem_inter,hi,and_true]
  omega

private theorem bump_progress (s : State I) {A : Finset I} {r : I}
    (hr : r ∈ A) (hu : r ∉ s.S) : rank s < rank (bump s A) := by
  have hc : (A ∩ s.S).card < A.card :=
    card_lt_card ⟨inter_subset_left,fun h => hu (mem_inter.mp (h hr)).2⟩
  have hd : (∑ j, if s.e.symm j ∈ A ∩ s.S then (1:ℤ) else 0) = ((A ∩ s.S).card:ℤ) := by
    rw [Equiv.sum_comp s.e.symm (fun i => if i ∈ A ∩ s.S then (1:ℤ) else 0)]
    exact (show ∀ C : Finset I, (∑ i, if i ∈ C then (1:ℤ) else 0) = (C.card:ℤ)
      from fun C => by simp) (A ∩ s.S)
  unfold rank
  dsimp only [bump]
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_sub_distrib,hd]
  have ha : (∑ i, if i ∈ A then (1:ℤ) else 0) = (A.card:ℤ) := by simp
  rw [ha]
  omega

/-- A reached row x has a witness matching leaving x free instead of r.
Rows outside the search are unchanged. -/
private structure Frontier (Q : I → I → ℚ) (s : State I) (r : I)
    (A : Finset I) (p : I → Equiv.Perm I) : Prop where
  root : r ∈ A
  sub : A ⊆ insert r s.S
  free : ∀ x ∈ A, p x x = s.e r
  outside : ∀ x ∈ A, ∀ j ∉ A, p x j = s.e j
  matched : ∀ x ∈ A, ∀ i ∈ insert r s.S, i ≠ x → tight Q s i (p x i)

private def advance (s : State I) (r : I) (f : Equiv.Perm I) : State I :=
  {s with S := insert r s.S, e := f}

private theorem advance_ok (h : Valid Q s) {r : I} (hr : r ∉ s.S) (f : Equiv.Perm I)
    (hf : ∀ i ∈ insert r s.S, tight Q s i (f i)) :
    Valid Q (advance s r f) ∧ rank s < rank (advance s r f) := by
  refine ⟨⟨h.feasible,hf⟩,?_⟩
  simp only [rank,advance,card_insert_of_notMem hr]
  omega

variable {r x j : I} {A : Finset I} {p : I → Equiv.Perm I}

omit [Fintype I] in
private theorem swapped (hf : Frontier Q s r A p) (hx : x ∈ A) (hj : j ∉ A)
    (ht : tight Q s x (s.e j)) :
    ∀ i ∈ insert r s.S, i ≠ j → tight Q s i (((Equiv.swap x j).trans (p x)) i) := by
  intro i hi hij
  rw [Equiv.trans_apply]
  by_cases h : i = x
  · subst i
    rw [Equiv.swap_apply_left,hf.outside x hx j hj]
    exact ht
  rw [Equiv.swap_apply_of_ne_of_ne h hij]
  exact hf.matched x hx i hi h

omit [Fintype I] in
private theorem extend (hf : Frontier Q s r A p) (hx : x ∈ A) (hj : j ∉ A)
    (hs : j ∈ s.S) (ht : tight Q s x (s.e j)) :
    Frontier Q s r (insert j A) (Function.update p j ((Equiv.swap x j).trans (p x))) := by
  refine ⟨mem_insert_of_mem hf.root,insert_subset (mem_insert_of_mem hs) hf.sub,?_,?_,?_⟩
  · intro y hy
    by_cases h : y = j
    · subst y
      rw [Function.update_self,Equiv.trans_apply,Equiv.swap_apply_right,hf.free x hx]
    rw [Function.update_of_ne h]
    exact hf.free y ((mem_insert.mp hy).resolve_left h)
  · intro y hy i hi
    have hne : i ≠ j := fun h => hi (mem_insert.mpr (.inl h))
    have hn : i ∉ A := fun h => hi (mem_insert_of_mem h)
    by_cases h : y = j
    · subst y
      rw [Function.update_self,Equiv.trans_apply,
        Equiv.swap_apply_of_ne_of_ne (fun he : i = x => hn (he.symm ▸ hx)) hne]
      exact hf.outside x hx i hn
    rw [Function.update_of_ne h]
    exact hf.outside y ((mem_insert.mp hy).resolve_left h) i hn
  intro y hy
  by_cases h : y = j
  · subst y
    rw [Function.update_self]
    exact swapped hf hx hj ht
  rw [Function.update_of_ne h]
  exact hf.matched y ((mem_insert.mp hy).resolve_left h)

private def options (Q : I → I → ℚ) (s : State I) (A : Finset I) (x : I) :=
  univ.filter fun j => j ∉ A ∩ s.S ∧ tight Q s x (s.e j)

private structure Progress (Q : I → I → ℚ) (s : State I) (fuel : ℕ) where
  state : State I
  good : Valid Q state ∧ rank s < rank state
  scans : ℕ
  limit : scans ≤ fuel

/-- One alternating search scans at most n frontiers. A frontier scan
uses the tightness test on at most n by n pairs. No subset search is used. -/
private def search (h : Valid Q s) (hu : r ∉ s.S) (A : Finset I) (p : I → Equiv.Perm I)
    (hf : Frontier Q s r A p) (fuel : ℕ) (enough : Fintype.card I < A.card + fuel) :
    Progress Q s fuel := by
  cases fuel with
  | zero => exact False.elim (by have := card_le_univ A; omega)
  | succ m =>
    let R := A.filter fun x => (options Q s A x).Nonempty
    by_cases hR : R.Nonempty
    · let x := R.min' hR
      have hx : x ∈ A ∧ (options Q s A x).Nonempty := mem_filter.mp (R.min'_mem hR)
      let j := (options Q s A x).min' hx.2
      have hj : j ∉ A ∩ s.S ∧ tight Q s x (s.e j) :=
        (mem_filter.mp ((options Q s A x).min'_mem hx.2)).2
      by_cases ha : j ∈ A
      · refine ⟨advance s r (p x),advance_ok h hu (p x) ?_,1,by omega⟩
        intro i hi
        by_cases he : i = x
        · have hjr : j = r := (mem_insert.mp (hf.sub ha)).resolve_right
            (fun hs => hj.1 (mem_inter.mpr ⟨ha,hs⟩))
          rw [he,hf.free x hx.1,← hjr]
          exact hj.2
        exact hf.matched x hx.1 i hi he
      let f := (Equiv.swap x j).trans (p x)
      by_cases hs : j ∈ s.S
      · let next := search h hu (insert j A) (Function.update p j f) (extend hf hx.1 ha hs hj.2)
          m (by rw [card_insert_of_notMem ha]; omega)
        exact ⟨next.state,next.good,next.scans+1,Nat.succ_le_succ next.limit⟩
      refine ⟨advance s r f,advance_ok h hu f ?_,1,by omega⟩
      intro i hi
      exact swapped hf hx.1 ha hj.2 i hi (by
        rintro rfl
        exact ha ((mem_insert.mp hi).elim (fun he => he.symm ▸ hf.root) (fun h => (hs h).elim)))
    refine ⟨bump s A,⟨bump_valid h ?_,bump_progress s hf.root hu⟩,1,by omega⟩
    intro x hx j ht
    by_contra hbad
    exact hR ⟨x,mem_filter.mpr ⟨hx,j,mem_filter.mpr ⟨mem_univ _,hbad,ht⟩⟩⟩
termination_by fuel

private def step (h : Valid Q s) (hu : r ∉ s.S) : Progress Q s (Fintype.card I) := by
  refine search h hu {r} (fun _ => s.e) ?_ (Fintype.card I) (by simp)
  refine ⟨mem_singleton_self _,singleton_subset_iff.mpr (mem_insert_self _ _),?_,?_,?_⟩
  · intro x hx
    rw [mem_singleton.mp hx]
  · exact fun _ _ _ _ => rfl
  intro x hx i hi hi'
  rw [mem_singleton.mp hx] at hi'
  exact h.matched i ((mem_insert.mp hi).resolve_left hi')

/-- The counters count outer matching or label updates and scans of an
alternating frontier. They are not a bit-operation count. -/
structure Solution (Q : I → I → ℚ) (fuel : ℕ) where
  e : Equiv.Perm I
  optimal : Optimal Q e
  updates : ℕ
  scans : ℕ
  updates_le : updates ≤ fuel
  scans_le : scans ≤ updates * Fintype.card I

private def run {s : State I} (h : Valid Q s) (fuel : ℕ)
    (enough : 2 * (Fintype.card I:ℤ) ≤ rank s + fuel) : Solution Q fuel := by
  let U := univ \ s.S
  by_cases hU : U.Nonempty
  · let r := U.min' hU
    have hr : r ∉ s.S := (mem_sdiff.mp (U.min'_mem hU)).2
    cases fuel with
    | zero =>
      have hc : s.S.card < Fintype.card I := by
        rw [← card_univ]
        exact card_lt_card ⟨subset_univ _,fun h => hr (h (mem_univ r))⟩
      exact False.elim (by have := ceiling h; omega)
    | succ m =>
      let next := step h hr
      let ans := run next.good.1 m (by have := next.good.2; omega)
      refine ⟨ans.e,ans.optimal,ans.updates+1,ans.scans+next.scans,
        Nat.succ_le_succ ans.updates_le,?_⟩
      rw [Nat.succ_mul]
      exact Nat.add_le_add ans.scans_le next.limit
  have hall : ∀ i, i ∈ s.S := by
    intro i
    by_contra hn
    exact hU ⟨i,mem_sdiff.mpr ⟨mem_univ i,hn⟩⟩
  exact ⟨s.e,complete h hall,0,0,Nat.zero_le _,Nat.zero_le _⟩
termination_by fuel

/-- The all-zero labels with no matched indices are feasible for every
input. The linear order fixes all choices among frontier edges. -/
def solve (Q : I → I → ℚ) : Solution Q (2 * Fintype.card I) := by
  let s : State I := ⟨Equiv.refl I,∅,fun _ => 0,fun _ => 0⟩
  have h : Valid Q s := by
    constructor
    · intro i j _
      dsimp [s,price]
      split <;> decide
    · simp [s]
  exact run h _ (by simp [rank,s])

theorem assignment_bound (Q : I → I → ℚ) :
    Optimal Q (solve Q).e ∧ (solve Q).updates ≤ 2 * Fintype.card I ∧
      (solve Q).scans ≤ 2 * Fintype.card I * Fintype.card I :=
  ⟨(solve Q).optimal,(solve Q).updates_le,
    (solve Q).scans_le.trans (Nat.mul_le_mul_right _ (solve Q).updates_le)⟩

theorem zero_test (hQ : ∀ i j, 0 ≤ Q i j) (k : Degree I) :
    rho (lift Q) k = 0 ↔ value Q (solve Q).e < k.val :=
  (solve Q).optimal.test (binary hQ).nn k

/-- The accuracy guarantee now needs only the probabilistic oracle inputs. -/
theorem solved_reduction {Ω : Type} [Fintype Ω] {p : Ω → ℝ} {ε : ℚ} {δ : ℝ}
    (hQ : ∀ i j, 0 ≤ Q i j) (k : Degree I) (he : 0 < ε) (h1 : ε < 1)
    (hp : Law p) (z : Ω → Schedule Q ε → ℚ)
    (hz : ∀ a : Schedule Q ε, 1 - δ / Fintype.card (Schedule Q ε) ≤
      chance p (fun ω => Succeeds (request Q ε a) (z ω a))) :
    (∀ ω, 0 ≤ approximation Q ε k (solve Q).e (z ω)) ∧
    (rho (lift Q) k = 0 → ∀ ω, approximation Q ε k (solve Q).e (z ω) = 0) ∧
    1-δ ≤ chance p (fun ω =>
      Close ε (rho (lift Q) k) (approximation Q ε k (solve Q).e (z ω))) :=
  reduction_bound hQ k he h1 _ (solve Q).optimal hp z hz

end AssignmentSolver
end CompoundTrace
