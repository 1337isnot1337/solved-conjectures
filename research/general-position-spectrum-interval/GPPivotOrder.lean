import GPPivotOrderDefs

/-!
# Order by the sequence of pivot comparisons

At the first differing pivot an unseen group puts neighbours first.
A group already seen by a pivot puts non-neighbours first. This makes
a common first contact followed by a strict inclusion of neighbourhoods
incompatible with a larger neighbourhood appearing earlier.
-/

namespace GPInterval.Rank.Pair.Top
open Finset

variable {V : Type*} {U : Arcs V} {N : Finset V} {p L k : V → ℕ}
  {i u w x y : V} {m : ℕ}

theorem index_first [Fintype V] (i : V) :
    ∃ p : V → ℕ, Function.Injective p ∧ p i = 0 := by
  let f := Fintype.equivFin V
  let g := Equiv.swap (f i).val 0
  exact ⟨fun x => g (f x).val, fun _ _ eq => f.injective (Fin.ext (g.injective eq)),
    Equiv.swap_apply_left ..⟩

theorem first_neighbour (p : V → ℕ) (hx : ∃ u ∈ N, U u x) :
    ∃ u ∈ N, U u x ∧ ¬ Seen U N p (p u) x := by
  classical
  obtain ⟨v,hv,vx⟩ := hx
  obtain ⟨u,hu,minimal⟩ := exists_min_image (N.filter fun z => U z x) p
    ⟨v,mem_filter.mpr ⟨hv,vx⟩⟩
  refine ⟨u,(mem_filter.mp hu).1,(mem_filter.mp hu).2,?_⟩
  rintro ⟨z,⟨hz,lt⟩,zx⟩
  exact lt.not_ge (minimal _ (mem_filter.mpr ⟨hz,zx⟩))

theorem PivotOrder.first (h : PivotOrder U N p L k) (hi : i ∈ N)
    (zero : p i = 0) (ne : i ≠ x) : k i < k x := by
  apply h.front i hi x _ ne <;> simp [Seen, Agree, Past, zero]

/-- A vertex already seen precedes every nonpivot still in the negative cell. -/
private theorem prior_lt (h : PivotOrder U N p L k) (hx : ¬ Past N p m x) (hy : y ∉ N)
    (yes : Seen U N p m x) (no : ¬ Seen U N p m y) : k x < k y := by
  obtain ⟨v,⟨hv,lt⟩,vx⟩ := yes
  obtain ⟨u,hu,ux,first⟩ := first_neighbour p (U := U) (N := N) (x := x) ⟨v,hv,vx⟩
  have um : p u < m := by
    by_contra! le
    exact first ⟨v,⟨hv,lt.trans_le le⟩,vx⟩
  refine h.neg u hu x y (fun hz => hx ⟨hz.1,hz.2.trans um⟩) (fun hz => hy hz.1)
    (fun eq => hx (eq ▸ (show Past N p m u from ⟨hu,um⟩))) (fun eq => hy (eq ▸ hu))
    ?_ first ux (fun uy => no ⟨u,⟨hu,um⟩,uy⟩)
  intro z hz
  exact iff_of_false (fun zx => first ⟨z,hz,zx⟩)
    (fun zy => no ⟨z,⟨hz.1,hz.2.trans um⟩,zy⟩)

theorem PivotOrder.pivot_lt (h : PivotOrder U N p L k) (hu : u ∈ N)
    (hx : x ∉ N) (no : ¬ Seen U N p (p u) x) : k u < k x := by
  by_cases yes : Seen U N p (p u) u
  · exact prior_lt h (fun hz => hz.2.false) hx yes no
  refine h.front _ hu _ (fun hz => hx hz.1) (fun eq => hx (eq ▸ hu)) ?_ yes
  intro z hz
  exact iff_of_false (fun zu => yes ⟨z,hz,zu⟩) (fun zx => no ⟨z,hz,zx⟩)

theorem PivotOrder.seen_lt (h : PivotOrder U N p L k) (hx : x ∉ N) (hy : y ∉ N)
    (yes : Seen U N p m x) (no : ¬ Seen U N p m y) : k x < k y :=
  prior_lt h (fun hz => hx hz.1) hy yes no

/-- After a common first neighbour, strict containment of the later
contacts would have put the smaller neighbourhood first. -/
theorem PivotOrder.private_le (h : PivotOrder U N p L k) (hx : x ∉ N) (hy : y ∉ N)
    (hw : w ∈ N) (wx : U w x) (wy : U w y)
    (nx : ¬ Seen U N p (p w) x) (_ny : ¬ Seen U N p (p w) y)
    (sub : ∀ z ∈ N, U z y → U z x) (le : k x ≤ k y) :
    (∀ z ∈ N, U z x ↔ U z y) ∧ L y ≤ L x := by
  classical
  have same (z) (hz : z ∈ N) : U z x ↔ U z y := by
    refine ⟨fun zx => ?_,sub z hz⟩
    by_contra zy
    obtain ⟨u,hu,minimal⟩ := exists_min_image (N.filter fun a => U a x ∧ ¬ U a y) p
      ⟨z,mem_filter.mpr ⟨hz,zx,zy⟩⟩
    obtain ⟨un,ux,uy⟩ := mem_filter.mp hu
    have wu : p w < p u := lt_of_le_of_ne (le_of_not_gt (fun lt => nx ⟨u,⟨un,lt⟩,ux⟩))
      (fun eq => uy (h.inj hw un eq ▸ wy))
    apply le.not_gt
    refine h.pos u un x y (fun a => hx a.1) (fun a => hy a.1)
      (fun eq => hx (eq ▸ un)) (fun eq => hy (eq ▸ un)) ?_ ⟨w,⟨hw,wu⟩,wx⟩ ux uy
    intro a ha
    refine ⟨fun ax => ?_,sub a ha.1⟩
    exact Classical.byContradiction fun ay =>
      ha.2.not_ge (minimal _ (mem_filter.mpr ⟨ha.1,ax,ay⟩))
  exact ⟨same,le_of_not_gt (fun lt => le.not_gt (h.tie y x hy hx
    (fun z hz => (same z hz).symm) lt))⟩

/-- Encode a finite sequence of comparisons by natural keys. At the end of
the sequence, larger labels come first. -/
private theorem lex_keys [Fintype V] (N : Finset V) (p L : V → ℕ) (d : V → V → ℕ)
    (inj : Set.InjOn p ↑N) :
    ∃ k : V → ℕ, (∀ u ∈ N, ∀ x y, (∀ z ∈ N, p z < p u → d z x = d z y) →
        d u x < d u y → k x < k y) ∧
      (∀ x y, (∀ z ∈ N, d z x = d z y) → L y < L x → k x < k y) := by
  classical
  induction N using Finset.strongInductionOn with
  | _ N ih =>
    rcases N.eq_empty_or_nonempty with rfl | ne
    · refine ⟨fun x => univ.sup L - L x,by simp,?_⟩
      intro x y _ lt
      change univ.sup L - L x < univ.sup L - L y
      have : L x ≤ univ.sup L := le_sup (f := L) (mem_univ x)
      omega
    obtain ⟨u,hu,minimal⟩ := exists_min_image N p ne
    obtain ⟨q,step,tie⟩ := ih (N.erase u) (erase_ssubset hu)
      (inj.mono (coe_subset.mpr (erase_subset _ _)))
    let b := univ.sup q + 1
    refine ⟨fun x => d u x * b + q x,?_,?_⟩
    · intro v hv x y eq lt
      change d u x * b + q x < d u y * b + q y
      by_cases vu : v = u
      · subst v
        have small : q x < b := Nat.lt_succ_of_le (le_sup (f := q) (mem_univ _))
        have scale := Nat.mul_le_mul_right b (show d u x + 1 ≤ d u y from lt)
        rw [Nat.succ_mul] at scale
        omega
      have uv := lt_of_le_of_ne (minimal v hv) (fun h => vu (inj hv hu h.symm))
      rw [eq u hu uv]
      exact Nat.add_lt_add_left (step _ (mem_erase.mpr ⟨vu,hv⟩) _ _
        (fun z hz => eq z (mem_of_mem_erase hz)) lt) _
    intro x y eq lt
    change d u x * b + q x < d u y * b + q y
    rw [eq u hu]
    exact Nat.add_lt_add_left (tie x y (fun z hz => eq z (mem_of_mem_erase hz)) lt) _

open scoped Classical in
/-- A fresh pivot is first in an unseen block and last otherwise.
Its neighbours always occupy the middle digit. -/
private noncomputable def digit (U : Arcs V) (N : Finset V) (p : V → ℕ) (u x : V) : ℕ :=
  if u = x then (if Seen U N p (p u) x then 2 else 0)
  else if U u x then 1 else (if Seen U N p (p u) x then 0 else 2)

private theorem agree_seen (ag : Agree U N p m x y) :
    Seen U N p m x ↔ Seen U N p m y := by
  exact ⟨fun ⟨z,hz,zx⟩ => ⟨z,hz,(ag z hz).mp zx⟩,
    fun ⟨z,hz,zy⟩ => ⟨z,hz,(ag z hz).mpr zy⟩⟩

private theorem agree_digits (hx : ¬ Past N p m x) (hy : ¬ Past N p m y)
    (ag : Agree U N p m x y) (z : V) (hz : z ∈ N) (lt : p z < m) :
    digit U N p z x = digit U N p z y := by
  have zm : Past N p m z := ⟨hz,lt⟩
  have zx : z ≠ x := fun eq => hx (eq ▸ zm)
  have zy : z ≠ y := fun eq => hy (eq ▸ zm)
  have prior : Agree U N p (p z) x y := fun a ha => ag a ⟨ha.1,ha.2.trans lt⟩
  classical
  have adj := ag z zm
  have past := agree_seen prior
  simp [digit,zx,zy,adj,past]

theorem pivot_order [Fintype V] (U : Arcs V) (N : Finset V) (p L : V → ℕ)
    (inj : Set.InjOn p ↑N) : ∃ k, PivotOrder U N p L k := by
  classical
  obtain ⟨k,step,tie⟩ := lex_keys N p L (digit U N p) inj
  refine ⟨k,inj,?_,?_,?_,?_,?_⟩
  · intro u hu x nx ne ag no
    apply step u hu _ _ (agree_digits (fun h => h.2.false) nx ag)
    have nx' := (agree_seen ag).not.mp no
    by_cases ux : U u x <;> simp [digit,ne,no,nx',ux]
  · intro u hu x nx ne ag yes
    apply step u hu _ _ (fun z hz lt => (agree_digits (fun h => h.2.false) nx ag z hz lt).symm)
    have sx := (agree_seen ag).mp yes
    by_cases ux : U u x <;> simp [digit,ne,yes,sx,ux]
  · intro u hu x y nx ny ux uy ag no ax ay
    apply step u hu _ _ (agree_digits nx ny ag)
    have sy := (agree_seen ag).not.mp no
    simp [digit,ux,uy,ax,ay,sy]
  · intro u hu x y nx ny ux uy ag yes ax ay
    apply step u hu _ _ (fun z hz lt => (agree_digits nx ny ag z hz lt).symm)
    have sy := (agree_seen ag).mp yes
    simp [digit,ux,uy,ax,ay,sy]
  intro x y hx hy same lt
  refine tie x y (fun z hz => ?_) lt
  exact agree_digits (m := p z + 1) (fun h => hx h.1) (fun h => hy h.1)
    (fun a ha => same a ha.1) z hz (Nat.lt_succ_self _)

end GPInterval.Rank.Pair.Top
