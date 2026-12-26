import WildFourAnchor

/-!
# Extending a rainbow five-set outside three possible winners

The six-set colour bound is required only for sets omitting at least one
exception. If no ordinary two-double core is available, every exterior
point is forced to attain its upper bound for missing colours. One can
then adjoin any exception and apply the two-exception extension theorem.
-/

namespace WildFour.Factorization
open Finset

variable {V C : Type*} [DecidableEq V] [DecidableEq C] [Fintype C] (F : Factorization V C)
variable {E W : Finset V}

/-- The rank on the five-set records the original missing colours used
by a centre. In the equality case it is two or three according to role. -/
structure Saturated (E W : Finset V) : Prop where
  none : ¬∃ T, Disjoint E T ∧ F.Core T
  rank : ∀ x ∉ W, F.carries (F.star E W x) = 2 + (F.star E W x).e
  core : ∀ a ∈ E, F.Core (insert a W)
  ordinary : ∀ x ∉ W, x ∉ E →
    F.NoTriple (insert x W) ∧ (F.doubles (insert x W)).card = 3

variable [Fintype V]

theorem core_or_saturation (hv : Fintype.card V = 16) (hc : Fintype.card C = 15)
    (he : E.card = 3) (hsix : ∀ T : Finset V, T.card = 6 → ¬E ⊆ T → 2 ≤ (F.missing T).card)
    (hW : Disjoint E W) (h5 : W.card = 5)
    (simple : ∀ d, (F.ends W d).card = 0 ∨ (F.ends W d).card = 2) :
    (∃ T, Disjoint E T ∧ F.Core T) ∨ F.Saturated E W := by
  have clean : F.NoTriple W := fun d => (simple d).imp_right (fun e => .inl e)
  have zero : F.doubles W = ∅ := by
    apply eq_empty_of_forall_notMem
    intro c hc
    have d := (mem_filter.mp hc).2
    have h := simple c
    omega
  have miss : (F.missing W).card = 5 := by
    have h := F.relation clean
    rw [h5, hc, zero, card_empty] at h
    omega
  have six (x : V) (hx : x ∉ W) : (insert x W).card = 6 := by
    rw [card_insert_of_notMem hx, h5]
  have clear (x : V) (hx : x ∉ W) : F.NoTriple (insert x W) := by
    intro d
    rw [F.insert_count hx]
    rcases simple d with h0 | h2
    · rw [h0]
      split <;> decide
    · rw [h2]
      split <;> decide
  have bounds (x : V) (hx : x ∉ W) :
      F.carries (F.star E W x) ≤ 3 ∧
      F.carries (F.star E W x) + (F.doubles (insert x W)).card = 5 := by
    have omitted : ¬E ⊆ insert x W := by
      intro sub
      have small : E ⊆ {x} := by
        intro y hy
        exact mem_singleton.mpr ((mem_insert.mp (sub hy)).resolve_right (disjoint_left.mp hW hy))
      have := card_le_card small
      rw [he, card_singleton] at this
      omega
    have min := hsix _ (six x hx) omitted
    have old := F.missing_insert E hx
    have h := F.relation (clear x hx)
    rw [six x hx, hc] at h
    omega
  by_cases good : ∃ T, Disjoint E T ∧ F.Core T
  · exact .inl good
  have upper (x : V) (hx : x ∈ Wᶜ) :
      F.carries (F.star E W x) ≤ 2 + (F.star E W x).e := by
    have out := mem_compl.mp hx
    obtain ⟨cap, eq⟩ := bounds x out
    by_cases h : x ∈ E
    · rw [show (F.star E W x).e = 1 by simp [Star.e, star, h]]
      omega
    by_contra fail
    exact good ⟨insert x W, disjoint_insert_right.mpr ⟨h,hW⟩, six x out, clear x out, by omega⟩
  have tight : ∀ x ∉ W, F.carries (F.star E W x) = 2 + (F.star E W x).e := by
    intro x hx
    exact (sum_eq_sum_iff_of_le upper).mp (by
      rw [F.sum_carries, miss, h5, sum_add_distrib, sum_const, card_compl,
        hv, h5, F.flag_total, sdiff_eq_self_of_disjoint hW, he]
      norm_num) x (mem_compl.mpr hx)
  right
  refine ⟨good, tight, ?_, ?_⟩
  · intro a ha
    have out := disjoint_left.mp hW ha
    have count := (bounds a out).2
    rw [tight a out, show (F.star E W a).e = 1 by simp [Star.e, star, ha]] at count
    exact ⟨six a out, clear a out, by omega⟩
  · intro x hx ordinary
    have count := (bounds x hx).2
    rw [tight x hx, show (F.star E W x).e = 0 by simp [Star.e, star, ordinary]] at count
    exact ⟨clear x hx, by omega⟩

/-- Saturation fixes the first exception in the six-set. The next
extension either uses an ordinary vertex giving three doubles with W,
or a second exception, in which case the stars on the six-set have
the two exact types of the two-exception argument. -/
theorem saturated_anchor (hc : Fintype.card C = 15) (he : E.card = 3)
    (hW : Disjoint E W) (sat : F.Saturated E W) {a : V} (ha : a ∈ E) :
    (∃ x ∉ W, x ∉ E ∧ (F.doubles (insert x W)).card = 3 ∧
      ∃ p ∈ E.erase a, ∃ n, F.Base p (insert x (insert a W)) n ∧ (n = 6 ∨ n = 7)) ∨
    (∃ b ∈ E.erase a, ∃ p ∈ E.erase a, F.Base p (insert b (insert a W)) 6 ∧
      ∀ x ∉ insert b (insert a W), x ∉ E → F.Types (F.star E (insert a W) x)) := by
  have two : (E.erase a).card = 2 := by rw [card_erase_of_mem ha, he]
  have dis : Disjoint (E.erase a) (insert a W) :=
    disjoint_insert_right.mpr ⟨notMem_erase _ _, hW.mono_left (erase_subset _ _)⟩
  have hcore := sat.core a ha
  rcases F.anchor_family hc (.inl two) dis hcore with
      ⟨x, hx, ordinary, p, hp, n, base, hn⟩ | ⟨b, hb, p, hp, base, bound⟩
  · simp only [mem_insert, not_or] at hx
    have out : x ∉ E := fun h => ordinary (mem_erase.mpr ⟨hx.1,h⟩)
    exact .inl ⟨x, hx.2, out, (sat.ordinary x hx.2 out).2, p, hp, n, base, hn⟩
  right
  refine ⟨b,hb,p,hp,base,?_⟩
  intro x hx out
  have h := bound x (fun ht => hx (mem_insert_of_mem ht))
  have flag : (F.star (E.erase a) (insert a W) x).e = 0 := by simp [Star.e,star,out]
  have cap : F.carries (F.star (E.erase a) (insert a W) x) ≤ 2 := by
    refine (card_filter_le _ _).trans ?_
    have h := F.relation hcore.2.1
    rw [hcore.1, hc, hcore.2.2] at h
    omega
  unfold Allowed at h
  rw [two, flag] at h
  change F.Types (F.star (E.erase a) (insert a W) x)
  unfold Types
  omega

omit [Fintype V] in
/-- A six-double seven-set meeting exactly one exception and containing
the saturated rainbow set is necessarily one of the S6 presentations. -/
theorem saturated_six {U : Finset V} (he : E.card = 3)
    (hW : Disjoint E W) (h5 : W.card = 5) (sat : F.Saturated E W)
    (sub : W ⊆ U) (h7 : U.card = 7) (one : (E ∩ U).card = 1)
    (clean : F.NoTriple U) (d : (F.doubles U).card = 6) :
    ∃ a ∈ E, ∃ x ∉ W, x ∉ E ∧ U = insert x (insert a W) ∧
      (F.doubles (insert x W)).card = 3 ∧ F.Core (insert a W) ∧
      ∃ p ∈ E.erase a, F.Base p U 6 := by
  obtain ⟨a,ea⟩ := card_eq_one.mp one
  obtain ⟨ha,hu⟩ := mem_inter.mp (show a ∈ E ∩ U by simp [ea])
  have out := disjoint_left.mp hW ha
  have sub' : insert a W ⊆ U := insert_subset_iff.mpr ⟨hu,sub⟩
  have six : (insert a W).card = 6 := by rw [card_insert_of_notMem out, h5]
  obtain ⟨x, hx, outside⟩ := exists_mem_notMem_of_card_lt_card
    (show (insert a W).card < U.card by omega)
  have eq : U = insert x (insert a W) := by
    apply Eq.symm
    apply eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hx, sub'⟩)
    rw [card_insert_of_notMem outside, six, h7]
  simp only [mem_insert, not_or] at outside
  have xe : x ∉ E := by
    intro exc
    have h := mem_inter.mpr ⟨exc,hx⟩
    rw [ea, mem_singleton] at h
    exact outside.1 h
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (E.erase a).card by
    rw [card_erase_of_mem ha, he]; decide)
  have pout : p ∉ U := by
    intro ph
    have h := mem_inter.mpr ⟨(mem_erase.mp hp).2, ph⟩
    rw [ea, mem_singleton] at h
    exact (mem_erase.mp hp).1 h
  refine ⟨a,ha,x,outside.2,xe,eq,(sat.ordinary x outside.2 xe).2,sat.core a ha,p,hp,
    pout,h7,clean,d,x,hx,?_⟩
  rw [eq, erase_insert (by simp [outside])]
  exact sat.core a ha

omit [Fintype V] in
/-- The additional exclusion in the seven-double saturated search follows
once the six-double saturated search has been exhausted. -/
theorem six_saturated (hc : Fintype.card C = 15) (he : E.card = 3)
    (hsix : ∀ T : Finset V, T.card = 6 → ¬E ⊆ T → 2 ≤ (F.missing T).card)
    (hW : Disjoint E W) (h5 : W.card = 5) (sat : F.Saturated E W) :
    (∃ a ∈ E, ∃ x ∉ W, x ∉ E ∧ ∃ p ∈ E.erase a, F.Base p (insert x (insert a W)) 6) ∨
    (∀ U : Finset V, W ⊆ U → (E ∩ U).card ≤ 1 → U.card = 7 →
      F.NoTriple U → (F.doubles U).card ≠ 6) := by
  by_cases get : ∃ a ∈ E, ∃ x ∉ W, x ∉ E ∧
      ∃ p ∈ E.erase a, F.Base p (insert x (insert a W)) 6
  · exact .inl get
  right
  intro U sub few h7 clean hd
  by_cases one : (E ∩ U).card = 1
  · obtain ⟨a,ha,x,hx,ordinary,rfl,_,_,p,hp,base⟩ :=
      F.saturated_six he hW h5 sat sub h7 one clean hd
    exact get ⟨a,ha,x,hx,ordinary,p,hp,base⟩
  have dis : Disjoint E U := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
  have localBound (T : Finset V) (hT : T ⊆ U) (h6 : T.card = 6) : 2 ≤ (F.missing T).card := by
    apply hsix T h6
    intro h
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < E.card by omega)
    exact disjoint_left.mp dis ha (hT (h ha))
  obtain ⟨S, _, many, cores⟩ := F.three_cores hc h7 clean hd localBound
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
  exact sat.none ⟨U.erase x, dis.mono_right (erase_subset _ _), cores x hx⟩

end WildFour.Factorization
