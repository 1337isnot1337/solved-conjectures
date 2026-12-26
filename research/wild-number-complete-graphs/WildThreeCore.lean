import WildThreeBase
import WildThreeIncidence

/-!
# From a rainbow five-set to a seven-set

Under the six-set colour bound, one can extend outside two exceptional
vertices to a two-double core. Either one more ordinary vertex works, or
equality in the star incidence count forces the exceptional extension.
-/

namespace WildThree.Factorization
open Finset

variable {V C : Type*} [DecidableEq V] [DecidableEq C] [Fintype C] (F : Factorization V C)
variable {E T : Finset V}

/-- Each originally missing colour either occurs on the new star or stays missing. -/
theorem missing_insert (E : Finset V) {x : V} (hx : x ∉ T) :
    F.carries (F.star E T x) + (F.missing (insert x T)).card = (F.missing T).card := by
  have eq : F.missing (insert x T) =
      (F.missing T).filter (fun c => c ∉ (F.star E T x).used) := by
    ext c
    simp only [missing, mem_filter, mem_univ, true_and, F.insert_count hx, F.mem_used E hx]
    by_cases h : F.mate c x ∈ T <;> simp [h]
  rw [eq]
  exact card_filter_add_card_filter_not _

private theorem clean_insert {x : V} (hx : x ∉ T) (ht : F.NoTriple T)
    (safe : F.hits (F.star E T x) = 0) : F.NoTriple (insert x T) := by
  intro c
  rw [F.insert_count hx]
  rcases ht c with h0 | h2 | h4
  · rw [h0]
    split <;> decide
  · rw [h2]
    split <;> decide
  · have out : F.mate c x ∉ T := by
      intro hm
      have he : c ∈ (F.doubles T).filter (fun d => d ∈ (F.star E T x).used) :=
        mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, h4⟩, (F.mem_used E hx c).mpr hm⟩
      exact notMem_empty _ (card_eq_zero.mp safe ▸ he)
    rw [h4, ite_eq_right out]
    decide

variable [Fintype V]

/-- Each of the five missing colours occurs at five exterior centres.
If all ordinary centres used at most two, the sum would be at most 24. -/
theorem core_pair (hv : Fintype.card V = 16) (hc : Fintype.card C = 15)
    (he : E.card = 2) (hsix : ∀ T : Finset V, T.card = 6 → 2 ≤ (F.missing T).card)
    (rainbow : ∃ W : Finset V, Disjoint E W ∧ W.card = 5 ∧
      ∀ d, (F.ends W d).card = 0 ∨ (F.ends W d).card = 2) :
    ∃ T, Disjoint E T ∧ F.Core T := by
  obtain ⟨W, hW, h5, simple⟩ := rainbow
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
  have get : ∃ x ∈ Wᶜ, x ∉ E ∧ 3 ≤ F.carries (F.star E W x) := by
    by_contra fail
    have bound (x : V) (hx : x ∈ Wᶜ) :
        F.carries (F.star E W x) ≤ 2 + (F.star E W x).e := by
      have out := mem_compl.mp hx
      have total := F.missing_insert E out
      have low := hsix _ (six x out)
      by_cases h : x ∈ E
      · rw [show (F.star E W x).e = 1 by simp [Star.e, star, h]]
        omega
      · have small : ¬3 ≤ F.carries (F.star E W x) := fun hh => fail ⟨x, hx, h, hh⟩
        omega
    have h := sum_le_sum bound
    rw [F.sum_carries, miss, h5, sum_add_distrib, sum_const, card_compl,
      hv, h5, F.flag_total, sdiff_eq_self_of_disjoint hW] at h
    norm_num at h
    omega
  obtain ⟨x, hx, good, high⟩ := get
  have out := mem_compl.mp hx
  have clear := F.clean_insert (E := E) out clean (by simp [hits, zero])
  refine ⟨insert x W, disjoint_insert_right.mpr ⟨good,hW⟩, six x out, clear, ?_⟩
  have h := F.relation clear
  rw [six x out, hc] at h
  have total := F.missing_insert E out
  have low := hsix _ (six x out)
  omega

/-- Either a valid ordinary spoke brings in a missing colour, or every
exterior star is forced to meet its full bound for missing colours.
In the latter case an exceptional point serves as the seventh vertex. -/
theorem anchor (hc : Fintype.card C = 15) (he : E.card = 2)
    (hT : Disjoint E T) (hcore : F.Core T) :
    (∃ U p n, p ∈ E ∧ Disjoint E U ∧ F.Base p U n ∧ (n = 6 ∨ n = 7)) ∨
    (∃ U p a, E = {a,p} ∧ F.Base p U 6 ∧ a ∈ U ∧ F.Core (U.erase a) ∧
      ∀ x ∉ U, x ∉ E → F.Types (F.star E (U.erase a) x)) := by
  have miss : (F.missing T).card = 2 := by
    have h := F.relation hcore.2.1
    rw [hcore.1, hc, hcore.2.2] at h
    omega
  have cap (x : V) : F.carries (F.star E T x) ≤ 2 :=
    (card_filter_le _ _).trans miss.le
  have extend (x p : V) (hx : x ∉ T) (hp : p ∉ insert x T)
      (safe : F.hits (F.star E T x) = 0) :
      F.Base p (insert x T) (8 - F.carries (F.star E T x)) := by
    have clean := F.clean_insert hx hcore.2.1 safe
    have h7 : (insert x T).card = 7 := by rw [card_insert_of_notMem hx, hcore.1]
    refine ⟨hp, h7, clean, ?_, x, mem_insert_self _ _, by rwa [erase_insert hx]⟩
    have h := F.relation clean
    rw [h7, hc] at h
    have all := F.missing_insert E hx
    omega
  obtain ⟨a,p,ap,eq⟩ := card_eq_two.mp he
  have ha : a ∈ E := by simp [eq]
  have hp : p ∈ E := by simp [eq]
  by_cases good : ∃ x ∈ Tᶜ, x ∉ E ∧ F.hits (F.star E T x) = 0 ∧ 0 < F.carries (F.star E T x)
  · obtain ⟨x, hx, ordinary, safe, uses⟩ := good
    have dis : Disjoint E (insert x T) := disjoint_insert_right.mpr ⟨ordinary,hT⟩
    left
    refine ⟨insert x T, p, _, hp, dis, extend x p (mem_compl.mp hx)
      (disjoint_left.mp dis hp) safe, ?_⟩
    have := cap x
    omega
  -- The left side sums to 12, the right side to 2 * (4 + 2).
  have upper (x : V) (hx : x ∈ Tᶜ) :
      F.carries (F.star E T x) ≤ 2 * (F.hits (F.star E T x) + (F.star E T x).e) := by
    have := cap x
    by_cases he : x ∈ E
    · rw [show (F.star E T x).e = 1 by simp [Star.e, star, he]]
      omega
    · have low (safe : F.hits (F.star E T x) = 0) :
          ¬0 < F.carries (F.star E T x) := fun h => good ⟨x, hx, he, safe, h⟩
      by_cases h : F.hits (F.star E T x) = 0
      · have := low h
        omega
      · omega
  have tight : ∀ x ∈ Tᶜ, F.carries (F.star E T x) =
      2 * (F.hits (F.star E T x) + (F.star E T x).e) := by
    apply (sum_eq_sum_iff_of_le upper).mp
    rw [F.sum_carries, miss, ← mul_sum, sum_add_distrib, F.sum_hits_all,
      F.flag_total, hcore.1, hcore.2.2, sdiff_eq_self_of_disjoint hT, he]
  have out := disjoint_left.mp hT ha
  have point := tight a (mem_compl.mpr out)
  rw [show (F.star E T a).e = 1 by simp [Star.e, star, ha]] at point
  have := cap a
  have hp' : p ∉ insert a T := by simp [ap.symm, disjoint_left.mp hT hp]
  have base := extend a p out hp' (by omega)
  rw [show 8 - F.carries (F.star E T a) = 6 by omega] at base
  right
  refine ⟨insert a T, p, a, eq, base, mem_insert_self _ _, ?_, ?_⟩
  · rwa [erase_insert out]
  · intro x hx ordinary
    rw [erase_insert out]
    have h := tight x (mem_compl.mpr fun ht => hx (mem_insert_of_mem ht))
    rw [show (F.star E T x).e = 0 by simp [Star.e, star, ordinary]] at h
    have := cap x
    unfold Types
    omega

end WildThree.Factorization
