import StarRoutes
import Mathlib.Data.List.Permutation
import Mathlib.Data.List.FinRange

/-! # Counting routes through a vertex at a fixed level -/

namespace Stars
open Finset

variable {A : Type*} [DecidableEq A] {E : Finset (Finset A)} {d : ℕ → ℕ}
  {k : ℕ} {P U : Finset A} {L : Finset (List A)}

/-- Routes through a prescribed vertex all use the same child, since
distinct children have disjoint sets of labels and descendants. -/
theorem Routes.at_pos (b : Routes E d k P U L) (t : ℕ) (lt : t < k) (v : A) :
    (L.filter fun w => w[t]? = some v).card ≤ nodeProduct d (P.card+t+1) (P.card+k) := by
  induction b generalizing t with
  | leaf => omega
  | @step k P C count fresh apart L next ih =>
    by_cases hv : v ∈ C.biUnion used
    · obtain ⟨u, hu, vu⟩ := mem_biUnion.mp hv
      have sub : ((routeUnion C L).filter fun w => w[t]? = some v) ⊆
          (((L u).image (List.cons u.1)).filter fun w => w[t]? = some v) := by
        intro w hw
        obtain ⟨hw, hit⟩ := mem_filter.mp hw
        obtain ⟨a, ha, hw⟩ := mem_biUnion.mp hw
        obtain ⟨z, hz, rfl⟩ := mem_image.mp hw
        have va : v ∈ used a := by
          rcases List.mem_cons.mp (List.mem_of_getElem? hit) with eq | mem
          · exact mem_insert.mpr (.inl eq)
          exact mem_insert.mpr (.inr (((next a ha).path hz).2.1 (List.mem_toFinset.mpr mem)))
        have eq : a = u := apart.elim ha hu fun dis => disjoint_left.mp dis va vu
        subst a
        exact mem_filter.mpr ⟨mem_image.mpr ⟨z, hz, rfl⟩, hit⟩
      apply (card_le_card sub).trans
      rw [filter_image]
      apply card_image_le.trans
      have pc := card_insert_of_notMem (fresh u hu).1
      cases t with
      | zero =>
        apply (card_le_card (filter_subset _ _)).trans
        rw [(next u hu).card, pc, Nat.add_right_comm P.card 1 k, Nat.add_assoc P.card k 1]
      | succ t =>
        have h := ih u hu t (Nat.lt_of_succ_lt_succ lt)
        rw [pc, Nat.add_right_comm P.card 1 k, Nat.add_assoc P.card k 1,
          Nat.add_right_comm P.card 1 t, Nat.add_assoc P.card t 1] at h
        simpa only [List.getElem?_cons_succ] using h
    have empty : ((routeUnion C L).filter fun w => w[t]? = some v) = ∅ := by
      apply not_nonempty_iff_eq_empty.mp
      rintro ⟨w, hw⟩
      obtain ⟨hw, hit⟩ := mem_filter.mp hw
      have path := (Routes.step C count fresh apart L next).path hw
      exact hv (path.2.1 (List.mem_toFinset.mpr (List.mem_of_getElem? hit)))
    rw [empty, card_empty]
    exact Nat.zero_le _

/-- Summing the bound over a set of allowed vertices at level t. -/
theorem Routes.in_set (b : Routes E d k P U L) (t : ℕ) (lt : t < k) (T : Finset A) :
    (L.filter fun w => ∃ v ∈ T, w[t]? = some v).card ≤
      T.card * nodeProduct d (P.card+t+1) (P.card+k) := by
  let through (v : A) := L.filter fun w => w[t]? = some v
  have sub : (L.filter fun w => ∃ v ∈ T, w[t]? = some v) ⊆ T.biUnion through := by
    intro w hw
    obtain ⟨hw, v, hv, hit⟩ := mem_filter.mp hw
    exact mem_biUnion.mpr ⟨v, hv, mem_filter.mpr ⟨hw, hit⟩⟩
  exact (card_le_card sub).trans (card_biUnion_le.trans
    (sum_le_card_nsmul T (fun v => (through v).card) _ fun v _ => b.at_pos t lt v))

end Stars

/-! # Lifting a counting bound from one depth to all routes -/

namespace Stars
open Finset

/-- A bound for every subtree at depth i holds for their union. The
predicate sees each complete route, including the prefix above its subtree. -/
theorem Routes.lift_bound {A : Type*} [DecidableEq A] {E : Finset (Finset A)}
    {k i M : ℕ} {P U : Finset A} {L : Finset (List A)} {d : ℕ → ℕ}
    (b : Routes E d k P U L) (p : List A) (len : p.length = P.card) (eq : p.toFinset = P)
    (lo : P.card ≤ i) (hi : i ≤ P.card+k) (f : List A → Prop) [DecidablePred f]
    (base : ∀ {m : ℕ} {Q W : Finset A} {Z : Finset (List A)},
      Routes E d m Q W Z → Q.card = i → m+i = P.card+k →
        ∀ q : List A, q.length = i → q.toFinset = Q →
          M*(Z.filter fun w => f (q++w)).card ≤ Z.card) :
    M*(L.filter fun w => f (p++w)).card ≤ L.card := by
  induction k generalizing P U L p with
  | zero => exact base b (by omega) (by omega) p (by omega) eq
  | succ k ih =>
    by_cases done : P.card = i
    · exact base b done (by omega) p (len.trans done) eq
    cases b with
    | step C _ fresh apart Z next =>
      rw [card_routeUnion apart Z, routeUnion, filter_biUnion]
      apply le_trans (Nat.mul_le_mul_left M card_biUnion_le)
      rw [mul_sum]
      apply sum_le_sum
      intro u hu
      rw [filter_image, card_image_of_injective _ List.cons_injective]
      have card := card_insert_of_notMem (fresh u hu).1
      have extend := ih (next u hu) (p ++ [u.1]) (by simp [card, len])
        (by simp [eq]) (by omega) (by omega)
        (fun b' at_i depth => base b' at_i (by omega))
      simpa only [List.append_assoc, List.singleton_append] using extend

end Stars

/-! # A common class order on root-to-leaf paths -/

namespace Stars
open Finset

variable {A : Type*} [DecidableEq A]

/-- Every path lists the r classes in some order. A largest order class
contains at least a 1/r! fraction of the paths, so the relaxed bound is
strict even when every order occurs equally often. -/
theorem Routes.order_large {r : ℕ} {c : A → Fin r} {E : Finset (Finset A)}
    {d : ℕ → ℕ} {U : Finset A} {L : Finset (List A)} (b : Routes E d r ∅ U L)
    (pos : ∀ k ∈ Ico 1 r, 0 < d k) (classes : ∀ e ∈ E, e.image c = univ) :
    ∃ l : List (Fin r), l.Nodup ∧ l.toFinset = univ ∧
      L.card < 2*r.factorial*(L.filter fun w => w.map c = l).card := by
  let orders := (List.finRange r).permutations.toFinset
  have count : orders.card = r.factorial := by
    unfold orders
    rw [List.toFinset_card_of_nodup (List.nodup_permutations _ (List.nodup_finRange r)),
      List.length_permutations, List.length_finRange]
  have maps : Set.MapsTo (fun w : List A => w.map c) ↑L ↑orders := by
    intro w hw
    obtain ⟨len, _, edge⟩ := b.path hw
    rw [empty_union] at edge
    have sub : List.finRange r ⊆ w.map c := by
      intro i _
      have hit : i ∈ w.toFinset.image c := (classes _ edge).symm ▸ mem_univ _
      obtain ⟨a, ha, eq⟩ := mem_image.mp hit
      exact List.mem_map.mpr ⟨a, List.mem_toFinset.mp ha, eq⟩
    have perm := ((List.nodup_finRange r).subperm sub).perm_of_length_le (by simp [len])
    exact List.mem_toFinset.mpr (List.mem_permutations.mpr perm.symm)
  have paths : 0 < L.card := by
    rw [b.card, card_empty, Nat.zero_add, nodeProduct]
    apply prod_pos
    intro k hk
    obtain ⟨_, hi⟩ := mem_Ico.mp hk
    rw [fan]
    split
    · exact Nat.zero_lt_one
    · exact pos k (mem_Ico.mpr ⟨by omega, hi⟩)
  let mass := fun l => (L.filter fun w => w.map c = l).card
  have ne : orders.Nonempty := card_pos.mp (count.symm ▸ Nat.factorial_pos r)
  obtain ⟨l, hl, best⟩ := exists_max_image orders mass ne
  have perm := List.mem_permutations.mp (List.mem_toFinset.mp hl)
  have bound : L.card ≤ orders.card * mass l :=
    (card_eq_sum_card_fiberwise maps).trans_le (sum_le_card_nsmul orders mass _ best)
  refine ⟨l, perm.nodup_iff.mpr (List.nodup_finRange r), eq_univ_of_forall ?_, ?_⟩
  · intro i
    exact List.mem_toFinset.mpr (perm.mem_iff.mpr (List.mem_finRange i))
  · rw [count] at bound
    change L.card < 2 * r.factorial * mass l
    rw [Nat.mul_assoc]
    omega

end Stars
