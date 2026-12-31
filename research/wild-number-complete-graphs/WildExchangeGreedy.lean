import WildExchangeScore

/-!
# Greedy extensions of a specified cheapest repair

Each move of cost r earns 3-r. Deleting all moves in conflict with a
cheapest move of cost one or two loses at most 2u, after deducting twice
the excess over u for each colour. The elementary identity is
r (3-r) = 2 for r = 1,2.
-/

namespace WildExchange
open Finset

variable {M C : Type*} [Fintype C] [DecidableEq C]
variable {R : Finset M} {fail : M → Finset C} {u n : ℕ}

private def over (R : Finset M) (fail : M → Finset C) (u : ℕ) :=
  ∑ d, ((hit R fail d).card - u)

private def enough (R : Finset M) (fail : M → Finset C) (u n : ℕ) :=
  total R fail + 2 * over R fail u + 2 * u * n < 3 * R.card

private def rest (R : Finset M) (fail : M → Finset C) (s : M) :=
  R.filter fun t => Disjoint (fail s) (fail t)

private theorem lost {s : M} :
    R.card + over (rest R fail s) fail u ≤
      (rest R fail s).card + (fail s).card * u + over R fail u := by
  classical
  let A := rest R fail s
  have part : R ⊆ A ∪ (fail s).biUnion (hit R fail) := by
    intro t ht
    by_cases h : Disjoint (fail s) (fail t)
    · exact mem_union_left _ (mem_filter.mpr ⟨ht,h⟩)
    obtain ⟨d,h₁,h₂⟩ := not_disjoint_iff.mp h
    exact mem_union_right _ (mem_biUnion.mpr ⟨d,h₁,mem_filter.mpr ⟨ht,h₂⟩⟩)
  have hc : R.card ≤ A.card + ∑ d ∈ fail s, (hit R fail d).card :=
    (card_le_card part).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left card_biUnion_le _))
  have fees : ∑ d, (((hit A fail d).card - u) +
      if d ∈ fail s then (hit R fail d).card else 0) ≤
      ∑ d, ((hit R fail d).card - u + if d ∈ fail s then u else 0) := by
    refine sum_le_sum fun d _ => ?_
    by_cases hd : d ∈ fail s
    · have z : hit A fail d = ∅ := by
        apply eq_empty_of_forall_notMem
        intro t ht
        obtain ⟨ha,htd⟩ := mem_filter.mp ht
        exact disjoint_left.mp (mem_filter.mp ha).2 hd htd
      rw [z, card_empty, ite_eq_left hd, ite_eq_left hd]
      omega
    · rw [ite_eq_right hd, ite_eq_right hd]
      have eq : hit A fail d ⊆ hit R fail d :=
        filter_subset_filter _ (filter_subset _ _)
      have := card_le_card eq
      omega
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter] at fees
  simp only [filter_mem_eq_inter, univ_inter, sum_const, Nat.nsmul_eq_mul] at fees
  unfold over
  change R.card + (∑ d, ((hit A fail d).card - u)) ≤ A.card + _ + _
  omega

private theorem cheapest (h : enough R fail u n) (s : M)
    (least : ∀ t ∈ R, (fail s).card ≤ (fail t).card) : (fail s).card ≤ 2 := by
  by_contra hd
  have low : ∑ _ ∈ R, 3 ≤ total R fail :=
    sum_le_sum fun t ht => (by have := least t ht; omega)
  rw [sum_const, Nat.nsmul_eq_mul, Nat.mul_comm] at low
  unfold enough at h
  omega

private theorem drop_one (h : enough R fail u (n+1)) (s : M)
    (pos : 0 < (fail s).card)
    (least : ∀ t ∈ R, (fail s).card ≤ (fail t).card) :
    enough (rest R fail s) fail u n := by
  classical
  let A := rest R fail s
  have hs : A ⊆ R := filter_subset _ _
  have count := lost (R := R) (fail := fail) (s := s) (u := u)
  have hm : over A fail u ≤ over R fail u := by
    apply sum_le_sum
    intro d _
    exact Nat.sub_le_sub_right (card_le_card (filter_subset_filter _ hs)) _
  have pay : ∑ _ ∈ R \ A, (fail s).card ≤ ∑ t ∈ R \ A, (fail t).card :=
    sum_le_sum fun t ht => least t (mem_sdiff.mp ht).1
  rw [sum_const, Nat.nsmul_eq_mul, card_sdiff_of_subset hs] at pay
  have sum : (∑ t ∈ R \ A, (fail t).card) + total A fail = total R fail :=
    sum_sdiff hs
  have hc := cheapest h s least
  unfold enough at *
  rw [Nat.mul_succ] at h
  change total A fail + 2 * over A fail u + 2 * u * n < 3 * A.card
  change R.card + over A fail u ≤ A.card + (fail s).card * u + over R fail u at count
  rcases (by omega : (fail s).card = 1 ∨ (fail s).card = 2) with one | two
  · rw [one] at pay count
    omega
  · rw [two] at pay count
    omega

private theorem pack (h : enough R fail u n)
    (pos : ∀ t ∈ R, 0 < (fail t).card) (s : M) (hs : s ∈ R)
    (least : ∀ t ∈ R, (fail s).card ≤ (fail t).card) :
    ∃ S ⊆ R, s ∈ S ∧ S.card = n+1 ∧ (∀ t ∈ S, (fail t).card ≤ 2) ∧
      (S : Set M).PairwiseDisjoint fail := by
  classical
  induction n generalizing R s with
  | zero =>
    refine ⟨{s}, singleton_subset_iff.mpr hs, mem_singleton_self _, card_singleton _, ?_, ?_⟩
    · simpa using cheapest h s least
    · simp
  | succ n ih =>
    have h' := drop_one h s (pos s hs) least
    let A := rest R fail s
    have sub : A ⊆ R := filter_subset _ _
    have hp : A.Nonempty := by
      apply card_pos.mp
      change enough A fail u n at h'
      unfold enough at h'
      omega
    obtain ⟨t,ht,minimal⟩ := exists_min_image A (fun x => (fail x).card) hp
    obtain ⟨U,hu,_,size,low,dis⟩ := ih h' (fun x hx => pos x (sub hx)) t ht minimal
    have good (v) (hv : v ∈ U) : Disjoint (fail s) (fail v) := (mem_filter.mp (hu hv)).2
    have out : s ∉ U := by
      intro hx
      obtain ⟨d,hd⟩ := card_pos.mp (pos s hs)
      exact disjoint_left.mp (good s hx) hd hd
    refine ⟨insert s U, insert_subset hs (hu.trans sub), mem_insert_self _ _,
      (card_insert_of_notMem out).trans (congrArg Nat.succ size), ?_, ?_⟩
    · intro w hw
      rcases mem_insert.mp hw with rfl | hin
      · exact cheapest h _ least
      · exact low w hin
    · rw [coe_insert]
      exact dis.insert_of_notMem out good

/-- A strict excess of 2u times n gives n+1 choices with disjoint
failures, starting with any given move of cost one. -/
theorem greedy_of_score (D Q : C → ℕ) (σ u b q n : ℕ)
    (caps : ∀ d, (hit R fail d).card ≤ D d)
    (small : score R D Q σ u 2 b + 72 * q < σ)
    (correction : 2 * u * n ≤ R.card + b + q)
    (pos : ∀ t ∈ R, 0 < (fail t).card)
    {s : M} (hs : s ∈ cheap R fail) :
    ∃ S ⊆ R, s ∈ S ∧ S.card = n+1 ∧ (∀ t ∈ S, (fail t).card ≤ 2) ∧
      (S : Set M).PairwiseDisjoint fail := by
  obtain ⟨hr,one⟩ := mem_filter.mp hs
  refine pack (u := u) ?_ pos s hr (fun t ht => one.trans_le (pos t ht))
  have hh := sum_score D Q σ u 2 b caps
  have mx : over R fail u ≤ ∑ d, (D d - u) :=
    sum_le_sum fun d _ => Nat.sub_le_sub_right (caps d) u
  unfold enough
  omega

/-- In test 6 the first two thresholds come from the old one- and
two-colour estimates. The third permits three greedy deletions. -/
theorem budget_six (D Q : C → ℕ) (σ u b : ℕ)
    (caps : ∀ d, (hit R fail d).card ≤ D d)
    (small : score R D Q σ u 2 b + 72 * 6 < σ)
    (first : 100 + 2 * u ≤ R.card + b + 7)
    (last : 6 * u ≤ R.card + b + 6) (lo : 25 ≤ u) :
    Budget R fail 7 100 ∧ Paired R fail 51 := by
  have h := sum_score D Q σ u 2 b caps
  exact ⟨of_score D σ _ u 6 93 b caps h small (by omega),
    paired_of_score D σ _ u 6 b caps h small (by omega)⟩

/-- With just one label on the cheap moves, any two further
repairs of cost two admit another repair avoiding all their failures. -/
theorem extend_three (D Q : C → ℕ) (σ u b : ℕ)
    (caps : ∀ d, (hit R fail d).card ≤ D d)
    (small : score R D Q σ u 2 b + 72 * 6 < σ)
    (last : 6 * u ≤ R.card + b + 6)
    (pos : ∀ t ∈ R, 0 < (fail t).card)
    {s t v : M} (hs : s ∈ cheap R fail)
    (fixed : ∀ z ∈ cheap R fail, fail z = fail s)
    (ht : t ∈ R) (ct : (fail t).card = 2)
    (hv : v ∈ R) (cv : (fail v).card = 2) :
    ∃ w ∈ R, (fail w).card = 2 ∧ Disjoint (fail s) (fail w) ∧
      Disjoint (fail t) (fail w) ∧ Disjoint (fail v) (fail w) := by
  have h : enough R fail u 3 := by
    have := sum_score D Q σ u 2 b caps
    have mx : over R fail u ≤ ∑ d, (D d - u) :=
      sum_le_sum fun d _ => Nat.sub_le_sub_right (caps d) u
    unfold enough
    omega
  obtain ⟨hr,one⟩ := mem_filter.mp hs
  let A := rest R fail s
  have hA : enough A fail u 2 :=
    drop_one h s (pos s hr) (fun z hz => one.trans_le (pos z hz))
  have big {z : M} (hz : z ∈ A) : 2 ≤ (fail z).card := by
    obtain ⟨h',dis⟩ := mem_filter.mp hz
    have lower := pos z h'
    by_contra low
    have same := fixed z (mem_filter.mpr ⟨h',by omega⟩)
    obtain ⟨d,hd⟩ := card_pos.mp lower
    exact disjoint_left.mp dis (same ▸ hd) hd
  let B := rest A fail t
  have hB : enough B fail u 1 :=
    drop_one hA t (pos t ht) (fun _ hz => ct.trans_le (big hz))
  let E := rest B fail v
  have hE : enough E fail u 0 :=
    drop_one hB v (pos v hv) (fun _ hz => cv.trans_le (big (mem_filter.mp hz).1))
  have ne : E.Nonempty := card_pos.mp (by unfold enough at hE; omega)
  obtain ⟨w,hw,minimal⟩ := exists_min_image E (fun x => (fail x).card) ne
  obtain ⟨wh,j⟩ := mem_filter.mp hw
  obtain ⟨wa,i⟩ := mem_filter.mp wh
  obtain ⟨wr,f⟩ := mem_filter.mp wa
  exact ⟨w,wr,le_antisymm (cheapest hE w minimal) (big wa),f,i,j⟩

/-- When a cost-one move is not required, use 3R instead of 2R
directly in the charge for the failed colour. -/
def packedScore (R : Finset M) (D Q : C → ℕ) (σ u n : ℕ) :=
  (σ + 144 * (u * n) + (∑ d, Q d) - 216 * R.card) +
    ∑ d, (72 * D d + 144 * (D d - u) - Q d)

theorem packed_of_score (D Q : C → ℕ) (σ u n : ℕ)
    (caps : ∀ d, (hit R fail d).card ≤ D d)
    (small : packedScore R D Q σ u n < σ)
    (pos : ∀ t ∈ R, 0 < (fail t).card) :
    ∃ S ⊆ R, S.card = n+1 ∧ (∀ t ∈ S, (fail t).card ≤ 2) ∧
      (S : Set M).PairwiseDisjoint fail := by
  have h : enough R fail u n := by
    have hh : ∑ d, (72 * (hit R fail d).card + 144 * ((hit R fail d).card - u)) ≤
        ∑ d, ((72 * D d + 144 * (D d - u) - Q d) + Q d) := by
      refine sum_le_sum fun d _ => ?_
      have := caps d
      omega
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_hits, sum_add_distrib] at hh
    unfold packedScore at small
    unfold enough over
    rw [Nat.mul_assoc]
    omega
  have ne : R.Nonempty := card_pos.mp (by unfold enough at h; omega)
  obtain ⟨s,hs,least⟩ := exists_min_image R (fun x => (fail x).card) ne
  obtain ⟨S,sub,_,props⟩ := pack h pos s hs least
  exact ⟨S,sub,props⟩

end WildExchange
