import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Finset.Sym
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Distances in a finite planar set: definitions and elementary counting

`pairCount P d` counts unordered pairs of points of `P` at distance `d`, and `rare P` is the
finite set of positive distances which occur on at most `#P` unordered pairs.
-/

namespace Erdos132RareDistances

open Finset

noncomputable section
open Classical

section Metric
variable {α : Type*} [MetricSpace α]

/-- The positive distances determined by `P`. -/
def distances (P : Finset α) : Finset ℝ := P.offDiag.image fun p => dist p.1 p.2

/-- The number of unordered pairs of points of `P` at distance `d` (used for `d > 0`). -/
def pairCount (P : Finset α) (d : ℝ) : ℕ :=
  (P.sym2.filter fun e => Sym2.lift ⟨fun x y => dist x y, dist_comm⟩ e = d).card

/-- The rare distances: positive lengths occurring on between one and `#P` unordered pairs. -/
def rare (P : Finset α) : Finset ℝ := (distances P).filter fun d => pairCount P d ≤ P.card

/-- The points of `P` at distance `d` from `x`. -/
def nbr (P : Finset α) (d : ℝ) (x : α) : Finset α := P.filter fun y => dist x y = d

/-- Ordered pairs at distance `d`. -/
def opairs (P : Finset α) (d : ℝ) : Finset (α × α) :=
  (P ×ˢ P).filter fun p => dist p.1 p.2 = d

theorem mem_distances {P : Finset α} {d : ℝ} :
    d ∈ distances P ↔ ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧ dist x y = d := by
  simp only [distances, mem_image, mem_offDiag, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨h1, h2, h3⟩, h4⟩; exact ⟨a, h1, b, h2, h3, h4⟩
  · rintro ⟨a, h1, b, h2, h3, h4⟩; exact ⟨a, b, ⟨h1, h2, h3⟩, h4⟩

theorem distances_pos {P : Finset α} {d : ℝ} (h : d ∈ distances P) : 0 < d := by
  obtain ⟨x, -, y, -, hne, rfl⟩ := mem_distances.1 h; exact dist_pos.2 hne

theorem dist_mem_distances {P : Finset α} {x y : α} (hx : x ∈ P) (hy : y ∈ P) (h : x ≠ y) :
    dist x y ∈ distances P := mem_distances.2 ⟨x, hx, y, hy, h, rfl⟩

theorem card_opairs (P : Finset α) (d : ℝ) : (opairs P d).card = ∑ x ∈ P, (nbr P d x).card := by
  rw [opairs, card_filter, sum_product]
  exact sum_congr rfl fun x _ => by rw [nbr, card_filter]

theorem two_mul_pairCount (P : Finset α) {d : ℝ} (hd : 0 < d) :
    2 * pairCount P d = (opairs P d).card := by
  have H : ∀ p ∈ opairs P d, s(p.1, p.2) ∈
      P.sym2.filter fun e => Sym2.lift ⟨fun x y => dist x y, dist_comm⟩ e = d := by
    intro p hp
    simp only [opairs, mem_filter, mem_product] at hp
    simp only [mem_filter, mk_mem_sym2_iff, Sym2.lift_mk]
    exact hp
  rw [card_eq_sum_card_fiberwise H, pairCount, mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun e he => ?_
  induction e using Sym2.ind with
  | _ x y =>
    simp only [mem_filter, mk_mem_sym2_iff, Sym2.lift_mk] at he
    obtain ⟨⟨hx, hy⟩, hxy⟩ := he
    have hne : x ≠ y := by rintro rfl; rw [dist_self] at hxy; exact hd.ne hxy
    have : (opairs P d).filter (fun p => s(p.1, p.2) = s(x, y)) = {(x, y), (y, x)} := by
      ext ⟨a, b⟩
      simp only [opairs, mem_filter, mem_product, Sym2.eq_iff, mem_insert, mem_singleton,
        Prod.mk.injEq]
      constructor
      · rintro ⟨-, h⟩; exact h
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨⟨⟨hx, hy⟩, hxy⟩, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨⟨⟨hy, hx⟩, by rw [dist_comm]; exact hxy⟩, Or.inr ⟨rfl, rfl⟩⟩
    rw [this, card_pair]
    intro h; exact hne (congrArg Prod.fst h)

theorem mem_rare {P : Finset α} {d : ℝ} :
    d ∈ rare P ↔ d ∈ distances P ∧ (opairs P d).card ≤ 2 * P.card := by
  rw [rare, mem_filter]
  refine and_congr_right fun h => ?_
  rw [← two_mul_pairCount P (distances_pos h)]
  omega

theorem sum_opairs (P : Finset α) : ∑ d ∈ distances P, (opairs P d).card = P.offDiag.card := by
  rw [card_eq_sum_card_fiberwise (f := fun p : α × α => dist p.1 p.2) (t := distances P)]
  · refine sum_congr rfl fun d hd => congrArg card ?_
    ext ⟨a, b⟩
    simp only [opairs, mem_filter, mem_product, mem_offDiag]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨⟨h1, h2, ?_⟩, h3⟩
      rintro rfl; rw [dist_self] at h3; exact (distances_pos hd).ne h3
    · rintro ⟨⟨h1, h2, -⟩, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩
  · intro p hp
    have := mem_offDiag.1 hp
    exact dist_mem_distances this.1 this.2.1 this.2.2

/-- At most half the order plus the number of rare lengths many distances. -/
theorem two_mul_card_distances_le (P : Finset α) :
    2 * (distances P).card ≤ P.card + 2 * (rare P).card := by
  rcases P.eq_empty_or_nonempty with rfl | hne
  · simp [distances]
  have h := sum_opairs P
  set R := (distances P).filter fun d => d ∉ rare P
  have hR : (distances P).card = (rare P).card + R.card := by
    have := card_filter_add_card_filter_not (s := distances P) (fun d => d ∈ rare P)
    rw [← this]; congr 2
    ext d; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨(mem_rare.1 h).1, h⟩⟩
  have h1 : R.card * (2 * P.card) ≤ P.offDiag.card := by
    rw [← h, ← smul_eq_mul, ← sum_const]
    refine (sum_le_sum fun d hd => ?_).trans (sum_le_sum_of_subset (filter_subset _ _))
    have hd := mem_filter.1 hd
    by_contra hlt
    exact hd.2 (mem_rare.2 ⟨hd.1, by omega⟩)
  rw [offDiag_card] at h1
  have hp := hne.card_pos
  have : 2 * R.card ≤ P.card := by
    have : P.card * P.card - P.card ≤ P.card * P.card := Nat.sub_le _ _
    by_contra hc
    push Not at hc
    have := Nat.mul_lt_mul_of_pos_left hc hp
    nlinarith
  omega

end Metric

/-! ### Coordinates -/

theorem dist_sq (a b : ℂ) : dist a b ^ 2 = (a.re - b.re) ^ 2 + (a.im - b.im) ^ 2 := by
  rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]; ring

theorem dist_eq_iff (a b c d : ℂ) : dist a b = dist c d ↔
    (a.re - b.re) ^ 2 + (a.im - b.im) ^ 2 = (c.re - d.re) ^ 2 + (c.im - d.im) ^ 2 := by
  rw [← dist_sq, ← dist_sq]
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).symm

theorem dist_lt_iff (a b c d : ℂ) : dist a b < dist c d ↔
    (a.re - b.re) ^ 2 + (a.im - b.im) ^ 2 < (c.re - d.re) ^ 2 + (c.im - d.im) ^ 2 := by
  rw [← dist_sq, ← dist_sq]
  exact (sq_lt_sq₀ dist_nonneg dist_nonneg).symm

theorem dist_le_iff (a b c d : ℂ) : dist a b ≤ dist c d ↔
    (a.re - b.re) ^ 2 + (a.im - b.im) ^ 2 ≤ (c.re - d.re) ^ 2 + (c.im - d.im) ^ 2 := by
  rw [← dist_sq, ← dist_sq]
  exact (sq_le_sq₀ dist_nonneg dist_nonneg).symm

theorem ne_iff_sq_pos {a b : ℂ} : a ≠ b ↔ 0 < (a.re - b.re) ^ 2 + (a.im - b.im) ^ 2 := by
  rw [← dist_sq, ← dist_pos]
  exact ⟨fun h => by positivity, fun h => lt_of_le_of_ne dist_nonneg fun h0 => by simp [← h0] at h⟩

/-- Twice the signed area of `a, b, c`. -/
def cr (a b c : ℂ) : ℝ := (b.re - a.re) * (c.im - a.im) - (b.im - a.im) * (c.re - a.re)

/-- A point is fixed by its distances to two centers and a closed side of the line. -/
theorem eq_of_two_dist {a b p q : ℂ} (hab : a ≠ b) (h1 : dist p a = dist q a)
    (h2 : dist p b = dist q b) (hs : 0 ≤ cr a b p * cr a b q) : p = q := by
  rw [dist_eq_iff] at h1 h2
  rw [ne_iff_sq_pos] at hab
  unfold cr at hs
  set ux := b.re - a.re with hux
  set uy := b.im - a.im with huy
  have hdot : ux * (p.re - q.re) + uy * (p.im - q.im) = 0 := by rw [hux, huy]; nlinarith
  have hsq : (ux * (p.im - a.im) - uy * (p.re - a.re)) ^ 2
      = (ux * (q.im - a.im) - uy * (q.re - a.re)) ^ 2 := by
    have e1 : ux * (p.re - a.re) + uy * (p.im - a.im) = ux * (q.re - a.re) + uy * (q.im - a.im) := by
      linarith
    have l1 : (ux * (p.im - a.im) - uy * (p.re - a.re)) ^ 2
      = (ux ^ 2 + uy ^ 2) * ((p.re - a.re) ^ 2 + (p.im - a.im) ^ 2)
        - (ux * (p.re - a.re) + uy * (p.im - a.im)) ^ 2 := by ring
    have l2 : (ux * (q.im - a.im) - uy * (q.re - a.re)) ^ 2
      = (ux ^ 2 + uy ^ 2) * ((q.re - a.re) ^ 2 + (q.im - a.im) ^ 2)
        - (ux * (q.re - a.re) + uy * (q.im - a.im)) ^ 2 := by ring
    rw [l1, l2, h1, e1]
  have heq : ux * (p.im - a.im) - uy * (p.re - a.re) = ux * (q.im - a.im) - uy * (q.re - a.re) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
    · exact h
    · rw [h] at hs ⊢
      have : ux * (q.im - a.im) - uy * (q.re - a.re) = 0 := by nlinarith
      rw [this]; simp
  have hdet : ux * (p.im - q.im) - uy * (p.re - q.re) = 0 := by linarith
  have hpos : 0 < ux ^ 2 + uy ^ 2 := by rw [hux, huy]; nlinarith
  apply Complex.ext
  · have : (ux ^ 2 + uy ^ 2) * (p.re - q.re) = 0 := by
      linear_combination ux * hdot - uy * hdet
    have := (mul_eq_zero.1 this).resolve_left hpos.ne'
    linarith
  · have : (ux ^ 2 + uy ^ 2) * (p.im - q.im) = 0 := by
      linear_combination uy * hdot + ux * hdet
    have := (mul_eq_zero.1 this).resolve_left hpos.ne'
    linarith

/-- Two circles with distinct centers share at most two points. -/
theorem two_circles {a b : ℂ} (hab : a ≠ b) (S : Finset ℂ) {r s : ℝ}
    (h : ∀ p ∈ S, dist p a = r ∧ dist p b = s) : S.card ≤ 2 := by
  have h3 : Set.InjOn (fun p => decide (0 ≤ cr a b p)) (S : Set ℂ) := by
    intro p hp q hq hpq
    have hp := h p hp; have hq := h q hq
    refine eq_of_two_dist hab (hp.1.trans hq.1.symm) (hp.2.trans hq.2.symm) ?_
    have hpq := decide_eq_decide.1 hpq
    by_cases h0 : 0 ≤ cr a b p
    · exact mul_nonneg h0 (hpq.1 h0)
    · exact (mul_pos_of_neg_of_neg (not_le.1 h0) (not_le.1 fun h => h0 (hpq.2 h))).le
  rw [← card_image_of_injOn h3]; exact (card_le_univ _).trans (by decide)

/-- A set with few mutual distances is small. -/
theorem card_le_of_distances (S : Finset ℂ) (D : Finset ℝ)
    (h : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → dist x y ∈ D) : S.card ≤ 2 + 2 * D.card ^ 2 := by
  by_cases h1 : S.card ≤ 1
  · omega
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 (not_le.1 h1)
  have h2 : ((S.erase a).erase b).card ≤ 2 * (D ×ˢ D).card := by
    refine card_le_mul_card_image_of_maps_to (f := fun p => (dist p a, dist p b)) ?_ 2 ?_
    · intro p hp
      rw [mem_erase, mem_erase] at hp
      exact (mem_product.2 ⟨h _ hp.2.2 _ ha hp.2.1, h _ hp.2.2 _ hb hp.1⟩)
    · intro c _
      refine two_circles hab _ (r := c.1) (s := c.2) fun p hp => ?_
      have := (mem_filter.1 hp).2
      exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
  rw [card_erase_of_mem (mem_erase.2 ⟨hab.symm, hb⟩), card_erase_of_mem ha, card_product] at h2
  rw [sq]; omega

/-! ### Combinatorial counting lemmas -/

section Comb
variable {α β : Type*}

/-- Inclusion-exclusion to second order. -/
theorem sum_card_le_biUnion (I : Finset β) (W : β → Finset α) (T : ℕ)
    (h : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (W i ∩ W j).card ≤ T) :
    ∑ i ∈ I, (W i).card ≤ (I.biUnion W).card + I.card ^ 2 * T := by
  induction I using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ih := ih fun i hi j hj => h i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)
    rw [sum_insert ha, biUnion_insert, card_insert_of_notMem ha]
    have h1 := card_union_add_card_inter (W a) (s.biUnion W)
    have h2 : (W a ∩ s.biUnion W).card ≤ s.card * T := by
      rw [inter_biUnion]
      refine card_biUnion_le_card_mul _ _ _ fun i hi => h a (mem_insert_self _ _) i
        (mem_insert_of_mem hi) ?_
      rintro rfl; exact ha hi
    nlinarith

/-- A maximal independent set for a relation of bounded symmetric degree. -/
theorem exists_indep_of_degree (S : Finset α) (R : α → α → Prop) (hR : ∀ x y, R x y → R y x)
    (k : ℕ) (hk : ∀ x ∈ S, (S.filter fun y => y ≠ x ∧ R x y).card ≤ k) :
    ∃ I ⊆ S, (∀ x ∈ I, ∀ y ∈ I, x ≠ y → ¬ R x y) ∧ S.card ≤ I.card * (k + 1) := by
  obtain ⟨I, hI, hmax⟩ := exists_max_image
    (S.powerset.filter fun I => ∀ x ∈ I, ∀ y ∈ I, x ≠ y → ¬ R x y) card
    ⟨∅, by simp⟩
  simp only [mem_filter, mem_powerset] at hI hmax
  refine ⟨I, hI.1, hI.2, ?_⟩
  have : S ⊆ I.biUnion fun x => insert x (S.filter fun y => y ≠ x ∧ R x y) := by
    intro y hy
    by_contra hc
    simp only [mem_biUnion, mem_insert, mem_filter, not_exists, not_and, not_or] at hc
    have hyI : y ∉ I := fun h => (hc y h).1 rfl
    have := hmax (insert y I) ⟨insert_subset hy hI.1, ?_⟩
    · rw [card_insert_of_notMem hyI] at this; omega
    · intro a ha b hb hab
      rcases mem_insert.1 ha with rfl | ha <;> rcases mem_insert.1 hb with rfl | hb
      · exact absurd rfl hab
      · exact fun h => (hc b hb).2 hy hab (hR _ _ h)
      · exact fun h => (hc a (by assumption)).2 hy hab.symm h
      · exact hI.2 a (by assumption) b hb hab
  refine (card_le_card this).trans (card_biUnion_le_card_mul _ _ _ fun x hx => ?_)
  exact (card_insert_le _ _).trans (Nat.add_le_add_right (hk x (hI.1 hx)) 1)

/-- An independent set for a relation with few related ordered pairs. -/
theorem exists_indep_of_edges (S : Finset α) (R : α → α → Prop) (E : ℕ)
    (hE : ∑ x ∈ S, (S.filter fun y => y ≠ x ∧ R x y).card ≤ E) :
    ∃ I ⊆ S, (∀ x ∈ I, ∀ y ∈ I, x ≠ y → ¬ R x y) ∧ S.card ^ 2 ≤ I.card * (8 * E + 2 * S.card) := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, by simp⟩
  have hp := hne.card_pos
  let R' : α → α → Prop := fun x y => R x y ∨ R y x
  let dg : α → ℕ := fun x => (S.filter fun y => y ≠ x ∧ R' x y).card
  have h1 : ∑ x ∈ S, dg x ≤ 2 * E := by
    have h2 : ∑ x ∈ S, (S.filter fun y => y ≠ x ∧ R y x).card
        = ∑ x ∈ S, (S.filter fun y => y ≠ x ∧ R x y).card := by
      simp only [card_filter]
      rw [sum_comm]
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by simp only [ne_comm]
    calc ∑ x ∈ S, dg x ≤ ∑ x ∈ S, ((S.filter fun y => y ≠ x ∧ R x y).card
          + (S.filter fun y => y ≠ x ∧ R y x).card) := by
          refine sum_le_sum fun x _ => (card_le_card ?_).trans (card_union_le _ _)
          intro y hy
          simp only [mem_filter, mem_union, R'] at hy ⊢
          tauto
      _ ≤ 2 * E := by rw [sum_add_distrib, h2]; omega
  set k := 4 * E / S.card
  set L := S.filter fun x => dg x ≤ k
  have hL : S.card ≤ 2 * L.card := by
    have h3 := card_filter_add_card_filter_not (s := S) (fun x => dg x ≤ k)
    set B := S.filter fun x => ¬ dg x ≤ k
    have h4 : B.card * (k + 1) ≤ 2 * E := by
      rw [← smul_eq_mul, ← sum_const]
      refine (sum_le_sum fun x hx => ?_).trans ((sum_le_sum_of_subset (filter_subset _ _)).trans h1)
      have := (mem_filter.1 hx).2; omega
    have h5 : 4 * E < S.card * (k + 1) := Nat.lt_mul_div_succ _ hp
    have h6 : 2 * B.card ≤ S.card := by
      by_contra hc
      push Not at hc
      have := Nat.mul_le_mul_right (k + 1) hc.le
      nlinarith
    change L.card + B.card = S.card at h3
    omega
  obtain ⟨I, hI, hind, hc⟩ := exists_indep_of_degree L R' (fun x y h => h.symm) k fun x hx =>
    le_trans (card_le_card fun y hy => by
      simp only [mem_filter] at hy ⊢; exact ⟨(mem_filter.1 hy.1).1, hy.2⟩) (mem_filter.1 hx).2
  refine ⟨I, hI.trans (filter_subset _ _), fun x hx y hy hxy h => hind x hx y hy hxy (Or.inl h), ?_⟩
  have h7 : S.card * k ≤ 4 * E := Nat.mul_div_le _ _
  calc S.card ^ 2 = S.card * S.card := sq _
    _ ≤ S.card * (2 * (I.card * (k + 1))) := Nat.mul_le_mul_left _ (by omega)
    _ = I.card * (2 * (S.card * k) + 2 * S.card) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

/-- A point of a nonempty index set where the value is at least the average. -/
theorem exists_mul_le_of_sum (S : Finset α) (f : α → ℕ) (c T : ℕ) (hT : T ≤ ∑ x ∈ S, f x)
    (hS : S.card ≤ c) (hT0 : 0 < T) : ∃ x ∈ S, T ≤ c * f x := by
  by_contra hc
  push Not at hc
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp at hT; omega
  have : ∑ x ∈ S, c * f x < ∑ _x ∈ S, T := sum_lt_sum_of_nonempty hne hc
  rw [← mul_sum, sum_const, smul_eq_mul] at this
  nlinarith [Nat.mul_le_mul_left c hT, Nat.mul_le_mul_right T hS]

end Comb

end

end Erdos132RareDistances
