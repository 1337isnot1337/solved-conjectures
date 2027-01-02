import Conjectures.Erdos132RareDistances.Labels
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Long edges, cores and irregular points

The long edges of `P` have lengths in a set `Λ` of the largest distances.  For each length we pass to
a subset in which every point has two neighbours at that length.  Most points see all their long
neighbours within a small angle.
-/

namespace Erdos132RareDistances

open Finset

noncomputable section
open Classical

/-- A finite partition of the unit disk into small cells. -/
theorem exists_cells {ε : ℝ} (hε : 0 < ε) : ∃ N : ℕ, ∃ c : ℂ → Fin N, ∀ u v, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
    c u = c v → dist u v < ε := by
  obtain ⟨t, -, ht, hcov⟩ := (isCompact_closedBall (0 : ℂ) 1).finite_cover_balls (half_pos hε)
  have h : ∀ u : ℂ, ∃ x : ht.toFinset, ‖u‖ ≤ 1 → dist u x < ε / 2 := by
    intro u
    have h0 : ∀ u : ℂ, ‖u‖ ≤ 1 → ∃ x ∈ t, dist u x < ε / 2 := by
      intro u hu
      have := hcov (mem_closedBall_zero_iff.2 hu)
      simpa only [Set.mem_iUnion, Metric.mem_ball, exists_prop] using this
    by_cases hu : ‖u‖ ≤ 1
    · obtain ⟨x, hx, hd⟩ := h0 u hu
      exact ⟨⟨x, ht.mem_toFinset.2 hx⟩, fun _ => hd⟩
    · obtain ⟨x, hx, -⟩ := h0 0 (by simp)
      exact ⟨⟨x, ht.mem_toFinset.2 hx⟩, fun h => absurd h hu⟩
  choose c hc using h
  refine ⟨_, fun u => ht.toFinset.equivFin (c u), fun u v hu hv huv => ?_⟩
  have h1 := hc u hu
  have h2 := hc v hv
  rw [← ht.toFinset.equivFin.injective huv] at h2
  linarith [dist_triangle_right u v (c u : ℂ)]

/-- Repeated removal of points with at most one neighbour at distance `d`. -/
theorem exists_core (d : ℝ) (hd : 0 < d) (S : Finset ℂ) : ∃ C ⊆ S, (∀ v ∈ C, 2 ≤ (nbr C d v).card) ∧
    (opairs S d).card + 2 * C.card ≤ (opairs C d).card + 2 * S.card := by
  induction hm : S.card generalizing S with
  | zero => exact ⟨S, Subset.rfl, by simp [card_eq_zero.1 hm], by omega⟩
  | succ m ih =>
    by_cases h : ∀ v ∈ S, 2 ≤ (nbr S d v).card
    · exact ⟨S, Subset.rfl, h, by omega⟩
    push Not at h
    obtain ⟨v, hv, hv1⟩ := h
    obtain ⟨C, hC, hC2, hC3⟩ := ih (S.erase v) (by rw [card_erase_of_mem hv, hm]; rfl)
    refine ⟨C, hC.trans (erase_subset _ _), hC2, ?_⟩
    have h1 : (opairs S d).card = (opairs (S.erase v) d).card + 2 * (nbr S d v).card := by
      rw [card_opairs, card_opairs, ← add_sum_erase _ _ hv]
      have e1 : ∀ x ∈ S.erase v, (nbr S d x).card = (nbr (S.erase v) d x).card + if dist v x = d then 1 else 0 := by
        intro x _
        have : nbr (S.erase v) d x = (nbr S d x).erase v := by
          ext y; simp only [nbr, mem_filter, mem_erase]; tauto
        rw [this]
        split_ifs with h0
        · have hm : v ∈ nbr S d x := mem_filter.2 ⟨hv, by rw [dist_comm]; exact h0⟩
          rw [card_erase_of_mem hm]; have := card_pos.2 ⟨v, hm⟩; omega
        · rw [erase_eq_of_notMem fun hm => h0 (by rw [dist_comm]; exact (mem_filter.1 hm).2)]; rfl
      rw [sum_congr rfl e1, sum_add_distrib, ← card_filter]
      have : (S.erase v).filter (fun x => dist v x = d) = nbr S d v := by
        ext y; simp only [nbr, mem_filter, mem_erase]
        refine ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨?_, h.1⟩, h.2⟩⟩
        rintro rfl; rw [dist_self] at h; exact hd.ne h.2
      rw [this]; ring
    omega

theorem card_le_of_semicomplete {α : Type*} (S : Finset α) (R : α → α → Prop) (k : ℕ)
    (h : ∀ x ∈ S, ∀ y ∈ S, R x y ∨ R y x) (hk : ∀ x ∈ S, (S.filter (R x)).card ≤ k) : S.card ≤ 2 * k := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  have h1 : ∑ x ∈ S, (S.filter (R x)).card = ∑ x ∈ S, (S.filter fun y => R y x).card := by
    simp only [card_filter]; rw [sum_comm]
  have h2 : ∑ x ∈ S, (S.filter (R x)).card ≤ S.card * k := by
    rw [← smul_eq_mul, ← sum_const]; exact sum_le_sum hk
  have h3 : S.card * S.card ≤ ∑ x ∈ S, ((S.filter (R x)).card + (S.filter fun y => R y x).card) := by
    rw [← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun x hx => (card_le_card fun y hy => ?_).trans (card_union_le _ _)
    simp only [mem_union, mem_filter]
    rcases h x hx y hy with h | h
    · exact Or.inl ⟨hy, h⟩
    · exact Or.inr ⟨hy, h⟩
  rw [sum_add_distrib, ← h1] at h3
  exact Nat.le_of_mul_le_mul_left (by nlinarith) hne.card_pos

/-- The long distances `Λ`, all in `[r, D]` with `D < 2 r`, and a bound for circles. -/
structure Long (P : Finset ℂ) (Λ : Finset ℝ) (r D : ℝ) (M : ℕ) : Prop where
  pos : 0 < r
  le : ∀ d ∈ Λ, r ≤ d ∧ d ≤ D
  mem : ∀ x ∈ P, ∀ y ∈ P, r ≤ dist x y → dist x y ∈ Λ
  half : D < 2 * r
  circ : ∀ e a, 0 < a → (P.filter fun p => dist p e = a).card ≤ M

/-- Few points have long distance to `y` and lie on a circle about another point. -/
theorem card_two_circles {Λ : Finset ℝ} {v y : ℂ} (hvy : v ≠ y) (S : Finset ℂ) (d : ℝ)
    (h : ∀ z ∈ S, dist z v = d ∧ dist z y ∈ Λ) : S.card ≤ 2 * Λ.card := by
  refine card_le_mul_card_image_of_maps_to (f := fun z => dist z y) (fun z hz => (h z hz).2) 2 fun l _ => ?_
  exact two_circles hvy _ (r := d) (s := l) fun p hp => ⟨(h p (mem_filter.1 hp).1).1, (mem_filter.1 hp).2⟩

/-- A family of cores: in `C d` every point has two neighbours at distance `d`. -/
structure Cores (P : Finset ℂ) (C : ℝ → Finset ℂ) : Prop where
  sub : ∀ d, C d ⊆ P
  two : ∀ d, ∀ v ∈ C d, 2 ≤ (nbr (C d) d v).card

section
variable {P : Finset ℂ} {Λ : Finset ℝ} {r D : ℝ} {M : ℕ} {C : ℝ → Finset ℂ}

theorem Long.card_core (hL : Long P Λ r D M) (hC : Cores P C) {d : ℝ} (hd : d ∈ Λ) (v : ℂ) :
    (nbr (C d) d v).card ≤ 8 * Λ.card := by
  have hd0 : 0 < d := hL.pos.trans_le (hL.le d hd).1
  have hy : ∀ x ∈ nbr (C d) d v, ∃ y ∈ C d, y ≠ v ∧ dist x y = d := by
    intro x hx
    have h2 := hC.two d x (mem_filter.1 hx).1
    obtain ⟨y, hy, hyv⟩ := exists_mem_ne (Nat.lt_of_succ_le h2) v
    exact ⟨y, (mem_filter.1 hy).1, hyv, (mem_filter.1 hy).2⟩
  choose! y hyC hyv hyd using hy
  have key : ∀ x ∈ nbr (C d) d v, ∀ z ∈ nbr (C d) d v, cr v x z * cr v x (y x) ≤ 0 → dist z (y x) ∈ Λ := by
    intro x hx z hz h
    refine hL.mem z (hC.sub _ (mem_filter.1 hz).1) _ (hC.sub _ (hyC x hx)) ((hL.le d hd).1.trans ?_)
    rw [← hyd x hx, dist_le_iff]
    have e1 := (mem_filter.1 hx).2.trans (mem_filter.1 hz).2.symm
    have e2 := (hyd x hx).trans (mem_filter.1 hx).2.symm
    have e3 := ne_iff_sq_pos.1 (hyv x hx)
    have e4 := ne_iff_sq_pos.1 (dist_pos.1 ((mem_filter.1 hx).2.symm ▸ hd0) : v ≠ x)
    rw [dist_eq_iff] at e1 e2
    unfold cr at h
    set a := x.re - v.re; set b := x.im - v.im
    set p := z.re - v.re; set q := z.im - v.im
    set s := (y x).re - v.re; set t := (y x).im - v.im
    have f1 : a ^ 2 + b ^ 2 = p ^ 2 + q ^ 2 := by simp only [a, b, p, q]; linarith
    have f2 : 2 * (a * s + b * t) = s ^ 2 + t ^ 2 := by simp only [a, b, s, t]; linarith
    have f3 : 0 < s ^ 2 + t ^ 2 := e3
    have f4 : 0 < a ^ 2 + b ^ 2 := by simp only [a, b]; linarith
    have g1 : p * s + q * t ≤ a * s + b * t := by
      have i1 : (a ^ 2 + b ^ 2) * (p * s + q * t) = (a * p + b * q) * (a * s + b * t) + (a * q - b * p) * (a * t - b * s) := by ring
      have i2 : a * p + b * q ≤ a ^ 2 + b ^ 2 := by nlinarith [sq_nonneg (a - p), sq_nonneg (b - q)]
      have i3 := mul_le_mul_of_nonneg_right i2 (by linarith : 0 ≤ a * s + b * t)
      exact le_of_mul_le_mul_left (by linarith) f4
    have j1 : (x.re - (y x).re) ^ 2 + (x.im - (y x).im) ^ 2 = a ^ 2 + b ^ 2 - 2 * (a * s + b * t) + (s ^ 2 + t ^ 2) := by
      simp only [a, b, s, t]; ring
    have j2 : (z.re - (y x).re) ^ 2 + (z.im - (y x).im) ^ 2 = p ^ 2 + q ^ 2 - 2 * (p * s + q * t) + (s ^ 2 + t ^ 2) := by
      simp only [p, q, s, t]; ring
    rw [j1, j2]; linarith
  have part : ∀ ε : ℝ, ((nbr (C d) d v).filter fun x => 0 ≤ ε * cr v x (y x)).card ≤ 2 * (2 * Λ.card) ∨ ε = 0 := by
    intro ε
    refine or_iff_not_imp_right.2 fun hε => card_le_of_semicomplete _ (fun x z => ε * cr v x z ≤ 0) _ ?_ ?_
    · intro x _ z _
      have : cr v z x = - cr v x z := by unfold cr; ring
      rw [this]
      rcases le_total (ε * cr v x z) 0 with h | h
      · exact Or.inl h
      · exact Or.inr (by linarith)
    · intro x hx
      obtain ⟨hx, hs⟩ := mem_filter.1 hx
      refine card_two_circles (hyv x hx).symm _ d fun z hz => ?_
      obtain ⟨hz, h⟩ := mem_filter.1 hz
      have hz := (mem_filter.1 hz).1
      refine ⟨by rw [dist_comm]; exact (mem_filter.1 hz).2, key x hx z hz ?_⟩
      have h1 := mul_nonpos_of_nonpos_of_nonneg h hs
      have h2 : 0 < ε ^ 2 := by positivity
      refine le_of_mul_le_mul_left ?_ h2
      linarith
  have h1 := (part 1).resolve_right one_ne_zero
  have h2 := (part (-1)).resolve_right (by norm_num)
  refine (card_le_card fun x hx => ?_).trans ((card_union_le _ _).trans (Nat.add_le_add h1 h2) |>.trans (by omega))
  simp only [mem_union, mem_filter, hx, true_and]
  rcases le_total 0 (cr v x (y x)) with h | h
  · left; linarith
  · right; linarith

/-- Edges of the union of the cores. -/
def CoreAdj (Λ : Finset ℝ) (C : ℝ → Finset ℂ) (p q : ℂ) : Prop :=
  dist p q ∈ Λ ∧ p ∈ C (dist p q) ∧ q ∈ C (dist p q)

theorem CoreAdj.symm {p q : ℂ} (h : CoreAdj Λ C p q) : CoreAdj Λ C q p := by
  unfold CoreAdj at h ⊢; rw [dist_comm q p]; exact ⟨h.1, h.2.2, h.2.1⟩

theorem Long.card_coreAdj (hL : Long P Λ r D M) (hC : Cores P C) (p : ℂ) :
    (P.filter (CoreAdj Λ C p)).card ≤ 8 * Λ.card ^ 2 := by
  have : P.filter (CoreAdj Λ C p) ⊆ Λ.biUnion fun d => nbr (C d) d p := by
    intro q hq
    have h := (mem_filter.1 hq).2
    exact mem_biUnion.2 ⟨_, h.1, mem_filter.2 ⟨h.2.2, rfl⟩⟩
  refine (card_le_card this).trans ((card_biUnion_le_card_mul _ _ _ fun d hd => hL.card_core hC hd p).trans ?_)
  apply le_of_eq; ring

/-- The unit vector from `p` to `q`. -/
def dir (p q : ℂ) : ℂ := ⟨(q.re - p.re) / dist p q, (q.im - p.im) / dist p q⟩

theorem dir_re {p q : ℂ} (h : p ≠ q) : dist p q * (dir p q).re = q.re - p.re :=
  mul_div_cancel₀ _ (dist_pos.2 h).ne'

theorem dir_im {p q : ℂ} (h : p ≠ q) : dist p q * (dir p q).im = q.im - p.im :=
  mul_div_cancel₀ _ (dist_pos.2 h).ne'

theorem dir_sq {p q : ℂ} (h : p ≠ q) : (dir p q).re ^ 2 + (dir p q).im ^ 2 = 1 := by
  have h0 := dist_pos.2 h
  have h1 := dist_sq p q
  simp only [dir, div_pow]
  rw [← add_div, div_eq_one_iff_eq (by positivity)]; linarith

theorem norm_eq_one_of_sq {u : ℂ} (h : u.re ^ 2 + u.im ^ 2 = 1) : ‖u‖ = 1 := by
  rw [Complex.norm_def, Complex.normSq_apply, ← sq, ← sq, h, Real.sqrt_one]

/-- All long neighbours are seen within a small angle. -/
def Regular (P : Finset ℂ) (r : ℝ) (p : ℂ) : Prop :=
  ∀ a ∈ P, ∀ b ∈ P, r ≤ dist p a → r ≤ dist p b → dist (dir p a) (dir p b) ≤ 1 / 100

/-- Two separated exposing normals leave room for a common third one. -/
theorem cone_aux {u v β β' : ℂ} (hu : u.re ^ 2 + u.im ^ 2 = 1) (hv : v.re ^ 2 + v.im ^ 2 = 1)
    (huv : 1 / 100 < dist u v) {m : ℝ} (hm : 0 < m) (h1 : m * β.re = u.re + v.re) (h2 : m * β.im = u.im + v.im)
    (hm2 : m ^ 2 = (u.re + v.re) ^ 2 + (u.im + v.im) ^ 2) (hβ : dist β β' < 1 / 200) {x y : ℝ}
    (hw1 : x * u.re + y * u.im < 0) (hw2 : x * v.re + y * v.im < 0) : x * β'.re + y * β'.im < 0 := by
  have main : ∀ u v : ℂ, u.re ^ 2 + u.im ^ 2 = 1 → v.re ^ 2 + v.im ^ 2 = 1 → 1 / 100 < dist u v →
      m * β.re = u.re + v.re → m * β.im = u.im + v.im → m ^ 2 = (u.re + v.re) ^ 2 + (u.im + v.im) ^ 2 →
      x * u.re + y * u.im < 0 → x * v.re + y * v.im < 0 → 0 ≤ u.re * v.im - u.im * v.re →
      x * β'.re + y * β'.im < 0 := by
    intro u v hu hv huv h1 h2 hm2 hw1 hw2 hpos
    set δ := u.re * v.im - u.im * v.re with hδ
    have hd2 : dist u v ^ 2 = (u.re - v.re) ^ 2 + (u.im - v.im) ^ 2 := dist_sq _ _
    have e1 : (m * dist u v) ^ 2 = (2 * δ) ^ 2 := by
      rw [mul_pow, hm2, hd2, hδ]
      have a1 : (u.re + v.re) ^ 2 + (u.im + v.im) ^ 2 = 2 + 2 * (u.re * v.re + u.im * v.im) := by linear_combination hu + hv
      have a2 : (u.re - v.re) ^ 2 + (u.im - v.im) ^ 2 = 2 - 2 * (u.re * v.re + u.im * v.im) := by linear_combination hu + hv
      rw [a1, a2]
      linear_combination (-4 * (v.re ^ 2 + v.im ^ 2)) * hu - 4 * hv
    have e2 : m * dist u v = 2 * δ := (sq_eq_sq₀ (by positivity) (by linarith)).1 e1
    have hδm : m / 200 < δ := by linarith [mul_lt_mul_of_pos_left huv hm]
    have small : ∀ w : ℂ, w.re ^ 2 + w.im ^ 2 = 1 →
        |(β'.re - β.re) * w.im - (β'.im - β.im) * w.re| < 1 / 200 := by
      intro w hw
      refine abs_lt_of_sq_lt_sq ?_ (by norm_num)
      have b1 : dist β β' ^ 2 < (1 / 200) ^ 2 := by
        exact pow_lt_pow_left₀ hβ dist_nonneg two_ne_zero
      rw [dist_sq] at b1
      have b2 := sq_nonneg ((β'.re - β.re) * w.re + (β'.im - β.im) * w.im)
      have b3 : ((β'.re - β.re) * w.im - (β'.im - β.im) * w.re) ^ 2
          + ((β'.re - β.re) * w.re + (β'.im - β.im) * w.im) ^ 2
          = (β.re - β'.re) ^ 2 + (β.im - β'.im) ^ 2 := by
        linear_combination ((β.re - β'.re) ^ 2 + (β.im - β'.im) ^ 2) * hw
      linarith
    have s1 := (abs_lt.1 (small v hv)).1
    have s2 := (abs_lt.1 (small u hu)).2
    have p1 : 0 < m * (β'.re * v.im - β'.im * v.re) := by
      have : m * (β.re * v.im - β.im * v.re) = δ := by linear_combination v.im * h1 - v.re * h2
      linarith [mul_lt_mul_of_pos_left s1 hm]
    have p2 : 0 < m * (u.re * β'.im - u.im * β'.re) := by
      have : m * (u.re * β.im - u.im * β.re) = δ := by linear_combination u.re * h2 - u.im * h1
      linarith [mul_lt_mul_of_pos_left s2 hm]
    have p1 := pos_of_mul_pos_right p1 hm.le
    have p2 := pos_of_mul_pos_right p2 hm.le
    have q1 := mul_neg_of_pos_of_neg p1 hw1
    have q2 := mul_neg_of_pos_of_neg p2 hw2
    have : δ * (x * β'.re + y * β'.im) < 0 := by
      have : δ * (x * β'.re + y * β'.im) = (β'.re * v.im - β'.im * v.re) * (x * u.re + y * u.im)
        + (u.re * β'.im - u.im * β'.re) * (x * v.re + y * v.im) := by rw [hδ]; ring
      linarith
    exact (pos_iff_neg_of_mul_neg this).1 (by linarith [div_pos hm (by norm_num : (0:ℝ) < 200)])
  rcases le_total 0 (u.re * v.im - u.im * v.re) with h | h
  · exact main u v hu hv huv h1 h2 hm2 hw1 hw2 h
  · exact main v u hv hu (by rw [dist_comm]; exact huv) (by linarith) (by linarith) (by rw [hm2]; ring)
      hw2 hw1 (by linarith)

/-- Few points are irregular. -/
theorem exists_irregular_bound : ∃ c : ℕ, ∀ (P : Finset ℂ) (Λ : Finset ℝ) (r D : ℝ) (M : ℕ),
    Long P Λ r D M → (P.filter fun p => ¬ Regular P r p).card ≤ c * (16 * (Λ.card * M) + 2) := by
  obtain ⟨N, cell, hcell⟩ := exists_cells (show (0 : ℝ) < 1 / 200 by norm_num)
  refine ⟨N + 1, fun P Λ r D M hL => ?_⟩
  set S := P.filter fun p => ¬ Regular P r p
  have hw : ∀ p ∈ S, ∃ a b, a ∈ P ∧ b ∈ P ∧ r ≤ dist p a ∧ r ≤ dist p b ∧ 1 / 100 < dist (dir p a) (dir p b) := by
    intro p hp
    have := (mem_filter.1 hp).2
    unfold Regular at this; push Not at this
    obtain ⟨a, ha, b, hb, h1, h2, h3⟩ := this
    exact ⟨a, b, ha, hb, h1, h2, h3⟩
  choose! a b haP hbP ha hb hab using hw
  have hdeg : ∀ e ∈ P, (S.filter fun y => r ≤ dist y e).card ≤ Λ.card * M := by
    intro e he
    have : (S.filter fun y => r ≤ dist y e) ⊆ Λ.biUnion fun d => P.filter fun p => dist p e = d := by
      intro y hy
      obtain ⟨h1, h2⟩ := mem_filter.1 hy
      have h1 := (mem_filter.1 h1).1
      exact mem_biUnion.2 ⟨_, hL.mem y h1 e he h2, mem_filter.2 ⟨h1, rfl⟩⟩
    exact (card_le_card this).trans (card_biUnion_le_card_mul _ _ _ fun d hd =>
      hL.circ e d (hL.pos.trans_le (hL.le d hd).1))
  obtain ⟨I, hI, hind, hc⟩ := exists_indep_of_edges S (fun x y => r ≤ dist y (a x) ∨ r ≤ dist y (b x))
    (S.card * (2 * (Λ.card * M))) (by
      rw [← smul_eq_mul, ← sum_const]
      refine sum_le_sum fun x hx => (card_le_card fun y hy => ?_).trans ((card_union_le _ _).trans
        ((Nat.add_le_add (hdeg _ (haP x hx)) (hdeg _ (hbP x hx))).trans (by omega)))
      simp only [mem_union, mem_filter] at hy ⊢; exact hy.2.2.imp (fun h => ⟨hy.1, h⟩) fun h => ⟨hy.1, h⟩)
  rcases S.eq_empty_or_nonempty with h0 | hne
  · rw [h0]; simp
  have hIc : I.card ≤ N + 1 := by
    by_contra hlt
    push Not at hlt
    have hr := hL.pos
    have hne : ∀ x ∈ I, x ≠ a x ∧ x ≠ b x := fun x hx =>
      ⟨dist_pos.1 (hr.trans_le (ha x (hI hx))), dist_pos.1 (hr.trans_le (hb x (hI hx)))⟩
    have sgn : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → ∀ e : ℂ, x ≠ e → r ≤ dist x e → ¬ r ≤ dist y e →
        0 < (y.re - x.re) * (dir x e).re + (y.im - x.im) * (dir x e).im := by
      intro x _ y _ _ e hxe h1 h2
      have h3 := (dist_lt_iff y e x e).1 ((not_le.1 h2).trans_le h1)
      have h4 : 0 < dist x e * ((y.re - x.re) * (dir x e).re + (y.im - x.im) * (dir x e).im) := by
        have e1 := dir_re hxe; have e2 := dir_im hxe
        have : dist x e * ((y.re - x.re) * (dir x e).re + (y.im - x.im) * (dir x e).im)
          = (y.re - x.re) * (e.re - x.re) + (y.im - x.im) * (e.im - x.im) := by
          rw [← e1, ← e2]; ring
        rw [this]; nlinarith [sq_nonneg (y.re - x.re), sq_nonneg (y.im - x.im)]
      exact pos_of_mul_pos_right h4 dist_nonneg
    have sgn2 : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
        (x.re - y.re) * (dir x (a x)).re + (x.im - y.im) * (dir x (a x)).im < 0 ∧
        (x.re - y.re) * (dir x (b x)).re + (x.im - y.im) * (dir x (b x)).im < 0 := by
      intro x hx y hy hxy
      have := hind x hx y hy hxy
      push Not at this
      have h1 := sgn x hx y hy hxy _ (hne x hx).1 (ha x (hI hx)) (not_le.2 this.1)
      have h2 := sgn x hx y hy hxy _ (hne x hx).2 (hb x (hI hx)) (not_le.2 this.2)
      constructor <;> linarith
    let m : ℂ → ℝ := fun x => √(((dir x (a x)).re + (dir x (b x)).re) ^ 2 + ((dir x (a x)).im + (dir x (b x)).im) ^ 2)
    let β : ℂ → ℂ := fun x => ⟨((dir x (a x)).re + (dir x (b x)).re) / m x, ((dir x (a x)).im + (dir x (b x)).im) / m x⟩
    have hm2 : ∀ x, m x ^ 2 = ((dir x (a x)).re + (dir x (b x)).re) ^ 2 + ((dir x (a x)).im + (dir x (b x)).im) ^ 2 :=
      fun x => Real.sq_sqrt (by positivity)
    have hm : ∀ x ∈ I, 0 < m x := by
      intro x hx
      obtain ⟨y, hy, hyx⟩ := exists_mem_ne (show 1 < I.card by omega) x
      obtain ⟨h1, h2⟩ := sgn2 x hx y hy hyx.symm
      refine lt_of_le_of_ne (Real.sqrt_nonneg _) fun h0 => ?_
      have h3 := hm2 x
      rw [← h0] at h3
      have i1 : (dir x (a x)).re + (dir x (b x)).re = 0 := by nlinarith [sq_nonneg ((dir x (a x)).re + (dir x (b x)).re), sq_nonneg ((dir x (a x)).im + (dir x (b x)).im)]
      have i2 : (dir x (a x)).im + (dir x (b x)).im = 0 := by nlinarith [sq_nonneg ((dir x (a x)).re + (dir x (b x)).re), sq_nonneg ((dir x (a x)).im + (dir x (b x)).im)]
      rw [eq_neg_of_add_eq_zero_left i1, eq_neg_of_add_eq_zero_left i2] at h1
      linarith
    obtain ⟨x, hx, y, hy, hxy, hc⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
      (s := I) (t := (univ : Finset (Fin N))) (f := fun x => cell (β x)) (by rw [card_univ, Fintype.card_fin]; omega)
      (fun _ _ => mem_univ _)
    have hβ : ∀ x ∈ I, ‖β x‖ ≤ 1 := by
      intro x hx
      refine (norm_eq_one_of_sq ?_).le
      have := hm x hx
      simp only [β, div_pow]; rw [← add_div, ← hm2, div_self (by positivity)]
    have hd := hcell _ _ (hβ x hx) (hβ y hy) hc
    have c1 := cone_aux (β := β x) (β' := β x) (dir_sq (hne x hx).1) (dir_sq (hne x hx).2) (hab x (hI hx)) (hm x hx)
      (mul_div_cancel₀ _ (hm x hx).ne') (mul_div_cancel₀ _ (hm x hx).ne') (hm2 x) (by rw [dist_self]; norm_num)
      (sgn2 x hx y hy hxy).1 (sgn2 x hx y hy hxy).2
    have c2 := cone_aux (β := β y) (β' := β x) (dir_sq (hne y hy).1) (dir_sq (hne y hy).2) (hab y (hI hy)) (hm y hy)
      (mul_div_cancel₀ _ (hm y hy).ne') (mul_div_cancel₀ _ (hm y hy).ne') (hm2 y) (by rw [dist_comm]; exact hd)
      (sgn2 y hy x hx hxy.symm).1 (sgn2 y hy x hx hxy.symm).2
    linarith
  have hS := hne.card_pos
  have : S.card * S.card ≤ S.card * (I.card * (16 * (Λ.card * M) + 2)) := by
    rw [← sq]; exact hc.trans (le_of_eq (by ring))
  exact (Nat.le_of_mul_le_mul_left this hS).trans (Nat.mul_le_mul_right _ hIc)

end

end

end Erdos132RareDistances
