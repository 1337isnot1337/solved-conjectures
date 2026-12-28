import Conjectures.HomomorphismThresholdPositivity.Template
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.FieldSimp

/-!
# Shift graphs with a phase

The host graphs of the written proof use Kneser graphs, whose chromatic number is a theorem of
Lovász. Here shift graphs on increasing `r`-tuples take their place. Their chromatic number is
unbounded by Ramsey's theorem. A labelling `h` of the integers marks those with label `0`. A tuple
is related to `h` if the last mark up to its centre is at an even distance, and no mark follows
soon after the centre. An odd shift changes the parity, so two tuples related to the same `h` are
not joined by a short walk of odd length. Each tuple is related to at least a quarter of all
labellings.
-/

namespace HomomorphismThresholdPositivity

open Finset SimpleGraph

/-- The shift graph on the increasing `r`-tuples below `N`. -/
abbrev shiftGraph (r N : ℕ) : SimpleGraph (Tup r N) :=
  windowGraph (⊤ : SimpleGraph (Fin 2)) (fun i => (i : ℕ)) r N

/-- Shift graphs have unbounded chromatic number. -/
theorem exists_not_colorable {r : ℕ} (hr : 0 < r) (s : ℕ) :
    ∃ N, ¬ (shiftGraph r N).Colorable s := by
  obtain ⟨N, hN⟩ := exists_twins (r := r) (W := Fin (s + 1)) (a := fun i => (i : ℕ)) (R := s + r)
    Fin.val_injective (fun v => by have := v.2; omega) 1
  refine ⟨N, fun ⟨c⟩ => ?_⟩
  obtain ⟨z, hz, h⟩ := hN (Fin s) c fun z hz => by
    obtain ⟨u, v, huv, h⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun v : Fin (s + 1) => c (twin z hz (v : ℕ) (by have := v.2; omega))) (by simp)
    exact ⟨u, v, huv, h⟩
  exact c.valid (windowGraph_adj hr (u := 0) (v := 1) (by simp) (by simp) hz _ _ (by simp)) h

/-- The end of a walk of length `n` in a shift graph is the start shifted by some `δ` of the
parity of `n`. -/
theorem shift_walk {r N : ℕ} {x y : Tup r N} (w : (shiftGraph r N).Walk x y) :
    ∃ δ : ℤ, |δ| ≤ w.length ∧ (Even δ ↔ Even w.length) ∧
      ∀ p q : Fin r, w.length ≤ (p : ℕ) → p + w.length < r → (q : ℤ) = p + δ → y.1 p = x.1 q := by
  have hA : ∀ u : Fin 2, (u : ℕ) ≤ 1 := fun u => by omega
  obtain ⟨l, h1, h2, h3⟩ := walk_shift hA w
  refine ⟨_, by simpa [h2] using abs_sum_diff_le hA l, ?_, by simpa using h3⟩
  rw [← h2]
  clear h2 h3
  induction l with
  | nil => simp
  | cons q l ih =>
    have h4 := ih fun q hq => h1 q (by simp [hq])
    have h5 : q.1 ≠ q.2 := by simpa using h1 q (by simp)
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [Int.even_add, h4, Nat.even_add_one]
    have : ¬ Even (diff (fun i : Fin 2 => (i : ℕ)) q) := by
      have := fun h => h5 (Fin.ext h)
      rw [Int.even_iff, diff]
      omega
    tauto

/-! ## The phase -/

/-- The labelling `h` has label `0` at the entry `c - 2j` of `x` and at no later entry up to
`c + L`, where `c = 2J + L` is the centre. -/
def PhaseAt {N Q J L : ℕ} (x : Tup (2 * J + 3 * L + 1) N) (h : Fin N → Fin (Q + 1)) (j : ℕ) :
    Prop :=
  ∀ p : Fin (2 * J + 3 * L + 1), ((p : ℕ) + 2 * j = 2 * J + L → h (x.1 p) = 0) ∧
    (2 * J + L < (p : ℕ) + 2 * j → (p : ℕ) ≤ 2 * J + 2 * L → h (x.1 p) ≠ 0)

/-- The last mark up to the centre of `x` is at an even distance less than `2J`, and there is no
mark among the `L` entries after the centre. -/
def Phase {N Q J L : ℕ} (x : Tup (2 * J + 3 * L + 1) N) (h : Fin N → Fin (Q + 1)) : Prop :=
  ∃ j < J, PhaseAt x h j

variable {N Q J L : ℕ}

/-- Two tuples in phase with one labelling are not joined by an odd walk of length at most `L`. -/
theorem Phase.lt_length {x x' : Tup (2 * J + 3 * L + 1) N} {h : Fin N → Fin (Q + 1)}
    (hx : Phase x h) (hx' : Phase x' h) (w : (shiftGraph (2 * J + 3 * L + 1) N).Walk x x')
    (hw : Odd w.length) : L < w.length := by
  by_contra hL
  obtain ⟨δ, h1, h2, h3⟩ := shift_walk w
  obtain ⟨j, hj, hx⟩ := hx
  obtain ⟨j', hj', hx'⟩ := hx'
  rw [abs_le] at h1
  have hodd : ¬ Even δ := fun h => Nat.not_even_iff_odd.2 hw (h2.1 h)
  rw [Int.even_iff] at hodd
  generalize w.length = n at *
  obtain ⟨m, hm⟩ : ∃ m, m + 2 * j = 2 * J + L := ⟨2 * J + L - 2 * j, by omega⟩
  obtain ⟨m', hm'⟩ : ∃ m, m + 2 * j' = 2 * J + L := ⟨2 * J + L - 2 * j', by omega⟩
  rcases lt_trichotomy (m : ℤ) (m' + δ) with hlt | heq | hgt
  · obtain ⟨q, hq⟩ := Int.eq_ofNat_of_zero_le (a := m' + δ) (by omega)
    have h4 := h3 ⟨m', by omega⟩ ⟨q, by omega⟩ (by simp only; omega) (by simp only; omega)
      (by simp only; omega)
    refine (hx ⟨q, by omega⟩).2 (by simp only; omega) (by simp only; omega) ?_
    rw [← h4]
    exact (hx' _).1 hm'
  · omega
  · obtain ⟨p, hp⟩ := Int.eq_ofNat_of_zero_le (a := m - δ) (by omega)
    have h4 := h3 ⟨p, by omega⟩ ⟨m, by omega⟩ (by simp only; omega) (by simp only; omega)
      (by simp only; omega)
    refine (hx' ⟨p, by omega⟩).2 (by simp only; omega) (by simp only; omega) ?_
    rw [h4]
    exact (hx _).1 hm

open Classical in
/-- The number of labellings with a given last mark. -/
theorem card_phaseAt (x : Tup (2 * J + 3 * L + 1) N) {j : ℕ} (hj : j < J) :
    ((univ.filter fun h : Fin N → Fin (Q + 1) => PhaseAt x h j).card : ℝ) =
      (Q + 1 : ℝ) ^ N * (1 / (Q + 1) * (1 - 1 / (Q + 1)) ^ (2 * j + L)) := by
  have hQ : (Q + 1 : ℝ) ≠ 0 := by positivity
  let m : Fin (2 * J + 3 * L + 1) := ⟨2 * J + L - 2 * j, by omega⟩
  let e : Fin (2 * J + 3 * L + 1) := ⟨2 * J + 2 * L, by omega⟩
  let I := (Ioc m e).image x.1
  have hI : I.card = 2 * j + L := by
    rw [card_image_of_injective _ x.2.injective, Fin.card_Ioc]
    simp only [m, e]
    omega
  have hmI : x.1 m ∉ I := by
    intro h
    obtain ⟨p, hp, hpm⟩ := mem_image.1 h
    rw [x.2.injective hpm] at hp
    simp at hp
  let A : Fin N → Finset (Fin (Q + 1)) := fun i =>
    if i = x.1 m then {0} else if i ∈ I then {0}ᶜ else univ
  have h1 : (univ.filter fun h : Fin N → Fin (Q + 1) => PhaseAt x h j) =
      Fintype.piFinset A := by
    ext h
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, A]
    constructor
    · intro hp i
      split_ifs with h1 h2
      · rw [mem_singleton, h1]
        exact (hp m).1 (by simp only [m]; omega)
      · obtain ⟨p, hp', rfl⟩ := mem_image.1 h2
        rw [mem_Ioc, Fin.lt_def, Fin.le_def] at hp'
        simp only [m, e] at hp'
        simpa using (hp p).2 (by omega) (by omega)
      · exact mem_univ _
    · intro hi p
      constructor
      · intro hp
        have h2 : p = m := Fin.ext (by simp only [m]; omega)
        have h3 := hi (x.1 p)
        rw [ite_eq_left (congrArg _ h2), mem_singleton] at h3
        exact h3
      · intro hp hp'
        have h2 : p ∈ Ioc m e := by
          rw [mem_Ioc, Fin.lt_def, Fin.le_def]
          simp only [m, e]
          omega
        have h4 : x.1 p ∈ I := mem_image_of_mem _ h2
        have h3 := hi (x.1 p)
        rw [ite_eq_right (fun h : x.1 p = x.1 m => hmI (h ▸ h4)), ite_eq_left h4] at h3
        simpa using h3
  have h2 : ∀ i, ((A i).card : ℝ) = (Q + 1) * ((if i = x.1 m then 1 / (Q + 1 : ℝ) else 1) *
      (if i ∈ I then 1 - 1 / (Q + 1 : ℝ) else 1)) := by
    intro i
    simp only [A]
    split_ifs with h1 h2 h2
    · exact absurd h2 (h1 ▸ hmI)
    · simp [hQ]
    · rw [card_compl, Fintype.card_fin, card_singleton]
      push_cast
      field_simp
      ring
    · simp
  rw [h1, Fintype.card_piFinset, Nat.cast_prod, prod_congr rfl fun i _ => h2 i, prod_mul_distrib,
    prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, prod_ite_eq' univ (x.1 m),
    ite_eq_left (mem_univ _)]
  congr 2
  rw [← hI, ← prod_const, prod_ite_mem, univ_inter]

/-- The numerical estimate for the density of the phase relation. -/
theorem exists_phase_parameters (L : ℕ) : ∃ Q J : ℕ, (1 / 4 : ℝ) ≤
    ∑ j ∈ range J, 1 / (Q + 1 : ℝ) * (1 - 1 / (Q + 1 : ℝ)) ^ (2 * j + L) := by
  let Q := 3 * L + 2
  let ρ : ℝ := 1 - 1 / (Q + 1 : ℝ)
  have hQ : (0 : ℝ) < Q + 1 := by positivity
  have hi : 1 / (Q + 1 : ℝ) ≤ 1 := by
    rw [div_le_one hQ]
    have : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
    linarith
  have hi' : 0 < 1 / (Q + 1 : ℝ) := by positivity
  have h0 : 0 ≤ ρ := by simp only [ρ]; linarith
  have h1 : ρ < 1 := by simp only [ρ]; linarith
  obtain ⟨J, hJ⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / 4 by norm_num)
    (show ρ ^ 2 < 1 by nlinarith)
  refine ⟨Q, J, ?_⟩
  have hL : 2 / 3 ≤ ρ ^ L := by
    have h2 := one_add_mul_le_pow (a := -(1 / (Q + 1 : ℝ))) (by linarith) L
    have h3 : (L : ℝ) * (1 / (Q + 1 : ℝ)) ≤ 1 / 3 := by
      rw [mul_one_div, div_le_iff₀ hQ]
      simp only [Q]
      push_cast
      linarith
    have h4 : 1 + -(1 / (Q + 1 : ℝ)) = ρ := by simp only [ρ]; ring
    rw [h4] at h2
    linarith
  have hgeom := geom_sum_mul_neg (ρ ^ 2) J
  have hG : 0 ≤ ∑ j ∈ range J, (ρ ^ 2) ^ j := sum_nonneg fun j _ => by positivity
  have h5 : 1 - ρ ^ 2 ≤ 2 * (1 / (Q + 1 : ℝ)) := by
    simp only [ρ]
    nlinarith
  have h6 : 3 / 8 ≤ 1 / (Q + 1 : ℝ) * ∑ j ∈ range J, (ρ ^ 2) ^ j := by
    have := mul_le_mul_of_nonneg_left h5 hG
    linarith
  have h7 : ∑ j ∈ range J, 1 / (Q + 1 : ℝ) * ρ ^ (2 * j + L) =
      (1 / (Q + 1 : ℝ) * ∑ j ∈ range J, (ρ ^ 2) ^ j) * ρ ^ L := by
    rw [mul_sum, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [pow_add, pow_mul]
    ring
  change 1 / 4 ≤ ∑ j ∈ range J, 1 / (Q + 1 : ℝ) * ρ ^ (2 * j + L)
  rw [h7]
  nlinarith

open Classical in
/-- At least a quarter of all labellings are in phase with a given tuple. -/
theorem card_phase (x : Tup (2 * J + 3 * L + 1) N) (hQJ : (1 / 4 : ℝ) ≤
    ∑ j ∈ range J, 1 / (Q + 1 : ℝ) * (1 - 1 / (Q + 1 : ℝ)) ^ (2 * j + L)) :
    Fintype.card (Fin N → Fin (Q + 1)) ≤
      4 * (univ.filter fun h : Fin N → Fin (Q + 1) => Phase x h).card := by
  have h1 : ((range J).biUnion fun j => univ.filter fun h : Fin N → Fin (Q + 1) =>
      PhaseAt x h j) ⊆ univ.filter fun h => Phase x h := by
    intro h hh
    obtain ⟨j, hj, h2⟩ := mem_biUnion.1 hh
    exact mem_filter.2 ⟨mem_univ _, j, mem_range.1 hj, (mem_filter.1 h2).2⟩
  have h2 := card_le_card h1
  have hdis : ∀ i < J, ∀ j < J, i < j → ∀ h : Fin N → Fin (Q + 1), PhaseAt x h i →
      ¬ PhaseAt x h j := by
    intro i hi j hj hij h h3 h4
    have h5 := (h3 ⟨2 * J + L - 2 * i, by omega⟩).1 (by simp only; omega)
    exact (h4 ⟨2 * J + L - 2 * i, by omega⟩).2 (by simp only; omega) (by simp only; omega) h5
  rw [card_biUnion] at h2
  swap
  · intro i hi j hj hij
    rw [coe_range, Set.mem_Iio] at hi hj
    refine disjoint_left.2 fun h h3 h4 => ?_
    rcases lt_or_gt_of_ne hij with hl | hl
    · exact hdis i hi j hj hl h (mem_filter.1 h3).2 (mem_filter.1 h4).2
    · exact hdis j hj i hi hl h (mem_filter.1 h4).2 (mem_filter.1 h3).2
  have h3 : ((∑ j ∈ range J, (univ.filter fun h : Fin N → Fin (Q + 1) =>
      PhaseAt x h j).card : ℕ) : ℝ) = (Q + 1 : ℝ) ^ N *
        ∑ j ∈ range J, 1 / (Q + 1 : ℝ) * (1 - 1 / (Q + 1 : ℝ)) ^ (2 * j + L) := by
    rw [Nat.cast_sum, mul_sum]
    exact sum_congr rfl fun j hj => card_phaseAt x (mem_range.1 hj)
  have h4 : ((Q + 1 : ℝ) ^ N) * (1 / 4) ≤
      ((univ.filter fun h : Fin N → Fin (Q + 1) => Phase x h).card : ℝ) :=
    (mul_le_mul_of_nonneg_left hQJ (by positivity)).trans (h3 ▸ Nat.cast_le.2 h2)
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have h5 : (((Q + 1) ^ N : ℕ) : ℝ) ≤
      ((4 * (univ.filter fun h : Fin N → Fin (Q + 1) => Phase x h).card : ℕ) : ℝ) := by
    push_cast
    linarith
  exact Nat.cast_le.1 h5

open Classical in
/-- For all `s` and `L` there is a finite graph `K` that is not `s`-colourable and a relation
between its vertices and a finite set `Y` such that every vertex is related to at least a quarter
of `Y`, and two vertices related to the same element of `Y` are not joined by a walk of odd length
at most `L`. In particular `K` has no odd closed walk of length at most `L`. -/
theorem exists_gadget (s L : ℕ) : ∃ (S Y : Type) (_ : Fintype S) (_ : Fintype Y)
    (K : SimpleGraph S) (R : S → Y → Prop), Nonempty Y ∧ ¬ K.Colorable s ∧ NoOdd K L ∧
      (∀ x x' y, R x y → R x' y → ∀ w : K.Walk x x', Odd w.length → L < w.length) ∧
      ∀ x, Fintype.card Y ≤ 4 * (univ.filter fun y => R x y).card := by
  obtain ⟨Q, J, hQJ⟩ := exists_phase_parameters L
  obtain ⟨N, hN⟩ := exists_not_colorable (r := 2 * J + 3 * L + 1) (by omega) s
  have hcard := fun x : Tup (2 * J + 3 * L + 1) N => card_phase x hQJ
  refine ⟨_, Fin N → Fin (Q + 1), inferInstance, inferInstance, shiftGraph (2 * J + 3 * L + 1) N,
    Phase, inferInstance, hN, fun x w hw => ?_,
    fun x x' y hx hx' w hw => hx.lt_length hx' w hw, hcard⟩
  have h1 : 0 < Fintype.card (Fin N → Fin (Q + 1)) := Fintype.card_pos
  obtain ⟨y, hy⟩ := card_pos.1 (show 0 < (univ.filter fun h : Fin N → Fin (Q + 1) =>
    Phase x h).card by have := hcard x; omega)
  exact (mem_filter.1 hy).2.lt_length (mem_filter.1 hy).2 w hw

end HomomorphismThresholdPositivity
