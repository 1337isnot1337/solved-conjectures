import Conjectures.HomomorphismThresholdPositivity.Sparse

/-!
# A sparse graph with a dense relation

For all `s`, `L` and `δ > 0` there is a graph without four-cycles that is not `s`-colourable, and a
relation between its vertices and a finite set `Y`, such that every vertex is related to at least
`(1/2 - δ) |Y|` elements of `Y`, and two vertices related to the same element are not joined by a
walk of odd length at most `L`. It is built from a shift graph with a phase and the point-line
incidences of the affine plane over a prime field.
-/

namespace FoxWigdersonRemovalThresholds

open Finset SimpleGraph HomomorphismThresholdPositivity

/-- The density of the phase relation can be made close to `1/2`. -/
theorem exists_phase_density (L : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∃ Q J : ℕ, 1 / 2 - δ ≤
    ∑ j ∈ range J, 1 / (Q + 1 : ℝ) * (1 - 1 / (Q + 1 : ℝ)) ^ (2 * j + L) := by
  obtain ⟨Q, hQδ⟩ := exists_nat_ge (L / δ)
  rw [div_le_iff₀ hδ] at hQδ
  let ρ : ℝ := 1 - 1 / (Q + 1 : ℝ)
  have hQ : (0 : ℝ) < Q + 1 := by positivity
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hi : 1 / (Q + 1 : ℝ) ≤ 1 := by rw [div_le_one hQ]; linarith
  have hi' : 0 < 1 / (Q + 1 : ℝ) := by positivity
  have h0 : 0 ≤ ρ := by simp only [ρ]; linarith
  have h1 : ρ < 1 := by simp only [ρ]; linarith
  obtain ⟨J, hJ⟩ := exists_pow_lt_of_lt_one hδ (show ρ ^ 2 < 1 by nlinarith)
  refine ⟨Q, J, ?_⟩
  have hL : 1 - δ ≤ ρ ^ L := by
    have h2 := one_add_mul_le_pow (a := -(1 / (Q + 1 : ℝ))) (by linarith) L
    have h3 : (L : ℝ) * (1 / (Q + 1 : ℝ)) ≤ δ := by
      rw [mul_one_div, div_le_iff₀ hQ]
      nlinarith
    have h4 : 1 + -(1 / (Q + 1 : ℝ)) = ρ := by simp only [ρ]; ring
    rw [h4] at h2
    linarith
  have hgeom := geom_sum_mul_neg (ρ ^ 2) J
  have hG : 0 ≤ ∑ j ∈ range J, (ρ ^ 2) ^ j := sum_nonneg fun j _ => by positivity
  have h5 : 1 - ρ ^ 2 ≤ 2 * (1 / (Q + 1 : ℝ)) := by
    simp only [ρ]
    nlinarith
  have h6 : (1 - δ) / 2 ≤ 1 / (Q + 1 : ℝ) * ∑ j ∈ range J, (ρ ^ 2) ^ j := by
    have := mul_le_mul_of_nonneg_left h5 hG
    linarith
  have h7 : ∑ j ∈ range J, 1 / (Q + 1 : ℝ) * ρ ^ (2 * j + L) =
      (1 / (Q + 1 : ℝ) * ∑ j ∈ range J, (ρ ^ 2) ^ j) * ρ ^ L := by
    rw [mul_sum, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [pow_add, pow_mul]
    ring
  change 1 / 2 - δ ≤ ∑ j ∈ range J, 1 / (Q + 1 : ℝ) * ρ ^ (2 * j + L)
  rw [h7]
  have h8 : 0 ≤ 1 / (Q + 1 : ℝ) * ∑ j ∈ range J, (ρ ^ 2) ^ j := by positivity
  rcases le_total 1 δ with hδ1 | hδ1
  · have := mul_nonneg h8 (pow_nonneg h0 L)
    linarith
  · have := mul_le_mul h6 hL (by linarith) h8
    nlinarith

variable {N Q J L : ℕ}

open Classical in
/-- The share of the labellings in phase with a given tuple. -/
theorem card_phase_ge (x : Tup (2 * J + 3 * L + 1) N) {d : ℝ} (hQJ : d ≤
    ∑ j ∈ range J, 1 / (Q + 1 : ℝ) * (1 - 1 / (Q + 1 : ℝ)) ^ (2 * j + L)) :
    d * Fintype.card (Fin N → Fin (Q + 1)) ≤
      (univ.filter fun h : Fin N → Fin (Q + 1) => Phase x h).card := by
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
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  push_cast
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left hQJ (by positivity)).trans (h3 ▸ Nat.cast_le.2 h2)

/-! ## Removing the four-cycles -/

variable {S : Type} {k q : ℕ}

/-- The point of the plane that belongs to a vertex. -/
def planePoint (ι : S × Fin k → ZMod q) (a : S × Fin k × ZMod q) : ZMod q × ZMod q :=
  (ι (a.1, a.2.1), a.2.2)

/-- The vertices over `x` and `x'` are joined if `x` and `x'` are adjacent in `K` and their points
satisfy the incidence relation. -/
def planeGraph (K : SimpleGraph S) (ι : S × Fin k → ZMod q) : SimpleGraph (S × Fin k × ZMod q) where
  Adj a b := K.Adj a.1 b.1 ∧
    (planePoint ι a).2 + (planePoint ι b).2 = (planePoint ι a).1 * (planePoint ι b).1
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [add_comm, mul_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

variable {K : SimpleGraph S} {ι : S × Fin k → ZMod q}

theorem planePoint_injective (hι : Function.Injective ι) : Function.Injective (planePoint ι) := by
  rintro ⟨x, m, y⟩ ⟨x', m', y'⟩ h
  simp only [planePoint, Prod.mk.injEq] at h
  have := hι h.1
  simp only [Prod.mk.injEq] at this
  obtain ⟨rfl, rfl⟩ := this
  rw [h.2]

/-- Two vertices have at most one common neighbour. -/
theorem planeGraph_common [Fact q.Prime] (hι : Function.Injective ι)
    {a a' b b' : S × Fin k × ZMod q} (hne : a ≠ a') (h1 : (planeGraph K ι).Adj b a)
    (h2 : (planeGraph K ι).Adj b a') (h3 : (planeGraph K ι).Adj b' a)
    (h4 : (planeGraph K ι).Adj b' a') : b = b' := by
  have hp := planePoint_injective hι
  have h1 := h1.2
  have h2 := h2.2
  have h3 := h3.2
  have h4 := h4.2
  have hne' : planePoint ι a ≠ planePoint ι a' := fun h => hne (hp h)
  apply hp
  generalize planePoint ι a = A at *
  generalize planePoint ι a' = A' at *
  generalize planePoint ι b = B at *
  generalize planePoint ι b' = B' at *
  obtain ⟨x, y⟩ := A
  obtain ⟨x', y'⟩ := A'
  obtain ⟨u, v⟩ := B
  obtain ⟨u', v'⟩ := B'
  dsimp only at h1 h2 h3 h4
  have e : (u - u') * (x - x') = 0 := by linear_combination h2 - h1 + h3 - h4
  rcases mul_eq_zero.1 e with e | e
  · have hu : u = u' := sub_eq_zero.1 e
    subst hu
    exact Prod.ext rfl (by linear_combination h1 - h3)
  · have hx : x = x' := sub_eq_zero.1 e
    subst hx
    have hy : y = y' := by linear_combination h1 - h2
    exact absurd (by rw [hy]) hne'

/-- A colouring of the graph with few colours gives one of `K`. -/
theorem planeGraph_colorable [Fact q.Prime] (hι : Function.Injective ι) {M : ℕ}
    (hk : M ^ 2 * q < k ^ 2) (h : (planeGraph K ι).Colorable M) : K.Colorable M := by
  classical
  obtain ⟨φ⟩ := h
  have hq : 0 < q := (Fact.out : q.Prime).pos
  have hk0 : 0 < k := Nat.pos_of_ne_zero fun h => by simp [h] at hk
  have : Nonempty (Fin k × ZMod q) := ⟨⟨0, hk0⟩, 0⟩
  choose f hf using fun x : S => exists_popular fun b : Fin k × ZMod q => φ (x, b)
  refine ⟨Coloring.mk f fun {x x'} hx he => ?_⟩
  let B : S → Finset (Fin k × ZMod q) := fun x => univ.filter fun b => φ (x, b) = f x
  let P : S → Finset (ZMod q × ZMod q) := fun x => (B x).image fun b => planePoint ι (x, b)
  have hP : ∀ x, (P x).card = (B x).card := fun x =>
    card_image_of_injective _ fun b b' h => (Prod.mk.inj (planePoint_injective hι h)).2
  have h1 := card_mul_card_le (P x) (P x') (by
    intro p hp r hr he'
    obtain ⟨b, hb, rfl⟩ := mem_image.1 hp
    obtain ⟨b', hb', rfl⟩ := mem_image.1 hr
    have h2 : (planeGraph K ι).Adj (x, b) (x', b') := ⟨hx, he'⟩
    refine φ.valid h2 ?_
    rw [(mem_filter.1 hb).2, (mem_filter.1 hb').2, he])
  rw [hP, hP] at h1
  have h2 : ∀ x, k * q ≤ M * (B x).card := fun x => by
    have := hf x
    rwa [Fintype.card_prod, Fintype.card_fin, ZMod.card, Fintype.card_fin] at this
  have h3 : (k * q) * (k * q) ≤ M ^ 2 * q ^ 3 := by
    calc (k * q) * (k * q) ≤ (M * (B x).card) * (M * (B x').card) := Nat.mul_le_mul (h2 _) (h2 _)
      _ = M ^ 2 * ((B x).card * (B x').card) := by ring
      _ ≤ M ^ 2 * q ^ 3 := Nat.mul_le_mul_left _ h1
  have h4 : M ^ 2 * q * q ^ 2 < k ^ 2 * q ^ 2 := Nat.mul_lt_mul_of_pos_right hk (by positivity)
  nlinarith

open Classical in
/-- The gadget described at the top of the file. -/
theorem exists_sparse_gadget (s L : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 2) :
    ∃ (S Y : Type) (_ : Fintype S) (_ : Fintype Y) (K : SimpleGraph S) (R : S → Y → Prop),
      Nonempty Y ∧ ¬ K.Colorable s ∧ NoOdd K L ∧
      (∀ a a' b b', a ≠ a' → K.Adj b a → K.Adj b a' → K.Adj b' a → K.Adj b' a' → b = b') ∧
      (∀ x x' y, R x y → R x' y → ∀ w : K.Walk x x', Odd w.length → L < w.length) ∧
      ∀ x, (1 / 2 - δ) * Fintype.card Y ≤ (univ.filter fun y => R x y).card := by
  obtain ⟨Q, J, hQJ⟩ := exists_phase_density L hδ
  obtain ⟨N, hN⟩ := exists_not_colorable (r := 2 * J + 3 * L + 1) (by omega) s
  set r := 2 * J + 3 * L + 1 with hr
  let c := Fintype.card (Tup r N)
  have hS : Nonempty (Tup r N) := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hN ⟨h.elim, fun {x} => h.elim x⟩
  have hc : 0 < c := Fintype.card_pos
  let k := 2 * s ^ 2 * c + 1
  obtain ⟨q, hq, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (c * k) (by positivity)
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨ι⟩ : Nonempty (Tup r N × Fin k ↪ ZMod q) := by
    rw [Function.Embedding.nonempty_iff_card_le, Fintype.card_prod, Fintype.card_fin, ZMod.card]
    exact hlt.le
  let R : Tup r N × Fin k × ZMod q → (Fin N → Fin (Q + 1)) → Prop := fun a h => Phase a.1 h
  have hR : ∀ x x' y, R x y → R x' y →
      ∀ w : (planeGraph (shiftGraph r N) ι).Walk x x', Odd w.length → L < w.length := by
    intro x x' y hx hx' w hw
    let π : planeGraph (shiftGraph r N) ι →g shiftGraph r N := ⟨Prod.fst, fun h => h.1⟩
    have := Phase.lt_length hx hx' (w.map π) (by rwa [Walk.length_map])
    rwa [Walk.length_map] at this
  have hdens : ∀ x, (1 / 2 - δ) * Fintype.card (Fin N → Fin (Q + 1)) ≤
      (univ.filter fun y => R x y).card := fun x => by convert card_phase_ge x.1 hQJ
  refine ⟨_, Fin N → Fin (Q + 1), inferInstance, inferInstance, planeGraph (shiftGraph r N) ι, R,
    inferInstance, fun h => hN (planeGraph_colorable ι.injective ?_ h), fun x w hw => ?_,
    fun a a' b b' hne h1 h2 h3 h4 => planeGraph_common ι.injective hne h1 h2 h3 h4, hR, hdens⟩
  · have h1 : s ^ 2 * q ≤ (2 * s ^ 2 * c) * k :=
      (Nat.mul_le_mul_left _ hle).trans (le_of_eq (by ring))
    have h2 : (2 * s ^ 2 * c) * k < k * k := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    rw [sq k]
    omega
  · have h1 : (0 : ℝ) < Fintype.card (Fin N → Fin (Q + 1)) := by
      exact_mod_cast Fintype.card_pos
    have h2 : (0 : ℝ) < (univ.filter fun y => R x y).card :=
      lt_of_lt_of_le (mul_pos (by linarith) h1) (hdens x)
    obtain ⟨y, hy⟩ := card_pos.1 (Nat.cast_pos.1 h2)
    exact hR x x y (mem_filter.1 hy).2 (mem_filter.1 hy).2 w hw

end FoxWigdersonRemovalThresholds
