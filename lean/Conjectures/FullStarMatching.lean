import Conjectures.FullStarMatching.Period
import Conjectures.FullStarMatching.Extremizers
import Conjectures.FullStarMatching.PlaneCount
import Conjectures.FullStarMatching.ThreeLeaves
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Full stars with a bounded matching number

The full star on `t` leaves has a center `v` and a set `L` of `t` further points; its triples are
all `{v, x, y}` with `x ≠ y` in `L`. The number `E s q m` is the largest size of a triple system on
`m + s` points with no full star on `q + 1` leaves and no `s + 1` pairwise disjoint triples.

Main results, for `s ≥ 1` and `q ≥ 2`:

* `theorem_one_list`: for every `m`, `E s q m` is the largest value at `m` of the applicable members
  of `entries s q`, a computable finite set of rational quadratic polynomials with progressions of
  arguments. By `entries_attained` every value of an entry is the size of a construction.
* `theorem_one_formula`: above a computable threshold `E s q m` is a quadratic polynomial on each
  residue class, with common quadratic and linear coefficients and computable rational data.
* `theorem_two_slope`, `theorem_two_bounds`: the linear coefficient is the optimum of the linear
  programs (4), and the upper bounds (5). The period in `theorem_one_formula` is (6).
* `theorem_three_iff`, `theorem_three_plane`, `theorem_three_punctured`: equality in (5) for
  `s = r ^ 2` and `s = r ^ 2 - 1` with `q = r + 1`, `r ≥ 2`, is equivalent to the existence of an
  affine plane of order `r`; in that case the exact value (10) above the threshold.
* `theorem_four`, `theorem_four_bounds`: the case `q = 2`.
* `theorem_five_estimate`, `theorem_five_links`, `theorem_five_template`,
  `theorem_five_sizes_partial`: the quantitative form for `m ≥ 400 s ^ 3 q ^ 4`. The last theorem
  bounds the threshold and the number of entries. The bound for the number of bit
  operations is not formalized; `entries` as defined enumerates all triple systems up to
  `threshold s q` and does not meet that bound.
-/

namespace FullStarMatching

open Finset

variable {s q m r : ℕ}

/-! ### Theorem 1 -/

/-- The extremal number is the largest value of the applicable entries of the list. -/
theorem theorem_one_list (hs : 1 ≤ s) (hq : 2 ≤ q) (m : ℕ) :
    IsGreatest {v : ℚ | ∃ e ∈ entries s q, e.Applies m ∧ v = e.value m} (E s q m) := by
  constructor
  · obtain ⟨e, h1, h2, h3⟩ := exists_entry hs hq m
    exact ⟨e, h1, h2, h3.symm⟩
  · rintro v ⟨e, h1, h2, rfl⟩
    obtain ⟨H, h3, h4⟩ := entries_attained (by omega) h1 h2
    rw [← h4]; exact_mod_cast card_le_E (by simp) H h3

/-- Formula (1). The functions `threshold`, `period`, `slope` and `gam` are computable. -/
theorem theorem_one_formula (hs : 1 ≤ s) (hq : 2 ≤ q) (hm : threshold s q < m) :
    (E s q m : ℚ) = s * (q - 1) / (2 * q) * m ^ 2 + slope s q * m + gam s q (m % period s q) :=
  E_eq_quadratic hs hq hm

/-! ### Theorem 2 -/

/-- The linear coefficient is the largest optimum of the linear programs (4): letters `b a c` for
the ordered pairs of centers, a distribution `p` on words whose letter at each center is uniform,
and the largest `K_q`-free subgraphs `gVal b v` of the graphs (3). -/
theorem theorem_two_slope (hs : 1 ≤ s) (hq : 2 ≤ q) :
    IsGreatest {x : ℝ | ∃ (b : Fin s → Fin s → Fin q) (p : Word s q → ℝ),
      IsDist p ∧ x = ∑ v, p v * gVal b v} (slope s q) := by
  rw [slope_eq_rho hs hq]
  obtain ⟨b, p, -, h1, h2, -⟩ := exists_rho hs hq
  refine ⟨⟨b, p, h1, h2⟩, ?_⟩
  rintro x ⟨b, p, h, rfl⟩
  exact le_rho hs hq b h

/-- The upper bounds (5). -/
theorem theorem_two_bounds (hs : 1 ≤ s) (hq : 2 ≤ q) :
    slope s q ≤ min (SimpleGraph.turanNumber s (q - 1) : ℚ) ((q - 1) / q * (s.choose 2 : ℕ)) := by
  have h0 := slope_eq_rho hs hq
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  refine le_min ?_ ?_
  · have h := rho_le_turan hs hq
    rw [← h0] at h; exact_mod_cast h
  · have h := rho_le_pairs hs hq
    rw [← h0, show lam q = (q - 1) / q by rw [lam]; field_simp] at h
    exact_mod_cast h

/-! ### Theorem 3 -/

theorem one_le_of_plane_size (hr : 2 ≤ r) (hs : s = r ^ 2 ∨ s = r ^ 2 - 1) :
    1 ≤ s ∧ s ≤ r ^ 2 := by
  have := one_le_punctured hr
  rcases hs with rfl | rfl <;> omega

/-- The two bounds in (5) coincide for `s = r ^ 2` and `s = r ^ 2 - 1`. -/
theorem theorem_three_bounds (hr : 2 ≤ r) (hs : s = r ^ 2 ∨ s = r ^ 2 - 1) :
    (SimpleGraph.turanNumber s r : ℚ) = r / (r + 1) * (s.choose 2 : ℕ) := by
  have h1 : (SimpleGraph.turanNumber s r : ℝ) = planeSlope r s := by
    rw [planeSlope_eq]
    rcases hs with rfl | rfl
    exacts [turan_full hr, turan_punctured hr]
  rw [planeSlope] at h1
  apply Rat.cast_injective (α := ℝ)
  push_cast at h1 ⊢; exact h1

/-- The equivalence (9). -/
theorem theorem_three_iff (hr : 2 ≤ r) (hs : s = r ^ 2 ∨ s = r ^ 2 - 1) :
    slope s (r + 1) = r / (r + 1) * (s.choose 2 : ℕ) ↔
      ∃ L : Finset (Finset (Fin (r ^ 2))), IsAffinePlane r L := by
  obtain ⟨h1, h2⟩ := one_le_of_plane_size hr hs
  have h3 : slope s (r + 1) = r / (r + 1) * (s.choose 2 : ℕ) ↔
      rho s (r + 1) = lam (r + 1) * (s.choose 2 : ℕ) := by
    rw [← slope_eq_rho h1 (by omega), ← planeSlope_eq, planeSlope]
    exact ⟨fun h => by rw [h]; push_cast; rfl, fun h => Rat.cast_injective (α := ℝ) (by
      rw [h]; push_cast; rfl)⟩
  rw [h3]
  refine ⟨fun h => ?_, fun h => rho_of_plane hr h h1 h2⟩
  rcases hs with rfl | rfl
  exacts [plane_of_rho_full hr h, plane_of_rho_punctured hr h]

/-- Formula (10) for `s = r ^ 2`. -/
theorem theorem_three_plane {P : Type*} [Fintype P] (hr : 2 ≤ r) {L : Finset (Finset P)}
    (hL : IsAffinePlane r L) (hm : threshold (r ^ 2) (r + 1) < m) :
    (E (r ^ 2) (r + 1) m : ℚ) = (r ^ 2 : ℕ) * SimpleGraph.turanNumber m (r + 1) +
      r / (r + 1) * ((r ^ 2).choose 2 : ℕ) * m + (noncollinear L).card := by
  have hh := Nat.mod_lt m (show 0 < r + 1 by omega)
  have e := Nat.div_add_mod m (r + 1)
  have h := E_full hr (PlaneExists.of_plane hr hL) (k := m / (r + 1)) hh (by rw [e]; exact hm)
  rw [e, planeSlope, ← card_noncollinear hr hL] at h
  apply Rat.cast_injective (α := ℝ)
  push_cast at h ⊢; exact h

/-- Formula (10) for `s = r ^ 2 - 1`, with any point `o` removed from the plane. -/
theorem theorem_three_punctured {P : Type*} [Fintype P] [DecidableEq P] (hr : 2 ≤ r)
    {L : Finset (Finset P)} (hL : IsAffinePlane r L) (o : P)
    (hm : threshold (r ^ 2 - 1) (r + 1) < m) :
    (E (r ^ 2 - 1) (r + 1) m : ℚ) = (r ^ 2 - 1 : ℕ) * SimpleGraph.turanNumber m (r + 1) +
      r / (r + 1) * ((r ^ 2 - 1).choose 2 : ℕ) * m +
      ((noncollinear L).filter (o ∉ ·)).card +
      if 1 ≤ m % (r + 1) then
        ((r : ℚ) - 1) / 2 * max 0 ((r : ℚ) + 2 - 2 * (m % (r + 1) : ℕ)) else 0 := by
  have hh := Nat.mod_lt m (show 0 < r + 1 by omega)
  have e := Nat.div_add_mod m (r + 1)
  have h := E_punctured hr (PlaneExists.of_plane hr hL) (k := m / (r + 1)) hh (by rw [e]; exact hm)
  have hc : (((noncollinear L).filter (o ∉ ·)).card : ℝ) = puncturedTriples r := by
    rw [← card_noncollinear_punctured hr hL o]; congr!
  rw [e, planeSlope, ← hc, extra] at h
  apply Rat.cast_injective (α := ℝ)
  split_ifs at h ⊢ <;> (push_cast at h ⊢; exact h)

/-- The explicit constant in (10) for `s = r ^ 2`. -/
theorem theorem_three_constant {P : Type*} [Fintype P] (hr : 2 ≤ r) {L : Finset (Finset P)}
    (hL : IsAffinePlane r L) : ((noncollinear L).card : ℚ) =
      ((r ^ 2).choose 3 : ℕ) - (r + 1) * r * (r.choose 3 : ℕ) := by
  have h := card_noncollinear hr hL
  rw [planeTriples] at h; exact_mod_cast h

/-- The explicit constant in (10) for `s = r ^ 2 - 1`. -/
theorem theorem_three_constant_punctured {P : Type*} [Fintype P] [DecidableEq P] (hr : 2 ≤ r)
    {L : Finset (Finset P)} (hL : IsAffinePlane r L) (o : P) :
    (((noncollinear L).filter (o ∉ ·)).card : ℚ) = ((r ^ 2 - 1).choose 3 : ℕ) -
      (r + 1) * ((r - 1) * (r.choose 3 : ℕ) + ((r - 1).choose 3 : ℕ)) := by
  have h : (((noncollinear L).filter (o ∉ ·)).card : ℝ) = puncturedTriples r := by
    rw [← card_noncollinear_punctured hr hL o]; congr!
  rw [puncturedTriples] at h; exact_mod_cast h

/-- The remark after Theorem 3 for subsets of a plane. -/
theorem other_sizes_subset (hr : 2 ≤ r)
    (hp : ∃ L : Finset (Finset (Fin (r ^ 2))), IsAffinePlane r L) (hs : 1 ≤ s) (hsr : s ≤ r ^ 2) :
    slope s (r + 1) = r / (r + 1) * (s.choose 2 : ℕ) := by
  have h := rho_of_plane hr hp hs hsr
  rw [← slope_eq_rho hs (by omega), ← planeSlope_eq, planeSlope] at h
  apply Rat.cast_injective (α := ℝ)
  rw [h]; push_cast; rfl

/-- The remark after Theorem 3 for sizes near multiples of a plane. -/
theorem other_sizes_multiple {d : ℕ} (hr : 2 ≤ r)
    (hp : ∃ L : Finset (Finset (Fin (r ^ 2))), IsAffinePlane r L) (hd : 1 ≤ d)
    (hs : s = d * r ^ 2 ∨ s = d * r ^ 2 + 1 ∨ s = d * r ^ 2 - 1) :
    slope s (r + 1) = SimpleGraph.turanNumber s r := by
  have h1 : 1 ≤ s := by
    have hr4 : 2 ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left hr 2
    have hdr : 1 * r ^ 2 ≤ d * r ^ 2 := Nat.mul_le_mul_right _ hd
    omega
  have h := rho_of_multiple hr hp hd hs
  rw [← slope_eq_rho h1 (by omega)] at h
  exact_mod_cast h

/-- The pairs of four points are the lines of an affine plane of order two. -/
theorem plane_two : IsAffinePlane 2 (powersetCard 2 (univ : Finset (Fin 4))) := by
  refine ⟨by simp, fun ℓ hℓ => (mem_powersetCard.1 hℓ).2, ?_, ?_⟩
  · intro p p' h
    refine ⟨{p, p'}, ⟨mem_powersetCard.2 ⟨subset_univ _, card_pair h⟩, by simp, by simp⟩, ?_⟩
    rintro ℓ ⟨h1, h2, h3⟩
    refine (eq_of_subset_of_card_le (insert_subset h2 (singleton_subset_iff.2 h3)) ?_).symm
    rw [card_pair h, (mem_powersetCard.1 h1).2]
  · intro ℓ hℓ p hp
    have h1 : ℓ.card = 2 := (mem_powersetCard.1 hℓ).2
    have h2 : ℓᶜ.card = 2 := by rw [card_compl, h1]; simp
    refine ⟨ℓᶜ, ⟨mem_powersetCard.2 ⟨subset_univ _, h2⟩, mem_compl.2 hp, disjoint_compl_right⟩, ?_⟩
    rintro ℓ' ⟨h3, -, h5⟩
    refine eq_of_subset_of_card_le (fun x hx => mem_compl.2 (disjoint_right.1 h5 hx)) ?_
    rw [h2, (mem_powersetCard.1 h3).2]

/-- The case `s = 4` with full stars on four leaves (`q = 3`), from the plane of order two. -/
theorem four_four (hm : threshold 4 3 < m) :
    E 4 3 m = 4 * SimpleGraph.turanNumber m 3 + 4 * m + 4 := by
  have h := theorem_three_plane (r := 2) le_rfl plane_two (m := m) hm
  rw [theorem_three_constant le_rfl plane_two] at h
  norm_num [Nat.choose] at h
  have h' : (E 4 3 m : ℚ) = 4 * SimpleGraph.turanNumber m 3 + 4 * m + 4 := by
    rw [h]
  exact_mod_cast h'

/-! ### Theorem 4 -/

/-- Formula (15). The constant `excess s i` is the largest number of triples in a covered system
with triangle-free links on `s` centers and `100 s ^ 3 + i` other points, minus
`s ⌊(100 s ^ 3 + i) ^ 2 / 4⌋`. -/
theorem theorem_four (hs : 1 ≤ s) (hm : 100 * s ^ 3 ≤ m) :
    (E s 2 m : ℤ) = s * (m ^ 2 / 4 : ℕ) + excess s (m % 2) :=
  E_two_eq hs hm

/-- The bounds for the constants in (15). -/
theorem theorem_four_bounds (hs : 1 ≤ s) (i : ℕ) :
    ((s / 3 : ℕ) : ℤ) ^ 3 ≤ excess s i ∧ excess s i ≤ 3 * (s : ℤ) ^ 3 :=
  ⟨le_excess i, excess_le hs i⟩

/-! ### Theorem 5 -/

/-- The estimate (17). -/
theorem theorem_five_estimate (hs : 1 ≤ s) (hq : 2 ≤ q) (hm : 400 * s ^ 3 * q ^ 4 ≤ m) :
    -(s ^ 3 * q ^ 3 : ℚ) ≤ E s q m - s * (1 - 1 / q) * m ^ 2 / 2 - slope s q * m ∧
      E s q m - s * (1 - 1 / q) * m ^ 2 / 2 - slope s q * m ≤ (4 * s ^ 5 * q ^ 4 : ℚ) := by
  have h0 := slope_eq_rho hs hq
  have hm2 : 100 * s ^ 2 ≤ m := by
    refine le_trans ?_ hm
    calc 100 * s ^ 2 = 100 * s ^ 2 * 1 := by ring
      _ ≤ 400 * s ^ 3 * q ^ 4 := Nat.mul_le_mul (Nat.mul_le_mul (by norm_num)
        (Nat.pow_le_pow_right hs (by norm_num))) (Nat.one_le_pow _ _ (by omega))
  obtain ⟨S, h1, h2⟩ := exists_sys hs hq hm2
  have h3 := (⟨h1, h2⟩ : S.Ext q).upper hs hq hm
  have h4 := lower_bound hs hq m
  rw [← h0, lam] at h3 h4
  constructor <;> rw [← Rat.cast_le (K := ℝ)] <;> push_cast <;> linarith

/-- Every extremal system is covered by `s` points, and for every such cover `T` the links of the
centers off `T` are `q`-partite. For every choice of the parts at most `16 s ^ 5 q ^ 4` cross pairs
are missing in all links together; `missingPairs` lists them as ordered pairs, so each one is
counted twice. -/
theorem theorem_five_links {V : Type*} [Fintype V] [DecidableEq V] (hs : 1 ≤ s) (hq : 2 ≤ q)
    (hm : 400 * s ^ 3 * q ^ 4 ≤ m) (hV : Fintype.card V = m + s) {H : Finset (Finset V)}
    (hH : Admissible s q H) (hE : H.card = E s q m) :
    (∃ T : Finset V, T.card = s ∧ ∀ e ∈ H, ∃ a ∈ T, a ∈ e) ∧
      ∀ T : Finset V, T.card = s → (∀ e ∈ H, ∃ a ∈ T, a ∈ e) →
        (∃ c : V → V → Fin q, IsPartition H T c) ∧
          ∀ c : V → V → Fin q, IsPartition H T c →
            (missingPairs H T c).card ≤ 2 * (16 * s ^ 5 * q ^ 4) := by
  have hH' : @Admissible V (fun a b => Classical.propDecidable (a = b)) s q H := by convert hH
  have hm2 : 100 * s ^ 2 ≤ m := by
    refine le_trans ?_ hm
    calc 100 * s ^ 2 = 100 * s ^ 2 * 1 := by ring
      _ ≤ 400 * s ^ 3 * q ^ 4 := Nat.mul_le_mul (Nat.mul_le_mul (by norm_num)
        (Nat.pow_le_pow_right hs (by norm_num))) (Nat.one_le_pow _ _ (by omega))
  exact ⟨extremal_cover hs hq hm2 hV hH' hE,
    fun T hT hc => extremal_links hs hq hm hV hH' hE hT hc⟩

/-- Some extremal system is a blow-up of a template with at most `36 s ^ 5 q ^ 4` noncenters. -/
theorem theorem_five_template (hs : 1 ≤ s) (hq : 2 ≤ q) (hm : 400 * s ^ 3 * q ^ 4 ≤ m) :
    ∃ (l : ℕ) (T : Finset (Finset (Fin s ⊕ Fin l))) (x : Fin l → ℕ), l ≤ 36 * s ^ 5 * q ^ 4 ∧
      Covered s q l T ∧ ∑ i, x i = m ∧ Admissible s q (blowUp T x) ∧
      (blowUp T x).card = E s q m := by
  obtain ⟨l, S, x, h1, h2, h3, h4⟩ := exists_template hs hq hm
  obtain ⟨T, h5, h6⟩ := covered_toH (by omega : 1 ≤ q) h2
  exact ⟨l, T, x, h1, h5, h3, blowUp_admissible (by omega) h5 x, (card_blowUp h6 x).trans h4⟩

/-- The threshold in (1) and the number of entries of the list are at most `2 ^ poly(sq)`. This is
the part of the complexity statement of Theorem 5 which concerns sizes; the number of bit operations
is not treated, and `entries` as defined is not a procedure with that running time. -/
theorem theorem_five_sizes_partial (hs : 1 ≤ s) (hq : 2 ≤ q) :
    threshold s q < 2 ^ (13 * (s * q) ^ 2) ∧ (entries s q).card ≤ 2 ^ (51641 * (s * q) ^ 15) :=
  ⟨threshold_succ_le hs hq, card_entries_le hs hq⟩

/-! ### Planes over finite fields -/

open scoped Classical

/-- The affine lines of `K × K`, for a finite field `K`: `y = a x + b` and `x = c`. -/
noncomputable def fieldLine {K : Type*} [Field K] [Fintype K] : (K × K) ⊕ K → Finset (K × K)
  | .inl k => univ.image fun x : K => (x, k.1 * x + k.2)
  | .inr c => univ.image fun y : K => (c, y)

theorem mem_fieldLine_inl {K : Type*} [Field K] [Fintype K] {k p : K × K} :
    p ∈ fieldLine (.inl k) ↔ p.2 = k.1 * p.1 + k.2 := by
  obtain ⟨x, y⟩ := p
  simp only [fieldLine, mem_image, mem_univ, true_and, Prod.mk.injEq]
  exact ⟨by rintro ⟨x', rfl, rfl⟩; rfl, fun h => ⟨x, rfl, h.symm⟩⟩

theorem mem_fieldLine_inr {K : Type*} [Field K] [Fintype K] {c : K} {p : K × K} :
    p ∈ fieldLine (.inr c) ↔ p.1 = c := by
  obtain ⟨x, y⟩ := p
  simp only [fieldLine, mem_image, mem_univ, true_and, Prod.mk.injEq]
  exact ⟨by rintro ⟨y', rfl, rfl⟩; rfl, fun h => ⟨y, h.symm, rfl⟩⟩

/-- The affine plane over a finite field. -/
theorem plane_of_field (K : Type*) [Field K] [Fintype K] :
    ∃ L : Finset (Finset (K × K)), IsAffinePlane (Fintype.card K) L := by
  refine ⟨_, IsAffinePlane.of_family (Fintype.one_lt_card (α := K)) (by rw [Fintype.card_prod, sq])
    (fieldLine (K := K)) ?_ ?_ ?_⟩
  · rintro (k | c)
    · exact card_image_of_injective _ fun x y h => (Prod.mk.inj h).1
    · exact card_image_of_injective _ fun x y h => (Prod.mk.inj h).2
  · rintro ⟨x, y⟩ ⟨x', y'⟩ hne
    by_cases hx : x = x'
    · exact ⟨.inr x, mem_fieldLine_inr.2 rfl, mem_fieldLine_inr.2 hx.symm⟩
    · have h0 : x' - x ≠ 0 := sub_ne_zero.2 (Ne.symm hx)
      refine ⟨.inl ((y' - y) / (x' - x), y - (y' - y) / (x' - x) * x), mem_fieldLine_inl.2 ?_,
        mem_fieldLine_inl.2 ?_⟩ <;> simp only <;> field_simp <;> ring
  · rintro (⟨a, b⟩ | c) (⟨a', b'⟩ | c') ⟨x, y⟩ ⟨x', y'⟩ hne h1 h2 h3 h4 <;>
      simp only [mem_fieldLine_inl, mem_fieldLine_inr] at h1 h2 h3 h4
    · have hx : x - x' ≠ 0 := by
        intro h
        have : x = x' := sub_eq_zero.1 h
        subst this
        exact hne (by rw [h1, h2])
      have ha : a = a' := by
        apply mul_right_cancel₀ hx
        linear_combination h2 - h1 + h3 - h4
      subst ha
      have hb : b = b' := by linear_combination h3 - h1
      rw [hb]
    · exact absurd (by rw [h1, h2, h3, h4]) hne
    · exact absurd (by rw [h3, h4, h1, h2]) hne
    · rw [← h1, ← h3]

/-- There is an affine plane of every prime power order. -/
theorem exists_plane_of_isPrimePow {r : ℕ} (hr : IsPrimePow r) :
    ∃ L : Finset (Finset (Fin (r ^ 2))), IsAffinePlane r L := by
  obtain ⟨p, n, hp, hn, rfl⟩ := hr
  have := Fact.mk hp.nat_prime
  have : Fintype (GaloisField p n) := Fintype.ofFinite _
  obtain ⟨L, h⟩ := plane_of_field (GaloisField p n)
  rw [← Nat.card_eq_fintype_card, GaloisField.card p n hn.ne'] at h
  exact PlaneExists.of_plane (IsPrimePow.two_le ⟨p, n, hp, hn, rfl⟩) h

/-- Equality in (5) for prime powers `r`. -/
theorem slope_of_isPrimePow {s r : ℕ} (hr : IsPrimePow r) (hs : s = r ^ 2 ∨ s = r ^ 2 - 1) :
    slope s (r + 1) = r / (r + 1) * (s.choose 2 : ℕ) :=
  (theorem_three_iff hr.two_le hs).2 (exists_plane_of_isPrimePow hr)

end FullStarMatching
