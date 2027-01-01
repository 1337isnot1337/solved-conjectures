import Conjectures.GeodesicIntersectionEntropy.BitWords
import Conjectures.GeodesicIntersectionEntropy.Rates
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Sum.Order
import Mathlib.Order.WellFounded
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Combinatorial steps of the encoding

Three steps of `PIECES.md` that do not involve the surface: the random choice of directions and
sheets in Section 4, the recovery of the successor links from the ordered lists in Section 3, and
the passage from the bounds for all covers to the rate `π √(2qε)`.
-/

open Finset Filter Topology

namespace GeodesicIntersectionEntropy

/-! ## Independent directions and sheets -/

section Averaging

variable {P D : Type*} [Fintype P] [DecidableEq P] [Fintype D] [DecidableEq D]

/-- The number of assignments with two prescribed values. -/
theorem card_two_values {a b : P} (hab : a ≠ b) (x y : D) :
    #{ω : P → D | ω a = x ∧ ω b = y} * Fintype.card D ^ 2 = Fintype.card (P → D) := by
  have e : ({ω : P → D | ω a = x ∧ ω b = y} : Finset (P → D)) =
      Fintype.piFinset fun i => if i = a then {x} else if i = b then {y} else univ := by
    ext ω
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · rintro ⟨h1, h2⟩ i
      split_ifs with h h'
      · subst h; simpa using h1
      · subst h'; simpa using h2
      · exact mem_univ _
    · intro h
      exact ⟨by simpa using h a, by simpa [hab.symm] using h b⟩
  rw [e, Fintype.card_piFinset, Fintype.card_fun, ← card_univ (α := P),
    ← mul_prod_erase univ _ (mem_univ a),
    ← mul_prod_erase (univ.erase a) _ (mem_erase.2 ⟨hab.symm, mem_univ b⟩)]
  have h1 : ∏ i ∈ (univ.erase a).erase b,
      #(if i = a then {x} else if i = b then {y} else (univ : Finset D)) =
      Fintype.card D ^ #((univ.erase a).erase b) := by
    rw [← prod_const]
    refine prod_congr rfl fun i hi => ?_
    have h2 := (mem_erase.1 hi).1
    have h3 := (mem_erase.1 (mem_erase.1 hi).2).1
    rw [ite_eq_right h3, ite_eq_right h2, card_univ]
  have h2 : #((univ.erase a).erase b) + 2 = #(univ : Finset P) := by
    have h3 := card_erase_add_one (mem_univ a)
    have h4 := card_erase_add_one (mem_erase.2 ⟨hab.symm, mem_univ b⟩ : b ∈ univ.erase a)
    omega
  rw [h1, ← h2, pow_add]
  simp [hab.symm]

/-- Some assignment realizes at most the average number of candidate pairs. A candidate `c`
prescribes the values `v c` and `v' c` on two different pieces `p c` and `p' c`. -/
theorem exists_good_assignment [Nonempty D] {C : Type*} [Fintype C] (p p' : C → P) (v v' : C → D)
    (hne : ∀ c, p c ≠ p' c) :
    ∃ ω : P → D, #{c : C | ω (p c) = v c ∧ ω (p' c) = v' c} * Fintype.card D ^ 2 ≤
      Fintype.card C := by
  by_contra hcon
  push Not at hcon
  have h1 : ∑ ω : P → D, #{c : C | ω (p c) = v c ∧ ω (p' c) = v' c} * Fintype.card D ^ 2 =
      Fintype.card C * Fintype.card (P → D) := by
    rw [← sum_mul]
    have : ∑ ω : P → D, #{c : C | ω (p c) = v c ∧ ω (p' c) = v' c} =
        ∑ c : C, #{ω : P → D | ω (p c) = v c ∧ ω (p' c) = v' c} := by
      simp_rw [card_filter]
      exact sum_comm
    rw [this, sum_mul, sum_congr rfl fun c _ => card_two_values (hne c) (v c) (v' c)]
    simp
  have h2 : ∑ _ω : P → D, Fintype.card C < ∑ ω : P → D,
      #{c : C | ω (p c) = v c ∧ ω (p' c) = v' c} * Fintype.card D ^ 2 :=
    sum_lt_sum_of_nonempty univ_nonempty fun ω _ => hcon ω
  rw [h1, sum_const, card_univ, smul_eq_mul, mul_comm] at h2
  exact lt_irrefl _ h2

/-- The expectation in Section 4 of `PIECES.md`. Every piece gets one of two directions and one of
`d` sheets. If `dJ` crossings give at most two candidate pairs each, then some choice realizes at
most `J / (2d)` of the candidates between different pieces. -/
theorem exists_directions_and_sheets {d J : ℕ} (hd : 0 < d) {C : Type*} [Fintype C]
    (p p' : C → P) (v v' : C → Bool × Fin d) (hne : ∀ c, p c ≠ p' c)
    (hC : Fintype.card C ≤ 2 * (d * J)) :
    ∃ ω : P → Bool × Fin d,
      (#{c : C | ω (p c) = v c ∧ ω (p' c) = v' c} : ℝ) ≤ J / (2 * d) := by
  have : NeZero d := ⟨hd.ne'⟩
  obtain ⟨ω, h⟩ := exists_good_assignment p p' v v' hne
  refine ⟨ω, ?_⟩
  have h1 := h.trans hC
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at h1
  have h2 : (#{c : C | ω (p c) = v c ∧ ω (p' c) = v' c} : ℝ) * (2 * d) ^ 2 ≤ 2 * (d * J) := by
    exact_mod_cast h1
  have h3 : (0 : ℝ) < d := by exact_mod_cast hd
  rw [le_div_iff₀ (by positivity)]
  nlinarith

end Averaging

/-! ## Recovering the paths -/

/-- The combinatorics of a trivalent spine with its cyclic orders: the two forward continuations of
a directed edge, in transverse order, and the label of the edge as a predecessor of each. -/
structure Spine (E : Type*) where
  next : E → Bool → E
  label : E → Bool → Bool

/-- What is recorded for each directed edge: the number of occurrences, the predecessor bit of each
(with `none` at the start of a linear piece), and the occurrences at which a piece stops. -/
structure Code (E : Type*) where
  len : E → ℕ
  bit : ∀ e, Fin (len e) → Option Bool
  stop : ∀ e, Finset (Fin (len e))

variable {E : Type*}

/-- The occurrences on `e` that continue. -/
abbrev Code.Continuing (c : Code E) (e : E) : Type := {i : Fin (c.len e) // i ∉ c.stop e}

/-- The occurrences entered from `e`, those on the first continuation before those on the second. -/
abbrev Code.Entered (S : Spine E) (c : Code E) (e : E) : Type :=
  {j : Fin (c.len (S.next e false)) // c.bit _ j = some (S.label e false)} ⊕ₗ
    {j : Fin (c.len (S.next e true)) // c.bit _ j = some (S.label e true)}

/-- The successor links of paths ordered by their forward continuations: on each edge the
continuing occurrences are matched, in order, with the occurrences that they enter. -/
abbrev Code.Links (S : Spine E) (c : Code E) : Type _ := ∀ e, c.Continuing e ≃o c.Entered S e

/-- The bit words, the starting marks and the stopping marks determine all successor links. This is
the decoding step in Section 3 of `PIECES.md`. -/
theorem Code.links_unique (S : Spine E) (c : Code E) : Subsingleton (c.Links S) := by
  constructor
  intro f g
  funext e
  exact Subsingleton.elim _ _

/-- A family that is determined by its words together with one of `M` further data has at most
`M (n + 1) ^ (12Q) exp (2π √(QB))` members. -/
theorem coded_family_card_le {ι α β : Type*} [Fintype ι] [Fintype β] {Q : ℝ} (hQ : 0 < Q)
    (hcard : (Fintype.card ι : ℝ) = 6 * Q) (n : ℕ) {B : ℝ} (hB : 0 ≤ B) (F : Set α)
    (word : α → ι → List Bool) (extra : α → β) (hword : ∀ x ∈ F, word x ∈ wordFamilies ι n B)
    (hinj : Set.InjOn (fun x => (word x, extra x)) F) :
    (F.ncard : ℝ) ≤ Fintype.card β *
      (((n : ℝ) + 1) ^ (2 * Fintype.card ι) * Real.exp (2 * Real.pi * √(Q * B))) := by
  have hfin := (wordFamilies_finite (ι := ι) n B).prod (Set.finite_univ (α := β))
  have h1 : F.ncard ≤ (wordFamilies ι n B ×ˢ (Set.univ : Set β)).ncard :=
    Set.ncard_le_ncard_of_injOn _ (fun x hx => ⟨hword x hx, Set.mem_univ _⟩) hinj hfin
  rw [Set.ncard_prod, Set.ncard_univ, Nat.card_eq_fintype_card] at h1
  calc (F.ncard : ℝ) ≤ (wordFamilies ι n B).ncard * Fintype.card β := by exact_mod_cast h1
    _ ≤ _ := by
      rw [mul_comm]
      gcongr
      exact card_wordFamilies_le hQ hcard n hB

/-! ## The limit over the covers -/

/-- The end of the counting lemma. Suppose that for every degree `d ≥ 1`
`log N(L, εL²) ≤ 2π √(Q_d (εL² / (2d) + C_d L^(7/4))) + o_d(L)` and that `Q_d / d → q`. Then the
upper rate is at most `π √(2qε)`. For closed surfaces `Q_d = dq + 1`. -/
theorem rateSup_le_of_covers {N : ℝ → ℝ → ℕ} {ε q : ℝ} (Q C : ℕ → ℝ)
    (err : ℕ → ℝ → ℝ) (hQ : Tendsto (fun d : ℕ => Q d / d) atTop (𝓝 q))
    (herr : ∀ d, 1 ≤ d → Tendsto (err d) atTop (𝓝 0))
    (h : ∀ d, 1 ≤ d → ∀ᶠ L in atTop, Real.log (N L (ε * L ^ 2)) ≤
      2 * Real.pi * √(Q d * (ε * L ^ 2 / (2 * d) + C d * L ^ (7 / 4 : ℝ))) + err d L * L) :
    rateSup N ε ≤ Real.pi * √(2 * q * ε) := by
  have hpi := Real.pi_pos
  have hd : ∀ d : ℕ, 1 ≤ d → rateSup N ε ≤ 2 * Real.pi * √(Q d / d * (ε / 2)) := by
    intro d hd1
    have hlim : Tendsto (fun L : ℝ => 2 * Real.pi *
        √(Q d * (ε / (2 * d) + C d * L ^ (-(1 / 4) : ℝ))) + err d L) atTop
        (𝓝 (2 * Real.pi * √(Q d * (ε / (2 * d) + C d * 0)) + 0)) := by
      have h1 := tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 4 by norm_num)
      exact (((((h1.const_mul (C d)).const_add _).const_mul (Q d)).sqrt).const_mul _).add
        (herr d hd1)
    have e : 2 * Real.pi * √(Q d * (ε / (2 * d) + C d * 0)) + 0 =
        2 * Real.pi * √(Q d / d * (ε / 2)) := by
      rw [mul_zero, add_zero, add_zero]; congr 2
      have : (d : ℝ) ≠ 0 := by positivity
      field_simp
    rw [e] at hlim
    rw [← hlim.limsup_eq]
    refine limsup_le_limsup ?_ (bddBelow_logRate N ε).isCoboundedUnder_le hlim.isBoundedUnder_le
    filter_upwards [h d hd1, eventually_gt_atTop 0] with L h1 hL
    rw [logRate, div_le_iff₀ hL]
    refine h1.trans (le_of_eq ?_)
    have e1 : Q d * (ε * L ^ 2 / (2 * d) + C d * L ^ (7 / 4 : ℝ)) =
        Q d * (ε / (2 * d) + C d * L ^ (-(1 / 4) : ℝ)) * L ^ 2 := by
      have : L ^ (7 / 4 : ℝ) = L ^ (-(1 / 4) : ℝ) * L ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hL]; norm_num
      rw [this]; ring
    rw [e1, Real.sqrt_mul' _ (sq_nonneg L), Real.sqrt_sq hL.le]
    ring
  have hlim : Tendsto (fun d : ℕ => 2 * Real.pi * √(Q d / d * (ε / 2))) atTop
      (𝓝 (2 * Real.pi * √(q * (ε / 2)))) := ((hQ.mul_const _).sqrt).const_mul _
  have e : 2 * Real.pi * √(q * (ε / 2)) = Real.pi * √(2 * q * ε) := by
    have : 2 * q * ε = q * (ε / 2) * 2 ^ 2 := by ring
    rw [this, Real.sqrt_mul' _ (sq_nonneg 2), Real.sqrt_sq zero_le_two]; ring
  rw [← e]
  exact ge_of_tendsto hlim ((eventually_ge_atTop 1).mono hd)

end GeodesicIntersectionEntropy
