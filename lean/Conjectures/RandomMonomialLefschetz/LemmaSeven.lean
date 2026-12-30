import Conjectures.RandomMonomialLefschetz.Loss
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-!
# A degree without losses

Lemma 7 of the written proof. Monomials are sorted by the size `s` of their two smaller exponents.
The number `κ` satisfies `2^κ s ≤ d < 2^(κ+1) s`, and `w κ = 64 (κ + 5)` is the weight of this
size.
-/

namespace RandomMonomialLefschetz

open Finset

/-- The largest exponent of a monomial. -/
def top (g : Fin 3 →₀ ℕ) : ℕ := g (lead g)

theorem le_top (g : Fin 3 →₀ ℕ) (j : Fin 3) : g j ≤ top g := le_lead g j

/-- The size class of `s`: the number `κ` with `2^κ s ≤ d < 2^(κ+1) s`. -/
def cls (d s : ℕ) : ℕ := Nat.log 2 (d / s)

theorem cls_spec {d s : ℕ} (hs : 0 < s) (hsd : s ≤ d) :
    2 ^ cls d s * s ≤ d ∧ d < 2 ^ (cls d s + 1) * s := by
  have h1 : d / s ≠ 0 := (Nat.div_pos hsd hs).ne'
  exact ⟨(Nat.le_div_iff_mul_le hs).mp (Nat.pow_log_le_self 2 h1),
    (Nat.div_lt_iff_lt_mul hs).mp (Nat.lt_pow_succ_log_self one_lt_two _)⟩

/-- The sum of the size classes is at most `d`. -/
theorem sum_cls_le (d : ℕ) : ∑ s ∈ Icc 1 d, cls d s ≤ d := by
  have h1 : ∀ s ∈ Icc 1 d, cls d s ≤ #{k ∈ Icc 1 d | 2 ^ k * s ≤ d} := fun s hs => by
    obtain ⟨hs1, hs2⟩ := mem_Icc.mp hs
    have h2 := (cls_spec hs1 hs2).1
    calc cls d s = #(Icc 1 (cls d s)) := by simp
      _ ≤ _ := card_le_card fun k hk => by
        obtain ⟨hk1, hk2⟩ := mem_Icc.mp hk
        have h3 : 2 ^ k * s ≤ d := (Nat.mul_le_mul_right s (Nat.pow_le_pow_right two_pos hk2)).trans h2
        refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hk1, ?_⟩, h3⟩
        have h4 : k < 2 ^ k := Nat.lt_two_pow_self
        nlinarith
  calc ∑ s ∈ Icc 1 d, cls d s ≤ ∑ s ∈ Icc 1 d, #{k ∈ Icc 1 d | 2 ^ k * s ≤ d} := sum_le_sum h1
    _ = ∑ k ∈ Icc 1 d, #{s ∈ Icc 1 d | 2 ^ k * s ≤ d} := by
        simp only [card_filter]; exact sum_comm
    _ ≤ ∑ k ∈ Icc 1 d, d / 2 ^ k := sum_le_sum fun k _ => by
        calc #{s ∈ Icc 1 d | 2 ^ k * s ≤ d} ≤ #(Icc 1 (d / 2 ^ k)) := card_le_card fun s hs => by
              obtain ⟨h1, h2⟩ := mem_filter.mp hs
              refine mem_Icc.mpr ⟨(mem_Icc.mp h1).1, ?_⟩
              rw [Nat.le_div_iff_mul_le (by positivity), mul_comm]
              exact h2
          _ = d / 2 ^ k := by simp
    _ ≤ d := by
        have : ∀ m, ∑ k ∈ Icc 1 m, d / 2 ^ k + d / 2 ^ m ≤ d := fun m => by
          induction m with
          | zero => simp
          | succ m ih =>
            rw [sum_Icc_succ_top (by omega), pow_succ, ← Nat.div_div_eq_div_mul]
            omega
        exact (Nat.le_add_right _ _).trans (this d)

/-- The weight of a size class. -/
noncomputable def wt (κ : ℕ) : ℝ := 64 * (κ + 5)

/-- The bound for the smallest exponent of the monomials in `boxQ`. -/
noncomputable def beta (p : ℝ) (d κ : ℕ) : ℝ := 2 ^ κ * wt κ / (p * d ^ 2)

/-- The set `Q`: all of its elements divide each wide monomial with largest exponent at `i`, second
exponent at `j` and size class `κ`. -/
noncomputable def boxQ (p : ℝ) (d : ℕ) (i j : Fin 3) (κ : ℕ) : Finset (Fin 3 →₀ ℕ) :=
  box fun a => if a = i then Ioc (d / 8) (d / 4) else
    if a = j then range (d / 2 ^ (κ + 2) + 1) else range (⌊beta p d κ⌋₊ + 1)

/-- The bound for the smallest exponent of the monomials in `boxC`. -/
noncomputable def gam (p : ℝ) (d s : ℕ) : ℕ := ⌊2 * wt (cls d s) / (p * d * s)⌋₊

/-- A box that contains every monomial `g` of a loss `(u, g)` in which `u` is not wide, has its
largest exponent `d - s` at `i` and its second exponent at `j`. -/
noncomputable def boxC (p : ℝ) (d : ℕ) (i j : Fin 3) (s : ℕ) : Finset (Fin 3 →₀ ℕ) :=
  box fun a => if a = i then {d - s + 1} else
    if a = j then range (s + 1) else range (min (gam p d s) s + 1)

theorem card_boxQ_ge {p : ℝ} (hp : 0 < p) {d : ℕ} (hd : 16 ≤ d) {i j : Fin 3} (hij : i ≠ j)
    (κ : ℕ) : (κ : ℝ) + 5 ≤ p * #(boxQ p d i j κ) := by
  obtain ⟨l, hil, hjl⟩ := exists_third hij
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  rw [boxQ, card_box, prod_three hij hil hjl]
  simp only [ite_true, hij.symm, hil.symm, hjl.symm, ite_false, Nat.card_Ioc, card_range]
  have h1 : (d : ℝ) / 16 ≤ ((d / 4 - d / 8 : ℕ) : ℝ) := by
    rw [div_le_iff₀ (by norm_num)]
    exact_mod_cast (by omega : d ≤ (d / 4 - d / 8) * 16)
  have h2 : (d : ℝ) / 2 ^ (κ + 2) ≤ ((d / 2 ^ (κ + 2) + 1 : ℕ) : ℝ) := by
    have := Nat.lt_div_mul_add (a := d) (b := 2 ^ (κ + 2)) (by positivity)
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast (by nlinarith : d ≤ (d / 2 ^ (κ + 2) + 1) * 2 ^ (κ + 2))
  have h3 : beta p d κ ≤ ((⌊beta p d κ⌋₊ + 1 : ℕ) : ℝ) := by
    push_cast; exact (Nat.lt_floor_add_one _).le
  have hb : 0 ≤ beta p d κ := by unfold beta wt; positivity
  calc (κ : ℝ) + 5 = p * (d / 16 * (d / 2 ^ (κ + 2)) * beta p d κ) := by
        unfold beta wt; rw [pow_add]; field_simp; ring
    _ ≤ _ := by rw [Nat.cast_mul, Nat.cast_mul]; gcongr

theorem card_boxC_le {p : ℝ} (hp : 0 < p) {d : ℕ} (hpd : p * d ^ 2 ≤ 1) {i j : Fin 3} (hij : i ≠ j)
    {s : ℕ} (hs : 0 < s) (hsd : s ≤ d) :
    (#(boxC p d i j s) : ℝ) ≤ (256 * cls d s + 1282) / (p * d) := by
  obtain ⟨l, hil, hjl⟩ := exists_third hij
  have hs0 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hsd' : (s : ℝ) ≤ d := by exact_mod_cast hsd
  have hd0 : (0 : ℝ) < d := by linarith
  rw [boxC, card_box, prod_three hij hil hjl]
  simp only [ite_true, hij.symm, hil.symm, hjl.symm, ite_false, card_singleton, card_range, one_mul]
  have h1 : (gam p d s : ℝ) ≤ 2 * wt (cls d s) / (p * d * s) :=
    Nat.floor_le (by unfold wt; positivity)
  have h2 : ((min (gam p d s) s : ℕ) : ℝ) ≤ gam p d s := by exact_mod_cast min_le_left _ _
  have h3 : 2 * (s : ℝ) ≤ 2 / (p * d) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hsd' (by positivity : 0 ≤ p * d)]
  rw [Nat.cast_mul, Nat.cast_add_one, Nat.cast_add_one]
  calc ((s : ℝ) + 1) * (((min (gam p d s) s : ℕ) : ℝ) + 1)
      ≤ (2 * s) * (2 * wt (cls d s) / (p * d * s) + 1) := by
        gcongr
        · linarith
        · exact h2.trans h1
    _ = 4 * wt (cls d s) / (p * d) + 2 * s := by field_simp; ring
    _ ≤ 4 * wt (cls d s) / (p * d) + 2 / (p * d) := by linarith
    _ = _ := by unfold wt; rw [← add_div]; congr 1; ring

/-- The three exponents of a monomial with largest exponent at `lead u`: for a suitable order
`j, l` of the other indices, `u l ≤ u j`. -/
theorem exists_order (u : Fin 3 →₀ ℕ) : ∃ j l, lead u ≠ j ∧ lead u ≠ l ∧ j ≠ l ∧ u l ≤ u j ∧
    u.degree = u (lead u) + u j + u l := by
  generalize hi : lead u = i
  rw [degree_three]
  fin_cases i
  · rcases le_total (u 1) (u 2) with h | h
    · exact ⟨2, 1, by decide, by decide, by decide, h, by simp only [Fin.zero_eta]; omega⟩
    · exact ⟨1, 2, by decide, by decide, by decide, h, by simp only [Fin.zero_eta]⟩
  · rcases le_total (u 0) (u 2) with h | h
    · exact ⟨2, 0, by decide, by decide, by decide, h, by simp only [Fin.mk_one]; omega⟩
    · exact ⟨0, 2, by decide, by decide, by decide, h, by simp only [Fin.mk_one]; omega⟩
  · rcases le_total (u 0) (u 1) with h | h
    · exact ⟨1, 0, by decide, by decide, by decide, h, by simp only [Fin.reduceFinMk]; omega⟩
    · exact ⟨0, 1, by decide, by decide, by decide, h, by simp only [Fin.reduceFinMk]; omega⟩

/-- The kinds `(i, j, κ)` of wide monomials that can occur. -/
noncomputable def kinds (p : ℝ) (d : ℕ) : Finset ((Fin 3 × Fin 3) × ℕ) :=
  ((univ : Finset (Fin 3 × Fin 3)).filter (fun q => q.1 ≠ q.2) ×ˢ range d).filter
    fun q => 3 * beta p d q.2 ≤ d

/-- The monomials that must be avoided. -/
noncomputable def avoid (p : ℝ) (d : ℕ) : Finset (Fin 3 →₀ ℕ) :=
  ((univ : Finset (Fin 3 × Fin 3)).filter (fun q => q.1 ≠ q.2) ×ˢ
    (range (d + 1)).filter fun s => 3 * s ≤ 2 * d).biUnion fun q => boxC p d q.1.1 q.1.2 q.2

theorem mem_boxQ {p : ℝ} {d κ : ℕ} {i j l : Fin 3} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    {g : Fin 3 →₀ ℕ} : g ∈ boxQ p d i j κ ↔ (d / 8 < g i ∧ g i ≤ d / 4) ∧ g j ≤ d / 2 ^ (κ + 2) ∧
      g l ≤ ⌊beta p d κ⌋₊ := by
  have hall : ∀ a : Fin 3, a = i ∨ a = j ∨ a = l := by revert i j l; decide
  rw [boxQ, mem_box]
  constructor
  · intro h
    have h1 := h i
    have h2 := h j
    have h3 := h l
    simp only [ite_true, hij.symm, hil.symm, hjl.symm, ite_false, mem_Ioc, mem_range] at h1 h2 h3
    exact ⟨h1, by omega, by omega⟩
  · rintro ⟨h1, h2, h3⟩ a
    rcases hall a with rfl | rfl | rfl
    · simpa using h1
    · simp only [hij.symm, ite_false, ite_true, mem_range]; omega
    · simp only [hil.symm, hjl.symm, ite_false, mem_range]; omega

theorem mem_boxC {p : ℝ} {d s : ℕ} {i j l : Fin 3} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    {g : Fin 3 →₀ ℕ} : g ∈ boxC p d i j s ↔ g i = d - s + 1 ∧ g j ≤ s ∧
      g l ≤ min (gam p d s) s := by
  have hall : ∀ a : Fin 3, a = i ∨ a = j ∨ a = l := by revert i j l; decide
  rw [boxC, mem_box]
  constructor
  · intro h
    have h1 := h i
    have h2 := h j
    have h3 := h l
    simp only [ite_true, hij.symm, hil.symm, hjl.symm, ite_false, mem_singleton, mem_range]
      at h1 h2 h3
    exact ⟨h1, by omega, by omega⟩
  · rintro ⟨h1, h2, h3⟩ a
    rcases hall a with rfl | rfl | rfl
    · simpa using h1
    · simp only [hij.symm, ite_false, ite_true, mem_range]; omega
    · simp only [hil.symm, hjl.symm, ite_false, mem_range]; omega

/-- The elements of `Q` have degree at most `d` and all exponents at most `d / 3`. -/
theorem boxQ_bounds {p : ℝ} (hp : 0 < p) {d κ : ℕ} {i j : Fin 3} (hij : i ≠ j)
    (hβ : 3 * beta p d κ ≤ d) {g : Fin 3 →₀ ℕ} (hg : g ∈ boxQ p d i j κ) :
    d < 8 * g i ∧ g.degree ≤ d ∧ ∀ a, 3 * g a ≤ d := by
  obtain ⟨l, hil, hjl⟩ := exists_third hij
  have hall : ∀ a : Fin 3, a = i ∨ a = j ∨ a = l := by
    clear hg hβ; revert i j l; decide
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := (mem_boxQ hij hil hjl).mp hg
  have h5 : 3 * g l ≤ d := by
    have h6 : (g l : ℝ) ≤ beta p d κ :=
      (Nat.cast_le.mpr h4).trans (Nat.floor_le (by unfold beta wt; positivity))
    exact_mod_cast (by linarith : 3 * (g l : ℝ) ≤ d)
  have h7 : d / 2 ^ (κ + 2) ≤ d / 4 :=
    Nat.div_le_div_left (by rw [pow_add]; nlinarith [Nat.one_le_two_pow (n := κ)]) (by norm_num)
  refine ⟨by omega, ?_, fun a => ?_⟩
  · rw [degree_eq_three hij hil hjl]; omega
  · rcases hall a with rfl | rfl | rfl <;> omega

theorem avoid_bounds {p : ℝ} {d : ℕ} {g : Fin 3 →₀ ℕ} (hg : g ∈ avoid p d) :
    d < 3 * top g ∧ top g ≤ d + 1 := by
  obtain ⟨⟨⟨i, j⟩, s⟩, hq, hg⟩ := mem_biUnion.mp hg
  simp only [mem_product, mem_filter, mem_univ, true_and, mem_range] at hq
  obtain ⟨hij, hs, hs2⟩ := hq
  obtain ⟨l, hil, hjl⟩ := exists_third hij
  have hall : ∀ a : Fin 3, a = i ∨ a = j ∨ a = l := by
    clear hg; revert i j l; decide
  obtain ⟨h1, h2, h3⟩ := (mem_boxC hij hil hjl).mp hg
  have h4 := le_top g i
  have h3 := h3.trans (min_le_right _ _)
  refine ⟨by omega, ?_⟩
  unfold top
  rcases hall (lead g) with h | h | h <;> rw [h] <;> omega

/-- On the good event a monomial `u` of degree `d` with a loss would be wide, and then it lies in
the ideal. -/
theorem not_hasLoss_of_good {p : ℝ} (hp : 0 < p) {d : ℕ} (hd : 0 < d) {B : Set (Fin 3 →₀ ℕ)}
    (h1 : ∀ q ∈ kinds p d, ∃ g ∈ boxQ p d q.1.1 q.1.2 q.2, g ∈ B)
    (h2 : ∀ g ∈ avoid p d, g ∉ B) : ¬ HasLoss B d := by
  rintro ⟨u, hud, hu, g, hg, hgu⟩
  obtain ⟨hs1, hs2, -, -⟩ := loss_shape hu hg hgu
  obtain ⟨j, l, hij, hil, hjl, hlj, hdeg⟩ := exists_order u
  have hju := le_lead u j
  have hlu := le_lead u l
  rw [hud] at hdeg
  set i := lead u
  set s := u j + u l with hs
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hw : ¬ g ∈ boxC p d i j s := fun h => h2 g (mem_biUnion.mpr ⟨((i, j), s), by
    simp only [mem_product, mem_filter, mem_univ, true_and, mem_range]
    exact ⟨hij, by omega, by omega⟩, h⟩) hg
  rw [mem_boxC hij hil hjl] at hw
  have hgj := hs2 j hij.symm
  have hgl := hs2 l hil.symm
  have hs0 : 0 < s := by
    by_contra h0
    refine hw ⟨by omega, by omega, ?_⟩
    have : g l = 0 := by omega
    rw [this]; exact Nat.zero_le _
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs0
  -- `u` is wide
  have hwide : 2 * wt (cls d s) < u l * (p * d * s) := by
    by_contra hle
    push Not at hle
    refine hw ⟨by omega, by omega, le_min ?_ (by omega)⟩
    refine hgl.trans (Nat.le_floor ?_)
    rwa [le_div_iff₀ (by positivity)]
  obtain ⟨hc1, hc2⟩ := cls_spec hs0 (by omega : s ≤ d)
  set κ := cls d s
  have hw0 : 0 < wt κ := by unfold wt; positivity
  have hβ : beta p d κ ≤ u l := by
    have h3 : (2 : ℝ) ^ κ * s ≤ d := by exact_mod_cast hc1
    unfold beta
    rw [div_le_iff₀ (by positivity)]
    have h4 : (u l : ℝ) * (p * d * s) * 2 ^ κ ≤ u l * (p * d ^ 2) := by
      calc (u l : ℝ) * (p * d * s) * 2 ^ κ = u l * (p * d) * (2 ^ κ * s) := by ring
        _ ≤ u l * (p * d) * d := by gcongr
        _ = _ := by ring
    have h5 : 2 ^ κ * wt κ ≤ u l * (p * d * s) * 2 ^ κ := by
      have : (0 : ℝ) < 2 ^ κ := by positivity
      nlinarith
    exact h5.trans h4
  have hκ : κ < d := by
    have h4 : κ < 2 ^ κ := Nat.lt_two_pow_self
    nlinarith
  obtain ⟨q, hq, hqB⟩ := h1 ((i, j), κ) (mem_filter.mpr ⟨by
    simp only [mem_product, mem_filter, mem_univ, true_and, mem_range]
    exact ⟨hij, hκ⟩, by
      have h6 : 3 * u l ≤ d := by omega
      have h7 : 3 * (u l : ℝ) ≤ d := by exact_mod_cast h6
      change 3 * beta p d κ ≤ d
      linarith⟩)
  obtain ⟨⟨-, h3⟩, h4, h5⟩ := (mem_boxQ hij hil hjl).mp hq
  refine hu ⟨q, hqB, fun a => ?_⟩
  have hall : ∀ a : Fin 3, a = i ∨ a = j ∨ a = l := by
    clear_value i; clear * - hij hil hjl; revert i j l; decide
  have h6 : d / 2 ^ (κ + 2) ≤ u j := by
    rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul (by positivity)]
    calc d < 2 ^ (κ + 1) * s := hc2
      _ ≤ 2 ^ (κ + 1) * (2 * u j) := Nat.mul_le_mul_left _ (by omega)
      _ = u j * 2 ^ (κ + 2) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_succ _)
  have h7 : ⌊beta p d κ⌋₊ ≤ u l := by
    have := Nat.floor_le_floor hβ
    rwa [Nat.floor_natCast] at this
  rcases hall a with rfl | rfl | rfl
  · omega
  · exact h4.trans h6
  · exact h5.trans h7

theorem card_pairs : #((univ : Finset (Fin 3 × Fin 3)).filter fun q => q.1 ≠ q.2) = 6 := by decide

/-- The probability that some set `Q` is missed is less than `1/2`. -/
theorem prob_miss_le {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) {d D : ℕ} (hd : 16 ≤ d) (hdD : d ≤ D) :
    Pr (low 3 D) p (fun B => ∃ q ∈ kinds p d, ∀ g ∈ boxQ p d q.1.1 q.1.2 q.2, g ∉ B) ≤ 1 / 2 := by
  refine (Pr_exists_le hp.le hp1 _ _).trans ?_
  have h1 : ∀ q ∈ kinds p d, Pr (low 3 D) p (fun B => ∀ g ∈ boxQ p d q.1.1 q.1.2 q.2, g ∉ B) ≤
      (1 / 2) ^ 5 * (1 / 2) ^ q.2 := fun q hq => by
    obtain ⟨hq1, hq2⟩ := mem_filter.mp hq
    obtain ⟨hij, -⟩ := mem_product.mp hq1
    have hij := (mem_filter.mp hij).2
    refine (Pr_avoid_le_exp hp1 (t := q.2 + 5) (fun g hg => ?_)
      (card_boxQ_ge hp hd hij q.2)).trans ?_
    · obtain ⟨h1, h2, -⟩ := boxQ_bounds hp hij hq2 hg
      refine mem_low.mpr ⟨fun h => ?_, h2.trans hdD⟩
      rw [h] at h1
      simp at h1
    · have h2 : Real.exp (-1) ≤ 1 / 2 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
        have := Real.add_one_le_exp 1
        norm_num at this ⊢
        exact this
      calc Real.exp (-((q.2 : ℝ) + 5)) = Real.exp (-1) ^ (5 + q.2) := by
            rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        _ ≤ (1 / 2) ^ (5 + q.2) := pow_le_pow_left₀ (Real.exp_pos _).le h2 _
        _ = _ := pow_add _ _ _
  refine (sum_le_sum h1).trans ?_
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity).trans ?_
  rw [sum_product]
  dsimp only
  rw [sum_const, card_pairs, ← mul_sum]
  have h2 : ∑ k ∈ range d, (1 / 2 : ℝ) ^ k ≤ 2 := by
    rw [geom_sum_eq (by norm_num)]
    have h3 : (0 : ℝ) ≤ (1 / 2) ^ d := by positivity
    have h4 : ((1 / 2 : ℝ) ^ d - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2) ^ d := by
      rw [div_eq_iff (by norm_num)]; ring
    rw [h4]
    linarith
  simp only [nsmul_eq_mul]
  push_cast
  linarith

theorem card_avoid_le {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) {d : ℕ} (hpd : p * d ^ 2 ≤ 1)
    (hd : 0 < d) : p * #(avoid p d) ≤ 9234 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : ∀ q ∈ (univ : Finset (Fin 3 × Fin 3)).filter (fun q => q.1 ≠ q.2),
      (∑ s ∈ range (d + 1), (#(boxC p d q.1 q.2 s) : ℝ)) ≤ 1539 / p := fun q hq => by
    have hij := (mem_filter.mp hq).2
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega)]
    have h0 : #(boxC p d q.1 q.2 0) = 1 := by
      obtain ⟨l, hil, hjl⟩ := exists_third hij
      rw [boxC, card_box, prod_three hij hil hjl]
      simp [hij.symm, hil.symm, hjl.symm]
    have h2 : ∑ s ∈ Ico (0 + 1) (d + 1), (#(boxC p d q.1 q.2 s) : ℝ) ≤
        ∑ s ∈ Icc 1 d, (256 * cls d s + 1282) / (p * d) := by
      have : Ico (0 + 1) (d + 1) = Icc 1 d := by ext x; simp
      rw [this]
      exact sum_le_sum fun s hs => card_boxC_le hp hpd hij (mem_Icc.mp hs).1 (mem_Icc.mp hs).2
    have h3 : (∑ s ∈ Icc 1 d, (cls d s : ℝ)) ≤ d := by exact_mod_cast sum_cls_le d
    have h4 : ∑ s ∈ Icc 1 d, (256 * (cls d s : ℝ) + 1282) / (p * d) ≤ 1538 / p := by
      rw [← sum_div, sum_add_distrib, ← mul_sum, sum_const, Nat.card_Icc, Nat.add_sub_cancel,
        nsmul_eq_mul, div_le_div_iff₀ (by positivity) hp]
      nlinarith
    have h5 : 1 ≤ 1 / p := by rw [le_div_iff₀ hp]; linarith
    rw [h0]
    have h6 : (1539 : ℝ) / p = 1 / p + 1538 / p := by ring
    push_cast
    linarith
  have h2 : (#(avoid p d) : ℝ) ≤ 6 * (1539 / p) := by
    calc (#(avoid p d) : ℝ) ≤ ∑ q ∈ ((univ : Finset (Fin 3 × Fin 3)).filter (fun q => q.1 ≠ q.2) ×ˢ
          (range (d + 1)).filter fun s => 3 * s ≤ 2 * d), (#(boxC p d q.1.1 q.1.2 q.2) : ℝ) := by
          exact_mod_cast card_biUnion_le
      _ ≤ ∑ q ∈ ((univ : Finset (Fin 3 × Fin 3)).filter (fun q => q.1 ≠ q.2) ×ˢ range (d + 1)),
          (#(boxC p d q.1.1 q.1.2 q.2) : ℝ) :=
          sum_le_sum_of_subset_of_nonneg (product_subset_product_right (filter_subset _ _))
            fun _ _ _ => by positivity
      _ ≤ ∑ q ∈ (univ : Finset (Fin 3 × Fin 3)).filter (fun q => q.1 ≠ q.2), 1539 / p := by
          rw [sum_product]; exact sum_le_sum h1
      _ = _ := by rw [sum_const, card_pairs, nsmul_eq_mul]; norm_num
  calc p * #(avoid p d) ≤ p * (6 * (1539 / p)) := mul_le_mul_of_nonneg_left h2 hp.le
    _ = 9234 := by field_simp; norm_num

/-- The absolute constant of Lemma 7. -/
noncomputable def lossConst : ℝ := 1 / 2 * Real.exp (-(2 * 9234))

theorem lossConst_pos : 0 < lossConst := by unfold lossConst; positivity

/-- **Lemma 7.** Let `0 < p ≤ 1/2`, `d ≥ 16`, `p d^2 ≤ 1` and `d + 1 ≤ D`. There is an event `G`
of probability at least the absolute constant `lossConst` that depends only on the monomials in `B`
whose largest exponent lies in `(d/8, d+1]`, such that no loss in degree `d` occurs on `G`. -/
theorem lemma_7 {p : ℝ} (hp : 0 < p) (hp2 : p ≤ 1 / 2) {d D : ℕ} (hd : 16 ≤ d)
    (hpd : p * d ^ 2 ≤ 1) (hdD : d + 1 ≤ D) :
    ∃ G : Finset (Fin 3 →₀ ℕ) → Prop,
      DependsOnlyOn G {g | d < 8 * top g ∧ top g ≤ d + 1} ∧
      lossConst ≤ Pr (low 3 D) p G ∧ ∀ B, G B → ¬ HasLoss B d := by
  have hp1 : p ≤ 1 := by linarith
  let G₁ : Finset (Fin 3 →₀ ℕ) → Prop := fun B =>
    ∀ q ∈ kinds p d, ∃ g ∈ boxQ p d q.1.1 q.1.2 q.2, g ∈ B
  let G₂ : Finset (Fin 3 →₀ ℕ) → Prop := fun B => ∀ g ∈ avoid p d, g ∉ B
  have hQ : ∀ q ∈ kinds p d, ∀ g ∈ boxQ p d q.1.1 q.1.2 q.2, d < 8 * top g ∧ 3 * top g ≤ d :=
    fun q hq g hg => by
      obtain ⟨hq1, hq2⟩ := mem_filter.mp hq
      have hij := (mem_filter.mp (mem_product.mp hq1).1).2
      obtain ⟨h1, -, h3⟩ := boxQ_bounds hp hij hq2 hg
      have := le_top g q.1.1
      exact ⟨by omega, h3 _⟩
  have hdep1 : DependsOnlyOn G₁ {g | d < 8 * top g ∧ 3 * top g ≤ d} := fun A B hAB =>
    propext (forall₂_congr fun q hq => exists_congr fun g => and_congr_right fun hg =>
      hAB g (hQ q hq g hg))
  have hdep2 : DependsOnlyOn G₂ {g | d < 3 * top g ∧ top g ≤ d + 1} :=
    (dependsOnlyOn_avoid _).mono fun g hg => avoid_bounds hg
  refine ⟨fun B => G₁ B ∧ G₂ B, fun A B hAB => ?_, ?_, fun B hB => ?_⟩
  · have e1 := hdep1 A B fun g hg => hAB g ⟨hg.1, by have := hg.2; omega⟩
    have e2 := hdep2 A B fun g hg => hAB g ⟨by have := hg.1; omega, hg.2⟩
    exact congrArg₂ And e1 e2
  · rw [Pr_and_of_disjoint hdep1 hdep2 (Set.disjoint_left.mpr fun g h1 h2 => by
      have := h1.2; have := h2.1; omega)]
    have h1 : 1 / 2 ≤ Pr (low 3 D) p G₁ := by
      have h2 := prob_miss_le hp hp1 (D := D) hd (by omega)
      have h3 : Pr (low 3 D) p G₁ = 1 - Pr (low 3 D) p
          (fun B => ∃ q ∈ kinds p d, ∀ g ∈ boxQ p d q.1.1 q.1.2 q.2, g ∉ B) := by
        rw [← Pr_not]
        exact Pr_congr fun B _ => by push Not; rfl
      linarith
    exact mul_le_mul h1 (Pr_avoid_ge_exp hp.le hp2 _ (card_avoid_le hp hp1 hpd (by omega)))
      (Real.exp_pos _).le (Pr_nonneg hp.le hp1)
  · exact not_hasLoss_of_good hp (by omega) (fun q hq => hB.1 q hq) (fun g hg => hB.2 g hg)

end RandomMonomialLefschetz
