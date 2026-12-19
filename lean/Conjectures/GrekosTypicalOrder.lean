import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Order.LiminfLimsup
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Set.Card

/-!
# Grekos's typical order after one deletion: the upper bound `S(3) ≤ 5`

Source: G. Grekos, *Extremal problems about asymptotic bases*, Integers 7(2) (2007),
A16, Sections 5–6.  Repository write-up: `results/grekos-typical-order/`.

For `A : Set ℕ`, `h • A` (Mathlib's pointwise `nsmul`) is the set of sums of exactly
`h` elements of `A`, repetitions allowed.  `order A : ℕ∞` is the least positive `h`
such that `h • A` contains all sufficiently large integers (`⊤` if none exists).
`typicalOrder A` is the limit superior of `order (A \ {a})` as `a → ∞` inside `A`,
and `S h` is the supremum of `typicalOrder A` over all `A` with `order A ≤ h`.

Proved here:
* `at_most_two_bad` : if `3 • A` is cofinite, there are no three distinct `a ∈ A`
  for which `5 • (A \ {a})` fails to be cofinite;
* `typicalOrder_le_five` and `S_three_le_five` : `S 3 ≤ 5`;
* `S_three_eq_five_of_lowerBoundBasis` : the value `S 3 = 5`, attained, follows from
  the existence of a basis as in the written lower-bound construction
  (`LowerBoundBasis`).  The construction itself is **not** formalized here.
-/

open Pointwise Filter

namespace GrekosTypicalOrder

/-- `S` contains all sufficiently large natural numbers. -/
def Cofinite' (S : Set ℕ) : Prop := ∃ N, ∀ n ≥ N, n ∈ S

/-- The least positive `h` such that every sufficiently large integer is a sum of exactly
`h` elements of `A` (repetitions allowed); `⊤` if no such `h` exists. -/
noncomputable def order (A : Set ℕ) : ℕ∞ :=
  ⨅ (h : ℕ) (_ : 0 < h ∧ Cofinite' (h • A)), (h : ℕ∞)

/-- `limsup_{a → ∞, a ∈ A} order (A \ {a})`. -/
noncomputable def typicalOrder (A : Set ℕ) : ℕ∞ :=
  limsup (fun a => order (A \ {a})) (atTop ⊓ 𝓟 A)

/-- Grekos's `S(h) = max_{G(A) ≤ h} limsup_{a → ∞, a ∈ A} G(A \ {a})` (as a supremum). -/
noncomputable def S (h : ℕ) : ℕ∞ :=
  ⨆ (A : Set ℕ) (_ : order A ≤ h), typicalOrder A

/-! ### Elementary facts about `h • A` -/

lemma mem_two {S : Set ℕ} {n : ℕ} :
    n ∈ 2 • S ↔ ∃ x ∈ S, ∃ y ∈ S, x + y = n := by
  simp only [succ_nsmul, zero_nsmul, Set.mem_add, Set.mem_zero]
  constructor
  · rintro ⟨_, ⟨_, rfl, x, hx, rfl⟩, y, hy, rfl⟩
    exact ⟨x, hx, y, hy, by simp⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨x, ⟨0, rfl, x, hx, by simp⟩, y, hy, rfl⟩

lemma mem_three {S : Set ℕ} {n : ℕ} :
    n ∈ 3 • S ↔ ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, x + y + z = n := by
  rw [succ_nsmul]
  simp only [Set.mem_add, mem_two]
  constructor
  · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, z, hz, rfl⟩
    exact ⟨x, hx, y, hy, z, hz, rfl⟩
  · rintro ⟨x, hx, y, hy, z, hz, rfl⟩
    exact ⟨x + y, ⟨x, hx, y, hy, rfl⟩, z, hz, rfl⟩

lemma mem_four {S : Set ℕ} {n : ℕ} :
    n ∈ 4 • S ↔ ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, ∃ w ∈ S, x + y + z + w = n := by
  rw [succ_nsmul]
  simp only [Set.mem_add, mem_three]
  constructor
  · rintro ⟨_, ⟨x, hx, y, hy, z, hz, rfl⟩, w, hw, rfl⟩
    exact ⟨x, hx, y, hy, z, hz, w, hw, rfl⟩
  · rintro ⟨x, hx, y, hy, z, hz, w, hw, rfl⟩
    exact ⟨x + y + z, ⟨x, hx, y, hy, z, hz, rfl⟩, w, hw, rfl⟩

lemma mem_five {S : Set ℕ} {n : ℕ} :
    n ∈ 5 • S ↔ ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, ∃ w ∈ S, ∃ v ∈ S, x + y + z + w + v = n := by
  rw [succ_nsmul]
  simp only [Set.mem_add, mem_four]
  constructor
  · rintro ⟨_, ⟨x, hx, y, hy, z, hz, w, hw, rfl⟩, v, hv, rfl⟩
    exact ⟨x, hx, y, hy, z, hz, w, hw, v, hv, rfl⟩
  · rintro ⟨x, hx, y, hy, z, hz, w, hw, v, hv, rfl⟩
    exact ⟨x + y + z + w, ⟨x, hx, y, hy, z, hz, w, hw, rfl⟩, v, hv, rfl⟩

lemma five_mem {S : Set ℕ} {x y z w v : ℕ} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (hw : w ∈ S) (hv : v ∈ S) : x + y + z + w + v ∈ 5 • S :=
  mem_five.2 ⟨x, hx, y, hy, z, hz, w, hw, v, hv, rfl⟩

/-- `h • B` cofinite and `B` nonempty imply `(h + 1) • B` cofinite. -/
lemma cofinite_succ {B : Set ℕ} {h : ℕ} (hB : B.Nonempty) (hc : Cofinite' (h • B)) :
    Cofinite' ((h + 1) • B) := by
  obtain ⟨b, hb⟩ := hB
  obtain ⟨N, hN⟩ := hc
  refine ⟨N + b, fun n hn => ?_⟩
  rw [succ_nsmul]
  exact ⟨n - b, hN _ (by omega), b, hb, show n - b + b = n by omega⟩

lemma cofinite_mono {B : Set ℕ} {h k : ℕ} (hB : B.Nonempty) (hhk : h ≤ k)
    (hc : Cofinite' (h • B)) : Cofinite' (k • B) := by
  induction k, hhk using Nat.le_induction with
  | base => exact hc
  | succ k _ ih => exact cofinite_succ hB ih

lemma order_le_of_cofinite {A : Set ℕ} {h : ℕ} (hh : 0 < h) (hc : Cofinite' (h • A)) :
    order A ≤ h :=
  iInf₂_le h ⟨hh, hc⟩

/-- If `order B ≤ k` for some positive `k`, and `B` is nonempty, then `k • B` is
cofinite. -/
lemma cofinite_of_order_le {B : Set ℕ} {k : ℕ} (hB : B.Nonempty) (hk : order B ≤ k) :
    0 < k → Cofinite' (k • B) := by
  intro hk0
  by_contra hcon
  have : (k : ℕ∞) < order B := by
    unfold order
    rw [lt_iInf_iff]
    refine ⟨((k + 1 : ℕ) : ℕ∞), by exact_mod_cast Nat.lt_succ_self k, ?_⟩
    intro h
    refine le_iInf fun hh => ?_
    have hkh : k < h := by
      by_contra hle
      exact hcon (cofinite_mono hB (not_lt.1 hle) hh.2)
    exact_mod_cast hkh
  exact absurd hk (not_le.2 this)

/-- A cofinite `3 • A` forces `A` to be unbounded. -/
lemma exists_gt_of_three {A : Set ℕ} (hA : Cofinite' (3 • A)) (M : ℕ) :
    ∃ a ∈ A, M < a := by
  obtain ⟨N, hN⟩ := hA
  obtain ⟨x, hx, y, hy, z, hz, hs⟩ := mem_three.1 (hN (N + 3 * M + 3) (by omega))
  by_cases h1 : M < x
  · exact ⟨x, hx, h1⟩
  by_cases h2 : M < y
  · exact ⟨y, hy, h2⟩
  exact ⟨z, hz, by omega⟩

/-! ### The upper bound -/

/-- `a` is *bad* when `5 • (A \ {a})` misses infinitely many positive integers. -/
def Bad (A : Set ℕ) (a : ℕ) : Prop := a ∈ A ∧ ¬ Cofinite' (5 • (A \ {a}))

/-- The pair constraint: for bad `a`, no nontrivial `a + x = p + q` with `x, p, q ∈ A \ {a}`. -/
lemma pair_constraint {A : Set ℕ} (hA : Cofinite' (3 • A)) {a x p q : ℕ} (hbad : Bad A a)
    (hx : x ∈ A) (hp : p ∈ A) (hq : q ∈ A) (hxa : x ≠ a) (hpa : p ≠ a) (hqa : q ≠ a)
    (heq : a + x = p + q) : False := by
  apply hbad.2
  obtain ⟨N, hN⟩ := hA
  have mB : ∀ {y}, y ∈ A → y ≠ a → y ∈ A \ {a} := fun hy hya => ⟨hy, hya⟩
  refine ⟨N + 2 * x + 3 * a + 1, fun z hz => ?_⟩
  obtain ⟨s₁, h₁, s₂, h₂, s₃, h₃, hs⟩ := mem_three.1 (hN (z - 2 * x) (by omega))
  have hz' : z = s₁ + s₂ + s₃ + x + x := by omega
  by_cases e₁ : s₁ = a <;> by_cases e₂ : s₂ = a <;> by_cases e₃ : s₃ = a
  · omega
  · have : z = p + q + p + q + s₃ := by subst e₁ e₂; omega
    rw [this]; exact five_mem (mB hp hpa) (mB hq hqa) (mB hp hpa) (mB hq hqa) (mB h₃ e₃)
  · have : z = p + q + p + q + s₂ := by subst e₁ e₃; omega
    rw [this]; exact five_mem (mB hp hpa) (mB hq hqa) (mB hp hpa) (mB hq hqa) (mB h₂ e₂)
  · have : z = p + q + s₂ + s₃ + x := by subst e₁; omega
    rw [this]; exact five_mem (mB hp hpa) (mB hq hqa) (mB h₂ e₂) (mB h₃ e₃) (mB hx hxa)
  · have : z = p + q + p + q + s₁ := by subst e₂ e₃; omega
    rw [this]; exact five_mem (mB hp hpa) (mB hq hqa) (mB hp hpa) (mB hq hqa) (mB h₁ e₁)
  · have : z = p + q + s₁ + s₃ + x := by subst e₂; omega
    rw [this]; exact five_mem (mB hp hpa) (mB hq hqa) (mB h₁ e₁) (mB h₃ e₃) (mB hx hxa)
  · have : z = p + q + s₁ + s₂ + x := by subst e₃; omega
    rw [this]; exact five_mem (mB hp hpa) (mB hq hqa) (mB h₁ e₁) (mB h₂ e₂) (mB hx hxa)
  · rw [hz']; exact five_mem (mB h₁ e₁) (mB h₂ e₂) (mB h₃ e₃) (mB hx hxa) (mB hx hxa)

/-- **Upper bound (main lemma).** If every sufficiently large integer is a sum of three
elements of `A`, then there are no three distinct elements `b, c, d ∈ A` such that, for
each of them, infinitely many integers fail to be sums of five elements of `A` with that
element deleted. -/
theorem at_most_two_bad {A : Set ℕ} (hA : Cofinite' (3 • A)) {b c d : ℕ}
    (hb : Bad A b) (hc : Bad A c) (hd : Bad A d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    False := by
  -- an auxiliary element `e`, larger than `b, c, d`
  obtain ⟨e, heA, he⟩ := exists_gt_of_three hA (b + c + d)
  have hec : e ≠ c := by omega
  have hed : e ≠ d := by omega
  have heb : e ≠ b := by omega
  set K := c + d + e with hK
  -- membership in `U = {c, d, e}`
  let U : ℕ → Prop := fun u => u = c ∨ u = d ∨ u = e
  have hUle : ∀ {u}, U u → u ≤ K := by
    rintro u (rfl | rfl | rfl) <;> omega
  have hUA : ∀ {u}, U u → u ∈ A := by
    rintro u (rfl | rfl | rfl)
    exacts [hc.1, hd.1, heA]
  -- (O): no `u + x = v + y` with `u ≠ v` in `U` and `x, y ∈ A` larger than `K`
  have hO : ∀ {u v x y}, U u → U v → u ≠ v → x ∈ A → y ∈ A → K < x → K < y →
      u + x = v + y → False := by
    intro u v x y hu hv huv hx hy hxK hyK heq
    have hu' := hUle hu
    have hv' := hUle hv
    -- one of `u, v` is bad
    have : Bad A u ∨ Bad A v := by
      rcases hu with rfl | rfl | rfl
      · exact Or.inl hc
      · exact Or.inl hd
      · rcases hv with rfl | rfl | rfl
        · exact Or.inr hc
        · exact Or.inr hd
        · exact absurd rfl huv
    rcases this with hbu | hbv
    · exact pair_constraint hA hbu hx (hUA hv) hy (by omega) (Ne.symm huv) (by omega) heq
    · exact pair_constraint hA hbv hy (hUA hu) hx (by omega) huv (by omega) heq.symm
  obtain ⟨N, hN⟩ := hA
  -- Step 1: a missing five-term sum `n` for the deletion of `b`
  obtain ⟨n, hn, hn5⟩ : ∃ n ≥ N + b + 5 * K + 1, n ∉ 5 • (A \ {b}) := by
    by_contra hcon
    push Not at hcon
    exact hb.2 ⟨_, hcon⟩
  have mBb : ∀ {y}, y ∈ A → y ≠ b → y ∈ A \ {b} := fun hy hyb => ⟨hy, hyb⟩
  have mBc : ∀ {y}, y ∈ A → y ≠ c → y ∈ A \ {c} := fun hy hyc => ⟨hy, hyc⟩
  have hUb : ∀ {u}, U u → u ≠ b := by
    rintro u (rfl | rfl | rfl)
    exacts [Ne.symm hbc, Ne.symm hbd, heb]
  -- every `n - v - u` (`v, u ∈ U`) is `b +` a pair sum
  have hrow : ∀ {v u}, U v → U u → ∃ p ∈ A, ∃ q ∈ A, n = b + v + u + p + q := by
    intro v u hv hu
    have hv' := hUle hv
    have hu' := hUle hu
    obtain ⟨s₁, h₁, s₂, h₂, s₃, h₃, hs⟩ := mem_three.1 (hN (n - v - u) (by omega))
    by_cases e₁ : s₁ = b
    · exact ⟨s₂, h₂, s₃, h₃, by omega⟩
    by_cases e₂ : s₂ = b
    · exact ⟨s₁, h₁, s₃, h₃, by omega⟩
    by_cases e₃ : s₃ = b
    · exact ⟨s₁, h₁, s₂, h₂, by omega⟩
    exfalso
    apply hn5
    have : n = s₁ + s₂ + s₃ + v + u := by omega
    rw [this]
    exact five_mem (mBb h₁ e₁) (mBb h₂ e₂) (mBb h₃ e₃) (mBb (hUA hv) (hUb hv))
      (mBb (hUA hu) (hUb hu))
  -- `P v u`: the entry `n - b - v - u` lies in `c + A`
  let P : ℕ → ℕ → Prop := fun v u => ∃ x ∈ A, n = b + v + u + c + x
  -- in each row at most one entry lies in `c + A`
  have hrowOne : ∀ {v u u'}, U v → U u → U u' → u ≠ u' → P v u → P v u' → False := by
    rintro v u u' hv hu hu' huu' ⟨x, hx, hxe⟩ ⟨y, hy, hye⟩
    have := hUle hv; have := hUle hu; have := hUle hu'
    exact hO hu hu' huu' hx hy (by omega) (by omega) (by omega)
  have hU_c : U c := Or.inl rfl
  have hU_d : U d := Or.inr (Or.inl rfl)
  have hU_e : U e := Or.inr (Or.inr rfl)
  -- the data attached to a selected row `v` (with `¬ P v c`)
  have hsel : ∀ {v}, U v → ¬ P v c →
      ∃ p q u p' q', p ∈ A \ {c} ∧ q ∈ A \ {c} ∧ u ∈ A \ {c} ∧ p' ∈ A \ {c} ∧
        q' ∈ A \ {c} ∧ n = b + v + c + p + q ∧ c + p + q = u + p' + q' := by
    intro v hv hPv
    obtain ⟨p, hp, q, hq, hpq⟩ := hrow hv hU_c
    have hpc : p ≠ c := by
      rintro rfl; exact hPv ⟨q, hq, by omega⟩
    have hqc : q ≠ c := by
      rintro rfl; exact hPv ⟨p, hp, by omega⟩
    -- choose `u ∈ {d, e}` with `¬ P v u`
    have : ∃ u, (u = d ∨ u = e) ∧ ¬ P v u := by
      by_cases hPd : P v d
      · refine ⟨e, Or.inr rfl, fun hPe => hrowOne hv hU_d hU_e (Ne.symm hed) hPd hPe⟩
      · exact ⟨d, Or.inl rfl, hPd⟩
    obtain ⟨u, hu, hPu⟩ := this
    have huU : U u := by rcases hu with rfl | rfl <;> simp [U]
    obtain ⟨p', hp', q', hq', hpq'⟩ := hrow hv huU
    have hp'c : p' ≠ c := by
      rintro rfl; exact hPu ⟨q', hq', by omega⟩
    have hq'c : q' ≠ c := by
      rintro rfl; exact hPu ⟨p', hp', by omega⟩
    have huc : u ≠ c := by rcases hu with rfl | rfl <;> omega
    exact ⟨p, q, u, p', q', mBc hp hpc, mBc hq hqc, mBc (hUA huU) huc, mBc hp' hp'c,
      mBc hq' hq'c, hpq, by omega⟩
  -- choose two different selected rows
  have hrows : ∃ v w, U v ∧ U w ∧ v ≠ w ∧ ¬ P v c ∧ ¬ P w c := by
    -- `P v c` for two different `v` contradicts the row claim in row `c`
    have key : ∀ {v w}, U v → U w → v ≠ w → P v c → P w c → False := by
      rintro v w hv hw hvw ⟨x, hx, hxe⟩ ⟨y, hy, hye⟩
      exact hrowOne hU_c hv hw hvw ⟨x, hx, by omega⟩ ⟨y, hy, by omega⟩
    by_cases h1 : P c c
    · refine ⟨d, e, hU_d, hU_e, Ne.symm hed, fun h => key hU_c hU_d hcd h1 h,
        fun h => key hU_c hU_e (Ne.symm hec) h1 h⟩
    · by_cases h2 : P d c
      · exact ⟨c, e, hU_c, hU_e, Ne.symm hec, h1, fun h => key hU_d hU_e (Ne.symm hed) h2 h⟩
      · exact ⟨c, d, hU_c, hU_d, hcd, h1, h2⟩
  obtain ⟨v, w, hv, hw, hvw, hPv, hPw⟩ := hrows
  obtain ⟨pv, qv, uv, pv', qv', hpv, hqv, huv, hpv', hqv', hnv, hrepv⟩ := hsel hv hPv
  obtain ⟨pw, qw, uw, pw', qw', hpw, hqw, huw, hpw', hqw', hnw, hrepw⟩ := hsel hw hPw
  -- Step 2: a missing five-term sum `m` for the deletion of `c`
  obtain ⟨m, hm, hm5⟩ : ∃ m ≥ N + n + 2 * c + K + 1, m ∉ 5 • (A \ {c}) := by
    by_contra hcon
    push Not at hcon
    exact hc.2 ⟨_, hcon⟩
  -- for a selected row, `m - (p + q) = 2c + x` with `x ∈ A`, `x > K`
  have hstep2 : ∀ {p q u p' q'}, p ∈ A \ {c} → q ∈ A \ {c} → u ∈ A \ {c} → p' ∈ A \ {c} →
      q' ∈ A \ {c} → p + q ≤ n → c + p + q = u + p' + q' →
      ∃ x ∈ A, m = c + c + x + p + q := by
    intro p q u p' q' hp hq hu hp' hq' hpqn hrep
    obtain ⟨s₁, h₁, s₂, h₂, s₃, h₃, hs⟩ := mem_three.1 (hN (m - (p + q)) (by omega))
    have hm' : m = s₁ + s₂ + s₃ + p + q := by omega
    by_cases e₁ : s₁ = c <;> by_cases e₂ : s₂ = c <;> by_cases e₃ : s₃ = c
    · exact ⟨s₃, h₃, by subst e₁ e₂; omega⟩
    · exact ⟨s₃, h₃, by subst e₁ e₂; omega⟩
    · exact ⟨s₂, h₂, by subst e₁ e₃; omega⟩
    · exfalso; apply hm5
      have : m = u + p' + q' + s₂ + s₃ := by subst e₁; omega
      rw [this]; exact five_mem hu hp' hq' (mBc h₂ e₂) (mBc h₃ e₃)
    · exact ⟨s₁, h₁, by subst e₂ e₃; omega⟩
    · exfalso; apply hm5
      have : m = u + p' + q' + s₁ + s₃ := by subst e₂; omega
      rw [this]; exact five_mem hu hp' hq' (mBc h₁ e₁) (mBc h₃ e₃)
    · exfalso; apply hm5
      have : m = u + p' + q' + s₁ + s₂ := by subst e₃; omega
      rw [this]; exact five_mem hu hp' hq' (mBc h₁ e₁) (mBc h₂ e₂)
    · exfalso; apply hm5
      rw [hm']; exact five_mem (mBc h₁ e₁) (mBc h₂ e₂) (mBc h₃ e₃) hp hq
  obtain ⟨xv, hxv, hmv⟩ := hstep2 hpv hqv huv hpv' hqv' (by omega) hrepv
  obtain ⟨xw, hxw, hmw⟩ := hstep2 hpw hqw huw hpw' hqw' (by omega) hrepw
  have := hUle hv
  have := hUle hw
  exact hO hw hv (Ne.symm hvw) hxv hxw (by omega) (by omega) (by omega)

/-- The set of bad elements is finite (it has at most two elements). -/
lemma bad_finite {A : Set ℕ} (hA : Cofinite' (3 • A)) : {a | Bad A a}.Finite := by
  by_contra hinf
  have hinf' : {a | Bad A a}.Infinite := hinf
  obtain ⟨b, hb⟩ := hinf'.nonempty
  obtain ⟨c, hc, hcb⟩ := (hinf'.sdiff (Set.finite_singleton b)).nonempty
  obtain ⟨d, hd, hdbc⟩ := (hinf'.sdiff ((Set.finite_singleton b).insert c)).nonempty
  simp only [Set.mem_singleton_iff, Set.mem_insert_iff, not_or] at hcb hdbc
  exact at_most_two_bad hA hb hc hd (Ne.symm hcb) (Ne.symm hdbc.2) (Ne.symm hdbc.1)

/-- **Upper bound, counting form.** If `3 • A` is cofinite, at most two elements
`a ∈ A` have `5 • (A \ {a})` non-cofinite. -/
theorem bad_ncard_le_two {A : Set ℕ} (hA : Cofinite' (3 • A)) :
    {a | Bad A a}.ncard ≤ 2 := by
  by_contra h
  obtain ⟨b, c, d, hb, hc, hd, hbc, hbd, hcd⟩ :=
    (Set.two_lt_ncard_iff (bad_finite hA)).1 (not_le.1 h)
  exact at_most_two_bad hA hb hc hd hbc hbd hcd

lemma cofinite_of_order_le_three {A : Set ℕ} (h : order A ≤ 3) : Cofinite' (3 • A) := by
  by_cases hA : A.Nonempty
  · exact cofinite_of_order_le hA (by exact_mod_cast h) (by omega)
  · -- an empty `A` has infinite order
    exfalso
    rw [Set.not_nonempty_iff_eq_empty] at hA
    subst hA
    have : order (∅ : Set ℕ) = ⊤ := by
      unfold order
      refine iInf₂_eq_top.2 fun k hk => ?_
      exfalso
      obtain ⟨hk0, N, hN⟩ := hk
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hk0
      have := hN N le_rfl
      rw [succ_nsmul, Set.add_empty] at this
      exact this
    rw [this] at h
    exact absurd h (by decide)

/-- **Upper bound.** For every `A` with `order A ≤ 3`, all but finitely many deletions
`A \ {a}` have order at most five; hence the typical order is at most five. -/
theorem typicalOrder_le_five {A : Set ℕ} (h : order A ≤ 3) : typicalOrder A ≤ 5 := by
  have hA := cofinite_of_order_le_three h
  obtain ⟨M, hM⟩ := (bad_finite hA).bddAbove
  refine limsup_le_of_le (h := ?_)
  have h1 : ∀ᶠ a in (atTop ⊓ 𝓟 A : Filter ℕ), M < a ∧ a ∈ A :=
    ((eventually_gt_atTop M).filter_mono inf_le_left).and
      ((eventually_principal.2 fun _ h => h).filter_mono inf_le_right)
  filter_upwards [h1] with a ⟨haM, haA⟩
  have hnb : ¬ Bad A a := fun hb => absurd (hM hb) (not_le.2 haM)
  have hc : Cofinite' (5 • (A \ {a})) := by
    by_contra hcon; exact hnb ⟨haA, hcon⟩
  exact_mod_cast order_le_of_cofinite (h := 5) (by omega) hc

/-- **`S(3) ≤ 5`.** -/
theorem S_three_le_five : S 3 ≤ 5 :=
  iSup₂_le fun _ h => typicalOrder_le_five h

/-! ### The lower bound, as a hypothesis -/

/-- The object produced by the written lower-bound construction (`lower.md`): a set
`A ⊆ ℕ` whose threefold sumset is cofinite, with infinitely many `b ∈ A` such that
`4 • (A \ {b})` is not cofinite.  Its existence is **not** proved in this file. -/
def LowerBoundBasis (A : Set ℕ) : Prop :=
  Cofinite' (3 • A) ∧ {b | b ∈ A ∧ ¬ Cofinite' (4 • (A \ {b}))}.Infinite

/-- A basis as in the lower-bound construction has typical order exactly five. -/
theorem typicalOrder_eq_five_of_lowerBoundBasis {A : Set ℕ} (hA : LowerBoundBasis A) :
    order A ≤ 3 ∧ typicalOrder A = 5 := by
  have h3 : order A ≤ 3 := by exact_mod_cast order_le_of_cofinite (h := 3) (by omega) hA.1
  refine ⟨h3, le_antisymm (typicalOrder_le_five h3) ?_⟩
  refine le_limsup_of_frequently_le ?_
  rw [Filter.frequently_iff]
  intro U hU
  obtain ⟨V, hV, W, hW, rfl⟩ := mem_inf_iff.1 hU
  obtain ⟨M, hM⟩ := mem_atTop_sets.1 hV
  obtain ⟨b, ⟨hbA, hb4⟩, hbM⟩ := hA.2.exists_gt M
  refine ⟨b, ⟨hM b hbM.le, mem_principal.1 hW hbA⟩, ?_⟩
  by_contra hlt
  push Not at hlt
  have h4 : order (A \ {b}) ≤ (4 : ℕ) := by
    have := Order.le_of_lt_add_one (x := order (A \ {b})) (y := 4) (by convert hlt using 1; rfl)
    exact_mod_cast this
  -- `A \ {b}` is nonempty since `A` is unbounded
  obtain ⟨a, haA, hab⟩ := exists_gt_of_three hA.1 b
  exact hb4 (cofinite_of_order_le ⟨a, haA, by simp; omega⟩ h4 (by omega))

/-- **`S(3) = 5`, conditional on the lower-bound construction.**  Given any basis
`A` as produced in `lower.md`, Grekos's `S 3` equals `5` and the supremum is attained. -/
theorem S_three_eq_five_of_lowerBoundBasis (h : ∃ A, LowerBoundBasis A) :
    S 3 = 5 ∧ ∃ A : Set ℕ, order A ≤ 3 ∧ typicalOrder A = 5 := by
  obtain ⟨A, hA⟩ := h
  obtain ⟨h3, h5⟩ := typicalOrder_eq_five_of_lowerBoundBasis hA
  refine ⟨le_antisymm S_three_le_five ?_, A, h3, h5⟩
  rw [← h5]
  exact le_iSup₂ (f := fun A (_ : order A ≤ ((3 : ℕ) : ℕ∞)) => typicalOrder A) A h3

end GrekosTypicalOrder

#print axioms GrekosTypicalOrder.at_most_two_bad
#print axioms GrekosTypicalOrder.bad_ncard_le_two
#print axioms GrekosTypicalOrder.typicalOrder_le_five
#print axioms GrekosTypicalOrder.S_three_le_five
#print axioms GrekosTypicalOrder.S_three_eq_five_of_lowerBoundBasis
