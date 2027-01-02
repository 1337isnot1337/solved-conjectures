import Conjectures.AbelianPlanarDifferenceSets.CubeGroup
import Mathlib.Algebra.Group.Prod

/-!
# The nine factors of three independent scalars

Three independent scalars of order three, the first being the order `n`, divide the point group
into nine parts over the subgroup fixed by `n`, indexed by the affine plane over the field of three
elements. All nine parts are nontrivial, and each line of the plane gives a smaller planar order.
-/

namespace AbelianPlanarDifferenceSets

open Finset

/-- Points of the affine plane of order three. -/
abbrev Pt := Fin 3 × Fin 3

/-- The exponent of the action of `n ^ δ t ^ β r ^ γ` at a point, relative to `n`. -/
def ex (δ β γ : ℕ) (p : Pt) : ℕ := δ + 2 * p.1 * β + 2 * p.2 * γ

/-- The third point on the line through two points. -/
def third (p q : Pt) : Pt := -(p + q)

section FiniteChecks

/-- A scalar vanishing exactly on the line through two distinct points. -/
theorem line_through : ∀ p q : Pt, p ≠ q → ∃ δ β γ : Fin 3,
    ex δ β γ p % 3 = 0 ∧ ex δ β γ q % 3 = 0 ∧
      ∀ s : Pt, ex δ β γ s % 3 = 0 → s = p ∨ s = q ∨ s = third p q := by decide

/-- A scalar vanishing at one point and not at another. -/
theorem separate : ∀ p q : Pt, p ≠ q → ∃ δ β γ : Fin 3,
    ex δ β γ p % 3 = 0 ∧ ex δ β γ q % 3 ≠ 0 := by decide

/-- A set that is closed under third points and not contained in a line is the whole plane. -/
theorem plane_full (f : Pt → Bool) (hspan : ∀ δ β γ : Fin 3, ¬ (δ = 0 ∧ β = 0 ∧ γ = 0) →
      ∃ p, f p = true ∧ ex δ β γ p % 3 ≠ 0)
    (hcl : ∀ p q, p ≠ q → f p = true → f q = true → f (third p q) = true) : ∀ p, f p = true := by
  have noncol : ∀ p q : Pt, p ≠ q → ∃ δ β γ : Fin 3, ¬ (δ = 0 ∧ β = 0 ∧ γ = 0) ∧
      ∀ r : Pt, ex δ β γ r % 3 ≠ 0 → r ≠ p ∧ r ≠ q ∧ r ≠ third p q := by decide
  have gen : ∀ p q r : Pt, p ≠ q → r ≠ p → r ≠ q → r ≠ third p q → ∀ s : Pt,
      s = p ∨ s = q ∨ s = r ∨ s = third p q ∨ s = third p r ∨ s = third q r ∨
      (third p q ≠ r ∧ s = third (third p q) r) ∨ (third p r ≠ q ∧ s = third (third p r) q) ∨
      (third q r ≠ p ∧ s = third (third q r) p) := by decide
  obtain ⟨p, hp, -⟩ := hspan 1 0 0 (by decide)
  obtain ⟨q, hq, hpq⟩ : ∃ q, f q = true ∧ p ≠ q := by
    have : ∀ p : Pt, ∃ δ β γ : Fin 3, ¬ (δ = 0 ∧ β = 0 ∧ γ = 0) ∧ ex δ β γ p % 3 = 0 := by decide
    obtain ⟨δ, β, γ, h1, h2⟩ := this p
    obtain ⟨q, hq, h3⟩ := hspan δ β γ h1
    exact ⟨q, hq, fun e => h3 (e ▸ h2)⟩
  obtain ⟨δ, β, γ, h1, h2⟩ := noncol p q hpq
  obtain ⟨r, hr, h3⟩ := hspan δ β γ h1
  obtain ⟨r1, r2, r3⟩ := h2 r h3
  have a1 := hcl p q hpq hp hq
  have a2 := hcl p r r1.symm hp hr
  have a3 := hcl q r r2.symm hq hr
  intro s
  rcases gen p q r hpq r1 r2 r3 s with h | h | h | h | h | h | ⟨h', h⟩ | ⟨h', h⟩ | ⟨h', h⟩ <;>
    rw [h]
  · exact hp
  · exact hq
  · exact hr
  · exact a1
  · exact a2
  · exact a3
  · exact hcl _ _ h' a1 hr
  · exact hcl _ _ h' a2 hq
  · exact hcl _ _ h' a3 hp

end FiniteChecks

open scoped Classical

universe u
variable {G : Type u} [AddCommGroup G]

/-- The scalar with exponents `δ, β, γ`. -/
def wt (n t r δ β γ : ℕ) : ℕ := n ^ δ * t ^ β * r ^ γ

/-- The part of the group at a point, together with the subgroup fixed by `n`. -/
def part (G : Type u) [AddCommGroup G] (n t r : ℕ) (p : Pt) : AddSubgroup G :=
  Fix G (n ^ (p.1 : ℕ) * t) ⊓ Fix G (n ^ (p.2 : ℕ) * r)

section Parts
variable {D : Finset G} {n t r : ℕ}

theorem Triple.pair_r (h : Triple D n t r) : Pair 3 D n r :=
  ⟨h.pair.inv_s, h.inv_c, h.pair.pow_s, h.pow_c, h.pair.ne_one, fun i => by
    obtain ⟨x, hx⟩ := h.indep i 0
    exact ⟨x, by rwa [pow_zero, mul_one] at hx⟩⟩

theorem Triple.inv_wt (h : Triple D n t r) (δ β γ : ℕ) : Inv D (wt n t r δ β γ) :=
  ((h.pair.inv_s.pow δ).mul (h.pair.inv_t.pow β)).mul (h.inv_c.pow γ)

theorem Triple.pow_wt (h : Triple D n t r) (δ β γ : ℕ) (x : G) :
    wt n t r δ β γ ^ 3 • x = x := by
  have e : wt n t r δ β γ ^ 3 = (n ^ 3) ^ δ * (t ^ 3) ^ β * (r ^ 3) ^ γ := by unfold wt; ring
  rw [e, mul_smul, mul_smul, smul_pow_of_fix (h.pow_c x), smul_pow_of_fix (h.pair.pow_t x),
    smul_pow_of_fix (h.pair.pow_s x)]

theorem Triple.fix_le [Finite G] (hD : IsPlanarDifferenceSet D n) (h : Triple D n t r)
    (δ β γ : ℕ) : Fix G n ≤ Fix G (wt n t r δ β γ) := fix_order_le hD (h.pow_wt δ β γ)

theorem Triple.fix_le_part [Finite G] (hD : IsPlanarDifferenceSet D n) (h : Triple D n t r)
    (p : Pt) : Fix G n ≤ part G n t r p := by
  intro x hx
  exact ⟨Pair.le_sc (some p.1) ⟨hx, fix_order_le hD h.pair.pow_t hx⟩,
    Pair.le_sc (some p.2) ⟨hx, fix_order_le hD h.pow_c hx⟩⟩

theorem act_of_fix {i k : ℕ} {x : G} (hn : n ^ 3 • x = x) (h : (n ^ i * k) • x = x) :
    k • x = n ^ (2 * i) • x := by
  have h1 := congrArg (fun y => n ^ (2 * i) • y) h
  simp only [smul_smul] at h1
  rw [← mul_assoc, ← pow_add, mul_smul, show 2 * i + i = 3 * i by ring, pow_mul,
    smul_pow_of_fix (x := k • x) (by rw [smul_comm, hn])] at h1
  exact h1

theorem pow_act {k a : ℕ} {x : G} (h : k • x = n ^ a • x) (β : ℕ) :
    k ^ β • x = n ^ (a * β) • x := by
  induction β with
  | zero => simp
  | succ β ih => rw [pow_succ, mul_smul, h, smul_comm, ih, smul_smul, ← pow_add]; congr 2; ring

theorem Triple.act_part (h : Triple D n t r) {p : Pt} {x : G} (hx : x ∈ part G n t r p)
    (δ β γ : ℕ) : wt n t r δ β γ • x = n ^ ex δ β γ p • x := by
  have h1 := act_of_fix (h.pair.pow_s x) hx.1
  have h2 := act_of_fix (h.pair.pow_s x) hx.2
  unfold wt ex
  rw [mul_smul, pow_act h2, smul_comm, mul_smul, pow_act h1, smul_smul, smul_smul, ← pow_add,
    ← pow_add]
  congr 2; ring

theorem fix_of_pow (h3 : ∀ x : G, n ^ 3 • x = x) {i : ℕ} (hi : i % 3 ≠ 0) {x : G}
    (h : n ^ i • x = x) : n • x = x := by
  refine smul_of_coprime (a := i) (b := 3) ?_ h (h3 x)
  apply Nat.Coprime.symm
  rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
  omega

theorem Triple.fixes_part (h : Triple D n t r) {p : Pt} {δ β γ : ℕ} (he : ex δ β γ p % 3 = 0) :
    part G n t r p ≤ Fix G (wt n t r δ β γ) := by
  intro x hx
  rw [mem_Fix, h.act_part hx, pow_mod_three (h.pair.pow_s x), he, pow_zero, one_smul]

theorem Triple.fix_of_part (h : Triple D n t r) {p : Pt} {δ β γ : ℕ} (he : ex δ β γ p % 3 ≠ 0)
    {x : G} (hx : x ∈ part G n t r p) (hw : wt n t r δ β γ • x = x) : n • x = x := by
  rw [h.act_part hx] at hw
  exact fix_of_pow h.pair.pow_s he hw

theorem Triple.part_inf (h : Triple D n t r)
    {p q : Pt} (hpq : p ≠ q) : part G n t r p ⊓ part G n t r q ≤ Fix G n := by
  rintro x ⟨⟨h1, h2⟩, h3, h4⟩
  by_cases he : p.1 = q.1
  · have he2 : p.2 ≠ q.2 := fun e => hpq (Prod.ext he e)
    exact (h.pair_r.inf_le Nat.prime_three (some p.2) (some q.2) (by simpa using he2) ⟨h2, h4⟩).1
  · exact (h.pair.inf_le Nat.prime_three (some p.1) (some q.1) (by simpa using he) ⟨h1, h3⟩).1

theorem Triple.primary [Finite G] (hD : IsPlanarDifferenceSet D n) (h : Triple D n t r) {p : ℕ}
    (hp : p.Prime) : ∃ q : Pt, ∀ x : G, Primary p x → x ∈ part G n t r q := by
  have hodd : ¬ 2 ∣ Nat.card G := by rw [hD.card_group]; exact v_odd n
  obtain ⟨i, hi⟩ := h.pair.primary hodd Nat.prime_three hp
  obtain ⟨j, hj⟩ := h.pair_r.primary hodd Nat.prime_three hp
  cases i with
  | none => exact ⟨(0, 0), fun x hx => h.fix_le_part hD _ (hi x hx)⟩
  | some i =>
    cases j with
    | none => exact ⟨(0, 0), fun x hx => h.fix_le_part hD _ (hj x hx)⟩
    | some j => exact ⟨(i, j), fun x hx => ⟨hi x hx, hj x hx⟩⟩

theorem Triple.closed_part (hD : IsPlanarDifferenceSet D n) (h : Triple D n t r) (p : Pt) :
    Closed D (part G n t r p) :=
  (h.pair.closed_sc hD.diff (some p.1)).inf (h.pair_r.closed_sc hD.diff (some p.2))

theorem Triple.closed_wt (hD : IsPlanarDifferenceSet D n) (h : Triple D n t r) (δ β γ : ℕ) :
    Closed D (Fix G (wt n t r δ β γ)) := closed_Fix hD.diff (h.inv_wt δ β γ)

/-- No nontrivial scalar combination acts trivially. -/
theorem Triple.faithful (h : Triple D n t r) (δ β γ : Fin 3) (h0 : ¬ (δ = 0 ∧ β = 0 ∧ γ = 0)) :
    ∃ x : G, wt n t r δ β γ • x ≠ x := by
  by_contra hcon
  push Not at hcon
  have key : ∀ (k : ℕ), (∀ x : G, k ^ 3 • x = x) → ∀ a b : ℕ, a % 3 = b % 3 → ∀ x : G,
      k ^ a • x = k ^ b • x := fun k hk a b hab x => by
    rw [pow_mod_three (hk x), hab, ← pow_mod_three (hk x)]
  have kn := key n h.pair.pow_s
  have kt := key t h.pair.pow_t
  have kr := key r h.pow_c
  by_cases hγ : γ = 0
  · subst hγ
    by_cases hβ : β = 0
    · subst hβ
      have hδ : (δ : ℕ) % 3 ≠ 0 := fun e => h0 ⟨Fin.ext (by have := δ.2; simp; omega), rfl, rfl⟩
      obtain ⟨x, hx⟩ := h.pair.ne_one
      apply hx
      have h1 := hcon x
      unfold wt at h1
      simp only [Fin.val_zero, pow_zero, mul_one] at h1
      exact fix_of_pow h.pair.pow_s hδ h1
    · have hβ' : (β : ℕ) = 1 ∨ (β : ℕ) = 2 := by
        have := β.2
        have : (β : ℕ) ≠ 0 := fun e => hβ (Fin.ext e)
        omega
      obtain ⟨x, hx⟩ := h.pair.indep (2 * β * δ)
      apply hx
      have h1 : (n ^ (δ : ℕ) * t ^ (β : ℕ)) ^ (β : ℕ) • x = x :=
        smul_pow_of_fix (by have := hcon x; unfold wt at this; simpa using this) _
      have h2 : n ^ ((β : ℕ) * δ) • t • x = x := by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_smul, kt (β * β) 1 (by
          rcases hβ' with e | e <;> rw [e]) x, pow_one, mul_comm (δ : ℕ)] at h1
        exact h1
      rw [← mul_smul] at h2
      rw [act_of_fix (h.pair.pow_s x) h2, mul_assoc]
  · have hγ' : (γ : ℕ) = 1 ∨ (γ : ℕ) = 2 := by
      have := γ.2
      have : (γ : ℕ) ≠ 0 := fun e => hγ (Fin.ext e)
      omega
    obtain ⟨x, hx⟩ := h.indep (2 * (γ * δ)) (2 * (γ * β))
    apply hx
    have h1 : wt n t r δ β γ ^ (γ : ℕ) • x = x := smul_pow_of_fix (hcon x) _
    have e : wt n t r δ β γ ^ (γ : ℕ) =
        n ^ ((γ : ℕ) * δ) * t ^ ((γ : ℕ) * β) * r ^ ((γ : ℕ) * γ) := by unfold wt; ring
    rw [e, mul_smul, kr (γ * γ) 1 (by rcases hγ' with e | e <;> rw [e]) x, pow_one] at h1
    have h2 := congrArg (fun y => (n ^ (2 * ((γ : ℕ) * δ)) * t ^ (2 * ((γ : ℕ) * β))) • y) h1
    simp only [smul_smul] at h2
    rw [← h2]
    have e2 : n ^ (2 * ((γ : ℕ) * δ)) * t ^ (2 * ((γ : ℕ) * β)) *
        (n ^ ((γ : ℕ) * δ) * t ^ ((γ : ℕ) * β) * r) =
        (n ^ 3) ^ ((γ : ℕ) * δ) * ((t ^ 3) ^ ((γ : ℕ) * β) * r) := by ring
    rw [e2, mul_smul, mul_smul, smul_pow_of_fix (h.pair.pow_t _), smul_pow_of_fix (h.pair.pow_s _)]

end Parts

/-- The points on a line. -/
def line (δ β γ : ℕ) : Finset Pt := univ.filter (fun p => ex δ β γ p % 3 = 0)

theorem mem_line {δ β γ : ℕ} {p : Pt} : p ∈ line δ β γ ↔ ex δ β γ p % 3 = 0 := by
  simp [line]

/-- The orders of the nine parts. -/
structure PartOrders (G : Type u) [AddCommGroup G] (n t r : ℕ) (h : Pt → ℕ) : Prop where
  card_part : ∀ p, Nat.card (part G n t r p) = Nat.gcd 3 (v n) * h p
  all : v n = Nat.gcd 3 (v n) * ∏ p, h p
  cop : ∀ p q, p ≠ q → (h p).Coprime (h q)
  card_line : ∀ δ β γ : ℕ, (line δ β γ).Nonempty →
    Nat.card (Fix G (wt n t r δ β γ)) = Nat.gcd 3 (v n) * ∏ p ∈ line δ β γ, h p

theorem exists_partOrders [Finite G] {D : Finset G} {n t r : ℕ} (hD : IsPlanarDifferenceSet D n)
    (h : Triple D n t r) : ∃ f : Pt → ℕ, PartOrders G n t r f := by
  have hC := card_fix_order hD
  obtain ⟨f, f1, f2, f3⟩ := lattice_card (⊤ : AddSubgroup G) (Fix G n) (part G n t r)
    (h.fix_le_part hD) (fun _ => le_top) (fun p q hpq => h.part_inf hpq)
    (fun p hp => (h.primary hD hp).imp fun q hq x _ hx => hq x hx)
  rw [AddSubgroup.card_top, hD.card_group] at f2
  rw [hC] at f1 f2
  refine ⟨f, f1, f2, f3, fun δ β γ hne => ?_⟩
  obtain ⟨p0, hp0⟩ := hne
  obtain ⟨f', g1, g2, -⟩ := lattice_card (ι := line δ β γ) (Fix G (wt n t r δ β γ)) (Fix G n)
    (fun p => part G n t r p) (fun p => h.fix_le_part hD p)
    (fun p => h.fixes_part (mem_line.1 p.2))
    (fun p q hpq => h.part_inf fun e => hpq (Subtype.ext e))
    (fun p hp => by
      obtain ⟨q, hq⟩ := h.primary hD hp
      by_cases hql : q ∈ line δ β γ
      · exact ⟨⟨q, hql⟩, fun x _ hx => hq x hx⟩
      · refine ⟨⟨p0, hp0⟩, fun x hxw hx => h.fix_le_part hD _ ?_⟩
        exact h.fix_of_part (fun e => hql (mem_line.2 e)) (hq x hx) hxw)
  rw [hC] at g1 g2
  rw [g2, ← prod_coe_sort (line δ β γ) f]
  congr 1
  apply prod_congr rfl
  intro p _
  have h1 := (g1 p).symm.trans (f1 p)
  exact Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_left _ (by norm_num)) h1

theorem PartOrders.eq_fix [Finite G] {D : Finset G} {n t r : ℕ} (hD : IsPlanarDifferenceSet D n)
    (h : Triple D n t r) {f : Pt → ℕ} (hf : PartOrders G n t r f) {p : Pt} (hp : f p = 1) :
    part G n t r p = Fix G n :=
  (AddSubgroup.eq_of_le_of_card_ge (h.fix_le_part hD p)
    (by rw [hf.card_part, hp, mul_one, card_fix_order hD])).symm

theorem PartOrders.exists_moved [Finite G] {D : Finset G} {n t r : ℕ}
    (hD : IsPlanarDifferenceSet D n) (h : Triple D n t r) {f : Pt → ℕ}
    (hf : PartOrders G n t r f) {p : Pt} (hp : f p ≠ 1) : ∃ x ∈ part G n t r p, n • x ≠ x := by
  by_contra hcon
  push Not at hcon
  have h1 : part G n t r p = Fix G n := le_antisymm hcon (h.fix_le_part hD p)
  have h2 := hf.card_part p
  rw [h1, card_fix_order hD] at h2
  exact hp (Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_left (v n) (by norm_num : 0 < 3))
    (by rw [mul_one]; exact h2.symm))

/-- All nine parts are nontrivial. -/
theorem PartOrders.ne_one [Finite G] {D : Finset G} {n t r : ℕ} (hD : IsPlanarDifferenceSet D n)
    (h : Triple D n t r) {f : Pt → ℕ} (hf : PartOrders G n t r f) (p : Pt) : f p ≠ 1 := by
  suffices ∀ p, (fun p => decide (f p ≠ 1)) p = true by simpa using this p
  apply plane_full
  · intro δ β γ h0
    by_contra hcon
    push Not at hcon
    obtain ⟨x, hx⟩ := h.faithful δ β γ h0
    have h1 : Fix G (wt n t r δ β γ) = ⊤ := eq_top_of_primary fun p hp x hx => by
      obtain ⟨q, hq⟩ := h.primary hD hp
      by_cases hq1 : f q = 1
      · have := hq x hx
        rw [hf.eq_fix hD h hq1] at this
        exact h.fix_le hD _ _ _ this
      · exact h.fixes_part (hcon q (by simpa using hq1)) (hq x hx)
    exact hx (show x ∈ Fix G (wt n t r δ β γ) from h1 ▸ AddSubgroup.mem_top x)
  · intro p q hpq hp hq
    simp only [decide_eq_true_eq] at hp hq ⊢
    intro h3
    obtain ⟨δ, β, γ, l1, l2, l3⟩ := line_through p q hpq
    obtain ⟨δ₁, β₁, γ₁, a1, a2⟩ := separate p q hpq
    obtain ⟨δ₂, β₂, γ₂, b1, b2⟩ := separate q p hpq.symm
    set F := Fix G (wt n t r δ β γ) with hF
    have move : ∀ (q : Pt) (δ' β' γ' : ℕ), f q ≠ 1 → ex δ β γ q % 3 = 0 →
        ex δ' β' γ' q % 3 ≠ 0 → ∃ x : F, wt n t r δ' β' γ' • x ≠ x := by
      intro q δ' β' γ' hq hl he
      obtain ⟨x, hx, hxn⟩ := hf.exists_moved hD h hq
      refine ⟨⟨x, h.fixes_part hl hx⟩, fun e => hxn (h.fix_of_part he hx ?_)⟩
      simpa using congrArg Subtype.val e
    refine no_two_kernels (hD.diff.res (h.closed_wt hD δ β γ)) Nat.prime_three
      ((h.inv_wt δ₁ β₁ γ₁).res F) ((h.inv_wt δ₂ β₂ γ₂).res F)
      (fun x => Subtype.ext (by simpa using h.pow_wt δ₁ β₁ γ₁ (x : G)))
      (fun x => Subtype.ext (by simpa using h.pow_wt δ₂ β₂ γ₂ (x : G)))
      (move q _ _ _ hq l2 a2) (move p _ _ _ hp l1 b2) fun ℓ hℓ => ?_
    obtain ⟨s, hs⟩ := h.primary hD hℓ
    have hs' : ∀ x : F, Primary ℓ x → (x : G) ∈ part G n t r s := by
      rintro x ⟨k, hk⟩
      exact hs x ⟨k, by simpa using congrArg Subtype.val hk⟩
    have hfix : (∀ x : F, Primary ℓ x → n • (x : G) = x) →
        ∀ x : F, Primary ℓ x → wt n t r δ₁ β₁ γ₁ • x = x := fun h1 x hx =>
      Subtype.ext (by simpa using mem_Fix.1 (h.fix_le hD δ₁ β₁ γ₁ (h1 x hx)))
    by_cases hsl : ex δ β γ s % 3 = 0
    · rcases l3 s hsl with rfl | rfl | rfl
      · left
        intro x hx
        exact Subtype.ext (by simpa using mem_Fix.1 (h.fixes_part a1 (hs' x hx)))
      · right
        intro x hx
        exact Subtype.ext (by simpa using mem_Fix.1 (h.fixes_part b1 (hs' x hx)))
      · left
        apply hfix
        intro x hx
        have := hs' x hx
        rw [hf.eq_fix hD h h3] at this
        exact this
    · left
      apply hfix
      intro x hx
      exact h.fix_of_part hsl (hs' x hx) x.2

end AbelianPlanarDifferenceSets
