import Conjectures.WreathCycleIndex.Orbits
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.ZMod.QuotientGroup

/-!
# Orbits fixed by a permutation of the positions

`pull e` is the map on orbits of injective maps that relabels the positions by a bijection `e`.
For a permutation `τ` of `N`, an orbit `ω` of `G` on the injective maps `N → X` is fixed by `τ` if
`pull τ ω = ω`.

`consistentEquiv` is the counting step for one element of the partially ordered set. The permutation
`σ` permutes the blocks `B`, and a family of orbits `ω B` with `ω B = pull (ω (σ B))` for all `B` is
determined by one orbit for each cycle `O` of `σ`. This orbit must be fixed by the permutation induced
by the `|O|`-th power.
-/

open Equiv Function

noncomputable section

namespace WreathCycleIndex

/-! ### Cycles of a permutation -/

/-- The cycles of a permutation, fixed points included: the orbits of the group that it generates. -/
abbrev Cyc {Q : Type*} (σ : Perm Q) := Quotient (Perm.SameCycle.setoid σ)

/-- The number of points on the cycle of `σ` that contains `x`. -/
def cycSize {Q : Type*} (σ : Perm Q) (x : Q) : ℕ := Nat.card {y // σ.SameCycle x y}

theorem cycSize_eq {Q : Type*} [Finite Q] (σ : Perm Q) (x : Q) : cycSize σ x = minimalPeriod σ x := by
  classical
  cases nonempty_fintype Q
  have h := MulAction.minimalPeriod_eq_card (a := σ) (b := x)
  change minimalPeriod σ x = _ at h
  rw [h, ← Nat.card_eq_fintype_card, cycSize]
  refine congrArg (fun s : Set Q => Nat.card s) (a₁ := {y | σ.SameCycle x y}) ?_
  ext y
  constructor
  · rintro ⟨n, hn⟩; exact ⟨⟨σ ^ n, n, rfl⟩, hn⟩
  · rintro ⟨⟨_, n, rfl⟩, hn⟩; exact ⟨n, hn⟩

theorem cycSize_pos {Q : Type*} [Finite Q] (σ : Perm Q) (x : Q) : 0 < cycSize σ x :=
  have : Nonempty {y // σ.SameCycle x y} := ⟨⟨x, Perm.SameCycle.refl _ _⟩⟩
  Nat.card_pos

theorem pow_eq_iff {Q : Type*} [Finite Q] (σ : Perm Q) (x : Q) (n : ℕ) :
    (σ ^ n) x = x ↔ cycSize σ x ∣ n := by
  rw [cycSize_eq, ← isPeriodicPt_iff_minimalPeriod_dvd, IsPeriodicPt, IsFixedPt, Perm.coe_pow]

theorem pow_cycSize {Q : Type*} [Finite Q] (σ : Perm Q) (x : Q) : (σ ^ cycSize σ x) x = x :=
  (pow_eq_iff σ x _).2 dvd_rfl

/-! ### Relabelling of positions -/

section Pull

variable {X : Type*} {G : Subgroup (Perm X)} {A A' A'' : Type*}

/-- The orbit of `u ∘ e`, where `u` is a member of the given orbit. -/
def pull (e : A ≃ A') : Orb G (A' ↪ X) → Orb G (A ↪ X) :=
  Quotient.map (fun u => e.toEmbedding.trans u) (by
    rintro _ u ⟨g, rfl⟩
    exact ⟨g, rfl⟩)

theorem pull_orb (e : A ≃ A') (u : A' ↪ X) :
    pull e (orb G u) = orb G (e.toEmbedding.trans u) := rfl

theorem pull_refl (ω : Orb G (A ↪ X)) : pull (Equiv.refl A) ω = ω := by
  induction ω using Quotient.inductionOn with | _ u => ?_
  rfl

theorem pull_pull (e : A ≃ A') (e' : A' ≃ A'') (ω : Orb G (A'' ↪ X)) :
    pull e (pull e' ω) = pull (e.trans e') ω := by
  induction ω using Quotient.inductionOn with | _ u => ?_
  rfl

/-- Relabelling is a bijection. -/
def pullEquiv (e : A ≃ A') : Orb G (A' ↪ X) ≃ Orb G (A ↪ X) where
  toFun := pull e
  invFun := pull e.symm
  left_inv ω := by rw [pull_pull, e.symm_trans_self, pull_refl]
  right_inv ω := by rw [pull_pull, e.self_trans_symm, pull_refl]

end Pull

/-! ### Cycles of blocks -/

section Shift

variable {R Q : Type*} {ρ : Perm R} {σ : Perm Q} {p : R → Q}

theorem map_pow (hp : ∀ b, p (ρ b) = σ (p b)) (n : ℕ) (b : R) : p ((ρ ^ n) b) = (σ ^ n) (p b) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, hp, ih]

/-- If `σ ^ n` takes `B` to `B'`, then `ρ ^ n` is a bijection between the fibres over `B` and `B'`. -/
def shift (hp : ∀ b, p (ρ b) = σ (p b)) (n : ℕ) {B B' : Q} (h : (σ ^ n) B = B') :
    {b // p b = B} ≃ {b // p b = B'} :=
  (ρ ^ n).subtypeEquiv fun b => by rw [map_pow hp, ← h, (σ ^ n).apply_eq_iff_eq]

theorem shift_apply (hp : ∀ b, p (ρ b) = σ (p b)) (n : ℕ) {B B' : Q} (h : (σ ^ n) B = B')
    (b : {b // p b = B}) : (shift hp n h b : R) = (ρ ^ n) b := rfl

variable [Finite Q]

/-- The permutation of the fibre over `B` induced by `ρ ^ |O|`, where `O` is the cycle of `B`. -/
def ret (hp : ∀ b, p (ρ b) = σ (p b)) (B : Q) : Perm {b // p b = B} :=
  shift hp (cycSize σ B) (pow_cycSize σ B)

variable {X : Type*} {G : Subgroup (Perm X)}

omit [Finite Q] in
theorem pull_shift (hp : ∀ b, p (ρ b) = σ (p b)) {m n : ℕ} {B B' B'' : Q} (h : (σ ^ m) B = B')
    (h' : (σ ^ n) B' = B'') (h'' : (σ ^ (n + m)) B = B'') (ω : Orb G ({b // p b = B''} ↪ X)) :
    pull (shift hp m h) (pull (shift hp n h') ω) = pull (shift hp (n + m) h'') ω := by
  rw [pull_pull]
  congr 1
  ext b
  change (ρ ^ n) ((ρ ^ m) b) = (ρ ^ (n + m)) b
  rw [pow_add]; rfl

theorem pull_mul (hp : ∀ b, p (ρ b) = σ (p b)) {B : Q} {ω : Orb G ({b // p b = B} ↪ X)}
    (hω : pull (ret hp B) ω = ω) (q : ℕ) (h : (σ ^ (cycSize σ B * q)) B = B) :
    pull (shift hp _ h) ω = ω := by
  induction q with
  | zero => exact pull_refl ω
  | succ q ih =>
    have h1 : (σ ^ (cycSize σ B * q)) B = B := (pow_eq_iff σ B _).2 (dvd_mul_right _ _)
    have := pull_shift hp (pow_cycSize σ B) h1 h ω
    rw [ih h1] at this
    exact this.symm.trans hω

/-- The relabelled orbit does not depend on the power of `ρ` that is used. -/
theorem pull_shift_congr (hp : ∀ b, p (ρ b) = σ (p b)) {B C : Q} {ω : Orb G ({b // p b = C} ↪ X)}
    (hω : pull (ret hp C) ω = ω) {m n : ℕ} (hm : (σ ^ m) B = C) (hn : (σ ^ n) B = C) :
    pull (shift hp m hm) ω = pull (shift hp n hn) ω := by
  wlog hmn : m ≤ n generalizing m n
  · exact (this hn hm (le_of_not_ge hmn)).symm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hmn
  have hk : (σ ^ k) C = C := by rw [← hm, ← Perm.mul_apply, ← pow_add, hn, hm]
  obtain ⟨q, rfl⟩ := (pow_eq_iff σ C k).1 hk
  rw [← pull_shift hp hm hk hn, pull_mul hp hω q hk]

variable (G) in
/-- Condition (1) of the written proof, for one element of the partially ordered set. -/
def Consistent (hp : ∀ b, p (ρ b) = σ (p b)) (ω : ∀ B, Orb G ({b // p b = B} ↪ X)) : Prop :=
  ∀ B, pull (shift hp 1 (B := B) (B' := σ B) rfl) (ω (σ B)) = ω B

omit [Finite Q] in
theorem Consistent.eq {hp : ∀ b, p (ρ b) = σ (p b)} {ω : ∀ B, Orb G ({b // p b = B} ↪ X)}
    (h : Consistent G hp ω) (n : ℕ) {B C : Q} (hn : (σ ^ n) B = C) :
    pull (shift hp n hn) (ω C) = ω B := by
  induction n generalizing C with
  | zero => subst hn; exact pull_refl _
  | succ n ih =>
    have e : σ ((σ ^ n) B) = C := by rw [← hn, pow_succ', Perm.mul_apply]
    subst e
    have h1 := pull_shift hp (m := n) (n := 1) (B := B) rfl (B'' := σ ((σ ^ n) B)) rfl
      (by rw [add_comm]; exact hn) (ω (σ ((σ ^ n) B)))
    rw [h ((σ ^ n) B), ih rfl] at h1
    rw [h1]
    congr 1
    ext b
    change (ρ ^ (n + 1)) b = (ρ ^ (1 + n)) b
    rw [add_comm]

/-- The counting step: a consistent family of orbits is determined by its values at one block `rep O`
of every cycle `O` of blocks, and these can be arbitrary orbits that are fixed by the induced
permutations. -/
theorem consistent_bijective (hp : ∀ b, p (ρ b) = σ (p b)) (rep : Cyc σ → Q)
    (hrep : ∀ O, Quotient.mk _ (rep O) = O) :
    Bijective (fun (ω : {ω : ∀ B, Orb G ({b // p b = B} ↪ X) // Consistent G hp ω}) (O : Cyc σ) =>
      (⟨ω.1 (rep O), ω.2.eq _ _⟩ :
        {ω : Orb G ({b // p b = rep O} ↪ X) // pull (ret hp (rep O)) ω = ω})) := by
  have hex : ∀ B, ∃ n : ℕ, (σ ^ n) B = rep (Quotient.mk _ B) := by
    intro B
    have h : σ.SameCycle B (rep (Quotient.mk _ B)) :=
      (Quotient.exact (hrep (Quotient.mk _ B))).symm
    obtain ⟨n, -, hn⟩ := h.exists_pow_eq'
    exact ⟨n, hn⟩
  constructor
  · intro ω ω' h
    apply Subtype.ext
    funext B
    obtain ⟨n, hn⟩ := hex B
    rw [← ω.2.eq n hn, ← ω'.2.eq n hn]
    exact congrArg _ (congrArg Subtype.val (congrFun h (Quotient.mk _ B)))
  · intro ζ
    choose n hn using hex
    have key : ∀ (B : Q) (O O' : Cyc σ) (_ : O = O') (m m' : ℕ) (hm : (σ ^ m) B = rep O)
        (hm' : (σ ^ m') B = rep O'),
        pull (shift hp m hm) (ζ O).1 = pull (shift hp m' hm') (ζ O').1 := by
      rintro B O _ rfl m m' hm hm'
      exact pull_shift_congr hp (ζ O).2 hm hm'
    refine ⟨⟨fun B => pull (shift hp (n B) (hn B)) (ζ (Quotient.mk _ B)).1, fun B => ?_⟩, ?_⟩
    · have e : (σ ^ (n (σ B) + 1)) B = rep (Quotient.mk _ (σ B)) := by
        rw [pow_succ, Perm.mul_apply, hn]
      refine (pull_shift hp _ _ e _).trans (key B _ _ (Quotient.sound ?_) _ _ _ _)
      exact Perm.sameCycle_apply_left.2 (Perm.SameCycle.refl _ _)
    · funext O
      apply Subtype.ext
      exact (key (rep O) _ O (hrep O) _ 0 (hn _) rfl).trans (pull_refl _)

/-- The counting step as a bijection. -/
def consistentEquiv (hp : ∀ b, p (ρ b) = σ (p b)) (rep : Cyc σ → Q)
    (hrep : ∀ O, Quotient.mk _ (rep O) = O) :
    {ω : ∀ B, Orb G ({b // p b = B} ↪ X) // Consistent G hp ω} ≃
      ∀ O : Cyc σ, {ω : Orb G ({b // p b = rep O} ↪ X) // pull (ret hp (rep O)) ω = ω} :=
  Equiv.ofBijective _ (consistent_bijective hp rep hrep)

end Shift

end WreathCycleIndex
