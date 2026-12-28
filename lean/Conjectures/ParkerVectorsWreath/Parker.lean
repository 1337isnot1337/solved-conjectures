import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.GroupAction.SubMulAction
import Mathlib.Data.ZMod.QuotientGroup

/-!
# The Parker vector of a permutation group, and Parker's formula

For a permutation group `G` on `X`, `parker G k` is the number of orbits of `G`, acting by
conjugation, on the `k`-cycles that occur in the cycle decomposition of elements of `G`.
Fixed points count as `1`-cycles, so a cycle is recorded as its support together with the
permutation that it induces.

`card_mul_parker` is Parker's formula: `|G| * P_k(G)` is the number of pairs `(g, x)` with
`g ∈ G` for which the cycle of `g` through `x` has length `k`.
-/

open Equiv Function

noncomputable section

namespace ParkerVectorsWreath

private theorem inv_apply_self' {X : Type*} (h : Perm X) (x : X) : h⁻¹ (h x) = x :=
  h.symm_apply_apply x

private theorem apply_inv_self' {X : Type*} (h : Perm X) (x : X) : h (h⁻¹ x) = x :=
  h.apply_symm_apply x

/-- A set of points together with a permutation. The cycles of a permutation of `X`, fixed points
included, are recorded in this form: see `cycleThrough`. -/
@[ext] structure MarkedCycle (X : Type*) where
  /-- The points on the cycle. -/
  supp : Set X
  /-- The permutation that moves the points of `supp` along the cycle and fixes all others. -/
  perm : Perm X

/-- Permutations act on cycles by conjugation: the support is moved by `h` and the permutation is
conjugated by `h`. -/
instance {X : Type*} : MulAction (Perm X) (MarkedCycle X) where
  smul h c := ⟨h '' c.supp, h * c.perm * h⁻¹⟩
  one_smul c := by
    change MarkedCycle.mk _ _ = _
    ext <;> simp
  mul_smul g h c := by
    change MarkedCycle.mk _ _ = MarkedCycle.mk (g '' (h '' c.supp)) (g * (h * c.perm * h⁻¹) * g⁻¹)
    congr 1
    · rw [Set.image_image]; rfl

theorem smul_def {X : Type*} (h : Perm X) (c : MarkedCycle X) :
    h • c = ⟨h '' c.supp, h * c.perm * h⁻¹⟩ := rfl

open scoped Classical in
/-- The cycle through `x` in the cycle decomposition of `g`. If `g` fixes `x` this is the `1`-cycle
with support `{x}`. -/
def cycleThrough {X : Type*} (g : Perm X) (x : X) : MarkedCycle X :=
  ⟨{y | g.SameCycle x y}, g.cycleOf x⟩

theorem smul_cycleThrough {X : Type*} (h g : Perm X) (x : X) :
    h • cycleThrough g x = cycleThrough (h * g * h⁻¹) (h x) := by
  classical
  rw [smul_def, cycleThrough, cycleThrough]
  congr 1
  · ext y
    simp only [Set.mem_image, Set.mem_ofPred_eq, Perm.sameCycle_conj, inv_apply_self']
    constructor
    · rintro ⟨z, hz, rfl⟩; rwa [inv_apply_self']
    · intro hy; exact ⟨h⁻¹ y, hy, apply_inv_self' h y⟩
  · ext y
    simp only [Perm.mul_apply, Perm.cycleOf_apply, Perm.sameCycle_conj, inv_apply_self']
    split_ifs
    · rfl
    · exact apply_inv_self' h y

/-- The `k`-cycles that occur in the cycle decomposition of elements of `G`. The group `G` acts on
them by conjugation. -/
def cyclesOf {X : Type*} (G : Subgroup (Perm X)) (k : ℕ) : SubMulAction G (MarkedCycle X) where
  carrier := {c | c.supp.ncard = k ∧ ∃ g ∈ G, ∃ x, cycleThrough g x = c}
  smul_mem' := by
    rintro ⟨h, hh⟩ c ⟨hk, g, hg, x, rfl⟩
    refine ⟨?_, h * g * h⁻¹, G.mul_mem (G.mul_mem hh hg) (G.inv_mem hh), h x,
      (smul_cycleThrough h g x).symm⟩
    change (h '' _).ncard = k
    rw [Set.ncard_image_of_injective _ h.injective, hk]

/-- The `k`-th entry `P_k(G)` of the Parker vector: the number of orbits of `G`, acting by
conjugation, on the `k`-cycles that occur in elements of `G`. -/
def parker {X : Type*} (G : Subgroup (Perm X)) (k : ℕ) : ℕ :=
  Nat.card (MulAction.orbitRel.Quotient G (cyclesOf G k))

/-- The length of the cycle of `g` that contains `x`. -/
abbrev cycleLength {X : Type*} (g : Perm X) (x : X) : ℕ := minimalPeriod g x

theorem ncard_supp {X : Type*} [Finite X] (g : Perm X) (x : X) :
    (cycleThrough g x).supp.ncard = cycleLength g x := by
  classical
  cases nonempty_fintype X
  have h := MulAction.minimalPeriod_eq_card (a := g) (b := x)
  change minimalPeriod g x = _ at h
  rw [cycleLength, h, ← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]
  refine congrArg (fun s : Set X => Nat.card s) ?_
  ext y
  constructor
  · rintro ⟨n, hn⟩; exact ⟨⟨g ^ n, n, rfl⟩, hn⟩
  · rintro ⟨⟨_, n, rfl⟩, hn⟩; exact ⟨n, hn⟩

/-- `g'` has the cycle of `g` through `x₀` as its cycle through `x` exactly if `x` lies on that cycle
and `g'` agrees with `g` there. -/
theorem cycleThrough_eq_iff {X : Type*} (g g' : Perm X) (x₀ x : X) :
    cycleThrough g' x = cycleThrough g x₀ ↔
      g.SameCycle x₀ x ∧ ∀ y, g.SameCycle x₀ y → g' y = g y := by
  classical
  constructor
  · intro h
    have hs : ∀ y, g'.SameCycle x y ↔ g.SameCycle x₀ y := fun y =>
      Set.ext_iff.1 (congrArg MarkedCycle.supp h) y
    have hp : g'.cycleOf x = g.cycleOf x₀ := congrArg MarkedCycle.perm h
    refine ⟨(hs x).1 (Perm.SameCycle.refl _ _), fun y hy => ?_⟩
    have := congrArg (fun σ : Perm X => σ y) hp
    simpa [Perm.cycleOf_apply, hy, (hs y).2 hy] using this
  · rintro ⟨hx, hg⟩
    have key : ∀ n : ℤ, ∀ y, g.SameCycle x₀ y → (g' ^ n) y = (g ^ n) y := by
      intro n
      induction n using Int.induction_on with
      | zero => simp
      | succ n ih =>
        intro y hy
        rw [add_comm, zpow_add, zpow_add, Perm.mul_apply, Perm.mul_apply, ih y hy, zpow_one,
          zpow_one, hg]
        exact (Perm.sameCycle_zpow_right).2 hy
      | pred n ih =>
        intro y hy
        have e : (-(n : ℤ) - 1) = -1 + -n := by ring
        rw [e, zpow_add, zpow_add, Perm.mul_apply, Perm.mul_apply, ih y hy, zpow_neg_one,
          zpow_neg_one, Perm.inv_eq_iff_eq, hg, apply_inv_self']
        rw [← zpow_neg_one]
        exact (Perm.sameCycle_zpow_right).2 ((Perm.sameCycle_zpow_right).2 hy)
    have hs : ∀ y, g'.SameCycle x y ↔ g.SameCycle x₀ y := by
      intro y
      constructor
      · rintro ⟨n, rfl⟩; rw [key n x hx]; exact (Perm.sameCycle_zpow_right).2 hx
      · intro hy
        obtain ⟨n, hn⟩ := hx.symm.trans hy
        exact ⟨n, by rw [key n x hx, hn]⟩
    rw [cycleThrough, cycleThrough]
    congr 1
    · ext y; exact hs y
    · ext y
      rw [Perm.cycleOf_apply, Perm.cycleOf_apply]
      by_cases hy : g.SameCycle x₀ y
      · rw [ite_eq_left hy, ite_eq_left ((hs y).2 hy), hg y hy]
      · rw [ite_eq_right hy, ite_eq_right (fun h => hy ((hs y).1 h))]

instance {X : Type*} [Finite X] : Finite (MarkedCycle X) :=
  Finite.of_injective (fun c => (c.supp, c.perm)) fun a b h => by
    ext1 <;> simp_all

/-- For a cycle `c` that occurs in `G`, as many elements of `G` fix `c` under conjugation as there are
pairs `(g, x)` for which `c` is the cycle of `g ∈ G` through `x`. -/
theorem card_stabilizer {X : Type*} [Finite X] (G : Subgroup (Perm X)) {g₀ : Perm X} (hg₀ : g₀ ∈ G)
    (x₀ : X) :
    Nat.card {h : G // (h : Perm X) • cycleThrough g₀ x₀ = cycleThrough g₀ x₀} =
      Nat.card {p : G × X // cycleThrough (p.1 : Perm X) p.2 = cycleThrough g₀ x₀} := by
  classical
  have hJ : ∀ x, ∃ n : ℤ, g₀.SameCycle x₀ x → (g₀ ^ n) x₀ = x := by
    intro x
    by_cases h : g₀.SameCycle x₀ x
    · obtain ⟨n, hn⟩ := h; exact ⟨n, fun _ => hn⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose J hJ using hJ
  -- `h` fixes the cycle iff `h x₀` lies on it and `h` acts there as a power of `g₀`
  have hst : ∀ h : Perm X, h • cycleThrough g₀ x₀ = cycleThrough g₀ x₀ ↔
      g₀.SameCycle x₀ (h x₀) ∧ ∀ y, g₀.SameCycle x₀ y → h y = (g₀ ^ J (h x₀)) y := by
    intro h
    rw [smul_cycleThrough, cycleThrough_eq_iff]
    refine and_congr_right fun hx => ⟨fun H y hy => ?_, fun H y hy => ?_⟩
    · have comm : ∀ n : ℕ, h ((g₀ ^ n) x₀) = (g₀ ^ n) (h x₀) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ', Perm.mul_apply, Perm.mul_apply, ← ih]
          have h1 : g₀.SameCycle x₀ (h ((g₀ ^ n) x₀)) := by
            rw [ih]; exact (Perm.sameCycle_pow_right).2 hx
          have := H _ h1
          simpa using this
      obtain ⟨n, -, hn⟩ := hy.exists_pow_eq'
      rw [← hn, comm]
      nth_rw 1 [← hJ _ hx]
      rw [← Perm.mul_apply, ← Perm.mul_apply, ← zpow_natCast, zpow_mul_comm]
    · -- `h⁻¹ y` lies on the cycle
      set n := J (h x₀) with hn
      have hz : g₀.SameCycle x₀ ((g₀ ^ (-n)) y) := (Perm.sameCycle_zpow_right).2 hy
      have e : h ((g₀ ^ (-n)) y) = y := by
        rw [H _ hz, ← Perm.mul_apply, ← zpow_add]; simp
      have e' : h⁻¹ y = (g₀ ^ (-n)) y := by rw [Perm.inv_eq_iff_eq, e]
      rw [Perm.mul_apply, Perm.mul_apply, e', H]
      · rw [← Perm.mul_apply, ← Perm.mul_apply, ← zpow_add_one, ← zpow_add]
        have : n + 1 + -n = 1 := by ring
        rw [this, zpow_one]
      · exact (Perm.sameCycle_apply_right).2 hz
  refine Nat.card_congr (Equiv.ofBijective
    (fun h => ⟨(⟨g₀ ^ (1 - J ((h.1 : Perm X) x₀)) * h.1,
      G.mul_mem (G.zpow_mem hg₀ _) h.1.2⟩, (h.1 : Perm X) x₀), ?_⟩) ⟨?_, ?_⟩)
  · obtain ⟨h1, h2⟩ := (hst h.1).1 h.2
    refine (cycleThrough_eq_iff _ _ _ _).2 ⟨h1, fun y hy => ?_⟩
    simp only [Perm.mul_apply]
    rw [h2 y hy, ← Perm.mul_apply, ← zpow_add]
    simp
  · rintro ⟨⟨h, hh⟩, h'⟩ ⟨⟨k, hk⟩, k'⟩ e
    simp only [Subtype.mk.injEq, Prod.mk.injEq] at e ⊢
    obtain ⟨e1, e2⟩ := e
    rw [e2] at e1
    exact mul_left_cancel e1
  · rintro ⟨⟨⟨g, hg⟩, x⟩, hc⟩
    obtain ⟨h1, h2⟩ := (cycleThrough_eq_iff _ _ _ _).1 hc
    have ex : (g₀ ^ (J x - 1) * g) x₀ = x := by
      rw [Perm.mul_apply, h2 x₀ (Perm.SameCycle.refl _ _), ← Perm.mul_apply, ← zpow_add_one]
      simpa using hJ x h1
    refine ⟨⟨⟨g₀ ^ (J x - 1) * g, G.mul_mem (G.zpow_mem hg₀ _) hg⟩, ?_⟩, ?_⟩
    · refine (hst _).2 ?_
      simp only [ex]
      refine ⟨h1, fun y hy => ?_⟩
      rw [Perm.mul_apply, h2 y hy, ← Perm.mul_apply, ← zpow_add_one]
      simp
    · simp only [Subtype.mk.injEq, Prod.mk.injEq, ex, and_true]
      rw [← mul_assoc, ← zpow_add]
      simp

/-- **Parker's formula.** `|G| * P_k(G)` is the number of pairs `(g, x)` with `g ∈ G` such that `x`
lies on a cycle of `g` of length `k`. Equivalently, `P_k(G)` is the average over `g ∈ G` of the number
of points on `k`-cycles of `g`. -/
theorem card_mul_parker {X : Type*} [Finite X] (G : Subgroup (Perm X)) (k : ℕ) :
    Nat.card G * parker G k = Nat.card {p : G × X // cycleLength (p.1 : Perm X) p.2 = k} := by
  classical
  have : Finite (cyclesOf G k) := Subtype.finite
  cases nonempty_fintype X
  have : Fintype (cyclesOf G k) := Fintype.ofFinite _
  have : Fintype (MulAction.orbitRel.Quotient G (cyclesOf G k)) := Fintype.ofFinite _
  have hB := Nat.card_congr (MulAction.sigmaFixedByEquivOrbitsProdGroup G (cyclesOf G k))
  rw [Nat.card_prod] at hB
  change _ = parker G k * _ at hB
  rw [mul_comm, ← hB]
  have e1 : (Σ h : G, MulAction.fixedBy (cyclesOf G k) h) ≃
      Σ c : cyclesOf G k, {h : G // (h : Perm X) • (c : MarkedCycle X) = c} :=
    { toFun := fun p => ⟨p.2.1, p.1, congrArg Subtype.val p.2.2⟩
      invFun := fun p => ⟨p.2.1, p.1, Subtype.ext p.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have e2 : {p : G × X // cycleLength (p.1 : Perm X) p.2 = k} ≃
      Σ c : cyclesOf G k, {p : G × X // cycleThrough (p.1 : Perm X) p.2 = c} :=
    { toFun := fun p => ⟨⟨cycleThrough (p.1.1 : Perm X) p.1.2,
        (ncard_supp _ _).trans p.2, p.1.1, p.1.1.2, p.1.2, rfl⟩, p.1, rfl⟩
      invFun := fun p => ⟨p.2.1, by
        rw [← ncard_supp, p.2.2]; exact p.1.2.1⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨c, hc⟩, p, hp⟩
        dsimp only at hp
        subst hp
        rfl }
  rw [Nat.card_congr e1, Nat.card_congr e2, Nat.card_sigma, Nat.card_sigma]
  refine Finset.sum_congr rfl fun c _ => ?_
  obtain ⟨c, hk, g, hg, x, rfl⟩ := c
  exact card_stabilizer G hg x

/-- `P_k(G)` is positive exactly if some element of `G` has a cycle of length `k`. -/
theorem parker_pos_iff {X : Type*} [Finite X] (G : Subgroup (Perm X)) (k : ℕ) :
    0 < parker G k ↔ ∃ g ∈ G, ∃ x, cycleLength g x = k := by
  have h := card_mul_parker G k
  have hG : 0 < Nat.card G := Nat.card_pos
  constructor
  · intro hp
    have : 0 < Nat.card {p : G × X // cycleLength (p.1 : Perm X) p.2 = k} :=
      h ▸ Nat.mul_pos hG hp
    obtain ⟨⟨p, hp⟩⟩ := (Nat.card_pos_iff.1 this).1
    exact ⟨p.1, p.1.2, p.2, hp⟩
  · rintro ⟨g, hg, x, hx⟩
    have : Nonempty {p : G × X // cycleLength (p.1 : Perm X) p.2 = k} := ⟨⟨(⟨g, hg⟩, x), hx⟩⟩
    have : 0 < Nat.card {p : G × X // cycleLength (p.1 : Perm X) p.2 = k} := Nat.card_pos
    exact Nat.pos_of_mul_pos_left (h ▸ this)

/-- A cycle length of an element of `G` divides `|G|` and is positive. -/
theorem dvd_card_of_parker_ne_zero {X : Type*} [Finite X] (G : Subgroup (Perm X)) {k : ℕ}
    (h : parker G k ≠ 0) : 0 < k ∧ k ∣ Nat.card G := by
  obtain ⟨g, hg, x, rfl⟩ := (parker_pos_iff G k).1 (Nat.pos_of_ne_zero h)
  have h1 : minimalPeriod g x ∣ orderOf g := by
    apply IsPeriodicPt.minimalPeriod_dvd
    rw [IsPeriodicPt, IsFixedPt, ← Perm.coe_pow, pow_orderOf_eq_one]; rfl
  exact ⟨Nat.pos_of_dvd_of_pos h1 (orderOf_pos g), h1.trans (Subgroup.orderOf_dvd_natCard G hg)⟩

/-- `P_1(G)` is positive, because the identity has fixed points. -/
theorem parker_one_pos {X : Type*} [Finite X] [Nonempty X] (G : Subgroup (Perm X)) :
    0 < parker G 1 :=
  (parker_pos_iff G 1).2 ⟨1, G.one_mem, Classical.arbitrary X,
    minimalPeriod_eq_one_iff_isFixedPt.2 rfl⟩

/-- `P_p(G)` is positive for every prime divisor `p` of `|G|`, by Cauchy's theorem. -/
theorem parker_prime_pos {X : Type*} [Finite X] (G : Subgroup (Perm X)) {p : ℕ} (hp : p.Prime)
    (h : p ∣ Nat.card G) : 0 < parker G p := by
  have := Fact.mk hp
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' p h
  have hg1 : (g : Perm X) ≠ 1 := by
    intro h1
    have : g = 1 := Subtype.ext h1
    rw [this, orderOf_one] at hg
    exact hp.one_lt.ne hg
  obtain ⟨x, hx⟩ : ∃ x, (g : Perm X) x ≠ x := by
    by_contra hc
    push Not at hc
    exact hg1 (Equiv.ext hc)
  refine (parker_pos_iff G p).2 ⟨g, g.2, x, ?_⟩
  have h1 : minimalPeriod (g : Perm X) x ∣ p := by
    apply IsPeriodicPt.minimalPeriod_dvd
    rw [IsPeriodicPt, IsFixedPt, ← Perm.coe_pow, ← hg, ← Subgroup.coe_pow, pow_orderOf_eq_one]; rfl
  exact ((Nat.dvd_prime hp).1 h1).resolve_left fun h => hx (minimalPeriod_eq_one_iff_isFixedPt.1 h)

end ParkerVectorsWreath
