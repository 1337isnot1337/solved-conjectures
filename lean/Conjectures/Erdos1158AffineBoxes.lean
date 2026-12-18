import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Rat.Cast.Order

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Erdos1158AffineBoxes

open Finset

/-! ## Part 1. The reflection argument (abstract group theory) -/

section GroupLemmas
variable {G : Type*} [Group G]

/-- Commutator convention `[X,Y] = X⁻¹ Y⁻¹ X Y`. -/
def comm (X Y : G) : G := X⁻¹ * Y⁻¹ * X * Y

theorem comm_commute_of (X Y U : G) (h1 : X * Y * U * Y * X = Y * X * U * X * Y)
    (h2 : X * Y * Y * X = Y * X * X * Y) : comm X Y * U = U * comm X Y := by
  have e : X⁻¹ * Y⁻¹ * X * Y * U = X⁻¹ * Y⁻¹ * (X * Y * U * Y * X) * X⁻¹ * Y⁻¹ := by group
  rw [h1] at e
  have e2 : X⁻¹ * Y⁻¹ * (Y * X * U * X * Y) * X⁻¹ * Y⁻¹ = U * (X * Y * X⁻¹ * Y⁻¹) := by group
  have e3 : X⁻¹ * Y⁻¹ * X * Y = X⁻¹ * Y⁻¹ * (X * Y * Y * X) * X⁻¹ * Y⁻¹ := by group
  rw [h2] at e3
  have e4 : X⁻¹ * Y⁻¹ * (Y * X * X * Y) * X⁻¹ * Y⁻¹ = X * Y * X⁻¹ * Y⁻¹ := by group
  unfold comm
  rw [e, e2, ← e4, ← e3]

theorem comm_mul_left (X Y U : G) (h : Commute (comm X U) Y) :
    comm (X * Y) U = comm X U * comm Y U := by
  have hc : X⁻¹ * U⁻¹ * X = comm X U * U⁻¹ := by unfold comm; group
  have hY : comm X U * Y⁻¹ = Y⁻¹ * comm X U := (h.inv_right).eq
  calc comm (X * Y) U = Y⁻¹ * (X⁻¹ * U⁻¹ * X) * Y * U := by unfold comm; group
    _ = Y⁻¹ * comm X U * (U⁻¹ * Y * U) := by rw [hc]; group
    _ = comm X U * Y⁻¹ * (U⁻¹ * Y * U) := by rw [hY]
    _ = comm X U * comm Y U := by unfold comm; group

theorem comm_eq_one_iff (X Y : G) : comm X Y = 1 ↔ X * Y = Y * X := by
  unfold comm
  constructor
  · intro h
    have : X * Y = (Y * X) * (X⁻¹ * Y⁻¹ * X * Y) := by group
    rw [this, h, mul_one]
  · intro h
    have : X⁻¹ * Y⁻¹ * X * Y = (Y * X)⁻¹ * (X * Y) := by group
    rw [this, h, inv_mul_cancel]

end GroupLemmas

section ReflectionGroup

variable {R W : Type*} [Fintype R] [DecidableEq R] [Nonempty R] [AddCommGroup W] [Fintype W]

/-- The abstract core of the odd-characteristic reflection argument.  A family of permutations
`N a` (`a ∈ W`) with `N 0 = 1`, the reflection identity `N (2a - b) = N a (N b)⁻¹ N a`, a simply
transitive orbit map, and odd exponent of `W`, has a nonzero `b` whose commuting set `K` satisfies
`|W| ≤ |K|^2`. -/
theorem exists_large_commuting (p : ℕ) (hp : Odd p) (hpW : ∀ w : W, p • w = 0)
    (N : W → Equiv.Perm R) (h0 : N 0 = 1)
    (hrefl : ∀ a b, N (2 • a - b) = N a * (N b)⁻¹ * N a)
    (htrans : ∀ r, Function.Bijective (fun a => N a r)) (hW : 1 < Fintype.card W) :
    ∃ b : W, b ≠ 0 ∧ Fintype.card W ≤ (univ.filter (fun a => N a * N b = N b * N a)).card ^ 2 ∧
      ∀ a, N a * N b = N b * N a → N (a - b) = N a * (N b)⁻¹ := by
  classical
  -- basic identities
  have hneg : ∀ b, N (-b) = (N b)⁻¹ := by
    intro b
    have := hrefl 0 b
    simpa [h0] using this
  have h5 : ∀ a b, N a * N b * N a = N (2 • a + b) := by
    intro a b
    have := hrefl a (-b)
    rw [hneg, inv_inv, sub_neg_eq_add] at this
    exact this.symm
  have hsq : ∀ x, N x * N x = N (2 • x) := by
    intro x
    have := h5 x 0
    simpa [h0] using this
  have hpow : ∀ j : ℕ, ∀ a, N (j • a) = N a ^ j := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro a
      match j, ih with
      | 0, _ => simp [h0]
      | 1, _ => simp
      | j + 2, ih =>
        have e : (j + 2) • a = 2 • a + j • a := by rw [add_smul, add_comm]
        rw [e, ← h5, ih j (by omega), ← pow_succ', ← pow_succ]
  obtain ⟨j, hj⟩ := hp
  -- halving
  have hhalf : ∀ a : W, 2 • ((j + 1) • a) = a := by
    intro a
    rw [← mul_smul, show 2 * (j + 1) = p + 1 by omega, add_smul, hpW, zero_add, one_smul]
  have hnhalf : ∀ b : W, 2 • (j • b) = -b := by
    intro b
    have : 2 • (j • b) + b = 0 := by
      rw [← mul_smul, ← succ_nsmul, show 2 * j + 1 = p by omega, hpW]
    exact eq_neg_of_add_eq_zero_left this
  -- central commutators
  have hcomm : ∀ a b c, comm (N a) (N b) * N c = N c * comm (N a) (N b) := by
    intro a b c
    have t : ∀ x y u, N x * N y * N u * N y * N x = N (2 • x + (2 • y + u)) := by
      intro x y u
      rw [← h5 x (2 • y + u), ← h5 y u]
      simp only [mul_assoc]
    apply comm_commute_of
    · rw [t, t]; congr 1; abel
    · have := t a b 0
      have h' := t b a 0
      rw [h0, mul_one] at this h'
      rw [this, h']; congr 1; abel
  -- the center of the generated group
  set S : Set (Equiv.Perm R) := Set.range N with hS
  set Z : Subgroup (Equiv.Perm R) := Subgroup.closure S ⊓ Subgroup.centralizer S with hZ
  have hNS : ∀ a, N a ∈ Subgroup.closure S := fun a => Subgroup.subset_closure ⟨a, rfl⟩
  have hZcomm : ∀ z ∈ Z, ∀ c, Commute z (N c) := by
    intro z hz c
    have := (Subgroup.mem_centralizer_iff.mp hz.2) (N c) ⟨c, rfl⟩
    exact this.symm
  have hZZ : ∀ z ∈ Z, ∀ z' ∈ Z, Commute z z' := by
    intro z hz z' hz'
    have h2 : z' ∈ Subgroup.centralizer (Subgroup.closure S : Set (Equiv.Perm R)) := by
      rw [Subgroup.centralizer_closure]; exact hz'.2
    exact (Subgroup.mem_centralizer_iff.mp h2 z hz.1)
  have hcZ : ∀ a b, comm (N a) (N b) ∈ Z := by
    intro a b
    refine Subgroup.mem_inf.mpr ⟨?_, ?_⟩
    · unfold comm
      exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _
        (Subgroup.inv_mem _ (hNS a)) (Subgroup.inv_mem _ (hNS b))) (hNS a)) (hNS b)
    · rw [Subgroup.mem_centralizer_iff]
      rintro _ ⟨c, rfl⟩
      exact (hcomm a b c).symm
  have hcN : ∀ a b c, Commute (comm (N a) (N b)) (N c) := fun a b c => hcomm a b c
  obtain ⟨r0⟩ := (inferInstance : Nonempty R)
  have hfree : ∀ z ∈ Z, ∀ r, z r = r → z = 1 := by
    intro z hz r hr
    ext r'
    obtain ⟨a, rfl⟩ := (htrans r).2 r'
    have := congrArg (fun σ : Equiv.Perm R => σ r) (hZcomm z hz a).eq
    simp only [Equiv.Perm.mul_apply, hr] at this
    simpa using this
  -- a nontrivial central element
  have hnontriv : ∃ z ∈ Z, z ≠ 1 := by
    by_cases hall : ∀ a b, comm (N a) (N b) = 1
    · obtain ⟨a, ha⟩ := Fintype.exists_ne_of_one_lt_card hW 0
      refine ⟨N a, Subgroup.mem_inf.mpr ⟨hNS a, ?_⟩, ?_⟩
      · rw [Subgroup.mem_centralizer_iff]
        rintro _ ⟨c, rfl⟩
        exact ((comm_eq_one_iff _ _).mp (hall a c)).symm
      · intro h1
        apply ha
        apply (htrans r0).1
        simp [h1, h0]
    · simp only [not_forall] at hall
      obtain ⟨a, b, hab⟩ := hall
      exact ⟨_, hcZ a b, hab⟩
  obtain ⟨z0, hz0, hz0ne⟩ := hnontriv
  let e0 := Equiv.ofBijective _ (htrans r0)
  have he0 : ∀ x, N (e0.symm x) r0 = x := fun x => e0.apply_symm_apply x
  set b := e0.symm (z0 r0) with hb
  have hbne : b ≠ 0 := by
    intro hb0
    have := he0 (z0 r0)
    rw [← hb, hb0, h0] at this
    exact hz0ne (hfree z0 hz0 r0 this.symm)
  refine ⟨b, hbne, ?_, ?_⟩
  swap
  · intro a hab
    have hc : Commute (N (j • b)) (N a) := by
      rw [hpow]; exact (Commute.pow_left (Commute.symm hab) j)
    calc N (a - b) = N (j • b) * N a * N (j • b) := by rw [h5, hnhalf, sub_eq_add_neg, add_comm]
      _ = N a * (N (j • b) * N (j • b)) := by rw [hc.eq, mul_assoc]
      _ = N a * (N b)⁻¹ := by rw [hsq, hnhalf, hneg]
  set K := univ.filter (fun a => N a * N b = N b * N a) with hK
  -- the homomorphism a ↦ [N a, N b]
  have hhom : ∀ x y, comm (N (x + y)) (N b) = comm (N x) (N b) * comm (N y) (N b) := by
    intro x y
    set h := (j + 1) • x
    have hx : N (x + y) = N h * N y * N h := by rw [h5, hhalf]
    have c1 : comm (N h * N y) (N b) = comm (N h) (N b) * comm (N y) (N b) :=
      comm_mul_left _ _ _ (hcN _ _ _)
    have c2 : comm (N h * N y * N h) (N b) = comm (N h * N y) (N b) * comm (N h) (N b) := by
      apply comm_mul_left
      rw [c1]
      exact (hcN _ _ _).mul_left (hcN _ _ _)
    have c3 : comm (N h * N h) (N b) = comm (N h) (N b) * comm (N h) (N b) :=
      comm_mul_left _ _ _ (hcN _ _ _)
    rw [hx, c2, c1, mul_assoc, (hZZ _ (hcZ y b) _ (hcZ h b)).eq, ← mul_assoc, ← c3, hsq, hhalf]
  have hzero : comm (N 0) (N b) = 1 := by simp [comm, h0]
  set Zf : Finset (Equiv.Perm R) := univ.filter (fun z => z ∈ Z) with hZf
  -- |W| ≤ |K| * |Z|
  have hWK : Fintype.card W ≤ K.card * Zf.card := by
    have := Finset.card_le_mul_card_image_of_maps_to (s := (univ : Finset W)) (t := Zf)
      (f := fun a => comm (N a) (N b)) (by intro a _; simpa [hZf] using hcZ a b) K.card ?_
    · simpa using this
    intro z _
    by_cases hne : (univ.filter (fun a => comm (N a) (N b) = z)).Nonempty
    · obtain ⟨a0, ha0⟩ := hne
      simp only [mem_filter, mem_univ, true_and] at ha0
      refine Finset.card_le_card_of_injOn (fun a => a - a0) ?_ ?_
      · intro a ha
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ha
        simp only [hK, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
        rw [← comm_eq_one_iff]
        have := hhom (a - a0) a0
        rw [sub_add_cancel, ha, ha0] at this
        exact mul_eq_right.mp this.symm
      · intro a _ a' _ h; simpa using h
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne]; simp
  -- the central orbit
  set Bs := univ.filter (fun a => ∃ z ∈ Z, N a r0 = z r0) with hBs
  have hZB : Zf.card ≤ Bs.card := by
    refine Finset.card_le_card_of_injOn (fun z => e0.symm (z r0)) ?_ ?_
    · intro z hz
      simp only [hZf, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hz
      simp only [hBs, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
      exact ⟨z, hz, he0 _⟩
    · intro z hz z' hz' h
      simp only [hZf, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hz hz'
      have h1 : z r0 = z' r0 := by
        have := congrArg (fun a => N a r0) h
        simpa only [he0] using this
      have h2 : z'⁻¹ * z = 1 := by
        apply hfree _ (Z.mul_mem (Z.inv_mem hz') hz) r0
        simp [Equiv.Perm.mul_apply, h1]
      calc z = z' * (z'⁻¹ * z) := by group
        _ = z' := by rw [h2, mul_one]
  have hBK : Bs.card ≤ K.card := by
    apply Finset.card_le_card
    intro a ha
    simp only [hBs, mem_filter, mem_univ, true_and] at ha
    obtain ⟨za, hza, hza'⟩ := ha
    simp only [hK, mem_filter, mem_univ, true_and]
    have hbz : N b r0 = z0 r0 := he0 _
    have e1 : (N a * N b) r0 = (N b * N a) r0 := by
      simp only [Equiv.Perm.mul_apply]
      rw [hbz, hza']
      have u1 := congrArg (fun σ : Equiv.Perm R => σ r0) (hZcomm z0 hz0 a).eq
      have u2 := congrArg (fun σ : Equiv.Perm R => σ r0) (hZcomm za hza b).eq
      have u3 := congrArg (fun σ : Equiv.Perm R => σ r0) (hZZ z0 hz0 za hza).eq
      simp only [Equiv.Perm.mul_apply] at u1 u2 u3
      rw [← u1, hza', ← u2, hbz, u3]
    have hc1 : comm (N a) (N b) = 1 := by
      apply hfree _ (hcZ a b) r0
      have : comm (N a) (N b) = (N b * N a)⁻¹ * (N a * N b) := by unfold comm; group
      rw [this, Equiv.Perm.mul_apply, e1, ← Equiv.Perm.mul_apply, inv_mul_cancel]
      rfl
    exact (comm_eq_one_iff _ _).mp hc1
  calc Fintype.card W ≤ K.card * Zf.card := hWK
    _ ≤ K.card * K.card := Nat.mul_le_mul_left _ (hZB.trans hBK)
    _ = K.card ^ 2 := (sq _).symm

end ReflectionGroup

section ReflectionLatin

variable {R C W : Type*} [Fintype R] [Fintype C] [DecidableEq R] [Nonempty R]
  [AddCommGroup W] [Fintype W] [DecidableEq W]

/-- **Reflection lemma.**  Let `A` be a Latin square on rows `R`, columns `C` and symbols in a
finite abelian group `W` of odd exponent `p`.  Suppose every rectangle whose diagonal is constant
`a` with one further entry `b` has last entry `2a - b`, and that for two distinct rows a fixed
difference occurs in at most `m` columns.  Then `|W| ≤ m^2` (when `|W| > 1`). -/
theorem reflection_card_le (p : ℕ) (hp : Odd p) (hpW : ∀ w : W, p • w = 0)
    (A : R → C → W) (hrow : ∀ r, Function.Bijective (A r))
    (hcol : ∀ c, Function.Bijective (fun r => A r c))
    (hrefl : ∀ r s c c', r ≠ s → c ≠ c' → A s c' = A r c → A r c' = 2 • A r c - A s c)
    (m : ℕ) (hm : ∀ r s, r ≠ s → ∀ w, (univ.filter (fun c => A r c - A s c = w)).card ≤ m)
    (hW : 1 < Fintype.card W) : Fintype.card W ≤ m ^ 2 := by
  classical
  let Mrow : R → (C ≃ W) := fun r => Equiv.ofBijective (A r) (hrow r)
  let M0 : W → R → C := fun a r => (Mrow r).symm a
  have hAM : ∀ a r, A r (M0 a r) = a := fun a r => (Mrow r).apply_symm_apply a
  have hMinj : ∀ a, Function.Injective (M0 a) := by
    intro a r r' h
    apply (hcol (M0 a r)).1
    show A r (M0 a r) = A r' (M0 a r)
    rw [hAM, h, hAM]
  have hMsurj : ∀ a, Function.Surjective (M0 a) := by
    intro a c
    obtain ⟨r, hr⟩ := (hcol c).2 a
    refine ⟨r, ?_⟩
    apply (hrow r).1
    rw [hAM]; exact hr.symm
  let Me : W → (R ≃ C) := fun a => Equiv.ofBijective (M0 a) ⟨hMinj a, hMsurj a⟩
  let N : W → Equiv.Perm R := fun a => (Me a).trans (Me 0).symm
  have hN : ∀ a r, N a r = (Me 0).symm (M0 a r) := fun a r => rfl
  have hMe : ∀ a r, Me a r = M0 a r := fun a r => rfl
  have h0 : N 0 = 1 := by
    ext r; simp [N]
  have hNinv : ∀ b x, (N b)⁻¹ x = (Me b).symm (M0 0 x) := by
    intro b x
    rfl
  have hMuniq : ∀ a r c, A r c = a → M0 a r = c := by
    intro a r c h
    apply (hrow r).1
    rw [hAM, h]
  have hcard : Fintype.card W = Fintype.card R := by
    rw [← Fintype.card_congr (Mrow (Classical.arbitrary R)), Fintype.card_congr (Me 0)]
  have htrans : ∀ r, Function.Bijective (fun a => N a r) := by
    intro r
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, hcard⟩
    intro a a' h
    simp only [hN] at h
    have h2 := (Me 0).symm.injective h
    rw [← hAM a r, ← hAM a' r, h2]
  have hreflN : ∀ a b, N (2 • a - b) = N a * (N b)⁻¹ * N a := by
    intro a b
    ext r
    simp only [Equiv.Perm.mul_apply, hNinv, hN]
    congr 1
    set c0 := M0 a r with hc0
    set s := (Me b).symm (M0 0 ((Me 0).symm c0)) with hs
    have hs' : s = (Me b).symm c0 := by
      rw [hs]; congr 1; exact (Me 0).apply_symm_apply c0
    have hbs : M0 b s = c0 := by rw [hs', ← hMe]; exact (Me b).apply_symm_apply c0
    show M0 (2 • a - b) r = M0 a s
    apply hMuniq
    by_cases hab : a = b
    · subst hab
      have : s = r := hMinj a (by rw [hbs])
      rw [this, hAM]; abel
    · have e1 : A s c0 = b := by rw [← hbs]; exact hAM b s
      have e2 : A r c0 = a := hAM a r
      have hrs : r ≠ s := by
        intro h
        apply hab
        rw [← e2, ← e1, h]
      have hcc : c0 ≠ M0 a s := fun h => hrs (hMinj a h)
      have := hrefl r s c0 (M0 a s) hrs hcc (by rw [hAM, e2])
      rw [this, e2, e1]
  obtain ⟨b, hb0, hKcard, hKprop⟩ :=
    exists_large_commuting p hp hpW N h0 hreflN htrans hW
  obtain ⟨r0⟩ := (inferInstance : Nonempty R)
  set t := (N b)⁻¹ r0 with ht
  have hNbt : N b t = r0 := by rw [ht]; simp
  have htr : t ≠ r0 := by
    intro h
    apply hb0
    apply (htrans r0).1
    show N b r0 = N 0 r0
    rw [h0, ← h, hNbt]; simp [h]
  set K := univ.filter (fun a => N a * N b = N b * N a) with hK
  have hKm : K.card ≤ m := by
    refine le_trans ?_ (hm t r0 htr b)
    refine Finset.card_le_card_of_injOn (fun a => M0 a t) ?_ ?_
    · intro a ha
      simp only [hK, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ha
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
      have e := congrArg (fun σ : Equiv.Perm R => σ r0) (hKprop a ha)
      simp only [Equiv.Perm.mul_apply, hN] at e
      rw [← ht] at e
      have e2 : M0 (a - b) r0 = M0 a t := (Me 0).symm.injective e
      have e3 : A r0 (M0 a t) = a - b := by rw [← e2, hAM]
      rw [hAM, e3]; abel
    · intro a _ a' _ h
      have := congrArg (A t) h
      simpa only [hAM] using this
  calc Fintype.card W ≤ K.card ^ 2 := hKcard
    _ ≤ m ^ 2 := Nat.pow_le_pow_left hKm 2

end ReflectionLatin

/-! ## Part 2. Counting in `k^d` with the dot-product pairing -/

section LinAlg

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k] {d : ℕ}

theorem card_vec : Fintype.card (Fin d → k) = Fintype.card k ^ d := by
  simp

/-- Every fiber of a nonzero linear functional `y ↦ a ⬝ᵥ y` has the same size as the kernel. -/
theorem card_fiber_eq_card_kernel (a : Fin d → k) (ha : a ≠ 0) (t : k) :
    (univ.filter (fun y : Fin d → k => a ⬝ᵥ y = t)).card =
      (univ.filter (fun y : Fin d → k => a ⬝ᵥ y = 0)).card := by
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra h
    push Not at h
    exact ha (funext h)
  set y0 : Fin d → k := Pi.single i (t / a i)
  have hy0 : a ⬝ᵥ y0 = t := by
    simp only [y0, dotProduct_single]; field_simp
  refine (Finset.card_bij (fun y _ => y - y0) ?_ ?_ ?_)
  · intro y hy
    simp only [mem_filter, mem_univ, true_and] at hy ⊢
    rw [dotProduct_sub, hy, hy0, sub_self]
  · intro y _ y' _ h; simpa using h
  · intro z hz
    simp only [mem_filter, mem_univ, true_and] at hz
    refine ⟨z + y0, ?_, by simp⟩
    simp only [mem_filter, mem_univ, true_and]
    rw [dotProduct_add, hz, hy0, zero_add]

/-- A nonzero functional has fibers of size `q^(d-1)`, expressed as `q * fiber = q^d`. -/
theorem card_fiber_mul (a : Fin d → k) (ha : a ≠ 0) (t : k) :
    Fintype.card k * (univ.filter (fun y : Fin d → k => a ⬝ᵥ y = t)).card =
      Fintype.card k ^ d := by
  have hsum : ∑ t' : k, (univ.filter (fun y : Fin d → k => a ⬝ᵥ y = t')).card =
      Fintype.card (Fin d → k) := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := fun y => a ⬝ᵥ y)
      (t := univ) (by simp)]
  rw [card_vec] at hsum
  rw [← hsum]
  simp_rw [card_fiber_eq_card_kernel a ha]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- Common kernel of `j` dot-product functionals has at least `q^d / q^j` elements. -/
theorem card_common_kernel {j : ℕ} (u : Fin j → Fin d → k) :
    Fintype.card k ^ d ≤ Fintype.card k ^ j *
      (univ.filter (fun z : Fin d → k => ∀ i, u i ⬝ᵥ z = 0)).card := by
  have := Finset.card_le_mul_card_image_of_maps_to (s := (univ : Finset (Fin d → k)))
    (t := (univ : Finset (Fin j → k))) (f := fun z i => u i ⬝ᵥ z) (by simp)
    (univ.filter (fun z : Fin d → k => ∀ i, u i ⬝ᵥ z = 0)).card ?_
  · rw [card_univ, card_vec, card_univ] at this
    simpa [mul_comm] using this
  intro w _
  by_cases hne : (univ.filter (fun z : Fin d → k => (fun i => u i ⬝ᵥ z) = w)).Nonempty
  · obtain ⟨z0, hz0⟩ := hne
    simp only [mem_filter, mem_univ, true_and] at hz0
    refine Finset.card_le_card_of_injOn (fun z => z - z0) ?_ ?_
    · intro z hz
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hz ⊢
      intro i
      rw [dotProduct_sub]
      have h1 : u i ⬝ᵥ z = w i := congrFun hz i
      have h2 : u i ⬝ᵥ z0 = w i := congrFun hz0 i
      rw [h1, h2, sub_self]
    · intro z _ z' _ h; simpa using h
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne]; simp

theorem card_common_kernel_two (u1 u2 : Fin d → k) :
    Fintype.card k ^ d ≤ Fintype.card k ^ 2 *
      (univ.filter (fun z : Fin d → k => u1 ⬝ᵥ z = 0 ∧ u2 ⬝ᵥ z = 0)).card := by
  have := card_common_kernel (k := k) (d := d) ![u1, u2]
  convert this using 3
  ext z
  simp [Fin.forall_fin_two]

theorem card_common_kernel_three (u1 u2 u3 : Fin d → k) :
    Fintype.card k ^ d ≤ Fintype.card k ^ 3 *
      (univ.filter (fun z : Fin d → k => u1 ⬝ᵥ z = 0 ∧ u2 ⬝ᵥ z = 0 ∧ u3 ⬝ᵥ z = 0)).card := by
  have := card_common_kernel (k := k) (d := d) ![u1, u2, u3]
  convert this using 3
  ext z
  simp [Fin.forall_fin_succ]

/-- Every value is attained by a nonzero functional. -/
theorem exists_dot_eq (a : Fin d → k) (ha : a ≠ 0) (t : k) : ∃ y, a ⬝ᵥ y = t := by
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra h
    push Not at h
    exact ha (funext h)
  exact ⟨Pi.single i (t / a i), by simp only [dotProduct_single]; field_simp⟩

end LinAlg

/-! ## Part 3. Boxes in four-partite systems -/

section Boxes4

/-- A **box** in a four-partite relation: two distinct vertices in each part such that all
sixteen resulting quadruples are related. -/
def HasBox4 {P1 P2 P3 P4 : Type*} (rel : P1 → P2 → P3 → P4 → Prop) : Prop :=
  ∃ (a a' : P1) (b b' : P2) (c c' : P3) (e e' : P4), a ≠ a' ∧ b ≠ b' ∧ c ≠ c' ∧ e ≠ e' ∧
    ∀ x ∈ ({a, a'} : Set P1), ∀ y ∈ ({b, b'} : Set P2), ∀ z ∈ ({c, c'} : Set P3),
      ∀ w ∈ ({e, e'} : Set P4), rel x y z w

theorem HasBox4.swap12 {P1 P2 P3 P4 : Type*} {rel : P1 → P2 → P3 → P4 → Prop}
    (h : HasBox4 rel) : HasBox4 (fun y x z w => rel x y z w) := by
  obtain ⟨a, a', b, b', c, c', e, e', h1, h2, h3, h4, h⟩ := h
  exact ⟨b, b', a, a', c, c', e, e', h2, h1, h3, h4,
    fun y hy x hx z hz w hw => h x hx y hy z hz w hw⟩

theorem HasBox4.swap34 {P1 P2 P3 P4 : Type*} {rel : P1 → P2 → P3 → P4 → Prop}
    (h : HasBox4 rel) : HasBox4 (fun x y w z => rel x y z w) := by
  obtain ⟨a, a', b, b', c, c', e, e', h1, h2, h3, h4, h⟩ := h
  exact ⟨a, a', b, b', e, e', c, c', h1, h2, h4, h3,
    fun x hx y hy w hw z hz => h x hx y hy z hz w hw⟩

theorem HasBox4.swapPairs {P1 P2 P3 P4 : Type*} {rel : P1 → P2 → P3 → P4 → Prop}
    (h : HasBox4 rel) : HasBox4 (fun z w x y => rel x y z w) := by
  obtain ⟨a, a', b, b', c, c', e, e', h1, h2, h3, h4, h⟩ := h
  exact ⟨c, c', e, e', a, a', b, b', h3, h4, h1, h2,
    fun z hz w hw x hx y hy => h x hx y hy z hz w hw⟩

theorem HasBox4.swap23 {P1 P2 P3 P4 : Type*} {rel : P1 → P2 → P3 → P4 → Prop}
    (h : HasBox4 rel) : HasBox4 (fun x z y w => rel x y z w) := by
  obtain ⟨a, a', b, b', c, c', e, e', h1, h2, h3, h4, h⟩ := h
  exact ⟨a, a', c, c', b, b', e, e', h1, h3, h2, h4,
    fun x hx z hz y hy w hw => h x hx y hy z hz w hw⟩

theorem HasBox4.mono {P1 P2 P3 P4 : Type*} {rel rel' : P1 → P2 → P3 → P4 → Prop}
    (h : HasBox4 rel) (hr : ∀ x y z w, rel x y z w → rel' x y z w) : HasBox4 rel' := by
  obtain ⟨a, a', b, b', c, c', e, e', h1, h2, h3, h4, h⟩ := h
  exact ⟨a, a', b, b', c, c', e, e', h1, h2, h3, h4,
    fun x hx y hy z hz w hw => hr _ _ _ _ (h x hx y hy z hz w hw)⟩

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k] {d : ℕ}
variable {X1 X2 X3 X4 : Type*}

/-- The paired construction (P): vertices `(x_i, w_i) ∈ X_i × k`, and a quadruple is an edge iff
`⟨A(x₁,x₂), B(x₃,x₄)⟩ + E(x₁,x₂) + F(x₃,x₄) + w₁ + w₂ + w₃ + w₄ = 0`.
The dual `d`-dimensional spaces `U, V` are modelled by `k^d` with the dot-product pairing. -/
def pairedRel (A : X1 → X2 → Fin d → k) (B : X3 → X4 → Fin d → k) (E : X1 → X2 → k)
    (F : X3 → X4 → k) : X1 × k → X2 × k → X3 × k → X4 × k → Prop :=
  fun v1 v2 v3 v4 => A v1.1 v2.1 ⬝ᵥ B v3.1 v4.1 + E v1.1 v2.1 + F v3.1 v4.1 +
    v1.2 + v2.2 + v3.2 + v4.2 = 0

theorem hasBox_swapLR {A : X1 → X2 → Fin d → k} {B : X3 → X4 → Fin d → k} {E : X1 → X2 → k}
    {F : X3 → X4 → k} (h : HasBox4 (pairedRel B A F E)) : HasBox4 (pairedRel A B E F) := by
  refine (h.swapPairs).mono ?_
  intro x y z w hr
  simp only [pairedRel] at hr ⊢
  rw [dotProduct_comm]; linear_combination hr

theorem hasBox_transL {A : X1 → X2 → Fin d → k} {B : X3 → X4 → Fin d → k} {E : X1 → X2 → k}
    {F : X3 → X4 → k} (h : HasBox4 (pairedRel (fun b a => A a b) B (fun b a => E a b) F)) :
    HasBox4 (pairedRel A B E F) := by
  refine (h.swap12).mono ?_
  intro x y z w hr
  simp only [pairedRel] at hr ⊢
  linear_combination hr

/-- Annihilation of the coefficient differences of a rectangle. -/
def annP (a00 a01 a10 a11 z : Fin d → k) : Prop :=
  (a01 - a00) ⬝ᵥ z = 0 ∧ (a10 - a00) ⬝ᵥ z = 0 ∧ (a11 - a00) ⬝ᵥ z = 0

instance (a00 a01 a10 a11 z : Fin d → k) : Decidable (annP a00 a01 a10 a11 z) := by
  unfold annP; infer_instance

theorem key_edge (a a00 b y : Fin d → k) (e f α β w3 w4 : k)
    (h1 : α + β = -(a ⬝ᵥ y) - e) (h2 : w3 + w4 = -f - a00 ⬝ᵥ (b - y))
    (h3 : (a - a00) ⬝ᵥ (b - y) = 0) : a ⬝ᵥ b + e + f + α + β + w3 + w4 = 0 := by
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub] at h3
  rw [dotProduct_sub] at h2
  linear_combination h1 + h2 + h3

/-- **Section 1 of the four-part proof.**  A left rectangle with a compatible vector `y` and a
right rectangle whose four symbols lie in the coset `y + L^⊥` and whose adjusted scalars have
zero alternating sum, give a box. -/
theorem box_of_cycle (A : X1 → X2 → Fin d → k) (B : X3 → X4 → Fin d → k) (E : X1 → X2 → k)
    (F : X3 → X4 → k) {x1 x1' : X1} {x2 x2' : X2} (hx1 : x1 ≠ x1') (hx2 : x2 ≠ x2')
    (y : Fin d → k)
    (hy : (A x1 x2 - A x1 x2' - A x1' x2 + A x1' x2') ⬝ᵥ y +
      (E x1 x2 - E x1 x2' - E x1' x2 + E x1' x2') = 0)
    {s s' : X3} {t t' : X4} (hs : s ≠ s') (ht : t ≠ t')
    (hB : ∀ σ ∈ ({s, s'} : Set X3), ∀ τ ∈ ({t, t'} : Set X4),
      annP (A x1 x2) (A x1 x2') (A x1' x2) (A x1' x2') (B σ τ - y))
    (hR : (-F s t - A x1 x2 ⬝ᵥ (B s t - y)) - (-F s' t - A x1 x2 ⬝ᵥ (B s' t - y)) =
      (-F s t' - A x1 x2 ⬝ᵥ (B s t' - y)) - (-F s' t' - A x1 x2 ⬝ᵥ (B s' t' - y))) :
    HasBox4 (pairedRel A B E F) := by
  set R : X3 → X4 → k := fun σ τ => -F σ τ - A x1 x2 ⬝ᵥ (B σ τ - y) with hRdef
  set α0 := -(A x1 x2 ⬝ᵥ y) - E x1 x2
  set α1 := -(A x1' x2 ⬝ᵥ y) - E x1' x2
  set β1 := -(A x1 x2' ⬝ᵥ y) - E x1 x2' - α0
  refine ⟨(x1, α0), (x1', α1), (x2, 0), (x2', β1), (s, R s t), (s', R s' t), (t, 0),
    (t', R s t' - R s t), ?_, ?_, ?_, ?_, ?_⟩
  · intro h; exact hx1 (congrArg Prod.fst h)
  · intro h; exact hx2 (congrArg Prod.fst h)
  · intro h; exact hs (congrArg Prod.fst h)
  · intro h; exact ht (congrArg Prod.fst h)
  have hy' := hy
  rw [add_dotProduct, sub_dotProduct, sub_dotProduct] at hy'
  have hann : ∀ σ ∈ ({s, s'} : Set X3), ∀ τ ∈ ({t, t'} : Set X4),
      ∀ a ∈ ({A x1 x2, A x1 x2', A x1' x2, A x1' x2'} : Set (Fin d → k)),
      (a - A x1 x2) ⬝ᵥ (B σ τ - y) = 0 := by
    intro σ hσ τ hτ a ha
    obtain ⟨h1, h2, h3⟩ := hB σ hσ τ hτ
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · simp
    · exact h1
    · exact h2
    · exact h3
  intro v1 hv1 v2 hv2 v3 hv3 v4 hv4
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv1 hv2 hv3 hv4
  have hs3 : v3.1 ∈ ({s, s'} : Set X3) := by
    rcases hv3 with rfl | rfl <;> simp
  have ht4 : v4.1 ∈ ({t, t'} : Set X4) := by
    rcases hv4 with rfl | rfl <;> simp
  have hw : v3.2 + v4.2 = R v3.1 v4.1 := by
    rcases hv3 with rfl | rfl <;> rcases hv4 with rfl | rfl <;> simp only [hRdef] <;>
      first | ring1 | linear_combination (-1 : k) * hR
  simp only [pairedRel]
  rcases hv1 with rfl | rfl <;> rcases hv2 with rfl | rfl
  · exact key_edge _ _ _ y _ _ _ _ _ _ (by simp [α0]) hw (hann _ hs3 _ ht4 _ (by simp))
  · exact key_edge _ _ _ y _ _ _ _ _ _ (by simp only [β1]; ring) hw (hann _ hs3 _ ht4 _ (by simp))
  · exact key_edge _ _ _ y _ _ _ _ _ _ (by simp [α1]) hw (hann _ hs3 _ ht4 _ (by simp))
  · exact key_edge _ _ _ y _ _ _ _ _ _ (by simp only [α0, α1, β1]; linear_combination hy')
      hw (hann _ hs3 _ ht4 _ (by simp))

variable [Fintype X3] [Fintype X4] [DecidableEq X3] [DecidableEq X4]

/-- **Common-column bound.**  For a box-free system, a left rectangle and a compatible vector `y`,
two distinct right rows have at most `q` common columns whose symbols lie in `y + L^⊥`. -/
theorem common_col_le (A : X1 → X2 → Fin d → k) (B : X3 → X4 → Fin d → k) (E : X1 → X2 → k)
    (F : X3 → X4 → k) (hbf : ¬ HasBox4 (pairedRel A B E F)) {x1 x1' : X1} {x2 x2' : X2}
    (hx1 : x1 ≠ x1') (hx2 : x2 ≠ x2') (y : Fin d → k)
    (hy : (A x1 x2 - A x1 x2' - A x1' x2 + A x1' x2') ⬝ᵥ y +
      (E x1 x2 - E x1 x2' - E x1' x2 + E x1' x2') = 0)
    {s s' : X3} (hs : s ≠ s') :
    (univ.filter (fun t => annP (A x1 x2) (A x1 x2') (A x1' x2) (A x1' x2') (B s t - y) ∧
      annP (A x1 x2) (A x1 x2') (A x1' x2) (A x1' x2') (B s' t - y))).card ≤ Fintype.card k := by
  set R : X3 → X4 → k := fun σ τ => -F σ τ - A x1 x2 ⬝ᵥ (B σ τ - y) with hRdef
  rw [← Finset.card_univ (α := k)]
  refine Finset.card_le_card_of_injOn (fun t => R s t - R s' t) (by simp) ?_
  intro t ht t' ht' heq
  by_contra hne
  apply hbf
  simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ht ht'
  refine box_of_cycle A B E F hx1 hx2 y hy hs hne ?_ heq
  intro σ hσ τ hτ
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hσ hτ
  rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl
  · exact ht.1
  · exact ht'.1
  · exact ht.2
  · exact ht'.2

/-- **Mass bound from the common-column property** (Cauchy–Schwarz over columns). -/
theorem mass_sq_le (B : X3 → X4 → Fin d → k) (S : (Fin d → k) → Prop) [DecidablePred S]
    (q n : ℕ) (h3 : Fintype.card X3 = n) (h4 : Fintype.card X4 = n)
    (hS : ∀ s s', s ≠ s' → (univ.filter (fun t => S (B s t) ∧ S (B s' t))).card ≤ q) :
    (univ.filter (fun e : X3 × X4 => S (B e.1 e.2))).card ^ 2 ≤
      n * ((univ.filter (fun e : X3 × X4 => S (B e.1 e.2))).card + n * (n - 1) * q) := by
  set m := (univ.filter (fun e : X3 × X4 => S (B e.1 e.2))).card with hm
  let f : X3 → X4 → ℕ := fun s t => if S (B s t) then 1 else 0
  have hm' : m = ∑ t, ∑ s, f s t := by
    rw [hm, Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
  have hrow : ∀ s, ∑ t, f s t = (univ.filter (fun t => S (B s t))).card := by
    intro s; rw [Finset.card_filter]
  have hm'' : m = ∑ s, ∑ t, f s t := by rw [hm', Finset.sum_comm]
  have hpair : ∀ s s', ∑ t, f s t * f s' t =
      (univ.filter (fun t => S (B s t) ∧ S (B s' t))).card := by
    intro s s'
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    simp only [f]
    split_ifs <;> simp_all
  have hdiag : ∀ s, ∑ t, f s t * f s t = ∑ t, f s t := by
    intro s
    refine Finset.sum_congr rfl (fun t _ => ?_)
    simp only [f]; split_ifs <;> simp
  have hsq : ∑ t, (∑ s, f s t) ^ 2 ≤ m + n * (n - 1) * q := by
    calc ∑ t, (∑ s, f s t) ^ 2 = ∑ t, ∑ s, ∑ s', f s t * f s' t := by
          refine Finset.sum_congr rfl (fun t _ => ?_)
          rw [sq, Finset.sum_mul_sum]
      _ = ∑ s, ∑ s', ∑ t, f s t * f s' t := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun s _ => ?_)
          rw [Finset.sum_comm]
      _ = ∑ s, (∑ t, f s t + ∑ s' ∈ univ.erase s, ∑ t, f s t * f s' t) := by
          refine Finset.sum_congr rfl (fun s _ => ?_)
          rw [← Finset.add_sum_erase _ _ (mem_univ s), hdiag]
      _ ≤ ∑ s, (∑ t, f s t + (n - 1) * q) := by
          refine Finset.sum_le_sum (fun s _ => ?_)
          refine Nat.add_le_add_left ?_ _
          calc ∑ s' ∈ univ.erase s, ∑ t, f s t * f s' t ≤ ∑ s' ∈ univ.erase s, q := by
                refine Finset.sum_le_sum (fun s' hs' => ?_)
                rw [hpair]
                exact hS s s' (Finset.ne_of_mem_erase hs').symm
            _ = (n - 1) * q := by
                rw [Finset.sum_const, Finset.card_erase_of_mem (mem_univ s), card_univ, h3,
                  smul_eq_mul]
      _ = m + n * (n - 1) * q := by
          rw [Finset.sum_add_distrib, ← hm'', Finset.sum_const, card_univ, h3, smul_eq_mul,
            mul_assoc]
  have hcs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset X4)) (f := fun t => ∑ s, f s t)
  rw [card_univ, h4, ← hm'] at hcs
  exact hcs.trans (Nat.mul_le_mul_left _ hsq)

/-- **Averaging over cosets.**  If `Y` is a union of cosets of a symmetric set `Ann`, some coset
`y + Ann ⊆ Y` carries at least the average share `|Y ∩ image| · |Ann| / |Y|` of the entries. -/
theorem exists_dense_coset (B : X3 → X4 → Fin d → k) (Ann : Finset (Fin d → k))
    (hneg : ∀ z ∈ Ann, -z ∈ Ann) (Y : Finset (Fin d → k))
    (hY : ∀ y ∈ Y, ∀ z ∈ Ann, y + z ∈ Y) (hYne : Y.Nonempty) :
    ∃ y ∈ Y, (univ.filter (fun e : X3 × X4 => B e.1 e.2 ∈ Y)).card * Ann.card ≤
      (univ.filter (fun e : X3 × X4 => B e.1 e.2 - y ∈ Ann)).card * Y.card := by
  have hsum : ∑ y ∈ Y, (univ.filter (fun e : X3 × X4 => B e.1 e.2 - y ∈ Ann)).card =
      (univ.filter (fun e : X3 × X4 => B e.1 e.2 ∈ Y)).card * Ann.card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    by_cases he : B e.1 e.2 ∈ Y
    · simp only [he, ↓reduceIte, one_mul]
      rw [← Finset.card_filter]
      symm
      refine Finset.card_bij (fun z _ => B e.1 e.2 - z) ?_ ?_ ?_
      · intro z hz
        simp only [mem_filter]
        refine ⟨?_, by simpa using hz⟩
        rw [sub_eq_add_neg]; exact hY _ he _ (hneg z hz)
      · intro z _ z' _ h; simpa using h
      · intro y hy
        simp only [mem_filter] at hy
        exact ⟨B e.1 e.2 - y, hy.2, by simp⟩
    · simp only [he, ↓reduceIte, zero_mul]
      refine Finset.sum_eq_zero (fun y hy => ?_)
      split_ifs with h
      · exfalso
        apply he
        have := hY y hy _ h
        simpa using this
      · rfl
  by_contra hcon
  push Not at hcon
  have := Finset.sum_lt_sum_of_nonempty hYne hcon
  rw [← Finset.sum_mul, hsum, Finset.sum_const, smul_eq_mul] at this
  exact lt_irrefl _ (this.trans_eq (by ring))

end Boxes4

/-! ## Part 4. The four-part theorem: uniformity, Latin squares and the plane condition -/

section Numerics

/-- Numerical core of the no-repeat step. -/
theorem nl0 (q n K m : ℕ) (hq : 2 ≤ q) (hn : q ^ 6 ≤ n) (hK : n ≤ q ^ 2 * K) (hm : n * K ≤ m)
    (hsq : m ^ 2 ≤ n * (m + n * (n - 1) * q)) : False := by
  have hn0 : 0 < n := lt_of_lt_of_le (by positivity) hn
  have h1 : K * m ≤ m + n * (n - 1) * q := by
    have : n * (K * m) ≤ n * (m + n * (n - 1) * q) := by
      calc n * (K * m) = (n * K) * m := by ring
        _ ≤ m * m := Nat.mul_le_mul_right _ hm
        _ = m ^ 2 := by ring
        _ ≤ _ := hsq
    exact Nat.le_of_mul_le_mul_left this hn0
  have h2 : n * (n - 1) * q ≤ n * n * q := by
    apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_left; omega
  have hK4 : q ^ 4 ≤ K := by
    have : q ^ 2 * q ^ 4 ≤ q ^ 2 * K := by
      calc q ^ 2 * q ^ 4 = q ^ 6 := by ring
        _ ≤ _ := hn.trans hK
    exact Nat.le_of_mul_le_mul_left this (by positivity)
  -- (K - 1) * m ≤ n*n*q, with m ≥ n K
  have h3 : (K - 1) * (n * K) ≤ n * n * q := by
    have hK1 : 1 ≤ K := le_trans (Nat.one_le_pow _ _ (by omega)) hK4
    calc (K - 1) * (n * K) ≤ (K - 1) * m := Nat.mul_le_mul_left _ hm
      _ = K * m - m := by rw [Nat.sub_mul, one_mul]
      _ ≤ n * (n - 1) * q := by omega
      _ ≤ _ := h2
  have h4 : (K - 1) * K ≤ q ^ 3 * K := by
    have : n * ((K - 1) * K) ≤ n * (q ^ 3 * K) := by
      calc n * ((K - 1) * K) = (K - 1) * (n * K) := by ring
        _ ≤ n * n * q := h3
        _ ≤ n * (q ^ 2 * K) * q := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hK)
        _ = n * (q ^ 3 * K) := by ring
    exact Nat.le_of_mul_le_mul_left this hn0
  have hK0 : 0 < K := lt_of_lt_of_le (by positivity) hK4
  have h5 : K - 1 ≤ q ^ 3 := Nat.le_of_mul_le_mul_right h4 hK0
  have h6 : q ^ 3 + 2 ≤ q ^ 4 := by
    have : q ^ 4 = q * q ^ 3 := by ring
    rw [this]
    have : 8 ≤ q ^ 3 := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ q ^ 3 := Nat.pow_le_pow_left hq 3
    nlinarith
  omega

/-- auxiliary: if `m^2 - n m ≤ R`, `T ≥ n/2` and `T^2 - n T > R` then `m < T`. -/
theorem lt_of_quad (m n T R : ℚ) (h : m ^ 2 ≤ n * m + R) (hT : n ≤ 2 * T) (hTR : R < T ^ 2 - n * T) :
    m < T := by
  by_contra hc
  push Not at hc
  nlinarith [mul_nonneg (sub_nonneg.mpr hc) (by linarith : (0:ℚ) ≤ m + T - n)]

theorem nl_mass2 (n m : ℚ) (hn : 64 ≤ n) (h : m ^ 2 ≤ n * (m + n * (n - 1) * 2)) :
    4 * m ≤ 71 / 96 * n ^ 2 := by
  have key : m < 71 * n ^ 2 / 384 := by
    apply lt_of_quad m n _ (n * (n * (n - 1) * 2)) (by nlinarith) (by nlinarith)
    have h1 : 0 < n ^ 2 := by positivity
    have h2 : 0 < 5041 * n ^ 2 - 322176 * n + 294912 := by nlinarith
    nlinarith [mul_pos h1 h2]
  linarith

theorem nl_mass3 (q n m : ℚ) (hq : 3 ≤ q) (hn : q ^ 6 ≤ n) (h : m ^ 2 ≤ n * (m + n * (n - 1) * q)) :
    q ^ 2 * m ≤ 3 / 5 * n ^ 2 := by
  have hq0 : 0 < q := by linarith
  have h27 : (27:ℚ) ≤ q ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0:ℚ) ≤ 3) hq 3
    norm_num at this; linarith
  have hq5 : 27 * q ^ 2 ≤ q ^ 5 := by
    have : q ^ 5 = q ^ 3 * q ^ 2 := by ring
    rw [this]; nlinarith [pow_pos hq0 2]
  have hn5 : 3 * q ^ 5 ≤ n := by
    have : q ^ 6 = q * q ^ 5 := by ring
    nlinarith [pow_pos hq0 5]
  have hn0 : 0 < n := by nlinarith [pow_pos hq0 5]
  have hM : (q ^ 2 * m) ^ 2 ≤ (q ^ 2 * n) * (q ^ 2 * m) + q ^ 5 * n ^ 2 * (n - 1) := by
    have : (q ^ 2 * m) ^ 2 = q ^ 4 * m ^ 2 := by ring
    rw [this]
    have h4 : 0 ≤ q ^ 4 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h h4]
  have key := lt_of_quad (q ^ 2 * m) (q ^ 2 * n) (3 / 5 * n ^ 2) (q ^ 5 * n ^ 2 * (n - 1)) hM
    (by nlinarith [pow_pos hq0 2]) (by
      have hlin : 25 * q ^ 5 + 15 * q ^ 2 ≤ 9 * n := by nlinarith
      have hn2 : 0 < n ^ 2 := by positivity
      have hq5p : 0 < q ^ 5 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hlin (le_of_lt (mul_pos hn2 hn0)),
        mul_pos hn2 hq5p])
  linarith

/-- The deficit ratio used in the variance argument. -/
noncomputable def lam (q : ℕ) : ℚ := if q = 2 then 71 / 96 else 3 / 5

theorem per_col (q n m mass : ℕ) (hq : 2 ≤ q) (hn : q ^ 6 ≤ n)
    (hm : m ^ 2 ≤ n * (m + n * (n - 1) * q)) (hmass : mass ≤ q * m) :
    ((1 - lam q) * (n:ℚ) ^ 2) ^ 2 ≤ ((q:ℚ) * mass - (n:ℚ) ^ 2) ^ 2 := by
  have hn1 : 1 ≤ n := le_trans (Nat.one_le_pow _ _ (by omega)) hn
  have hmQ : (m:ℚ) ^ 2 ≤ n * (m + n * (n - 1) * q) := by
    have : ((m ^ 2 : ℕ) : ℚ) ≤ ((n * (m + n * (n - 1) * q) : ℕ) : ℚ) := by exact_mod_cast hm
    push_cast [Nat.cast_sub hn1] at this
    linarith
  have hmassQ : (mass:ℚ) ≤ q * m := by exact_mod_cast hmass
  have hqQ : (2:ℚ) ≤ q := by exact_mod_cast hq
  have hnQ : (q:ℚ) ^ 6 ≤ n := by exact_mod_cast hn
  have hlam : (q:ℚ) * mass ≤ lam q * (n:ℚ) ^ 2 := by
    have h1 : (q:ℚ) * mass ≤ (q:ℚ) ^ 2 * m := by
      have : (0:ℚ) ≤ q := by linarith
      nlinarith [mul_le_mul_of_nonneg_left hmassQ this]
    unfold lam
    split_ifs with h2
    · have hq2Q : (q:ℚ) = 2 := by exact_mod_cast h2
      rw [hq2Q] at hnQ hmQ h1
      rw [hq2Q]
      have h64 : (64:ℚ) ≤ n := by linarith [hnQ, show (2:ℚ) ^ 6 = 64 by norm_num]
      have := nl_mass2 n m h64 (by linarith)
      linarith
    · have hq3 : (3:ℚ) ≤ q := by
        have : 3 ≤ q := by omega
        exact_mod_cast this
      have := nl_mass3 q n m hq3 hnQ hmQ
      linarith
  have hl1 : lam q < 1 := by unfold lam; split_ifs <;> norm_num
  have h0 : 0 ≤ (1 - lam q) * (n:ℚ) ^ 2 := by
    apply mul_nonneg <;> [linarith; positivity]
  have : (1 - lam q) * (n:ℚ) ^ 2 ≤ (n:ℚ) ^ 2 - q * mass := by linarith
  calc ((1 - lam q) * (n:ℚ) ^ 2) ^ 2 ≤ ((n:ℚ) ^ 2 - q * mass) ^ 2 :=
        pow_le_pow_left₀ h0 this 2
    _ = _ := by ring

theorem final_contra (q n : ℕ) (C : ℚ) (hq : 2 ≤ q) (hn : q ^ 6 ≤ n) (hC : (n:ℚ) - q ≤ C)
    (h : C * ((1 - lam q) * (n:ℚ) ^ 2) ^ 2 ≤ (q:ℚ) ^ 2 * (q - 1) * n ^ 3 * (n - 1)) : False := by
  have hqQ : (2:ℚ) ≤ q := by exact_mod_cast hq
  have hnQ : (q:ℚ) ^ 6 ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℚ) < n := lt_of_lt_of_le (by positivity) hnQ
  have hn3 : (0:ℚ) < n ^ 3 := by positivity
  unfold lam at h
  split_ifs at h with h2
  · have hq2Q : (q:ℚ) = 2 := by exact_mod_cast h2
    rw [hq2Q] at hnQ hC h
    have h64 : (64:ℚ) ≤ n := by linarith [hnQ, show (2:ℚ) ^ 6 = 64 by norm_num]
    have e : C * ((1 - 71 / 96) * (n:ℚ) ^ 2) ^ 2 = n ^ 3 * (C * (625 / 9216) * n) := by ring
    have e2 : (2:ℚ) ^ 2 * (2 - 1) * n ^ 3 * (n - 1) = n ^ 3 * (4 * (n - 1)) := by ring
    rw [e, e2] at h
    have hX := le_of_mul_le_mul_left h hn3
    have hC62 : (62:ℚ) ≤ C := by linarith
    nlinarith [mul_le_mul_of_nonneg_right hC62 (le_of_lt hn0)]
  · have hq3 : (3:ℚ) ≤ q := by
      have : 3 ≤ q := by omega
      exact_mod_cast this
    have hq0 : (0:ℚ) < q := by linarith
    have e : C * ((1 - 3 / 5) * (n:ℚ) ^ 2) ^ 2 = n ^ 3 * (C * (4 / 25) * n) := by ring
    have e2 : (q:ℚ) ^ 2 * (q - 1) * n ^ 3 * (n - 1) = n ^ 3 * (q ^ 2 * (q - 1) * (n - 1)) := by ring
    rw [e, e2] at h
    have hX := le_of_mul_le_mul_left h hn3
    have hY : (q:ℚ) ^ 2 * (q - 1) * (n - 1) < q ^ 3 * n := by
      have : (q:ℚ) ^ 2 * (q - 1) * (n - 1) = q ^ 3 * n - q ^ 2 * n - q ^ 3 + q ^ 2 := by ring
      rw [this]
      have : (q:ℚ) ^ 2 ≤ q ^ 3 := by nlinarith [pow_pos hq0 2]
      nlinarith [mul_pos (pow_pos hq0 2) hn0]
    have hZ : C * (4 / 25) < q ^ 3 := by
      by_contra hc
      push Not at hc
      nlinarith [mul_le_mul_of_nonneg_right hc (le_of_lt hn0)]
    have h27 : (27:ℚ) ≤ q ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num : (0:ℚ) ≤ 3) hq3 3
      norm_num at this; linarith
    have hq6 : (q:ℚ) ^ 6 = q ^ 3 * q ^ 3 := by ring
    have h6 : 27 * (q:ℚ) ^ 3 ≤ q ^ 6 := by rw [hq6]; nlinarith [pow_pos hq0 3]
    have hqq : (q:ℚ) ≤ q ^ 3 := by nlinarith [pow_pos hq0 2]
    linarith

/-- Numerical core of the plane condition. -/
theorem nlj (q d j K : ℕ) (hq : 2 ≤ q) (hdj : 2 * j + 2 ≤ d) (hK : q ^ d ≤ q ^ j * K)
    (h : (q ^ d * K) ^ 2 ≤ q ^ d * (q ^ d * K + q ^ d * (q ^ d - 1) * q)) : False := by
  set n := q ^ d with hn
  have hn0 : 0 < n := by positivity
  have hn1 : 1 ≤ n := hn0
  -- cancel n^2
  have h1 : K * K ≤ K + (n - 1) * q := by
    have : (n * n) * (K * K) ≤ (n * n) * (K + (n - 1) * q) := by
      calc (n * n) * (K * K) = (n * K) ^ 2 := by ring
        _ ≤ n * (n * K + n * (n - 1) * q) := h
        _ = (n * n) * (K + (n - 1) * q) := by ring
    exact Nat.le_of_mul_le_mul_left this (by positivity)
  set u := q ^ (d - j) with hu
  have hnu : n = q ^ j * u := by rw [hn, hu, ← pow_add]; congr 1; omega
  have hKu : u ≤ K := by
    rw [hnu] at hK
    exact Nat.le_of_mul_le_mul_left hK (by positivity)
  set Q := q ^ (j + 1) with hQ
  have hnq : n * q = Q * u := by rw [hnu, hQ, pow_succ]; ring
  have hQ1 : 1 ≤ Q := Nat.one_le_pow _ _ (by omega)
  have huQ : q * Q ≤ u := by
    rw [hu, hQ, ← pow_succ']
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : (n - 1) * q < n * q := by
    have : (n - 1) * q + q = n * q := by
      rw [← Nat.succ_mul]; congr 1; omega
    omega
  have h3 : K * K < K + Q * K := by
    have : Q * u ≤ Q * K := Nat.mul_le_mul_left _ hKu
    omega
  have h4 : K < 1 + Q := by
    have hK0 : 0 < K := lt_of_lt_of_le (by positivity) hKu
    have : K * K < (1 + Q) * K := by rw [add_mul, one_mul]; exact h3
    exact Nat.lt_of_mul_lt_mul_right this
  have h5 : 2 * Q ≤ q * Q := Nat.mul_le_mul_right _ hq
  omega

end Numerics

section Variance

theorem sum_sq_fiber {I β : Type*} [Fintype I] [Fintype β] [DecidableEq β] (h : I → β) :
    ∑ v, ((univ.filter (fun i => h i = v)).card) ^ 2 =
      ∑ i, ∑ i', if h i = h i' then 1 else 0 := by
  calc ∑ v, ((univ.filter (fun i => h i = v)).card) ^ 2
      = ∑ v, ∑ i, ∑ i', (if h i = v then 1 else 0) * (if h i' = v then 1 else 0) := by
        refine Finset.sum_congr rfl (fun v _ => ?_)
        rw [Finset.card_filter, sq, Finset.sum_mul_sum]
    _ = ∑ i, ∑ i', ∑ v, (if h i = v then 1 else 0) * (if h i' = v then 1 else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.sum_comm]
    _ = _ := by
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun i' _ => ?_))
        simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, mem_univ, ite_true]
        by_cases hh : h i = h i'
        · simp [hh]
        · simp [hh, Ne.symm hh]

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k] {d : ℕ}

/-- The variance identity behind (13): for any placement `g : P → k^d` of symbols,
`∑_{a,t} (q·μ(a,t) - |P|)^2 = q^(d+1) (q-1) · #collisions`, where `μ(a,t)` counts positions whose
symbol lies on the affine hyperplane `⟨a,·⟩ = t`. -/
theorem variance_identity {P : Type*} [Fintype P] (g : P → Fin d → k) :
    ∑ a : Fin d → k, ∑ t : k,
      ((Fintype.card k : ℚ) * (univ.filter (fun e => a ⬝ᵥ g e = t)).card - Fintype.card P) ^ 2 =
      (Fintype.card k : ℚ) ^ (d + 1) * ((Fintype.card k : ℚ) - 1) *
        ∑ e, ∑ e', (if g e = g e' then 1 else 0 : ℚ) := by
  set q : ℚ := (Fintype.card k : ℚ) with hq
  set N : ℚ := (Fintype.card P : ℚ) with hN
  set Coll : ℚ := ∑ e, ∑ e', (if g e = g e' then 1 else 0 : ℚ) with hColl
  have hsum1 : ∀ a : Fin d → k, ∑ t : k, ((univ.filter (fun e => a ⬝ᵥ g e = t)).card : ℚ) = N := by
    intro a
    have := Finset.card_eq_sum_card_fiberwise (f := fun e => a ⬝ᵥ g e) (s := (univ : Finset P))
      (t := (univ : Finset k)) (by simp)
    rw [hN, ← Finset.card_univ (α := P), this]
    push_cast; rfl
  have hsum2 : ∀ a : Fin d → k, ∑ t : k, ((univ.filter (fun e => a ⬝ᵥ g e = t)).card : ℚ) ^ 2 =
      ∑ e, ∑ e', (if a ⬝ᵥ g e = a ⬝ᵥ g e' then 1 else 0 : ℚ) := by
    intro a
    have := sum_sq_fiber (fun e => a ⬝ᵥ g e)
    have h2 := congrArg (fun x : ℕ => (x : ℚ)) this
    simp only [Nat.cast_sum, Nat.cast_pow, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] at h2
    exact h2
  have hcount : ∀ e e' : P, q * ((univ.filter (fun a : Fin d → k => a ⬝ᵥ g e = a ⬝ᵥ g e')).card : ℚ)
      = if g e = g e' then q ^ (d + 1) else q ^ d := by
    intro e e'
    split_ifs with he
    · have : (univ.filter (fun a : Fin d → k => a ⬝ᵥ g e = a ⬝ᵥ g e')) = univ := by
        ext a; simp [he]
      rw [this, card_univ, card_vec]; push_cast; ring
    · have hne : g e - g e' ≠ 0 := sub_ne_zero.mpr he
      have hc := card_fiber_mul (g e - g e') hne 0
      have : (univ.filter (fun a : Fin d → k => a ⬝ᵥ g e = a ⬝ᵥ g e')) =
          univ.filter (fun y : Fin d → k => (g e - g e') ⬝ᵥ y = 0) := by
        ext a
        simp only [mem_filter, mem_univ, true_and]
        rw [sub_dotProduct, dotProduct_comm (g e), dotProduct_comm (g e'), sub_eq_zero]
      rw [this]
      have h2 := congrArg (fun x : ℕ => (x : ℚ)) hc
      push_cast at h2
      rw [hq]; exact h2
  have hS2 : q * ∑ a : Fin d → k, ∑ t : k,
      ((univ.filter (fun e => a ⬝ᵥ g e = t)).card : ℚ) ^ 2 = q ^ d * N ^ 2 + (q ^ (d + 1) - q ^ d) * Coll := by
    simp_rw [hsum2]
    rw [Finset.sum_comm, Finset.mul_sum]
    have : ∀ e : P, q * ∑ a : Fin d → k, ∑ e', (if a ⬝ᵥ g e = a ⬝ᵥ g e' then 1 else 0 : ℚ) =
        ∑ e', (q ^ d + (q ^ (d + 1) - q ^ d) * (if g e = g e' then 1 else 0 : ℚ)) := by
      intro e
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun e' _ => ?_)
      rw [← Nat.cast_one, ← Nat.cast_zero]
      simp_rw [← Nat.cast_ite]
      rw [← Nat.cast_sum, ← Finset.card_filter, hcount]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl (fun e _ => this e)]
    simp only [Finset.sum_add_distrib, Finset.sum_const, card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    rw [hColl, hN]; ring
  calc ∑ a : Fin d → k, ∑ t : k,
      (q * ((univ.filter (fun e => a ⬝ᵥ g e = t)).card : ℚ) - N) ^ 2
      = ∑ a : Fin d → k, (q ^ 2 * ∑ t : k, ((univ.filter (fun e => a ⬝ᵥ g e = t)).card : ℚ) ^ 2
          - 2 * q * N * N + q * N ^ 2) := by
        refine Finset.sum_congr rfl (fun a _ => ?_)
        have e1 : ∀ t : k, (q * ((univ.filter (fun e => a ⬝ᵥ g e = t)).card : ℚ) - N) ^ 2 =
            q ^ 2 * ((univ.filter (fun e => a ⬝ᵥ g e = t)).card : ℚ) ^ 2 -
            2 * q * N * ((univ.filter (fun e => a ⬝ᵥ g e = t)).card : ℚ) + N ^ 2 := by
          intro t; ring
        simp_rw [e1]
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          hsum1, Finset.sum_const, card_univ, nsmul_eq_mul, ← hq]
    _ = q * (q * ∑ a : Fin d → k, ∑ t : k,
          ((univ.filter (fun e => a ⬝ᵥ g e = t)).card : ℚ) ^ 2) - q ^ d * q * N ^ 2 := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, card_univ,
          card_vec, nsmul_eq_mul, ← Finset.mul_sum]
        push_cast; ring
    _ = q ^ (d + 1) * (q - 1) * Coll := by rw [hS2]; ring

end Variance

section FourPart

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k] {d : ℕ}
variable {X1 X2 X3 X4 : Type*} [Fintype X1] [Fintype X2] [Fintype X3] [Fintype X4]
  [DecidableEq X1] [DecidableEq X2] [DecidableEq X3] [DecidableEq X4]

/-- The annihilator `L^⊥` of the coefficient differences of a rectangle, as a finset. -/
def annF (a00 a01 a10 a11 : Fin d → k) : Finset (Fin d → k) :=
  univ.filter (fun z => annP a00 a01 a10 a11 z)

@[simp] theorem mem_annF {a00 a01 a10 a11 z : Fin d → k} :
    z ∈ annF a00 a01 a10 a11 ↔ annP a00 a01 a10 a11 z := by
  unfold annF; rw [mem_filter]; simp

theorem annF_neg {a00 a01 a10 a11 z : Fin d → k} (hz : z ∈ annF a00 a01 a10 a11) :
    -z ∈ annF a00 a01 a10 a11 := by
  simp only [mem_annF, annP, dotProduct_neg] at hz ⊢
  obtain ⟨h1, h2, h3⟩ := hz
  simp [h1, h2, h3]

theorem annF_add_compat {a00 a01 a10 a11 z y : Fin d → k} {e : k}
    (hz : z ∈ annF a00 a01 a10 a11) (hy : (a00 - a01 - a10 + a11) ⬝ᵥ y + e = 0) :
    (a00 - a01 - a10 + a11) ⬝ᵥ (y + z) + e = 0 := by
  simp only [mem_annF, annP] at hz
  obtain ⟨h1, h2, h3⟩ := hz
  have : (a00 - a01 - a10 + a11) = (a11 - a00) - (a01 - a00) - (a10 - a00) := by abel
  have hz0 : (a00 - a01 - a10 + a11) ⬝ᵥ z = 0 := by
    rw [this, sub_dotProduct, sub_dotProduct, h1, h2, h3]; simp
  rw [dotProduct_add, hz0, add_zero]; exact hy

theorem two_le_card_k : 2 ≤ Fintype.card k := Fintype.one_lt_card

/-- **Step one (no repeated difference pair).**  For `d ≥ 6`, in a box-free system two rows of the
left array never show the same pair of differences `(ΔA, ΔE)` in two different columns. -/
theorem no_repeat (hd : 6 ≤ d) (h3 : Fintype.card X3 = Fintype.card k ^ d)
    (h4 : Fintype.card X4 = Fintype.card k ^ d)
    (A : X1 → X2 → Fin d → k) (B : X3 → X4 → Fin d → k) (E : X1 → X2 → k) (F : X3 → X4 → k)
    (hbf : ¬ HasBox4 (pairedRel A B E F)) {x1 x1' : X1} {x2 x2' : X2} (hx1 : x1 ≠ x1')
    (hx2 : x2 ≠ x2') (hA : A x1' x2 - A x1 x2 = A x1' x2' - A x1 x2')
    (hE : E x1' x2 - E x1 x2 = E x1' x2' - E x1 x2') : False := by
  set q := Fintype.card k with hq
  set n := q ^ d with hn
  have hq2 : 2 ≤ q := two_le_card_k
  set Ann := annF (A x1 x2) (A x1 x2') (A x1' x2) (A x1' x2') with hAnn
  have hK : n ≤ q ^ 2 * Ann.card := by
    refine (card_common_kernel_two (A x1 x2' - A x1 x2) (A x1' x2 - A x1 x2)).trans ?_
    refine Nat.mul_le_mul_left _ (Finset.card_le_card ?_)
    intro z hz
    simp only [mem_filter, mem_univ, true_and] at hz
    simp only [hAnn, mem_annF, annP]
    refine ⟨hz.1, hz.2, ?_⟩
    have : A x1' x2' - A x1 x2 = (A x1' x2 - A x1 x2) + (A x1 x2' - A x1 x2) := by
      rw [hA]; abel
    rw [this, add_dotProduct, hz.1, hz.2, add_zero]
  have hYall : ∀ y : Fin d → k, (A x1 x2 - A x1 x2' - A x1' x2 + A x1' x2') ⬝ᵥ y +
      (E x1 x2 - E x1 x2' - E x1' x2 + E x1' x2') = 0 := by
    intro y
    have e1 : A x1 x2 - A x1 x2' - A x1' x2 + A x1' x2' = 0 := by
      rw [show A x1 x2 - A x1 x2' - A x1' x2 + A x1' x2' =
        (A x1' x2' - A x1 x2') - (A x1' x2 - A x1 x2) by abel, hA, sub_self]
    rw [e1, zero_dotProduct]
    linear_combination (-1 : k) * hE
  obtain ⟨y, -, hy⟩ := exists_dense_coset B Ann (fun z hz => annF_neg hz) univ
    (fun _ _ _ _ => mem_univ _) univ_nonempty
  have huniv : (univ.filter (fun e : X3 × X4 => B e.1 e.2 ∈ (univ : Finset (Fin d → k)))) =
      univ := by ext; simp
  rw [huniv, card_univ, card_univ, Fintype.card_prod, h3, h4, card_vec] at hy
  have hsq := mass_sq_le B (fun v => annP (A x1 x2) (A x1 x2') (A x1' x2) (A x1' x2') (v - y))
    q n h3 h4 (fun s s' hs => common_col_le A B E F hbf hx1 hx2 y (hYall y) hs)
  have hm_eq : (univ.filter (fun e : X3 × X4 => B e.1 e.2 - y ∈ Ann)).card =
      (univ.filter (fun e : X3 × X4 =>
        annP (A x1 x2) (A x1 x2') (A x1' x2) (A x1' x2') (B e.1 e.2 - y))).card := by
    congr 1; ext e; simp [hAnn]
  rw [hm_eq] at hy
  set m := (univ.filter (fun e : X3 × X4 =>
        annP (A x1 x2) (A x1 x2') (A x1' x2) (A x1' x2') (B e.1 e.2 - y))).card
  have hn0 : 0 < n := by positivity
  have hm : n * Ann.card ≤ m := by
    have : n * (n * Ann.card) ≤ n * m := by
      calc n * (n * Ann.card) = n * n * Ann.card := by ring
        _ ≤ m * n := hy
        _ = n * m := by ring
    exact Nat.le_of_mul_le_mul_left this hn0
  have h6 : q ^ 6 ≤ n := Nat.pow_le_pow_right (by omega) hd
  exact nl0 q n Ann.card m hq2 h6 hK hm hsq

/-- Consequence of step one: for two distinct rows a given vector difference occurs in at most
`q` columns. -/
theorem diff_count_le (hd : 6 ≤ d) (h3 : Fintype.card X3 = Fintype.card k ^ d)
    (h4 : Fintype.card X4 = Fintype.card k ^ d)
    (A : X1 → X2 → Fin d → k) (B : X3 → X4 → Fin d → k) (E : X1 → X2 → k) (F : X3 → X4 → k)
    (hbf : ¬ HasBox4 (pairedRel A B E F)) {x1 x1' : X1} (hx1 : x1 ≠ x1') (w : Fin d → k) :
    (univ.filter (fun c => A x1' c - A x1 c = w)).card ≤ Fintype.card k := by
  rw [← Finset.card_univ (α := k)]
  refine Finset.card_le_card_of_injOn (fun c => E x1' c - E x1 c) (by simp) ?_
  intro c hc c' hc' heq
  by_contra hne
  simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hc hc'
  exact no_repeat hd h3 h4 A B E F hbf hx1 hne (hc.trans hc'.symm) heq

/-- **Collision bound.**  If two distinct rows of `B` agree in at most `q` columns then the number
of ordered pairs of positions carrying equal symbols is at most `n (n^2 + n(n-1) q)`. -/
theorem collision_le (B : X3 → X4 → Fin d → k) (q n : ℕ) (h3 : Fintype.card X3 = n)
    (h4 : Fintype.card X4 = n)
    (hrow : ∀ s s', s ≠ s' → (univ.filter (fun t => B s t = B s' t)).card ≤ q) :
    ∑ e : X3 × X4, ∑ e' : X3 × X4, (if B e.1 e.2 = B e'.1 e'.2 then 1 else 0) ≤
      n * (n * n + n * (n - 1) * q) := by
  rw [← sum_sq_fiber (fun e : X3 × X4 => B e.1 e.2)]
  let c : X4 → (Fin d → k) → ℕ := fun t v => (univ.filter (fun s => B s t = v)).card
  have hc : ∀ v, (univ.filter (fun e : X3 × X4 => B e.1 e.2 = v)).card = ∑ t, c t v := by
    intro v
    simp only [c]
    simp_rw [Finset.card_filter]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  have hinner : ∀ t, ∑ v, (c t v) ^ 2 = ∑ s, ∑ s', if B s t = B s' t then 1 else 0 :=
    fun t => sum_sq_fiber (fun s => B s t)
  calc ∑ v, ((univ.filter (fun e : X3 × X4 => B e.1 e.2 = v)).card) ^ 2
      = ∑ v, (∑ t, c t v) ^ 2 := by simp_rw [hc]
    _ ≤ ∑ v, n * ∑ t, (c t v) ^ 2 := by
        refine Finset.sum_le_sum (fun v _ => ?_)
        have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset X4)) (f := fun t => c t v)
        rwa [card_univ, h4] at this
    _ = n * ∑ s, ∑ s', (univ.filter (fun t => B s t = B s' t)).card := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp_rw [hinner]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun s _ => ?_)
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun s' _ => ?_)
        rw [Finset.card_filter]
    _ ≤ n * ∑ s : X3, (n + (n - 1) * q) := by
        refine Nat.mul_le_mul_left _ (Finset.sum_le_sum (fun s _ => ?_))
        rw [← Finset.add_sum_erase _ _ (mem_univ s)]
        have hss : (univ.filter (fun t => B s t = B s t)).card = n := by
          rw [Finset.filter_true_of_mem (by simp), card_univ, h4]
        rw [hss]
        refine Nat.add_le_add_left ?_ _
        calc ∑ s' ∈ univ.erase s, (univ.filter (fun t => B s t = B s' t)).card
            ≤ ∑ s' ∈ univ.erase s, q :=
              Finset.sum_le_sum (fun s' hs' => hrow s s' (Finset.ne_of_mem_erase hs').symm)
          _ = (n - 1) * q := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (mem_univ s), card_univ, h3,
                smul_eq_mul]
    _ = n * (n * n + n * (n - 1) * q) := by
        rw [Finset.sum_const, card_univ, h3, smul_eq_mul]; ring

theorem not_hasBox_swapLR {A : X1 → X2 → Fin d → k} {B : X3 → X4 → Fin d → k} {E : X1 → X2 → k}
    {F : X3 → X4 → k} (h : ¬ HasBox4 (pairedRel A B E F)) : ¬ HasBox4 (pairedRel B A F E) :=
  fun h' => h (hasBox_swapLR h')

theorem not_hasBox_transL {A : X1 → X2 → Fin d → k} {B : X3 → X4 → Fin d → k} {E : X1 → X2 → k}
    {F : X3 → X4 → k} (h : ¬ HasBox4 (pairedRel A B E F)) :
    ¬ HasBox4 (pairedRel (fun b a => A a b) B (fun b a => E a b) F) :=
  fun h' => h (hasBox_transL h')

/-- Row agreement bound for the right array, from step one applied with the sides exchanged. -/
theorem row_agree_le (hd : 6 ≤ d) (h1 : Fintype.card X1 = Fintype.card k ^ d)
    (h2 : Fintype.card X2 = Fintype.card k ^ d)
    (A : X1 → X2 → Fin d → k) (B : X3 → X4 → Fin d → k) (E : X1 → X2 → k) (F : X3 → X4 → k)
    (hbf : ¬ HasBox4 (pairedRel A B E F)) {s s' : X3} (hs : s ≠ s') :
    (univ.filter (fun t => B s t = B s' t)).card ≤ Fintype.card k := by
  have := diff_count_le hd h1 h2 B A F E (not_hasBox_swapLR hbf) hs 0
  convert this using 3
  simp only [sub_eq_zero]; exact eq_comm

/-- **Step two.**  For `d ≥ 6`, every column of the left array of a box-free system is injective.
This is the distribution (variance) argument of Section 2. -/
theorem col_inj (hd : 6 ≤ d) (h1 : Fintype.card X1 = Fintype.card k ^ d)
    (h2 : Fintype.card X2 = Fintype.card k ^ d) (h3 : Fintype.card X3 = Fintype.card k ^ d)
    (h4 : Fintype.card X4 = Fintype.card k ^ d)
    (A : X1 → X2 → Fin d → k) (B : X3 → X4 → Fin d → k) (E : X1 → X2 → k) (F : X3 → X4 → k)
    (hbf : ¬ HasBox4 (pairedRel A B E F)) (c0 : X2) : Function.Injective (fun r => A r c0) := by
  intro x1 x1' heq
  simp only at heq
  by_contra hx
  set q := Fintype.card k with hq
  set n := q ^ d with hn
  have hq2 : 2 ≤ q := two_le_card_k
  have hn0 : 0 < n := by positivity
  have h6 : q ^ 6 ≤ n := Nat.pow_le_pow_right (by omega) hd
  set δ : X2 → Fin d → k := fun c => A x1' c - A x1 c with hδ
  set ΔE : X2 → k := fun c => E x1 c0 - E x1 c - E x1' c0 + E x1' c with hΔE
  set mass : X2 → ℕ := fun c =>
    (univ.filter (fun e : X3 × X4 => δ c ⬝ᵥ B e.1 e.2 = -ΔE c)).card with hmass
  set Cols := univ.filter (fun c => δ c ≠ 0) with hCols
  -- at least n - q columns have nonzero difference
  have hCols_card : n - q ≤ Cols.card := by
    have hz := diff_count_le hd h3 h4 A B E F hbf hx 0
    have := Finset.card_filter_add_card_filter_not (s := (univ : Finset X2))
      (fun c => δ c = 0)
    rw [card_univ, h2] at this
    have e2 : (univ.filter (fun c => ¬ δ c = 0)) = Cols := rfl
    rw [e2] at this
    have e3 : (univ.filter (fun c => δ c = 0)) = univ.filter (fun c => A x1' c - A x1 c = 0) := rfl
    rw [e3] at this
    omega
  -- per-column bound
  have hper : ∀ c ∈ Cols, ∃ m : ℕ, m ^ 2 ≤ n * (m + n * (n - 1) * q) ∧ mass c ≤ q * m := by
    intro c hc
    simp only [hCols, mem_filter, mem_univ, true_and] at hc
    have hcc0 : c0 ≠ c := by
      intro h; apply hc; rw [← h]; simp [hδ, heq]
    set Ann := annF (A x1 c0) (A x1 c) (A x1' c0) (A x1' c) with hAnn
    have hK : n ≤ q ^ 2 * Ann.card := by
      refine (card_common_kernel_two (A x1 c - A x1 c0) (A x1' c - A x1 c0)).trans ?_
      refine Nat.mul_le_mul_left _ (Finset.card_le_card ?_)
      intro z hz
      simp only [mem_filter, mem_univ, true_and] at hz
      simp only [hAnn, mem_annF, annP]
      refine ⟨hz.1, ?_, hz.2⟩
      rw [heq, sub_self, zero_dotProduct]
    have hΔA : A x1 c0 - A x1 c - A x1' c0 + A x1' c = δ c := by
      simp only [hδ]; rw [heq]; abel
    set Y := univ.filter (fun y : Fin d → k =>
      (A x1 c0 - A x1 c - A x1' c0 + A x1' c) ⬝ᵥ y + ΔE c = 0) with hY
    have hYeq : Y = univ.filter (fun y : Fin d → k => δ c ⬝ᵥ y = -ΔE c) := by
      ext y; simp only [hY, mem_filter, mem_univ, true_and, hΔA]
      constructor <;> intro h <;> linear_combination h
    have hYcard : q * Y.card = n := by rw [hYeq]; exact card_fiber_mul (δ c) hc _
    have hYne : Y.Nonempty := by
      obtain ⟨y, hy⟩ := exists_dot_eq (δ c) hc (-ΔE c)
      exact ⟨y, by rw [hYeq]; simp [hy]⟩
    obtain ⟨y, hyY, hdense⟩ := exists_dense_coset B Ann (fun z hz => annF_neg hz) Y
      (fun y hy z hz => by
        simp only [hY, mem_filter, mem_univ, true_and] at hy ⊢
        exact annF_add_compat hz hy) hYne
    have hy : (A x1 c0 - A x1 c - A x1' c0 + A x1' c) ⬝ᵥ y + ΔE c = 0 := by
      simpa [hY] using hyY
    have hsq := mass_sq_le B (fun v => annP (A x1 c0) (A x1 c) (A x1' c0) (A x1' c) (v - y))
      q n h3 h4 (fun s s' hs => common_col_le A B E F hbf hx hcc0 y hy hs)
    refine ⟨_, hsq, ?_⟩
    have hm_eq : (univ.filter (fun e : X3 × X4 => B e.1 e.2 - y ∈ Ann)).card =
        (univ.filter (fun e : X3 × X4 =>
          annP (A x1 c0) (A x1 c) (A x1' c0) (A x1' c) (B e.1 e.2 - y))).card := by
      congr 1; ext e; simp [hAnn]
    have hmass_eq : (univ.filter (fun e : X3 × X4 => B e.1 e.2 ∈ Y)).card = mass c := by
      simp only [hmass]; congr 1; ext e; rw [hYeq]; simp
    rw [hm_eq, hmass_eq] at hdense
    set m := (univ.filter (fun e : X3 × X4 =>
          annP (A x1 c0) (A x1 c) (A x1' c0) (A x1' c) (B e.1 e.2 - y))).card
    have hpos : 0 < n * q := by positivity
    have : (n * q) * mass c ≤ (n * q) * (q * m) := by
      calc (n * q) * mass c ≤ (q ^ 2 * Ann.card) * q * mass c := by
            apply Nat.mul_le_mul_right; exact Nat.mul_le_mul_right _ hK
        _ = q ^ 3 * (mass c * Ann.card) := by ring
        _ ≤ q ^ 3 * (m * Y.card) := Nat.mul_le_mul_left _ hdense
        _ = q ^ 2 * m * (q * Y.card) := by ring
        _ = (n * q) * (q * m) := by rw [hYcard]; ring
    exact Nat.le_of_mul_le_mul_left this hpos
  have hlow : ∀ c ∈ Cols, ((1 - lam q) * (n:ℚ) ^ 2) ^ 2 ≤ ((q:ℚ) * mass c - (n:ℚ) ^ 2) ^ 2 := by
    intro c hc
    obtain ⟨m, hm, hmc⟩ := hper c hc
    exact per_col q n m (mass c) hq2 h6 hm hmc
  -- the variance identity
  set f : (Fin d → k) × k → ℚ := fun p => ((q:ℚ) *
    (univ.filter (fun e : X3 × X4 => p.1 ⬝ᵥ B e.1 e.2 = p.2)).card -
      (Fintype.card (X3 × X4) : ℚ)) ^ 2 with hf
  have hN : (Fintype.card (X3 × X4) : ℚ) = (n:ℚ) ^ 2 := by
    rw [Fintype.card_prod, h3, h4]; push_cast; ring
  have hvar := variance_identity (fun e : X3 × X4 => B e.1 e.2)
  have hsumprod : ∑ p : (Fin d → k) × k, f p = ∑ a : Fin d → k, ∑ t : k, f (a, t) :=
    Fintype.sum_prod_type f
  set T1 := Cols.image (fun c => (δ c, -ΔE c)) with hT1
  set T0 := (univ : Finset k).image (fun t => ((0 : Fin d → k), t)) with hT0
  have hdisj : Disjoint T1 T0 := by
    rw [Finset.disjoint_left]
    intro p hp1 hp0
    simp only [hT1, hT0, mem_image, mem_univ, true_and, hCols, mem_filter] at hp1 hp0
    obtain ⟨c, hc, rfl⟩ := hp1
    obtain ⟨t, ht⟩ := hp0
    exact hc (congrArg Prod.fst ht).symm
  have hsub : ∑ p ∈ T1 ∪ T0, f p ≤ ∑ p : (Fin d → k) × k, f p :=
    Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun p _ _ => sq_nonneg _)
  rw [Finset.sum_union hdisj] at hsub
  have hT1sum : ∑ p ∈ T1, f p = ∑ c ∈ Cols, ((q:ℚ) * mass c - (n:ℚ) ^ 2) ^ 2 := by
    rw [hT1, Finset.sum_image]
    · refine Finset.sum_congr rfl (fun c _ => ?_)
      simp only [hf, hmass, hN]
    · intro c hc c' hc' h
      simp only [Prod.mk.injEq] at h
      obtain ⟨hδc, hEc⟩ := h
      by_contra hne
      refine no_repeat hd h3 h4 A B E F hbf hx hne hδc ?_
      simp only [hΔE] at hEc
      linear_combination (-1 : k) * hEc
  have hT0sum : ∑ p ∈ T0, f p = (q:ℚ) * ((q:ℚ) - 1) * (n:ℚ) ^ 4 := by
    rw [hT0, Finset.sum_image (fun t _ t' _ h => by simpa using h)]
    have hval : ∀ t : k, f ((0 : Fin d → k), t) =
        if t = 0 then (((q:ℚ) - 1) * (n:ℚ) ^ 2) ^ 2 else ((n:ℚ) ^ 2) ^ 2 := by
      intro t
      simp only [hf, zero_dotProduct, hN]
      split_ifs with ht
      · subst ht
        rw [Finset.filter_true_of_mem (by simp), card_univ, Fintype.card_prod, h3, h4]
        push_cast; ring
      · rw [Finset.filter_false_of_mem (by intro e _; exact fun h => ht h.symm)]
        simp
    simp_rw [hval]
    rw [← Finset.add_sum_erase _ _ (mem_univ (0 : k))]
    have hrest : ∑ t ∈ (univ : Finset k).erase 0, (if t = 0 then (((q:ℚ) - 1) * (n:ℚ) ^ 2) ^ 2
        else ((n:ℚ) ^ 2) ^ 2) = ∑ t ∈ (univ : Finset k).erase 0, ((n:ℚ) ^ 2) ^ 2 :=
      Finset.sum_congr rfl (fun t ht => by simp [Finset.ne_of_mem_erase ht])
    rw [hrest, Finset.sum_const, Finset.card_erase_of_mem (mem_univ _), card_univ, ← hq,
      nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ q)]
    simp only [↓reduceIte]
    push_cast; ring
  -- collision bound
  have hcoll := collision_le B q n h3 h4 (fun s s' hs => row_agree_le hd h1 h2 A B E F hbf hs)
  have hcollQ : (∑ e : X3 × X4, ∑ e' : X3 × X4,
      (if B e.1 e.2 = B e'.1 e'.2 then 1 else 0 : ℚ)) ≤
      (n:ℚ) * ((n:ℚ) * n + n * (n - 1) * q) := by
    have h' : ((∑ e : X3 × X4, ∑ e' : X3 × X4, (if B e.1 e.2 = B e'.1 e'.2 then 1 else 0) : ℕ) : ℚ)
        ≤ ((n * (n * n + n * (n - 1) * q) : ℕ) : ℚ) := by exact_mod_cast hcoll
    push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at h'
    exact h'
  have hqd : (q:ℚ) ^ (d + 1) = (n:ℚ) * q := by rw [hn]; push_cast; ring
  have hq1 : (0:ℚ) ≤ (q:ℚ) - 1 := by
    have : (2:ℚ) ≤ q := by exact_mod_cast hq2
    linarith
  have htotal : ∑ c ∈ Cols, ((q:ℚ) * mass c - (n:ℚ) ^ 2) ^ 2 ≤
      (q:ℚ) ^ 2 * ((q:ℚ) - 1) * (n:ℚ) ^ 3 * ((n:ℚ) - 1) := by
    have e1 := hvar
    rw [hN] at e1
    have hS : ∑ a : Fin d → k, ∑ t : k, f (a, t) =
        (q:ℚ) ^ (d + 1) * ((q:ℚ) - 1) * ∑ e : X3 × X4, ∑ e' : X3 × X4,
          (if B e.1 e.2 = B e'.1 e'.2 then 1 else 0 : ℚ) := by
      simp only [hf, hN]; rw [← hq] at e1; exact e1
    rw [hsumprod, hS, hT1sum, hT0sum, hqd] at hsub
    have hmul : (n:ℚ) * q * ((q:ℚ) - 1) * ∑ e : X3 × X4, ∑ e' : X3 × X4,
          (if B e.1 e.2 = B e'.1 e'.2 then 1 else 0 : ℚ) ≤
        (n:ℚ) * q * ((q:ℚ) - 1) * ((n:ℚ) * ((n:ℚ) * n + n * (n - 1) * q)) := by
      apply mul_le_mul_of_nonneg_left hcollQ
      positivity
    nlinarith
  have hcardlow : (Cols.card : ℚ) * ((1 - lam q) * (n:ℚ) ^ 2) ^ 2 ≤
      ∑ c ∈ Cols, ((q:ℚ) * mass c - (n:ℚ) ^ 2) ^ 2 := by
    have := Finset.card_nsmul_le_sum Cols _ _ hlow
    rwa [nsmul_eq_mul] at this
  have hC : (n:ℚ) - q ≤ Cols.card := by
    have : ((n - q : ℕ) : ℚ) ≤ Cols.card := by exact_mod_cast hCols_card
    have hqn : q ≤ n := le_trans (Nat.le_self_pow (by norm_num) q) h6
    push_cast [Nat.cast_sub hqn] at this
    exact this
  exact final_contra q n Cols.card hq2 h6 hC (hcardlow.trans htotal)

/-- **Latin squares.**  For `d ≥ 6` both arrays of a box-free system are Latin squares. -/
theorem latin_squares (hd : 6 ≤ d) (h1 : Fintype.card X1 = Fintype.card k ^ d)
    (h2 : Fintype.card X2 = Fintype.card k ^ d) (h3 : Fintype.card X3 = Fintype.card k ^ d)
    (h4 : Fintype.card X4 = Fintype.card k ^ d)
    (A : X1 → X2 → Fin d → k) (B : X3 → X4 → Fin d → k) (E : X1 → X2 → k) (F : X3 → X4 → k)
    (hbf : ¬ HasBox4 (pairedRel A B E F)) :
    (∀ c, Function.Bijective (fun r => A r c)) ∧ (∀ r, Function.Bijective (A r)) ∧
    (∀ t, Function.Bijective (fun s => B s t)) ∧ (∀ s, Function.Bijective (B s)) := by
  have hV : Fintype.card (Fin d → k) = Fintype.card k ^ d := card_vec
  refine ⟨fun c => ?_, fun r => ?_, fun t => ?_, fun s => ?_⟩
  · rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨col_inj hd h1 h2 h3 h4 A B E F hbf c, by rw [h1, hV]⟩
  · rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨col_inj hd h2 h1 h3 h4 _ B _ F (not_hasBox_transL hbf) r, by rw [h2, hV]⟩
  · rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨col_inj hd h3 h4 h1 h2 B A F E (not_hasBox_swapLR hbf) t, by rw [h3, hV]⟩
  · rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨col_inj hd h4 h3 h1 h2 _ A _ E (not_hasBox_transL (not_hasBox_swapLR hbf)) s,
      by rw [h4, hV]⟩

/-- **Plane condition (14) and its rank-three analogue.**  For `d ≥ 6`, if the annihilator of the
coefficient differences of a left rectangle has at least `q^(d-j)` elements with `2j + 2 ≤ d`, then
`ΔA = 0` and `ΔE ≠ 0`.  (`j = 2` is (14); `j = 3`, `d ≥ 8` covers every rectangle.) -/
theorem plane_condition (hd : 6 ≤ d) (h1 : Fintype.card X1 = Fintype.card k ^ d)
    (h2 : Fintype.card X2 = Fintype.card k ^ d) (h3 : Fintype.card X3 = Fintype.card k ^ d)
    (h4 : Fintype.card X4 = Fintype.card k ^ d)
    (A : X1 → X2 → Fin d → k) (B : X3 → X4 → Fin d → k) (E : X1 → X2 → k) (F : X3 → X4 → k)
    (hbf : ¬ HasBox4 (pairedRel A B E F)) {x1 x1' : X1} {x2 x2' : X2} (hx1 : x1 ≠ x1')
    (hx2 : x2 ≠ x2') (j : ℕ) (hdj : 2 * j + 2 ≤ d)
    (hK : Fintype.card k ^ d ≤ Fintype.card k ^ j *
      (annF (A x1 x2) (A x1 x2') (A x1' x2) (A x1' x2')).card) :
    A x1 x2 - A x1 x2' - A x1' x2 + A x1' x2' = 0 ∧
      E x1 x2 - E x1 x2' - E x1' x2 + E x1' x2' ≠ 0 := by
  obtain ⟨-, -, -, hBrow⟩ := latin_squares hd h1 h2 h3 h4 A B E F hbf
  by_contra hcon
  obtain ⟨y, hy⟩ : ∃ y : Fin d → k, (A x1 x2 - A x1 x2' - A x1' x2 + A x1' x2') ⬝ᵥ y +
      (E x1 x2 - E x1 x2' - E x1' x2 + E x1' x2') = 0 := by
    by_cases hA0 : A x1 x2 - A x1 x2' - A x1' x2 + A x1' x2' = 0
    · have hE0 : E x1 x2 - E x1 x2' - E x1' x2 + E x1' x2' = 0 := by
        by_contra hE; exact hcon ⟨hA0, hE⟩
      exact ⟨0, by rw [hA0, hE0, zero_dotProduct, add_zero]⟩
    · obtain ⟨y, hy⟩ := exists_dot_eq _ hA0 (-(E x1 x2 - E x1 x2' - E x1' x2 + E x1' x2'))
      exact ⟨y, by rw [hy]; ring⟩
  set q := Fintype.card k
  set Ann := annF (A x1 x2) (A x1 x2') (A x1' x2) (A x1' x2') with hAnn
  have hsq := mass_sq_le B (fun v => annP (A x1 x2) (A x1 x2') (A x1' x2) (A x1' x2') (v - y))
    q (q ^ d) h3 h4 (fun s s' hs => common_col_le A B E F hbf hx1 hx2 y hy hs)
  have hm : (univ.filter (fun e : X3 × X4 =>
      annP (A x1 x2) (A x1 x2') (A x1' x2) (A x1' x2') (B e.1 e.2 - y))).card =
      q ^ d * Ann.card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    have hrow : ∀ s : X3, ∑ t : X4, (if annP (A x1 x2) (A x1 x2') (A x1' x2) (A x1' x2')
        (B s t - y) then 1 else 0) = Ann.card := by
      intro s
      rw [← Finset.card_filter]
      refine Finset.card_bij (fun t _ => B s t - y) ?_ ?_ ?_
      · intro t ht; simp only [mem_filter, mem_univ, true_and] at ht; simpa [hAnn] using ht
      · intro t _ t' _ h; exact (hBrow s).1 (by simpa using h)
      · intro z hz
        obtain ⟨t, ht⟩ := (hBrow s).2 (z + y)
        refine ⟨t, ?_, by rw [ht]; abel⟩
        simp only [mem_filter, mem_univ, true_and]
        rw [ht, add_sub_cancel_right]; simpa [hAnn] using hz
    rw [Finset.sum_congr rfl (fun s _ => hrow s), Finset.sum_const, card_univ, h3, smul_eq_mul]
  rw [hm] at hsq
  exact nlj q d j Ann.card two_le_card_k hdj hK hsq

end FourPart

/-! ## Part 5. Main four-part theorems -/

section MainFour

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k] {d : ℕ}
variable {X1 X2 X3 X4 : Type*} [Fintype X1] [Fintype X2] [Fintype X3] [Fintype X4]
  [DecidableEq X1] [DecidableEq X2] [DecidableEq X3] [DecidableEq X4]

theorem one_lt_card_pow (hd : 1 ≤ d) : 1 < Fintype.card k ^ d :=
  Nat.one_lt_pow (by omega) two_le_card_k

/-- **Four-part theorem, every characteristic, `d ≥ 8`.**  For every finite field `k`, every
`d ≥ 8`, label sets `X₁,…,X₄` of size `q^d`, and arbitrary maps `A, B` (into `k^d`, paired by the
dot product) and offsets `E, F`, the paired system (P) contains a box. -/
theorem paired_hasBox_of_eight_le (hd : 8 ≤ d) (h1 : Fintype.card X1 = Fintype.card k ^ d)
    (h2 : Fintype.card X2 = Fintype.card k ^ d) (h3 : Fintype.card X3 = Fintype.card k ^ d)
    (h4 : Fintype.card X4 = Fintype.card k ^ d)
    (A : X1 → X2 → Fin d → k) (B : X3 → X4 → Fin d → k) (E : X1 → X2 → k) (F : X3 → X4 → k) :
    HasBox4 (pairedRel A B E F) := by
  by_contra hbf
  obtain ⟨x1, x1', hx1⟩ := Fintype.exists_pair_of_one_lt_card
    (by rw [h1]; exact one_lt_card_pow (by omega) : 1 < Fintype.card X1)
  have hE : ∀ c c' : X2, c ≠ c' → E x1 c - E x1 c' - E x1' c + E x1' c' ≠ 0 := by
    intro c c' hc
    refine (plane_condition (by omega) h1 h2 h3 h4 A B E F hbf hx1 hc 3 (by omega) ?_).2
    exact card_common_kernel_three _ _ _
  have hinj : Function.Injective (fun c : X2 => E x1' c - E x1 c) := by
    intro c c' h
    by_contra hc
    apply hE c c' hc
    simp only at h
    linear_combination (-1 : k) * h
  have := Fintype.card_le_of_injective _ hinj
  rw [h2] at this
  have h2' : Fintype.card k ^ 1 < Fintype.card k ^ d :=
    Nat.pow_lt_pow_right (by have := two_le_card_k (k := k); omega) (by omega)
  rw [pow_one] at h2'
  omega

/-- **Four-part theorem, odd characteristic, `d ≥ 6`.**  For every finite field of odd order,
every `d ≥ 6` and arbitrary `A, B, E, F`, the paired system (P) contains a box.  The proof forces
both arrays to be Latin squares (Section 2), derives the plane condition (14), and then runs the
reflection/commutator argument. -/
theorem paired_hasBox_of_odd (hd : 6 ≤ d) (hodd : Odd (Fintype.card k))
    (h1 : Fintype.card X1 = Fintype.card k ^ d)
    (h2 : Fintype.card X2 = Fintype.card k ^ d) (h3 : Fintype.card X3 = Fintype.card k ^ d)
    (h4 : Fintype.card X4 = Fintype.card k ^ d)
    (A : X1 → X2 → Fin d → k) (B : X3 → X4 → Fin d → k) (E : X1 → X2 → k) (F : X3 → X4 → k) :
    HasBox4 (pairedRel A B E F) := by
  by_contra hbf
  obtain ⟨hcol, hrow, -, -⟩ := latin_squares hd h1 h2 h3 h4 A B E F hbf
  have hchar : ringChar k ≠ 2 := by
    intro h
    have := FiniteField.even_card_iff_char_two.mp h
    obtain ⟨r, hr⟩ := hodd
    omega
  have hprime : (ringChar k).Prime := CharP.char_is_prime k (ringChar k)
  have hp : Odd (ringChar k) := hprime.odd_of_ne_two hchar
  have hpW : ∀ w : Fin d → k, ringChar k • w = 0 := by
    intro w
    rw [← Nat.cast_smul_eq_nsmul k, ringChar.Nat.cast_ringChar, zero_smul]
  have : Nonempty X1 := by
    rw [← Fintype.card_pos_iff, h1]; exact Nat.pos_of_ne_zero (by positivity)
  have hrefl : ∀ r s c c', r ≠ s → c ≠ c' → A s c' = A r c → A r c' = 2 • A r c - A s c := by
    intro r s c c' hrs hcc heq
    have hK : Fintype.card k ^ d ≤ Fintype.card k ^ 2 *
        (annF (A r c) (A r c') (A s c) (A s c')).card := by
      refine (card_common_kernel_two (A r c' - A r c) (A s c - A r c)).trans ?_
      refine Nat.mul_le_mul_left _ (Finset.card_le_card ?_)
      intro z hz
      simp only [mem_filter, mem_univ, true_and] at hz
      simp only [mem_annF, annP]
      refine ⟨hz.1, hz.2, ?_⟩
      rw [heq, sub_self, zero_dotProduct]
    have hA := (plane_condition hd h1 h2 h3 h4 A B E F hbf hrs hcc 2 (by omega) hK).1
    rw [two_nsmul]
    rw [heq] at hA
    calc A r c' = A r c' + (A r c - A r c' - A s c + A r c) := by rw [hA, add_zero]
      _ = A r c + A r c - A s c := by abel
  have hm : ∀ r s, r ≠ s → ∀ w, (univ.filter (fun c => A r c - A s c = w)).card ≤
      Fintype.card k :=
    fun r s hrs w => diff_count_le hd h3 h4 A B E F hbf (Ne.symm hrs) w
  have hW : 1 < Fintype.card (Fin d → k) := by rw [card_vec]; exact one_lt_card_pow (by omega)
  have := reflection_card_le (ringChar k) hp hpW A hrow hcol hrefl _ hm hW
  rw [card_vec] at this
  have : Fintype.card k ^ d ≤ Fintype.card k ^ 2 := this
  have h' : Fintype.card k ^ 2 < Fintype.card k ^ d :=
    Nat.pow_lt_pow_right (by have := two_le_card_k (k := k); omega) (by omega)
  omega

end MainFour

/-! ## Part 6. The rank formulation -/

section Rank

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k] {d : ℕ}

/-- A matrix of rank at most `d` factors through `k^d`: `M p z = a p ⬝ᵥ b z`. -/
theorem exists_factor_of_rank_le {P Q : Type*} [Fintype P] [Fintype Q] [DecidableEq Q]
    (M : Matrix P Q k) (h : M.rank ≤ d) :
    ∃ (a : P → Fin d → k) (b : Q → Fin d → k), ∀ p z, M p z = a p ⬝ᵥ b z := by
  classical
  set S := LinearMap.range M.mulVecLin with hS
  set r := Module.finrank k S with hr
  have hrd : r ≤ d := h
  let bs := Module.finBasis k S
  have hcol : ∀ z, (fun p => M p z) ∈ S := by
    intro z
    refine ⟨Pi.single z 1, ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one]; rfl
  let c : Q → Fin r → k := fun z => bs.repr ⟨fun p => M p z, hcol z⟩
  have hexp : ∀ p z, M p z = ∑ i : Fin r, (bs i : P → k) p * c z i := by
    intro p z
    have := bs.sum_repr ⟨fun p => M p z, hcol z⟩
    have h2 := congrArg (fun v : S => (v : P → k) p) this
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at h2
    rw [← h2]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [c]; ring
  refine ⟨fun p i => if hi : i.val < r then (bs ⟨i.val, hi⟩ : P → k) p else 0,
    fun z i => if hi : i.val < r then c z ⟨i.val, hi⟩ else 0, fun p z => ?_⟩
  rw [hexp, dotProduct]
  symm
  rw [← Finset.sum_subset (subset_univ ((univ : Finset (Fin r)).map (Fin.castLEEmb hrd)))]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp [Fin.castLEEmb_apply, i.isLt]
  · intro i _ hi
    have : ¬ i.val < r := by
      intro hlt
      apply hi
      simp only [mem_map, mem_univ, true_and]
      exact ⟨⟨i.val, hlt⟩, by ext; simp⟩
    simp [this]

variable {X1 X2 X3 X4 : Type*} [Fintype X1] [Fintype X2] [Fintype X3] [Fintype X4]
  [DecidableEq X1] [DecidableEq X2] [DecidableEq X3] [DecidableEq X4]

/-- The table construction `M + w₁ + w₂ + w₃ + w₄ = 0` for an arbitrary table
`M : X₁ × X₂ × X₃ × X₄ → k`. -/
def tableRel {Y1 Y2 Y3 Y4 : Type*} (T : Y1 → Y2 → Y3 → Y4 → k) :
    Y1 × k → Y2 × k → Y3 × k → Y4 × k → Prop :=
  fun v1 v2 v3 v4 => T v1.1 v2.1 v3.1 v4.1 + v1.2 + v2.2 + v3.2 + v4.2 = 0

/-- The table centered across the split `{1,2} | {3,4}` at base points `p₀, z₀`. -/
def centered12 {Y1 Y2 Y3 Y4 : Type*} (T : Y1 → Y2 → Y3 → Y4 → k) (p0 : Y1 × Y2) (z0 : Y3 × Y4) :
    Matrix (Y1 × Y2) (Y3 × Y4) k :=
  fun p z => T p.1 p.2 z.1 z.2 - T p.1 p.2 z0.1 z0.2 - T p0.1 p0.2 z.1 z.2 +
    T p0.1 p0.2 z0.1 z0.2

/-- The table centered across the split `{1,3} | {2,4}`. -/
def centered13 (T : X1 → X2 → X3 → X4 → k) (p0 : X1 × X3) (z0 : X2 × X4) :
    Matrix (X1 × X3) (X2 × X4) k :=
  centered12 (fun a c b e => T a b c e) p0 z0

/-- The table centered across the split `{1,4} | {2,3}`. -/
def centered14 (T : X1 → X2 → X3 → X4 → k) (p0 : X1 × X4) (z0 : X2 × X3) :
    Matrix (X1 × X4) (X2 × X3) k :=
  centered12 (fun a e b c => T a b c e) p0 z0

/-- **Rank reduction.**  If every paired system (P) of dimension `d` on these label sets has a
box, then every box-free table has centered rank at least `d + 1` across `{1,2} | {3,4}`. -/
theorem rank_ge_of_paired {Y1 Y2 Y3 Y4 : Type*} [Fintype Y1] [Fintype Y2] [Fintype Y3]
    [Fintype Y4] [DecidableEq Y3] [DecidableEq Y4]
    (hthm : ∀ (A : Y1 → Y2 → Fin d → k) (B : Y3 → Y4 → Fin d → k) (E : Y1 → Y2 → k)
      (F : Y3 → Y4 → k), HasBox4 (pairedRel A B E F))
    (T : Y1 → Y2 → Y3 → Y4 → k) (hbf : ¬ HasBox4 (tableRel T)) (p0 : Y1 × Y2) (z0 : Y3 × Y4) :
    d + 1 ≤ (centered12 T p0 z0).rank := by
  by_contra hlt
  obtain ⟨a, b, hab⟩ := exists_factor_of_rank_le (centered12 T p0 z0) (d := d) (by omega)
  apply hbf
  refine (hthm (fun x1 x2 => a (x1, x2)) (fun x3 x4 => b (x3, x4))
    (fun x1 x2 => T x1 x2 z0.1 z0.2) (fun x3 x4 => T p0.1 p0.2 x3 x4 - T p0.1 p0.2 z0.1 z0.2)).mono ?_
  intro v1 v2 v3 v4 hr
  simp only [pairedRel] at hr
  simp only [tableRel]
  have := hab (v1.1, v2.1) (v3.1, v4.1)
  simp only [centered12] at this
  linear_combination hr + this

theorem not_hasBox_table13 {T : X1 → X2 → X3 → X4 → k} (hbf : ¬ HasBox4 (tableRel T)) :
    ¬ HasBox4 (tableRel (fun a c b e => T a b c e)) := by
  intro h
  apply hbf
  refine h.swap23.mono ?_
  intro v1 v2 v3 v4 hr
  simp only [tableRel] at hr ⊢
  linear_combination hr

theorem not_hasBox_table14 {T : X1 → X2 → X3 → X4 → k} (hbf : ¬ HasBox4 (tableRel T)) :
    ¬ HasBox4 (tableRel (fun a e b c => T a b c e)) := by
  intro h
  apply hbf
  refine h.swap23.swap34.mono ?_
  intro v1 v2 v3 v4 hr
  simp only [tableRel] at hr ⊢
  linear_combination hr

/-- **Rank reduction in all three splits.**  For any `d` and any label sets: if the paired
system (P) of dimension `d` has a box for every choice of arrays and offsets in each of the three
pairings `{1,2}|{3,4}`, `{1,3}|{2,4}`, `{1,4}|{2,3}` of these label sets, then every box-free table
has centered rank at least `d + 1` across all three splits, for all base points. -/
theorem rank_ge_all_splits_of_paired
    (h12 : ∀ (A : X1 → X2 → Fin d → k) (B : X3 → X4 → Fin d → k) (E : X1 → X2 → k)
      (F : X3 → X4 → k), HasBox4 (pairedRel A B E F))
    (h13 : ∀ (A : X1 → X3 → Fin d → k) (B : X2 → X4 → Fin d → k) (E : X1 → X3 → k)
      (F : X2 → X4 → k), HasBox4 (pairedRel A B E F))
    (h14 : ∀ (A : X1 → X4 → Fin d → k) (B : X2 → X3 → Fin d → k) (E : X1 → X4 → k)
      (F : X2 → X3 → k), HasBox4 (pairedRel A B E F))
    (T : X1 → X2 → X3 → X4 → k) (hbf : ¬ HasBox4 (tableRel T)) :
    (∀ p0 z0, d + 1 ≤ (centered12 T p0 z0).rank) ∧
    (∀ p0 z0, d + 1 ≤ (centered13 T p0 z0).rank) ∧
    (∀ p0 z0, d + 1 ≤ (centered14 T p0 z0).rank) :=
  ⟨fun p0 z0 => rank_ge_of_paired h12 T hbf p0 z0,
   fun p0 z0 => rank_ge_of_paired h13 _ (not_hasBox_table13 hbf) p0 z0,
   fun p0 z0 => rank_ge_of_paired h14 _ (not_hasBox_table14 hbf) p0 z0⟩

/-- **Rank obstruction, `d ≥ 8`, every finite field.**  Every box-free table
`M + w₁ + w₂ + w₃ + w₄ = 0` on label sets of size `q^d` has rank at least `d + 1` after centering
across each of the three splits into two pairs. -/
theorem table_rank_ge_of_eight_le (hd : 8 ≤ d) (h1 : Fintype.card X1 = Fintype.card k ^ d)
    (h2 : Fintype.card X2 = Fintype.card k ^ d) (h3 : Fintype.card X3 = Fintype.card k ^ d)
    (h4 : Fintype.card X4 = Fintype.card k ^ d)
    (T : X1 → X2 → X3 → X4 → k) (hbf : ¬ HasBox4 (tableRel T)) :
    (∀ p0 z0, d + 1 ≤ (centered12 T p0 z0).rank) ∧
    (∀ p0 z0, d + 1 ≤ (centered13 T p0 z0).rank) ∧
    (∀ p0 z0, d + 1 ≤ (centered14 T p0 z0).rank) :=
  rank_ge_all_splits_of_paired (paired_hasBox_of_eight_le hd h1 h2 h3 h4)
    (paired_hasBox_of_eight_le hd h1 h3 h2 h4) (paired_hasBox_of_eight_le hd h1 h4 h2 h3) T hbf

/-- **Rank obstruction, `d ≥ 6`, finite fields of odd order.** -/
theorem table_rank_ge_of_odd (hd : 6 ≤ d) (hodd : Odd (Fintype.card k))
    (h1 : Fintype.card X1 = Fintype.card k ^ d)
    (h2 : Fintype.card X2 = Fintype.card k ^ d) (h3 : Fintype.card X3 = Fintype.card k ^ d)
    (h4 : Fintype.card X4 = Fintype.card k ^ d)
    (T : X1 → X2 → X3 → X4 → k) (hbf : ¬ HasBox4 (tableRel T)) :
    (∀ p0 z0, d + 1 ≤ (centered12 T p0 z0).rank) ∧
    (∀ p0 z0, d + 1 ≤ (centered13 T p0 z0).rank) ∧
    (∀ p0 z0, d + 1 ≤ (centered14 T p0 z0).rank) :=
  rank_ge_all_splits_of_paired (paired_hasBox_of_odd hd hodd h1 h2 h3 h4)
    (paired_hasBox_of_odd hd hodd h1 h3 h2 h4) (paired_hasBox_of_odd hd hodd h1 h4 h2 h3) T hbf

end Rank

/-! ## Part 7. The three-part affine construction (1): odd characteristic is impossible -/

section ThreePart

/-- A box in a three-partite relation. -/
def HasBox3 {P1 P2 P3 : Type*} (rel : P1 → P2 → P3 → Prop) : Prop :=
  ∃ (a a' : P1) (b b' : P2) (c c' : P3), a ≠ a' ∧ b ≠ b' ∧ c ≠ c' ∧
    ∀ x ∈ ({a, a'} : Set P1), ∀ y ∈ ({b, b'} : Set P2), ∀ z ∈ ({c, c'} : Set P3), rel x y z

theorem HasBox3.swap23 {P1 P2 P3 : Type*} {rel : P1 → P2 → P3 → Prop}
    (h : HasBox3 rel) : HasBox3 (fun x z y => rel x y z) := by
  obtain ⟨a, a', b, b', c, c', h1, h2, h3, h⟩ := h
  exact ⟨a, a', c, c', b, b', h1, h3, h2, fun x hx z hz y hy => h x hx y hy z hz⟩

theorem HasBox3.mono {P1 P2 P3 : Type*} {rel rel' : P1 → P2 → P3 → Prop}
    (h : HasBox3 rel) (hr : ∀ x y z, rel x y z → rel' x y z) : HasBox3 rel' := by
  obtain ⟨a, a', b, b', c, c', h1, h2, h3, h⟩ := h
  exact ⟨a, a', b, b', c, c', h1, h2, h3, fun x hx y hy z hz => hr _ _ _ (h x hx y hy z hz)⟩

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k] {d : ℕ}
variable {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]

/-- The construction (1): parts `V × k`, `R × k`, `C × k` with `V = k^d`, and a triple
`((w,ω),(r,η),(c,ζ))` is an edge iff `A(r,c)(w) + ω = E(r,c) + η + ζ`, where
`A : R × C → V^*` is an arbitrary map into the linear functionals and `E` is arbitrary. -/
def threeRel (A : R → C → Module.Dual k (Fin d → k)) (E : R → C → k) :
    (Fin d → k) × k → R × k → C × k → Prop :=
  fun v1 v2 v3 => A v2.1 v3.1 v1.1 + v1.2 = E v2.1 v3.1 + v2.2 + v3.2

/-- The same construction with functionals written as vectors via the dot product. -/
def threeRelDot (A : R → C → Fin d → k) (E : R → C → k) :
    (Fin d → k) × k → R × k → C × k → Prop :=
  fun v1 v2 v3 => A v2.1 v3.1 ⬝ᵥ v1.1 + v1.2 = E v2.1 v3.1 + v2.2 + v3.2

/-- A box of a three-partite relation whose second and third parts are `R × k` and `C × k`,
lying over the prescribed rows `r, s` and columns `c, c'` (the labels of its two second-part and
two third-part vertices). -/
def HasBox3Over {P1 R' C' : Type*} (rel : P1 → R' × k → C' × k → Prop) (r s : R') (c c' : C') :
    Prop :=
  ∃ (a a' : P1) (η η' ζ ζ' : k), a ≠ a' ∧
    ∀ x ∈ ({a, a'} : Set P1), ∀ y ∈ ({(r, η), (s, η')} : Set (R' × k)),
      ∀ z ∈ ({(c, ζ), (c', ζ')} : Set (C' × k)), rel x y z

theorem hasBox3_of_over {P1 R' C' : Type*} {rel : P1 → R' × k → C' × k → Prop} {r s : R'}
    {c c' : C'} (hrs : r ≠ s) (hcc : c ≠ c') (h : HasBox3Over rel r s c c') : HasBox3 rel := by
  obtain ⟨a, a', η, η', ζ, ζ', ha, h⟩ := h
  exact ⟨a, a', (r, η), (s, η'), (c, ζ), (c', ζ'), ha, fun e => hrs (congrArg Prod.fst e),
    fun e => hcc (congrArg Prod.fst e), h⟩

/-- **Rectangle test, constructive direction, over a prescribed rectangle.** -/
theorem box3over_of_rect (A : R → C → Fin d → k) (E : R → C → k) {r s : R} {c c' : C}
    (w h : Fin d → k) (hh : h ≠ 0)
    (hann : annP (A r c) (A r c') (A s c) (A s c') h)
    (hw : (A r c - A r c' - A s c + A s c') ⬝ᵥ w = E r c - E r c' - E s c + E s c') :
    HasBox3Over (threeRelDot A E) r s c c' := by
  obtain ⟨ha1, ha2, ha3⟩ := hann
  set σ : R → C → k := fun x y => A x y ⬝ᵥ w - E x y with hσ
  refine ⟨(w, 0), (w + h, -(A r c ⬝ᵥ h)), σ r c, σ s c, 0, σ r c' - σ r c, ?_, ?_⟩
  · intro he
    have := congrArg Prod.fst he
    simp only at this
    exact hh (by simpa using this.symm)
  simp only [add_dotProduct, sub_dotProduct] at hw ha1 ha2 ha3
  intro v1 hv1 v2 hv2 v3 hv3
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv1 hv2 hv3
  simp only [threeRelDot]
  rcases hv1 with rfl | rfl <;> rcases hv2 with rfl | rfl <;> rcases hv3 with rfl | rfl <;>
    simp only [hσ, dotProduct_add] <;>
    first
    | ring1
    | linear_combination hw | linear_combination (-1 : k) * hw
    | linear_combination ha1 | linear_combination (-1 : k) * ha1
    | linear_combination ha2 | linear_combination (-1 : k) * ha2
    | linear_combination ha3 + hw

/-- **Rectangle test, constructive direction.**  If some nonzero `h` annihilates all coefficient
differences of a rectangle and `(ΔA)(w) = ΔE` is solvable, the rectangle carries a box. -/
theorem box3_of_rect (A : R → C → Fin d → k) (E : R → C → k) {r s : R} {c c' : C}
    (hrs : r ≠ s) (hcc : c ≠ c') (w h : Fin d → k) (hh : h ≠ 0)
    (hann : annP (A r c) (A r c') (A s c) (A s c') h)
    (hw : (A r c - A r c' - A s c + A s c') ⬝ᵥ w = E r c - E r c' - E s c + E s c') :
    HasBox3 (threeRelDot A E) :=
  hasBox3_of_over hrs hcc (box3over_of_rect A E w h hh hann hw)

/-- **Rectangle test** (README).  The construction (1) contains a box if and only if there are
distinct rows `r, s`, distinct columns `c, c'`, a nonzero vector annihilating the coefficient
differences of that rectangle (i.e. `dim L < d`), and a solution `w` of `(ΔA)(w) = ΔE`. -/
theorem rect_test (A : R → C → Fin d → k) (E : R → C → k) :
    HasBox3 (threeRelDot A E) ↔ ∃ (r s : R) (c c' : C), r ≠ s ∧ c ≠ c' ∧
      (∃ h : Fin d → k, h ≠ 0 ∧ annP (A r c) (A r c') (A s c) (A s c') h) ∧
      ∃ w : Fin d → k, (A r c - A r c' - A s c + A s c') ⬝ᵥ w = E r c - E r c' - E s c + E s c' := by
  constructor
  · rintro ⟨⟨w, ω⟩, ⟨w', ω'⟩, ⟨r, η⟩, ⟨s, η'⟩, ⟨c, ζ⟩, ⟨c', ζ'⟩, h1, h2, h3, hall⟩
    have e : ∀ x ∈ ({(w, ω), (w', ω')} : Set ((Fin d → k) × k)), ∀ y ∈ ({(r, η), (s, η')} : Set (R × k)),
        ∀ z ∈ ({(c, ζ), (c', ζ')} : Set (C × k)), threeRelDot A E x y z := hall
    have m1 : (w, ω) ∈ ({(w, ω), (w', ω')} : Set ((Fin d → k) × k)) := by simp
    have m1' : (w', ω') ∈ ({(w, ω), (w', ω')} : Set ((Fin d → k) × k)) := by simp
    have m2 : (r, η) ∈ ({(r, η), (s, η')} : Set (R × k)) := by simp
    have m2' : (s, η') ∈ ({(r, η), (s, η')} : Set (R × k)) := by simp
    have m3 : (c, ζ) ∈ ({(c, ζ), (c', ζ')} : Set (C × k)) := by simp
    have m3' : (c', ζ') ∈ ({(c, ζ), (c', ζ')} : Set (C × k)) := by simp
    have e00 := e _ m1 _ m2 _ m3
    have e01 := e _ m1 _ m2 _ m3'
    have e10 := e _ m1 _ m2' _ m3
    have e11 := e _ m1 _ m2' _ m3'
    have f00 := e _ m1' _ m2 _ m3
    have f01 := e _ m1' _ m2 _ m3'
    have f10 := e _ m1' _ m2' _ m3
    have f11 := e _ m1' _ m2' _ m3'
    simp only [threeRelDot] at e00 e01 e10 e11 f00 f01 f10 f11
    have hrs : r ≠ s := by
      intro hrs; subst hrs
      apply h2; congr 1; linear_combination e10 - e00
    have hcc : c ≠ c' := by
      intro hcc; subst hcc
      apply h3; congr 1; linear_combination e01 - e00
    have hww : w ≠ w' := by
      intro hww; subst hww
      apply h1; congr 1; linear_combination e00 - f00
    refine ⟨r, s, c, c', hrs, hcc, ⟨w' - w, sub_ne_zero.mpr (Ne.symm hww), ?_, ?_, ?_⟩, w, ?_⟩
    · simp only [sub_dotProduct, dotProduct_sub]; linear_combination f01 - e01 - f00 + e00
    · simp only [sub_dotProduct, dotProduct_sub]; linear_combination f10 - e10 - f00 + e00
    · simp only [sub_dotProduct, dotProduct_sub]; linear_combination f11 - e11 - f00 + e00
    · simp only [add_dotProduct, sub_dotProduct]; linear_combination e00 - e01 - e10 + e11
  · rintro ⟨r, s, c, c', hrs, hcc, ⟨h, hh, hann⟩, w, hw⟩
    exact box3_of_rect A E hrs hcc w h hh hann hw

/-- **Rectangle test, per rectangle** (README, verbatim form).  For distinct rows `r, s` and
distinct columns `c, c'`, there is a box over these rows and columns if and only if some nonzero
vector annihilates the differences `A_{ij} - A_{00}` (that is, `dim L < d`) and equation (2),
`(ΔA)(w) = ΔE`, has a solution. -/
theorem rect_test_at (A : R → C → Fin d → k) (E : R → C → k) {r s : R} {c c' : C} :
    HasBox3Over (threeRelDot A E) r s c c' ↔
      (∃ h : Fin d → k, h ≠ 0 ∧ annP (A r c) (A r c') (A s c) (A s c') h) ∧
      ∃ w : Fin d → k, (A r c - A r c' - A s c + A s c') ⬝ᵥ w = E r c - E r c' - E s c + E s c' := by
  constructor
  · rintro ⟨⟨w, ω⟩, ⟨w', ω'⟩, η, η', ζ, ζ', h1, hall⟩
    have m1 : (w, ω) ∈ ({(w, ω), (w', ω')} : Set ((Fin d → k) × k)) := by simp
    have m1' : (w', ω') ∈ ({(w, ω), (w', ω')} : Set ((Fin d → k) × k)) := by simp
    have m2 : (r, η) ∈ ({(r, η), (s, η')} : Set (R × k)) := by simp
    have m2' : (s, η') ∈ ({(r, η), (s, η')} : Set (R × k)) := by simp
    have m3 : (c, ζ) ∈ ({(c, ζ), (c', ζ')} : Set (C × k)) := by simp
    have m3' : (c', ζ') ∈ ({(c, ζ), (c', ζ')} : Set (C × k)) := by simp
    have e00 := hall _ m1 _ m2 _ m3
    have e01 := hall _ m1 _ m2 _ m3'
    have e10 := hall _ m1 _ m2' _ m3
    have e11 := hall _ m1 _ m2' _ m3'
    have f00 := hall _ m1' _ m2 _ m3
    have f01 := hall _ m1' _ m2 _ m3'
    have f10 := hall _ m1' _ m2' _ m3
    have f11 := hall _ m1' _ m2' _ m3'
    simp only [threeRelDot] at e00 e01 e10 e11 f00 f01 f10 f11
    have hww : w ≠ w' := by
      intro hww; subst hww
      apply h1; congr 1; linear_combination e00 - f00
    refine ⟨⟨w' - w, sub_ne_zero.mpr (Ne.symm hww), ?_, ?_, ?_⟩, w, ?_⟩
    · simp only [sub_dotProduct, dotProduct_sub]; linear_combination f01 - e01 - f00 + e00
    · simp only [sub_dotProduct, dotProduct_sub]; linear_combination f10 - e10 - f00 + e00
    · simp only [sub_dotProduct, dotProduct_sub]; linear_combination f11 - e11 - f00 + e00
    · simp only [add_dotProduct, sub_dotProduct]; linear_combination e00 - e01 - e10 + e11
  · rintro ⟨⟨h, hh, hann⟩, w, hw⟩
    exact box3over_of_rect A E w h hh hann hw

/-- The vector representing a linear functional on `k^d` under the dot product. -/
def dualVec (φ : Module.Dual k (Fin d → k)) : Fin d → k :=
  fun i => φ (fun j => if i = j then 1 else 0)

theorem dual_apply_eq (φ : Module.Dual k (Fin d → k)) (w : Fin d → k) :
    φ w = dualVec φ ⬝ᵥ w := by
  rw [LinearMap.pi_apply_eq_sum_univ, dotProduct]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [dualVec, smul_eq_mul]; ring

theorem threeRel_eq_dot (A : R → C → Module.Dual k (Fin d → k)) (E : R → C → k) :
    threeRel A E = threeRelDot (fun r c => dualVec (A r c)) E := by
  funext v1 v2 v3
  simp only [threeRel, threeRelDot, dual_apply_eq]

/-- **Rectangle test for genuine linear functionals, per rectangle.**  The construction (1) with
`A : R × C → V^*` has a box over rows `r, s` and columns `c, c'` if and only if some nonzero `h ∈ V`
is annihilated by the three differences `A_{ij} - A_{00}` (that is, `dim L < d`) and
`(ΔA)(w) = ΔE` has a solution `w ∈ V`. -/
theorem rect_test_at_dual (A : R → C → Module.Dual k (Fin d → k)) (E : R → C → k)
    {r s : R} {c c' : C} :
    HasBox3Over (threeRel A E) r s c c' ↔
      (∃ h : Fin d → k, h ≠ 0 ∧ (A r c' - A r c) h = 0 ∧ (A s c - A r c) h = 0 ∧
        (A s c' - A r c) h = 0) ∧
      ∃ w : Fin d → k, (A r c - A r c' - A s c + A s c') w = E r c - E r c' - E s c + E s c' := by
  rw [threeRel_eq_dot, rect_test_at]
  simp only [annP, LinearMap.sub_apply, LinearMap.add_apply, dual_apply_eq, sub_dotProduct,
    add_dotProduct]

/-- **Rectangle test for genuine linear functionals** (existential form): construction (1) has a
box if and only if some rectangle with distinct rows and distinct columns passes the test. -/
theorem rect_test_dual (A : R → C → Module.Dual k (Fin d → k)) (E : R → C → k) :
    HasBox3 (threeRel A E) ↔ ∃ (r s : R) (c c' : C), r ≠ s ∧ c ≠ c' ∧
      (∃ h : Fin d → k, h ≠ 0 ∧ (A r c' - A r c) h = 0 ∧ (A s c - A r c) h = 0 ∧
        (A s c' - A r c) h = 0) ∧
      ∃ w : Fin d → k, (A r c - A r c' - A s c + A s c') w = E r c - E r c' - E s c + E s c' := by
  rw [threeRel_eq_dot, rect_test]
  simp only [annP, LinearMap.sub_apply, LinearMap.add_apply, dual_apply_eq, sub_dotProduct,
    add_dotProduct]

/-- **Plane condition (3).**  In a box-free construction (1) with `d ≥ 3`, whenever the
coefficient differences of a rectangle are annihilated by the common kernel of two functionals
(e.g. the four coefficients span at most an affine plane), `ΔA = 0` and `ΔE ≠ 0`. -/
theorem plane3 (hd : 3 ≤ d) (A : R → C → Fin d → k) (E : R → C → k)
    (hbf : ¬ HasBox3 (threeRelDot A E)) {r s : R} {c c' : C} (hrs : r ≠ s) (hcc : c ≠ c')
    (u1 u2 : Fin d → k)
    (hu : ∀ z, u1 ⬝ᵥ z = 0 → u2 ⬝ᵥ z = 0 → annP (A r c) (A r c') (A s c) (A s c') z) :
    A r c - A r c' - A s c + A s c' = 0 ∧ E r c - E r c' - E s c + E s c' ≠ 0 := by
  set K := univ.filter (fun z : Fin d → k => u1 ⬝ᵥ z = 0 ∧ u2 ⬝ᵥ z = 0) with hK
  have hKc := card_common_kernel_two (k := k) (d := d) u1 u2
  have hK1 : 1 < K.card := by
    by_contra hle
    push Not at hle
    have : Fintype.card k ^ d ≤ Fintype.card k ^ 2 := by
      calc Fintype.card k ^ d ≤ Fintype.card k ^ 2 * K.card := hKc
        _ ≤ Fintype.card k ^ 2 * 1 := Nat.mul_le_mul_left _ hle
        _ = _ := mul_one _
    have h' : Fintype.card k ^ 2 < Fintype.card k ^ d :=
      Nat.pow_lt_pow_right (by have := two_le_card_k (k := k); omega) (by omega)
    omega
  obtain ⟨h, hhK, hh0⟩ := Finset.exists_mem_ne hK1 0
  simp only [hK, mem_filter, mem_univ, true_and] at hhK
  have hann := hu h hhK.1 hhK.2
  by_contra hcon
  apply hbf
  by_cases hA0 : A r c - A r c' - A s c + A s c' = 0
  · have hE0 : E r c - E r c' - E s c + E s c' = 0 := by
      by_contra hE; exact hcon ⟨hA0, hE⟩
    exact box3_of_rect A E hrs hcc 0 h hh0 hann (by rw [hA0, hE0, zero_dotProduct])
  · obtain ⟨w, hw⟩ := exists_dot_eq _ hA0 (E r c - E r c' - E s c + E s c')
    exact box3_of_rect A E hrs hcc w h hh0 hann hw

theorem diff3_count_le (hd : 3 ≤ d) (A : R → C → Fin d → k) (E : R → C → k)
    (hbf : ¬ HasBox3 (threeRelDot A E)) {r s : R} (hrs : r ≠ s) (w : Fin d → k) :
    (univ.filter (fun c => A r c - A s c = w)).card ≤ Fintype.card k := by
  rw [← Finset.card_univ (α := k)]
  refine Finset.card_le_card_of_injOn (fun c => E r c - E s c) (by simp) ?_
  intro c hc c' hc' heq
  by_contra hne
  simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hc hc'
  simp only at heq
  have := (plane3 hd A E hbf hrs hne (A r c' - A r c) (A s c - A r c) (by
    intro z h1 h2
    refine ⟨h1, h2, ?_⟩
    have e : A s c' - A r c = (A r c' - A r c) + (A s c - A r c) := by
      have : A s c' = A r c' - w := by rw [← hc']; abel
      rw [this, ← hc]; abel
    rw [e, add_dotProduct, h1, h2, add_zero])).2
  apply this
  linear_combination heq

theorem col_inj3 (hd : 3 ≤ d) (hC : Fintype.card C = Fintype.card k ^ d)
    (A : R → C → Fin d → k) (E : R → C → k)
    (hbf : ¬ HasBox3 (threeRelDot A E)) (c : C) : Function.Injective (fun r => A r c) := by
  intro r s heq
  simp only at heq
  by_contra hrs
  have hall : (univ.filter (fun c' => A r c' - A s c' = 0)) = univ := by
    ext c'
    simp only [mem_filter, mem_univ, true_and, iff_true]
    by_cases hcc : c = c'
    · rw [← hcc, heq, sub_self]
    have := (plane3 hd A E hbf hrs hcc (A r c' - A r c) (A s c' - A r c) (by
      intro z h1 h2
      refine ⟨h1, ?_, h2⟩
      rw [heq, sub_self, zero_dotProduct])).1
    rw [heq] at this
    calc A r c' - A s c' = A r c' - A s c' + (A s c - A r c' - A s c + A s c') := by
          rw [this, add_zero]
      _ = 0 := by abel
  have := diff3_count_le hd A E hbf hrs 0
  rw [hall, card_univ, hC] at this
  have h' : Fintype.card k ^ 1 < Fintype.card k ^ d :=
    Nat.pow_lt_pow_right (by have := two_le_card_k (k := k); omega) (by omega)
  rw [pow_one] at h'
  omega

theorem not_hasBox3_trans {A : R → C → Fin d → k} {E : R → C → k}
    (hbf : ¬ HasBox3 (threeRelDot A E)) :
    ¬ HasBox3 (threeRelDot (fun c r => A r c) (fun c r => E r c)) := by
  intro h
  apply hbf
  refine h.swap23.mono ?_
  intro x y z hr
  simp only [threeRelDot] at hr ⊢
  linear_combination hr

/-- **Three-part theorem, odd characteristic (dot-product form).** -/
theorem threePart_hasBox_of_odd_dot (hd : 3 ≤ d) (hodd : Odd (Fintype.card k))
    (hR : Fintype.card R = Fintype.card k ^ d) (hC : Fintype.card C = Fintype.card k ^ d)
    (A : R → C → Fin d → k) (E : R → C → k) : HasBox3 (threeRelDot A E) := by
  by_contra hbf
  have hV : Fintype.card (Fin d → k) = Fintype.card k ^ d := card_vec
  have hcol : ∀ c, Function.Bijective (fun r => A r c) := by
    intro c
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨col_inj3 hd hC A E hbf c, by rw [hR, hV]⟩
  have hrow : ∀ r, Function.Bijective (A r) := by
    intro r
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨col_inj3 hd hR _ _ (not_hasBox3_trans hbf) r, by rw [hC, hV]⟩
  have hchar : ringChar k ≠ 2 := by
    intro h
    have := FiniteField.even_card_iff_char_two.mp h
    obtain ⟨r, hr⟩ := hodd
    omega
  have hp : Odd (ringChar k) := (CharP.char_is_prime k (ringChar k)).odd_of_ne_two hchar
  have hpW : ∀ w : Fin d → k, ringChar k • w = 0 := by
    intro w
    rw [← Nat.cast_smul_eq_nsmul k, ringChar.Nat.cast_ringChar, zero_smul]
  have : Nonempty R := by
    rw [← Fintype.card_pos_iff, hR]; exact Nat.pos_of_ne_zero (by positivity)
  have hrefl : ∀ r s c c', r ≠ s → c ≠ c' → A s c' = A r c → A r c' = 2 • A r c - A s c := by
    intro r s c c' hrs hcc heq
    have hA := (plane3 hd A E hbf hrs hcc (A r c' - A r c) (A s c - A r c) (by
      intro z h1 h2
      refine ⟨h1, h2, ?_⟩
      rw [heq, sub_self, zero_dotProduct])).1
    rw [two_nsmul]
    rw [heq] at hA
    calc A r c' = A r c' + (A r c - A r c' - A s c + A r c) := by rw [hA, add_zero]
      _ = A r c + A r c - A s c := by abel
  have hW : 1 < Fintype.card (Fin d → k) := by
    rw [hV]; exact Nat.one_lt_pow (by omega) two_le_card_k
  have := reflection_card_le (ringChar k) hp hpW A hrow hcol hrefl _
    (fun r s hrs w => diff3_count_le hd A E hbf hrs w) hW
  rw [hV] at this
  have h' : Fintype.card k ^ 2 < Fintype.card k ^ d :=
    Nat.pow_lt_pow_right (by have := two_le_card_k (k := k); omega) (by omega)
  omega

/-- **Three-part theorem (README, first half): if (1) contains no box then `q` is even.**
Equivalently: over every finite field of odd order, for every `d ≥ 3`, all sets `R, C` of size
`q^d`, and arbitrary maps `A : R × C → V^*` (`V = k^d`) and `E : R × C → k`, the construction (1)
contains a box. -/
theorem threePart_hasBox_of_odd (hd : 3 ≤ d) (hodd : Odd (Fintype.card k))
    (hR : Fintype.card R = Fintype.card k ^ d) (hC : Fintype.card C = Fintype.card k ^ d)
    (A : R → C → Module.Dual k (Fin d → k)) (E : R → C → k) : HasBox3 (threeRel A E) := by
  set Ad : R → C → Fin d → k := fun r c i => A r c (fun j => if i = j then 1 else 0)
  have hAd : ∀ r c w, A r c w = Ad r c ⬝ᵥ w := by
    intro r c w
    rw [LinearMap.pi_apply_eq_sum_univ, dotProduct]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [Ad, smul_eq_mul]; ring
  refine (threePart_hasBox_of_odd_dot hd hodd hR hC Ad E).mono ?_
  intro x y z hr
  simp only [threeRelDot] at hr
  simp only [threeRel]
  rw [hAd]; exact hr

end ThreePart

end Erdos1158AffineBoxes
