import Definitions.Def_Prove2MeMinimalDistinctCovers
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.Primorial
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.LinearCombination

set_option maxHeartbeats 2000000
set_option linter.unusedTactic false

section SolE1188File0

/-!
# Minimal distinct covering systems: definitions and generic counting

A system with distinct moduli in `[2,x]` assigns to every admissible modulus
`m` either no class or one residue `a : ZMod m`.  It covers `z : ℤ` when some
used class contains `z`.  It is minimal when every used class has a private
integer, i.e. an integer covered by that class only.  `F x` counts the covering
minimal systems and `k x` is the largest number of classes of such a system.

The generic results of this file turn a family of covering systems whose
"core" classes have private integers into lower bounds for `F x` and `k x`,
by passing to a deletion-minimal subsystem.
-/

namespace Erdos1188CoveringSystems

/-- Admissible moduli `2 ≤ m ≤ x`. -/
abbrev Modulus (x : ℕ) : Type := {m : ℕ // m ∈ Finset.Icc 2 x}

instance instNeZeroModulus {x : ℕ} (m : Modulus x) : NeZero (m : ℕ) :=
  ⟨by have := (Finset.mem_Icc.1 m.2).1; omega⟩

/-- A system of residue classes with pairwise distinct moduli in `[2,x]`:
to each admissible modulus `m` it assigns either no class (`none`) or the
residue class `a : ZMod m` (`some a`). -/
abbrev Sys (x : ℕ) : Type := (m : Modulus x) → Option (ZMod m)

/-- The system `S` covers the integer `z`. -/
def Covers {x : ℕ} (S : Sys x) (z : ℤ) : Prop :=
  ∃ m a, S m = some a ∧ ((z : ZMod m) = a)

/-- `S` is a covering system: its classes cover every integer. -/
def IsCovering {x : ℕ} (S : Sys x) : Prop := ∀ z : ℤ, Covers S z

/-- The class `a (mod m)` has a private integer in `S`: an integer lying in
this class and in no other class of `S`. -/
def HasPrivate {x : ℕ} (S : Sys x) (m : Modulus x) (a : ZMod m) : Prop :=
  ∃ z : ℤ, (z : ZMod m) = a ∧ ∀ m' a', S m' = some a' → (z : ZMod m') = a' → m' = m

/-- Minimality: every class of `S` has a private integer. -/
def IsMinimal {x : ℕ} (S : Sys x) : Prop :=
  ∀ m a, S m = some a → HasPrivate S m a

/-- The number of classes of `S`. -/
def numClasses {x : ℕ} (S : Sys x) : ℕ :=
  (Finset.univ.filter fun m => (S m).isSome).card

/-- `F x`: the number of minimal covering systems with distinct moduli in
`[2,x]` (the residues are part of the system). -/
noncomputable def F (x : ℕ) : ℕ :=
  Nat.card {S : Sys x // IsCovering S ∧ IsMinimal S}

open Classical in
/-- `k x`: the maximal number of classes of a minimal covering system with
distinct moduli in `[2,x]` (`0` if there is none). -/
noncomputable def k (x : ℕ) : ℕ :=
  (Finset.univ.filter fun S : Sys x => IsCovering S ∧ IsMinimal S).sup numClasses

/-- Minimality in the private-integer sense is equivalent to minimality under
deletion of classes, for covering systems. -/
theorem isMinimal_iff_deletion {x : ℕ} (S : Sys x) (hS : IsCovering S) :
    IsMinimal S ↔ ∀ m, S m ≠ none → ¬ IsCovering (Function.update S m none) := by
  constructor
  · intro hmin m hm hcov
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 hm
    obtain ⟨z, hz, hpriv⟩ := hmin m a ha
    obtain ⟨m', a', h', hz'⟩ := hcov z
    by_cases hmm : m' = m
    · subst hmm; simp at h'
    · rw [Function.update_of_ne hmm] at h'
      exact hmm (hpriv m' a' h' hz')
  · intro hdel m a ha
    by_contra hpriv
    apply hdel m (by simp [ha])
    intro z
    obtain ⟨m', a', h', hz'⟩ := hS z
    by_cases hmm : m' = m
    · subst hmm
      rw [ha] at h'
      cases h'
      have : ¬ ∀ m'' a'', S m'' = some a'' → (z : ZMod m'') = a'' → m'' = m' := by
        intro hall; exact hpriv ⟨z, hz', hall⟩
      push Not at this
      obtain ⟨m'', a'', h'', hz'', hne⟩ := this
      exact ⟨m'', a'', by rw [Function.update_of_ne hne]; exact h'', hz''⟩
    · exact ⟨m', a', by rw [Function.update_of_ne hmm]; exact h', hz'⟩

/-- `S'` is obtained from `S` by deleting classes. -/
def IsSub {x : ℕ} (S' S : Sys x) : Prop := ∀ m, S' m = none ∨ S' m = S m

/-- Every covering system contains a minimal covering subsystem, and that
subsystem keeps every class that already has a private integer. -/
theorem exists_minimal_sub {x : ℕ} (S : Sys x) (hS : IsCovering S) :
    ∃ S', IsSub S' S ∧ IsCovering S' ∧ IsMinimal S' ∧
      ∀ m a, S m = some a → HasPrivate S m a → S' m = some a := by
  classical
  let cands := Finset.univ.filter fun S' : Sys x => IsSub S' S ∧ IsCovering S'
  have hne : cands.Nonempty := ⟨S, by simp [cands, hS, IsSub]⟩
  obtain ⟨S', hS'mem, hmin⟩ := Finset.exists_min_image cands numClasses hne
  simp only [cands, Finset.mem_filter, Finset.mem_univ, true_and] at hS'mem
  obtain ⟨hsub, hcov⟩ := hS'mem
  refine ⟨S', hsub, hcov, ?_, ?_⟩
  · intro m a ha
    by_contra hpriv
    let S'' := Function.update S' m none
    have hmem : S'' ∈ cands := by
      simp only [cands, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, ?_⟩
      · intro m'
        by_cases hmm : m' = m
        · subst hmm; left; simp [S'']
        · simp only [S'', Function.update_of_ne hmm]; exact hsub m'
      · intro z
        obtain ⟨m', a', h', hz'⟩ := hcov z
        by_cases hmm : m' = m
        · subst hmm
          rw [ha] at h'
          cases h'
          have : ¬ ∀ m'' a'', S' m'' = some a'' → (z : ZMod m'') = a'' → m'' = m' := by
            intro hall; exact hpriv ⟨z, hz', hall⟩
          push Not at this
          obtain ⟨m'', a'', h'', hz'', hne⟩ := this
          exact ⟨m'', a'', by simp only [S'', Function.update_of_ne hne]; exact h'', hz''⟩
        · exact ⟨m', a', by simp only [S'', Function.update_of_ne hmm]; exact h', hz'⟩
    have hle := hmin S'' hmem
    have hlt : numClasses S'' < numClasses S' := by
      unfold numClasses
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨m, by simp [ha], by simp [S'']⟩
      · intro m' hm'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm' ⊢
        by_cases hmm : m' = m
        · subst hmm; simp [S''] at hm'
        · simpa [S'', Function.update_of_ne hmm] using hm'
    omega
  · intro m a hSm hpriv
    obtain ⟨z, hz, hp⟩ := hpriv
    obtain ⟨m1, a1, h1, hz1⟩ := hcov z
    have hS1 : S m1 = some a1 := by
      rcases hsub m1 with h | h
      · rw [h] at h1; cases h1
      · rw [← h]; exact h1
    have := hp m1 a1 hS1 hz1
    subst this
    rw [hSm] at hS1
    cases hS1
    exact h1

/-- Generic counting principle.  If a finite family of covering systems is
given, together with core sets of classes having private integers, and two
different members differ on a common core modulus, then the family size is a
lower bound for `F x` and each core size is a lower bound for `k x`. -/
theorem card_le_F_and_le_k {x : ℕ} {C : Type*} [Fintype C] (sys : C → Sys x)
    (T : C → Finset (Modulus x))
    (hcov : ∀ c, IsCovering (sys c))
    (hpriv : ∀ c, ∀ m ∈ T c, ∃ a, sys c m = some a ∧ HasPrivate (sys c) m a)
    (hsep : ∀ c c', c ≠ c' → ∃ m ∈ T c, m ∈ T c' ∧ sys c m ≠ sys c' m) :
    Fintype.card C ≤ F x ∧ ∀ c, (T c).card ≤ k x := by
  classical
  have hex := fun c => exists_minimal_sub (sys c) (hcov c)
  choose S' hsub hcov' hmin hkeep using hex
  have hcore : ∀ c, ∀ m ∈ T c, S' c m = sys c m := by
    intro c m hm
    obtain ⟨a, ha, hp⟩ := hpriv c m hm
    rw [hkeep c m a ha hp, ha]
  constructor
  · let φ : C → {S : Sys x // IsCovering S ∧ IsMinimal S} :=
      fun c => ⟨S' c, hcov' c, hmin c⟩
    have hφ : Function.Injective φ := by
      intro c c' h
      by_contra hne
      obtain ⟨m, hm, hm', hdiff⟩ := hsep c c' hne
      have h2 : S' c = S' c' := congrArg Subtype.val h
      apply hdiff
      rw [← hcore c m hm, ← hcore c' m hm', h2]
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_injective φ hφ
  · intro c
    have h1 : (T c).card ≤ numClasses (S' c) := by
      unfold numClasses
      apply Finset.card_le_card
      intro m hm
      obtain ⟨a, ha, _⟩ := hpriv c m hm
      simp [hcore c m hm, ha]
    refine h1.trans ?_
    unfold k
    exact Finset.le_sup (f := numClasses) (by simp [hcov' c, hmin c])

/-! ### Systems given by indexed congruences -/

section SysOf

variable {ι : Type*}

/-- The system whose classes are `rs i (mod md i)` for `i ∈ I`. -/
noncomputable def sysOf (x : ℕ) (I : Finset ι) (md : ι → ℕ) (rs : ι → ℤ) : Sys x :=
  fun m => if h : ∃ i ∈ I, md i = m.1 then some ((rs (Classical.choose h) : ℤ) : ZMod m)
    else none

variable {x : ℕ} {I : Finset ι} {md : ι → ℕ} {rs : ι → ℤ}

theorem sysOf_apply (hinj : Set.InjOn md I) {i : ι} (hi : i ∈ I) (hm : md i ∈ Finset.Icc 2 x) :
    sysOf x I md rs ⟨md i, hm⟩ = some ((rs i : ℤ) : ZMod (md i)) := by
  have h : ∃ j ∈ I, md j = md i := ⟨i, hi, rfl⟩
  unfold sysOf
  split_ifs with hh
  · have hs := Classical.choose_spec hh
    have : Classical.choose hh = i := hinj hs.1 hi hs.2
    rw [this]
  · exact absurd h hh

theorem sysOf_eq_some {m : Modulus x} {a : ZMod m} (h : sysOf x I md rs m = some a) :
    ∃ i ∈ I, md i = m.1 ∧ a = ((rs i : ℤ) : ZMod m) := by
  unfold sysOf at h
  split_ifs at h with hh
  · cases h
    exact ⟨_, (Classical.choose_spec hh).1, (Classical.choose_spec hh).2, rfl⟩

theorem covers_sysOf_iff (hrange : ∀ i ∈ I, md i ∈ Finset.Icc 2 x) (hinj : Set.InjOn md I)
    (z : ℤ) : Covers (sysOf x I md rs) z ↔ ∃ i ∈ I, z ≡ rs i [ZMOD md i] := by
  constructor
  · rintro ⟨m, a, h, hz⟩
    obtain ⟨i, hi, hmi, rfl⟩ := sysOf_eq_some h
    refine ⟨i, hi, ?_⟩
    have := (ZMod.intCast_eq_intCast_iff z (rs i) m).1 hz
    rw [hmi]; exact this
  · rintro ⟨i, hi, hz⟩
    refine ⟨⟨md i, hrange i hi⟩, _, sysOf_apply hinj hi (hrange i hi), ?_⟩
    exact (ZMod.intCast_eq_intCast_iff z (rs i) (md i)).2 hz

/-- Assembly: congruence families with a fixed index set and fixed injective
moduli, varying residues, that cover, whose core classes have private
integers, and whose members differ at some core class.  Then the number of
members bounds `F x` and the core size bounds `k x`. -/
theorem assemble [DecidableEq ι] {C : Type*} [Fintype C] [Nonempty C] (I core : Finset ι) (md : ι → ℕ)
    (rs : C → ι → ℤ) (hcore : core ⊆ I) (hinj : Set.InjOn md I)
    (hrange : ∀ i ∈ I, md i ∈ Finset.Icc 2 x)
    (hcov : ∀ c z, ∃ i ∈ I, z ≡ rs c i [ZMOD md i])
    (hpriv : ∀ c, ∀ i ∈ core, ∃ z, z ≡ rs c i [ZMOD md i] ∧
      ∀ j ∈ I, z ≡ rs c j [ZMOD md j] → j = i)
    (hsep : ∀ c c', c ≠ c' → ∃ i ∈ core, ¬ rs c i ≡ rs c' i [ZMOD md i]) :
    Fintype.card C ≤ F x ∧ core.card ≤ k x := by
  classical
  let toMod : core → Modulus x := fun i => ⟨md i, hrange i (hcore i.2)⟩
  have htoMod : Function.Injective toMod := by
    intro i j h
    have : md i = md j := congrArg Subtype.val h
    exact Subtype.ext (hinj (hcore i.2) (hcore j.2) this)
  let T : C → Finset (Modulus x) := fun _ => core.attach.map ⟨toMod, htoMod⟩
  have hT : ∀ m, m ∈ T (Classical.arbitrary C) ↔ ∃ i ∈ core, md i = m.1 := by
    intro m
    simp only [T, Finset.mem_map, Finset.mem_attach, true_and, Function.Embedding.coeFn_mk,
      Subtype.exists, toMod]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩
    · rintro ⟨i, hi, h⟩; exact ⟨i, hi, Subtype.ext h⟩
  have hmemT : ∀ c m, m ∈ T c ↔ ∃ i ∈ core, md i = m.1 := fun c m => hT m
  have hres := card_le_F_and_le_k (x := x) (fun c => sysOf x I md (rs c)) T
    (fun c z => (covers_sysOf_iff hrange hinj z).2 (hcov c z))
    (by
      intro c m hm
      obtain ⟨i, hi, hmi⟩ := (hmemT c m).1 hm
      obtain ⟨z, hz, hu⟩ := hpriv c i hi
      have hm' : m = ⟨md i, hrange i (hcore hi)⟩ := Subtype.ext hmi.symm
      subst hm'
      refine ⟨_, sysOf_apply hinj (hcore hi) _, z,
        (ZMod.intCast_eq_intCast_iff z (rs c i) (md i)).2 hz, ?_⟩
      intro m' a' h' hz'
      obtain ⟨j, hj, hmj, rfl⟩ := sysOf_eq_some h'
      have hzj : z ≡ rs c j [ZMOD md j] := by
        rw [hmj]; exact (ZMod.intCast_eq_intCast_iff z (rs c j) m').1 hz'
      have := hu j hj hzj
      subst this
      exact Subtype.ext hmj.symm)
    (by
      intro c c' hne
      obtain ⟨i, hi, hdiff⟩ := hsep c c' hne
      refine ⟨⟨md i, hrange i (hcore hi)⟩, (hmemT c _).2 ⟨i, hi, rfl⟩,
        (hmemT c' _).2 ⟨i, hi, rfl⟩, ?_⟩
      simp only
      rw [sysOf_apply hinj (hcore hi), sysOf_apply hinj (hcore hi)]
      intro h
      apply hdiff
      exact (ZMod.intCast_eq_intCast_iff _ _ _).1 (Option.some_injective _ h))
  refine ⟨hres.1, ?_⟩
  have := hres.2 (Classical.arbitrary C)
  simpa [T] using this

end SysOf

end Erdos1188CoveringSystems
end SolE1188File0

section SolE1188File1

/-!
# Number-theoretic toolkit

* the Chinese remainder theorem over `ℤ` for finitely many pairwise coprime
  natural moduli;
* the modulus `W = ∏_{p ≤ y} p ^ ⌊log_p Ts⌋` and its divisibility facts;
* Section 2 of the written proof: distinct classes `d p^{a-1} (mod p^a)`,
  `0 (mod d)` of modulus `p^a d`, `1 ≤ d < p`, which cover exactly the
  integers not divisible by `W`.
-/

namespace Erdos1188CoveringSystems

open Finset

/-! ### Small helpers for `if` -/

theorem ifPos {α : Sort*} {c : Prop} [Decidable c] (h : c) (a b : α) :
    (if c then a else b) = a := by simp [h]

theorem ifNeg {α : Sort*} {c : Prop} [Decidable c] (h : ¬ c) (a b : α) :
    (if c then a else b) = b := by simp [h]

theorem difPos {α : Sort*} {c : Prop} [Decidable c] (h : c) (a : c → α) (b : ¬ c → α) :
    dite c a b = a h := by simp [h]

/-! ### Chinese remainder theorem -/

theorem crt2 {m n : ℕ} (h : m.Coprime n) (a b : ℤ) :
    ∃ r : ℤ, ∀ z : ℤ, z ≡ r [ZMOD ((m * n : ℕ) : ℤ)] ↔ z ≡ a [ZMOD m] ∧ z ≡ b [ZMOD n] := by
  obtain ⟨u, v, huv⟩ := (Nat.isCoprime_iff_coprime.2 h : IsCoprime (m : ℤ) n)
  refine ⟨a * (v * n) + b * (u * m), fun z => ?_⟩
  have hra : a * (v * n) + b * (u * m) ≡ a [ZMOD m] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨a * u - b * u, by linear_combination (-a) * huv⟩
  have hrb : a * (v * n) + b * (u * m) ≡ b [ZMOD n] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨b * v - a * v, by linear_combination (-b) * huv⟩
  have hcop : (m : ℤ).natAbs.Coprime (n : ℤ).natAbs := by simpa using h
  rw [show ((m * n : ℕ) : ℤ) = (m : ℤ) * n by push_cast; ring,
    ← Int.modEq_and_modEq_iff_modEq_mul hcop]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1.trans hra, h2.trans hrb⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1.trans hra.symm, h2.trans hrb.symm⟩

theorem crt_finset (I : Finset ℕ) (m : ℕ → ℕ) (c : ℕ → ℤ)
    (hcop : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (m i).Coprime (m j)) :
    ∃ r : ℤ, ∀ z : ℤ, z ≡ r [ZMOD ((∏ i ∈ I, m i : ℕ) : ℤ)] ↔ ∀ i ∈ I, z ≡ c i [ZMOD m i] := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨0, fun z => by simp [Int.modEq_one]⟩
  | insert a s has ih =>
    obtain ⟨r, hr⟩ := ih (fun i hi j hj hij =>
      hcop i (mem_insert_of_mem hi) j (mem_insert_of_mem hj) hij)
    have hc : (m a).Coprime (∏ i ∈ s, m i) := Nat.Coprime.prod_right (fun i hi =>
      hcop a (mem_insert_self _ _) i (mem_insert_of_mem hi) (by rintro rfl; exact has hi))
    obtain ⟨r', hr'⟩ := crt2 hc (c a) r
    refine ⟨r', fun z => ?_⟩
    rw [prod_insert has, hr', hr, forall_mem_insert]

theorem int_prod_dvd_of_coprime (A : Finset ℕ) (f : ℕ → ℕ) (z : ℤ)
    (hcop : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → (f i).Coprime (f j)) (hdvd : ∀ i ∈ A, (f i : ℤ) ∣ z) :
    ((∏ i ∈ A, f i : ℕ) : ℤ) ∣ z := by
  push_cast
  exact Finset.prod_dvd_of_coprime
    (fun i hi j hj hij => Nat.isCoprime_iff_coprime.2 (hcop i hi j hj hij)) hdvd

theorem modEq_unique {p a b : ℕ} {z : ℤ} (ha : a < p) (hb : b < p)
    (h1 : z ≡ a [ZMOD p]) (h2 : z ≡ b [ZMOD p]) : a = b := by
  have h := h1.symm.trans h2
  unfold Int.ModEq at h
  have hp : (0 : ℤ) < p := by omega
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at h
  exact_mod_cast h

/-! ### The modulus `W` -/

/-- `W y Ts = ∏_{p ≤ y} p ^ ⌊log_p Ts⌋`. -/
def W (y Ts : ℕ) : ℕ := ∏ p ∈ Nat.primesLE y, p ^ Nat.log p Ts

theorem W_pos (y Ts : ℕ) : 0 < W y Ts :=
  Finset.prod_pos fun _p hp => pow_pos (Nat.prime_of_mem_primesLE hp).pos _

theorem prime_le_of_dvd_W {y Ts p : ℕ} (hp : p.Prime) (h : p ∣ W y Ts) : p ≤ y := by
  unfold W at h
  obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 h
  have hq' := Nat.prime_of_mem_primesLE hq
  have := (Nat.prime_dvd_prime_iff_eq hp hq').1 (hp.dvd_of_dvd_pow hpq)
  subst this
  exact Nat.le_of_mem_primesLE hq

theorem prime_le_of_dvd_dvd_W {y Ts p d : ℕ} (hp : p.Prime) (hd : d ∣ W y Ts) (h : p ∣ d) :
    p ≤ y := prime_le_of_dvd_W hp (h.trans hd)

theorem coprime_of_dvd_W {y Ts p d : ℕ} (hp : p.Prime) (hpy : y < p) (hd : d ∣ W y Ts) :
    p.Coprime d := by
  rw [Nat.Prime.coprime_iff_not_dvd hp]
  intro h
  have := prime_le_of_dvd_dvd_W hp hd h
  omega

theorem coprime_prod_of_dvd_W {y Ts d : ℕ} (Γ : Finset ℕ) (hΓ : ∀ p ∈ Γ, p.Prime ∧ y < p)
    (hd : d ∣ W y Ts) : (∏ p ∈ Γ, p).Coprime d :=
  Nat.Coprime.prod_left fun p hp => coprime_of_dvd_W (hΓ p hp).1 (hΓ p hp).2 hd

theorem pow_coprime_pow_of_ne {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (a b : ℕ) :
    (p ^ a).Coprime (q ^ b) :=
  Nat.Coprime.pow a b ((Nat.coprime_primes hp hq).2 hne)

theorem dvd_W_iff {y Ts : ℕ} (z : ℤ) :
    (W y Ts : ℤ) ∣ z ↔ ∀ p ∈ Nat.primesLE y, ((p ^ Nat.log p Ts : ℕ) : ℤ) ∣ z := by
  constructor
  · intro h p hp
    exact (Int.natCast_dvd_natCast.2 (Finset.dvd_prod_of_mem _ hp)).trans h
  · intro h
    exact int_prod_dvd_of_coprime _ _ z (fun i hi j hj hij =>
      pow_coprime_pow_of_ne (Nat.prime_of_mem_primesLE hi) (Nat.prime_of_mem_primesLE hj) hij _ _) h

/-- A number `d ≤ Ts` all of whose prime factors `q` satisfy
`q ^ ⌊log_q Ts⌋ ∣ z` divides `z`. -/
theorem dvd_of_smooth {Ts d : ℕ} {z : ℤ} (hd : d ≠ 0) (hdT : d ≤ Ts)
    (h : ∀ q, q.Prime → q ∣ d → ((q ^ Nat.log q Ts : ℕ) : ℤ) ∣ z) : (d : ℤ) ∣ z := by
  have hprod : ∏ q ∈ d.primeFactors, q ^ d.factorization q = d := by
    rw [← Nat.prod_factorization_eq_prod_primeFactors]
    exact Nat.prod_factorization_pow_eq_self hd
  rw [← hprod]
  refine int_prod_dvd_of_coprime _ _ z (fun i hi j hj hij => pow_coprime_pow_of_ne
    (Nat.prime_of_mem_primeFactors hi) (Nat.prime_of_mem_primeFactors hj) hij _ _) ?_
  intro q hq
  have hqp := Nat.prime_of_mem_primeFactors hq
  have hle : d.factorization q ≤ Nat.log q Ts := by
    apply Nat.le_log_of_pow_le hqp.one_lt
    exact (Nat.ordProj_le q hd).trans hdT
  exact (Int.natCast_dvd_natCast.2 (pow_dvd_pow q hle)).trans
    (h q hqp (Nat.dvd_of_mem_primeFactors hq))

theorem dvd_W_of_smooth {y Ts d : ℕ} (hd : d ≠ 0) (hdT : d ≤ Ts)
    (h : ∀ q, q.Prime → q ∣ d → q ≤ y) : d ∣ W y Ts := by
  have := dvd_of_smooth (z := (W y Ts : ℤ)) hd hdT (fun q hq hqd =>
    (dvd_W_iff (W y Ts : ℤ)).1 dvd_rfl q (Nat.mem_primesLE.2 ⟨h q hq hqd, hq⟩))
  exact_mod_cast this

/-! ### Enforcing divisibility by `W` (Section 2) -/

/-- Indices `(p,a,d)` with `p ≤ y` prime, `1 ≤ a ≤ ⌊log_p Ts⌋`, `1 ≤ d < p`. -/
def IW (y Ts : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((Nat.primesLE y) ×ˢ (range (Ts + 1) ×ˢ range (y + 1))).filter
    (fun t => 1 ≤ t.2.1 ∧ t.2.1 ≤ Nat.log t.1 Ts ∧ 1 ≤ t.2.2 ∧ t.2.2 < t.1)

theorem mem_IW {y Ts : ℕ} {t : ℕ × ℕ × ℕ} :
    t ∈ IW y Ts ↔ (t.1.Prime ∧ t.1 ≤ y) ∧ 1 ≤ t.2.1 ∧ t.2.1 ≤ Nat.log t.1 Ts ∧
      1 ≤ t.2.2 ∧ t.2.2 < t.1 := by
  obtain ⟨p, a, d⟩ := t
  simp only [IW, mem_filter, mem_product, Nat.mem_primesLE, mem_range]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, _, _⟩, h3⟩; exact ⟨⟨h2, h1⟩, h3⟩
  · rintro ⟨⟨h2, h1⟩, h3, h4, h5, h6⟩
    refine ⟨⟨⟨h1, h2⟩, ?_, by omega⟩, h3, h4, h5, h6⟩
    have := Nat.log_le_self p Ts
    omega

/-- The modulus `p^a d`. -/
def modW (t : ℕ × ℕ × ℕ) : ℕ := t.1 ^ t.2.1 * t.2.2

/-- The class `z ≡ d p^{a-1} (mod p^a)`, `d ∣ z`. -/
def InW (t : ℕ × ℕ × ℕ) (z : ℤ) : Prop :=
  z ≡ ((t.2.2 * t.1 ^ (t.2.1 - 1) : ℕ) : ℤ) [ZMOD ((t.1 ^ t.2.1 : ℕ) : ℤ)] ∧ (t.2.2 : ℤ) ∣ z

theorem coprime_IW {y Ts : ℕ} {t : ℕ × ℕ × ℕ} (ht : t ∈ IW y Ts) :
    (t.1 ^ t.2.1).Coprime t.2.2 := by
  obtain ⟨⟨hp, _⟩, _, _, hd1, hdp⟩ := mem_IW.1 ht
  apply Nat.Coprime.pow_left
  exact (Nat.Prime.coprime_iff_not_dvd hp).2 fun h => by
    have := Nat.le_of_dvd (by omega) h; omega

/-- A residue representing the class `InW t`. -/
noncomputable def resW (t : ℕ × ℕ × ℕ) : ℤ :=
  if h : (t.1 ^ t.2.1).Coprime t.2.2 then
    Classical.choose (crt2 h ((t.2.2 * t.1 ^ (t.2.1 - 1) : ℕ) : ℤ) 0)
  else 0

theorem resW_spec {y Ts : ℕ} {t : ℕ × ℕ × ℕ} (ht : t ∈ IW y Ts) (z : ℤ) :
    z ≡ resW t [ZMOD (modW t : ℤ)] ↔ InW t z := by
  have h := coprime_IW ht
  unfold resW
  split_ifs
  · have := Classical.choose_spec (crt2 h ((t.2.2 * t.1 ^ (t.2.1 - 1) : ℕ) : ℤ) 0) z
    unfold modW InW
    rw [this, Int.modEq_zero_iff_dvd]

theorem not_InW_of_dvd {y Ts : ℕ} {t : ℕ × ℕ × ℕ} (ht : t ∈ IW y Ts) {z : ℤ}
    (hz : (W y Ts : ℤ) ∣ z) : ¬ InW t z := by
  obtain ⟨p, a, d⟩ := t
  obtain ⟨⟨hp, hpy⟩, ha1, hale, hd1, hdp⟩ := mem_IW.1 ht
  simp only at hp hpy ha1 hale hd1 hdp
  rintro ⟨h1, -⟩
  have hpa : ((p ^ a : ℕ) : ℤ) ∣ z := by
    have := (dvd_W_iff z).1 hz p (Nat.mem_primesLE.2 ⟨hpy, hp⟩)
    exact (Int.natCast_dvd_natCast.2 (pow_dvd_pow p hale)).trans this
  have h2 : ((p ^ a : ℕ) : ℤ) ∣ ((d * p ^ (a - 1) : ℕ) : ℤ) := by
    have := (Int.modEq_iff_dvd.1 h1)
    have h3 := dvd_add this hpa
    simpa using h3
  have h4 : p ^ (a - 1) * p ∣ p ^ (a - 1) * d := by
    rw [← pow_succ, show a - 1 + 1 = a by omega, mul_comm]
    exact_mod_cast h2
  have h5 := Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos _) h4
  have := Nat.le_of_dvd (by omega) h5
  omega

theorem exists_InW {y Ts : ℕ} (hyT : y ≤ Ts) {z : ℤ} (hz : ¬ (W y Ts : ℤ) ∣ z) :
    ∃ t ∈ IW y Ts, InW t z := by
  classical
  have hex : ∃ p, p.Prime ∧ p ≤ y ∧ ¬ ((p ^ Nat.log p Ts : ℕ) : ℤ) ∣ z := by
    by_contra hcon
    push Not at hcon
    apply hz
    rw [dvd_W_iff]
    intro p hp
    rw [Nat.mem_primesLE] at hp
    exact hcon p hp.2 hp.1
  have hp := (Nat.find_spec hex).1
  have hpy := (Nat.find_spec hex).2.1
  have hpz := (Nat.find_spec hex).2.2
  set p := Nat.find hex with hpdef
  have hmin : ∀ q, q < p → q.Prime → q ≤ y → ((q ^ Nat.log q Ts : ℕ) : ℤ) ∣ z := by
    intro q hlt hq hqy
    by_contra h
    exact Nat.find_min hex hlt ⟨hq, hqy, h⟩
  have hexa : ∃ a, ¬ ((p ^ a : ℕ) : ℤ) ∣ z := ⟨_, hpz⟩
  have ha := Nat.find_spec hexa
  have hale : Nat.find hexa ≤ Nat.log p Ts := Nat.find_min' hexa hpz
  set a := Nat.find hexa with hadef
  have ha1 : 1 ≤ a := by
    by_contra h
    have h0 : a = 0 := by omega
    rw [h0] at ha
    simp at ha
  have hprev : ((p ^ (a - 1) : ℕ) : ℤ) ∣ z := by
    by_contra h
    exact Nat.find_min hexa (by omega : a - 1 < a) h
  obtain ⟨w, hw⟩ := hprev
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  set d := (w % p).toNat with hddef
  have hd : (d : ℤ) = w % p := Int.toNat_of_nonneg (Int.emod_nonneg _ hp0.ne')
  have hdp : d < p := by have := Int.emod_lt_of_pos w hp0; omega
  have hwd : w = p * (w / p) + d := by rw [hd]; exact (Int.mul_ediv_add_emod w p).symm
  have hd1 : 1 ≤ d := by
    by_contra h
    have h0 : d = 0 := by omega
    apply ha
    have hw' : w = p * (w / p) := by rw [h0] at hwd; simpa using hwd
    refine ⟨w / p, ?_⟩
    rw [hw]
    nth_rewrite 1 [hw']
    push_cast
    rw [show a = (a - 1) + 1 by omega, pow_succ]
    simp only [Nat.add_sub_cancel]
    ring
  refine ⟨(p, a, d), mem_IW.2 ⟨⟨hp, hpy⟩, ha1, hale, hd1, hdp⟩, ?_, ?_⟩
  · simp only
    rw [Int.modEq_iff_dvd]
    refine ⟨-(w / p), ?_⟩
    rw [hw]
    nth_rewrite 1 [hwd]
    push_cast
    rw [show a = (a - 1) + 1 by omega, pow_succ]
    simp only [Nat.add_sub_cancel]
    ring
  · simp only
    apply dvd_of_smooth (Ts := Ts) (by omega) (by omega)
    intro q hq hqd
    have hqd' := Nat.le_of_dvd (by omega) hqd
    exact hmin q (by omega) hq (by omega)

theorem factorization_pow_mul {p a d : ℕ} (hp : p.Prime) (hd : ¬ p ∣ d) (hd0 : d ≠ 0) :
    (p ^ a * d).factorization p = a := by
  rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hd0, Finsupp.add_apply,
    Nat.factorization_pow, Finsupp.smul_apply, hp.factorization_self,
    Nat.factorization_eq_zero_of_not_dvd hd]
  simp

theorem modW_injOn (y Ts : ℕ) : Set.InjOn modW (IW y Ts) := by
  rintro ⟨p, a, d⟩ ht ⟨p', a', d'⟩ ht' h
  obtain ⟨⟨hp, -⟩, ha1, -, hd1, hdp⟩ := mem_IW.1 ht
  obtain ⟨⟨hp', -⟩, ha1', -, hd1', hdp'⟩ := mem_IW.1 ht'
  simp only [modW] at h hp hp' ha1 ha1' hd1 hd1' hdp hdp'
  have hpp : p = p' := by
    by_contra hne
    have h1 : p ∣ p' ^ a' * d' := h ▸ dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) d
    have h1' : p' ∣ p ^ a * d := h.symm ▸ dvd_mul_of_dvd_left (dvd_pow_self p' (by omega)) d'
    rcases (Nat.Prime.dvd_mul hp).1 h1 with h2 | h2
    · exact hne ((Nat.prime_dvd_prime_iff_eq hp hp').1 (hp.dvd_of_dvd_pow h2))
    · rcases (Nat.Prime.dvd_mul hp').1 h1' with h3 | h3
      · exact hne ((Nat.prime_dvd_prime_iff_eq hp' hp).1 (hp'.dvd_of_dvd_pow h3)).symm
      · have := Nat.le_of_dvd (by omega) h2
        have := Nat.le_of_dvd (by omega) h3
        omega
  subst hpp
  have hnd : ¬ p ∣ d := fun h => by have := Nat.le_of_dvd (by omega) h; omega
  have hnd' : ¬ p ∣ d' := fun h => by have := Nat.le_of_dvd (by omega) h; omega
  have haa : a = a' := by
    have := congrArg (fun n => n.factorization p) h
    rwa [factorization_pow_mul hp hnd (by omega), factorization_pow_mul hp hnd' (by omega)] at this
  subst haa
  have hdd : d = d' := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) h
  subst hdd
  rfl

theorem modW_bounds {y Ts : ℕ} {t : ℕ × ℕ × ℕ} (ht : t ∈ IW y Ts) :
    2 ≤ modW t ∧ modW t ≤ Ts * y ∧ ∀ q, q.Prime → q ∣ modW t → q ≤ y := by
  obtain ⟨p, a, d⟩ := t
  obtain ⟨⟨hp, hpy⟩, ha1, hale, hd1, hdp⟩ := mem_IW.1 ht
  simp only [modW] at *
  have hpa : p ≤ p ^ a := Nat.le_self_pow (by omega) p
  have hpaT : p ^ a ≤ Ts := by
    have h1 : p ^ a ≤ p ^ Nat.log p Ts := Nat.pow_le_pow_right hp.pos hale
    have h2 : p ^ Nat.log p Ts ≤ Ts := Nat.pow_log_le_self p (by
      intro h0; rw [h0] at hale; simp at hale; omega)
    omega
  refine ⟨?_, ?_, ?_⟩
  · have := hp.two_le
    calc 2 ≤ p := this
      _ ≤ p ^ a := hpa
      _ = p ^ a * 1 := by ring
      _ ≤ p ^ a * d := Nat.mul_le_mul_left _ hd1
  · exact Nat.mul_le_mul hpaT (by omega)
  · intro q hq hqd
    rcases (Nat.Prime.dvd_mul hq).1 hqd with h | h
    · have := (Nat.prime_dvd_prime_iff_eq hq hp).1 (hq.dvd_of_dvd_pow h); omega
    · have := Nat.le_of_dvd (by omega) h; omega

end Erdos1188CoveringSystems
end SolE1188File1

section SolE1188File2

/-!
# The construction of Sections 2, 5 and 6 for fixed data

A `Data x` record collects the objects chosen in the written proof for one
value of `x`: the threshold `y`, the modulus `W`, the selector primes `q₀`
(group number) and `q i` (blocks of the word), the rough primes `R` with row
counts `a p` and binary rows `ρ p j`, the main moduli `μ g w` indexed by a
group `g < G` and a word `w`, their decompositions `μ g w = s · ∏ P`, the key
(largest) prime, and a supply `Dv` of divisors of `W` for the auxiliary
classes, together with the size conditions used in the proof.

From such data we build, for every choice of a permutation of the words in
each group, an explicit family of congruences (the `W`-enforcing classes,
the auxiliary classes forbidding inconsistent residues modulo one or two
primes, and the assigned main classes), show that it covers `ℤ`, that every
assigned class has a private integer, and that different choices differ at
some assigned class.  The generic counting principle then gives
`(M!)^G ≤ F x` and `G M ≤ k x`, with `M` the number of words.
-/

set_option linter.unusedSimpArgs false

namespace Erdos1188CoveringSystems

open Finset

/-- Words: `J` blocks of `b` bits. -/
abbrev Words (J b : ℕ) : Type := Fin J → Fin b → ZMod 2

/-- The standard dot product over `𝔽₂`. -/
def dot {b : ℕ} (u v : Fin b → ZMod 2) : ZMod 2 := ∑ k, u k * v k

/-- Binary code of a vector. -/
def codeB {b : ℕ} (v : Fin b → ZMod 2) : ℕ := (finFunctionFinEquiv v).val

theorem codeB_lt {b : ℕ} (v : Fin b → ZMod 2) : codeB v < 2 ^ b := (finFunctionFinEquiv v).isLt

theorem codeB_inj {b : ℕ} {v v' : Fin b → ZMod 2} (h : codeB v = codeB v') : v = v' :=
  finFunctionFinEquiv.injective (Fin.ext h)

/-- Binary code of a tuple of `J` vectors of length `a`. -/
def codeRows {J a : ℕ} (w : Fin J → Fin a → ZMod 2) : ℕ :=
  (finFunctionFinEquiv (fun i => finFunctionFinEquiv (w i))).val

theorem codeRows_lt {J a : ℕ} (w : Fin J → Fin a → ZMod 2) : codeRows w < 2 ^ (a * J) := by
  have := (finFunctionFinEquiv (fun i => finFunctionFinEquiv (w i))).isLt
  rw [pow_mul]; exact this

theorem codeRows_inj {J a : ℕ} {w w' : Fin J → Fin a → ZMod 2} (h : codeRows w = codeRows w') :
    w = w' := by
  have h1 := finFunctionFinEquiv.injective (Fin.ext h)
  funext i
  exact finFunctionFinEquiv.injective (congrFun h1 i)

/-- The data of the construction for one value of `x`. -/
structure Data (x : ℕ) where
  y : ℕ
  Ts : ℕ
  b : ℕ
  J : ℕ
  G : ℕ
  L : ℕ
  Dmax : ℕ
  Tdiv : ℕ
  q0 : ℕ
  q : Fin J → ℕ
  R : Finset ℕ
  a : ℕ → ℕ
  ρ : ℕ → ℕ → Fin b → ZMod 2
  μ : Fin G → Words J b → ℕ
  s : ℕ → ℕ
  P : ℕ → Finset ℕ
  key : ℕ → ℕ
  Dv : Finset ℕ
  hyTs : y ≤ Ts
  hq0 : q0.Prime
  hq0y : y < q0
  hq : ∀ i, (q i).Prime ∧ y < q i ∧ q i ≠ q0 ∧ 2 ^ b ≤ q i
  hqinj : Function.Injective q
  hR : ∀ p ∈ R, p.Prime ∧ y < p ∧ p ≠ q0 ∧ ∀ i, p ≠ q i
  ha : ∀ p ∈ R, 2 ^ (1 + a p * J) ≤ p
  hG : G < q0
  hμinj : ∀ g w g' w', μ g w = μ g' w' → g = g' ∧ w = w'
  hdecomp : ∀ g w, μ g w = s (μ g w) * ∏ p ∈ P (μ g w), p
  hsW : ∀ g w, s (μ g w) ∣ W y Ts
  hPR : ∀ g w, P (μ g w) ⊆ R
  hkey : ∀ g w, key (μ g w) ∈ P (μ g w)
  hkeysep : ∀ g w g' w', key (μ g w) = key (μ g' w') → g = g'
  hrows : ∀ g w, ∀ v v' : Fin b → ZMod 2,
    (∀ p ∈ P (μ g w), ∀ j < a p, dot (ρ p j) v = dot (ρ p j) v') → v = v'
  hμL : ∀ g w, L ≤ μ g w
  hμx : ∀ g w, μ g w ≤ x
  hDv : ∀ d ∈ Dv, d ∣ W y Ts
  hDvle : ∀ d ∈ Dv, d ≤ Tdiv
  hDvcard : Dmax ≤ Dv.card
  hauxL : Dmax * Tdiv < L
  hWL : Ts * y < L
  hL2 : 2 ≤ L
  hLx : L ≤ x
  hDq0 : q0 ≤ Dmax
  hDq : ∀ i, q i ≤ Dmax
  hDp0 : ∀ p ∈ R, p * q0 ≤ Dmax
  hDpq : ∀ p ∈ R, ∀ i, p * q i ≤ Dmax

namespace Data

variable {x : ℕ} (D : Data x)

/-- Labels: a group number and a word. -/
abbrev Lab : Type := Fin D.G × Words D.J D.b

/-- The linear map `A_p`. -/
def A (p : ℕ) (v : Fin D.b → ZMod 2) : Fin (D.a p) → ZMod 2 := fun j => dot (D.ρ p j.val) v

open Classical in
/-- The group bit `e_p(g)`. -/
noncomputable def bit (p : ℕ) (g : Fin D.G) : ℕ := if ∃ w, D.key (D.μ g w) = p then 1 else 0

theorem bit_le (p : ℕ) (g : Fin D.G) : D.bit p g ≤ 1 := by
  unfold bit; split_ifs <;> omega

/-- The prescribed residue of label `ℓ` modulo the prime `p`. -/
noncomputable def resAt (ℓ : D.Lab) (p : ℕ) : ℕ :=
  if p = D.q0 then ℓ.1.val
  else if h : ∃ i, D.q i = p then codeB (ℓ.2 (Classical.choose h))
  else D.bit p ℓ.1 + 2 * codeRows (fun i => D.A p (ℓ.2 i))

theorem resAt_q0 (ℓ : D.Lab) : D.resAt ℓ D.q0 = ℓ.1.val := by simp [resAt]

theorem resAt_q (ℓ : D.Lab) (i : Fin D.J) : D.resAt ℓ (D.q i) = codeB (ℓ.2 i) := by
  have h : ∃ i', D.q i' = D.q i := ⟨i, rfl⟩
  have hne := (D.hq i).2.2.1
  unfold resAt
  rw [ifNeg hne, difPos h, D.hqinj (Classical.choose_spec h)]

theorem resAt_R (ℓ : D.Lab) {p : ℕ} (hp : p ∈ D.R) :
    D.resAt ℓ p = D.bit p ℓ.1 + 2 * codeRows (fun i => D.A p (ℓ.2 i)) := by
  obtain ⟨-, -, hpq0, hpq⟩ := D.hR p hp
  unfold resAt
  rw [ifNeg hpq0]
  split_ifs with hh
  · obtain ⟨i, hi⟩ := hh; exact absurd hi.symm (hpq i)
  · rfl

/-- All primes carrying prescriptions. -/
def Pset : Finset ℕ := insert D.q0 (univ.image D.q ∪ D.R)

theorem mem_Pset {p : ℕ} : p ∈ D.Pset ↔ p = D.q0 ∨ (∃ i, D.q i = p) ∨ p ∈ D.R := by
  simp [Pset]

theorem Pset_prime {p : ℕ} (hp : p ∈ D.Pset) : p.Prime ∧ D.y < p := by
  rcases D.mem_Pset.1 hp with rfl | ⟨i, rfl⟩ | h
  · exact ⟨D.hq0, D.hq0y⟩
  · exact ⟨(D.hq i).1, (D.hq i).2.1⟩
  · exact ⟨(D.hR p h).1, (D.hR p h).2.1⟩

theorem resAt_lt (ℓ : D.Lab) {p : ℕ} (hp : p ∈ D.Pset) : D.resAt ℓ p < p := by
  rcases D.mem_Pset.1 hp with rfl | ⟨i, rfl⟩ | h
  · rw [resAt_q0]; exact ℓ.1.isLt.trans D.hG
  · rw [resAt_q]; exact (codeB_lt _).trans_le (D.hq i).2.2.2
  · rw [D.resAt_R ℓ h]
    have h1 := D.bit_le p ℓ.1
    have h2 := codeRows_lt (fun i => D.A p (ℓ.2 i))
    have h3 := D.ha p h
    rw [pow_add, pow_one] at h3
    omega

/-- The integers carrying label `ℓ`. -/
def InU (ℓ : D.Lab) (z : ℤ) : Prop :=
  (W D.y D.Ts : ℤ) ∣ z ∧ ∀ p ∈ D.Pset, z ≡ D.resAt ℓ p [ZMOD p]

theorem InU_unique {ℓ ℓ' : D.Lab} {z : ℤ} (h : D.InU ℓ z) (h' : D.InU ℓ' z) : ℓ = ℓ' := by
  have hq0 : D.q0 ∈ D.Pset := D.mem_Pset.2 (Or.inl rfl)
  have h1 := h.2 _ hq0
  have h1' := h'.2 _ hq0
  rw [resAt_q0] at h1 h1'
  have hg : ℓ.1 = ℓ'.1 := Fin.ext (modEq_unique (ℓ.1.isLt.trans D.hG) (ℓ'.1.isLt.trans D.hG) h1 h1')
  have ht : ℓ.2 = ℓ'.2 := by
    funext i
    have hqi : D.q i ∈ D.Pset := D.mem_Pset.2 (Or.inr (Or.inl ⟨i, rfl⟩))
    have h2 := h.2 _ hqi
    have h2' := h'.2 _ hqi
    rw [resAt_q] at h2 h2'
    exact codeB_inj (modEq_unique ((codeB_lt _).trans_le (D.hq i).2.2.2)
      ((codeB_lt _).trans_le (D.hq i).2.2.2) h2 h2')
  exact Prod.ext hg ht

theorem W_not_mem_Pset : W D.y D.Ts ∉ D.Pset := by
  intro h
  obtain ⟨hp, hpy⟩ := D.Pset_prime h
  have := prime_le_of_dvd_W (y := D.y) (Ts := D.Ts) hp dvd_rfl
  omega

theorem InU_nonempty (ℓ : D.Lab) : ∃ z, D.InU ℓ z := by
  classical
  let I := insert (W D.y D.Ts) D.Pset
  have hcop : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (id i).Coprime (id j) := by
    intro i hi j hj hij
    rcases mem_insert.1 hi with rfl | hi <;> rcases mem_insert.1 hj with rfl | hj
    · exact absurd rfl hij
    · exact (coprime_of_dvd_W (D.Pset_prime hj).1 (D.Pset_prime hj).2 dvd_rfl).symm
    · exact coprime_of_dvd_W (D.Pset_prime hi).1 (D.Pset_prime hi).2 dvd_rfl
    · exact (Nat.coprime_primes (D.Pset_prime hi).1 (D.Pset_prime hj).1).2 hij
  obtain ⟨r, hr⟩ := crt_finset I id (fun p => if p = W D.y D.Ts then 0 else (D.resAt ℓ p : ℤ)) hcop
  have hall := (hr r).1 (Int.ModEq.refl r)
  refine ⟨r, ?_, ?_⟩
  · have := hall (W D.y D.Ts) (mem_insert_self _ _)
    exact Int.modEq_zero_iff_dvd.1 (by simpa using this)
  · intro p hp
    have := hall p (mem_insert_of_mem hp)
    have hne : p ≠ W D.y D.Ts := fun h => D.W_not_mem_Pset (h ▸ hp)
    simpa [id, hne] using this

/-! ### Local consistency checks -/

/-- The sets of one or two primes on which consistency is imposed. -/
def Γs : Finset (Finset ℕ) :=
  insert {D.q0} ((univ.image fun i => ({D.q i} : Finset ℕ)) ∪
    (D.R.image fun p => ({p, D.q0} : Finset ℕ)) ∪
    ((D.R ×ˢ (univ : Finset (Fin D.J))).image fun pi => ({pi.1, D.q pi.2} : Finset ℕ)))

theorem mem_Γs {Γ : Finset ℕ} : Γ ∈ D.Γs ↔ Γ = {D.q0} ∨ (∃ i, Γ = {D.q i}) ∨
    (∃ p ∈ D.R, Γ = {p, D.q0}) ∨ (∃ p ∈ D.R, ∃ i, Γ = {p, D.q i}) := by
  simp only [Γs, mem_insert, mem_union, mem_image, mem_univ, true_and, mem_product]
  constructor
  · rintro (h | ((⟨i, hi⟩ | ⟨p, hp, h⟩) | ⟨⟨p, i⟩, ⟨hp, -⟩, h⟩))
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨i, hi.symm⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨p, hp, h.symm⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨p, hp, i, h.symm⟩))
  · rintro (h | ⟨i, hi⟩ | ⟨p, hp, h⟩ | ⟨p, hp, i, h⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl (Or.inl ⟨i, hi.symm⟩))
    · exact Or.inr (Or.inl (Or.inr ⟨p, hp, h.symm⟩))
    · exact Or.inr (Or.inr ⟨⟨p, i⟩, ⟨hp, trivial⟩, h.symm⟩)

theorem Γs_sub {Γ : Finset ℕ} (h : Γ ∈ D.Γs) : Γ ⊆ D.Pset := by
  intro p hp
  rcases D.mem_Γs.1 h with rfl | ⟨i, rfl⟩ | ⟨p', hp', rfl⟩ | ⟨p', hp', i, rfl⟩
  · rw [mem_singleton.1 hp]; exact D.mem_Pset.2 (Or.inl rfl)
  · rw [mem_singleton.1 hp]; exact D.mem_Pset.2 (Or.inr (Or.inl ⟨i, rfl⟩))
  · rcases mem_insert.1 hp with rfl | hp
    · exact D.mem_Pset.2 (Or.inr (Or.inr hp'))
    · rw [mem_singleton.1 hp]; exact D.mem_Pset.2 (Or.inl rfl)
  · rcases mem_insert.1 hp with rfl | hp
    · exact D.mem_Pset.2 (Or.inr (Or.inr hp'))
    · rw [mem_singleton.1 hp]; exact D.mem_Pset.2 (Or.inr (Or.inl ⟨i, rfl⟩))

theorem Γs_nonempty {Γ : Finset ℕ} (h : Γ ∈ D.Γs) : Γ.Nonempty := by
  rcases D.mem_Γs.1 h with rfl | ⟨i, rfl⟩ | ⟨p', hp', rfl⟩ | ⟨p', hp', i, rfl⟩ <;> simp

theorem Γs_prod_le {Γ : Finset ℕ} (h : Γ ∈ D.Γs) : ∏ p ∈ Γ, p ≤ D.Dmax := by
  rcases D.mem_Γs.1 h with rfl | ⟨i, rfl⟩ | ⟨p', hp', rfl⟩ | ⟨p', hp', i, rfl⟩
  · simpa using D.hDq0
  · simpa using D.hDq i
  · rw [prod_insert (by simpa using (D.hR p' hp').2.2.1), prod_singleton]; exact D.hDp0 p' hp'
  · rw [prod_insert (by simpa using (D.hR p' hp').2.2.2 i), prod_singleton]
    exact D.hDpq p' hp' i

theorem Γs_prime {Γ : Finset ℕ} (h : Γ ∈ D.Γs) : ∀ p ∈ Γ, p.Prime ∧ D.y < p :=
  fun _ hp => D.Pset_prime (D.Γs_sub h hp)

/-- The residue `z` is consistent on the primes of `Γ`. -/
def allowed (Γ : Finset ℕ) (z : ℤ) : Prop := ∃ ℓ : D.Lab, ∀ p ∈ Γ, z ≡ D.resAt ℓ p [ZMOD p]

theorem allowed_congr {Γ : Finset ℕ} {z c : ℤ} (h : z ≡ c [ZMOD ((∏ p ∈ Γ, p : ℕ) : ℤ)]) :
    D.allowed Γ z ↔ D.allowed Γ c := by
  have hp : ∀ p ∈ Γ, z ≡ c [ZMOD p] := fun p hp =>
    Int.ModEq.of_dvd (Int.natCast_dvd_natCast.2 (dvd_prod_of_mem _ hp)) h
  constructor
  · rintro ⟨ℓ, hℓ⟩; exact ⟨ℓ, fun p h' => (hp p h').symm.trans (hℓ p h')⟩
  · rintro ⟨ℓ, hℓ⟩; exact ⟨ℓ, fun p h' => (hp p h').trans (hℓ p h')⟩

theorem mem_Γs_q0 : ({D.q0} : Finset ℕ) ∈ D.Γs := D.mem_Γs.2 (Or.inl rfl)
theorem mem_Γs_q (i : Fin D.J) : ({D.q i} : Finset ℕ) ∈ D.Γs :=
  D.mem_Γs.2 (Or.inr (Or.inl ⟨i, rfl⟩))
theorem mem_Γs_pq0 {p : ℕ} (hp : p ∈ D.R) : ({p, D.q0} : Finset ℕ) ∈ D.Γs :=
  D.mem_Γs.2 (Or.inr (Or.inr (Or.inl ⟨p, hp, rfl⟩)))
theorem mem_Γs_pq {p : ℕ} (hp : p ∈ D.R) (i : Fin D.J) : ({p, D.q i} : Finset ℕ) ∈ D.Γs :=
  D.mem_Γs.2 (Or.inr (Or.inr (Or.inr ⟨p, hp, i, rfl⟩)))

/-- Local consistency on all the pairs implies a global label. -/
theorem local_global {z : ℤ} (hW : (W D.y D.Ts : ℤ) ∣ z)
    (hall : ∀ Γ ∈ D.Γs, D.allowed Γ z) : ∃ ℓ, D.InU ℓ z := by
  classical
  obtain ⟨ℓ0, h0⟩ := hall _ D.mem_Γs_q0
  have hq0' := h0 D.q0 (mem_singleton_self _)
  have hi : ∀ i, ∃ ℓi : D.Lab, z ≡ D.resAt ℓi (D.q i) [ZMOD D.q i] := fun i => by
    obtain ⟨ℓi, hi⟩ := hall _ (D.mem_Γs_q i)
    exact ⟨ℓi, hi _ (mem_singleton_self _)⟩
  choose ℓs hℓs using hi
  let ℓ : D.Lab := (ℓ0.1, fun i => (ℓs i).2 i)
  refine ⟨ℓ, hW, ?_⟩
  intro p hp
  rcases D.mem_Pset.1 hp with rfl | ⟨i, rfl⟩ | hpR
  · rw [resAt_q0]; rw [resAt_q0] at hq0'; exact hq0'
  · rw [resAt_q]; have := hℓs i; rw [resAt_q] at this; exact this
  · obtain ⟨ℓ1, h1⟩ := hall _ (D.mem_Γs_pq0 hpR)
    have h1p := h1 p (by simp)
    have h1q := h1 D.q0 (by simp)
    have hg : ℓ1.1 = ℓ0.1 := by
      rw [resAt_q0] at h1q hq0'
      exact Fin.ext (modEq_unique (ℓ1.1.isLt.trans D.hG) (ℓ0.1.isLt.trans D.hG) h1q hq0')
    have hblk : ∀ i, D.A p (ℓ1.2 i) = D.A p ((ℓs i).2 i) := by
      intro i
      obtain ⟨ℓ2, h2⟩ := hall _ (D.mem_Γs_pq hpR i)
      have h2p := h2 p (by simp)
      have h2q := h2 (D.q i) (by simp)
      have ht : ℓ2.2 i = (ℓs i).2 i := by
        have := hℓs i
        rw [resAt_q] at h2q this
        exact codeB_inj (modEq_unique ((codeB_lt _).trans_le (D.hq i).2.2.2)
          ((codeB_lt _).trans_le (D.hq i).2.2.2) h2q this)
      have heq : D.resAt ℓ1 p = D.resAt ℓ2 p :=
        modEq_unique (D.resAt_lt ℓ1 hp) (D.resAt_lt ℓ2 hp) h1p h2p
      rw [D.resAt_R ℓ1 hpR, D.resAt_R ℓ2 hpR] at heq
      have hb1 := D.bit_le p ℓ1.1
      have hb2 := D.bit_le p ℓ2.1
      have hc : codeRows (fun i => D.A p (ℓ1.2 i)) = codeRows (fun i => D.A p (ℓ2.2 i)) := by
        omega
      have := congrFun (codeRows_inj hc) i
      rw [this, ht]
    have : D.resAt ℓ1 p = D.resAt ℓ p := by
      rw [D.resAt_R ℓ1 hpR, D.resAt_R ℓ hpR, hg]
      congr 2
      congr 1
      funext i
      exact hblk i
    rw [← this]
    exact h1p

/-! ### Main classes -/

/-- The class assigned to the main modulus `n` with label `ℓ`. -/
def mainClass (n : ℕ) (ℓ : D.Lab) (z : ℤ) : Prop :=
  (D.s n : ℤ) ∣ z ∧ ∀ p ∈ D.P n, z ≡ D.resAt ℓ p [ZMOD p]

theorem crt_main {n s0 : ℕ} {P0 : Finset ℕ} (hn : n = s0 * ∏ p ∈ P0, p)
    (hs : s0 ∣ W D.y D.Ts) (hP : P0 ⊆ D.R) (c : ℕ → ℤ) :
    ∃ r : ℤ, ∀ z, z ≡ r [ZMOD (n : ℤ)] ↔ (s0 : ℤ) ∣ z ∧ ∀ p ∈ P0, z ≡ c p [ZMOD p] := by
  subst hn
  have hPp : ∀ p ∈ P0, p.Prime ∧ D.y < p := fun p hp =>
    ⟨(D.hR p (hP hp)).1, (D.hR p (hP hp)).2.1⟩
  obtain ⟨r1, hr1⟩ := crt_finset P0 id c (fun i hi j hj hij =>
    (Nat.coprime_primes (hPp i hi).1 (hPp j hj).1).2 hij)
  have hcop : s0.Coprime (∏ p ∈ P0, p) := (coprime_prod_of_dvd_W P0 hPp hs).symm
  obtain ⟨r, hr⟩ := crt2 hcop 0 r1
  refine ⟨r, fun z => ?_⟩
  rw [hr, Int.modEq_zero_iff_dvd]
  simp only [id] at hr1
  rw [hr1]

open Classical in
/-- A residue representing `mainClass n ℓ`. -/
noncomputable def resM (n : ℕ) (ℓ : D.Lab) : ℤ :=
  if h : ∃ r : ℤ, ∀ z, z ≡ r [ZMOD (n : ℤ)] ↔ D.mainClass n ℓ z then Classical.choose h else 0

theorem resM_spec (g : Fin D.G) (w : Words D.J D.b) (ℓ : D.Lab) (z : ℤ) :
    z ≡ D.resM (D.μ g w) ℓ [ZMOD (D.μ g w : ℤ)] ↔ D.mainClass (D.μ g w) ℓ z := by
  classical
  have hex : ∃ r : ℤ, ∀ z, z ≡ r [ZMOD (D.μ g w : ℤ)] ↔ D.mainClass (D.μ g w) ℓ z :=
    D.crt_main (D.hdecomp g w) (D.hsW g w) (D.hPR g w) _
  unfold resM
  rw [difPos hex]
  exact Classical.choose_spec hex z

theorem mainClass_of_InU (g : Fin D.G) (w : Words D.J D.b) {ℓ : D.Lab} {z : ℤ}
    (h : D.InU ℓ z) : D.mainClass (D.μ g w) ℓ z := by
  refine ⟨(Int.natCast_dvd_natCast.2 (D.hsW g w)).trans h.1, fun p hp => h.2 p ?_⟩
  exact D.mem_Pset.2 (Or.inr (Or.inr (D.hPR g w hp)))

theorem eq_of_InU_mainClass (g : Fin D.G) (w : Words D.J D.b) (t : Words D.J D.b)
    {ℓ' : D.Lab} {z : ℤ} (h : D.InU ℓ' z) (hm : D.mainClass (D.μ g w) (g, t) z) :
    ℓ' = (g, t) := by
  classical
  have hres : ∀ p ∈ D.P (D.μ g w), D.resAt ℓ' p = D.resAt (g, t) p := by
    intro p hp
    have hpP : p ∈ D.Pset := D.mem_Pset.2 (Or.inr (Or.inr (D.hPR g w hp)))
    exact modEq_unique (D.resAt_lt _ hpP) (D.resAt_lt _ hpP) (h.2 p hpP) (hm.2 p hp)
  have hsplit : ∀ p ∈ D.P (D.μ g w), D.bit p ℓ'.1 = D.bit p g ∧
      ∀ i, D.A p (ℓ'.2 i) = D.A p (t i) := by
    intro p hp
    have := hres p hp
    rw [D.resAt_R _ (D.hPR g w hp), D.resAt_R _ (D.hPR g w hp)] at this
    have hb1 := D.bit_le p ℓ'.1
    have hb2 := D.bit_le p g
    have hb : D.bit p ℓ'.1 = D.bit p g := by
      simp only at this; omega
    refine ⟨hb, fun i => ?_⟩
    have hc : codeRows (fun i => D.A p (ℓ'.2 i)) = codeRows (fun i => D.A p (t i)) := by
      simp only at this; omega
    exact congrFun (codeRows_inj hc) i
  have hkey := D.hkey g w
  have hbit1 : D.bit (D.key (D.μ g w)) g = 1 := by
    unfold bit; rw [ifPos ⟨w, rfl⟩]
  have hg : ℓ'.1 = g := by
    have h1 := (hsplit _ hkey).1
    rw [hbit1] at h1
    unfold bit at h1
    split_ifs at h1 with hh
    obtain ⟨w', hw'⟩ := hh
    exact D.hkeysep _ _ _ _ hw'
  have ht : ℓ'.2 = t := by
    funext i
    apply D.hrows g w
    intro p hp j hj
    have := congrFun ((hsplit p hp).2 i) ⟨j, hj⟩
    exact this
  exact Prod.ext hg ht

/-! ### Auxiliary classes -/

/-- Forbidden residues modulo `∏ Γ`. -/
noncomputable def Forb (Γ : Finset ℕ) : Finset ℕ := by
  classical
  exact (range (∏ p ∈ Γ, p)).filter (fun c => ¬ D.allowed Γ (c : ℤ))

theorem mem_Forb {Γ : Finset ℕ} {c : ℕ} :
    c ∈ D.Forb Γ ↔ c < ∏ p ∈ Γ, p ∧ ¬ D.allowed Γ (c : ℤ) := by
  classical
  unfold Forb; simp

/-- The `c`-th smallest element of the divisor supply. -/
noncomputable def δ (c : ℕ) : ℕ :=
  if h : c < D.Dv.card then D.Dv.orderEmbOfFin rfl ⟨c, h⟩ else 1

theorem δ_mem {c : ℕ} (h : c < D.Dv.card) : D.δ c ∈ D.Dv := by
  unfold δ; rw [difPos h]; exact Finset.orderEmbOfFin_mem _ _ _

theorem δ_inj {c c' : ℕ} (h : c < D.Dv.card) (h' : c' < D.Dv.card) (he : D.δ c = D.δ c') :
    c = c' := by
  unfold δ at he
  rw [difPos h, difPos h'] at he
  have := (D.Dv.orderEmbOfFin rfl).injective he
  exact congrArg Fin.val this

/-- Auxiliary indices `(Γ, c)`. -/
noncomputable def IA : Finset (Finset ℕ × ℕ) :=
  D.Γs.biUnion fun Γ => (D.Forb Γ).image fun c => (Γ, c)

theorem mem_IA {i : Finset ℕ × ℕ} : i ∈ D.IA ↔ i.1 ∈ D.Γs ∧ i.2 ∈ D.Forb i.1 := by
  obtain ⟨Γ, c⟩ := i
  simp only [IA, mem_biUnion, mem_image]
  constructor
  · rintro ⟨Γ', hΓ', c', hc', h⟩
    cases h
    exact ⟨hΓ', hc'⟩
  · rintro ⟨h1, h2⟩; exact ⟨Γ, h1, c, h2, rfl⟩

theorem IA_lt {i : Finset ℕ × ℕ} (hi : i ∈ D.IA) : i.2 < D.Dv.card := by
  obtain ⟨h1, h2⟩ := D.mem_IA.1 hi
  have := (D.mem_Forb.1 h2).1
  have := D.Γs_prod_le h1
  have := D.hDvcard
  omega

theorem IA_δ_dvd {i : Finset ℕ × ℕ} (hi : i ∈ D.IA) : D.δ i.2 ∣ W D.y D.Ts :=
  D.hDv _ (D.δ_mem (D.IA_lt hi))

/-- The auxiliary modulus `(∏ Γ) · δ c`. -/
noncomputable def modA (i : Finset ℕ × ℕ) : ℕ := (∏ p ∈ i.1, p) * D.δ i.2

/-- The auxiliary class: `z ≡ c (mod ∏ Γ)` and `δ c ∣ z`. -/
def InA (i : Finset ℕ × ℕ) (z : ℤ) : Prop :=
  z ≡ (i.2 : ℤ) [ZMOD ((∏ p ∈ i.1, p : ℕ) : ℤ)] ∧ (D.δ i.2 : ℤ) ∣ z

open Classical in
noncomputable def resA (i : Finset ℕ × ℕ) : ℤ :=
  if h : (∏ p ∈ i.1, p).Coprime (D.δ i.2) then Classical.choose (crt2 h (i.2 : ℤ) 0) else 0

theorem resA_spec {i : Finset ℕ × ℕ} (hi : i ∈ D.IA) (z : ℤ) :
    z ≡ D.resA i [ZMOD (D.modA i : ℤ)] ↔ D.InA i z := by
  have h : (∏ p ∈ i.1, p).Coprime (D.δ i.2) :=
    coprime_prod_of_dvd_W _ (D.Γs_prime (D.mem_IA.1 hi).1) (D.IA_δ_dvd hi)
  unfold resA
  rw [difPos h]
  have := Classical.choose_spec (crt2 h (i.2 : ℤ) 0) z
  unfold modA InA
  rw [this, Int.modEq_zero_iff_dvd]

theorem not_InU_of_InA {i : Finset ℕ × ℕ} (hi : i ∈ D.IA) {z : ℤ} (hz : D.InA i z)
    (ℓ : D.Lab) : ¬ D.InU ℓ z := by
  intro hU
  obtain ⟨h1, h2⟩ := D.mem_IA.1 hi
  have hall : D.allowed i.1 z := ⟨ℓ, fun p hp => hU.2 p (D.Γs_sub h1 hp)⟩
  exact (D.mem_Forb.1 h2).2 ((D.allowed_congr hz.1).1 hall)

theorem exists_InA {z : ℤ} (hW : (W D.y D.Ts : ℤ) ∣ z) (hU : ∀ ℓ, ¬ D.InU ℓ z) :
    ∃ i ∈ D.IA, D.InA i z := by
  have : ¬ ∀ Γ ∈ D.Γs, D.allowed Γ z := by
    intro hall
    obtain ⟨ℓ, hℓ⟩ := D.local_global hW hall
    exact hU ℓ hℓ
  push Not at this
  obtain ⟨Γ, hΓ, hna⟩ := this
  have hpos : (0 : ℤ) < ((∏ p ∈ Γ, p : ℕ) : ℤ) := by
    have : 0 < ∏ p ∈ Γ, p := prod_pos fun p hp => ((D.Γs_prime hΓ) p hp).1.pos
    exact_mod_cast this
  set c := (z % ((∏ p ∈ Γ, p : ℕ) : ℤ)).toNat with hcdef
  have hc : (c : ℤ) = z % ((∏ p ∈ Γ, p : ℕ) : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne')
  have hzc : z ≡ (c : ℤ) [ZMOD ((∏ p ∈ Γ, p : ℕ) : ℤ)] := by
    rw [hc]; exact (Int.mod_modEq _ _).symm
  have hclt : c < ∏ p ∈ Γ, p := by
    have := Int.emod_lt_of_pos z hpos
    omega
  refine ⟨(Γ, c), D.mem_IA.2 ⟨hΓ, D.mem_Forb.2 ⟨hclt, fun h => hna ((D.allowed_congr hzc).2 h)⟩⟩,
    hzc, ?_⟩
  have hi : (Γ, c) ∈ D.IA :=
    D.mem_IA.2 ⟨hΓ, D.mem_Forb.2 ⟨hclt, fun h => hna ((D.allowed_congr hzc).2 h)⟩⟩
  exact (Int.natCast_dvd_natCast.2 (D.IA_δ_dvd hi)).trans hW

theorem prod_inj_Γs {Γ Γ' : Finset ℕ} (h : Γ ∈ D.Γs) (h' : Γ' ∈ D.Γs)
    (he : ∏ p ∈ Γ, p = ∏ p ∈ Γ', p) : Γ = Γ' := by
  rw [← Nat.primeFactors_prod (fun p hp => (D.Γs_prime h p hp).1),
    ← Nat.primeFactors_prod (fun p hp => (D.Γs_prime h' p hp).1), he]

theorem modA_injOn : Set.InjOn D.modA D.IA := by
  rintro ⟨Γ, c⟩ hi ⟨Γ', c'⟩ hi' he
  simp only [modA] at he
  have h1 := (D.mem_IA.1 hi).1
  have h1' := (D.mem_IA.1 hi').1
  have hd := D.IA_δ_dvd hi
  have hd' := D.IA_δ_dvd hi'
  simp only at h1 h1' hd hd'
  have hc1 : (∏ p ∈ Γ, p).Coprime (D.δ c') := coprime_prod_of_dvd_W _ (D.Γs_prime h1) hd'
  have hc2 : (∏ p ∈ Γ', p).Coprime (D.δ c) := coprime_prod_of_dvd_W _ (D.Γs_prime h1') hd
  have hdv1 : ∏ p ∈ Γ, p ∣ ∏ p ∈ Γ', p :=
    hc1.dvd_of_dvd_mul_right (he ▸ dvd_mul_right _ _)
  have hdv2 : ∏ p ∈ Γ', p ∣ ∏ p ∈ Γ, p :=
    hc2.dvd_of_dvd_mul_right (he.symm ▸ dvd_mul_right _ _)
  have hprod := Nat.dvd_antisymm hdv1 hdv2
  have hΓ := D.prod_inj_Γs h1 h1' hprod
  subst hΓ
  have hpos : 0 < ∏ p ∈ Γ, p := prod_pos fun p hp => ((D.Γs_prime h1) p hp).1.pos
  have hδ : D.δ c = D.δ c' := Nat.eq_of_mul_eq_mul_left hpos he
  have := D.δ_inj (D.IA_lt hi) (D.IA_lt hi') hδ
  simp only at this
  rw [this]

theorem modA_bounds {i : Finset ℕ × ℕ} (hi : i ∈ D.IA) :
    2 ≤ D.modA i ∧ D.modA i ≤ D.Dmax * D.Tdiv ∧ ∃ p, p.Prime ∧ D.y < p ∧ p ∣ D.modA i := by
  have h1 := (D.mem_IA.1 hi).1
  have hd := D.IA_δ_dvd hi
  have hdpos : 0 < D.δ i.2 := Nat.pos_of_dvd_of_pos hd (W_pos _ _)
  obtain ⟨p, hp⟩ := D.Γs_nonempty h1
  have hpp := D.Γs_prime h1 p hp
  have hdvd : p ∣ ∏ q ∈ i.1, q := dvd_prod_of_mem _ hp
  have hle : p ≤ ∏ q ∈ i.1, q := Nat.le_of_dvd (prod_pos fun q hq => ((D.Γs_prime h1) q hq).1.pos) hdvd
  refine ⟨?_, ?_, p, hpp.1, hpp.2, dvd_mul_of_dvd_left hdvd _⟩
  · unfold modA
    have := hpp.1.two_le
    calc 2 ≤ ∏ q ∈ i.1, q := by omega
      _ = (∏ q ∈ i.1, q) * 1 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hdpos
  · unfold modA
    exact Nat.mul_le_mul (D.Γs_prod_le h1) (D.hDvle _ (D.δ_mem (D.IA_lt hi)))

/-! ### Assembling the systems -/

/-- Index type of all classes. -/
abbrev Idx : Type := (ℕ × ℕ × ℕ) ⊕ ((Finset ℕ × ℕ) ⊕ (Fin D.G × Words D.J D.b))

noncomputable def Iall : Finset D.Idx := (IW D.y D.Ts).disjSum (D.IA.disjSum univ)

noncomputable def md : D.Idx → ℕ := Sum.elim modW (Sum.elim D.modA (fun gw => D.μ gw.1 gw.2))

/-- Choice of a permutation of the words in every group. -/
abbrev Choice : Type := Fin D.G → Equiv.Perm (Words D.J D.b)

noncomputable def rs (σ : D.Choice) : D.Idx → ℤ :=
  Sum.elim resW (Sum.elim D.resA (fun gw => D.resM (D.μ gw.1 gw.2) (gw.1, σ gw.1 gw.2)))

open Classical in
noncomputable def core : Finset D.Idx :=
  univ.image fun gw => Sum.inr (Sum.inr gw)

theorem core_sub : D.core ⊆ D.Iall := by
  classical
  intro i hi
  rw [core, mem_image] at hi
  obtain ⟨gw, -, rfl⟩ := hi
  exact inr_mem_disjSum.2 (inr_mem_disjSum.2 (mem_univ _))

theorem md_injOn : Set.InjOn D.md D.Iall := by
  have hWb := fun {t} (ht : t ∈ IW D.y D.Ts) => modW_bounds ht
  intro i hi j hj he
  rw [mem_coe] at hi hj
  rcases i with t | i | gw <;> rcases j with t' | i' | gw' <;>
    simp only [Iall, inl_mem_disjSum, inr_mem_disjSum, mem_univ] at hi hj
  · simp only [md, Sum.elim_inl] at he

    rw [modW_injOn D.y D.Ts hi hj he]
  ·
    simp only [md, Sum.elim_inl, Sum.elim_inr] at he
    obtain ⟨p, hp, hpy, hpd⟩ := (D.modA_bounds hj).2.2
    have := (hWb hi).2.2 p hp (he ▸ hpd)
    omega
  ·
    simp only [md, Sum.elim_inl, Sum.elim_inr] at he
    have := (hWb hi).2.1
    have := D.hμL gw'.1 gw'.2
    have := D.hWL
    omega
  ·
    simp only [md, Sum.elim_inl, Sum.elim_inr] at he
    obtain ⟨p, hp, hpy, hpd⟩ := (D.modA_bounds hi).2.2
    have := (hWb hj).2.2 p hp (he.symm ▸ hpd)
    omega
  ·
    simp only [md, Sum.elim_inl, Sum.elim_inr] at he
    rw [D.modA_injOn hi hj he]
  ·
    simp only [md, Sum.elim_inl, Sum.elim_inr] at he
    have := (D.modA_bounds hi).2.1
    have := D.hμL gw'.1 gw'.2
    have := D.hauxL
    omega
  ·
    simp only [md, Sum.elim_inl, Sum.elim_inr] at he
    have := (hWb hj).2.1
    have := D.hμL gw.1 gw.2
    have := D.hWL
    omega
  ·
    simp only [md, Sum.elim_inl, Sum.elim_inr] at he
    have := (D.modA_bounds hj).2.1
    have := D.hμL gw.1 gw.2
    have := D.hauxL
    omega
  · simp only [md, Sum.elim_inl, Sum.elim_inr] at he
    obtain ⟨h1, h2⟩ := D.hμinj _ _ _ _ he
    rw [Prod.ext h1 h2]

theorem md_range : ∀ i ∈ D.Iall, D.md i ∈ Finset.Icc 2 x := by
  intro i hi
  rw [Finset.mem_Icc]
  rcases i with t | i | gw <;>
    simp only [Iall, inl_mem_disjSum, inr_mem_disjSum, mem_univ] at hi
  · have := modW_bounds hi
    have := D.hWL
    have := D.hLx
    simp only [md, Sum.elim_inl]
    omega
  · have := D.modA_bounds hi
    have := D.hauxL
    have := D.hLx
    simp only [md, Sum.elim_inr, Sum.elim_inl]
    omega
  · have := D.hμL gw.1 gw.2
    have := D.hμx gw.1 gw.2
    have := D.hL2
    simp only [md, Sum.elim_inr]
    omega

/-- **The construction for fixed data.**  Every choice of permutations yields a
covering system all of whose assigned classes are essential; distinct choices
give distinct minimal systems. -/
theorem lower_bounds :
    Nat.factorial (Fintype.card (Words D.J D.b)) ^ D.G ≤ F x ∧
      D.G * Fintype.card (Words D.J D.b) ≤ k x := by
  classical
  have hres := assemble (x := x) (C := D.Choice) D.Iall D.core D.md D.rs D.core_sub D.md_injOn
    D.md_range
    (by
      intro σ z
      by_cases hW : (W D.y D.Ts : ℤ) ∣ z
      · by_cases hU : ∃ ℓ, D.InU ℓ z
        · obtain ⟨⟨g, t⟩, hℓ⟩ := hU
          refine ⟨Sum.inr (Sum.inr (g, (σ g).symm t)), by simp [Iall], ?_⟩
          simp only [md, rs, Sum.elim_inr]
          rw [D.resM_spec]
          have := D.mainClass_of_InU g ((σ g).symm t) hℓ
          simpa using this
        · push Not at hU
          obtain ⟨i, hi, hz⟩ := D.exists_InA hW hU
          refine ⟨Sum.inr (Sum.inl i), by simp [Iall, hi], ?_⟩
          simp only [md, rs, Sum.elim_inr, Sum.elim_inl]
          exact (D.resA_spec hi z).2 hz
      · obtain ⟨t, ht, hz⟩ := exists_InW D.hyTs hW
        refine ⟨Sum.inl t, by simp [Iall, ht], ?_⟩
        simp only [md, rs, Sum.elim_inl]
        exact (resW_spec ht z).2 hz)
    (by
      intro σ i hi
      rw [core, mem_image] at hi
      obtain ⟨⟨g, w⟩, -, rfl⟩ := hi
      obtain ⟨z, hz⟩ := D.InU_nonempty (g, σ g w)
      refine ⟨z, ?_, ?_⟩
      · simp only [md, rs, Sum.elim_inr]
        rw [D.resM_spec]
        exact D.mainClass_of_InU g w hz
      · intro j hj hzj
        rcases j with t | i | ⟨g', w'⟩ <;>
          simp only [Iall, inl_mem_disjSum, inr_mem_disjSum, mem_univ] at hj
        · simp only [md, rs, Sum.elim_inl] at hzj
          exact absurd ((resW_spec hj z).1 hzj) (not_InW_of_dvd hj hz.1)
        · simp only [md, rs, Sum.elim_inr, Sum.elim_inl] at hzj
          exact absurd hz (D.not_InU_of_InA hj ((D.resA_spec hj z).1 hzj) _)
        · simp only [md, rs, Sum.elim_inr] at hzj
          rw [D.resM_spec] at hzj
          have := D.eq_of_InU_mainClass g' w' _ hz hzj
          simp only [Prod.mk.injEq] at this
          obtain ⟨rfl, h2⟩ := this
          rw [(σ g).injective h2])
    (by
      intro σ σ' hne
      have : ∃ g, σ g ≠ σ' g := by
        by_contra h; push Not at h; exact hne (funext h)
      obtain ⟨g, hg⟩ := this
      have : ∃ w, σ g w ≠ σ' g w := by
        by_contra h; push Not at h; exact hg (Equiv.ext h)
      obtain ⟨w, hw⟩ := this
      refine ⟨Sum.inr (Sum.inr (g, w)), by rw [core, mem_image]; exact ⟨(g, w), mem_univ _, rfl⟩, ?_⟩
      simp only [md, rs, Sum.elim_inr]
      intro hcon
      obtain ⟨z, hz⟩ := D.InU_nonempty (g, σ g w)
      have h1 : z ≡ D.resM (D.μ g w) (g, σ g w) [ZMOD (D.μ g w : ℤ)] :=
        (D.resM_spec g w _ z).2 (D.mainClass_of_InU g w hz)
      have h2 := (D.resM_spec g w _ z).1 (h1.trans hcon)
      have := D.eq_of_InU_mainClass g w _ hz h2
      simp only [Prod.mk.injEq, true_and] at this
      exact hw this)
  constructor
  · have := hres.1
    simpa [Choice, Fintype.card_perm, Fintype.card_fun] using this
  · have := hres.2
    rw [core, card_image_of_injective _ (fun a b h => by simpa using h), card_univ,
      Fintype.card_prod, Fintype.card_fin] at this
    exact this

end Data

end Erdos1188CoveringSystems
end SolE1188File2

section SolE1188File3

/-!
# Two combinatorial steps of the construction

* `exists_good_rows` (Section 4): for any finite family of row sets each of
  size at least `b + σ`, some assignment of binary rows of length `b` makes
  the joint linear map injective on all but a `2^{-σ}` fraction of the family.
  This is the averaging (first moment) argument over all assignments.
* `grouping` (Section 5): a finite set whose fibres under a key map have at
  most `K` elements can be split into groups of exactly `M` elements with
  pairwise disjoint key sets, losing at most `M` plus `K` per group.
-/

set_option linter.unusedSimpArgs false

namespace Erdos1188CoveringSystems

open Finset

/-! ### Kernels of linear functionals over `𝔽₂` -/

theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

theorem dot_add_single {b : ℕ} (u v : Fin b → ZMod 2) (i : Fin b) :
    dot (u + Pi.single i 1) v = dot u v + v i := by
  unfold dot
  simp only [Pi.add_apply, add_mul, sum_add_distrib]
  congr 1
  simp [Pi.single_apply]

theorem card_ker_mul_two {b : ℕ} {v : Fin b → ZMod 2} (hv : v ≠ 0) :
    (univ.filter fun u : Fin b → ZMod 2 => dot u v = 0).card * 2 = 2 ^ b := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra h; push Not at h; exact hv (funext h)
  have hvi : v i = 1 := (zmod2_cases (v i)).resolve_left hi
  set K := univ.filter fun u : Fin b → ZMod 2 => dot u v = 0
  set K' := univ.filter fun u : Fin b → ZMod 2 => ¬ dot u v = 0
  have hinv : ∀ u : Fin b → ZMod 2, u + Pi.single i 1 + Pi.single i 1 = u := by
    intro u
    rw [add_assoc]
    have : (Pi.single i (1 : ZMod 2) : Fin b → ZMod 2) + Pi.single i 1 = 0 := by
      rw [← Pi.single_add]; simp [show (1 : ZMod 2) + 1 = 0 from rfl]
    rw [this, add_zero]
  have hcard : K.card = K'.card := by
    apply card_nbij' (fun u => u + Pi.single i 1) (fun u => u + Pi.single i 1)
    · intro u hu
      have hu' : dot u v = 0 := by simpa [K] using hu
      simp only [K', coe_filter, mem_univ, true_and]
      show ¬ dot (u + Pi.single i 1) v = 0
      rw [dot_add_single, hu', hvi]; decide
    · intro u hu
      have hu' : ¬ dot u v = 0 := by simpa [K'] using hu
      simp only [K, coe_filter, mem_univ, true_and]
      show dot (u + Pi.single i 1) v = 0
      rw [dot_add_single, hvi]
      rcases zmod2_cases (dot u v) with h | h
      · exact absurd h hu'
      · rw [h]; rfl
    · intro u _; exact hinv u
    · intro u _; exact hinv u
  have htot : K.card + K'.card = 2 ^ b := by
    rw [card_filter_add_card_filter_not]
    simp [Fintype.card_fun, ZMod.card]
  omega

/-! ### Averaging over binary rows -/

theorem exists_good_rows {β : Type*} [DecidableEq β] (S : Finset β) (b : ℕ) (E : Finset ℕ)
    (rows : ℕ → Finset β) (hrows : ∀ n ∈ E, rows n ⊆ S) (σ0 : ℕ)
    (hcnt : ∀ n ∈ E, b + σ0 ≤ (rows n).card) :
    ∃ ρ : β → Fin b → ZMod 2,
      (E.filter (fun n => ∃ v : Fin b → ZMod 2, v ≠ 0 ∧ ∀ r ∈ rows n, dot (ρ r) v = 0)).card *
        2 ^ σ0 ≤ E.card := by
  classical
  let Ω := S → (Fin b → ZMod 2)
  let toρ : Ω → β → Fin b → ZMod 2 := fun f r => if h : r ∈ S then f ⟨r, h⟩ else 0
  let bad : Ω → ℕ → Prop := fun f n =>
    ∃ v : Fin b → ZMod 2, v ≠ 0 ∧ ∀ r ∈ rows n, dot (toρ f r) v = 0
  have hΩ : Fintype.card Ω = (2 ^ b) ^ S.card := by
    simp [Ω, Fintype.card_fun, ZMod.card]
  -- the number of assignments killing a fixed nonzero vector
  have hgood : ∀ n ∈ E, ∀ v : Fin b → ZMod 2, v ≠ 0 →
      (univ.filter fun f : Ω => ∀ r ∈ rows n, dot (toρ f r) v = 0).card * 2 ^ (rows n).card =
        Fintype.card Ω := by
    intro n hn v hv
    set R := rows n
    set Kv := univ.filter fun u : Fin b → ZMod 2 => dot u v = 0
    let t : S → Finset (Fin b → ZMod 2) := fun s => if s.1 ∈ R then Kv else univ
    have hset : (univ.filter fun f : Ω => ∀ r ∈ R, dot (toρ f r) v = 0) = Fintype.piFinset t := by
      ext f
      simp only [mem_filter, mem_univ, true_and]
      rw [Fintype.mem_piFinset]
      simp only [t]
      constructor
      · intro h s
        split_ifs with hs
        · have := h s.1 hs
          simp only [toρ, difPos s.2] at this
          simpa [Kv] using this
        · exact mem_univ _
      · intro h r hr
        have hrS : r ∈ S := hrows n hn hr
        have := h ⟨r, hrS⟩
        rw [ifPos hr] at this
        simp only [toρ, difPos hrS]
        simpa [Kv] using this
    rw [hset, Fintype.card_piFinset]
    have hprod : ∏ s, (t s).card =
        (∏ s ∈ univ.filter (fun s : S => s.1 ∈ R), Kv.card) *
          ∏ s ∈ univ.filter (fun s : S => ¬ s.1 ∈ R), 2 ^ b := by
      rw [← prod_ite]
      apply prod_congr rfl
      intro s _
      simp only [t]
      split_ifs <;> simp [Fintype.card_fun, ZMod.card]
    have hc1 : (univ.filter (fun s : S => s.1 ∈ R)).card = R.card := by
      have : univ.filter (fun s : S => s.1 ∈ R) = R.subtype (· ∈ S) := by
        ext s; simp
      rw [this, card_subtype]
      congr 1
      ext r
      simp only [mem_filter, and_iff_left_iff_imp]
      exact fun hr => hrows n hn hr
    have hc2 : (univ.filter (fun s : S => s.1 ∈ R)).card +
        (univ.filter (fun s : S => ¬ s.1 ∈ R)).card = S.card := by
      rw [card_filter_add_card_filter_not, card_univ, Fintype.card_coe]
    rw [hprod, prod_const, prod_const, hΩ, hc1]
    have hK := card_ker_mul_two hv
    rw [← hc2, hc1, pow_add]
    calc Kv.card ^ R.card * (2 ^ b) ^ (univ.filter (fun s : S => ¬ s.1 ∈ R)).card * 2 ^ R.card
        = (Kv.card * 2) ^ R.card * (2 ^ b) ^ (univ.filter (fun s : S => ¬ s.1 ∈ R)).card := by
          rw [mul_pow]; ring
      _ = _ := by rw [hK]
  -- per member bound
  have hper : ∀ n ∈ E, (univ.filter fun f : Ω => bad f n).card * 2 ^ σ0 ≤ Fintype.card Ω := by
    intro n hn
    have hsub : (univ.filter fun f : Ω => bad f n) ⊆
        (univ.erase (0 : Fin b → ZMod 2)).biUnion
          (fun v => univ.filter fun f : Ω => ∀ r ∈ rows n, dot (toρ f r) v = 0) := by
      intro f hf
      simp only [mem_filter, mem_univ, true_and, bad] at hf
      obtain ⟨v, hv, hf⟩ := hf
      simp only [mem_biUnion, mem_erase, mem_univ, and_true, mem_filter, true_and]
      exact ⟨v, hv, hf⟩
    have h1 := card_le_card hsub
    have h2 := card_biUnion_le (s := univ.erase (0 : Fin b → ZMod 2))
      (t := fun v => univ.filter fun f : Ω => ∀ r ∈ rows n, dot (toρ f r) v = 0)
    have h3 : (∑ v ∈ univ.erase (0 : Fin b → ZMod 2),
        (univ.filter fun f : Ω => ∀ r ∈ rows n, dot (toρ f r) v = 0).card) * 2 ^ (rows n).card ≤
        2 ^ b * Fintype.card Ω := by
      rw [sum_mul]
      calc ∑ v ∈ univ.erase (0 : Fin b → ZMod 2),
            (univ.filter fun f : Ω => ∀ r ∈ rows n, dot (toρ f r) v = 0).card * 2 ^ (rows n).card
          = ∑ v ∈ univ.erase (0 : Fin b → ZMod 2), Fintype.card Ω := by
            apply sum_congr rfl
            intro v hv
            exact hgood n hn v (mem_erase.1 hv).1
        _ = (univ.erase (0 : Fin b → ZMod 2)).card * Fintype.card Ω := by rw [sum_const, smul_eq_mul]
        _ ≤ 2 ^ b * Fintype.card Ω := by
            apply Nat.mul_le_mul_right
            calc (univ.erase (0 : Fin b → ZMod 2)).card ≤ (univ : Finset (Fin b → ZMod 2)).card :=
                  card_le_card (erase_subset _ _)
              _ = 2 ^ b := by simp [Fintype.card_fun, ZMod.card]
    have h4 : (univ.filter fun f : Ω => bad f n).card * 2 ^ (rows n).card ≤ 2 ^ b * Fintype.card Ω :=
      le_trans (Nat.mul_le_mul_right _ (h1.trans h2)) h3
    have h5 : 2 ^ b * 2 ^ σ0 ≤ 2 ^ (rows n).card := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (hcnt n hn)
    have h6 : (univ.filter fun f : Ω => bad f n).card * 2 ^ σ0 * 2 ^ b ≤
        Fintype.card Ω * 2 ^ b := by
      calc (univ.filter fun f : Ω => bad f n).card * 2 ^ σ0 * 2 ^ b
          = (univ.filter fun f : Ω => bad f n).card * (2 ^ b * 2 ^ σ0) := by ring
        _ ≤ (univ.filter fun f : Ω => bad f n).card * 2 ^ (rows n).card := Nat.mul_le_mul_left _ h5
        _ ≤ 2 ^ b * Fintype.card Ω := h4
        _ = Fintype.card Ω * 2 ^ b := by ring
    exact Nat.le_of_mul_le_mul_right h6 (by positivity)
  -- double counting
  have hsum : ∑ f : Ω, (E.filter fun n => bad f n).card * 2 ^ σ0 ≤
      ∑ _f : Ω, E.card := by
    rw [← sum_mul, sum_const, card_univ, smul_eq_mul]
    have : ∑ f : Ω, (E.filter fun n => bad f n).card =
        ∑ n ∈ E, (univ.filter fun f : Ω => bad f n).card := by
      simp only [card_filter]
      exact sum_comm
    rw [this, sum_mul]
    calc ∑ n ∈ E, (univ.filter fun f : Ω => bad f n).card * 2 ^ σ0
        ≤ ∑ _n ∈ E, Fintype.card Ω := sum_le_sum hper
      _ = Fintype.card Ω * E.card := by rw [sum_const, smul_eq_mul, mul_comm]
  obtain ⟨f, -, hf⟩ := exists_le_of_sum_le univ_nonempty hsum
  exact ⟨toρ f, hf⟩

/-! ### Grouping by keys -/

theorem exists_key_block (E : Finset ℕ) (key : ℕ → ℕ) (M K : ℕ) (hM : 0 < M)
    (hK : ∀ p, (E.filter (fun n => key n = p)).card ≤ K) :
    ∀ T : Finset ℕ, M ≤ (E.filter (fun n => key n ∈ T)).card →
      ∃ T' ⊆ T, M ≤ (E.filter (fun n => key n ∈ T')).card ∧
        (E.filter (fun n => key n ∈ T')).card ≤ M + K := by
  classical
  intro T
  induction T using Finset.induction_on with
  | empty => intro h; simp at h; omega
  | insert a T ha ih =>
    intro h
    by_cases hT : M ≤ (E.filter (fun n => key n ∈ T)).card
    · obtain ⟨T', hT', h1, h2⟩ := ih hT
      exact ⟨T', hT'.trans (subset_insert _ _), h1, h2⟩
    · refine ⟨insert a T, subset_refl _, h, ?_⟩
      have : E.filter (fun n => key n ∈ insert a T) =
          E.filter (fun n => key n = a) ∪ E.filter (fun n => key n ∈ T) := by
        ext n; simp only [mem_filter, mem_insert, mem_union]; tauto
      rw [this]
      have := card_union_le (E.filter (fun n => key n = a)) (E.filter (fun n => key n ∈ T))
      have := hK a
      omega

theorem grouping (M K : ℕ) (hM : 0 < M) (key : ℕ → ℕ) :
    ∀ E : Finset ℕ, (∀ p, (E.filter (fun n => key n = p)).card ≤ K) →
      ∃ (G : ℕ) (grp : Fin G → Finset ℕ), (∀ g, grp g ⊆ E ∧ (grp g).card = M) ∧
        (∀ g g' n n', n ∈ grp g → n' ∈ grp g' → key n = key n' → g = g') ∧
        E.card ≤ G * (M + K) + M := by
  classical
  intro E
  induction h : E.card using Nat.strong_induction_on generalizing E with
  | _ N ih =>
    intro hK
    by_cases hsmall : E.card < M
    · exact ⟨0, Fin.elim0, fun g => g.elim0, fun g => g.elim0, by omega⟩
    · push Not at hsmall
      have hall : E.filter (fun n => key n ∈ E.image key) = E := by
        ext n; simp only [mem_filter, mem_image, and_iff_left_iff_imp]; exact fun hn => ⟨n, hn, rfl⟩
      obtain ⟨T', -, h1, h2⟩ := exists_key_block E key M K hM hK (E.image key) (by rw [hall]; exact hsmall)
      set Sel := E.filter (fun n => key n ∈ T')
      obtain ⟨A, hA, hAc⟩ := exists_subset_card_eq h1
      set E' := E.filter (fun n => key n ∉ T')
      have hsplit : Sel.card + E'.card = E.card := card_filter_add_card_filter_not _
      have hlt : E'.card < N := by omega
      obtain ⟨G', grp', hg1, hg2, hg3⟩ := ih E'.card hlt E' rfl (fun p =>
        (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (hK p))
      refine ⟨G' + 1, Fin.cons A grp', ?_, ?_, ?_⟩
      · intro g
        refine Fin.cases ?_ (fun g => ?_) g
        · simp only [Fin.cons_zero]
          exact ⟨hA.trans (filter_subset _ _), hAc⟩
        · simp only [Fin.cons_succ]
          exact ⟨(hg1 g).1.trans (filter_subset _ _), (hg1 g).2⟩
      · intro g g' n n' hn hn' hkey
        have hA' : ∀ m ∈ A, key m ∈ T' := fun m hm => (mem_filter.1 (hA hm)).2
        have hE' : ∀ g, ∀ m ∈ grp' g, key m ∉ T' := fun g m hm => (mem_filter.1 ((hg1 g).1 hm)).2
        induction g using Fin.cases with
        | zero =>
          induction g' using Fin.cases with
          | zero => rfl
          | succ g' =>
            simp only [Fin.cons_zero, Fin.cons_succ] at hn hn'
            exact absurd (hkey ▸ hA' n hn) (hE' g' n' hn')
        | succ g =>
          induction g' using Fin.cases with
          | zero =>
            simp only [Fin.cons_zero, Fin.cons_succ] at hn hn'
            exact absurd (hkey.symm ▸ hA' n' hn') (hE' g n hn)
          | succ g' =>
            simp only [Fin.cons_succ] at hn hn'
            rw [hg2 g g' n n' hn hn' hkey]
      · rw [← h]
        have : (G' + 1) * (M + K) + M = (M + K) + (G' * (M + K) + M) := by ring
        omega

end Erdos1188CoveringSystems
end SolE1188File3

section SolE1188File4

/-!
# Building the data of the construction for one `x`

Fix `h ≥ 100` and an integer `u ≥ 1` (in the application
`u = ⌊log₂ x⌋ / (2h²)`).  With `A = hu` and `B = h²u` the thresholds of the
written proof are powers of two:

* `y = 2^{2u}` (`x^{η²}`), `Ts = 2^A` (`x^{η/2}`), word blocks of `b = 2A`
  bits (`η log₂ x`), `J = h - 2` blocks;
* main moduli `n ∈ [2^{2B-A}, x]` (`[x^{1-η/2}, x]`) whose prime factors are
  at most `Z = 2^{B-10A}` (`x^{1/2-5η}`), whose largest prime exceeds
  `V = 2^{8A}` (`x^{4η}`), whose `y`-smooth part is at most `Ts`, and whose
  rough part is squarefree;
* auxiliary moduli at most `Dmax · Tdiv = 2^{B-2A} 2^B` (`x^{1-η}`).

`build` produces a `Data x` record from these choices and records the loss:
the number of eligible integers is at most `G (M + x/V) + M + Bad +
(h-1) ⌊x / 2^b⌋` with `Bad · 2^σ ≤ x`, where `M = 2^{bJ}` is the size of a
group and `σ = (2A - 2h³)/J` is the surplus of the binary rows.
-/

set_option linter.unusedSimpArgs false

namespace Erdos1188CoveringSystems

open Finset

/-! ### Smooth parts -/

/-- The `v`-smooth part of `n`: the product of its prime powers `p^e` with
`p ≤ v`. -/
def smoothPart (v n : ℕ) : ℕ := ∏ p ∈ n.primeFactors.filter (· ≤ v), p ^ n.factorization p

theorem smoothPart_pos (v n : ℕ) : 0 < smoothPart v n :=
  prod_pos fun _p hp => pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.1 hp).1).pos _

theorem prime_le_of_dvd_smoothPart {v n q : ℕ} (hq : q.Prime) (h : q ∣ smoothPart v n) : q ≤ v := by
  unfold smoothPart at h
  obtain ⟨p, hp, hqp⟩ := (Prime.dvd_finsetProd_iff hq.prime _).1 h
  have hp' := Nat.prime_of_mem_primeFactors (mem_filter.1 hp).1
  have := (Nat.prime_dvd_prime_iff_eq hq hp').1 (hq.dvd_of_dvd_pow hqp)
  subst this
  exact (mem_filter.1 hp).2

theorem prod_primeFactors_pow (n : ℕ) (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  rw [← Nat.prod_factorization_eq_prod_primeFactors]
  exact Nat.prod_factorization_pow_eq_self hn

theorem smoothPart_eq_self {v n : ℕ} (hn : n ≠ 0) (h : ∀ p ∈ n.primeFactors, p ≤ v) :
    smoothPart v n = n := by
  unfold smoothPart
  rw [filter_true_of_mem h]
  exact prod_primeFactors_pow n hn

theorem decomp_smooth {v n : ℕ} (hn : n ≠ 0)
    (hsq : ∀ p ∈ n.primeFactors, v < p → ¬ p ^ 2 ∣ n) :
    n = smoothPart v n * ∏ p ∈ n.primeFactors.filter (v < ·), p := by
  have h1 : ∏ p ∈ n.primeFactors.filter (v < ·), p =
      ∏ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ v), p ^ n.factorization p := by
    have hfe : n.primeFactors.filter (v < ·) = n.primeFactors.filter (fun p => ¬ p ≤ v) := by
      ext p; simp
    rw [hfe]
    apply prod_congr rfl
    intro p hp
    obtain ⟨hpf, hpv⟩ := mem_filter.1 hp
    have hpp := Nat.prime_of_mem_primeFactors hpf
    have h1 : 1 ≤ n.factorization p :=
      (hpp.dvd_iff_one_le_factorization hn).1 (Nat.dvd_of_mem_primeFactors hpf)
    have h2 : n.factorization p < 2 := by
      by_contra h
      push Not at h
      exact hsq p hpf (by omega) ((hpp.pow_dvd_iff_le_factorization hn).2 h)
    have : n.factorization p = 1 := by omega
    rw [this, pow_one]
  rw [h1, smoothPart, prod_filter_mul_prod_filter_not, prod_primeFactors_pow n hn]

theorem smoothPart_dvd_W {y Ts n : ℕ} (hle : smoothPart y n ≤ Ts) : smoothPart y n ∣ W y Ts :=
  dvd_W_of_smooth (smoothPart_pos y n).ne' hle fun _ hq hqd => prime_le_of_dvd_smoothPart hq hqd

/-! ### Divisor supply -/

/-- Products of `j` distinct primes at most `y`. -/
def divSupply (y j : ℕ) : Finset ℕ := ((Nat.primesLE y).powersetCard j).image fun A => ∏ p ∈ A, p

theorem card_divSupply (y j : ℕ) : (divSupply y j).card = (Nat.primesLE y).card.choose j := by
  unfold divSupply
  rw [card_image_of_injOn, card_powersetCard]
  intro A hA A' hA' he
  rw [mem_coe, mem_powersetCard] at hA hA'
  have hp : ∀ p ∈ A, p.Prime := fun p hp => Nat.prime_of_mem_primesLE (hA.1 hp)
  have hp' : ∀ p ∈ A', p.Prime := fun p hp => Nat.prime_of_mem_primesLE (hA'.1 hp)
  simp only at he
  rw [← Nat.primeFactors_prod hp, ← Nat.primeFactors_prod hp', he]

theorem divSupply_dvd {y Ts j d : ℕ} (hyT : y ≤ Ts) (hd : d ∈ divSupply y j) : d ∣ W y Ts := by
  unfold divSupply at hd
  obtain ⟨A, hA, rfl⟩ := mem_image.1 hd
  obtain ⟨hAs, -⟩ := mem_powersetCard.1 hA
  unfold W
  refine dvd_trans ?_ (prod_dvd_prod_of_subset _ _ _ hAs)
  apply prod_dvd_prod_of_dvd
  intro p hp
  have hpp := Nat.prime_of_mem_primesLE (hAs hp)
  have hpy := Nat.le_of_mem_primesLE (hAs hp)
  apply dvd_pow_self
  have : 1 ≤ Nat.log p Ts := Nat.le_log_of_pow_le hpp.one_lt (by simpa using hpy.trans hyT)
  omega

theorem divSupply_le {y j d : ℕ} (hd : d ∈ divSupply y j) : d ≤ y ^ j := by
  unfold divSupply at hd
  obtain ⟨A, hA, rfl⟩ := mem_image.1 hd
  obtain ⟨hAs, hAc⟩ := mem_powersetCard.1 hA
  rw [← hAc]
  exact prod_le_pow_card _ _ _ fun p hp => Nat.le_of_mem_primesLE (hAs hp)

/-! ### Selector primes -/

theorem bertrand_pow (e : ℕ) : ∃ p, p.Prime ∧ 2 ^ e < p ∧ p ≤ 2 ^ (e + 1) := by
  obtain ⟨p, hp, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ e) (pow_ne_zero _ two_ne_zero)
  exact ⟨p, hp, h1, by rw [pow_succ]; linarith⟩

/-- A prime in `(2^e, 2^{e+1}]`. -/
noncomputable def bprime (e : ℕ) : ℕ := Classical.choose (bertrand_pow e)

theorem bprime_spec (e : ℕ) : (bprime e).Prime ∧ 2 ^ e < bprime e ∧ bprime e ≤ 2 ^ (e + 1) :=
  Classical.choose_spec (bertrand_pow e)

/-! ### Eligibility -/

/-- Eligible main moduli for parameters `h, u` and bound `x`. -/
def Elig (h u x n : ℕ) : Prop :=
  2 ^ (2 * (h * h * u) - h * u) ≤ n ∧ n ≤ x ∧
  (∀ p ∈ n.primeFactors, p ≤ 2 ^ (h * h * u - 10 * (h * u))) ∧
  (∀ p ∈ n.primeFactors, 2 ^ (2 * u) < p → ¬ p ^ 2 ∣ n) ∧
  smoothPart (2 ^ (2 * u)) n ≤ 2 ^ (h * u) ∧
  (∃ p ∈ n.primeFactors, 2 ^ (8 * (h * u)) < p)

open Classical in
/-- The eligible integers up to `x`. -/
noncomputable def E0 (h u x : ℕ) : Finset ℕ := (Icc 1 x).filter (Elig h u x)

theorem card_multiples_le (x p : ℕ) : ((Icc 1 x).filter (p ∣ ·)).card ≤ x / p := by
  have := Nat.card_multiples' x p
  rw [← this]
  apply card_le_card
  intro k hk
  simp only [mem_filter, mem_Icc] at hk
  simp only [mem_filter, mem_range]
  omega

/-- The largest prime factor (`0` for `1`). -/
def keyOf (n : ℕ) : ℕ := n.primeFactors.sup id

theorem keyOf_mem {n : ℕ} (h : n.primeFactors.Nonempty) : keyOf n ∈ n.primeFactors := by
  obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup n.primeFactors h id
  unfold keyOf; rw [he]; exact hi

theorem le_keyOf {n p : ℕ} (h : p ∈ n.primeFactors) : p ≤ keyOf n :=
  Finset.le_sup (f := id) h

theorem log_sum_ge (P : Finset ℕ) (_hP : ∀ p ∈ P, p.Prime) :
    ∏ p ∈ P, p ≤ 2 ^ (∑ p ∈ P, (Nat.log 2 p + 1)) := by
  rw [← prod_pow_eq_pow_sum]
  apply prod_le_prod' (fun p _ => ?_)
  exact (Nat.lt_pow_succ_log_self (by norm_num) p).le

set_option maxHeartbeats 1000000 in
/-- **Building the data.**  For `h ≥ 100`, `u ≥ h²`, `u = ⌊log₂ x⌋/(2h²)`, and an
adequate divisor supply, there is `Data x` with `J = h - 2`, `b = 2hu`, such
that the eligible integers are almost all used in groups. -/
theorem build (h u x : ℕ) (hh : 100 ≤ h) (hu : h * h ≤ u) (hx : 1 ≤ x)
    (hux : u = Nat.log 2 x / (2 * (h * h)))
    (hdiv : 2 ^ (h * h * u - 2 * (h * u)) ≤ (Nat.primesLE (2 ^ (2 * u))).card.choose (h * h / 2)) :
    ∃ D : Data x, D.J = h - 2 ∧ D.b = 2 * (h * u) ∧
      ∃ Bad : ℕ, Bad * 2 ^ ((2 * (h * u) - 2 * (h * h * h)) / (h - 2)) ≤ x ∧
        (E0 h u x).card ≤ D.G * (2 ^ (2 * (h * u) * (h - 2)) + x / 2 ^ (8 * (h * u))) +
          2 ^ (2 * (h * u) * (h - 2)) + Bad + (h - 1) * (x / 2 ^ (2 * (h * u))) := by
  classical
  -- abbreviations
  set A := h * u with hAdef
  set B := h * h * u with hBdef
  set J := h - 2 with hJdef
  set b := 2 * A with hbdef
  set y := 2 ^ (2 * u) with hydef
  set M := 2 ^ (b * J) with hMdef
  set V := 2 ^ (8 * A) with hVdef
  set σ0 := (2 * A - 2 * (h * h * h)) / J with hσdef
  have hu1 : 1 ≤ u := le_trans (by nlinarith) hu
  have hBA : B = h * A := by rw [hBdef, hAdef]; ring
  have hB100 : 100 * A ≤ B := by rw [hBA]; exact Nat.mul_le_mul_right _ hh
  have hA100 : 100 * u ≤ A := by rw [hAdef]; exact Nat.mul_le_mul_right _ hh
  have hJpos : 0 < J := by omega
  have hJb : J * b = 2 * B - 4 * A := by
    rw [hBA, hbdef, hJdef]
    have : 2 ≤ h := by omega
    zify [this, (by nlinarith : 4 * A ≤ 2 * (h * A))]
    ring
  have hbJ : b * J = 2 * B - 4 * A := by rw [mul_comm]; exact hJb
  have hAh3 : h * h * h ≤ A := by rw [hAdef]; nlinarith
  have hσ : J * σ0 ≤ 2 * A - 2 * (h * h * h) := Nat.mul_div_le _ _
  have hJh : (J + 1) * (2 * (h * h)) ≤ 2 * (h * h * h) := by
    have : J + 1 ≤ h := by omega
    nlinarith
  -- size of x
  have hlogx : Nat.log 2 x < 2 * (h * h) * (u + 1) := by
    rw [hux]
    have := Nat.lt_div_mul_add (a := Nat.log 2 x) (b := 2 * (h * h)) (by positivity)
    calc Nat.log 2 x < _ := this
      _ = _ := by ring
  have hxlt : x < 2 ^ (2 * B + 2 * (h * h)) := by
    have h1 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) x
    have h2 : 2 * (h * h) * (u + 1) = 2 * B + 2 * (h * h) := by rw [hBdef]; ring
    calc x < 2 ^ (Nat.log 2 x).succ := h1
      _ ≤ 2 ^ (2 * B + 2 * (h * h)) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hxge : 2 ^ (2 * B) ≤ x := by
    have h1 := Nat.pow_log_le_self 2 (by omega : x ≠ 0)
    have h2 : 2 * B ≤ Nat.log 2 x := by
      rw [hBdef, hux]
      calc 2 * (h * h * (Nat.log 2 x / (2 * (h * h))))
          = Nat.log 2 x / (2 * (h * h)) * (2 * (h * h)) := by ring
        _ ≤ Nat.log 2 x := Nat.div_mul_le_self _ _
    exact le_trans (Nat.pow_le_pow_right (by norm_num) h2) h1
  have hhA : 2 * (h * h) ≤ A := by rw [hAdef]; nlinarith
  have hAh : h ≤ A := by rw [hAdef]; nlinarith
  -- selector primes
  let q0 := bprime (5 * A)
  have hq0 := bprime_spec (5 * A)
  let q : Fin J → ℕ := fun i => bprime (b + i)
  have hqs : ∀ i : Fin J, (q i).Prime ∧ 2 ^ (b + i) < q i ∧ q i ≤ 2 ^ (b + i + 1) :=
    fun i => bprime_spec (b + i)
  have hqle : ∀ i : Fin J, q i ≤ 2 ^ (b + J) := fun i =>
    (hqs i).2.2.trans (Nat.pow_le_pow_right (by norm_num) (by have := i.isLt; omega))
  have hqge : ∀ i : Fin J, 2 ^ b < q i := fun i =>
    lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (by omega)) (hqs i).2.1
  have hqq0 : ∀ i : Fin J, q i < q0 := by
    intro i
    have : 2 ^ (b + J) ≤ 2 ^ (5 * A) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact lt_of_le_of_lt ((hqle i).trans this) hq0.2.1
  have hqinj : Function.Injective q := by
    intro i i' he
    by_contra hne
    have hne' : (i : ℕ) ≠ i' := fun h => hne (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hne' with hlt | hlt
    · have h1 := (hqs i).2.2
      have h2 := (hqs i').2.1
      have : 2 ^ (b + i + 1) ≤ 2 ^ (b + i') := Nat.pow_le_pow_right (by norm_num) (by omega)
      simp only [q] at he h1 h2
      omega
    · have h1 := (hqs i').2.2
      have h2 := (hqs i).2.1
      have : 2 ^ (b + i' + 1) ≤ 2 ^ (b + i) := Nat.pow_le_pow_right (by norm_num) (by omega)
      simp only [q] at he h1 h2
      omega
  have hyb : y ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
  let Qset : Finset ℕ := insert q0 (univ.image q)
  -- rough primes and rows
  let Z := 2 ^ (B - 10 * A)
  let R : Finset ℕ := ((Icc (y + 1) Z).filter Nat.Prime) \ Qset
  let a : ℕ → ℕ := fun p => (Nat.log 2 p - 1) / J
  let E1 := (E0 h u x).filter (fun n => ∀ q' ∈ Qset, ¬ q' ∣ n)
  let P : ℕ → Finset ℕ := fun n => n.primeFactors.filter (y < ·)
  let rows : ℕ → Finset (ℕ × ℕ) := fun n => (P n).biUnion fun p => (range (a p)).image fun j => (p, j)
  let S : Finset (ℕ × ℕ) := R.biUnion fun p => (range (a p)).image fun j => (p, j)
  -- facts on eligible integers
  have helig : ∀ n ∈ E1, (2 ^ (2 * B - A) ≤ n ∧ n ≤ x ∧
      (∀ p ∈ n.primeFactors, p ≤ Z) ∧ (∀ p ∈ n.primeFactors, y < p → ¬ p ^ 2 ∣ n) ∧
      smoothPart y n ≤ 2 ^ A ∧ (∃ p ∈ n.primeFactors, V < p)) ∧ ∀ q' ∈ Qset, ¬ q' ∣ n := by
    intro n hn
    simp only [E1, E0, mem_filter, mem_Icc] at hn
    exact ⟨hn.1.2, hn.2⟩
  have hn0 : ∀ n ∈ E1, n ≠ 0 := by
    intro n hn
    have := (helig n hn).1.1
    have : 0 < 2 ^ (2 * B - A) := by positivity
    omega
  have hPR : ∀ n ∈ E1, P n ⊆ R := by
    intro n hn p hp
    obtain ⟨hpf, hpy⟩ := mem_filter.1 hp
    obtain ⟨⟨-, -, hZ, -⟩, hQ⟩ := helig n hn
    simp only [R, mem_sdiff, mem_filter, mem_Icc]
    refine ⟨⟨⟨by omega, hZ p hpf⟩, Nat.prime_of_mem_primeFactors hpf⟩, fun hq => ?_⟩
    exact hQ p hq (Nat.dvd_of_mem_primeFactors hpf)
  have hdec : ∀ n ∈ E1, n = smoothPart y n * ∏ p ∈ P n, p := fun n hn =>
    decomp_smooth (hn0 n hn) (helig n hn).1.2.2.2.1
  have hsle : ∀ n ∈ E1, smoothPart y n ≤ 2 ^ A := fun n hn => (helig n hn).1.2.2.2.2.1
  have hkeyP : ∀ n ∈ E1, keyOf n ∈ P n ∧ V < keyOf n := by
    intro n hn
    obtain ⟨p, hp, hpV⟩ := (helig n hn).1.2.2.2.2.2
    have hk := keyOf_mem ⟨p, hp⟩
    have hle := le_keyOf hp
    have : y < V := Nat.pow_lt_pow_right (by norm_num) (by omega)
    exact ⟨mem_filter.2 ⟨hk, by omega⟩, by omega⟩
  -- row counts
  have hrowscard : ∀ n ∈ E1, (rows n).card = ∑ p ∈ P n, a p := by
    intro n hn
    simp only [rows]
    rw [card_biUnion]
    · apply sum_congr rfl
      intro p _
      rw [card_image_of_injective _ (fun j j' h => by simpa using h), card_range]
    · intro p _ p' _ hne
      simp only [Function.onFun]
      rw [disjoint_left]
      intro r hr hr'
      obtain ⟨j, -, rfl⟩ := mem_image.1 hr
      obtain ⟨j', -, he⟩ := mem_image.1 hr'
      exact hne (congrArg Prod.fst he).symm
  have hrowsS : ∀ n ∈ E1, rows n ⊆ S := by
    intro n hn r hr
    simp only [rows, S, mem_biUnion] at hr ⊢
    obtain ⟨p, hp, hr⟩ := hr
    exact ⟨p, hPR n hn hp, hr⟩
  have hcnt : ∀ n ∈ E1, b + σ0 ≤ (rows n).card := by
    intro n hn
    rw [hrowscard n hn]
    have hPp : ∀ p ∈ P n, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (mem_filter.1 hp).1
    -- the rough product is large
    have hprodlb : 2 ^ (2 * B - 2 * A) ≤ ∏ p ∈ P n, p := by
      have h1 := (helig n hn).1.1
      have h2 := hsle n hn
      have h3 := hdec n hn
      have h4 : 2 ^ (2 * B - A) = 2 ^ (2 * B - 2 * A) * 2 ^ A := by
        rw [← pow_add]; congr 1; omega
      by_contra hcon
      push Not at hcon
      have : smoothPart y n * ∏ p ∈ P n, p < 2 ^ A * 2 ^ (2 * B - 2 * A) := by
        calc smoothPart y n * ∏ p ∈ P n, p ≤ 2 ^ A * ∏ p ∈ P n, p := Nat.mul_le_mul_right _ h2
          _ < 2 ^ A * 2 ^ (2 * B - 2 * A) := Nat.mul_lt_mul_of_pos_left hcon (by positivity)
      rw [mul_comm (2 ^ A)] at this
      omega
    have hsum1 : 2 * B - 2 * A ≤ ∑ p ∈ P n, (Nat.log 2 p + 1) := by
      have := hprodlb.trans (log_sum_ge (P n) hPp)
      exact (Nat.pow_le_pow_iff_right (by norm_num)).1 this
    -- few rough primes
    have hPcard : (P n).card < 2 * (h * h) := by
      have h1 : y ^ (P n).card ≤ ∏ p ∈ P n, p :=
        pow_card_le_prod _ _ _ fun p hp => (mem_filter.1 hp).2.le
      have h2 : ∏ p ∈ P n, p ≤ n := by
        conv_rhs => rw [hdec n hn]
        exact Nat.le_mul_of_pos_left _ (smoothPart_pos _ _)
      have h3 := (helig n hn).1.2.1
      have h4 : y ^ (P n).card < 2 ^ (2 * B + 2 * (h * h)) := by omega
      rw [hydef, ← pow_mul] at h4
      have h5 := (Nat.pow_lt_pow_iff_right (by norm_num)).1 h4
      have h6 : 2 * B + 2 * (h * h) ≤ 2 * u * (2 * (h * h)) := by
        rw [hBdef]; nlinarith
      by_contra hc
      push Not at hc
      have : 2 * u * (2 * (h * h)) ≤ 2 * u * (P n).card := Nat.mul_le_mul_left _ hc
      omega
    have hsum2 : ∑ p ∈ P n, Nat.log 2 p ≤ J * ∑ p ∈ P n, a p + J * (P n).card := by
      rw [mul_sum, show J * (P n).card = ∑ _p ∈ P n, J by rw [sum_const, smul_eq_mul, mul_comm],
        ← sum_add_distrib]
      apply sum_le_sum
      intro p _
      have := Nat.lt_div_mul_add (a := Nat.log 2 p - 1) (b := J) hJpos
      simp only [a]
      have : (Nat.log 2 p - 1) / J * J = J * ((Nat.log 2 p - 1) / J) := mul_comm _ _
      omega
    have hsum3 : ∑ p ∈ P n, (Nat.log 2 p + 1) = ∑ p ∈ P n, Nat.log 2 p + (P n).card := by
      rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one]
    have hmain : J * (b + σ0) ≤ J * ∑ p ∈ P n, a p := by
      have : (J + 1) * (P n).card ≤ (J + 1) * (2 * (h * h)) := Nat.mul_le_mul_left _ hPcard.le
      have e1 : J * (b + σ0) = J * b + J * σ0 := by ring
      have e2 : (J + 1) * (P n).card = J * (P n).card + (P n).card := by ring
      omega
    exact Nat.le_of_mul_le_mul_left hmain hJpos
  -- choose the rows
  obtain ⟨ρ', hρ'⟩ := exists_good_rows S b E1 rows hrowsS σ0 hcnt
  let badP : ℕ → Prop := fun n => ∃ v : Fin b → ZMod 2, v ≠ 0 ∧ ∀ r ∈ rows n, dot (ρ' r) v = 0
  let E := E1.filter (fun n => ¬ badP n)
  have hEsplit : E1.card = E.card + (E1.filter badP).card := by
    rw [add_comm]; exact (card_filter_add_card_filter_not _).symm
  have hEsub : E ⊆ E1 := filter_subset _ _
  -- grouping
  have hfib : ∀ p, (E.filter (fun n => keyOf n = p)).card ≤ x / V := by
    intro p
    by_cases hp : V < p
    · calc (E.filter (fun n => keyOf n = p)).card ≤ ((Icc 1 x).filter (p ∣ ·)).card := by
            apply card_le_card
            intro n hn
            obtain ⟨hnE, hk⟩ := mem_filter.1 hn
            have hnE1 := hEsub hnE
            have hnx := (helig n hnE1).1.2.1
            have hkP := (hkeyP n hnE1).1
            simp only [mem_filter, mem_Icc]
            refine ⟨⟨Nat.pos_of_ne_zero (hn0 n hnE1), hnx⟩, ?_⟩
            rw [← hk]
            exact Nat.dvd_of_mem_primeFactors (mem_filter.1 hkP).1
        _ ≤ x / p := card_multiples_le x p
        _ ≤ x / V := Nat.div_le_div_left hp.le (by positivity)
    · have : E.filter (fun n => keyOf n = p) = ∅ := by
        apply filter_false_of_mem
        intro n hn hk
        have := (hkeyP n (hEsub hn)).2
        omega
      rw [this]; simp
  have hM : 0 < M := by positivity
  obtain ⟨G, grp, hg1, hg2, hg3⟩ := grouping M (x / V) hM keyOf E hfib
  -- disjointness and the size of `G`
  have hdisj : ∀ g g' : Fin G, g ≠ g' → Disjoint (grp g) (grp g') := by
    intro g g' hne
    rw [disjoint_left]
    intro n hn hn'
    exact hne (hg2 g g' n n hn hn' rfl)
  have hGM : G * M ≤ x := by
    have h1 : (univ.biUnion grp).card = G * M := by
      rw [card_biUnion (fun g _ g' _ hne => hdisj g g' hne)]
      simp [(hg1 _).2]
    have h2 : univ.biUnion grp ⊆ E1 := by
      intro n hn
      obtain ⟨g, -, hn⟩ := mem_biUnion.1 hn
      exact hEsub ((hg1 g).1 hn)
    have h3 : E1.card ≤ x := by
      calc E1.card ≤ (Icc 1 x).card := card_le_card (by
              intro n hn
              simp only [E1, E0, mem_filter] at hn
              exact hn.1.1)
        _ = x := by simp
    rw [← h1]
    exact (card_le_card h2).trans h3
  have hGq0 : G < q0 := by
    have h1 : x < M * 2 ^ (5 * A) := by
      rw [hMdef, ← pow_add, hbJ]
      calc x < 2 ^ (2 * B + 2 * (h * h)) := hxlt
        _ ≤ 2 ^ (2 * B - 4 * A + 5 * A) := Nat.pow_le_pow_right (by norm_num) (by omega)
    by_contra hcon
    push Not at hcon
    have : M * 2 ^ (5 * A) ≤ G * M := by
      rw [mul_comm G]; exact Nat.mul_le_mul_left _ (hq0.2.1.le.trans hcon)
    omega
  -- equivalences between words and groups
  have hcardW : Fintype.card (Words J b) = M := by
    simp [Words, Fintype.card_fun, ZMod.card, hMdef, pow_mul]
  let e : ∀ g : Fin G, Words J b ≃ grp g := fun g =>
    Fintype.equivOfCardEq (by rw [hcardW, Fintype.card_coe, (hg1 g).2])
  let μ : Fin G → Words J b → ℕ := fun g w => (e g w).1
  have hμE : ∀ g w, μ g w ∈ E := fun g w => (hg1 g).1 (e g w).2
  have hμE1 : ∀ g w, μ g w ∈ E1 := fun g w => hEsub (hμE g w)
  -- the divisor supply
  let jd := h * h / 2
  have hyTs : y ≤ 2 ^ A := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hDvle : ∀ d ∈ divSupply y jd, d ≤ 2 ^ B := by
    intro d hd
    refine (divSupply_le hd).trans ?_
    rw [hydef, ← pow_mul]
    apply Nat.pow_le_pow_right (by norm_num)
    have : 2 * jd ≤ h * h := Nat.mul_div_le _ _
    rw [hBdef]; nlinarith
  -- facts for the record
  have hRf : ∀ p ∈ R, p.Prime ∧ y < p ∧ p ≠ q0 ∧ ∀ i, p ≠ q i := by
    intro p hp
    simp only [R, mem_sdiff, mem_filter, mem_Icc, Qset, mem_insert, mem_image, mem_univ,
      true_and] at hp
    obtain ⟨⟨⟨hp1, -⟩, hpp⟩, hpq⟩ := hp
    push Not at hpq
    exact ⟨hpp, by omega, hpq.1, fun i h => hpq.2 i h.symm⟩
  have hRZ : ∀ p ∈ R, p ≤ Z := by
    intro p hp
    simp only [R, mem_sdiff, mem_filter, mem_Icc] at hp
    exact hp.1.1.2
  have haf : ∀ p ∈ R, 2 ^ (1 + a p * J) ≤ p := by
    intro p hp
    have hpp := (hRf p hp).1
    have h1 : a p * J ≤ Nat.log 2 p - 1 := Nat.div_mul_le_self _ _
    have h2 : 1 ≤ Nat.log 2 p := Nat.le_log_of_pow_le (by norm_num) (by simpa using hpp.two_le)
    calc 2 ^ (1 + a p * J) ≤ 2 ^ Nat.log 2 p := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ p := Nat.pow_log_le_self 2 hpp.ne_zero
  have hμinj : ∀ g w g' w', μ g w = μ g' w' → g = g' ∧ w = w' := by
    intro g w g' w' he
    have hg : g = g' := hg2 g g' _ _ (e g w).2 (Eq.mpr (congrArg (· ∈ grp g') he) (e g' w').2) rfl
    subst hg
    exact ⟨rfl, (e g).injective (Subtype.ext he)⟩
  have hrowsD : ∀ g w, ∀ v v' : Fin b → ZMod 2,
      (∀ p ∈ P (μ g w), ∀ j < a p, dot (ρ' (p, j)) v = dot (ρ' (p, j)) v') → v = v' := by
    intro g w v v' hvv
    have hnb : ¬ badP (μ g w) := (mem_filter.1 (hμE g w)).2
    by_contra hne
    apply hnb
    refine ⟨v - v', sub_ne_zero.2 hne, ?_⟩
    intro r hr
    simp only [rows, mem_biUnion, mem_image, mem_range] at hr
    obtain ⟨p, hp, j, hj, rfl⟩ := hr
    have := hvv p hp j hj
    unfold dot at this ⊢
    simp only [Pi.sub_apply, mul_sub, sum_sub_distrib]
    rw [this, sub_self]
  have hq0y : y < q0 :=
    lt_of_le_of_lt (hyb.trans (Nat.pow_le_pow_right (by norm_num) (by omega))) hq0.2.1
  have hqD : ∀ i, (q i).Prime ∧ y < q i ∧ q i ≠ q0 ∧ 2 ^ b ≤ q i :=
    fun i => ⟨(hqs i).1, lt_of_le_of_lt hyb (hqge i), (hqq0 i).ne, (hqge i).le⟩
  have hauxL : 2 ^ (B - 2 * A) * 2 ^ B < 2 ^ (2 * B - A) := by
    rw [← pow_add]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hWL : 2 ^ A * y < 2 ^ (2 * B - A) := by
    rw [hydef, ← pow_add]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hL2 : 2 ≤ 2 ^ (2 * B - A) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (2 * B - A) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hLx : 2 ^ (2 * B - A) ≤ x := le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hxge
  have hDq0 : q0 ≤ 2 ^ (B - 2 * A) := hq0.2.2.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hDq : ∀ i, q i ≤ 2 ^ (B - 2 * A) :=
    fun i => (hqle i).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hDp0 : ∀ p ∈ R, p * q0 ≤ 2 ^ (B - 2 * A) := by
    intro p hp
    calc p * q0 ≤ Z * 2 ^ (5 * A + 1) := Nat.mul_le_mul (hRZ p hp) hq0.2.2
      _ = 2 ^ (B - 10 * A + (5 * A + 1)) := by rw [show Z = 2 ^ (B - 10 * A) from rfl, ← pow_add]
      _ ≤ 2 ^ (B - 2 * A) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hDpq : ∀ p ∈ R, ∀ i, p * q i ≤ 2 ^ (B - 2 * A) := by
    intro p hp i
    calc p * q i ≤ Z * 2 ^ (b + J) := Nat.mul_le_mul (hRZ p hp) (hqle i)
      _ = 2 ^ (B - 10 * A + (b + J)) := by rw [show Z = 2 ^ (B - 10 * A) from rfl, ← pow_add]
      _ ≤ 2 ^ (B - 2 * A) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hDvcard : 2 ^ (B - 2 * A) ≤ (divSupply y jd).card := by rw [card_divSupply]; exact hdiv
  -- assemble the data
  let D : Data x :=
  { y := y, Ts := 2 ^ A, b := b, J := J, G := G, L := 2 ^ (2 * B - A),
    Dmax := 2 ^ (B - 2 * A), Tdiv := 2 ^ B, q0 := q0, q := q, R := R, a := a,
    ρ := fun p j => ρ' (p, j), μ := μ, s := smoothPart y, P := P, key := keyOf,
    Dv := divSupply y jd,
    hyTs := hyTs
    hq0 := hq0.1
    hq0y := hq0y
    hq := hqD
    hqinj := hqinj
    hR := hRf
    ha := haf
    hG := hGq0
    hμinj := hμinj
    hdecomp := fun g w => hdec _ (hμE1 g w)
    hsW := fun g w => smoothPart_dvd_W (hsle _ (hμE1 g w))
    hPR := fun g w => hPR _ (hμE1 g w)
    hkey := fun g w => (hkeyP _ (hμE1 g w)).1
    hkeysep := fun g w g' w' he => hg2 g g' _ _ (e g w).2 (e g' w').2 he
    hrows := hrowsD
    hμL := fun g w => (helig _ (hμE1 g w)).1.1
    hμx := fun g w => (helig _ (hμE1 g w)).1.2.1
    hDv := fun d hd => divSupply_dvd hyTs hd
    hDvle := hDvle
    hDvcard := hDvcard
    hauxL := hauxL
    hWL := hWL
    hL2 := hL2
    hLx := hLx
    hDq0 := hDq0
    hDq := hDq
    hDp0 := hDp0
    hDpq := hDpq }
  refine ⟨D, rfl, rfl, (E1.filter badP).card, ?_, ?_⟩
  · have := hρ'
    have h3 : E1.card ≤ x := by
      calc E1.card ≤ (Icc 1 x).card := card_le_card (by
              intro n hn
              simp only [E1, E0, mem_filter] at hn
              exact hn.1.1)
        _ = x := by simp
    exact this.trans h3
  · -- the loss from the selector primes
    have hQloss : (E0 h u x).card ≤ E1.card + (h - 1) * (x / 2 ^ b) := by
      have hsub : E0 h u x ⊆ E1 ∪ Qset.biUnion (fun q' => (Icc 1 x).filter (q' ∣ ·)) := by
        intro n hn
        by_cases hq : ∀ q' ∈ Qset, ¬ q' ∣ n
        · exact mem_union_left _ (mem_filter.2 ⟨hn, hq⟩)
        · push Not at hq
          obtain ⟨q', hq', hdvd⟩ := hq
          apply mem_union_right
          simp only [mem_biUnion, mem_filter]
          simp only [E0, mem_filter] at hn
          exact ⟨q', hq', hn.1, hdvd⟩
      have h1 := card_le_card hsub
      have h2 := card_union_le E1 (Qset.biUnion (fun q' => (Icc 1 x).filter (q' ∣ ·)))
      have h3 := card_biUnion_le (s := Qset) (t := fun q' => (Icc 1 x).filter (q' ∣ ·))
      have h4 : ∀ q' ∈ Qset, ((Icc 1 x).filter (q' ∣ ·)).card ≤ x / 2 ^ b := by
        intro q' hq'
        refine (card_multiples_le x q').trans (Nat.div_le_div_left ?_ (by positivity))
        simp only [Qset, mem_insert, mem_image, mem_univ, true_and] at hq'
        rcases hq' with rfl | ⟨i, rfl⟩
        · exact (Nat.pow_le_pow_right (by norm_num) (by omega)).trans hq0.2.1.le
        · exact (hqge i).le
      have h5 : Qset.card ≤ h - 1 := by
        calc Qset.card ≤ (univ.image q).card + 1 := card_insert_le _ _
          _ ≤ (univ : Finset (Fin J)).card + 1 := by gcongr; exact card_image_le
          _ = h - 1 := by simp; omega
      have h6 : ∑ q' ∈ Qset, ((Icc 1 x).filter (q' ∣ ·)).card ≤ (h - 1) * (x / 2 ^ b) :=
        (sum_le_sum h4).trans (by rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ h5)
      omega
    have hEg : E.card ≤ G * (M + x / V) + M := hg3
    simp only [D]
    omega

end Erdos1188CoveringSystems
end SolE1188File4

section SolE1188File5

/-!
# Counting the eligible moduli

A lower bound for the number of eligible integers `n ≤ x` (`E0 h u x`).
Every integer in `[1,x]` that is not eligible is small, or has a prime factor
above `Z = 2^{B-10A}`, or is divisible by `p²` for a prime `p > y`, or has a
large `y`-smooth part, or has all its prime factors at most `V = 2^{8A}`.
The first and third sets are small, the second is bounded by the union bound
`∑_{Z<p≤x} x/p`, and the remaining two by Markov's inequality applied to the
estimate `SmoothPartBound` (proved in `Mertens.lean`) on `∑_{n≤x} log (v-smooth part of n)`.
-/

set_option linter.unusedSimpArgs false

namespace Erdos1188CoveringSystems

open Finset Real

/-- The smooth-part estimate `∑_{n ≤ x} log s_v(n) ≤ C x log v` for all `x`
and all `v ≥ 2` (the estimate `∑_{p ≤ v} log p / (p - 1) ≪ log v` of the
written proof, Section 3).  It is proved in `Mertens.lean` as
`smoothPartBound` with `C = 6`. -/
def SmoothPartBound : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x v : ℕ, 2 ≤ v →
    ∑ n ∈ Icc 1 x, Real.log (smoothPart v n) ≤ C * x * Real.log v

theorem log_smoothPart_nonneg (v n : ℕ) : 0 ≤ Real.log (smoothPart v n) :=
  Real.log_nonneg (by exact_mod_cast smoothPart_pos v n)

theorem markov_card (s : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ n ∈ s, 0 ≤ f n) (T : ℝ) :
    ((s.filter (fun n => T ≤ f n)).card : ℝ) * T ≤ ∑ n ∈ s, f n := by
  calc ((s.filter (fun n => T ≤ f n)).card : ℝ) * T
      = ∑ _n ∈ s.filter (fun n => T ≤ f n), T := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ n ∈ s.filter (fun n => T ≤ f n), f n := sum_le_sum fun n hn => (mem_filter.1 hn).2
    _ ≤ ∑ n ∈ s, f n := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        fun n hn _ => hf n hn

theorem sum_inv_sq_le (y : ℕ) (hy : 1 ≤ y) :
    ∀ N, y ≤ N → ∑ m ∈ Ioc y N, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 1 / y - 1 / N := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    rw [sum_Ioc_succ_top hN]
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hy.trans hN
    have key : (1 : ℝ) / ((N + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / N - 1 / ((N + 1 : ℕ) : ℝ) := by
      push_cast
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
        (by positivity)]
      nlinarith
    linarith

theorem sum_inv_sq_le' (y N : ℕ) (hy : 1 ≤ y) :
    ∑ m ∈ Ioc y N, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 1 / y := by
  by_cases h : y ≤ N
  · have := sum_inv_sq_le y hy N h
    have : (0 : ℝ) ≤ 1 / N := by positivity
    linarith
  · push Not at h
    rw [Ioc_eq_empty (by omega)]
    simp

/-- **Lower bound for the eligible integers.** -/
theorem card_E0_ge (h u x : ℕ) (hh : 100 ≤ h) (hu1 : 1 ≤ u) (hx : 2 ^ (2 * (h * h * u)) ≤ x)
    (C : ℝ)
    (hC : ∀ x v : ℕ, 2 ≤ v → ∑ n ∈ Icc 1 x, Real.log (smoothPart v n) ≤ C * x * Real.log v) :
    (x : ℝ) - x / 2 ^ (h * u)
      - x * (∑ p ∈ (Ioc (2 ^ (h * h * u - 10 * (h * u))) x).filter Nat.Prime, (1 : ℝ) / p)
      - x / 2 ^ (2 * u) - 2 * C * x / h - 8 * C * x / h ≤ (E0 h u x).card := by
  classical
  set A := h * u with hAdef
  set B := h * h * u with hBdef
  set y := 2 ^ (2 * u) with hydef
  set Z := 2 ^ (B - 10 * A) with hZdef
  set V := 2 ^ (8 * A) with hVdef
  set L := 2 ^ (2 * B - A) with hLdef
  have hBA : B = h * A := by rw [hBdef, hAdef]; ring
  have hB100 : 100 * A ≤ B := by rw [hBA]; exact Nat.mul_le_mul_right _ hh
  have hA1 : 1 ≤ A := by rw [hAdef]; nlinarith
  let I := Icc 1 x
  let Ba := I.filter (fun n => n < L)
  let Bb := I.filter (fun n => ∃ p ∈ n.primeFactors, Z < p)
  let Bc := I.filter (fun n => ∃ p ∈ n.primeFactors, y < p ∧ p ^ 2 ∣ n)
  let Bd := I.filter (fun n => Real.log ((2 : ℝ) ^ A) ≤ Real.log (smoothPart y n))
  let Bf := I.filter (fun n => Real.log ((2 : ℝ) ^ (2 * B - A)) ≤ Real.log (smoothPart V n))
  have hcover : I ⊆ E0 h u x ∪ Ba ∪ Bb ∪ Bc ∪ Bd ∪ Bf := by
    intro n hn
    have hn' := mem_Icc.1 hn
    by_cases ha : n < L
    · have : n ∈ Ba := mem_filter.2 ⟨hn, ha⟩
      simp only [mem_union]; tauto
    by_cases hb : ∃ p ∈ n.primeFactors, Z < p
    · have : n ∈ Bb := mem_filter.2 ⟨hn, hb⟩
      simp only [mem_union]; tauto
    by_cases hc : ∃ p ∈ n.primeFactors, y < p ∧ p ^ 2 ∣ n
    · have : n ∈ Bc := mem_filter.2 ⟨hn, hc⟩
      simp only [mem_union]; tauto
    by_cases hd : 2 ^ A < smoothPart y n
    · have : n ∈ Bd := by
        refine mem_filter.2 ⟨hn, ?_⟩
        apply Real.log_le_log (by positivity)
        exact_mod_cast hd.le
      simp only [mem_union]; tauto
    by_cases hf : ∃ p ∈ n.primeFactors, V < p
    · have : n ∈ E0 h u x := by
        simp only [E0, mem_filter]
        push Not at ha hb hc hd
        exact ⟨hn, ha, hn'.2, hb, fun p hp hyp => hc p hp hyp, hd, hf⟩
      simp only [mem_union]; tauto
    · have : n ∈ Bf := by
        refine mem_filter.2 ⟨hn, ?_⟩
        push Not at hf ha
        rw [smoothPart_eq_self (by omega) hf]
        apply Real.log_le_log (by positivity)
        exact_mod_cast ha
      simp only [mem_union]; tauto
  have hcard : (x : ℝ) ≤ (E0 h u x).card + Ba.card + Bb.card + Bc.card + Bd.card + Bf.card := by
    have h1 := card_le_card hcover
    have h2 : (E0 h u x ∪ Ba ∪ Bb ∪ Bc ∪ Bd ∪ Bf).card ≤
        (E0 h u x).card + Ba.card + Bb.card + Bc.card + Bd.card + Bf.card := by
      refine (card_union_le _ _).trans ?_
      gcongr
      refine (card_union_le _ _).trans ?_
      gcongr
      refine (card_union_le _ _).trans ?_
      gcongr
      refine (card_union_le _ _).trans ?_
      gcongr
      exact card_union_le _ _
    have h3 : I.card = x := by simp [I]
    have : x ≤ (E0 h u x).card + Ba.card + Bb.card + Bc.card + Bd.card + Bf.card := by omega
    exact_mod_cast this
  -- the five losses
  have hxpos : (0 : ℝ) < x := by
    have : 0 < 2 ^ (2 * B) := by positivity
    exact_mod_cast (show 0 < x by omega)
  have hBa : (Ba.card : ℝ) ≤ x / 2 ^ A := by
    have h1 : Ba.card ≤ L := by
      calc Ba.card ≤ (range L).card := card_le_card (by
            intro n hn; simp only [Ba, mem_filter] at hn; exact mem_range.2 hn.2)
        _ = L := card_range L
    have h2 : L * 2 ^ A ≤ x := by
      rw [hLdef, ← pow_add, show 2 * B - A + A = 2 * B by omega]; exact hx
    rw [le_div_iff₀ (by positivity)]
    have : (Ba.card : ℝ) * 2 ^ A ≤ (L : ℝ) * 2 ^ A := by gcongr
    calc (Ba.card : ℝ) * 2 ^ A ≤ (L : ℝ) * 2 ^ A := this
      _ ≤ x := by exact_mod_cast h2
  have hBb : (Bb.card : ℝ) ≤ x * ∑ p ∈ (Ioc Z x).filter Nat.Prime, (1 : ℝ) / p := by
    have hsub : Bb ⊆ ((Ioc Z x).filter Nat.Prime).biUnion (fun p => I.filter (p ∣ ·)) := by
      intro n hn
      simp only [Bb, mem_filter] at hn
      obtain ⟨hnI, p, hp, hZp⟩ := hn
      simp only [mem_biUnion, mem_filter, mem_Ioc]
      have hpn := Nat.le_of_dvd (by simp [I] at hnI; omega) (Nat.dvd_of_mem_primeFactors hp)
      exact ⟨p, ⟨⟨hZp, hpn.trans (mem_Icc.1 hnI).2⟩, Nat.prime_of_mem_primeFactors hp⟩, hnI,
        Nat.dvd_of_mem_primeFactors hp⟩
    have h1 := (card_le_card hsub).trans card_biUnion_le
    calc (Bb.card : ℝ) ≤ ∑ p ∈ (Ioc Z x).filter Nat.Prime, ((I.filter (p ∣ ·)).card : ℝ) := by
          exact_mod_cast h1
      _ ≤ ∑ p ∈ (Ioc Z x).filter Nat.Prime, (x : ℝ) / p := by
          apply sum_le_sum
          intro p _
          exact (Nat.cast_le.2 (card_multiples_le x p)).trans Nat.cast_div_le
      _ = x * ∑ p ∈ (Ioc Z x).filter Nat.Prime, (1 : ℝ) / p := by
          rw [mul_sum]; congr 1; ext p; ring
  have hBc : (Bc.card : ℝ) ≤ x / y := by
    have hsub : Bc ⊆ (Ioc y x).biUnion (fun m => I.filter (m ^ 2 ∣ ·)) := by
      intro n hn
      simp only [Bc, mem_filter] at hn
      obtain ⟨hnI, p, hp, hyp, hdvd⟩ := hn
      simp only [mem_biUnion, mem_filter, mem_Ioc]
      have hpn := Nat.le_of_dvd (by simp [I] at hnI; omega) (Nat.dvd_of_mem_primeFactors hp)
      exact ⟨p, ⟨hyp, hpn.trans (mem_Icc.1 hnI).2⟩, hnI, hdvd⟩
    have h1 := (card_le_card hsub).trans card_biUnion_le
    have hy1 : 1 ≤ y := Nat.one_le_two_pow
    calc (Bc.card : ℝ) ≤ ∑ m ∈ Ioc y x, ((I.filter (m ^ 2 ∣ ·)).card : ℝ) := by exact_mod_cast h1
      _ ≤ ∑ m ∈ Ioc y x, (x : ℝ) * (1 / (m : ℝ) ^ 2) := by
          apply sum_le_sum
          intro m _
          refine (Nat.cast_le.2 (card_multiples_le x (m ^ 2))).trans (Nat.cast_div_le.trans ?_)
          push_cast; rw [mul_one_div]
      _ = x * ∑ m ∈ Ioc y x, (1 : ℝ) / (m : ℝ) ^ 2 := by rw [mul_sum]
      _ ≤ x * (1 / y) := by gcongr; exact sum_inv_sq_le' y x hy1
      _ = x / y := by ring
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hBd : (Bd.card : ℝ) ≤ 2 * C * x / h := by
    have h1 := markov_card I (fun n => Real.log (smoothPart y n))
      (fun n _ => log_smoothPart_nonneg y n) (Real.log ((2 : ℝ) ^ A))
    have h1' : (Bd.card : ℝ) * Real.log ((2 : ℝ) ^ A) ≤
        ∑ n ∈ I, Real.log (smoothPart y n) := h1
    have h2 := hC x y (by rw [hydef]; exact le_self_pow₀ (by norm_num) (by omega))
    rw [Real.log_pow] at h1'
    rw [hydef, Nat.cast_pow, Real.log_pow] at h2
    push_cast at h2
    have h1 := h1'
    have h3 : (Bd.card : ℝ) * (A * Real.log 2) ≤ C * x * (2 * u * Real.log 2) :=
      h1.trans h2
    have hA : (A : ℝ) = h * u := by rw [hAdef]; push_cast; ring
    have hu' : (0 : ℝ) < u := by exact_mod_cast hu1
    have hh' : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
    rw [hA] at h3
    rw [div_eq_mul_inv]
    refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < h * u * Real.log 2 by positivity)
    calc (Bd.card : ℝ) * (h * u * Real.log 2) ≤ C * x * (2 * u * Real.log 2) := by linarith
      _ = 2 * C * x * (h : ℝ)⁻¹ * (h * u * Real.log 2) := by field_simp
  have hBf : (Bf.card : ℝ) ≤ 8 * C * x / h := by
    have h1 := markov_card I (fun n => Real.log (smoothPart V n))
      (fun n _ => log_smoothPart_nonneg V n) (Real.log ((2 : ℝ) ^ (2 * B - A)))
    have h1' : (Bf.card : ℝ) * Real.log ((2 : ℝ) ^ (2 * B - A)) ≤
        ∑ n ∈ I, Real.log (smoothPart V n) := h1
    have h2 := hC x V (by rw [hVdef]; exact le_self_pow₀ (by norm_num) (by omega))
    rw [Real.log_pow] at h1'
    rw [hVdef, Nat.cast_pow, Real.log_pow] at h2
    have h1 := h1'
    have h3 : (Bf.card : ℝ) * ((2 * B - A : ℕ) * Real.log 2) ≤ C * x * ((8 * A : ℕ) * Real.log 2) := by
      push_cast at h2 ⊢; exact h1.trans h2
    have hge : (h : ℝ) * A ≤ ((2 * B - A : ℕ) : ℝ) := by
      have : h * A ≤ 2 * B - A := by rw [hBA]; have := Nat.mul_le_mul_right A (show 1 ≤ h by omega); omega
      exact_mod_cast this
    have hA' : (0 : ℝ) < A := by exact_mod_cast hA1
    have hh' : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
    have h4 : (Bf.card : ℝ) * (h * A * Real.log 2) ≤ C * x * (8 * A * Real.log 2) := by
      have : (Bf.card : ℝ) * (h * A * Real.log 2) ≤ (Bf.card : ℝ) * ((2 * B - A : ℕ) * Real.log 2) := by
        gcongr
      push_cast at h3 ⊢
      linarith
    rw [div_eq_mul_inv]
    refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < h * A * Real.log 2 by positivity)
    calc (Bf.card : ℝ) * (h * A * Real.log 2) ≤ C * x * (8 * A * Real.log 2) := h4
      _ = 8 * C * x * (h : ℝ)⁻¹ * (h * A * Real.log 2) := by field_simp
  have hy : ((y : ℕ) : ℝ) = (2 : ℝ) ^ (2 * u) := by rw [hydef]; push_cast; ring
  rw [hy] at hBc
  have hZ : ((Z : ℕ)) = 2 ^ (h * h * u - 10 * (h * u)) := rfl
  linarith

end Erdos1188CoveringSystems
end SolE1188File5

section SolE1188File6

/-!
# Analytic estimates

* `hdiv_of_le`: the supply of squarefree divisors needed by `build` exists once
  `u ≥ 8 h⁴` (from Chebyshev's lower bound `Chebyshev.pi_ge`, in Mathlib).
* `loglog_ratio_le`: the ratio `log x / log Z` is at most about `2`.

The tail `∑_{Z<p≤x} 1/p` is bounded in `Mertens.lean` (`mertens_tail_proved`).
-/

set_option linter.unusedSimpArgs false

namespace Erdos1188CoveringSystems

open Finset Real Filter

theorem two_mul_succ_le_four_pow (u : ℕ) (hu : 2 ≤ u) : 2 * (2 * u + 1) ≤ 4 ^ u := by
  induction u, hu using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ]; omega

/-- Chebyshev: `π(4^u) * (4u) ≥ 4^u` for `u ≥ 2`. -/
theorem pi_four_pow_ge (u : ℕ) (hu : 2 ≤ u) :
    (4 : ℝ) ^ u ≤ ((Nat.primesLE (2 ^ (2 * u))).card : ℝ) * (4 * u) := by
  have hy : (2 : ℕ) ^ (2 * u) = 4 ^ u := by rw [pow_mul]; norm_num
  rw [hy, Nat.primesLE_card_eq_primeCounting]
  have hpi := Chebyshev.pi_ge (4 ^ u)
  set N := ((4 ^ u : ℕ)).primeCounting
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hu' : (2 : ℝ) ≤ u := by exact_mod_cast hu
  have hlogy : Real.log ((4 ^ u : ℕ) : ℝ) = (2 * u) * Real.log 2 := by
    push_cast
    rw [Real.log_pow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  have hy1 : Real.log (((4 ^ u : ℕ) : ℝ) + 1) ≤ (2 * u + 1) * Real.log 2 := by
    have h1 : (((4 ^ u : ℕ) : ℝ) + 1) ≤ (2 : ℝ) ^ (2 * u + 1) := by
      have : (4 : ℝ) ^ u = 2 ^ (2 * u) := by rw [pow_mul]; norm_num
      push_cast; rw [this, pow_succ]
      have : (1 : ℝ) ≤ 2 ^ (2 * u) := one_le_pow₀ (by norm_num)
      linarith
    calc Real.log (((4 ^ u : ℕ) : ℝ) + 1) ≤ Real.log ((2 : ℝ) ^ (2 * u + 1)) :=
          Real.log_le_log (by positivity) h1
      _ = (2 * u + 1) * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
  have hsmall : (2 : ℝ) * (2 * u + 1) ≤ ((4 ^ u : ℕ) : ℝ) := by
    exact_mod_cast two_mul_succ_le_four_pow u hu
  have hpos : (0 : ℝ) < (2 * u) * Real.log 2 := by positivity
  rw [hlogy, div_le_iff₀ hpos] at hpi
  have : ((4 ^ u : ℕ) : ℝ) * Real.log 2 / 2 ≤ (N : ℝ) * (2 * u * Real.log 2) := by
    nlinarith
  have h4 : ((4 ^ u : ℕ) : ℝ) = (4 : ℝ) ^ u := by push_cast; ring
  rw [h4] at this
  nlinarith

/-- **The divisor supply hypothesis of `build` holds for `u ≥ 8 h⁴`.** -/
theorem hdiv_of_le (h u : ℕ) (hh : 100 ≤ h) (hu : 8 * h ^ 4 ≤ u) :
    2 ^ (h * h * u - 2 * (h * u)) ≤ (Nat.primesLE (2 ^ (2 * u))).card.choose (h * h / 2) := by
  set N := (Nat.primesLE (2 ^ (2 * u))).card with hN
  set j := h * h / 2 with hj
  set v := u / h with hv
  set m := 2 * u - 2 * v with hm
  have hh0 : 0 < h := by omega
  have hvu : v ≤ u := Nat.div_le_self u h
  have hvh : v * h ≤ u := Nat.div_mul_le_self u h
  have huv : u < h * (v + 1) := by
    have := Nat.lt_mul_div_succ u hh0; rw [hv]; linarith
  have hv8 : 8 * h ^ 3 ≤ v := by
    rw [hv, Nat.le_div_iff_mul_le hh0]
    calc 8 * h ^ 3 * h = 8 * h ^ 4 := by ring
      _ ≤ u := hu
  have h2v : v + 1 ≤ 2 ^ v := Nat.lt_two_pow_self
  have h2v' : 8 * h ^ 3 ≤ 2 ^ v := hv8.trans (Nat.lt_two_pow_self).le
  -- 4^u = 2^m * 4^v ≥ 2^m * 8 h² u
  have h4v : 8 * (h * h) * u ≤ 4 ^ v := by
    have : 4 ^ v = 2 ^ v * 2 ^ v := by rw [← mul_pow]; norm_num
    rw [this]
    calc 8 * (h * h) * u ≤ 8 * (h * h) * (h * (v + 1)) := by gcongr
      _ = (v + 1) * (8 * h ^ 3) := by ring
      _ ≤ 2 ^ v * 2 ^ v := Nat.mul_le_mul h2v h2v'
  have hsplit : 2 ^ (2 * u) = 2 ^ m * 4 ^ v := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]; congr 1; omega
  have hu2 : 2 ≤ u := by nlinarith
  have hpi := pi_four_pow_ge u hu2
  have hNm : 2 * (h * h) * 2 ^ m ≤ N := by
    have h1 : ((2 ^ m * (8 * (h * h) * u) : ℕ) : ℝ) ≤ (4 : ℝ) ^ u := by
      have : 2 ^ m * (8 * (h * h) * u) ≤ 4 ^ u := by
        calc 2 ^ m * (8 * (h * h) * u) ≤ 2 ^ m * 4 ^ v := Nat.mul_le_mul_left _ h4v
          _ = 2 ^ (2 * u) := hsplit.symm
          _ = 4 ^ u := by rw [pow_mul]; norm_num
      exact_mod_cast this
    have h2 : ((2 * (h * h) * 2 ^ m : ℕ) : ℝ) * (4 * u) ≤ (N : ℝ) * (4 * u) := by
      have := h1.trans hpi
      push_cast at this ⊢
      linarith
    have hu0 : (0 : ℝ) < 4 * u := by positivity
    exact_mod_cast le_of_mul_le_mul_right h2 hu0
  have hj2 : 2 * j ≤ h * h := Nat.mul_div_le (h * h) 2
  have hj1 : 1 ≤ j := by rw [hj]; apply Nat.le_div_iff_mul_le (by norm_num) |>.2; nlinarith
  have hjm : j * 2 ^ m ≤ N + 1 - j := by
    have : j + j * 2 ^ m ≤ N := by
      have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      calc j + j * 2 ^ m ≤ 2 * j * 2 ^ m := by nlinarith
        _ ≤ 2 * (h * h) * 2 ^ m := by gcongr; omega
        _ ≤ N := hNm
    omega
  have hmj : h * h * u - 2 * (h * u) ≤ m * j := by
    -- m * j = 2 (u - v) j ≥ (u - v)(h² - 1)
    have h1 : h * h ≤ 2 * j + 1 := by
      have := Nat.div_add_mod (h * h) 2
      have := Nat.mod_lt (h * h) (show 0 < 2 by norm_num)
      omega
    have h2 : m * j = (u - v) * (2 * j) := by rw [hm]; rw [← Nat.mul_sub]; ring
    have h3 : (u - v) * (h * h) ≤ (u - v) * (2 * j) + (u - v) := by
      calc (u - v) * (h * h) ≤ (u - v) * (2 * j + 1) := Nat.mul_le_mul_left _ h1
        _ = _ := by ring
    have h4 : v * (h * h) ≤ h * u := by
      calc v * (h * h) = (v * h) * h := by ring
        _ ≤ u * h := Nat.mul_le_mul_right _ hvh
        _ = h * u := by ring
    have h5 : u ≤ h * u := Nat.le_mul_of_pos_left u hh0
    have h6 : (u - v) * (h * h) + v * (h * h) = u * (h * h) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hvu]
    have h7 : u - v ≤ u := Nat.sub_le u v
    rw [h2]
    have : h * h * u = u * (h * h) := by ring
    omega
  -- choose bound
  have hch := Nat.pow_le_choose (α := ℝ) j N
  have hfac : (j.factorial : ℝ) ≤ (j : ℝ) ^ j := by exact_mod_cast Nat.factorial_le_pow j
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
  have key : (2 : ℝ) ^ (m * j) ≤ (N.choose j : ℝ) := by
    have e1 : (2 : ℝ) ^ (m * j) = ((j : ℝ) * 2 ^ m) ^ j / (j : ℝ) ^ j := by
      rw [mul_pow, ← pow_mul, mul_comm m j]; field_simp
    rw [e1]
    refine le_trans ?_ hch
    have hA : ((j : ℝ) * 2 ^ m) ^ j ≤ ((N + 1 - j : ℕ) : ℝ) ^ j := by
      gcongr; exact_mod_cast hjm
    calc ((j : ℝ) * 2 ^ m) ^ j / (j : ℝ) ^ j ≤ ((N + 1 - j : ℕ) : ℝ) ^ j / (j : ℝ) ^ j := by
          gcongr
      _ ≤ ((N + 1 - j : ℕ) : ℝ) ^ j / (j.factorial : ℝ) := by
          gcongr
  have : 2 ^ (m * j) ≤ N.choose j := by exact_mod_cast key
  exact (Nat.pow_le_pow_right (by norm_num) hmj).trans this

end Erdos1188CoveringSystems
end SolE1188File6

section SolE1188File7

/-!
# Elementary prime-sum estimates

This file proves the two analytic inputs of the lower bound that earlier versions of the
development took as hypotheses.

* `smoothPartBound : SmoothPartBound`: `∑_{n ≤ x} log s_v(n) ≤ 6 x log v` for all `x` and
  all `v ≥ 2`.
* `mertens_tail_proved`: for every `η > 0` there is `T` such that
  `∑_{Z < p ≤ x} 1/p ≤ log log x - log log Z + η` whenever `T ≤ Z ≤ x`.

Both follow from Legendre's formula for `v_p(x!)`, the bounds `x^x/x! ≤ e^x` and `x! ≤ x^x`,
the primorial bound `p# ≤ 4^n` (Mertens' first theorem in the form
`log n - 3 ≤ ∑_{p ≤ n} log p / p ≤ log n + log 4`), and discrete partial summation.
-/

set_option linter.unusedSimpArgs false

namespace Erdos1188CoveringSystems

open Finset Real Nat

/-- `∑_{p ≤ v} v_p(n) log p`. -/
noncomputable def Lsum (v n : ℕ) : ℝ :=
  ∑ p ∈ range (v + 1), (n.factorization p : ℝ) * Real.log p

theorem log_smoothPart_eq (v n : ℕ) : Real.log (smoothPart v n) = Lsum v n := by
  unfold smoothPart Lsum
  rw [Nat.cast_prod, Real.log_prod (fun p hp => by
      have := Nat.prime_of_mem_primeFactors (mem_filter.1 hp).1
      exact_mod_cast (pow_pos this.pos _).ne')]
  simp only [Nat.cast_pow, Real.log_pow]
  apply sum_subset
  · intro p hp
    rw [mem_filter] at hp
    rw [mem_range]; omega
  · intro p hp hpn
    have : n.factorization p = 0 := by
      by_contra h
      apply hpn
      rw [mem_filter]
      refine ⟨?_, by rw [mem_range] at hp; omega⟩
      rw [← Nat.support_factorization]
      exact Finsupp.mem_support_iff.2 h
    simp [this]

theorem sum_factorization_Icc (x p : ℕ) :
    ∑ n ∈ Icc 1 x, n.factorization p = (x !).factorization p := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [sum_Icc_succ_top (by omega), ih, Nat.factorial_succ,
      Nat.factorization_mul (by omega) (Nat.factorial_ne_zero x), Finsupp.add_apply]
    ring

theorem sum_Lsum (v x : ℕ) :
    ∑ n ∈ Icc 1 x, Lsum v n = ∑ p ∈ range (v + 1), ((x !).factorization p : ℝ) * Real.log p := by
  unfold Lsum
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [← sum_mul, ← sum_factorization_Icc x p, Nat.cast_sum]

theorem log_factorial_eq (x : ℕ) :
    Real.log (x ! : ℝ) = ∑ p ∈ range (x + 1), ((x !).factorization p : ℝ) * Real.log p := by
  have h := log_smoothPart_eq x (x !)
  rw [smoothPart_eq_self (Nat.factorial_ne_zero x) (fun p hp => ?_)] at h
  · exact h
  · exact (Nat.Prime.dvd_factorial (Nat.prime_of_mem_primeFactors hp)).1
      (Nat.dvd_of_mem_primeFactors hp)

theorem factorization_factorial_le_real {p : ℕ} (hp : p.Prime) (x : ℕ) :
    ((x !).factorization p : ℝ) ≤ (x : ℝ) / ((p : ℝ) - 1) := by
  have h1 := Nat.factorization_factorial_le_div_pred hp x
  have h2 : ((x / (p - 1) : ℕ) : ℝ) ≤ (x : ℝ) / ((p - 1 : ℕ) : ℝ) := Nat.cast_div_le
  rw [Nat.cast_sub hp.one_le, Nat.cast_one] at h2
  exact (Nat.cast_le.2 h1).trans h2

theorem div_le_factorization_factorial {p : ℕ} (hp : p.Prime) (x : ℕ) :
    x / p ≤ (x !).factorization p := by
  have h1 := Nat.factorization_factorial_mul hp (n := x / p)
  have h2 : (p * (x / p))! ∣ x ! := Nat.factorial_dvd_factorial (Nat.mul_div_le x p)
  have h3 := (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _)
    (Nat.factorial_ne_zero _)).2 h2 p
  omega

theorem real_div_sub_one_le {p : ℕ} (hp : 0 < p) (x : ℕ) :
    (x : ℝ) / p - 1 ≤ ((x / p : ℕ) : ℝ) := by
  have h := Nat.div_add_mod x p
  have hm := Nat.mod_lt x hp
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp
  have e : (x : ℝ) = p * ((x / p : ℕ) : ℝ) + ((x % p : ℕ) : ℝ) := by exact_mod_cast h.symm
  have hmr : ((x % p : ℕ) : ℝ) < p := by exact_mod_cast hm
  rw [div_sub_one hpr.ne', div_le_iff₀ hpr, e]
  nlinarith

/-- `a p = log p / p` for primes and `0` otherwise. -/
noncomputable def aP (p : ℕ) : ℝ := if p.Prime then Real.log p / p else 0

/-- `S n = ∑_{p ≤ n} log p / p`. -/
noncomputable def Sm (n : ℕ) : ℝ := ∑ p ∈ range (n + 1), aP p

theorem log_primorial_le (n : ℕ) :
    ∑ p ∈ range (n + 1), (if p.Prime then Real.log p else 0) ≤ n * Real.log 4 := by
  have h1 : Real.log (primorial n : ℝ) =
      ∑ p ∈ range (n + 1), (if p.Prime then Real.log p else 0) := by
    unfold primorial
    rw [Nat.cast_prod, Real.log_prod (fun p hp => by
      have := (mem_filter.1 hp).2
      exact_mod_cast this.pos.ne'), sum_filter]
  rw [← h1, ← Real.log_pow]
  apply Real.log_le_log (by exact_mod_cast primorial_pos n)
  exact_mod_cast primorial_le_four_pow n

/-- Mertens' first theorem, upper half. -/
theorem Sm_le (n : ℕ) (hn : 1 ≤ n) : Sm n ≤ Real.log n + Real.log 4 := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hterm : ∀ p ∈ range (n + 1),
      (n : ℝ) * aP p - (if p.Prime then Real.log p else 0) ≤
        ((n !).factorization p : ℝ) * Real.log p := by
    intro p _
    unfold aP
    split_ifs with hp
    · have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.one_le)
      have h1 := real_div_sub_one_le hp.pos n
      have h2 : ((n / p : ℕ) : ℝ) ≤ ((n !).factorization p : ℝ) :=
        Nat.cast_le.2 (div_le_factorization_factorial hp n)
      have e : (n : ℝ) * (Real.log p / p) - Real.log p = ((n : ℝ) / p - 1) * Real.log p := by
        ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (h1.trans h2) hl
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  have hsum := sum_le_sum hterm
  rw [sum_sub_distrib, ← mul_sum, ← log_factorial_eq] at hsum
  have hfac : Real.log (n ! : ℝ) ≤ n * Real.log n := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by exact_mod_cast Nat.factorial_pos n)
    exact_mod_cast Nat.factorial_le_pow n
  have hprim := log_primorial_le n
  have : (n : ℝ) * Sm n ≤ n * (Real.log n + Real.log 4) := by
    unfold Sm; nlinarith
  exact le_of_mul_le_mul_left this hnr

/-- The telescoping majorant `g m = (log m + 2) / m`. -/
noncomputable def gT (m : ℕ) : ℝ := (Real.log m + 2) / m

theorem gT_step (m : ℕ) (hm : 1 ≤ m) :
    Real.log (m + 1 : ℕ) / (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1)) ≤ gT m - gT (m + 1) := by
  unfold gT
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm
  push_cast
  have hpos : (0 : ℝ) < m := by linarith
  have hlog : Real.log ((m : ℝ) + 1) - Real.log m ≤ 1 / m := by
    rw [← Real.log_div (by positivity) hpos.ne']
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (m + 1) / m by positivity)
    have e : ((m : ℝ) + 1) / m - 1 = 1 / m := by field_simp; ring
    linarith
  have e1 : ((m : ℝ) + 1 - 1) = m := by ring
  rw [e1]
  have key : ((m : ℝ) + 1) * (Real.log ((m : ℝ) + 1) - Real.log m) ≤ 2 := by
    have h1 : ((m : ℝ) + 1) * (Real.log ((m : ℝ) + 1) - Real.log m) ≤ ((m : ℝ) + 1) * (1 / m) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    have h2 : ((m : ℝ) + 1) * (1 / m) ≤ 2 := by
      rw [mul_one_div, div_le_iff₀ hpos]; linarith
    linarith
  rw [div_sub_div _ _ hpos.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  have hmm : (0 : ℝ) < ((m : ℝ) + 1) * m := by positivity
  have : Real.log ((m : ℝ) + 1) ≤ (Real.log m + 2) * ((m : ℝ) + 1) - m * (Real.log ((m : ℝ) + 1) + 2) := by
    nlinarith
  calc Real.log ((m : ℝ) + 1) * (m * ((m : ℝ) + 1))
      = Real.log ((m : ℝ) + 1) * (((m : ℝ) + 1) * m) := by ring
    _ ≤ ((Real.log m + 2) * ((m : ℝ) + 1) - m * (Real.log ((m : ℝ) + 1) + 2)) * (((m : ℝ) + 1) * m) :=
        mul_le_mul_of_nonneg_right this hmm.le

/-- `b p = log p / (p (p - 1))` for primes, `0` otherwise. -/
noncomputable def bP (p : ℕ) : ℝ :=
  if p.Prime then Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) else 0

theorem gT_nonneg (m : ℕ) : 0 ≤ gT m := by
  unfold gT
  rcases Nat.eq_zero_or_pos m with h | h
  · simp [h]
  · have : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast h)
    positivity

theorem sum_bP_le (n : ℕ) (hn : 1 ≤ n) : ∑ p ∈ range (n + 1), bP p ≤ 2 - gT n := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp [sum_range_succ, bP, gT, Nat.not_prime_zero, Nat.not_prime_one]
  | succ n hn ih =>
    rw [sum_range_succ]
    have hstep : bP (n + 1) ≤ gT n - gT (n + 1) := by
      have h := gT_step n hn
      unfold bP
      split_ifs
      · exact h
      · have : 0 ≤ Real.log (n + 1 : ℕ) / (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1)) := by
          have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 1)
          have h2 : (1 : ℝ) ≤ n := by exact_mod_cast hn
          apply div_nonneg (Real.log_nonneg h1)
          push_cast; nlinarith
        linarith
    linarith

/-- Mertens' first theorem, lower half. -/
theorem Sm_ge (n : ℕ) (hn : 1 ≤ n) : Real.log n - 3 ≤ Sm n := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hterm : ∀ p ∈ range (n + 1),
      ((n !).factorization p : ℝ) * Real.log p ≤ (n : ℝ) * aP p + n * bP p := by
    intro p _
    unfold aP bP
    split_ifs with hp
    · have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.one_le)
      have h1 := factorization_factorial_le_real hp n
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
      have e : (n : ℝ) * (Real.log p / p) + n * (Real.log p / (p * (p - 1))) =
          (n : ℝ) / (p - 1) * Real.log p := by
        have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
        have hp0 : (p : ℝ) ≠ 0 := by linarith
        field_simp
        ring
      rw [e]
      exact mul_le_mul_of_nonneg_right h1 hl
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  have hsum := sum_le_sum hterm
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← log_factorial_eq] at hsum
  have hfac : (n : ℝ) * Real.log n - n ≤ Real.log (n ! : ℝ) := by
    have h := Real.pow_div_factorial_le_exp (n : ℝ) hnr.le n
    have hf : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
    rw [div_le_iff₀ hf] at h
    have h2 := Real.log_le_log (by positivity) h
    rw [Real.log_mul (Real.exp_pos _).ne' hf.ne', Real.log_exp, Real.log_pow] at h2
    linarith
  have hb := sum_bP_le n hn
  have hg := gT_nonneg n
  have : (n : ℝ) * (Real.log n - 3) ≤ n * Sm n := by
    unfold Sm; nlinarith
  exact le_of_mul_le_mul_left this hnr

/-- **Smooth-part estimate.** -/
theorem smoothPartBound : SmoothPartBound := by
  refine ⟨6, by norm_num, fun x v hv => ?_⟩
  have hvr : (2 : ℝ) ≤ v := by exact_mod_cast hv
  have hxr : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  simp_rw [log_smoothPart_eq]
  rw [sum_Lsum]
  have hterm : ∀ p ∈ range (v + 1),
      ((x !).factorization p : ℝ) * Real.log p ≤ 2 * x * aP p := by
    intro p _
    unfold aP
    split_ifs with hp
    · have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.one_le)
      have h1 := factorization_factorial_le_real hp x
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
      have h2 : (x : ℝ) / ((p : ℝ) - 1) ≤ 2 * x / p := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith
      calc ((x !).factorization p : ℝ) * Real.log p ≤ 2 * x / p * Real.log p :=
            mul_le_mul_of_nonneg_right (h1.trans h2) hl
        _ = 2 * x * (Real.log p / p) := by ring
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  have hsum := sum_le_sum hterm
  rw [← mul_sum] at hsum
  have hS := Sm_le v (by omega)
  have hl4 : Real.log 4 ≤ 2 * Real.log v := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    have := Real.log_le_log (by norm_num) hvr
    push_cast; linarith
  have hlv : 0 ≤ Real.log v := Real.log_nonneg (by linarith)
  have : 2 * (x : ℝ) * Sm v ≤ 6 * x * Real.log v := by
    have h1 : 2 * (x : ℝ) * Sm v ≤ 2 * x * (Real.log v + Real.log 4) :=
      mul_le_mul_of_nonneg_left hS (by positivity)
    nlinarith
  unfold Sm at this
  linarith

/-- Discrete partial summation for `∑_{Z < p ≤ x} 1/p`. -/
theorem tail_partial (Z : ℕ) (hZ : 2 ≤ Z) :
    ∀ x, Z ≤ x →
      ∑ p ∈ (Ioc Z x).filter Nat.Prime, (1 : ℝ) / p ≤
        Sm x / Real.log x - Sm Z / Real.log Z + Real.log (Real.log x) - Real.log (Real.log Z) +
          Real.log 4 * (1 / Real.log Z - 1 / Real.log x) := by
  intro x hx
  induction x, hx using Nat.le_induction with
  | base => simp
  | succ x hx ih =>
    rw [sum_filter, sum_Ioc_succ_top hx, ← sum_filter]
    have hx2 : (2 : ℝ) ≤ x := by exact_mod_cast hZ.trans hx
    set L0 := Real.log x with hL0
    set L1 := Real.log ((x + 1 : ℕ) : ℝ) with hL1
    have hL0p : 0 < L0 := Real.log_pos (by linarith)
    have hL01 : L0 ≤ L1 := Real.log_le_log (by linarith) (by push_cast; linarith)
    have hL1p : 0 < L1 := lt_of_lt_of_le hL0p hL01
    have hSm : Sm (x + 1) = Sm x + aP (x + 1) := by
      unfold Sm; rw [sum_range_succ]
    have hterm : (if (x + 1).Prime then (1 : ℝ) / ((x + 1 : ℕ) : ℝ) else 0) = aP (x + 1) / L1 := by
      unfold aP
      split_ifs
      · have hpos : (0 : ℝ) < ((x + 1 : ℕ) : ℝ) := by positivity
        rw [← hL1, div_right_comm, div_self hL1p.ne']
      · simp
    rw [hterm, hSm]
    have hS := Sm_le x (by omega)
    have hd : 0 ≤ 1 / L0 - 1 / L1 := by
      rw [sub_nonneg]; exact one_div_le_one_div_of_le hL0p hL01
    have hll : 1 - L0 / L1 ≤ Real.log L1 - Real.log L0 := by
      have := Real.log_le_sub_one_of_pos (show 0 < L0 / L1 by positivity)
      rw [Real.log_div hL0p.ne' hL1p.ne'] at this
      linarith
    have hkey : Sm x * (1 / L0 - 1 / L1) ≤ (L0 + Real.log 4) * (1 / L0 - 1 / L1) :=
      mul_le_mul_of_nonneg_right hS hd
    have e1 : L0 * (1 / L0 - 1 / L1) = 1 - L0 / L1 := by field_simp
    have e2 : (Sm x + aP (x + 1)) / L1 = Sm x / L1 + aP (x + 1) / L1 := add_div _ _ _
    have e3 : Sm x / L1 - Sm x / L0 = - (Sm x * (1 / L0 - 1 / L1)) := by ring
    nlinarith

/-- **Mertens-type tail bound**, uniform in `Z ≤ x`. -/
theorem tail_bound (Z x : ℕ) (hZ : 2 ≤ Z) (hZx : Z ≤ x) :
    ∑ p ∈ (Ioc Z x).filter Nat.Prime, (1 : ℝ) / p ≤
      Real.log (Real.log x) - Real.log (Real.log Z) + (Real.log 4 + 3) / Real.log Z := by
  have h := tail_partial Z hZ x hZx
  have hZr : (2 : ℝ) ≤ Z := by exact_mod_cast hZ
  have hxr : (2 : ℝ) ≤ x := by exact_mod_cast hZ.trans hZx
  have hLZ : 0 < Real.log Z := Real.log_pos (by linarith)
  have hLx : 0 < Real.log x := Real.log_pos (by linarith)
  have h1 : Sm x / Real.log x ≤ 1 + Real.log 4 / Real.log x := by
    rw [div_le_iff₀ hLx, add_mul, one_mul, div_mul_cancel₀ _ hLx.ne']
    have := Sm_le x (by omega); linarith
  have h2 : 1 - 3 / Real.log Z ≤ Sm Z / Real.log Z := by
    rw [le_div_iff₀ hLZ, sub_mul, one_mul, div_mul_cancel₀ _ hLZ.ne']
    have := Sm_ge Z (by omega); linarith
  have e : Real.log 4 * (1 / Real.log Z - 1 / Real.log x) =
      Real.log 4 / Real.log Z - Real.log 4 / Real.log x := by ring
  have e2 : (Real.log 4 + 3) / Real.log Z = Real.log 4 / Real.log Z + 3 / Real.log Z := add_div _ _ _
  linarith

theorem mertens_tail_proved (η : ℝ) (hη : 0 < η) :
    ∃ T : ℕ, ∀ Z x : ℕ, T ≤ Z → Z ≤ x →
      ∑ p ∈ (Ioc Z x).filter Nat.Prime, (1 : ℝ) / p ≤
        Real.log (Real.log x) - Real.log (Real.log Z) + η := by
  set K := (Real.log 4 + 3) / η with hK
  have hl4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hK0 : 0 < K := by positivity
  refine ⟨⌈Real.exp K⌉₊ + 2, fun Z x hZ hZx => ?_⟩
  have hZ2 : 2 ≤ Z := by omega
  have hb := tail_bound Z x hZ2 hZx
  have hZr : Real.exp K ≤ Z := by
    have := Nat.le_ceil (Real.exp K)
    have h2 : ((⌈Real.exp K⌉₊ : ℕ) : ℝ) ≤ Z := by exact_mod_cast (by omega : ⌈Real.exp K⌉₊ ≤ Z)
    linarith
  have hlogZ : K ≤ Real.log Z := by
    have := Real.log_le_log (Real.exp_pos K) hZr
    rwa [Real.log_exp] at this
  have hLZ : 0 < Real.log Z := lt_of_lt_of_le hK0 hlogZ
  have : (Real.log 4 + 3) / Real.log Z ≤ η := by
    rw [div_le_iff₀ hLZ]
    have : Real.log 4 + 3 = K * η := by rw [hK]; field_simp
    rw [this]
    nlinarith
  linarith

end Erdos1188CoveringSystems
end SolE1188File7

section SolE1188File8

/-!
# The asymptotic formulas for `F x` and `k x`

The main theorem `Erdos1188CoveringSystems.main_theorem` states
`log F(x) ~ (1 - log 2) x log x` and `k(x) ~ (1 - log 2) x`.

The lower bounds (`lower_bound`) are proved unconditionally from the explicit
construction (`Data.lower_bounds`, `build`, `card_E0_ge`) and the elementary
prime-sum estimates of `Mertens.lean` (`smoothPartBound`, `mertens_tail_proved`).

The upper bounds are Martins's theorem, entering as the single hypothesis
`MartinsUpper` of `main_theorem`.
-/

set_option linter.unusedSimpArgs false

namespace Erdos1188CoveringSystems

open Finset Real Filter Topology

/-- **Hypothesis (Martins's upper bounds).** For every `ε > 0`, eventually
`k(x) ≤ (1 - log 2 + ε) x` and `log F(x) ≤ (1 - log 2 + ε) x log x`. -/
def MartinsUpper : Prop :=
  ∀ ε > 0, ∀ᶠ x : ℕ in atTop,
    (k x : ℝ) ≤ (1 - Real.log 2 + ε) * x ∧
      Real.log (F x) ≤ (1 - Real.log 2 + ε) * (x * Real.log x)

theorem log_two_ge_half : (1 : ℝ) / 2 ≤ Real.log 2 := by
  have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
  rw [one_div, Real.log_inv] at this
  linarith

theorem k_le (x : ℕ) : k x ≤ x := by
  classical
  unfold k
  refine Finset.sup_le fun S _ => ?_
  unfold numClasses
  calc (Finset.univ.filter fun m => (S m).isSome).card ≤ (Finset.univ : Finset (Modulus x)).card :=
        card_le_card (filter_subset _ _)
    _ = (Icc 2 x).card := by rw [card_univ, Fintype.card_coe]
    _ ≤ x := by simp

/-- Size of `x` in terms of `u = ⌊log₂ x⌋ / (2h²)`. -/
theorem x_bounds (h u x : ℕ) (hh : 1 ≤ h) (hx1 : 1 ≤ x)
    (hux : u = Nat.log 2 x / (2 * (h * h))) :
    2 ^ (2 * (h * h * u)) ≤ x ∧ x < 2 ^ (2 * (h * h * u) + 2 * (h * h)) := by
  have hpos : 0 < 2 * (h * h) := by positivity
  have h1 : 2 * (h * h * u) ≤ Nat.log 2 x := by
    have := Nat.div_mul_le_self (Nat.log 2 x) (2 * (h * h))
    rw [← hux] at this
    calc 2 * (h * h * u) = u * (2 * (h * h)) := by ring
      _ ≤ _ := this
  have h2 : Nat.log 2 x < 2 * (h * h * u) + 2 * (h * h) := by
    have := Nat.lt_mul_div_succ (Nat.log 2 x) hpos
    rw [← hux] at this
    calc Nat.log 2 x < 2 * (h * h) * (u + 1) := this
      _ = _ := by ring
  constructor
  · exact (Nat.pow_le_pow_right (by norm_num) h1).trans (Nat.pow_log_le_self 2 (by omega))
  · exact (Nat.lt_pow_succ_log_self (by norm_num) x).trans_le
      (Nat.pow_le_pow_right (by norm_num) h2)

/-- `log x / log Z ≤ 2 + O(1/h)`, in the form used for Mertens. -/
theorem loglog_le (h u x : ℕ) (hh : 100 ≤ h) (hu : h * h ≤ u)
    (hx1 : 2 ^ (2 * (h * h * u)) ≤ x) (hx2 : x < 2 ^ (2 * (h * h * u) + 2 * (h * h))) :
    Real.log (Real.log x) - Real.log (Real.log ((2 ^ (h * h * u - 10 * (h * u)) : ℕ) : ℝ))
      ≤ Real.log 2 + 22 / h := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hhr : (100 : ℝ) ≤ h := by exact_mod_cast hh
  have hA3 : h * h * h ≤ h * u := by
    calc h * h * h = h * (h * h) := by ring
      _ ≤ h * u := Nat.mul_le_mul_left _ hu
  have hAr : (h : ℝ) ^ 3 ≤ ((h * u : ℕ) : ℝ) := by
    have : ((h * h * h : ℕ) : ℝ) ≤ ((h * u : ℕ) : ℝ) := by exact_mod_cast hA3
    push_cast at this ⊢; nlinarith
  set a : ℝ := ((h * u : ℕ) : ℝ) with ha
  have ha0 : 0 < a := by
    have : (0 : ℝ) < (h : ℝ) ^ 3 := by positivity
    linarith
  have h10 : 10 * (h * u) ≤ h * h * u := by
    calc 10 * (h * u) ≤ h * (h * u) := Nat.mul_le_mul_right _ (by omega)
      _ = h * h * u := by ring
  have hZexp : ((h * h * u - 10 * (h * u) : ℕ) : ℝ) = h * a - 10 * a := by
    rw [Nat.cast_sub h10, ha]; push_cast; ring
  have hlogZ : Real.log ((2 ^ (h * h * u - 10 * (h * u)) : ℕ) : ℝ) = (h * a - 10 * a) * Real.log 2 := by
    rw [Nat.cast_pow, Real.log_pow, hZexp]; push_cast; ring
  have hden : 0 < h * a - 10 * a := by nlinarith
  have hxpos : (0 : ℝ) < x := by
    have : 0 < 2 ^ (2 * (h * h * u)) := by positivity
    exact_mod_cast (show 0 < x by omega)
  have hlogx1 : (h * a - 10 * a) * Real.log 2 ≤ Real.log x := by
    rw [← hlogZ]
    apply Real.log_le_log (by positivity)
    have : 2 ^ (h * h * u - 10 * (h * u)) ≤ x :=
      (Nat.pow_le_pow_right (by norm_num) (by omega)).trans hx1
    exact_mod_cast this
  have hlogx2 : Real.log x ≤ (2 * h * a + 2 * h ^ 2) * Real.log 2 := by
    have : Real.log x ≤ Real.log ((2 : ℝ) ^ (2 * (h * h * u) + 2 * (h * h))) :=
      Real.log_le_log hxpos (by exact_mod_cast hx2.le)
    rw [Real.log_pow] at this
    have e : ((2 * (h * h * u) + 2 * (h * h) : ℕ) : ℝ) = 2 * h * a + 2 * h ^ 2 := by
      rw [ha]; push_cast; ring
    rw [e] at this; exact this
  rw [hlogZ]
  have hZpos : 0 < (h * a - 10 * a) * Real.log 2 := by positivity
  have hxlpos : 0 < Real.log x := lt_of_lt_of_le hZpos hlogx1
  rw [← Real.log_div hxlpos.ne' hZpos.ne']
  set q : ℝ := (h * a + h ^ 2) / (h * a - 10 * a) with hq
  have hq0 : 0 < q := by positivity
  have hratio : Real.log x / ((h * a - 10 * a) * Real.log 2) ≤ 2 * q := by
    rw [div_le_iff₀ hZpos]
    have e : 2 * q * ((h * a - 10 * a) * Real.log 2) = (2 * h * a + 2 * h ^ 2) * Real.log 2 := by
      have hd := hden.ne'
      calc 2 * q * ((h * a - 10 * a) * Real.log 2)
          = 2 * (q * (h * a - 10 * a)) * Real.log 2 := by ring
        _ = 2 * (h * a + h ^ 2) * Real.log 2 := by rw [hq, div_mul_cancel₀ _ hd]
        _ = _ := by ring
    rw [e]; exact hlogx2
  have h1 : Real.log (Real.log x / ((h * a - 10 * a) * Real.log 2)) ≤ Real.log (2 * q) :=
    Real.log_le_log (by positivity) hratio
  rw [Real.log_mul (by norm_num) hq0.ne'] at h1
  have h2 := Real.log_le_sub_one_of_pos hq0
  have h3 : q - 1 ≤ 22 / h := by
    rw [hq, div_sub_one hden.ne', div_le_div_iff₀ hden (by positivity)]
    nlinarith
  linarith

theorem card_words (J b : ℕ) : Fintype.card (Words J b) = 2 ^ (b * J) := by
  rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_fin, ← pow_mul]

theorem C_nonneg (C : ℝ)
    (hC : ∀ x v : ℕ, 2 ≤ v → ∑ n ∈ Icc 1 x, Real.log (smoothPart v n) ≤ C * x * Real.log v) :
    0 ≤ C := by
  have h1 := hC 1 2 le_rfl
  have h0 : 0 ≤ ∑ n ∈ Icc 1 1, Real.log (smoothPart 2 n) :=
    sum_nonneg fun n _ => log_smoothPart_nonneg 2 n
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  by_contra hneg
  push Not at hneg
  have : C * ((1 : ℕ) : ℝ) * Real.log ((2 : ℕ) : ℝ) < 0 := by
    push_cast; nlinarith
  linarith

/-- The real-analysis step from `G M ≥ c' x` to `log F ≥ (c' - 4/h) x log x`. -/
theorem logF_bound (x G M Fx h : ℕ) (ar c' : ℝ) (hh : 100 ≤ h) (hx1 : 1 ≤ x) (hMpos : 0 < M)
    (hF : M.factorial ^ G ≤ Fx) (hGM : (x : ℝ) * c' ≤ G * M) (hc'1 : c' ≤ 1)
    (harh : (h : ℝ) ^ 3 ≤ ar)
    (hlogM : Real.log (M : ℝ) = (2 * h * ar - 4 * ar) * Real.log 2)
    (hlogx2 : Real.log x ≤ (2 * h * ar + 2 * h ^ 2) * Real.log 2) :
    (x : ℝ) * (c' - 4 / h) * Real.log x ≤ Real.log Fx := by
  have hxr : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  have hxlog : 0 ≤ Real.log x := Real.log_nonneg (by exact_mod_cast hx1)
  have hF1 : 1 ≤ Fx := (Nat.one_le_pow _ _ (Nat.factorial_pos M)).trans hF
  have hlogF0 : 0 ≤ Real.log Fx := Real.log_nonneg (by exact_mod_cast hF1)
  by_cases hc : c' - 4 / h ≤ 0
  · have : (x : ℝ) * (c' - 4 / h) * Real.log x ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hxr hc) hxlog
    exact this.trans hlogF0
  push Not at hc
  have hhr : (100 : ℝ) ≤ h := by exact_mod_cast hh
  have hhpos : (0 : ℝ) < h := by linarith
  have hc'pos : 0 < c' := by
    have : 0 < 4 / (h : ℝ) := by positivity
    linarith
  have hlogfac : (M : ℝ) * Real.log M - M ≤ Real.log (M.factorial) := by
    have h1 := Real.pow_div_factorial_le_exp (M : ℝ) (Nat.cast_nonneg M) M
    have hMr : (0 : ℝ) < M := by exact_mod_cast hMpos
    have hfr : (0 : ℝ) < M.factorial := by exact_mod_cast Nat.factorial_pos M
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_exp, Real.log_div (by positivity) hfr.ne', Real.log_pow] at h2
    linarith
  have hlogF : (G : ℝ) * ((M : ℝ) * Real.log M - M) ≤ Real.log Fx := by
    have h1 : Real.log (((M.factorial ^ G : ℕ)) : ℝ) ≤ Real.log Fx :=
      Real.log_le_log (by exact_mod_cast pow_pos (Nat.factorial_pos M) G)
        (by exact_mod_cast hF)
    rw [Nat.cast_pow, Real.log_pow] at h1
    have hG0 : (0 : ℝ) ≤ G := Nat.cast_nonneg G
    nlinarith
  have hL := log_two_ge_half
  have hfac4 : 0 ≤ 1 - 4 / (h : ℝ) := by
    rw [sub_nonneg, div_le_one hhpos]; linarith
  have hMx : (1 - 4 / (h : ℝ)) * Real.log x ≤ Real.log M - 1 := by
    rw [hlogM]
    have k1 : (1 - 4 / (h : ℝ)) * Real.log x ≤ (1 - 4 / h) * ((2 * h * ar + 2 * h ^ 2) * Real.log 2) :=
      mul_le_mul_of_nonneg_left hlogx2 hfac4
    have k2 : (1 - 4 / (h : ℝ)) * ((2 * h * ar + 2 * h ^ 2) * Real.log 2) ≤
        (2 * h * ar - 4 * ar) * Real.log 2 - 1 := by
      have e : (1 - 4 / (h : ℝ)) * ((2 * h * ar + 2 * h ^ 2) * Real.log 2) =
          ((h - 4) * (2 * h * ar + 2 * h ^ 2) * Real.log 2) / h := by field_simp
      rw [e, div_le_iff₀ hhpos]
      have h3 : (h : ℝ) ^ 4 ≤ h * ar := by nlinarith
      have h4 : (h : ℝ) ≤ (4 * h * ar - 2 * h ^ 3) * Real.log 2 := by
        have a1 : (h : ℝ) ^ 3 ≤ h ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
        have a2 : (h : ℝ) ^ 1 ≤ h ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
        have : (h : ℝ) ≤ 2 * h ^ 4 - h ^ 3 := by rw [pow_one] at a2; linarith
        have a3 : 0 ≤ 4 * h * ar - 2 * h ^ 3 - 2 * h := by linarith
        nlinarith [mul_nonneg a3 (sub_nonneg.2 hL)]
      have hL0 : 0 ≤ Real.log 2 := by linarith
      nlinarith [mul_nonneg (sq_nonneg (h : ℝ)) hL0]
    linarith
  calc (x : ℝ) * (c' - 4 / h) * Real.log x ≤ (x : ℝ) * c' * ((1 - 4 / h) * Real.log x) := by
        have : c' - 4 / (h : ℝ) ≤ c' * (1 - 4 / h) := by
          have : c' * (4 / (h : ℝ)) ≤ 4 / h := by
            calc c' * (4 / (h : ℝ)) ≤ 1 * (4 / h) := by gcongr
              _ = 4 / h := one_mul _
          nlinarith
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hxr) hxlog
        nlinarith
    _ ≤ (G : ℝ) * M * (Real.log M - 1) := by
        apply mul_le_mul hGM hMx (mul_nonneg hfac4 hxlog)
        positivity
    _ = (G : ℝ) * ((M : ℝ) * Real.log M - M) := by ring
    _ ≤ Real.log Fx := hlogF

/-- **The lower bound at a single `x`.** For `h ≥ 100`, `u = ⌊log₂ x⌋/(2h²) ≥ 8h⁴`,
with `t = ∑_{Z<p≤x} 1/p` (`Z = 2^{h²u-10hu}`):
`k(x) ≥ (1 - t - 10C/h - 6/2^u) x` and
`log F(x) ≥ (1 - t - 10C/h - 6/2^u - 4/h) x log x`. -/
theorem main_bound (h u x : ℕ) (hh : 100 ≤ h) (hu : 8 * h ^ 4 ≤ u) (hx1 : 1 ≤ x)
    (hux : u = Nat.log 2 x / (2 * (h * h))) (C : ℝ)
    (hC : ∀ x v : ℕ, 2 ≤ v → ∑ n ∈ Icc 1 x, Real.log (smoothPart v n) ≤ C * x * Real.log v) :
    (x : ℝ) * (1 - ∑ p ∈ (Ioc (2 ^ (h * h * u - 10 * (h * u))) x).filter Nat.Prime, (1 : ℝ) / p
        - 10 * C / h - 6 / 2 ^ u) ≤ k x ∧
      (x : ℝ) * (1 - ∑ p ∈ (Ioc (2 ^ (h * h * u - 10 * (h * u))) x).filter Nat.Prime, (1 : ℝ) / p
        - 10 * C / h - 6 / 2 ^ u - 4 / h) * Real.log x ≤ Real.log (F x) := by
  set t := ∑ p ∈ (Ioc (2 ^ (h * h * u - 10 * (h * u))) x).filter Nat.Prime, (1 : ℝ) / p with ht
  have hC0 := C_nonneg C hC
  have hh4 : h * h ≤ h ^ 4 := by
    rw [show h ^ 4 = (h * h) * (h * h) by ring]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have hhu : h * h ≤ u := by linarith
  have h2hu : 2 * (h * h) ≤ u := by linarith
  have hle_u : h ≤ u := le_trans (Nat.le_mul_of_pos_left h (by omega)) hhu
  obtain ⟨hxl, hxu⟩ := x_bounds h u x (by omega) hx1 hux
  obtain ⟨D, hJ, hb, Bad, hBad, hE⟩ := build h u x hh hhu hx1 hux (hdiv_of_le h u hh hu)
  obtain ⟨hF, hk⟩ := D.lower_bounds
  rw [card_words, hJ, hb] at hF hk
  have hcount := card_E0_ge h u x hh (by nlinarith) hxl C hC
  rw [← ht] at hcount
  set A := h * u with hA
  set B := h * h * u with hB
  set G := D.G with hG
  set M := 2 ^ (2 * A * (h - 2)) with hM
  have hBA : B = h * A := by rw [hA, hB]; ring
  have hh2 : h - 2 + 2 = h := by omega
  have eM : 2 * A * (h - 2) + 4 * A = 2 * B := by
    calc 2 * A * (h - 2) + 4 * A = 2 * A * (h - 2 + 2) := by ring
      _ = 2 * B := by rw [hh2, hBA]; ring
  have hAu : h * h * h ≤ A := by
    rw [hA]; calc h * h * h = h * (h * h) := by ring
      _ ≤ h * u := Nat.mul_le_mul_left _ hhu
  have huA : u ≤ A := by rw [hA]; exact Nat.le_mul_of_pos_left u (by omega)
  have h2hA : 2 * (h * h) * h ≤ A := by
    rw [hA]; calc 2 * (h * h) * h = h * (2 * (h * h)) := by ring
      _ ≤ h * u := Nat.mul_le_mul_left _ h2hu
  -- the four error terms, in ℕ
  have hGM : G * M ≤ x := hk.trans (k_le x)
  have ea : M * 2 ^ u ≤ x := by
    rw [hM, ← pow_add]
    exact (Nat.pow_le_pow_right (by norm_num) (by omega)).trans hxl
  have eb : G * (x / 2 ^ (8 * A)) * 2 ^ u ≤ x := by
    have h1 : G * x * 2 ^ u ≤ x * 2 ^ (8 * A) := by
      have h2 : x * 2 ^ u ≤ M * 2 ^ (8 * A) := by
        calc x * 2 ^ u ≤ 2 ^ (2 * B + 2 * (h * h)) * 2 ^ u := Nat.mul_le_mul_right _ hxu.le
          _ = 2 ^ (2 * B + 2 * (h * h) + u) := by rw [← pow_add]
          _ ≤ 2 ^ (2 * A * (h - 2) + 8 * A) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
          _ = M * 2 ^ (8 * A) := by rw [hM, ← pow_add]
      calc G * x * 2 ^ u = G * (x * 2 ^ u) := by ring
        _ ≤ G * (M * 2 ^ (8 * A)) := Nat.mul_le_mul_left _ h2
        _ = G * M * 2 ^ (8 * A) := by ring
        _ ≤ x * 2 ^ (8 * A) := Nat.mul_le_mul_right _ hGM
    have h3 : G * (x / 2 ^ (8 * A)) * 2 ^ u * 2 ^ (8 * A) ≤ x * 2 ^ (8 * A) := by
      calc G * (x / 2 ^ (8 * A)) * 2 ^ u * 2 ^ (8 * A)
          = G * (x / 2 ^ (8 * A) * 2 ^ (8 * A)) * 2 ^ u := by ring
        _ ≤ G * x * 2 ^ u := by gcongr; exact Nat.div_mul_le_self x _
        _ ≤ x * 2 ^ (8 * A) := h1
    exact Nat.le_of_mul_le_mul_right h3 (by positivity)
  have ec : Bad * 2 ^ u ≤ x := by
    have hσ : u ≤ (2 * A - 2 * (h * h * h)) / (h - 2) := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      have : u * (h - 2) ≤ u * h := Nat.mul_le_mul_left _ (by omega)
      have : 2 * (h * h * h) + u * h ≤ 2 * A := by
        rw [hA]; nlinarith
      omega
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hσ)).trans hBad
  have ed : (h - 1) * (x / 2 ^ (2 * A)) * 2 ^ u ≤ x := by
    have hh2u : h ≤ 2 ^ u := (Nat.lt_two_pow_self (n := h)).le.trans
      (Nat.pow_le_pow_right (by norm_num) hle_u)
    calc (h - 1) * (x / 2 ^ (2 * A)) * 2 ^ u ≤ 2 ^ u * (x / 2 ^ (2 * A)) * 2 ^ u := by
          gcongr; omega
      _ = (x / 2 ^ (2 * A)) * 2 ^ (2 * u) := by rw [two_mul u, pow_add]; ring
      _ ≤ (x / 2 ^ (2 * A)) * 2 ^ (2 * A) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
      _ ≤ x := Nat.div_mul_le_self x _
  have hEnat : (E0 h u x).card * 2 ^ u ≤ G * M * 2 ^ u + 4 * x := by
    have := Nat.mul_le_mul_right (2 ^ u) hE
    calc (E0 h u x).card * 2 ^ u ≤ _ := this
      _ = G * M * 2 ^ u + G * (x / 2 ^ (8 * A)) * 2 ^ u + M * 2 ^ u + Bad * 2 ^ u
          + (h - 1) * (x / 2 ^ (2 * A)) * 2 ^ u := by ring
      _ ≤ G * M * 2 ^ u + 4 * x := by omega
  -- pass to ℝ
  have hxr : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  have h2u : (0 : ℝ) < 2 ^ u := by positivity
  have hEr : ((E0 h u x).card : ℝ) ≤ (G * M : ℕ) + 4 * x / 2 ^ u := by
    have : ((E0 h u x).card : ℝ) * 2 ^ u ≤ ((G * M : ℕ) : ℝ) * 2 ^ u + 4 * x := by
      exact_mod_cast hEnat
    rw [add_div' _ _ _ h2u.ne', le_div_iff₀ h2u]
    linarith
  have hA' : (x : ℝ) / 2 ^ A ≤ x / 2 ^ u :=
    div_le_div_of_nonneg_left hxr h2u (pow_le_pow_right₀ (by norm_num) huA)
  have h2u' : (x : ℝ) / 2 ^ (2 * u) ≤ x / 2 ^ u :=
    div_le_div_of_nonneg_left hxr h2u (pow_le_pow_right₀ (by norm_num) (by omega))
  have hGMr : (x : ℝ) * (1 - t - 10 * C / h - 6 / 2 ^ u) ≤ ((G * M : ℕ) : ℝ) := by
    have e1 : (x : ℝ) * (1 - t - 10 * C / h - 6 / 2 ^ u) =
        x - x * t - 2 * C * x / h - 8 * C * x / h - 6 * (x / 2 ^ u) := by ring
    have e2 : (4 : ℝ) * x / 2 ^ u = 4 * (x / 2 ^ u) := by ring
    rw [e1]; rw [e2] at hEr
    linarith
  refine ⟨hGMr.trans (by exact_mod_cast hk), ?_⟩
  -- the bound for log F
  have ht0 : 0 ≤ t := sum_nonneg fun p _ => by positivity
  have hc'1 : 1 - t - 10 * C / h - 6 / 2 ^ u ≤ 1 := by
    have : 0 ≤ 10 * C / (h : ℝ) := by positivity
    have : 0 ≤ 6 / (2 : ℝ) ^ u := by positivity
    linarith only [ht0, this, ‹0 ≤ 10 * C / (h : ℝ)›]
  have hGMr' : (x : ℝ) * (1 - t - 10 * C / h - 6 / 2 ^ u) ≤ (G : ℝ) * M := by
    have := hGMr; push_cast at this; exact this
  have harh : (h : ℝ) ^ 3 ≤ (A : ℝ) := by
    have : ((h * h * h : ℕ) : ℝ) ≤ (A : ℝ) := by exact_mod_cast hAu
    push_cast at this; nlinarith only [this]
  have hlogM : Real.log (M : ℝ) = (2 * h * (A : ℝ) - 4 * A) * Real.log 2 := by
    have e : ((2 * A * (h - 2) : ℕ) : ℝ) = 2 * h * (A : ℝ) - 4 * A := by
      have e0 : 2 * A * (h - 2) + 4 * A = 2 * (h * A) := by rw [eM, hBA]
      have := congrArg (fun n : ℕ => (n : ℝ)) e0
      push_cast at this ⊢
      linarith only [this]
    rw [hM, Nat.cast_pow, Real.log_pow, e]; push_cast; ring
  have hlogx2 : Real.log x ≤ (2 * h * (A : ℝ) + 2 * h ^ 2) * Real.log 2 := by
    have hxpos : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
    have : Real.log x ≤ Real.log ((2 : ℝ) ^ (2 * B + 2 * (h * h))) :=
      Real.log_le_log hxpos (by exact_mod_cast hxu.le)
    rw [Real.log_pow, hBA] at this
    push_cast at this; linarith only [this]
  exact logF_bound x G M (F x) h A _ hh hx1 (by positivity) hF hGMr' hc'1 harh hlogM hlogx2

/-- **Lower bounds (unconditional).** For every `ε > 0`, eventually
`k(x) ≥ (1 - log 2 - ε) x` and `log F(x) ≥ (1 - log 2 - ε) x log x`. -/
theorem lower_bound :
    ∀ ε > 0, ∀ᶠ x : ℕ in atTop,
      (1 - Real.log 2 - ε) * x ≤ k x ∧
        (1 - Real.log 2 - ε) * (x * Real.log x) ≤ Real.log (F x) := by
  intro ε hε
  obtain ⟨C, hC0, hC⟩ := smoothPartBound
  obtain ⟨T, hT⟩ := mertens_tail_proved (ε / 4) (by positivity)
  obtain ⟨h0, hh0⟩ := exists_nat_gt (4 * (10 * C + 26) / ε)
  obtain ⟨h, hh, hherr⟩ : ∃ h : ℕ, 100 ≤ h ∧ (10 * C + 26) / (h : ℝ) ≤ ε / 4 := by
    refine ⟨h0 + 100, by omega, ?_⟩
    have hhr : (0 : ℝ) < ((h0 + 100 : ℕ) : ℝ) := by positivity
    have h1 : (h0 : ℝ) ≤ ((h0 + 100 : ℕ) : ℝ) := by push_cast; linarith
    rw [div_lt_iff₀ hε] at hh0
    rw [div_le_iff₀ hhr]
    nlinarith
  have hhr : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  obtain ⟨U1, hU1⟩ := exists_nat_gt (24 / ε)
  obtain ⟨U, hU8, hUT, hUU1⟩ : ∃ U : ℕ, 8 * h ^ 4 ≤ U ∧ T ≤ U ∧ U1 ≤ U :=
    ⟨8 * h ^ 4 + T + U1, by omega, by omega, by omega⟩
  rw [eventually_atTop]
  refine ⟨2 ^ (2 * (h * h) * U), fun x hx => ?_⟩
  obtain ⟨u, hux⟩ : ∃ u : ℕ, u = Nat.log 2 x / (2 * (h * h)) := ⟨_, rfl⟩
  have hx1 : 1 ≤ x := le_trans Nat.one_le_two_pow hx
  have huU : U ≤ u := by
    rw [hux, Nat.le_div_iff_mul_le (by positivity)]
    have := Nat.le_log_of_pow_le (by norm_num) hx
    calc U * (2 * (h * h)) = 2 * (h * h) * U := by ring
      _ ≤ _ := this
  have hu8 : 8 * h ^ 4 ≤ u := by omega
  have hh4 : h * h ≤ h ^ 4 := by
    rw [show h ^ 4 = (h * h) * (h * h) by ring]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have hhu : h * h ≤ u := by omega
  obtain ⟨hk, hF⟩ := main_bound h u x hh hu8 hx1 hux C hC
  obtain ⟨hxl, hxu⟩ := x_bounds h u x (by omega) hx1 hux
  have hexp : u ≤ h * h * u - 10 * (h * u) := by
    have : 10 * (h * u) + u ≤ h * h * u := by
      calc 10 * (h * u) + u ≤ 11 * (h * u) := by nlinarith
        _ ≤ h * (h * u) := Nat.mul_le_mul_right _ (by omega)
        _ = h * h * u := by ring
    omega
  have hZ : T ≤ 2 ^ (h * h * u - 10 * (h * u)) :=
    (show T ≤ u by omega).trans ((Nat.lt_two_pow_self).le.trans
      (Nat.pow_le_pow_right (by norm_num) hexp))
  have hZx : 2 ^ (h * h * u - 10 * (h * u)) ≤ x :=
    (Nat.pow_le_pow_right (by norm_num)
      ((Nat.sub_le _ _).trans (Nat.le_mul_of_pos_left _ two_pos))).trans hxl
  have htail := hT _ x hZ hZx
  have hll := loglog_le h u x hh hhu hxl hxu
  have h4h : 0 ≤ 4 / (h : ℝ) := by positivity
  have h2u : 6 / (2 : ℝ) ^ u ≤ ε / 4 := by
    have h1 : (U1 : ℝ) ≤ (2 : ℝ) ^ u := by
      have : U1 ≤ 2 ^ u := (show U1 ≤ u by omega).trans (Nat.lt_two_pow_self).le
      exact_mod_cast this
    rw [div_lt_iff₀ hε] at hU1
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  set t := ∑ p ∈ (Ioc (2 ^ (h * h * u - 10 * (h * u))) x).filter Nat.Prime, (1 : ℝ) / p
  have hsplit : 10 * C / (h : ℝ) + 22 / h + 4 / h = (10 * C + 26) / h := by ring
  have hc1 : 1 - Real.log 2 - ε ≤ 1 - t - 10 * C / h - 6 / 2 ^ u := by linarith
  have hc2 : 1 - Real.log 2 - ε ≤ 1 - t - 10 * C / h - 6 / 2 ^ u - 4 / h := by linarith
  have hxr : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  have hxlog : 0 ≤ Real.log x := Real.log_nonneg (by exact_mod_cast hx1)
  constructor
  · calc (1 - Real.log 2 - ε) * x ≤ (1 - t - 10 * C / h - 6 / 2 ^ u) * x :=
          mul_le_mul_of_nonneg_right hc1 hxr
      _ = x * (1 - t - 10 * C / h - 6 / 2 ^ u) := by ring
      _ ≤ k x := hk
  · calc (1 - Real.log 2 - ε) * (x * Real.log x)
          ≤ (1 - t - 10 * C / h - 6 / 2 ^ u - 4 / h) * (x * Real.log x) :=
          mul_le_mul_of_nonneg_right hc2 (mul_nonneg hxr hxlog)
      _ = x * (1 - t - 10 * C / h - 6 / 2 ^ u - 4 / h) * Real.log x := by ring
      _ ≤ Real.log (F x) := hF

/-- **Main theorem (Erdős 1188 / Martins's Question 6.7).**
`log F(x) ~ (1 - log 2) x log x` and `k(x) ~ (1 - log 2) x`.

The lower bounds are proved unconditionally (`lower_bound`); Martins's upper
bounds `MartinsUpper` are the only hypothesis. -/
theorem main_theorem (hU : MartinsUpper) :
    Tendsto (fun x : ℕ => Real.log (F x) / (x * Real.log x)) atTop (𝓝 (1 - Real.log 2)) ∧
      Tendsto (fun x : ℕ => (k x : ℝ) / x) atTop (𝓝 (1 - Real.log 2)) := by
  have hL := lower_bound
  have hpos : ∀ᶠ x : ℕ in atTop, (0 : ℝ) < x ∧ 0 < (x : ℝ) * Real.log x := by
    filter_upwards [eventually_ge_atTop 2] with x hx
    have hx' : (2 : ℝ) ≤ x := by exact_mod_cast hx
    have : 0 < Real.log x := Real.log_pos (by linarith)
    exact ⟨by linarith, by positivity⟩
  constructor
  · rw [tendsto_order]
    constructor
    · intro a ha
      filter_upwards [hL ((1 - Real.log 2 - a) / 2) (by linarith), hpos] with x hx hp
      rw [lt_div_iff₀ hp.2]
      have : a * (x * Real.log x) < (1 - Real.log 2 - (1 - Real.log 2 - a) / 2) * (x * Real.log x) :=
        mul_lt_mul_of_pos_right (by linarith) hp.2
      linarith [hx.2]
    · intro b hb
      filter_upwards [hU ((b - (1 - Real.log 2)) / 2) (by linarith), hpos] with x hx hp
      rw [div_lt_iff₀ hp.2]
      have : (1 - Real.log 2 + (b - (1 - Real.log 2)) / 2) * (x * Real.log x) < b * (x * Real.log x) :=
        mul_lt_mul_of_pos_right (by linarith) hp.2
      linarith [hx.2]
  · rw [tendsto_order]
    constructor
    · intro a ha
      filter_upwards [hL ((1 - Real.log 2 - a) / 2) (by linarith), hpos] with x hx hp
      rw [lt_div_iff₀ hp.1]
      have : a * x < (1 - Real.log 2 - (1 - Real.log 2 - a) / 2) * x :=
        mul_lt_mul_of_pos_right (by linarith) hp.1
      linarith [hx.1]
    · intro b hb
      filter_upwards [hU ((b - (1 - Real.log 2)) / 2) (by linarith), hpos] with x hx hp
      rw [div_lt_iff₀ hp.1]
      have : (1 - Real.log 2 + (b - (1 - Real.log 2)) / 2) * x < b * x :=
        mul_lt_mul_of_pos_right (by linarith) hp.1
      linarith [hx.1]

end Erdos1188CoveringSystems
end SolE1188File8

section SolE1188File9

/-!
# Erdős 1188: Martins's upper bounds and the two limits without hypothesis

`Erdos1188CoveringSystems.main_theorem` derives the two limits
`log F(x) / (x log x) → 1 - log 2` and `k(x) / x → 1 - log 2` from the lower bounds
(`Erdos1188CoveringSystems.lower_bound`, proved there) and one hypothesis, `MartinsUpper`.  This
module proves `MartinsUpper` (`martinsUpper`), following Section 1 of the written proof, and
states the two limits with no hypothesis (`limits`, `tendsto_log_F`, `tendsto_k`).  Here `F x`
counts the minimal covering systems with distinct moduli in `[2,x]`, with their residues, and
`k x` is their largest number of classes (definitions in `Erdos1188CoveringSystems.Basic`).

* Finite facts.  Let `S` be a minimal covering system with distinct moduli in `[2,x]`.  If a prime
  `p` divides one of its moduli, then at least `p` of its moduli are multiples of `p`
  (`prime_le_card_multiples`), so `p² ≤ x` (`prime_sq_le`).  So every modulus of `S` lies in the
  set `eligible x` of integers in `[2,x]` all of whose prime factors `p` satisfy `p² ≤ x`.  Writing
  `E(x)` for its size, `S` has at most `E(x)` classes (`numClasses_le`, `k_le_card_eligible`) and
  `F(x) ≤ (x + 1)^{E(x)}` (`F_le_pow`).
* Counting the eligible moduli (here every sum over `p` runs over primes).
  `E(x) + ∑_{√x < p ≤ x} ⌊x/p⌋ ≤ x` (`card_eligible_add_sum_le`).
  The lower Mertens tail `∑_{Z < p ≤ x} 1/p ≥ log log (x+1) - log log (Z+1) - (log 4 + 3)/log Z`
  for `2 ≤ Z ≤ x` (`tail_bound_lower`) follows by partial summation from the estimates `Sm_ge` and
  `Sm_le` of `Erdos1188CoveringSystems.Mertens`.  With Mathlib's Chebyshev bound for the rounding
  loss, `E(x) ≤ (1 - log 2) x + 24 x / log x` for `x ≥ 2` (`card_eligible_le`).
* Upper bounds.  For `x ≥ 2`, `k(x) ≤ (1 - log 2) x + 24 x / log x` (`k_le_explicit`) and
  `log F(x) ≤ (1 - log 2) x log x + 25 x` (`log_F_le_explicit`).  These give `martinsUpper`.
* Section 7 of the written proof.  For every real `ε` and every `δ > 0`, for all large `x`, at most
  a proportion `exp((-ε + δ) x log x)` of the `F(x)` systems omit at least `ε x` eligible moduli
  (`proportion_omitting_le`).  The number `H(x)` of different sets of moduli of these systems is at
  most `2^{E(x)}` (`H_le_two_pow`), so for every `δ > 0`, `log₂ H(x) ≤ (1 - log 2 + δ) x` for all
  large `x` (`logb_H_le`).  This is only the upper half of the formula
  `log₂ H(x) = (1 - log 2 + o(1)) x` of the written proof; the lower half, which prescribes subsets
  of a large set of moduli, is not proved here.
-/

namespace Erdos1188MartinsUpperBound

open Finset Filter Topology Erdos1188CoveringSystems

/-! ### Martins's smoothness argument -/

/-- The set of moduli of the classes of `S`. -/
def usedModuli {x : ℕ} (S : Sys x) : Finset ℕ :=
  (univ.filter fun m => (S m).isSome).map (Function.Embedding.subtype _)

theorem mem_usedModuli {x : ℕ} {S : Sys x} {n : ℕ} :
    n ∈ usedModuli S ↔ ∃ (m : Modulus x) (a : ZMod m), S m = some a ∧ (m : ℕ) = n := by
  simp only [usedModuli, Finset.mem_map, mem_filter, mem_univ, true_and, Option.isSome_iff_exists,
    Function.Embedding.subtype_apply]
  constructor
  · rintro ⟨m, ⟨a, ha⟩, rfl⟩; exact ⟨m, a, ha, rfl⟩
  · rintro ⟨m, a, ha, rfl⟩; exact ⟨m, ⟨a, ha⟩, rfl⟩

theorem card_usedModuli {x : ℕ} (S : Sys x) : (usedModuli S).card = numClasses S :=
  card_map _

theorem usedModuli_subset_Icc {x : ℕ} (S : Sys x) : usedModuli S ⊆ Icc 2 x := by
  intro n hn
  obtain ⟨m, a, -, rfl⟩ := mem_usedModuli.1 hn
  exact m.2

/-- **Martins's counting fact.**  Let `S` be a covering system and let `a₀ (mod m₀)` be a residue
class with a private integer in `S` (`HasPrivate`: an integer of the class that lies in no class of
`S` with a modulus other than `m₀`).  If `p` is a prime factor of `m₀`, then at least `p` of the
moduli of `S` are multiples of `p`. -/
theorem prime_le_card_multiples_of_hasPrivate {x : ℕ} {S : Sys x} (hcov : IsCovering S)
    {m₀ : Modulus x} {a₀ : ZMod m₀} (hpriv : HasPrivate S m₀ a₀) {p : ℕ} (hp : p.Prime)
    (hpm : p ∣ (m₀ : ℕ)) : p ≤ ((usedModuli S).filter (p ∣ ·)).card := by
  classical
  obtain ⟨z, -, hz⟩ := hpriv
  -- the `p`-free part of `x!`
  set L : ℕ := ordCompl[p] (Nat.factorial x) with hL
  have hLp : p.Coprime L := Nat.coprime_ordCompl hp (Nat.factorial_ne_zero x)
  -- the class `a j (mod m j)` of `S` contains `z + L j`
  choose m a hma hza using fun j : ℕ => hcov (z + (L : ℤ) * j)
  -- `p ∣ m j`: otherwise `m j ∣ L`, so the class also contains `z`, and `m j = m₀` since `z` is
  -- private
  have hdvd : ∀ j, p ∣ (m j : ℕ) := by
    intro j
    by_contra hnd
    have hmem := Finset.mem_Icc.1 (m j).2
    have hmL : (m j : ℕ) ∣ L :=
      Nat.dvd_ordCompl_of_dvd_not_dvd (Nat.dvd_factorial (by omega) hmem.2) hnd
    have h0 : ((L : ℤ) : ZMod (m j)) = 0 := by
      rw [Int.cast_natCast]; exact (ZMod.natCast_eq_zero_iff _ _).2 hmL
    have hzj : (z : ZMod (m j)) = a j := by
      rw [← hza j, Int.cast_add, Int.cast_mul, h0, zero_mul, add_zero]
    exact hnd (hz (m j) (a j) (hma j) hzj ▸ hpm)
  -- distinct `j < p` give distinct moduli: two integers `z + L i`, `z + L j` in the same class
  -- agree modulo `p`, and `L` is a unit modulo `p`
  have hinj : Set.InjOn (fun j => (m j : ℕ)) (range p : Set ℕ) := by
    intro i hi j hj hij
    rw [coe_range, Set.mem_Iio] at hi hj
    have hmij : m i = m j := Subtype.ext hij
    have hcong : z + (L : ℤ) * i ≡ z + (L : ℤ) * j [ZMOD (m j : ℕ)] := by
      have h1 := hza i
      have h3 := hma i
      revert h1 h3
      generalize a i = ai
      generalize m i = mi at *
      subst hmij
      intro h1 h3
      rw [← ZMod.intCast_eq_intCast_iff, h1, hza j,
        Option.some_injective _ (h3.symm.trans (hma j))]
    have hp1 : (L : ℤ) * i ≡ (L : ℤ) * j [ZMOD p] :=
      Int.ModEq.add_left_cancel' z (hcong.of_dvd (Int.natCast_dvd_natCast.2 (hdvd j)))
    have hp2 : L * i ≡ L * j [MOD p] := by
      rw [← Int.natCast_modEq_iff]; push_cast; exact hp1
    exact (Nat.ModEq.cancel_left_of_coprime hLp hp2).eq_of_lt_of_lt hi hj
  calc p = (range p).card := (card_range p).symm
    _ ≤ ((usedModuli S).filter (p ∣ ·)).card :=
        card_le_card_of_injOn _ (fun j _ => by
          simp only [coe_filter, Set.mem_ofPred_eq]
          exact ⟨mem_usedModuli.2 ⟨m j, a j, hma j, rfl⟩, hdvd j⟩) hinj

/-- In a minimal covering system, a prime `p` dividing one of the moduli divides at least `p` of
them. -/
theorem prime_le_card_multiples {x : ℕ} {S : Sys x} (hcov : IsCovering S) (hmin : IsMinimal S)
    {p n : ℕ} (hp : p.Prime) (hn : n ∈ usedModuli S) (hpn : p ∣ n) :
    p ≤ ((usedModuli S).filter (p ∣ ·)).card := by
  obtain ⟨m, a, hma, rfl⟩ := mem_usedModuli.1 hn
  exact prime_le_card_multiples_of_hasPrivate hcov (hmin m a hma) hp hpn

/-- In a minimal covering system with distinct moduli in `[2,x]`, every prime factor `p` of a
modulus satisfies `p² ≤ x`. -/
theorem prime_sq_le {x : ℕ} {S : Sys x} (hcov : IsCovering S) (hmin : IsMinimal S)
    {p n : ℕ} (hp : p.Prime) (hn : n ∈ usedModuli S) (hpn : p ∣ n) : p ^ 2 ≤ x := by
  have h1 := prime_le_card_multiples hcov hmin hp hn hpn
  have h2 : ((usedModuli S).filter (p ∣ ·)).card ≤ x / p := by
    refine le_trans (card_le_card (filter_subset_filter _ ?_)) (card_multiples_le x p)
    exact (usedModuli_subset_Icc S).trans (Icc_subset_Icc_left (by norm_num))
  rw [sq]
  exact (Nat.le_div_iff_mul_le hp.pos).1 (h1.trans h2)

/-! ### Eligible moduli -/

/-- The eligible moduli: the integers in `[2,x]` all of whose prime factors `p` satisfy
`p² ≤ x`. -/
def eligible (x : ℕ) : Finset ℕ :=
  (Icc 2 x).filter fun n => ∀ p ∈ n.primeFactors, p ^ 2 ≤ x

theorem mem_eligible {x n : ℕ} :
    n ∈ eligible x ↔ (2 ≤ n ∧ n ≤ x) ∧ ∀ p, p.Prime → p ∣ n → p ^ 2 ≤ x := by
  rw [eligible, mem_filter, mem_Icc]
  refine and_congr_right fun hn => ⟨fun h p hp hpn => ?_, fun h p hp => ?_⟩
  · exact h p (Nat.mem_primeFactors.2 ⟨hp, hpn, by omega⟩)
  · exact h p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)

/-- The moduli of a minimal covering system are eligible. -/
theorem usedModuli_subset_eligible {x : ℕ} {S : Sys x} (hcov : IsCovering S)
    (hmin : IsMinimal S) : usedModuli S ⊆ eligible x := fun _ hn =>
  mem_eligible.2 ⟨mem_Icc.1 (usedModuli_subset_Icc S hn),
    fun _ hp hpn => prime_sq_le hcov hmin hp hn hpn⟩

/-- A minimal covering system with distinct moduli in `[2,x]` has at most `E(x)` classes. -/
theorem numClasses_le {x : ℕ} {S : Sys x} (hcov : IsCovering S) (hmin : IsMinimal S) :
    numClasses S ≤ (eligible x).card := by
  rw [← card_usedModuli]
  exact card_le_card (usedModuli_subset_eligible hcov hmin)

/-- `k(x) ≤ E(x)`. -/
theorem k_le_card_eligible (x : ℕ) : k x ≤ (eligible x).card := by
  classical
  unfold k
  refine Finset.sup_le fun S hS => ?_
  exact numClasses_le (mem_filter.1 hS).2.1 (mem_filter.1 hS).2.2

/-- `F(x) ≤ ∏ (n + 1)` over the eligible moduli `n`: each eligible modulus is unused or has one
of `n` residues, and no other modulus occurs. -/
theorem F_le_prod (x : ℕ) : F x ≤ ∏ n ∈ eligible x, (n + 1) := by
  classical
  have hsub : ∀ n ∈ eligible x, n ∈ Icc 2 x := fun n hn => (mem_filter.1 hn).1
  let toMod : eligible x → Modulus x := fun n => ⟨n, hsub n n.2⟩
  let φ : {S : Sys x // IsCovering S ∧ IsMinimal S} → ((n : eligible x) → Option (ZMod (toMod n))) :=
    fun S n => S.1 (toMod n)
  have hφ : Function.Injective φ := by
    rintro ⟨S, hS⟩ ⟨S', hS'⟩ h
    refine Subtype.ext (funext fun m => ?_)
    by_cases hm : (m : ℕ) ∈ eligible x
    · exact congrFun h ⟨m, hm⟩
    · have key : ∀ T : Sys x, IsCovering T ∧ IsMinimal T → T m = none := by
        intro T hT
        by_contra hne
        obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 hne
        exact hm (usedModuli_subset_eligible hT.1 hT.2 (mem_usedModuli.2 ⟨m, a, ha, rfl⟩))
      exact (key S hS).trans (key S' hS').symm
  calc F x ≤ Nat.card ((n : eligible x) → Option (ZMod (toMod n))) :=
        Nat.card_le_card_of_injective φ hφ
    _ = ∏ n : eligible x, ((n : ℕ) + 1) := by
        rw [Nat.card_eq_fintype_card, Fintype.card_pi]
        exact prod_congr rfl fun n _ => by rw [Fintype.card_option, ZMod.card]
    _ = ∏ n ∈ eligible x, (n + 1) := prod_coe_sort (eligible x) (fun n => n + 1)

/-- `F(x) ≤ (x + 1)^{E(x)}`. -/
theorem F_le_pow (x : ℕ) : F x ≤ (x + 1) ^ (eligible x).card :=
  (F_le_prod x).trans (prod_le_pow_card _ _ _ fun n hn => by
    have := (mem_eligible.1 hn).1.2; omega)

/-- An integer up to `x` has at most one prime factor exceeding `√x`, so
`E(x) + ∑_{√x < p ≤ x} ⌊x/p⌋ ≤ x`, the sum running over the primes `p` in `(√x, x]`. -/
theorem card_eligible_add_sum_le (x : ℕ) :
    (eligible x).card + ∑ p ∈ (Ioc (Nat.sqrt x) x).filter Nat.Prime, x / p ≤ x := by
  classical
  set P := (Ioc (Nat.sqrt x) x).filter Nat.Prime with hP
  let M : ℕ → Finset ℕ := fun p => (Ioc 0 x).filter (p ∣ ·)
  have hPx : ∀ p ∈ P, p.Prime ∧ x < p * p := fun p hp => by
    obtain ⟨h1, h2⟩ := mem_filter.1 hp
    exact ⟨h2, Nat.sqrt_lt.1 (mem_Ioc.1 h1).1⟩
  have hdisj : (P : Set ℕ).PairwiseDisjoint M := by
    intro p hp q hq hne
    obtain ⟨hpp, hpx⟩ := hPx p hp
    obtain ⟨hqp, hqx⟩ := hPx q hq
    refine disjoint_left.2 fun n hn hn' => ?_
    obtain ⟨h1, h2⟩ := mem_filter.1 hn
    obtain ⟨-, h3⟩ := mem_filter.1 hn'
    have h4 := Nat.le_of_dvd (mem_Ioc.1 h1).1
      (((Nat.coprime_primes hpp hqp).2 hne).mul_dvd_of_dvd_of_dvd h2 h3)
    have h5 := (mem_Ioc.1 h1).2
    rcases le_total p q with h | h
    · have := Nat.mul_le_mul_left p h; omega
    · have := Nat.mul_le_mul_right q h; omega
  have hsum : ∑ p ∈ P, x / p = (P.biUnion M).card := by
    rw [card_biUnion hdisj]
    exact sum_congr rfl fun p _ => (Nat.Ioc_filter_dvd_card_eq_div x p).symm
  have hd : Disjoint (eligible x) (P.biUnion M) := by
    refine disjoint_left.2 fun n hn hn' => ?_
    obtain ⟨p, hp, hn'⟩ := mem_biUnion.1 hn'
    have h1 := (mem_eligible.1 hn).2 p (hPx p hp).1 (mem_filter.1 hn').2
    have h2 := (hPx p hp).2
    rw [sq] at h1
    omega
  rw [hsum, ← card_union_of_disjoint hd]
  calc (eligible x ∪ P.biUnion M).card ≤ (Ioc 0 x).card := by
        refine card_le_card (union_subset (fun n hn => ?_) (biUnion_subset.2 fun p _ => ?_))
        · have := (mem_eligible.1 hn).1
          exact mem_Ioc.2 ⟨by omega, this.2⟩
        · exact filter_subset _ _
    _ = x := by simp

/-! ### The lower Mertens tail -/

/-- Discrete partial summation, from below, for the sum of `1/p` over the primes `p` in `(Z, x]`. -/
theorem tail_partial_lower (Z : ℕ) (hZ : 2 ≤ Z) :
    ∀ x, Z ≤ x →
      Sm x / Real.log x - Sm Z / Real.log Z + Real.log (Real.log ((x : ℝ) + 1)) -
          Real.log (Real.log ((Z : ℝ) + 1)) - 3 * (1 / Real.log Z - 1 / Real.log x) ≤
        ∑ p ∈ (Ioc Z x).filter Nat.Prime, (1 : ℝ) / p := by
  intro x hx
  induction x, hx using Nat.le_induction with
  | base => simp
  | succ x hx ih =>
    rw [sum_filter, sum_Ioc_succ_top hx, ← sum_filter]
    have hx2 : (2 : ℝ) ≤ x := by exact_mod_cast hZ.trans hx
    push_cast
    set L0 := Real.log (x : ℝ) with hL0
    set L1 := Real.log ((x : ℝ) + 1) with hL1
    set L2 := Real.log ((x : ℝ) + 1 + 1) with hL2
    have hL0p : 0 < L0 := Real.log_pos (by linarith)
    have hL01 : L0 ≤ L1 := Real.log_le_log (by linarith) (by linarith)
    have hL1p : 0 < L1 := lt_of_lt_of_le hL0p hL01
    have hL2p : 0 < L2 := Real.log_pos (by linarith)
    -- concavity of the logarithm
    have hconc : L2 + L0 ≤ 2 * L1 := by
      rw [hL0, hL1, hL2, ← Real.log_mul (by positivity) (by positivity), two_mul,
        ← Real.log_mul (by positivity) (by positivity)]
      exact Real.log_le_log (by positivity) (by nlinarith)
    have hSm : Sm (x + 1) = Sm x + aP (x + 1) := by
      unfold Sm; rw [sum_range_succ]
    have hterm : (if (x + 1).Prime then (1 : ℝ) / ((x : ℝ) + 1) else 0) = aP (x + 1) / L1 := by
      unfold aP
      split_ifs
      · push_cast
        rw [← hL1, div_right_comm, div_self hL1p.ne']
      · simp
    rw [hterm, hSm, add_div]
    have hS := Sm_ge x (by omega)
    have hd : 0 ≤ 1 / L0 - 1 / L1 := by
      rw [sub_nonneg]; exact one_div_le_one_div_of_le hL0p hL01
    have hll : Real.log L2 - Real.log L1 ≤ 1 - L0 / L1 := by
      have h1 := Real.log_le_sub_one_of_pos (show 0 < L2 / L1 by positivity)
      rw [Real.log_div hL2p.ne' hL1p.ne'] at h1
      have h2 : L2 / L1 + L0 / L1 ≤ 2 := by
        rw [← add_div, div_le_iff₀ hL1p]; exact hconc
      linarith
    have hkey : L0 * (1 / L0 - 1 / L1) ≤ (Sm x + 3) * (1 / L0 - 1 / L1) :=
      mul_le_mul_of_nonneg_right (by linarith) hd
    have e1 : L0 * (1 / L0 - 1 / L1) = 1 - L0 / L1 := by field_simp
    have e2 : (Sm x + 3) * (1 / L0 - 1 / L1) = Sm x / L0 - Sm x / L1 + 3 * (1 / L0 - 1 / L1) := by
      ring
    linarith

/-- **Lower Mertens tail**, uniform in `2 ≤ Z ≤ x`: the sum of `1/p` over the primes `p` in `(Z, x]`
is at least `log log (x+1) - log log (Z+1) - (log 4 + 3) / log Z`. -/
theorem tail_bound_lower (Z x : ℕ) (hZ : 2 ≤ Z) (hZx : Z ≤ x) :
    Real.log (Real.log ((x : ℝ) + 1)) - Real.log (Real.log ((Z : ℝ) + 1)) -
        (Real.log 4 + 3) / Real.log Z ≤
      ∑ p ∈ (Ioc Z x).filter Nat.Prime, (1 : ℝ) / p := by
  have h := tail_partial_lower Z hZ x hZx
  have hZr : (2 : ℝ) ≤ Z := by exact_mod_cast hZ
  have hxr : (2 : ℝ) ≤ x := by exact_mod_cast hZ.trans hZx
  have hLZ : 0 < Real.log Z := Real.log_pos (by linarith)
  have hLx : 0 < Real.log x := Real.log_pos (by linarith)
  have h1 : 1 - 3 / Real.log x ≤ Sm x / Real.log x := by
    rw [le_div_iff₀ hLx, sub_mul, one_mul, div_mul_cancel₀ _ hLx.ne']
    have := Sm_ge x (by omega); linarith
  have h2 : Sm Z / Real.log Z ≤ 1 + Real.log 4 / Real.log Z := by
    rw [div_le_iff₀ hLZ, add_mul, one_mul, div_mul_cancel₀ _ hLZ.ne']
    have := Sm_le Z (by omega); linarith
  have e1 : 3 * (1 / Real.log Z - 1 / Real.log x) = 3 / Real.log Z - 3 / Real.log x := by ring
  have e2 : (Real.log 4 + 3) / Real.log Z = Real.log 4 / Real.log Z + 3 / Real.log Z :=
    add_div _ _ _
  linarith

/-- For `x ≥ 4`, the sum of `1/p` over the primes `p` in `(√x, x]` is at least
`log 2 - (9 log 2 + 12) / log x`. -/
theorem sum_inv_prime_sqrt_ge (x : ℕ) (hx : 4 ≤ x) :
    Real.log 2 - (9 * Real.log 2 + 12) / Real.log x ≤
      ∑ p ∈ (Ioc (Nat.sqrt x) x).filter Nat.Prime, (1 : ℝ) / p := by
  set s := Nat.sqrt x with hs
  have hs2 : 2 ≤ s := Nat.le_sqrt.2 (by omega)
  have hs1 : s * s ≤ x := Nat.sqrt_le x
  have hs3 : x < (s + 1) * (s + 1) := Nat.lt_succ_sqrt x
  have hxr : (4 : ℝ) ≤ x := by exact_mod_cast hx
  have hsr : (2 : ℝ) ≤ s := by exact_mod_cast hs2
  have hs1r : (s : ℝ) * s ≤ x := by exact_mod_cast hs1
  have hs3r : (x : ℝ) < (s + 1) * (s + 1) := by exact_mod_cast hs3
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hLx : 0 < Real.log x := Real.log_pos (by linarith)
  have hLs : 0 < Real.log s := Real.log_pos (by linarith)
  have hLs1 : 0 < Real.log ((s : ℝ) + 1) := Real.log_pos (by linarith)
  have hLx1 : Real.log x ≤ Real.log ((x : ℝ) + 1) := Real.log_le_log (by linarith) (by linarith)
  have hLx1p : 0 < Real.log ((x : ℝ) + 1) := lt_of_lt_of_le hLx hLx1
  have htail := tail_bound_lower s x hs2 (Nat.sqrt_le_self x)
  -- the main term
  have h1 : 2 * Real.log ((s : ℝ) + 1) ≤ Real.log 2 + Real.log ((x : ℝ) + 1) := by
    rw [two_mul, ← Real.log_mul (by positivity) (by positivity),
      ← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by positivity) (by nlinarith [sq_nonneg ((s : ℝ) - 1)])
  have h2 : Real.log 2 - Real.log 2 / Real.log x ≤
      Real.log (Real.log ((x : ℝ) + 1)) - Real.log (Real.log ((s : ℝ) + 1)) := by
    have h3 := Real.one_sub_inv_le_log_of_pos
      (show 0 < Real.log ((x : ℝ) + 1) / (2 * Real.log ((s : ℝ) + 1)) by positivity)
    rw [Real.log_div hLx1p.ne' (by positivity), Real.log_mul (by norm_num) hLs1.ne', inv_div] at h3
    have h4 : 2 * Real.log ((s : ℝ) + 1) / Real.log ((x : ℝ) + 1) ≤
        1 + Real.log 2 / Real.log ((x : ℝ) + 1) := by
      rw [div_le_iff₀ hLx1p, add_mul, div_mul_cancel₀ _ hLx1p.ne']
      linarith
    have h5 : Real.log 2 / Real.log ((x : ℝ) + 1) ≤ Real.log 2 / Real.log x :=
      div_le_div_of_nonneg_left hl2.le hLx hLx1
    linarith
  -- the error term
  have h6 : Real.log x ≤ 4 * Real.log s := by
    have h7 : (x : ℝ) ≤ (s : ℝ) ^ 4 := by
      have h8 : (s : ℝ) + 1 ≤ s ^ 2 := by nlinarith
      calc (x : ℝ) ≤ (s + 1) * (s + 1) := hs3r.le
        _ ≤ s ^ 2 * s ^ 2 := mul_le_mul h8 h8 (by positivity) (by positivity)
        _ = s ^ 4 := by ring
    have h9 := Real.log_le_log (by linarith) h7
    rw [Real.log_pow] at h9
    exact_mod_cast h9
  have h10 : (Real.log 4 + 3) / Real.log s ≤ (8 * Real.log 2 + 12) / Real.log x := by
    rw [hl4, div_le_div_iff₀ hLs hLx]
    nlinarith
  have h11 : (9 * Real.log 2 + 12) / Real.log x =
      Real.log 2 / Real.log x + (8 * Real.log 2 + 12) / Real.log x := by
    rw [← add_div]; ring
  linarith

/-- Chebyshev's bound in the form `π(x) ≤ (4 log 2 + 2) x / log x` for `x ≥ 2`. -/
theorem primeCounting_le (x : ℕ) (hx : 2 ≤ x) :
    (x.primeCounting : ℝ) ≤ (4 * Real.log 2 + 2) * x / Real.log x := by
  have hxr : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have hLx : 0 < Real.log x := Real.log_pos (by linarith)
  have h := Chebyshev.pi_le_log4_mul_div (x := (x : ℝ)) (by linarith)
  rw [Nat.floor_natCast] at h
  have hs : Real.log √(x : ℝ) = Real.log x / 2 := Real.log_sqrt (by linarith)
  have hl4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hsq : √(x : ℝ) * √(x : ℝ) = x := Real.mul_self_sqrt (by linarith)
  have hsp : 0 < √(x : ℝ) := Real.sqrt_pos.2 (by linarith)
  have h1 : √(x : ℝ) ≤ 2 * x / Real.log x := by
    rw [le_div_iff₀ hLx]
    have h2 := Real.log_le_sub_one_of_pos hsp
    rw [hs] at h2
    nlinarith
  have h3 : Real.log 4 * x / Real.log √(x : ℝ) = 4 * Real.log 2 * x / Real.log x := by
    rw [hs, hl4]; field_simp; ring
  rw [h3] at h
  calc (x.primeCounting : ℝ) ≤ 4 * Real.log 2 * x / Real.log x + 2 * x / Real.log x := by linarith
    _ = (4 * Real.log 2 + 2) * x / Real.log x := by ring

/-- **The number of eligible moduli.**  `E(x) ≤ (1 - log 2) x + 24 x / log x` for `x ≥ 2`. -/
theorem card_eligible_le (x : ℕ) (hx : 2 ≤ x) :
    ((eligible x).card : ℝ) ≤ (1 - Real.log 2) * x + 24 * x / Real.log x := by
  have hxr : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have hLx : 0 < Real.log x := Real.log_pos (by linarith)
  have hl2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hcount := card_eligible_add_sum_le x
  rcases Nat.lt_or_ge x 4 with hx4 | hx4
  · have h1 : ((eligible x).card : ℝ) ≤ x := by exact_mod_cast (by omega : (eligible x).card ≤ x)
    have h2 : Real.log x ≤ 24 := by
      have h3 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < x by linarith)
      have h4 : (x : ℝ) < 4 := by exact_mod_cast hx4
      linarith
    have h5 : (x : ℝ) ≤ 24 * x / Real.log x := by
      rw [le_div_iff₀ hLx]; nlinarith
    have h6 : 0 ≤ (1 - Real.log 2) * x := mul_nonneg (by linarith) (by linarith)
    linarith
  · set P := (Ioc (Nat.sqrt x) x).filter Nat.Prime with hP
    have h1 : ∑ p ∈ P, ((x : ℝ) / p - 1) ≤ ((∑ p ∈ P, x / p : ℕ) : ℝ) := by
      rw [Nat.cast_sum]
      exact sum_le_sum fun p hp => real_div_sub_one_le (mem_filter.1 hp).2.pos x
    have h2 : ∑ p ∈ P, ((x : ℝ) / p - 1) = x * ∑ p ∈ P, (1 : ℝ) / p - P.card := by
      rw [sum_sub_distrib, mul_sum, sum_const, nsmul_eq_mul, mul_one]
      congr 1
      exact sum_congr rfl fun p _ => by ring
    have h3 : (P.card : ℝ) ≤ x.primeCounting := by
      rw [← Nat.primesLE_card_eq_primeCounting]
      exact_mod_cast card_le_card fun p hp => by
        obtain ⟨h4, h5⟩ := mem_filter.1 hp
        exact Nat.mem_primesLE.2 ⟨(mem_Ioc.1 h4).2, h5⟩
    have h4 := primeCounting_le x hx
    have h5 := mul_le_mul_of_nonneg_left (sum_inv_prime_sqrt_ge x hx4) (Nat.cast_nonneg (α := ℝ) x)
    have h6 : ((eligible x).card : ℝ) + ((∑ p ∈ P, x / p : ℕ) : ℝ) ≤ x := by exact_mod_cast hcount
    have h7 : (x : ℝ) * ((9 * Real.log 2 + 12) / Real.log x) + (4 * Real.log 2 + 2) * x / Real.log x
        ≤ 24 * x / Real.log x := by
      rw [← mul_div_assoc, ← add_div]
      gcongr
      nlinarith
    rw [mul_sub] at h5
    linarith

/-! ### The upper bounds and the two limits -/

/-- `log (x + 1) ≤ log x + 1/x` for `x ≥ 1`. -/
theorem log_succ_le (x : ℕ) (hx : 1 ≤ x) : Real.log ((x : ℝ) + 1) ≤ Real.log x + 1 / x := by
  have hxr : (0 : ℝ) < x := by exact_mod_cast hx
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (x + 1) / x by positivity)
  rw [Real.log_div (by positivity) hxr.ne', add_div, div_self hxr.ne'] at h
  linarith

/-- **Upper bound for `k(x)`**: `k(x) ≤ (1 - log 2) x + 24 x / log x` for `x ≥ 2`. -/
theorem k_le_explicit (x : ℕ) (hx : 2 ≤ x) :
    (k x : ℝ) ≤ (1 - Real.log 2) * x + 24 * x / Real.log x :=
  le_trans (by exact_mod_cast k_le_card_eligible x) (card_eligible_le x hx)

/-- **Upper bound for `log F(x)`**: `log F(x) ≤ (1 - log 2) x log x + 25 x` for `x ≥ 2`. -/
theorem log_F_le_explicit (x : ℕ) (hx : 2 ≤ x) :
    Real.log (F x) ≤ (1 - Real.log 2) * (x * Real.log x) + 25 * x := by
  have hxr : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hLx : 0 < Real.log x := Real.log_pos (by linarith)
  have hl2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hEx : ((eligible x).card : ℝ) ≤ x := by
    exact_mod_cast (Nat.le_add_right _ _).trans (card_eligible_add_sum_le x)
  have hE := card_eligible_le x hx
  rcases Nat.eq_zero_or_pos (F x) with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero]
    have : 0 ≤ (1 - Real.log 2) * (x * Real.log x) :=
      mul_nonneg (by linarith) (by positivity)
    positivity
  have h1 : Real.log (F x) ≤ (eligible x).card * Real.log ((x : ℝ) + 1) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast F_le_pow x)
  have h2 : ((eligible x).card : ℝ) * Real.log ((x : ℝ) + 1) ≤
      (eligible x).card * (Real.log x + 1 / x) :=
    mul_le_mul_of_nonneg_left (log_succ_le x (by omega)) (Nat.cast_nonneg _)
  have h3 : ((eligible x).card : ℝ) * (1 / x) ≤ 1 := by
    rw [mul_one_div, div_le_one hx0]; exact hEx
  have h4 : ((eligible x).card : ℝ) * Real.log x ≤
      ((1 - Real.log 2) * x + 24 * x / Real.log x) * Real.log x :=
    mul_le_mul_of_nonneg_right hE hLx.le
  have h5 : ((1 - Real.log 2) * x + 24 * x / Real.log x) * Real.log x =
      (1 - Real.log 2) * (x * Real.log x) + 24 * x := by
    field_simp
  linarith

/-- **Martins's upper bounds** (`MartinsUpper`): for every `ε > 0`, eventually
`k(x) ≤ (1 - log 2 + ε) x` and `log F(x) ≤ (1 - log 2 + ε) x log x`. -/
theorem martinsUpper : Erdos1188CoveringSystems.MartinsUpper := by
  intro ε hε
  have hlog : Tendsto (fun x : ℕ => Real.log x) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2, hlog.eventually_ge_atTop (25 / ε)] with x hx hxε
  have hxr : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have hLx : 0 < Real.log x := Real.log_pos (by linarith)
  have h1 : 25 ≤ ε * Real.log x := by
    rw [div_le_iff₀ hε] at hxε; linarith
  constructor
  · have h2 : 24 * x / Real.log x ≤ ε * x := by
      rw [div_le_iff₀ hLx]; nlinarith
    have := k_le_explicit x hx
    linarith
  · have h2 : 25 * (x : ℝ) ≤ ε * (x * Real.log x) := by nlinarith
    have := log_F_le_explicit x hx
    linarith

/-- **The two limits (Martins's Question 6.7), with no hypothesis.**
`log F(x) / (x log x) → 1 - log 2` and `k(x) / x → 1 - log 2`. -/
theorem limits :
    Tendsto (fun x : ℕ => Real.log (F x) / (x * Real.log x)) atTop (𝓝 (1 - Real.log 2)) ∧
      Tendsto (fun x : ℕ => (k x : ℝ) / x) atTop (𝓝 (1 - Real.log 2)) :=
  main_theorem martinsUpper

/-- **The first limit.**  `log F(x) / (x log x) → 1 - log 2`, with no hypothesis. -/
theorem tendsto_log_F :
    Tendsto (fun x : ℕ => Real.log (F x) / (x * Real.log x)) atTop (𝓝 (1 - Real.log 2)) :=
  limits.1

/-- **The second limit.**  `k(x) / x → 1 - log 2`, with no hypothesis. -/
theorem tendsto_k : Tendsto (fun x : ℕ => (k x : ℝ) / x) atTop (𝓝 (1 - Real.log 2)) :=
  limits.2

/-! ### Typical systems (Section 7) -/

/-- `S` is a minimal covering system that omits at least `t` of the eligible moduli. -/
def Omits (x : ℕ) (t : ℝ) (S : Sys x) : Prop :=
  IsCovering S ∧ IsMinimal S ∧ t ≤ ((eligible x \ usedModuli S).card : ℝ)

/-- The number of minimal covering systems with distinct moduli in `[2,x]` that omit at least `t`
of the eligible moduli. -/
noncomputable def numOmitting (x : ℕ) (t : ℝ) : ℕ := Nat.card {S : Sys x // Omits x t S}

theorem numOmitting_le_F (x : ℕ) (t : ℝ) : numOmitting x t ≤ F x := by
  refine Nat.card_le_card_of_injective (fun S => ⟨S.1, S.2.1, S.2.2.1⟩) fun S S' h => ?_
  have h' := congrArg Subtype.val h
  exact Subtype.ext h'

/-- The weight of the entry `o` of a system at the modulus `m`: `1` if `m` is unused
(`o = none`), `1/x` if `m` is used and eligible, and `0` if `m` is used and not eligible. -/
noncomputable def wt (x : ℕ) (m : Modulus x) (o : Option (ZMod m)) : ℝ :=
  o.elim 1 fun _ => if (m : ℕ) ∈ eligible x then (x : ℝ)⁻¹ else 0

theorem wt_nonneg (x : ℕ) (m : Modulus x) (o : Option (ZMod m)) : 0 ≤ wt x m o := by
  rcases o with _ | a
  · simp [wt]
  · simp only [wt, Option.elim]
    split_ifs
    · positivity
    · exact le_rfl

/-- The total weight of all systems: `∑_S ∏_m wt(S m) ≤ 2^{E(x)}`. -/
theorem sum_prod_wt_le (x : ℕ) :
    ∑ S : Sys x, ∏ m, wt x m (S m) ≤ (2 : ℝ) ^ (eligible x).card := by
  classical
  rw [← Fintype.prod_sum]
  have hterm : ∀ m : Modulus x, ∑ o : Option (ZMod m), wt x m o ≤
      if (m : ℕ) ∈ eligible x then 2 else 1 := by
    intro m
    rw [Fintype.sum_option]
    simp only [wt, Option.elim, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
    split_ifs with hm
    · have h1 : (m : ℝ) ≤ x := by exact_mod_cast (mem_Icc.1 m.2).2
      have h2 : (0 : ℝ) < x := by have := (mem_Icc.1 m.2); exact_mod_cast (by omega : 0 < x)
      have : (m : ℝ) * (x : ℝ)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one h2]; exact h1
      linarith
    · simp
  calc ∏ m : Modulus x, ∑ o : Option (ZMod m), wt x m o
      ≤ ∏ m : Modulus x, (if (m : ℕ) ∈ eligible x then (2 : ℝ) else 1) :=
        Finset.prod_le_prod (fun m _ => sum_nonneg fun o _ => wt_nonneg x m o) fun m _ => hterm m
    _ = ∏ n ∈ Icc 2 x, (if n ∈ eligible x then (2 : ℝ) else 1) :=
        prod_coe_sort (Icc 2 x) (fun n => if n ∈ eligible x then (2 : ℝ) else 1)
    _ = (2 : ℝ) ^ (eligible x).card := by
        rw [prod_ite_mem, inter_eq_right.2 (show eligible x ⊆ Icc 2 x from filter_subset _ _),
          prod_const]

/-- The weight of a minimal covering system is `x^{-(number of classes)}`. -/
theorem prod_wt_eq {x : ℕ} {S : Sys x} (hcov : IsCovering S) (hmin : IsMinimal S) :
    ∏ m, wt x m (S m) = ((x : ℝ)⁻¹) ^ numClasses S := by
  classical
  have hterm : ∀ m : Modulus x, wt x m (S m) = if (S m).isSome then (x : ℝ)⁻¹ else 1 := by
    intro m
    rcases hSm : S m with _ | a
    · simp [wt]
    · have hel : (m : ℕ) ∈ eligible x :=
        usedModuli_subset_eligible hcov hmin (mem_usedModuli.2 ⟨m, a, hSm, rfl⟩)
      simp [wt, hel]
  rw [prod_congr rfl fun m _ => hterm m, prod_ite, prod_const_one, mul_one, prod_const, numClasses]

/-- **Counting the systems with many omissions.**  For `x ≥ 1` and every real `t`, at most
`2^{E(x)} x^{E(x) - t}` minimal covering systems omit at least `t` eligible moduli. -/
theorem numOmitting_le (x : ℕ) (hx : 1 ≤ x) (t : ℝ) :
    (numOmitting x t : ℝ) ≤
      (2 : ℝ) ^ (eligible x).card * Real.exp (((eligible x).card - t) * Real.log x) := by
  classical
  have hx0 : (0 : ℝ) < x := by exact_mod_cast hx
  have hLx : 0 ≤ Real.log x := Real.log_nonneg (by exact_mod_cast hx)
  set K := Real.exp (((eligible x).card - t) * Real.log x) with hK
  have hcard : (numOmitting x t : ℝ) = ((univ.filter (Omits x t)).card : ℝ) := by
    rw [numOmitting, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hone : ∀ S ∈ univ.filter (Omits x t), (1 : ℝ) ≤ K * ∏ m, wt x m (S m) := by
    intro S hS
    obtain ⟨hcov, hmin, ht⟩ := (mem_filter.1 hS).2
    rw [prod_wt_eq hcov hmin, inv_pow, ← div_eq_mul_inv, one_le_div (by positivity)]
    have hsub := usedModuli_subset_eligible hcov hmin
    have h1 : ((eligible x \ usedModuli S).card : ℝ) = (eligible x).card - numClasses S := by
      rw [card_sdiff_of_subset hsub, card_usedModuli, Nat.cast_sub (card_usedModuli S ▸ card_le_card hsub)]
    rw [h1] at ht
    calc (x : ℝ) ^ numClasses S = Real.exp (numClasses S * Real.log x) := by
          rw [← Real.log_pow, Real.exp_log (by positivity)]
      _ ≤ K := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) hLx)
  calc (numOmitting x t : ℝ) = ∑ S ∈ univ.filter (Omits x t), (1 : ℝ) := by
        rw [hcard, sum_const, nsmul_eq_mul, mul_one]
    _ ≤ ∑ S ∈ univ.filter (Omits x t), K * ∏ m, wt x m (S m) := sum_le_sum hone
    _ ≤ ∑ S : Sys x, K * ∏ m, wt x m (S m) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun S _ _ =>
          mul_nonneg (Real.exp_pos _).le (prod_nonneg fun m _ => wt_nonneg x m (S m))
    _ = K * ∑ S : Sys x, ∏ m, wt x m (S m) := by rw [mul_sum]
    _ ≤ K * (2 : ℝ) ^ (eligible x).card :=
        mul_le_mul_of_nonneg_left (sum_prod_wt_le x) (Real.exp_pos _).le
    _ = _ := mul_comm _ _

/-- **Typical systems (Section 7).**  For every real `ε` and every `δ > 0`, for all large `x`, the
number of minimal covering systems with distinct moduli in `[2,x]` that omit at least `ε x` of the
eligible moduli is at most `exp((-ε + δ) x log x) · F(x)`.  (For `ε ≤ 0` this is trivial.) -/
theorem numOmitting_le_exp_mul_F (ε δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ x : ℕ in atTop,
      (numOmitting x (ε * x) : ℝ) ≤ Real.exp ((-ε + δ) * (x * Real.log x)) * F x := by
  have hlog : Tendsto (fun x : ℕ => Real.log x) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2, lower_bound (δ / 2) (by positivity),
    hlog.eventually_ge_atTop (2 * (Real.log 2 + 24) / δ)] with x hx hL hxδ
  have hxr : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hLx : 0 < Real.log x := Real.log_pos (by linarith)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases Nat.eq_zero_or_pos (F x) with h0 | hpos
  · have : numOmitting x (ε * x) = 0 := by have := numOmitting_le_F x (ε * x); omega
    rw [this, h0]; simp
  have hF : Real.exp ((1 - Real.log 2 - δ / 2) * (x * Real.log x)) ≤ F x := by
    rw [← Real.exp_log (show (0 : ℝ) < F x by exact_mod_cast hpos)]
    exact Real.exp_le_exp.2 hL.2
  have hcount := numOmitting_le x (by omega) (ε * x)
  have hE := card_eligible_le x hx
  have hEx : ((eligible x).card : ℝ) ≤ x := by
    exact_mod_cast (Nat.le_add_right _ _).trans (card_eligible_add_sum_le x)
  have h1 : (2 : ℝ) ^ (eligible x).card = Real.exp ((eligible x).card * Real.log 2) := by
    rw [← Real.log_pow, Real.exp_log (by positivity)]
  rw [h1, ← Real.exp_add] at hcount
  have h2 : (Real.log 2 + 24) * 2 ≤ δ * Real.log x := by
    rw [div_le_iff₀ hδ] at hxδ; linarith
  have h3 : ((eligible x).card : ℝ) * Real.log 2 + ((eligible x).card - ε * x) * Real.log x ≤
      (-ε + δ) * (x * Real.log x) + (1 - Real.log 2 - δ / 2) * (x * Real.log x) := by
    have h4 : ((eligible x).card : ℝ) * Real.log 2 ≤ x * Real.log 2 :=
      mul_le_mul_of_nonneg_right hEx hl2.le
    have h5 : ((eligible x).card : ℝ) * Real.log x ≤
        ((1 - Real.log 2) * x + 24 * x / Real.log x) * Real.log x :=
      mul_le_mul_of_nonneg_right hE hLx.le
    have h6 : ((1 - Real.log 2) * x + 24 * x / Real.log x) * Real.log x =
        (1 - Real.log 2) * (x * Real.log x) + 24 * x := by
      field_simp
    have h7 : (Real.log 2 + 24) * x * 2 ≤ δ * Real.log x * x := by nlinarith
    nlinarith
  calc (numOmitting x (ε * x) : ℝ)
      ≤ Real.exp ((eligible x).card * Real.log 2 + ((eligible x).card - ε * x) * Real.log x) :=
        hcount
    _ ≤ Real.exp ((-ε + δ) * (x * Real.log x) + (1 - Real.log 2 - δ / 2) * (x * Real.log x)) :=
        Real.exp_le_exp.2 h3
    _ = Real.exp ((-ε + δ) * (x * Real.log x)) *
          Real.exp ((1 - Real.log 2 - δ / 2) * (x * Real.log x)) := Real.exp_add _ _
    _ ≤ Real.exp ((-ε + δ) * (x * Real.log x)) * F x :=
        mul_le_mul_of_nonneg_left hF (Real.exp_pos _).le

/-- **Typical systems, as a proportion.**  For every real `ε` and every `δ > 0`, for all large `x`,
the proportion of the `F(x)` systems that omit at least `ε x` eligible moduli is at most
`exp((-ε + δ) x log x)`. -/
theorem proportion_omitting_le (ε δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ x : ℕ in atTop,
      (numOmitting x (ε * x) : ℝ) / F x ≤ Real.exp ((-ε + δ) * (x * Real.log x)) := by
  filter_upwards [numOmitting_le_exp_mul_F ε δ hδ] with x hx
  rcases Nat.eq_zero_or_pos (F x) with h0 | hpos
  · rw [h0, Nat.cast_zero, div_zero]; exact (Real.exp_pos _).le
  · rwa [div_le_iff₀ (by exact_mod_cast hpos)]

/-! ### Sets of moduli (Section 7, upper half only) -/

/-- `H(x)`: the number of different sets of moduli of the systems counted by `F(x)`. -/
noncomputable def H (x : ℕ) : ℕ :=
  Nat.card (Set.range fun S : {S : Sys x // IsCovering S ∧ IsMinimal S} => usedModuli S.1)

/-- `H(x) ≤ 2^{E(x)}`: every set of moduli of a minimal covering system is a set of eligible
moduli. -/
theorem H_le_two_pow (x : ℕ) : H x ≤ 2 ^ (eligible x).card := by
  rw [← card_powerset, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  refine Nat.card_le_card_of_injective
    (fun T => ⟨T.1, mem_powerset.2 ?_⟩) fun T T' h => Subtype.ext ?_
  · obtain ⟨S, hS⟩ := T.2
    rw [← hS]
    exact usedModuli_subset_eligible S.2.1 S.2.2
  · have h' := congrArg Subtype.val h
    exact h'

/-- **Upper half of the formula for `H(x)`.**  For every `δ > 0`, for all large `x`,
`log₂ H(x) ≤ (1 - log 2 + δ) x`. -/
theorem logb_H_le (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ x : ℕ in atTop, Real.logb 2 (H x) ≤ (1 - Real.log 2 + δ) * x := by
  have hlog : Tendsto (fun x : ℕ => Real.log x) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2, hlog.eventually_ge_atTop (24 / δ)] with x hx hxδ
  have hxr : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have hLx : 0 < Real.log x := Real.log_pos (by linarith)
  have h1 : 24 * x / Real.log x ≤ δ * x := by
    rw [div_le_iff₀ hδ] at hxδ
    rw [div_le_iff₀ hLx]; nlinarith
  have hE := card_eligible_le x hx
  rcases Nat.eq_zero_or_pos (H x) with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.logb_zero]
    have : 0 ≤ ((eligible x).card : ℝ) := Nat.cast_nonneg _
    linarith
  have h2 : Real.logb 2 (H x) ≤ (eligible x).card := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by exact_mod_cast hpos), Real.rpow_natCast]
    exact_mod_cast H_le_two_pow x
  linarith

end Erdos1188MartinsUpperBound
end SolE1188File9


namespace E1188Bridge

open Erdos1188CoveringSystems

lemma valid_iff_sc {x : ℕ} (S : Prove2MeMinimalDistinctCovers.Sys x) :
    Prove2MeMinimalDistinctCovers.valid S ↔
      Erdos1188CoveringSystems.IsCovering S ∧ Erdos1188CoveringSystems.IsMinimal S := by
  constructor
  · intro h
    constructor
    · intro z
      rcases h.1 z with ⟨m, hm⟩
      exact ⟨m, (z : ZMod m), hm, rfl⟩
    · intro m a hm
      obtain ⟨z, hza, hpriv⟩ := h.2 m a hm
      refine ⟨z, hza, ?_⟩
      intro m' a' hm' hz'
      have hsm : S m' = some (z : ZMod m') := by rw [hm', hz']
      exact hpriv m' hsm
  · rintro ⟨hcov, hmin⟩
    constructor
    · intro z
      rcases hcov z with ⟨m, a, hm, hza⟩
      refine ⟨m, ?_⟩
      rw [hm, hza]
    · intro m a hm
      obtain ⟨z, hz, hp⟩ := hmin m a hm
      refine ⟨z, hz, ?_⟩
      intro m' hm'
      exact hp m' (z : ZMod m') hm' rfl

lemma F_eq (x : ℕ) :
    Prove2MeMinimalDistinctCovers.F x = Erdos1188CoveringSystems.F x := by
  unfold Prove2MeMinimalDistinctCovers.F Erdos1188CoveringSystems.F
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun S => valid_iff_sc S))

lemma k_eq (x : ℕ) :
    Prove2MeMinimalDistinctCovers.k x = Erdos1188CoveringSystems.k x := by
  classical
  let f : Prove2MeMinimalDistinctCovers.Sys x → ℕ := fun S =>
    (Finset.univ.filter (fun m => (S m).isSome)).card
  let U : Finset (Prove2MeMinimalDistinctCovers.Sys x) :=
    Finset.univ.filter (fun S =>
      Erdos1188CoveringSystems.IsCovering S ∧
        Erdos1188CoveringSystems.IsMinimal S)
  have hSc : Erdos1188CoveringSystems.k x = U.sup f := by
    unfold Erdos1188CoveringSystems.k Erdos1188CoveringSystems.numClasses
    rfl
  let T : Set ℕ := {n : ℕ | ∃ S : Prove2MeMinimalDistinctCovers.Sys x,
    Prove2MeMinimalDistinctCovers.valid S ∧ f S = n}
  have hT : T = f '' (U : Set (Prove2MeMinimalDistinctCovers.Sys x)) := by
    ext n
    constructor
    · rintro ⟨S, hv, rfl⟩
      exact ⟨S, by simp [U, (valid_iff_sc S).mp hv], rfl⟩
    · rintro ⟨S, hS, rfl⟩
      have hS' : S ∈ U := hS
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hS'
      exact ⟨S, (valid_iff_sc S).mpr hS', rfl⟩
  by_cases hU : U.Nonempty
  · have h1 : U.sup' hU f = sSup (f '' (U : Set (Prove2MeMinimalDistinctCovers.Sys x))) :=
      Finset.sup'_eq_csSup_image U hU f
    have h2 : U.sup' hU f = U.sup f := Finset.sup'_eq_sup hU f
    show sSup {n : ℕ | ∃ S : Prove2MeMinimalDistinctCovers.Sys x,
      Prove2MeMinimalDistinctCovers.valid S ∧
        (Finset.univ.filter fun m => (S m).isSome).card = n} = Erdos1188CoveringSystems.k x
    rw [show {n : ℕ | ∃ S : Prove2MeMinimalDistinctCovers.Sys x,
      Prove2MeMinimalDistinctCovers.valid S ∧
        (Finset.univ.filter fun m => (S m).isSome).card = n} = T from rfl]
    rw [hSc, ← h2, h1, ← hT]
  · have hUe : U = ∅ := Finset.not_nonempty_iff_eq_empty.mp hU
    have hTempty : T = ∅ := by
      rw [hT, hUe]
      simp
    show sSup {n : ℕ | ∃ S : Prove2MeMinimalDistinctCovers.Sys x,
      Prove2MeMinimalDistinctCovers.valid S ∧
        (Finset.univ.filter fun m => (S m).isSome).card = n} = Erdos1188CoveringSystems.k x
    rw [show {n : ℕ | ∃ S : Prove2MeMinimalDistinctCovers.Sys x,
      Prove2MeMinimalDistinctCovers.valid S ∧
        (Finset.univ.filter fun m => (S m).isSome).card = n} = T from rfl]
    rw [hTempty, hSc, hUe, Finset.sup_empty]
    simp

end E1188Bridge

open Filter E1188Bridge
open scoped Topology

theorem solution :
    Tendsto (fun x : ℕ => Real.log (Prove2MeMinimalDistinctCovers.F x) /
      (x * Real.log x)) atTop (𝓝 (1 - Real.log 2)) ∧
    Tendsto (fun x : ℕ => (Prove2MeMinimalDistinctCovers.k x : ℝ) / x)
      atTop (𝓝 (1 - Real.log 2)) := by
  have h := Erdos1188MartinsUpperBound.limits
  have hF : (fun x : ℕ => Real.log (Prove2MeMinimalDistinctCovers.F x) /
      (x * Real.log x)) =
      (fun x : ℕ => Real.log (Erdos1188CoveringSystems.F x) /
      (x * Real.log x)) := by
    funext x; rw [F_eq x]
  have hk : (fun x : ℕ => (Prove2MeMinimalDistinctCovers.k x : ℝ) / x) =
      (fun x : ℕ => (Erdos1188CoveringSystems.k x : ℝ) / x) := by
    funext x; rw [k_eq x]
  rw [hF, hk]
  exact h
