import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finset.Sort
import Mathlib.SetTheory.Cardinal.Finite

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
