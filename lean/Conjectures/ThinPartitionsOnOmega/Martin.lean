import Conjectures.ThinPartitionsOnOmega.EdgeColouring
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Order.PFilter
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Continuum

/-!
# Martin's axiom for σ-linked posets and the poset of finite colourings

`MartinSigmaLinked κ` is the axiom `MA_κ(σ-linked)`. It is a definition and never assumed as an
axiom of Lean. The file shows that it holds for `κ = ℵ₀` and follows from `MA_κ`, the axiom for all
posets with the countable chain condition.

The second part is the forcing argument of the written proof for an abstract system of equivalence
relations: `s F` is the relation "same `F`-class", for finite sets `F` of indices.
-/

open Set Order
open Cardinal hiding univ

namespace ThinPartitionsOnOmega

/-! ### The axiom -/

section Axiom

variable {P : Type*} [PartialOrder P]

/-- Two conditions are compatible if there is a condition below both. -/
def Compatible (p q : P) : Prop := ∃ r, r ≤ p ∧ r ≤ q

/-- A set of conditions is dense if below every condition there is one in the set. -/
def DenseBelow (D : Set P) : Prop := ∀ p, ∃ q ∈ D, q ≤ p

variable (P) in
/-- A poset is σ-linked if it is a countable union of sets whose elements are pairwise
compatible. -/
def SigmaLinked : Prop :=
  ∃ L : ℕ → Set P, (⋃ n, L n) = univ ∧ ∀ n, ∀ p ∈ L n, ∀ q ∈ L n, Compatible p q

variable (P) in
/-- The countable chain condition: every set of pairwise incompatible conditions is countable. -/
def CountableChains : Prop :=
  ∀ A : Set P, (∀ p ∈ A, ∀ q ∈ A, p ≠ q → ¬ Compatible p q) → A.Countable

variable (P) in
/-- For every family of at most `κ` dense subsets of `P` there is a filter that meets all of
them. -/
def HasGenericFilters (κ : Cardinal) : Prop :=
  ∀ 𝒟 : Set (Set P), #𝒟 ≤ κ → (∀ D ∈ 𝒟, DenseBelow D) → ∃ H : PFilter P, ∀ D ∈ 𝒟, ∃ p ∈ D, p ∈ H

/-- `MA_κ(σ-linked)`: for every σ-linked poset and every family of at most `κ` dense subsets there
is a filter that meets all of them. -/
def MartinSigmaLinked (κ : Cardinal.{0}) : Prop :=
  ∀ (P : Type) [PartialOrder P] [Nonempty P], SigmaLinked P → HasGenericFilters P κ

/-- `MA_κ`: the same for every poset with the countable chain condition. -/
def MartinCcc (κ : Cardinal.{0}) : Prop :=
  ∀ (P : Type) [PartialOrder P] [Nonempty P], CountableChains P → HasGenericFilters P κ

/-- Martin's axiom: `MA_κ` for every `κ` less than the cardinality of the continuum. -/
def MartinsAxiom : Prop := ∀ κ : Cardinal.{0}, κ < 𝔠 → MartinCcc κ

/-- Every σ-linked poset has the countable chain condition. -/
theorem SigmaLinked.countableChains (h : SigmaLinked P) : CountableChains P := by
  obtain ⟨L, hL, hc⟩ := h
  intro A hA
  choose n hn using fun p : P => mem_iUnion.mp (hL.symm ▸ mem_univ p : p ∈ ⋃ n, L n)
  refine MapsTo.countable_of_injOn (mapsTo_univ n A) (fun p hp q hq h => ?_) countable_univ
  by_contra hne
  exact hA p hp q hq hne (hc (n p) p (hn p) q (h ▸ hn q))

theorem MartinCcc.sigmaLinked {κ : Cardinal.{0}} (h : MartinCcc κ) : MartinSigmaLinked κ :=
  fun P _ _ hP => h P hP.countableChains

theorem MartinSigmaLinked.mono {κ μ : Cardinal.{0}} (h : MartinSigmaLinked κ) (hμ : μ ≤ κ) :
    MartinSigmaLinked μ :=
  fun P _ _ hP 𝒟 h𝒟 => h P hP 𝒟 (h𝒟.trans hμ)

/-- The Rasiowa–Sikorski lemma: every nonempty poset has generic filters for countably many dense
sets. -/
theorem hasGenericFilters_aleph0 [Nonempty P] : HasGenericFilters P ℵ₀ := by
  intro 𝒟 h𝒟 hD
  have : Countable 𝒟 := mk_le_aleph0_iff.mp h𝒟
  have := Encodable.ofCountable 𝒟
  let C : 𝒟 → Cofinal Pᵒᵈ := fun D => ⟨OrderDual.ofDual ⁻¹' D.1, fun p => hD D.1 D.2 p.ofDual⟩
  let p : Pᵒᵈ := OrderDual.toDual (Classical.arbitrary P)
  refine ⟨⟨idealOfCofinals p C⟩, fun D h => ?_⟩
  obtain ⟨q, h1, h2⟩ := cofinal_meets_idealOfCofinals p C ⟨D, h⟩
  exact ⟨q.ofDual, h1, h2⟩

/-- `MA_ℵ₀(σ-linked)` is a theorem. -/
theorem martinSigmaLinked_aleph0 : MartinSigmaLinked ℵ₀ :=
  fun _ _ _ _ => hasGenericFilters_aleph0

end Axiom

/-! ### The poset -/

/-- The properties of the `F`-classes that the forcing argument uses: `s F` grows with `F`, all
classes are finite, and only finitely many points lie in classes with more than `m` points. -/
structure ClassSystem {X ι : Type*} (m : ℕ) (s : Finset ι → Setoid X) : Prop where
  mono : ∀ F F' : Finset ι, F ⊆ F' → ∀ x y, s F x y → s F' x y
  finite : ∀ F x, {y | s F x y}.Finite
  big_finite : ∀ F, {x | m < {y | s F x y}.ncard}.Finite

/-- The set `ℙ` of all pairs `(c, F)`. The finite partial colouring `c` is a finitely supported
function, whose value `0` means "not in the domain", so the domain is the support of `c` and the
colours are `1, …, m`. -/
@[ext] structure Cond {X ι : Type*} (m : ℕ) (s : Finset ι → Setoid X) where
  /-- The partial colouring. -/
  c : X →₀ Fin (m + 1)
  /-- The finite set of indices. -/
  F : Finset ι
  sat : ∀ x y, s F x y → c x ≠ 0 → c y ≠ 0
  small : ∀ x, c x = 0 → {y | s F x y}.ncard ≤ m

section Poset

variable {X ι : Type*} {m : ℕ} {s : Finset ι → Setoid X}

/-- The order of `ℙ`: the smaller condition extends both parts, and different new points of one old
class have different colours. The last clause says that `F`-classes grow. It holds for every
`ClassSystem` as soon as `F ⊆ F'`, and is included so that transitivity needs no hypothesis. -/
instance : PartialOrder (Cond m s) where
  le p' p := (∀ x, p.c x ≠ 0 → p'.c x = p.c x) ∧ p.F ⊆ p'.F ∧
    (∀ x y, p.c x = 0 → p.c y = 0 → p'.c x ≠ 0 → p'.c y ≠ 0 → x ≠ y → s p.F x y →
      p'.c x ≠ p'.c y) ∧ ∀ x y, s p.F x y → s p'.F x y
  le_refl p := ⟨fun _ _ => rfl, subset_rfl, fun x y h _ h' => (h' h).elim, fun _ _ h => h⟩
  le_trans p'' p' p h' h := by
    refine ⟨fun x hx => ?_, h.2.1.trans h'.2.1, fun x y hx hy hx' hy' hne hs => ?_,
      fun x y hs => h'.2.2.2 x y (h.2.2.2 x y hs)⟩
    · have := h.1 x hx
      rw [← this, h'.1 x (this ▸ hx)]
    · have hs' := h.2.2.2 x y hs
      by_cases h1 : p'.c x = 0
      · have h2 : p'.c y = 0 := by
          by_contra h2
          exact p'.sat y x ((s p'.F).symm hs') h2 h1
        exact h'.2.2.1 x y h1 h2 hx' hy' hne hs'
      · have h2 := p'.sat x y hs' h1
        rw [h'.1 x h1, h'.1 y h2]
        exact h.2.2.1 x y hx hy h1 h2 hne hs
  le_antisymm p q h h' := by
    refine Cond.ext (Finsupp.ext fun x => ?_) (h'.2.1.antisymm h.2.1)
    by_cases hx : q.c x = 0
    · by_cases hx' : p.c x = 0
      · rw [hx, hx']
      · exact (h'.1 x hx').symm
    · exact h.1 x hx

/-- The common step of (2.2), (2.3) and (2.4): two conditions with the same colouring have a
common extension whose second part is any finite set that contains both second parts, and whose
domain contains any given point. -/
theorem exists_extension (hs : ClassSystem m s) (p q : Cond m s) (hpq : p.c = q.c) (F' : Finset ι)
    (hp : p.F ⊆ F') (hq : q.F ⊆ F') (a : X) :
    ∃ r : Cond m s, r ≤ p ∧ r ≤ q ∧ r.F = F' ∧ r.c a ≠ 0 := by
  classical
  -- the finite set `M'`
  let A : Set X := {x | p.c x ≠ 0} ∪ {x | m < {y | s F' x y}.ncard} ∪ {a}
  have hA : A.Finite := (p.c.hasFiniteSupport.union (hs.big_finite F')).union (finite_singleton a)
  let M : Set X := ⋃ x ∈ A, {y | s F' x y}
  have hM : M.Finite := hA.biUnion fun x _ => hs.finite F' x
  have hAM : A ⊆ M := fun x hx => mem_biUnion hx ((s F').refl x)
  have hMs : ∀ x y, s F' x y → x ∈ M → y ∈ M := by
    intro x y hxy hx
    obtain ⟨z, hz, h⟩ := mem_iUnion₂.mp hx
    exact mem_biUnion hz ((s F').trans h hxy)
  -- the new points are the edges of a bipartite multigraph
  let E := {x // x ∈ M ∧ p.c x = 0}
  have : Finite E := (hM.subset fun x hx => hx.1 : {x | x ∈ M ∧ p.c x = 0}.Finite)
  let f (F : Finset ι) (x : E) : range fun x : E => (Quotient.mk (s F) x.1) := ⟨_, x, rfl⟩
  have hf : ∀ F x y, f F x = f F y ↔ s F x.1 y.1 := fun F x y => by
    exact Subtype.ext_iff.trans Quotient.eq
  have hdeg : ∀ r : Cond m s, r.c = p.c → ∀ v, {e | f r.F e = v}.ncard ≤ m := by
    rintro r hr ⟨_, x, rfl⟩
    refine le_trans ?_ (r.small x.1 (by rw [hr]; exact x.2.2))
    refine ncard_le_ncard_of_injOn Subtype.val (fun y hy => ?_) Subtype.val_injective.injOn
      (hs.finite _ _)
    exact (s r.F).symm ((hf _ _ _).mp hy)
  obtain ⟨d, hd, hdp⟩ := exists_edgeColouring (f p.F) (f q.F) m (hdeg p rfl) (hdeg q hpq.symm)
  let c' : X →₀ Fin (m + 1) := Finsupp.ofSupportFinite
    (fun x => if h : x ∈ M ∧ p.c x = 0 then ⟨d ⟨x, h⟩ + 1, Nat.succ_lt_succ (hd _)⟩ else p.c x)
    (hM.subset fun x hx => by
      by_contra h
      have h1 : p.c x = 0 := by
        by_contra h1
        exact h (hAM (.inl (.inl h1)))
      simp [h, h1] at hx)
  have hc1 : ∀ x (h : x ∈ M ∧ p.c x = 0), c' x = ⟨d ⟨x, h⟩ + 1, Nat.succ_lt_succ (hd _)⟩ :=
    fun x h => dite_eq_left h
  have hc2 : ∀ x, p.c x ≠ 0 → c' x = p.c x := fun x h => dite_eq_right fun h' => h h'.2
  have hc3 : ∀ x, c' x ≠ 0 ↔ x ∈ M := by
    intro x
    by_cases h : p.c x = 0
    · by_cases hx : x ∈ M
      · simp [hc1 x ⟨hx, h⟩, hx, Fin.ext_iff]
      · have : c' x = p.c x := dite_eq_right fun h' => hx h'.1
        simp [this, h, hx]
    · rw [hc2 x h]
      exact iff_of_true h (hAM (.inl (.inl h)))
  let r : Cond m s :=
    { c := c'
      F := F'
      sat := fun x y h hx => (hc3 y).mpr (hMs x y h ((hc3 x).mp hx))
      small := fun x hx => by
        by_contra h
        exact (hc3 x).mpr (hAM (.inl (.inr (not_le.mp h)))) hx }
  have hne : ∀ x y, p.c x = 0 → p.c y = 0 → c' x ≠ 0 → c' y ≠ 0 → x ≠ y →
      s p.F x y ∨ s q.F x y → c' x ≠ c' y := by
    intro x y hx hy hx' hy' hxy h
    have h1 : x ∈ M ∧ p.c x = 0 := ⟨(hc3 x).mp hx', hx⟩
    have h2 : y ∈ M ∧ p.c y = 0 := ⟨(hc3 y).mp hy', hy⟩
    rw [hc1 x h1, hc1 y h2]
    have := hdp ⟨x, h1⟩ ⟨y, h2⟩ (fun h => hxy (congrArg Subtype.val h)) (by rwa [hf, hf])
    simpa [Fin.ext_iff] using this
  refine ⟨r, ⟨hc2, hp, fun x y h1 h2 h3 h4 h5 h6 => hne x y h1 h2 h3 h4 h5 (.inl h6),
    hs.mono _ _ hp⟩, ⟨?_, hq, ?_, hs.mono _ _ hq⟩, rfl, (hc3 a).mpr (hAM (.inr rfl))⟩
  · rw [← hpq]; exact hc2
  · rw [← hpq]
    exact fun x y h1 h2 h3 h4 h5 h6 => hne x y h1 h2 h3 h4 h5 (.inr h6)

/-- (2.4): the poset is σ-linked. -/
theorem sigmaLinked_cond [Countable X] [Nonempty X] (hs : ClassSystem m s) :
    SigmaLinked (Cond m s) := by
  obtain ⟨g, hg⟩ := exists_surjective_nat (X →₀ Fin (m + 1))
  refine ⟨fun n => {p | p.c = g n}, ?_, fun n p hp q hq => ?_⟩
  · refine eq_univ_of_forall fun p => ?_
    obtain ⟨n, hn⟩ := hg p.c
    exact mem_iUnion.mpr ⟨n, hn.symm⟩
  · classical
    obtain ⟨r, h1, h2, -⟩ := exists_extension hs p q (hp.trans hq.symm) (p.F ∪ q.F)
      Finset.subset_union_left Finset.subset_union_right (Classical.arbitrary X)
    exact ⟨r, h1, h2⟩

end Poset

/-- The forcing argument: under `MA_κ(σ-linked)` there is a colouring with `m` colours such that
for every `F` only finitely many points have the colour of another point of their `F`-class. -/
theorem exists_colouring {X ι : Type} [Countable X] {m : ℕ} {s : Finset ι → Setoid X}
    (hs : ClassSystem m s) (hm : 1 ≤ m) {κ : Cardinal.{0}} (hκ : ℵ₀ ≤ κ) (hι : #ι ≤ κ)
    (hMA : MartinSigmaLinked κ) :
    ∃ f : X → Fin m, ∀ F, {x | ∃ y, y ≠ x ∧ s F x y ∧ f y = f x}.Finite := by
  classical
  cases isEmpty_or_nonempty X with
  | inl h => exact ⟨fun _ => ⟨0, hm⟩, fun F => toFinite _⟩
  | inr h =>
  -- a first condition
  have : Nonempty (Cond m s) := by
    have hB := (hs.big_finite ∅).biUnion fun x _ => hs.finite ∅ x
    let B := ⋃ x ∈ {x | m < {y | s ∅ x y}.ncard}, {y | s ∅ x y}
    let c : X →₀ Fin (m + 1) := Finsupp.ofSupportFinite (fun x => if x ∈ B then Fin.last m else 0)
      (hB.subset fun x hx => by by_contra h; exact hx (ite_eq_right h))
    have hl : Fin.last m ≠ 0 := by simp [Fin.ext_iff]; omega
    have hc : ∀ x, c x ≠ 0 ↔ x ∈ B := fun x => by
      change (if x ∈ B then Fin.last m else 0) ≠ 0 ↔ _
      split_ifs with h <;> simp [h, hl]
    refine ⟨⟨c, ∅, fun x y hxy hx => ?_, fun x hx => ?_⟩⟩
    · obtain ⟨z, hz, h⟩ := mem_iUnion₂.mp ((hc x).mp hx)
      exact (hc y).mpr (mem_biUnion hz ((s ∅).trans h hxy))
    · by_contra h
      exact (hc x).mpr (mem_biUnion (not_le.mp h) ((s ∅).refl x)) hx
  -- the dense sets of (2.2) and (2.3)
  let D₁ : X → Set (Cond m s) := fun x => {p | p.c x ≠ 0}
  let D₂ : ι → Set (Cond m s) := fun i => {p | i ∈ p.F}
  obtain ⟨H, hH⟩ := hMA (Cond m s) (sigmaLinked_cond hs) (range D₁ ∪ range D₂) (by
      refine (mk_union_le _ _).trans (add_le_of_le hκ ?_ (mk_range_le.trans hι))
      exact mk_range_le.trans ((mk_le_aleph0).trans hκ)) (by
      rintro _ (⟨x, rfl⟩ | ⟨i, rfl⟩) p
      · obtain ⟨r, h1, -, -, h2⟩ := exists_extension hs p p rfl p.F subset_rfl subset_rfl x
        exact ⟨r, h2, h1⟩
      · obtain ⟨r, h1, -, h2, -⟩ := exists_extension hs p p rfl (insert i p.F)
          (Finset.subset_insert _ _) (Finset.subset_insert _ _) (Classical.arbitrary X)
        exact ⟨r, show i ∈ r.F from h2 ▸ Finset.mem_insert_self _ _, h1⟩)
  have h1 : ∀ x, ∃ p ∈ H, p.c x ≠ 0 := fun x => by
    obtain ⟨p, h, h'⟩ := hH _ (.inl ⟨x, rfl⟩)
    exact ⟨p, h', h⟩
  have h2 : ∀ F : Finset ι, ∃ p ∈ H, F ⊆ p.F := fun F => by
    induction F using Finset.induction_on with
    | empty => obtain ⟨p, hp⟩ := H.nonempty; exact ⟨p, hp, Finset.empty_subset _⟩
    | insert i F _ ih =>
      obtain ⟨p, hp, hpF⟩ := ih
      obtain ⟨q, hq, hq'⟩ := hH _ (.inr ⟨i, rfl⟩)
      obtain ⟨r, hr, hrp, hrq⟩ := H.directed p hp q hq'
      exact ⟨r, hr, Finset.insert_subset (hrq.2.1 hq) (hpF.trans hrp.2.1)⟩
  choose p hp hpx using h1
  -- conditions in `H` agree
  have hag : ∀ q ∈ H, ∀ x, q.c x ≠ 0 → q.c x = (p x).c x := fun q hq x hx => by
    obtain ⟨r, -, hrq, hrp⟩ := H.directed q hq (p x) (hp x)
    rw [← hrq.1 x hx, hrp.1 x (hpx x)]
  refine ⟨fun x => ((p x).c x).pred (hpx x), fun F => ?_⟩
  obtain ⟨q, hq, hqF⟩ := h2 F
  refine q.c.hasFiniteSupport.subset ?_
  rintro x ⟨y, hne, hxy, hcol⟩
  by_contra hx
  have hx : q.c x = 0 := by simpa using hx
  have hxy' := hs.mono _ _ hqF x y hxy
  have hy : q.c y = 0 := by
    by_contra hy
    exact q.sat y x ((s q.F).symm hxy') hy hx
  obtain ⟨r, hr, hrq, hrx⟩ := H.directed q hq (p x) (hp x)
  obtain ⟨r', hr', hrr, hry⟩ := H.directed r hr (p y) (hp y)
  have h3 : r'.c x = (p x).c x := by
    have := hrx.1 x (hpx x)
    rw [← this]
    exact hrr.1 x (this ▸ hpx x)
  have h4 : r'.c y = (p y).c y := hry.1 y (hpx y)
  have h5 := (hrr.trans hrq).2.2.1 x y hx hy (h3 ▸ hpx x) (h4 ▸ hpx y) hne.symm hxy'
  rw [h3, h4] at h5
  exact h5 (Fin.pred_inj.mp hcol).symm

end ThinPartitionsOnOmega
