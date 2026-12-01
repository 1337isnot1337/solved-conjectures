import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-! Counting frequency words with individually labeled fibers. -/

namespace NemethSeberryShu

open Classical
open scoped BigOperators

noncomputable section

variable {α ν : Type*}

private def sigmaFstFiberEquiv (β : ν → Type*) (c : ν) :
    {x : Sigma β // x.1 = c} ≃ β c where
  toFun x := x.2 ▸ x.1.2
  invFun y := ⟨⟨c, y⟩, rfl⟩
  left_inv := by rintro ⟨⟨d, y⟩, rfl⟩; rfl
  right_inv _ := rfl

/-- Words with labeled fibers are bijections to the disjoint union of labels. -/
def fiberLabelingEquiv (β : ν → Type*) :
    (Σ f : α → ν, ∀ c, {i : α // f i = c} ≃ β c) ≃ (α ≃ Sigma β) where
  toFun x := (Equiv.sigmaFiberEquiv x.1).symm.trans (Equiv.sigmaCongrRight x.2)
  invFun e := ⟨fun i => (e i).1, fun c =>
    (Equiv.subtypeEquiv e (fun _ => Iff.rfl)).trans (sigmaFstFiberEquiv β c)⟩
  left_inv := by
    rintro ⟨f, e⟩
    refine Sigma.ext (by rfl) ?_
    apply heq_of_eq
    funext c
    apply Equiv.ext
    rintro ⟨x, hx⟩
    subst c
    rfl
  right_inv := by
    intro e
    apply Equiv.ext
    intro i
    rfl

/-- The weighted count of all words of specified multiplicities. -/
theorem card_fiberLabelings [Fintype α] [Fintype ν] (r : ν → ℕ)
    (hr : ∑ c, r c = Fintype.card α) :
    Nat.card (Σ f : α → ν, ∀ c, {i : α // f i = c} ≃ Fin (r c)) =
      (Fintype.card α).factorial := by
  classical
  rw [Nat.card_congr (fiberLabelingEquiv (fun c => Fin (r c))), Nat.card_eq_fintype_card]
  apply Fintype.card_equiv
  apply Fintype.equivOfCardEq
  simpa [Fintype.card_sigma] using hr.symm

/-- A word of fixed multiplicities equipped with a permutation inside each
fiber has the same count as a fully labeled word. -/
theorem card_fiberPermutations [Fintype α] [Fintype ν] (r : ν → ℕ)
    (hr : ∑ c, r c = Fintype.card α) :
    Nat.card (Σ f : {f : α → ν // ∀ c, Fintype.card {i : α // f i = c} = r c},
      ∀ c, Equiv.Perm {i : α // f.1 i = c}) = (Fintype.card α).factorial := by
  let A := {f : α → ν // ∀ c, Fintype.card {i : α // f i = c} = r c}
  let E (f : A) (c : ν) : {i : α // f.1 i = c} ≃ Fin (r c) :=
    Fintype.equivOfCardEq (by simpa using f.2 c)
  let G (f : A) : (∀ c, Equiv.Perm {i : α // f.1 i = c}) ≃
      (∀ c, {i : α // f.1 i = c} ≃ Fin (r c)) :=
    Equiv.piCongrRight fun c => Equiv.equivCongr (Equiv.refl _) (E f c)
  let H : (Σ f : A, ∀ c, {i : α // f.1 i = c} ≃ Fin (r c)) ≃
      (Σ f : α → ν, ∀ c, {i : α // f i = c} ≃ Fin (r c)) :=
    Equiv.sigmaSubtypeEquivOfSubset (fun f : α → ν => ∀ c, {i : α // f i = c} ≃ Fin (r c))
      (fun f => ∀ c, Fintype.card {i : α // f i = c} = r c)
      (fun _ e c => by simpa using Fintype.card_congr (e c))
  exact (Nat.card_congr ((Equiv.sigmaCongrRight G).trans H)).trans (card_fiberLabelings r hr)

/-- Multiplicities of all colors in a word of fixed length. -/
abbrev WordMultiplicities (ν : Type*) [Fintype ν] (n : ℕ) :=
  {r : ν → Fin (n + 1) // ∑ c : ν, (r c : ℕ) = n}

private def wordMultiplicities [Fintype α] [Fintype ν] (f : α → ν) :
    WordMultiplicities ν (Fintype.card α) :=
  ⟨fun c => ⟨Fintype.card {i : α // f i = c},
      Nat.lt_succ_of_le (Fintype.card_subtype_le _)⟩, by
    change (∑ c : ν, Fintype.card {i : α // f i = c}) = Fintype.card α
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr (Equiv.sigmaFiberEquiv f)⟩

/-- Grouping weighted words by multiplicities removes the fiber factorials. -/
theorem sum_fiberPermutationWeights [Fintype α] [DecidableEq α] [Fintype ν]
    {R : Type*} [CommSemiring R]
    (w : ν → R) :
    (∑ f : α → ν, ∑ _ : ∀ c, Equiv.Perm {i : α // f i = c}, ∏ i : α, w (f i)) =
      ∑ r : WordMultiplicities ν (Fintype.card α),
        (Fintype.card α).factorial • ∏ c : ν, w c ^ (r.1 c : ℕ) := by
  let D (f : α → ν) := ∀ c, Equiv.Perm {i : α // f i = c}
  let H (x : Sigma D) := wordMultiplicities x.1
  let W (x : Sigma D) := ∏ i : α, w (x.1 i)
  have hW (x : Sigma D) : W x = ∏ c : ν, w c ^ ((H x).1 c : ℕ) := by
    dsimp [W]
    rw [← (Equiv.sigmaFiberEquiv x.1).prod_comp, Fintype.prod_sigma]
    apply Finset.prod_congr rfl
    intro c _
    change (∏ i : {i : α // x.1 i = c}, w (x.1 i.1)) = _
    calc
      _ = ∏ _ : {i : α // x.1 i = c}, w c := by
        apply Finset.prod_congr rfl
        intro i _
        exact congrArg w i.2
      _ = _ := by simp [H, wordMultiplicities]
  have hcard (r : WordMultiplicities ν (Fintype.card α)) :
      Nat.card {x : Sigma D // H x = r} = (Fintype.card α).factorial := by
    let P (f : α → ν) := ∀ c, Fintype.card {i : α // f i = c} = (r.1 c : ℕ)
    have hP (x : Sigma D) : H x = r ↔ P x.1 := by
      constructor
      · intro h c
        exact congrArg (fun s : WordMultiplicities ν (Fintype.card α) => (s.1 c : ℕ)) h
      · intro h
        apply Subtype.ext
        funext c
        exact Fin.ext (h c)
    let E := (Equiv.subtypeEquivRight hP).trans (Equiv.subtypeSigmaEquiv D P)
    exact (Nat.card_congr E).trans (card_fiberPermutations (fun c => (r.1 c : ℕ)) r.2)
  change (∑ f : α → ν, ∑ v : D f, W ⟨f, v⟩) = _
  rw [← Fintype.sum_sigma W, ← Fintype.sum_fiberwise H W]
  apply Finset.sum_congr rfl
  intro r _
  have hval (x : {x : Sigma D // H x = r}) : W x.1 = ∏ c : ν, w c ^ (r.1 c : ℕ) := by
    rw [hW, x.2]
  simp_rw [hval, Finset.sum_const, Finset.card_univ]
  rw [← Nat.card_eq_fintype_card, hcard]

/-- Permutations that pair labels with the same color and opposite signs. -/
def OppositeMatching (f : α → ν × Bool) :=
  {σ : Equiv.Perm α // Function.Involutive σ ∧
    ∀ i, f (σ i) = ((f i).1, !(f i).2)}

private def oppositeOnSigma {f : α → ν × Bool}
    (e : ∀ c, {i : α // f i = (c, false)} ≃ {i : α // f i = (c, true)}) :
    (Σ v : ν × Bool, {i : α // f i = v}) → (Σ v : ν × Bool, {i : α // f i = v})
  | ⟨(c, false), x⟩ => ⟨(c, true), e c x⟩
  | ⟨(c, true), x⟩ => ⟨(c, false), (e c).symm x⟩

private theorem oppositeOnSigma_involutive {f : α → ν × Bool}
    (e : ∀ c, {i : α // f i = (c, false)} ≃ {i : α // f i = (c, true)}) :
    Function.Involutive (oppositeOnSigma e) := by
  rintro ⟨⟨c, b⟩, x⟩
  cases b <;> simp [oppositeOnSigma]

private def pairedFiberEquiv {f : α → ν × Bool} (σ : OppositeMatching f) (c : ν) :
    {i : α // f i = (c, false)} ≃ {i : α // f i = (c, true)} where
  toFun i := ⟨σ.1 i, by rw [σ.2.2, i.2]; rfl⟩
  invFun i := ⟨σ.1 i, by rw [σ.2.2, i.2]; rfl⟩
  left_inv i := Subtype.ext (σ.2.1 i)
  right_inv i := Subtype.ext (σ.2.1 i)

private def matchingOfFiberEquiv {f : α → ν × Bool}
    (e : ∀ c, {i : α // f i = (c, false)} ≃ {i : α // f i = (c, true)}) :
    OppositeMatching f := by
  let E := Equiv.sigmaFiberEquiv f
  let g (i : α) := E (oppositeOnSigma e (E.symm i))
  have hg : Function.Involutive g := by
    intro i
    simp [g, oppositeOnSigma_involutive e (E.symm i)]
  refine ⟨hg.toPerm g, hg, fun i => ?_⟩
  change f (E (oppositeOnSigma e (E.symm i))) = ((f i).1, !(f i).2)
  have hfst (x : Σ v : ν × Bool, {i : α // f i = v}) :
      (oppositeOnSigma e x).1 = (x.1.1, !x.1.2) := by
    obtain ⟨⟨c, b⟩, x⟩ := x
    cases b <;> rfl
  exact (oppositeOnSigma e (E.symm i)).2.2.trans (hfst (E.symm i))

/-- A pairing respecting signed colors is a family of bijections between opposite fibers. -/
def oppositeMatchingEquiv (f : α → ν × Bool) :
    OppositeMatching f ≃ (∀ c, {i : α // f i = (c, false)} ≃ {i : α // f i = (c, true)}) where
  toFun := pairedFiberEquiv
  invFun := matchingOfFiberEquiv
  left_inv σ := by
    apply Subtype.ext
    apply Equiv.ext
    intro i
    have htag (b : Bool) (hb : (f i).2 = b) :
        (Equiv.sigmaFiberEquiv f).symm i = ⟨((f i).1, b), ⟨i, Prod.ext rfl hb⟩⟩ := by
      apply (Equiv.sigmaFiberEquiv f).injective
      simp
    change (Equiv.sigmaFiberEquiv f)
      (oppositeOnSigma (pairedFiberEquiv σ) ((Equiv.sigmaFiberEquiv f).symm i)) = σ.1 i
    cases h : (f i).2 <;> rw [htag _ h] <;> rfl
  right_inv e := by
    funext c
    apply Equiv.ext
    intro i
    apply Subtype.ext
    have htag : (Equiv.sigmaFiberEquiv f).symm i = ⟨(c, false), i⟩ := by
      apply (Equiv.sigmaFiberEquiv f).injective
      simp
    change (Equiv.sigmaFiberEquiv f)
      (oppositeOnSigma e ((Equiv.sigmaFiberEquiv f).symm i)) = (e c i).1
    rw [htag]
    rfl

variable {η : Type*}

/-- The sign at one endpoint determines the sign at the other endpoint. -/
def signedPairWord (e : α × Bool ≃ η) (w : α → ν × Bool) (t : η) : ν × Bool :=
  ((w (e.symm t).1).1, Bool.xor (w (e.symm t).1).2 (e.symm t).2)

@[simp] theorem signedPairWord_chart (e : α × Bool ≃ η) (w : α → ν × Bool) (a : α) (b : Bool) :
    signedPairWord e w (e (a, b)) = ((w a).1, Bool.xor (w a).2 b) := by
  simp [signedPairWord]

/-- Compatible signed words are determined freely on one representative of each pair. -/
def signedPairWordEquiv (e : α × Bool ≃ η) :
    (α → ν × Bool) ≃ {f : η → ν × Bool //
      ∀ a, f (e (a, true)) = ((f (e (a, false))).1, !(f (e (a, false))).2)} where
  toFun w := ⟨signedPairWord e w, by intro a; simp⟩
  invFun f a := f.1 (e (a, false))
  left_inv w := by funext a; simp
  right_inv f := by
    apply Subtype.ext
    funext t
    obtain ⟨⟨a, b⟩, rfl⟩ := e.surjective t
    change signedPairWord e (fun a => f.1 (e (a, false))) (e (a, b)) = f.1 (e (a, b))
    cases b
    · simp
    · rw [f.2 a]
      simp

/-- Each signed fiber of a paired word is the corresponding ordinary fiber
on the set of pairs. -/
def signedPairWordFiberEquiv (e : α × Bool ≃ η) (w : α → ν × Bool) (c : ν) (b : Bool) :
    {t : η // signedPairWord e w t = (c, b)} ≃ {a : α // (w a).1 = c} where
  toFun t := ⟨(e.symm t.1).1, congrArg Prod.fst t.2⟩
  invFun a := ⟨e (a.1, Bool.xor (w a.1).2 b), by
    rw [signedPairWord_chart]
    apply Prod.ext a.2
    cases hb : (w a.1).2 <;> cases b <;> rfl⟩
  left_inv := by
    rintro ⟨t, ht⟩
    apply Subtype.ext
    obtain ⟨⟨a, k⟩, rfl⟩ := e.surjective t
    have hb : Bool.xor (w a).2 k = b :=
      congrArg Prod.snd ((signedPairWord_chart e w a k).symm.trans ht)
    change e ((e.symm (e (a, k))).1, Bool.xor (w (e.symm (e (a, k))).1).2 b) = e (a, k)
    rw [e.symm_apply_apply, ← hb]
    cases ha : (w a).2 <;> cases k <;> rfl
  right_inv a := by
    apply Subtype.ext
    change (e.symm (e (a.1, Bool.xor (w a.1).2 b))).1 = a.1
    simp

/-- After one matching is fixed, the other one amounts to a permutation in
each ordinary frequency fiber. -/
def signedPairWordMatchingEquiv (e : α × Bool ≃ η) (w : α → ν × Bool) :
    OppositeMatching (signedPairWord e w) ≃ (∀ c, Equiv.Perm {a : α // (w a).1 = c}) :=
  (oppositeMatchingEquiv _).trans (Equiv.piCongrRight fun c =>
    Equiv.equivCongr (signedPairWordFiberEquiv e w c false) (signedPairWordFiberEquiv e w c true))

instance [Fintype η] (f : η → ν × Bool) : Fintype (OppositeMatching f) :=
  inferInstanceAs (Fintype (Subtype _))

/-- Fixing the first pairing, the sum over compatible signed frequency words
and their second pairings is the homogeneous mode sum, with the ordering and
sign choices counted by `2^n n!`. -/
theorem sum_matching_signedPairWord [Fintype α] [DecidableEq α] [Fintype ν] [Fintype η]
    {R : Type*} [CommSemiring R] (e : α × Bool ≃ η) (w : ν → R) :
    (∑ f : α → ν × Bool, ∑ _ : OppositeMatching (signedPairWord e f), ∏ i : α, w (f i).1) =
      (2 ^ (Fintype.card α)) • (∑ r : WordMultiplicities ν (Fintype.card α),
        (Fintype.card α).factorial • ∏ c : ν, w c ^ (r.1 c : ℕ)) := by
  let E : (α → ν × Bool) ≃ (α → ν) × (α → Bool) := {
    toFun f := (fun a => (f a).1, fun a => (f a).2)
    invFun f a := (f.1 a, f.2 a)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  let D (f : α → ν) := ∀ c, Equiv.Perm {i : α // f i = c}
  let W (f : α → ν) := ∑ _ : D f, ∏ i : α, w (f i)
  have hterm (f : α → ν × Bool) :
      (∑ _ : OppositeMatching (signedPairWord e f), ∏ i : α, w (f i).1) = W (E f).1 := by
    exact Fintype.sum_equiv (signedPairWordMatchingEquiv e f) _ _ (fun _ => rfl)
  simp_rw [hterm]
  rw [E.sum_comp (fun z => W z.1), Fintype.sum_prod_type_right' (f := fun a (_ : α → Bool) => W a)]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ]
  change (2 ^ (Fintype.card α)) • (∑ f : α → ν, ∑ _ : D f, ∏ i : α, w (f i)) = _
  rw [sum_fiberPermutationWeights]

end

end NemethSeberryShu
