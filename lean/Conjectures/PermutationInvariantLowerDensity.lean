import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Kernel.Disintegration.Density

/-!
# No lower density on a product space is invariant under all permutations of the coordinates

Fremlin asks (*Measure Theory* 346Z(b), Problem EV) whether the usual measure on `{0,1}^ℕ` has a
lower density that is invariant under all permutations of `ℕ`. The answer is no: `fremlin_question`.
`no_invariant_lowerDensity` is the general theorem for a product of copies of a probability space
over an infinite index set, and `no_invariant_lowerDensity_completion` is its version for the
completed measure. Remarks 2 and 3 of the written proof follow at the end; the existence of some
lower density is a hypothesis in the general form of Remark 3, and it is proved for finite measures
on countably generated σ-algebras. The written proof is
`results/permutation-invariant-lower-density/PROOF.md`.

The weights `±2⁻ⁿ`, the triples and the event `W > 0` are those of the written proof. Two steps
differ. The set `A` is replaced by the set `Balanced K` of all colourings whose counts at least
double from level to level, and its measure is estimated with Chebyshev's inequality. For general
`Z` the colours are chosen before the values, so no measurable choice of the permutation is needed.
-/

open MeasureTheory Set
open scoped ENNReal

namespace PermutationInvariantLowerDensity

/-- The cyclic rotation `none → some false → some true → none` of a three-element set. -/
def rot : Equiv.Perm (Option Bool) where
  toFun | none => some false | some false => some true | some true => none
  invFun | none => some true | some false => none | some true => some false
  left_inv := by decide
  right_inv := by decide

/-- `roots a n` is the number of elements of level `n` that start a new triple, if level `n` has
`a n` elements and every triple started in level `n` uses two elements of level `n + 1`. -/
def roots (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => a 0
  | n + 1 => a (n + 1) - 2 * roots a n

theorem roots_le (a : ℕ → ℕ) (n : ℕ) : roots a n ≤ a n := by
  cases n <;> simp [roots]

/-- The elements of level `n` that belong to triples started in level `n - 1`. -/
def Partners (a : ℕ → ℕ) : ℕ → Type
  | 0 => Empty
  | n + 1 => Fin (roots a n) × Bool

theorem level_equiv (a : ℕ → ℕ) (ha : ∀ n, 2 * a n ≤ a (n + 1)) (n : ℕ) :
    Nonempty (Fin (a n) ≃ Fin (roots a n) ⊕ Partners a n) := by
  cases n with
  | zero => exact ⟨(Equiv.sumEmpty (Fin (a 0)) Empty).symm⟩
  | succ n =>
    have h1 := ha n
    have h2 := roots_le a n
    exact ⟨Fintype.equivOfCardEq (β := Fin (roots a (n + 1)) ⊕ (Fin (roots a n) × Bool)) (by
      rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
        Fintype.card_fin, Fintype.card_bool]
      change a (n + 1) = a (n + 1) - 2 * roots a n + roots a n * 2
      omega)⟩

/-- The grouping into triples of Lemma 2, for one sequence of levels. If every level is finite and
level `n + 1` has at least twice as many elements as level `n`, some permutation `g` with
`g ^ 3 = 1` makes the weights `(-1/2) ^ level` sum to zero along `v, g v, g (g v)`. -/
theorem exists_rotation {V : Type*} (l : V → ℕ) [∀ n, Finite {v // l v = n}]
    (h : ∀ n, 2 * Nat.card {v // l v = n} ≤ Nat.card {v // l v = n + 1}) :
    ∃ g : Equiv.Perm V, (∀ v, g (g (g v)) = v) ∧
      ∀ v, (-1 / 2 : ℝ) ^ l v + (-1 / 2) ^ l (g v) + (-1 / 2) ^ l (g (g v)) = 0 := by
  classical
  set a : ℕ → ℕ := fun n => Nat.card {v // l v = n} with ha
  let e₀ := fun n => (level_equiv a h n).some
  let e : ∀ n, Fin (roots a n) ⊕ Partners a n ≃ {v // l v = n} := fun n =>
    (e₀ n).symm.trans (Finite.equivFin _).symm
  let F : (Σ n, Fin (roots a n)) × Option Bool → V := fun p =>
    match p with
    | (⟨n, k⟩, none) => (e n (Sum.inl k)).1
    | (⟨n, k⟩, some b) => (e (n + 1) (Sum.inr (k, b))).1
  have hl0 : ∀ n k, l (F (⟨n, k⟩, none)) = n := fun n k => (e n (Sum.inl k)).2
  have hl1 : ∀ n k b, l (F (⟨n, k⟩, some b)) = n + 1 := fun n k b =>
    (e (n + 1) (Sum.inr (k, b))).2
  have hF : Function.Bijective F := by
    constructor
    · rintro ⟨⟨n, k⟩, o⟩ ⟨⟨m, j⟩, o'⟩ hh
      have hll := congrArg l hh
      cases o with
      | none =>
        cases o' with
        | none =>
          rw [hl0, hl0] at hll
          subst hll
          have := (e n).injective (Subtype.ext hh)
          simp_all
        | some b =>
          rw [hl0, hl1] at hll
          subst hll
          have := (e (m + 1)).injective (Subtype.ext hh)
          simp at this
      | some b =>
        cases o' with
        | none =>
          rw [hl0, hl1] at hll
          subst hll
          have := (e (n + 1)).injective (Subtype.ext hh)
          simp at this
        | some b' =>
          rw [hl1, hl1] at hll
          obtain rfl : n = m := by omega
          have := Sum.inr_injective ((e (n + 1)).injective (Subtype.ext hh))
          have := Prod.mk.inj this
          simp_all
    · intro v
      have key : ∀ n (x : Fin (roots a n) ⊕ Partners a n), ∃ p, F p = e n x := by
        rintro n (k | p)
        · exact ⟨(⟨n, k⟩, none), rfl⟩
        · cases n with
          | zero => exact p.elim
          | succ n => exact ⟨(⟨n, p.1⟩, some p.2), rfl⟩
      obtain ⟨x, hx⟩ := (e (l v)).surjective ⟨v, rfl⟩
      obtain ⟨p, hp⟩ := key _ x
      exact ⟨p, by rw [hp, hx]⟩
  let Ψ := Equiv.ofBijective F hF
  let g : Equiv.Perm V := Ψ.permCongr (Equiv.prodCongr (Equiv.refl _) rot)
  have hg : ∀ u o, g (F (u, o)) = F (u, rot o) := by
    intro u o
    have : Ψ.symm (F (u, o)) = (u, o) := Ψ.symm_apply_apply (u, o)
    simp only [g, Equiv.permCongr_apply, this]
    rfl
  refine ⟨g, fun v => ?_, fun v => ?_⟩
  · obtain ⟨⟨u, o⟩, rfl⟩ := hF.2 v
    rw [hg, hg, hg]
    rcases o with _ | _ | _ <;> rfl
  · obtain ⟨⟨⟨n, k⟩, o⟩, rfl⟩ := hF.2 v
    rw [hg, hg]
    rcases o with _ | _ | _ <;> simp only [rot, Equiv.coe_fn_mk, hl0, hl1] <;> ring

/-- Permutations of the fibres of a map fit together to a permutation of the whole type. -/
theorem exists_glued_perm {T κ : Type*} (f : T → κ) (g : ∀ i, Equiv.Perm {t // f t = i}) :
    ∃ k : Equiv.Perm T, ∀ i (v : {t // f t = i}), k v = g i v := by
  refine ⟨(Equiv.sigmaFiberEquiv f).permCongr (Equiv.Perm.sigmaCongrRight g), fun i v => ?_⟩
  obtain ⟨t, rfl⟩ := v
  simp [Equiv.permCongr_apply, Equiv.sigmaFiberEquiv]

/-- The weighted coordinates: level `n`, a sign, and one of `K * 3 ^ n` numbers. -/
abbrev Idx (K : ℕ) : Type := Σ n : ℕ, Bool × Fin (K * 3 ^ n)

/-- The weight of a coordinate: `(-1/2) ^ n` in level `n`, with the sign reversed if the sign entry
is `false`. So the two signs together have the weights `2⁻ⁿ` and `-2⁻ⁿ`, each `K * 3 ^ n` times. -/
noncomputable def wt {K : ℕ} (t : Idx K) : ℝ := (if t.2.1 then 1 else -1) * (-1 / 2) ^ t.1

/-- The number of coordinates of level `n` and sign `s` with the colour `c`. -/
noncomputable def cnt {K : ℕ} (y : Idx K → Bool) (c s : Bool) (n : ℕ) : ℕ :=
  (Finset.univ.filter fun k : Fin (K * 3 ^ n) => y ⟨n, s, k⟩ = c).card

/-- Lemma 2: if each count at least doubles from one level to the next, some permutation with
`g ^ 3 = 1` preserves the colouring `y` and has weight sum zero on every orbit triple. -/
theorem exists_perm {K : ℕ} (y : Idx K → Bool)
    (hy : ∀ c s n, 2 * cnt y c s n ≤ cnt y c s (n + 1)) :
    ∃ g : Equiv.Perm (Idx K), (∀ t, g (g (g t)) = t) ∧ (∀ t, y (g t) = y t) ∧
      ∀ t, wt t + wt (g t) + wt (g (g t)) = 0 := by
  let f : Idx K → Bool × Bool := fun t => (y t, t.2.1)
  let l : ∀ i, {t // f t = i} → ℕ := fun i v => v.1.1
  let E : ∀ (i : Bool × Bool) n, {v : {t // f t = i} // l i v = n} ≃
      {k : Fin (K * 3 ^ n) // y ⟨n, i.2, k⟩ = i.1} := fun i n =>
    { toFun := fun v => ⟨v.2 ▸ v.1.1.2.2, by
        obtain ⟨⟨⟨m, s, k⟩, h⟩, h'⟩ := v
        obtain rfl : m = n := h'
        subst h; rfl⟩
      invFun := fun k => ⟨⟨⟨n, i.2, k.1⟩, Prod.ext k.2 rfl⟩, rfl⟩
      left_inv := by
        rintro ⟨⟨⟨m, s, k⟩, h⟩, h'⟩
        obtain rfl : m = n := h'
        subst h; rfl
      right_inv := by rintro ⟨k, h⟩; rfl }
  have : ∀ i n, Finite {v // l i v = n} := fun i n => Finite.of_equiv _ (E i n).symm
  have hcard : ∀ i n, Nat.card {v // l i v = n} = cnt y i.1 i.2 n := by
    intro i n
    rw [Nat.card_congr (E i n), Nat.card_eq_fintype_card, Fintype.card_subtype]
    rfl
  choose g hg3 hgs using fun i => exists_rotation (l i) (fun n => by
    rw [hcard, hcard]; exact hy i.1 i.2 n)
  obtain ⟨k, hk⟩ := exists_glued_perm f g
  have h1 : ∀ t, k t = g (f t) ⟨t, rfl⟩ := fun t => hk _ ⟨t, rfl⟩
  have h2 : ∀ t, k (k t) = g (f t) (g (f t) ⟨t, rfl⟩) := fun t => by rw [h1 t, hk]
  have h3 : ∀ t, k (k (k t)) = g (f t) (g (f t) (g (f t) ⟨t, rfl⟩)) := fun t => by rw [h2 t, hk]
  have hf1 : ∀ t, f (k t) = f t := fun t => by rw [h1]; exact (g (f t) ⟨t, rfl⟩).2
  refine ⟨k, fun t => by rw [h3, hg3], fun t => congrArg Prod.fst (hf1 t), fun t => ?_⟩
  have e1 := congrArg Prod.snd (hf1 t)
  have e2 := congrArg Prod.snd ((hf1 (k t)).trans (hf1 t))
  have hs := hgs (f t) ⟨t, rfl⟩
  simp only [l, ← h1, ← h2] at hs
  simp only [f] at e1 e2
  rw [wt, wt, wt, e1, e2, ← mul_add, ← mul_add, hs, mul_zero]


/-- `φ` is a lower density for `μ` (Fremlin, 341C). Only the values of `φ` on measurable sets
matter; the values on other sets are not restricted. -/
structure IsLowerDensity {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (φ : Set X → Set X) : Prop where
  measurable : ∀ E, MeasurableSet E → MeasurableSet (φ E)
  empty : φ ∅ = ∅
  inter : ∀ E F, MeasurableSet E → MeasurableSet F → φ (E ∩ F) = φ E ∩ φ F
  congr : ∀ E F, MeasurableSet E → MeasurableSet F → μ (symmDiff E F) = 0 → φ E = φ F
  ae_eq : ∀ E, MeasurableSet E → μ (symmDiff E (φ E)) = 0

/-- The action of a permutation of the coordinates, `(g x) i = x (g⁻¹ i)`. -/
def permAct {I Z : Type*} (g : Equiv.Perm I) (x : I → Z) : I → Z := fun i => x (g⁻¹ i)

/-- `φ` commutes with the images under `T` of measurable sets: `φ (T E) = T (φ E)`. -/
def InvariantUnder {X : Type*} [MeasurableSpace X] (φ : Set X → Set X) (T : X → X) : Prop :=
  ∀ E, MeasurableSet E → φ (T '' E) = T '' φ E

theorem permAct_comp {I Z : Type*} (g : Equiv.Perm I) (x : I → Z) :
    permAct g (fun i => x (g i)) = x := by
  funext i; simp [permAct]

theorem mem_permAct_image {I Z : Type*} (g : Equiv.Perm I) (E : Set (I → Z)) (x : I → Z) :
    x ∈ permAct g '' E ↔ (fun i => x (g i)) ∈ E := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [permAct] using hy
  · intro h
    exact ⟨_, h, permAct_comp g x⟩

theorem measurable_reindex {I J Z : Type*} [MeasurableSpace Z] (e : J → I) :
    Measurable (fun (x : I → Z) j => x (e j)) := by fun_prop

theorem measurableSet_permAct_image {I Z : Type*} [MeasurableSpace Z] (g : Equiv.Perm I)
    {E : Set (I → Z)} (hE : MeasurableSet E) : MeasurableSet (permAct g '' E) := by
  have : permAct g '' E = (fun (x : I → Z) i => x (g i)) ⁻¹' E := by
    ext x; exact mem_permAct_image g E x
  rw [this]
  exact measurable_reindex _ hE

theorem measurePreserving_reindex {I J Z : Type*} [MeasurableSpace Z] (ν : Measure Z)
    [IsProbabilityMeasure ν] {e : J → I} (he : Function.Injective e) :
    MeasurePreserving (fun (x : I → Z) j => x (e j)) (Measure.infinitePi fun _ => ν)
      (Measure.infinitePi fun _ => ν) :=
  ⟨measurable_reindex e, Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : I => ν) he⟩

/-! ### Colours and values -/

/-- The point with coordinates `(q i).1` or `(q i).2`, according to `c i`. -/
def mix {I Z : Type*} (r : (I → Bool) × (I → Z × Z)) : I → Z :=
  fun i => if r.1 i then (r.2 i).1 else (r.2 i).2

/-- If the colours `c i` have the law `β` and the values have the laws `ν₁` and `ν₂`, all
independent, the mixed point has the law `ν` in every coordinate, independently. -/
theorem measurePreserving_mix {I Z : Type*} [MeasurableSpace Z] (β : Measure Bool)
    [IsProbabilityMeasure β] (ν ν₁ ν₂ : Measure Z) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (h : ∀ t, MeasurableSet t → ν t = ν₁ t * β {true} + ν₂ t * β {false}) :
    MeasurePreserving (mix (I := I) (Z := Z))
      ((Measure.infinitePi fun _ => β).prod (Measure.infinitePi fun _ => ν₁.prod ν₂))
      (Measure.infinitePi fun _ => ν) := by
  have hm : Measurable (mix (I := I) (Z := Z)) := by
    refine Measurable.of_eval fun i => ?_
    refine Measurable.ite ?_ (by fun_prop) (by fun_prop)
    exact (measurableSet_singleton true).preimage
      ((measurable_pi_apply i).comp measurable_fst)
  refine ⟨hm, Measure.eq_infinitePi _ fun s t ht => ?_⟩
  have hbox : MeasurableSet (Set.pi (s : Set I) t) :=
    MeasurableSet.pi s.countable_toSet fun i _ => ht i
  rw [Measure.map_apply hm hbox, Measure.prod_apply (hm hbox)]
  have hc : ∀ c : I → Bool,
      (Measure.infinitePi fun _ : I => ν₁.prod ν₂) (Prod.mk c ⁻¹' (mix ⁻¹' Set.pi (s : Set I) t)) =
        ∏ i ∈ s, (if c i then ν₁ (t i) else ν₂ (t i)) := by
    intro c
    have : Prod.mk c ⁻¹' (mix ⁻¹' Set.pi (s : Set I) t) =
        Set.pi (s : Set I) fun i => if c i then t i ×ˢ univ else univ ×ˢ t i := by
      ext q
      simp only [mem_preimage, Set.mem_pi, mix]
      refine forall₂_congr fun i _ => ?_
      split_ifs <;> simp
    rw [this, Measure.infinitePi_pi]
    · refine Finset.prod_congr rfl fun i _ => ?_
      split_ifs <;> simp [Measure.prod_prod]
    · intro i _
      split_ifs
      · exact (ht i).prod .univ
      · exact MeasurableSet.univ.prod (ht i)
  simp_rw [hc]
  have hind := ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : I => β)
    (X := fun i b => if b then ν₁ (t i) else ν₂ (t i)) (fun i => measurable_of_countable _)
  rw [ProbabilityTheory.lintegral_prod_eq_prod_lintegral_of_indepFun s _ hind
    (fun i => (measurable_of_countable (fun b : Bool => if b then ν₁ (t i) else ν₂ (t i))).comp
      (measurable_pi_apply i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h3 := (measurePreserving_eval_infinitePi (fun _ : I => β) i).lintegral_comp
    (measurable_of_countable (fun b : Bool => if b then ν₁ (t i) else ν₂ (t i)))
  simp only [Function.eval] at h3
  rw [h _ (ht i), h3]
  simp [lintegral_fintype]

/-- Some permutation `g` with `g ^ 3 = 1` fixes the colouring `y`, although almost no colouring `z`
has `z`, `z ∘ g` and `z ∘ g ∘ g` all in `E`. -/
def Rotatable {T : Type*} (β : Measure Bool) (E : Set (T → Bool)) (y : T → Bool) : Prop :=
  ∃ g : Equiv.Perm T, g ^ 3 = 1 ∧ (fun t => y (g t)) = y ∧
    (Measure.infinitePi fun _ : T => β)
      {z | z ∈ E ∧ (fun t => z (g t)) ∈ E ∧ (fun t => z (g (g t))) ∈ E} = 0

/-- The colour of a value: whether it lies in `C`. -/
noncomputable def coin {Z : Type*} (C : Set Z) (z : Z) : Bool := by
  classical exact decide (z ∈ C)

theorem measurable_coin {Z : Type*} [MeasurableSpace Z] {C : Set Z} (hC : MeasurableSet C) :
    Measurable (coin C) := by
  refine measurable_to_bool ?_
  convert hC
  ext z; simp [coin]

theorem coin_true {Z : Type*} [MeasurableSpace Z] (ν : Measure Z) {C : Set Z}
    (hC : MeasurableSet C) : ν.map (coin C) {true} = ν C := by
  rw [Measure.map_apply (measurable_coin hC) (measurableSet_singleton _)]
  congr 1; ext z; simp [coin]

theorem coin_false {Z : Type*} [MeasurableSpace Z] (ν : Measure Z) {C : Set Z}
    (hC : MeasurableSet C) : ν.map (coin C) {false} = ν Cᶜ := by
  rw [Measure.map_apply (measurable_coin hC) (measurableSet_singleton _)]
  congr 1; ext z; simp [coin]

/-- The last step of the proof, for general `Z`. If a set `E` of colourings meets a set `G` of
rotatable colourings in positive measure, there is no invariant lower density. The colours are
chosen first, so the permutation is fixed before the values are chosen. -/
theorem transfer {Z I T : Type*} [MeasurableSpace Z] (ν : Measure Z)
    [IsProbabilityMeasure ν] {C : Set Z} (hC : MeasurableSet C) (h0 : ν C ≠ 0) (h1 : ν Cᶜ ≠ 0)
    [Countable T] (e : T ↪ I) {E G : Set (T → Bool)} (hE : MeasurableSet E)
    (hG : MeasurableSet G) (hEG : (Measure.infinitePi fun _ : T => ν.map (coin C)) (E ∩ G) ≠ 0)
    (hrot : ∀ y ∈ G, Rotatable (ν.map (coin C)) E y)
    (φ : Set (I → Z) → Set (I → Z)) (hempty : φ ∅ = ∅)
    (hinter : ∀ E F, MeasurableSet E → MeasurableSet F → φ (E ∩ F) = φ E ∩ φ F)
    (hcongr : ∀ E F, MeasurableSet E → MeasurableSet F →
      (Measure.infinitePi fun _ : I => ν) (symmDiff E F) = 0 → φ E = φ F)
    (hae : ∀ E, MeasurableSet E → (Measure.infinitePi fun _ : I => ν) (symmDiff E (φ E)) = 0)
    (hinv : ∀ g : Equiv.Perm I, g ^ 3 = 1 → InvariantUnder φ (permAct g)) : False := by
  have hcoin := measurable_coin hC
  have : IsProbabilityMeasure (ν.map (coin C)) :=
    (Measure.isProbabilityMeasure_map_iff hcoin.aemeasurable).2 inferInstance
  have := ProbabilityTheory.cond_isProbabilityMeasure h0
  have := ProbabilityTheory.cond_isProbabilityMeasure h1
  set β := ν.map (coin C) with hβ
  set ν₁ := ProbabilityTheory.cond ν C with hν₁
  set ν₂ := ProbabilityTheory.cond ν Cᶜ with hν₂
  set μ := Measure.infinitePi fun _ : I => ν with hμ
  have hmix : MeasurePreserving (mix (I := I) (Z := Z))
      ((Measure.infinitePi fun _ => β).prod (Measure.infinitePi fun _ => ν₁.prod ν₂)) μ := by
    refine measurePreserving_mix β ν ν₁ ν₂ fun t _ => ?_
    rw [coin_true ν hC, coin_false ν hC, ProbabilityTheory.cond_mul_eq_inter hC,
      ProbabilityTheory.cond_mul_eq_inter hC.compl, inter_comm, inter_comm Cᶜ, ← Set.sdiff_eq,
      measure_inter_add_sdiff _ hC]
  -- the event read off from the colours
  let col : (I → Z) → T → Bool := fun x t => coin C (x (e t))
  have hcol : MeasurePreserving col μ (Measure.infinitePi fun _ => β) := by
    refine MeasurePreserving.comp (g := fun (x : T → Z) t => coin C (x t)) ⟨by fun_prop, ?_⟩
      (measurePreserving_reindex ν e.injective)
    exact Measure.infinitePi_map_pi (fun _ : T => ν) fun _ => hcoin
  set E' : Set (I → Z) := col ⁻¹' E with hE'
  have hE'm : MeasurableSet E' := hcol.measurable hE
  have hN : ∀ᵐ x ∂μ, x ∈ E' → x ∈ φ E' := by
    refine measure_mono_null (fun x hx => ?_) (hae E' hE'm)
    simp only [mem_compl_iff, mem_ofPred_eq, not_forall] at hx
    exact Or.inl ⟨hx.1, hx.2⟩
  have hN2 := Measure.ae_ae_of_ae_prod (hmix.quasiMeasurePreserving.ae hN)
  -- choose the colours first
  have hc : ∃ c : I → Bool, (fun t => c (e t)) ∈ E ∩ G ∧
      ∀ᵐ q ∂(Measure.infinitePi fun _ : I => ν₁.prod ν₂),
        mix (c, q) ∈ E' → mix (c, q) ∈ φ E' := by
    refine Filter.Frequently.exists (f := ae (Measure.infinitePi fun _ : I => β))
      (Filter.Frequently.and_eventually ?_ hN2)
    rw [frequently_ae_iff]
    have hr := measurePreserving_reindex β e.injective
    rwa [← hr.measure_preimage (hE.inter hG).nullMeasurableSet] at hEG
  obtain ⟨c, ⟨hcE, hcG⟩, hq⟩ := hc
  obtain ⟨g, hg3, hcg, hnull⟩ := hrot _ hcG
  set k : Equiv.Perm I := g.viaEmbedding e with hk
  have hke : ∀ t, k (e t) = e (g t) := g.viaEmbedding_apply e
  have hk3 : k ^ 3 = 1 := by
    rw [hk, ← Equiv.Perm.viaEmbeddingHom_apply, ← map_pow, hg3, map_one]
  have hck : ∀ i, c (k i) = c i := by
    intro i
    by_cases hi : i ∈ range e
    · obtain ⟨t, rfl⟩ := hi
      rw [hke]; exact congrFun hcg t
    · rw [hk, g.viaEmbedding_apply_of_notMem e i hi]
  -- almost every choice of the values has the given colours
  have hval : ∀ᵐ q ∂(Measure.infinitePi fun _ : I => ν₁.prod ν₂), mix (c, q) ∈ E' := by
    have hz : ∀ᵐ z ∂(ν₁.prod ν₂), z.1 ∈ C ∧ z.2 ∈ Cᶜ := by
      refine Filter.Eventually.and ?_ ?_
      · exact Measure.quasiMeasurePreserving_fst.ae (ProbabilityTheory.ae_cond_mem hC)
      · exact Measure.quasiMeasurePreserving_snd.ae (ProbabilityTheory.ae_cond_mem hC.compl)
    have hall : ∀ᵐ q ∂(Measure.infinitePi fun _ : I => ν₁.prod ν₂),
        ∀ t : T, (q (e t)).1 ∈ C ∧ (q (e t)).2 ∈ Cᶜ := by
      rw [ae_all_iff]
      intro t
      exact (measurePreserving_eval_infinitePi (fun _ : I => ν₁.prod ν₂)
        (e t)).quasiMeasurePreserving.ae hz
    filter_upwards [hall] with q hq
    have : col (mix (c, q)) = fun t => c (e t) := by
      funext t
      have := hq t
      cases hct : c (e t) <;> simp_all [col, mix, coin]
    rw [hE', mem_preimage, this]
    exact hcE
  have hgood : ∀ᵐ q ∂(Measure.infinitePi fun _ : I => ν₁.prod ν₂), mix (c, q) ∈ φ E' := by
    filter_upwards [hq, hval] with q h1 h2 using h1 h2
  have hpk := measurePreserving_reindex (ν₁.prod ν₂) k.injective
  obtain ⟨q, hq0, hq1, hq2⟩ := (hgood.and ((hpk.quasiMeasurePreserving.ae hgood).and
    ((hpk.comp hpk).quasiMeasurePreserving.ae hgood))).exists
  set y := mix (c, q) with hy
  have hy1 : (fun i => y (k i)) ∈ φ E' := by
    convert hq1 using 1
    funext i; simp [hy, mix, hck]
  have hy2 : (fun i => y ((k * k) i)) ∈ φ E' := by
    convert hq2 using 1
    funext i; simp [hy, mix, hck]
  have hkk3 : (k * k) ^ 3 = 1 := by
    rw [← pow_two, ← pow_mul, mul_comm, pow_mul, hk3, one_pow]
  have hm1 := measurableSet_permAct_image k hE'm
  have hm2 := measurableSet_permAct_image (k * k) hE'm
  have hmem : y ∈ φ (E' ∩ (permAct k '' E' ∩ permAct (k * k) '' E')) := by
    rw [hinter _ _ hE'm (hm1.inter hm2), hinter _ _ hm1 hm2, hinv k hk3 _ hE'm,
      hinv (k * k) hkk3 _ hE'm]
    exact ⟨hq0, (mem_permAct_image _ _ _).2 hy1, (mem_permAct_image _ _ _).2 hy2⟩
  rw [hcongr _ ∅ (hE'm.inter (hm1.inter hm2)) .empty, hempty] at hmem
  · exact hmem
  · rw [← bot_eq_empty, symmDiff_bot]
    refine measure_mono_null (fun x hx => ?_) (hcol.quasiMeasurePreserving.preimage_null hnull)
    refine ⟨hx.1, ?_, ?_⟩
    · have := (mem_permAct_image _ _ _).1 hx.2.1
      simpa [hE', col, hke] using this
    · have := (mem_permAct_image _ _ _).1 hx.2.2
      simpa [hE', col, hke] using this

section Series

variable {T : Type*} (β : Measure Bool)

variable [IsProbabilityMeasure β]

/-- The product measure on colourings. -/
noncomputable abbrev colP (T : Type*) (β : Measure Bool) [IsProbabilityMeasure β] :
    Measure (T → Bool) := Measure.infinitePi fun _ : T => β

/-- The indicator of `true` minus its mean. -/
noncomputable def centred (b : Bool) : ℝ := (if b then 1 else 0) - β.real {true}

/-- The indicator of the colour `true` at `t`, normalized to mean `0` and variance `1`. -/
noncomputable def score (t : T) (y : T → Bool) : ℝ :=
  centred β (y t) / √(β.real {true} * β.real {false})

theorem real_add : β.real {true} + β.real {false} = 1 := by
  have h := probReal_add_probReal_compl (μ := β) (measurableSet_singleton true)
  have : ({true} : Set Bool)ᶜ = {false} := by ext b; cases b <;> simp
  rwa [this] at h

theorem integral_coord (h : Bool → ℝ) (t : T) :
    ∫ y, h (y t) ∂(colP T β) = β.real {true} * h true + β.real {false} * h false := by
  have := (measurePreserving_eval_infinitePi (fun _ : T => β) t)
  rw [← integral_map (φ := fun y : T → Bool => y t) (f := h)
    (measurable_pi_apply t).aemeasurable
    (measurable_of_countable h).aestronglyMeasurable]
  rw [show (colP T β).map (fun y => y t) = β from this.map_eq, integral_fintype .of_finite]
  simp

omit [IsProbabilityMeasure β] in
theorem measurable_score (t : T) : Measurable (score β t) :=
  (measurable_of_countable fun b : Bool =>
    centred β b / √(β.real {true} * β.real {false})).comp (measurable_pi_apply t)

theorem memLp_score (t : T) : MemLp (score β t) 2 (colP T β) := by
  refine MemLp.of_bound (measurable_score β t).aestronglyMeasurable
    (max |centred β true / √(β.real {true} * β.real {false})|
      |centred β false / √(β.real {true} * β.real {false})|) (.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, score]
  cases y t <;> simp

theorem integral_score_mul_self (h : 0 < β.real {true} * β.real {false}) (t : T) :
    ∫ y, score β t y * score β t y ∂(colP T β) = 1 := by
  have h2 := integral_coord β (fun b => centred β b / √(β.real {true} * β.real {false}) *
    (centred β b / √(β.real {true} * β.real {false}))) t
  refine h2.trans ?_
  have hs := Real.mul_self_sqrt h.le
  have h1 := real_add β
  simp only [div_mul_div_comm, hs, centred]
  simp only [ite_true, Bool.false_eq_true, ite_false]
  have : β.real {false} = 1 - β.real {true} := by linarith
  have hp := left_ne_zero_of_mul h.ne'
  have hq := right_ne_zero_of_mul h.ne'
  rw [this] at hq ⊢
  field_simp
  ring

theorem integral_score_mul {s t : T} (hst : s ≠ t) :
    ∫ y, score β s y * score β t y ∂(colP T β) = 0 := by
  have hind := (ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : T => β)
    (X := fun _ b => centred β b / √(β.real {true} * β.real {false}))
    (fun _ => measurable_of_countable _)).indepFun hst
  have h1 := hind.integral_fun_mul_eq_mul_integral
    (measurable_score β s).aestronglyMeasurable (measurable_score β t).aestronglyMeasurable
  refine h1.trans ?_
  have h2 := integral_coord β (fun b => centred β b / √(β.real {true} * β.real {false})) s
  rw [h2]
  have h1 := real_add β
  have : β.real {false} = 1 - β.real {true} := by linarith
  simp only [centred, ite_true, Bool.false_eq_true, ite_false, this]
  ring

/-- The class of `score β t` in `L²`. -/
noncomputable def scoreL (t : T) : Lp ℝ 2 (colP T β) := (memLp_score β t).toLp _

theorem orthonormal_scoreL (h : 0 < β.real {true} * β.real {false}) :
    Orthonormal ℝ (scoreL (T := T) β) := by
  classical
  rw [orthonormal_iff_ite]
  intro s t
  have : inner ℝ (scoreL β s) (scoreL β t) = ∫ y, score β s y * score β t y ∂(colP T β) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_score β s).coeFn_toLp, (memLp_score β t).coeFn_toLp] with y h1 h2
    simp only [scoreL, h1, h2, RCLike.inner_apply, conj_trivial]
    ring
  rw [this]
  split_ifs with hst
  · subst hst; exact integral_score_mul_self β h s
  · exact integral_score_mul β hst

theorem summable_smul_scoreL (h : 0 < β.real {true} * β.real {false}) {w : T → ℝ}
    (hw : Summable fun t => w t ^ 2) : Summable fun t => w t • scoreL β t := by
  have := (orthonormal_scoreL (T := T) β h).orthogonalFamily.summable_iff_norm_sq_summable w
  simpa using this.2 (by simpa using hw)

/-- The sum in `L²` of the scores with weights `w`. -/
noncomputable def series (w : T → ℝ) : Lp ℝ 2 (colP T β) := ∑' t, w t • scoreL β t

/-- Permuting the coordinates of the argument permutes the weights of the series. -/
theorem series_comp (h : 0 < β.real {true} * β.real {false}) {w : T → ℝ}
    (hw : Summable fun t => w t ^ 2) (g : Equiv.Perm T) :
    ∀ᵐ y ∂(colP T β), series β w (fun t => y (g t)) =
      series β (fun t => w (g⁻¹ t)) y := by
  have hg := measurePreserving_reindex β g.injective
  have h1 : Lp.compMeasurePreserving _ hg (series β w) = series β (fun t => w (g⁻¹ t)) := by
    have hs := (summable_smul_scoreL β h hw).hasSum
    have h2 := hs.map (Lp.compMeasurePreserving _ hg)
      (Lp.isometry_compMeasurePreserving hg).continuous
    have h3 : (Lp.compMeasurePreserving _ hg ∘ fun t => w t • scoreL β t) =
        (fun t => w (g⁻¹ t) • scoreL β t) ∘ g := by
      funext t
      rw [Function.comp, Function.comp, show g⁻¹ (g t) = t from g.symm_apply_apply t]
      exact (Lp.compMeasurePreservingₗ ℝ _ hg).map_smul (w t) (scoreL β t)
    rw [h3, Equiv.hasSum_iff] at h2
    exact h2.tsum_eq.symm
  rw [← h1]
  filter_upwards [Lp.coeFn_compMeasurePreserving (series β w) hg] with y hy
  exact hy.symm

/-- Chebyshev's inequality for a finite weighted sum of scores. -/
theorem measure_ge_le {Q : Type*} [Fintype Q] (h : 0 < β.real {true} * β.real {false})
    {e : Q → T} (he : Function.Injective e) (a : Q → ℝ) {ε : ℝ} (hε : 0 < ε) :
    (colP T β).real {y | ε ≤ |∑ q, a q * score β (e q) y|} ≤ (∑ q, a q ^ 2) / ε ^ 2 := by
  have horth := (orthonormal_scoreL (T := T) β h).comp e he
  set F : Lp ℝ 2 (colP T β) := ∑ q, a q • scoreL β (e q) with hF
  have hFe : F =ᵐ[colP T β] fun y => ∑ q, a q * score β (e q) y := by
    have h1 : ∀ᵐ y ∂(colP T β), ∀ q, (a q • scoreL β (e q) : Lp ℝ 2 (colP T β)) y =
        a q * score β (e q) y := by
      rw [ae_all_iff]
      intro q
      filter_upwards [Lp.coeFn_smul (a q) (scoreL β (e q)), (memLp_score β (e q)).coeFn_toLp]
        with y h1 h2
      rw [h1, Pi.smul_apply, scoreL, h2, smul_eq_mul]
    filter_upwards [Lp.coeFn_finsetSum Finset.univ fun q => a q • scoreL β (e q), h1]
      with y h2 h3
    rw [hF, h2, Finset.sum_apply]
    exact Finset.sum_congr rfl fun q _ => h3 q
  have hnorm : ∫ y, F y * F y ∂(colP T β) = ∑ q, a q ^ 2 := by
    have h1 : inner ℝ F F = ∑ q, a q ^ 2 := by
      have := horth.inner_sum a a Finset.univ
      simp only [Function.comp] at this
      rw [hF, this]
      simp [pow_two]
    rw [← h1, L2.inner_def]
    simp [pow_two]
  have hint : Integrable (fun y => F y * F y) (colP T β) := by
    simpa [pow_two] using L2.integrable_inner (𝕜 := ℝ) F F
  have hm := mul_meas_ge_le_integral_of_nonneg (.of_forall fun y => mul_self_nonneg (F y))
    hint (ε ^ 2)
  rw [hnorm] at hm
  rw [le_div_iff₀ (by positivity), mul_comm]
  convert hm using 2
  refine measureReal_congr ?_
  filter_upwards [hFe] with y hy
  refine propext ?_
  change ε ≤ |∑ q, a q * score β (e q) y| ↔ ε ^ 2 ≤ F y * F y
  rw [← hy, ← pow_two, ← sq_abs (F y), sq_le_sq₀ hε.le (abs_nonneg _)]

end Series

section Estimate

variable (β : Measure Bool) [IsProbabilityMeasure β] {K : ℕ}

theorem summable_wt_sq : Summable fun t : Idx K => wt t ^ 2 := by
  have h : ∀ t : Idx K, wt t ^ 2 = (1 / 4 : ℝ) ^ t.1 := by
    intro t
    rw [wt, mul_pow, ← pow_mul, mul_comm t.1 2, pow_mul]
    split_ifs <;> norm_num
  simp_rw [h]
  rw [summable_sigma_of_nonneg fun t => by positivity]
  refine ⟨fun n => Summable.of_finite, ?_⟩
  have h2 : ∀ n : ℕ, ∑' _ : Bool × Fin (K * 3 ^ n), (1 / 4 : ℝ) ^ n = 2 * K * (3 / 4) ^ n := by
    intro n
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod,
      Fintype.card_bool, Fintype.card_fin, div_pow, div_pow]
    push_cast
    ring
  simp_rw [h2]
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _

/-- The random variable `W` of the written proof, divided by the standard deviation of a colour. -/
noncomputable def total (K : ℕ) : Lp ℝ 2 (colP (Idx K) β) := series β wt

theorem summable_comp {w : Idx K → ℝ} (hw : Summable fun t => w t ^ 2)
    (g : Equiv.Perm (Idx K)) : Summable fun t => w (g t) ^ 2 :=
  (Equiv.summable_iff (f := fun t => w t ^ 2) g).2 hw

/-- Lemma 3: the three rotated copies of `W` add up to zero almost everywhere. -/
theorem total_rotation (h : 0 < β.real {true} * β.real {false}) (g : Equiv.Perm (Idx K))
    (hg3 : ∀ t, g (g (g t)) = t) (hg : ∀ t, wt t + wt (g t) + wt (g (g t)) = 0) :
    ∀ᵐ y ∂(colP (Idx K) β), total β K y + total β K (fun t => y (g t)) +
      total β K (fun t => y (g (g t))) = 0 := by
  have hw := summable_wt_sq (K := K)
  have h1 := series_comp β h hw g
  have h2 := series_comp β h hw (g * g)
  have e1 : (fun t => wt (g⁻¹ t)) = fun t => wt (g (g t)) := by
    funext t
    rw [show g⁻¹ t = g (g t) from g.injective (by rw [hg3]; exact g.apply_symm_apply t)]
  have e2 : (fun t => wt ((g * g)⁻¹ t)) = fun t => wt (g t) := by
    funext t
    rw [show (g * g)⁻¹ t = g t from (g * g).injective (by
      rw [show (g * g) (g t) = t from hg3 t]; exact (g * g).apply_symm_apply t)]
  rw [e1] at h1
  rw [e2] at h2
  have hs : series β wt + series β (fun t => wt (g (g t))) + series β (fun t => wt (g t)) = 0 := by
    have s0 := (summable_smul_scoreL β h hw).hasSum
    have s1 := (summable_smul_scoreL β h (summable_comp (summable_comp hw g) g)).hasSum
    have s2 := (summable_smul_scoreL β h (summable_comp hw g)).hasSum
    have s3 := (s0.add s1).add s2
    refine s3.unique ?_
    convert hasSum_zero with t
    rw [← add_smul, ← add_smul, add_right_comm, hg, zero_smul]
  filter_upwards [h1, h2, Lp.coeFn_add (series β wt + series β fun t => wt (g (g t)))
    (series β fun t => wt (g t)), Lp.coeFn_add (series β wt) (series β fun t => wt (g (g t))),
    Lp.coeFn_zero ℝ 2 (colP (Idx K) β)] with y h1 h2 h3 h4 h5
  have h2' : total β K (fun t => y (g (g t))) = series β (fun t => wt (g t)) y := h2
  rw [h2', total, h1]
  rw [hs, h5, Pi.add_apply, h4, Pi.add_apply] at h3
  exact h3.symm

/-- The exchange of the two signs. -/
def flip (K : ℕ) : Equiv.Perm (Idx K) where
  toFun t := ⟨t.1, !t.2.1, t.2.2⟩
  invFun t := ⟨t.1, !t.2.1, t.2.2⟩
  left_inv t := by simp
  right_inv t := by simp

/-- The exchange of the two signs maps `W` to `-W`. -/
theorem total_flip (h : 0 < β.real {true} * β.real {false}) :
    ∀ᵐ y ∂(colP (Idx K) β), total β K (fun t => y (flip K t)) = -total β K y := by
  have hw := summable_wt_sq (K := K)
  have h1 := series_comp β h hw (flip K)
  have e1 : (fun t => wt ((flip K)⁻¹ t)) = fun t => -wt t := by
    funext t
    change wt (⟨t.1, !t.2.1, t.2.2⟩ : Idx K) = _
    rw [wt, wt]
    cases t.2.1 <;> simp
  have hs : series β (fun t : Idx K => -wt t) = -series β wt := by
    simp only [series, neg_smul, tsum_neg]
  rw [e1, hs] at h1
  filter_upwards [h1, Lp.coeFn_neg (series β (wt (K := K)))] with y h1 h2
  rw [total, h1, h2, Pi.neg_apply]

/-- `W` is not zero with probability at least half the variance of a colour. The proof compares `W`
with its composition with one transposition. -/
theorem pq_le_measure_total_ne_zero (h : 0 < β.real {true} * β.real {false}) (hK : 0 < K) :
    β.real {true} * β.real {false} ≤ 2 * (colP (Idx K) β).real {y | total β K y ≠ 0} := by
  classical
  have hK0 : 0 < K * 3 ^ 0 := by simpa using hK
  let i₀ : Idx K := ⟨0, true, ⟨0, hK0⟩⟩
  let j₀ : Idx K := ⟨0, false, ⟨0, hK0⟩⟩
  have hij : i₀ ≠ j₀ := by simp [i₀, j₀]
  have hwi : wt i₀ = 1 := by simp [wt, i₀]
  have hwj : wt j₀ = -1 := by simp [wt, j₀]
  have hw := summable_wt_sq (K := K)
  have h1 := series_comp β h hw (Equiv.swap i₀ j₀)
  have hs : series β (fun t => wt ((Equiv.swap i₀ j₀)⁻¹ t)) =
      series β wt + ((-2 : ℝ) • scoreL β i₀ + (2 : ℝ) • scoreL β j₀) := by
    have s0 := (summable_smul_scoreL β h hw).hasSum
    have s1 := s0.add ((hasSum_ite_eq i₀ ((-2 : ℝ) • scoreL β i₀)).add
      (hasSum_ite_eq j₀ ((2 : ℝ) • scoreL β j₀)))
    refine HasSum.tsum_eq ?_
    convert s1 using 1
    · funext t
      rw [Equiv.swap_inv]
      beta_reduce
      by_cases hi : t = i₀
      · subst hi
        rw [Equiv.swap_apply_left, ite_eq_left rfl, ite_eq_right hij, hwi, hwj]
        module
      · by_cases hj : t = j₀
        · subst hj
          rw [Equiv.swap_apply_right, ite_eq_left rfl, ite_eq_right hi, hwi, hwj]
          module
        · rw [Equiv.swap_apply_of_ne_of_ne hi hj, ite_eq_right hi, ite_eq_right hj, add_zero,
            add_zero]
    · rfl
  rw [hs] at h1
  have hr := measurePreserving_reindex β (Equiv.swap i₀ j₀).injective
  have hH : (colP (Idx K) β).real {y | y i₀ = true ∧ y j₀ = false} =
      β.real {true} * β.real {false} := by
    have := Measure.infinitePi_pi (fun _ : Idx K => β) (s := {i₀, j₀})
      (t := fun t => if t = i₀ then {true} else {false}) (fun t _ => by split_ifs <;> simp)
    rw [Finset.prod_pair hij, ite_eq_left rfl, ite_eq_right hij.symm] at this
    rw [measureReal_def, measureReal_def, measureReal_def, ← ENNReal.toReal_mul, ← this]
    congr 2
    ext y
    simp [hij.symm]
  have hm : MeasurableSet {y | total β K y ≠ 0} :=
    ((Lp.stronglyMeasurable _).measurable (measurableSet_singleton 0)).compl
  have hsub : {y | y i₀ = true ∧ y j₀ = false} ≤ᵐ[colP (Idx K) β]
      ({y | total β K y ≠ 0} ∪ (fun y t => y (Equiv.swap i₀ j₀ t)) ⁻¹' {y | total β K y ≠ 0} :
        Set (Idx K → Bool)) := by
    filter_upwards [h1, Lp.coeFn_add (series β (wt (K := K)))
      ((-2 : ℝ) • scoreL β i₀ + (2 : ℝ) • scoreL β j₀),
      Lp.coeFn_add ((-2 : ℝ) • scoreL β i₀) ((2 : ℝ) • scoreL β j₀),
      Lp.coeFn_smul (-2 : ℝ) (scoreL β i₀), Lp.coeFn_smul (2 : ℝ) (scoreL β j₀),
      (memLp_score β i₀).coeFn_toLp, (memLp_score β j₀).coeFn_toLp]
      with y h1 h2 h3 h4 h5 h6 h7
    rintro ⟨hy1, hy2⟩
    by_contra hcon
    have hcon' : ¬ (total β K y ≠ 0 ∨ total β K (fun t => y (Equiv.swap i₀ j₀ t)) ≠ 0) := hcon
    push Not at hcon'
    obtain ⟨c1, c2⟩ := hcon'
    rw [total] at c1 c2
    rw [h1, h2, Pi.add_apply, c1, h3, Pi.add_apply, h4, h5, Pi.smul_apply, Pi.smul_apply,
      scoreL, scoreL, h6, h7, score, score, hy1, hy2] at c2
    simp only [centred, ite_true, Bool.false_eq_true, ite_false, smul_eq_mul] at c2
    have hσ := Real.sqrt_pos.2 h
    field_simp at c2
    linarith
  have h3 := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
  have h4 := measureReal_union_le (μ := colP (Idx K) β) {y | total β K y ≠ 0}
    ((fun y t => y (Equiv.swap i₀ j₀ t)) ⁻¹' {y | total β K y ≠ 0})
  have h5 := hr.measureReal_preimage hm.nullMeasurableSet
  rw [← measureReal_def, ← measureReal_def, hH] at h3
  linarith

/-- The colourings for which each count at least doubles from one level to the next. -/
def Balanced (K : ℕ) : Set (Idx K → Bool) :=
  {y | ∀ c s n, 2 * cnt y c s n ≤ cnt y c s (n + 1)}

theorem measurableSet_balanced : MeasurableSet (Balanced K) := by
  have hm : ∀ c s n, Measurable fun y : Idx K → Bool => cnt y c s n := by
    intro c s n
    simp_rw [cnt, Finset.card_filter]
    exact Finset.measurable_sum _ fun k _ =>
      (measurable_of_countable fun b : Bool => if b = c then 1 else 0).comp (measurable_pi_apply _)
  simp only [Balanced, ofPred_forall]
  exact .iInter fun c => .iInter fun s => .iInter fun n =>
    measurableSet_le ((hm c s n).const_mul 2) (hm c s (n + 1))

theorem cnt_true_add_false (y : Idx K → Bool) (s : Bool) (n : ℕ) :
    cnt y true s n + cnt y false s n = K * 3 ^ n := by
  have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (K * 3 ^ n))))
    (fun k => y ⟨n, s, k⟩ = true)
  simpa [cnt] using this

omit [IsProbabilityMeasure β] in
theorem sum_score (y : Idx K → Bool) (s : Bool) (n : ℕ) :
    ∑ k : Fin (K * 3 ^ n), score β ⟨n, s, k⟩ y =
      (cnt y true s n - β.real {true} * (K * 3 ^ n)) / √(β.real {true} * β.real {false}) := by
  simp only [score, centred]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, cnt]
  push_cast
  ring

/-- The counts of level `n` and sign `s` fail to double with small probability. -/
theorem measure_level (h : 0 < β.real {true} * β.real {false}) (hK : 0 < K) (s : Bool) (n : ℕ)
    {m : ℝ} (hm : 0 < m) (hm1 : m ≤ β.real {true}) (hm2 : m ≤ β.real {false}) :
    (colP (Idx K) β).real {y | ∃ c, cnt y c s (n + 1) < 2 * cnt y c s n} ≤
      7 / (m ^ 2 * K) * (1 / 3) ^ n := by
  let e : Fin (K * 3 ^ (n + 1)) ⊕ Fin (K * 3 ^ n) → Idx K :=
    Sum.elim (fun k => ⟨n + 1, s, k⟩) (fun k => ⟨n, s, k⟩)
  have he : Function.Injective e := by
    rintro (k | k) (j | j) hkj <;> simp_all [e]
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hε : 0 < m * (K * 3 ^ n) := by positivity
  have hcheb := measure_ge_le β h he (Sum.elim (fun _ => 1) (fun _ => -2)) hε
  have hsum : ∑ q : Fin (K * 3 ^ (n + 1)) ⊕ Fin (K * 3 ^ n),
      (Sum.elim (fun _ => 1) (fun _ => -2) q : ℝ) ^ 2 = 7 * (K * 3 ^ n) := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    ring
  rw [hsum] at hcheb
  refine (measureReal_mono ?_).trans (hcheb.trans_eq ?_)
  · rintro y ⟨c, hc⟩
    change m * (K * 3 ^ n) ≤ |∑ q, _|
    have hσ := Real.sqrt_pos.2 h
    have hadd := real_add β
    have hσ1 : √(β.real {true} * β.real {false}) ≤ 1 := by
      rw [Real.sqrt_le_one]
      have := measureReal_nonneg (μ := β) (s := {true})
      nlinarith
    have hval : ∑ q, Sum.elim (fun _ => 1) (fun _ => -2) q * score β (e q) y =
        (cnt y true s (n + 1) - 2 * cnt y true s n - β.real {true} * (K * 3 ^ n)) /
          √(β.real {true} * β.real {false}) := by
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, one_mul, ← Finset.mul_sum, e]
      rw [sum_score, sum_score]
      ring
    rw [hval, abs_div, abs_of_pos hσ, le_div_iff₀ hσ]
    refine (mul_le_of_le_one_right hε.le hσ1).trans ?_
    have t1 : (cnt y true s n + cnt y false s n : ℝ) = K * 3 ^ n := by
      exact_mod_cast cnt_true_add_false y s n
    have t2 : (cnt y true s (n + 1) + cnt y false s (n + 1) : ℝ) = 3 * (K * 3 ^ n) := by
      have := cnt_true_add_false y s (n + 1)
      rw [pow_succ] at this
      have : (cnt y true s (n + 1) + cnt y false s (n + 1) : ℝ) = K * (3 ^ n * 3) := by
        exact_mod_cast this
      rw [this]; ring
    have hN : (0 : ℝ) < K * 3 ^ n := by positivity
    have hc' : (cnt y c s (n + 1) : ℝ) < 2 * cnt y c s n := by exact_mod_cast hc
    rw [le_abs]
    cases c with
    | true =>
      right
      have := mul_le_mul_of_nonneg_right hm1 hN.le
      linarith
    | false =>
      left
      have := mul_le_mul_of_nonneg_right hm2 hN.le
      have h9 : β.real {false} * (K * 3 ^ n) = K * 3 ^ n - β.real {true} * (K * 3 ^ n) := by
        rw [show β.real {false} = 1 - β.real {true} by linarith]; ring
      linarith
  · rw [div_pow, one_pow]
    field_simp

theorem measure_not_balanced (h : 0 < β.real {true} * β.real {false}) (hK : 0 < K)
    {m : ℝ} (hm : 0 < m) (hm1 : m ≤ β.real {true}) (hm2 : m ≤ β.real {false}) :
    (colP (Idx K) β).real (Balanced K)ᶜ ≤ 21 / (m ^ 2 * K) := by
  let B : ℕ × Bool → Set (Idx K → Bool) := fun p =>
    {y | ∃ c, cnt y c p.2 (p.1 + 1) < 2 * cnt y c p.2 p.1}
  have hsub : (Balanced K)ᶜ ⊆ ⋃ p, B p := by
    intro y hy
    simp only [Balanced, mem_compl_iff, mem_ofPred_eq, not_forall, not_le] at hy
    obtain ⟨c, s, n, hy⟩ := hy
    exact mem_iUnion.2 ⟨(n, s), c, hy⟩
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hsumm : HasSum (fun p : ℕ × Bool => 7 / (m ^ 2 * K) * (1 / 3 : ℝ) ^ p.1)
      (21 / (m ^ 2 * K)) := by
    have hg := (hasSum_geometric_of_lt_one (r := (1 / 3 : ℝ)) (by norm_num)
      (by norm_num)).mul_left (7 / (m ^ 2 * K))
    have h1 := hasSum_fintype fun _ : Bool => (1 : ℝ)
    have h2 := hg.mul h1 (hg.summable.mul_of_nonneg h1.summable (fun n => by positivity)
      fun _ => zero_le_one)
    convert h2 using 1
    · funext p; simp
    · simp; ring
  rw [measureReal_def]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ?_)
  rw [← hsumm.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun p => by positivity) hsumm.summable]
  refine ENNReal.tsum_le_tsum fun p => ?_
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal (measure_level β h hK p.2 p.1 hm hm1 hm2)

/-- Lemma 1, with `Balanced K` in place of the set `A`. -/
theorem measure_positive (h : 0 < β.real {true} * β.real {false}) (hK : 0 < K)
    (hB : (colP (Idx K) β).real (Balanced K)ᶜ < β.real {true} * β.real {false} / 2) :
    colP (Idx K) β ({y | 0 < total β K y} ∩ Balanced K) ≠ 0 := by
  intro h0
  have hflip := measurePreserving_reindex β (flip K).injective
  have h1 := hflip.quasiMeasurePreserving.preimage_null h0
  have hsub : ({y | total β K y ≠ 0} : Set (Idx K → Bool)) ≤ᵐ[colP (Idx K) β]
      (Balanced K)ᶜ := by
    filter_upwards [total_flip (K := K) β h, measure_eq_zero_iff_ae_notMem.1 h0,
      measure_eq_zero_iff_ae_notMem.1 h1] with y hy1 hy2 hy3 hne hbal
    rcases lt_or_gt_of_ne (show total β K y ≠ 0 from hne) with hlt | hgt
    · refine hy3 ⟨?_, fun c s n => hbal c (!s) n⟩
      change 0 < total β K fun t => y (flip K t)
      rw [hy1]; linarith
    · exact hy2 ⟨hgt, hbal⟩
  have h2 := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
  rw [← measureReal_def, ← measureReal_def] at h2
  have h3 := pq_le_measure_total_ne_zero β h hK
  linarith

/-- The events `E = {W > 0}` and `G = Balanced K` for a suitable `K`. -/
theorem exists_events (h : 0 < β.real {true} * β.real {false}) :
    ∃ (K : ℕ) (E G : Set (Idx K → Bool)), MeasurableSet E ∧ MeasurableSet G ∧
      colP (Idx K) β (E ∩ G) ≠ 0 ∧ ∀ y ∈ G, Rotatable β E y := by
  have hp : 0 < β.real {true} := lt_of_le_of_ne measureReal_nonneg (left_ne_zero_of_mul h.ne').symm
  have hq : 0 < β.real {false} :=
    lt_of_le_of_ne measureReal_nonneg (right_ne_zero_of_mul h.ne').symm
  set m := min (β.real {true}) (β.real {false}) with hm
  have hm0 : 0 < m := lt_min hp hq
  obtain ⟨K, hK⟩ := exists_nat_gt (42 / (m ^ 2 * (β.real {true} * β.real {false})))
  have hK' : (0 : ℝ) < K := lt_trans (by positivity) hK
  have hK0 : 0 < K := by exact_mod_cast hK'
  refine ⟨K, {y | 0 < total β K y}, Balanced K, ?_, measurableSet_balanced, ?_, ?_⟩
  · exact (Lp.stronglyMeasurable _).measurable measurableSet_Ioi
  · refine measure_positive β h hK0 ((measure_not_balanced β h hK0 hm0 (min_le_left _ _)
      (min_le_right _ _)).trans_lt ?_)
    rw [div_lt_iff₀ (by positivity)] at hK ⊢
    linarith
  · intro y hy
    obtain ⟨g, hg3, hgy, hgw⟩ := exists_perm y hy
    refine ⟨g, Equiv.ext hg3, funext hgy, ?_⟩
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [total_rotation β h g hg3 hgw] with z hz
    rintro ⟨h1, h2, h3⟩
    change 0 < total β K z at h1
    change 0 < total β K _ at h2 h3
    linarith

end Estimate

/-! ### The theorem -/

/-- The contradiction from the properties of `φ` on the measurable sets of the product
σ-algebra. The sets `φ E` need not be measurable for the product σ-algebra; this covers the
completed measure as well. -/
theorem no_invariant_map {Z I : Type*} [MeasurableSpace Z] [Infinite I] (ν : Measure Z)
    [IsProbabilityMeasure ν] {C : Set Z} (hC : MeasurableSet C) (h0 : 0 < ν C) (h1 : ν C < 1)
    (φ : Set (I → Z) → Set (I → Z)) (hempty : φ ∅ = ∅)
    (hinter : ∀ E F, MeasurableSet E → MeasurableSet F → φ (E ∩ F) = φ E ∩ φ F)
    (hcongr : ∀ E F, MeasurableSet E → MeasurableSet F →
      (Measure.infinitePi fun _ : I => ν) (symmDiff E F) = 0 → φ E = φ F)
    (hae : ∀ E, MeasurableSet E → (Measure.infinitePi fun _ : I => ν) (symmDiff E (φ E)) = 0)
    (hinv : ∀ g : Equiv.Perm I, g ^ 3 = 1 → InvariantUnder φ (permAct g)) : False := by
  have hcoin := measurable_coin hC
  have : IsProbabilityMeasure (ν.map (coin C)) :=
    (Measure.isProbabilityMeasure_map_iff hcoin.aemeasurable).2 inferInstance
  have h1' : ν Cᶜ ≠ 0 := by
    rw [Ne, prob_compl_eq_zero_iff hC]; exact h1.ne
  have hpos : 0 < (ν.map (coin C)).real {true} * (ν.map (coin C)).real {false} := by
    rw [measureReal_def, measureReal_def, coin_true ν hC, coin_false ν hC]
    exact mul_pos (ENNReal.toReal_pos h0.ne' (measure_ne_top _ _))
      (ENNReal.toReal_pos h1' (measure_ne_top _ _))
  obtain ⟨K, E, G, hE, hG, hEG, hrot⟩ := exists_events (ν.map (coin C)) hpos
  obtain ⟨e₁⟩ := nonempty_embedding_nat (Idx K)
  exact transfer ν hC h0.ne' h1' (e₁.trans (Infinite.natEmbedding I)) hE hG hEG hrot
    φ hempty hinter hcongr hae hinv

/-- **Theorem.** If some event of the probability measure `ν` has probability strictly between `0`
and `1` and `I` is infinite, then no lower density for the product measure on `I → Z` is invariant
under all permutations `g` of `I` with `g ^ 3 = 1`. -/
theorem no_invariant_lowerDensity {Z I : Type*} [MeasurableSpace Z] [Infinite I]
    (ν : Measure Z) [IsProbabilityMeasure ν]
    (hν : ∃ C, MeasurableSet C ∧ 0 < ν C ∧ ν C < 1) :
    ¬ ∃ φ : Set (I → Z) → Set (I → Z),
      IsLowerDensity (Measure.infinitePi fun _ : I => ν) φ ∧
        ∀ g : Equiv.Perm I, g ^ 3 = 1 → InvariantUnder φ (permAct g) := by
  obtain ⟨C, hC, h0, h1⟩ := hν
  rintro ⟨φ, hφ, hinv⟩
  exact no_invariant_map ν hC h0 h1 φ hφ.empty hφ.inter hφ.congr hφ.ae_eq hinv

/-- The theorem for the completed product measure. -/
theorem no_invariant_lowerDensity_completion {Z I : Type*} [MeasurableSpace Z] [Infinite I]
    (ν : Measure Z) [IsProbabilityMeasure ν]
    (hν : ∃ C, MeasurableSet C ∧ 0 < ν C ∧ ν C < 1) :
    ¬ ∃ φ : Set (NullMeasurableSpace (I → Z) (Measure.infinitePi fun _ : I => ν)) →
        Set (NullMeasurableSpace (I → Z) (Measure.infinitePi fun _ : I => ν)),
      IsLowerDensity (Measure.infinitePi fun _ : I => ν).completion φ ∧
        ∀ g : Equiv.Perm I, g ^ 3 = 1 → InvariantUnder φ (permAct g) := by
  obtain ⟨C, hC, h0, h1⟩ := hν
  rintro ⟨φ, hφ, hinv⟩
  have hm : ∀ {E : Set (I → Z)}, MeasurableSet E →
      NullMeasurableSet E (Measure.infinitePi fun _ : I => ν) := fun h => h.nullMeasurableSet
  exact no_invariant_map ν hC h0 h1 φ hφ.empty (fun E F hE hF => hφ.inter E F (hm hE) (hm hF))
    (fun E F hE hF h => hφ.congr E F (hm hE) (hm hF) h) (fun E hE => hφ.ae_eq E (hm hE))
    fun g hg E hE => hinv g hg E (hm hE)

/-- The fair coin. -/
noncomputable def fairCoin : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

instance : IsProbabilityMeasure fairCoin := by
  refine ⟨?_⟩
  simp [fairCoin, ENNReal.inv_two_add_inv_two]

theorem fairCoin_apply (b : Bool) : fairCoin {b} = 1 / 2 := by
  cases b <;> simp [fairCoin]

theorem fairCoin_nontrivial : ∃ C, MeasurableSet C ∧ 0 < fairCoin C ∧ fairCoin C < 1 :=
  ⟨{true}, measurableSet_singleton _, by rw [fairCoin_apply]; simp,
    by rw [fairCoin_apply]; simp [ENNReal.inv_lt_one]⟩

/-- **Fremlin's question** (346Z(b), Problem EV): the usual (completed) measure on `{0,1}^ℕ` has no
lower density that is invariant under all permutations of the coordinates. -/
theorem fremlin_question :
    ¬ ∃ φ : Set (NullMeasurableSpace (ℕ → Bool) (Measure.infinitePi fun _ : ℕ => fairCoin)) →
        Set (NullMeasurableSpace (ℕ → Bool) (Measure.infinitePi fun _ : ℕ => fairCoin)),
      IsLowerDensity (Measure.infinitePi fun _ : ℕ => fairCoin).completion φ ∧
        ∀ g : Equiv.Perm ℕ, InvariantUnder φ (permAct g) := by
  rintro ⟨φ, hφ, hinv⟩
  exact no_invariant_lowerDensity_completion fairCoin fairCoin_nontrivial
    ⟨φ, hφ, fun g _ => hinv g⟩

/-- The same for the product measure on the product σ-algebra, without completion. -/
theorem fremlin_question_borel :
    ¬ ∃ φ : Set (ℕ → Bool) → Set (ℕ → Bool),
      IsLowerDensity (Measure.infinitePi fun _ : ℕ => fairCoin) φ ∧
        ∀ g : Equiv.Perm ℕ, InvariantUnder φ (permAct g) := by
  rintro ⟨φ, hφ, hinv⟩
  exact no_invariant_lowerDensity fairCoin fairCoin_nontrivial ⟨φ, hφ, fun g _ => hinv g⟩

/-! ### Linear liftings -/

/-- `ρ` is a linear lifting: a positive linear map from `L^∞(μ)` to functions that selects a
measurable representative of every class and maps `1` to `1`. It is written as a map on
representatives that depends only on the class (`congr`). Its values on functions outside `L^∞` are
not restricted. -/
structure IsLinearLifting {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (ρ : (X → ℝ) → X → ℝ) : Prop where
  measurable : ∀ f, MemLp f ∞ μ → Measurable (ρ f)
  ae_eq : ∀ f, MemLp f ∞ μ → ρ f =ᵐ[μ] f
  congr : ∀ f h, MemLp f ∞ μ → MemLp h ∞ μ → f =ᵐ[μ] h → ρ f = ρ h
  add : ∀ f h, MemLp f ∞ μ → MemLp h ∞ μ → ρ (f + h) = ρ f + ρ h
  smul : ∀ (a : ℝ) f, MemLp f ∞ μ → ρ (a • f) = a • ρ f
  nonneg : ∀ f, MemLp f ∞ μ → 0 ≤ᵐ[μ] f → 0 ≤ ρ f
  one : ρ 1 = 1

/-- `ρ` commutes with the action `f ↦ f ∘ T⁻¹` on functions. -/
def FunInvariantUnder {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (ρ : (X → ℝ) → X → ℝ) (T : Equiv.Perm X) : Prop :=
  ∀ f, MemLp f ∞ μ → ρ (f ∘ T.symm) = ρ f ∘ T.symm

/-- The set map `E ↦ {x | ρ(χ E)(x) = 1}` of Remark 2. -/
def densityOf {X : Type*} (ρ : (X → ℝ) → X → ℝ) (E : Set X) : Set X :=
  {x | ρ (E.indicator 1) x = 1}

theorem memLp_indicator_one {X : Type*} [MeasurableSpace X] (μ : Measure X) {E : Set X}
    (hE : MeasurableSet E) : MemLp (E.indicator (1 : X → ℝ)) ∞ μ :=
  (memLp_top_const (1 : ℝ)).indicator hE.nullMeasurableSet

theorem IsLinearLifting.mono {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {ρ : (X → ℝ) → X → ℝ} (h : IsLinearLifting μ ρ) {f k : X → ℝ} (hf : MemLp f ∞ μ)
    (hk : MemLp k ∞ μ) (hfk : f ≤ k) : ρ f ≤ ρ k := by
  have h1 := h.nonneg (k + (-1 : ℝ) • f) (hk.add (hf.const_smul _))
    (.of_forall fun x => by simpa using hfk x)
  rw [h.add _ _ hk (hf.const_smul _), h.smul _ _ hf] at h1
  intro x
  have := h1 x
  simp only [Pi.zero_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
  linarith

/-- Remark 2: a linear lifting gives a lower density. -/
theorem IsLinearLifting.isLowerDensity {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {ρ : (X → ℝ) → X → ℝ} (h : IsLinearLifting μ ρ) : IsLowerDensity μ (densityOf ρ) := by
  have hone : MemLp (1 : X → ℝ) ∞ μ := memLp_top_const (1 : ℝ)
  have hle : ∀ E, MeasurableSet E → ρ (E.indicator 1) ≤ 1 := by
    intro E hE
    have := h.mono (memLp_indicator_one μ hE) hone (indicator_le_self' fun _ _ => zero_le_one)
    rwa [h.one] at this
  have hmono : ∀ E F, MeasurableSet E → MeasurableSet F → E ⊆ F →
      ρ (E.indicator 1) ≤ ρ (F.indicator 1) := fun E F hE hF hEF =>
    h.mono (memLp_indicator_one μ hE) (memLp_indicator_one μ hF)
      (indicator_le_indicator_of_subset hEF fun _ => zero_le_one)
  refine ⟨fun E hE => ?_, ?_, fun E F hE hF => ?_, fun E F hE hF hEF => ?_, fun E hE => ?_⟩
  · exact h.measurable _ (memLp_indicator_one μ hE) (measurableSet_singleton 1)
  · have h0 : ρ 0 = 0 := by simpa using h.smul 0 1 hone
    ext x
    simp only [densityOf, indicator_empty, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rw [show (fun _ : X => (0 : ℝ)) = 0 from rfl, h0]
    exact zero_ne_one
  · have hI := memLp_indicator_one μ (hE.inter hF)
    have hU := memLp_indicator_one μ (hE.union hF)
    have hadd : ρ (E.indicator 1) + ρ (F.indicator 1) =
        ρ ((E ∩ F).indicator 1) + ρ ((E ∪ F).indicator 1) := by
      rw [← h.add _ _ (memLp_indicator_one μ hE) (memLp_indicator_one μ hF), ← h.add _ _ hI hU,
        add_comm ((E ∩ F).indicator _), indicator_union_add_inter]
    ext x
    have e1 := congrFun hadd x
    have e2 := hle _ (hE.union hF) x
    have e3 := hle _ hE x
    have e4 := hle _ hF x
    have e5 := hmono _ _ (hE.inter hF) hE inter_subset_left x
    have e6 := hmono _ _ (hE.inter hF) hF inter_subset_right x
    simp only [Pi.add_apply, Pi.one_apply] at e1 e2 e3 e4
    simp only [densityOf, mem_ofPred_eq, mem_inter_iff]
    constructor
    · intro hx
      constructor <;> linarith
    · rintro ⟨h1, h2⟩
      linarith [hle _ (hE.inter hF) x, show (1 : X → ℝ) x = 1 from rfl]
  · have : E.indicator (1 : X → ℝ) =ᵐ[μ] F.indicator 1 :=
      indicator_ae_eq_of_ae_eq_set (measure_symmDiff_eq_zero_iff.1 hEF)
    rw [densityOf, densityOf,
      h.congr _ _ (memLp_indicator_one μ hE) (memLp_indicator_one μ hF) this]
  · rw [measure_symmDiff_eq_zero_iff]
    filter_upwards [h.ae_eq _ (memLp_indicator_one μ hE)] with x hx
    refine propext ?_
    change x ∈ E ↔ ρ (E.indicator 1) x = 1
    rw [hx]
    by_cases hxE : x ∈ E <;> simp [hxE]

theorem invariantUnder_densityOf {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {ρ : (X → ℝ) → X → ℝ} {T : Equiv.Perm X} (h : FunInvariantUnder μ ρ T) :
    InvariantUnder (densityOf ρ) T := by
  intro E hE
  have h1 : (T '' E).indicator (1 : X → ℝ) = E.indicator 1 ∘ T.symm := by
    funext x
    rw [T.image_eq_preimage_symm]
    rfl
  ext x
  rw [T.image_eq_preimage_symm (densityOf ρ E)]
  simp only [densityOf, mem_ofPred_eq, mem_preimage, h1, h _ (memLp_indicator_one μ hE),
    Function.comp]

/-- `permAct` as a homomorphism into the permutations of `I → Z`. -/
def permHom (I Z : Type*) : Equiv.Perm I →* Equiv.Perm (I → Z) where
  toFun g := ⟨permAct g, permAct g⁻¹, fun x => by funext i; simp [permAct],
    fun x => by funext i; simp [permAct]⟩
  map_one' := by ext x i; simp [permAct]
  map_mul' g h := by ext x i; simp [permAct]

/-- Remark 2: no linear lifting is invariant under all permutations `g` with `g ^ 3 = 1`. -/
theorem no_invariant_linearLifting {Z I : Type*} [MeasurableSpace Z] [Infinite I]
    (ν : Measure Z) [IsProbabilityMeasure ν]
    (hν : ∃ C, MeasurableSet C ∧ 0 < ν C ∧ ν C < 1) :
    ¬ ∃ ρ : ((I → Z) → ℝ) → (I → Z) → ℝ,
      IsLinearLifting (Measure.infinitePi fun _ : I => ν) ρ ∧
        ∀ g : Equiv.Perm I, g ^ 3 = 1 →
          FunInvariantUnder (Measure.infinitePi fun _ : I => ν) ρ (permHom I Z g) := by
  rintro ⟨ρ, hρ, hinv⟩
  exact no_invariant_lowerDensity ν hν
    ⟨densityOf ρ, hρ.isLowerDensity, fun g hg => invariantUnder_densityOf (hinv g hg)⟩

/-- Remark 2 for the completed product measure. -/
theorem no_invariant_linearLifting_completion {Z I : Type*} [MeasurableSpace Z] [Infinite I]
    (ν : Measure Z) [IsProbabilityMeasure ν]
    (hν : ∃ C, MeasurableSet C ∧ 0 < ν C ∧ ν C < 1) :
    ¬ ∃ ρ : (NullMeasurableSpace (I → Z) (Measure.infinitePi fun _ : I => ν) → ℝ) →
        NullMeasurableSpace (I → Z) (Measure.infinitePi fun _ : I => ν) → ℝ,
      IsLinearLifting (Measure.infinitePi fun _ : I => ν).completion ρ ∧
        ∀ g : Equiv.Perm I, g ^ 3 = 1 →
          FunInvariantUnder (Measure.infinitePi fun _ : I => ν).completion ρ
            (permHom I Z g) := by
  rintro ⟨ρ, hρ, hinv⟩
  exact no_invariant_lowerDensity_completion ν hν
    ⟨densityOf ρ, hρ.isLowerDensity, fun g hg => invariantUnder_densityOf (hinv g hg)⟩

/-! ### Countable groups -/

/-- The set map `E ↦ ⋂ g, g φ₀(g⁻¹ E)` of Remark 3. -/
def invariantCore {X Γ : Type*} [Group Γ] (T : Γ →* Equiv.Perm X) (φ₀ : Set X → Set X)
    (E : Set X) : Set X := ⋂ g : Γ, T g '' φ₀ (T g⁻¹ '' E)

theorem mem_invariantCore {X Γ : Type*} [Group Γ] (T : Γ →* Equiv.Perm X)
    (φ₀ : Set X → Set X) (E : Set X) (x : X) :
    x ∈ invariantCore T φ₀ E ↔ ∀ g, T g⁻¹ x ∈ φ₀ (T g ⁻¹' E) := by
  have h : ∀ (g : Γ) (A : Set X), T g '' A = T g⁻¹ ⁻¹' A := by
    intro g A
    rw [(T g).image_eq_preimage_symm, map_inv]; rfl
  simp only [invariantCore, mem_iInter, h, inv_inv, mem_preimage]

/-- Remark 3 for a countable group of measure-preserving bijections, given a lower density `φ₀`. -/
theorem isLowerDensity_invariantCore {X Γ : Type*} [MeasurableSpace X] {μ : Measure X}
    [Group Γ] [Countable Γ] (T : Γ →* Equiv.Perm X) (hT : ∀ g, MeasurePreserving (T g) μ μ)
    {φ₀ : Set X → Set X} (h : IsLowerDensity μ φ₀) :
    IsLowerDensity μ (invariantCore T φ₀) ∧ ∀ g, InvariantUnder (invariantCore T φ₀) (T g) := by
  have hm : ∀ g {E : Set X}, MeasurableSet E → MeasurableSet (T g ⁻¹' E) :=
    fun g E hE => (hT g).measurable hE
  refine ⟨⟨fun E hE => ?_, ?_, fun E F hE hF => ?_, fun E F hE hF hEF => ?_, fun E hE => ?_⟩,
    fun k E hE => ?_⟩
  · have : invariantCore T φ₀ E = ⋂ g, T g⁻¹ ⁻¹' φ₀ (T g ⁻¹' E) := by
      ext x; simp [mem_invariantCore]
    rw [this]
    exact .iInter fun g => hm _ (h.measurable _ (hm g hE))
  · ext x
    simp [mem_invariantCore, h.empty]
  · ext x
    simp only [mem_invariantCore, mem_inter_iff, preimage_inter, h.inter _ _ (hm _ hE) (hm _ hF),
      forall_and]
  · ext x
    have : ∀ g, φ₀ (T g ⁻¹' E) = φ₀ (T g ⁻¹' F) := fun g => by
      refine h.congr _ _ (hm g hE) (hm g hF) ?_
      rw [← preimage_symmDiff]
      exact (hT g).quasiMeasurePreserving.preimage_null hEF
    simp only [mem_invariantCore, this]
  · rw [measure_symmDiff_eq_zero_iff]
    have : ∀ᵐ x ∂μ, ∀ g, (T g⁻¹ x ∈ T g ⁻¹' E ↔ T g⁻¹ x ∈ φ₀ (T g ⁻¹' E)) := by
      rw [ae_all_iff]
      intro g
      refine (hT g⁻¹).quasiMeasurePreserving.ae
        (p := fun x => x ∈ T g ⁻¹' E ↔ x ∈ φ₀ (T g ⁻¹' E)) ?_
      filter_upwards [measure_symmDiff_eq_zero_iff.1 (h.ae_eq _ (hm g hE))] with x hx
      exact iff_of_eq hx
    filter_upwards [this] with x hx
    refine propext ?_
    rw [mem_invariantCore]
    have h1 : ∀ g, T g (T g⁻¹ x) = x := fun g => by
      rw [map_inv]; exact (T g).apply_symm_apply x
    exact ⟨fun hxE g => (hx g).1 (by rwa [mem_preimage, h1]),
      fun hall => by simpa only [mem_preimage, h1] using (hx 1).2 (hall 1)⟩
  · ext x
    rw [(T k).image_eq_preimage_symm (invariantCore T φ₀ E), mem_preimage, mem_invariantCore,
      mem_invariantCore]
    have h1 : ∀ g, T g ⁻¹' (T k '' E) = T (k⁻¹ * g) ⁻¹' E := by
      intro g
      rw [(T k).image_eq_preimage_symm, map_mul, map_inv]; rfl
    have h2 : ∀ g, T g⁻¹ x = T (k⁻¹ * g)⁻¹ ((T k).symm x) := by
      intro g
      have : (T k).symm x = T k⁻¹ x := by rw [map_inv]; rfl
      rw [this, ← Equiv.Perm.mul_apply, ← map_mul]
      congr 2; group
    simp only [h1, h2]
    exact (Equiv.mulLeft k⁻¹).forall_congr_right
      (q := fun g => T g⁻¹ ((T k).symm x) ∈ φ₀ (T g ⁻¹' E))

theorem measurePreserving_permHom {Z I : Type*} [MeasurableSpace Z] (ν : Measure Z)
    [IsProbabilityMeasure ν] (g : Equiv.Perm I) :
    MeasurePreserving (permHom I Z g) (Measure.infinitePi fun _ => ν)
      (Measure.infinitePi fun _ => ν) :=
  measurePreserving_reindex ν (g⁻¹).injective

theorem measurePreserving_completion {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X → X}
    (h : MeasurePreserving T μ μ) :
    @MeasurePreserving (NullMeasurableSpace X μ) (NullMeasurableSpace X μ) _ _ T
      μ.completion μ.completion := by
  have hm : @Measurable (NullMeasurableSpace X μ) (NullMeasurableSpace X μ) _ _ T :=
    fun s hs => NullMeasurableSet.preimage hs h.quasiMeasurePreserving
  refine ⟨hm, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply hm hs]
  exact h.measure_preimage hs

/-- Remark 3 for a countable group of permutations of the coordinates. The existence of some lower
density is a hypothesis. -/
theorem exists_invariant_of_countable {Z I : Type*} [MeasurableSpace Z] (ν : Measure Z)
    [IsProbabilityMeasure ν] (Γ : Subgroup (Equiv.Perm I)) [Countable Γ]
    (h : ∃ φ₀, IsLowerDensity (Measure.infinitePi fun _ : I => ν) φ₀) :
    ∃ φ, IsLowerDensity (Measure.infinitePi fun _ : I => ν) φ ∧
      ∀ g ∈ Γ, InvariantUnder φ (permAct g) := by
  obtain ⟨φ₀, hφ₀⟩ := h
  obtain ⟨h1, h2⟩ := isLowerDensity_invariantCore ((permHom I Z).comp Γ.subtype)
    (fun g => measurePreserving_permHom ν g.1) hφ₀
  exact ⟨_, h1, fun g hg => h2 ⟨g, hg⟩⟩

/-- Remark 3 for the completed product measure. -/
theorem exists_invariant_of_countable_completion {Z I : Type*} [MeasurableSpace Z]
    (ν : Measure Z) [IsProbabilityMeasure ν] (Γ : Subgroup (Equiv.Perm I)) [Countable Γ]
    (h : ∃ φ₀, IsLowerDensity (Measure.infinitePi fun _ : I => ν).completion φ₀) :
    ∃ φ, IsLowerDensity (Measure.infinitePi fun _ : I => ν).completion φ ∧
      ∀ g ∈ Γ, InvariantUnder φ (permAct g) := by
  obtain ⟨φ₀, hφ₀⟩ := h
  obtain ⟨h1, h2⟩ := isLowerDensity_invariantCore
    (X := NullMeasurableSpace (I → Z) (Measure.infinitePi fun _ : I => ν))
    ((permHom I Z).comp Γ.subtype)
    (fun g => measurePreserving_completion (measurePreserving_permHom ν g.1)) hφ₀
  exact ⟨_, h1, fun g hg => h2 ⟨g, hg⟩⟩

/-! ### Existence of lower densities -/

/-- The share of the measure of the cell of `x` in the `n`-th countable partition that lies
in `E`. -/
noncomputable def cellShare {X : Type*} [MeasurableSpace X] [MeasurableSpace.CountablyGenerated X]
    (μ : Measure X) (E : Set X) (n : ℕ) (x : X) : ℝ :=
  (μ (MeasurableSpace.countablePartitionSet n x ∩ E) /
    μ (MeasurableSpace.countablePartitionSet n x)).toReal

/-- The points at which `E` has density `1` along the countable partitions. -/
def cellDensity {X : Type*} [MeasurableSpace X] [MeasurableSpace.CountablyGenerated X]
    (μ : Measure X) (E : Set X) : Set X :=
  {x | Filter.Tendsto (fun n => cellShare μ E n x) Filter.atTop (nhds 1)}

/-- `μ` restricted to `E`, as a constant kernel into `X × Unit`. -/
noncomputable def cellKernel {X : Type*} [MeasurableSpace X] (μ : Measure X) (E : Set X) :
    ProbabilityTheory.Kernel Unit (X × Unit) :=
  ProbabilityTheory.Kernel.const Unit ((μ.restrict E).map fun x => (x, ()))

theorem cellKernel_apply {X : Type*} [MeasurableSpace X] (μ : Measure X) (E : Set X) {A : Set X}
    (hA : MeasurableSet A) : cellKernel μ E () (A ×ˢ univ) = μ (A ∩ E) := by
  rw [cellKernel, ProbabilityTheory.Kernel.const_apply,
    Measure.map_apply (by fun_prop) (hA.prod .univ), ← Measure.restrict_apply hA]
  congr 1; ext x; simp

/-- Lévy's theorem for the countable partitions: the shares converge to the indicator. -/
theorem tendsto_cellShare {X : Type*} [MeasurableSpace X] [MeasurableSpace.CountablyGenerated X]
    (μ : Measure X) [IsFiniteMeasure μ] {E : Set X} (hE : MeasurableSet E) :
    ∀ᵐ x ∂μ, Filter.Tendsto (fun n => cellShare μ E n x) Filter.atTop
      (nhds (E.indicator 1 x)) := by
  set ν : ProbabilityTheory.Kernel Unit X := ProbabilityTheory.Kernel.const Unit μ with hν
  have hν' : ν () = μ := rfl
  have hle : ProbabilityTheory.Kernel.fst (cellKernel μ E) ≤ ν := by
    rintro ⟨⟩
    refine Measure.le_iff.2 fun s hs => ?_
    rw [ProbabilityTheory.Kernel.fst_apply' _ _ hs, hν',
      show {p : X × Unit | p.1 ∈ s} = s ×ˢ univ by ext; simp, cellKernel_apply μ E hs]
    exact measure_mono inter_subset_left
  have hproc : ∀ n x, ProbabilityTheory.Kernel.densityProcess (cellKernel μ E) ν n () x univ =
      cellShare μ E n x := fun n x => by
    rw [ProbabilityTheory.Kernel.densityProcess,
      cellKernel_apply μ E (MeasurableSpace.measurableSet_countablePartitionSet n x), hν', cellShare]
  have h1 : (fun x => ProbabilityTheory.Kernel.density (cellKernel μ E) ν () x univ) =ᵐ[μ]
      E.indicator 1 := by
    refine Integrable.ae_eq_of_forall_setIntegral_eq _ _
      (ProbabilityTheory.Kernel.integrable_density hle () .univ)
      ((integrable_const (1 : ℝ)).indicator hE) fun A hA _ => ?_
    have h2 := ProbabilityTheory.Kernel.setIntegral_density hle () .univ hA
    rw [hν'] at h2
    rw [h2, measureReal_def, cellKernel_apply μ E hA, setIntegral_indicator hE]
    simp [measureReal_def]
  filter_upwards [h1, ProbabilityTheory.Kernel.tendsto_densityProcess_limitProcess hle () .univ,
    ProbabilityTheory.Kernel.density_ae_eq_limitProcess hle () .univ] with x hx1 hx2 hx3
  rw [← hx3, hx1] at hx2
  simpa only [hproc] using hx2

/-- Every finite measure on a countably generated σ-algebra has a lower density. -/
theorem isLowerDensity_cellDensity {X : Type*} [MeasurableSpace X]
    [MeasurableSpace.CountablyGenerated X] (μ : Measure X) [IsFiniteMeasure μ] :
    IsLowerDensity μ (cellDensity μ) := by
  have hfin : ∀ E n x, μ (MeasurableSpace.countablePartitionSet n x ∩ E) /
      μ (MeasurableSpace.countablePartitionSet n x) ≤ 1 := fun E n x =>
    ENNReal.div_le_of_le_mul (by rw [one_mul]; exact measure_mono inter_subset_left)
  have hone : ∀ E n x, cellShare μ E n x ≤ 1 := fun E n x =>
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hfin E n x)
  have hmono : ∀ {E F : Set X}, E ⊆ F → ∀ n x, cellShare μ E n x ≤ cellShare μ F n x :=
    fun h n x => ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (hfin _ n x))
      (ENNReal.div_le_div_right (measure_mono (inter_subset_inter_right _ h)) _)
  refine ⟨fun E hE => ?_, ?_, fun E F hE hF => ?_, fun E F hE hF hEF => ?_, fun E hE => ?_⟩
  · refine measurableSet_tendsto (nhds 1) fun n => ?_
    have h1 : ∀ x, cellShare μ E n x = ProbabilityTheory.Kernel.densityProcess (cellKernel μ E)
        (ProbabilityTheory.Kernel.const Unit μ) n () x univ := fun x => by
      rw [ProbabilityTheory.Kernel.densityProcess, cellKernel_apply μ E
        (MeasurableSpace.measurableSet_countablePartitionSet n x)]
      rfl
    rw [funext h1]
    exact ProbabilityTheory.Kernel.measurable_densityProcess_right _ _ n () .univ
  · ext x
    simp only [cellDensity, cellShare, mem_ofPred_eq, inter_empty, measure_empty,
      ENNReal.zero_div, ENNReal.toReal_zero, mem_empty_iff_false, iff_false]
    exact fun h => zero_ne_one (tendsto_nhds_unique tendsto_const_nhds h)
  · ext x
    simp only [cellDensity, mem_ofPred_eq, mem_inter_iff]
    constructor
    · exact fun h => ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds
        (fun n => hmono inter_subset_left n x) fun n => hone E n x,
        tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds
        (fun n => hmono inter_subset_right n x) fun n => hone F n x⟩
    · rintro ⟨h1, h2⟩
      have h3 := (h1.add h2).sub_const 1
      rw [add_sub_cancel_right] at h3
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h3 tendsto_const_nhds ?_
        (.of_forall fun n => hone _ n x)
      have h4 : ∀ᶠ n in Filter.atTop, (0 : ℝ) < cellShare μ E n x :=
        h1.eventually_const_lt zero_lt_one
      filter_upwards [h4] with n hn
      set c := MeasurableSpace.countablePartitionSet n x with hc
      have hc0 : 0 < μ.real c := by
        refine lt_of_le_of_ne measureReal_nonneg fun h0 => hn.ne' ?_
        rw [cellShare, ENNReal.toReal_div, ← measureReal_def, ← measureReal_def, ← hc, ← h0,
          div_zero]
      have h5 : ∀ A, cellShare μ A n x = μ.real (c ∩ A) / μ.real c := fun A => by
        rw [cellShare, ENNReal.toReal_div]; rfl
      rw [h5, h5, h5, ← add_div, sub_le_iff_le_add, ← div_self hc0.ne', ← add_div]
      refine div_le_div_of_nonneg_right ?_ hc0.le
      have hcm : MeasurableSet c := MeasurableSpace.measurableSet_countablePartitionSet n x
      have h6 := measureReal_union_add_inter (μ := μ) (s := c ∩ E) (hcm.inter hF)
      rw [← inter_inter_distrib_left, ← inter_union_distrib_left] at h6
      have h7 : μ.real (c ∩ (E ∪ F)) ≤ μ.real c := measureReal_mono inter_subset_left
      linarith
  · have h : ∀ n x, cellShare μ E n x = cellShare μ F n x := fun n x => by
      rw [cellShare, cellShare, measure_congr
        (Filter.EventuallyEqSet.inter (Filter.EventuallyEq.refl _ _)
          (measure_symmDiff_eq_zero_iff.1 hEF))]
    simp only [cellDensity, h]
  · rw [measure_symmDiff_eq_zero_iff]
    filter_upwards [tendsto_cellShare μ hE] with x hx
    refine propext ?_
    change x ∈ E ↔ Filter.Tendsto (fun n => cellShare μ E n x) Filter.atTop (nhds 1)
    by_cases hxE : x ∈ E
    · simpa [hxE] using hx
    · simp only [hxE, false_iff]
      intro h
      have := tendsto_nhds_unique hx h
      simp [hxE] at this

/-- A lower density for `μ` gives one for the completion of `μ`. -/
theorem IsLowerDensity.completion {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {φ : Set X → Set X} (h : IsLowerDensity μ φ) :
    IsLowerDensity (X := NullMeasurableSpace X μ) μ.completion fun E => φ (toMeasurable μ E) := by
  have hm : ∀ E, MeasurableSet (toMeasurable μ E) := measurableSet_toMeasurable μ
  have he : ∀ {E : Set X}, NullMeasurableSet E μ → toMeasurable μ E =ᵐ[μ] E :=
    fun hE => hE.toMeasurable_ae_eq
  refine ⟨fun E _ => (h.measurable _ (hm E)).nullMeasurableSet, ?_, fun E F hE hF => ?_,
    fun E F hE hF hEF => ?_, fun E hE => ?_⟩
  · exact (h.congr _ ∅ (hm _) .empty (measure_symmDiff_eq_zero_iff.2 (he .empty))).trans h.empty
  · refine Eq.trans ?_ (h.inter _ _ (hm _) (hm _))
    refine h.congr _ _ (hm _) ((hm _).inter (hm _)) (measure_symmDiff_eq_zero_iff.2 ?_)
    exact (he (hE.inter hF)).trans ((he hE).inter (he hF)).symm
  · refine h.congr _ _ (hm _) (hm _) (measure_symmDiff_eq_zero_iff.2 ?_)
    exact (he hE).trans ((measure_symmDiff_eq_zero_iff.1 hEF).trans (he hF).symm)
  · change μ _ = 0
    exact measure_symmDiff_eq_zero_iff.2
      ((he hE).symm.trans (measure_symmDiff_eq_zero_iff.1 (h.ae_eq _ (hm E))))

/-- The product σ-algebra of countably many countably generated σ-algebras is countably
generated. -/
theorem countablyGenerated_pi (I Z : Type*) [MeasurableSpace Z]
    [MeasurableSpace.CountablyGenerated Z] [Countable I] :
    MeasurableSpace.CountablyGenerated (I → Z) := by
  choose b hb hbe using fun i : I =>
    (MeasurableSpace.CountablyGenerated.comap (fun x : I → Z => x i)).isCountablyGenerated
  refine ⟨⋃ i, b i, countable_iUnion hb, ?_⟩
  rw [← MeasurableSpace.iSup_generateFrom]
  exact iSup_congr hbe

/-- Remark 3 without a hypothesis on lower densities, for countably many coordinates in a space
with a countably generated σ-algebra. -/
theorem exists_invariant_of_countablyGenerated {Z I : Type*} [MeasurableSpace Z]
    [MeasurableSpace.CountablyGenerated Z] [Countable I] (ν : Measure Z) [IsProbabilityMeasure ν]
    (Γ : Subgroup (Equiv.Perm I)) [Countable Γ] :
    (∃ φ, IsLowerDensity (Measure.infinitePi fun _ : I => ν) φ ∧
      ∀ g ∈ Γ, InvariantUnder φ (permAct g)) ∧
    ∃ φ, IsLowerDensity (Measure.infinitePi fun _ : I => ν).completion φ ∧
      ∀ g ∈ Γ, InvariantUnder φ (permAct g) :=
  have := countablyGenerated_pi I Z
  have h := isLowerDensity_cellDensity (Measure.infinitePi fun _ : I => ν)
  ⟨exists_invariant_of_countable ν Γ ⟨_, h⟩,
    exists_invariant_of_countable_completion ν Γ ⟨_, h.completion⟩⟩

/-- Only countably many permutations of `ℕ` move finitely many points. -/
theorem countable_finite_support : {g : Equiv.Perm ℕ | {i | g i ≠ i}.Finite}.Countable := by
  have h : ∀ n : ℕ, {g : Equiv.Perm ℕ | ∀ i, n ≤ i → g i = i}.Countable := fun n => by
    refine MapsTo.countable_of_injOn (f := fun g (i : Fin n) => g i) (mapsTo_univ _ _) ?_
      (countable_univ (α := Fin n → ℕ))
    intro g hg k hk hgk
    ext i
    rcases lt_or_ge i n with hi | hi
    · exact congrFun hgk ⟨i, hi⟩
    · rw [hg i hi, hk i hi]
  refine (countable_iUnion h).mono fun g hg => ?_
  obtain ⟨n, hn⟩ := (show {i | g i ≠ i}.Finite from hg).bddAbove
  refine mem_iUnion.2 ⟨n + 1, fun i hi => ?_⟩
  by_contra hne
  have := hn hne
  omega

/-- The completed fair-coin measure has a lower density that is invariant under all permutations
of `ℕ` that move only finitely many points (Fremlin, 346Yb). So in `fremlin_question`
permutations that move infinitely many points are needed. -/
theorem exists_invariant_finite_support :
    ∃ φ : Set (NullMeasurableSpace (ℕ → Bool) (Measure.infinitePi fun _ : ℕ => fairCoin)) →
        Set (NullMeasurableSpace (ℕ → Bool) (Measure.infinitePi fun _ : ℕ => fairCoin)),
      IsLowerDensity (Measure.infinitePi fun _ : ℕ => fairCoin).completion φ ∧
        ∀ g : Equiv.Perm ℕ, {i | g i ≠ i}.Finite → InvariantUnder φ (permAct g) := by
  let Γ : Subgroup (Equiv.Perm ℕ) :=
    { carrier := {g | {i | g i ≠ i}.Finite}
      one_mem' := by simp
      mul_mem' := fun {g k} hg hk => (hg.union hk).subset fun i hi => by
        by_contra h
        simp only [mem_union, mem_ofPred_eq, not_or, not_not] at h
        exact hi (by rw [Equiv.Perm.mul_apply, h.2, h.1])
      inv_mem' := fun {g} hg => hg.subset fun i hi h => hi (by
        rw [Equiv.Perm.inv_eq_iff_eq]; exact h.symm) }
  have : Countable Γ := countable_finite_support.to_subtype
  exact (exists_invariant_of_countablyGenerated fairCoin Γ).2

end PermutationInvariantLowerDensity
