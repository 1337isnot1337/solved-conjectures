import Mathlib.Tactic
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Distributions.Uniform
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Nth
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Infinitely oscillating partitions of the squarefree integers

Formalization of `results/erdos-nathanson-squarefree-partitions/PROOF.md`.

The main results are:

* `theorem2`: for a set `X` of positive integers and an infinite set `U` with
  `∑_{n ∈ U} (3/4) ^ r(n) < ∞`, finite reflection, existence of an oscillating basis inside `X`
  and existence of an oscillating partition of `X` are equivalent.
* `theorem1`: the positive squarefree integers split into two parts `A` and `B` such that for all
  finite `F ⊆ A` and `G ⊆ B` the set `(A \ F) ∪ G` is a basis exactly when `|F| ≤ |G|`, and
  `(B \ G) ∪ F` is a basis exactly when `|G| < |F|`.
* `adjoin_oscillatingBasis`, `strict_of_adjoin`, `infinite_parts`: the formulation with one
  element moved into the nonbasis.
* `no_maximal_nonbasis`, `no_unrestricted_oscillating_nonbasis`,
  `no_unrestricted_oscillating_basis`: the obstructions when arbitrary integers may be added.
* `summable_of_density`, `no_oscillatingBasis_X7`: dense sets of summands, and a set of density
  `4/7` with no oscillating basis.
* `r_le_rStar`, `summable_of_log`, `ae_random_colouring`: remarks on the series hypothesis.

The existence of the colouring is proved with the first Borel–Cantelli lemma for independent fair
coins; the matching estimate `(3/4) ^ m` is `coins_good_le`.

A basis here means: every sufficiently large integer (of `U`) is a sum of two elements,
possibly equal.
-/

namespace ErdosNathansonSquarefreePartitions

open Finset MeasureTheory Filter
open scoped Classical ENNReal Topology

noncomputable section

/-! ## Fair coins and a matching -/

section Coins

variable {κ : Type} [Fintype κ]

/-- No edge `k` of the matching has both of its endpoints coloured `true`. The endpoint `p`
receives the colour `σ (g p) ^^ s p`, where `g p` is its coin and `s p` its sign. -/
def Good {ι : Type} (g : κ × Bool → ι) (s : κ × Bool → Bool) (σ : ι → Bool) : Prop :=
  ∀ k, ¬ ((σ (g (k, false)) ^^ s (k, false)) = true ∧ (σ (g (k, true)) ^^ s (k, true)) = true)

lemma card_good_injective {ι : Type} [Fintype ι] (g : κ × Bool → ι) (s : κ × Bool → Bool)
    (hg : Function.Injective g) :
    (univ.filter (Good g s)).card * 4 ^ Fintype.card κ
      = 3 ^ Fintype.card κ * 2 ^ Fintype.card ι := by
  let C := ((Set.range g)ᶜ : Set ι)
  let e : (κ × Bool) ⊕ C ≃ ι :=
    (Equiv.sumCongr (Equiv.ofInjective g hg) (Equiv.refl _)).trans (Equiv.Set.sumCompl _)
  have he : ∀ p, e (Sum.inl p) = g p := fun _ => rfl
  have he' : ∀ c : C, e (Sum.inr c) = c.1 := fun _ => rfl
  have hes : ∀ p, e.symm (g p) = Sum.inl p := fun p => by rw [← he, e.symm_apply_apply]
  have hes' : ∀ c : C, e.symm c.1 = Sum.inr c := fun c => by rw [← he', e.symm_apply_apply]
  let E : (ι → Bool) ≃ (κ → Bool × Bool) × (C → Bool) :=
    { toFun := fun σ => (fun k => (σ (g (k, false)), σ (g (k, true))), fun c => σ c.1)
      invFun := fun τ i => Sum.elim
        (fun p => bif p.2 then (τ.1 p.1).2 else (τ.1 p.1).1) τ.2 (e.symm i)
      left_inv := by
        intro σ
        funext i
        obtain ⟨x, rfl⟩ := e.surjective i
        rcases x with ⟨k, b⟩ | c
        · cases b <;> simp [he, hes]
        · simp [he', hes']
      right_inv := by
        intro τ
        refine Prod.ext (funext fun k => ?_) (funext fun c => ?_)
        · simp [hes]
        · simp [← he'] }
  have hcard : Fintype.card ι = 2 * Fintype.card κ + Fintype.card C := by
    rw [← Fintype.card_congr e]; simp [Fintype.card_sum, mul_comm]
  have h3 : ∀ a b : Bool, (univ.filter (fun p : Bool × Bool =>
      ¬ ((p.1 ^^ a) = true ∧ (p.2 ^^ b) = true))).card = 3 := by decide
  have hcount : (univ.filter (Good g s)).card
      = ((Fintype.piFinset fun k => univ.filter (fun p : Bool × Bool =>
          ¬ ((p.1 ^^ s (k, false)) = true ∧ (p.2 ^^ s (k, true)) = true)))
            ×ˢ (univ : Finset (C → Bool))).card := by
    apply Finset.card_equiv E
    intro σ
    simp only [mem_filter, mem_univ, true_and, mem_product, Fintype.mem_piFinset, and_true]
    rfl
  rw [hcount, card_product, Fintype.card_piFinset, hcard]
  simp only [h3, prod_const, card_univ, Fintype.card_fun, Fintype.card_bool]
  rw [pow_add, pow_mul]
  ring

lemma card_good_le {ι : Type} [Fintype ι] (g : κ × Bool → ι) (s : κ × Bool → Bool)
    (hpair : ∀ p q, p ≠ q → g p = g q → s p ≠ s q)
    (hedge : ∀ k, g (k, false) ≠ g (k, true)) :
    (univ.filter (Good g s)).card * 4 ^ Fintype.card κ
      ≤ 3 ^ Fintype.card κ * 2 ^ Fintype.card ι := by
  induction hn : (univ.filter fun p => ∃ q, q ≠ p ∧ g q = g p).card
    using Nat.strong_induction_on generalizing ι with
  | _ n ih =>
    by_cases hinj : Function.Injective g
    · exact (card_good_injective g s hinj).le
    obtain ⟨u, v, huv, hne⟩ := Function.not_injective_iff.1 hinj
    set g' : κ × Bool → Option ι := fun p => if p = v then none else some (g p) with hg'
    have hsv : s v = !(s u) := by
      have := hpair u v hne huv
      revert this; cases s u <;> cases s v <;> simp
    have hpair' : ∀ p q, p ≠ q → g' p = g' q → s p ≠ s q := by
      intro p q hpq h
      by_cases hp : p = v <;> by_cases hq : q = v <;> simp [hg', hp, hq] at h
      · exact absurd (hp.trans hq.symm) hpq
      · exact hpair p q hpq h
    have hedge' : ∀ k, g' (k, false) ≠ g' (k, true) := by
      intro k h
      by_cases hp : (k, false) = v <;> by_cases hq : (k, true) = v <;> simp [hg', hp, hq] at h
      · have := hp.trans hq.symm; simp at this
      · exact hedge k h
    have hlt : (univ.filter fun p => ∃ q, q ≠ p ∧ g' q = g' p).card < n := by
      rw [← hn]
      apply card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨v, ?_, ?_⟩
        · simp only [mem_filter, mem_univ, true_and]; exact ⟨u, hne, huv⟩
        · simp only [mem_filter, mem_univ, true_and, not_exists, not_and]
          intro q hq h
          simp [hg', hq] at h
      · intro p hp
        simp only [mem_filter, mem_univ, true_and] at hp ⊢
        obtain ⟨q, hqp, h⟩ := hp
        refine ⟨q, hqp, ?_⟩
        by_cases h1 : q = v <;> by_cases h2 : p = v <;> simp [hg', h1, h2] at h
        · exact absurd (h1.trans h2.symm) hqp
        · exact h
    have hrec := ih _ hlt g' hpair' hedge' (by convert rfl)
    suffices hdouble : (univ.filter (Good g s)).card * 2 ≤ (univ.filter (Good g' s)).card by
      rw [Fintype.card_option, pow_succ] at hrec
      have h' := Nat.mul_le_mul_right (4 ^ Fintype.card κ) hdouble
      have : (univ.filter (Good g s)).card * 2 * 4 ^ Fintype.card κ
          ≤ 3 ^ Fintype.card κ * (2 ^ Fintype.card ι * 2) := h'.trans (by convert hrec)
      nlinarith
    set i := g v with hi
    let E : (ι → Bool) ≃ Bool × ({j // j ≠ i} → Bool) := Equiv.funSplitAt i Bool
    let ext (c d : Bool) (ρ : {j // j ≠ i} → Bool) : Option ι → Bool :=
      fun o => o.elim d (E.symm (c, ρ))
    have h1 : (univ.filter (Good g s)).card
        = ∑ ρ, ∑ c, if Good g' s (ext c c ρ) then 1 else 0 := by
      rw [card_filter, ← E.symm.sum_comp, Fintype.sum_prod_type, sum_comm]
      refine sum_congr rfl fun ρ _ => sum_congr rfl fun c _ => ?_
      have : ∀ p, ext c c ρ (g' p) = E.symm (c, ρ) (g p) := by
        intro p
        by_cases hp : p = v
        · subst hp
          simp [ext, hg', E, ← hi, Equiv.funSplitAt, Equiv.piSplitAt]
        · simp [ext, hg', hp]
      refine if_congr ?_ rfl rfl
      simp only [Good, this]
    have h2 : (univ.filter (Good g' s)).card
        = ∑ ρ, ∑ c, ∑ d, if Good g' s (ext c d ρ) then 1 else 0 := by
      rw [card_filter, ← (Equiv.piOptionEquivProd (β := fun _ : Option ι => Bool)).symm.sum_comp,
        Fintype.sum_prod_type, sum_comm, ← E.symm.sum_comp, Fintype.sum_prod_type, sum_comm]
      refine sum_congr rfl fun ρ _ => sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
      have : (Equiv.piOptionEquivProd (β := fun _ : Option ι => Bool)).symm (d, E.symm (c, ρ))
          = ext c d ρ := by
        funext o; cases o <;> rfl
      rw [this]
    rw [h1, h2, sum_mul]
    refine sum_le_sum fun ρ _ => ?_
    let val (c d : Bool) (p : κ × Bool) : Bool := ext c d ρ (g' p) ^^ s p
    let mate (p : κ × Bool) : κ × Bool := (p.1, !p.2)
    have hcoin : ∀ p, g p = i → p = u ∨ p = v := by
      intro p hp
      by_contra hcon
      rw [not_or] at hcon
      have a := hpair p u hcon.1 (hp.trans huv.symm)
      have b := hpair p v hcon.2 hp
      rw [hsv] at b
      revert a b; cases s p <;> cases s u <;> simp
    have huv1 : u.1 ≠ v.1 := by
      intro h
      obtain ⟨k, b⟩ := u
      obtain ⟨k', b'⟩ := v
      simp only at h
      subst h
      cases b <;> cases b' <;> first
        | exact hne rfl
        | exact hedge k huv
        | exact hedge k huv.symm
    have hother : ∀ p, p ≠ u → p ≠ v → ∀ c d, val c d p = val false false p := by
      intro p hpu hpv c d
      have hgp : g p ≠ i := fun h => (hcoin p h).elim hpu hpv
      simp [val, ext, hg', hpv, E, Equiv.funSplitAt, Equiv.piSplitAt, hgp]
    have hu : ∀ c d, val c d u = (c ^^ s u) := by
      intro c d
      simp [val, ext, hg', hne, huv, E, Equiv.funSplitAt, Equiv.piSplitAt]
    have hv : ∀ c d, val c d v = (d ^^ !(s u)) := by
      intro c d
      simp [val, ext, hg', hsv]
    have hmu : mate u ≠ u ∧ mate u ≠ v := by
      refine ⟨fun h => ?_, fun h => huv1 (by rw [← h])⟩
      have := congrArg Prod.snd h
      simp [mate] at this
    have hmv : mate v ≠ u ∧ mate v ≠ v := by
      refine ⟨fun h => huv1 (by rw [← h]), fun h => ?_⟩
      have := congrArg Prod.snd h
      simp [mate] at this
    set R : Prop := ∀ k, k ≠ u.1 → k ≠ v.1 →
      ¬ (val false false (k, false) = true ∧ val false false (k, true) = true) with hR
    set a := val false false (mate u) with ha
    set b := val false false (mate v) with hb
    have hedgeval : ∀ c d (p : κ × Bool),
        (¬ (val c d (p.1, false) = true ∧ val c d (p.1, true) = true))
          ↔ ¬ (val c d p = true ∧ val c d (mate p) = true) := by
      intro c d p
      obtain ⟨k, bb⟩ := p
      cases bb <;> simp [mate, and_comm]
    have hgood : ∀ c d, Good g' s (ext c d ρ) ↔
        (decide R = true ∧ ¬ ((c ^^ s u) = true ∧ a = true)
          ∧ ¬ ((d ^^ !(s u)) = true ∧ b = true)) := by
      intro c d
      have eu : (¬ (val c d (u.1, false) = true ∧ val c d (u.1, true) = true))
          ↔ ¬ ((c ^^ s u) = true ∧ a = true) := by
        rw [hedgeval c d u, hu, hother _ hmu.1 hmu.2]
      have ev : (¬ (val c d (v.1, false) = true ∧ val c d (v.1, true) = true))
          ↔ ¬ ((d ^^ !(s u)) = true ∧ b = true) := by
        rw [hedgeval c d v, hv, hother _ hmv.1 hmv.2]
      have eo : ∀ k, k ≠ u.1 → k ≠ v.1 → ∀ bb, val c d (k, bb) = val false false (k, bb) := by
        intro k hku hkv bb
        exact hother _ (fun h => hku (by rw [← h])) (fun h => hkv (by rw [← h])) c d
      rw [← eu, ← ev, decide_eq_true_eq]
      constructor
      · intro h
        refine ⟨fun k hku hkv => ?_, h u.1, h v.1⟩
        rw [← eo k hku hkv false, ← eo k hku hkv true]
        exact h k
      · rintro ⟨h0, hU, hV⟩ k
        change ¬ (val c d (k, false) = true ∧ val c d (k, true) = true)
        by_cases hku : k = u.1
        · rw [hku]; exact hU
        by_cases hkv : k = v.1
        · rw [hkv]; exact hV
        rw [eo k hku hkv false, eo k hku hkv true]
        exact h0 k hku hkv
    simp only [hgood]
    have key : ∀ r t a b : Bool,
        (∑ c : Bool, if r = true ∧ ¬ ((c ^^ t) = true ∧ a = true)
            ∧ ¬ ((c ^^ !t) = true ∧ b = true) then 1 else 0) * 2
        ≤ ∑ c : Bool, ∑ d : Bool, if r = true ∧ ¬ ((c ^^ t) = true ∧ a = true)
            ∧ ¬ ((d ^^ !t) = true ∧ b = true) then 1 else 0 := by decide
    exact key _ _ _ _

instance : IsProbabilityMeasure (Measure.uniformOfFinset (univ : Finset Bool)) :=
  ⟨by
    rw [Measure.uniformOfFinset_apply]
    simp only [Set.mem_univ, filter_true]
    exact ENNReal.div_self (by simp) (by simp)⟩

/-- The law of independent fair coins indexed by `ℕ`. -/
def coins : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ => Measure.uniformOfFinset (univ : Finset Bool)

instance : IsProbabilityMeasure coins := by unfold coins; infer_instance

/-- The estimate `P(no monochromatic edge) ≤ (3/4) ^ m`. -/
lemma coins_good_le (G : κ × Bool → ℕ) (s : κ × Bool → Bool)
    (hpair : ∀ p q, p ≠ q → G p = G q → s p ≠ s q)
    (hedge : ∀ k, G (k, false) ≠ G (k, true)) :
    coins {σ | Good G s σ} ≤ ENNReal.ofReal ((3 / 4) ^ Fintype.card κ) := by
  set I : Finset ℕ := univ.image G with hI
  let g : κ × Bool → I := fun p => ⟨G p, mem_image_of_mem _ (mem_univ _)⟩
  have hc := card_good_le g s (fun p q h he => hpair p q h (congrArg Subtype.val he))
    (fun k he => hedge k (congrArg Subtype.val he))
  set T := univ.filter (Good g s) with hT
  let box (τ : I → Bool) : ℕ → Set Bool := fun i => if h : i ∈ I then {τ ⟨i, h⟩} else Set.univ
  have hsub : {σ | Good G s σ} ⊆ ⋃ τ ∈ T, Set.pi (I : Set ℕ) (box τ) := by
    intro σ hσ
    simp only [Set.mem_iUnion]
    refine ⟨fun i => σ i, ?_, ?_⟩
    · rw [hT, mem_filter]; exact ⟨mem_univ _, hσ⟩
    · intro i hi
      have : i ∈ I := hi
      simp [box, this]
  have hbox : ∀ τ, coins (Set.pi (I : Set ℕ) (box τ)) = (2⁻¹ : ℝ≥0∞) ^ I.card := by
    intro τ
    unfold coins
    rw [Measure.infinitePi_pi _ (fun i _ => MeasurableSet.of_discrete), ← prod_const]
    refine prod_congr rfl fun i hi => ?_
    simp only [box, dite_eq_left hi]
    rw [Measure.uniformOfFinset_apply_singleton]
    simp
  have h1 : coins {σ | Good G s σ} ≤ T.card * (2⁻¹ : ℝ≥0∞) ^ I.card := by
    refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
    simp [hbox]
  refine h1.trans ?_
  have h2 : (T.card : ℝ) * (2⁻¹) ^ I.card ≤ (3 / 4) ^ Fintype.card κ := by
    have hcT : T.card * 4 ^ Fintype.card κ ≤ 3 ^ Fintype.card κ * 2 ^ I.card := by
      rw [← Fintype.card_coe I]; convert hc
    have hc' : (T.card : ℝ) * 4 ^ Fintype.card κ ≤ 3 ^ Fintype.card κ * 2 ^ I.card := by
      exact_mod_cast hcT
    rw [inv_pow, div_pow, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    exact hc'
  have h3 := ENNReal.ofReal_le_ofReal h2
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos two_pos] at h3
  simpa using h3

end Coins

/-! ## Bases, representations and reflections -/

/-- `S` is a basis for `U`: all sufficiently large members of `U` are sums of two elements of `S`,
which may be equal. -/
def IsBasisFor (U S : Set ℕ) : Prop :=
  ∃ N : ℕ, ∀ n ∈ U, N ≤ n → ∃ x ∈ S, ∃ y ∈ S, x + y = n

/-- The pairs `x < y`, `x + y = n`, in `X`, recorded by their smaller member. -/
def pairs (X : Set ℕ) (n : ℕ) : Finset ℕ :=
  (range n).filter fun x => 2 * x < n ∧ x ∈ X ∧ n - x ∈ X

/-- The number `r(n)` of representations of `n` as `x + y` with `x < y` in `X`. -/
def r (X : Set ℕ) (n : ℕ) : ℕ := (pairs X n).card

lemma mem_pairs {X : Set ℕ} {n x : ℕ} : x ∈ pairs X n ↔ 2 * x < n ∧ x ∈ X ∧ n - x ∈ X := by
  simp only [pairs, mem_filter, mem_range]
  exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩

/-- Condition (1): every finite `H ⊆ X` has arbitrarily large reflections `w - H ⊆ X`, `w ∈ U`. -/
def Reflects (X U : Set ℕ) : Prop :=
  ∀ H : Finset ℕ, (H : Set ℕ) ⊆ X → ∀ N : ℕ, ∃ w ∈ U, N ≤ w ∧ ∀ h ∈ H, w - h ∈ X

/-- The first equivalence of Theorem 1, for bases for `U` and the summands `X`. -/
def OscillatingBasis (X U A : Set ℕ) : Prop :=
  ∀ F G : Set ℕ, F ⊆ A → G ⊆ X \ A → F.Finite → G.Finite →
    (IsBasisFor U ((A \ F) ∪ G) ↔ F.ncard ≤ G.ncard)

/-- Both equivalences of Theorem 1 for the partition `X = A ⊔ (X \ A)`. -/
def OscillatingPartition (X U A : Set ℕ) : Prop :=
  ∀ F G : Set ℕ, F ⊆ A → G ⊆ X \ A → F.Finite → G.Finite →
    (IsBasisFor U ((A \ F) ∪ G) ↔ F.ncard ≤ G.ncard) ∧
    (IsBasisFor U (((X \ A) \ G) ∪ F) ↔ G.ncard < F.ncard)

/-- Deleting a set `D` of points destroys at most `|D|` representations of `n`. -/
lemma r_le_card_filter_add (X : Set ℕ) (n : ℕ) (D : Finset ℕ) :
    r X n ≤ ((pairs X n).filter fun x => x ∉ D ∧ n - x ∉ D).card + D.card := by
  have h := card_filter_add_card_filter_not (s := pairs X n) (fun x => x ∉ D ∧ n - x ∉ D)
  have h2 : ((pairs X n).filter fun x => ¬ (x ∉ D ∧ n - x ∉ D)).card ≤ D.card := by
    refine card_le_card_of_injOn (fun x => if x ∈ D then x else n - x) ?_ ?_
    · intro x hx
      simp only [coe_filter, Set.mem_ofPred_eq] at hx
      by_cases hxD : x ∈ D
      · simp [hxD]
      · have : n - x ∈ D := by
          by_contra hc; exact hx.2 ⟨hxD, hc⟩
        simp [hxD, this]
    · intro x hx y hy hxy
      simp only [coe_filter, Set.mem_ofPred_eq, mem_pairs] at hx hy
      have hx1 := hx.1.1
      have hy1 := hy.1.1
      simp only at hxy
      split_ifs at hxy <;> omega
  unfold r
  omega

lemma exists_avoiding {X U : Set ℕ} (hr : ∀ K, ∃ N, ∀ n ∈ U, N ≤ n → K ≤ r X n)
    (D : Finset ℕ) :
    ∃ N, ∀ n ∈ U, N ≤ n → ∃ x y, x ∈ X ∧ y ∈ X ∧ x ∉ D ∧ y ∉ D ∧ x + y = n := by
  obtain ⟨N, hN⟩ := hr (D.card + 1)
  refine ⟨N, fun n hn hNn => ?_⟩
  have h1 := hN n hn hNn
  have h2 := r_le_card_filter_add X n D
  obtain ⟨x, hx⟩ : ((pairs X n).filter fun x => x ∉ D ∧ n - x ∉ D).Nonempty := by
    rw [← card_pos]; omega
  rw [mem_filter, mem_pairs] at hx
  exact ⟨x, n - x, hx.1.2.1, hx.1.2.2, hx.2.1, hx.2.2, by omega⟩

lemma r_tendsto {X U : Set ℕ}
    (hs : Summable (U.indicator fun n => (3 / 4 : ℝ) ^ r X n)) :
    ∀ K, ∃ N, ∀ n ∈ U, N ≤ n → K ≤ r X n := by
  intro K
  have h := hs.tendsto_atTop_zero.eventually (gt_mem_nhds
    (show (0 : ℝ) < (3 / 4) ^ K by positivity))
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  refine ⟨N, fun n hn hNn => ?_⟩
  have := hN n hNn
  rw [Set.indicator_of_mem hn] at this
  exact ((pow_lt_pow_iff_right_of_lt_one₀ (by norm_num) (by norm_num)).1 this).le

/-! ## Necessity of reflection -/

lemma reflects_of_oscillatingBasis {X U A : Set ℕ} (hU : U.Infinite)
    (hr : ∀ K, ∃ N, ∀ n ∈ U, N ≤ n → K ≤ r X n)
    (hAX : A ⊆ X) (hA : OscillatingBasis X U A) : Reflects X U := by
  have hbasis : IsBasisFor U A := by
    simpa using (hA ∅ ∅ (Set.empty_subset _) (Set.empty_subset _) Set.finite_empty
      Set.finite_empty).2 le_rfl
  have hAinf : A.Infinite := by
    intro hfin
    obtain ⟨M, hM⟩ := hfin.bddAbove
    obtain ⟨N, hN⟩ := hbasis
    obtain ⟨n, hn, hlt⟩ := hU.exists_gt (N + 2 * M)
    obtain ⟨x, hx, y, hy, hxy⟩ := hN n hn (by omega)
    have := hM hx
    have := hM hy
    omega
  have hBinf : (X \ A).Infinite := by
    intro hfin
    obtain ⟨a, ha⟩ := hAinf.nonempty
    have h1 := hA {a} ∅ (Set.singleton_subset_iff.2 ha) (Set.empty_subset _)
      (Set.finite_singleton _) Set.finite_empty
    rw [Set.ncard_singleton, Set.ncard_empty, Set.union_empty] at h1
    have : IsBasisFor U (A \ {a}) := by
      obtain ⟨N, hN⟩ := exists_avoiding hr (insert a hfin.toFinset)
      refine ⟨N, fun n hn hNn => ?_⟩
      obtain ⟨x, y, hx, hy, hxD, hyD, hxy⟩ := hN n hn hNn
      have key : ∀ z ∈ X, z ∉ insert a hfin.toFinset → z ∈ A \ {a} := by
        intro z hz hzD
        rw [mem_insert, not_or, hfin.mem_toFinset] at hzD
        exact ⟨by_contra fun h => hzD.2 ⟨hz, h⟩, hzD.1⟩
      exact ⟨x, key x hx hxD, y, key y hy hyD, hxy⟩
    exact absurd (h1.1 this) (by omega)
  intro H hH N
  obtain ⟨a0, ha0⟩ := hAinf.nonempty
  set F : Finset ℕ := insert a0 (H.filter (· ∈ A)) with hF
  have hFA : (F : Set ℕ) ⊆ A := by
    intro x hx
    simp only [hF, coe_insert, coe_filter, Set.mem_insert_iff, Set.mem_ofPred_eq] at hx
    rcases hx with rfl | hx
    exacts [ha0, hx.2]
  have hFpos : 0 < F.card := card_pos.2 ⟨a0, mem_insert_self _ _⟩
  obtain ⟨G, hGsub, hGcard⟩ := (hBinf.sdiff H.finite_toSet).exists_subset_card_eq (F.card - 1)
  have hGB : (G : Set ℕ) ⊆ X \ A := fun x hx => (hGsub hx).1
  set Y : Set ℕ := (A \ F) ∪ G with hY
  have hYX : Y ⊆ X := by
    rintro x (hx | hx)
    exacts [hAX hx.1, (hGB hx).1]
  have hnot : ¬ IsBasisFor U Y := by
    rw [hY, hA F G hFA hGB F.finite_toSet G.finite_toSet, Set.ncard_coe_finset,
      Set.ncard_coe_finset]
    omega
  have hadd : ∀ h ∈ H, IsBasisFor U (insert h Y) := by
    intro h hh
    by_cases hhA : h ∈ A
    · have hhF : h ∈ F := mem_insert_of_mem (mem_filter.2 ⟨hh, hhA⟩)
      have e : insert h Y = (A \ (F.erase h : Finset ℕ)) ∪ G := by
        rw [hY]; ext x
        simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_sdiff, coe_erase, mem_coe,
          Set.mem_singleton_iff]
        by_cases hx : x = h
        · subst hx; simp [hhA]
        · simp [hx]
      rw [e, hA _ _ (fun x hx => hFA (mem_of_mem_erase hx)) hGB (finite_toSet _) G.finite_toSet,
        Set.ncard_coe_finset, Set.ncard_coe_finset, card_erase_of_mem hhF]
      omega
    · have hhG : h ∉ G := fun hc => (hGsub hc).2 hh
      have e : insert h Y = (A \ F) ∪ (insert h G : Finset ℕ) := by
        rw [hY, Finset.coe_insert h G, Set.union_insert]
      have hsub : ((insert h G : Finset ℕ) : Set ℕ) ⊆ X \ A := by
        rw [Finset.coe_insert h G]; exact Set.insert_subset ⟨hH hh, hhA⟩ hGB
      rw [e, hA _ _ hFA hsub F.finite_toSet (finite_toSet _), Set.ncard_coe_finset,
        Set.ncard_coe_finset, card_insert_of_notMem hhG]
      omega
  have hev : ∀ᶠ w in atTop, ∀ h ∈ H, w ∈ U → ∃ x ∈ insert h Y, ∃ y ∈ insert h Y, x + y = w := by
    rw [Finset.eventually_all]
    intro h hh
    obtain ⟨M, hM⟩ := hadd h hh
    exact eventually_atTop.2 ⟨M, fun w hw hwU => hM w hwU hw⟩
  obtain ⟨M, hM⟩ := eventually_atTop.1 hev
  have hmiss : ∀ M', ∃ w ∈ U, M' ≤ w ∧ ¬ ∃ x ∈ Y, ∃ y ∈ Y, x + y = w := by
    intro M'
    by_contra hc
    exact hnot ⟨M', fun n hn hMn => by_contra fun h => hc ⟨n, hn, hMn, h⟩⟩
  obtain ⟨w, hwU, hw, hwY⟩ := hmiss (N + M + 2 * H.sup id + 1)
  refine ⟨w, hwU, by omega, fun h hh => ?_⟩
  have hhw : 2 * h < w := by
    have : h ≤ H.sup id := le_sup (f := id) hh
    omega
  obtain ⟨x, hx, y, hy, hxy⟩ := hM w (by omega) h hh hwU
  have : w - h ∈ Y := by
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · omega
    · have : w - h = y := by omega
      exact this ▸ hy
    · have : w - h = x := by omega
      exact this ▸ hx
    · exact absurd ⟨x, hx, y, hy, hxy⟩ hwY
  exact hYX this

/-! ## The construction -/

/-- The old points: members of `X` up to `m`. -/
def old (X : Set ℕ) (m : ℕ) : Finset ℕ := (range (m + 1)).filter (· ∈ X)

lemma mem_old {X : Set ℕ} {m x : ℕ} : x ∈ old X m ↔ x ≤ m ∧ x ∈ X := by
  simp [old]

/-- Choice of the sparse test sums `w (k+1)`, the thresholds `b k` and the bounds `L k` on the
number of reserved points. -/
lemma exists_sequences {X U : Set ℕ}
    (hs : Summable (U.indicator fun n => (3 / 4 : ℝ) ^ r X n)) (href : Reflects X U) :
    ∃ w b L : ℕ → ℕ, w 0 = 0 ∧ L 0 = 0 ∧ ∀ k,
      L (k + 1) = L k + (old X (w k)).card + 2 * (k + 1) + 1 ∧
      w k < b k ∧
      (∑' n, U.indicator (fun n => (3 / 4 : ℝ) ^ r X n) (n + b k))
        ≤ (1 / 2) ^ (k + 1) * (3 / 4) ^ L (k + 1) ∧
      w (k + 1) ∈ U ∧ 2 * b k < w (k + 1) ∧
      (∀ h ∈ old X (w k), w (k + 1) - h ∈ X) ∧
      b k + (k + 1) ≤ r X (w (k + 1)) := by
  set F := U.indicator fun n => (3 / 4 : ℝ) ^ r X n with hF
  have step : ∀ k wp Lp : ℕ, ∃ bw : ℕ × ℕ, wp < bw.1 ∧
      (∑' n, F (n + bw.1))
        ≤ (1 / 2) ^ (k + 1) * (3 / 4) ^ (Lp + (old X wp).card + 2 * (k + 1) + 1) ∧
      bw.2 ∈ U ∧ 2 * bw.1 < bw.2 ∧ (∀ h ∈ old X wp, bw.2 - h ∈ X) ∧
      bw.1 + (k + 1) ≤ r X bw.2 := by
    intro k wp Lp
    set ε : ℝ := (1 / 2) ^ (k + 1) * (3 / 4) ^ (Lp + (old X wp).card + 2 * (k + 1) + 1) with hε
    have htail := (tendsto_sum_nat_add F).eventually (gt_mem_nhds (show (0 : ℝ) < ε by positivity))
    obtain ⟨b, hb1, hb2⟩ := (htail.and (eventually_gt_atTop wp)).exists
    obtain ⟨N, hN⟩ := r_tendsto hs (b + (k + 1))
    obtain ⟨w, hwU, hw, hwH⟩ := href (old X wp) (fun x hx => (mem_old.1 hx).2) (N + 2 * b + 1)
    exact ⟨(b, w), hb2, hb1.le, hwU, by simp only; omega, hwH, hN w hwU (by omega)⟩
  choose bw hbw using step
  let S : ℕ → ℕ × ℕ := Nat.rec (0, 0) fun k st =>
    ((bw k st.1 st.2).2, st.2 + (old X st.1).card + 2 * (k + 1) + 1)
  refine ⟨fun k => (S k).1, fun k => (bw k (S k).1 (S k).2).1, fun k => (S k).2, rfl, rfl,
    fun k => ?_⟩
  have h := hbw k (S k).1 (S k).2
  exact ⟨rfl, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- The colour given to the reflected partner `w - h` of an old point `h` of colour `c`,
for the test `t = (C, R, T)`. -/
def reflected (t : Bool × Finset ℕ × Finset ℕ) (c : Bool) (h : ℕ) : Bool :=
  if h ∈ t.2.1 ∨ (c = !t.1 ∧ h ∉ t.2.2) then t.1 else !t.1

lemma reflected_eq_iff (t : Bool × Finset ℕ × Finset ℕ) (c : Bool) (h : ℕ) :
    reflected t c h = t.1 ↔ h ∈ t.2.1 ∨ (c = !t.1 ∧ h ∉ t.2.2) := by
  unfold reflected
  by_cases hc : h ∈ t.2.1 ∨ (c = !t.1 ∧ h ∉ t.2.2)
  · rw [ite_eq_left hc]; exact iff_of_true rfl hc
  · rw [ite_eq_right hc]; exact iff_of_false (by simp) hc

/-- Condition (1) together with the series hypothesis gives an oscillating partition. -/
lemma exists_oscillatingPartition {X U : Set ℕ} (hX : ∀ x ∈ X, 0 < x)
    (hs : Summable (U.indicator fun n => (3 / 4 : ℝ) ^ r X n)) (href : Reflects X U) :
    ∃ A ⊆ X, OscillatingPartition X U A := by
  obtain ⟨w, b, L, hw0, hL0, hseq⟩ := exists_sequences hs href
  set F := U.indicator fun n => (3 / 4 : ℝ) ^ r X n with hF
  have hL : ∀ k, L (k + 1) = L k + (old X (w k)).card + 2 * (k + 1) + 1 := fun k => (hseq k).1
  have hwb : ∀ k, w k < b k := fun k => (hseq k).2.1
  have htail : ∀ k, (∑' n, F (n + b k)) ≤ (1 / 2) ^ (k + 1) * (3 / 4) ^ L (k + 1) :=
    fun k => (hseq k).2.2.1
  have hwU : ∀ k, w (k + 1) ∈ U := fun k => (hseq k).2.2.2.1
  have hbw : ∀ k, 2 * b k < w (k + 1) := fun k => (hseq k).2.2.2.2.1
  have hwH : ∀ k, ∀ h ∈ old X (w k), w (k + 1) - h ∈ X := fun k => (hseq k).2.2.2.2.2.1
  have hwr : ∀ k, b k + (k + 1) ≤ r X (w (k + 1)) := fun k => (hseq k).2.2.2.2.2.2
  have hwmono : StrictMono w := strictMono_nat_of_lt_succ fun k => by
    have := hwb k; have := hbw k; omega
  have hbmono : Monotone b := monotone_nat_of_le_succ fun k => by
    have := hbw k; have := hwb (k + 1); omega
  have hkw : ∀ k, k ≤ w k := fun k => hwmono.id_le k
  have hkb : ∀ k, k ≤ b k := fun k => (hkw k).trans (hwb k).le
  -- the selected pairs
  have hsel : ∀ k, ∃ S ⊆ (pairs X (w (k + 1))).filter (b k ≤ ·), S.card = k + 1 := by
    intro k
    apply exists_subset_card_eq
    have h1 := card_filter_add_card_filter_not (s := pairs X (w (k + 1))) (b k ≤ ·)
    have h2 : ((pairs X (w (k + 1))).filter fun x => ¬ b k ≤ x).card ≤ b k := by
      refine (card_le_card (t := range (b k)) fun x hx => ?_).trans (card_range _).le
      rw [mem_filter] at hx; rw [mem_range]; omega
    have := hwr k
    unfold r at this
    omega
  choose S hSsub hScard using hsel
  let mid (k : ℕ) : Finset ℕ :=
    ({w (k + 1) / 2} : Finset ℕ).filter fun x => 2 * x = w (k + 1) ∧ x ∈ X
  let Ek (k : ℕ) : Finset ℕ :=
    (old X (w k)).image (w (k + 1) - ·) ∪ S k ∪ (S k).image (w (k + 1) - ·) ∪ mid k
  let E : Set ℕ := {x | ∃ k, x ∈ Ek k}
  have hEk : ∀ k, ∀ x ∈ Ek k, b k ≤ x ∧ x ≤ w (k + 1) ∧ x ∈ X := by
    intro k x hx
    have h2 := hbw k
    have h3 := hwb k
    simp only [Ek, mem_union, mem_image] at hx
    rcases hx with ((⟨h, hh, rfl⟩ | hx) | ⟨y, hy, rfl⟩) | hx
    · have := (mem_old.1 hh).1
      exact ⟨by omega, by omega, hwH k h hh⟩
    · have := mem_filter.1 (hSsub k hx)
      rw [mem_pairs] at this
      exact ⟨this.2, by omega, this.1.2.1⟩
    · have := mem_filter.1 (hSsub k hy)
      rw [mem_pairs] at this
      exact ⟨by omega, by omega, this.1.2.2⟩
    · simp only [mid, mem_filter, mem_singleton] at hx
      exact ⟨by omega, by omega, hx.2.2⟩
  have hEkcard : ∀ k, (Ek k).card ≤ (old X (w k)).card + 2 * (k + 1) + 1 := by
    intro k
    have hmid : (mid k).card ≤ 1 := (card_filter_le _ _).trans (card_singleton _).le
    have h1 := card_image_le (s := old X (w k)) (f := (w (k + 1) - ·))
    have h2 := card_image_le (s := S k) (f := (w (k + 1) - ·))
    have h3 := hScard k
    refine (card_union_le _ _).trans ?_
    have h4 := card_union_le ((old X (w k)).image (w (k + 1) - ·) ∪ S k)
      ((S k).image (w (k + 1) - ·))
    have h5 := card_union_le ((old X (w k)).image (w (k + 1) - ·)) (S k)
    omega
  -- the number of reserved points up to `n`
  let e (n : ℕ) : ℕ := ((range (n + 1)).filter (· ∈ E)).card
  have he : ∀ K n, n < b K → e n ≤ L K := by
    intro K n hn
    have hsub : (range (n + 1)).filter (· ∈ E) ⊆ (range K).biUnion Ek := by
      intro x hx
      rw [mem_filter, mem_range] at hx
      obtain ⟨k, hk⟩ := hx.2
      rw [mem_biUnion]
      refine ⟨k, mem_range.2 ?_, hk⟩
      by_contra hc
      have := (hEk k x hk).1
      have := hbmono (not_lt.1 hc)
      omega
    have hsum : ∀ K, ∑ k ∈ range K, (Ek k).card ≤ L K := by
      intro K
      induction K with
      | zero => simp
      | succ K ih =>
        rw [sum_range_succ, hL]
        have := hEkcard K
        omega
    exact (card_le_card hsub).trans (card_biUnion_le.trans (hsum K))
  -- the weighted series
  let W (n : ℕ) : ℝ := F n * (4 / 3) ^ e n
  have hF0 : ∀ n, 0 ≤ F n := fun n => Set.indicator_nonneg (fun _ _ => by positivity) n
  have hW0 : ∀ n, 0 ≤ W n := fun n => mul_nonneg (hF0 n) (by positivity)
  have hblock : ∀ k, ∑ n ∈ Ico (b k) (b (k + 1)), W n ≤ (1 / 2) ^ (k + 1) := by
    intro k
    have h1 : ∑ n ∈ Ico (b k) (b (k + 1)), W n
        ≤ (∑ n ∈ Ico (b k) (b (k + 1)), F n) * (4 / 3) ^ L (k + 1) := by
      rw [sum_mul]
      refine sum_le_sum fun n hn => ?_
      rw [mem_Ico] at hn
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num) (he (k + 1) n hn.2)) (hF0 n)
    have h2 : ∑ n ∈ Ico (b k) (b (k + 1)), F n ≤ ∑' n, F (n + b k) := by
      rw [sum_Ico_eq_sum_range]
      simp_rw [add_comm (b k)]
      exact ((summable_nat_add_iff (b k)).2 hs).sum_le_tsum _ fun n _ => hF0 _
    refine h1.trans ?_
    refine (mul_le_mul_of_nonneg_right (h2.trans (htail k)) (by positivity)).trans ?_
    rw [mul_assoc, ← mul_pow]
    norm_num
  have hWsum : Summable W := by
    refine summable_of_sum_range_le (c := (∑ n ∈ range (b 0), W n) + 1) hW0 fun M => ?_
    have h1 : ∑ n ∈ range M, W n ≤ ∑ n ∈ range (b M), W n :=
      sum_le_sum_of_subset_of_nonneg (range_mono (hkb M)) fun n _ _ => hW0 n
    have h2 : ∀ N, ∑ n ∈ range (b N), W n
        ≤ (∑ n ∈ range (b 0), W n) + (1 - (1 / 2) ^ N) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [← sum_range_add_sum_Ico W (hbmono (Nat.le_succ N))]
        have := hblock N
        have : (1 / 2 : ℝ) ^ (N + 1) = (1 / 2) ^ N / 2 := by rw [pow_succ]; ring
        linarith
    have h3 : (0 : ℝ) ≤ (1 / 2) ^ M := by positivity
    linarith [h2 M]
  -- the grouping of the unreserved points
  have hex : ∀ x, ∃ k, x ≤ w (k + 1) := fun x => ⟨x, (Nat.le_succ x).trans (hkw _)⟩
  let idx (x : ℕ) : ℕ := Nat.find (hex x)
  have hidx : ∀ x k, w k < x → x ≤ w (k + 1) → idx x = k := by
    intro x k h1 h2
    refine (Nat.find_eq_iff _).2 ⟨h2, fun j hj hc => ?_⟩
    have := hwmono.monotone (Nat.succ_le_of_lt hj)
    simp only [Nat.succ_eq_add_one] at this
    omega
  have hEkk : ∀ k z, z ∈ E → w k < z → z ≤ w (k + 1) → z ∈ Ek k := by
    intro k z ⟨j, hj⟩ h1 h2
    have h := hEk j z hj
    have := hwb j
    have e1 := hidx z j (by omega) h.2.1
    have e2 := hidx z k h1 h2
    rwa [← e1.symm.trans e2]
  let Free (k x : ℕ) : Prop := w k < x ∧ x ≤ w (k + 1) ∧ x ∈ X ∧ x ∉ E
  let paired (x : ℕ) : Prop :=
    Free (idx x) x ∧ Free (idx x) (w (idx x + 1) - x) ∧ w (idx x + 1) - x ≠ x
  let p (x : ℕ) : ℕ := if paired x then w (idx x + 1) - x else x
  have hp : Function.Involutive p := by
    intro x
    by_cases hx : paired x
    · have hpx : p x = w (idx x + 1) - x := ite_eq_left hx
      obtain ⟨h1, h2, h3⟩ := hx
      have hi : idx (w (idx x + 1) - x) = idx x := hidx _ _ h2.1 h2.2.1
      have hback : w (idx x + 1) - (w (idx x + 1) - x) = x := by
        have := h1.2.1; omega
      have hy : paired (w (idx x + 1) - x) := by
        refine ⟨by rw [hi]; exact h2, by rw [hi, hback]; exact h1, ?_⟩
        rw [hi, hback]; exact h3.symm
      rw [hpx]
      change (if paired (w (idx x + 1) - x) then _ else _) = x
      rw [ite_eq_left hy, hi, hback]
    · have hpx : p x = x := ite_eq_right hx
      rw [hpx, hpx]
  have hpsum : ∀ x, p x ≠ x → x + p x = w (idx x + 1) := by
    intro x hx
    by_cases h : paired x
    · have hpx : p x = w (idx x + 1) - x := ite_eq_left h
      have := h.1.2.1
      omega
    · exact absurd (ite_eq_right h) hx
  let g (x : ℕ) : ℕ := min x (p x)
  let s (x : ℕ) : Bool := decide (p x < x)
  have hg : ∀ u v, g u = g v → v = u ∨ v = p u := by
    intro u v h
    have h' : min u (p u) = min v (p v) := h
    have : u = v ∨ u = p v ∨ p u = v ∨ p u = p v := by
      rcases min_choice u (p u) with a | a <;> rcases min_choice v (p v) with c | c <;>
        rw [a, c] at h' <;> tauto
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1.symm
    · exact Or.inr (by rw [h1, hp v])
    · exact Or.inr h1.symm
    · exact Or.inl (hp.injective h1).symm
  have hgs : ∀ u v, u ≠ v → g u = g v → s u ≠ s v := by
    intro u v huv h
    rcases hg u v h with h1 | h1
    · exact absurd h1.symm huv
    · have h2 : p v = u := by rw [h1, hp u]
      intro hs'
      have h3 : (p u < u) ↔ (p v < v) := by simpa [s] using hs'
      rw [h2, ← h1] at h3
      omega
  -- the tests, each listed infinitely often
  obtain ⟨en, hen⟩ := exists_surjective_nat (Bool × Finset ℕ × Finset ℕ)
  let f (k : ℕ) := en (Nat.unpair k).1
  have hf : ∀ t N, ∃ k, N ≤ k ∧ f k = t := by
    intro t N
    obtain ⟨a, rfl⟩ := hen t
    exact ⟨Nat.pair a N, Nat.right_le_pair _ _, by simp [f, Nat.unpair_pair]⟩
  let Valid (k : ℕ) (χ : ℕ → Bool) (t : Bool × Finset ℕ × Finset ℕ) : Prop :=
    t.2.1 ⊆ old X (w k) ∧ t.2.2 ⊆ old X (w k) ∧ (∀ x ∈ t.2.1, χ x = t.1) ∧
      (∀ x ∈ t.2.2, χ x = !t.1) ∧ t.2.1.card = t.2.2.card + cond t.1 1 0
  let tst (k : ℕ) (χ : ℕ → Bool) : Bool × Finset ℕ × Finset ℕ :=
    if Valid k χ (f k) then f k else (false, ∅, ∅)
  have htst_valid : ∀ k χ, Valid k χ (tst k χ) := by
    intro k χ
    by_cases h : Valid k χ (f k)
    · rw [show tst k χ = f k from ite_eq_left h]; exact h
    · rw [show tst k χ = (false, ∅, ∅) from ite_eq_right h]
      simp [Valid]
  have htst_congr : ∀ k χ χ', (∀ x ∈ old X (w k), χ x = χ' x) → tst k χ = tst k χ' := by
    intro k χ χ' h
    have : Valid k χ (f k) ↔ Valid k χ' (f k) := by
      refine and_congr_right fun h1 => and_congr_right fun h2 => and_congr ?_ (and_congr ?_ Iff.rfl)
      · exact forall₂_congr fun x hx => by rw [h x (h1 hx)]
      · exact forall₂_congr fun x hx => by rw [h x (h2 hx)]
    simp only [tst, this]
  -- the colouring determined by the coins `σ`
  let rule (σ : ℕ → Bool) (k : ℕ) (t : Bool × Finset ℕ × Finset ℕ) (c : Bool) (x : ℕ) : Bool :=
    if w (k + 1) - x ∈ old X (w k) then reflected t c (w (k + 1) - x)
    else if x ∈ E then !t.1
    else σ (g x) ^^ s x
  let stage (σ : ℕ → Bool) : ℕ → ℕ → Bool :=
    Nat.rec (fun _ => false) fun k χ x =>
      if x ≤ w k then χ x else rule σ k (tst k χ) (χ (w (k + 1) - x)) x
  let col (σ : ℕ → Bool) (x : ℕ) : Bool := stage σ x x
  have hstage : ∀ σ k j x, k ≤ j → x ≤ w k → stage σ j x = stage σ k x := by
    intro σ k j x hkj hx
    induction j, hkj using Nat.le_induction with
    | base => rfl
    | succ j hkj ih =>
      have : x ≤ w j := hx.trans (hwmono.monotone hkj)
      exact (ite_eq_left this).trans ih
  have hcol : ∀ σ k x, x ≤ w k → col σ x = stage σ k x := by
    intro σ k x hx
    have h1 := hstage σ x (max x k) x (le_max_left _ _) (hkw x)
    have h2 := hstage σ k (max x k) x (le_max_right _ _) hx
    exact h1.symm.trans h2
  have hcol_new : ∀ σ k x, w k < x → x ≤ w (k + 1) →
      col σ x = rule σ k (tst k (col σ)) (col σ (w (k + 1) - x)) x := by
    intro σ k x h1 h2
    rw [hcol σ (k + 1) x h2]
    change (if x ≤ w k then _
      else rule σ k (tst k (stage σ k)) (stage σ k (w (k + 1) - x)) x) = _
    rw [ite_eq_right (by omega)]
    have hcongr : ∀ y ∈ old X (w k), stage σ k y = col σ y :=
      fun y hy => (hcol σ k y (mem_old.1 hy).1).symm
    rw [htst_congr k (stage σ k) (col σ) hcongr]
    by_cases h : w (k + 1) - x ∈ old X (w k)
    · rw [hcongr _ h]
    · simp only [rule, ite_eq_right h]
  have hcol_free : ∀ σ x, x ∈ X → x ∉ E → col σ x = (σ (g x) ^^ s x) := by
    intro σ x hxX hxE
    have hx0 := hX x hxX
    have h2 : x ≤ w (idx x + 1) := Nat.find_spec (hex x)
    have h1 : w (idx x) < x := by
      rcases Nat.eq_zero_or_pos (idx x) with h | h
      · rw [h, hw0]; exact hx0
      · have := Nat.find_min (hex x) (show idx x - 1 < idx x by omega)
        rw [Nat.sub_add_cancel h] at this
        omega
    rw [hcol_new σ _ x h1 h2]
    have hn : w (idx x + 1) - x ∉ old X (w (idx x)) := by
      intro h
      apply hxE
      refine ⟨idx x, ?_⟩
      simp only [Ek, mem_union, mem_image]
      exact Or.inl (Or.inl (Or.inl ⟨_, h, by omega⟩))
    simp only [rule, ite_eq_right hn, ite_eq_right hxE]
  -- colours at the reflected points and at the other reserved points
  have hcol_refl : ∀ σ k h, h ∈ old X (w k) →
      (col σ (w (k + 1) - h) = (tst k (col σ)).1 ↔
        h ∈ (tst k (col σ)).2.1 ∨
          (col σ h = !(tst k (col σ)).1 ∧ h ∉ (tst k (col σ)).2.2)) := by
    intro σ k h hh
    have h1 := (mem_old.1 hh).1
    have h2 := hwb k
    have h3 := hbw k
    have e1 : w (k + 1) - (w (k + 1) - h) = h := by omega
    rw [hcol_new σ k _ (by omega) (by omega)]
    simp only [rule]
    rw [e1, ite_eq_left hh]
    exact reflected_eq_iff _ _ _
  have hcol_res : ∀ σ k x, x ∈ Ek k → w (k + 1) - x ∉ old X (w k) →
      col σ x = !(tst k (col σ)).1 := by
    intro σ k x hx hn
    have h := hEk k x hx
    have := hwb k
    rw [hcol_new σ k x (by omega) h.2.1]
    have hxE : x ∈ E := ⟨k, hx⟩
    simp only [rule, ite_eq_right hn, ite_eq_left hxE]
  -- Borel-Cantelli
  let M (K : Finset ℕ) (n : ℕ) : Finset ℕ :=
    (pairs X n).filter fun x => x ∉ E ∧ n - x ∉ E ∧ x ∉ K ∧ n - x ∉ K
  let bad (C : Bool) (K : Finset ℕ) (n : ℕ) : Set (ℕ → Bool) :=
    {σ | n ∈ U ∧ n ∉ Set.range w ∧
      ∀ x ∈ M K n, ¬ ((σ (g x) ^^ s x) = C ∧ (σ (g (n - x)) ^^ s (n - x)) = C)}
  have hbad : ∀ C K n, coins (bad C K n) ≤ ENNReal.ofReal (W n * (4 / 3) ^ K.card) := by
    intro C K n
    by_cases hn : n ∈ U ∧ n ∉ Set.range w
    swap
    · have : bad C K n = ∅ := by
        ext σ
        simp only [bad, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact fun h => hn ⟨h.1, h.2.1⟩
      rw [this, measure_empty]; exact zero_le
    let pt (q : M K n × Bool) : ℕ := cond q.2 (n - q.1.1) q.1.1
    have hM : ∀ x ∈ M K n, 2 * x < n := by
      intro x hx
      exact (mem_pairs.1 (mem_filter.1 hx).1).1
    have hptinj : Function.Injective pt := by
      rintro ⟨⟨x, hx⟩, c⟩ ⟨⟨y, hy⟩, d⟩ h
      have := hM x hx
      have := hM y hy
      cases c <;> cases d <;> simp only [pt, Bool.cond_false, Bool.cond_true] at h
      · subst h; rfl
      · omega
      · omega
      · have : x = y := by omega
        subst this; rfl
    have h := coins_good_le (κ := M K n) (fun q => g (pt q)) (fun q => s (pt q) ^^ !C)
      (by
        intro u v huv he' hs'
        exact hgs (pt u) (pt v) (fun h => huv (hptinj h)) he' (Bool.xor_left_inj.1 hs'))
      (by
        rintro ⟨x, hx⟩ hc
        have h2 := hM x hx
        change g x = g (n - x) at hc
        rcases hg _ _ hc with h | h
        · omega
        · have hne : p x ≠ x := by omega
          have := hpsum x hne
          exact hn.2 ⟨idx x + 1, by omega⟩)
    have hsub : bad C K n ⊆ {σ | Good (fun q => g (pt q)) (fun q => s (pt q) ^^ !C) σ} := by
      intro σ hσ k hk
      apply hσ.2.2 k.1 k.2
      have : ∀ a c : Bool, (a ^^ (c ^^ !C)) = true → (a ^^ c) = C := by
        intro a c; revert a c; cases C <;> decide
      exact ⟨this _ _ hk.1, this _ _ hk.2⟩
    refine (measure_mono hsub).trans (h.trans (ENNReal.ofReal_le_ofReal ?_))
    rw [Fintype.card_coe]
    have hcount : r X n ≤ (M K n).card + (e n + K.card) := by
      have h1 := r_le_card_filter_add X n (((range (n + 1)).filter (· ∈ E)) ∪ K)
      have h2 := card_union_le ((range (n + 1)).filter (· ∈ E)) K
      have h3 : ((pairs X n).filter fun x => x ∉ ((range (n + 1)).filter (· ∈ E)) ∪ K ∧
          n - x ∉ ((range (n + 1)).filter (· ∈ E)) ∪ K) ⊆ M K n := by
        intro x hx
        rw [mem_filter] at hx
        have hx2 := (mem_pairs.1 hx.1).1
        simp only [mem_union, mem_filter, mem_range, not_or, not_and] at hx
        exact mem_filter.2 ⟨hx.1, hx.2.1.1 (by omega), hx.2.2.1 (by omega), hx.2.1.2, hx.2.2.2⟩
      have := card_le_card h3
      change r X n ≤ (M K n).card + (((range (n + 1)).filter (· ∈ E)).card + K.card)
      omega
    have hFn : F n = (3 / 4 : ℝ) ^ r X n := Set.indicator_of_mem hn.1 _
    have hval : W n * (4 / 3) ^ K.card = (3 / 4) ^ r X n * (4 / 3) ^ (e n + K.card) := by
      simp only [W, hFn]; rw [mul_assoc, ← pow_add]
    rw [hval]
    have hinv : ∀ m : ℕ, (3 / 4 : ℝ) ^ m * (4 / 3) ^ m = 1 := by
      intro m; rw [← mul_pow]; norm_num
    have h4 : (3 / 4 : ℝ) ^ ((M K n).card + (e n + K.card)) ≤ (3 / 4) ^ r X n :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hcount
    have h5 := mul_le_mul_of_nonneg_right h4
      (show (0 : ℝ) ≤ (4 / 3) ^ (e n + K.card) by positivity)
    rw [pow_add, mul_assoc, hinv, mul_one] at h5
    exact h5
  have hae : ∀ᵐ σ ∂coins, ∀ C K, ∀ᶠ n in atTop, σ ∉ bad C K n := by
    rw [ae_all_iff]; intro C
    rw [ae_all_iff]; intro K
    apply ae_eventually_notMem
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum (hbad C K))
    exact (hWsum.mul_right _).tsum_ofReal_ne_top
  obtain ⟨σ, hσ⟩ := hae.exists
  set χ := col σ with hχ
  -- every exchange
  let side (C : Bool) : Set ℕ := {x | x ∈ X ∧ χ x = C}
  have hmain : ∀ (C : Bool) (P J : Finset ℕ), (P : Set ℕ) ⊆ side C → (J : Set ℕ) ⊆ side (!C) →
      (IsBasisFor U ((side C \ P) ∪ J) ↔ P.card < J.card + cond C 1 0) := by
    intro C P J hPC hJC
    -- eventually all points of the exchange are old
    set k0 := (P ∪ J).sup id with hk0
    have hold : ∀ k, k0 ≤ k → P ⊆ old X (w k) ∧ J ⊆ old X (w k) := by
      intro k hk
      have key : ∀ x ∈ P ∪ J, x ∈ X → x ∈ old X (w k) := by
        intro x hx hxX
        have : x ≤ k0 := le_sup (f := id) hx
        exact mem_old.2 ⟨this.trans (hk.trans (hkw k)), hxX⟩
      exact ⟨fun x hx => key x (mem_union_left _ hx) (hPC hx).1,
        fun x hx => key x (mem_union_right _ hx) (hJC hx).1⟩
    have hnew : ∀ x, w k0 < x → x ∉ P ∧ x ∉ J := by
      intro x hx
      have h := hold k0 le_rfl
      exact ⟨fun hc => by have := (mem_old.1 (h.1 hc)).1; omega,
        fun hc => by have := (mem_old.1 (h.2 hc)).1; omega⟩
    constructor
    · intro hbas
      by_contra hcon
      obtain ⟨R, hRP, hRcard⟩ := exists_subset_card_eq (s := P) (n := J.card + cond C 1 0)
        (not_lt.1 hcon)
      obtain ⟨N, hN⟩ := hbas
      obtain ⟨k, hk, hfk⟩ := hf (C, R, J) (k0 + N)
      have hkk : k0 ≤ k := by omega
      have htk : tst k χ = (C, R, J) := by
        have : Valid k χ (f k) := by
          rw [hfk]
          exact ⟨hRP.trans (hold k hkk).1, (hold k hkk).2, fun x hx => (hPC (hRP hx)).2,
            fun x hx => (hJC hx).2, hRcard⟩
        rw [show tst k χ = f k from ite_eq_left this, hfk]
      have hNw : N ≤ w (k + 1) := by
        have := hkw (k + 1); omega
      obtain ⟨x, hx, y, hy, hxy⟩ := hN _ (hwU k) hNw
      have hYX : ∀ z ∈ (side C \ P) ∪ J, z ∈ X ∧ (z ∉ J → χ z = C ∧ z ∉ P) := by
        rintro z (hz | hz)
        · exact ⟨hz.1.1, fun _ => ⟨hz.1.2, hz.2⟩⟩
        · exact ⟨(hJC hz).1, fun h => absurd hz h⟩
      have hxpos := hX x (hYX x hx).1
      have hypos := hX y (hYX y hy).1
      have hwk0 : w k0 ≤ w k := hwmono.monotone hkk
      have h2 := hbw k
      have h3 := hwb k
      -- an old summand is impossible
      have hold_summand : ∀ x y, x ∈ (side C \ P) ∪ J → y ∈ (side C \ P) ∪ J →
          x + y = w (k + 1) → x ≤ w k → False := by
        intro x y hx hy hxy hxk
        have hypos := hX y (hYX y hy).1
        have hxo : x ∈ old X (w k) := mem_old.2 ⟨hxk, (hYX x hx).1⟩
        have hyv : y = w (k + 1) - x := by omega
        have hyn := hnew y (by omega)
        have hyC := ((hYX y hy).2 hyn.2).1
        rw [hyv] at hyC
        have hr' := hcol_refl σ k x hxo
        rw [← hχ, htk] at hr'
        rcases hr'.1 hyC with hR | ⟨hD, hT⟩
        · have hxR : x ∈ R := hR
          have hxC : χ x = C := (hPC (hRP hxR)).2
          rcases hx with hx | hx
          · exact hx.2 (hRP hxR)
          · have := (hJC hx).2
            rw [hxC] at this
            exact Bool.not_ne_self C this.symm
        · rcases hx with hx | hx
          · have := hx.1.2
            have h' : χ x = !C := hD
            rw [this] at h'
            exact Bool.not_ne_self C h'.symm
          · exact hT hx
      by_cases hxk : x ≤ w k
      · exact hold_summand x y hx hy hxy hxk
      by_cases hyk : y ≤ w k
      · exact hold_summand y x hy hx (by omega) hyk
      -- both summands are new
      have hxn := hnew x (by omega)
      have hyn := hnew y (by omega)
      have hxC := ((hYX x hx).2 hxn.2).1
      have hyC := ((hYX y hy).2 hyn.2).1
      have hres : ∀ z z', z + z' = w (k + 1) → w k < z → w k < z' → χ z = C → z ∉ E := by
        intro z z' h1 h4 h5 hzC hzE
        have hz := hEkk k z hzE h4 (by omega)
        have := hcol_res σ k z hz (fun hc => by have := (mem_old.1 hc).1; omega)
        rw [← hχ, htk, hzC] at this
        exact Bool.not_ne_self C this.symm
      have hxE := hres x y hxy (by omega) (by omega) hxC
      have hyE := hres y x (by omega) (by omega) (by omega) hyC
      by_cases hne : y = x
      · apply hxE
        refine ⟨k, ?_⟩
        simp only [Ek, mem_union]
        refine Or.inr (mem_filter.2 ⟨mem_singleton.2 (by omega), by omega, (hYX x hx).1⟩)
      have hix : idx x = k := hidx x k (by omega) (by omega)
      have hyx : w (k + 1) - x = y := by omega
      have hpx : p x = y := by
        have : paired x := by
          refine ⟨?_, ?_, ?_⟩ <;> rw [hix]
          · exact ⟨by omega, by omega, (hYX x hx).1, hxE⟩
          · rw [hyx]; exact ⟨by omega, by omega, (hYX y hy).1, hyE⟩
          · rw [hyx]; exact hne
        rw [show p x = w (idx x + 1) - x from ite_eq_left this, hix, hyx]
      have hgxy : g x = g y := by
        have : p y = x := by rw [← hpx, hp x]
        simp only [g, hpx, this, min_comm]
      apply hgs x y (Ne.symm hne) hgxy
      rw [hχ, hcol_free σ x (hYX x hx).1 hxE] at hxC
      rw [hχ, hcol_free σ y (hYX y hy).1 hyE, ← hgxy] at hyC
      exact Bool.xor_right_inj.1 (hxC.trans hyC.symm)
    · intro hPJ
      -- the non-test sums
      obtain ⟨N1, hN1⟩ := eventually_atTop.1 (hσ C P)
      refine ⟨max N1 (w (k0 + 1) + 1), fun n hnU hn => ?_⟩
      by_cases hnw : n ∈ Set.range w
      swap
      · have h := hN1 n (le_trans (le_max_left _ _) hn)
        have : ∃ x ∈ M P n, (σ (g x) ^^ s x) = C ∧ (σ (g (n - x)) ^^ s (n - x)) = C := by
          by_contra hc
          exact h ⟨hnU, hnw, fun x hx hcc => hc ⟨x, hx, hcc⟩⟩
        obtain ⟨x, hx, c1, c2⟩ := this
        change x ∈ (pairs X n).filter (fun x => x ∉ E ∧ n - x ∉ E ∧ x ∉ P ∧ n - x ∉ P) at hx
        rw [mem_filter, mem_pairs] at hx
        obtain ⟨⟨h2x, hxX, hyX⟩, hxE, hyE, hxP, hyP⟩ := hx
        refine ⟨x, Or.inl ⟨⟨hxX, ?_⟩, hxP⟩, n - x, Or.inl ⟨⟨hyX, ?_⟩, hyP⟩, by omega⟩
        · rw [hχ, hcol_free σ x hxX hxE]; exact c1
        · rw [hχ, hcol_free σ _ hyX hyE]; exact c2
      -- the test sums
      obtain ⟨j, rfl⟩ := hnw
      have hj : k0 + 1 < j := by
        by_contra hc
        have := hwmono.monotone (not_lt.1 hc)
        have := le_trans (le_max_right _ _) hn
        omega
      obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      have hkk : k0 ≤ k := by omega
      have h2 := hbw k
      have h3 := hwb k
      have hwk0 : w k0 ≤ w k := hwmono.monotone hkk
      have hval := htst_valid k χ
      rcases htk' : tst k χ with ⟨C', R, T⟩
      rw [htk'] at hval
      obtain ⟨hRo, hTo, hRc, hTc, hcard⟩ := hval
      simp only at hRo hTo hRc hTc hcard
      by_cases hC : C' = C
      · subst C'
        -- an old point of `(R \ P) ∪ (J \ T)` represents the sum
        have hne : ∃ h, (h ∈ R ∧ h ∉ P) ∨ (h ∈ J ∧ h ∉ T) := by
          by_contra hc
          have hRP : R ⊆ P := fun h hh => by_contra fun hn => hc ⟨h, Or.inl ⟨hh, hn⟩⟩
          have hJT : J ⊆ T := fun h hh => by_contra fun hn => hc ⟨h, Or.inr ⟨hh, hn⟩⟩
          have := card_le_card hRP
          have := card_le_card hJT
          omega
        obtain ⟨h, hh⟩ := hne
        have hho : h ∈ old X (w k) := by
          rcases hh with hh | hh
          · exact hRo hh.1
          · exact (hold k hkk).2 hh.1
        have hhk := (mem_old.1 hho).1
        have hrefl := hcol_refl σ k h hho
        rw [← hχ, htk'] at hrefl
        have hyX := hwH k h hho
        have hyn := hnew (w (k + 1) - h) (by omega)
        refine ⟨h, ?_, w (k + 1) - h, Or.inl ⟨⟨hyX, ?_⟩, hyn.1⟩, by omega⟩
        · rcases hh with hh | hh
          · exact Or.inl ⟨⟨(mem_old.1 hho).2, hRc h hh.1⟩, hh.2⟩
          · exact Or.inr hh.1
        · refine hrefl.2 ?_
          rcases hh with hh | hh
          · exact Or.inl hh.1
          · exact Or.inr ⟨(hJC hh.1).2, hh.2⟩
      · -- a selected pair survives the exchange
        have hC' : (!C') = C := by
          revert hC; cases C <;> cases C' <;> simp
        obtain ⟨x, hx⟩ : (S k).Nonempty := by
          rw [← card_pos, hScard]; omega
        have hx' := mem_filter.1 (hSsub k hx)
        rw [mem_pairs] at hx'
        obtain ⟨⟨h2x, hxX, hyX⟩, hbx⟩ := hx'
        have hxEk : x ∈ Ek k := by
          simp only [Ek, mem_union]; exact Or.inl (Or.inl (Or.inr hx))
        have hyEk : w (k + 1) - x ∈ Ek k := by
          simp only [Ek, mem_union]; exact Or.inl (Or.inr (mem_image_of_mem _ hx))
        have hcx : χ x = C := by
          have := hcol_res σ k x hxEk (fun hc => by have := (mem_old.1 hc).1; omega)
          rw [← hχ, htk'] at this
          rw [this]; exact hC'
        have hcy : χ (w (k + 1) - x) = C := by
          have := hcol_res σ k _ hyEk (fun hc => by have := (mem_old.1 hc).1; omega)
          rw [← hχ, htk'] at this
          rw [this]; exact hC'
        exact ⟨x, Or.inl ⟨⟨hxX, hcx⟩, (hnew x (by omega)).1⟩, w (k + 1) - x,
          Or.inl ⟨⟨hyX, hcy⟩, (hnew _ (by omega)).1⟩, by omega⟩
  refine ⟨side true, fun x hx => hx.1, fun F' G' hF' hG' hFfin hGfin => ?_⟩
  have hcompl : X \ side true = side false := by
    ext x; simp [side]
  rw [hcompl] at hG' ⊢
  have h1 := hmain true hFfin.toFinset hGfin.toFinset (by simpa using hF') (by simpa using hG')
  have h2 := hmain false hGfin.toFinset hFfin.toFinset (by simpa using hG') (by simpa using hF')
  rw [Set.ncard_eq_toFinset_card _ hFfin, Set.ncard_eq_toFinset_card _ hGfin]
  simp only [Set.Finite.coe_toFinset, Bool.cond_true, Bool.cond_false, add_zero] at h1 h2
  exact ⟨h1.trans Nat.lt_succ_iff, h2⟩

/-! ## Theorem 2 -/

/-- **Theorem 2.** Let `X` be a set of positive integers and `U` an infinite set with
`∑_{n ∈ U} (3/4) ^ r(n) < ∞`. Then finite reflection into `X`, the existence of an oscillating
basis inside `X`, and the existence of an oscillating partition of `X` are equivalent. -/
theorem theorem2 {X U : Set ℕ} (hX : ∀ x ∈ X, 0 < x) (hU : U.Infinite)
    (hs : Summable fun n : U => (3 / 4 : ℝ) ^ r X n) :
    List.TFAE [Reflects X U, ∃ A ⊆ X, OscillatingBasis X U A,
      ∃ A ⊆ X, OscillatingPartition X U A] := by
  have hs' : Summable (U.indicator fun n => (3 / 4 : ℝ) ^ r X n) :=
    (summable_subtype_iff_indicator (f := fun n => (3 / 4 : ℝ) ^ r X n)).1 hs
  tfae_have 1 → 3 := exists_oscillatingPartition hX hs'
  tfae_have 3 → 2 := fun ⟨A, hA, h⟩ =>
    ⟨A, hA, fun F G hF hG hFf hGf => (h F G hF hG hFf hGf).1⟩
  tfae_have 2 → 1 := fun ⟨_, hA, h⟩ => reflects_of_oscillatingBasis hU (r_tendsto hs') hA h
  tfae_finish

/-! ## Counting representations -/

/-- The bound `r(n) ≥ |X ∩ [1, n)| - n / 2`. -/
lemma two_mul_count_le (X : Set ℕ) (n : ℕ) :
    2 * ((Ico 1 n).filter (· ∈ X)).card ≤ 2 * r X n + n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  set S := (Ico 1 n).filter (· ∈ X) with hS
  set T := S.image (n - ·) with hT
  have hmemS : ∀ x, x ∈ S ↔ (1 ≤ x ∧ x < n) ∧ x ∈ X := by simp [hS]
  have hTcard : T.card = S.card := by
    refine card_image_of_injOn fun x hx y hy h => ?_
    rw [mem_coe, hmemS] at hx hy
    omega
  have hTsub : T ⊆ Ico 1 n := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    rw [hmemS] at hx
    rw [mem_Ico]; omega
  have hunion : (S ∪ T).card ≤ n - 1 := by
    refine (card_le_card (union_subset (filter_subset _ _) hTsub)).trans ?_
    simp
  have hinter : S ∩ T ⊆ pairs X n ∪ (pairs X n).image (n - ·) ∪ {n / 2} := by
    intro x hx
    rw [mem_inter] at hx
    obtain ⟨y, hy, hyx⟩ := mem_image.1 hx.2
    have hxS := (hmemS x).1 hx.1
    have hyS := (hmemS y).1 hy
    have hnx : n - x = y := by omega
    simp only [mem_union, mem_image, mem_singleton, mem_pairs]
    rcases lt_trichotomy (2 * x) n with h | h | h
    · exact Or.inl (Or.inl ⟨h, hxS.2, hnx ▸ hyS.2⟩)
    · exact Or.inr (by omega)
    · refine Or.inl (Or.inr ⟨y, ⟨by omega, hyS.2, ?_⟩, hyx⟩)
      rw [hyx]; exact hxS.2
  have h1 := (card_le_card hinter).trans (card_union_le _ _)
  have h2 := card_union_le (pairs X n) ((pairs X n).image (n - ·))
  have h3 := card_image_le (s := pairs X n) (f := (n - ·))
  have h4 := card_union_add_card_inter S T
  rw [card_singleton] at h1
  unfold r
  omega

/-- A linear lower bound on `r` gives the series hypothesis. -/
lemma summable_of_linear {X : Set ℕ} {c C : ℝ} (hc : 0 < c)
    (h : ∀ᶠ n : ℕ in atTop, c * n - C ≤ r X n) :
    Summable fun n => (3 / 4 : ℝ) ^ r X n := by
  have hq : (0 : ℝ) < 3 / 4 := by norm_num
  have hgeo : Summable fun n : ℕ => (3 / 4 : ℝ) ^ (-C) * ((3 / 4 : ℝ) ^ c) ^ n :=
    (summable_geometric_of_lt_one (by positivity)
      (Real.rpow_lt_one hq.le (by norm_num) hc)).mul_left _
  refine hgeo.of_norm_bounded_eventually_nat (h.mono fun n hn => ?_)
  rw [Real.norm_of_nonneg (by positivity), ← Real.rpow_natCast ((3 / 4 : ℝ) ^ c),
    ← Real.rpow_mul hq.le, ← Real.rpow_add hq, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge hq (by norm_num) (by linarith)

/-! ## The squarefree case -/

/-- The set `Q` of positive squarefree integers. -/
def Q : Set ℕ := {n | 0 < n ∧ Squarefree n}

lemma sum_inv_sq_primes (N : ℕ) :
    ∑ p ∈ (range (N + 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 35 / 72 := by
  set J := (range N).image fun k => 2 * (k + 2) + 1 with hJ
  have hsub : (range (N + 1)).filter Nat.Prime ⊆ {2, 3} ∪ J := by
    intro p hp
    rw [mem_filter, mem_range] at hp
    rw [mem_union]
    rcases hp.2.eq_two_or_odd with h | h
    · exact Or.inl (by simp [h])
    · have := hp.2.two_le
      by_cases h3 : p = 3
      · exact Or.inl (by simp [h3])
      · refine Or.inr (mem_image.2 ⟨p / 2 - 2, mem_range.2 (by omega), by omega⟩)
  have htel : ∀ M : ℕ, ∑ k ∈ range M, (1 : ℝ) / (4 * (k + 2) * (k + 3))
      = 1 / 8 - 1 / (4 * (M + 2)) := by
    intro M
    induction M with
    | zero => norm_num
    | succ M ih =>
      rw [sum_range_succ, ih]
      push_cast
      field_simp
      ring
  have hJsum : ∑ p ∈ J, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 / 8 := by
    rw [hJ, sum_image (fun a _ b _ h => by omega)]
    have : ∑ k ∈ range N, (1 : ℝ) / ((2 * (k + 2) + 1 : ℕ) : ℝ) ^ 2
        ≤ ∑ k ∈ range N, (1 : ℝ) / (4 * (k + 2) * (k + 3)) := by
      refine sum_le_sum fun k _ => ?_
      apply one_div_le_one_div_of_le (by positivity)
      push_cast
      nlinarith
    refine this.trans ?_
    rw [htel]
    have : (0 : ℝ) ≤ 1 / (4 * (N + 2)) := by positivity
    linarith
  have hdisj : Disjoint ({2, 3} : Finset ℕ) J := by
    rw [disjoint_left]
    intro a ha haJ
    obtain ⟨k, _, rfl⟩ := mem_image.1 haJ
    simp at ha
  refine (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans ?_
  rw [sum_union hdisj, sum_pair (by norm_num)]
  norm_num
  norm_num at hJsum
  linarith

/-- At most `35 N / 72` of the integers in `[1, N]` are not squarefree. -/
lemma count_not_squarefree (N : ℕ) :
    72 * ((Ioc 0 N).filter fun m => ¬ Squarefree m).card ≤ 35 * N := by
  set P := (range (N + 1)).filter Nat.Prime with hP
  have hsub : ((Ioc 0 N).filter fun m => ¬ Squarefree m)
      ⊆ P.biUnion fun p => (Ioc 0 N).filter fun m => p * p ∣ m := by
    intro m hm
    rw [mem_filter, mem_Ioc, Nat.squarefree_iff_prime_squarefree] at hm
    obtain ⟨p, hp⟩ := not_forall.1 hm.2
    rw [Classical.not_imp, not_not] at hp
    have h1 : p ≤ m := (Nat.le_mul_self p).trans (Nat.le_of_dvd hm.1.1 hp.2)
    exact mem_biUnion.2 ⟨p, mem_filter.2 ⟨mem_range.2 (by omega), hp.1⟩,
      mem_filter.2 ⟨mem_Ioc.2 hm.1, hp.2⟩⟩
  have h1 : (((Ioc 0 N).filter fun m => ¬ Squarefree m).card : ℝ)
      ≤ ∑ p ∈ P, (N : ℝ) * (1 / (p : ℝ) ^ 2) := by
    have h := (card_le_card hsub).trans card_biUnion_le
    refine (Nat.cast_le.2 h).trans ?_
    rw [Nat.cast_sum]
    refine sum_le_sum fun p _ => ?_
    rw [Nat.Ioc_filter_dvd_card_eq_div, mul_one_div, sq, ← Nat.cast_mul]
    exact Nat.cast_div_le
  rw [← mul_sum] at h1
  have h2 := h1.trans (mul_le_mul_of_nonneg_left (sum_inv_sq_primes N) (Nat.cast_nonneg N))
  have h3 : (72 : ℝ) * (((Ioc 0 N).filter fun m => ¬ Squarefree m).card : ℝ) ≤ 35 * N := by
    linarith
  exact_mod_cast h3

/-- The bound `r(n) ≥ (n - 37) / 72` for the squarefree integers. -/
lemma le_r_squarefree (n : ℕ) : n ≤ 72 * r Q n + 37 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · omega
  have h1 := two_mul_count_le Q n
  have h2 := count_not_squarefree (n - 1)
  have h3 := card_filter_add_card_filter_not (s := Ioc 0 (n - 1)) Squarefree
  have h4 : (Ico 1 n).filter (· ∈ Q) = (Ioc 0 (n - 1)).filter Squarefree := by
    refine Finset.ext fun x => ?_
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Ico, Finset.mem_Ioc]
    change _ ∧ (0 < x ∧ Squarefree x) ↔ _
    constructor
    · rintro ⟨h, _, hs⟩; exact ⟨by omega, hs⟩
    · rintro ⟨h, hs⟩; exact ⟨by omega, by omega, hs⟩
  rw [h4] at h1
  rw [Nat.card_Ioc] at h3
  omega

lemma summable_squarefree : Summable fun n => (3 / 4 : ℝ) ^ r Q n := by
  refine summable_of_linear (c := 1 / 72) (C := 37 / 72) (by norm_num)
    (Eventually.of_forall fun n => ?_)
  have : (n : ℝ) ≤ 72 * r Q n + 37 := by exact_mod_cast le_r_squarefree n
  linarith

/-- Simultaneous reflections: every finite `H ⊆ Q` has arbitrarily large `w` with `w - H ⊆ Q`. -/
lemma reflects_squarefree : Reflects Q Set.univ := by
  intro H hH N
  set P := 2 * H.card + 1 with hP
  set M := ∏ p ∈ (range (P + 1)).filter Nat.Prime, p ^ 2 with hM
  have hMpos : 0 < M := prod_pos fun p hp => pow_pos (mem_filter.1 hp).2.pos _
  set T := N + H.sup id with hT
  set s := 2 * (H.card * M + T + 1) with hs
  set L := s ^ 2 with hL
  set K := Nat.sqrt (M * L) with hK
  set I := (Ioc P K).filter Nat.Prime with hI
  set bad := H.biUnion fun h => I.biUnion fun p => (Ioc T L).filter fun t => p ^ 2 ∣ M * t - h
    with hbad
  have hHT : ∀ h ∈ H, h ≤ T := fun h hh => by
    have : h ≤ H.sup id := le_sup (f := id) hh
    omega
  have hMt : ∀ t, t ≤ M * t := fun t => Nat.le_mul_of_pos_left t hMpos
  have hone : ∀ h ∈ H, ∀ p ∈ I,
      ((Ioc T L).filter fun t => p ^ 2 ∣ M * t - h).card ≤ L / p ^ 2 + 1 := by
    intro h hh p hp
    rw [hI, mem_filter, mem_Ioc] at hp
    have hcop : Nat.Coprime (p ^ 2) M := by
      refine Nat.Coprime.pow_left _ (Nat.Coprime.prod_right fun q hq => ?_)
      rw [mem_filter, mem_range] at hq
      exact Nat.Coprime.pow_right _ ((Nat.coprime_primes hp.2 hq.2).2 (by omega))
    refine (card_le_card_of_injOn (fun t => t / p ^ 2) (t := range (L / p ^ 2 + 1))
      (fun t ht => ?_) (fun t ht t' ht' e => ?_)).trans (card_range _).le
    · rw [mem_coe, mem_filter, mem_Ioc] at ht
      exact mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right ht.1.2))
    · rw [mem_coe, mem_filter, mem_Ioc] at ht ht'
      have m1 : h ≡ M * t [MOD p ^ 2] :=
        (Nat.modEq_iff_dvd' (by have := hHT h hh; have := hMt t; omega)).2 ht.2
      have m2 : h ≡ M * t' [MOD p ^ 2] :=
        (Nat.modEq_iff_dvd' (by have := hHT h hh; have := hMt t'; omega)).2 ht'.2
      have m3 : t ≡ t' [MOD p ^ 2] :=
        Nat.ModEq.cancel_left_of_coprime hcop (m1.symm.trans m2)
      have a := Nat.div_add_mod t (p ^ 2)
      have b := Nat.div_add_mod t' (p ^ 2)
      simp only at e
      rw [e, m3] at a
      omega
  have hinv : (∑ p ∈ I, (1 : ℝ) / (p : ℝ) ^ 2) ≤ 1 / P := by
    have h1 : (∑ p ∈ I, (1 : ℝ) / (p : ℝ) ^ 2) ≤ ∑ p ∈ Ioc P K, ((p : ℝ) ^ 2)⁻¹ := by
      simp only [one_div]
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
    rcases le_or_gt P K with h | h
    · refine h1.trans ((sum_Ioc_inv_sq_le_sub (by omega) h).trans ?_)
      rw [one_div]
      exact sub_le_self _ (by positivity)
    · rw [Ioc_eq_empty (by omega), sum_empty] at h1
      exact h1.trans (by positivity)
  have hKs : K ≤ M * s := by
    refine (Nat.sqrt_le_sqrt (?_ : M * L ≤ (M * s) ^ 2)).trans (Nat.sqrt_eq' _).le
    rw [mul_pow M s, hL]
    exact Nat.mul_le_mul_right _ (Nat.le_self_pow two_ne_zero M)
  have hIcard : I.card ≤ K := by
    refine (card_filter_le _ _).trans ?_
    rw [Nat.card_Ioc]; omega
  have hsum : ∀ h ∈ H, ((∑ p ∈ I, ((Ioc T L).filter fun t => p ^ 2 ∣ M * t - h).card : ℕ) : ℝ)
      ≤ L / P + M * s := by
    intro h hh
    rw [Nat.cast_sum]
    have h1 : ∀ p ∈ I, (((Ioc T L).filter fun t => p ^ 2 ∣ M * t - h).card : ℝ)
        ≤ (L : ℝ) * (1 / (p : ℝ) ^ 2) + 1 := by
      intro p hp
      refine (Nat.cast_le.2 (hone h hh p hp)).trans ?_
      rw [Nat.cast_add, Nat.cast_one, mul_one_div, ← Nat.cast_pow]
      exact add_le_add Nat.cast_div_le le_rfl
    refine (sum_le_sum h1).trans ?_
    rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one, div_eq_mul_one_div]
    refine add_le_add (mul_le_mul_of_nonneg_left hinv (Nat.cast_nonneg _)) ?_
    exact_mod_cast hIcard.trans hKs
  have hbadcard : (bad.card : ℝ) ≤ L / 2 + H.card * (M * s) := by
    have h1 : bad.card ≤ ∑ h ∈ H, ∑ p ∈ I, ((Ioc T L).filter fun t => p ^ 2 ∣ M * t - h).card :=
      card_biUnion_le.trans (sum_le_sum fun _ _ => card_biUnion_le)
    refine (Nat.cast_le.2 h1).trans ?_
    rw [Nat.cast_sum]
    refine (sum_le_sum hsum).trans ?_
    rw [sum_const, nsmul_eq_mul, mul_add]
    refine add_le_add ?_ le_rfl
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) two_pos]
    have : (H.card : ℝ) * 2 ≤ P := by exact_mod_cast (by omega : H.card * 2 ≤ P)
    nlinarith [mul_le_mul_of_nonneg_left this (Nat.cast_nonneg (α := ℝ) L)]
  have hlt : bad.card < (Ioc T L).card := by
    rw [Nat.card_Ioc]
    have h1 : 2 * bad.card ≤ L + 2 * (H.card * (M * s)) := by
      have : (2 : ℝ) * bad.card ≤ L + 2 * (H.card * (M * s)) := by linarith
      exact_mod_cast this
    have h2 : L = 2 * (H.card * (M * s)) + 2 * (s * (T + 1)) := by
      rw [hL, sq]; nth_rewrite 1 [hs]; ring
    have h3 : T + 1 ≤ s * (T + 1) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  obtain ⟨t, ht, htbad⟩ := exists_mem_notMem_of_card_lt_card hlt
  have htT := mem_Ioc.1 ht
  refine ⟨M * t, Set.mem_univ _, by have := hMt t; omega, fun h hh => ?_⟩
  have hhQ : h ∈ Q := hH hh
  have hhw : h < M * t := by
    have := hHT h hh; have := hMt t; omega
  refine ⟨by omega, ?_⟩
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hdvd
  rw [← sq] at hdvd
  rcases le_or_gt p P with hpP | hpP
  · have h1 : p ^ 2 ∣ M := dvd_prod_of_mem (fun p => p ^ 2)
      (mem_filter.2 ⟨mem_range.2 (by omega), hp⟩)
    have h2 := Nat.dvd_sub (h1.mul_right t) hdvd
    rw [Nat.sub_sub_self hhw.le, sq] at h2
    exact (Nat.squarefree_iff_prime_squarefree.1 hhQ.2) p hp h2
  · have h1 : p ^ 2 ≤ M * L :=
      (Nat.le_of_dvd (by omega) hdvd).trans
        ((Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ htT.2))
    have h2 : p ≤ K := Nat.le_sqrt'.2 h1
    exact htbad (mem_biUnion.2 ⟨h, hh, mem_biUnion.2
      ⟨p, mem_filter.2 ⟨mem_Ioc.2 ⟨hpP, h2⟩, hp⟩, mem_filter.2 ⟨ht, hdvd⟩⟩⟩)

/-- `S` is a basis: every sufficiently large integer is a sum of two elements of `S`. -/
def IsBasis (S : Set ℕ) : Prop := ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ x ∈ S, ∃ y ∈ S, x + y = n

lemma isBasisFor_univ (S : Set ℕ) : IsBasisFor Set.univ S ↔ IsBasis S := by
  simp [IsBasisFor, IsBasis]

/-- There is an oscillating partition of the positive squarefree integers. -/
theorem exists_oscillatingPartition_squarefree :
    ∃ A ⊆ Q, OscillatingPartition Q Set.univ A := by
  have hs : Summable (Set.univ.indicator fun n => (3 / 4 : ℝ) ^ r Q n) := by
    rw [Set.indicator_univ]; exact summable_squarefree
  exact exists_oscillatingPartition (fun x hx => hx.1) hs reflects_squarefree

/-- **Theorem 1.** The positive squarefree integers split into `A` and `B` so that for all finite
`F ⊆ A`, `G ⊆ B` the set `(A \ F) ∪ G` is a basis exactly when `|F| ≤ |G|`, and `(B \ G) ∪ F` is
a basis exactly when `|G| < |F|`. -/
theorem theorem1 :
    ∃ A B : Set ℕ, Disjoint A B ∧ A ∪ B = Q ∧
      ∀ F G : Set ℕ, F ⊆ A → G ⊆ B → F.Finite → G.Finite →
        (IsBasis ((A \ F) ∪ G) ↔ F.ncard ≤ G.ncard) ∧
        (IsBasis ((B \ G) ∪ F) ↔ G.ncard < F.ncard) := by
  obtain ⟨A, hA, h⟩ := exists_oscillatingPartition_squarefree
  refine ⟨A, Q \ A, Set.disjoint_sdiff_right, Set.union_sdiff_cancel hA,
    fun F G hF hG hFf hGf => ?_⟩
  simpa only [isBasisFor_univ] using h F G hF hG hFf hGf

/-- Reflecting `1, 2, 3` into the squarefree integers forces the sum to be divisible by four. -/
lemma four_dvd_of_reflects {w : ℕ} (h1 : w - 1 ∈ Q) (h2 : w - 2 ∈ Q) (h3 : w - 3 ∈ Q) :
    4 ∣ w := by
  have key : ∀ n ∈ Q, ¬ 4 ∣ n := fun n hn h =>
    Nat.squarefree_iff_prime_squarefree.1 hn.2 2 Nat.prime_two h
  have := key _ h1
  have := key _ h2
  have := key _ h3
  have := h3.1
  omega

/-! ## The other formulation: one element moved into the nonbasis -/

lemma infinite_of_isBasisFor {U S : Set ℕ} (hU : U.Infinite) (h : IsBasisFor U S) :
    S.Infinite := by
  intro hfin
  obtain ⟨M, hM⟩ := hfin.bddAbove
  obtain ⟨N, hN⟩ := h
  obtain ⟨n, hn, hlt⟩ := hU.exists_gt (N + 2 * M)
  obtain ⟨x, hx, y, hy, hxy⟩ := hN n hn (by omega)
  have := hM hx
  have := hM hy
  omega

/-- The exchange from `B ∪ {a}` is an exchange from `B`. -/
lemma adjoin_exchange {B S T : Set ℕ} {a : ℕ} (haB : a ∉ B) (haT : a ∉ T) :
    ((B ∪ {a}) \ S) ∪ T = (B \ (S \ {a})) ∪ (T ∪ ({a} \ S)) := by
  ext x
  by_cases hx : x = a
  · subst hx; simp [haB, haT]
  · simp [hx]

lemma ncard_adjoin {S T : Set ℕ} {a : ℕ} (hS : S.Finite) (hT : T.Finite) (haT : a ∉ T) :
    (S \ {a}).ncard < (T ∪ ({a} \ S)).ncard ↔ S.ncard ≤ T.ncard := by
  by_cases haS : a ∈ S
  · rw [Set.sdiff_eq_empty.2 (Set.singleton_subset_iff.2 haS), Set.union_empty]
    have := Set.ncard_sdiff_singleton_add_one haS hS
    omega
  · rw [Set.sdiff_singleton_eq_self haS,
      show ({a} : Set ℕ) \ S = {a} from (Set.disjoint_singleton_left.2 haS).sdiff_eq_left,
      Set.union_singleton, Set.ncard_insert_of_notMem haT hT, Nat.lt_succ_iff]

/-- In an oscillating partition, `B ∪ {a}` with `a ∈ A` is an oscillating basis relative to `X`. -/
theorem adjoin_oscillatingBasis {X U A : Set ℕ} (h : OscillatingPartition X U A)
    {a : ℕ} (ha : a ∈ A) : OscillatingBasis X U ((X \ A) ∪ {a}) := by
  intro S T hS hT hSf hTf
  have hTA : T ⊆ A \ {a} := by
    intro x hx
    have h1 := hT hx
    simp only [Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff, not_or, not_and, not_not] at h1
    exact ⟨h1.2.1 h1.1, h1.2.2⟩
  have haT : a ∉ T := fun hc => (hTA hc).2 rfl
  have haB : a ∉ X \ A := fun hc => hc.2 ha
  have hF : T ∪ ({a} \ S) ⊆ A :=
    Set.union_subset (fun x hx => (hTA hx).1) (fun x hx => by
      rw [Set.mem_sdiff, Set.mem_singleton_iff] at hx; exact hx.1 ▸ ha)
  have hG : S \ {a} ⊆ X \ A := by
    intro x hx
    rcases hS hx.1 with h1 | h1
    exacts [h1, absurd h1 hx.2]
  rw [adjoin_exchange haB haT,
    (h _ _ hF hG (hTf.union ((Set.finite_singleton _).sdiff)) hSf.sdiff).2]
  exact ncard_adjoin hSf hTf haT

/-- The converse: if every `B ∪ {a}`, `a ∈ A`, is an oscillating basis relative to `X`, and `A`
is infinite, then `B = X \ A` obeys the strict rule. -/
theorem strict_of_adjoin {X U A : Set ℕ} (hAX : A ⊆ X) (hA : A.Infinite)
    (h : ∀ a ∈ A, OscillatingBasis X U ((X \ A) ∪ {a})) :
    ∀ F G : Set ℕ, F ⊆ A → G ⊆ X \ A → F.Finite → G.Finite →
      (IsBasisFor U (((X \ A) \ G) ∪ F) ↔ G.ncard < F.ncard) := by
  intro F G hF hG hFf hGf
  obtain ⟨a, ha, haF⟩ := hA.exists_notMem_finite hFf
  have haG : a ∉ G := fun hc => (hG hc).2 ha
  have haB : a ∉ X \ A := fun hc => hc.2 ha
  have hS : G ∪ {a} ⊆ (X \ A) ∪ {a} := Set.union_subset_union hG subset_rfl
  have hT : F ⊆ X \ ((X \ A) ∪ {a}) := by
    intro x hx
    refine ⟨hAX (hF hx), ?_⟩
    rintro (h1 | h1)
    exacts [h1.2 (hF hx), haF (h1 ▸ hx)]
  have e : (((X \ A) ∪ {a}) \ (G ∪ {a})) ∪ F = ((X \ A) \ G) ∪ F := by
    congr 1
    ext x
    by_cases hx : x = a
    · subst hx; simp [haB]
    · simp [hx]
  rw [← e, h a ha _ _ hS hT (hGf.union (Set.finite_singleton _)) hFf, Set.union_singleton,
    Set.ncard_insert_of_notMem haG hGf, Nat.succ_le_iff]

/-- In the squarefree partition both parts are infinite. -/
lemma infinite_parts {X U A : Set ℕ} (hU : U.Infinite)
    (h : OscillatingPartition X U A) : A.Infinite ∧ (X \ A).Infinite := by
  have hA : IsBasisFor U A := by
    simpa using (h ∅ ∅ (Set.empty_subset _) (Set.empty_subset _) Set.finite_empty
      Set.finite_empty).1.2 le_rfl
  have hAi := infinite_of_isBasisFor hU hA
  obtain ⟨a, ha⟩ := hAi.nonempty
  have hBa : IsBasisFor U ((X \ A) ∪ {a}) := by
    simpa using (adjoin_oscillatingBasis h ha ∅ ∅ (Set.empty_subset _) (Set.empty_subset _)
      Set.finite_empty Set.finite_empty).2 le_rfl
  refine ⟨hAi, fun hfin => infinite_of_isBasisFor hU hBa (hfin.union (Set.finite_singleton _))⟩

/-! ## Unrestricted additions -/

/-- A nonbasis of squarefree integers stays a nonbasis after adjoining one of `4, 9, 18, 27`. -/
theorem exists_outsider_nonbasis {S : Set ℕ} (hS : S ⊆ Q) (h : ¬ IsBasis S) :
    ∃ b ∈ ({4, 9, 18, 27} : Finset ℕ), b ∉ Q ∧ ¬ IsBasis (insert b S) := by
  have hres : ∃ j < 4, ∀ N, ∃ n, N ≤ n ∧ n % 4 = j ∧ ¬ ∃ x ∈ S, ∃ y ∈ S, x + y = n := by
    by_contra hc
    have hc' : ∀ j ∈ range 4, ∀ᶠ n in atTop, n % 4 = j → ∃ x ∈ S, ∃ y ∈ S, x + y = n := by
      intro j hj
      by_contra hj'
      refine hc ⟨j, mem_range.1 hj, fun N => ?_⟩
      by_contra hN
      exact hj' (eventually_atTop.2 ⟨N, fun n hn hmod => by_contra fun h' => hN ⟨n, hn, hmod, h'⟩⟩)
    rw [← Finset.eventually_all] at hc'
    obtain ⟨N, hN⟩ := eventually_atTop.1 hc'
    exact h ⟨N, fun n hn => hN n hn (n % 4) (mem_range.2 (Nat.mod_lt _ (by norm_num))) rfl⟩
  obtain ⟨j, hj, hmiss⟩ := hres
  obtain ⟨b, hb, hbj, hbQ⟩ : ∃ b ∈ ({4, 9, 18, 27} : Finset ℕ), b % 4 = j ∧ ¬ Squarefree b := by
    have key : ∀ b p : ℕ, p.Prime → p * p ∣ b → ¬ Squarefree b := fun b p hp hd hs =>
      Nat.squarefree_iff_prime_squarefree.1 hs p hp hd
    interval_cases j
    · exact ⟨4, by simp, rfl, key _ 2 Nat.prime_two (by norm_num)⟩
    · exact ⟨9, by simp, rfl, key _ 3 Nat.prime_three (by norm_num)⟩
    · exact ⟨18, by simp, rfl, key _ 3 Nat.prime_three (by norm_num)⟩
    · exact ⟨27, by simp, rfl, key _ 3 Nat.prime_three (by norm_num)⟩
  refine ⟨b, hb, fun h' => hbQ h'.2, fun ⟨N, hN⟩ => ?_⟩
  obtain ⟨n, hn, hmod, hn'⟩ := hmiss (N + 2 * b + 1)
  obtain ⟨x, hx, y, hy, hxy⟩ := hN n (by omega)
  have h4 : ∀ z ∈ S, z + b = n → False := by
    intro z hz hzb
    have hd : 2 * 2 ∣ z := by omega
    exact Nat.squarefree_iff_prime_squarefree.1 (hS hz).2 2 Nat.prime_two hd
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · omega
  · exact h4 y hy (by omega)
  · exact h4 x hx (by omega)
  · exact hn' ⟨x, hx, y, hy, hxy⟩

/-- No maximal nonbasis is contained in the squarefree integers. -/
theorem no_maximal_nonbasis :
    ¬ ∃ S ⊆ Q, ¬ IsBasis S ∧ ∀ b ∉ S, IsBasis (insert b S) := by
  rintro ⟨S, hS, h, hmax⟩
  obtain ⟨b, _, hbQ, hb⟩ := exists_outsider_nonbasis hS h
  exact hb (hmax b fun hc => hbQ (hS hc))

/-- With arbitrary additions there is no oscillating nonbasis inside `Q`. -/
theorem no_unrestricted_oscillating_nonbasis :
    ¬ ∃ S ⊆ Q, ∀ F G : Set ℕ, F ⊆ S → G ⊆ Sᶜ → F.Finite → G.Finite →
      (IsBasis ((S \ F) ∪ G) ↔ F.ncard < G.ncard) := by
  rintro ⟨S, hS, h⟩
  refine no_maximal_nonbasis ⟨S, hS, fun hc => ?_, fun b hb => ?_⟩
  · have := (h ∅ ∅ (Set.empty_subset _) (Set.empty_subset _) Set.finite_empty
      Set.finite_empty).1 (by simpa using hc)
    exact lt_irrefl _ this
  · simpa using (h ∅ {b} (Set.empty_subset _) (Set.singleton_subset_iff.2 hb) Set.finite_empty
      (Set.finite_singleton _)).2 (by simp)

/-- With arbitrary additions there is no oscillating basis inside `Q`. -/
theorem no_unrestricted_oscillating_basis :
    ¬ ∃ S ⊆ Q, ∀ F G : Set ℕ, F ⊆ S → G ⊆ Sᶜ → F.Finite → G.Finite →
      (IsBasis ((S \ F) ∪ G) ↔ F.ncard ≤ G.ncard) := by
  rintro ⟨S, hS, h⟩
  have hbas : IsBasis S := by
    simpa using (h ∅ ∅ (Set.empty_subset _) (Set.empty_subset _) Set.finite_empty
      Set.finite_empty).2 le_rfl
  obtain ⟨a, ha⟩ : S.Nonempty := by
    obtain ⟨N, hN⟩ := hbas
    obtain ⟨x, hx, _⟩ := hN N le_rfl
    exact ⟨x, hx⟩
  have hnon : ¬ IsBasis (S \ {a}) := by
    intro hc
    have := (h {a} ∅ (Set.singleton_subset_iff.2 ha) (Set.empty_subset _)
      (Set.finite_singleton _) Set.finite_empty).1 (by simpa using hc)
    simp at this
  obtain ⟨b, _, hbQ, hb⟩ := exists_outsider_nonbasis (Set.sdiff_subset.trans hS) hnon
  have hbS : b ∉ S := fun hc => hbQ (hS hc)
  have := (h {a} {b} (Set.singleton_subset_iff.2 ha) (Set.singleton_subset_iff.2 hbS)
    (Set.finite_singleton _) (Set.finite_singleton _)).2 (by simp)
  rw [Set.union_singleton] at this
  exact hb this

/-! ## Dense sets of summands -/

/-- Lower density above `1/2` gives a linear lower bound on `r(n)`. -/
theorem linear_of_density {X : Set ℕ} {δ : ℝ} (hδ : 1 / 2 < δ)
    (h : ∀ᶠ N : ℕ in atTop, δ * N ≤ ((Ico 1 (N + 1)).filter (· ∈ X)).card) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c * n ≤ r X n := by
  refine ⟨(δ - 1 / 2) / 2, by linarith, ?_⟩
  have h1 : ∀ᶠ n : ℕ in atTop, δ * ((n - 1 : ℕ) : ℝ) ≤ ((Ico 1 (n - 1 + 1)).filter (· ∈ X)).card :=
    (tendsto_sub_atTop_nat 1).eventually h
  have h2 : ∀ᶠ n : ℕ in atTop, δ / ((δ - 1 / 2) / 2) ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [h1, h2, eventually_ge_atTop 1] with n hn hn2 hn1
  rw [Nat.sub_add_cancel hn1, Nat.cast_sub hn1, Nat.cast_one] at hn
  rw [div_le_iff₀ (by linarith)] at hn2
  have h3 : (2 : ℝ) * ((Ico 1 n).filter (· ∈ X)).card ≤ 2 * r X n + n := by
    exact_mod_cast two_mul_count_le X n
  nlinarith

/-- Sets of lower density above `1/2` satisfy the series hypothesis for every `U`. -/
theorem summable_of_density {X U : Set ℕ} {δ : ℝ} (hδ : 1 / 2 < δ)
    (h : ∀ᶠ N : ℕ in atTop, δ * N ≤ ((Ico 1 (N + 1)).filter (· ∈ X)).card) :
    Summable fun n : U => (3 / 4 : ℝ) ^ r X n := by
  obtain ⟨c, hc, hr⟩ := linear_of_density hδ h
  exact (summable_of_linear (C := 0) hc (by simpa using hr)).subtype U

/-- The integers in the residue classes `0, 1, 2, 4` modulo `7`. -/
def X7 : Set ℕ := {n | 0 < n ∧ (n % 7 = 0 ∨ n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 4)}

lemma count_X7_mul (m : ℕ) : ((Ico 1 (7 * m + 1)).filter (· ∈ X7)).card = 4 * m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← Ico_union_Ico_eq_Ico (b := 7 * m + 1) (by omega) (by omega), filter_union,
      card_union_of_disjoint (disjoint_filter_filter (Ico_disjoint_Ico_consecutive _ _ _)), ih]
    have : (Ico (7 * m + 1) (7 * (m + 1) + 1)).filter (· ∈ X7)
        = {7 * m + 1, 7 * m + 2, 7 * m + 4, 7 * m + 7} := by
      refine Finset.ext fun x => ?_
      rw [Finset.mem_filter, Finset.mem_Ico]
      change _ ∧ (0 < x ∧ (x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 4)) ↔ _
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    rw [this, card_insert_of_notMem (by simp), card_insert_of_notMem (by simp),
      card_insert_of_notMem (by simp), card_singleton]
    omega

lemma count_X7_bounds (N : ℕ) :
    4 * N ≤ 7 * ((Ico 1 (N + 1)).filter (· ∈ X7)).card + 28 ∧
      7 * ((Ico 1 (N + 1)).filter (· ∈ X7)).card ≤ 4 * N + 28 := by
  have mono : ∀ a b, a ≤ b →
      ((Ico 1 (a + 1)).filter (· ∈ X7)).card ≤ ((Ico 1 (b + 1)).filter (· ∈ X7)).card :=
    fun a b h => card_le_card (filter_subset_filter _ (Ico_subset_Ico_right (by omega)))
  have h1 := mono (7 * (N / 7)) N (by omega)
  have h2 := mono N (7 * (N / 7 + 1)) (by omega)
  rw [count_X7_mul] at h1 h2
  omega

/-- `X7` has density `4/7`. -/
theorem density_X7 :
    Tendsto (fun N : ℕ => (((Ico 1 (N + 1)).filter (· ∈ X7)).card : ℝ) / N) atTop (𝓝 (4 / 7)) := by
  have h4 := tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) 4
  have hlo := (tendsto_const_nhds (x := (4 / 7 : ℝ))).sub h4
  have hhi := (tendsto_const_nhds (x := (4 / 7 : ℝ))).add h4
  rw [sub_zero] at hlo
  rw [add_zero] at hhi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  all_goals
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have a : (4 : ℝ) * N ≤ 7 * ((Ico 1 (N + 1)).filter (· ∈ X7)).card + 28 := by
      exact_mod_cast (count_X7_bounds N).1
    have b : (7 : ℝ) * ((Ico 1 (N + 1)).filter (· ∈ X7)).card ≤ 4 * N + 28 := by
      exact_mod_cast (count_X7_bounds N).2
  · rw [le_div_iff₀ hN', sub_mul, div_mul_cancel₀ _ hN'.ne']
    linarith
  · rw [div_le_iff₀ hN', add_mul, div_mul_cancel₀ _ hN'.ne']
    linarith

/-- `X7` fails the reflection condition. -/
theorem not_reflects_X7 (U : Set ℕ) : ¬ Reflects X7 U := by
  intro h
  obtain ⟨w, _, hw, hH⟩ := h {7, 1, 2, 4} (by
    intro x hx
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp [X7]) 8
  have h7 := hH 7 (by simp)
  have h1 := hH 1 (by simp)
  have h2 := hH 2 (by simp)
  have h4 := hH 4 (by simp)
  simp only [X7, Set.mem_ofPred_eq] at h7 h1 h2 h4
  omega

/-- `X7` has density `4/7` and admits no oscillating basis for any infinite `U`. -/
theorem no_oscillatingBasis_X7 {U : Set ℕ} (hU : U.Infinite) :
    ¬ ∃ A ⊆ X7, OscillatingBasis X7 U A := by
  intro h
  have hd : ∀ᶠ N : ℕ in atTop,
      (15 / 28 : ℝ) * N ≤ ((Ico 1 (N + 1)).filter (· ∈ X7)).card := by
    filter_upwards [density_X7.eventually (lt_mem_nhds (show (15 / 28 : ℝ) < 4 / 7 by norm_num)),
      eventually_gt_atTop 0] with N hN h0
    exact ((lt_div_iff₀ (by exact_mod_cast h0)).1 hN).le
  have hT := theorem2 (X := X7) (fun x hx => hx.1) hU (summable_of_density (by norm_num) hd)
  exact not_reflects_X7 U ((hT.out 1 2).2 h)

/-! ## Remarks on the hypothesis -/

/-- The unordered count `r*(n)`, which includes a possible midpoint. -/
def rStar (X : Set ℕ) (n : ℕ) : ℕ :=
  ((range (n + 1)).filter fun x => 2 * x ≤ n ∧ x ∈ X ∧ n - x ∈ X).card

theorem r_le_rStar (X : Set ℕ) (n : ℕ) : r X n ≤ rStar X n ∧ rStar X n ≤ r X n + 1 := by
  constructor
  · refine card_le_card fun x hx => ?_
    rw [mem_pairs] at hx
    exact mem_filter.2 ⟨mem_range.2 (by omega), by omega, hx.2⟩
  · have : (range (n + 1)).filter (fun x => 2 * x ≤ n ∧ x ∈ X ∧ n - x ∈ X)
        ⊆ insert (n / 2) (pairs X n) := by
      intro x hx
      rw [mem_filter] at hx
      rw [mem_insert, mem_pairs]
      rcases eq_or_lt_of_le hx.2.1 with h | h
      · exact Or.inl (by omega)
      · exact Or.inr ⟨h, hx.2.2⟩
    exact (card_le_card this).trans (card_insert_le _ _)

theorem pow_r_le_rStar (X : Set ℕ) (n : ℕ) :
    (3 / 4 : ℝ) ^ r X n ≤ (4 / 3) * (3 / 4) ^ rStar X n := by
  have h := pow_le_pow_of_le_one (a := (3 / 4 : ℝ)) (by norm_num) (by norm_num) (r_le_rStar X n).2
  rw [pow_succ] at h
  linarith

/-- The logarithmic bound `r(u_j) ≥ c log j` with `c > 1 / log (4/3)` implies the series
hypothesis. Here `u_j = Nat.nth (· ∈ U) (j - 1)` enumerates `U` increasingly. -/
theorem summable_of_log {X U : Set ℕ} (hU : U.Infinite) {c : ℝ} (hc : 1 / Real.log (4 / 3) < c)
    (h : ∀ᶠ j : ℕ in atTop, c * Real.log (j + 1) ≤ r X (Nat.nth (· ∈ U) j)) :
    Summable fun n : U => (3 / 4 : ℝ) ^ r X n := by
  have hinf : (Set.ofPred (· ∈ U)).Infinite := hU
  have hlog : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
  have hlog' : Real.log (3 / 4) = -Real.log (4 / 3) := by
    rw [← Real.log_inv]; norm_num
  have he : c * Real.log (3 / 4) < -1 := by
    rw [div_lt_iff₀ hlog] at hc
    rw [hlog']; linarith
  have hsum : Summable fun j : ℕ => ((j + 1 : ℕ) : ℝ) ^ (c * Real.log (3 / 4)) :=
    (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 he)
  have h1 : Summable fun j => (3 / 4 : ℝ) ^ r X (Nat.nth (· ∈ U) j) := by
    refine hsum.of_norm_bounded_eventually_nat (h.mono fun j hj => ?_)
    have hj0 : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    rw [Real.norm_of_nonneg (by positivity), ← Real.rpow_natCast]
    refine (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hj).trans (le_of_eq ?_)
    rw [Real.rpow_def_of_pos (by norm_num), Real.rpow_def_of_pos hj0]
    push_cast
    ring_nf
  refine (summable_subtype_iff_indicator (f := fun n => (3 / 4 : ℝ) ^ r X n)).2 ?_
  refine ((Nat.nth_injective hinf).summable_iff
    (f := U.indicator fun n => (3 / 4 : ℝ) ^ r X n) fun n hn => ?_).1 (h1.congr fun j => ?_)
  · rw [Nat.range_nth_of_infinite hinf] at hn
    exact Set.indicator_of_notMem (show n ∉ U from hn) (fun n => (3 / 4 : ℝ) ^ r X n)
  · exact (Set.indicator_of_mem (show Nat.nth (· ∈ U) j ∈ U from Nat.nth_mem_of_infinite hinf j)
      (fun n => (3 / 4 : ℝ) ^ r X n)).symm

/-- Under the series hypothesis, colouring all points independently makes both colours bases for
`U` almost surely, even after any finite deletion. So almost no such colouring satisfies the
requirement that `B` be a nonbasis before any exchange. -/
theorem ae_random_colouring {X U : Set ℕ}
    (hs : Summable fun n : U => (3 / 4 : ℝ) ^ r X n) :
    ∀ᵐ σ ∂coins, ∀ (C : Bool) (K : Finset ℕ),
      IsBasisFor U {x | x ∈ X ∧ σ x = C ∧ x ∉ K} := by
  set F := U.indicator fun n => (3 / 4 : ℝ) ^ r X n with hF
  have hs' : Summable F :=
    (summable_subtype_iff_indicator (f := fun n => (3 / 4 : ℝ) ^ r X n)).1 hs
  have hF0 : ∀ n, 0 ≤ F n := fun n => Set.indicator_nonneg (fun _ _ => by positivity) n
  rw [ae_all_iff]; intro C
  rw [ae_all_iff]; intro K
  let M (n : ℕ) : Finset ℕ := (pairs X n).filter fun x => x ∉ K ∧ n - x ∉ K
  let bad (n : ℕ) : Set (ℕ → Bool) := {σ | n ∈ U ∧ ∀ x ∈ M n, ¬ (σ x = C ∧ σ (n - x) = C)}
  have hbad : ∀ n, coins (bad n) ≤ ENNReal.ofReal (F n * (4 / 3) ^ K.card) := by
    intro n
    by_cases hn : n ∈ U
    swap
    · have : bad n = ∅ := Set.eq_empty_of_forall_notMem fun σ h => hn h.1
      rw [this, measure_empty]; exact zero_le
    have hM : ∀ x ∈ M n, 2 * x < n := fun x hx => (mem_pairs.1 (mem_filter.1 hx).1).1
    let pt (q : M n × Bool) : ℕ := cond q.2 (n - q.1.1) q.1.1
    have hptinj : Function.Injective pt := by
      rintro ⟨⟨x, hx⟩, c⟩ ⟨⟨y, hy⟩, d⟩ h
      have := hM x hx
      have := hM y hy
      cases c <;> cases d <;> simp only [pt, Bool.cond_false, Bool.cond_true] at h
      · subst h; rfl
      · omega
      · omega
      · have : x = y := by omega
        subst this; rfl
    have h := coins_good_le (κ := M n) pt (fun _ => !C)
      (fun u v huv he => absurd (hptinj he) huv)
      (fun k he => by
        have := hptinj he
        simp at this)
    have hsub : bad n ⊆ {σ | Good pt (fun _ => !C) σ} := by
      intro σ hσ k hk
      apply hσ.2 k.1 k.2
      have : ∀ a : Bool, (a ^^ !C) = true → a = C := by
        intro a; revert a; cases C <;> decide
      exact ⟨this _ hk.1, this _ hk.2⟩
    refine (measure_mono hsub).trans (h.trans (ENNReal.ofReal_le_ofReal ?_))
    rw [Fintype.card_coe]
    have hcount : r X n ≤ (M n).card + K.card := r_le_card_filter_add X n K
    have h4 : (3 / 4 : ℝ) ^ ((M n).card + K.card) ≤ (3 / 4) ^ r X n :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hcount
    have h5 := mul_le_mul_of_nonneg_right h4 (show (0 : ℝ) ≤ (4 / 3) ^ K.card by positivity)
    have hinv : (3 / 4 : ℝ) ^ K.card * (4 / 3) ^ K.card = 1 := by
      rw [← mul_pow]; norm_num
    rw [pow_add, mul_assoc, hinv, mul_one] at h5
    rwa [show F n = (3 / 4 : ℝ) ^ r X n from Set.indicator_of_mem hn _]
  have hae : ∀ᵐ σ ∂coins, ∀ᶠ n in atTop, σ ∉ bad n := by
    apply ae_eventually_notMem
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hbad)
    exact (hs'.mul_right _).tsum_ofReal_ne_top
  refine hae.mono fun σ hσ => ?_
  obtain ⟨N, hN⟩ := eventually_atTop.1 hσ
  refine ⟨N, fun n hnU hn => ?_⟩
  have : ∃ x ∈ M n, σ x = C ∧ σ (n - x) = C := by
    by_contra hc
    exact hN n hn ⟨hnU, fun x hx hcc => hc ⟨x, hx, hcc⟩⟩
  obtain ⟨x, hx, c1, c2⟩ := this
  rw [show M n = (pairs X n).filter fun x => x ∉ K ∧ n - x ∉ K from rfl, mem_filter,
    mem_pairs] at hx
  exact ⟨x, ⟨hx.1.2.1, c1, hx.2.1⟩, n - x, ⟨hx.1.2.2, c2, hx.2.2⟩, by omega⟩

end

/-! ### Further claims of the written pages -/

section Further
open Finset Filter
open scoped Classical

/-- Exactly one part is a basis after each exchange. -/
theorem exactly_one_basis :
    ∃ A B : Set ℕ, Disjoint A B ∧ A ∪ B = Q ∧
      ∀ F G : Set ℕ, F ⊆ A → G ⊆ B → F.Finite → G.Finite →
        Xor (IsBasis ((A \ F) ∪ G)) (IsBasis ((B \ G) ∪ F)) := by
  obtain ⟨A, B, hd, hu, h⟩ := theorem1
  refine ⟨A, B, hd, hu, fun F G hF hG hFf hGf => ?_⟩
  obtain ⟨h1, h2⟩ := h F G hF hG hFf hGf
  rw [h1, h2]
  rcases le_or_gt F.ncard G.ncard with h | h
  · exact Or.inl ⟨h, not_lt.2 h⟩
  · exact Or.inr ⟨h, not_le.2 h⟩

/-- The hypotheses of `theorem2` hold for `X = Q`, `U` everything, and so do all three clauses. -/
theorem theorem2_nonvacuous :
    (∀ x ∈ Q, 0 < x) ∧ (Set.univ : Set ℕ).Infinite ∧
      (Summable fun n : (Set.univ : Set ℕ) => (3 / 4 : ℝ) ^ r Q n) ∧
      Reflects Q Set.univ ∧ ∃ A ⊆ Q, OscillatingPartition Q Set.univ A :=
  ⟨fun _ h => h.1, Set.infinite_univ, summable_squarefree.subtype _, reflects_squarefree,
    exists_oscillatingPartition_squarefree⟩

/-- The review's converse, with "`A` is a basis" as the hypothesis, as written. -/
theorem strict_of_adjoin_of_basis {X U A : Set ℕ} (hU : U.Infinite) (hAX : A ⊆ X)
    (hA : IsBasisFor U A) (h : ∀ a ∈ A, OscillatingBasis X U ((X \ A) ∪ {a})) :
    ∀ F G : Set ℕ, F ⊆ A → G ⊆ X \ A → F.Finite → G.Finite →
      (IsBasisFor U (((X \ A) \ G) ∪ F) ↔ G.ncard < F.ncard) :=
  strict_of_adjoin hAX (infinite_of_isBasisFor hU hA) h

/-- "Why this does not give the partition": a set inside `⋃ [w i / 2, w i]`, for sparse `w`,
is not a basis after any finite modification. -/
theorem not_isBasis_of_sparse {w : ℕ → ℕ} (hw : ∀ i, 8 * w i + 4 < w (i + 1))
    {C : Set ℕ} (hC : ∀ z ∈ C, ∃ i, w i ≤ 2 * z ∧ z ≤ w i)
    {C' E : Set ℕ} (hE : E.Finite) (h : C' ⊆ C ∪ E) : ¬ IsBasis C' := by
  rintro ⟨N, hN⟩
  obtain ⟨M, hM⟩ := hE.bddAbove
  have hmono : StrictMono w := strictMono_nat_of_lt_succ fun i => by have := hw i; omega
  set i := N + M + 1 with hi
  have hiw : i ≤ w i := hmono.id_le i
  obtain ⟨x, hx, y, hy, hxy⟩ := hN (2 * w i + 1) (by omega)
  have key : ∀ z ∈ C', z ≤ 2 * w i + 1 → z ≤ w i := by
    intro z hz hzn
    rcases h hz with hz | hz
    · obtain ⟨j, h1, h2⟩ := hC z hz
      rcases le_or_gt j i with hj | hj
      · exact h2.trans (hmono.monotone hj)
      · have := hmono.monotone (Nat.succ_le_of_lt hj)
        have := hw i
        simp only [Nat.succ_eq_add_one] at *
        omega
    · have := hM hz
      omega
  have := key x hx (by omega)
  have := key y hy (by omega)
  omega

/-- The case in the review: `A` contains `Q` minus the sets `S(w i)`. -/
theorem review_complement_not_basis {w : ℕ → ℕ} (hw : ∀ i, 8 * w i + 4 < w (i + 1))
    {A : Set ℕ}
    (hA : Q \ (⋃ i, {q | q ∈ Q ∧ w i ≤ 2 * q ∧ q ≤ w i ∧ w i - q ∈ Q}) ⊆ A)
    {C' E : Set ℕ} (hE : E.Finite) (h : C' ⊆ (Q \ A) ∪ E) : ¬ IsBasis C' := by
  refine not_isBasis_of_sparse hw (C := Q \ A) (fun z hz => ?_) hE h
  have : z ∈ ⋃ i, {q | q ∈ Q ∧ w i ≤ 2 * q ∧ q ≤ w i ∧ w i - q ∈ Q} := by
    by_contra hc
    exact hz.2 (hA ⟨hz.1, hc⟩)
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 this
  exact ⟨i, hi.2.1, hi.2.2.1⟩

end Further

end ErdosNathansonSquarefreePartitions

