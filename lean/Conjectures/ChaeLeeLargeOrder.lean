import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Order.PiLex

/-!
# Chae–Lee: the exponent of dense `k`-fold sumsets tends to zero

Formalization of `results/chae-lee-large-order/PROOF.md`.

For a finite set `A` in an abelian group, `k • A` (Mathlib's pointwise `Finset` scalar
multiple, with `0 • A = {0}`) is the set of sums of exactly `k` elements of `A`, repetitions
allowed.  The development follows the written proof:

* `card_nsmul_pow_le`: the projection inequality `|kA|^p ≤ |pA|^k`, equation (1), proved from
  Han's inequality (`han`, via a generalized Hölder inequality) applied to the
  lexicographically minimal representing tuples;
* `greedy`, `exit_bound`, `averaging`: the greedy translates (3), the first-exit
  estimate (4) and the averaging over a common draw of offsets;
* `selection_lemma`: display (2);
* `exists_hitting_set`, `exists_nonrep_of_budget`: Section 3 (a single set of holes);
* `main_theorem`, `threshold_lt`: the theorem with an explicit constant `42`;
* `exponent_tends_to_zero`, `exponent_quantitative`: the vanishing exponent and the
  quantitative `(1 + o(1)) log log k / log k` bound.
-/

open scoped Pointwise
open Finset

namespace ChaeLeeLargeOrder

/-- Generalized Hölder for finite sums, with `m = #I` equal exponents `1/m`. -/
theorem holder_sum_prod {ι β : Type*} (I : Finset ι) (T : Finset β) (x : ι → β → ℝ)
    (hx : ∀ i ∈ I, ∀ a ∈ T, 0 ≤ x i a) (hI : I.Nonempty) :
    ∑ a ∈ T, ∏ i ∈ I, x i a ^ ((1 : ℝ) / I.card) ≤
      ∏ i ∈ I, (∑ a ∈ T, x i a) ^ ((1 : ℝ) / I.card) := by
  have hm : (0 : ℝ) < I.card := by exact_mod_cast hI.card_pos
  have hw : (0 : ℝ) < 1 / I.card := by positivity
  by_cases hz : ∃ i ∈ I, ∑ a ∈ T, x i a = 0
  · obtain ⟨i₀, hi₀, hs⟩ := hz
    have hzero : ∀ a ∈ T, x i₀ a = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun a ha => hx i₀ hi₀ a ha)).1 hs
    have : ∑ a ∈ T, ∏ i ∈ I, x i a ^ ((1 : ℝ) / I.card) = 0 := by
      apply Finset.sum_eq_zero
      intro a ha
      apply Finset.prod_eq_zero hi₀
      rw [hzero a ha, Real.zero_rpow hw.ne']
    rw [this]
    apply Finset.prod_nonneg
    intro i hi
    apply Real.rpow_nonneg
    exact Finset.sum_nonneg (fun a ha => hx i hi a ha)
  · push Not at hz
    set X : ι → ℝ := fun i => ∑ a ∈ T, x i a with hXdef
    have hXpos : ∀ i ∈ I, 0 < X i := fun i hi =>
      lt_of_le_of_ne (Finset.sum_nonneg (fun a ha => hx i hi a ha)) (hz i hi).symm
    set P := ∏ i ∈ I, X i ^ ((1 : ℝ) / I.card) with hP
    have hPpos : 0 < P := Finset.prod_pos (fun i hi => Real.rpow_pos_of_pos (hXpos i hi) _)
    -- pointwise AM-GM
    have key : ∀ a ∈ T, ∏ i ∈ I, x i a ^ ((1 : ℝ) / I.card) ≤
        P * ∑ i ∈ I, (1 / I.card : ℝ) * (x i a / X i) := by
      intro a ha
      have h1 := Real.geom_mean_le_arith_mean_weighted I (fun _ => (1 : ℝ) / I.card)
        (fun i => x i a / X i) (fun i _ => hw.le)
        (by rw [Finset.sum_const, nsmul_eq_mul]; field_simp)
        (fun i hi => div_nonneg (hx i hi a ha) (hXpos i hi).le)
      have h2 : ∏ i ∈ I, x i a ^ ((1 : ℝ) / I.card) =
          P * ∏ i ∈ I, (x i a / X i) ^ ((1 : ℝ) / I.card) := by
        rw [hP, ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro i hi
        rw [Real.div_rpow (hx i hi a ha) (hXpos i hi).le, mul_div_cancel₀]
        exact (Real.rpow_pos_of_pos (hXpos i hi) _).ne'
      rw [h2]
      exact mul_le_mul_of_nonneg_left h1 hPpos.le
    calc ∑ a ∈ T, ∏ i ∈ I, x i a ^ ((1 : ℝ) / I.card)
        ≤ ∑ a ∈ T, P * ∑ i ∈ I, (1 / I.card : ℝ) * (x i a / X i) := Finset.sum_le_sum key
      _ = P * ∑ i ∈ I, (1 / I.card : ℝ) * ((∑ a ∈ T, x i a) / X i) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          apply Finset.sum_congr rfl
          intro i hi
          rw [← Finset.mul_sum, Finset.sum_div]
      _ = P := by
          have : ∑ i ∈ I, (1 / I.card : ℝ) * ((∑ a ∈ T, x i a) / X i) = 1 := by
            rw [Finset.sum_congr rfl (g := fun _ => (1 / I.card : ℝ)), Finset.sum_const,
              nsmul_eq_mul]
            · field_simp
            · intro i hi
              rw [div_self (hXpos i hi).ne', mul_one]
          rw [this, mul_one]

/-- The Hölder step used in the induction for Han's inequality. -/
theorem holder_step {ι β : Type*} (I : Finset ι) (T : Finset β) (x : ι → β → ℝ) (y : β → ℝ)
    (Q : ℝ) (hQ : 0 ≤ Q) (hx : ∀ i ∈ I, ∀ a ∈ T, 0 ≤ x i a) (hy : ∀ a ∈ T, 0 ≤ y a)
    (hI : I.Nonempty) (hxy : ∀ a ∈ T, y a ^ I.card ≤ Q * ∏ i ∈ I, x i a) :
    (∑ a ∈ T, y a) ^ I.card ≤ Q * ∏ i ∈ I, ∑ a ∈ T, x i a := by
  have hm : (0 : ℝ) < I.card := by exact_mod_cast hI.card_pos
  set r : ℝ := 1 / I.card with hr
  have hr0 : 0 < r := by positivity
  have hprodnn : ∀ a ∈ T, 0 ≤ ∏ i ∈ I, x i a := fun a ha =>
    Finset.prod_nonneg (fun i hi => hx i hi a ha)
  have hya : ∀ a ∈ T, y a ≤ Q ^ r * ∏ i ∈ I, x i a ^ r := by
    intro a ha
    rw [Real.finsetProd_rpow I _ (fun i hi => hx i hi a ha), ← Real.mul_rpow hQ (hprodnn a ha)]
    have := Real.rpow_le_rpow (pow_nonneg (hy a ha) _) (hxy a ha) hr0.le
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hy a ha), hr,
      mul_one_div_cancel hm.ne', Real.rpow_one] at this
    exact this
  have hsum : ∑ a ∈ T, y a ≤ (Q * ∏ i ∈ I, ∑ a ∈ T, x i a) ^ r := by
    calc ∑ a ∈ T, y a ≤ ∑ a ∈ T, Q ^ r * ∏ i ∈ I, x i a ^ r := Finset.sum_le_sum hya
      _ = Q ^ r * ∑ a ∈ T, ∏ i ∈ I, x i a ^ r := by rw [Finset.mul_sum]
      _ ≤ Q ^ r * ∏ i ∈ I, (∑ a ∈ T, x i a) ^ r :=
          mul_le_mul_of_nonneg_left (holder_sum_prod I T x hx hI) (Real.rpow_nonneg hQ _)
      _ = (Q * ∏ i ∈ I, ∑ a ∈ T, x i a) ^ r := by
          rw [Real.finsetProd_rpow I _ (fun i hi => Finset.sum_nonneg (fun a ha => hx i hi a ha)),
            ← Real.mul_rpow hQ (Finset.prod_nonneg
              (fun i hi => Finset.sum_nonneg (fun a ha => hx i hi a ha)))]
  have hS0 : 0 ≤ ∑ a ∈ T, y a := Finset.sum_nonneg hy
  have hR0 : 0 ≤ Q * ∏ i ∈ I, ∑ a ∈ T, x i a :=
    mul_nonneg hQ (Finset.prod_nonneg (fun i hi => Finset.sum_nonneg (fun a ha => hx i hi a ha)))
  have := pow_le_pow_left₀ hS0 hsum I.card
  rw [← Real.rpow_natCast ((Q * _) ^ r), ← Real.rpow_mul hR0, hr, one_div_mul_cancel hm.ne',
    Real.rpow_one] at this
  exact this

/-- Han's inequality (Loomis–Whitney form) for finite sets of functions, with the
projection forgetting coordinate `i` realised as `x ↦ update x i c`. -/
theorem han {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α] (c : α) (s : Finset ι) :
    ∀ S : Finset (ι → α), S.Nonempty → (∀ x ∈ S, ∀ j ∉ s, x j = c) →
      (S.card : ℝ) ^ (s.card - 1) ≤
        ∏ i ∈ s, ((S.image (fun x => Function.update x i c)).card : ℝ) := by
  induction s using Finset.induction_on with
  | empty => intro S _ _; simp
  | @insert i₀ s hi₀ ih =>
    intro S hS hsupp
    rw [Finset.card_insert_of_notMem hi₀, Finset.prod_insert hi₀]
    rcases s.eq_empty_or_nonempty with hs | hs
    · subst hs
      simp only [Finset.card_empty, zero_add, Nat.sub_self, pow_zero, Finset.prod_empty, mul_one]
      exact_mod_cast (hS.image _).card_pos
    simp only [Nat.add_sub_cancel]
    set V := S.image (fun x => x i₀) with hV
    set Sa : α → Finset (ι → α) := fun a => S.filter (fun x => x i₀ = a) with hSa
    set Ta : α → Finset (ι → α) := fun a => (Sa a).image (fun x => Function.update x i₀ c)
      with hTa
    set Q : ℝ := ((S.image (fun x => Function.update x i₀ c)).card : ℝ) with hQ
    set P : ι → α → ℝ := fun i a => (((Sa a).image (fun x => Function.update x i c)).card : ℝ)
      with hP
    -- injectivity of the update at i₀ on a slice
    have hinj : ∀ a, ∀ U : Finset (ι → α), (∀ x ∈ U, x i₀ = a) →
        Set.InjOn (fun x : ι → α => Function.update x i₀ c) (U : Set (ι → α)) := by
      intro a U hU x hx y hy hxy
      funext j
      by_cases hj : j = i₀
      · subst hj; rw [hU x hx, hU y hy]
      · have := congrFun hxy j
        simpa [Function.update_of_ne hj] using this
    have hSa_mem : ∀ a, ∀ x ∈ Sa a, x i₀ = a := by
      intro a x hx; exact (Finset.mem_filter.1 hx).2
    have hTcard : ∀ a, (Ta a).card = (Sa a).card := fun a =>
      Finset.card_image_of_injOn (hinj a _ (hSa_mem a))
    have hTsub : ∀ a, Ta a ⊆ S.image (fun x => Function.update x i₀ c) := by
      intro a; apply Finset.image_subset_image; exact Finset.filter_subset _ _
    have hPT : ∀ i ∈ s, ∀ a, P i a =
        (((Ta a).image (fun x => Function.update x i c)).card : ℝ) := by
      intro i hi a
      have hne : i ≠ i₀ := fun h => hi₀ (h ▸ hi)
      simp only [hP, hTa, Finset.image_image]
      have : ((fun x : ι → α => Function.update x i c) ∘ fun x : ι → α => Function.update x i₀ c) =
          (fun x : ι → α => Function.update x i₀ c) ∘ (fun x : ι → α => Function.update x i c) := by
        funext x; exact Function.update_comm hne.symm _ _ _
      rw [this, ← Finset.image_image,
        Finset.card_image_of_injOn (s := (Sa a).image (fun x => Function.update x i c))
          (hinj a _ ?_)]
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      rw [Function.update_of_ne hne.symm]
      exact hSa_mem a x hx
    -- slice decomposition of S
    have hScard : (S.card : ℝ) = ∑ a ∈ V, ((Sa a).card : ℝ) := by
      have := Finset.card_eq_sum_card_fiberwise (f := fun x => x i₀) (s := S) (t := V)
        (fun x hx => Finset.mem_image_of_mem _ hx)
      exact_mod_cast this
    have hPcard : ∀ i ∈ s, ((S.image (fun x => Function.update x i c)).card : ℝ) =
        ∑ a ∈ V, P i a := by
      intro i hi
      have hne : i ≠ i₀ := fun h => hi₀ (h ▸ hi)
      have := Finset.card_eq_sum_card_fiberwise (f := fun x => x i₀)
        (s := S.image (fun x => Function.update x i c)) (t := V) (by
          intro y hy
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
          simp only [Function.update_of_ne hne.symm]
          exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ hx))
      rw [this]
      push_cast
      apply Finset.sum_congr rfl
      intro a _
      simp only [hP]
      congr 2
      ext y
      simp only [Finset.mem_filter, Finset.mem_image, hSa]
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hya⟩
        refine ⟨x, ⟨hx, ?_⟩, rfl⟩
        simpa [Function.update_of_ne hne.symm] using hya
      · rintro ⟨x, ⟨hx, hxa⟩, rfl⟩
        exact ⟨⟨x, hx, rfl⟩, by simpa [Function.update_of_ne hne.symm] using hxa⟩
    -- apply induction to each slice
    have hslice : ∀ a ∈ V, ((Sa a).card : ℝ) ^ s.card ≤ Q * ∏ i ∈ s, P i a := by
      intro a ha
      obtain ⟨x0, hx0, hx0a⟩ := Finset.mem_image.1 ha
      have hx0S : x0 ∈ Sa a := Finset.mem_filter.2 ⟨hx0, hx0a⟩
      have hTne : (Ta a).Nonempty := ⟨_, Finset.mem_image_of_mem _ hx0S⟩
      have hTsupp : ∀ x ∈ Ta a, ∀ j ∉ s, x j = c := by
        intro x hx j hj
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
        by_cases hji : j = i₀
        · subst hji; simp
        · rw [Function.update_of_ne hji]
          exact hsupp y (Finset.filter_subset _ _ hy) j (by simp [hji, hj])
      have hih := ih (Ta a) hTne hTsupp
      rw [hTcard] at hih
      have hle : ((Sa a).card : ℝ) ≤ Q := by
        rw [← hTcard, hQ]; exact_mod_cast Finset.card_le_card (hTsub a)
      have hpow : ((Sa a).card : ℝ) ^ s.card =
          ((Sa a).card : ℝ) * ((Sa a).card : ℝ) ^ (s.card - 1) := by
        rw [← pow_succ']; congr 1; have := hs.card_pos; omega
      rw [hpow]
      have hprodeq : ∏ i ∈ s, P i a =
          ∏ i ∈ s, (((Ta a).image (fun x => Function.update x i c)).card : ℝ) :=
        Finset.prod_congr rfl (fun i hi => hPT i hi _)
      rw [hprodeq]
      exact mul_le_mul hle hih (by positivity) (by positivity)
    have := holder_step s V P (fun a => ((Sa a).card : ℝ)) Q (by positivity)
      (fun i _ a _ => by positivity) (fun a _ => by positivity) hs hslice
    rw [← hScard] at this
    rw [Finset.prod_congr rfl hPcard]
    exact this

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Membership in the `h`-fold sumset via tuples indexed by `Fin h`. -/
theorem mem_nsmul_iff_fin (A : Finset G) (h : ℕ) (x : G) :
    x ∈ h • A ↔ ∃ t : Fin h → G, (∀ i, t i ∈ A) ∧ ∑ i, t i = x := by
  rw [Finset.mem_nsmul]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨fun i => (f i : G), fun i => (f i).2, ?_⟩
    rw [← hf, List.sum_ofFn]
  · rintro ⟨t, ht, hsum⟩
    refine ⟨fun i => ⟨t i, ht i⟩, ?_⟩
    rw [List.sum_ofFn]; exact hsum

/-- Membership in the `n`-fold sumset via sequences summed over `range n`. -/
theorem mem_nsmul_iff_range (A : Finset G) (n : ℕ) (x : G) :
    x ∈ n • A ↔ ∃ w : ℕ → G, (∀ q < n, w q ∈ A) ∧ ∑ q ∈ range n, w q = x := by
  rw [mem_nsmul_iff_fin]
  constructor
  · rintro ⟨t, ht, hsum⟩
    refine ⟨fun q => if hq : q < n then t ⟨q, hq⟩ else 0, ?_, ?_⟩
    · intro q hq; simp only [hq, dite_true]; exact ht _
    · rw [← hsum, ← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro i _
      simp
  · rintro ⟨w, hw, hsum⟩
    refine ⟨fun i => w i, fun i => hw i i.2, ?_⟩
    rw [← hsum, Fin.sum_univ_eq_sum_range (fun q => w q) n]

section Lex
variable [LinearOrder G]

/-- All representing tuples of `x` in `h • A`. -/
def reps (h : ℕ) (A : Finset G) (x : G) : Finset (Fin h → G) :=
  (Fintype.piFinset fun _ => A).filter (fun t => ∑ i, t i = x)

/-- Lexicographic minimality among representations of the same sum. -/
def IsLexMin (h : ℕ) (A : Finset G) (t : Fin h → G) : Prop :=
  ∀ t' ∈ reps h A (∑ i, t i), toLex t ≤ toLex t'

/-- The lexicographically minimal representing tuples. -/
noncomputable def lexMinReps (h : ℕ) (A : Finset G) : Finset (Fin h → G) :=
  @Finset.filter _ (IsLexMin h A) (Classical.decPred _) (Fintype.piFinset fun _ => A)

omit [LinearOrder G] in
theorem mem_reps {h : ℕ} {A : Finset G} {x : G} {t : Fin h → G} :
    t ∈ reps h A x ↔ (∀ i, t i ∈ A) ∧ ∑ i, t i = x := by
  unfold reps; rw [Finset.mem_filter, Fintype.mem_piFinset]

theorem mem_lexMinReps {h : ℕ} {A : Finset G} {t : Fin h → G} :
    t ∈ lexMinReps h A ↔
      (∀ i, t i ∈ A) ∧ ∀ t' ∈ reps h A (∑ i, t i), toLex t ≤ toLex t' := by
  unfold lexMinReps
  exact (@Finset.mem_filter _ (IsLexMin h A) (Classical.decPred _) _ _).trans
    (and_congr_left' Fintype.mem_piFinset)

theorem card_lexMinReps (h : ℕ) (A : Finset G) : (lexMinReps h A).card = (h • A).card := by
  apply Finset.card_bij (fun t _ => ∑ i, t i)
  · intro t ht
    rw [mem_nsmul_iff_fin]
    exact ⟨t, (mem_lexMinReps.1 ht).1, rfl⟩
  · intro t ht t' ht' heq
    have h1 := (mem_lexMinReps.1 ht).2 t' (mem_reps.2 ⟨(mem_lexMinReps.1 ht').1, heq.symm⟩)
    have h2 := (mem_lexMinReps.1 ht').2 t (mem_reps.2 ⟨(mem_lexMinReps.1 ht).1, heq⟩)
    exact toLex.injective (le_antisymm h1 h2)
  · intro x hx
    rw [mem_nsmul_iff_fin] at hx
    obtain ⟨t0, ht0, hsum⟩ := hx
    have hne : (reps h A x).Nonempty := ⟨t0, mem_reps.2 ⟨ht0, hsum⟩⟩
    obtain ⟨t, ht, hmin⟩ := Finset.exists_min_image (reps h A x) toLex hne
    have htx : ∑ i, t i = x := (mem_reps.1 ht).2
    refine ⟨t, ?_, htx⟩
    refine mem_lexMinReps.2 ⟨(mem_reps.1 ht).1, ?_⟩
    rw [htx]
    exact hmin

omit [AddCommGroup G] [DecidableEq G] in
theorem insertNth_lt {h : ℕ} (i : Fin (h + 1)) (c : G) (s s' : Fin h → G)
    (hlt : toLex s' < toLex s) :
    toLex (Fin.insertNth (α := fun _ => G) i c s') <
      toLex (Fin.insertNth (α := fun _ => G) i c s) := by
  obtain ⟨j, hj, hjlt⟩ := hlt
  change ∀ l < j, s' l = s l at hj
  change s' j < s j at hjlt
  refine ⟨i.succAbove j, ?_, ?_⟩
  · intro l hl
    change Fin.insertNth (α := fun _ => G) i c s' l = Fin.insertNth (α := fun _ => G) i c s l
    rcases Fin.eq_self_or_eq_succAbove i l with rfl | ⟨l0, rfl⟩
    · simp
    · simp only [Fin.insertNth_apply_succAbove]
      exact hj l0 (Fin.succAbove_lt_succAbove_iff.1 hl)
  · change Fin.insertNth (α := fun _ => G) i c s' (i.succAbove j) <
      Fin.insertNth (α := fun _ => G) i c s (i.succAbove j)
    simp only [Fin.insertNth_apply_succAbove]
    exact hjlt

theorem removeNth_mem_lexMinReps {h : ℕ} (A : Finset G) (i : Fin (h + 1)) (t : Fin (h + 1) → G)
    (ht : t ∈ lexMinReps (h + 1) A) : Fin.removeNth i t ∈ lexMinReps h A := by
  obtain ⟨htA, hmin⟩ := mem_lexMinReps.1 ht
  refine mem_lexMinReps.2 ⟨fun j => htA _, ?_⟩
  intro s' hs'
  obtain ⟨hs'A, hs'sum⟩ := mem_reps.1 hs'
  by_contra hcon
  rw [not_le] at hcon
  have hlt := insertNth_lt i (t i) (Fin.removeNth i t) s' hcon
  rw [Fin.insertNth_self_removeNth] at hlt
  have hmem : Fin.insertNth (α := fun _ => G) i (t i) s' ∈ reps (h + 1) A (∑ j, t j) := by
    refine mem_reps.2 ⟨?_, ?_⟩
    · intro l
      rcases Fin.eq_self_or_eq_succAbove i l with rfl | ⟨l0, rfl⟩
      · simpa using htA _
      · simpa using hs'A l0
    · rw [Fin.sum_univ_succAbove _ i, Fin.sum_univ_succAbove t i]
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      rw [hs'sum]
      rfl
  exact absurd (hmin _ hmem) (not_le.2 hlt)

end Lex

theorem card_image_update_eq_removeNth {α : Type*} [DecidableEq α] {h : ℕ} (i : Fin (h + 1))
    (c : α) (S : Finset (Fin (h + 1) → α)) :
    (S.image (fun x => Function.update x i c)).card = (S.image (Fin.removeNth i)).card := by
  have : S.image (fun x => Function.update x i c) =
      (S.image (Fin.removeNth i)).image (Fin.insertNth i c) := by
    rw [Finset.image_image]
    apply Finset.image_congr
    intro x _
    simp [Fin.insertNth_removeNth]
  rw [this, Finset.card_image_of_injective]
  intro u v huv
  have := congrArg (Fin.removeNth i) huv
  simpa using this

/-- The submultiplicativity step `|(h+1)A|^h ≤ |hA|^(h+1)`. -/
theorem card_succ_nsmul_pow_le (A : Finset G) (h : ℕ) :
    ((h + 1) • A).card ^ h ≤ (h • A).card ^ (h + 1) := by
  classical
  let _ : LinearOrder G := IsWellOrder.linearOrder (WellOrderingRel (α := G))
  rcases A.eq_empty_or_nonempty with hA | hA
  · subst hA
    rcases Nat.eq_zero_or_pos h with rfl | hh
    · simp
    · rw [Finset.nsmul_empty (by omega)]
      simp [zero_pow hh.ne']
  have hRne : (lexMinReps (h + 1) A).Nonempty := by
    rw [← Finset.card_pos, card_lexMinReps]
    exact (hA.nsmul).card_pos
  have hhan := han (0 : G) (Finset.univ : Finset (Fin (h + 1))) (lexMinReps (h + 1) A) hRne
    (fun x _ j hj => absurd (Finset.mem_univ j) hj)
  simp only [Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel] at hhan
  have hle : ∀ i : Fin (h + 1),
      (((lexMinReps (h + 1) A).image (fun x => Function.update x i 0)).card : ℝ) ≤
        ((h • A).card : ℝ) := by
    intro i
    rw [card_image_update_eq_removeNth, ← card_lexMinReps]
    exact_mod_cast Finset.card_le_card (by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      exact removeNth_mem_lexMinReps A i x hx)
  have := hhan.trans (Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ => by positivity)
    (fun i _ => hle i))
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, card_lexMinReps] at this
  exact_mod_cast this

/-- The projection inequality `|kA|^p ≤ |pA|^k` for `1 ≤ p ≤ k`, equation (1) of the proof. -/
theorem card_nsmul_pow_le (A : Finset G) {p : ℕ} (hp : 1 ≤ p) :
    ∀ k, p ≤ k → (k • A).card ^ p ≤ (p • A).card ^ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact le_rfl
  | succ k hpk ih =>
    have hk1 : 1 ≤ k := le_trans hp hpk
    have h1 := card_succ_nsmul_pow_le A k
    -- X^k ≤ Y^(k+1), Y^p ≤ Z^k  ⟹  X^p ≤ Z^(k+1)
    have h2 : ((k + 1) • A).card ^ (p * k) ≤ (p • A).card ^ ((k + 1) * k) := by
      calc ((k + 1) • A).card ^ (p * k) = (((k + 1) • A).card ^ k) ^ p := by
            rw [← pow_mul, mul_comm]
        _ ≤ ((k • A).card ^ (k + 1)) ^ p := Nat.pow_le_pow_left h1 p
        _ = ((k • A).card ^ p) ^ (k + 1) := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ ≤ ((p • A).card ^ k) ^ (k + 1) := Nat.pow_le_pow_left ih _
        _ = (p • A).card ^ ((k + 1) * k) := by rw [← pow_mul, mul_comm]
    rw [pow_mul, pow_mul] at h2
    exact (Nat.pow_le_pow_iff_left (by omega)).1 h2


section Greedy

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem add_insert_eq (Y C : Finset G) (a : G) :
    Y + insert a C = Y.image (· + a) ∪ (Y + C) := by
  ext z
  simp only [Finset.mem_add, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨y, hy, c, hc | hc, rfl⟩
    · subst hc; exact Or.inl ⟨y, hy, rfl⟩
    · exact Or.inr ⟨y, hy, c, hc, rfl⟩
  · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, c, hc, rfl⟩)
    · exact ⟨y, hy, a, Or.inl rfl, rfl⟩
    · exact ⟨y, hy, c, Or.inr hc, rfl⟩

/-- The greedy covering step, inequality (3) of the proof: `m` greedily chosen translates
`Y + c` (`c ∈ C ⊆ A`) leave at most `|Y + C| / m` points of any translate `Y + a` uncovered. -/
theorem greedy (A Y : Finset G) (hA : A.Nonempty) (m : ℕ) :
    ∃ C ⊆ A, C.card ≤ m ∧ ∀ a ∈ A, m * ((Y.image (· + a)) \ (Y + C)).card ≤ (Y + C).card := by
  induction m with
  | zero => exact ⟨∅, Finset.empty_subset _, le_rfl, fun a _ => by simp⟩
  | succ m ih =>
    obtain ⟨C, hCA, hCm, hC⟩ := ih
    obtain ⟨a₀, ha₀, hmax⟩ := Finset.exists_max_image A
      (fun a => ((Y.image (· + a)) \ (Y + C)).card) hA
    refine ⟨insert a₀ C, Finset.insert_subset ha₀ hCA, ?_, ?_⟩
    · exact (Finset.card_insert_le _ _).trans (by omega)
    · intro a ha
      have hU : (Y + insert a₀ C).card = (Y + C).card + ((Y.image (· + a₀)) \ (Y + C)).card := by
        rw [add_insert_eq, Finset.union_comm, ← Finset.card_union_of_disjoint
          (Finset.disjoint_sdiff), Finset.union_sdiff_self_eq_union]
      have hsub : (Y.image (· + a)) \ (Y + insert a₀ C) ⊆ (Y.image (· + a)) \ (Y + C) := by
        apply Finset.sdiff_subset_sdiff le_rfl
        rw [add_insert_eq]; exact Finset.subset_union_right
      have h1 := Finset.card_le_card hsub
      have h2 := hC a ha
      have h3 := hmax a ha
      rw [hU, Nat.succ_mul]
      have : m * ((Y.image (· + a)) \ (Y + insert a₀ C)).card ≤ (Y + C).card :=
        (Nat.mul_le_mul_left m h1).trans h2
      omega

/-- One greedy step, chosen once and for all. -/
noncomputable def gstep (A : Finset G) (hA : A.Nonempty) (m : ℕ) (Y : Finset G) : Finset G :=
  Classical.choose (greedy A Y hA m)

/-- The greedy chain `Y₀ = {0}`, `Y_{h+1} = Y_h + C_h`. -/
noncomputable def chainY (A : Finset G) (hA : A.Nonempty) (m : ℕ) : ℕ → Finset G
  | 0 => {0}
  | h + 1 => chainY A hA m h + gstep A hA m (chainY A hA m h)

/-- The increments `C_h` of the greedy chain. -/
noncomputable def chainC (A : Finset G) (hA : A.Nonempty) (m : ℕ) (h : ℕ) : Finset G :=
  gstep A hA m (chainY A hA m h)

variable (A : Finset G) (hA : A.Nonempty) (m : ℕ)

theorem chainY_succ (h : ℕ) : chainY A hA m (h + 1) = chainY A hA m h + chainC A hA m h := rfl

theorem chainC_subset (h : ℕ) : chainC A hA m h ⊆ A :=
  (Classical.choose_spec (greedy A (chainY A hA m h) hA m)).1

theorem chainC_card (h : ℕ) : (chainC A hA m h).card ≤ m :=
  (Classical.choose_spec (greedy A (chainY A hA m h) hA m)).2.1

theorem chain_greedy (h : ℕ) : ∀ a ∈ A,
    m * (((chainY A hA m h).image (· + a)) \ chainY A hA m (h + 1)).card ≤
      (chainY A hA m (h + 1)).card :=
  (Classical.choose_spec (greedy A (chainY A hA m h) hA m)).2.2

theorem chainY_nonempty (hm : 1 ≤ m) : ∀ h, (chainY A hA m h).Nonempty
  | 0 => Finset.singleton_nonempty _
  | h + 1 => by
    have ih := chainY_nonempty hm h
    rcases (chainC A hA m h).eq_empty_or_nonempty with hC | hC
    · exfalso
      obtain ⟨a, ha⟩ := id hA
      have := chain_greedy A hA m h a ha
      rw [chainY_succ A hA m h, hC, Finset.add_empty, Finset.sdiff_empty,
        Finset.card_empty] at this
      have hpos : 0 < ((chainY A hA m h).image (· + a)).card := (ih.image _).card_pos
      have : 0 < m * ((chainY A hA m h).image (· + a)).card := Nat.mul_pos (by omega) hpos
      omega
    · rw [chainY_succ]; exact ih.add hC

theorem chainC_nonempty (hm : 1 ≤ m) (h : ℕ) : (chainC A hA m h).Nonempty := by
  have := chainY_nonempty A hA m hm (h + 1)
  rw [chainY_succ] at this
  exact this.of_add_right

theorem chainY_card_mono (hm : 1 ≤ m) {h h' : ℕ} (hh : h ≤ h') :
    (chainY A hA m h).card ≤ (chainY A hA m h').card := by
  induction h', hh using Nat.le_induction with
  | base => exact le_rfl
  | succ h' _ ih =>
    rw [chainY_succ]
    exact ih.trans (Finset.card_le_card_add_right (chainC_nonempty A hA m hm h'))

theorem chainY_subset_nsmul : ∀ h, chainY A hA m h ⊆ h • A
  | 0 => by simp [chainY]
  | h + 1 => by
    rw [chainY_succ, succ_nsmul]
    exact Finset.add_subset_add (chainY_subset_nsmul h) (chainC_subset A hA m h)

theorem card_nsmul_le_of_le (hA : A.Nonempty) {h k : ℕ} (hhk : h ≤ k) : (h • A).card ≤ (k • A).card := by
  obtain ⟨z, hz⟩ := hA.nsmul (n := k - h)
  have : k • A = h • A + (k - h) • A := by rw [← add_nsmul]; congr 1; omega
  rw [this]
  exact Finset.card_le_card_add_right ⟨z, hz⟩

theorem chainY_card_le {h k : ℕ} (hhk : h ≤ k) :
    (chainY A hA m h).card ≤ (k • A).card :=
  (Finset.card_le_card (chainY_subset_nsmul A hA m h)).trans (card_nsmul_le_of_le A hA hhk)

/-- The selected set `B = C₀ ∪ ⋯ ∪ C_{j-1}`. -/
noncomputable def selB (j : ℕ) : Finset G := (Finset.range j).biUnion (chainC A hA m)

theorem selB_subset (j : ℕ) : selB A hA m j ⊆ A := by
  intro x hx
  obtain ⟨h, _, hx⟩ := Finset.mem_biUnion.1 hx
  exact chainC_subset A hA m h hx

theorem selB_card (j : ℕ) : (selB A hA m j).card ≤ j * m := by
  calc (selB A hA m j).card ≤ ∑ h ∈ Finset.range j, (chainC A hA m h).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _h ∈ Finset.range j, m := Finset.sum_le_sum (fun h _ => chainC_card A hA m h)
    _ = j * m := by simp

theorem chainY_subset_selB {j : ℕ} : ∀ h, h ≤ j → chainY A hA m h ⊆ h • selB A hA m j
  | 0, _ => by simp [chainY]
  | h + 1, hh => by
    rw [chainY_succ, succ_nsmul]
    apply Finset.add_subset_add (chainY_subset_selB h (by omega))
    intro x hx
    exact Finset.mem_biUnion.2 ⟨h, Finset.mem_range.2 (by omega), hx⟩

/-- First-exit estimate, inequality (4) of the proof in counted form: for any word
`w 0, …, w (d-1)` from `A`, at most `d |Y_{i+d}| / m` starting points `y ∈ Y_i` leave the chain. -/
theorem exit_bound (hm : 1 ≤ m) (i : ℕ) (w : ℕ → G) : ∀ d, (∀ q < d, w q ∈ A) →
    m * ((chainY A hA m i).filter
      (fun y => y + ∑ q ∈ Finset.range d, w q ∉ chainY A hA m (i + d))).card ≤
      d * (chainY A hA m (i + d)).card := by
  intro d
  induction d with
  | zero => intro _; simp
  | succ d ih =>
    intro hw
    set Y := chainY A hA m with hY
    have ih' := ih (fun q hq => hw q (by omega))
    set bad := (Y i).filter (fun y => y + ∑ q ∈ Finset.range d, w q ∉ Y (i + d)) with hbad
    set E := (Y i).filter (fun y => y + ∑ q ∈ Finset.range d, w q ∈ Y (i + d) ∧
      y + ∑ q ∈ Finset.range d, w q + w d ∉ Y (i + d + 1)) with hE
    have hsub : (Y i).filter (fun y => y + ∑ q ∈ Finset.range (d + 1), w q ∉ Y (i + (d + 1)))
        ⊆ bad ∪ E := by
      intro y hy
      rw [Finset.mem_filter] at hy
      rw [Finset.mem_union, hbad, hE, Finset.mem_filter, Finset.mem_filter]
      by_cases hin : y + ∑ q ∈ Finset.range d, w q ∈ Y (i + d)
      · right
        refine ⟨hy.1, hin, ?_⟩
        simpa [Finset.sum_range_succ, add_assoc] using hy.2
      · left; exact ⟨hy.1, hin⟩
    have hE_le : m * E.card ≤ (Y (i + d + 1)).card := by
      have hmap : E.card ≤ (((Y (i + d)).image (· + w d)) \ Y (i + d + 1)).card := by
        apply Finset.card_le_card_of_injOn (fun y => y + ∑ q ∈ Finset.range d, w q + w d)
        · intro y hy
          rw [Finset.mem_coe, hE, Finset.mem_filter] at hy
          rw [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_image]
          exact ⟨⟨_, hy.2.1, rfl⟩, hy.2.2⟩
        · intro y _ y' _ hyy
          simpa using hyy
      exact (Nat.mul_le_mul_left m hmap).trans (chain_greedy A hA m (i + d) (w d) (hw d (by omega)))
    have hmono : (Y (i + d)).card ≤ (Y (i + (d + 1))).card :=
      chainY_card_mono A hA m hm (by omega)
    calc m * ((Y i).filter
          (fun y => y + ∑ q ∈ Finset.range (d + 1), w q ∉ Y (i + (d + 1)))).card
        ≤ m * (bad ∪ E).card := Nat.mul_le_mul_left m (Finset.card_le_card hsub)
      _ ≤ m * (bad.card + E.card) := Nat.mul_le_mul_left m (Finset.card_union_le _ _)
      _ = m * bad.card + m * E.card := by ring
      _ ≤ d * (Y (i + d)).card + (Y (i + d + 1)).card := add_le_add ih' hE_le
      _ ≤ d * (Y (i + (d + 1))).card + (Y (i + (d + 1))).card := by
          have : i + d + 1 = i + (d + 1) := by omega
          rw [this]
          exact add_le_add (Nat.mul_le_mul_left d hmono) le_rfl
      _ = (d + 1) * (Y (i + (d + 1))).card := by ring

end Greedy


section Averaging

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem piFinset_filter_card {α : Type*} [DecidableEq α] {ℓ : ℕ} (Y D : Finset α) (hD : D ⊆ Y)
    (r : Fin ℓ) :
    ((Fintype.piFinset fun _ : Fin ℓ => Y).filter (fun o => o r ∈ D)).card * Y.card =
      D.card * (Fintype.piFinset fun _ : Fin ℓ => Y).card := by
  have hfilt : (Fintype.piFinset fun _ : Fin ℓ => Y).filter (fun o => o r ∈ D) =
      Fintype.piFinset (Function.update (fun _ : Fin ℓ => Y) r D) := by
    ext o
    simp only [Finset.mem_filter, Fintype.mem_piFinset]
    constructor
    · rintro ⟨hY, hr⟩ s
      by_cases hs : s = r
      · subst hs; simpa using hr
      · rw [Function.update_of_ne hs]; exact hY s
    · intro h
      refine ⟨fun s => ?_, by simpa using h r⟩
      by_cases hs : s = r
      · subst hs; exact hD (by simpa using h s)
      · simpa [Function.update_of_ne hs] using h s
  rw [hfilt, Fintype.card_piFinset, Fintype.card_piFinset]
  have h1 : ∏ s, (Function.update (fun _ : Fin ℓ => Y) r D s).card =
      ∏ s, Function.update (fun _ : Fin ℓ => Y.card) r D.card s := by
    apply Finset.prod_congr rfl
    intro s _
    by_cases hs : s = r
    · subst hs; simp
    · simp [Function.update_of_ne hs]
  rw [h1, Finset.prod_update_of_mem (Finset.mem_univ r),
    ← Finset.mul_prod_erase Finset.univ (fun _ => Y.card) (Finset.mem_univ r)]
  rw [Finset.sdiff_singleton_eq_erase]
  ring

/-- The averaging step of the proof: reuse the interval `[i, i+d]` for `ℓ` blocks and average
over a common draw of offsets from `Y_i`. -/
theorem averaging (A : Finset G) (hA : A.Nonempty) (m : ℕ) (hm : 1 ≤ m) (i d ℓ : ℕ) :
    ((ℓ • (d • A)).card : ℝ) *
        (1 - (ℓ : ℝ) * d * (chainY A hA m (i + d)).card / (m * (chainY A hA m i).card)) ≤
      ((ℓ • chainY A hA m (i + d)).card : ℝ) := by
  set Y := chainY A hA m with hY
  set X := ℓ • (d • A) with hX
  have hYi : (Y i).Nonempty := chainY_nonempty A hA m hm i
  have hYipos : (0 : ℝ) < (Y i).card := by exact_mod_cast hYi.card_pos
  -- choose block words for each target point
  have hrep : ∀ x, ∃ W : ℕ → ℕ → G, x ∈ X →
      (∀ r < ℓ, ∀ q < d, W r q ∈ A) ∧
        ∑ r ∈ Finset.range ℓ, ∑ q ∈ Finset.range d, W r q = x := by
    intro x
    by_cases hx : x ∈ X
    · obtain ⟨z, hz, hzsum⟩ := (mem_nsmul_iff_range _ _ _).1 hx
      have hw : ∀ r, ∃ w : ℕ → G, r < ℓ → (∀ q < d, w q ∈ A) ∧
          ∑ q ∈ Finset.range d, w q = z r := by
        intro r
        by_cases hr : r < ℓ
        · obtain ⟨w, hw1, hw2⟩ := (mem_nsmul_iff_range _ _ _).1 (hz r hr)
          exact ⟨w, fun _ => ⟨hw1, hw2⟩⟩
        · exact ⟨fun _ => 0, fun h => absurd h hr⟩
      choose w hw using hw
      refine ⟨w, fun _ => ⟨fun r hr => (hw r hr).1, ?_⟩⟩
      rw [← hzsum]
      exact Finset.sum_congr rfl (fun r hr => (hw r (Finset.mem_range.1 hr)).2)
    · exact ⟨fun _ _ => 0, fun h => absurd h hx⟩
  choose W hW using hrep
  set O := Fintype.piFinset fun _ : Fin ℓ => Y i with hO
  have hOne : O.Nonempty := by
    rw [hO, Fintype.piFinset_nonempty]; exact fun _ => hYi
  have hOpos : (0 : ℝ) < O.card := by exact_mod_cast hOne.card_pos
  -- success predicate
  set succ : G → (Fin ℓ → G) → Prop := fun x o =>
    ∀ r : Fin ℓ, o r + ∑ q ∈ Finset.range d, W x r q ∈ Y (i + d) with hsucc
  classical
  -- successes for a fixed draw inject into ℓ • Y (i+d)
  have hinj : ∀ o ∈ O, (X.filter (fun x => succ x o)).card ≤ (ℓ • Y (i + d)).card := by
    intro o _
    apply Finset.card_le_card_of_injOn (fun x => x + ∑ r, o r)
    · intro x hx
      rw [Finset.mem_coe, Finset.mem_filter] at hx
      rw [Finset.mem_coe, mem_nsmul_iff_fin]
      refine ⟨fun r => o r + ∑ q ∈ Finset.range d, W x r q, hx.2, ?_⟩
      rw [Finset.sum_add_distrib, add_comm]
      congr 1
      rw [Fin.sum_univ_eq_sum_range (fun r => ∑ q ∈ Finset.range d, W x r q) ℓ]
      exact (hW x hx.1).2
    · intro x _ x' _ h
      simpa using h
  -- failures for a fixed target are rare
  have hfail : ∀ x ∈ X, (O.card : ℝ) *
      (1 - (ℓ : ℝ) * d * (Y (i + d)).card / (m * (Y i).card)) ≤
        ((O.filter (fun o => succ x o)).card : ℝ) := by
    intro x hx
    set bad : Fin ℓ → Finset G := fun r =>
      (Y i).filter (fun y => y + ∑ q ∈ Finset.range d, W x r q ∉ Y (i + d)) with hbad
    have hcover : O ⊆ O.filter (fun o => succ x o) ∪
        (Finset.univ : Finset (Fin ℓ)).biUnion (fun r => O.filter (fun o => o r ∈ bad r)) := by
      intro o ho
      by_cases hs : succ x o
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨ho, hs⟩)
      · apply Finset.mem_union_right
        simp only [hsucc, not_forall] at hs
        obtain ⟨r, hr⟩ := hs
        refine Finset.mem_biUnion.2 ⟨r, Finset.mem_univ _, Finset.mem_filter.2 ⟨ho, ?_⟩⟩
        rw [hbad, Finset.mem_filter]
        exact ⟨Fintype.mem_piFinset.1 ho r, hr⟩
    have hcard : (O.card : ℝ) ≤ ((O.filter (fun o => succ x o)).card : ℝ) +
        ∑ r : Fin ℓ, ((O.filter (fun o => o r ∈ bad r)).card : ℝ) := by
      have := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
      have h2 := Finset.card_biUnion_le (s := (Finset.univ : Finset (Fin ℓ)))
        (t := fun r => O.filter (fun o => o r ∈ bad r))
      exact_mod_cast this.trans (Nat.add_le_add_left h2 _)
    have hbadr : ∀ r : Fin ℓ, ((O.filter (fun o => o r ∈ bad r)).card : ℝ) ≤
        (O.card : ℝ) * (d * (Y (i + d)).card / (m * (Y i).card)) := by
      intro r
      have h1 := piFinset_filter_card (ℓ := ℓ) (Y i) (bad r) (Finset.filter_subset _ _) r
      have h2 := exit_bound A hA m hm i (W x r) d (fun q hq => (hW x hx).1 r r.2 q hq)
      have h1' : ((O.filter (fun o => o r ∈ bad r)).card : ℝ) * (Y i).card =
          (bad r).card * O.card := by exact_mod_cast h1
      have h2' : (m : ℝ) * (bad r).card ≤ d * (Y (i + d)).card := by exact_mod_cast h2
      have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
      rw [mul_div_assoc', le_div_iff₀ (by positivity)]
      calc ((O.filter (fun o => o r ∈ bad r)).card : ℝ) * (m * (Y i).card)
          = m * (((O.filter (fun o => o r ∈ bad r)).card : ℝ) * (Y i).card) := by ring
        _ = m * (bad r).card * O.card := by rw [h1']; ring
        _ ≤ d * (Y (i + d)).card * O.card :=
            mul_le_mul_of_nonneg_right h2' (by positivity)
        _ = O.card * (d * (Y (i + d)).card) := by ring
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin ℓ))) (fun r _ => hbadr r)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have : (O.card : ℝ) * (1 - (ℓ : ℝ) * d * (Y (i + d)).card / (m * (Y i).card)) =
        O.card - ℓ * (O.card * (d * (Y (i + d)).card / (m * (Y i).card))) := by ring
    rw [this]
    linarith
  -- double counting
  have hdouble : ∑ o ∈ O, ((X.filter (fun x => succ x o)).card : ℝ) =
      ∑ x ∈ X, ((O.filter (fun o => succ x o)).card : ℝ) := by
    simp only [Finset.card_filter]
    push_cast
    exact Finset.sum_comm
  have hlow : ∑ _o ∈ O, ((X.card : ℝ) *
      (1 - (ℓ : ℝ) * d * (Y (i + d)).card / (m * (Y i).card)) / O.card * O.card) ≤
      ∑ o ∈ O, ((X.filter (fun x => succ x o)).card : ℝ) := by
    rw [hdouble, Finset.sum_const, nsmul_eq_mul]
    calc (O.card : ℝ) * ((X.card : ℝ) *
          (1 - (ℓ : ℝ) * d * (Y (i + d)).card / (m * (Y i).card)) / O.card * O.card)
        = ∑ _x ∈ X, (O.card : ℝ) *
            (1 - (ℓ : ℝ) * d * (Y (i + d)).card / (m * (Y i).card)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; field_simp
      _ ≤ ∑ x ∈ X, ((O.filter (fun o => succ x o)).card : ℝ) := Finset.sum_le_sum hfail
  obtain ⟨o, ho, hole⟩ := Finset.exists_le_of_sum_le hOne hlow
  have := hinj o ho
  rw [div_mul_cancel₀ _ hOpos.ne'] at hole
  exact hole.trans (by exact_mod_cast this)

end Averaging


section Selection

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Lower bound `|pA| ≥ |kA|^(p/k)` in real form. -/
theorem rpow_le_card_nsmul (A : Finset G) {p k : ℕ} (hp : 1 ≤ p) (hpk : p ≤ k) :
    ((k • A).card : ℝ) ^ ((p : ℝ) / k) ≤ ((p • A).card : ℝ) := by
  have hk : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have h := card_nsmul_pow_le A hp k hpk
  have h' : ((k • A).card : ℝ) ^ p ≤ ((p • A).card : ℝ) ^ k := by exact_mod_cast h
  have hN : (0 : ℝ) ≤ (k • A).card := by positivity
  have hx : (0 : ℝ) ≤ ((k • A).card : ℝ) ^ ((p : ℝ) / k) := Real.rpow_nonneg hN _
  have : (((k • A).card : ℝ) ^ ((p : ℝ) / k)) ^ k = ((k • A).card : ℝ) ^ p := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN, div_mul_cancel₀ _ hk.ne', Real.rpow_natCast]
  rw [← this] at h'
  exact (pow_le_pow_iff_left₀ hx (by positivity) (by omega)).1 h'

/-- **Selection lemma**, display (2) of the proof.  Let `b, L ≥ 2` and `k ≥ b ^ L`, and put
`λ = (1 - 1/b)^2`, `N = |kA|`.  Every finite `A` in an abelian group contains a subset `B` with
`|B| ≤ k ⌈4 k N^(1/L)⌉` and `|kB| ≥ (3/4) N^λ`. -/
theorem selection_lemma (b L k : ℕ) (hb : 2 ≤ b) (hL : 2 ≤ L) (hk : b ^ L ≤ k) (A : Finset G) :
    ∃ B ⊆ A, B.card ≤ k * ⌈4 * k * ((k • A).card : ℝ) ^ ((1 : ℝ) / L)⌉₊ ∧
      (3 / 4 : ℝ) * ((k • A).card : ℝ) ^ ((1 - 1 / (b : ℝ)) ^ 2) ≤ ((k • B).card : ℝ) := by
  have hbpos : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hk1 : 1 ≤ k := le_trans (Nat.one_le_pow _ _ (by omega)) hk
  have hlam : 0 < (1 - 1 / (b : ℝ)) ^ 2 := by
    have : 1 / (b : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    nlinarith
  rcases A.eq_empty_or_nonempty with hA | hA
  · subst hA
    refine ⟨∅, le_rfl, by simp, ?_⟩
    rw [Finset.nsmul_empty (by omega), Finset.card_empty, Nat.cast_zero,
      Real.zero_rpow hlam.ne']
    simp
  -- the main case
  set N : ℕ := (k • A).card with hNdef
  have hN1 : 1 ≤ N := (hA.nsmul).card_pos
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  set r : ℝ := (N : ℝ) ^ ((1 : ℝ) / L) with hr
  have hr1 : 1 ≤ r := Real.one_le_rpow hNR (by positivity)
  set m : ℕ := ⌈4 * k * r⌉₊ with hm
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hmR : 4 * k * r ≤ m := Nat.le_ceil _
  have hm1 : 1 ≤ m := by
    have : (1 : ℝ) ≤ m := by nlinarith
    exact_mod_cast this
  set Y := chainY A hA m with hY
  have hYpos : ∀ h, (0 : ℝ) < (Y h).card := fun h => by
    exact_mod_cast (chainY_nonempty A hA m hm1 h).card_pos
  -- the index list 0, 1, b, …, b^(L-1)
  set e : ℕ → ℕ := fun t => if t = 0 then 0 else b ^ (t - 1) with he
  have he_succ : ∀ t, e (t + 1) = b ^ t := fun t => by simp [he]
  have he_le : ∀ t, t ≤ L → e t ≤ k := by
    intro t ht
    rcases Nat.eq_zero_or_pos t with rfl | htpos
    · simp [he]
    · have : e t = b ^ (t - 1) := by simp [he, htpos.ne']
      rw [this]
      exact le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hk
  -- an interval with slow growth
  have hslow : ∃ t < L, ((Y (e (t + 1))).card : ℝ) ≤ r * (Y (e t)).card := by
    by_contra hcon
    push Not at hcon
    have hgrow : ∀ t ≤ L, r ^ t ≤ (Y (e t)).card := by
      intro t
      induction t with
      | zero => intro _; simp [he, Y, chainY]
      | succ t ih =>
        intro ht
        have := ih (by omega)
        have h2 := hcon t (by omega)
        calc r ^ (t + 1) = r * r ^ t := by ring
          _ ≤ r * (Y (e t)).card := mul_le_mul_of_nonneg_left this (by positivity)
          _ ≤ (Y (e (t + 1))).card := h2.le
    have hrL : r ^ L = N := by
      rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), one_div_mul_cancel
        (by exact_mod_cast (show L ≠ 0 by omega)), Real.rpow_one]
    have h1 := hgrow (L - 1) (by omega)
    have h2 := hcon (L - 1) (by omega)
    have h3 : ((Y (e (L - 1 + 1))).card : ℝ) ≤ N := by
      exact_mod_cast chainY_card_le A hA m (he_le _ (by omega))
    have : r ^ L < N := by
      calc r ^ L = r * r ^ (L - 1) := by rw [← pow_succ']; congr 1; omega
        _ ≤ r * (Y (e (L - 1))).card := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ < (Y (e (L - 1 + 1))).card := h2
        _ ≤ N := h3
    linarith
  obtain ⟨t, htL, hratio⟩ := hslow
  set i := e t with hi
  set j := e (t + 1) with hj
  have hjb : j = b ^ t := he_succ t
  have hij : i < j := by
    rcases Nat.eq_zero_or_pos t with rfl | htpos
    · simp [hi, hj, he]
    · have : i = b ^ (t - 1) := by simp [hi, he, htpos.ne']
      rw [this, hjb]
      exact Nat.pow_lt_pow_right (by omega) (by omega)
  have hbi : b * i ≤ j := by
    rcases Nat.eq_zero_or_pos t with rfl | htpos
    · simp [hi, he]
    · have : i = b ^ (t - 1) := by simp [hi, he, htpos.ne']
      rw [this, hjb, ← pow_succ']
      exact le_of_eq (by congr 1; omega)
  have hbj : b * j ≤ k := by
    rw [hjb, ← pow_succ']
    exact le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hk
  have hj1 : 1 ≤ j := by omega
  have hjk : j ≤ k := le_trans (Nat.le_mul_of_pos_left j (by omega)) hbj
  set d := j - i with hd
  have hid : i + d = j := by omega
  set ℓ := k / j with hℓ
  have hℓ1 : 1 ≤ ℓ := (Nat.one_le_div_iff (by omega)).2 hjk
  have hℓj : j * ℓ ≤ k := Nat.mul_div_le k j
  have hℓj' : k < j * ℓ + j := by
    have := Nat.div_add_mod k j
    have := Nat.mod_lt k (show j > 0 by omega)
    rw [hℓ]; nlinarith
  set p := d * ℓ with hp
  have hp1 : 1 ≤ p := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have hpk : p ≤ k := le_trans (Nat.mul_le_mul_right ℓ (show d ≤ j by omega)) hℓj
  -- averaging
  have havg := averaging A hA m hm1 i d ℓ
  rw [hid] at havg
  have hfrac : (ℓ : ℝ) * d * (Y j).card / (m * (Y i).card) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by have := hYpos i; positivity) (by norm_num)]
    have hpkR : (ℓ : ℝ) * d ≤ k := by
      have : ((d * ℓ : ℕ) : ℝ) ≤ k := by exact_mod_cast hpk
      push_cast at this; linarith
    have hratio' : ((Y j).card : ℝ) ≤ r * (Y i).card := hratio
    have hYi := hYpos i
    calc (ℓ : ℝ) * d * (Y j).card * 4 ≤ k * (r * (Y i).card) * 4 := by
          have : (ℓ : ℝ) * d * (Y j).card ≤ k * (r * (Y i).card) :=
            mul_le_mul hpkR hratio' (by positivity) (by positivity)
          linarith
      _ = 4 * k * r * (Y i).card := by ring
      _ ≤ m * (Y i).card := mul_le_mul_of_nonneg_right hmR hYi.le
      _ = 1 * (m * (Y i).card) := by ring
  have hpA : (3 / 4 : ℝ) * (p • A).card ≤ (ℓ • Y j).card := by
    have : p • A = ℓ • (d • A) := by rw [hp, mul_nsmul]
    rw [this]
    have h0 : (0 : ℝ) ≤ ((ℓ • (d • A)).card : ℝ) := by positivity
    nlinarith
  -- the selected set
  set B := selB A hA m j with hB
  have hBA : B ⊆ A := selB_subset A hA m j
  have hBne : B.Nonempty := by
    obtain ⟨c, hc⟩ := chainC_nonempty A hA m hm1 0
    exact ⟨c, Finset.mem_biUnion.2 ⟨0, Finset.mem_range.2 (by omega), hc⟩⟩
  have hkB : ((ℓ • Y j).card : ℝ) ≤ (k • B).card := by
    have h1 : ℓ • Y j ⊆ (j * ℓ) • B := by
      rw [mul_nsmul]
      exact Finset.nsmul_subset_nsmul_left (chainY_subset_selB A hA m j le_rfl)
    have h2 := card_nsmul_le_of_le B hBne hℓj
    exact_mod_cast (Finset.card_le_card h1).trans h2
  refine ⟨B, hBA, ?_, ?_⟩
  · calc B.card ≤ j * m := selB_card A hA m j
      _ ≤ k * m := Nat.mul_le_mul_right m hjk
  · -- exponent comparison p / k ≥ λ
    have hexp : (1 - 1 / (b : ℝ)) ^ 2 ≤ (p : ℝ) / k := by
      have hkpos : (0 : ℝ) < k := by linarith
      rw [le_div_iff₀ hkpos]
      have hbR : (0 : ℝ) < b := by linarith
      have e1 : (b : ℝ) * i ≤ j := by exact_mod_cast hbi
      have e2 : (b : ℝ) * j ≤ k := by exact_mod_cast hbj
      have e3 : (k : ℝ) < j * ℓ + j := by exact_mod_cast hℓj'
      have e4 : (d : ℝ) = j - i := by rw [hd]; push_cast [hij.le]; ring
      have hpR : (p : ℝ) = d * ℓ := by rw [hp]; push_cast; ring
      -- d ≥ (1 - 1/b) j and jℓ ≥ (1 - 1/b) k
      have f1 : (1 - 1 / (b : ℝ)) * j ≤ d := by
        rw [e4]
        have : (i : ℝ) ≤ j / b := by rw [le_div_iff₀ hbR]; linarith
        have : (1 - 1 / (b : ℝ)) * j = j - j / b := by ring
        linarith
      have f2 : (1 - 1 / (b : ℝ)) * k ≤ j * ℓ := by
        have : (j : ℝ) ≤ k / b := by rw [le_div_iff₀ hbR]; linarith
        have : (1 - 1 / (b : ℝ)) * k = k - k / b := by ring
        linarith
      have hb1 : (0 : ℝ) ≤ 1 - 1 / (b : ℝ) := by
        have : 1 / (b : ℝ) ≤ 1 := by rw [div_le_one hbR]; linarith
        linarith
      have hjR : (0 : ℝ) < j := by exact_mod_cast hj1
      have hℓR : (0 : ℝ) ≤ ℓ := by positivity
      rw [hpR]
      -- (1-1/b)^2 k ≤ (1-1/b) j ℓ ≤ d ℓ
      calc (1 - 1 / (b : ℝ)) ^ 2 * k = (1 - 1 / (b : ℝ)) * ((1 - 1 / (b : ℝ)) * k) := by ring
        _ ≤ (1 - 1 / (b : ℝ)) * (j * ℓ) := mul_le_mul_of_nonneg_left f2 hb1
        _ = ((1 - 1 / (b : ℝ)) * j) * ℓ := by ring
        _ ≤ d * ℓ := mul_le_mul_of_nonneg_right f1 hℓR
    have h1 : (N : ℝ) ^ ((1 - 1 / (b : ℝ)) ^ 2) ≤ (N : ℝ) ^ ((p : ℝ) / k) :=
      Real.rpow_le_rpow_of_exponent_le hNR hexp
    have h2 := rpow_le_card_nsmul A hp1 hpk
    calc (3 / 4 : ℝ) * (N : ℝ) ^ ((1 - 1 / (b : ℝ)) ^ 2)
        ≤ (3 / 4 : ℝ) * (p • A).card := by
          apply mul_le_mul_of_nonneg_left (h1.trans h2) (by norm_num)
      _ ≤ (ℓ • Y j).card := hpA
      _ ≤ (k • B).card := hkB

end Selection


section Hitting

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

omit [AddCommGroup G] in
/-- At most `(n+1)^M` subsets of `G` have at most `M` elements. -/
theorem card_small_subsets_le (M : ℕ) :
    ((Finset.univ : Finset (Finset G)).filter (fun B => B.card ≤ M)).card ≤
      (Fintype.card G + 1) ^ M := by
  classical
  have hcard : (Finset.univ : Finset (Fin M → Option G)).card = (Fintype.card G + 1) ^ M := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_option, Fintype.card_fin]
  rw [← hcard]
  apply Finset.card_le_card_of_surjOn
    (fun t : Fin M → Option G => Finset.univ.filter (fun g => ∃ r, t r = some g))
  intro B hB
  rw [Finset.mem_coe, Finset.mem_filter] at hB
  refine ⟨fun r => if h : (r : ℕ) < B.card then some (B.equivFin.symm ⟨r, h⟩ : G) else none,
    Finset.mem_coe.2 (Finset.mem_univ _), ?_⟩
  ext g
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨r, hr⟩
    by_cases h : (r : ℕ) < B.card
    · simp only [h, dite_true, Option.some.injEq] at hr
      rw [← hr]; exact (B.equivFin.symm _).2
    · simp [h] at hr
  · intro hg
    set q := B.equivFin ⟨g, hg⟩ with hq
    refine ⟨⟨q, lt_of_lt_of_le q.2 hB.2⟩, ?_⟩
    simp only [Fin.eta, hq, Equiv.symm_apply_apply]
    split_ifs with h
    · rfl
    · exact absurd (B.equivFin ⟨g, hg⟩).2 h

/-- The union bound: if `|F| e^{-c h / n} < 1` and every member of `F` has at least `c` points,
then some set of at most `h` points meets every member of `F`. -/
theorem exists_hitting_set (F : Finset (Finset G)) (c : ℝ) (h : ℕ)
    (hc : ∀ K ∈ F, c ≤ K.card)
    (hF : (F.card : ℝ) * Real.exp (-(c * h / Fintype.card G)) < 1) :
    ∃ T : Finset G, T.card ≤ h ∧ ∀ K ∈ F, ∃ x ∈ T, x ∈ K := by
  classical
  set n := Fintype.card G with hn
  have hnpos : 0 < n := Fintype.card_pos_iff.2 ⟨0⟩
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  set U := (Finset.univ : Finset (Fin h → G)) with hU
  have hUcard : (U.card : ℝ) = (n : ℝ) ^ h := by
    rw [hU, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]; push_cast; rfl
  set bad : Finset G → Finset (Fin h → G) := fun K => U.filter (fun t => ∀ r, t r ∉ K) with hbad
  have hbadcard : ∀ K ∈ F, ((bad K).card : ℝ) ≤ (n : ℝ) ^ h * Real.exp (-(c * h / n)) := by
    intro K hK
    have heq : bad K = Fintype.piFinset (fun _ : Fin h => Kᶜ) := by
      ext t; simp [hbad, hU]
    rw [heq, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.card_compl]
    have hKle : K.card ≤ n := Finset.card_le_univ K
    rw [← hn, Nat.cast_pow, Nat.cast_sub hKle]
    have h1 : (n : ℝ) - K.card = n * (1 - K.card / n) := by field_simp
    rw [h1, mul_pow]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h2 : 0 ≤ 1 - (K.card : ℝ) / n := by
      rw [sub_nonneg, div_le_one hnR]; exact_mod_cast hKle
    calc (1 - (K.card : ℝ) / n) ^ h ≤ (Real.exp (-(K.card / n))) ^ h :=
          pow_le_pow_left₀ h2 (Real.one_sub_le_exp_neg _) h
      _ = Real.exp (-(K.card * h / n)) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (-(c * h / n)) := by
          apply Real.exp_le_exp.2
          have := hc K hK
          have : c * h / n ≤ K.card * h / n :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right this (by positivity)) hnR.le
          linarith
  have hunion : ((F.biUnion bad).card : ℝ) < U.card := by
    calc ((F.biUnion bad).card : ℝ) ≤ ∑ K ∈ F, ((bad K).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _K ∈ F, (n : ℝ) ^ h * Real.exp (-(c * h / n)) := Finset.sum_le_sum hbadcard
      _ = (n : ℝ) ^ h * (F.card * Real.exp (-(c * h / n))) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ < (n : ℝ) ^ h * 1 := mul_lt_mul_of_pos_left hF (by positivity)
      _ = U.card := by rw [hUcard, mul_one]
  have : ∃ t ∈ U, t ∉ F.biUnion bad := by
    by_contra hcon
    push Not at hcon
    have : U ⊆ F.biUnion bad := hcon
    have := Finset.card_le_card this
    have : (U.card : ℝ) ≤ (F.biUnion bad).card := by exact_mod_cast this
    linarith
  obtain ⟨t, _, ht⟩ := this
  refine ⟨Finset.univ.image t, ?_, ?_⟩
  · exact Finset.card_image_le.trans (by simp)
  · intro K hK
    have : t ∉ bad K := fun h => ht (Finset.mem_biUnion.2 ⟨K, hK, h⟩)
    simp only [hbad, Finset.mem_filter, not_and, not_forall, not_not] at this
    obtain ⟨r, hr⟩ := this (Finset.mem_univ _)
    exact ⟨t r, Finset.mem_image_of_mem _ (Finset.mem_univ _), hr⟩

end Hitting


section Asymptotics

/-- For `e < E`, eventually `C x^e log(2x) ≤ x^E / 2`. -/
theorem eventually_le_rpow (C e E : ℝ) (hC : 0 ≤ C) (heE : e < E) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → 2 ≤ x ∧ C * x ^ e * Real.log (2 * x) ≤ x ^ E / 2 := by
  set δ := E - e with hδ
  have hδpos : 0 < δ := by rw [hδ]; linarith
  set C' := C * (2 : ℝ) ^ (δ / 2) * (2 / δ) with hC'
  have hC'0 : 0 ≤ C' := by positivity
  refine ⟨max 2 ((2 * C') ^ (2 / δ)), fun x hx => ⟨le_trans (le_max_left _ _) hx, ?_⟩⟩
  have hx2 : 2 ≤ x := le_trans (le_max_left _ _) hx
  have hx0 : 0 < x := by linarith
  have hxbig : (2 * C') ^ (2 / δ) ≤ x := le_trans (le_max_right _ _) hx
  -- x^(δ/2) ≥ 2 C'
  have hpow : 2 * C' ≤ x ^ (δ / 2) := by
    have h1 := Real.rpow_le_rpow (by positivity) hxbig (show 0 ≤ δ / 2 by positivity)
    rw [← Real.rpow_mul (by positivity), div_mul_div_comm, mul_comm 2 δ,
      div_self (by positivity), Real.rpow_one] at h1
    exact h1
  have hlog : Real.log (2 * x) ≤ (2 * x) ^ (δ / 2) / (δ / 2) :=
    Real.log_le_rpow_div (by positivity) (by positivity)
  have h2x : (2 * x) ^ (δ / 2) = (2 : ℝ) ^ (δ / 2) * x ^ (δ / 2) :=
    Real.mul_rpow (by norm_num) hx0.le
  have hxE : x ^ E = x ^ e * x ^ (δ / 2) * x ^ (δ / 2) := by
    rw [mul_assoc, ← Real.rpow_add hx0, ← Real.rpow_add hx0]; congr 1; rw [hδ]; ring
  have hxe : 0 ≤ x ^ e := Real.rpow_nonneg hx0.le _
  have hxd : 0 ≤ x ^ (δ / 2) := Real.rpow_nonneg hx0.le _
  calc C * x ^ e * Real.log (2 * x)
      ≤ C * x ^ e * ((2 * x) ^ (δ / 2) / (δ / 2)) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = C' * (x ^ e * x ^ (δ / 2)) := by
        rw [h2x, hC']; field_simp
    _ ≤ (x ^ (δ / 2) / 2) * (x ^ e * x ^ (δ / 2)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = x ^ E / 2 := by rw [hxE]; ring

end Asymptotics

/-- The summand budget `M = k ⌈4 k n^(1/L)⌉` of Section 3. -/
noncomputable def budgetM (k L n : ℕ) : ℕ := k * ⌈4 * k * (n : ℝ) ^ ((1 : ℝ) / L)⌉₊

/-- The number of samples `h = ⌈8 M n^(1-λ) log(2n)⌉` of Section 3, with `λ = (1-1/b)^2`. -/
noncomputable def budgetH (b L k n : ℕ) : ℕ :=
  ⌈8 * (budgetM k L n : ℝ) * (n : ℝ) ^ (1 - (1 - 1 / (b : ℝ)) ^ 2) * Real.log (2 * n)⌉₊

theorem lam_bounds {b : ℕ} (hb : 2 ≤ b) :
    0 < (1 - 1 / (b : ℝ)) ^ 2 ∧ (1 - 1 / (b : ℝ)) ^ 2 ≤ 1 ∧ 0 ≤ 1 - 1 / (b : ℝ) := by
  have hbR : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have h1 : 1 / (b : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have h2 : 0 < 1 / (b : ℝ) := by positivity
  refine ⟨by nlinarith, by nlinarith, by linarith⟩

section Main

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- **Section 3 of the proof (a single set of holes).**  If the sample budget satisfies
`h ≤ n/2`, then some set `T` of at most `h` points has a complement `G \ T` that is not a
`k`-fold sumset `kA` for any `A ⊆ G`. -/
theorem exists_nonrep_of_budget (b L k : ℕ) (hb : 2 ≤ b) (hL : 2 ≤ L) (hk : b ^ L ≤ k)
    (hh : (budgetH b L k (Fintype.card G) : ℝ) ≤ (Fintype.card G : ℝ) / 2) :
    ∃ T : Finset G, T.card ≤ budgetH b L k (Fintype.card G) ∧
      ∀ A : Finset G, k • A ≠ Finset.univ \ T := by
  classical
  set n := Fintype.card G with hn
  have hn1 : 1 ≤ n := Fintype.card_pos_iff.2 ⟨0⟩
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hk1 : 1 ≤ k := le_trans (Nat.one_le_pow _ _ (by omega)) hk
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  obtain ⟨hlam0, hlam1, _⟩ := lam_bounds hb
  set lam := (1 - 1 / (b : ℝ)) ^ 2 with hlam
  set M := budgetM k L n with hM
  set h := budgetH b L k n with hhdef
  set c : ℝ := (3 / 8) * (n : ℝ) ^ lam with hc
  set F : Finset (Finset G) :=
    ((Finset.univ : Finset (Finset G)).filter
      (fun B => B.card ≤ M ∧ c ≤ ((k • B).card : ℝ))).image (fun B => k • B) with hF
  have hFc : ∀ K ∈ F, c ≤ K.card := by
    intro K hK
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.1 hK
    exact (Finset.mem_filter.1 hB).2.2
  have hFcard : F.card ≤ (n + 1) ^ M := by
    refine Finset.card_image_le.trans (le_trans (Finset.card_le_card ?_)
      (card_small_subsets_le (G := G) M))
    intro B hB
    rw [Finset.mem_filter] at hB ⊢
    exact ⟨hB.1, hB.2.1⟩
  have hM1 : 1 ≤ M := by
    rw [hM, budgetM]
    apply Nat.one_le_iff_ne_zero.2
    apply Nat.mul_ne_zero (by omega)
    apply Nat.one_le_iff_ne_zero.1
    apply Nat.one_le_iff_ne_zero.2
    rw [Ne, Nat.ceil_eq_zero, not_le]
    have : (0 : ℝ) < (n : ℝ) ^ ((1 : ℝ) / L) := Real.rpow_pos_of_pos (by linarith) _
    positivity
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have hlog2n : 0 < Real.log (2 * n) := Real.log_pos (by linarith)
  have hlogle : Real.log (n + 1) ≤ Real.log (2 * n) :=
    Real.log_le_log (by positivity) (by linarith)
  have hhge : 8 * (M : ℝ) * (n : ℝ) ^ (1 - lam) * Real.log (2 * n) ≤ h := Nat.le_ceil _
  have hnn : (n : ℝ) ^ lam * (n : ℝ) ^ (1 - lam) = n := by
    rw [← Real.rpow_add (by linarith)]; simp
  have hch : 3 * M * Real.log (2 * n) ≤ c * h / n := by
    rw [le_div_iff₀ (by linarith)]
    calc 3 * M * Real.log (2 * n) * n
        = c * (8 * (M : ℝ) * (n : ℝ) ^ (1 - lam) * Real.log (2 * n)) := by
          rw [hc]
          have : (3 / 8 : ℝ) * (n : ℝ) ^ lam * (8 * M * (n : ℝ) ^ (1 - lam) * Real.log (2 * n))
              = 3 * M * Real.log (2 * n) * ((n : ℝ) ^ lam * (n : ℝ) ^ (1 - lam)) := by ring
          rw [this, hnn]
      _ ≤ c * h := mul_le_mul_of_nonneg_left hhge (by positivity)
  have hFexp : (F.card : ℝ) * Real.exp (-(c * h / n)) < 1 := by
    have h1 : (F.card : ℝ) ≤ ((n : ℝ) + 1) ^ M := by exact_mod_cast hFcard
    have h2 : ((n : ℝ) + 1) ^ M = Real.exp (M * Real.log (n + 1)) := by
      rw [Real.exp_nat_mul, Real.exp_log (by positivity)]
    calc (F.card : ℝ) * Real.exp (-(c * h / n))
        ≤ Real.exp (M * Real.log (n + 1)) * Real.exp (-(3 * M * Real.log (2 * n))) := by
          rw [← h2]
          apply mul_le_mul h1 (Real.exp_le_exp.2 (by linarith)) (by positivity) (by positivity)
      _ = Real.exp (M * Real.log (n + 1) - 3 * M * Real.log (2 * n)) := by
          rw [← Real.exp_add]; ring_nf
      _ < 1 := by
          have hneg : (M : ℝ) * Real.log (n + 1) - 3 * M * Real.log (2 * n) < 0 := by nlinarith
          calc Real.exp (M * Real.log (n + 1) - 3 * M * Real.log (2 * n)) < Real.exp 0 :=
                Real.exp_lt_exp.2 hneg
            _ = 1 := Real.exp_zero
  obtain ⟨T, hTcard, hT⟩ := exists_hitting_set F c h hFc hFexp
  refine ⟨T, hTcard, ?_⟩
  intro A hA
  -- |kA| ≥ n/2
  have hkA : (n : ℝ) / 2 ≤ (k • A).card := by
    rw [hA, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    have hTn : T.card ≤ n := Finset.card_le_univ T
    rw [Nat.cast_sub hTn]
    have : (T.card : ℝ) ≤ h := by exact_mod_cast hTcard
    linarith
  obtain ⟨B, hBA, hBcard, hBbig⟩ := selection_lemma b L k hb hL hk A
  have hNn : ((k • A).card : ℝ) ≤ n := by exact_mod_cast Finset.card_le_univ _
  have hBM : B.card ≤ M := by
    refine hBcard.trans (Nat.mul_le_mul_left k (Nat.ceil_mono ?_))
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.rpow_le_rpow (by positivity) hNn (by positivity)
  have hBc : c ≤ ((k • B).card : ℝ) := by
    refine le_trans ?_ hBbig
    have h1 : ((n : ℝ) / 2) ^ lam ≤ ((k • A).card : ℝ) ^ lam :=
      Real.rpow_le_rpow (by positivity) hkA hlam0.le
    have h2 : ((n : ℝ) / 2) ^ lam = (n : ℝ) ^ lam / (2 : ℝ) ^ lam :=
      Real.div_rpow (by positivity) (by norm_num) _
    have h3 : (2 : ℝ) ^ lam ≤ 2 := by
      calc (2 : ℝ) ^ lam ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hlam1
        _ = 2 := Real.rpow_one 2
    have h4 : (0 : ℝ) < (2 : ℝ) ^ lam := by positivity
    have h5 : (n : ℝ) ^ lam / 2 ≤ (n : ℝ) ^ lam / (2 : ℝ) ^ lam :=
      div_le_div_of_nonneg_left (by positivity) h4 h3
    rw [hc]
    nlinarith
  have hmem : k • B ∈ F := Finset.mem_image.2
    ⟨B, Finset.mem_filter.2 ⟨Finset.mem_univ _, hBM, hBc⟩, rfl⟩
  obtain ⟨x, hxT, hxB⟩ := hT _ hmem
  have hxA : x ∈ k • A := Finset.nsmul_subset_nsmul_left hBA hxB
  rw [hA, Finset.mem_sdiff] at hxA
  exact hxA.2 hxT

end Main


/-- The exponent `1/L + 1 - λ` with `λ = (1 - 1/b)^2`. -/
noncomputable def expo (b L : ℕ) : ℝ := 1 / (L : ℝ) + 1 - (1 - 1 / (b : ℝ)) ^ 2

theorem budgetH_le (b L k n : ℕ) (hb : 2 ≤ b) (hL : 1 ≤ L) (hk1 : 1 ≤ k) (hn : 2 ≤ n) :
    (budgetH b L k n : ℝ) ≤ 42 * (k : ℝ) ^ 2 * (n : ℝ) ^ expo b L * Real.log (2 * n) := by
  obtain ⟨_, hlam1, _⟩ := lam_bounds hb
  set lam := (1 - 1 / (b : ℝ)) ^ 2 with hlam
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  set A : ℝ := (n : ℝ) ^ ((1 : ℝ) / L) with hA
  have hA1 : 1 ≤ A := Real.one_le_rpow (by linarith) (by positivity)
  set lg := Real.log (2 * n) with hlg
  have hlg : (3 / 4 : ℝ) ≤ lg := by
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 * n by positivity)
    have h2 : (2 * (n : ℝ))⁻¹ ≤ 1 / 4 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]; norm_num; linarith
    linarith
  have hM : (budgetM k L n : ℝ) ≤ 5 * (k : ℝ) ^ 2 * A := by
    rw [budgetM]; push_cast
    have h1 : (⌈4 * (k : ℝ) * A⌉₊ : ℝ) ≤ 4 * k * A + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : (k : ℝ) ≤ (k : ℝ) ^ 2 * A := by nlinarith
    calc (k : ℝ) * ⌈4 * (k : ℝ) * A⌉₊ ≤ k * (4 * k * A + 1) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 4 * (k : ℝ) ^ 2 * A + k := by ring
      _ ≤ 5 * (k : ℝ) ^ 2 * A := by linarith
  have hnl : (0 : ℝ) ≤ (n : ℝ) ^ (1 - lam) := Real.rpow_nonneg (by linarith) _
  have hexpo : A * (n : ℝ) ^ (1 - lam) = (n : ℝ) ^ expo b L := by
    rw [hA, ← Real.rpow_add (by linarith), expo]; congr 1; ring
  have hexpo1 : 1 ≤ (n : ℝ) ^ expo b L := by
    apply Real.one_le_rpow (by linarith)
    rw [expo]
    have : (0 : ℝ) ≤ 1 / L := by positivity
    linarith
  have hH : (budgetH b L k n : ℝ) ≤ 8 * (budgetM k L n : ℝ) * (n : ℝ) ^ (1 - lam) * lg + 1 := by
    rw [budgetH]
    apply (Nat.ceil_lt_add_one _).le
    have : (0 : ℝ) ≤ lg := by linarith
    positivity
  have hone : (1 : ℝ) ≤ 4 / 3 * ((k : ℝ) ^ 2 * (n : ℝ) ^ expo b L * lg) := by
    have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    have : (3 / 4 : ℝ) ≤ (k : ℝ) ^ 2 * (n : ℝ) ^ expo b L * lg := by
      have h1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 * (n : ℝ) ^ expo b L := by nlinarith
      nlinarith
    linarith
  calc (budgetH b L k n : ℝ) ≤ 8 * (budgetM k L n : ℝ) * (n : ℝ) ^ (1 - lam) * lg + 1 := hH
    _ ≤ 8 * (5 * (k : ℝ) ^ 2 * A) * (n : ℝ) ^ (1 - lam) * lg + 1 := by
        have : (0 : ℝ) ≤ lg := by linarith
        gcongr
    _ = 40 * (k : ℝ) ^ 2 * (A * (n : ℝ) ^ (1 - lam)) * lg + 1 := by ring
    _ = 40 * (k : ℝ) ^ 2 * (n : ℝ) ^ expo b L * lg + 1 := by rw [hexpo]
    _ ≤ 42 * (k : ℝ) ^ 2 * (n : ℝ) ^ expo b L * lg := by linarith

universe u

/-- **Main theorem.**  Let `b, L ≥ 2` be integers, `k ≥ b ^ L`, and `λ = (1 - 1/b)^2`, with
`1/L + 1 - λ < 1`.  For every finite abelian group `G` of sufficiently large order `n`
(depending on `b, L, k`) there is a set `S ⊆ G` missing at most
`42 k² n^(1/L + 1 - λ) log(2n)` points of `G` which is not `kA` for any `A ⊆ G`. -/
theorem main_theorem (b L k : ℕ) (hb : 2 ≤ b) (hL : 2 ≤ L) (hk : b ^ L ≤ k)
    (he : 1 / (L : ℝ) + 1 - (1 - 1 / (b : ℝ)) ^ 2 < 1) :
    ∃ n₀ : ℕ, ∀ (G : Type u) [AddCommGroup G] [Fintype G] [DecidableEq G],
      n₀ ≤ Fintype.card G →
      ∃ S : Finset G,
        ((Finset.univ \ S).card : ℝ) ≤
          42 * (k : ℝ) ^ 2 * (Fintype.card G : ℝ) ^ (1 / (L : ℝ) + 1 - (1 - 1 / (b : ℝ)) ^ 2) *
            Real.log (2 * Fintype.card G) ∧
        ∀ A : Finset G, k • A ≠ S := by
  have hk1 : 1 ≤ k := le_trans (Nat.one_le_pow _ _ (by omega)) hk
  obtain ⟨x₀, hx₀⟩ := eventually_le_rpow (42 * (k : ℝ) ^ 2) (expo b L) 1 (by positivity) he
  refine ⟨⌈x₀⌉₊, fun G _ _ _ hG => ?_⟩
  have hxn : x₀ ≤ (Fintype.card G : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hG)
  obtain ⟨hn2, hle⟩ := hx₀ _ hxn
  have hn2' : 2 ≤ Fintype.card G := by exact_mod_cast hn2
  have hH := budgetH_le b L k (Fintype.card G) hb (by omega) hk1 hn2'
  rw [Real.rpow_one] at hle
  obtain ⟨T, hT, hTA⟩ := exists_nonrep_of_budget (G := G) b L k hb hL hk (hH.trans hle)
  refine ⟨Finset.univ \ T, ?_, hTA⟩
  rw [Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)]
  exact le_trans (by exact_mod_cast hT) hH

/-- The threshold form: if every `S ⊆ G` with `|S| ≥ n - f` is a `k`-fold sumset `kA`, then
`f < 42 k² n^(1/L + 1 - λ) log(2n)`.  In other words `f_k(G) < 42 k² n^(1/L+1-λ) log(2n)` for
the largest such `f`, the threshold `f_k(G)` of Chae and Lee. -/
theorem threshold_lt (b L k : ℕ) (hb : 2 ≤ b) (hL : 2 ≤ L) (hk : b ^ L ≤ k)
    (he : 1 / (L : ℝ) + 1 - (1 - 1 / (b : ℝ)) ^ 2 < 1) :
    ∃ n₀ : ℕ, ∀ (G : Type u) [AddCommGroup G] [Fintype G] [DecidableEq G],
      n₀ ≤ Fintype.card G →
      ∀ f : ℕ, (∀ S : Finset G, Fintype.card G - f ≤ S.card → ∃ A : Finset G, k • A = S) →
        (f : ℝ) <
          42 * (k : ℝ) ^ 2 * (Fintype.card G : ℝ) ^ (1 / (L : ℝ) + 1 - (1 - 1 / (b : ℝ)) ^ 2) *
            Real.log (2 * Fintype.card G) := by
  obtain ⟨n₀, hn₀⟩ := main_theorem.{u} b L k hb hL hk he
  refine ⟨n₀, fun G _ _ _ hG f hf => ?_⟩
  obtain ⟨S, hS, hSA⟩ := hn₀ G hG
  have hlt : f < (Finset.univ \ S).card := by
    by_contra hcon
    push Not at hcon
    have hc : (Finset.univ \ S).card = Fintype.card G - S.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    have hSle : S.card ≤ Fintype.card G := Finset.card_le_univ S
    obtain ⟨A, hA⟩ := hf S (by omega)
    exact hSA A hA
  exact lt_of_lt_of_le (by exact_mod_cast hlt) hS

/-- **The vanishing-exponent conjecture** (the prediction before Chae–Lee, Conjecture 5.1):
for every `ε > 0` there is `k₀` such that for every fixed `k ≥ k₀` and every finite abelian
group `G` of sufficiently large order `n` (depending on `k, ε`) the threshold satisfies
`f_k(G) ≤ n^ε`; i.e. every `f` for which all `S ⊆ G` with `|S| ≥ n - f` are `k`-fold sumsets
satisfies `f ≤ n^ε`. -/
theorem exponent_tends_to_zero (ε : ℝ) (hε : 0 < ε) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∃ n₀ : ℕ, ∀ (G : Type u) [AddCommGroup G] [Fintype G]
      [DecidableEq G], n₀ ≤ Fintype.card G →
      ∀ f : ℕ, (∀ S : Finset G, Fintype.card G - f ≤ S.card → ∃ A : Finset G, k • A = S) →
        (f : ℝ) ≤ (Fintype.card G : ℝ) ^ ε := by
  set B : ℕ := max 8 ⌈8 / ε⌉₊ with hB
  have hB8 : 8 ≤ B := le_max_left _ _
  have hBR : (8 : ℝ) ≤ B := by exact_mod_cast hB8
  have hBε : 8 / ε ≤ B := le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 8 ⌈8 / ε⌉₊)
  have hexpo : expo B B ≤ 3 / (B : ℝ) := by
    rw [expo]
    have : (0 : ℝ) ≤ 1 / (B : ℝ) ^ 2 := by positivity
    have h : 1 / (B : ℝ) + 1 - (1 - 1 / (B : ℝ)) ^ 2 = 3 / B - 1 / (B : ℝ) ^ 2 := by
      field_simp; ring
    rw [h]; linarith
  have h3B : 3 / (B : ℝ) ≤ 3 / 8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have he1 : expo B B < 1 := by linarith
  have heε : expo B B < ε := by
    have : 3 / (B : ℝ) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      have := (div_le_iff₀ hε).1 hBε
      linarith
    linarith
  refine ⟨B ^ B, fun k hk => ?_⟩
  have hk1 : 1 ≤ k := le_trans (Nat.one_le_pow _ _ (by omega)) hk
  obtain ⟨n₁, hn₁⟩ := threshold_lt.{u} B B k (by omega) (by omega) hk he1
  obtain ⟨x₀, hx₀⟩ := eventually_le_rpow (42 * (k : ℝ) ^ 2) (expo B B) ε (by positivity) heε
  refine ⟨max n₁ ⌈x₀⌉₊, fun G _ _ _ hG f hf => ?_⟩
  have h1 := hn₁ G (le_trans (le_max_left _ _) hG) f hf
  have hxn : x₀ ≤ (Fintype.card G : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hG)
  obtain ⟨_, hle⟩ := hx₀ _ hxn
  have hpos : (0 : ℝ) ≤ (Fintype.card G : ℝ) ^ ε := Real.rpow_nonneg (by positivity) _
  have : (f : ℝ) < (Fintype.card G : ℝ) ^ ε / 2 := lt_of_lt_of_le h1 hle
  linarith


/-- Parameter choice `b = ⌈log k⌉`, `L = ⌊log k / log b⌋` for large `k`: it is admissible and
its exponent `1/L + 1 - λ` is at most `(1 + δ) log log k / log k`. -/
theorem good_parameters (δ : ℝ) (hδ : 0 < δ) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∃ b L : ℕ, 2 ≤ b ∧ 2 ≤ L ∧ b ^ L ≤ k ∧ expo b L < 1 ∧
      expo b L < (1 + δ) * Real.log (Real.log k) / Real.log k := by
  set U₀ : ℝ := 625 + Real.exp 2 + Real.exp (5 / δ) with hU₀
  refine ⟨⌈Real.exp U₀⌉₊, fun k hk => ?_⟩
  have hkR : Real.exp U₀ ≤ k := le_trans (Nat.le_ceil _) (by exact_mod_cast hk)
  have hkpos : (0 : ℝ) < k := lt_of_lt_of_le (Real.exp_pos _) hkR
  set u := Real.log k with hu
  have huU : U₀ ≤ u := by rw [hu, Real.le_log_iff_exp_le hkpos]; exact hkR
  have he2 := Real.exp_pos 2
  have he5 := Real.exp_pos (5 / δ)
  have hu625 : 625 ≤ u := by linarith
  have hupos : 0 < u := by linarith
  set v := Real.log u with hv
  have hv2 : 2 < v := by
    rw [hv, Real.lt_log_iff_exp_lt hupos]; linarith
  have hv5 : 5 / δ < v := by
    rw [hv, Real.lt_log_iff_exp_lt hupos]; linarith
  -- (v + 1)^2 ≤ u
  have hvu : (v + 1) ^ 2 ≤ u := by
    have h1 : v ≤ u ^ (1 / 4 : ℝ) / (1 / 4) := Real.log_le_rpow_div hupos.le (by norm_num)
    have hq : 1 ≤ u ^ (1 / 4 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    have h2 : v + 1 ≤ 5 * u ^ (1 / 4 : ℝ) := by linarith
    have hsq : (u ^ (1 / 4 : ℝ)) ^ 2 = u ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hupos.le]; norm_num
    have hsq2 : (u ^ (1 / 2 : ℝ)) ^ 2 = u := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hupos.le]; norm_num
    have h25 : 25 ≤ u ^ (1 / 2 : ℝ) := by
      have : (625 : ℝ) ^ (1 / 2 : ℝ) ≤ u ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (by norm_num) hu625 (by norm_num)
      have h625 : (625 : ℝ) ^ (1 / 2 : ℝ) = 25 := by
        rw [show (625 : ℝ) = 25 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        norm_num
      linarith
    have hv1 : 0 ≤ v + 1 := by linarith
    calc (v + 1) ^ 2 ≤ (5 * u ^ (1 / 4 : ℝ)) ^ 2 := pow_le_pow_left₀ hv1 h2 2
      _ = 25 * u ^ (1 / 2 : ℝ) := by rw [mul_pow, hsq]; norm_num
      _ ≤ u ^ (1 / 2 : ℝ) * u ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_right h25 (by positivity)
      _ = u := by rw [← sq, hsq2]
  -- b
  set b : ℕ := ⌈u⌉₊ with hb
  have hbu : u ≤ b := Nat.le_ceil _
  have hb5 : 5 ≤ b := by
    have : (5 : ℝ) ≤ b := by linarith
    exact_mod_cast this
  have hbpos : (0 : ℝ) < b := by linarith
  have hbu1 : (b : ℝ) < u + 1 := Nat.ceil_lt_add_one hupos.le
  set a := Real.log b with ha
  have hav : v ≤ a := Real.log_le_log hupos hbu
  have ha1 : a ≤ v + 1 := by
    have h1 : a ≤ Real.log (2 * u) := Real.log_le_log hbpos (by linarith)
    have h2 : Real.log (2 * u) = Real.log 2 + v := Real.log_mul (by norm_num) hupos.ne'
    have h3 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    linarith
  have hapos : 0 < a := by linarith
  -- a ≤ u/3
  have hau : 3 * a ≤ u := by nlinarith
  -- L
  set L : ℕ := ⌊u / a⌋₊ with hL
  have hLle : (L : ℝ) ≤ u / a := Nat.floor_le (by positivity)
  have hLgt : u / a - 1 < L := by
    have := Nat.lt_floor_add_one (u / a); linarith
  have hua3 : 3 ≤ u / a := by rw [le_div_iff₀ hapos]; linarith
  have hL2 : 2 ≤ L := by
    have : (2 : ℝ) < L := by linarith
    exact_mod_cast this.le
  have hLpos : (0 : ℝ) < L := by linarith
  refine ⟨b, L, by omega, hL2, ?_, ?_, ?_⟩
  · -- b ^ L ≤ k
    have hLa : (L : ℝ) * a ≤ u := by rwa [le_div_iff₀ hapos] at hLle
    have : ((b ^ L : ℕ) : ℝ) ≤ k := by
      push_cast
      calc (b : ℝ) ^ L = Real.exp (L * a) := by rw [Real.exp_nat_mul, ha, Real.exp_log hbpos]
        _ ≤ Real.exp u := Real.exp_le_exp.2 hLa
        _ = k := by rw [hu, Real.exp_log hkpos]
    exact_mod_cast this
  · -- expo < 1
    rw [expo]
    have h1 : 1 / (L : ℝ) ≤ 1 / 2 := by
      rw [one_div_le_one_div hLpos (by norm_num)]; exact_mod_cast hL2
    have h2 : 1 / (b : ℝ) ≤ 1 / 5 := by
      rw [one_div_le_one_div hbpos (by norm_num)]; exact_mod_cast hb5
    have h3 : 0 < 1 / (b : ℝ) := by positivity
    nlinarith
  · -- the quantitative exponent bound
    have hexpo : expo b L ≤ 1 / (L : ℝ) + 2 / u := by
      rw [expo]
      have h1 : 2 / (b : ℝ) ≤ 2 / u := div_le_div_of_nonneg_left (by norm_num) hupos hbu
      have : 1 / (L : ℝ) + 1 - (1 - 1 / (b : ℝ)) ^ 2 = 1 / L + 2 / b - 1 / (b : ℝ) ^ 2 := by ring
      have h2 : (0 : ℝ) ≤ 1 / (b : ℝ) ^ 2 := by positivity
      linarith
    have hinvL : 1 / (L : ℝ) < a / (u - a) := by
      have hden : 0 < u / a - 1 := by linarith
      calc 1 / (L : ℝ) < 1 / (u / a - 1) := one_div_lt_one_div_of_lt hden hLgt
        _ = a / (u - a) := by field_simp
    have hua : a / (u - a) ≤ a / u + 2 * a ^ 2 / u ^ 2 := by
      have hum : 0 < u - a := by linarith
      rw [div_add_div _ _ hupos.ne' (by positivity), div_le_div_iff₀ hum (by positivity)]
      have h2a : 0 ≤ u - 2 * a := by linarith
      have : 0 ≤ a ^ 2 * u * (u - 2 * a) := by positivity
      nlinarith
    have hfinal : a / u + 2 * a ^ 2 / u ^ 2 + 2 / u < (1 + δ) * v / u := by
      rw [div_add_div _ _ hupos.ne' (by positivity), div_add_div _ _ (by positivity) hupos.ne',
        div_lt_div_iff₀ (by positivity) hupos]
      have hδv : 5 < δ * v := by rwa [div_lt_iff₀ hδ, mul_comm] at hv5
      have ha2 : a ^ 2 ≤ u := le_trans (pow_le_pow_left₀ hapos.le ha1 2) hvu
      -- clear denominators: (a u + 2 a^2) u + 2 u^3 < (1+δ) v u^3, divide by u^2
      have key : a * u + 2 * a ^ 2 + 2 * u < (1 + δ) * v * u := by nlinarith
      have hu2 : 0 < u ^ 2 := by positivity
      nlinarith [mul_lt_mul_of_pos_right key hu2]
    calc expo b L ≤ 1 / (L : ℝ) + 2 / u := hexpo
      _ < a / (u - a) + 2 / u := by linarith
      _ ≤ a / u + 2 * a ^ 2 / u ^ 2 + 2 / u := by linarith
      _ < (1 + δ) * v / u := hfinal

/-- **Quantitative form**: the upper exponent is at most `(1 + o(1)) log log k / log k`.
For every `δ > 0` there is `k₀` such that for every fixed `k ≥ k₀` and every finite abelian
group `G` of sufficiently large order `n` (depending on `k, δ`), the threshold satisfies
`f_k(G) ≤ n^((1+δ) log log k / log k)`. -/
theorem exponent_quantitative (δ : ℝ) (hδ : 0 < δ) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∃ n₀ : ℕ, ∀ (G : Type u) [AddCommGroup G] [Fintype G]
      [DecidableEq G], n₀ ≤ Fintype.card G →
      ∀ f : ℕ, (∀ S : Finset G, Fintype.card G - f ≤ S.card → ∃ A : Finset G, k • A = S) →
        (f : ℝ) ≤ (Fintype.card G : ℝ) ^ ((1 + δ) * Real.log (Real.log k) / Real.log k) := by
  obtain ⟨k₀, hk₀⟩ := good_parameters δ hδ
  refine ⟨k₀, fun k hk => ?_⟩
  obtain ⟨b, L, hb, hL, hbk, he1, heE⟩ := hk₀ k hk
  have hk1 : 1 ≤ k := le_trans (Nat.one_le_pow _ _ (by omega)) hbk
  obtain ⟨n₁, hn₁⟩ := threshold_lt.{u} b L k hb hL hbk he1
  obtain ⟨x₀, hx₀⟩ := eventually_le_rpow (42 * (k : ℝ) ^ 2) (expo b L) _ (by positivity) heE
  refine ⟨max n₁ ⌈x₀⌉₊, fun G _ _ _ hG f hf => ?_⟩
  have h1 := hn₁ G (le_trans (le_max_left _ _) hG) f hf
  have hxn : x₀ ≤ (Fintype.card G : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hG)
  obtain ⟨_, hle⟩ := hx₀ _ hxn
  have hpos : (0 : ℝ) ≤ (Fintype.card G : ℝ) ^ ((1 + δ) * Real.log (Real.log k) / Real.log k) :=
    Real.rpow_nonneg (by positivity) _
  have : (f : ℝ) < _ / 2 := lt_of_lt_of_le h1 hle
  linarith

end ChaeLeeLargeOrder

#print axioms ChaeLeeLargeOrder.selection_lemma
#print axioms ChaeLeeLargeOrder.main_theorem
#print axioms ChaeLeeLargeOrder.threshold_lt
#print axioms ChaeLeeLargeOrder.exponent_tends_to_zero
#print axioms ChaeLeeLargeOrder.exponent_quantitative
