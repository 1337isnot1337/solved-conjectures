import Conjectures.IndependentPairsMinimal.Defs
import Conjectures.IndependentPairsMinimal.Valuation
import Conjectures.IndependentPairsMinimal.Words
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Dynamics.Ergodic.EmpiricalMeasure
import Mathlib.Dynamics.Minimal
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Group.Defs
import Mathlib.Topology.Instances.ZMod
import Mathlib.Topology.Metrizable.Basic

/-!
# Independent pairs in minimal systems need not form an independent triple

F. García-Ramos and H. Li, *Local entropy theory and applications* (arXiv:2401.10012),
Question 4.38, ask the following for a minimal action with an invariant probability measure. If all
pairs `(x i, x j)` are IT-pairs, is `(x 1, …, x k)` an IT-tuple? They add that the analogous
question for IE-tuples and IN-tuples is open too.

For every `k ≥ 3` this file constructs a minimal subshift on the `k` letters `ZMod k` and `k`
distinct points of it such that any `k - 1` of the points form an IE-tuple, an IT-tuple and an
IN-tuple, but all `k` points together do not form an IN-tuple, and so neither an IT-tuple nor an
IE-tuple (`exists_minimal_subshift`). Every pair of the points, also with equal entries, is then an
IE-pair, an IT-pair and an IN-pair. The three theorems `question_4_38_false_IT`,
`question_4_38_false_IE` and `question_4_38_false_IN` state the negative answers.

The subshift is the orbit closure of the sequence `n ↦ g (theta k n) (w n)`. Here `theta k n` is the
exponent of `2` in `n` modulo `k`, the sequence `w` is centred in the sense of
`Conjectures.IndependentPairsMinimal.Words`, and `g o j` is `j`, except that `g o o = o + 1`. So
`theta` forbids one letter at each place and `w` chooses among the others. The written proof uses
the image of a product of two minimal subshifts instead. Here the shifts of one sequence suffice,
because independence and minimality only involve finitely many coordinates at a time.
-/

namespace IndependentPairsMinimal

open Filter Topology MeasureTheory SymbolicDynamics.FullShift

/-! ### The shift action on a subshift -/

section Shift

private lemma abs_le_iff {x : ℤ} {R : ℕ} : |x| ≤ R ↔ x.natAbs ≤ R := by
  rw [Int.abs_eq_natAbs, Int.ofNat_le]

variable {A : Type*} [TopologicalSpace A]

/-- The shift action of `ℤ` on a subshift: `(n +ᵥ x) m = x (n + m)`. -/
instance shiftAction (X : Subshift A ℤ) : AddAction ℤ X.carrier where
  vadd n x := ⟨shift n x, X.mapsTo n x.2⟩
  zero_vadd x := Subtype.ext (shift_zero x.1)
  add_vadd m n x := Subtype.ext (by
    change shift (m + n) x.1 = shift m (shift n x.1)
    rw [add_comm, shift_add])

lemma vadd_apply (X : Subshift A ℤ) (n : ℤ) (x : X.carrier) (m : ℤ) :
    (n +ᵥ x).1 m = x.1 (n + m) := rfl

instance (X : Subshift A ℤ) : ContinuousConstVAdd ℤ X.carrier where
  continuous_const_vadd n :=
    Continuous.subtype_mk ((continuous_shift n).comp continuous_subtype_val) _

lemma exists_window_subset [DiscreteTopology A] {x : ℤ → A} {U : Set (ℤ → A)} (hU : U ∈ 𝓝 x) :
    ∃ R : ℕ, ∀ y : ℤ → A, (∀ n : ℤ, |n| ≤ R → y n = x n) → y ∈ U := by
  rw [nhds_pi, Filter.mem_pi] at hU
  obtain ⟨I, hI, t, ht, hU⟩ := hU
  refine ⟨hI.toFinset.sup Int.natAbs, fun y hy => hU fun i hi => ?_⟩
  have h : i.natAbs ≤ hI.toFinset.sup Int.natAbs :=
    Finset.le_sup (f := Int.natAbs) (hI.mem_toFinset.2 hi)
  rw [hy i (abs_le_iff.2 h)]
  exact mem_of_mem_nhds (ht i)

lemma exists_window_subset_subtype [DiscreteTopology A] {X : Set (ℤ → A)} {x : X} {U : Set X}
    (hU : U ∈ 𝓝 x) :
    ∃ R : ℕ, ∀ y : X, (∀ n : ℤ, |n| ≤ R → y.1 n = x.1 n) → y ∈ U := by
  rw [nhds_subtype, Filter.mem_comap] at hU
  obtain ⟨V, hV, hVU⟩ := hU
  obtain ⟨R, hR⟩ := exists_window_subset hV
  exact ⟨R, fun y hy => hVU (hR y.1 hy)⟩

/-- The orbit closure of a sequence. -/
def orbitClosure (x : ℤ → A) : Subshift A ℤ where
  carrier := closure (Set.range fun p : ℤ => shift p x)
  isClosed := isClosed_closure
  mapsTo n := by
    refine Set.MapsTo.closure ?_ (continuous_shift n)
    rintro _ ⟨p, rfl⟩
    exact ⟨p + n, shift_add p n x⟩

lemma mem_orbitClosure_iff [DiscreteTopology A] {x y : ℤ → A} :
    y ∈ (orbitClosure x).carrier ↔
      ∀ R : ℕ, ∃ p : ℤ, ∀ n : ℤ, |n| ≤ R → x (p + n) = y n := by
  constructor
  · intro h R
    obtain ⟨_, h1, p, rfl⟩ := mem_closure_iff.1 h _
      (isOpen_cylinder (Finset.Icc (-(R : ℤ)) R) y) (fun _ _ => rfl)
    exact ⟨p, fun n hn => h1 n (Finset.mem_Icc.2 (abs_le.1 hn))⟩
  · intro h
    refine mem_closure_iff_nhds.2 fun U hU => ?_
    obtain ⟨R, hR⟩ := exists_window_subset hU
    obtain ⟨p, hp⟩ := h R
    exact ⟨shift p x, hR _ hp, p, rfl⟩

end Shift

/-! ### Invariant measures -/

/-- The action of `ℤ` on `X` has an invariant Borel probability measure. -/
def HasInvariantProbabilityMeasure (X : Type*) [TopologicalSpace X] [AddAction ℤ X] : Prop :=
  ∃ (_ : MeasurableSpace X) (_ : BorelSpace X) (μ : Measure X),
    IsProbabilityMeasure μ ∧ VAddInvariantMeasure ℤ X μ

/-- Continuous actions of `ℤ` on nonempty compact Hausdorff spaces have invariant Borel probability
measures, by the Krylov–Bogolyubov theorem in Mathlib. -/
theorem hasInvariantProbabilityMeasure (X : Type*) [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [Nonempty X] [AddAction ℤ X] [ContinuousConstVAdd ℤ X] :
    HasInvariantProbabilityMeasure X := by
  let _ : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  obtain ⟨μ, hμ, -, hprob⟩ := exists_measurePreserving_probabilityMeasure
    (continuous_const_vadd (1 : ℤ) : Continuous fun x : X => (1 : ℤ) +ᵥ x)
  refine ⟨_, ‹_›, μ, hprob, ⟨fun c s hs => ?_⟩⟩
  have hmeas : ∀ n : ℤ, Measurable fun x : X => n +ᵥ x := fun n =>
    (continuous_const_vadd n).measurable
  have hinv : ∀ t : Set X, MeasurableSet t → μ ((fun x => (1 : ℤ) +ᵥ x) ⁻¹' t) = μ t :=
    fun t ht => hμ.measure_preimage ht.nullMeasurableSet
  have hcomp : ∀ m n : ℤ, (fun x : X => (m + n) +ᵥ x) ⁻¹' s =
      (fun x => n +ᵥ x) ⁻¹' ((fun x => m +ᵥ x) ⁻¹' s) := by
    intro m n; ext x; simp [add_vadd]
  induction c using Int.induction_on with
  | zero => simp
  | succ n ih => rw [hcomp, hinv _ (hmeas _ hs), ih]
  | pred n ih =>
    rw [← ih, ← hinv _ (hmeas (-(n : ℤ) - 1) hs), ← hcomp, sub_add_cancel]

/-! ### The example -/

section Example

variable {k : ℕ}

/-- The letter `j` if it is not the forbidden letter `o`, and `o + 1` otherwise. -/
def avoid (o j : ZMod k) : ZMod k := if j = o then o + 1 else j

lemma avoid_of_ne {o j : ZMod k} (h : j ≠ o) : avoid o j = j := ite_eq_right h

lemma add_one_ne (hk : 3 ≤ k) (o : ZMod k) : o + 1 ≠ o := by
  have : Fact (1 < k) := ⟨by omega⟩
  simp

lemma avoid_ne (hk : 3 ≤ k) (o j : ZMod k) : avoid o j ≠ o := by
  unfold avoid
  split_ifs with h
  · exact add_one_ne hk o
  · exact h

variable [NeZero k]

/-- A centred sequence with the letter `i` at the origin. -/
noncomputable def word (i : ZMod k) : ℤ → ZMod k := (exists_centred_zero i).choose

lemma word_centred (i : ZMod k) : Centred (word i) := (exists_centred_zero i).choose_spec.1

lemma word_zero (i : ZMod k) : word i 0 = i := (exists_centred_zero i).choose_spec.2

variable (k) in
/-- The sequence whose orbit closure is the example. -/
noncomputable def base (n : ℤ) : ZMod k := avoid (theta k n) (word 0 n)

variable (k) in
/-- The example: a minimal subshift on `k` letters. -/
noncomputable def exampleSubshift : Subshift (ZMod k) ℤ := orbitClosure (base k)

/-- The points of the example, as sequences: `i` at the origin and `avoid (theta k n) (word i n)`
at all other places `n`. -/
noncomputable def pointSeq (i : ZMod k) (n : ℤ) : ZMod k :=
  if n = 0 then i else avoid (theta k n) (word i n)

/-- An exponent in the residue class of `o` modulo `k` that is at least `R`. -/
def expo (k R : ℕ) (o : ZMod k) : ℕ := o.val + k * R

lemma expo_cast (R : ℕ) (o : ZMod k) : ((expo k R o : ℕ) : ZMod k) = o := by
  simp [expo]

lemma le_two_pow_expo (R : ℕ) (o : ZMod k) : R < 2 ^ expo k R o := by
  refine Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by norm_num) ?_)
  rw [expo]
  exact (Nat.le_mul_of_pos_left R (Nat.pos_of_ne_zero (NeZero.ne k))).trans (Nat.le_add_left _ _)

/-- If `p` is `2 ^ M` modulo `2 ^ (M + 1)` with `M ≡ o` modulo `k`, and `word 0` looks near `p` like
`word i` near the origin, where `i ≠ o`, then `base k` looks near `p` like `pointSeq i`. -/
lemma base_near {R : ℕ} {o i : ZMod k} (hio : i ≠ o) {p : ℤ}
    (hp : p ≡ 2 ^ expo k R o [ZMOD 2 ^ (expo k R o + 1)])
    (hw : ∀ n : ℤ, |n| ≤ R → word (0 : ZMod k) (p + n) = word i n) :
    ∀ n : ℤ, |n| ≤ R → base k (p + n) = pointSeq i n := by
  intro n hn
  obtain ⟨h1, h2⟩ := theta_near (k := k) hp
  rw [base, hw n hn, pointSeq]
  split_ifs with h
  · subst h
    rw [add_zero, h1, expo_cast, word_zero, avoid_of_ne hio]
  · have h3 : (R : ℤ) < 2 ^ expo k R o := by exact_mod_cast le_two_pow_expo R o
    rw [h2 n h (by omega)]

lemma pointSeq_mem (hk : 3 ≤ k) (i : ZMod k) : pointSeq i ∈ (exampleSubshift k).carrier := by
  refine mem_orbitClosure_iff.2 fun R => ?_
  obtain ⟨L, hL⟩ := centred_recurrent (word_centred i) R (expo k R (i + 1) + 1)
    (2 ^ expo k R (i + 1))
  obtain ⟨p, -, -, hp, h⟩ := hL _ (word_centred 0) 0
  exact ⟨p, base_near (add_one_ne hk i).symm hp fun n hn => h n (inWindow_of_abs hn)⟩

/-- The points of the example. -/
noncomputable def point (hk : 3 ≤ k) (i : ZMod k) : (exampleSubshift k).carrier :=
  ⟨pointSeq i, pointSeq_mem hk i⟩

lemma point_zero (hk : 3 ≤ k) (i : ZMod k) : (point hk i).1 0 = i := by simp [point, pointSeq]

lemma point_injective (hk : 3 ≤ k) : Function.Injective (point (k := k) hk) := fun i j h => by
  rw [← point_zero hk i, ← point_zero hk j, h]

/-- Every window of `base k` around the origin occurs in `base k` with bounded gaps. -/
lemma base_recurrent (S : ℕ) : ∃ L : ℤ, ∀ y : ℤ, ∃ p, y ≤ p ∧ p ≤ y + L ∧
    ∀ n : ℤ, |n| ≤ S → base k (p + n) = base k n := by
  obtain ⟨L, hL⟩ := centred_recurrent (word_centred (0 : ZMod k)) S (expo k S (0 : ZMod k) + 1)
    (2 ^ expo k S (0 : ZMod k))
  refine ⟨L, fun y => ?_⟩
  obtain ⟨p, h1, h2, hp, h⟩ := hL _ (word_centred 0) y
  refine ⟨p, h1, h2, fun n hn => ?_⟩
  obtain ⟨h3, h4⟩ := theta_near (k := k) hp
  rw [base, base, h n (inWindow_of_abs hn)]
  congr 1
  by_cases h0 : n = 0
  · subst h0
    rw [add_zero, h3, expo_cast]
    simp [theta]
  · have h5 : (S : ℤ) < 2 ^ expo k S (0 : ZMod k) := by exact_mod_cast le_two_pow_expo S _
    exact h4 n h0 (by omega)

variable (k) in
/-- The example is minimal. -/
theorem exampleSubshift_isMinimal : AddAction.IsMinimal ℤ (exampleSubshift k).carrier where
  dense_orbit y := by
    intro z
    refine mem_closure_iff_nhds.2 fun U hU => ?_
    obtain ⟨R, hR⟩ := exists_window_subset_subtype hU
    obtain ⟨c, hc⟩ := mem_orbitClosure_iff.1 z.2 R
    obtain ⟨L, hL⟩ := base_recurrent (k := k) (R + c.natAbs)
    obtain ⟨q, hq⟩ := mem_orbitClosure_iff.1 y.2 (L.natAbs + (R + c.natAbs))
    obtain ⟨p, hp1, hp2, hp⟩ := hL q
    refine ⟨(p - q + c) +ᵥ y, hR _ fun n hn => ?_, AddAction.mem_orbit _ _⟩
    rw [abs_le_iff] at hn
    rw [vadd_apply, ← hc n (abs_le_iff.2 hn), ← hp (c + n) (abs_le_iff.2 (by omega)),
      ← hq _ (abs_le_iff.2 (by omega))]
    congr 1
    ring

instance : CompactSpace (exampleSubshift k).carrier :=
  isCompact_iff_compactSpace.1 (exampleSubshift k).isClosed.isCompact

/-- The common part of the statements on IE-tuples and IT-tuples: any set of free places in one
residue class modulo a power of two is an independence set. -/
lemma isIndependenceSet_places (hk : 3 ≤ k) (o : ZMod k) (R : ℕ)
    {U : {i : ZMod k // i ≠ o} → Set (exampleSubshift k).carrier}
    (hU : ∀ i, ∀ y : (exampleSubshift k).carrier,
      (∀ n : ℤ, |n| ≤ R → y.1 n = (point hk i.1).1 n) → y ∈ U i)
    {J : Set ℤ} {c : ℤ} (hJ : ∀ d ∈ J, (∃ m, d ∈ places k R m) ∧
      d % 2 ^ (expo k R o + 1) = c) : IsIndependenceSet U J := by
  classical
  intro I _ hIJ φ
  obtain ⟨w, hw, hwd⟩ := exists_centred_of_free (k := k) R
    (fun d => if h : d ∈ I then word (φ ⟨d, h⟩).1 else word 0) (fun d => by
      split_ifs <;> exact word_centred _)
  obtain ⟨L, hL⟩ := centred_recurrent hw (I.sup Int.natAbs + R) (expo k R o + 1)
    (2 ^ expo k R o - c)
  obtain ⟨p, -, -, hp, h⟩ := hL _ (word_centred 0) 0
  refine ⟨⟨shift p (base k), subset_closure ⟨p, rfl⟩⟩, fun s => hU _ _ fun n hn => ?_⟩
  obtain ⟨⟨m, hm⟩, hsc⟩ := hJ s (hIJ s.2)
  have hs : (s : ℤ).natAbs ≤ I.sup Int.natAbs := Finset.le_sup (f := Int.natAbs) s.2
  have hps : p + s ≡ 2 ^ expo k R o [ZMOD 2 ^ (expo k R o + 1)] := by
    have h1 : (s : ℤ) ≡ c [ZMOD 2 ^ (expo k R o + 1)] := by
      rw [← hsc]; exact (Int.mod_modEq _ _).symm
    simpa using hp.add h1
  have h2 := base_near (φ s).2 hps (fun n hn => by
    have hsn : |(s : ℤ) + n| ≤ ((I.sup Int.natAbs + R : ℕ) : ℤ) := by
      rw [abs_le_iff] at hn ⊢; omega
    rw [add_assoc, h _ (inWindow_of_abs hsn), hwd m s hm n (inWindow_of_abs hn),
      dite_eq_left s.2]) n hn
  change base k (p + (s + n)) = _
  rw [← add_assoc, h2]
  rfl

private lemma exists_common_window (hk : 3 ≤ k) (o : ZMod k)
    {U : {i : ZMod k // i ≠ o} → Set (exampleSubshift k).carrier}
    (hU : ∀ i, U i ∈ 𝓝 (point hk i.1)) :
    ∃ R : ℕ, ∀ i, ∀ y : (exampleSubshift k).carrier,
      (∀ n : ℤ, |n| ≤ R → y.1 n = (point hk i.1).1 n) → y ∈ U i := by
  choose r hr using fun i => exists_window_subset_subtype (hU i)
  refine ⟨Finset.univ.sup r, fun i y hy => hr i y fun n hn => hy n ?_⟩
  have : r i ≤ Finset.univ.sup r := Finset.le_sup (Finset.mem_univ i)
  omega

/-- Part 1 of the theorem for IT-tuples. -/
theorem isITTuple_point (hk : 3 ≤ k) (o : ZMod k) :
    IsITTuple ℤ fun i : {i : ZMod k // i ≠ o} => point hk i.1 := by
  intro U hU
  obtain ⟨R, hR⟩ := exists_common_window hk o hU
  set P : ℤ := 2 ^ (expo k R o + 1) with hP
  have hP0 : 0 < P := by positivity
  let D : Set ℤ := {d | ∃ m, d ∈ places k R m}
  have hD : D.Infinite := by
    intro hfin
    obtain ⟨m, hm⟩ := exists_nat_gt ((hfin.toFinset.card : ℝ) * (2 * len k R))
    have h1 := card_places_ge k R m
    have h2 : (places k R m).card ≤ hfin.toFinset.card :=
      Finset.card_le_card fun d hd => hfin.mem_toFinset.2 ⟨m, hd⟩
    have h3 : (0 : ℝ) < len k R := by exact_mod_cast len_pos k R
    rw [div_le_iff₀ (by positivity)] at h1
    have h4 : (m : ℝ) ≤ len k (R + m) := by
      have := aa_add_lt_len k (R + m)
      exact_mod_cast (by omega)
    have h5 : ((places k R m).card : ℝ) * (2 * len k R) ≤
        hfin.toFinset.card * (2 * len k R) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h2) (by positivity)
    linarith
  obtain ⟨c, hc⟩ : ∃ c, {d ∈ D | d % P = c}.Infinite := by
    by_contra hcon
    push Not at hcon
    refine hD (((Set.finite_Ico 0 P).biUnion fun c _ => hcon c).subset fun d hd => ?_)
    exact Set.mem_biUnion ⟨Int.emod_nonneg d hP0.ne', Int.emod_lt_of_pos d hP0⟩ ⟨hd, rfl⟩
  exact ⟨_, hc, isIndependenceSet_places hk o R hR (c := c) fun d hd => hd⟩

/-- Part 1 of the theorem for IE-tuples. -/
theorem isIETuple_point (hk : 3 ≤ k) (o : ZMod k) :
    IsIETuple ℤ fun i : {i : ZMod k // i ≠ o} => point hk i.1 := by
  intro U hU
  obtain ⟨R, hR⟩ := exists_common_window hk o hU
  set P : ℕ := 2 ^ (expo k R o + 1) with hP
  have hP0 : 0 < P := by positivity
  have hl : (0 : ℝ) < len k R := by exact_mod_cast len_pos k R
  have hP0' : (0 : ℝ) < P := by exact_mod_cast hP0
  refine hasPositiveIndependenceDensity_of_intervals (d := 1 / (2 * len k R * P)) (by positivity)
    fun K₀ => ⟨len k (R + K₀), ?_, (aa k R - aa k (R + K₀) : ℤ), ?_⟩
  · have := aa_add_lt_len k (R + K₀)
    omega
  obtain ⟨c, -, hc⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (s := places k R K₀) (t := Finset.Ico (0 : ℤ) P) (f := fun d => d % P)
    (b := (len k (R + K₀) : ℝ) / (2 * len k R) / P)
    (fun d _ => Finset.mem_Ico.2 ⟨Int.emod_nonneg d (by positivity),
      Int.emod_lt_of_pos d (by positivity)⟩)
    ⟨0, by simpa using hP0⟩ (by
      rw [Int.card_Ico, sub_zero, Int.toNat_natCast, nsmul_eq_mul, mul_div_cancel₀ _ hP0'.ne']
      exact card_places_ge k R K₀)
  refine ⟨(places k R K₀).filter fun d => d % P = c, fun d hd => ?_, ?_, ?_⟩
  · exact Finset.mem_Ico.2 (places_bounds (Finset.mem_filter.1 hd).1)
  · refine isIndependenceSet_places hk o R hR (c := c) fun d hd => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hd)
    exact ⟨⟨K₀, h1⟩, by simpa [hP] using h2⟩
  · refine le_trans (le_of_eq ?_) hc
    field_simp

/-- The bound in part 2 of the theorem: an independence set with `m ≥ 1` elements for the cylinders
`{x | x 0 = i}` satisfies `k ^ m ≤ k * m ^ 2 * (k - 1) ^ m`. -/
theorem card_independenceSet_le (hk : 3 ≤ k) {J : Finset ℤ} (hJ : J.Nonempty)
    (h : IsIndependenceSet (fun i : ZMod k => {x : (exampleSubshift k).carrier | x.1 0 = i})
      (J : Set ℤ)) : k ^ J.card ≤ k * J.card ^ 2 * (k - 1) ^ J.card := by
  refine card_le_of_all_patterns hJ fun φ => ?_
  obtain ⟨x, hx⟩ := h J hJ subset_rfl φ
  obtain ⟨p, hp⟩ := mem_orbitClosure_iff.1 x.2 (J.sup Int.natAbs)
  refine ⟨p, fun s => ?_⟩
  have hs : (s : ℤ).natAbs ≤ J.sup Int.natAbs := Finset.le_sup (f := Int.natAbs) s.2
  have h1 : x.1 ((s : ℤ) + 0) = φ s := hx s
  rw [← h1, add_zero, ← hp s (abs_le_iff.2 hs)]
  exact avoid_ne hk _ _

/-- For three letters, no independence set for the three cylinders has more than `16` elements. -/
theorem card_independenceSet_le_sixteen {J : Finset ℤ}
    (h : IsIndependenceSet (fun i : ZMod 3 => {x : (exampleSubshift 3).carrier | x.1 0 = i})
      (J : Set ℤ)) : J.card ≤ 16 := by
  by_contra hcon
  have h1 := card_independenceSet_le le_rfl (Finset.card_pos.1 (by omega)) h
  have h2 : ∀ m : ℕ, 17 ≤ m → 3 * m ^ 2 * 2 ^ m < 3 ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      have h3 : 2 * (m + 1) ^ 2 ≤ 3 * m ^ 2 := by nlinarith
      have h4 := Nat.mul_le_mul_right (2 ^ m) h3
      rw [pow_succ 2, pow_succ 3]
      nlinarith
  have h3 := h2 J.card (by omega)
  norm_num at h1
  omega

/-- Part 2 of the theorem. -/
theorem not_isINTuple_point (hk : 3 ≤ k) : ¬ IsINTuple ℤ (point (k := k) hk) := by
  intro h
  have hU : ∀ i : ZMod k, {x : (exampleSubshift k).carrier | x.1 0 = i} ∈ 𝓝 (point hk i) := by
    intro i
    have hc : Continuous fun x : (exampleSubshift k).carrier => x.1 0 :=
      (continuous_apply 0).comp continuous_subtype_val
    exact (isOpen_discrete {i}).preimage hc |>.mem_nhds (point_zero hk i)
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (3 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hr : (1 : ℝ) < k / (k - 1) := by rw [lt_div_iff₀ hk1]; linarith
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt 2 hr
  have hk0 : (0 : ℝ) < k := by linarith
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds (inv_pos.2 hk0)))
  obtain ⟨J, hJ, hind⟩ := h _ hU (m₀ + 1)
  have h1 := card_independenceSet_le hk (Finset.card_pos.1 (by omega)) hind
  have h2 := hm₀ J.card (by omega)
  have h3 : (k : ℝ) ^ J.card ≤ k * (J.card : ℝ) ^ 2 * ((k : ℝ) - 1) ^ J.card := by
    have h4 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [← h4]
    exact_mod_cast h1
  rw [div_pow, div_div_eq_mul_div, div_lt_iff₀ (by positivity), inv_mul_eq_div,
    lt_div_iff₀ hk0] at h2
  nlinarith

end Example

/-! ### The theorem -/

/-- **Theorem.** For every `k ≥ 3` there are a minimal subshift `X` on `k` letters, which carries an
invariant probability measure, and distinct points `x i ∈ X` for `i ∈ ZMod k`, with the letter `i`
at the origin of `x i`, such that

* for every `o` the tuple `(x i)_{i ≠ o}` is an IE-tuple, an IT-tuple and an IN-tuple,
* every pair `(x i, x j)`, also with `i = j`, is an IE-pair, an IT-pair and an IN-pair,
* `(x i)_i` is neither an IN-tuple nor an IT-tuple nor an IE-tuple. -/
theorem exists_minimal_subshift (k : ℕ) (hk : 3 ≤ k) :
    ∃ (X : Subshift (ZMod k) ℤ) (x : ZMod k → X.carrier),
      AddAction.IsMinimal ℤ X.carrier ∧
      HasInvariantProbabilityMeasure X.carrier ∧
      (∀ i, (x i).1 0 = i) ∧
      Function.Injective x ∧
      (∀ o : ZMod k,
        IsIETuple ℤ (fun i : {i : ZMod k // i ≠ o} => x i.1) ∧
        IsITTuple ℤ (fun i : {i : ZMod k // i ≠ o} => x i.1) ∧
        IsINTuple ℤ (fun i : {i : ZMod k // i ≠ o} => x i.1)) ∧
      (∀ i j : ZMod k,
        IsIETuple ℤ ![x i, x j] ∧ IsITTuple ℤ ![x i, x j] ∧ IsINTuple ℤ ![x i, x j]) ∧
      ¬ IsINTuple ℤ x ∧ ¬ IsITTuple ℤ x ∧ ¬ IsIETuple ℤ x := by
  classical
  have : NeZero k := ⟨by omega⟩
  have hIE := isIETuple_point (k := k) hk
  have hIT := isITTuple_point (k := k) hk
  have hIN := not_isINTuple_point (k := k) hk
  have : Nonempty (exampleSubshift k).carrier := ⟨point hk 0⟩
  refine ⟨exampleSubshift k, point hk, exampleSubshift_isMinimal k,
    hasInvariantProbabilityMeasure _, point_zero hk, point_injective hk,
    fun o => ⟨hIE o, hIT o, (hIT o).isINTuple⟩, fun i j => ?_, hIN,
    fun h => hIN h.isINTuple, fun h => hIN h.isINTuple⟩
  -- a letter different from `i` and `j`
  obtain ⟨o, ho⟩ : ∃ o : ZMod k, o ∉ ({i, j} : Finset (ZMod k)) := by
    by_contra hcon
    push Not at hcon
    have h1 := Finset.card_le_card (fun o _ => hcon o : Finset.univ ⊆ ({i, j} : Finset (ZMod k)))
    have h2 := Finset.card_le_two (a := i) (b := j)
    rw [Finset.card_univ, ZMod.card] at h1
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ho
  let e : Fin 2 → {i : ZMod k // i ≠ o} := ![⟨i, Ne.symm ho.1⟩, ⟨j, Ne.symm ho.2⟩]
  have he : (fun a => point hk (e a).1) = ![point hk i, point hk j] := by
    funext a
    fin_cases a <;> rfl
  rw [← he]
  exact ⟨(hIE o).comp e, (hIT o).comp e, ((hIT o).comp e).isINTuple⟩

/-- The three points of the example for `k = 3`, indexed by `Fin 3`. -/
private lemma exists_three_points :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X)
      (_ : TopologicalSpace.MetrizableSpace X) (_ : AddAction ℤ X) (_ : ContinuousConstVAdd ℤ X)
      (_ : AddAction.IsMinimal ℤ X) (x : Fin 3 → X),
      HasInvariantProbabilityMeasure X ∧
      (∀ i j, IsIETuple ℤ ![x i, x j] ∧ IsITTuple ℤ ![x i, x j] ∧ IsINTuple ℤ ![x i, x j]) ∧
      ¬ IsINTuple ℤ x ∧ ¬ IsITTuple ℤ x ∧ ¬ IsIETuple ℤ x := by
  obtain ⟨X, x, hmin, hmeas, -, -, -, h1, h2⟩ := exists_minimal_subshift 3 le_rfl
  exact ⟨X.carrier, inferInstance, isCompact_iff_compactSpace.1 X.isClosed.isCompact,
    inferInstance, inferInstance, inferInstance, hmin, x, hmeas, h1, h2⟩

/-- **Question 4.38 of García-Ramos and Li has a negative answer**, already for actions of the group
`ℤ`: in a minimal system with an invariant probability measure, `(x 1, …, x k)` need not be an
IT-tuple when all pairs `(x i, x j)` are IT-pairs. -/
theorem question_4_38_false_IT :
    ¬ ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
        [AddAction ℤ X] [ContinuousConstVAdd ℤ X] [AddAction.IsMinimal ℤ X],
        HasInvariantProbabilityMeasure X → ∀ k : ℕ, 2 ≤ k → ∀ x : Fin k → X,
          (∀ i j, IsITTuple ℤ ![x i, x j]) → IsITTuple ℤ x := by
  intro h
  obtain ⟨X, _, _, _, _, _, _, x, hm, h1, -, h2, -⟩ := exists_three_points
  exact h2 (h X hm 3 (by norm_num) x fun i j => (h1 i j).2.1)

/-- The analogue of Question 4.38 for IE-tuples has a negative answer. -/
theorem question_4_38_false_IE :
    ¬ ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
        [AddAction ℤ X] [ContinuousConstVAdd ℤ X] [AddAction.IsMinimal ℤ X],
        HasInvariantProbabilityMeasure X → ∀ k : ℕ, 2 ≤ k → ∀ x : Fin k → X,
          (∀ i j, IsIETuple ℤ ![x i, x j]) → IsIETuple ℤ x := by
  intro h
  obtain ⟨X, _, _, _, _, _, _, x, hm, h1, -, -, h2⟩ := exists_three_points
  exact h2 (h X hm 3 (by norm_num) x fun i j => (h1 i j).1)

/-- The analogue of Question 4.38 for IN-tuples has a negative answer. -/
theorem question_4_38_false_IN :
    ¬ ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
        [AddAction ℤ X] [ContinuousConstVAdd ℤ X] [AddAction.IsMinimal ℤ X],
        HasInvariantProbabilityMeasure X → ∀ k : ℕ, 2 ≤ k → ∀ x : Fin k → X,
          (∀ i j, IsINTuple ℤ ![x i, x j]) → IsINTuple ℤ x := by
  intro h
  obtain ⟨X, _, _, _, _, _, _, x, hm, h1, h2, -, -⟩ := exists_three_points
  exact h2 (h X hm 3 (by norm_num) x fun i j => (h1 i j).2.2)

/-- Part 3 of Lemma 2 of the written proof as a count: along `m` integers, the translates of
`theta` take at most `k * m ^ 2` values. -/
theorem ncard_theta_restrictions_le {k : ℕ} [NeZero k] {I : Finset ℤ} (hI : I.Nonempty) :
    (Set.range fun (q : ℤ) (s : I) => theta k (q + s)).ncard ≤ k * I.card ^ 2 := by
  classical
  let f : I × I × ZMod k → I → ZMod k := fun p s => pattern k p.1 p.2.1 p.2.2 s
  have hsub : (Set.range fun (q : ℤ) (s : I) => theta k (q + s)) ⊆
      ((Finset.univ.image f : Finset (I → ZMod k)) : Set (I → ZMod k)) := by
    rintro _ ⟨q, rfl⟩
    obtain ⟨n₁, h₁, n₂, h₂, r, hr⟩ := theta_pattern k hI q
    refine Finset.mem_coe.2 (Finset.mem_image.2
      ⟨(⟨n₁, h₁⟩, ⟨n₂, h₂⟩, r), Finset.mem_univ _, ?_⟩)
    funext s
    exact (hr s s.2).symm
  have h1 := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at h1
  refine h1.trans (Finset.card_image_le.trans (le_of_eq ?_))
  simp only [Finset.card_univ, Fintype.card_prod, ZMod.card, Fintype.card_coe]
  ring

end IndependentPairsMinimal
