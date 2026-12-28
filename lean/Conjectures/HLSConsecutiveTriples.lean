/-
Finite sums together with sliding integer coefficients, and the Deuber–Hindman matrix.

This formalizes the written results of `results/hindman-leader-strauss-consecutive-triples`,
on Hindman, Leader and Strauss, "Extensions of infinite partition regular systems",
Electron. J. Combin. 22(2) (2015), P2.29:

* `sliding_central`, `sliding_colouring`: for integer rows whose first and last nonzero entries
  are one, finitely many starting at each index, all finite sums and all row sums of a strictly
  increasing sequence lie in a prescribed central set (have one colour);
* `question_3_5`: the case of the rows `y i + 2 y (i+1) + y (i+2)` (Question 3.5);
* `ipr_central`: a finite image partition regular rational matrix has an image in every central
  set (a published theorem, proved here);
* `question_5_10`: the answer to Question 5.10 is negative;
* `conjecture_5_2`: Conjecture 5.2 is false, the Deuber–Hindman matrix is not image maximal.

Positive integers are `ℕ+`.  Indices of sequences, rows and blocks start at `0`.
-/
import Mathlib.Combinatorics.Hindman
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

namespace HLSConsecutiveTriples

open Filter Finset

attribute [local instance] Ultrafilter.add Ultrafilter.addSemigroup

/-! ### Ultrafilters on semigroups -/

section Semigroup

variable {M N : Type*} [AddSemigroup M] [AddSemigroup N]

lemma ev_add (p q : Ultrafilter M) (P : M → Prop) :
    (∀ᶠ m in ↑(p + q), P m) ↔ ∀ᶠ a in (p : Filter M), ∀ᶠ b in (q : Filter M), P (a + b) :=
  Iff.rfl

lemma map_add' (f : M →ₙ+ N) (p q : Ultrafilter M) :
    (p + q).map f = p.map f + q.map f := by
  refine Ultrafilter.coe_inj.mp <| Filter.ext' fun P => ?_
  simp only [Ultrafilter.coe_map, eventually_map, ev_add, map_add]

lemma continuous_map' {α β : Type*} (f : α → β) :
    Continuous (Ultrafilter.map f) :=
  ultrafilterBasis_is_basis.continuous_iff.2 <| Set.forall_mem_range.mpr fun s ↦
    ultrafilter_isOpen_basic (f ⁻¹' s)

/-- `p` is an idempotent ultrafilter lying in a minimal left ideal: every left ideal
`βM + (w + p)` inside `βM + p` contains `p`. -/
def IsMinimalIdempotent (p : Ultrafilter M) : Prop :=
  p + p = p ∧ ∀ w : Ultrafilter M, ∃ u : Ultrafilter M, u + (w + p) = p

/-- Every left ideal `βM + t` contains a minimal idempotent. -/
lemma exists_minimalIdempotent (t : Ultrafilter M) :
    ∃ p : Ultrafilter M, IsMinimalIdempotent p ∧ ∃ a, a + t = p := by
  set S : Set (Set (Ultrafilter M)) :=
    { L | IsClosed L ∧ L.Nonempty ∧ L ⊆ Set.range (· + t) ∧ ∀ w, ∀ x ∈ L, w + x ∈ L } with hS
  have hrange : ∀ r : Ultrafilter M, IsClosed (Set.range (· + r)) := fun r =>
    (isCompact_range (Ultrafilter.continuous_add_left r)).isClosed
  have h0 : Set.range (· + t) ∈ S := by
    refine ⟨hrange t, ⟨t + t, t, rfl⟩, subset_rfl, ?_⟩
    rintro w x ⟨y, rfl⟩
    exact ⟨w + y, add_assoc _ _ _⟩
  obtain ⟨L, -, hL⟩ : ∃ L ⊆ Set.range (· + t), Minimal (· ∈ S) L := by
    refine zorn_superset_nonempty S (fun c hcS hc hcne => ?_) _ h0
    have : Nonempty c := hcne.to_subtype
    refine ⟨⋂₀ c, ⟨isClosed_sInter fun s hs => (hcS hs).1, ?_, ?_, ?_⟩,
      fun s hs => Set.sInter_subset_of_mem hs⟩
    · rw [Set.sInter_eq_iInter]
      exact IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _
        (DirectedOn.directed_val (IsChain.directedOn hc.symm))
        (fun i => (hcS i.2).2.1) (fun i => (hcS i.2).1.isCompact) (fun i => (hcS i.2).1)
    · obtain ⟨s, hs⟩ := hcne
      exact (Set.sInter_subset_of_mem hs).trans (hcS hs).2.2.1
    · intro w x hx s hs
      exact (hcS hs).2.2.2 w x (hx s hs)
  obtain ⟨hLc, hLne, hLt, hLi⟩ := hL.prop
  obtain ⟨p, hp, hpp⟩ := exists_idempotent_in_compact_add_subsemigroup
    Ultrafilter.continuous_add_left L hLne hLc.isCompact (fun x _ y hy => hLi x y hy)
  refine ⟨p, ⟨hpp, fun w => ?_⟩, hLt hp⟩
  have hsub : Set.range (· + (w + p)) ⊆ L := by
    rintro _ ⟨u, rfl⟩
    exact hLi u _ (hLi w p hp)
  have hmem : Set.range (· + (w + p)) ∈ S := by
    refine ⟨hrange _, ⟨(w + p) + (w + p), w + p, rfl⟩, hsub.trans hLt, ?_⟩
    rintro v x ⟨y, rfl⟩
    exact ⟨v + y, add_assoc _ _ _⟩
  exact hL.le_of_le hmem hsub hp

/-- A compact two-sided construction: an idempotent in both `βM + t` and `t + βM`. -/
lemma exists_idempotent_two_sided (t : Ultrafilter M) :
    ∃ p : Ultrafilter M, p + p = p ∧ (∃ a, p = a + t) ∧ ∃ c, p = t + c := by
  obtain ⟨u, hu, a, ha⟩ := exists_minimalIdempotent t
  obtain ⟨r0, hr0⟩ := hu.2 (u + t)
  set r := r0 + u with hr
  set z := t + u with hz
  have hrz : r + z = u := by
    rw [hr, hz]
    simpa only [add_assoc] using hr0
  have hzu : z + u = z := by rw [hz, add_assoc, hu.1]
  refine ⟨z + r, ?_, ⟨z + r0 + a, ?_⟩, ⟨u + r, ?_⟩⟩
  · rw [add_assoc, ← add_assoc r, hrz, ← add_assoc, hzu]
  · rw [hr, ← ha]
    simp only [add_assoc]
  · rw [hz, add_assoc]

end Semigroup

lemma pure_zero_add {M : Type*} [AddMonoid M] (p : Ultrafilter M) :
    (pure 0 : Ultrafilter M) + p = p := by
  refine Ultrafilter.coe_inj.mp <| Filter.ext' fun P => ?_
  rw [ev_add]
  simp

lemma add_pure_zero {M : Type*} [AddMonoid M] (p : Ultrafilter M) :
    p + (pure 0 : Ultrafilter M) = p := by
  refine Ultrafilter.coe_inj.mp <| Filter.ext' fun P => ?_
  rw [ev_add]
  simp

lemma map_zero' {M N : Type*} [Zero N] (p : Ultrafilter M) :
    p.map (fun _ => (0 : N)) = pure 0 := by
  refine Ultrafilter.coe_inj.mp <| Filter.ext' fun P => ?_
  simp

/-! ### Minimal idempotents on the positive integers -/

/-- A central set of positive integers: a member of a minimal idempotent of `βℕ+`. -/
def IsCentral (C : Set ℕ+) : Prop :=
  ∃ p : Ultrafilter ℕ+, IsMinimalIdempotent p ∧ C ∈ p

/-- The form of minimal idempotence used below, inside `βℤ`: `e` is an idempotent
concentrated near `+∞`, and `e ∈ βℤ + (w + e)` for all `w`. -/
structure IsGood (e : Ultrafilter ℤ) : Prop where
  idem : e + e = e
  large : ∀ n : ℤ, ∀ᶠ x in (e : Filter ℤ), n < x
  min : ∀ w : Ultrafilter ℤ, ∃ u : Ultrafilter ℤ, u + (w + e) = e

/-- The inclusion `ℕ+ → ℤ`. -/
def castHom : ℕ+ →ₙ+ ℤ where
  toFun n := (n : ℕ)
  map_add' a b := by simp

lemma isGood_map {p : Ultrafilter ℕ+} (hp : IsMinimalIdempotent p) :
    IsGood (p.map castHom) := by
  have hidem : p.map castHom + p.map castHom = p.map castHom := by
    rw [← map_add', hp.1]
  have hlarge0 : ∀ n : ℕ, ∀ᶠ x : ℕ+ in (p : Filter ℕ+), n < (x : ℕ) := by
    intro n
    by_contra h
    rw [← Ultrafilter.eventually_not] at h
    have hfin : {x : ℕ+ | (x : ℕ) ≤ n}.Finite :=
      (Set.finite_Iic n).preimage PNat.coe_injective.injOn
    have hmem : {x : ℕ+ | (x : ℕ) ≤ n} ∈ p := by
      filter_upwards [h] with x hx using Nat.le_of_not_lt hx
    obtain ⟨m, -, hm⟩ := Ultrafilter.eq_pure_of_finite_mem hfin hmem
    have hpp := hp.1
    rw [hm] at hpp
    have : ∀ᶠ x in ((pure m + pure m : Ultrafilter ℕ+) : Filter ℕ+), x = m + m := by
      rw [ev_add]
      simp
    rw [hpp] at this
    have h2 : m = m + m := by simpa using this
    have := congrArg PNat.val h2
    simp at this
  have hlarge : ∀ n : ℤ, ∀ᶠ x in (p.map castHom : Filter ℤ), n < x := by
    intro n
    rw [Ultrafilter.coe_map, eventually_map]
    filter_upwards [hlarge0 n.toNat] with x hx
    show n < ((x : ℕ) : ℤ)
    lia
  refine ⟨hidem, hlarge, fun w => ?_⟩
  have hsupp : Set.range castHom ∈ w + p.map castHom := by
    show ∀ᶠ x in ((w + p.map castHom : Ultrafilter ℤ) : Filter ℤ), x ∈ Set.range castHom
    rw [ev_add]
    refine Eventually.of_forall fun a => ?_
    filter_upwards [hlarge (-a)] with b hb
    have h0 : 0 < (a + b).toNat := by lia
    refine ⟨⟨(a + b).toNat, h0⟩, ?_⟩
    show (((a + b).toNat : ℕ) : ℤ) = a + b
    lia
  have hinj : Function.Injective castHom := fun a b h =>
    PNat.coe_injective (Int.ofNat_injective h)
  set w0 := (w + p.map castHom).comap hinj hsupp with hw0
  have hmap : w0.map castHom = w + p.map castHom := by
    refine Ultrafilter.coe_inj.mp ?_
    rw [Ultrafilter.coe_map, hw0, Ultrafilter.coe_comap]
    exact map_comap_of_mem hsupp
  obtain ⟨u, hu⟩ := hp.2 w0
  refine ⟨u.map castHom, ?_⟩
  have h2 : (w0 + p).map castHom = w + p.map castHom := by
    rw [map_add', hmap, add_assoc, hidem]
  rw [← h2, ← map_add', hu]

lemma exists_isGood : ∃ e : Ultrafilter ℤ, IsGood e := by
  obtain ⟨p, hp, -⟩ := exists_minimalIdempotent (pure (1 : ℕ+))
  exact ⟨_, isGood_map hp⟩

/-- Every finite colouring of `ℕ+` has a central colour class. -/
lemma exists_central_colour {κ : Type*} [Finite κ] (c : ℕ+ → κ) :
    ∃ k, IsCentral {s | c s = k} := by
  obtain ⟨p, hp, -⟩ := exists_minimalIdempotent (pure (1 : ℕ+))
  obtain ⟨k, hk⟩ := (p.map c).eq_pure_of_finite
  refine ⟨k, p, hp, ?_⟩
  have h : ∀ᶠ x in (p.map c : Filter κ), x = k := by rw [hk]; exact rfl
  exact h

lemma IsGood.add_left {e v : Ultrafilter ℤ} (he : IsGood e) (hv : v + v = v)
    (h : v + e = v) : e + v = e := by
  obtain ⟨u, hu⟩ := he.min v
  rw [h] at hu
  conv_lhs => rw [← hu]
  rw [add_assoc, hv, hu]

lemma IsGood.add_right {e v : Ultrafilter ℤ} (he : IsGood e) (hv : v + v = v)
    (h : e + v = v) : v + e = e := by
  have hww : (v + e) + (v + e) = v + e := by
    rw [add_assoc, ← add_assoc e, h, ← add_assoc, hv]
  have hwe : (v + e) + e = v + e := by rw [add_assoc, he.idem]
  have h1 := he.add_left hww hwe
  rwa [← add_assoc, h] at h1

/-! ### Tuple ultrafilters -/

/-- The linear form `x ↦ ∑_{i ≤ n} b i * x i` on `ℕ → ℤ`. -/
def form (b : ℕ → ℤ) (n : ℕ) : (ℕ → ℤ) →+ ℤ where
  toFun x := ∑ i ∈ range (n + 1), b i * x i
  map_zero' := by simp
  map_add' x y := by simp [mul_add, sum_add_distrib]

lemma form_single (b : ℕ → ℤ) {j m : ℕ} (h : j ≤ m) (a : ℤ) :
    form b m (Pi.single j a) = b j * a := by
  change ∑ i ∈ range (m + 1), b i * (Pi.single j a : ℕ → ℤ) i = b j * a
  rw [sum_eq_single j]
  · simp
  · intro i _ hi
    simp [hi]
  · intro hj
    exact absurd (mem_range.2 (by lia)) hj

/-- The ordered tensor product of `n + 1` copies of `e`, coordinate `n` outermost. -/
def tensor (e : Ultrafilter ℤ) : ℕ → Ultrafilter (ℕ → ℤ)
  | 0 => e.map (Pi.single 0)
  | n + 1 => e.map (Pi.single (n + 1)) + tensor e n

/-- The image of the tensor product under the form with coefficients `b`. -/
def tensorImage (e : Ultrafilter ℤ) (b : ℕ → ℤ) : ℕ → Ultrafilter ℤ
  | 0 => e.map (b 0 * ·)
  | n + 1 => e.map (b (n + 1) * ·) + tensorImage e b n

lemma map_tensor (e : Ultrafilter ℤ) (b : ℕ → ℤ) (m : ℕ) :
    ∀ n ≤ m, (tensor e n).map (form b m) = tensorImage e b n := by
  have hs : ∀ j ≤ m, (e.map (Pi.single j)).map (form b m) = e.map (b j * ·) := by
    intro j hj
    rw [Ultrafilter.map_map]
    congr 1
    funext a
    exact form_single b hj a
  intro n
  induction n with
  | zero => exact fun h => hs 0 h
  | succ n ih =>
    intro h
    have := map_add' (form b m).toAddHom (e.map (Pi.single (n + 1))) (tensor e n)
    change Ultrafilter.map (form b m) _ = _
    change Ultrafilter.map (form b m) (e.map (Pi.single (n + 1)) + tensor e n)
      = Ultrafilter.map (form b m) _ + Ultrafilter.map (form b m) _ at this
    rw [tensor, this, hs _ h, ih (by lia)]
    rfl

lemma map_mul_one (e : Ultrafilter ℤ) {c : ℤ} (hc : c = 1) : e.map (c * ·) = e := by
  subst hc
  have : (fun x : ℤ => 1 * x) = id := by funext; simp
  rw [this, Ultrafilter.map_id]

lemma map_mul_zero (e : Ultrafilter ℤ) {c : ℤ} (hc : c = 0) : e.map (c * ·) = pure 0 := by
  subst hc
  have : (fun x : ℤ => 0 * x) = fun _ => (0 : ℤ) := by funext; simp
  rw [this, map_zero']

lemma tensorImage_eq_zero (e : Ultrafilter ℤ) (b : ℕ → ℤ) :
    ∀ n, (∀ i ≤ n, b i = 0) → tensorImage e b n = pure 0 := by
  intro n
  induction n with
  | zero => exact fun h => map_mul_zero e (h 0 le_rfl)
  | succ n ih =>
    intro h
    rw [tensorImage, map_mul_zero e (h _ le_rfl), ih (fun i hi => h i (by lia)), pure_zero_add]

/-- If the innermost nonzero coefficient is one, `e` is absorbed on the right. -/
lemma tensorImage_add_right {e : Ultrafilter ℤ} (he : IsGood e) (b : ℕ → ℤ) {j : ℕ} (hj : b j = 1)
    (h0 : ∀ i < j, b i = 0) : ∀ n, j ≤ n → tensorImage e b n + e = tensorImage e b n := by
  intro n
  induction n with
  | zero =>
    intro h
    obtain rfl : j = 0 := by lia
    rw [tensorImage, map_mul_one e hj, he.idem]
  | succ n ih =>
    intro h
    rcases h.lt_or_eq with h | rfl
    · rw [tensorImage, add_assoc, ih (by lia)]
    · rw [tensorImage, map_mul_one e hj, tensorImage_eq_zero e b n (fun i hi => h0 i (by lia)),
        add_pure_zero, he.idem]

/-- If the outermost nonzero coefficient is one, `e` is absorbed on the left. -/
lemma tensorImage_add_left {e : Ultrafilter ℤ} (he : IsGood e) (b : ℕ → ℤ) {j : ℕ} (hj : b j = 1) :
    ∀ n, j ≤ n → (∀ i, j < i → i ≤ n → b i = 0) → e + tensorImage e b n = tensorImage e b n := by
  intro n
  induction n with
  | zero =>
    intro h _
    obtain rfl : j = 0 := by lia
    rw [tensorImage, map_mul_one e hj, he.idem]
  | succ n ih =>
    intro h h0
    rcases h.lt_or_eq with h | rfl
    · rw [tensorImage, map_mul_zero e (h0 _ h le_rfl), pure_zero_add]
      exact ih (by lia) fun i hi hin => h0 i hi (by lia)
    · rw [tensorImage, map_mul_one e hj, ← add_assoc, he.idem]

/-- The idempotent tuple ultrafilter and the two absorption rules for its linear images:
if the innermost (smallest-index) nonzero coefficient is one then `v + e = v` and `e + v = e`;
if the outermost (largest-index) one is one then `e + v = v` and `v + e = e`. -/
lemma exists_tuple {e : Ultrafilter ℤ} (he : IsGood e) (n : ℕ) :
    ∃ p : Ultrafilter (ℕ → ℤ), p + p = p ∧ ∀ b : ℕ → ℤ,
      (∀ j ≤ n, b j = 1 → (∀ i < j, b i = 0) →
        p.map (form b n) + e = p.map (form b n) ∧ e + p.map (form b n) = e) ∧
      (∀ j ≤ n, b j = 1 → (∀ i, j < i → i ≤ n → b i = 0) →
        e + p.map (form b n) = p.map (form b n) ∧ p.map (form b n) + e = e) := by
  obtain ⟨p, hp, ⟨a, ha⟩, ⟨c, hc⟩⟩ := exists_idempotent_two_sided (tensor e n)
  refine ⟨p, hp, fun b => ?_⟩
  set v := p.map (form b n) with hv
  have hvv : v + v = v := by
    have := map_add' (form b n).toAddHom p p
    change Ultrafilter.map (form b n) (p + p) = v + v at this
    rw [hp] at this
    exact this.symm
  refine ⟨fun j hj hb h0 => ?_, fun j hj hb h0 => ?_⟩
  · have h1 : v = a.map (form b n) + tensorImage e b n := by
      have := map_add' (form b n).toAddHom a (tensor e n)
      change Ultrafilter.map (form b n) (a + tensor e n)
        = a.map (form b n) + (tensor e n).map (form b n) at this
      rw [← ha, map_tensor e b n n le_rfl] at this
      exact this
    have h2 : v + e = v := by rw [h1, add_assoc, tensorImage_add_right he b hb h0 n hj]
    exact ⟨h2, he.add_left hvv h2⟩
  · have h1 : v = tensorImage e b n + c.map (form b n) := by
      have := map_add' (form b n).toAddHom (tensor e n) c
      change Ultrafilter.map (form b n) (tensor e n + c)
        = (tensor e n).map (form b n) + c.map (form b n) at this
      rw [← hc, map_tensor e b n n le_rfl] at this
      exact this
    have h2 : e + v = v := by rw [h1, ← add_assoc, tensorImage_add_left he b hb n hj h0]
    exact ⟨h2, he.add_right hvv h2⟩

/-! ### Rows and the overlapping construction -/

/-- The row `a` is nonzero, its first nonzero entry is at `m`, its last at `k`, and both
of these entries equal one. -/
def Ends (a : ℕ →₀ ℤ) (m k : ℕ) : Prop :=
  a m = 1 ∧ a k = 1 ∧ ∀ i, a i ≠ 0 → m ≤ i ∧ i ≤ k

lemma Ends.unique {a : ℕ →₀ ℤ} {m k m' k' : ℕ} (h : Ends a m k) (h' : Ends a m' k') :
    m = m' ∧ k = k' := by
  have h1 := h.2.2 m' (by rw [h'.1]; exact one_ne_zero)
  have h2 := h'.2.2 m (by rw [h.1]; exact one_ne_zero)
  have h3 := h.2.2 k' (by rw [h'.2.1]; exact one_ne_zero)
  have h4 := h'.2.2 k (by rw [h.2.1]; exact one_ne_zero)
  lia

/-- The rows of `A` whose first nonzero entry is at `m`. -/
def startingAt (A : Set (ℕ →₀ ℤ)) (m : ℕ) : Set (ℕ →₀ ℤ) :=
  {a ∈ A | a m ≠ 0 ∧ ∀ i < m, a i = 0}

/-- The coefficients of the part of the row `a` seen by the tuple at stage `n`. -/
def coeff (h : ℕ → ℕ) (a : ℕ →₀ ℤ) (n i : ℕ) : ℤ :=
  if n ≤ h i then a i else 0

/-- `V n + V (n+1) + ⋯ + V (n+len-1)`. -/
def chain (V : ℕ → Ultrafilter ℤ) : ℕ → ℕ → Ultrafilter ℤ
  | 0, _ => pure 0
  | len + 1, n => V n + chain V len (n + 1)

/-- The sum of the stage ultrafilters of one row is `e`. -/
lemma chain_eq {e : Ultrafilter ℤ} (he : IsGood e) (V : ℕ → Ultrafilter ℤ) {m k K : ℕ}
    (hmk : m ≤ k) (hkK : k ≤ K) (h1 : ∀ n < m, V n = pure 0)
    (h2 : ∀ n, K < n → V n = pure 0) (h3 : m < k → V m = e)
    (h4 : ∀ n, m < n → n < k → e + V n = e) (h5 : ∀ n, k ≤ n → n < K → V n + e = e)
    (h6 : V K = e) : chain V (K + 1) 0 = e := by
  set T : ℕ → Ultrafilter ℤ := fun n => chain V (K + 1 - n) n with hT
  have hstep : ∀ n, T n = V n + T (n + 1) := by
    intro n
    by_cases hn : n ≤ K
    · have : K + 1 - n = (K + 1 - (n + 1)) + 1 := by lia
      simp only [hT]
      rw [this, chain]
    · have e1 : K + 1 - n = 0 := by lia
      have e2 : K + 1 - (n + 1) = 0 := by lia
      simp only [hT, e1, e2, chain, h2 n (by lia), pure_zero_add]
  have hlast : T (K + 1) = pure 0 := by simp [hT, chain]
  have hhigh : ∀ d n, n + d = K → k ≤ n → T n = e := by
    intro d
    induction d with
    | zero =>
      intro n hn _
      obtain rfl : n = K := by lia
      rw [hstep, hlast, add_pure_zero, h6]
    | succ d ih =>
      intro n hn hkn
      rw [hstep, ih (n + 1) (by lia) (by lia), h5 n hkn (by lia)]
  have hk : T k = e := hhigh (K - k) k (by lia) le_rfl
  have hmid : ∀ d n, n + d = k → m < n → e + T n = e := by
    intro d
    induction d with
    | zero =>
      intro n hn _
      obtain rfl : n = k := by lia
      rw [hk, he.idem]
    | succ d ih =>
      intro n hn hmn
      rw [hstep, ← add_assoc, h4 n hmn (by lia), ih (n + 1) (by lia) (by lia)]
  have hm : T m = e := by
    rcases hmk.lt_or_eq with h | h
    · rw [hstep, h3 h, hmid (k - (m + 1)) (m + 1) (by lia) (by lia)]
    · rw [h, hk]
  have hlow : ∀ d n, n + d = m → T n = e := by
    intro d
    induction d with
    | zero =>
      intro n hn
      obtain rfl : n = m := by lia
      exact hm
    | succ d ih =>
      intro n hn
      rw [hstep, h1 n (by lia), pure_zero_add, ih (n + 1) (by lia)]
  simpa [hT] using hlow m 0 (by lia)

/-- The overlapping construction.  Tuples `x n` (coordinates `0, …, n`) are chosen one by one,
each followed by an auxiliary choice `w n` with finitely many outputs `out n (w n)`.  All
nonempty sums of distinct coordinates and at most one output per stage lie in `C`, and every
row of `A`, split over the stages, sums to an element of `C`. -/
theorem construction {e : Ultrafilter ℤ} (he : IsGood e) {C : Set ℤ} (hC : C ∈ e)
    {W : ℕ → Type*} (out : ∀ n, W n → Finset ℤ)
    (hout : ∀ n, ∀ G ∈ e, ∃ w : W n, ∀ o ∈ out n w, o ∈ G)
    (A : Set (ℕ →₀ ℤ)) (hfin : ∀ m, (startingAt A m).Finite)
    (h : ℕ → ℕ) (hmono : StrictMono h) (hrow : ∀ a ∈ A, ∀ m k, Ends a m k → k ≤ h m + 1) :
    ∃ (x : ℕ → ℕ → ℤ) (w : ∀ n, W n),
      (∀ n i, i ≤ n → 0 < x n i ∧ ∑ l ∈ range n, ∑ j ∈ range (l + 1), x l j < x n i) ∧
      (∀ (Q : Finset (ℕ × ℕ)), (∀ q ∈ Q, q.2 ≤ q.1) → ∀ (N : Finset ℕ) (o : ℕ → ℤ),
        (∀ n ∈ N, o n ∈ out n (w n)) → (Q.Nonempty ∨ N.Nonempty) →
          ∑ q ∈ Q, x q.1 q.2 + ∑ n ∈ N, o n ∈ C) ∧
      (∀ a ∈ A, ∀ m k, Ends a m k →
        ∑ n ∈ range (h k + 1), form (coeff h a n) n (x n) ∈ C) := by
  classical
  choose p hpp hp using fun n => exists_tuple he n
  -- `Cs` is the set `C*` of the written proof.
  set Cs : Set ℤ := {c | c ∈ C ∧ 0 < c ∧ ∀ᶠ z in (e : Filter ℤ), c + z ∈ C} with hCs
  have hCe : ∀ᶠ c in (e : Filter ℤ), c ∈ C := hC
  have hCs_mem : ∀ᶠ c in (e : Filter ℤ), c ∈ Cs := by
    have h2 : ∀ᶠ c in ((e + e : Ultrafilter ℤ) : Filter ℤ), c ∈ C := by rw [he.idem]; exact hCe
    rw [ev_add] at h2
    filter_upwards [hCe, he.large 0, h2] with c h1 h0 h3 using ⟨h1, h0, h3⟩
  have hCs_shift : ∀ c ∈ Cs, ∀ᶠ z in (e : Filter ℤ), c + z ∈ Cs := by
    rintro c ⟨-, hc0, hc⟩
    have h2 : ∀ᶠ z in ((e + e : Ultrafilter ℤ) : Filter ℤ), c + z ∈ C := by rw [he.idem]; exact hc
    rw [ev_add] at h2
    filter_upwards [hc, h2, he.large 0] with z h1 h3 h0
    exact ⟨h1, by lia, by simpa only [add_assoc] using h3⟩
  -- every nonempty sum of distinct coordinates of a tuple is distributed like `e`
  have hsub : ∀ n (S : Finset ℕ), S ⊆ range (n + 1) → S.Nonempty →
      ∀ G : ℤ → Prop, (∀ᶠ z in (e : Filter ℤ), G z) →
        ∀ᶠ t in (p n : Filter (ℕ → ℤ)), G (∑ i ∈ S, t i) := by
    intro n S hS hne G hG
    set b : ℕ → ℤ := fun i => if i ∈ S then 1 else 0 with hb
    have hform : (form b n : (ℕ → ℤ) → ℤ) = fun t => ∑ i ∈ S, t i := by
      funext t
      change ∑ i ∈ range (n + 1), b i * t i = _
      simp only [hb, ite_mul, one_mul, zero_mul]
      rw [sum_ite_mem, inter_eq_right.2 hS]
    have hlo := (hp n b).1 (S.min' hne)
      (Nat.le_of_lt_succ (mem_range.1 (hS (S.min'_mem hne))))
      (by simp [hb, S.min'_mem hne]) (fun i hi => by
        simp only [hb, ite_eq_right_iff]
        intro hiS
        exact absurd (S.min'_le i hiS) (by lia))
    have hhi := (hp n b).2 (S.max' hne)
      (Nat.le_of_lt_succ (mem_range.1 (hS (S.max'_mem hne))))
      (by simp [hb, S.max'_mem hne]) (fun i hi _ => by
        simp only [hb, ite_eq_right_iff]
        intro hiS
        exact absurd (S.le_max' i hiS) (by lia))
    have heq : (p n).map (form b n) = e := hlo.1.symm.trans hhi.2
    rw [← heq, Ultrafilter.coe_map, eventually_map, hform] at hG
    exact hG
  set V : (ℕ →₀ ℤ) → ℕ → Ultrafilter ℤ := fun a n => (p n).map (form (coeff h a n) n) with hV
  set T : (ℕ →₀ ℤ) → ℕ → ℕ → Ultrafilter ℤ := fun a k n => chain (V a) (h k + 1 - n) n with hT
  have hzero : ∀ a n, (∀ i ≤ n, coeff h a n i = 0) → ∀ t, form (coeff h a n) n t = 0 := by
    intro a n hz t
    exact sum_eq_zero fun i hi => by
      show coeff h a n i * t i = 0
      rw [hz i (Nat.le_of_lt_succ (mem_range.1 hi)), zero_mul]
  have hVzero : ∀ a n, (∀ i ≤ n, coeff h a n i = 0) → V a n = pure 0 := by
    intro a n hz
    have : (form (coeff h a n) n : (ℕ → ℤ) → ℤ) = fun _ => 0 := funext (hzero a n hz)
    simp only [hV, this, map_zero']
  have hlate : ∀ a m k, Ends a m k → ∀ n, h k < n → ∀ i ≤ n, coeff h a n i = 0 := by
    intro a m k ha n hn i _
    unfold coeff
    split_ifs with h1
    · by_contra h2
      have := hmono.monotone (ha.2.2 i h2).2
      lia
    · rfl
  have hearly : ∀ a m k, Ends a m k → ∀ n < m, ∀ i ≤ n, coeff h a n i = 0 := by
    intro a m k ha n hn i hi
    have : a i = 0 := by
      by_contra h2
      have := (ha.2.2 i h2).1
      lia
    simp [coeff, this]
  have hTstep : ∀ a m k, Ends a m k → ∀ n, T a k n = V a n + T a k (n + 1) := by
    intro a m k ha n
    by_cases hn : n ≤ h k
    · have : h k + 1 - n = (h k + 1 - (n + 1)) + 1 := by lia
      simp only [hT]
      rw [this, chain]
    · have e1 : h k + 1 - n = 0 := by lia
      have e2 : h k + 1 - (n + 1) = 0 := by lia
      simp only [hT, e1, e2, chain, hVzero a n (hlate a m k ha n (by lia)), pure_zero_add]
  have hT0 : ∀ a ∈ A, ∀ m k, Ends a m k → T a k 0 = e := by
    intro a haA m k ha
    have hmk : m ≤ k := (ha.2.2 m (by rw [ha.1]; exact one_ne_zero)).2
    have hkm := hrow a haA m k ha
    have hik : ∀ i, i ≤ h i := hmono.id_le
    have hmne : ∀ i < m, a i = 0 := fun i hi => by
      by_contra h2
      have := (ha.2.2 i h2).1
      lia
    have hkne : ∀ i, k < i → a i = 0 := fun i hi => by
      by_contra h2
      have := (ha.2.2 i h2).2
      lia
    have hcm : ∀ n, n ≤ h m → coeff h a n m = 1 := fun n hn => by
      simp [coeff, hn, ha.1]
    have hck : ∀ n, n ≤ h k → coeff h a n k = 1 := fun n hn => by
      simp [coeff, hn, ha.2.1]
    have hcm0 : ∀ n i, i < m → coeff h a n i = 0 := fun n i hi => by
      simp [coeff, hmne i hi]
    have hck0 : ∀ n i, k < i → coeff h a n i = 0 := fun n i hi => by
      simp [coeff, hkne i hi]
    have hleft : ∀ n, m ≤ n → n < k → e + V a n = e := fun n hmn hnk =>
      ((hp n _).1 m hmn (hcm n (by lia)) (hcm0 n)).2
    have hright : ∀ n, k ≤ n → n ≤ h k → V a n + e = e := fun n hkn hnk =>
      ((hp n _).2 k hkn (hck n hnk) fun i hi _ => hck0 n i hi).2
    have hfirst : m < k → V a m = e := by
      intro hlt
      have h1 := (hp m (coeff h a m)).1 m le_rfl (hcm m (hik m)) (hcm0 m)
      have h2 := (hp m (coeff h a m)).2 m le_rfl (hcm m (hik m)) (fun i hi him => by lia)
      exact h1.1.symm.trans h2.2
    have hlastV : V a (h k) = e := by
      have h2 := (hp (h k) (coeff h a (h k))).2 k (hik k) (hck _ le_rfl)
        (fun i hi _ => hck0 _ i hi)
      have h1 : e + V a (h k) = e := by
        rcases hmk.lt_or_eq with hlt | heq
        · have hhm : h m < h k := hmono hlt
          have hb0 : ∀ i < k, coeff h a (h k) i = 0 := fun i hi => by
            have h1 : ¬ h k ≤ h i := by
              have := hmono hi
              lia
            simp [coeff, h1]
          exact ((hp (h k) _).1 k (hik k) (hck _ le_rfl) hb0).2
        · have hb0 : ∀ i < k, coeff h a (h k) i = 0 := fun i hi => hcm0 _ i (by lia)
          exact ((hp (h k) _).1 k (hik k) (hck _ le_rfl) hb0).2
      exact h2.1.symm.trans h1
    have := chain_eq he (V a) (m := m) (k := k) (K := h k) hmk (hik k)
      (fun n hn => hVzero a n (hearly a m k ha n hn))
      (fun n hn => hVzero a n (hlate a m k ha n hn)) hfirst
      (fun n hmn hnk => hleft n hmn.le hnk) (fun n hkn hnk => hright n hkn hnk.le) hlastV
    simpa [hT] using this
  -- the recursive choice of the tuples
  let I : ℕ → (ℕ → ℕ → ℤ) × Finset ℤ → Prop := fun n s =>
    (∀ u ∈ s.2, u = 0 ∨ u ∈ Cs) ∧
    (∀ a ∈ A, ∀ m k, Ends a m k →
      ∀ᶠ z in (T a k n : Filter ℤ), ∑ l ∈ range n, form (coeff h a l) l (s.1 l) + z ∈ C) ∧
    (∀ l < n, ∀ i ≤ l, 0 < s.1 l i)
  let Next : ∀ n, (ℕ → ℕ → ℤ) × Finset ℤ → (ℕ → ℕ → ℤ) × Finset ℤ → W n → Prop :=
    fun n s s' v =>
      (∀ l, l ≠ n → s'.1 l = s.1 l) ∧
      (∀ i ≤ n, 0 < s'.1 n i ∧ ∑ l ∈ range n, ∑ j ∈ range (l + 1), s.1 l j < s'.1 n i) ∧
      (∀ o ∈ out n v, 0 < o) ∧
      s'.2 = ((s.2 ×ˢ (range (n + 1)).powerset) ×ˢ insert 0 (out n v)).image
        (fun q => q.1.1 + ∑ i ∈ q.1.2, s'.1 n i + q.2)
  have step : ∀ n s, I n s → ∃ (s' : (ℕ → ℕ → ℤ) × Finset ℤ) (v : W n),
      I (n + 1) s' ∧ Next n s s' v := by
    rintro n ⟨X, U⟩ ⟨hU, hR, hpos⟩
    have hG : ∀ᶠ z in (e : Filter ℤ), ∀ u ∈ U, u + z ∈ Cs := by
      rw [eventually_all_finset]
      intro u hu
      rcases hU u hu with rfl | hu'
      · simpa using hCs_mem
      · exact hCs_shift u hu'
    set B : ℤ := ∑ l ∈ range n, ∑ j ∈ range (l + 1), X l j with hB
    have hB0 : 0 ≤ B := sum_nonneg fun l hl => sum_nonneg fun j hj =>
      (hpos l (mem_range.1 hl) j (Nat.le_of_lt_succ (mem_range.1 hj))).le
    set R : Set (ℕ →₀ ℤ) := ⋃ m ∈ range (n + 1), startingAt A m with hR'
    have hRfin : R.Finite := (range (n + 1)).finite_toSet.biUnion fun m _ => hfin m
    have ev : ∀ᶠ t in (p n : Filter (ℕ → ℤ)),
        (∀ S ∈ (range (n + 1)).powerset, S.Nonempty → ∀ u ∈ U, u + ∑ i ∈ S, t i ∈ Cs) ∧
        (∀ i ∈ range (n + 1), B < t i) ∧
        (∀ a ∈ R, a ∈ A → ∀ m k, Ends a m k → ∀ᶠ z in (T a k (n + 1) : Filter ℤ),
          ∑ l ∈ range n, form (coeff h a l) l (X l) + form (coeff h a n) n t + z ∈ C) := by
      refine Eventually.and ?_ (Eventually.and ?_ ?_)
      · rw [eventually_all_finset]
        intro S hS
        by_cases hne : S.Nonempty
        · filter_upwards [hsub n S (mem_powerset.1 hS) hne _ hG] with t ht using fun _ => ht
        · exact Eventually.of_forall fun t h => absurd h hne
      · rw [eventually_all_finset]
        intro i hi
        have := hsub n {i} (singleton_subset_iff.2 hi) (singleton_nonempty i) _ (he.large B)
        simpa using this
      · rw [eventually_all_finite hRfin]
        intro a _
        by_cases haA : a ∈ A
        · by_cases hex : ∃ m k, Ends a m k
          · obtain ⟨m, k, ha⟩ := hex
            have h1 := hR a haA m k ha
            rw [hTstep a m k ha n, ev_add] at h1
            simp only [hV, Ultrafilter.coe_map, eventually_map] at h1
            filter_upwards [h1] with t ht
            intro _ m' k' ha'
            obtain ⟨-, rfl⟩ := ha.unique ha'
            simpa only [add_assoc] using ht
          · exact Eventually.of_forall fun t _ m k ha => absurd ⟨m, k, ha⟩ hex
        · exact Eventually.of_forall fun t h => absurd h haA
    obtain ⟨t, hS, hBt, hRt⟩ := ev.exists
    have hU1 : ∀ u ∈ U, ∀ S ∈ (range (n + 1)).powerset,
        u + ∑ i ∈ S, t i = 0 ∨ u + ∑ i ∈ S, t i ∈ Cs := by
      intro u hu S hSm
      rcases S.eq_empty_or_nonempty with rfl | hne
      · simpa using hU u hu
      · exact Or.inr (hS S hSm hne u hu)
    have hG' : ∀ᶠ z in (e : Filter ℤ),
        0 < z ∧ ∀ u ∈ U, ∀ S ∈ (range (n + 1)).powerset, u + ∑ i ∈ S, t i + z ∈ Cs := by
      refine (he.large 0).and ?_
      rw [eventually_all_finset]
      intro u hu
      rw [eventually_all_finset]
      intro S hSm
      rcases hU1 u hu S hSm with h0 | h0
      · simpa only [h0, zero_add] using hCs_mem
      · exact hCs_shift _ h0
    obtain ⟨v, hv⟩ := hout n _ hG'
    refine ⟨(Function.update X n t,
      ((U ×ˢ (range (n + 1)).powerset) ×ˢ insert 0 (out n v)).image
        (fun q => q.1.1 + ∑ i ∈ q.1.2, t i + q.2)), v, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · intro u hu
      obtain ⟨⟨⟨u0, S⟩, o⟩, hq, rfl⟩ := mem_image.1 hu
      simp only [mem_product, mem_insert] at hq
      obtain ⟨⟨hu0, hSm⟩, ho⟩ := hq
      rcases ho with rfl | ho
      · simpa using hU1 u0 hu0 S hSm
      · exact Or.inr ((hv o ho).2 u0 hu0 S hSm)
    · intro a haA m k ha
      have hsum : ∑ l ∈ range (n + 1), form (coeff h a l) l (Function.update X n t l)
          = ∑ l ∈ range n, form (coeff h a l) l (X l) + form (coeff h a n) n t := by
        rw [sum_range_succ, Function.update_self]
        congr 1
        refine sum_congr rfl fun l hl => ?_
        rw [Function.update_of_ne (mem_range.1 hl).ne]
      change ∀ᶠ z in (T a k (n + 1) : Filter ℤ),
        ∑ l ∈ range (n + 1), form (coeff h a l) l (Function.update X n t l) + z ∈ C
      rw [hsum]
      by_cases hmn : m ≤ n
      · refine hRt a ?_ haA m k ha
        refine Set.mem_biUnion (x := m) (mem_range.2 (by lia)) ⟨haA, ?_, fun i hi => ?_⟩
        · rw [ha.1]; exact one_ne_zero
        · by_contra h2
          have := (ha.2.2 i h2).1
          lia
      · have hz := hearly a m k ha n (by lia)
        have h1 := hR a haA m k ha
        rw [hTstep a m k ha n, hVzero a n hz, pure_zero_add] at h1
        simpa only [hzero a n hz t, add_zero] using h1
    · intro l hl i hi
      change 0 < Function.update X n t l i
      rcases Nat.lt_succ_iff_lt_or_eq.1 hl with hl | rfl
      · rw [Function.update_of_ne hl.ne]
        exact hpos l hl i hi
      · rw [Function.update_self]
        exact lt_of_le_of_lt hB0 (hBt i (mem_range.2 (by lia)))
    · intro l hl
      exact Function.update_of_ne hl _ _
    · intro i hi
      change 0 < Function.update X n t n i ∧ B < Function.update X n t n i
      rw [Function.update_self]
      have := hBt i (mem_range.2 (by lia))
      exact ⟨by lia, this⟩
    · exact fun o ho => (hv o ho).1
    · change _ = ((U ×ˢ (range (n + 1)).powerset) ×ˢ insert 0 (out n v)).image
        (fun q => q.1.1 + ∑ i ∈ q.1.2, Function.update X n t n i + q.2)
      rw [Function.update_self]
  have I0 : I 0 (fun _ _ => 0, {0}) := by
    refine ⟨fun u hu => Or.inl (mem_singleton.1 hu), fun a haA m k ha => ?_,
      fun l hl => absurd hl (Nat.not_lt_zero _)⟩
    rw [hT0 a haA m k ha]
    simpa using hCe
  choose S' v hI hN using step
  let st : ∀ n, {s // I n s} := fun n =>
    Nat.rec (motive := fun n => {s // I n s}) ⟨_, I0⟩
      (fun n s => ⟨S' n s.1 s.2, hI n s.1 s.2⟩) n
  let x : ℕ → ℕ → ℤ := fun n => (st (n + 1)).1.1 n
  let w : ∀ n, W n := fun n => v n (st n).1 (st n).2
  have hnext : ∀ n, Next n (st n).1 (st (n + 1)).1 (w n) := fun n => hN n (st n).1 (st n).2
  have hstable : ∀ n, ∀ l < n, (st n).1.1 l = x l := by
    intro n
    induction n with
    | zero => exact fun l hl => absurd hl (Nat.not_lt_zero _)
    | succ n ih =>
      intro l hl
      rcases Nat.lt_succ_iff_lt_or_eq.1 hl with hl | rfl
      · rw [(hnext n).1 l hl.ne, ih l hl]
      · rfl
  have hpos : ∀ n i, i ≤ n → 0 < x n i ∧ ∑ l ∈ range n, ∑ j ∈ range (l + 1), x l j < x n i := by
    intro n i hi
    have h1 := (hnext n).2.1 i hi
    refine ⟨h1.1, lt_of_le_of_lt (le_of_eq ?_) h1.2⟩
    exact sum_congr rfl fun l hl => by rw [hstable n l (mem_range.1 hl)]
  have hopos : ∀ n, ∀ o ∈ out n (w n), 0 < o := fun n => (hnext n).2.2.1
  refine ⟨x, w, hpos, ?_, ?_⟩
  · have hmemU : ∀ M (Q : Finset (ℕ × ℕ)), (∀ q ∈ Q, q.2 ≤ q.1 ∧ q.1 < M) →
        ∀ (N : Finset ℕ) (o : ℕ → ℤ), N ⊆ range M → (∀ n ∈ N, o n ∈ out n (w n)) →
          ∑ q ∈ Q, x q.1 q.2 + ∑ n ∈ N, o n ∈ (st M).1.2 := by
      intro M
      induction M with
      | zero =>
        intro Q hQ N o hNM _
        have hQ0 : Q = ∅ := eq_empty_of_forall_notMem fun q hq => Nat.not_lt_zero _ (hQ q hq).2
        have hN0 : N = ∅ := subset_empty.1 (by simpa using hNM)
        subst hQ0 hN0
        exact mem_singleton_self (0 : ℤ)
      | succ M ih =>
        intro Q hQ N o hNM ho
        set S := (Q.filter fun q => q.1 = M).image Prod.snd with hS
        have hlast : ∑ q ∈ Q.filter (fun q => q.1 = M), x q.1 q.2 = ∑ i ∈ S, x M i := by
          rw [hS, sum_image]
          · refine sum_congr rfl fun q hq => ?_
            rw [(mem_filter.1 hq).2]
          · intro q hq q' hq' heq
            exact Prod.ext ((mem_filter.1 hq).2.trans (mem_filter.1 hq').2.symm) heq
        have hold := ih (Q.filter fun q => ¬q.1 = M) (fun q hq => by
            have h1 := mem_filter.1 hq
            have h2 := hQ q h1.1
            exact ⟨h2.1, by lia⟩) (N.erase M) o (fun n hn => by
            have h1 := mem_erase.1 hn
            have h2 := mem_range.1 (hNM h1.2)
            exact mem_range.2 (by lia)) (fun n hn => ho n (mem_of_mem_erase hn))
        rw [(hnext M).2.2.2]
        refine mem_image.2 ⟨((∑ q ∈ Q.filter (fun q => ¬q.1 = M), x q.1 q.2
              + ∑ n ∈ N.erase M, o n, S),
            if M ∈ N then o M else 0), ?_, ?_⟩
        · simp only [mem_product, mem_powerset, mem_insert]
          refine ⟨⟨hold, fun i hi => ?_⟩, ?_⟩
          · obtain ⟨q, hq, rfl⟩ := mem_image.1 hi
            have h1 := mem_filter.1 hq
            have h2 := (hQ q h1.1).1
            exact mem_range.2 (by lia)
          · split_ifs with hMN
            · exact Or.inr (ho M hMN)
            · exact Or.inl rfl
        · have hsplit : ∑ n ∈ N, o n = ∑ n ∈ N.erase M, o n + if M ∈ N then o M else 0 := by
            split_ifs with hMN
            · exact (sum_erase_add N o hMN).symm
            · rw [erase_eq_of_notMem hMN, add_zero]
          rw [← sum_filter_add_sum_filter_not Q (fun q => q.1 = M), hlast, hsplit]
          change _ + ∑ i ∈ S, x M i + _ = _
          ring
    intro Q hQ N o ho hne
    set M := max (Q.sup Prod.fst) (N.sup id) + 1 with hM
    have h1 := hmemU M Q (fun q hq => ⟨hQ q hq, by
      have := le_sup (f := Prod.fst) hq
      lia⟩) N o (fun n hn => mem_range.2 (by
      have := le_sup (f := id) hn
      simp only [id] at this
      lia)) ho
    have hQ0 : ∀ q ∈ Q, 0 < x q.1 q.2 := fun q hq => (hpos _ _ (hQ q hq)).1
    have hN0 : ∀ n ∈ N, 0 < o n := fun n hn => hopos n _ (ho n hn)
    have h2 : 0 < ∑ q ∈ Q, x q.1 q.2 + ∑ n ∈ N, o n := by
      rcases hne with hne | hne
      · exact add_pos_of_pos_of_nonneg (sum_pos hQ0 hne) (sum_nonneg fun n hn => (hN0 n hn).le)
      · exact add_pos_of_nonneg_of_pos (sum_nonneg fun q hq => (hQ0 q hq).le) (sum_pos hN0 hne)
    rcases (st M).2.1 _ h1 with h3 | h3
    · exact absurd h3 h2.ne'
    · exact h3.1
  · intro a haA m k ha
    have h1 := (st (h k + 1)).2.2.1 a haA m k ha
    have h2 : T a k (h k + 1) = pure 0 := by simp [hT, chain]
    rw [h2] at h1
    have h3 : ∑ l ∈ range (h k + 1), form (coeff h a l) l ((st (h k + 1)).1.1 l) + 0 ∈ C := h1
    rw [add_zero] at h3
    convert h3 using 1
    exact sum_congr rfl fun l hl => by rw [hstable _ l (mem_range.1 hl)]

/-! ### The sliding theorem -/

/-- Splitting one row over the stages and regrouping by the index. -/
lemma sum_form_eq (h : ℕ → ℕ) (hmono : StrictMono h) (a : ℕ →₀ ℤ) (x : ℕ → ℕ → ℤ) (k : ℕ)
    (hk : ∀ i, a i ≠ 0 → i ≤ k) :
    ∑ n ∈ range (h k + 1), form (coeff h a n) n (x n)
      = ∑ i ∈ a.support, a i * ∑ n ∈ Icc i (h i), x n i := by
  have h1 : ∀ n, form (coeff h a n) n (x n)
      = ∑ i ∈ a.support, if i ≤ n ∧ n ≤ h i then a i * x n i else 0 := by
    intro n
    change ∑ i ∈ range (n + 1), coeff h a n i * x n i = _
    have e1 : ∑ i ∈ range (n + 1), coeff h a n i * x n i
        = ∑ i ∈ (range (n + 1)).filter (· ∈ a.support), if n ≤ h i then a i * x n i else 0 := by
      rw [sum_filter]
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ a.support
      · simp only [coeff, ite_eq_left hi, ite_mul, zero_mul]
      · simp [coeff, Finsupp.notMem_support_iff.1 hi]
    have e2 : ∑ i ∈ a.support, (if i ≤ n ∧ n ≤ h i then a i * x n i else 0)
        = ∑ i ∈ a.support.filter (· ≤ n), if n ≤ h i then a i * x n i else 0 := by
      rw [sum_filter]
      refine sum_congr rfl fun i _ => ?_
      rw [ite_and]
    rw [e1, e2]
    refine sum_congr ?_ fun _ _ => rfl
    ext i
    simp only [mem_filter, mem_range, Nat.lt_succ_iff, and_comm]
  rw [sum_congr rfl fun n _ => h1 n, sum_comm]
  refine sum_congr rfl fun i hi => ?_
  have hik := hk i (Finsupp.mem_support_iff.1 hi)
  rw [mul_sum, ← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext n
  have := hmono.monotone hik
  simp only [mem_filter, mem_range, mem_Icc]
  lia

/-- The sliding theorem for a minimal idempotent of `βℤ`. -/
theorem sliding_good {e : Ultrafilter ℤ} (he : IsGood e) {C : Set ℤ} (hC : C ∈ e)
    (A : Set (ℕ →₀ ℤ)) (hA : ∀ a ∈ A, ∃ m k, Ends a m k)
    (hfin : ∀ m, (startingAt A m).Finite) :
    ∃ y : ℕ → ℕ+, StrictMono y ∧
      (∀ F : Finset ℕ, F.Nonempty → ∑ i ∈ F, ((y i : ℕ) : ℤ) ∈ C) ∧
      ∀ a ∈ A, ∑ i ∈ a.support, a i * ((y i : ℕ) : ℤ) ∈ C := by
  classical
  -- a strictly increasing bound `h` with every row starting at `m` ending by `h m + 1`
  set g : ℕ → ℕ := fun j => (hfin j).toFinset.sup fun a => a.support.sup id with hg
  set h : ℕ → ℕ := fun i => ∑ j ∈ range (i + 1), (g j + 1) with hh
  have hmono : StrictMono h := by
    refine strictMono_nat_of_lt_succ fun i => ?_
    simp only [hh]
    rw [sum_range_succ _ (i + 1)]
    lia
  have hrow : ∀ a ∈ A, ∀ m k, Ends a m k → k ≤ h m + 1 := by
    intro a haA m k ha
    have hmem : a ∈ (hfin m).toFinset := by
      rw [Set.Finite.mem_toFinset]
      refine ⟨haA, by rw [ha.1]; exact one_ne_zero, fun i hi => ?_⟩
      by_contra h2
      have := (ha.2.2 i h2).1
      lia
    have h1 : k ≤ a.support.sup id :=
      le_sup (f := id) (Finsupp.mem_support_iff.2 (by rw [ha.2.1]; exact one_ne_zero))
    have h2 : a.support.sup id ≤ g m := le_sup (f := fun a : ℕ →₀ ℤ => a.support.sup id) hmem
    have h3 : g m + 1 ≤ h m :=
      single_le_sum (f := fun j => g j + 1) (fun _ _ => Nat.zero_le _) (self_mem_range_succ m)
    lia
  obtain ⟨x, -, hx, hQ, hR⟩ := construction he hC (W := fun _ => Unit) (fun _ _ => ∅)
    (fun _ _ _ => ⟨(), fun o ho => absurd ho (notMem_empty o)⟩) A hfin h hmono hrow
  set Y : ℕ → ℤ := fun i => ∑ n ∈ Icc i (h i), x n i with hY
  have hik : ∀ i, i ≤ h i := hmono.id_le
  have hxpos : ∀ n i, i ≤ n → 0 ≤ x n i := fun n i hi => (hx n i hi).1.le
  have hYpos : ∀ i, 0 < Y i := fun i =>
    sum_pos (fun n hn => (hx n i (mem_Icc.1 hn).1).1) (nonempty_Icc.2 (hik i))
  set y : ℕ → ℕ+ := fun i => ⟨(Y i).toNat, by have := hYpos i; lia⟩ with hy
  have hyY : ∀ i, ((y i : ℕ) : ℤ) = Y i := fun i => Int.toNat_of_nonneg (hYpos i).le
  refine ⟨y, strictMono_nat_of_lt_succ fun i => ?_, fun F hF => ?_, fun a haA => ?_⟩
  · have hlt : Y i < Y (i + 1) := by
      have hh1 : h i < h (i + 1) := hmono (Nat.lt_succ_self i)
      have hi1 : i + 1 ≤ h (i + 1) := hik _
      have h1 : Y i ≤ ∑ l ∈ range (h (i + 1)), ∑ j ∈ range (l + 1), x l j := by
        refine le_trans (sum_le_sum (g := fun l => ∑ j ∈ range (l + 1), x l j) fun n hn => ?_) ?_
        · exact single_le_sum (f := fun j => x n j)
            (fun j hj => hxpos n j (Nat.le_of_lt_succ (mem_range.1 hj)))
            (mem_range.2 (Nat.lt_succ_of_le (mem_Icc.1 hn).1))
        · refine sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) fun l _ _ =>
            sum_nonneg fun j hj => hxpos l j (Nat.le_of_lt_succ (mem_range.1 hj))
          have := (mem_Icc.1 hn).2
          exact mem_range.2 (by lia)
      have h2 : x (h (i + 1)) (i + 1) ≤ Y (i + 1) :=
        single_le_sum (f := fun n => x n (i + 1)) (fun n hn => hxpos n _ (mem_Icc.1 hn).1)
          (right_mem_Icc.2 hi1)
      exact h1.trans_lt ((hx _ _ hi1).2.trans_le h2)
    rw [← PNat.coe_lt_coe]
    have h1 := hyY i
    have h2 := hyY (i + 1)
    lia
  · set Q : Finset (ℕ × ℕ) := F.biUnion fun i => (Icc i (h i)).image fun n => (n, i) with hQdef
    have hQ1 : ∀ q ∈ Q, q.2 ≤ q.1 := by
      intro q hq
      obtain ⟨i, -, hi⟩ := mem_biUnion.1 hq
      obtain ⟨n, hn, rfl⟩ := mem_image.1 hi
      exact (mem_Icc.1 hn).1
    have hne : Q.Nonempty := by
      obtain ⟨i, hi⟩ := hF
      exact ⟨(i, i), mem_biUnion.2 ⟨i, hi, mem_image.2 ⟨i, left_mem_Icc.2 (hik i), rfl⟩⟩⟩
    have hsum : ∑ q ∈ Q, x q.1 q.2 = ∑ i ∈ F, ((y i : ℕ) : ℤ) := by
      rw [hQdef, sum_biUnion]
      · refine sum_congr rfl fun i _ => ?_
        rw [sum_image (fun _ _ _ _ e => (Prod.ext_iff.1 e).1), hyY]
      · intro i _ j _ hij
        refine disjoint_left.2 fun q h1 h2 => hij ?_
        obtain ⟨_, -, rfl⟩ := mem_image.1 h1
        obtain ⟨_, -, h3⟩ := mem_image.1 h2
        exact (Prod.ext_iff.1 h3).2.symm
    have := hQ Q hQ1 ∅ (fun _ => 0) (fun n hn => absurd hn (notMem_empty n)) (Or.inl hne)
    rwa [sum_empty, add_zero, hsum] at this
  · obtain ⟨m, k, ha⟩ := hA a haA
    have h1 := hR a haA m k ha
    rw [sum_form_eq h hmono a x k fun i hi => (ha.2.2 i hi).2] at h1
    simpa only [hyY] using h1

lemma central_int {C : Set ℕ+} (hC : IsCentral C) :
    ∃ e : Ultrafilter ℤ, IsGood e ∧ castHom '' C ∈ e := by
  obtain ⟨p, hp, hCp⟩ := hC
  refine ⟨_, isGood_map hp, ?_⟩
  show castHom ⁻¹' (castHom '' C) ∈ p
  exact mem_of_superset hCp (Set.subset_preimage_image castHom C)

lemma exists_of_mem_cast {C : Set ℕ+} {z : ℤ} (hz : z ∈ castHom '' C) :
    ∃ s ∈ C, ((s : ℕ) : ℤ) = z := hz

/-- **The sliding theorem.**  For a family `A` of integer rows whose first and last nonzero
entries are one, with only finitely many rows starting at each index, and a central set `C`,
there is a strictly increasing sequence of positive integers all of whose finite sums and all
of whose row sums lie in `C`. -/
theorem sliding_central (A : Set (ℕ →₀ ℤ)) (hA : ∀ a ∈ A, ∃ m k, Ends a m k)
    (hfin : ∀ m, (startingAt A m).Finite) {C : Set ℕ+} (hC : IsCentral C) :
    ∃ y : ℕ → ℕ+, StrictMono y ∧
      (∀ F : Finset ℕ, F.Nonempty → ∃ s ∈ C, (s : ℕ) = ∑ i ∈ F, (y i : ℕ)) ∧
      ∀ a ∈ A, ∃ s ∈ C, ((s : ℕ) : ℤ) = a.sum fun i c => c * ((y i : ℕ) : ℤ) := by
  obtain ⟨e, he, hCe⟩ := central_int hC
  obtain ⟨y, hy, hF, hR⟩ := sliding_good he hCe A hA hfin
  refine ⟨y, hy, fun F hFne => ?_, fun a ha => exists_of_mem_cast (hR a ha)⟩
  obtain ⟨s, hs, h⟩ := exists_of_mem_cast (hF F hFne)
  refine ⟨s, hs, ?_⟩
  rw [← Nat.cast_sum] at h
  exact_mod_cast h

/-- The sliding theorem for finite colourings. -/
theorem sliding_colouring (A : Set (ℕ →₀ ℤ)) (hA : ∀ a ∈ A, ∃ m k, Ends a m k)
    (hfin : ∀ m, (startingAt A m).Finite) {κ : Type*} [Finite κ] (c : ℕ+ → κ) :
    ∃ (y : ℕ → ℕ+) (colour : κ), StrictMono y ∧
      (∀ F : Finset ℕ, F.Nonempty → ∃ s, c s = colour ∧ (s : ℕ) = ∑ i ∈ F, (y i : ℕ)) ∧
      ∀ a ∈ A, ∃ s, c s = colour ∧ ((s : ℕ) : ℤ) = a.sum fun i z => z * ((y i : ℕ) : ℤ) := by
  obtain ⟨k, hk⟩ := exists_central_colour c
  obtain ⟨y, hy, hF, hR⟩ := sliding_central A hA hfin hk
  exact ⟨y, k, hy, hF, hR⟩

/-- The row `y i + 2 * y (i+1) + y (i+2)`. -/
noncomputable def tripleRow (i : ℕ) : ℕ →₀ ℤ :=
  Finsupp.single i 1 + Finsupp.single (i + 1) 2 + Finsupp.single (i + 2) 1

lemma tripleRow_apply (i j : ℕ) : tripleRow i j =
    (if i = j then 1 else 0) + (if i + 1 = j then 2 else 0) + (if i + 2 = j then 1 else 0) := by
  simp [tripleRow, Finsupp.single_apply]

lemma ends_tripleRow (i : ℕ) : Ends (tripleRow i) i (i + 2) := by
  refine ⟨?_, ?_, fun j hj => ?_⟩
  · simp [tripleRow_apply]
  · simp [tripleRow_apply]
  · rw [tripleRow_apply] at hj
    by_contra h
    rw [ite_eq_right (by lia), ite_eq_right (by lia), ite_eq_right (by lia)] at hj
    exact hj rfl

lemma sum_tripleRow (i : ℕ) (y : ℕ → ℤ) :
    ((tripleRow i).sum fun j c => c * y j) = y i + 2 * y (i + 1) + y (i + 2) := by
  have h0 : ∀ j, (0 : ℤ) * y j = 0 := fun j => zero_mul _
  have h1 : ∀ j (b c : ℤ), (b + c) * y j = b * y j + c * y j := fun j b c => add_mul _ _ _
  rw [tripleRow, Finsupp.sum_add_index' h0 h1, Finsupp.sum_add_index' h0 h1,
    Finsupp.sum_single_index (h0 _), Finsupp.sum_single_index (h0 _),
    Finsupp.sum_single_index (h0 _)]
  ring

lemma finite_startingAt_triples (m : ℕ) : (startingAt (Set.range tripleRow) m).Finite := by
  refine (Set.finite_singleton (tripleRow m)).subset ?_
  rintro a ⟨⟨i, rfl⟩, hm, h0⟩
  have h1 := ((ends_tripleRow i).2.2 m hm).1
  have h2 : ¬ i < m := fun h => by
    have := h0 i h
    rw [(ends_tripleRow i).1] at this
    exact one_ne_zero this
  obtain rfl : i = m := by lia
  rfl

/-- **Question 3.5.**  Every finite colouring of the positive integers admits a strictly
increasing sequence whose finite sums and consecutive sums `y i + 2 y (i+1) + y (i+2)` all
have one colour. -/
theorem question_3_5 {κ : Type*} [Finite κ] (c : ℕ+ → κ) :
    ∃ (y : ℕ → ℕ+) (colour : κ), StrictMono y ∧
      (∀ F : Finset ℕ, F.Nonempty → ∃ s, c s = colour ∧ (s : ℕ) = ∑ i ∈ F, (y i : ℕ)) ∧
      ∀ i, ∃ s, c s = colour ∧ (s : ℕ) = (y i : ℕ) + 2 * (y (i + 1) : ℕ) + (y (i + 2) : ℕ) := by
  obtain ⟨y, k, hy, hF, hR⟩ := sliding_colouring (Set.range tripleRow)
    (by rintro _ ⟨i, rfl⟩; exact ⟨_, _, ends_tripleRow i⟩) finite_startingAt_triples c
  refine ⟨y, k, hy, hF, fun i => ?_⟩
  obtain ⟨s, hs, h⟩ := hR _ ⟨i, rfl⟩
  rw [sum_tripleRow i fun j => ((y j : ℕ) : ℤ)] at h
  exact ⟨s, hs, by exact_mod_cast h⟩

/-! ### Finite image partition regular matrices are centrally image partition regular

A colouring by orders of magnitude, applied to one monochromatic image, gives vectors
`g₁, g₂, … ≥ 0` for which the columns `B g₁, B g₂, …` form a first entries matrix with all
first entries equal to one (`exists_lead`).  An idempotent argument then places all rows of such
a matrix in any given central set (`first_entries`). -/

/-- A finite rational matrix. -/
structure FinMat where
  u : ℕ
  v : ℕ
  B : Fin u → Fin v → ℚ

/-- `B` has an image with all entries in `S`, for some input of positive integers. -/
def FinMat.HasImageIn (M : FinMat) (S : Set ℕ+) : Prop :=
  ∃ x : Fin M.v → ℕ+, ∀ i, ∃ s ∈ S, ((s : ℕ) : ℚ) = ∑ j, M.B i j * ((x j : ℕ) : ℚ)

/-- Image partition regularity. -/
def FinMat.IPR (M : FinMat) : Prop :=
  ∀ (r : ℕ) (c : ℕ+ → Fin r), ∃ k, M.HasImageIn {s | c s = k}

/-- Nonnegative solutions can be taken with linearly independent support. -/
lemma caratheodory {ι κ : Type*} [Fintype κ] [DecidableEq κ] (R : Finset ι) (B : ι → κ → ℚ)
    (z : κ → ℚ) (hz : ∀ c, 0 ≤ z c) :
    ∃ (S : Finset κ) (z' : κ → ℚ), (∀ c, 0 ≤ z' c) ∧ (∀ c ∉ S, z' c = 0) ∧
      (∀ i ∈ R, ∑ c, B i c * z' c = ∑ c, B i c * z c) ∧
      LinearIndependent ℚ (fun (c : S) (i : R) => B i c) := by
  suffices H : ∀ (S : Finset κ) (z : κ → ℚ), (∀ c, 0 ≤ z c) → (∀ c ∉ S, z c = 0) →
      ∃ (S : Finset κ) (z' : κ → ℚ), (∀ c, 0 ≤ z' c) ∧ (∀ c ∉ S, z' c = 0) ∧
        (∀ i ∈ R, ∑ c, B i c * z' c = ∑ c, B i c * z c) ∧
        LinearIndependent ℚ (fun (c : S) (i : R) => B i c) by
    exact H univ z hz fun c hc => absurd (mem_univ c) hc
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    intro z hz hS
    by_cases hli : LinearIndependent ℚ (fun (c : S) (i : R) => B i c)
    · exact ⟨S, z, hz, hS, fun _ _ => rfl, hli⟩
    obtain ⟨g, hg, c0, hc0⟩ := Fintype.not_linearIndependent_iff.1 hli
    set f : κ → ℚ := fun c => if hc : c ∈ S then g ⟨c, hc⟩ else 0 with hf
    have hfS : ∀ c ∉ S, f c = 0 := fun c hc => dite_eq_right hc
    have hfdep : ∀ i ∈ R, ∑ c, B i c * f c = 0 := by
      intro i hi
      have h1 := congrFun hg ⟨i, hi⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
      rw [← sum_subset (subset_univ S) (fun c _ hc => by rw [hfS c hc, mul_zero]),
        ← sum_coe_sort S, ← h1]
      refine sum_congr rfl fun c _ => ?_
      simp [hf, mul_comm]
    -- we may assume some coefficient is positive
    obtain ⟨f', hf'S, hf'dep, hpos⟩ : ∃ f' : κ → ℚ, (∀ c ∉ S, f' c = 0) ∧
        (∀ i ∈ R, ∑ c, B i c * f' c = 0) ∧ ∃ c, 0 < f' c := by
      have hfc0 : f c0 = g c0 := by simp [hf]
      rcases lt_or_gt_of_ne hc0 with h | h
      · refine ⟨-f, fun c hc => by simp [hfS c hc], fun i hi => ?_, c0, ?_⟩
        · simp [mul_neg, hfdep i hi]
        · simpa [hfc0] using h
      · exact ⟨f, hfS, hfdep, c0, hfc0 ▸ h⟩
    set P := univ.filter fun c => 0 < f' c with hP
    obtain ⟨d, hdP, hd⟩ := P.exists_min_image (fun c => z c / f' c)
      (hpos.imp fun c hc => by simpa [hP] using hc)
    have hd0 : 0 < f' d := by simpa [hP] using hdP
    have hdS : d ∈ S := by
      by_contra h
      exact hd0.ne' (hf'S d h)
    set t := z d / f' d with ht
    have ht0 : 0 ≤ t := div_nonneg (hz d) hd0.le
    set z1 : κ → ℚ := fun c => z c - t * f' c with hz1
    have hz1nn : ∀ c, 0 ≤ z1 c := by
      intro c
      by_cases h : 0 < f' c
      · have := hd c (by simpa [hP] using h)
        rw [le_div_iff₀ h] at this
        simp only [hz1]
        linarith
      · have := mul_nonpos_of_nonneg_of_nonpos ht0 (not_lt.1 h)
        simp only [hz1]
        linarith [hz c]
    have hz1S : ∀ c ∉ S.erase d, z1 c = 0 := by
      intro c hc
      by_cases hcd : c = d
      · subst hcd
        simp only [hz1, ht]
        field_simp
        ring
      · have hcS : c ∉ S := fun h => hc (mem_erase.2 ⟨hcd, h⟩)
        simp [hz1, hS c hcS, hf'S c hcS]
    obtain ⟨S', z', h1, h2, h3, h4⟩ := ih _ (erase_ssubset hdS) z1 hz1nn hz1S
    refine ⟨S', z', h1, h2, fun i hi => ?_, h4⟩
    rw [h3 i hi]
    have : ∑ c, B i c * z1 c = ∑ c, B i c * z c - t * ∑ c, B i c * f' c := by
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun c _ => by simp only [hz1]; ring
    rw [this, hf'dep i hi, mul_zero, sub_zero]

/-- For an independent column set `S`, either the target is attained exactly with nonnegative
coefficients, or nonnegative combinations of these columns stay away from it. -/
lemma gap_indep {u v : ℕ} (B : Fin u → Fin v → ℚ) (R : Finset (Fin u)) (t : Fin u → ℚ)
    (S : Finset (Fin v)) (hS : LinearIndependent ℚ (fun (c : S) (i : R) => B i c)) :
    (∃ g : Fin v → ℚ, (∀ c, 0 ≤ g c) ∧ ∀ i ∈ R, ∑ c, B i c * g c = t i) ∨
    ∃ δ : ℚ, 0 < δ ∧ ∀ z : Fin v → ℚ, (∀ c, 0 ≤ z c) → (∀ c ∉ S, z c = 0) →
      ¬ ∀ i ∈ R, |∑ c, B i c * z c - t i| ≤ δ := by
  classical
  set f : (S → ℚ) →ₗ[ℚ] (R → ℚ) :=
    Fintype.linearCombination ℚ (fun (c : S) (i : R) => B i c) with hf
  have hfapp : ∀ (w : S → ℚ) (i : R), f w i = ∑ c : S, B i c * w c := by
    intro w i
    simp [hf, Fintype.linearCombination_apply, mul_comm]
  have hker : LinearMap.ker f = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro w hw
    rw [hf, Fintype.linearCombination_apply] at hw
    exact funext (Fintype.linearIndependent_iff.1 hS w hw)
  obtain ⟨L, hL⟩ := f.exists_leftInverse_of_injective hker
  have hLf : ∀ w, L (f w) = w := fun w => by
    have := LinearMap.congr_fun hL w
    simpa using this
  set τ : R → ℚ := fun i => t i with hτ
  set g0 := L τ with hg0
  set g : Fin v → ℚ := fun c => if hc : c ∈ S then g0 ⟨c, hc⟩ else 0 with hg
  have hrestrict : ∀ (z : Fin v → ℚ), (∀ c ∉ S, z c = 0) → ∀ i : R,
      ∑ c, B i c * z c = f (fun c => z c) i := by
    intro z hz i
    rw [hfapp, sum_coe_sort S (fun c => B i c * z c)]
    exact (sum_subset (subset_univ S) fun c _ hc => by rw [hz c hc, mul_zero]).symm
  have hgS : (fun c : S => g c) = g0 := funext fun c => by simp [hg]
  have hgi : ∀ i : R, ∑ c, B i c * g c = f g0 i := fun i => by
    rw [hrestrict g (fun c hc => dite_eq_right hc) i, hgS]
  by_cases hgood : (∀ c, 0 ≤ g0 c) ∧ ∀ i : R, f g0 i = t i
  · refine Or.inl ⟨g, fun c => ?_, fun i hi => (hgi ⟨i, hi⟩).trans (hgood.2 ⟨i, hi⟩)⟩
    simp only [hg]
    split_ifs
    exacts [hgood.1 _, le_rfl]
  refine Or.inr ?_
  set K : ℚ := ∑ i : R, ∑ c : S, |L (Pi.single i 1) c| with hK
  have hK0 : 0 ≤ K := sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  have hLbound : ∀ (d : R → ℚ) (δ : ℚ), 0 ≤ δ → (∀ i, |d i| ≤ δ) → ∀ c, |L d c| ≤ K * δ := by
    intro d δ hδ hd c
    have h1 : L d c = ∑ i, d i * L (Pi.single i 1) c := by
      conv_lhs => rw [pi_eq_sum_univ' d]
      simp [map_sum, Finset.sum_apply]
    rw [h1, hK, sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [abs_mul, mul_comm]
    exact mul_le_mul (single_le_sum (f := fun c => |L (Pi.single i 1) c|)
      (fun _ _ => abs_nonneg _) (mem_univ c)) (hd i) (abs_nonneg _)
      (sum_nonneg fun _ _ => abs_nonneg _)
  set M : ℚ := ∑ i : R, ∑ c : S, |B i c| with hM
  have hM0 : 0 ≤ M := sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  set D : ℚ := 1 + K + M * K with hD
  have hD0 : 0 < D := by
    have := mul_nonneg hM0 hK0
    linarith
  -- size of the violation
  obtain ⟨d, hd0, hd⟩ : ∃ d : ℚ, 0 < d ∧ ((∃ c, g0 c ≤ -d) ∨ ∃ i : R, d ≤ |f g0 i - t i|) := by
    rcases not_and_or.1 hgood with h | h
    · obtain ⟨c, hc⟩ := not_forall.1 h
      exact ⟨-g0 c, neg_pos.2 (not_le.1 hc), Or.inl ⟨c, (neg_neg _).ge⟩⟩
    · obtain ⟨i, hi⟩ := not_forall.1 h
      exact ⟨_, abs_pos.2 (sub_ne_zero.2 hi), Or.inr ⟨i, le_rfl⟩⟩
  refine ⟨d / (2 * D), div_pos hd0 (mul_pos two_pos hD0), fun z hz0 hzS hclose => ?_⟩
  set δ := d / (2 * D) with hδ
  have hδ0 : 0 < δ := div_pos hd0 (mul_pos two_pos hD0)
  have hδD : δ * D < d := by
    have : δ * D = d / 2 := by
      rw [hδ]
      field_simp
    linarith
  set w : S → ℚ := fun c => z c with hw
  have hdiff : ∀ i, |(f w - τ) i| ≤ δ := by
    intro i
    have := hclose i i.2
    rwa [hrestrict z hzS i] at this
  have hwg : ∀ c, |w c - g0 c| ≤ K * δ := by
    intro c
    have := hLbound _ δ hδ0.le hdiff c
    rwa [map_sub, hLf] at this
  have hKD : K * δ ≤ δ * D := by
    rw [mul_comm K]
    refine mul_le_mul_of_nonneg_left ?_ hδ0.le
    have := mul_nonneg hM0 hK0
    linarith
  rcases hd with ⟨c, hc⟩ | ⟨i, hi⟩
  · have h1 := (abs_le.1 (hwg c)).2
    have h2 : 0 ≤ w c := hz0 _
    linarith
  · have h1 : |f (w - g0) i| ≤ M * (K * δ) := by
      rw [hfapp, hM]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      refine le_trans (sum_le_sum (g := fun c : S => |B i c| * (K * δ)) fun c _ => ?_) ?_
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hwg c) (abs_nonneg _)
      · rw [← sum_mul]
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hK0 hδ0.le)
        exact single_le_sum (f := fun i : R => ∑ c : S, |B i c|)
          (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ i)
    have h2 : f g0 i - t i = (f w - τ) i - f (w - g0) i := by
      rw [map_sub]
      simp only [Pi.sub_apply, hτ]
      ring
    have h3 : |f g0 i - t i| ≤ δ + M * (K * δ) := by
      rw [h2]
      exact (abs_sub _ _).trans (add_le_add (hdiff i) h1)
    have h4 : δ + M * (K * δ) ≤ δ * D := by
      have := mul_nonneg hδ0.le hK0
      have e : δ * D = δ + M * (K * δ) + δ * K := by rw [hD]; ring
      linarith
    linarith

/-- A uniform gap over all row sets and all targets from a finite family. -/
lemma gap {u v : ℕ} (B : Fin u → Fin v → ℚ) :
    ∃ δ : ℚ, 0 < δ ∧ ∀ R J : Finset (Fin u),
      (∃ z : Fin v → ℚ, (∀ c, 0 ≤ z c) ∧
        ∀ i ∈ R, |∑ c, B i c * z c - (if i ∈ J then 1 else 0)| ≤ δ) →
      ∃ g : Fin v → ℚ, (∀ c, 0 ≤ g c) ∧ ∀ i ∈ R, ∑ c, B i c * g c = if i ∈ J then 1 else 0 := by
  classical
  have key : ∀ q : Finset (Fin u) × Finset (Fin u) × Finset (Fin v), ∃ δ : ℚ, 0 < δ ∧
      (LinearIndependent ℚ (fun (c : q.2.2) (i : q.1) => B i c) →
      (∃ z : Fin v → ℚ, (∀ c, 0 ≤ z c) ∧ (∀ c ∉ q.2.2, z c = 0) ∧
        ∀ i ∈ q.1, |∑ c, B i c * z c - (if i ∈ q.2.1 then 1 else 0)| ≤ δ) →
      ∃ g : Fin v → ℚ, (∀ c, 0 ≤ g c) ∧
        ∀ i ∈ q.1, ∑ c, B i c * g c = if i ∈ q.2.1 then 1 else 0) := by
    rintro ⟨R, J, S⟩
    by_cases hS : LinearIndependent ℚ (fun (c : S) (i : R) => B i c)
    · rcases gap_indep B R (fun i => if i ∈ J then 1 else 0) S hS with h | ⟨δ, hδ, h⟩
      · exact ⟨1, one_pos, fun _ _ => h⟩
      · exact ⟨δ, hδ, fun _ ⟨z, h1, h2, h3⟩ => absurd h3 (h z h1 h2)⟩
    · exact ⟨1, one_pos, fun h => absurd h hS⟩
  choose δ hδ hkey using key
  refine ⟨univ.inf' univ_nonempty δ, ?_, fun R J ⟨z, hz, hclose⟩ => ?_⟩
  · rw [lt_inf'_iff]
    exact fun q _ => hδ q
  obtain ⟨S, z', h1, h2, h3, h4⟩ := caratheodory R B z hz
  refine hkey (R, J, S) h4 ⟨z', h1, h2, fun i hi => ?_⟩
  rw [h3 i hi]
  exact (hclose i hi).trans (inf'_le _ (mem_univ _))

/-- A finite colouring separating magnitudes: two numbers of one colour are nearly equal or
very far apart. -/
lemma magnitude_colouring (δ : ℝ) (hδ : 0 < δ) :
    ∃ (r : ℕ) (c : ℕ+ → Fin r), ∀ a b : ℕ+, c a = c b → ((a : ℕ) : ℝ) ≤ (b : ℕ) →
      (1 - δ) * (b : ℕ) ≤ (a : ℕ) ∨ ((a : ℕ) : ℝ) ≤ δ * (b : ℕ) := by
  set T : ℕ := ⌈1 / (δ * δ)⌉₊ + 2 with hT
  set f : ℕ+ → ℕ := fun n => ⌊Real.log (n : ℕ) / δ⌋₊ with hf
  refine ⟨T, fun n => ⟨f n % T, Nat.mod_lt _ (by lia)⟩, fun a b hab hle => ?_⟩
  have hmod : f a % T = f b % T := by simpa using congrArg Fin.val hab
  have ha : (0 : ℝ) < (a : ℕ) := by exact_mod_cast a.pos
  have hb : (0 : ℝ) < (b : ℕ) := by exact_mod_cast b.pos
  have hlog : ∀ n : ℕ+, 0 ≤ Real.log (n : ℕ) / δ := fun n =>
    div_nonneg (Real.log_natCast_nonneg _) hδ.le
  have hfab : f a ≤ f b := Nat.floor_mono (by
    have := Real.log_le_log ha hle
    gcongr)
  have h1 := Nat.floor_le (hlog a)
  have h2 := Nat.lt_floor_add_one (Real.log (a : ℕ) / δ)
  have h3 := Nat.floor_le (hlog b)
  have h4 := Nat.lt_floor_add_one (Real.log (b : ℕ) / δ)
  change (f a : ℝ) ≤ _ at h1
  change _ < (f a : ℝ) + 1 at h2
  change (f b : ℝ) ≤ _ at h3
  change _ < (f b : ℝ) + 1 at h4
  rw [le_div_iff₀ hδ] at h1 h3
  rw [div_lt_iff₀ hδ] at h2 h4
  have hratio : ((a : ℕ) : ℝ) = (b : ℕ) * Real.exp (Real.log (a : ℕ) - Real.log (b : ℕ)) := by
    rw [Real.exp_sub, Real.exp_log ha, Real.exp_log hb]
    field_simp
  rcases hfab.eq_or_lt with heq | hlt
  · left
    have h5 : -δ ≤ Real.log (a : ℕ) - Real.log (b : ℕ) := by
      rw [heq] at h1
      linarith
    have h6 : 1 - δ ≤ Real.exp (Real.log (a : ℕ) - Real.log (b : ℕ)) := by
      have := Real.add_one_le_exp (-δ)
      linarith [Real.exp_le_exp.2 h5]
    conv_rhs => rw [hratio]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left h6 hb.le
  · right
    have hTle : f a + T ≤ f b := by
      have hdvd : T ∣ f b - f a := (Nat.modEq_iff_dvd' hfab).1 hmod
      have := Nat.le_of_dvd (by lia) hdvd
      lia
    have hTr : (f a : ℝ) + T ≤ f b := by exact_mod_cast hTle
    have hTδ : 1 / δ ≤ ((T : ℝ) - 1) * δ := by
      have h5 : 1 / (δ * δ) ≤ (T : ℝ) - 1 := by
        have := Nat.le_ceil (1 / (δ * δ))
        rw [hT]
        push_cast
        linarith
      calc 1 / δ = 1 / (δ * δ) * δ := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right h5 hδ.le
    have h6 : 1 / δ ≤ Real.log (b : ℕ) - Real.log (a : ℕ) := by
      have := mul_le_mul_of_nonneg_right hTr hδ.le
      nlinarith
    have h7 : Real.exp (Real.log (a : ℕ) - Real.log (b : ℕ)) ≤ δ := by
      have h8 : 1 / δ ≤ Real.exp (1 / δ) := by
        linarith [Real.add_one_le_exp (1 / δ)]
      have h9 : Real.exp (-(1 / δ)) ≤ δ := by
        rw [Real.exp_neg]
        have := inv_anti₀ (one_div_pos.2 hδ) h8
        simpa only [one_div, inv_inv] using this
      exact (Real.exp_le_exp.2 (by linarith)).trans h9
    conv_lhs => rw [hratio]
    rw [mul_comm δ]
    exact mul_le_mul_of_nonneg_left h7 hb.le

/-- The value of row `i` of `B` on the input `g`. -/
def rowVal {u v : ℕ} (B : Fin u → Fin v → ℚ) (g : Fin v → ℚ) (i : Fin u) : ℚ := ∑ c, B i c * g c

/-- `gs` is a first-entries system for the rows `R`: the first vector of `gs` takes the value
`1` or `0` on each row, and the rest is such a system for the rows where it vanishes. -/
def Lead {u v : ℕ} (B : Fin u → Fin v → ℚ) : Finset (Fin u) → List (Fin v → ℚ) → Prop
  | R, [] => R = ∅
  | R, g :: gs => (∀ c, 0 ≤ g c) ∧ (∀ i ∈ R, rowVal B g i = 1 ∨ rowVal B g i = 0) ∧
      Lead B (R.filter fun i => rowVal B g i = 0) gs

/-- An image partition regular matrix has a first-entries system with nonnegative vectors. -/
lemma exists_lead (M : FinMat) (hM : M.IPR) : ∃ gs, Lead M.B univ gs := by
  classical
  obtain ⟨δ, hδ, hgap⟩ := gap M.B
  obtain ⟨r, col, hcol⟩ := magnitude_colouring (δ : ℝ) (by exact_mod_cast hδ)
  obtain ⟨k, x, hx⟩ := hM r col
  choose y hy hyv using hx
  have main : ∀ R : Finset (Fin M.u), ∃ gs, Lead M.B R gs := by
    intro R
    induction R using Finset.strongInduction with
    | H R ih =>
      rcases R.eq_empty_or_nonempty with rfl | hR
      · exact ⟨[], rfl⟩
      obtain ⟨i0, hi0, hmax⟩ := R.exists_max_image (fun i => ((y i : ℕ) : ℚ)) hR
      set N : ℚ := ((y i0 : ℕ) : ℚ) with hN
      have hN0 : 0 < N := by
        rw [hN]
        exact_mod_cast (y i0).pos
      set J := R.filter fun i => (1 - δ) * N ≤ ((y i : ℕ) : ℚ) with hJ
      have hi0J : i0 ∈ J := by
        refine mem_filter.2 ⟨hi0, ?_⟩
        rw [← hN]
        nlinarith
      have hsmall : ∀ i ∈ R, i ∉ J → ((y i : ℕ) : ℚ) ≤ δ * N := by
        intro i hi hiJ
        have hle : (((y i : ℕ) : ℚ)) ≤ N := hmax i hi
        have h1 := hcol (y i) (y i0) ((hy i).trans (hy i0).symm) (by
          have h2 : (y i : ℕ) ≤ (y i0 : ℕ) := by
            rw [hN] at hle
            exact_mod_cast hle
          exact_mod_cast h2)
        rcases h1 with h1 | h1
        · refine absurd (mem_filter.2 ⟨hi, ?_⟩) hiJ
          rw [hN]
          exact_mod_cast h1
        · rw [hN]
          exact_mod_cast h1
      obtain ⟨g, hg0, hg⟩ := hgap R J ⟨fun c => ((x c : ℕ) : ℚ) / N,
        fun c => div_nonneg (Nat.cast_nonneg _) hN0.le, fun i hi => by
          have e : ∑ c, M.B i c * (((x c : ℕ) : ℚ) / N) = ((y i : ℕ) : ℚ) / N := by
            rw [hyv i, sum_div]
            exact sum_congr rfl fun c _ => (mul_div_assoc _ _ _).symm
          rw [e, abs_le]
          have hle : (((y i : ℕ) : ℚ)) ≤ N := hmax i hi
          have h0 : (0 : ℚ) ≤ ((y i : ℕ) : ℚ) := Nat.cast_nonneg _
          have h1 : ((y i : ℕ) : ℚ) / N ≤ 1 := (div_le_one hN0).2 hle
          split_ifs with hiJ
          · have h2 : 1 - δ ≤ ((y i : ℕ) : ℚ) / N := (le_div_iff₀ hN0).2 (mem_filter.1 hiJ).2
            exact ⟨by linarith, by linarith⟩
          · have h2 : ((y i : ℕ) : ℚ) / N ≤ δ := (div_le_iff₀ hN0).2 (hsmall i hi hiJ)
            have h3 : 0 ≤ ((y i : ℕ) : ℚ) / N := div_nonneg h0 hN0.le
            exact ⟨by linarith, by linarith⟩⟩
      have hval : ∀ i ∈ R, rowVal M.B g i = if i ∈ J then 1 else 0 := hg
      have hsub : (R.filter fun i => rowVal M.B g i = 0) ⊂ R := by
        refine filter_ssubset.2 ⟨i0, hi0, ?_⟩
        rw [hval i0 hi0, ite_eq_left hi0J]
        exact one_ne_zero
      obtain ⟨gs, hgs⟩ := ih _ hsub
      refine ⟨g :: gs, hg0, fun i hi => ?_, hgs⟩
      rw [hval i hi]
      split_ifs
      exacts [Or.inl rfl, Or.inr rfl]
  exact main univ

lemma dvd_of_good {e : Ultrafilter ℤ} (he : IsGood e) (N : ℕ) [NeZero N] :
    ∀ᶠ z in (e : Filter ℤ), (N : ℤ) ∣ z := by
  set f : ℤ →ₙ+ ZMod N := (Int.castAddHom (ZMod N)).toAddHom with hf
  obtain ⟨r, hr⟩ := (e.map f).eq_pure_of_finite
  have h1 : e.map f + e.map f = e.map f := by rw [← map_add', he.idem]
  rw [hr] at h1
  have h2 : ∀ᶠ z in ((pure r + pure r : Ultrafilter (ZMod N)) : Filter (ZMod N)), z = r + r := by
    rw [ev_add]
    simp
  rw [h1] at h2
  have h3 : r = r + r := h2
  have h4 : r = 0 := by simpa using h3
  have h5 : ∀ᶠ z in (e.map f : Filter (ZMod N)), z = 0 := by
    rw [hr, h4]
    exact rfl
  rw [Ultrafilter.coe_map, eventually_map] at h5
  exact h5.mono fun z hz => (ZMod.intCast_zmod_eq_zero_iff_dvd z N).1 hz

/-- The integer linear form with coefficients `a`. -/
def intRow {v : ℕ} (a : Fin v → ℤ) : (Fin v → ℤ) →+ ℤ where
  toFun w := ∑ j, a j * w j
  map_zero' := by simp
  map_add' x y := by simp [mul_add, sum_add_distrib]

/-- The first entries theorem, in the form used here: if `D * B = A` is an integer matrix and
`B` has the first-entries system `gs` on the rows `R`, then there is one ultrafilter on positive
integer vectors `w` under which every row of `R` is distributed like `e`. -/
lemma first_entries {e : Ultrafilter ℤ} (he : IsGood e) {u v : ℕ} (B : Fin u → Fin v → ℚ)
    (D : ℕ) (hD : 0 < D) (A : Fin u → Fin v → ℤ) (hA : ∀ i j, (A i j : ℚ) = D * B i j) :
    ∀ (gs : List (Fin v → ℚ)) (R : Finset (Fin u)), Lead B R gs →
      ∃ q : Ultrafilter (Fin v → ℤ), (∀ᶠ w in (q : Filter (Fin v → ℤ)), ∀ j, 0 < w j) ∧
        ∀ i ∈ R, q.map (intRow (A i)) = e := by
  classical
  intro gs
  induction gs with
  | nil =>
    intro R hR
    change R = ∅ at hR
    subst hR
    refine ⟨e.map (fun z _ => z), ?_, fun i hi => absurd hi (notMem_empty i)⟩
    rw [Ultrafilter.coe_map, eventually_map]
    exact (he.large 0).mono fun z hz _ => hz
  | cons g gs ih =>
    rintro R ⟨hg0, hg01, hlead⟩
    obtain ⟨q', hq'pos, hq'⟩ := ih _ hlead
    -- an integer vector `h = (N / D) • g`
    set d : ℕ := ∏ j, (g j).den with hd
    have hd0 : 0 < d := prod_pos fun j _ => (g j).den_pos
    set N : ℕ := D * d with hN
    have : NeZero N := ⟨(Nat.mul_pos hD hd0).ne'⟩
    have hint : ∀ j, ∃ n : ℤ, (n : ℚ) = d * g j ∧ 0 ≤ n := by
      intro j
      obtain ⟨c, hc⟩ : (g j).den ∣ d := dvd_prod_of_mem (fun j => (g j).den) (mem_univ j)
      refine ⟨c * (g j).num, ?_, mul_nonneg (Int.natCast_nonneg c) (Rat.num_nonneg.2 (hg0 j))⟩
      rw [hc]
      push_cast
      rw [← Rat.mul_den_eq_num (g j)]
      ring
    choose h hh hh0 using hint
    set E : Ultrafilter (Fin v → ℤ) := e.map (fun z j => (z / N) * h j) with hE
    have hNz := dvd_of_good he N
    have hErow : ∀ i ∈ R, E.map (intRow (A i)) = if rowVal B g i = 1 then e else pure 0 := by
      intro i hi
      have hAh : ∑ j, ((A i j : ℚ)) * (h j : ℚ) = N * rowVal B g i := by
        rw [rowVal, mul_sum]
        refine sum_congr rfl fun j _ => ?_
        rw [hA, hh, hN]
        push_cast
        ring
      rw [hE, Ultrafilter.map_map]
      split_ifs with h1
      · rw [h1, mul_one] at hAh
        have hAh' : ∑ j, A i j * h j = N := by exact_mod_cast hAh
        refine Ultrafilter.coe_inj.mp <| Filter.ext' fun P => ?_
        rw [Ultrafilter.coe_map, eventually_map]
        refine eventually_congr (hNz.mono fun z hz => ?_)
        have : (intRow (A i) ∘ fun z j => (z / (N : ℤ)) * h j) z = z := by
          change ∑ j, A i j * ((z / (N : ℤ)) * h j) = z
          simp only [mul_left_comm _ (z / (N : ℤ))]
          rw [← mul_sum, hAh', Int.ediv_mul_cancel hz]
        rw [this]
      · have h0 : rowVal B g i = 0 := (hg01 i hi).resolve_left h1
        rw [h0, mul_zero] at hAh
        have hAh' : ∑ j, A i j * h j = 0 := by exact_mod_cast hAh
        have : (intRow (A i) ∘ fun z j => (z / (N : ℤ)) * h j) = fun _ => (0 : ℤ) := by
          funext z
          change ∑ j, A i j * ((z / (N : ℤ)) * h j) = 0
          simp only [mul_left_comm _ (z / (N : ℤ))]
          rw [← mul_sum, hAh', mul_zero]
        rw [this, map_zero']
    have hEnn : ∀ᶠ w in (E : Filter (Fin v → ℤ)), ∀ j, 0 ≤ w j := by
      rw [hE, Ultrafilter.coe_map, eventually_map]
      exact (he.large 0).mono fun z hz j =>
        mul_nonneg (Int.ediv_nonneg hz.le (Int.natCast_nonneg _)) (hh0 j)
    set R' := R.filter fun i => rowVal B g i = 0 with hR'
    set T : Set (Ultrafilter (Fin v → ℤ)) :=
      {q | (∀ᶠ w in (q : Filter (Fin v → ℤ)), ∀ j, 0 < w j) ∧
        ∀ i ∈ R', q.map (intRow (A i)) = e} with hT
    have hmap : ∀ (i : Fin u) (p q : Ultrafilter (Fin v → ℤ)),
        (p + q).map (intRow (A i)) = p.map (intRow (A i)) + q.map (intRow (A i)) :=
      fun i p q => map_add' (intRow (A i)).toAddHom p q
    have hpos_add : ∀ p q : Ultrafilter (Fin v → ℤ),
        (∀ᶠ w in (p : Filter (Fin v → ℤ)), ∀ j, 0 ≤ w j) →
        (∀ᶠ w in (q : Filter (Fin v → ℤ)), ∀ j, 0 ≤ w j) →
        ((∀ᶠ w in (p : Filter (Fin v → ℤ)), ∀ j, 0 < w j) ∨
          (∀ᶠ w in (q : Filter (Fin v → ℤ)), ∀ j, 0 < w j)) →
        ∀ᶠ w in ((p + q : Ultrafilter _) : Filter (Fin v → ℤ)), ∀ j, 0 < w j := by
      intro p q hp hq hor
      rw [ev_add]
      rcases hor with h1 | h1
      · filter_upwards [h1] with a ha
        filter_upwards [hq] with b hb
        exact fun j => add_pos_of_pos_of_nonneg (ha j) (hb j)
      · filter_upwards [hp] with a ha
        filter_upwards [h1] with b hb
        exact fun j => add_pos_of_nonneg_of_pos (ha j) (hb j)
    have hnn : ∀ q ∈ T, ∀ᶠ w in (q : Filter (Fin v → ℤ)), ∀ j, 0 ≤ w j :=
      fun q hq => hq.1.mono fun w hw j => (hw j).le
    have hTadd : ∀ p ∈ T, ∀ q ∈ T, p + q ∈ T := by
      intro p hp q hq
      refine ⟨hpos_add p q (hnn p hp) (hnn q hq) (Or.inl hp.1), fun i hi => ?_⟩
      rw [hmap, hp.2 i hi, hq.2 i hi, he.idem]
    have hErow0 : ∀ i ∈ R', E.map (intRow (A i)) = pure 0 := by
      intro i hi
      have h1 := mem_filter.1 hi
      rw [hErow i h1.1, ite_eq_right (by rw [h1.2]; exact zero_ne_one)]
    have hET : ∀ q ∈ T, E + q ∈ T ∧ q + E ∈ T := by
      intro q hq
      refine ⟨⟨hpos_add E q hEnn (hnn q hq) (Or.inr hq.1), fun i hi => ?_⟩,
        ⟨hpos_add q E (hnn q hq) hEnn (Or.inl hq.1), fun i hi => ?_⟩⟩
      · rw [hmap, hErow0 i hi, pure_zero_add, hq.2 i hi]
      · rw [hmap, hErow0 i hi, add_pure_zero, hq.2 i hi]
    have hTclosed : IsClosed T := by
      have : T = {q : Ultrafilter (Fin v → ℤ) | {w : Fin v → ℤ | ∀ j, 0 < w j} ∈ q} ∩
          ⋂ i ∈ R', (Ultrafilter.map (intRow (A i))) ⁻¹' {e} := by
        ext q
        simp only [hT, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage,
          Set.mem_singleton_iff]
        rfl
      rw [this]
      exact (ultrafilter_isClosed_basic _).inter
        (isClosed_biInter fun i _ => isClosed_singleton.preimage (continuous_map' _))
    have hq'T : q' ∈ T := ⟨hq'pos, hq'⟩
    -- the rows of `R` that receive their first entry now
    set J := R.filter fun i => rowVal B g i = 1 with hJ
    set Φ : Ultrafilter (Fin v → ℤ) → (J → Ultrafilter ℤ) :=
      fun q i => q.map (intRow (A i)) with hΦ
    have hΦc : Continuous Φ := continuous_pi fun i => continuous_map' _
    set ee : J → Ultrafilter ℤ := fun _ => e with hee
    set S : Set (J → Ultrafilter ℤ) := (fun φ => φ + ee) '' (Φ '' T) with hS
    have haddc : ∀ r : J → Ultrafilter ℤ, Continuous fun φ : J → Ultrafilter ℤ => φ + r :=
      fun r => continuous_pi fun i =>
        (Ultrafilter.continuous_add_left (r i)).comp (continuous_apply i)
    have hΦadd : ∀ p q, Φ (p + q) = Φ p + Φ q := fun p q => funext fun i => hmap _ _ _
    have hΦE : Φ E = ee := by
      funext i
      have h1 := mem_filter.1 i.2
      simp only [hΦ, hee]
      rw [hErow _ h1.1, ite_eq_left h1.2]
    have hScomp : IsCompact S := (hTclosed.isCompact.image hΦc).image (haddc ee)
    have hSne : S.Nonempty := ((Set.nonempty_of_mem hq'T).image Φ).image _
    have hSadd : ∀ φ ∈ S, ∀ ψ ∈ S, φ + ψ ∈ S := by
      rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩ _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      refine ⟨Φ (p + E + q), ⟨_, hTadd _ (hET p hp).2 q hq, rfl⟩, ?_⟩
      change Φ (p + E + q) + ee = Φ p + ee + (Φ q + ee)
      rw [hΦadd, hΦadd, hΦE]
      simp only [add_assoc]
    obtain ⟨m, hm, hmm⟩ := exists_idempotent_in_compact_add_subsemigroup haddc S hSne hScomp hSadd
    obtain ⟨_, ⟨q1, hq1, rfl⟩, rfl⟩ := hm
    set q2 := q1 + E with hq2
    have hq2T : q2 ∈ T := (hET q1 hq1).2
    have hm2 : Φ q1 + ee = Φ q2 := by rw [hq2, hΦadd, hΦE]
    have hfinal : Φ (E + q2) = ee := by
      rw [hΦadd, hΦE]
      funext i
      have h1 : Φ q2 i + Φ q2 i = Φ q2 i := by
        have := congrFun hmm i
        change (Φ q1 + ee) i + (Φ q1 + ee) i = (Φ q1 + ee) i at this
        rwa [hm2] at this
      have h2 : Φ q2 i + e = Φ q2 i := by
        rw [← hm2]
        change Φ q1 i + e + e = Φ q1 i + e
        rw [add_assoc, he.idem]
      exact he.add_left h1 h2
    have hmem := (hET q2 hq2T).1
    refine ⟨E + q2, hmem.1, fun i hi => ?_⟩
    rcases hg01 i hi with h1 | h1
    · exact congrFun hfinal ⟨i, mem_filter.2 ⟨hi, h1⟩⟩
    · exact hmem.2 i (mem_filter.2 ⟨hi, h1⟩)

/-- A finite image partition regular matrix has an image in every member of a minimal
idempotent of `βℤ`. -/
lemma image_in_good (M : FinMat) (hM : M.IPR) {e : Ultrafilter ℤ} (he : IsGood e) {G : Set ℤ}
    (hG : G ∈ e) :
    ∃ x : Fin M.v → ℕ+, ∀ i, ∃ z ∈ G, (z : ℚ) = ∑ j, M.B i j * ((x j : ℕ) : ℚ) := by
  set D : ℕ := ∏ i, ∏ j, (M.B i j).den with hD
  have hD0 : 0 < D := prod_pos fun i _ => prod_pos fun j _ => (M.B i j).den_pos
  have hint : ∀ i j, ∃ a : ℤ, (a : ℚ) = D * M.B i j := by
    intro i j
    obtain ⟨c, hc⟩ : (M.B i j).den ∣ D :=
      (dvd_prod_of_mem (fun j => (M.B i j).den) (mem_univ j)).trans
        (dvd_prod_of_mem (fun i => ∏ j, (M.B i j).den) (mem_univ i))
    refine ⟨c * (M.B i j).num, ?_⟩
    rw [hc]
    push_cast
    rw [← Rat.mul_den_eq_num (M.B i j)]
    ring
  choose A hA using hint
  obtain ⟨gs, hgs⟩ := exists_lead M hM
  obtain ⟨q, hqpos, hq⟩ := first_entries he M.B D hD0 A hA gs univ hgs
  have hrows : ∀ᶠ w in (q : Filter (Fin M.v → ℤ)), ∀ i, intRow (A i) w ∈ G := by
    rw [eventually_all]
    intro i
    have h1 : ∀ᶠ z in (q.map (intRow (A i)) : Filter ℤ), z ∈ G := by
      rw [hq i (mem_univ i)]
      exact hG
    rwa [Ultrafilter.coe_map, eventually_map] at h1
  obtain ⟨w, hwpos, hw⟩ := (hqpos.and hrows).exists
  refine ⟨fun j => ⟨D * (w j).toNat, Nat.mul_pos hD0 (by have := hwpos j; lia)⟩,
    fun i => ⟨_, hw i, ?_⟩⟩
  change ((∑ j, A i j * w j : ℤ) : ℚ) = _
  simp only [PNat.mk_coe]
  push_cast
  refine sum_congr rfl fun j _ => ?_
  have h1 : (((w j).toNat : ℕ) : ℚ) = (w j : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg (hwpos j).le
  rw [hA, h1]
  ring

/-- Every finite image partition regular rational matrix is centrally image partition regular. -/
theorem ipr_central (M : FinMat) (hM : M.IPR) {C : Set ℕ+} (hC : IsCentral C) :
    M.HasImageIn C := by
  obtain ⟨e, he, hCe⟩ := central_int hC
  obtain ⟨x, hx⟩ := image_in_good M hM he hCe
  refine ⟨x, fun i => ?_⟩
  obtain ⟨z, hz, h⟩ := hx i
  obtain ⟨s, hs, rfl⟩ := exists_of_mem_cast hz
  exact ⟨s, hs, by rw [← h]; norm_cast⟩

/-! ### Infinite matrices and the Deuber–Hindman matrix

A matrix with row type `R` and column type `K` is a function `R → (K →₀ ℚ)`: every row has
finitely many nonzero entries. -/

section Infinite

variable {R R' K K' : Type*}

/-- The entry of `A x` in row `r`. -/
def val (A : R → (K →₀ ℚ)) (x : K → ℕ+) (r : R) : ℚ :=
  (A r).sum fun k q => q * ((x k : ℕ) : ℚ)

/-- Image partition regularity: every finite colouring of `ℕ+` has a colour containing an
image of the matrix. -/
def IPR (A : R → (K →₀ ℚ)) : Prop :=
  ∀ (n : ℕ) (c : ℕ+ → Fin n), ∃ (k : Fin n) (x : K → ℕ+),
    ∀ r, ∃ s : ℕ+, c s = k ∧ ((s : ℕ) : ℚ) = val A x r

/-- Central image partition regularity: every central set contains an image. -/
def CentrallyIPR (A : R → (K →₀ ℚ)) : Prop :=
  ∀ C : Set ℕ+, IsCentral C → ∃ x : K → ℕ+, ∀ r, ∃ s ∈ C, ((s : ℕ) : ℚ) = val A x r

lemma CentrallyIPR.ipr {A : R → (K →₀ ℚ)} (h : CentrallyIPR A) : IPR A := by
  intro n c
  obtain ⟨k, hk⟩ := exists_central_colour c
  obtain ⟨x, hx⟩ := h _ hk
  exact ⟨k, x, hx⟩

/-- `A` image dominates `B`: every image of `A` contains an image of `B`. -/
def Dominates (A : R → (K →₀ ℚ)) (B : R' → (K' →₀ ℚ)) : Prop :=
  ∀ x : K → ℕ+, ∃ y : K' → ℕ+, Set.range (val B y) ⊆ Set.range (val A x)

/-- `A` is image maximal: it is image partition regular, and it image dominates each image
partition regular matrix obtained from it by adjoining rows, on the same columns. -/
def ImageMaximal {R K : Type} (A : R → (K →₀ ℚ)) : Prop :=
  IPR A ∧ ∀ (R' : Type) (F : R' → (K →₀ ℚ)), IPR (Sum.elim A F) → Dominates A (Sum.elim A F)

lemma val_sum {ι : Type*} (s : Finset ι) (f : ι → (K →₀ ℚ)) (x : K → ℕ+) :
    ((∑ i ∈ s, f i).sum fun k q => q * ((x k : ℕ) : ℚ))
      = ∑ i ∈ s, (f i).sum fun k q => q * ((x k : ℕ) : ℚ) :=
  (Finsupp.sum_finsetSum_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)).symm

lemma val_single (k : K) (q : ℚ) (x : K → ℕ+) :
    ((Finsupp.single k q).sum fun k q => q * ((x k : ℕ) : ℚ)) = q * ((x k : ℕ) : ℚ) :=
  Finsupp.sum_single_index (zero_mul _)

lemma val_add (f g : K →₀ ℚ) (x : K → ℕ+) :
    ((f + g).sum fun k q => q * ((x k : ℕ) : ℚ))
      = (f.sum fun k q => q * ((x k : ℕ) : ℚ)) + g.sum fun k q => q * ((x k : ℕ) : ℚ) :=
  Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

end Infinite

/-- The finite sums matrix: its rows are all nonzero `0`/`1` vectors of length `n`. -/
noncomputable def finSums (n : ℕ) : FinMat where
  u := Fintype.card {S : Finset (Fin n) // S.Nonempty}
  v := n
  B r c := if c ∈ ((Fintype.equivFin {S : Finset (Fin n) // S.Nonempty}).symm r).1 then 1 else 0

lemma finSums_row {n : ℕ} (r : Fin (finSums n).u) (x : Fin n → ℚ) :
    ∑ c, (finSums n).B r c * x c
      = ∑ c ∈ ((Fintype.equivFin {S : Finset (Fin n) // S.Nonempty}).symm r).1, x c := by
  change ∑ c : Fin n, (if c ∈ _ then (1 : ℚ) else 0) * x c = _
  simp only [ite_mul, one_mul, zero_mul]
  rw [sum_ite_mem, univ_inter]

lemma finSums_ipr (n : ℕ) : (finSums n).IPR := by
  intro r col
  obtain ⟨y, k, -, hF, -⟩ := sliding_colouring (∅ : Set (ℕ →₀ ℤ)) (by simp)
    (fun m => (Set.finite_empty).subset fun a ha => ha.1) col
  refine ⟨k, fun c : Fin n => y c, fun i => ?_⟩
  set S := (Fintype.equivFin {S : Finset (Fin n) // S.Nonempty}).symm i with hS
  obtain ⟨s, hs, h⟩ := hF (S.1.map Fin.valEmbedding) (S.2.map)
  refine ⟨s, hs, ?_⟩
  rw [finSums_row i fun c => ((y c : ℕ) : ℚ), h, sum_map]
  push_cast
  rfl

/-- Rows of a matrix that equals a finite sums matrix. -/
lemma rows_of_eq_finSums {M : FinMat} {n : ℕ} (h : M = finSums n) (r : Fin M.u) :
    ∃ S : Finset (Fin M.v), S.Nonempty ∧ ∀ x : Fin M.v → ℚ, ∑ c, M.B r c * x c = ∑ c ∈ S, x c := by
  subst h
  exact ⟨_, ((Fintype.equivFin {S : Finset (Fin n) // S.Nonempty}).symm r).2, finSums_row r⟩

/-- `M` enumerates the finite image partition regular rational matrices (with at least one row
and column; repetitions are allowed). -/
structure IsEnumeration (M : ℕ → FinMat) : Prop where
  ipr : ∀ n, (M n).IPR
  surj : ∀ B : FinMat, B.IPR → 0 < B.u → 0 < B.v → ∃ n, M n = B

lemma exists_enumeration : ∃ M : ℕ → FinMat, IsEnumeration M := by
  have : Countable FinMat := by
    let f : FinMat → Σ u v : ℕ, Fin u → Fin v → ℚ := fun M => ⟨M.u, M.v, M.B⟩
    refine Function.Injective.countable (f := f) ?_
    rintro ⟨u, v, B⟩ ⟨u', v', B'⟩ h
    simp only [f, Sigma.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    simp only [heq_eq_eq, Sigma.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    rw [eq_of_heq h]
  have : Nonempty {B : FinMat // B.IPR} := ⟨⟨finSums 1, finSums_ipr 1⟩⟩
  obtain ⟨f, hf⟩ := exists_surjective_nat {B : FinMat // B.IPR}
  refine ⟨fun n => (f n).1, fun n => (f n).2, fun B hB _ _ => ?_⟩
  obtain ⟨n, hn⟩ := hf ⟨B, hB⟩
  exact ⟨n, congrArg Subtype.val hn⟩

/-- The columns of the Deuber–Hindman matrix: the disjoint union of the columns of the blocks. -/
abbrev DCol (M : ℕ → FinMat) := Σ j : ℕ, Fin (M j).v

/-- The rows of the Deuber–Hindman matrix: a nonempty finite set of blocks and one row of each. -/
abbrev DRow (M : ℕ → FinMat) := Σ F : {F : Finset ℕ // F.Nonempty}, ∀ j : F.1, Fin (M j).u

/-- The Deuber–Hindman matrix of the enumeration `M`. -/
noncomputable def DH (M : ℕ → FinMat) : DRow M → (DCol M →₀ ℚ) := fun r =>
  ∑ j : r.1.1, ∑ c, Finsupp.single ⟨j.1, c⟩ ((M j).B (r.2 j) c)

lemma val_DH (M : ℕ → FinMat) (x : DCol M → ℕ+) (r : DRow M) :
    val (DH M) x r = ∑ j : r.1.1, ∑ c, (M j).B (r.2 j) c * ((x ⟨j.1, c⟩ : ℕ) : ℚ) := by
  rw [val, DH, val_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [val_sum]
  exact sum_congr rfl fun c _ => val_single _ _ _

/-! ### A bounded matrix missing from one image of the Deuber–Hindman matrix -/

/-- The matrix with rows `z i` and `z i + 2 z (i+1) + z (i+2)`. -/
noncomputable def tripleMatrix : ℕ ⊕ ℕ → (ℕ →₀ ℚ) :=
  Sum.elim (fun i => Finsupp.single i 1)
    fun i => Finsupp.single i 1 + Finsupp.single (i + 1) 2 + Finsupp.single (i + 2) 1

lemma val_tripleMatrix_inl (y : ℕ → ℕ+) (i : ℕ) :
    val tripleMatrix y (.inl i) = ((y i : ℕ) : ℚ) := by
  simp [val, tripleMatrix]

lemma val_tripleMatrix_inr (y : ℕ → ℕ+) (i : ℕ) : val tripleMatrix y (.inr i)
    = ((y i : ℕ) : ℚ) + 2 * ((y (i + 1) : ℕ) : ℚ) + ((y (i + 2) : ℕ) : ℚ) := by
  simp only [val, tripleMatrix, Sum.elim_inr, val_add, val_single, one_mul]

/-- The absolute row sums of `tripleMatrix` are at most four. -/
lemma tripleMatrix_row_sum (r : ℕ ⊕ ℕ) : ((tripleMatrix r).sum fun _ q => |q|) ≤ 4 := by
  rcases r with i | i
  · simp [tripleMatrix]
  · have h : ∀ (f g : ℕ →₀ ℚ), (∀ k, 0 ≤ f k) → (∀ k, 0 ≤ g k) →
        ((f + g).sum fun _ q => |q|) = (f.sum fun _ q => |q|) + g.sum fun _ q => |q| := by
      intro f g hf hg
      have e : ∀ p : ℕ →₀ ℚ, (∀ k, 0 ≤ p k) → (p.sum fun _ q => |q|) = p.sum fun _ q => q :=
        fun p hp => sum_congr rfl fun k _ => abs_of_nonneg (hp k)
      rw [e f hf, e g hg, e (f + g) fun k => add_nonneg (hf k) (hg k),
        Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
    have hs : ∀ (a : ℕ) (q : ℚ), 0 ≤ q → ∀ k, 0 ≤ Finsupp.single a q k := by
      intro a q hq k
      rw [Finsupp.single_apply]
      split_ifs
      exacts [hq, le_rfl]
    have h1 := hs i 1 zero_le_one
    have h2 := hs (i + 1) 2 zero_le_two
    have h3 := hs (i + 2) 1 zero_le_one
    change ((Finsupp.single i (1 : ℚ) + Finsupp.single (i + 1) 2 + Finsupp.single (i + 2) 1).sum
      fun _ q => |q|) ≤ 4
    rw [h _ _ (fun k => add_nonneg (h1 k) (h2 k)) h3, h _ _ h1 h2,
      Finsupp.sum_single_index abs_zero, Finsupp.sum_single_index abs_zero,
      Finsupp.sum_single_index abs_zero]
    norm_num

lemma tripleMatrix_centrallyIPR : CentrallyIPR tripleMatrix := by
  intro C hC
  obtain ⟨y, -, hF, hR⟩ := sliding_central (Set.range tripleRow)
    (by rintro _ ⟨i, rfl⟩; exact ⟨_, _, ends_tripleRow i⟩) finite_startingAt_triples hC
  refine ⟨y, fun r => ?_⟩
  rcases r with i | i
  · obtain ⟨s, hs, h⟩ := hF {i} (singleton_nonempty i)
    rw [sum_singleton] at h
    exact ⟨s, hs, by rw [val_tripleMatrix_inl, h]⟩
  · obtain ⟨s, hs, h⟩ := hR _ ⟨i, rfl⟩
    rw [sum_tripleRow i fun j => ((y j : ℕ) : ℤ)] at h
    refine ⟨s, hs, ?_⟩
    rw [val_tripleMatrix_inr]
    exact_mod_cast h

/-- Digits separated by fast growing scales are unique. -/
lemma digits_unique (L m : ℕ → ℕ) (hL : ∀ n, 4 * (∑ r ∈ range n, L r * m r) < L n) :
    ∀ N (a b : ℕ → ℕ), (∀ j < N, a j ≤ 4 * m j) → (∀ j < N, b j ≤ 4 * m j) →
      ∑ j ∈ range N, L j * a j = ∑ j ∈ range N, L j * b j → ∀ j < N, a j = b j := by
  intro N
  induction N with
  | zero => exact fun a b _ _ _ j hj => absurd hj (Nat.not_lt_zero _)
  | succ N ih =>
    intro a b ha hb hab
    have hlt : ∀ c : ℕ → ℕ, (∀ j < N + 1, c j ≤ 4 * m j) → ∑ j ∈ range N, L j * c j < L N := by
      intro c hc
      refine lt_of_le_of_lt ?_ (hL N)
      rw [mul_sum]
      refine sum_le_sum fun j hj => ?_
      rw [mul_left_comm]
      exact Nat.mul_le_mul_left _ (hc j (by have := mem_range.1 hj; lia))
    rw [sum_range_succ, sum_range_succ] at hab
    have h1 := hlt a ha
    have h2 := hlt b hb
    have hL0 : 0 < L N := by lia
    have hN : a N = b N := by
      have e : ∀ x y : ℕ, x < L N → (x + L N * y) / L N = y := fun x y hx => by
        rw [Nat.add_mul_div_left _ _ hL0, Nat.div_eq_of_lt hx, zero_add]
      rw [← e _ (a N) h1, hab, e _ (b N) h2]
    rw [hN] at hab
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · exact ih a b (fun j hj => ha j (by lia)) (fun j hj => hb j (by lia))
        (Nat.add_right_cancel hab) j hj
    · exact hN

/-- A bounded digit sequence whose triples stay in a set without two elements in ratio between
two and four: positive digits occur at index `0` if anywhere, and only finitely often. -/
lemma digit_sequence (T : Finset ℕ) (hT : ∀ a ∈ T, ∀ b ∈ T, 2 * a ≤ b → 4 * a < b)
    (d : ℕ → ℕ) (hd : ∀ i, d i = 0 ∨ d i ∈ T)
    (h3 : ∀ i, d i + 2 * d (i + 1) + d (i + 2) = 0 ∨ d i + 2 * d (i + 1) + d (i + 2) ∈ T) :
    ((∃ i, 0 < d i) → 0 < d 0) ∧ ∃ N, ∀ i, N ≤ i → d i = 0 := by
  have key : ∀ i, 0 < d (i + 1) → d i ≤ d (i + 1) → d (i + 2) ≤ d (i + 1) → False := by
    intro i h0 h1 h2
    have ha : d (i + 1) ∈ T := (hd _).resolve_left h0.ne'
    have hb := (h3 i).resolve_left (by lia)
    have := hT _ ha _ hb (by lia)
    lia
  have hbound : ∀ i, d i ≤ T.sup id := fun i => by
    rcases hd i with h | h
    · simp [h]
    · exact le_sup (f := id) h
  have hfin : (Set.range d).Finite :=
    (Set.finite_Iic (T.sup id)).subset (by rintro _ ⟨i, rfl⟩; exact hbound i)
  constructor
  · rintro ⟨i0, hi0⟩
    obtain ⟨_, ⟨i, rfl⟩, hmax⟩ := hfin.exists_maximalFor id _ (Set.range_nonempty d)
    have hmax' : ∀ l, d l ≤ d i := fun l => by
      rcases le_total (d l) (d i) with h | h
      · exact h
      · exact hmax ⟨l, rfl⟩ h
    rcases i with _ | i
    · exact lt_of_lt_of_le hi0 (hmax' i0)
    · exact (key i (lt_of_lt_of_le hi0 (hmax' i0)) (hmax' _) (hmax' _)).elim
  · by_contra hcon
    push Not at hcon
    set V : Set ℕ := {v | 0 < v ∧ {i | d i = v}.Infinite} with hV
    have hVfin : V.Finite := (Set.finite_Iic (T.sup id)).subset fun v hv => by
      obtain ⟨i, hi⟩ := hv.2.nonempty
      exact hi ▸ hbound i
    have hVne : V.Nonempty := by
      by_contra h
      have hsub : {i | d i ≠ 0}.Finite := by
        refine ((Set.finite_Iic (T.sup id)).biUnion (t := fun v => {i | d i = v ∧ 0 < v})
          fun v _ => ?_).subset fun i hi => ?_
        · by_cases hv : 0 < v
          · have : {i | d i = v}.Finite := by
              by_contra hinf
              exact h ⟨v, hv, hinf⟩
            exact this.subset fun i hi => hi.1
          · exact Set.finite_empty.subset fun i hi => (hv hi.2).elim
        · exact Set.mem_biUnion (x := d i) (hbound i) ⟨rfl, Nat.pos_of_ne_zero hi⟩
      obtain ⟨N, hN⟩ := hsub.bddAbove
      obtain ⟨i, hi, h0⟩ := hcon (N + 1)
      have := hN h0
      lia
    obtain ⟨v, hv, hmax⟩ := hVfin.exists_maximalFor id _ hVne
    have hlarge : {i | v < d i}.Finite := by
      refine ((Set.finite_Ioc v (T.sup id)).biUnion (t := fun u => {i | d i = u})
        fun u hu => ?_).subset fun i hi => ?_
      · by_contra hinf
        have hu' : u ∈ V := ⟨lt_trans hv.1 hu.1, hinf⟩
        exact absurd (hmax hu' hu.1.le) (not_le.2 hu.1)
      · exact Set.mem_biUnion (x := d i) ⟨hi, hbound i⟩ rfl
    obtain ⟨N, hN⟩ := hlarge.bddAbove
    obtain ⟨i, hi, hiN⟩ := hv.2.exists_gt (N + 1)
    obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by lia⟩
    have hle : ∀ l, N < l → d l ≤ v := fun l hl => by
      by_contra h
      have := hN (not_le.1 h)
      lia
    have hdi : d (i + 1) = v := hi
    refine key i (hdi ▸ hv.1) ?_ ?_
    · rw [hdi]; exact hle _ (by lia)
    · rw [hdi]; exact hle _ (by lia)

/-- One image of the Deuber–Hindman matrix contains no image of `tripleMatrix`. -/
lemma exists_image_without_tripleMatrix {M : ℕ → FinMat} (hM : IsEnumeration M) :
    ∃ x : DCol M → ℕ+, ∀ y : ℕ → ℕ+,
      ¬ Set.range (val tripleMatrix y) ⊆ Set.range (val (DH M) x) := by
  classical
  set col : ℕ+ → Fin 3 := fun s => ⟨Nat.log 2 (s : ℕ) % 3, Nat.mod_lt _ (by lia)⟩ with hcol
  have h1 : ∀ j, ∃ (k : Fin 3) (t : Fin (M j).v → ℕ+) (s : Fin (M j).u → ℕ+), ∀ r,
      col (s r) = k ∧ ((s r : ℕ) : ℚ) = ∑ c, (M j).B r c * ((t c : ℕ) : ℚ) := by
    intro j
    obtain ⟨k, t, ht⟩ := hM.ipr j 3 col
    choose s hs hv using ht
    exact ⟨k, t, s, fun r => ⟨hs r, hv r⟩⟩
  choose k t s hts using h1
  set T : ℕ → Finset ℕ := fun j => univ.image fun r => (s j r : ℕ) with hTdef
  have hT : ∀ j, ∀ a ∈ T j, ∀ b ∈ T j, 2 * a ≤ b → 4 * a < b := by
    intro j a ha b hb hab
    obtain ⟨r, -, rfl⟩ := mem_image.1 ha
    obtain ⟨r', -, rfl⟩ := mem_image.1 hb
    by_contra h
    have e : Nat.log 2 (s j r : ℕ) % 3 = Nat.log 2 (s j r' : ℕ) % 3 := by
      have := (hts j r).1.trans (hts j r').1.symm
      simpa [hcol] using congrArg Fin.val this
    have h0 : (s j r : ℕ) ≠ 0 := (s j r).ne_zero
    have e1 := Nat.log_mul_base (b := 2) (by lia) h0
    have e2 := Nat.log_mul_base (b := 2) (by lia) (mul_ne_zero h0 two_ne_zero)
    have m1 := Nat.log_mono_right (b := 2) (show (s j r : ℕ) * 2 ≤ (s j r' : ℕ) by lia)
    have m2 := Nat.log_mono_right (b := 2) (show (s j r' : ℕ) ≤ (s j r : ℕ) * 2 * 2 by lia)
    lia
  set m : ℕ → ℕ := fun j => (T j).sup id with hm
  -- the scales
  set P : ℕ → ℕ := fun n => Nat.rec 0 (fun n p => p + (4 * p + 1) * m n) n with hP
  set L : ℕ → ℕ := fun n => 4 * P n + 1 with hL
  have hPsum : ∀ n, P n = ∑ r ∈ range n, L r * m r := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [sum_range_succ, ← ih]
  have hLgrow : ∀ n, 4 * (∑ r ∈ range n, L r * m r) < L n := fun n => by
    rw [← hPsum]
    exact Nat.lt_succ_self _
  have hL0 : ∀ n, 0 < L n := fun n => Nat.succ_pos _
  set x : DCol M → ℕ+ := fun q => ⟨L q.1 * (t q.1 q.2 : ℕ), Nat.mul_pos (hL0 _) (t _ _).pos⟩
    with hx
  refine ⟨x, fun y hy => ?_⟩
  -- every entry of this image has digits
  have hdig : ∀ q ∈ Set.range (val (DH M) x), ∃ (F : Finset ℕ) (d : ℕ → ℕ),
      (∀ j, d j = 0 ∨ d j ∈ T j) ∧ (∀ j ∉ F, d j = 0) ∧
      ∀ N, F ⊆ range N → q = ((∑ j ∈ range N, L j * d j : ℕ) : ℚ) := by
    rintro _ ⟨⟨⟨F, hF⟩, σ⟩, rfl⟩
    set d : ℕ → ℕ := fun j => if h : j ∈ F then (s j (σ ⟨j, h⟩) : ℕ) else 0 with hd
    refine ⟨F, d, fun j => ?_, fun j hj => dite_eq_right hj, fun N hN => ?_⟩
    · by_cases h : j ∈ F
      · right
        simp only [hd, dite_eq_left h]
        exact mem_image.2 ⟨_, mem_univ _, rfl⟩
      · exact Or.inl (dite_eq_right h)
    have e1 : ∑ j ∈ range N, L j * d j = ∑ j ∈ F, L j * d j :=
      (sum_subset hN fun j _ hj => by rw [show d j = 0 from dite_eq_right hj, mul_zero]).symm
    rw [val_DH, e1, ← sum_coe_sort F]
    push_cast
    refine sum_congr rfl fun j _ => ?_
    have e2 : d j = (s j (σ j) : ℕ) := by simp only [hd, dite_eq_left j.2]
    rw [e2, (hts j (σ j)).2, mul_sum]
    refine sum_congr rfl fun c _ => ?_
    simp only [hx, PNat.mk_coe]
    push_cast
    ring
  choose F u hu hu0 huv using fun i => hdig _ (hy ⟨.inl i, rfl⟩)
  have hz : ∀ i N, F i ⊆ range N → (y i : ℕ) = ∑ j ∈ range N, L j * u i j := by
    intro i N hN
    have := huv i N hN
    rw [val_tripleMatrix_inl] at this
    exact_mod_cast this
  have hum : ∀ i j, u i j ≤ m j := fun i j => by
    rcases hu i j with h | h
    · simp [h]
    · exact le_sup (f := id) h
  have h3 : ∀ i j, u i j + 2 * u (i + 1) j + u (i + 2) j = 0 ∨
      u i j + 2 * u (i + 1) j + u (i + 2) j ∈ T j := by
    intro i j
    obtain ⟨G, w, hw, hw0, hwv⟩ := hdig _ (hy ⟨.inr i, rfl⟩)
    set N := (F i ∪ F (i + 1) ∪ F (i + 2) ∪ G ∪ {j}).sup id + 1 with hN
    have hsub : F i ∪ F (i + 1) ∪ F (i + 2) ∪ G ∪ {j} ⊆ range N := fun a ha =>
      mem_range.2 (Nat.lt_succ_of_le (le_sup (f := id) ha))
    simp only [union_subset_iff, singleton_subset_iff] at hsub
    obtain ⟨⟨⟨⟨s0, s1⟩, s2⟩, sG⟩, sj⟩ := hsub
    have e := hwv N sG
    rw [val_tripleMatrix_inr, hz i N s0, hz (i + 1) N s1, hz (i + 2) N s2] at e
    have e' : ∑ j ∈ range N, L j * (u i j + 2 * u (i + 1) j + u (i + 2) j)
        = ∑ j ∈ range N, L j * w j := by
      have e2 : ∑ j ∈ range N, L j * (u i j + 2 * u (i + 1) j + u (i + 2) j)
          = ∑ j ∈ range N, L j * u i j + 2 * ∑ j ∈ range N, L j * u (i + 1) j
            + ∑ j ∈ range N, L j * u (i + 2) j := by
        rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun j _ => by ring
      rw [e2]
      exact_mod_cast e
    have := digits_unique L m hLgrow N _ w (fun j _ => by
        have h0 := hum i j
        have h1 := hum (i + 1) j
        have h2 := hum (i + 2) j
        lia) (fun j _ => by
        rcases hw j with h | h
        · simp [h]
        · have : w j ≤ m j := le_sup (f := id) h
          lia) e' j (mem_range.1 sj)
    rw [this]
    exact hw j
  have hseq := fun j => digit_sequence (T j) (hT j) (fun i => u i j) (fun i => hu i j)
    (fun i => h3 i j)
  choose N hN using fun j => (hseq j).2
  set K := (F 0).sup N with hK
  have hzero : ∀ j, u K j = 0 := by
    intro j
    by_contra h
    have h0 := (hseq j).1 ⟨K, Nat.pos_of_ne_zero h⟩
    have hjF : j ∈ F 0 := by
      by_contra hjF
      exact h0.ne' (hu0 0 j hjF)
    exact h (hN j K (le_sup hjF))
  have := hz K ((F K).sup id + 1)
    (fun a ha => mem_range.2 (Nat.lt_succ_of_le (le_sup (f := id) ha)))
  rw [sum_eq_zero fun j _ => by rw [hzero j, mul_zero]] at this
  exact (y K).ne_zero this

/-- **Question 5.10**, answered negatively: `tripleMatrix` is centrally image partition regular, its
absolute row sums are at most four, and the Deuber–Hindman matrix does not image dominate it. -/
theorem question_5_10 {M : ℕ → FinMat} (hM : IsEnumeration M) :
    CentrallyIPR tripleMatrix ∧ (∀ r, ((tripleMatrix r).sum fun _ q => |q|) ≤ 4) ∧
      ¬ Dominates (DH M) tripleMatrix := by
  refine ⟨tripleMatrix_centrallyIPR, tripleMatrix_row_sum, fun h => ?_⟩
  obtain ⟨x, hx⟩ := exists_image_without_tripleMatrix hM
  obtain ⟨y, hy⟩ := h x
  exact hx y hy

/-! ### The row extension -/

/-- The first column of the block `b i`, when that block is a finite sums matrix. -/
def desig (M : ℕ → FinMat) (b : ℕ → ℕ) (hb : ∀ i, M (b i) = finSums (i + 1)) (i : ℕ) : DCol M :=
  ⟨b i, ⟨0, by rw [hb i]; exact Nat.succ_pos i⟩⟩

/-- The adjoined rows `y i + 2 y (i+1) + y (i+2)` on the designated columns. -/
noncomputable def extra (M : ℕ → FinMat) (b : ℕ → ℕ) (hb : ∀ i, M (b i) = finSums (i + 1)) :
    ℕ → (DCol M →₀ ℚ) := fun i =>
  Finsupp.single (desig M b hb i) 1 + Finsupp.single (desig M b hb (i + 1)) 2
    + Finsupp.single (desig M b hb (i + 2)) 1

lemma val_extra (M : ℕ → FinMat) (b : ℕ → ℕ) (hb : ∀ i, M (b i) = finSums (i + 1))
    (x : DCol M → ℕ+) (i : ℕ) : val (extra M b hb) x i
      = ((x (desig M b hb i) : ℕ) : ℚ) + 2 * ((x (desig M b hb (i + 1)) : ℕ) : ℚ)
        + ((x (desig M b hb (i + 2)) : ℕ) : ℚ) := by
  simp only [val, extra, val_add, val_single, one_mul]

lemma extension_centrallyIPR {M : ℕ → FinMat} (hM : IsEnumeration M) (b : ℕ → ℕ)
    (hb : ∀ i, M (b i) = finSums (i + 1)) :
    CentrallyIPR (Sum.elim (DH M) (extra M b hb)) := by
  classical
  intro C hC
  obtain ⟨e, he, hCe⟩ := central_int hC
  have hbinj : Function.Injective b := by
    intro i j h
    have e1 : (M (b i)).v = i + 1 := by rw [hb i]; rfl
    have e2 : (M (b j)).v = j + 1 := by rw [hb j]; rfl
    rw [h] at e1
    lia
  -- the auxiliary matrix of block `n`: the other columns of a selected block, or the block itself
  -- for a block that is not selected, only inputs with integer row values are used
  set W : ℕ → Type := fun n => {w : Fin (M n).v → ℕ+ //
    (¬ ∃ i, b i = n) → ∀ r, ∃ z : ℤ, ∑ c, (M n).B r c * ((w c : ℕ) : ℚ) = z} with hW
  set out : ∀ n, W n → Finset ℤ := fun n w =>
    if ∃ i, b i = n then
      ((univ.filter fun c : Fin (M n).v => c.val ≠ 0).powerset.filter Finset.Nonempty).image
        fun S => ∑ c ∈ S, ((w.1 c : ℕ) : ℤ)
    else univ.image fun r => (∑ c, (M n).B r c * ((w.1 c : ℕ) : ℚ)).num with hout
  have houtG : ∀ n, ∀ G ∈ e, ∃ w, ∀ o ∈ out n w, o ∈ G := by
    intro n G hG
    by_cases hsel : ∃ i, b i = n
    · obtain ⟨w, hw⟩ := image_in_good (finSums (M n).v) (finSums_ipr _) he hG
      refine ⟨⟨w, fun h => absurd hsel h⟩, fun o ho => ?_⟩
      simp only [hout, ite_eq_left hsel] at ho
      obtain ⟨S, hS, rfl⟩ := mem_image.1 ho
      set r := Fintype.equivFin {S : Finset (Fin (M n).v) // S.Nonempty}
        ⟨S, (mem_filter.1 hS).2⟩ with hr
      obtain ⟨z, hz, h⟩ := hw r
      have h' := h.trans (finSums_row (n := (M n).v) r fun c => ((w c : ℕ) : ℚ))
      rw [hr, Equiv.symm_apply_apply] at h'
      have : z = ∑ c ∈ S, ((w c : ℕ) : ℤ) := by exact_mod_cast h'
      exact this ▸ hz
    · obtain ⟨w, hw⟩ := image_in_good (M n) (hM.ipr n) he hG
      have hint : ∀ r, ∃ z : ℤ, ∑ c, (M n).B r c * ((w c : ℕ) : ℚ) = z := fun r => by
        obtain ⟨z, -, h⟩ := hw r
        exact ⟨z, h.symm⟩
      refine ⟨⟨w, fun _ => hint⟩, fun o ho => ?_⟩
      simp only [hout, ite_eq_right hsel] at ho
      obtain ⟨r, -, rfl⟩ := mem_image.1 ho
      obtain ⟨z, hz, h⟩ := hw r
      rw [← h, Rat.num_intCast]
      exact hz
  have hmono : StrictMono fun i : ℕ => i + 1 := fun i j h => Nat.succ_lt_succ h
  obtain ⟨x, w, hx, hQ, hR⟩ := construction he hCe (W := W) out houtG
    (Set.range tripleRow) finite_startingAt_triples (fun i => i + 1) hmono (by
      rintro _ ⟨i, rfl⟩ m k ha
      obtain ⟨rfl, rfl⟩ := (ends_tripleRow i).unique ha
      exact le_rfl)
  set Y : ℕ → ℤ := fun i => ∑ n ∈ Icc i (i + 1), x n i with hY
  have hYpos : ∀ i, 0 < Y i := fun i =>
    sum_pos (fun n hn => (hx n i (mem_Icc.1 hn).1).1) (nonempty_Icc.2 (Nat.le_succ i))
  set y : ℕ → ℕ+ := fun i => ⟨(Y i).toNat, by have := hYpos i; lia⟩ with hy
  have hyY : ∀ i, ((y i : ℕ) : ℤ) = Y i := fun i => Int.toNat_of_nonneg (hYpos i).le
  have hyQ : ∀ i, ((y i : ℕ) : ℚ) = (Y i : ℚ) := fun i => by exact_mod_cast hyY i
  set X : DCol M → ℕ+ := fun q =>
    if h : ∃ i, b i = q.1 ∧ q.2.val = 0 then y h.choose else (w q.1).1 q.2 with hX
  have hXd : ∀ i, X (desig M b hb i) = y i := by
    intro i
    have h : ∃ i', b i' = (desig M b hb i).1 ∧ (desig M b hb i).2.val = 0 := ⟨i, rfl, rfl⟩
    simp only [hX, dite_eq_left h]
    rw [hbinj h.choose_spec.1]
  have hXaux : ∀ n (c : Fin (M n).v), (¬ ∃ i, b i = n ∧ c.val = 0) → X ⟨n, c⟩ = (w n).1 c :=
    fun n c h => dite_eq_right h
  refine ⟨X, fun r => ?_⟩
  -- it suffices to show that each entry is an integer of `castHom '' C`
  suffices H : ∃ z ∈ castHom '' C, (z : ℚ) = val (Sum.elim (DH M) (extra M b hb)) X r by
    obtain ⟨z, hz, h⟩ := H
    obtain ⟨s, hs, rfl⟩ := exists_of_mem_cast hz
    exact ⟨s, hs, by rw [← h]; norm_cast⟩
  rcases r with ⟨⟨F, hF⟩, σ⟩ | i
  swap
  · refine ⟨_, hR _ ⟨i, rfl⟩ i (i + 2) (ends_tripleRow i), ?_⟩
    have h1 := sum_form_eq (fun i => i + 1) hmono (tripleRow i) x (i + 2)
      fun l hl => ((ends_tripleRow i).2.2 l hl).2
    have h2 := sum_tripleRow i Y
    change _ = val (extra M b hb) X i
    rw [val_extra, hXd, hXd, hXd, hyQ, hyQ, hyQ]
    have h3 := h1.trans ((sum_congr rfl fun _ _ => rfl).trans h2)
    exact_mod_cast h3
  -- a row of the Deuber–Hindman matrix, block by block
  have hblock : ∀ j : F, ∃ (Q : Finset (ℕ × ℕ)) (o : Option ℤ),
      (∀ q ∈ Q, q.2 ≤ q.1 ∧ b q.2 = j.1) ∧ (∀ z ∈ o, z ∈ out j (w j)) ∧
      (Q.Nonempty ∨ o.isSome) ∧
      ∑ c, (M j).B (σ j) c * ((X ⟨j.1, c⟩ : ℕ) : ℚ)
        = ((∑ q ∈ Q, x q.1 q.2 + o.getD 0 : ℤ) : ℚ) := by
    intro j
    by_cases hsel : ∃ i, b i = j.1
    swap
    · refine ⟨∅, some (∑ c, (M j).B (σ j) c * (((w j).1 c : ℕ) : ℚ)).num, by simp, ?_,
        Or.inr rfl, ?_⟩
      · intro z hz
        obtain rfl := Option.mem_some_iff.1 hz
        simp only [hout, ite_eq_right hsel]
        exact mem_image.2 ⟨σ j, mem_univ _, rfl⟩
      have hXw : ∀ c, X ⟨j.1, c⟩ = (w j).1 c := fun c =>
        hXaux _ c fun ⟨i, hi, _⟩ => hsel ⟨i, hi⟩
      simp only [hXw, sum_empty, zero_add, Option.getD_some]
      -- the auxiliary output is the value of the row, which is an integer
      obtain ⟨z, hz⟩ := (w j).2 hsel (σ j)
      rw [hz, Rat.num_intCast]
    obtain ⟨i, hi⟩ := hsel
    have hMj : M j.1 = finSums (i + 1) := hi ▸ hb i
    obtain ⟨S, hSne, hS⟩ := rows_of_eq_finSums hMj (σ j)
    set S0 := S.filter fun c => c.val = 0 with hS0
    set S1 := S.filter fun c => ¬ c.val = 0 with hS1
    set Q : Finset (ℕ × ℕ) := if S0.Nonempty then (Icc i (i + 1)).image fun n => (n, i) else ∅
      with hQdef
    set o : Option ℤ := if S1.Nonempty then some (∑ c ∈ S1, (((w j).1 c : ℕ) : ℤ)) else none
      with hodef
    refine ⟨Q, o, ?_, ?_, ?_, ?_⟩
    · intro q hq
      rw [hQdef] at hq
      split_ifs at hq
      · obtain ⟨n, hn, rfl⟩ := mem_image.1 hq
        exact ⟨(mem_Icc.1 hn).1, hi⟩
      · exact absurd hq (notMem_empty q)
    · intro z hz
      rw [hodef] at hz
      split_ifs at hz with h1
      · obtain rfl := Option.mem_some_iff.1 hz
        have hsel : ∃ i, b i = j.1 := ⟨i, hi⟩
        simp only [hout, ite_eq_left hsel]
        refine mem_image.2 ⟨S1, mem_filter.2 ⟨mem_powerset.2 fun c hc => ?_, h1⟩, rfl⟩
        exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hc).2⟩
      · exact absurd hz (by simp)
    · by_cases h1 : S1.Nonempty
      · right
        simp [hodef, h1]
      · left
        have h0 : S0.Nonempty := by
          obtain ⟨c, hc⟩ := hSne
          refine ⟨c, mem_filter.2 ⟨hc, ?_⟩⟩
          by_contra h
          exact h1 ⟨c, mem_filter.2 ⟨hc, h⟩⟩
        rw [hQdef, ite_eq_left h0]
        exact (nonempty_Icc.2 (Nat.le_succ i)).image _
    · rw [hS fun c => ((X ⟨j.1, c⟩ : ℕ) : ℚ),
        ← sum_filter_add_sum_filter_not S (fun c => c.val = 0), ← hS0, ← hS1]
      push_cast
      congr 1
      · rw [hQdef]
        split_ifs with h0
        · obtain ⟨c0, hc0⟩ := h0
          have hS00 : S0 = {c0} := by
            refine eq_singleton_iff_unique_mem.2 ⟨hc0, fun c hc => Fin.ext ?_⟩
            rw [(mem_filter.1 hc).2, (mem_filter.1 hc0).2]
          have h : ∃ i', b i' = j.1 ∧ c0.val = 0 := ⟨i, hi, (mem_filter.1 hc0).2⟩
          have hXc : X ⟨j.1, c0⟩ = y i := by
            simp only [hX, dite_eq_left h]
            rw [hbinj (h.choose_spec.1.trans hi.symm)]
          rw [hS00, sum_singleton, hXc, hyQ, sum_image fun _ _ _ _ e => (Prod.ext_iff.1 e).1]
          simp only [hY]
          push_cast
          rfl
        · rw [not_nonempty_iff_eq_empty.1 h0, sum_empty, sum_empty]
      · have hXw : ∀ c ∈ S1, X ⟨j.1, c⟩ = (w j).1 c := fun c hc =>
          hXaux _ c fun ⟨_, _, h0⟩ => (mem_filter.1 hc).2 h0
        rw [hodef]
        split_ifs with h1
        · rw [Option.getD_some]
          push_cast
          exact sum_congr rfl fun c hc => by rw [hXw c hc]
        · rw [not_nonempty_iff_eq_empty.1 h1, sum_empty, Option.getD_none, Int.cast_zero]
  choose Q o hQ1 ho hne hsum using hblock
  set QQ : Finset (ℕ × ℕ) := univ.biUnion Q with hQQ
  set N : Finset ℕ := (univ.filter fun j : F => (o j).isSome).map (Function.Embedding.subtype _)
    with hNdef
  set o' : ℕ → ℤ := fun n => if h : n ∈ F then (o ⟨n, h⟩).getD 0 else 0 with ho'
  have ho'j : ∀ j : F, o' j = (o j).getD 0 := fun j => by simp only [ho', dite_eq_left j.2]
  have hQQ1 : ∀ q ∈ QQ, q.2 ≤ q.1 := fun q hq => by
    obtain ⟨j, -, hj⟩ := mem_biUnion.1 hq
    exact (hQ1 j q hj).1
  have hNo : ∀ n ∈ N, o' n ∈ out n (w n) := by
    intro n hn
    obtain ⟨j, hj, rfl⟩ := mem_map.1 hn
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (mem_filter.1 hj).2
    change o' j.1 ∈ out j.1 (w j.1)
    rw [ho'j j, hz]
    exact ho j z hz
  have hQN : QQ.Nonempty ∨ N.Nonempty := by
    obtain ⟨n, hn⟩ := hF
    rcases hne ⟨n, hn⟩ with ⟨q, hq⟩ | h
    · exact Or.inl ⟨q, mem_biUnion.2 ⟨_, mem_univ _, hq⟩⟩
    · exact Or.inr ⟨n, mem_map.2 ⟨⟨n, hn⟩, mem_filter.2 ⟨mem_univ _, h⟩, rfl⟩⟩
  refine ⟨_, hQ QQ hQQ1 N o' hNo hQN, ?_⟩
  have e1 : ∑ q ∈ QQ, x q.1 q.2 = ∑ j : F, ∑ q ∈ Q j, x q.1 q.2 := by
    refine sum_biUnion fun j _ j' _ hjj => disjoint_left.2 fun q h1 h2 => hjj ?_
    exact Subtype.ext ((hQ1 j q h1).2.symm.trans (hQ1 j' q h2).2)
  have e2 : ∑ n ∈ N, o' n = ∑ j : F, (o j).getD 0 := by
    rw [hNdef, sum_map, sum_filter]
    refine sum_congr rfl fun j _ => ?_
    split_ifs with h
    · exact ho'j j
    · rw [Option.not_isSome_iff_eq_none.1 h, Option.getD_none]
  change _ = val (DH M) X ⟨⟨F, hF⟩, σ⟩
  rw [val_DH, e1, e2, ← sum_add_distrib]
  push_cast
  refine sum_congr rfl fun j _ => ?_
  rw [hsum j]
  push_cast
  rfl

/-- **Conjecture 5.2 is false.**  Adjoining rows to the Deuber–Hindman matrix on suitable
columns gives a centrally image partition regular matrix that dominates it and is not dominated
by it.  Hence the Deuber–Hindman matrix is not image maximal. -/
theorem conjecture_5_2 {M : ℕ → FinMat} (hM : IsEnumeration M) :
    ∃ F : ℕ → (DCol M →₀ ℚ), CentrallyIPR (Sum.elim (DH M) F) ∧
      Dominates (Sum.elim (DH M) F) (DH M) ∧ ¬ Dominates (DH M) (Sum.elim (DH M) F) ∧
      ¬ ImageMaximal (DH M) := by
  have h1 : ∀ i, ∃ n, M n = finSums (i + 1) := fun i => by
    refine hM.surj _ (finSums_ipr _) ?_ (Nat.succ_pos i)
    change 0 < Fintype.card {S : Finset (Fin (i + 1)) // S.Nonempty}
    exact Fintype.card_pos_iff.2 ⟨⟨{0}, singleton_nonempty _⟩⟩
  choose b hb using h1
  set F := extra M b hb with hF
  have hE : CentrallyIPR (Sum.elim (DH M) F) := extension_centrallyIPR hM b hb
  have hsub : Dominates (Sum.elim (DH M) F) (DH M) := fun x =>
    ⟨x, by
      rintro _ ⟨r, rfl⟩
      exact ⟨.inl r, rfl⟩⟩
  have hnot : ¬ Dominates (DH M) (Sum.elim (DH M) F) := by
    intro h
    obtain ⟨x, hx⟩ := exists_image_without_tripleMatrix hM
    obtain ⟨z, hz⟩ := h x
    -- the image of the extension contains an image of `tripleMatrix`
    refine hx (fun i => z (desig M b hb i)) (Set.Subset.trans ?_ hz)
    rintro _ ⟨i | i, rfl⟩
    · -- a singleton row of the Deuber–Hindman matrix
      have hMj : M (b i) = finSums (i + 1) := hb i
      set c0 := (desig M b hb i).2 with hc0
      have hrow : ∃ r : Fin (M (b i)).u, ∀ v : Fin (M (b i)).v → ℚ,
          ∑ c, (M (b i)).B r c * v c = v c0 := by
        have key : ∀ (N : FinMat), N = finSums (i + 1) → ∀ c : Fin N.v,
            ∃ r : Fin N.u, ∀ v : Fin N.v → ℚ, ∑ c', N.B r c' * v c' = v c := by
          rintro N rfl c
          let S : {S : Finset (Fin (finSums (i + 1)).v) // S.Nonempty} :=
            ⟨{c}, singleton_nonempty c⟩
          refine ⟨Fintype.equivFin {S : Finset (Fin (i + 1)) // S.Nonempty} S, fun v => ?_⟩
          refine (finSums_row (n := i + 1) _ v).trans ?_
          have h := (Fintype.equivFin {S : Finset (Fin (i + 1)) // S.Nonempty}).symm_apply_apply S
          exact (congrArg (fun T : {S : Finset (Fin (i + 1)) // S.Nonempty} => ∑ c' ∈ T.1, v c')
            h).trans (sum_singleton v c)
        exact key _ hMj c0
      obtain ⟨r, hr⟩ := hrow
      have hblock : ∀ j : ({b i} : Finset ℕ), ∃ r' : Fin (M j).u, j.1 = b i ∧
          ∑ c, (M j).B r' c * ((z ⟨j.1, c⟩ : ℕ) : ℚ) = ((z (desig M b hb i) : ℕ) : ℚ) := by
        rintro ⟨j, hj⟩
        obtain rfl := mem_singleton.1 hj
        exact ⟨r, rfl, hr _⟩
      choose σ _ hσ using hblock
      refine ⟨.inl ⟨⟨{b i}, singleton_nonempty _⟩, σ⟩, ?_⟩
      rw [val_tripleMatrix_inl]
      change val (DH M) z ⟨⟨{b i}, singleton_nonempty _⟩, σ⟩ = _
      rw [val_DH, sum_congr rfl fun j _ => hσ j]
      simp
    · refine ⟨.inr i, ?_⟩
      change val (extra M b hb) z i = _
      rw [val_extra, val_tripleMatrix_inr]
  refine ⟨F, hE, hsub, hnot, fun h => hnot (h.2 ℕ F hE.ipr)⟩

/-! ### General words, the matrix `DH` itself, and the new rows -/

section Further

open Finset

/-- The sliding theorem for all shifts of one fixed integer word whose first and last entries
are one. -/
theorem sliding_word (a : ℕ →₀ ℤ) (k : ℕ) (ha : Ends a 0 k) {C : Set ℕ+} (hC : IsCentral C) :
    ∃ y : ℕ → ℕ+, StrictMono y ∧
      (∀ F : Finset ℕ, F.Nonempty → ∃ s ∈ C, (s : ℕ) = ∑ i ∈ F, (y i : ℕ)) ∧
      ∀ i, ∃ s ∈ C, ((s : ℕ) : ℤ) = a.sum fun j c => c * ((y (i + j) : ℕ) : ℤ) := by
  set sh : ℕ → ℕ →₀ ℤ := fun i => a.mapDomain (i + ·) with hsh
  have happ : ∀ i j, sh i (i + j) = a j := fun i j =>
    Finsupp.mapDomain_apply_of_injective (add_right_injective i) a j
  have hsupp : ∀ i l, sh i l ≠ 0 → i ≤ l ∧ l ≤ i + k := by
    intro i l hl
    by_cases h : i ≤ l
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [happ] at hl
      exact ⟨h, Nat.add_le_add_left (ha.2.2 j hl).2 i⟩
    · refine absurd (Finsupp.mapDomain_of_notMem_range a l ?_) hl
      rintro ⟨j, rfl⟩
      exact h (Nat.le_add_right i j)
  have hends : ∀ i, Ends (sh i) i (i + k) := fun i =>
    ⟨(happ i 0).trans ha.1, (happ i k).trans ha.2.1, hsupp i⟩
  have hfin : ∀ m, (startingAt (Set.range sh) m).Finite := by
    intro m
    refine (Set.finite_singleton (sh m)).subset ?_
    rintro b ⟨⟨i, rfl⟩, hm, h0⟩
    have h1 := (hsupp i m hm).1
    have h2 : ¬ i < m := fun h => by
      have := h0 i h
      rw [(hends i).1] at this
      exact one_ne_zero this
    obtain rfl : i = m := by lia
    rfl
  obtain ⟨y, hy, hF, hR⟩ := sliding_central (Set.range sh)
    (by rintro _ ⟨i, rfl⟩; exact ⟨_, _, hends i⟩) hfin hC
  refine ⟨y, hy, hF, fun i => ?_⟩
  obtain ⟨s, hs, h⟩ := hR _ ⟨i, rfl⟩
  refine ⟨s, hs, h.trans ?_⟩
  exact Finsupp.sum_mapDomain_index_inj (add_right_injective i)

/-- The Deuber–Hindman matrix is centrally image partition regular. -/
theorem DH_centrallyIPR {M : ℕ → FinMat} (hM : IsEnumeration M) : CentrallyIPR (DH M) := by
  obtain ⟨F, hF, -⟩ := conjecture_5_2 hM
  intro C hC
  obtain ⟨x, hx⟩ := hF C hC
  exact ⟨x, fun r => hx (.inl r)⟩

/-- Every image of the Deuber–Hindman matrix contains an image of each finite image partition
regular matrix. -/
theorem DH_dominates_finite {M : ℕ → FinMat} (hM : IsEnumeration M) (B : FinMat) (hB : B.IPR)
    (hu : 0 < B.u) (hv : 0 < B.v) :
    Dominates (DH M) (fun i : Fin B.u => Finsupp.equivFunOnFinite.symm (B.B i)) := by
  obtain ⟨n, rfl⟩ := hM.surj B hB hu hv
  intro x
  refine ⟨fun c => x ⟨n, c⟩, ?_⟩
  rintro _ ⟨i, rfl⟩
  have hblock : ∀ j : ({n} : Finset ℕ), ∃ r : Fin (M j).u,
      ∑ c, (M j).B r c * ((x ⟨j.1, c⟩ : ℕ) : ℚ) = ∑ c, (M n).B i c * ((x ⟨n, c⟩ : ℕ) : ℚ) := by
    rintro ⟨j, hj⟩
    obtain rfl := mem_singleton.1 hj
    exact ⟨i, rfl⟩
  choose σ hσ using hblock
  refine ⟨⟨⟨{n}, singleton_nonempty _⟩, σ⟩, ?_⟩
  rw [val_DH, sum_congr rfl fun j _ => hσ j]
  simp only [val]
  rw [Finsupp.sum_fintype _ _ (fun _ => zero_mul _)]
  simp

/-- Conjecture 5.2 fails with every adjoined row different from every row of the
Deuber–Hindman matrix. -/
theorem conjecture_5_2_new_rows {M : ℕ → FinMat} (hM : IsEnumeration M) :
    ∃ (R : Type) (F : R → (DCol M →₀ ℚ)), (∀ i r, F i ≠ DH M r) ∧
      CentrallyIPR (Sum.elim (DH M) F) ∧ ¬ Dominates (DH M) (Sum.elim (DH M) F) := by
  obtain ⟨F, hF, -, hnot, -⟩ := conjecture_5_2 hM
  refine ⟨{i : ℕ // ∀ r, F i ≠ DH M r}, fun i => F i.1, fun i => i.2, fun C hC => ?_,
    fun h => hnot fun x => ?_⟩
  · obtain ⟨x, hx⟩ := hF C hC
    refine ⟨x, fun r => ?_⟩
    rcases r with r | i
    · exact hx (.inl r)
    · exact hx (.inr i.1)
  · obtain ⟨y, hy⟩ := h x
    refine ⟨y, Set.Subset.trans ?_ hy⟩
    rintro _ ⟨r | i, rfl⟩
    · exact ⟨.inl r, rfl⟩
    · by_cases hi : ∀ r, F i ≠ DH M r
      · exact ⟨.inr ⟨i, hi⟩, rfl⟩
      · obtain ⟨r, hr⟩ := not_forall_not.1 hi
        refine ⟨.inl r, ?_⟩
        simp only [val, Sum.elim_inl, Sum.elim_inr, hr]

end Further

end HLSConsecutiveTriples
