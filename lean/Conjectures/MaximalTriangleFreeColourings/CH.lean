import Conjectures.MaximalTriangleFreeColourings.Columns
import Mathlib.SetTheory.Cardinal.Regular

/-!
# The colouring on `ℵ₁` vertices under the continuum hypothesis

**Theorem 2** of `results/maximal-triangle-free-colourings/COLUMNS.md`, which answers
Problem 5.4 of Lambie-Hanson and Soukup.
-/

namespace TriangleFreeColourings

open Set Cardinal

/-- The vertices: the countable ordinals. -/
abbrev Omega1 : Type := (ℵ_ 1 : Cardinal.{0}).ord.ToType

theorem mk_omega1 : #Omega1 = ℵ_ 1 := by simp

instance : Nonempty Omega1 :=
  mk_ne_zero_iff.1 (by rw [mk_omega1]; exact (aleph0_pos.trans aleph0_lt_aleph_one).ne')

instance : Infinite Omega1 :=
  infinite_iff.2 (by rw [mk_omega1]; exact aleph0_lt_aleph_one.le)

theorem countable_Iio (β : Omega1) : (Iio β).Countable := by
  rw [← le_aleph0_iff_set_countable, ← lt_aleph_one_iff]
  exact (Cardinal.mk_Iio_lt β (by simp)).trans_eq mk_omega1

theorem countable_Iic (β : Omega1) : (Iic β).Countable := by
  rw [← Iio_insert]
  exact (countable_Iio β).insert β

/-- Countably many countable ordinals have a strict upper bound. -/
theorem exists_gt_of_countable {s : Set Omega1} (hs : s.Countable) : ∃ β, ∀ a ∈ s, a < β := by
  by_contra! h
  have hu : (univ : Set Omega1) ⊆ ⋃ a ∈ s, Iic a := fun β _ => by
    obtain ⟨a, ha, hle⟩ := h β
    exact mem_biUnion ha hle
  have := (hs.biUnion fun a _ => countable_Iic a).mono hu
  rw [← le_aleph0_iff_set_countable, mk_univ, mk_omega1] at this
  exact this.not_gt aleph0_lt_aleph_one

/-- A request: a map `f` on the vertices below `δ` and a set of colours `R`. -/
structure Request where
  δ : Omega1
  f : Iio δ → ℕ
  R : Set ℕ
  inf : ∀ n ∈ R, {w | f w = n}.Infinite

/-- A test: countably many vertices with binary labels which are split at infinitely many
coordinates. -/
structure Test where
  A : Set Omega1
  countable : A.Countable
  h : A → ℕ → Bool
  split : {n | ∀ b, {y | h y n = b}.Infinite}.Infinite

section

variable (CH : (𝔠 : Cardinal.{0}) = ℵ_ 1)

include CH

theorem mk_request : #Request ≤ ℵ_ 1 := by
  let code : Request → Σ δ : Omega1, (Iio δ → ℕ) × Set ℕ := fun r => ⟨r.δ, r.f, r.R⟩
  have hinj : Function.Injective code := by
    rintro ⟨δ, f, R, h⟩ ⟨δ', f', R', h'⟩ e
    obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 e
    obtain ⟨rfl, rfl⟩ := Prod.mk_inj.1 (eq_of_heq e)
    rfl
  refine (mk_le_of_injective hinj).trans ?_
  rw [mk_sigma]
  refine (sum_le_mk_mul_iSup _).trans ?_
  have h1 : ℵ₀ ≤ ℵ_ 1 := aleph0_lt_aleph_one.le
  refine (mul_le_mul' mk_omega1.le (ciSup_le' fun δ => ?_)).trans (mul_eq_self h1).le
  have := (countable_Iio δ).to_subtype
  rw [mk_prod, lift_id, lift_id, mk_arrow, lift_id, lift_id, mk_set, mk_nat, two_power_aleph0]
  have h2 : ℵ₀ ^ #(Iio δ) ≤ 𝔠 :=
    (power_le_power_left aleph0_ne_zero mk_le_aleph0).trans_eq aleph0_power_aleph0
  exact (mul_le_mul' h2 le_rfl).trans ((mul_eq_self aleph0_le_continuum).trans CH).le

theorem mk_test : #Test ≤ ℵ_ 1 := by
  let code : Test → ℕ → Omega1 × (ℕ → Bool) := fun t n =>
    open Classical in
    if hn : t.A.Nonempty then
      have := t.countable.to_subtype
      have := hn.to_subtype
      let a := (exists_surjective_nat t.A).choose n
      (a.1, t.h a)
    else (Classical.arbitrary _, fun _ => false)
  have hne : ∀ t : Test, t.A.Nonempty := by
    intro t
    obtain ⟨n, hn⟩ := t.split.nonempty
    obtain ⟨y, -⟩ := (hn false).nonempty
    exact ⟨y.1, y.2⟩
  -- a test is determined by the set of pairs `(vertex, label)`
  have key : ∀ t : Test, range (code t) = range fun a : t.A => (a.1, t.h a) := by
    intro t
    have := t.countable.to_subtype
    have := (hne t).to_subtype
    have e : code t = (fun a : t.A => (a.1, t.h a)) ∘ (exists_surjective_nat t.A).choose := by
      funext n
      exact dite_eq_left (hne t)
    rw [e, (exists_surjective_nat t.A).choose_spec.range_comp]
  have hinj : Function.Injective code := by
    intro s t e
    have hr : (range fun a : s.A => (a.1, s.h a)) = range fun a : t.A => (a.1, t.h a) := by
      rw [← key, ← key, e]
    obtain ⟨A, hA, g, hg⟩ := s
    obtain ⟨A', hA', g', hg'⟩ := t
    have hAA : A = A' := by
      have := congrArg (image Prod.fst) hr
      rw [← range_comp, ← range_comp] at this
      simpa [Function.comp_def] using this
    subst hAA
    have : g = g' := by
      funext a
      have : (a.1, g a) ∈ range fun a : A => (a.1, g' a) := hr ▸ ⟨a, rfl⟩
      obtain ⟨b, hb⟩ := this
      obtain ⟨h1, h2⟩ := Prod.mk_inj.1 hb
      rw [← h2, Subtype.ext h1]
    subst this
    rfl
  refine (mk_le_of_injective hinj).trans ?_
  have h2 : #(ℕ → Bool) = 𝔠 := by simp
  rw [mk_arrow, lift_id, lift_id, mk_prod, lift_id, lift_id, mk_nat, mk_omega1, h2, ← CH,
    mul_eq_self aleph0_le_continuum, continuum_power_aleph0]

omit CH in
theorem nonempty_test : Nonempty Test := by
  let v := Infinite.natEmbedding Omega1
  refine ⟨⟨range v, countable_range _, fun a n =>
    (((Equiv.ofInjective v v.injective).symm a).unpair.2).testBit n, ?_⟩⟩
  refine Set.infinite_univ.mono fun n _ b => ?_
  -- infinitely many integers have a given bit at position `n`
  have : {m : ℕ | m.unpair.2.testBit n = b}.Infinite := by
    refine infinite_of_injective_forall_mem
      (f := fun i => Nat.pair i (if b then 2 ^ n else 0))
      (fun i j e => (Nat.pair_eq_pair.1 e).1) fun i => ?_
    cases b <;> simp
  refine (this.image (Equiv.ofInjective v v.injective).injective.injOn).mono ?_
  rintro _ ⟨m, hm, rfl⟩
  simpa using hm

end

/-! ### The recursion -/

/-- The colouring of the vertices below `β` determined by the earlier columns. -/
noncomputable def below (β : Omega1) (col : ∀ a : Iio β, Iio a.1 → ℕ) (x y : Iio β) : ℕ :=
  if h : x.1 < y.1 then col y ⟨x.1, h⟩
  else if h' : y.1 < x.1 then col x ⟨y.1, h'⟩ else 0

theorem below_symm (β : Omega1) (col) (x y : Iio β) : below β col x y = below β col y x := by
  unfold below
  rcases lt_trichotomy x.1 y.1 with h | h | h
  · rw [dite_eq_left h, dite_eq_right h.asymm, dite_eq_left h]
  · rw [Subtype.ext h]
  · rw [dite_eq_right h.asymm, dite_eq_left h, dite_eq_left h]

/-- A test is handled at `β` if its vertices lie below `β` and its index does. -/
def Active (τ : Omega1 → Test) (β : Omega1) (i : Omega1) : Prop := i < β ∧ (τ i).A ⊆ Iio β

/-- The column at `β` does what is asked: `k` bounds the colour classes, `r` is the request
scheduled at `β` and the tests are those of `τ`. -/
def Fits (k : ℕ) (r : Option Request) (τ : Omega1 → Test) (T : Prop) (β : Omega1)
    (c : Iio β → Iio β → ℕ) (e : Iio β → ℕ) : Prop :=
  (∀ n, {y | e y = n}.Finite ∧ {y | e y = n}.ncard ≤ k) ∧
    (∀ n y z, y ≠ z → e y = n → e z = n → c y z ≠ n) ∧
    (∀ q ∈ r, ∀ hq : q.δ < β,
      (∀ x y : Iio q.δ, x ≠ y → q.f x = c ⟨x.1, lt_trans x.2 hq⟩ ⟨y.1, lt_trans y.2 hq⟩ →
        q.f y = c ⟨x.1, lt_trans x.2 hq⟩ ⟨y.1, lt_trans y.2 hq⟩ → False) →
      ∀ n ∈ q.R, ∃ w : Iio q.δ, q.f w = n ∧ e ⟨w.1, lt_trans w.2 hq⟩ = n) ∧
    (T → ∀ i, ∀ hi : Active τ β i, ∃ n, ∃ a b : (τ i).A, e ⟨a.1, hi.2 a.2⟩ = n ∧
      e ⟨b.1, hi.2 b.2⟩ = n ∧ (τ i).h a n ≠ (τ i).h b n)

/-- A column which fits exists, over any colouring with the column bound. -/
theorem exists_fits (k : ℕ) (hk : 2 ≤ k) (r : Option Request) (τ : Omega1 → Test) (T : Prop)
    (hT : T → 3 ≤ k) (β : Omega1) (c : Iio β → Iio β → ℕ) (hs : ∀ x y, c x y = c y x)
    (hc : ColumnBound c k) : ∃ e, Fits k r τ T β c e := by
  classical
  have := (countable_Iio β).to_subtype
  -- the request, if it applies here
  let App (q : Request) : Prop := ∃ hq : q.δ < β,
    ∀ x y : Iio q.δ, x ≠ y → q.f x = c ⟨x.1, lt_trans x.2 hq⟩ ⟨y.1, lt_trans y.2 hq⟩ →
      q.f y = c ⟨x.1, lt_trans x.2 hq⟩ ⟨y.1, lt_trans y.2 hq⟩ → False
  obtain ⟨D, f, R, hD, hR, hf, hreq⟩ : ∃ (D : Set (Iio β)) (f : Iio β → ℕ) (R : Set ℕ),
      IsLowerSet D ∧ (∀ n ∈ R, {w | w ∈ D ∧ f w = n}.Infinite) ∧
      (∀ x ∈ D, ∀ y ∈ D, x ≠ y → f x = c x y → f y = c x y → False) ∧
      (∀ q ∈ r, ∀ hq : q.δ < β, App q → ∀ n ∈ q.R,
        (∀ w ∈ D, f w = n → ∀ e : Iio β → ℕ, e w = n →
          ∃ w : Iio q.δ, q.f w = n ∧ e ⟨w.1, lt_trans w.2 hq⟩ = n) ∧ n ∈ R) := by
    by_cases h : ∃ q ∈ r, App q
    swap
    · refine ⟨∅, fun _ => 0, ∅, isLowerSet_empty, by simp, by simp, fun q hq _ ha => ?_⟩
      exact absurd ⟨q, hq, ha⟩ h
    obtain ⟨q, hqr, hq, hfree⟩ := h
    let f : Iio β → ℕ := fun w => if h : w.1 < q.δ then q.f ⟨w.1, h⟩ else 0
    have hfw : ∀ w : Iio q.δ, f ⟨w.1, lt_trans w.2 hq⟩ = q.f w := fun w => dite_eq_left w.2
    refine ⟨{w | w.1 < q.δ}, f, q.R, fun a b hab ha => lt_of_le_of_lt (show b.1 ≤ a.1 from hab) ha, fun n hn => ?_,
      ?_, ?_⟩
    · have hinj : Function.Injective fun w : Iio q.δ => (⟨w.1, lt_trans w.2 hq⟩ : Iio β) :=
        fun a b e => Subtype.ext (congrArg Subtype.val e :)
      refine ((q.inf n hn).image hinj.injOn).mono ?_
      rintro _ ⟨w, hw, rfl⟩
      exact ⟨w.2, (hfw w).trans hw⟩
    · intro x hx y hy hxy h1 h2
      have ex : f x = q.f ⟨x.1, hx⟩ := dite_eq_left hx
      have ey : f y = q.f ⟨y.1, hy⟩ := dite_eq_left hy
      exact hfree ⟨x.1, hx⟩ ⟨y.1, hy⟩
        (fun e => hxy (Subtype.ext (congrArg Subtype.val e :))) (ex.symm.trans h1)
        (ey.symm.trans h2)
    · intro q' hq' hlt _ n hn
      obtain rfl : q = q' := Option.mem_unique hqr hq'
      refine ⟨fun w hwD hw e he => ?_, hn⟩
      exact ⟨⟨w.1, hwD⟩, (show f w = q.f ⟨w.1, hwD⟩ from dite_eq_left hwD).symm.trans hw, he⟩
  -- the tests handled here
  let J := {i : Omega1 // T ∧ Active τ β i}
  have : Countable J := by
    have h1 : {i : Omega1 | T ∧ Active τ β i}.Countable :=
      (countable_Iio β).mono fun i hi => hi.2.1
    exact h1.to_subtype
  let A : J → Set (Iio β) := fun j => {y | y.1 ∈ (τ j.1).A}
  let h : J → Iio β → ℕ → Bool := fun j y n =>
    if hy : y.1 ∈ (τ j.1).A then (τ j.1).h ⟨y.1, hy⟩ n else false
  have hA : ∀ j, {n | ∀ b, {y | y ∈ A j ∧ h j y n = b}.Infinite}.Infinite := by
    intro j
    refine (τ j.1).split.mono fun n hn b => ?_
    have hinj : Function.Injective fun a : (τ j.1).A => (⟨a.1, j.2.2.2 a.2⟩ : Iio β) :=
      fun a a' e => Subtype.ext (congrArg Subtype.val e :)
    refine ((hn b).image hinj.injOn).mono ?_
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨a.2, (dite_eq_left a.2).trans ha⟩
  obtain ⟨e, he⟩ := exists_goodColumn c hs hk hc D hD f R hR hf
    (fun ⟨j⟩ => hT j.2.1) A h hA
  refine ⟨e, he.bound, fun n y z => he.indep y z, ?_, ?_⟩
  · intro q hq hlt hfree n hn
    obtain ⟨h1, h2⟩ := hreq q hq hlt ⟨hlt, hfree⟩ n hn
    obtain ⟨w, hwD, hfw, hew⟩ := he.request n h2
    exact h1 w hwD hfw e hew
  · intro hTT i hi
    obtain ⟨n, y, hy, z, hz, hey, hez, hne⟩ := he.test ⟨i, hTT, hi⟩
    refine ⟨n, ⟨y.1, hy⟩, ⟨z.1, hz⟩, hey, hez, ?_⟩
    have ey : h ⟨i, hTT, hi⟩ y n = (τ i).h ⟨y.1, hy⟩ n := dite_eq_left hy
    have ez : h ⟨i, hTT, hi⟩ z n = (τ i).h ⟨z.1, hz⟩ n := dite_eq_left hz
    rwa [ey, ez] at hne

open Classical in
/-- The columns. -/
noncomputable def column (k : ℕ) (r : Omega1 → Option Request) (τ : Omega1 → Test) (T : Prop) :
    ∀ β : Omega1, Iio β → ℕ :=
  wellFounded_lt.fix fun β ih =>
    if h : ∃ e, Fits k (r β) τ T β (below β fun a => ih a.1 a.2) e then h.choose else fun _ => 0

/-- The colouring. -/
noncomputable def colouring (k : ℕ) (r : Omega1 → Option Request) (τ : Omega1 → Test)
    (T : Prop) (x y : Omega1) : ℕ :=
  if h : x < y then column k r τ T y ⟨x, h⟩
  else if h' : y < x then column k r τ T x ⟨y, h'⟩ else 0

section

variable (k : ℕ) (r : Omega1 → Option Request) (τ : Omega1 → Test) (T : Prop)

theorem colouring_symm (x y : Omega1) : colouring k r τ T x y = colouring k r τ T y x := by
  unfold colouring
  rcases lt_trichotomy x y with h | h | h
  · rw [dite_eq_left h, dite_eq_right h.asymm, dite_eq_left h]
  · rw [h]
  · rw [dite_eq_right h.asymm, dite_eq_left h, dite_eq_left h]

theorem colouring_of_lt {x y : Omega1} (h : x < y) :
    colouring k r τ T x y = column k r τ T y ⟨x, h⟩ := dite_eq_left h

theorem below_column (β : Omega1) :
    below β (fun a => column k r τ T a.1) = fun x y => colouring k r τ T x.1 y.1 := rfl

/-- Every column fits. -/
theorem fits_column (hk : 2 ≤ k) (hT : T → 3 ≤ k) (β : Omega1) :
    Fits k (r β) τ T β (fun x y => colouring k r τ T x.1 y.1) (column k r τ T β) := by
  induction β using WellFoundedLT.induction with
  | ind β ih =>
    have hcb : ColumnBound (fun x y : Iio β => colouring k r τ T x.1 y.1) k := by
      intro y n
      obtain ⟨hb, -⟩ := ih y.1 y.2
      have hsub : {z : Iio β | z < y ∧ colouring k r τ T z.1 y.1 = n} ⊆
          (fun a : Iio y.1 => (⟨a.1, (show a.1 < y.1 from a.2).trans (show y.1 < β from y.2)⟩ : Iio β)) ''
            {a | column k r τ T y.1 a = n} := by
        rintro z ⟨hz, he⟩
        have hz' : z.1 < y.1 := hz
        exact ⟨⟨z.1, hz'⟩, (colouring_of_lt k r τ T hz').symm.trans he, rfl⟩
      refine ⟨((hb n).1.image _).subset hsub, ?_⟩
      exact (ncard_le_ncard hsub ((hb n).1.image _)).trans
        ((ncard_image_le (hb n).1).trans (hb n).2)
    have hex := exists_fits k hk (r β) τ T hT β (fun x y => colouring k r τ T x.1 y.1)
      (fun x y => colouring_symm k r τ T x.1 y.1) hcb
    have e : column k r τ T β = hex.choose := by
      unfold column
      rw [WellFounded.fix_eq]
      exact dite_eq_left hex
    rw [e]
    exact hex.choose_spec

variable (hk : 2 ≤ k) (hT : T → 3 ≤ k)

include hk hT

/-- The earlier neighbours of each colour are at most `k`. -/
theorem colouring_column_bound (β : Omega1) (n : ℕ) :
    {y | y < β ∧ colouring k r τ T y β = n}.Finite ∧
      {y | y < β ∧ colouring k r τ T y β = n}.ncard ≤ k := by
  obtain ⟨hb, -⟩ := fits_column k r τ T hk hT β
  have hsub : {y | y < β ∧ colouring k r τ T y β = n} ⊆
      Subtype.val '' {a | column k r τ T β a = n} := by
    rintro y ⟨hy, he⟩
    exact ⟨⟨y, hy⟩, (colouring_of_lt k r τ T hy).symm.trans he, rfl⟩
  refine ⟨((hb n).1.image _).subset hsub, ?_⟩
  exact (ncard_le_ncard hsub ((hb n).1.image _)).trans ((ncard_image_le (hb n).1).trans (hb n).2)

theorem triangleFree_colouring : TriangleFree (colouring k r τ T) := by
  -- it is enough to look at the triangle from its greatest vertex
  have key : ∀ x y w, x < w → y < w → x ≠ y → colouring k r τ T x w = colouring k r τ T y w →
      colouring k r τ T x y = colouring k r τ T y w → False := by
    intro x y w hx hy hxy h1 h2
    obtain ⟨-, hi, -⟩ := fits_column k r τ T hk hT w
    exact hi _ ⟨x, hx⟩ ⟨y, hy⟩ (fun e => hxy (congrArg Subtype.val e))
      ((colouring_of_lt k r τ T hx).symm.trans h1) (colouring_of_lt k r τ T hy).symm h2
  intro x y z hxy hyz hxz h1 h2
  have s := colouring_symm k r τ T
  rcases lt_or_gt_of_ne hxz with hxz' | hxz' <;> rcases lt_or_gt_of_ne hyz with hyz' | hyz' <;>
    rcases lt_or_gt_of_ne hxy with hxy' | hxy'
  all_goals first
    | exact absurd (hxz'.trans (hyz'.trans hxy')) (lt_irrefl _)
    | exact absurd (hxy'.trans (hyz'.trans hxz')) (lt_irrefl _)
    | exact key x y z hxz' hyz' hxy h2 h1
    | exact key x z y hxy' hyz' hxz (h1.trans (s y z)) (h2.trans (s y z))
    | exact key y z x hxy' hxz' hyz ((s y x).trans (h1.trans (h2.symm.trans (s x z))))
        (h2.symm.trans (s x z))

end

/-! ### Theorem 2 -/

/-- Every request can be scheduled at arbitrarily late columns after its `δ`. -/
theorem exists_schedule (CH : (𝔠 : Cardinal.{0}) = ℵ_ 1) :
    ∃ r : Omega1 → Option Request, ∀ q : Request, ∀ ξ, ∃ β, ξ < β ∧ q.δ < β ∧ r β = some q := by
  classical
  have hne : Nonempty Request :=
    ⟨⟨Classical.arbitrary _, fun _ => 0, ∅, by simp⟩⟩
  have hcard : #(Request × Omega1) ≤ #Omega1 := by
    rw [mk_prod, lift_id, lift_id, mk_omega1]
    exact (mul_le_mul' (mk_request CH) le_rfl).trans (mul_eq_self aleph0_lt_aleph_one.le).le
  obtain ⟨emb⟩ := (Cardinal.le_def _ _).1 hcard
  obtain ⟨en, hen⟩ : ∃ en : Omega1 → Request × Omega1, Function.Surjective en :=
    ⟨Function.invFun emb, Function.invFun_surjective emb.injective⟩
  -- choose the columns one after another
  have next : ∀ i : Omega1, ∀ prev : Iio i → Omega1,
      ∃ β, (en i).2 < β ∧ (en i).1.δ < β ∧ ∀ j, prev j < β := by
    intro i prev
    have := (countable_Iio i).to_subtype
    obtain ⟨β, hβ⟩ := exists_gt_of_countable
      (((countable_range prev).insert (en i).1.δ).insert (en i).2)
    exact ⟨β, hβ _ (mem_insert _ _), hβ _ (mem_insert_of_mem _ (mem_insert _ _)),
      fun j => hβ _ (mem_insert_of_mem _ (mem_insert_of_mem _ ⟨j, rfl⟩))⟩
  let at_ : Omega1 → Omega1 := wellFounded_lt.fix fun i ih =>
    (next i fun j => ih j.1 j.2).choose
  have hat : ∀ i, (en i).2 < at_ i ∧ (en i).1.δ < at_ i ∧ ∀ j : Iio i, at_ j.1 < at_ i := by
    intro i
    have e : at_ i = (next i fun j => at_ j.1).choose := WellFounded.fix_eq _ _ i
    rw [e]
    exact (next i fun j => at_ j.1).choose_spec
  have hmono : StrictMono at_ := fun i j h => (hat j).2.2 ⟨i, h⟩
  let r : Omega1 → Option Request := fun β =>
    if h : ∃ i, at_ i = β then some (en h.choose).1 else none
  refine ⟨r, fun q ξ => ?_⟩
  obtain ⟨i, hi⟩ := hen (q, ξ)
  have hq : (en i).1 = q := by rw [hi]
  have hξ : (en i).2 = ξ := by rw [hi]
  refine ⟨at_ i, hξ ▸ (hat i).1, hq ▸ (hat i).2.1, ?_⟩
  have hex : ∃ j, at_ j = at_ i := ⟨i, rfl⟩
  simp only [r, dite_eq_left hex, hmono.injective hex.choose_spec, hq]

/-- There is a schedule for which the colouring is maximal. -/
theorem isMaximal_colouring (k : ℕ) (hk : 2 ≤ k) (r : Omega1 → Option Request)
    (hr : ∀ q : Request, ∀ ξ, ∃ β, ξ < β ∧ q.δ < β ∧ r β = some q) (τ : Omega1 → Test)
    (T : Prop) (hT : T → 3 ≤ k) : IsMaximal (colouring k r τ T) where
  symm := colouring_symm k r τ T
  free := triangleFree_colouring k r τ T hk hT
  maximal d hd := by
    classical
    let R : Set ℕ := {n | ∀ ξ, ∃ y, ξ < y ∧ d y = n}
    -- a bound for the bounded classes
    have hbd : ∀ n, ∃ ξ : Omega1, n ∉ R → ∀ y, d y = n → y ≤ ξ := by
      intro n
      by_cases hn : n ∈ R
      · exact ⟨Classical.arbitrary _, fun h => absurd hn h⟩
      simp only [R, mem_ofPred_eq, not_forall, not_exists, not_and] at hn
      obtain ⟨ξ, hξ⟩ := hn
      exact ⟨ξ, fun _ y hy => le_of_not_gt fun h => hξ y h hy⟩
    choose bd hbd using hbd
    obtain ⟨ξ, hξ⟩ := exists_gt_of_countable (countable_range bd)
    -- a countable initial segment which meets every unbounded class infinitely often
    have hstep : ∀ n ∈ R, ∃ s : ℕ → Omega1, StrictMono s ∧ ∀ i, d (s i) = n := by
      intro n hn
      choose g hg hd using hn
      let s : ℕ → Omega1 := fun i => Nat.rec (g (Classical.arbitrary _)) (fun _ x => g x) i
      refine ⟨s, strictMono_nat_of_lt_succ fun i => hg _, fun i => ?_⟩
      cases i <;> exact hd _
    choose s hs hsd using hstep
    obtain ⟨δ, hδ⟩ := exists_gt_of_countable
      (countable_iUnion fun n : R => countable_range (s n.1 n.2))
    let q : Request := ⟨δ, fun w => d w.1, R, fun n hn => by
      have hmem : ∀ i, s n hn i < δ := fun i =>
        hδ _ (mem_iUnion.2 ⟨⟨n, hn⟩, i, rfl⟩)
      refine infinite_of_injective_forall_mem (f := fun i => (⟨s n hn i, hmem i⟩ : Iio δ))
        (fun a b e => (hs n hn).injective (congrArg Subtype.val e :)) fun i => hsd n hn i⟩
    obtain ⟨β, hξβ, hδβ, hrβ⟩ := hr q ξ
    have hdβ : d β ∈ R := by
      by_contra h
      exact ((hbd _ h β rfl).trans_lt ((hξ _ ⟨_, rfl⟩).trans hξβ)).false
    obtain ⟨-, -, hreq, -⟩ := fits_column k r τ T hk hT β
    obtain ⟨w, hw, he⟩ := hreq q hrβ hδβ (fun x y hxy h1 h2 =>
      hd x.1 y.1 (fun e => hxy (Subtype.ext e)) h1 h2) (d β) hdβ
    have hwβ : w.1 < β := lt_trans w.2 hδβ
    have hc : colouring k r τ T w.1 β = d β := (colouring_of_lt k r τ T hwβ).trans he
    exact hd w.1 β hwβ.ne (hw.trans hc.symm) hc.symm

/-- `X` carries a `δ`-colouring for `c`: binary labels such that the labels of two vertices
differ at the coordinate given by the colour of the edge between them. -/
def HasLabels (c : Omega1 → Omega1 → ℕ) (X : Set Omega1) : Prop :=
  ∃ lab : Omega1 → ℕ → Bool, ∀ x ∈ X, ∀ y ∈ X, x ≠ y → lab x (c x y) ≠ lab y (c x y)

/-- An uncountable set of labels contains a test. -/
theorem exists_test_of_labels {c : Omega1 → Omega1 → ℕ} {X : Set Omega1} (hX : ¬X.Countable)
    (lab : Omega1 → ℕ → Bool)
    (hlab : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → lab x (c x y) ≠ lab y (c x y)) :
    ∃ t : Test, t.A ⊆ X ∧ ∀ a : t.A, t.h a = lab a.1 := by
  classical
  have hinj : InjOn lab X := by
    intro x hx y hy e
    by_contra hne
    exact hlab x hx y hy hne (by rw [e])
  -- the cylinders: vertices whose labels begin with `p`
  let cyl : (Σ m, Fin m → Bool) → Set Omega1 := fun p =>
    {x | x ∈ X ∧ ∀ i : Fin p.1, lab x i = p.2 i}
  let X' : Set Omega1 := X \ ⋃ p ∈ {p | (cyl p).Countable}, cyl p
  have hX' : ¬X'.Countable := fun h => by
    refine hX ((h.union ((to_countable {p | (cyl p).Countable}).biUnion fun p hp => hp)).mono
      fun x hx => ?_)
    by_cases hx' : x ∈ ⋃ p ∈ {p | (cyl p).Countable}, cyl p
    exacts [Or.inr hx', Or.inl ⟨hx, hx'⟩]
  have hbig : ∀ x ∈ X', ∀ m, (cyl ⟨m, fun i => lab x i⟩ ∩ X').Infinite := by
    intro x hx m
    have hx0 : x ∈ cyl ⟨m, fun i => lab x i⟩ := ⟨hx.1, fun _ => rfl⟩
    have hun : ¬(cyl ⟨m, fun i => lab x i⟩).Countable := fun h =>
      hx.2 (mem_biUnion (x := ⟨m, fun i => lab x i⟩) h hx0)
    have hun' : ¬(cyl ⟨m, fun i => lab x i⟩ ∩ X').Countable := fun h => by
      refine hun ((h.union ((to_countable {p | (cyl p).Countable}).biUnion fun p hp => hp)).mono
        fun y hy => ?_)
      by_cases hy' : y ∈ ⋃ p ∈ {p | (cyl p).Countable}, cyl p
      exacts [Or.inr hy', Or.inl ⟨hy, hy.1, hy'⟩]
    exact fun hfin => hun' hfin.countable
  -- countably many vertices meeting every cylinder of `X'` infinitely often
  have pick : ∀ p, ∃ s : Set Omega1, s.Countable ∧ s ⊆ cyl p ∩ X' ∧
      ((cyl p ∩ X').Infinite → s.Infinite) := by
    intro p
    by_cases h : (cyl p ∩ X').Infinite
    · let g := Set.Infinite.natEmbedding _ h
      refine ⟨range fun i => (g i).1, countable_range _, ?_, fun _ => ?_⟩
      · rintro _ ⟨i, rfl⟩
        exact (g i).2
      · exact infinite_range_of_injective fun a b e => g.injective (Subtype.ext e)
    · exact ⟨∅, countable_empty, empty_subset _, fun h' => absurd h' h⟩
  choose s hsc hss hsi using pick
  let A : Set Omega1 := ⋃ p, s p
  have hAX' : A ⊆ X' := iUnion_subset fun p => (hss p).trans inter_subset_right
  have hAX : A ⊆ X := hAX'.trans sdiff_subset
  -- in a cylinder around any label of `A` there are infinitely many labels of `A`
  have hmany : ∀ a ∈ A, ∀ m, {y | y ∈ A ∧ ∀ i < m, lab y i = lab a i}.Infinite := by
    intro a ha m
    refine (hsi _ (hbig a (hAX' ha) m)).mono fun y hy => ?_
    exact ⟨mem_iUnion.2 ⟨_, hy⟩, fun i hi => (hss _ hy).1.2 ⟨i, hi⟩⟩
  have hAinf : A.Infinite := by
    obtain ⟨x, hx⟩ : X'.Nonempty := nonempty_iff_ne_empty.2 fun h => hX' (h ▸ countable_empty)
    refine (hsi _ (hbig x hx 0)).mono fun y hy => mem_iUnion.2 ⟨_, hy⟩
  -- the coordinates at which two labels of `A` differ
  let S : Set ℕ := {n | ∃ a ∈ A, ∃ b ∈ A, lab a n ≠ lab b n}
  have hS : S.Infinite := by
    intro hfin
    have := hfin.to_subtype
    refine hAinf (Set.Finite.of_finite_image (f := fun a => fun n : S => lab a n.1)
      (toFinite _) fun a ha b hb e => ?_)
    refine hinj (hAX ha) (hAX hb) (funext fun n => ?_)
    by_contra hne
    exact hne (congrFun e ⟨n, a, ha, b, hb, hne⟩)
  refine ⟨⟨A, countable_iUnion hsc, fun a => lab a.1, hS.mono fun n hn b => ?_⟩, hAX,
    fun _ => rfl⟩
  obtain ⟨a, ha, a', ha', hne⟩ := hn
  obtain ⟨w, hw, hwb⟩ : ∃ w ∈ A, lab w n = b := by
    by_cases h : lab a n = b
    · exact ⟨a, ha, h⟩
    · refine ⟨a', ha', ?_⟩
      revert hne h
      cases lab a n <;> cases lab a' n <;> cases b <;> simp
  have hinf := hmany w hw (n + 1)
  intro hfin
  refine hinf ((hfin.image Subtype.val).subset fun y hy => ?_)
  exact ⟨⟨y, hy.1⟩, (hy.2 n (Nat.lt_succ_self n)).trans hwb, rfl⟩

/-- **Theorem 2** (Problem 5.4 of Lambie-Hanson and Soukup). Under the continuum hypothesis
there is a maximal triangle-free colouring on `ℵ₁` vertices, with at most three earlier
neighbours of each colour at each vertex, such that no uncountable set of vertices carries a
`δ`-colouring. -/
theorem exists_isMaximal_without_labels (CH : (𝔠 : Cardinal.{0}) = ℵ_ 1) :
    ∃ c : Omega1 → Omega1 → ℕ, IsMaximal c ∧ ColumnBound c 3 ∧
      ∀ X : Set Omega1, ¬X.Countable → ¬HasLabels c X := by
  have := nonempty_test
  have hcard : #Test ≤ #Omega1 := (mk_test CH).trans_eq mk_omega1.symm
  obtain ⟨emb⟩ := (Cardinal.le_def _ _).1 hcard
  have hτ : Function.Surjective (Function.invFun emb) := Function.invFun_surjective emb.injective
  obtain ⟨r, hr⟩ := exists_schedule CH
  set τ := Function.invFun emb
  have hT : True → 3 ≤ 3 := fun _ => le_rfl
  refine ⟨colouring 3 r τ True, isMaximal_colouring 3 (by norm_num) r hr τ True hT,
    fun β n => colouring_column_bound 3 r τ True (by norm_num) hT β n, fun X hX ⟨lab, hlab⟩ => ?_⟩
  obtain ⟨t, htX, hth⟩ := exists_test_of_labels hX lab hlab
  obtain ⟨i, hi⟩ := hτ t
  obtain ⟨b, hb⟩ := exists_gt_of_countable (t.countable.insert i)
  obtain ⟨β, hβX, hβ⟩ : ∃ β ∈ X, b < β := by
    by_contra! h
    exact hX ((countable_Iic b).mono h)
  obtain ⟨-, -, -, htest⟩ := fits_column 3 r τ True (by norm_num) hT β
  have hact : Active τ β i := by
    refine ⟨(hb i (mem_insert _ _)).trans hβ, ?_⟩
    rw [hi]
    exact fun a ha => (hb a (mem_insert_of_mem _ ha)).trans hβ
  obtain ⟨n, a, a', ha, ha', hne⟩ := htest trivial i hact
  have haX : a.1 ∈ X := htX (hi ▸ a.2)
  have ha'X : a'.1 ∈ X := htX (hi ▸ a'.2)
  have key : ∀ z : (τ i).A, ∀ hz : z.1 < β, z.1 ∈ X → column 3 r τ True β ⟨z.1, hz⟩ = n →
      (τ i).h z n ≠ lab β n := by
    intro z hz hzX he
    have hc : colouring 3 r τ True z.1 β = n := (colouring_of_lt _ _ _ _ hz).trans he
    have h1 := hlab z.1 hzX β hβX hz.ne
    rw [hc] at h1
    have e : (τ i).h z = lab z.1 := by
      subst hi
      exact hth z
    rwa [e]
  have h1 := key a _ haX ha
  have h2 := key a' _ ha'X ha'
  revert hne h1 h2
  cases (τ i).h a n <;> cases (τ i).h a' n <;> cases lab β n <;> simp

/-- Under the continuum hypothesis two earlier neighbours of each colour suffice for
maximality. -/
theorem exists_isMaximal_columnBound_two (CH : (𝔠 : Cardinal.{0}) = ℵ_ 1) :
    ∃ c : Omega1 → Omega1 → ℕ, IsMaximal c ∧ ColumnBound c 2 := by
  have := nonempty_test
  obtain ⟨r, hr⟩ := exists_schedule CH
  let τ : Omega1 → Test := fun _ => Classical.arbitrary _
  refine ⟨colouring 2 r τ False, isMaximal_colouring 2 le_rfl r hr τ False False.elim,
    fun β n => colouring_column_bound 2 r τ False le_rfl False.elim β n⟩

/-- One earlier neighbour of each colour does not suffice: a symmetric colouring of the
countable ordinals which is injective in each column is never maximal. -/
theorem not_isMaximal_of_columnBound_one (c : Omega1 → Omega1 → ℕ) (hc : ColumnBound c 1) :
    ¬IsMaximal c := by
  classical
  intro h
  -- the two least vertices
  obtain ⟨v₀, -, h0⟩ := wellFounded_lt.has_min (univ : Set Omega1) univ_nonempty
  obtain ⟨v₁, h1, h1min⟩ := wellFounded_lt.has_min ({v₀}ᶜ : Set Omega1)
    (Set.Infinite.nonempty (Set.Finite.infinite_compl (finite_singleton v₀)))
  have h01 : v₀ < v₁ := lt_of_le_of_ne (le_of_not_gt (h0 v₁ trivial)) (Ne.symm h1)
  have hlow : ∀ x < v₁, x = v₀ := fun x hx => by
    by_contra hne
    exact h1min x hne hx
  have uniq : ∀ x y β, x < β → y < β → c x β = c y β → x = y := by
    intro x y β hx hy e
    obtain ⟨hfin, hle⟩ := hc β (c x β)
    exact (ncard_le_one hfin).1 hle x ⟨hx, rfl⟩ y ⟨hy, e.symm⟩
  obtain ⟨i, hi⟩ : ∃ i, i ≠ c v₀ v₁ := ⟨c v₀ v₁ + 1, Nat.succ_ne_self _⟩
  let d : Omega1 → ℕ := fun β =>
    if β ≤ v₁ then i else if c v₀ β = i then c v₁ β else c v₀ β
  have hlate : ∀ β, v₁ < β → d β ≠ i ∧ ∃ z, (z = v₀ ∨ z = v₁) ∧ d β = c z β := by
    intro β hβ
    have hd : d β = if c v₀ β = i then c v₁ β else c v₀ β := ite_eq_right (not_le.2 hβ)
    by_cases h : c v₀ β = i
    · rw [ite_eq_left h] at hd
      refine ⟨fun e => h01.ne ?_, v₁, Or.inr rfl, hd⟩
      exact uniq v₀ v₁ β (h01.trans hβ) hβ (h.trans (e.symm.trans hd))
    · rw [ite_eq_right h] at hd
      exact ⟨hd ▸ h, v₀, Or.inl rfl, hd⟩
  have early : ∀ β, β ≤ v₁ → d β = i := fun β h => ite_eq_left h
  -- it is enough to consider a collision with `x < y`
  have key : ∀ x y, x < y → d x = c x y → d y = c x y → False := by
    intro x y hxy hx hy
    rcases le_or_gt y v₁ with hyv | hyv
    · have hx0 : x = v₀ := hlow x (hxy.trans_le hyv)
      have hy1 : y = v₁ := le_antisymm hyv (le_of_not_gt fun h => hxy.ne (hx0.trans (hlow y h).symm))
      rw [early y hyv, hx0, hy1] at hy
      exact hi hy
    · obtain ⟨hne, z, hz, hdz⟩ := hlate y hyv
      have hzy : z < y := by
        rcases hz with rfl | rfl
        exacts [h01.trans hyv, hyv]
      have hxz : x = z := uniq x z y hxy hzy (hy.symm.trans hdz)
      have hxv : x ≤ v₁ := by
        rcases hz with rfl | rfl
        exacts [hxz ▸ h01.le, hxz.le]
      exact hne (hy.trans (hx.symm.trans (early x hxv)))
  refine h.maximal d fun x y hxy hx hy => ?_
  rcases lt_or_gt_of_ne hxy with h' | h'
  · exact key x y h' hx hy
  · exact key y x h' (h.symm x y ▸ hy) (h.symm x y ▸ hx)

end TriangleFreeColourings
