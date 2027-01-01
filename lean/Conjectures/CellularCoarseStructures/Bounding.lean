import Conjectures.CellularCoarseStructures.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Order
import Mathlib.Order.Filter.Cofinite
import Mathlib.Order.Filter.Finite

/-!
# Locally finite structures of weight `𝔟`

Lemma 2.1 (P. Simon) and Theorem 1(4) of the written proof. The case `𝔟 = 𝔡` of the lemma
is argued directly from a dominating family of size `𝔟`, so the interval partition
characterization of `𝔡` is not used.
-/

namespace CellularCoarseStructures

open Set Cardinal Filter

/-- `f ≤* g`. -/
def LeStar (f g : ℕ → ℕ) : Prop := ∀ᶠ n in atTop, f n ≤ g n

theorem LeStar.refl (f : ℕ → ℕ) : LeStar f f := Eventually.of_forall fun _ => le_rfl

theorem LeStar.trans {f g h : ℕ → ℕ} (h₁ : LeStar f g) (h₂ : LeStar g h) : LeStar f h := by
  filter_upwards [h₁, h₂] with n a b using a.trans b

/-- The bounding number. -/
noncomputable def bb : Cardinal.{0} :=
  sInf {κ | ∃ S : Set (ℕ → ℕ), #S = κ ∧ ∀ g, ∃ f ∈ S, ¬ LeStar f g}

theorem exists_unbounded : ∃ S : Set (ℕ → ℕ), #S = bb ∧ ∀ g, ∃ f ∈ S, ¬ LeStar f g := by
  have h : {κ : Cardinal.{0} | ∃ S : Set (ℕ → ℕ), #S = κ ∧ ∀ g, ∃ f ∈ S, ¬ LeStar f g}.Nonempty := by
    refine ⟨_, univ, rfl, fun g => ⟨fun n => g n + 1, mem_univ _, fun h => ?_⟩⟩
    obtain ⟨n, hn⟩ := h.exists
    have : g n + 1 ≤ g n := hn
    omega
  exact csInf_mem h

theorem bounded_of_lt_bb {S : Set (ℕ → ℕ)} (h : #S < bb) : ∃ g, ∀ f ∈ S, LeStar f g := by
  by_contra! hc
  exact h.not_ge (csInf_le' ⟨S, rfl, hc⟩)

theorem bounded_of_mk_lt_bb {α : Type} (F : α → ℕ → ℕ) (h : #α < bb) :
    ∃ g, ∀ a, LeStar (F a) g := by
  obtain ⟨g, hg⟩ := bounded_of_lt_bb (S := range F) (mk_range_le.trans_lt h)
  exact ⟨g, fun a => hg _ ⟨a, rfl⟩⟩

theorem bounded_of_countable {α : Type} [Countable α] (F : α → ℕ → ℕ) :
    ∃ g, ∀ a, LeStar (F a) g := by
  rcases isEmpty_or_nonempty α with _ | _
  · exact ⟨0, fun a => (IsEmpty.false a).elim⟩
  obtain ⟨e, he⟩ := exists_surjective_nat α
  refine ⟨fun m => (Finset.range (m + 1)).sup fun i => F (e i) m, fun a => ?_⟩
  obtain ⟨i, rfl⟩ := he a
  filter_upwards [eventually_ge_atTop i] with m hm
  exact Finset.le_sup (f := fun i => F (e i) m) (Finset.mem_range.2 (by omega))

theorem aleph0_lt_bb : ℵ₀ < bb := by
  by_contra! h
  obtain ⟨S, hS, hu⟩ := exists_unbounded
  have : Countable S := mk_le_aleph0_iff.1 (hS.le.trans h)
  obtain ⟨g, hg⟩ := bounded_of_countable (α := S) (fun f => f.1)
  obtain ⟨f, hf, hfg⟩ := hu g
  exact hfg (hg ⟨f, hf⟩)

theorem bb_le_continuum : bb ≤ 𝔠 := by
  obtain ⟨S, hS, -⟩ := exists_unbounded
  rw [← hS]
  exact (mk_set_le S).trans (by simp)

theorem mk_finset_lt_bb {α : Type} (h : #α < bb) : #(Finset α) < bb := by
  rcases finite_or_infinite α with _ | _
  · have := Fintype.ofFinite α
    exact (lt_aleph0_of_finite _).trans aleph0_lt_bb
  · rwa [mk_finset_of_infinite]

/-- The index set of an enumeration of length `𝔟`. -/
abbrev Idx : Type := bb.ord.ToType

theorem mk_Idx : #Idx = bb := by simp [Idx]

instance : Nonempty Idx := by
  rw [← mk_ne_zero_iff, mk_Idx]
  exact (aleph0_pos.trans aleph0_lt_bb).ne'

theorem mk_Iio_Idx (i : Idx) : #(Iio i) < bb := (Cardinal.mk_Iio_lt i (by simp)).trans_eq mk_Idx

/-- A strictly increasing function above `h`. -/
def incr (h : ℕ → ℕ) (n : ℕ) : ℕ := ∑ i ∈ Finset.range (n + 1), (h i + 1)

theorem strictMono_incr (h : ℕ → ℕ) : StrictMono (incr h) :=
  strictMono_nat_of_lt_succ fun n => by
    simp only [incr, Finset.sum_range_succ _ (n + 1)]
    omega

theorem le_incr (h : ℕ → ℕ) (n : ℕ) : h n ≤ incr h n := by
  have : h n + 1 ≤ incr h n :=
    Finset.single_le_sum (f := fun i => h i + 1) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_self n))
  omega

/-- An unbounded sequence of length `𝔟` of increasing functions, increasing for `≤*`. -/
theorem exists_unbounded_chain :
    ∃ f : Idx → ℕ → ℕ, (∀ a, StrictMono (f a)) ∧ (∀ a b, a ≤ b → LeStar (f a) (f b)) ∧
      ∀ g, ∃ a, ¬ LeStar (f a) g := by
  obtain ⟨S, hS, hu⟩ := exists_unbounded
  obtain ⟨e⟩ : Nonempty (Idx ≃ S) := Cardinal.eq.1 (mk_Idx.trans hS.symm)
  have step : ∀ (a : Idx) (prev : ∀ b, b < a → ℕ → ℕ),
      ∃ f : ℕ → ℕ, StrictMono f ∧ LeStar (e a).1 f ∧ ∀ b (hb : b < a), LeStar (prev b hb) f := by
    intro a prev
    obtain ⟨g, hg⟩ := bounded_of_mk_lt_bb (fun b : Iio a => prev b.1 b.2) (mk_Iio_Idx a)
    refine ⟨incr fun n => max (g n) ((e a).1 n), strictMono_incr _, ?_, fun b hb => ?_⟩
    · exact Eventually.of_forall fun n =>
        (le_max_right _ _).trans (le_incr (fun n => max (g n) ((e a).1 n)) n)
    · exact (hg ⟨b, hb⟩).trans (Eventually.of_forall fun n =>
        (le_max_left _ _).trans (le_incr (fun n => max (g n) ((e a).1 n)) n))
  let f : Idx → ℕ → ℕ := wellFounded_lt.fix fun a prev => Classical.choose (step a prev)
  have hf : ∀ a, StrictMono (f a) ∧ LeStar (e a).1 (f a) ∧ ∀ b, b < a → LeStar (f b) (f a) := by
    intro a
    have : f a = Classical.choose (step a fun b _ => f b) := wellFounded_lt.fix_eq _ a
    rw [this]
    exact Classical.choose_spec (step a fun b _ => f b)
  refine ⟨f, fun a => (hf a).1, fun a b hab => ?_, fun g => ?_⟩
  · rcases hab.lt_or_eq with h | rfl
    · exact (hf b).2.2 a h
    · exact LeStar.refl _
  · obtain ⟨s, hs, hsg⟩ := hu g
    refine ⟨e.symm ⟨s, hs⟩, fun h => hsg ?_⟩
    have := (hf (e.symm ⟨s, hs⟩)).2.1
    rw [e.apply_symm_apply] at this
    exact this.trans h

/-- `D` misses infinitely many of the intervals `[w n, w (n+1))`. -/
def Misses (D : Set ℕ) (w : ℕ → ℕ) : Prop := ∃ᶠ n in atTop, Disjoint D (Ico (w n) (w (n + 1)))

/-- A family with all finite intersections infinite that is not meager in the sense used here. -/
def GoodBase (D : Idx → Set ℕ) : Prop :=
  (∀ F : Finset Idx, (⋂ a ∈ F, D a).Infinite) ∧ ∀ w : ℕ → ℕ, StrictMono w → ∃ a, Misses (D a) w

/-- The case in which no family of size `𝔟` is dominating. -/
theorem exists_goodBase_of_not_dominating
    (hnd : ∀ F : Idx → ℕ → ℕ, ∃ g, ∀ a, ¬ LeStar g (F a)) : ∃ D, GoodBase D := by
  obtain ⟨f, hmono, hchain, hunb⟩ := exists_unbounded_chain
  obtain ⟨g₀, hg₀⟩ := hnd f
  set g := incr g₀ with hg
  have hgm : StrictMono g := strictMono_incr _
  have h0 : LeStar g₀ g := Eventually.of_forall fun n => le_incr g₀ n
  have hng : ∀ a, ¬ LeStar g (f a) := fun a h => hg₀ a (h0.trans h)
  refine ⟨fun a => {n | f a n < g n}, fun F => ?_, fun w hw => ?_⟩
  · -- finite intersections are infinite
    obtain ⟨m, hm⟩ : ∃ m, ∀ a ∈ F, a ≤ m := F.exists_le
    have hev : ∀ᶠ n in atTop, ∀ a ∈ F, f a n ≤ f m n :=
      (Filter.eventually_all_finset F).2 fun a ha => hchain a m (hm a ha)
    have hfr : ∃ᶠ n in atTop, f m n < g n := by
      refine (not_eventually.1 (hng m)).mono fun n hn => ?_
      omega
    refine Nat.frequently_atTop_iff_infinite.1 ((hfr.and_eventually hev).mono fun n hn => ?_)
    exact mem_iInter₂.2 fun a ha => (hn.2 a ha).trans_lt hn.1
  · by_contra! hc
    -- every `D a` meets almost every interval, so the functions `f a` are bounded
    let k : ℕ → ℕ := fun m => Nat.findGreatest (fun n => w n ≤ m) m
    let h : ℕ → ℕ := fun m => g (w (k m + 2))
    obtain ⟨a, ha⟩ := hunb h
    refine ha ?_
    have hca := hc a
    rw [Misses, not_frequently, eventually_atTop] at hca
    obtain ⟨N, hN⟩ := hca
    filter_upwards [eventually_ge_atTop (w N)] with m hm
    have hNm : N ≤ m := (hw.le_apply : N ≤ w N).trans hm
    have hNk : N ≤ k m := Nat.le_findGreatest hNm hm
    have hlt : m < w (k m + 1) := by
      by_contra! hle
      have h1 : k m + 1 ≤ m := hw.le_apply.trans hle
      exact Nat.findGreatest_is_greatest (P := fun n => w n ≤ m) (Nat.lt_succ_self (k m)) h1 hle
    obtain ⟨j, hjD, hj⟩ := not_disjoint_iff.1 (hN (k m + 1) (by omega))
    calc f a m ≤ f a j := (hmono a).monotone (hlt.le.trans hj.1)
      _ ≤ g j := le_of_lt hjD
      _ ≤ g (w (k m + 2)) := hgm.monotone hj.2.le

/-- One step of the recursion in the case of a dominating family: given fewer than `𝔟`
infinite sets, there is a set meeting all of them in infinite sets which has gaps that are
long with respect to `g`. -/
theorem exists_step {α : Type} (C : α → Set ℕ) (hα : #α < bb) (hC : ∀ a, (C a).Infinite)
    (g : ℕ → ℕ) :
    ∃ D : Set ℕ, (∀ a, (C a ∩ D).Infinite) ∧
      ∀ N, ∃ z, N ≤ z ∧ Disjoint D (Ico z (g z)) := by
  have hex : ∀ a n, ∃ m, g n < m ∧ (C a ∩ Ico n m).Nonempty := by
    intro a n
    obtain ⟨c, hc, hnc⟩ := (hC a).exists_gt n
    exact ⟨max (g n) c + 1, by omega, c, hc, hnc.le, by omega⟩
  choose hC' hgC hne using hex
  obtain ⟨h, hh⟩ := bounded_of_mk_lt_bb hC' hα
  let h' : ℕ → ℕ := fun n => max (max (h n) (g n)) n + 1
  let y : ℕ → ℕ := fun i => h'^[i] 0
  have hy : ∀ i, y (i + 1) = h' (y i) := fun i => Function.iterate_succ_apply' h' i 0
  have hym : StrictMono y := strictMono_nat_of_lt_succ fun i => by
    rw [hy]; simp only [h']; omega
  refine ⟨⋃ i, Ico (y (2 * i)) (y (2 * i + 1)), fun a => ?_, fun N => ?_⟩
  · refine infinite_of_forall_exists_gt fun K => ?_
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hh a)
    set i := max n₀ (K + 1) with hi
    have h2 : 2 * i ≤ y (2 * i) := hym.le_apply
    obtain ⟨c, hcC, hc1, hc2⟩ := hne a (y (2 * i))
    have h3 : hC' a (y (2 * i)) ≤ y (2 * i + 1) := by
      rw [hy]
      have := hn₀ (y (2 * i)) (by omega)
      simp only [h']; omega
    exact ⟨c, ⟨hcC, mem_iUnion.2 ⟨i, hc1, hc2.trans_le h3⟩⟩, by omega⟩
  · refine ⟨y (2 * N + 1), le_trans (by omega) (hym.le_apply : 2 * N + 1 ≤ y (2 * N + 1)), ?_⟩
    rw [Set.disjoint_left]
    rintro x hx ⟨hx1, hx2⟩
    obtain ⟨i, hi1, hi2⟩ := mem_iUnion.1 hx
    have hx3 : x < y (2 * N + 2) := by
      refine hx2.trans_le ?_
      rw [show 2 * N + 2 = (2 * N + 1) + 1 from rfl, hy (2 * N + 1)]
      simp only [h']; omega
    have a1 : 2 * N + 1 < 2 * i + 1 := hym.lt_iff_lt.1 (hx1.trans_lt hi2)
    have a2 : 2 * i < 2 * N + 2 := hym.lt_iff_lt.1 (hi1.trans_lt hx3)
    omega

/-- The case in which some family of size `𝔟` is dominating. -/
theorem exists_goodBase_of_dominating (F : Idx → ℕ → ℕ) (hF : ∀ f, ∃ a, LeStar f (F a)) :
    ∃ D, GoodBase D := by
  let Spec : (a : Idx) → (∀ b, b < a → Set ℕ) → Set ℕ → Prop := fun a prev D =>
    (∀ s : Finset (Iio a), ((⋂ b ∈ s, prev b.1 b.2) ∩ D).Infinite) ∧
      ∀ N, ∃ z, N ≤ z ∧ Disjoint D (Ico z (F a z))
  let D : Idx → Set ℕ := wellFounded_lt.fix fun a prev => Classical.epsilon (Spec a prev)
  have hD : ∀ a, D a = Classical.epsilon (Spec a fun b _ => D b) := fun a =>
    wellFounded_lt.fix_eq _ a
  have hspec : ∀ a, Spec a (fun b _ => D b) (D a) := by
    intro a
    induction a using WellFoundedLT.induction with
    | ind a ih =>
      have hinf : ∀ s : Finset (Iio a), (⋂ b ∈ s, D b.1).Infinite := by
        intro s
        rcases s.eq_empty_or_nonempty with rfl | hs
        · simpa using infinite_univ
        obtain ⟨m, hms, hm⟩ := s.exists_maximal hs
        have hle : ∀ b ∈ s, b.1 ≤ m.1 := fun b hb =>
          (le_total b m).elim id fun h => hm hb h
        let t : Finset (Iio m.1) := (s.image Subtype.val).subtype (· < m.1)
        refine ((ih m.1 m.2).1 t).mono fun x hx => mem_iInter₂.2 fun b hb => ?_
        rcases (hle b hb).lt_or_eq with h | h
        · exact mem_iInter₂.1 hx.1 ⟨b.1, h⟩ (Finset.mem_subtype.2 (Finset.mem_image_of_mem _ hb))
        · rw [h]; exact hx.2
      rw [hD a]
      refine Classical.epsilon_spec (p := Spec a fun b _ => D b) ?_
      exact exists_step (fun s : Finset (Iio a) => ⋂ b ∈ s, D b.1)
        (mk_finset_lt_bb (mk_Iio_Idx a)) hinf (F a)
  refine ⟨D, fun s => ?_, fun w hw => ?_⟩
  · rcases s.eq_empty_or_nonempty with rfl | hs
    · simpa using infinite_univ
    obtain ⟨m, hms, hm⟩ := s.exists_maximal hs
    have hle : ∀ b ∈ s, b ≤ m := fun b hb => (le_total b m).elim id fun h => hm hb h
    let t : Finset (Iio m) := s.subtype (· < m)
    refine ((hspec m).1 t).mono fun x hx => mem_iInter₂.2 fun b hb => ?_
    rcases (hle b hb).lt_or_eq with h | rfl
    · exact mem_iInter₂.1 hx.1 ⟨b, h⟩ (Finset.mem_subtype.2 hb)
    · exact hx.2
  · obtain ⟨a, ha⟩ := hF fun z => w (z + 1)
    refine ⟨a, frequently_atTop.2 fun N => ?_⟩
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ha
    obtain ⟨z, hz, hdis⟩ := (hspec a).2 (max n₀ (w N))
    have hex : ∃ k, z ≤ w k := ⟨z, hw.le_apply⟩
    have hkz : Nat.find hex ≤ z := Nat.find_min' hex hw.le_apply
    have hNk : N ≤ Nat.find hex := by
      have : w N ≤ w (Nat.find hex) := le_trans (by omega) (Nat.find_spec hex)
      exact hw.le_iff_le.1 this
    refine ⟨Nat.find hex, hNk, hdis.mono_right (Ico_subset_Ico (Nat.find_spec hex) ?_)⟩
    exact (hw.monotone (by omega : Nat.find hex + 1 ≤ z + 1)).trans (hn₀ z (by omega))

/-- Lemma 2.1: there is a good family of size `𝔟`. -/
theorem exists_goodBase : ∃ D, GoodBase D := by
  by_cases h : ∀ F : Idx → ℕ → ℕ, ∃ g, ∀ a, ¬ LeStar g (F a)
  · exact exists_goodBase_of_not_dominating h
  · push Not at h
    obtain ⟨F, hF⟩ := h
    exact exists_goodBase_of_dominating F hF

/-! ### The structure -/

/-- The relation `E_D`: no element of `D` separates `x` from `y`. -/
def cutSetoid (D : Set ℕ) : Setoid ℕ where
  r x y := ∀ d ∈ D, (d < x ↔ d < y)
  iseqv := ⟨fun _ _ _ => Iff.rfl, fun h d hd => (h d hd).symm,
    fun h₁ h₂ d hd => (h₁ d hd).trans (h₂ d hd)⟩

theorem cutSetoid_anti {D D' : Set ℕ} (h : D' ⊆ D) : cutSetoid D ≤ cutSetoid D' :=
  fun _ _ hxy d hd => hxy d (h hd)

theorem finite_cutSetoid {D : Set ℕ} (hD : D.Infinite) (x : ℕ) :
    {y | (cutSetoid D).r x y}.Finite := by
  obtain ⟨d, hd, hxd⟩ := hD.exists_gt x
  refine (finite_Iic d).subset fun y hy => ?_
  by_contra hc
  have := (hy d hd).2 (not_le.1 hc)
  omega

/-- The members of the base: finite intersections of the good family with an initial
segment removed. -/
def tail (D : Idx → Set ℕ) (p : Finset Idx × ℕ) : Set ℕ := (⋂ a ∈ p.1, D a) \ Iio p.2

theorem tail_infinite {D : Idx → Set ℕ} (hD : GoodBase D) (p) : (tail D p).Infinite :=
  (hD.1 p.1).sdiff (finite_Iio p.2)

theorem mk_tail_index : #(Finset Idx × ℕ) = bb := by
  have : Infinite Idx := by
    rw [infinite_iff, mk_Idx]; exact aleph0_lt_bb.le
  rw [mk_prod, lift_id, lift_id, mk_finset_of_infinite, mk_Idx, mk_nat]
  exact mul_aleph0_eq aleph0_lt_bb.le

/-- Theorem 1(4), the upper bound: an inseparated cellular locally finite structure of
weight at most `𝔟`. -/
theorem exists_inseparated_weight_le_bb :
    ∃ 𝓔 : CoarseStructure, Cellular 𝓔 ∧ LocallyFinite 𝓔 ∧ Inseparated 𝓔 ∧ weight 𝓔 ≤ bb := by
  classical
  obtain ⟨D, hD⟩ := exists_goodBase
  let B : Finset Idx × ℕ → Setoid ℕ := fun p => cutSetoid (tail D p)
  have hd : ∀ p q, ∃ r, B p ≤ B r ∧ B q ≤ B r := by
    intro p q
    refine ⟨(p.1 ∪ q.1, max p.2 q.2), cutSetoid_anti ?_, cutSetoid_anti ?_⟩
    all_goals
      rintro x ⟨hx, hk⟩
      refine ⟨mem_iInter₂.2 fun a ha => mem_iInter₂.1 hx a (by simp [ha]), ?_⟩
      simp only [mem_Iio, not_lt] at hk ⊢
      omega
  have hcov : ∀ x y, ∃ p, (B p).r x y := by
    intro x y
    refine ⟨(∅, max x y), fun d hd => ?_⟩
    have := hd.2
    simp only [mem_Iio, not_lt] at this
    omega
  refine ⟨ofBase B hd hcov, cellular_ofBase B hd hcov,
    locallyFinite_ofBase B hd hcov (fun p x => finite_cutSetoid (tail_infinite hD p) x), ?_,
    (weight_ofBase_le B hd hcov).trans mk_tail_index.le⟩
  intro A A' hA hA'
  -- intervals each of which meets both sets
  have hex : ∀ n : ℕ, ∃ m, (∃ a ∈ A, n ≤ a ∧ a < m) ∧ (∃ a ∈ A', n ≤ a ∧ a < m) ∧ n < m := by
    intro n
    obtain ⟨a, ha, hna⟩ := hA.exists_gt n
    obtain ⟨b, hb, hnb⟩ := hA'.exists_gt n
    exact ⟨max a b + 1, ⟨a, ha, hna.le, by omega⟩, ⟨b, hb, hnb.le, by omega⟩, by omega⟩
  choose next h1 h2 h3 using hex
  let w : ℕ → ℕ := fun i => next^[i] 0
  have hw : ∀ i, w (i + 1) = next (w i) := fun i => Function.iterate_succ_apply' next i 0
  have hwm : StrictMono w := strictMono_nat_of_lt_succ fun i => by rw [hw]; exact h3 _
  obtain ⟨a, ha⟩ := hD.2 w hwm
  refine ⟨_, graph_mem_ofBase B hd hcov ({a}, 0), infinite_of_forall_exists_gt fun K => ?_⟩
  obtain ⟨n, hn, hdis⟩ := frequently_atTop.1 ha (K + 1)
  obtain ⟨u, huA, hu1, hu2⟩ := h1 (w n)
  obtain ⟨v, hvA, hv1, hv2⟩ := h2 (w n)
  rw [← hw] at hu2 hv2
  have huv : (B ({a}, 0)).r v u := by
    intro d hd
    have hdD : d ∈ D a := mem_iInter₂.1 hd.1 a (Finset.mem_singleton_self a)
    have := Set.disjoint_left.1 hdis hdD
    rw [mem_Ico] at this
    omega
  refine ⟨u, ⟨⟨u, huA, (B ({a}, 0)).refl' u⟩, ⟨v, hvA, huv⟩⟩, ?_⟩
  have : n ≤ w n := hwm.le_apply
  omega

/-- Theorem 1(4), the lower bound (Banakh, Lemma 4.3): an indiscrete locally finite
structure has weight at least `𝔟`. It need not be cellular. -/
theorem bb_le_weight (𝓔 : CoarseStructure) (hl : LocallyFinite 𝓔) (hi : Indiscrete 𝓔) :
    bb ≤ weight 𝓔 := by
  by_contra! hlt
  obtain ⟨B, hB, hcard⟩ := exists_isBase_weight 𝓔
  have hfin : ∀ (E : B) (n : ℕ), BddAbove (sect E.1 n ∪ cosect E.1 n) := fun E n =>
    ((hl E.1 (hB.1 E.2) n).1.union (hl E.1 (hB.1 E.2) n).2).bddAbove
  choose M hM using hfin
  obtain ⟨g, hg⟩ := bounded_of_mk_lt_bb (fun E : B => M E) (hcard.le.trans_lt hlt)
  -- a set which grows faster than `g`
  let next : ℕ → ℕ := fun n => max (g n) n + 1
  let a : ℕ → ℕ := fun i => next^[i] 0
  have ha : ∀ i, a (i + 1) = next (a i) := fun i => Function.iterate_succ_apply' next i 0
  have ham : StrictMono a := strictMono_nat_of_lt_succ fun i => by
    rw [ha]; simp only [next]; omega
  obtain ⟨E, hE, hI⟩ := hi (range a) (infinite_range_of_injective ham.injective)
  obtain ⟨F, hF, hEF⟩ := hB.2 E hE
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hg ⟨F, hF⟩)
  have hbig : (⋃ j ∈ Iio n₀, cosect F (a j)).Finite :=
    (finite_Iio n₀).biUnion fun j _ => (hl F (hB.1 hF) (a j)).2
  refine hI (((finite_Iio (n₀ + 1)).image a |>.union hbig).subset ?_)
  rintro _ ⟨⟨i, rfl⟩, _, ⟨j, rfl⟩, hne, hij⟩
  have hF' : (a i, a j) ∈ F := hEF hij
  have hij' : j ≠ i := fun h => hne (by rw [h])
  rcases lt_or_gt_of_ne hij' with h | h
  · -- `a j` is smaller
    by_cases hj : j < n₀
    · exact Or.inr (mem_biUnion (x := j) hj hF')
    · exfalso
      have h1 : a i ≤ M ⟨F, hF⟩ (a j) := hM ⟨F, hF⟩ (a j) (Or.inr hF')
      have h2 : M ⟨F, hF⟩ (a j) ≤ g (a j) := hn₀ _ (le_trans (by omega) (ham.le_apply : j ≤ a j))
      have h3 : a (j + 1) ≤ a i := ham.monotone (by omega)
      rw [ha] at h3
      simp only [next] at h3
      omega
  · by_cases hi' : i < n₀
    · exact Or.inl ⟨i, by simp only [mem_Iio]; omega, rfl⟩
    · exfalso
      have h1 : a j ≤ M ⟨F, hF⟩ (a i) := hM ⟨F, hF⟩ (a i) (Or.inl hF')
      have h2 : M ⟨F, hF⟩ (a i) ≤ g (a i) := hn₀ _ (le_trans (by omega) (ham.le_apply : i ≤ a i))
      have h3 : a (i + 1) ≤ a j := ham.monotone (by omega)
      rw [ha] at h3
      simp only [next] at h3
      omega

/-- **Theorem 1(4)** (Problem 2.10 of Banakh and Protasov). The least weight of an
indiscrete cellular locally finite coarse structure on `ℕ` is `𝔟`. -/
theorem isLeast_weight_indiscrete :
    IsLeast {κ | ∃ 𝓔 : CoarseStructure, Cellular 𝓔 ∧ LocallyFinite 𝓔 ∧ Indiscrete 𝓔 ∧
      weight 𝓔 = κ} bb := by
  refine ⟨?_, ?_⟩
  · obtain ⟨𝓔, hc, hl, hs, hw⟩ := exists_inseparated_weight_le_bb
    have hi := hs.indiscrete hc hl
    exact ⟨𝓔, hc, hl, hi, hw.antisymm (bb_le_weight 𝓔 hl hi)⟩
  · rintro _ ⟨𝓔, -, hl, hi, rfl⟩
    exact bb_le_weight 𝓔 hl hi

/-- **Theorem 1(4)**, the inseparated version. -/
theorem isLeast_weight_inseparated :
    IsLeast {κ | ∃ 𝓔 : CoarseStructure, Cellular 𝓔 ∧ LocallyFinite 𝓔 ∧ Inseparated 𝓔 ∧
      weight 𝓔 = κ} bb := by
  refine ⟨?_, ?_⟩
  · obtain ⟨𝓔, hc, hl, hs, hw⟩ := exists_inseparated_weight_le_bb
    exact ⟨𝓔, hc, hl, hs, hw.antisymm (bb_le_weight 𝓔 hl (hs.indiscrete hc hl))⟩
  · rintro _ ⟨𝓔, hc, hl, hs, rfl⟩
    exact bb_le_weight 𝓔 hl (hs.indiscrete hc hl)

end CellularCoarseStructures
