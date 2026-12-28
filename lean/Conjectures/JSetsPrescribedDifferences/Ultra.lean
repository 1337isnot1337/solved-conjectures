import Conjectures.JSetsPrescribedDifferences.Defs
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Option
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.Linarith

/-!
# Idempotent ultrafilters and finite sums

The finite unions theorem is used in the form of an ultrafilter on the finite subsets of `ℕ` that is
idempotent for unions. Its images under summation are idempotent ultrafilters on the integers.
-/

open Finset Filter

namespace JSetsPrescribedDifferences

attribute [local instance] Ultrafilter.add Ultrafilter.addSemigroup

/-- An ultrafilter of finite nonempty sets, idempotent for disjoint unions. -/
structure UnionIdem (p : Ultrafilter (Finset ℕ)) : Prop where
  ne : ∀ᶠ H : Finset ℕ in p, H.Nonempty
  idem : ∀ P : Finset ℕ → Prop,
    (∀ᶠ H : Finset ℕ in p, P H) ↔
      ∀ᶠ H : Finset ℕ in p, ∀ᶠ K : Finset ℕ in p, Disjoint H K ∧ P (H ∪ K)

theorem exists_unionIdem : ∃ p, UnionIdem p := by
  let _ : AddSemigroup (Finset ℕ) := { add := (· ∪ ·), add_assoc := union_assoc }
  let S : Set (Ultrafilter (Finset ℕ)) :=
    ⋂ n : ℕ, {U | ∀ᶠ H : Finset ℕ in U, H.Nonempty ∧ ∀ i ∈ H, n ≤ i}
  obtain ⟨p, hp, hid⟩ := exists_idempotent_in_compact_add_subsemigroup
    (Ultrafilter.continuous_add_left (M := Finset ℕ)) S
    ⟨(hyperfilter ℕ).map fun n => {n}, Set.mem_iInter.2 fun n => by
      have h : ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), n ≤ m := by
        apply hyperfilter_le_cofinite
        rw [Nat.cofinite_eq_atTop]
        exact eventually_ge_atTop n
      change ∀ᶠ m in (hyperfilter ℕ : Filter ℕ),
        (({m} : Finset ℕ).Nonempty ∧ ∀ i ∈ ({m} : Finset ℕ), n ≤ i)
      filter_upwards [h] with m hm
      simpa using hm⟩
    (isClosed_iInter fun n => ultrafilter_isClosed_basic _).isCompact
    (fun U hU V hV => Set.mem_iInter.2 fun n => by
      have h1 := Set.mem_iInter.1 hU n
      have h2 := Set.mem_iInter.1 hV n
      simp only [Set.mem_ofPred_eq] at h1 h2 ⊢
      rw [Ultrafilter.eventually_add]
      filter_upwards [h1] with H hH
      filter_upwards [h2] with K hK
      refine ⟨hH.1.mono subset_union_left, fun i hi => ?_⟩
      rcases mem_union.1 hi with hi | hi
      exacts [hH.2 i hi, hK.2 i hi])
  have hS : ∀ n : ℕ, ∀ᶠ H : Finset ℕ in p, H.Nonempty ∧ ∀ i ∈ H, n ≤ i := Set.mem_iInter.1 hp
  refine ⟨p, (hS 0).mono fun H h => h.1, fun P => ?_⟩
  conv_lhs => rw [← hid, Ultrafilter.eventually_add]
  refine eventually_congr (Eventually.of_forall fun H => ?_)
  have : ∀ᶠ K : Finset ℕ in p, Disjoint H K := by
    filter_upwards [hS (H.sup id + 1)] with K hK
    rw [Finset.disjoint_left]
    intro i hi hiK
    have h1 := hK.2 i hiK
    have h2 : i ≤ H.sup id := Finset.le_sup (f := id) hi
    omega
  rw [eventually_and]
  exact (and_iff_right this).symm

namespace UnionIdem

variable {p : Ultrafilter (Finset ℕ)}

/-- The image under summation is an idempotent ultrafilter. -/
theorem map_sum (hp : UnionIdem p) {M : Type*} [AddCommMonoid M] (g : ℕ → M) :
    p.map (fun H => ∑ t ∈ H, g t) + p.map (fun H => ∑ t ∈ H, g t) =
      p.map (fun H => ∑ t ∈ H, g t) := by
  refine Ultrafilter.coe_inj.mp <| Filter.ext' fun P => ?_
  rw [Ultrafilter.eventually_add]
  change (∀ᶠ H : Finset ℕ in p, ∀ᶠ K : Finset ℕ in p, P (∑ t ∈ H, g t + ∑ t ∈ K, g t)) ↔
    ∀ᶠ H : Finset ℕ in p, P (∑ t ∈ H, g t)
  rw [hp.idem fun H => P (∑ t ∈ H, g t)]
  constructor <;> intro h
  · have h0 := (hp.idem fun _ => True).1 (Eventually.of_forall fun _ => trivial)
    filter_upwards [h, h0] with H hH hH0
    filter_upwards [hH, hH0] with K hK hK0
    exact ⟨hK0.1, by rwa [sum_union hK0.1]⟩
  · filter_upwards [h] with H hH
    filter_upwards [hH] with K hK
    rw [← sum_union hK.1]
    exact hK.2

/-- Finitely many disjoint blocks all of whose unions have a given property. -/
theorem exists_blocks (hp : UnionIdem p) (r : ℕ) :
    ∀ P : Finset ℕ → Prop, (∀ᶠ H : Finset ℕ in p, P H) →
    ∃ B : Fin r → Finset ℕ, Pairwise (fun i j => Disjoint (B i) (B j)) ∧
      ∀ I : Finset (Fin r), I.Nonempty → P (I.biUnion B) := by
  induction r with
  | zero => exact fun P _ => ⟨fun _ => ∅, fun i => i.elim0, fun I hI => hI.choose.elim0⟩
  | succ r ih =>
    intro P hP
    obtain ⟨H, hH, hH'⟩ := (hP.and ((hp.idem P).1 hP)).exists
    obtain ⟨B, hB, hB'⟩ := ih (fun K => P K ∧ Disjoint H K ∧ P (H ∪ K)) (hP.and hH')
    refine ⟨Fin.cons H B, ?_, fun I hI => ?_⟩
    · have key : ∀ i, Disjoint H (B i) := fun i => by
        simpa using (hB' {i} (singleton_nonempty i)).2.1
      intro i j hij
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact absurd rfl hij
        | succ j => exact key j
      | succ i =>
        induction j using Fin.cases with
        | zero => exact (key i).symm
        | succ j => exact hB fun h => hij (congrArg Fin.succ h)
    · let J : Finset (Fin r) := univ.filter fun i => i.succ ∈ I
      have hJ : I.biUnion (Fin.cons H B : Fin (r + 1) → Finset ℕ) =
          (if 0 ∈ I then H else ∅) ∪ J.biUnion B := by
        ext t
        simp only [mem_biUnion, Fin.exists_fin_succ, Fin.cons_zero, Fin.cons_succ, mem_union, J,
          mem_filter, mem_univ, true_and]
        split_ifs with h <;> simp [h]
      rw [hJ]
      rcases J.eq_empty_or_nonempty with h | h
      · have : 0 ∈ I := by
          obtain ⟨i, hi⟩ := hI
          induction i using Fin.cases with
          | zero => exact hi
          | succ i => exact absurd (show i ∈ J by simpa [J] using hi) (by simp [h])
        simpa [h, this] using hH
      · split_ifs
        · exact (hB' J h).2.2
        · simpa using (hB' J h).1

end UnionIdem

/-- If a set of integers bounded below belongs to an idempotent ultrafilter without zero, it
contains all finite subsums of an infinite sequence of positive integers. -/
theorem exists_pos_sums (q : Ultrafilter ℤ) (hq : q + q = q) (h0 : ∀ᶠ z : ℤ in q, z ≠ 0)
    (C : Set ℤ) (hC : ∀ᶠ z : ℤ in q, z ∈ C) (c : ℕ) (hc : ∀ z ∈ C, -(c : ℤ) ≤ z) :
    ∃ x : ℕ → ℕ, (∀ i, 0 < x i) ∧ ∀ I : Finset ℕ, I.Nonempty → ∑ i ∈ I, (x i : ℤ) ∈ C := by
  have hneg : ¬ ∀ᶠ z : ℤ in q, z < 0 := by
    intro h
    obtain ⟨a, ha⟩ := Hindman.exists_FS_of_large q hq {z | z < 0 ∧ z ∈ C} (h.and hC)
    have h1 : ∑ i ∈ range (c + 1), a.get i ≤ ∑ i ∈ range (c + 1), (-1 : ℤ) :=
      sum_le_sum fun i _ => by
        have := (ha _ (Hindman.FS.singleton a i)).1
        omega
    have h2 := hc _ (ha _ (Hindman.FS.finsetSum a (range (c + 1)) ⟨0, by simp⟩)).2
    simp only [sum_const, card_range, nsmul_eq_mul] at h1
    push_cast at h1
    linarith
  have hpos : ∀ᶠ z : ℤ in q, 0 < z ∧ z ∈ C := by
    filter_upwards [Ultrafilter.eventually_not.2 hneg, h0, hC] with z h1 h2 h3
    exact ⟨by omega, h3⟩
  obtain ⟨a, ha⟩ := Hindman.exists_FS_of_large q hq {z | 0 < z ∧ z ∈ C} hpos
  have hp : ∀ i, 0 < a.get i := fun i => (ha _ (Hindman.FS.singleton a i)).1
  refine ⟨fun i => (a.get i).toNat, fun i => Int.pos_iff_toNat_pos.1 (hp i), fun I hI => ?_⟩
  have := (ha _ (Hindman.FS.finsetSum a I hI)).2
  rwa [sum_congr rfl fun i _ => Int.toNat_of_nonneg (hp i).le]

/-- If `F` contains no set `c + FS(x)`, then almost all sums of a fixed integer sequence are zero or
do not move `c` into `F`. -/
theorem UnionIdem.eventually_avoid {p : Ultrafilter (Finset ℕ)} (hp : UnionIdem p) (F : Set ℕ)
    (c : ℤ) (hF : ∀ x : ℕ → ℕ, (∀ i, 0 < x i) → ¬ ContainsTranslate F c x) (g : ℕ → ℤ) :
    ∀ᶠ H : Finset ℕ in p, ∑ t ∈ H, g t ≠ 0 → ∀ e ∈ F, (e : ℤ) ≠ c + ∑ t ∈ H, g t := by
  by_contra h
  rw [← Ultrafilter.eventually_not] at h
  have h1 : ∀ᶠ z : ℤ in p.map (fun H => ∑ t ∈ H, g t), z ≠ 0 ∧ ∃ e ∈ F, (e : ℤ) = c + z := by
    change ∀ᶠ H : Finset ℕ in p, _
    filter_upwards [h] with H hH
    push Not at hH
    exact hH
  obtain ⟨x, hx, hx'⟩ := exists_pos_sums _ (hp.map_sum g) (h1.mono fun z hz => hz.1)
    {z | ∃ e ∈ F, (e : ℤ) = c + z} (h1.mono fun z hz => hz.2) c.toNat (by
      rintro z ⟨e, _, he⟩
      omega)
  exact hF x hx fun I hI => hx' I hI

end JSetsPrescribedDifferences
