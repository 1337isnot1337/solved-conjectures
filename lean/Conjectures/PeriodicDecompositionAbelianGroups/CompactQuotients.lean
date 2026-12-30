import Conjectures.PeriodicDecompositionAbelianGroups.Envelope
import Conjectures.PeriodicDecompositionAbelianGroups.Mean
import Conjectures.PeriodicDecompositionAbelianGroups.Monothetic
import Mathlib.GroupTheory.Index

/-!
# Proposition 11: groups with compact quotients

`P1` and `P2` are the properties (P1) and (P2) of the written proof. A group with these properties has
the decomposition property for every number of steps.
-/

open Filter Topology Set
open PeriodicDecompositionSemigroups (uMean)

namespace PeriodicDecompositionAbelianGroups

universe u

variable {A : Type u} [AddCommGroup A]

lemma BC.neg {X : Type*} [TopologicalSpace X] {f : X → ℝ} (hf : BC f) : BC (-f) :=
  ⟨hf.1.neg, hf.2.neg⟩

/-- A function with a decomposition is a solution. -/
lemma Dec.diffs_eq_zero [TopologicalSpace A] {l : List A} {f : A → ℝ} (h : Dec l f) :
    diffs l f = 0 := by
  induction l generalizing f with
  | nil => exact h
  | cons a l ih =>
    obtain ⟨g, -, hg, h⟩ := h
    have h1 : f = g + (f - g) := by abel
    rw [h1, diffs_add, diffs_eq_zero_of_per (by simp) hg, diffs_cons, ih h, zero_add]
    exact fwdDiff_const _ _

/-- The average over the translations by `i a`, `0 ≤ i < N`. -/
noncomputable def avN (N : ℕ) (a : A) (f : A → ℝ) : A → ℝ :=
  (N : ℝ)⁻¹ • ∑ i ∈ Finset.range N, fun x => f (x + i • a)

lemma avN_apply (N : ℕ) (a : A) (f : A → ℝ) (x : A) :
    avN N a f x = (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, f (x + i • a) := by
  simp [avN]

lemma diffs_avN (N : ℕ) (a : A) (l : List A) (f : A → ℝ) :
    diffs l (avN N a f) = avN N a (diffs l f) := by
  simp only [avN, diffs_smul, diffs_sum, diffs_shift]

lemma avN_eq {N : ℕ} (hN : 0 < N) {a : A} {f : A → ℝ} (h : Per a f) : avN N a f = f := by
  funext x
  have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [avN_apply, Finset.sum_congr rfl fun i _ => h.nsmul i x]
  simp [this]

lemma avN_per {N : ℕ} {a : A} {f : A → ℝ} (h : Per (N • a) f) : Per a (avN N a f) := by
  intro x
  rw [avN_apply, avN_apply]
  congr 1
  have h1 := Finset.sum_range_succ (fun i => f (x + i • a)) N
  rw [Finset.sum_range_succ', h x, zero_smul, add_zero] at h1
  rw [← add_right_cancel h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [succ_nsmul', add_assoc]

lemma avN_per_of_per (N : ℕ) (a : A) {b : A} {f : A → ℝ} (h : Per b f) : Per b (avN N a f) :=
  fun x => by
    rw [avN_apply, avN_apply]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [add_right_comm, h]

variable [TopologicalSpace A] [IsTopologicalAddGroup A]

lemma BC.avN {f : A → ℝ} (hf : BC f) (N : ℕ) (a : A) : BC (avN N a f) :=
  (BC.sum _ fun i _ => hf.shift (i • a)).smul _

/-- Decompositions of functions for which a multiple of each step is a period. -/
lemma dec_of_multiple {N : ℕ} (hN : 0 < N) {l : List A} {f : A → ℝ} (hf : BC f)
    (hp : ∀ a ∈ l, Per (N • a) f) (hd : diffs l f = 0) : Dec l f := by
  induction l generalizing f with
  | nil => exact hd
  | cons a l ih =>
    refine ⟨avN N a f, hf.avN N a, avN_per (hp a (by simp)), ih (hf.sub (hf.avN N a))
      (fun b hb => (hp b (by simp [hb])).sub (avN_per_of_per N a (hp b (by simp [hb])))) ?_⟩
    rw [diffs_sub, diffs_avN, avN_eq hN (show Per a (diffs l f) from per_iff.2 hd), sub_self]

/-- The elements `a` and `b` are commensurable. -/
def Commens (a b : A) : Prop := ∃ p q : ℤ, p ≠ 0 ∧ q ≠ 0 ∧ p • a = q • b

omit [TopologicalSpace A] [IsTopologicalAddGroup A] in
lemma Per.of_natAbs {a : A} {p : ℤ} {f : A → ℝ} (h : Per (p • a) f) : Per (p.natAbs • a) f := by
  rcases Int.natAbs_eq p with h1 | h1
  · rw [h1, natCast_zsmul] at h; exact h
  · rw [h1, neg_smul, natCast_zsmul] at h; simpa using h.neg

/-- The step for two commensurable elements. -/
lemma dec_commens {a b : A} (hab : Commens a b) {l : List A} {f : A → ℝ} (hf : BC f)
    (hd : diffs (a :: b :: l) f = 0) (ih₁ : ∀ c, ∀ g : A → ℝ, BC g → diffs (c :: l) g = 0 → Dec (c :: l) g)
    (ih₂ : ∀ g : A → ℝ, BC g → diffs l g = 0 → Dec l g) : Dec (a :: b :: l) f := by
  obtain ⟨p, q, hp, hq, hpq⟩ := hab
  have hP : 0 < p.natAbs := Int.natAbs_pos.2 hp
  have hQ : 0 < q.natAbs := Int.natAbs_pos.2 hq
  let c := p • a
  let g := diffs l f
  have hg : Bdd g := hf.2.diffs l
  have hag : Per b (fwdDiff a g) := by
    rw [per_iff, fwdDiff_comm']; exact hd
  -- the difference with step `c` vanishes
  have hbc : Per b (fwdDiff c g) := by
    have hT : ∀ n : ℕ, Per b (fwdDiff (n • a) g) := by
      intro n
      induction n with
      | zero => intro x; simp [fwdDiff]
      | succ n ih =>
        have h1 : fwdDiff ((n + 1) • a) g = (fun x => fwdDiff a g (x + n • a)) + fwdDiff (n • a) g := by
          funext x
          simp only [fwdDiff, Pi.add_apply, succ_nsmul, add_assoc]; ring
        rw [h1]; exact (hag.shift _).add ih
    rcases Int.natAbs_eq p with h1 | h1
    · have := hT p.natAbs
      rwa [← natCast_zsmul, ← h1] at this
    · have h2 := (hT p.natAbs).shift (p • a)
      have h3 : p • a + p.natAbs • a = 0 := by
        rw [← natCast_zsmul, ← add_smul]
        have : p + (p.natAbs : ℤ) = 0 := by omega
        rw [this, zero_smul]
      have h4 : fwdDiff c g = 0 - fun x => fwdDiff (p.natAbs • a) g (x + p • a) := by
        funext x
        simp only [fwdDiff, Pi.sub_apply, Pi.zero_apply, add_assoc, h3, add_zero, c]; ring
      rw [h4]; exact (Per.zero b).sub h2
  have hcg : fwdDiff c g = 0 := fwdDiff_eq_zero_of_per hg (by
    show Per (p • a) _
    rw [hpq]; exact hbc.zsmul q)
  have hdc : diffs (c :: l) f = 0 := hcg
  obtain ⟨u, hu, huc, hF⟩ := ih₁ c f hf hdc
  let N₁ := avN p.natAbs a
  let N₂ := avN q.natAbs b
  have hu₁ : Per (p.natAbs • a) u := huc.of_natAbs
  have hu₂ : Per (q.natAbs • b) u := Per.of_natAbs (by rw [← hpq]; exact huc)
  have hB₁ : BC (N₁ u) := hu.avN _ _
  have hB₂ : BC (N₂ (u - N₁ u)) := (hu.sub hB₁).avN _ _
  refine ⟨N₁ u, hB₁, avN_per hu₁, N₂ (u - N₁ u), hB₂,
    avN_per (hu₂.sub (avN_per_of_per _ _ hu₂)), ih₂ _ ((hf.sub hB₁).sub hB₂) ?_⟩
  have hul : diffs l u = g := by
    have := hF.diffs_eq_zero
    rw [diffs_sub, sub_eq_zero] at this; exact this.symm
  -- `g - N₂ g` has the period `a`
  have h2 : Per a (g - N₂ g) := by
    have h3 : fwdDiff a (N₂ g) = N₂ (fwdDiff a g) := diffs_avN _ _ [a] g
    rw [per_iff, fwdDiff_sub', h3, show N₂ (fwdDiff a g) = fwdDiff a g from avN_eq hQ hag, sub_self]
  have h4 : N₁ (g - N₂ g) = g - N₂ g := avN_eq hP h2
  have h5 : N₁ (g - N₂ g) = N₁ g - N₂ (N₁ g) := by
    funext x
    simp only [N₁, N₂, avN_apply, Pi.sub_apply, Finset.sum_sub_distrib, mul_sub]
    congr 1
    simp only [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm (_ : ℝ)⁻¹, add_right_comm]
  have h6 : N₂ (g - N₁ g) = N₂ g - N₂ (N₁ g) := by
    funext x
    simp only [N₂, avN_apply, Pi.sub_apply, Finset.sum_sub_distrib, mul_sub]
  rw [diffs_sub, diffs_sub, diffs_avN, diffs_avN, diffs_sub, diffs_avN, hul]
  show g - N₁ g - N₂ (g - N₁ g) = 0
  rw [h6]
  rw [h5] at h4
  funext x
  have h7 := congrFun h4 x
  simp only [Pi.sub_apply, Pi.zero_apply] at h7 ⊢
  linarith

/-- The property (P1): an element that is not compact generates an infinite discrete group with
compact quotient. The compactness of the quotient is stated as the existence of a compact set of
representatives. -/
def P1 (A : Type u) [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A] : Prop :=
  ∀ a : A, ¬ CompactElt a → Isolated a ∧ ∃ S : Set A, IsCompact S ∧ ∀ x, ∃ n : ℤ, x - n • a ∈ S

/-- The property (P2): two elements that are not compact are commensurable or generate a subgroup
with open closure. -/
def P2 (A : Type u) [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A] : Prop :=
  ∀ a b : A, ¬ CompactElt a → ¬ CompactElt b →
    Commens a b ∨ IsOpen ((AddSubgroup.closure {a, b}).topologicalClosure : Set A)

section Pmean

variable (O : AddSubgroup A)

/-- The mean over the translations by the elements of `O`. -/
noncomputable def avO (f : A → ℝ) (x : A) : ℝ := mean fun o : O => f (x + o)

variable {O}

omit [TopologicalSpace A] [IsTopologicalAddGroup A] in
lemma avO_abs_le {f : A → ℝ} {C : ℝ} (h : ∀ x, |f x| ≤ C) (x : A) : |avO O f x| ≤ C :=
  mean_abs_le fun _ => h _

omit [TopologicalSpace A] [IsTopologicalAddGroup A] in
lemma avO_sub {f g : A → ℝ} (hf : Bdd f) (hg : Bdd g) : avO O (f - g) = avO O f - avO O g :=
  funext fun x => mean_sub (hf.comp fun o : O => x + (o : A)) (hg.comp fun o : O => x + (o : A))

omit [TopologicalSpace A] [IsTopologicalAddGroup A] in
lemma avO_per {f : A → ℝ} (hf : Bdd f) {o : A} (ho : o ∈ O) : Per o (avO O f) := fun x => by
  have := mean_shift (hf.comp fun o : O => x + (o : A)) ⟨o, ho⟩
  unfold avO
  rw [← this]; congr 1; funext t
  show f (x + o + t) = f (x + (t + o))
  rw [add_assoc, add_comm o]

omit [TopologicalSpace A] [IsTopologicalAddGroup A] in
lemma avO_shift (f : A → ℝ) (b : A) : avO O (fun x => f (x + b)) = fun x => avO O f (x + b) := by
  funext x; unfold avO; congr 1; funext o; rw [add_right_comm]

omit [TopologicalSpace A] [IsTopologicalAddGroup A] in
lemma avO_per_of_per {f : A → ℝ} {b : A} (h : Per b f) : Per b (avO O f) := fun x => by
  have := congrFun (avO_shift (O := O) f b) x
  rw [← this]; congr 1; funext y; exact h y

omit [TopologicalSpace A] [IsTopologicalAddGroup A] in
lemma avO_eq {f : A → ℝ} (h : ∀ o ∈ O, Per o f) : avO O f = f := by
  funext x
  have : (fun o : O => f (x + o)) = fun _ => f x := funext fun o => h o o.2 x
  unfold avO; rw [this, mean_const]

/-- The mean over `O` of a function with a period `a` is continuous if `A / ℤ a` is compact. -/
lemma avO_continuous {f : A → ℝ} (hf : BC f) {a : A} (ha : Per a f) {S : Set A} (hS : IsCompact S)
    (hSa : ∀ x, ∃ n : ℤ, x - n • a ∈ S) : Continuous (avO O f) := by
  refine continuous_iff_continuousAt.2 fun x => Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [eventually_shift_lt hf.1 hS x (half_pos hε)] with y hy
  have h1 : avO O f y - avO O f x = mean fun o : O => f (y + o) - f (x + o) :=
    (mean_sub (hf.2.comp fun o : O => y + (o : A)) (hf.2.comp fun o : O => x + (o : A))).symm
  rw [Real.dist_eq, h1]
  refine (mean_abs_le (C := ε / 2) fun o => ?_).trans_lt (half_lt_self hε)
  obtain ⟨n, hn⟩ := hSa o
  have h2 : ∀ z, f (z + o) = f (z + (o - n • a)) := fun z => by
    have := (ha.zsmul n) (z + (o - n • a))
    rw [← this]; congr 1; abel
  rw [h2, h2]; exact (hy _ hn).le

end Pmean

lemma av_continuous_of_per {f : A → ℝ} (hf : BC f) {a : A} (ha : Per a f) {S : Set A}
    (hS : IsCompact S) (hSa : ∀ x, ∃ n : ℤ, x - n • a ∈ S) (b : A) : Continuous (av b f) :=
  av_continuous hf hS fun k => by
    obtain ⟨n, hn⟩ := hSa (k • b)
    refine ⟨_, hn, fun x => ?_⟩
    have := (ha.zsmul n) (x + (k • b - n • a))
    rw [← this]; congr 1; abel

section Potential

variable {v : A → ℝ} {b : A} {C : ℝ}

/-- The generalized mean of the negative partial sums of `v` along the translations by `b`. -/
noncomputable def potential (v : A → ℝ) (b : A) (x : A) : ℝ :=
  - uMean fun k => ∑ s ∈ Finset.range k, v (x + s • b)

omit [TopologicalSpace A] [IsTopologicalAddGroup A] in
lemma potential_bdd (hC : ∀ (k : ℕ) x, |∑ s ∈ Finset.range k, v (x + s • b)| ≤ C) :
    Bdd (potential v b) :=
  ⟨C, fun x => by rw [potential, abs_neg]; exact uMean_abs_le fun k => hC k x⟩

omit [TopologicalSpace A] [IsTopologicalAddGroup A] in
lemma potential_add (hC : ∀ (k : ℕ) x, |∑ s ∈ Finset.range k, v (x + s • b)| ≤ C) (x : A) :
    potential v b (x + b) = potential v b x + v x := by
  have hb : Bdd fun k : ℕ => ∑ s ∈ Finset.range k, v (x + s • b) := ⟨C, fun k => hC k x⟩
  have h4 : (fun k : ℕ => ∑ s ∈ Finset.range k, v (x + b + s • b)) =
      fun k => ∑ s ∈ Finset.range (k + 1), v (x + s • b) - v x := by
    funext k
    rw [Finset.sum_range_succ', zero_smul, add_zero, add_sub_cancel_right]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [succ_nsmul', add_assoc]
  have h5 := uMean_sub' (a := fun k => ∑ s ∈ Finset.range (k + 1), v (x + s • b))
    (b := fun _ => v x) (hb.comp (· + 1)) ⟨_, fun _ => le_rfl⟩
  rw [potential, potential, h4, h5, uMean_shift hb, uMean_const']; ring

end Potential

/-- The solution of `φ (x + b) = φ x + v x` for a function `v` with bounded sums. -/
lemma exists_solution {v : A → ℝ} (hv : BC v) {a b : A} (ha : Per a v) {C : ℝ}
    (hC : ∀ (k : ℕ) x, |∑ s ∈ Finset.range k, v (x + s • b)| ≤ C)
    (ho : IsOpen ((AddSubgroup.closure {a, b}).topologicalClosure : Set A)) :
    ∃ φ, BC φ ∧ Per a φ ∧ ∀ x, φ (x + b) = φ x + v x := by
  obtain ⟨h1, h2, h3⟩ := up_solution (potential_bdd hC) (a := a) (b := b) (fun x => by
    rw [potential, potential]
    congr 2; funext k
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [add_right_comm, ha]) hv.1 (potential_add hC) ho
  exact ⟨_, h1, h2, h3⟩

lemma finiteIndex_of_open {H : AddSubgroup A} (hH : IsOpen (H : Set A)) {a : A} (ha : a ∈ H)
    {S : Set A} (hS : IsCompact S) (hSa : ∀ x, ∃ n : ℤ, x - n • a ∈ S) : H.FiniteIndex := by
  have : DiscreteTopology (A ⧸ H) := QuotientAddGroup.discreteTopology hH
  have h1 : IsCompact (univ : Set (A ⧸ H)) := by
    have h2 := hS.image (QuotientAddGroup.continuous_mk (N := H))
    convert h2
    refine (eq_univ_of_forall fun q => ?_).symm
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    obtain ⟨n, hn⟩ := hSa x
    refine ⟨_, hn, QuotientAddGroup.eq.2 ?_⟩
    rw [show -(x - n • a) + x = n • a by abel]; exact zsmul_mem ha n
  have : Finite (A ⧸ H) := finite_univ_iff.1 h1.finite_of_discrete
  exact AddSubgroup.finiteIndex_of_finite_quotient

/-- The main case in the proof of Proposition 11. -/
lemma dec_main {n : ℕ} {a : Fin n → A} {b : A} {S : Fin n → Set A} (hS : ∀ i, IsCompact (S i))
    (hSa : ∀ i x, ∃ n : ℤ, x - n • a i ∈ S i)
    (hab : ∀ i, IsOpen ((AddSubgroup.closure {a i, b}).topologicalClosure : Set A))
    (haa : ∀ i j, i ≠ j → IsOpen ((AddSubgroup.closure {a i, a j}).topologicalClosure : Set A))
    (ih : ∀ g : A → ℝ, BC g → diffs (List.ofFn a) g = 0 → Dec (List.ofFn a) g) {f : A → ℝ}
    (hf : BC f) (hd : diffs (b :: List.ofFn a) f = 0) : Dec (b :: List.ofFn a) f := by
  classical
  let O : AddSubgroup A := ⨅ p : {p : Fin n × Fin n // p.1 ≠ p.2},
    (AddSubgroup.closure {a p.1.1, a p.1.2}).topologicalClosure
  have hOle : ∀ i j, i ≠ j → O ≤ (AddSubgroup.closure {a i, a j}).topologicalClosure :=
    fun i j hij => iInf_le_of_le ⟨(i, j), hij⟩ le_rfl
  have hOf : O.FiniteIndex := by
    have : ∀ p : {p : Fin n × Fin n // p.1 ≠ p.2},
        ((AddSubgroup.closure {a p.1.1, a p.1.2}).topologicalClosure).FiniteIndex := fun p =>
      finiteIndex_of_open (haa _ _ p.2) (AddSubgroup.le_topologicalClosure _
        (AddSubgroup.subset_closure (by simp))) (hS p.1.1) (hSa p.1.1)
    exact AddSubgroup.finiteIndex_iInf this
  obtain ⟨u, hu, hus⟩ := (dec_ofFn_iff _ _).1 (ih _ (hf.fwdDiff b) (by
    rw [← diffs_cons']; exact hd))
  obtain ⟨C, hC⟩ := hf.2
  have hP : ∀ i, BC (avO O (u i)) := fun i =>
    ⟨avO_continuous (hu i).1 (hu i).2 (hS i) (hSa i), by
      obtain ⟨D, hD⟩ := (hu i).1.2; exact ⟨D, avO_abs_le hD⟩⟩
  -- the partial sums
  let U : Fin n → ℕ → A → ℝ := fun j k => ∑ s ∈ Finset.range k, fun x => u j (x + s • b)
  have hUa : ∀ j k x, U j k x = ∑ s ∈ Finset.range k, u j (x + s • b) := fun j k x => by
    simp only [U, Finset.sum_apply]
  have hUB : ∀ j k, BC (U j k) := fun j k => BC.sum _ fun s _ => (hu j).1.shift _
  have hUp : ∀ j k, Per (a j) (U j k) := fun j k x => by
    rw [hUa, hUa]; exact Finset.sum_congr rfl fun s _ => (hu j).2.shift _ x
  have hUs : ∀ k x, ∑ j, U j k x = f (x + k • b) - f x := by
    intro k x
    induction k with
    | zero => simp [hUa]
    | succ k ihk =>
      have h1 : ∀ j, U j (k + 1) x = U j k x + u j (x + k • b) := fun j => by
        rw [hUa, hUa, Finset.sum_range_succ]
      have h2 := congrFun hus (x + k • b)
      rw [Finset.sum_apply] at h2
      simp only [h1, Finset.sum_add_distrib, ihk, ← h2, fwdDiff, succ_nsmul, add_assoc]; ring
  have hbound : ∀ i k x, |U i k x - avO O (U i k) x| ≤ 4 * C := by
    intro i k
    let r : A → ℝ := -∑ j ∈ Finset.univ.erase i, av (a i) (U j k)
    have hr : BC r := (BC.sum _ fun j _ => ⟨av_continuous_of_per (hUB j k) (hUp j k) (hS j) (hSa j) _,
      av_bdd _ (hUB j k).2⟩).neg
    have hrO : ∀ o ∈ O, Per o r := by
      intro o ho x
      simp only [r, Pi.neg_apply, Finset.sum_apply]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hji : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      have hc := av_continuous_of_per (hUB j k) (hUp j k) (hS j) (hSa j) (a i)
      refine periods_closure hc (AddSubgroup.closure {a i, a j}) ?_ (hOle i j hji ho) x
      rw [AddSubgroup.closure_le]
      rintro d (rfl | rfl)
      · exact av_per _ (hUB j k).2
      · exact av_per_of_per _ (hUp j k)
    have h1 : U i k - r = av (a i) (∑ j, U j k) := by
      rw [av_sum _ _ fun j _ => (hUB j k).2, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        av_eq_of_per (hUp i k), sub_neg_eq_add]
    have h2 : ∀ x, |(U i k - r) x| ≤ 2 * C := by
      rw [h1]
      refine av_abs_le _ fun x => ?_
      rw [Finset.sum_apply, hUs]
      have := hC (x + k • b); have := hC x
      exact (abs_sub _ _).trans (by linarith)
    intro x
    have h3 : U i k x - avO O (U i k) x = (U i k - r) x - avO O (U i k - r) x := by
      rw [avO_sub (hUB i k).2 hr.2, avO_eq hrO]; simp
    rw [h3]
    exact (abs_sub _ _).trans (by linarith [h2 x, avO_abs_le (O := O) h2 x])
  -- the functions `φ i`
  have hvs : ∀ i k x, ∑ s ∈ Finset.range k, (u i - avO O (u i)) (x + s • b) =
      U i k x - avO O (U i k) x := by
    intro i k x
    induction k with
    | zero =>
      have : U i 0 = 0 := by funext y; simp [hUa]
      rw [this, avO_eq fun o _ => Per.zero o]; simp
    | succ k ihk =>
      have h1 : U i (k + 1) = U i k - (0 - fun x => u i (x + k • b)) := by
        funext y; rw [hUa, Finset.sum_range_succ, ← hUa]; simp
      have h2 : Bdd fun x => u i (x + k • b) := ((hu i).1.shift _).2
      rw [Finset.sum_range_succ, ihk, h1, avO_sub (hUB i k).2 (Bdd.zero.sub h2),
        avO_sub Bdd.zero h2, avO_shift, avO_eq (f := (0 : A → ℝ)) fun o _ => Per.zero o]
      simp only [Pi.sub_apply, Pi.zero_apply]; ring
  choose φ hφ hφa hφb using fun i => exists_solution ((hu i).1.sub (hP i))
    ((hu i).2.sub (avO_per_of_per (hu i).2)) (C := 4 * C)
    (fun k x => by rw [hvs]; exact hbound i k x) (hab i)
  -- the remaining function
  let f' := f - ∑ i, φ i
  have hf' : BC f' := hf.sub (BC.sum _ fun i _ => hφ i)
  let w : A → ℝ := ∑ i, avO O (u i)
  have hw : ∀ x, f' (x + b) = f' x + w x := by
    intro x
    have h2 := congrFun hus x
    simp only [fwdDiff, Finset.sum_apply] at h2
    simp only [f', w, Pi.sub_apply, Finset.sum_apply, hφb, Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
    linarith
  have hwO : ∀ o ∈ O, Per o w := fun o ho x => by
    simp only [w, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => avO_per (hu i).1.2 ho x
  have hws : ∀ (k : ℕ) x, f' (x + k • b) - f' x = ∑ s ∈ Finset.range k, w (x + s • b) := by
    intro k x
    induction k with
    | zero => simp
    | succ k ihk => rw [Finset.sum_range_succ, ← ihk, succ_nsmul, ← add_assoc, hw]; ring
  have hwsO : ∀ (k : ℕ), ∀ o ∈ O, Per o fun x => f' (x + k • b) - f' x := fun k o ho x => by
    simp only [hws]
    exact Finset.sum_congr rfl fun s _ => (hwO o ho).shift _ x
  let q := O.index
  have hq : 0 < q := Nat.pos_of_ne_zero hOf.index_ne_zero
  have hqO : ∀ x : A, q • x ∈ O := fun x => AddSubgroup.nsmul_index_mem O x
  have hqb : Per (q • b) f' :=
    per_iff.2 (fwdDiff_eq_zero_of_per hf'.2 (hwsO q _ (hqO b)))
  let ψ := f' - avN q b f'
  have hψ : BC ψ := hf'.sub (hf'.avN _ _)
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hψO : ∀ o ∈ O, Per o ψ := by
    intro o ho x
    have h1 : ∀ y, ψ y = -((q : ℝ)⁻¹ * ∑ i ∈ Finset.range q, (f' (y + i • b) - f' y)) := by
      intro y
      simp only [ψ, Pi.sub_apply, avN_apply, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul]
      field_simp; ring
    rw [h1, h1]
    congr 2
    exact Finset.sum_congr rfl fun i _ => hwsO i o ho x
  have hφd : ∀ i, Dec (b :: List.ofFn a) (φ i) := fun i =>
    Dec.of_mem (a := a i) (by simp) (hφ i) (hφa i)
  have havd : Dec (b :: List.ofFn a) (avN q b f') :=
    Dec.of_mem (a := b) (by simp) (hf'.avN _ _) (avN_per hqb)
  have hψd : Dec (b :: List.ofFn a) ψ := by
    refine dec_of_multiple hq hψ (fun c _ => hψO _ (hqO c)) ?_
    rw [diffs_sub, havd.diffs_eq_zero, diffs_sub, hd, (Dec.sum _ fun i _ => hφd i).diffs_eq_zero]
    simp
  have hfin : f = ψ + avN q b f' + ∑ i, φ i := by simp only [ψ, f']; abel
  rw [hfin]
  exact (hψd.add havd).add (Dec.sum _ fun i _ => hφd i)

omit [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A] in
lemma exists_perm_of_not_pairwise {R : A → A → Prop} {l : List A} (h : ¬ l.Pairwise R) :
    ∃ a b m, l.Perm (a :: b :: m) ∧ ¬ R a b := by
  classical
  induction l with
  | nil => exact absurd List.Pairwise.nil h
  | cons x l ih =>
    by_cases hx : ∀ b ∈ l, R x b
    · obtain ⟨a, b, m, hm, hab⟩ := ih fun hl => h (List.pairwise_cons.2 ⟨hx, hl⟩)
      refine ⟨a, b, x :: m, (hm.cons x).trans ?_, hab⟩
      exact (List.Perm.swap a x _).trans ((List.Perm.swap b x _).cons a)
    · push Not at hx
      obtain ⟨b, hb, hxb⟩ := hx
      exact ⟨x, b, l.erase b, (List.perm_cons_erase hb).cons x, hxb⟩

/-- **Proposition 11.** If `B` has the properties (P1) and (P2), then `BC(B)` has the decomposition
property. -/
theorem proposition11 (h1 : P1 A) (h2 : P2 A) (n : ℕ) : DecompositionProperty n A := by
  refine decompositionProperty_of_dec ?_
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro l hl f hf hd
  by_cases hc : ∃ a ∈ l, CompactElt a
  · classical
    obtain ⟨a, ha, hac⟩ := hc
    have hp := List.perm_cons_erase ha
    refine Dec.perm hp.symm (hac.dec_cons hf ((diffs_perm hp f).symm.trans hd) fun g hg hg' => ?_)
    have := hp.length_eq
    rw [List.length_cons] at this
    exact ih _ (by omega) _ rfl g hg hg'
  push Not at hc
  by_cases hp : l.Pairwise fun a b => ¬ Commens a b
  · match l with
    | [] => exact hd
    | b :: l =>
      obtain ⟨m, a, rfl⟩ : ∃ (m : ℕ) (a : Fin m → A), l = List.ofFn a := ⟨_, l.get, by simp⟩
      rw [List.pairwise_cons, List.pairwise_ofFn] at hp
      have hca : ∀ i, ¬ CompactElt (a i) := fun i => hc _ (by simp)
      choose S hS hSa using fun i => (h1 (a i) (hca i)).2
      refine dec_main hS hSa (fun i => ?_) (fun i j hij => ?_) (ih m (by simp at hl; omega) _ (by simp))
        hf hd
      · rw [pair_comm]
        exact (h2 b (a i) (hc b (by simp)) (hca i)).resolve_left (hp.1 _ (by simp))
      · rcases lt_or_gt_of_ne hij with h | h
        · exact (h2 _ _ (hca i) (hca j)).resolve_left (hp.2 h)
        · rw [pair_comm]
          exact (h2 _ _ (hca j) (hca i)).resolve_left (hp.2 h)
  · obtain ⟨a, b, m, hm, hab⟩ := exists_perm_of_not_pairwise hp
    have hlen := hm.length_eq
    simp only [List.length_cons] at hlen
    refine Dec.perm hm.symm (dec_commens (not_not.1 hab) hf ((diffs_perm hm f).symm.trans hd)
      (fun c g hg hg' => ih (m.length + 1) (by omega) _ rfl g hg hg')
      (fun g hg hg' => ih m.length (by omega) _ rfl g hg hg'))

end PeriodicDecompositionAbelianGroups
