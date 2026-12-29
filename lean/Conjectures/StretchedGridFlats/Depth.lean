import Conjectures.StretchedGridFlats.Transfer
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Interval.Finset.Nat

/-!
# Depth of flats and the double counting

`eventually_shallow` is the common part of the proofs of both theorems.
-/

namespace StretchedGridFlats

open Finset Module Filter

/-- A `k`-flat: a nonempty affine subspace of dimension `k`. -/
def IsFlat {d : ℕ} (k : ℕ) (F : AffineSubspace ℝ (Fin d → ℝ)) : Prop :=
  (F : Set (Fin d → ℝ)).Nonempty ∧ finrank ℝ F.direction = k

/-- A closed halfspace `{x | c ≤ f x}` with a nonzero linear functional `f`. -/
def IsClosedHalfspace {d : ℕ} (γ : Set (Fin d → ℝ)) : Prop :=
  ∃ (f : (Fin d → ℝ) →ₗ[ℝ] ℝ) (c : ℝ), f ≠ 0 ∧ γ = {x | c ≤ f x}

/-- The depth of `F` in `S`: the smallest number of points of `S` in a closed halfspace that
contains `F`. -/
noncomputable def depth {d : ℕ} (S : Finset (Fin d → ℝ))
    (F : AffineSubspace ℝ (Fin d → ℝ)) : ℕ :=
  sInf {n | ∃ γ : Set (Fin d → ℝ), IsClosedHalfspace γ ∧ (F : Set (Fin d → ℝ)) ⊆ γ ∧
    n = ((S : Set (Fin d → ℝ)) ∩ γ).ncard}

/-- The value at `x` of the affine function with coefficients `v`. -/
def aff {K : Type*} [Field K] {d : ℕ} (v : Fin (d + 1) → K) (x : Fin d → K) : K := v 0 + ∑ i, v i.succ * x i

/-- The point `x` as a sequence with first term `1`. -/
def pt {K : Type*} [Field K] {d : ℕ} (x : Fin d → K) : ℕ → K
  | 0 => 1
  | b + 1 => if h : b < d then x ⟨b, h⟩ else 1

lemma ev_pt {K : Type*} [Field K] {d : ℕ} (v : Fin (d + 1) → K) (x : Fin d → K) :
    ev v (pt x) = aff v x := by
  rw [ev, Fin.sum_univ_succ, aff]
  simp [pt]

/-- The linear part of an affine function. -/
def lin {d : ℕ} (v : Fin (d + 1) → ℝ) : (Fin d → ℝ) →ₗ[ℝ] ℝ :=
  ∑ i, v i.succ • LinearMap.proj i

lemma lin_apply {d : ℕ} (v : Fin (d + 1) → ℝ) (x : Fin d → ℝ) : lin v x = ∑ i, v i.succ * x i := by
  simp [lin]

open Classical in
/-- An affine function that vanishes on `F` and is not zero gives a closed halfspace that
contains `F`. -/
lemma halfspace_mem {d : ℕ} (S : Finset (Fin d → ℝ)) {F : AffineSubspace ℝ (Fin d → ℝ)}
    (hF : (F : Set (Fin d → ℝ)).Nonempty) {v : Fin (d + 1) → ℝ} (hv : v ≠ 0)
    (hvF : ∀ x ∈ F, aff v x = 0) :
    #{x ∈ S | 0 ≤ aff v x} ∈ {n | ∃ γ : Set (Fin d → ℝ), IsClosedHalfspace γ ∧
      (F : Set (Fin d → ℝ)) ⊆ γ ∧ n = ((S : Set (Fin d → ℝ)) ∩ γ).ncard} := by
  refine ⟨{x | -v 0 ≤ lin v x}, ⟨lin v, -v 0, fun h => hv ?_, rfl⟩, fun x hx => ?_, ?_⟩
  · have h1 : ∀ i : Fin d, v i.succ = 0 := fun i => by
      have := LinearMap.congr_fun h (Pi.single i 1)
      rw [lin_apply] at this
      simpa [Pi.single_apply] using this
    obtain ⟨x, hx⟩ := hF
    have h2 := hvF x hx
    simp only [aff, h1, zero_mul, sum_const_zero, add_zero] at h2
    funext i
    exact Fin.cases h2 h1 i
  · have := hvF x hx
    rw [aff] at this
    rw [Set.mem_ofPred_eq, lin_apply]
    linarith
  · rw [← Set.ncard_coe_finset]
    congr 1
    ext x
    rw [mem_coe, Finset.mem_filter, Set.mem_inter_iff, mem_coe, Set.mem_ofPred_eq, lin_apply, aff]
    exact and_congr_right fun _ => ⟨fun h => by linarith, fun h => by linarith⟩

open Classical in
/-- An affine function that vanishes on `F` and is not zero bounds the depth of `F`. -/
lemma depth_le {d : ℕ} (S : Finset (Fin d → ℝ)) {F : AffineSubspace ℝ (Fin d → ℝ)}
    (hF : (F : Set (Fin d → ℝ)).Nonempty) {v : Fin (d + 1) → ℝ} (hv : v ≠ 0)
    (hvF : ∀ x ∈ F, aff v x = 0) : depth S F ≤ #{x ∈ S | 0 ≤ aff v x} :=
  Nat.sInf_le (halfspace_mem S hF hv hvF)

lemma exists_independent {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (W : Submodule ℝ E) {r : ℕ} (h : finrank ℝ W = r) :
    ∃ g : Fin r → E, (∀ i, g i ∈ W) ∧ LinearIndependent ℝ g := by
  have : Module.Free ℝ W := Module.Free.of_divisionRing ℝ W
  let f := finBasisOfFinrankEq ℝ W h
  exact ⟨fun i => (f i).1, fun i => (f i).2,
    f.linearIndependent.map' W.subtype (Submodule.ker_subtype _)⟩

/-- There are `d - k` linearly independent affine functions that vanish on a `k`-flat. -/
lemma exists_functions {d k : ℕ} {F : AffineSubspace ℝ (Fin d → ℝ)}
    (hF : IsFlat k F) : ∃ β : Fin (d - k) → Fin (d + 1) → ℝ, LinearIndependent ℝ β ∧
      ∀ i, ∀ x ∈ F, aff (β i) x = 0 := by
  obtain ⟨⟨x0, hx0⟩, hk⟩ := hF
  have h1 : finrank ℝ F.direction.dualAnnihilator = d - k := by
    have := Subspace.finrank_add_finrank_dualAnnihilator_eq F.direction
    rw [hk, finrank_fin_fun] at this
    omega
  obtain ⟨g, hgA, hg⟩ : ∃ g : Fin (d - k) → Dual ℝ (Fin d → ℝ),
      (∀ i, g i ∈ F.direction.dualAnnihilator) ∧ LinearIndependent ℝ g :=
    exists_independent _ h1
  have happ : ∀ (g : Dual ℝ (Fin d → ℝ)) x, ∑ i, g (Pi.single i 1) * x i = g x := fun g x => by
    conv_rhs => rw [pi_eq_sum_univ' x]
    simp [mul_comm]
  refine ⟨fun i => Fin.cons (-g i x0) fun n => g i (Pi.single n 1), ?_, fun i x hx => ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    refine Fintype.linearIndependent_iff.1 hg c ?_
    refine LinearMap.ext fun x => ?_
    rw [← happ]
    refine sum_eq_zero fun n _ => ?_
    have := congrFun hc n.succ
    simp only [Finset.sum_apply, Pi.smul_apply, Fin.cons_succ, smul_eq_mul, Pi.zero_apply] at this
    simp [this]
  · have h2 : g i (x - x0) = 0 :=
      (Submodule.mem_dualAnnihilator _).1 (hgA i) _ (F.vsub_mem_direction hx hx0)
    rw [map_sub] at h2
    simp only [aff, Fin.cons_zero, Fin.cons_succ, happ]
    linarith

/-- For `k < d` the minimum in the definition of the depth is attained. -/
theorem exists_halfspace_eq_depth {d k : ℕ} (hk : k < d) (S : Finset (Fin d → ℝ))
    {F : AffineSubspace ℝ (Fin d → ℝ)} (hF : IsFlat k F) :
    ∃ γ : Set (Fin d → ℝ), IsClosedHalfspace γ ∧ (F : Set (Fin d → ℝ)) ⊆ γ ∧
      depth S F = ((S : Set (Fin d → ℝ)) ∩ γ).ncard := by
  classical
  obtain ⟨β, hβ, hβF⟩ := exists_functions hF
  exact Nat.sInf_mem ⟨_, halfspace_mem S hF.1 (hβ.ne_zero ⟨0, by omega⟩) (hβF ⟨0, by omega⟩)⟩

lemma aff_add {d : ℕ} (v w : Fin (d + 1) → ℝ) (x : Fin d → ℝ) :
    aff (v + w) x = aff v x + aff w x := by
  simp only [aff, Pi.add_apply, add_mul, sum_add_distrib]; ring

lemma aff_smul {d : ℕ} (c : ℝ) (v : Fin (d + 1) → ℝ) (x : Fin d → ℝ) :
    aff (c • v) x = c * aff v x := by
  simp only [aff, Pi.smul_apply, smul_eq_mul, mul_add, mul_sum, mul_assoc]

/-- The size of the families and their covering number have the ratio
`(k + 1) / (k + d + 1)`. -/
lemma siz_mul {d k : ℕ} (hk : k < d) :
    siz d (d - k) * (k + 1) = dep d (d - k) * (k + d + 1) := by
  obtain ⟨s, rfl⟩ : ∃ s, d = s + k + 1 := ⟨d - k - 1, by omega⟩
  have h1 : s + k + 1 - k = s + 1 := by omega
  rw [h1]
  simp only [siz, dep, Nat.add_sub_cancel]
  have h2 : (s + k).choose s = (s + k).choose k := by
    rw [← Nat.choose_symm_add]
  have h3 : (s + k + 1).choose s = (s + k + 1).choose (k + 1) :=
    Nat.choose_symm_of_eq_add (by omega)
  have h4 := Nat.add_one_mul_choose_eq (s + k) k
  rw [h2, h3, add_mul, ← h4]
  ring

lemma siz_pos {d k : ℕ} (hk : k < d) : 0 < siz d (d - k) := by
  obtain ⟨s, rfl⟩ : ∃ s, d = s + k + 1 := ⟨d - k - 1, by omega⟩
  have h1 : s + k + 1 - k = s + 1 := by omega
  rw [h1]
  simp only [siz]
  exact Nat.add_pos_left (Nat.choose_pos (by omega)) _

/-- **Double counting.** -/
lemma depth_le_of_family {d k : ℕ} (hk : k < d) (S Bad : Finset (Fin d → ℝ))
    {F : AffineSubspace ℝ (Fin d → ℝ)} (hF : IsFlat k F)
    {β : Fin (d - k) → Fin (d + 1) → ℝ} (hβ : LinearIndependent ℝ β)
    (hβF : ∀ i, ∀ x ∈ F, aff (β i) x = 0) {ι : Type} [Fintype ι]
    (hι : Fintype.card ι = siz d (d - k)) {H : ι → Fin (d + 1) → ℝ}
    (hH : ∀ i, H i ∈ Submodule.span ℝ (Set.range β))
    (hgood : ∀ x ∈ S, x ∉ Bad → (∀ i, aff (H i) x ≠ 0) ∧
      #{i | 0 < aff (H i) x} = dep d (d - k)) :
    (depth S F : ℝ) ≤ (k + 1 : ℝ) / (k + d + 1) * #S + #Bad := by
  classical
  have hvan : ∀ i, ∀ x ∈ F, aff (H i) x = 0 := fun i x hx => by
    refine Submodule.span_induction (p := fun v _ => aff v x = 0) ?_ (by simp [aff]) ?_ ?_ (hH i)
    · rintro _ ⟨j, rfl⟩
      exact hβF j x hx
    · intro v w _ _ h1 h2
      rw [aff_add, h1, h2, add_zero]
    · intro c v _ h
      rw [aff_smul, h, mul_zero]
  have hρ : (0 : ℝ) ≤ (k + 1 : ℝ) / (k + d + 1) := by positivity
  rcases (S \ Bad).eq_empty_or_nonempty with he | ⟨x0, hx0⟩
  · have h1 := depth_le S hF.1 (hβ.ne_zero ⟨0, by omega⟩) (hβF ⟨0, by omega⟩)
    have h2 : depth S F ≤ #Bad :=
      (h1.trans (card_filter_le _ _)).trans (card_le_card (sdiff_eq_empty_iff_subset.1 he))
    have h3 : (depth S F : ℝ) ≤ #Bad := by exact_mod_cast h2
    have h4 : 0 ≤ (k + 1 : ℝ) / (k + d + 1) * #S := by positivity
    linarith
  · have hne : ∀ i, H i ≠ 0 := fun i h0 => by
      rw [Finset.mem_sdiff] at hx0
      refine (hgood x0 hx0.1 hx0.2).1 i ?_
      rw [h0]; simp [aff]
    have h1 : siz d (d - k) * depth S F ≤ ∑ i, #{x ∈ S | 0 ≤ aff (H i) x} := by
      rw [← hι, ← card_univ, ← smul_eq_mul]
      exact card_nsmul_le_sum _ _ _ fun i _ => depth_le S hF.1 (hne i) (hvan i)
    have h2 : ∑ i, #{x ∈ S | 0 ≤ aff (H i) x} = ∑ x ∈ S, #{i | 0 ≤ aff (H i) x} := by
      simp only [card_filter]
      exact sum_comm
    have h3 : ∑ x ∈ S, #{i | 0 ≤ aff (H i) x} ≤
        ∑ x ∈ S, (dep d (d - k) + if x ∈ Bad then siz d (d - k) else 0) := by
      refine sum_le_sum fun x hx => ?_
      split_ifs with hb
      · rw [← hι]
        exact (card_filter_le _ _).trans (by rw [card_univ]; omega)
      · obtain ⟨g1, g2⟩ := hgood x hx hb
        rw [add_zero, ← g2]
        refine card_le_card fun i => ?_
        simp only [mem_filter, mem_univ, true_and]
        exact fun h => lt_of_le_of_ne h (g1 i).symm
    have h4 : ∑ x ∈ S, (dep d (d - k) + if x ∈ Bad then siz d (d - k) else 0) ≤
        #S * dep d (d - k) + #Bad * siz d (d - k) := by
      rw [sum_add_distrib, sum_const, smul_eq_mul, ← sum_filter, sum_const, smul_eq_mul]
      refine Nat.add_le_add_left (Nat.mul_le_mul_right _ (card_le_card fun x hx => ?_)) _
      exact (mem_filter.1 hx).2
    have h5 := (h1.trans h2.le).trans (h3.trans h4)
    have h6 : (siz d (d - k) : ℝ) * depth S F ≤ #S * dep d (d - k) + #Bad * siz d (d - k) := by
      exact_mod_cast h5
    have h7 : (siz d (d - k) : ℝ) * (k + 1) = dep d (d - k) * (k + d + 1) := by
      exact_mod_cast siz_mul hk
    have h8 : (0 : ℝ) < siz d (d - k) := by exact_mod_cast siz_pos hk
    have h9 : (0 : ℝ) < k + d + 1 := by positivity
    have h10 : (dep d (d - k) : ℝ) = siz d (d - k) * ((k + 1 : ℝ) / (k + d + 1)) := by
      rw [← mul_div_assoc, h7, mul_div_cancel_right₀ _ h9.ne']
    rw [h10] at h6
    refine le_of_mul_le_mul_left ?_ h8
    linarith

/-- **The common part of both theorems.** The coordinates of the points of `S j` lie in the sets
`Y b j`, and `η` is a sequence of scales as in `transfer`. If for every choice of at most
`2 ^ d - 1` exceptional values all but `c j` points of `S j` are far from these values, then for
all large `j` every `k`-flat has small depth in `S j`. -/
theorem eventually_shallow {d k : ℕ} (hk : k < d) {η : ℕ → ℕ → ℝ} {Y : ℕ → ℕ → Set ℝ}
    (hη : ∀ b, ∀ᶠ j in atTop, 2 ≤ η b j)
    (hgrow : ∀ b N : ℕ, ∀ᶠ j in atTop, η b j ^ N < η (b + 1) j)
    (hY1 : ∀ b < d, ∀ᶠ j in atTop, ∀ x ∈ Y b j, 1 ≤ x)
    (hY2 : ∀ b < d, ∃ M : ℕ, ∀ᶠ j in atTop, ∀ x ∈ Y b j, x ≤ η (b + 1) j ^ M)
    (S : ℕ → Finset (Fin d → ℝ)) (hS : ∀ j, ∀ x ∈ S j, ∀ b : Fin d, x b ∈ Y b j) (c : ℕ → ℝ)
    (hbad : ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop → ∀ E : Finset (ℕ × (ℕ → ℝ)),
      E.card ≤ 2 ^ d - 1 → (∀ e ∈ E, e.1 < d ∧ ∀ᶠ j in (U : Filter ℕ), e.2 j ∈ Y e.1 j) →
      ∃ Bad : ℕ → Finset (Fin d → ℝ), (∀ᶠ j in (U : Filter ℕ), (#(Bad j) : ℝ) ≤ c j) ∧
        ∀ e ∈ E, ∀ h : e.1 < d, ∀ N : ℕ, ∀ᶠ j in (U : Filter ℕ), ∀ x ∈ S j, x ∉ Bad j →
          ¬ (x ⟨e.1, h⟩ / e.2 j ≤ η e.1 j ^ N ∧ e.2 j / x ⟨e.1, h⟩ ≤ η e.1 j ^ N)) :
    ∀ᶠ j in atTop, ∀ F : AffineSubspace ℝ (Fin d → ℝ), IsFlat k F →
      (depth (S j) F : ℝ) ≤ (k + 1 : ℝ) / (k + d + 1) * #(S j) + c j := by
  classical
  by_contra hcon
  rw [not_eventually] at hcon
  set A : Set ℕ := {j | ¬ ∀ F : AffineSubspace ℝ (Fin d → ℝ), IsFlat k F →
      (depth (S j) F : ℝ) ≤ (k + 1 : ℝ) / (k + d + 1) * #(S j) + c j} with hA
  have hNe : NeBot (atTop ⊓ 𝓟 A) := frequently_mem_iff_neBot.1 hcon
  set U : Ultrafilter ℕ := Ultrafilter.of (atTop ⊓ 𝓟 A) with hU
  have hUle : (U : Filter ℕ) ≤ atTop := (Ultrafilter.of_le _).trans inf_le_left
  have hUA : ∀ᶠ j in (U : Filter ℕ), j ∈ A :=
    (Ultrafilter.of_le _).trans inf_le_right (mem_principal_self A)
  have hex : ∀ j, ∃ (F : AffineSubspace ℝ (Fin d → ℝ)) (β : Fin (d - k) → Fin (d + 1) → ℝ),
      j ∈ A → IsFlat k F ∧ LinearIndependent ℝ β ∧ (∀ i, ∀ x ∈ F, aff (β i) x = 0) ∧
        ¬ (depth (S j) F : ℝ) ≤ (k + 1 : ℝ) / (k + d + 1) * #(S j) + c j := fun j => by
    by_cases hj : j ∈ A
    · have hj' := hj
      rw [hA, Set.mem_ofPred_eq] at hj'
      push Not at hj'
      obtain ⟨F, hF, h⟩ := hj'
      obtain ⟨β, h1, h2⟩ := exists_functions hF
      exact ⟨F, β, fun _ => ⟨hF, h1, h2, not_le.2 h⟩⟩
    · exact ⟨⊥, 0, fun h => absurd h hj⟩
  choose F β hFβ using hex
  obtain ⟨ι, _, H, E, hι, hH, hE, hEY, htr⟩ := transfer U (by omega : 1 ≤ d) (d - k)
    (fun b => hUle (hη b)) (fun b N => hUle (hgrow b N)) (fun b hb => hUle (hY1 b hb))
    (fun b hb => (hY2 b hb).imp fun M hM => hUle hM) β (hUA.mono fun j hj => (hFβ j hj).2.1)
  obtain ⟨Bad, hBadc, hBad⟩ := hbad U hUle E hE hEY
  -- the family covers all good points equally often
  have key : ∀ᶠ j in (U : Filter ℕ), ∀ x ∈ S j, x ∉ Bad j → (∀ i, aff (H i j) x ≠ 0) ∧
      #{i | 0 < aff (H i j) x} = dep d (d - k) := by
    by_contra hcon
    have hcon := Ultrafilter.eventually_not.2 hcon
    have hx : ∀ j, ∃ x, (¬ ∀ x ∈ S j, x ∉ Bad j → (∀ i, aff (H i j) x ≠ 0) ∧
        #{i | 0 < aff (H i j) x} = dep d (d - k)) → x ∈ S j ∧ x ∉ Bad j ∧
        ¬ ((∀ i, aff (H i j) x ≠ 0) ∧ #{i | 0 < aff (H i j) x} = dep d (d - k)) := fun j => by
      by_cases h : ∃ x, x ∈ S j ∧ x ∉ Bad j ∧
        ¬ ((∀ i, aff (H i j) x ≠ 0) ∧ #{i | 0 < aff (H i j) x} = dep d (d - k))
      · obtain ⟨x, hx⟩ := h
        exact ⟨x, fun _ => hx⟩
      · refine ⟨0, fun h' => absurd (fun x hx hxB => ?_) h'⟩
        by_contra h3
        exact h ⟨x, hx, hxB, h3⟩
    choose x hx using hx
    have hxS := hcon.mono fun j hj => hx j hj
    have h1 := htr (fun j => pt (x j)) (hxS.mono fun j hj => ⟨rfl, fun b hb => by
      simpa [pt, hb] using hS j _ hj.1 ⟨b, hb⟩⟩) (fun e he N => by
      have hed := (hEY e he).1
      filter_upwards [hBad e he hed N, hxS] with j h1 h2
      simpa only [pt, hed, dite_true] using h1 _ h2.1 h2.2.1)
    obtain ⟨j, h2, h3⟩ := (h1.and hxS).exists
    simp only [ev_pt] at h2
    exact h3.2.2 h2
  obtain ⟨j, h1, h2, h3⟩ := (key.and (hBadc.and hUA)).exists
  obtain ⟨g1, g2, g3, g4⟩ := hFβ j h3
  have := depth_le_of_family hk (S j) (Bad j) g1 g2 g3 hι (fun i => hH i j) h1
  exact g4 (this.trans (by linarith))

end StretchedGridFlats
