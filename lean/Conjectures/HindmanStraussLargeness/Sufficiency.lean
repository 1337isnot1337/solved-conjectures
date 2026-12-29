import Conjectures.HindmanStraussLargeness.Quasi
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Order.Filter.Pi

/-!
# Independent rows preserve strong centrality

Let the rows of a rational matrix be linearly independent with nonnegative entries. In a minimal
left ideal of the ultrafilters on the inputs take an idempotent. Its images under the rows lie in
left ideals, each of which contains an idempotent with the prescribed member. A right inverse of the
matrix, up to a common factor, gives a point of the original ideal with these idempotents as images.
-/

open Finset Filter Matrix

namespace HindmanStraussLargeness

open HindmanStraussDensityJ (mem_add mem_solPNat_iff)
open HindmanStraussDensityJ renaming toZ → vecZ
open EssentialCrMatrixPreimages (im im_apply solPNat multiples_mem exists_denominator)

attribute [local instance] Ultrafilter.add Ultrafilter.addSemigroup

/-- Multiplication by `d` on the positive integers. -/
def dil (d : ℕ+) : ℕ+ →ₙ+ ℕ+ where
  toFun n := d * n
  map_add' := mul_add d

/-- A multiple of a strongly central set is strongly central. -/
theorem IsStronglyCentral.dilate {C : Set ℕ+} (hC : IsStronglyCentral C) (d : ℕ+) :
    IsStronglyCentral (dil d '' C) := by
  intro L hL
  obtain ⟨p, hpL, hp⟩ := hL.exists_idempotent Ultrafilter.continuous_add_left
  obtain ⟨r, hr⟩ := exists_map_eq (f := dil d) (fun a b h => mul_left_cancel h) (u := p) (by
    refine mem_of_superset (multiples_mem hp d d.pos) ?_
    rintro n ⟨k, hk⟩
    change ((n : ℕ) : ℤ) = d * k at hk
    obtain ⟨c, hc⟩ : (d : ℕ) ∣ n := Int.natCast_dvd_natCast.1 ⟨k, hk⟩
    obtain ⟨c, rfl⟩ := PNat.dvd_iff.2 ⟨c, hc⟩
    exact ⟨c, rfl⟩)
  obtain ⟨e, ⟨u, rfl⟩, he, hCe⟩ := isStronglyCentral_iff.1 hC _ (isLeftIdeal_range r)
  refine ⟨(u + r).map (dil d), ?_, ?_, ?_⟩
  · rw [HLSConsecutiveTriples.map_add', hr]
    exact hL.prop.2 _ _ hpL
  · rw [← HLSConsecutiveTriples.map_add']
    exact congrArg _ he
  · change dil d ⁻¹' (dil d '' C) ∈ u + r
    exact mem_of_superset hCe (Set.subset_preimage_image _ _)

variable {ι κ : Type} [Fintype κ]

/-- A nonzero row of natural numbers as a map into the positive integers. -/
def rowHom (a : κ → ℕ) (ha : ∃ j, a j ≠ 0) : (κ → ℕ+) →ₙ+ ℕ+ where
  toFun x := ⟨∑ j, a j * x j, by
    obtain ⟨j, hj⟩ := ha
    exact sum_pos' (fun _ _ => Nat.zero_le _)
      ⟨j, mem_univ _, Nat.mul_pos (Nat.pos_of_ne_zero hj) (x j).pos⟩⟩
  map_add' x y := PNat.coe_injective (by
    change ∑ j, a j * ((x j + y j : ℕ+) : ℕ) = ∑ j, a j * (x j : ℕ) + ∑ j, a j * (y j : ℕ)
    simp only [PNat.add_coe, mul_add, sum_add_distrib])

theorem rowHom_coe (a : κ → ℕ) (ha : ∃ j, a j ≠ 0) (x : κ → ℕ+) :
    (rowHom a ha x : ℕ) = ∑ j, a j * (x j : ℕ) := rfl

/-- The vector of positive integers given by an integer vector, with the value one at coordinates
that are not positive. -/
def posVec (v : κ → ℤ) : κ → ℕ+ := fun j => if h : 0 < v j then ⟨(v j).toNat, by omega⟩ else 1

omit [Fintype κ] in
theorem posVec_coe {v : κ → ℤ} {j : κ} (h : 0 < v j) : ((posVec v j : ℕ) : ℤ) = v j := by
  have h1 : posVec v j = ⟨(v j).toNat, by omega⟩ := dite_eq_left h
  rw [h1]
  exact Int.toNat_of_nonneg h.le

omit [Fintype κ] in
/-- The coordinates tend to infinity along the points of the smallest ideal. -/
theorem large_coordinates {q : Ultrafilter (κ → ℕ+)}
    (hq : q ∈ smallestIdeal (Ultrafilter (κ → ℕ+))) (N : κ → ℕ+) : {x | ∀ j, N j < x j} ∈ q := by
  obtain ⟨u, hu⟩ := mem_smallestIdeal.1 hq (pure N)
  rw [← hu]
  refine mem_add.2 (mem_of_superset univ_mem fun m _ => ?_)
  change {y | ∀ j, N j < (m + (N + y)) j} ∈ q
  refine mem_of_superset univ_mem fun y _ j => ?_
  change (N j : ℕ) < m j + (N j + y j)
  have := (y j).pos
  omega

/-- Rows of natural numbers with a right inverse, up to the factor `c`, preserve strong
centrality. -/
theorem strong_of_rightInverse [Finite ι] {a : ι → κ → ℕ} (ha : ∀ i, ∃ j, a i j ≠ 0)
    {V : κ → ι → ℤ} {c : ℕ} (hc : 0 < c) [DecidableEq ι]
    (hV : ∀ i k, ∑ j, (a i j : ℤ) * V j k = if i = k then (c : ℤ) else 0) {C : Set ℕ+}
    (hC : IsStronglyCentral C) : IsStronglyCentral {x | ∀ i, rowHom (a i) (ha i) x ∈ C} := by
  have := Fintype.ofFinite ι
  intro M hM
  obtain ⟨q, hqM, hq⟩ := hM.exists_idempotent Ultrafilter.continuous_add_left
  -- an idempotent for each row
  choose e hep he hCe using fun i => isStronglyCentral_iff.1 hC _
    (isLeftIdeal_range (q.map (rowHom (a i) (ha i))))
  have hpp : ∀ i, q.map (rowHom (a i) (ha i)) + q.map (rowHom (a i) (ha i)) =
      q.map (rowHom (a i) (ha i)) := fun i => by rw [← HLSConsecutiveTriples.map_add', hq]
  have hep' : ∀ i, e i + q.map (rowHom (a i) (ha i)) = e i := fun i => by
    obtain ⟨u, hu⟩ := hep i
    rw [← hu]
    simp only [add_assoc, hpp]
  -- all prescribed outputs at the same time
  let ω : Ultrafilter (ι → ℕ+) := Ultrafilter.of (Filter.pi fun i => (e i : Filter ℕ+))
  have hω : ∀ i, ω.map (fun z => z i) = e i := fun i => Ultrafilter.coe_le_coe.1
    ((map_mono (Ultrafilter.of_le _)).trans (tendsto_eval_pi _ i))
  let y : (ι → ℕ+) → κ → ℤ := fun z j => ∑ k, V j k * (((z k : ℕ) : ℤ) / c)
  have hy : ∀ᶠ z in (ω : Filter (ι → ℕ+)), ∀ i, ∑ j, (a i j : ℤ) * y z j = ((z i : ℕ) : ℤ) := by
    have h1 : ∀ᶠ z in (ω : Filter (ι → ℕ+)), ∀ k, (c : ℤ) ∣ ((z k : ℕ) : ℤ) :=
      eventually_all.2 fun k => by
        have h2 := multiples_mem (he k) c hc
        rw [← hω k] at h2
        exact h2
    filter_upwards [h1] with z hz i
    simp only [y, mul_sum]
    rw [sum_comm]
    simp only [← mul_assoc]
    simp only [← sum_mul, hV, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
    exact Int.mul_ediv_cancel' (hz i)
  let q₁ : Ultrafilter (κ → ℕ+) := ω.bind fun z => q.map fun x => posVec (y z + vecZ x)
  have hlarge : ∀ z, ∀ᶠ x in (q : Filter (κ → ℕ+)), ∀ j, 0 < (y z + vecZ x) j := fun z => by
    have h1 := large_coordinates ⟨M, hM, hqM⟩ fun j => (y z j).natAbs.succPNat
    refine mem_of_superset h1 fun x hx j => ?_
    have h2 : (y z j).natAbs + 1 < (x j : ℕ) := hx j
    change 0 < y z j + ((x j : ℕ) : ℤ)
    omega
  have h1 : q₁ + q = q₁ := by
    refine Ultrafilter.coe_inj.1 (Filter.ext fun B => ?_)
    change (∀ᶠ z in (ω : Filter (ι → ℕ+)), ∀ᶠ x in (q : Filter (κ → ℕ+)),
      ∀ᶠ x' in (q : Filter (κ → ℕ+)),
      posVec (y z + vecZ x) + x' ∈ B) ↔
        ∀ᶠ z in (ω : Filter (ι → ℕ+)), ∀ᶠ x in (q : Filter (κ → ℕ+)), posVec (y z + vecZ x) ∈ B
    refine eventually_congr (Eventually.of_forall fun z => ?_)
    have h2 : (∀ᶠ x in (q : Filter (κ → ℕ+)), posVec (y z + vecZ x) ∈ B) ↔
        ∀ᶠ x in (q : Filter (κ → ℕ+)), ∀ᶠ x' in (q : Filter (κ → ℕ+)),
          posVec (y z + vecZ (x + x')) ∈ B := by
      conv_lhs => rw [← hq]
      rfl
    rw [h2]
    refine eventually_congr ((hlarge z).mono fun x hx => ?_)
    refine eventually_congr (Eventually.of_forall fun x' => ?_)
    have h3 : posVec (y z + vecZ x) + x' = posVec (y z + vecZ (x + x')) := by
      funext j
      apply PNat.coe_injective
      have h4 : (y z + vecZ (x + x')) j = (y z + vecZ x) j + ((x' j : ℕ) : ℤ) := by
        rw [toZ_add, ← add_assoc]; rfl
      have h5 : 0 < (y z + vecZ (x + x')) j := by
        rw [h4]; exact add_pos (hx j) (Int.natCast_pos.2 (x' j).pos)
      have h6 : (((posVec (y z + vecZ x) j : ℕ) + (x' j : ℕ) : ℕ) : ℤ) =
          (posVec (y z + vecZ (x + x')) j : ℕ) := by
        rw [posVec_coe h5, h4, Nat.cast_add, posVec_coe (hx j)]
      exact_mod_cast h6
    rw [h3]
  have h2 : ∀ i, q₁.map (rowHom (a i) (ha i)) = e i := fun i => by
    rw [← hep' i, ← hω i]
    refine Ultrafilter.coe_inj.1 (Filter.ext fun B => ?_)
    change (∀ᶠ z in (ω : Filter (ι → ℕ+)), ∀ᶠ x in (q : Filter (κ → ℕ+)),
      rowHom (a i) (ha i) (posVec (y z + vecZ x)) ∈ B) ↔
        ∀ᶠ z in (ω : Filter (ι → ℕ+)), ∀ᶠ x in (q : Filter (κ → ℕ+)),
          z i + rowHom (a i) (ha i) x ∈ B
    refine eventually_congr (hy.mono fun z hz => ?_)
    refine eventually_congr ((hlarge z).mono fun x hx => ?_)
    have h3 : rowHom (a i) (ha i) (posVec (y z + vecZ x)) = z i + rowHom (a i) (ha i) x := by
      apply PNat.coe_injective
      have h4 : ((rowHom (a i) (ha i) (posVec (y z + vecZ x)) : ℕ) : ℤ) =
          (z i : ℕ) + (rowHom (a i) (ha i) x : ℕ) := by
        rw [rowHom_coe, rowHom_coe, ← hz i]
        push_cast
        rw [← sum_add_distrib]
        refine sum_congr rfl fun j _ => ?_
        rw [posVec_coe (hx j), ← mul_add]
        rfl
      exact_mod_cast h4
    rw [h3]
  -- an idempotent with these images
  obtain ⟨p, ⟨hpM, hp⟩, hpp⟩ := exists_idempotent_in_compact_add_subsemigroup
    Ultrafilter.continuous_add_left
    (M ∩ {p | ∀ i, p.map (rowHom (a i) (ha i)) = e i})
    ⟨q₁, by rw [← h1]; exact hM.prop.2 q₁ q hqM, h2⟩
    ((hM.isClosed Ultrafilter.continuous_add_left).inter (by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun i =>
        isClosed_singleton.preimage (HLSConsecutiveTriples.continuous_map' _))).isCompact
    (by
      rintro x ⟨hx, hx1⟩ x' ⟨hx', hx1'⟩
      exact ⟨hM.prop.2 x x' hx', fun i => by
        rw [HLSConsecutiveTriples.map_add', hx1 i, hx1' i, he i]⟩)
  refine ⟨p, hpM, hpp, ?_⟩
  refine mem_of_superset (iInter_mem.2 fun i => ?_) fun x hx i => Set.mem_iInter.1 hx i
  change C ∈ p.map (rowHom (a i) (ha i))
  rw [hp i]
  exact hCe i

/-- **Independent rows.** A matrix with nonnegative entries and linearly independent rows preserves
strong centrality. -/
theorem isStronglyCentral_solPNat [Finite ι] {A : Matrix ι κ ℚ} (h0 : ∀ i j, 0 ≤ A i j)
    (hA : LinearIndependent ℚ A) {C : Set ℕ+} (hC : IsStronglyCentral C) :
    IsStronglyCentral (solPNat A C) := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨d, hd, hdA⟩ := exists_denominator fun q : ι × κ => A q.1 q.2
  choose m hm using fun i j => hdA (i, j)
  have hm0 : ∀ i j, 0 ≤ m i j := fun i j => by
    have : (0 : ℚ) ≤ m i j := by rw [← hm]; exact mul_nonneg (Nat.cast_nonneg _) (h0 i j)
    exact_mod_cast this
  let a : ι → κ → ℕ := fun i j => (m i j).toNat
  have ha' : ∀ i j, ((a i j : ℕ) : ℤ) = m i j := fun i j => Int.toNat_of_nonneg (hm0 i j)
  have haA : ∀ i j, ((a i j : ℕ) : ℚ) = d * A i j := fun i j => by
    rw [hm]; exact_mod_cast ha' i j
  have hd0 : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have ha : ∀ i, ∃ j, a i j ≠ 0 := fun i => by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (hA.ne_zero i)
    refine ⟨j, fun h => hj ?_⟩
    have := haA i j
    rw [h, Nat.cast_zero] at this
    exact (mul_eq_zero.1 this.symm).resolve_left hd0
  -- a right inverse up to a common factor
  obtain ⟨V, c, hc, hV⟩ : ∃ (V : κ → ι → ℤ) (c : ℕ), 0 < c ∧
      ∀ i k, ∑ j, (a i j : ℤ) * V j k = if i = k then (c : ℤ) else 0 := by
    have hsurj := Matrix.mulVec_surjective_iff_exists_right_inverse.1
      (LinearIndependent.mulVec_surjective (M := A) hA)
    obtain ⟨W, hW⟩ := hsurj
    obtain ⟨c, hc, hcW⟩ := exists_denominator fun q : κ × ι => W q.1 q.2
    choose V hV using fun j k => hcW (j, k)
    refine ⟨V, d * c, Nat.mul_pos hd hc, fun i k => ?_⟩
    have h1 : ∑ j, A i j * W j k = if i = k then 1 else 0 := by
      have := congrFun (congrFun hW i) k
      rwa [Matrix.mul_apply, Matrix.one_apply] at this
    have h2 : ∑ j, (a i j : ℚ) * V j k = if i = k then ((d * c : ℕ) : ℚ) else 0 := by
      calc ∑ j, (a i j : ℚ) * V j k = ∑ j, d * c * (A i j * W j k) :=
            sum_congr rfl fun j _ => by rw [haA, ← hV]; ring
        _ = _ := by rw [← mul_sum, h1]; split_ifs <;> simp
    exact_mod_cast h2
  have h1 := strong_of_rightInverse ha hc hV (hC.dilate ⟨d, hd⟩)
  convert h1 using 1
  ext x
  rw [mem_solPNat_iff]
  refine forall_congr' fun i => ?_
  have h2 : ((rowHom (a i) (ha i) x : ℕ) : ℚ) = d * im A (vecZ x) i := by
    rw [rowHom_coe, im_apply, mulVec, dotProduct, mul_sum]
    push_cast
    refine sum_congr rfl fun j _ => ?_
    rw [haA, toZ_apply, mul_assoc]
    push_cast
    rfl
  constructor
  · rintro ⟨n, hn, h3⟩
    refine ⟨n, hn, PNat.coe_injective ?_⟩
    rw [h3] at h2
    change d * (n : ℕ) = (rowHom (a i) (ha i) x : ℕ)
    exact_mod_cast h2.symm
  · rintro ⟨n, hn, h3⟩
    refine ⟨n, hn, mul_left_cancel₀ hd0 (h2.symm.trans ?_)⟩
    rw [← h3]
    change ((d * (n : ℕ) : ℕ) : ℚ) = _
    push_cast
    rfl

end HindmanStraussLargeness
