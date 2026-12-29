import Conjectures.HindmanStraussLargeness.Quasi
import Conjectures.HindmanStraussDensityJ.DSets

/-!
# First entries matrices, and the relation between the two notions

The assertion (3) of the written proof: for a first entries matrix and an idempotent `p` whose
members all have positive upper Banach density, or are all piecewise syndetic, some idempotent of
the same kind on the input vectors is sent to `p` by every row. Piecewise syndetic sets have
positive upper Banach density, so the closure of the smallest ideal consists of ultrafilters of the
first kind.
-/

open Finset Filter Matrix
open scoped Classical

namespace HindmanStraussLargeness

open HindmanStraussDensityJ (IsPiecewiseSyndetic mem_add toZ box mem_box proportion
  upperBanachDensity upperDensity regular_density bddAbove_proportion
  box_nonempty mem_solPNat_iff charged_stage density_solPNat_pos)
open EssentialCrMatrixPreimages (Regular im solPNat star_mem)

attribute [local instance] Ultrafilter.add Ultrafilter.addSemigroup

variable {ι κ : Type} [Fintype κ]

/-! ### Boxes -/

/-- Piecewise syndetic sets of vectors in terms of cubes: finitely many shifts of the set cover
arbitrarily large cubes. -/
theorem isPiecewiseSyndetic_iff_boxes {C : Set (κ → ℕ+)} : IsPiecewiseSyndetic C ↔
    ∃ G : Finset (κ → ℕ+), ∀ L : ℕ+, ∃ a, ∀ x ∈ box a fun _ => L, ∃ g ∈ G, g + x ∈ C := by
  constructor
  · rintro ⟨G, hG⟩
    refine ⟨G, fun L => ?_⟩
    obtain ⟨x, hx⟩ := hG (box (fun _ => 1) fun _ => L)
    refine ⟨x + 1, fun y hy => ?_⟩
    have h1 := mem_box.1 hy
    have h2 : ∀ j, x j < y j := fun j => (PNat.lt_add_right (x j) 1).trans_le (h1 j).1
    obtain ⟨g, hg, h3⟩ := hx (y - x) (mem_box.2 fun j => ⟨one_le, by
      have h4 : (y j : ℕ) < (x j + 1) + L := (h1 j).2
      have h5 : ((y j - x j : ℕ+) : ℕ) = y j - x j := by rw [PNat.sub_coe, ite_eq_left (h2 j)]
      change ((y j - x j : ℕ+) : ℕ) < 1 + L
      omega⟩)
    refine ⟨g, hg, ?_⟩
    have h6 : y - x + x = y := funext fun j => by
      change y j - x j + x j = y j
      rw [add_comm]; exact PNat.add_sub_of_lt (h2 j)
    rwa [h6] at h3
  · rintro ⟨G, hG⟩
    refine ⟨G, fun F => ?_⟩
    obtain ⟨a, ha⟩ := hG (∑ f ∈ F, ∑ j, (f j : ℕ)).succPNat
    refine ⟨a, fun f hf => ha _ (mem_box.2 fun j => ⟨?_, ?_⟩)⟩
    · change (a j : ℕ) ≤ f j + a j
      omega
    · have h1 : (f j : ℕ) ≤ ∑ j, (f j : ℕ) :=
        single_le_sum (f := fun j => (f j : ℕ)) (fun _ _ => Nat.zero_le _) (mem_univ j)
      have h2 : ∑ j, (f j : ℕ) ≤ ∑ f ∈ F, ∑ j, (f j : ℕ) :=
        single_le_sum (f := fun f : κ → ℕ+ => ∑ j, (f j : ℕ)) (fun _ _ => Nat.zero_le _) hf
      change (f j : ℕ) + a j < a j + ((∑ f ∈ F, ∑ j, (f j : ℕ)) + 1)
      omega

theorem proportion_eq_one {X : Type*} {U : Set X} {B : Finset X} (h : ∀ x ∈ B, x ∈ U)
    (hB : B.Nonempty) : proportion U B = 1 := by
  rw [proportion, filter_true_of_mem h, div_self]
  exact_mod_cast (card_pos.2 hB).ne'

/-- Piecewise syndetic sets have positive upper Banach density. -/
theorem density_of_piecewiseSyndetic {C : Set (κ → ℕ+)} (h : IsPiecewiseSyndetic C) :
    0 < upperBanachDensity C := by
  obtain ⟨G, hG⟩ := isPiecewiseSyndetic_iff_boxes.1 h
  let T : Set (κ → ℕ+) := {x | ∃ g ∈ G, g + x ∈ C}
  have hT : 1 ≤ upperBanachDensity T := by
    refine le_ciInf fun L => ?_
    obtain ⟨a, ha⟩ := hG L
    refine (proportion_eq_one (U := T) ha (box_nonempty _ _)).ge.trans ?_
    exact le_ciSup (bddAbove_proportion T L) ⟨(a, fun _ => L), fun _ => le_rfl⟩
  -- one of the shifts has positive density
  obtain ⟨p, hTp, hp⟩ := regular_density.exists_ultrafilter_mem (one_pos.trans_le hT)
  obtain ⟨g, -, hg⟩ := (Ultrafilter.eventually_exists_mem_iff G.finite_toSet).1
    (show ∀ᶠ x in (p : Filter (κ → ℕ+)), ∃ g ∈ G, g + x ∈ C from hTp)
  exact regular_density.shift g C (hp _ hg)

/-- The members of the ultrafilters in the closure of the smallest ideal have positive upper Banach
density. -/
theorem density_of_mem_closure {p : Ultrafilter (κ → ℕ+)}
    (hp : p ∈ closure (smallestIdeal (Ultrafilter (κ → ℕ+)))) :
    ∀ B ∈ p, 0 < upperBanachDensity B :=
  fun B hB => density_of_piecewiseSyndetic (mem_closure_smallestIdeal.1 hp B hB)

/-! ### Common idempotents -/

/-- If the preimages of all members of an idempotent `p` have a partition regular property, then
some idempotent all of whose members have the property contains all these preimages. -/
theorem exists_common [Finite ι] {A : Matrix ι κ ℚ} {L : Set (κ → ℕ+) → Prop} (hL : Regular L)
    {p : Ultrafilter ℕ+} (hp : p + p = p) (h : ∀ P ∈ p, L (solPNat A P)) :
    ∃ q : Ultrafilter (κ → ℕ+), q + q = q ∧ (∀ B ∈ q, L B) ∧ ∀ P ∈ p, solPNat A P ∈ q := by
  have hmono : ∀ {P Q : Set ℕ+}, P ⊆ Q → solPNat A P ⊆ solPNat A Q := fun h x hx i =>
    (hx i).imp fun c hc => ⟨h hc.1, hc.2⟩
  let 𝓕 : Filter (κ → ℕ+) :=
    { sets := {B | ∃ P ∈ p, solPNat A P ⊆ B}
      univ_sets := ⟨_, univ_mem, Set.subset_univ _⟩
      sets_of_superset := fun ⟨P, hP, h1⟩ h2 => ⟨P, hP, h1.trans h2⟩
      inter_sets := by
        rintro B D ⟨P, hP, h1⟩ ⟨Q, hQ, h2⟩
        exact ⟨P ∩ Q, inter_mem hP hQ, Set.subset_inter
          ((hmono Set.inter_subset_left).trans h1) ((hmono Set.inter_subset_right).trans h2)⟩ }
  obtain ⟨q, hq, hq𝓕, hqL⟩ := hL.exists_idempotent 𝓕
    (by rintro V ⟨P, hP, h1⟩; exact hL.mono (h P hP) h1) (by
      rintro V ⟨P, hP, h1⟩
      refine ⟨_, star_mem hp hP, fun x hx => ?_⟩
      choose c hc hcx using mem_solPNat_iff.1 hx
      refine ⟨_, iInter_mem.2 fun i => (hc i).2, fun y hy => h1 (mem_solPNat_iff.2 fun i => ?_)⟩
      obtain ⟨b, hb, hby⟩ := mem_solPNat_iff.1 hy i
      refine ⟨c i + b, Set.mem_iInter.1 hb i, ?_⟩
      rw [toZ_add, map_add, Pi.add_apply, hcx, hby]
      push_cast
      rfl)
  exact ⟨q, hq, hqL, fun P hP => hq𝓕 ⟨P, hP, subset_rfl⟩⟩

/-- An integer matrix is a first entries matrix if each row has a first nonzero entry, this entry is
positive, and rows with their first entries in the same column have the same first entry. -/
def IsFirstEntries {m : ℕ} (B : Matrix ι (Fin m) ℤ) : Prop :=
  ∃ f : ι → Fin m, (∀ i, 0 < B i (f i)) ∧ (∀ i j, j < f i → B i j = 0) ∧
    ∀ i i', f i = f i' → B i (f i) = B i' (f i')

theorem IsFirstEntries.exists_layers {m : ℕ} {B : Matrix ι (Fin m) ℤ} (hB : IsFirstEntries B) :
    ∃ (ρ : ι → ℕ) (g : ℕ → Fin m → ℚ), (∀ l j, 0 ≤ g l j) ∧
      ∀ l i, (ρ i = l → (B.map (Int.cast : ℤ → ℚ) *ᵥ g l) i = 1) ∧
        (l < ρ i → (B.map (Int.cast : ℤ → ℚ) *ᵥ g l) i = 0) := by
  obtain ⟨f, hpos, hzero, hsame⟩ := hB
  let c : Fin m → ℚ := fun j => if h : ∃ i, f i = j then 1 / (B h.choose j : ℚ) else 0
  have hc : ∀ i, c (f i) = 1 / (B i (f i) : ℚ) := fun i => by
    have h : ∃ i', f i' = f i := ⟨i, rfl⟩
    have h1 : c (f i) = 1 / (B h.choose (f i) : ℚ) := dite_eq_left h
    have h2 := hsame _ _ h.choose_spec
    rw [h.choose_spec] at h2
    rw [h1, h2]
  have hc0 : ∀ j, 0 ≤ c j := fun j => by
    by_cases h : ∃ i, f i = j
    · obtain ⟨i, rfl⟩ := h
      rw [hc]
      exact one_div_nonneg.2 (Int.cast_nonneg (hpos i).le)
    · have h1 : c j = 0 := dite_eq_right h
      exact h1.ge
  let g : ℕ → Fin m → ℚ := fun l j => if (j : ℕ) = l then c j else 0
  have hg : ∀ l i, (B.map (Int.cast : ℤ → ℚ) *ᵥ g l) i = ∑ j, (B i j : ℚ) * g l j :=
    fun _ _ => rfl
  refine ⟨fun i => f i, g, fun l j => ?_, fun l i => ⟨fun h => ?_, fun h => ?_⟩⟩
  · by_cases h : (j : ℕ) = l
    · have h1 : g l j = c j := ite_eq_left h
      rw [h1]; exact hc0 j
    · have h1 : g l j = 0 := ite_eq_right h
      exact h1.ge
  · have h1 : g l (f i) = c (f i) := ite_eq_left h
    rw [hg, sum_eq_single (f i), h1, hc]
    · exact mul_one_div_cancel (Int.cast_ne_zero.2 (hpos i).ne')
    · intro j _ hj
      have h2 : g l j = 0 := ite_eq_right fun h2 : (j : ℕ) = l => hj (Fin.ext (h2.trans h.symm))
      rw [h2, mul_zero]
    · exact fun h1 => absurd (mem_univ _) h1
  · rw [hg]
    refine sum_eq_zero fun j _ => ?_
    by_cases h1 : (j : ℕ) = l
    · rw [hzero i j (by rw [Fin.lt_def, h1]; exact h), Int.cast_zero, zero_mul]
    · have h2 : g l j = 0 := ite_eq_right h1
      rw [h2, mul_zero]

/-- The preimages of the members of `p` under a layered matrix have positive upper Banach
density. -/
theorem density_sol [Finite ι] {A : Matrix ι κ ℚ} {ρ : ι → ℕ} {g : ℕ → κ → ℚ}
    (hg : ∀ l j, 0 ≤ g l j)
    (hAg : ∀ l i, (ρ i = l → (A *ᵥ g l) i = 1) ∧ (l < ρ i → (A *ᵥ g l) i = 0))
    {p : Ultrafilter ℕ+} (hp : p + p = p) (hpD : ∀ P ∈ p, 0 < upperDensity P) {P : Set ℕ+}
    (hP : P ∈ p) : 0 < upperBanachDensity (solPNat A P) := by
  have := Fintype.ofFinite ι
  obtain ⟨M, h1, h2, h3⟩ := charged_stage hg hAg (m := univ.sup ρ + 1)
    (fun i => Nat.lt_succ_of_le (Finset.le_sup (mem_univ i))) hp hpD (univ.sup ρ + 1) 0 (by omega) 1
    one_pos P hP
  exact density_solPNat_pos h1 h2 (h3.trans_le (M.mass_mono fun x hx i => hx.2 i (Nat.zero_le _)))

/-- An ultrafilter that contains the preimages of all members of `p` is sent to `p` by the rows. -/
theorem map_row_eq {m : ℕ} {B : Matrix ι (Fin m) ℤ} {p : Ultrafilter ℕ+}
    {w : Ultrafilter (Fin m → ℕ+)} (h : ∀ P ∈ p, solPNat (B.map (Int.cast : ℤ → ℚ)) P ∈ w) (i : ι) :
    w.map (fun z => ∑ j, B i j * ((z j : ℕ) : ℤ)) = p.map fun n => ((n : ℕ) : ℤ) := by
  refine Ultrafilter.coe_le_coe.1 fun P hP => ?_
  change {z | ∑ j, B i j * ((z j : ℕ) : ℤ) ∈ P} ∈ w
  refine mem_of_superset (h _ (show (fun n : ℕ+ => ((n : ℕ) : ℤ)) ⁻¹' P ∈ p from hP)) fun z hz => ?_
  obtain ⟨c, hc, h1⟩ := hz i
  have h2 : ∑ j, B i j * ((z j : ℕ) : ℤ) = ((c : ℕ) : ℤ) := by
    have h3 : ∑ j, (B i j : ℚ) * ((z j : ℕ) : ℚ) = ((c : ℕ) : ℚ) := h1
    exact_mod_cast h3
  change _ ∈ P
  rw [h2]
  exact hc

/-- **Assertion (3), densities.** For a first entries matrix `B` and an idempotent `p` whose members
have positive upper Banach density there is such an idempotent on the input vectors that every row
of `B` sends to `p`. -/
theorem firstEntries_density [Finite ι] {m : ℕ} {B : Matrix ι (Fin m) ℤ} (hB : IsFirstEntries B)
    {p : Ultrafilter ℕ+} (hp : p + p = p) (hpD : ∀ P ∈ p, 0 < upperDensity P) :
    ∃ w : Ultrafilter (Fin m → ℕ+), w + w = w ∧ (∀ P ∈ w, 0 < upperBanachDensity P) ∧
      ∀ i, w.map (fun z => ∑ j, B i j * ((z j : ℕ) : ℤ)) = p.map fun n => ((n : ℕ) : ℤ) := by
  obtain ⟨ρ, g, hg, hAg⟩ := hB.exists_layers
  obtain ⟨w, hw, hwD, h⟩ := exists_common regular_density hp fun P hP =>
    density_sol hg hAg hp hpD hP
  exact ⟨w, hw, hwD, map_row_eq h⟩

/-- **Assertion (3), closure of the smallest ideal.** For a first entries matrix `B` and an
idempotent `p` in the closure of the smallest ideal there is such an idempotent on the input vectors
that every row of `B` sends to `p`. -/
theorem firstEntries_quasi [Finite ι] {m : ℕ} {B : Matrix ι (Fin m) ℤ} (hB : IsFirstEntries B)
    {p : Ultrafilter ℕ+} (hp : p + p = p) (hpK : p ∈ closure (smallestIdeal (Ultrafilter ℕ+))) :
    ∃ w ∈ closure (smallestIdeal (Ultrafilter (Fin m → ℕ+))), w + w = w ∧
      ∀ i, w.map (fun z => ∑ j, B i j * ((z j : ℕ) : ℤ)) = p.map fun n => ((n : ℕ) : ℤ) := by
  obtain ⟨ρ, g, hg, hAg⟩ := hB.exists_layers
  obtain ⟨w, hw, hwK, h⟩ := exists_common regular_piecewiseSyndetic hp fun P hP =>
    piecewiseSyndetic_sol hg hAg hp (mem_closure_smallestIdeal.1 hpK) hP
  exact ⟨w, mem_closure_smallestIdeal.2 hwK, hw, map_row_eq h⟩

end HindmanStraussLargeness
