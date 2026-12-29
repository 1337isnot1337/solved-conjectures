import Conjectures.HLSConsecutiveTriples
import Conjectures.HindmanStraussDensityJ.Residues

/-!
# Piecewise syndetic sets under rational matrices

Members of minimal idempotents are piecewise syndetic, and each piecewise syndetic set has a
translate that belongs to a minimal idempotent. For an image partition regular matrix each minimal
idempotent of the positive integers is the common image, along all rows, of a minimal idempotent of
the positive integer vectors. This gives the equivalence of the conditions (a), (e) and (h) in the
theorem of Hindman and Strauss.
-/

open Finset Filter Matrix
open scoped Classical

namespace HindmanStraussDensityJ

open EssentialCrMatrixPreimages (im im_apply ImagePartitionRegular solPNat Regular Essential IsJSet
  star_mem exists_clear)
open EssentialCrMatrixPreimages.Scalar (toInt toInt_add)
open HLSConsecutiveTriples (IsMinimalIdempotent exists_minimalIdempotent)

attribute [local instance] Ultrafilter.add Ultrafilter.addSemigroup

/-- A set is piecewise syndetic if finitely many of its translates have a thick union: for some
finite set `G` each finite set `F` has a translate `F + x` whose elements are moved to the set by
elements of `G`. -/
def IsPiecewiseSyndetic {M : Type*} [AddCommSemigroup M] (C : Set M) : Prop :=
  ∃ G : Finset M, ∀ F : Finset M, ∃ x, ∀ f ∈ F, ∃ g ∈ G, g + (f + x) ∈ C

section Semigroup

variable {M : Type*} [AddCommSemigroup M]

theorem mem_add {p q : Ultrafilter M} {C : Set M} : C ∈ p + q ↔ {x | {y | x + y ∈ C} ∈ q} ∈ p :=
  Iff.rfl

omit [AddCommSemigroup M] in
/-- Sets indexed by a type cover it finitely often if each ultrafilter contains one of them. -/
theorem exists_finite_cover [Nonempty M] {S : M → Set M} (h : ∀ v : Ultrafilter M, ∃ t, S t ∈ v) :
    ∃ G : Finset M, ∀ f, ∃ t ∈ G, f ∈ S t := by
  by_contra! hcon
  let 𝓕 : Filter M := ⨅ G : Finset M, 𝓟 {f | ∀ t ∈ G, f ∉ S t}
  have h1 : 𝓕.NeBot := by
    refine iInf_neBot_of_directed (fun G H => ⟨G ∪ H, ?_, ?_⟩) fun G => ?_
    · exact principal_mono.2 fun x hx t ht => hx t (mem_union_left _ ht)
    · exact principal_mono.2 fun x hx t ht => hx t (mem_union_right _ ht)
    · exact principal_neBot_iff.2 (hcon G)
  obtain ⟨t, ht⟩ := h (Ultrafilter.of 𝓕)
  have h2 : {f | ∀ t' ∈ ({t} : Finset M), f ∉ S t'} ∈ Ultrafilter.of 𝓕 :=
    Ultrafilter.of_le 𝓕 (mem_iInf_of_mem {t} (mem_principal_self _))
  obtain ⟨x, hx, hx'⟩ := (Ultrafilter.of 𝓕).nonempty_of_mem (inter_mem ht h2)
  exact hx' t (mem_singleton_self t) hx

/-- Members of minimal idempotents are piecewise syndetic. -/
theorem piecewiseSyndetic_of_minimal {p : Ultrafilter M} (hp : IsMinimalIdempotent p) {C : Set M}
    (hC : C ∈ p) : IsPiecewiseSyndetic C := by
  have : Nonempty M := ⟨(p.nonempty_of_mem hC).some⟩
  obtain ⟨G, hG⟩ := exists_finite_cover (S := fun t => {x | {y | t + (x + y) ∈ C} ∈ p}) fun v => by
    obtain ⟨u, hu⟩ := hp.2 v
    rw [← hu] at hC
    exact u.nonempty_of_mem hC
  refine ⟨G, fun F => ?_⟩
  choose t ht hS using hG
  obtain ⟨x, hx⟩ := p.nonempty_of_mem ((biInter_finset_mem F).2 fun f _ => hS f)
  exact ⟨x, fun f hf => ⟨t f, ht f, Set.mem_iInter₂.1 hx f hf⟩⟩

/-- A piecewise syndetic set has a translate that belongs to a minimal idempotent. -/
theorem IsPiecewiseSyndetic.exists_minimal {C : Set M} (h : IsPiecewiseSyndetic C) :
    ∃ (n : M) (p : Ultrafilter M), IsMinimalIdempotent p ∧ {y | n + y ∈ C} ∈ p := by
  obtain ⟨G, hG⟩ := h
  have : Nonempty M := ⟨(hG ∅).choose⟩
  let 𝓕 : Filter M := ⨅ F : Finset M, 𝓟 {x | ∀ f ∈ F, ∃ g ∈ G, g + (f + x) ∈ C}
  have h1 : 𝓕.NeBot := by
    refine iInf_neBot_of_directed (fun F H => ⟨F ∪ H, ?_, ?_⟩) fun F => ?_
    · exact principal_mono.2 fun x hx f hf => hx f (mem_union_left _ hf)
    · exact principal_mono.2 fun x hx f hf => hx f (mem_union_right _ hf)
    · exact principal_neBot_iff.2 (hG F)
  obtain ⟨p, hp, a, ha⟩ := exists_minimalIdempotent (Ultrafilter.of 𝓕)
  have h2 : ∀ᶠ y in (p : Filter M), ∃ g ∈ G, g + y ∈ C := by
    rw [← ha]
    refine mem_add.2 (mem_of_superset univ_mem fun f _ => ?_)
    refine mem_of_superset (Ultrafilter.of_le 𝓕 (mem_iInf_of_mem {f} (mem_principal_self _)))
      fun x hx => ?_
    exact hx f (mem_singleton_self f)
  obtain ⟨g, -, hg⟩ := (Ultrafilter.eventually_exists_mem_iff G.finite_toSet).1 h2
  exact ⟨g, p, hp, hg⟩

theorem IsPiecewiseSyndetic.of_shift {C : Set M} {n : M}
    (h : IsPiecewiseSyndetic {y | n + y ∈ C}) : IsPiecewiseSyndetic C := by
  obtain ⟨G, hG⟩ := h
  refine ⟨G.image (n + ·), fun F => (hG F).imp fun x hx f hf => ?_⟩
  obtain ⟨g, hg, h1⟩ := hx f hf
  exact ⟨n + g, mem_image_of_mem _ hg, by rw [add_assoc]; exact h1⟩

end Semigroup

variable {ι κ : Type} [Fintype κ]

/-- An image partition regular matrix has an image in each member of a minimal idempotent. -/
theorem nonempty_of_central [Finite ι] {A : Matrix ι κ ℚ} (hA : ImagePartitionRegular A)
    {p : Ultrafilter ℕ+} (hp : IsMinimalIdempotent p) {P : Set ℕ+} (hP : P ∈ p) :
    (solPNat A P).Nonempty := by
  have := Fintype.ofFinite ι
  let e := Fintype.equivFin ι
  let f := Fintype.equivFin κ
  let M : HLSConsecutiveTriples.FinMat := ⟨_, _, fun i j => A (e.symm i) (f.symm j)⟩
  have h1 : M.IPR := fun r χ => by
    obtain ⟨a, x, hx⟩ := hA r χ
    refine ⟨a, fun j => x (f.symm j), fun i => ?_⟩
    obtain ⟨c, hc, h2⟩ := hx (e.symm i)
    exact ⟨c, hc, h2.symm.trans (f.symm.sum_comp fun j => A (e.symm i) j * ((x j : ℕ) : ℚ)).symm⟩
  obtain ⟨x, hx⟩ := HLSConsecutiveTriples.ipr_central M h1 ⟨p, hp, hP⟩
  refine ⟨fun j => x (f j), fun i => ?_⟩
  obtain ⟨c, hc, h2⟩ := hx (e i)
  refine ⟨c, hc, Eq.trans ?_ h2.symm⟩
  rw [← f.sum_comp]
  simp [M, mulVec, dotProduct]

/-- Nonempty sets. -/
theorem regular_nonempty (M : Type*) [AddCommSemigroup M] :
    Regular fun B : Set M => B.Nonempty where
  empty := Set.not_nonempty_empty
  split := fun ⟨x, hx⟩ h => (h hx).imp (fun h => ⟨x, h⟩) fun h => ⟨x, h⟩
  shift := fun x _ ⟨y, hy⟩ => ⟨x + y, hy⟩

/-- An idempotent of the positive integer vectors that contains the preimages of all members of
`p`. -/
theorem exists_common_idempotent [Finite ι] {A : Matrix ι κ ℚ} {p : Ultrafilter ℕ+} (hp : p + p = p)
    (h : ∀ P ∈ p, (solPNat A P).Nonempty) :
    ∃ q : Ultrafilter (κ → ℕ+), q + q = q ∧ ∀ P ∈ p, solPNat A P ∈ q := by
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
  obtain ⟨q, hq, hq𝓕, -⟩ := (regular_nonempty (κ → ℕ+)).exists_idempotent 𝓕
    (by rintro V ⟨P, hP, h1⟩; exact (h P hP).mono h1) (by
      rintro V ⟨P, hP, h1⟩
      refine ⟨_, star_mem hp hP, fun x hx => ?_⟩
      choose c hc hcx using mem_solPNat_iff.1 hx
      refine ⟨_, iInter_mem.2 fun i => (hc i).2, fun y hy => h1 (mem_solPNat_iff.2 fun i => ?_)⟩
      obtain ⟨b, hb, hby⟩ := mem_solPNat_iff.1 hy i
      refine ⟨c i + b, Set.mem_iInter.1 hb i, ?_⟩
      rw [show toZ (x + y) = toZ x + toZ y from funext fun j => by simp [toZ], map_add,
        Pi.add_apply, hcx, hby]
      push_cast
      rfl)
  exact ⟨q, hq, fun P hP => hq𝓕 ⟨P, hP, subset_rfl⟩⟩

/-- For an image partition regular matrix a minimal idempotent `p` is the image along all rows of
some minimal idempotent `m`. -/
theorem exists_minimal_solPNat [Finite ι] {A : Matrix ι κ ℚ} (hA : ImagePartitionRegular A)
    {p : Ultrafilter ℕ+} (hp : IsMinimalIdempotent p) :
    ∃ m : Ultrafilter (κ → ℕ+), IsMinimalIdempotent m ∧ ∀ P ∈ p, solPNat A P ∈ m := by
  obtain ⟨w, hw, hwp⟩ := exists_common_idempotent hp.1 fun P hP => nonempty_of_central hA hp hP
  obtain ⟨m, hm, a, ha⟩ := exists_minimalIdempotent w
  have hmw : m + w = m := by rw [← ha, add_assoc, hw]
  have hidem : (w + m) + (w + m) = w + m := by
    rw [add_assoc, ← add_assoc m, hmw, hm.1]
  have hmin : IsMinimalIdempotent (w + m) := by
    refine ⟨hidem, fun v => ?_⟩
    obtain ⟨u, hu⟩ := hm.2 (v + w)
    exact ⟨w + u, by rw [add_assoc, ← add_assoc v, hu]⟩
  refine ⟨w + m, hmin, ?_⟩
  -- the outputs are integers on the multiples of a common denominator
  obtain ⟨d, hd, hA'⟩ := exists_clear A
  let T : Set (κ → ℕ+) := {y | ∀ j, d ∣ (y j : ℕ)}
  let φ : ι → (κ → ℕ+) → ℤ := fun i y => ⌊im A (toZ y) i⌋
  have hφ : ∀ y ∈ T, ∀ i, im A (toZ y) i = φ i y := fun y hy i => by
    obtain ⟨n, hn, -⟩ := hA' 1 (toZ y) (fun j => by
      rw [mul_one]; exact Int.natCast_dvd_natCast.2 (hy j)) i
    simp only [φ, hn, Int.floor_intCast]
  have hφadd : ∀ x ∈ T, ∀ y ∈ T, ∀ i, φ i (x + y) = φ i x + φ i y := fun x hx y hy i => by
    have h1 := hφ (x + y) (fun j => dvd_add (hx j) (hy j)) i
    rw [show toZ (x + y) = toZ x + toZ y from funext fun j => by simp [toZ], map_add,
      Pi.add_apply, hφ x hx, hφ y hy] at h1
    exact_mod_cast h1.symm
  have hwT : T ∈ w := multiples_mem_pi hw hd
  have hmT : T ∈ m := multiples_mem_pi hm.1 hd
  have hmap : ∀ u v : Ultrafilter (κ → ℕ+), T ∈ u → T ∈ v → ∀ i,
      (u + v).map (φ i) = u.map (φ i) + v.map (φ i) := fun u v hu hv i => by
    refine Ultrafilter.coe_inj.1 (Filter.ext fun P => ?_)
    change (∀ᶠ x in (u : Filter _), ∀ᶠ y in (v : Filter _), φ i (x + y) ∈ P) ↔
      ∀ᶠ x in (u : Filter _), ∀ᶠ y in (v : Filter _), φ i x + φ i y ∈ P
    refine eventually_congr (mem_of_superset hu fun x hx => ?_)
    refine eventually_congr (mem_of_superset hv fun y hy => ?_)
    simp only [Set.mem_ofPred_eq, hφadd x hx y hy i]
  let e : Ultrafilter ℤ := p.map HLSConsecutiveTriples.castHom
  have he : HLSConsecutiveTriples.IsGood e := HLSConsecutiveTriples.isGood_map hp
  have hwe : ∀ i, w.map (φ i) = e := fun i => by
    refine Ultrafilter.coe_le_coe.1 fun P hP => ?_
    have h1 := hwp _ (show HLSConsecutiveTriples.castHom ⁻¹' P ∈ p from hP)
    change φ i ⁻¹' P ∈ w
    refine mem_of_superset (inter_mem h1 hwT) fun y hy => ?_
    obtain ⟨c, hc, h2⟩ := mem_solPNat_iff.1 hy.1 i
    rw [hφ y hy.2] at h2
    have h3 : φ i y = HLSConsecutiveTriples.castHom c := by
      have : φ i y = ((c : ℕ) : ℤ) := by exact_mod_cast h2
      exact this
    change φ i y ∈ P
    rw [h3]
    exact hc
  have hrow : ∀ i, (w + m).map (φ i) = e := fun i => by
    set r := (w + m).map (φ i) with hr
    have hwm : T ∈ w + m := mem_add.2 (mem_of_superset hwT fun x hx =>
      mem_of_superset hmT fun y hy j => dvd_add (hx j) (hy j))
    have h1 : r = e + m.map (φ i) := by rw [hr, hmap w m hwT hmT, hwe]
    have h2 : m.map (φ i) + e = m.map (φ i) := by rw [← hwe i, ← hmap m w hmT hwT, hmw]
    have h3 : r + r = r := by rw [hr, ← hmap _ _ hwm hwm, hidem]
    have h4 : r + e = r := by rw [h1, add_assoc, h2]
    have h5 : e + r = r := by rw [h1, ← add_assoc, he.idem]
    obtain ⟨u, hu⟩ := he.min r
    rw [h4] at hu
    calc r = e + r := h5.symm
      _ = u + r + r := by rw [hu]
      _ = e := by rw [add_assoc, h3, hu]
  intro P hP
  have h1 : ∀ i, {y | φ i y ∈ HLSConsecutiveTriples.castHom '' P} ∈ w + m := fun i => by
    have h2 : HLSConsecutiveTriples.castHom '' P ∈ (w + m).map (φ i) := by
      rw [hrow i]
      change HLSConsecutiveTriples.castHom ⁻¹' _ ∈ p
      exact mem_of_superset hP (Set.subset_preimage_image _ _)
    exact h2
  have hT : T ∈ w + m := multiples_mem_pi hidem hd
  refine mem_of_superset (inter_mem (iInter_mem.2 h1) hT) fun y hy => mem_solPNat_iff.2 fun i => ?_
  obtain ⟨c, hc, h2⟩ := Set.mem_iInter.1 hy.1 i
  refine ⟨c, hc, ?_⟩
  rw [hφ y hy.2 i, ← h2]
  rfl

/-- **The conditions (a), (e) and (h).** -/
theorem piecewiseSyndetic_tfae [Finite ι] (A : Matrix ι κ ℚ) : List.TFAE
    [∀ C : Set ℕ+, IsPiecewiseSyndetic C → IsPiecewiseSyndetic (solPNat A C),
     ∀ C : Set ℕ+, IsPiecewiseSyndetic C → (solPNat A C).Nonempty,
     Unital A] := by
  tfae_have 1 → 2 := fun h C hC => by
    obtain ⟨G, hG⟩ := h C hC
    obtain ⟨x, hx⟩ := hG {fun _ => 1}
    obtain ⟨g, -, h1⟩ := hx _ (mem_singleton_self _)
    exact ⟨_, h1⟩
  tfae_have 2 → 3 := fun h => by
    refine ⟨fun r χ => ?_, ?_⟩
    · obtain ⟨a, p, hp, ha⟩ := HLSConsecutiveTriples.exists_central_colour χ
      exact ⟨a, h _ (piecewiseSyndetic_of_minimal hp ha)⟩
    · refine Exists.imp (fun z hz => funext hz) (exists_unit_solution (A := A) fun d hd => h _ ?_)
      obtain ⟨p, hp, -⟩ := exists_minimalIdempotent (pure (1 : ℕ+))
      refine IsPiecewiseSyndetic.of_shift (n := 1) (piecewiseSyndetic_of_minimal hp ?_)
      filter_upwards [EssentialCrMatrixPreimages.multiples_mem hp.1 d hd] with y hy
      change (d : ℤ) ∣ toInt (1 + y) - 1
      rw [toInt_add]
      change (d : ℤ) ∣ 1 + toInt y - 1
      rwa [add_sub_cancel_left]
  tfae_have 3 → 1 := by
    rintro ⟨hA, z, hz⟩ C hC
    obtain ⟨n, p, hp, h1⟩ := hC.exists_minimal
    obtain ⟨m, hm, h2⟩ := exists_minimal_solPNat hA hp
    have h3 : IntShift IsPiecewiseSyndetic (solPNat A C) := ⟨_, m, hm.1,
      fun D hD => piecewiseSyndetic_of_minimal hm hD, shifted_solPNat hz hm.1 (h2 _ h1)⟩
    obtain ⟨a, q, -, h4, h5⟩ := intShift_iff_posShift.1 h3
    exact IsPiecewiseSyndetic.of_shift (h4 _ h5)
  tfae_finish

end HindmanStraussDensityJ
