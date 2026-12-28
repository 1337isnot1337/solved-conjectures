import Conjectures.LargeCoarseStructures.Germs
import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal

/-!
# Dense ideals of germs and the distributivity number

A dense ideal is a set of germs that is closed under right multiplication and contains a multiple
of each germ. The least number of dense ideals whose intersection is not dense plays the role of the
distributivity number `𝔥`. We fix a well-ordered set `W` of this size and a decreasing family of
dense ideals `O w` (`w ∈ W`) with empty intersection.
-/

open Set Cardinal

namespace LargeCoarseStructures

/-- A set of germs that is closed under right multiplication and contains a multiple of each
germ. -/
structure DenseIdeal (D : Set Germ) : Prop where
  mul_mem : ∀ a ∈ D, ∀ u, a * u ∈ D
  dense : ∀ t, ∃ u, t * u ∈ D

lemma DenseIdeal.iInter_nat {D : ℕ → Set Germ} (h : ∀ n, DenseIdeal (D n)) :
    DenseIdeal (⋂ n, D n) := by
  refine ⟨fun a ha u => mem_iInter.2 fun n => (h n).mul_mem a (mem_iInter.1 ha n) u, fun t => ?_⟩
  choose f hf using fun n t => (h n).dense t
  let T : ℕ → Germ := fun n => Nat.rec t (fun n s => s * f n s) n
  have hT : ∀ n, T (n + 1) = T n * f n (T n) := fun n => rfl
  obtain ⟨w, hw⟩ := exists_fusion T fun n => ⟨_, hT n⟩
  obtain ⟨u, hu⟩ := hw 0
  refine ⟨u, mem_iInter.2 fun n => ?_⟩
  rw [show t * u = w from hu.symm]
  obtain ⟨v, rfl⟩ := hw (n + 1)
  exact (h n).mul_mem _ (by rw [hT]; exact hf n (T n)) v

/-- The properties of `W` and `O` that the recursion uses. Fewer than `#W` dense ideals have a
dense intersection, `W` is uncountable, has at most `𝔠` elements and more elements than each of
its initial segments, countable subsets of `W` are bounded, and `O` is a decreasing family of
dense ideals with empty intersection. -/
structure IsScale (W : Type) [LinearOrder W] [WellFoundedLT W] (O : W → Set Germ) : Prop where
  inter : ∀ (ι : Type), #ι < #W → ∀ D : ι → Set Germ, (∀ i, DenseIdeal (D i)) →
    DenseIdeal (⋂ i, D i)
  le_continuum : #W ≤ 𝔠
  aleph0_lt : ℵ₀ < #W
  mk_Iio_lt : ∀ w : W, #(Iio w) < #W
  bounded : ∀ A : Set W, A.Countable → ∃ w, ∀ a ∈ A, a < w
  dense : ∀ w, DenseIdeal (O w)
  anti : Antitone O
  empty : ∀ x, ∃ w, x ∉ O w

lemma denseIdeal_not_dvd (t : Germ) : DenseIdeal {x | ¬ x ∣ t} := by
  refine ⟨fun a ha u h => ha ((Dvd.intro u rfl).trans h), fun x => ?_⟩
  by_cases h : x ∣ t
  · obtain ⟨v, rfl⟩ := h
    obtain ⟨u, hu⟩ := exists_not_dvd v
    refine ⟨u, fun ⟨w, hw⟩ => hu ⟨w, germ_cancel (a := x) ?_⟩⟩
    rw [hw, mul_assoc]
  · exact ⟨1, by simpa using h⟩

lemma exists_isScale_of_not_dense {W : Type} [LinearOrder W] [WellFoundedLT W]
    (hinter : ∀ (ι : Type), #ι < #W → ∀ D : ι → Set Germ, (∀ i, DenseIdeal (D i)) →
      DenseIdeal (⋂ i, D i))
    (hc : #W ≤ 𝔠) (hIio : ∀ w : W, #(Iio w) < #W) {D : W → Set Germ}
    (hD : ∀ w, DenseIdeal (D w)) (hnot : ¬ DenseIdeal (⋂ w, D w)) : ∃ O, IsScale W O := by
  have hℵ : ℵ₀ < #W := by
    by_contra! h
    have : Countable W := mk_le_aleph0_iff.1 h
    refine hnot ?_
    rcases isEmpty_or_nonempty W with hW | hW
    · rw [iInter_of_empty]
      exact ⟨fun _ _ _ => trivial, fun _ => ⟨1, trivial⟩⟩
    · obtain ⟨f, hf⟩ := exists_surjective_nat W
      rw [← hf.iInter_comp]
      exact DenseIdeal.iInter_nat fun n => hD _
  -- the initial intersections are dense
  have hD' : ∀ w, DenseIdeal (⋂ v : Iic w, D v.1) := by
    intro w
    refine hinter _ ?_ (fun v : Iic w => D v.1) fun v => hD v.1
    rw [← Iio_insert]
    exact (mk_insert_le).trans_lt (add_lt_of_lt hℵ.le (hIio w) (one_lt_aleph0.trans hℵ))
  have hbdd : ∀ A : Set W, A.Countable → ∃ w, ∀ a ∈ A, a < w := by
    intro A hA
    by_contra! h
    refine hnot ?_
    have h1 := hinter A ((mk_le_aleph0_iff.2 hA.to_subtype).trans_lt hℵ) _ fun a : A => hD' a.1
    convert h1 using 1
    ext x
    simp only [mem_iInter, Subtype.forall, mem_Iic]
    refine ⟨fun h _ _ v _ => h v, fun h' w => ?_⟩
    obtain ⟨a, ha, hwa⟩ := h w
    exact h' a ha w hwa
  obtain ⟨t, ht⟩ : ∃ t, ∀ u, t * u ∉ ⋂ w, D w := by
    by_contra! h
    exact hnot ⟨fun a ha u => mem_iInter.2 fun w => (hD w).mul_mem a (mem_iInter.1 ha w) u, h⟩
  refine ⟨fun w => {x | t * x ∈ ⋂ v : Iic w, D v.1}, hinter, hc, hℵ, hIio, hbdd,
    fun w => ?_, ?_, ?_⟩
  · refine ⟨fun a ha u => ?_, fun s => ?_⟩
    · change t * (a * u) ∈ ⋂ v : Iic w, D v.1
      rw [← mul_assoc]
      exact (hD' w).mul_mem _ ha u
    · obtain ⟨u, hu⟩ := (hD' w).dense (t * s)
      exact ⟨u, by change t * (s * u) ∈ ⋂ v : Iic w, D v.1; rwa [← mul_assoc]⟩
  · exact fun v w hvw x hx => mem_iInter.2 fun z => mem_iInter.1 hx ⟨z, z.2.trans hvw⟩
  · intro x
    by_contra! h
    exact ht x (mem_iInter.2 fun w => mem_iInter.1 (h w) ⟨w, le_rfl⟩)

theorem exists_isScale : ∃ (W : Type) (_ : LinearOrder W) (_ : WellFoundedLT W)
    (O : W → Set Germ), IsScale W O := by
  let bad : Set Cardinal.{0} := {c | ∃ ι : Type, #ι = c ∧ ∃ D : ι → Set Germ,
    (∀ i, DenseIdeal (D i)) ∧ ¬ DenseIdeal (⋂ i, D i)}
  have hbad : #Germ ∈ bad := by
    refine ⟨Germ, rfl, fun t => {x | ¬ x ∣ t}, denseIdeal_not_dvd, fun h => ?_⟩
    obtain ⟨u, hu⟩ := h.dense 1
    exact mem_iInter.1 hu (1 * u) dvd_rfl
  obtain ⟨ι, hι, D, hD, hnot⟩ := csInf_mem ⟨_, hbad⟩
  have hW : #(sInf bad).ord.ToType = sInf bad := by simp
  obtain ⟨e⟩ := Cardinal.eq.1 (hW.trans hι.symm)
  refine ⟨(sInf bad).ord.ToType, inferInstance, inferInstance,
    exists_isScale_of_not_dense (D := D ∘ e) ?_ ?_ ?_ (fun w => hD _) ?_⟩
  · intro ι h D hD
    by_contra hnot
    rw [hW] at h
    exact notMem_of_lt_csInf' h ⟨ι, rfl, D, hD, hnot⟩
  · rw [hW]
    exact (csInf_le' hbad).trans mk_germ_le
  · exact fun w => mk_Iio_lt w (by simp)
  · rwa [show ⋂ w, (D ∘ e) w = ⋂ i, D i from e.surjective.iInter_comp D]

end LargeCoarseStructures
