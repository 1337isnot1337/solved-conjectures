import Conjectures.LargeCoarseStructures.Orbits

/-!
# Large coarse structures on the natural numbers

A coarse structure on `ω` is finitary if the sizes of `E(x)` and `E⁻¹(x)` are bounded for each
entourage `E`, and large if for every infinite set `A` some entourage `E` satisfies `E[A] = ω`. T.
Banakh asks in *Small uncountable cardinals in large-scale topology* (Problem 6.16) whether there
are infinitely or continuum many pairwise non-asymorphic large coarse structures on `ω`. There are
`2 ^ 𝔠` of them, all finitary, and this is the largest possible number. All large finitary
structures have the same close pairs of sets. So the theorem also answers Problem 2.11 of T.
Banakh and I. Protasov, *Set-Theoretical Problems in Asymptology*.

* `LargeCoarseStructures.Coarse`: definitions, close sets, generated structures.
* `LargeCoarseStructures.Germs`: the monoid of germs of increasing functions.
* `LargeCoarseStructures.Scale`: the distributivity number for dense ideals of germs.
* `LargeCoarseStructures.Step`: one step of the recursion.
* `LargeCoarseStructures.Tower`: the recursion and the resulting monoid.
* `LargeCoarseStructures.Family`: the almost disjoint family and the first level.
* `LargeCoarseStructures.Orbits`: orbits of ultrafilters.
-/

open Set
open scoped SetRel Cardinal

namespace LargeCoarseStructures

open CoarseStructure

/-- A monoid with the properties that Sections 7 and 8 use, and the almost disjoint family of its
first level. -/
theorem exists_family_monoid : ∃ (𝒜 : Set (Set ℕ)) (M : Submonoid Germ), IsMad 𝒜 ∧
    (∀ l, block l ∈ 𝒜) ∧ IsTree M ∧ firstLevel 𝒜 ⊆ M ∧
    (∀ e ∈ M, e ≠ 1 → ∃ g ∈ firstLevel 𝒜, ∃ m ∈ M, e = g * m) ∧ ∀ x, ∃ e ∈ M, x ∣ e := by
  obtain ⟨𝒜, h𝒜, hb⟩ := exists_isMad
  obtain ⟨M, hM⟩ := exists_monoid (firstLevel_anti h𝒜) (firstLevel_pred h𝒜)
  exact ⟨𝒜, M, h𝒜, hb, hM⟩

/-- Proposition 6.1 in terms of sets: if every germ divides a member of `M`, then every infinite set
almost contains the range of a member of `M` different from `1`. -/
theorem exists_range_almost_subset {M : Submonoid Germ} (hM : ∀ x, ∃ e ∈ M, x ∣ e) {X : Set ℕ}
    (hX : X.Infinite) : ∃ (e : ℕ → ℕ) (he : StrictMono e), mk e he ∈ M ∧ mk e he ≠ 1 ∧
      (range e \ X).Finite := by
  have hX' : (Set.ofPred fun x => x ∈ X).Infinite := hX
  have hx := Nat.nth_strictMono hX'
  have hd : StrictMono fun n : ℕ => 2 * n := fun a b h => by dsimp only; omega
  obtain ⟨e, heM, u, hu⟩ := hM (mk _ (hx.comp hd))
  obtain ⟨e, he, rfl⟩ := exists_rep e
  obtain ⟨u, hu', rfl⟩ := exists_rep u
  obtain ⟨N, hN⟩ := mk_eq.1 hu
  refine ⟨e, he, heM, fun h => ?_, ((finite_Iio N).image e).subset ?_⟩
  · obtain ⟨N', hN'⟩ := mk_eq.1 (h.trans mk_id.symm)
    have h1 := hN (max 1 (max N N')) (by omega)
    rw [hN' _ (by omega)] at h1
    have h2 := hu'.id_le (max 1 (max N N'))
    have h3 := hx.id_le (2 * u (max 1 (max N N')))
    change max 1 (max N N') = Nat.nth _ (2 * u (max 1 (max N N'))) at h1
    simp only [id] at h2 h3
    omega
  · rintro _ ⟨⟨n, rfl⟩, hn⟩
    refine ⟨n, mem_Iio.2 (not_le.1 fun h => hn ?_), rfl⟩
    rw [hN n h]
    exact Nat.nth_mem_of_infinite hX' _

/-- Proposition 8.4 and (7.1): there is a family of large finitary coarse structures `𝓔 I` on `ℕ`,
indexed by all sets `I` of functions `ℕ → Bool`, and there are involutions `f ξ` of `ℕ` such that
the graph of `f ξ` is contained in a member of `𝓔 I` if and only if `ξ ∈ I`. -/
theorem exists_independent_involutions : ∃ (𝓔 : Set (ℕ → Bool) → CoarseStructure ℕ)
    (f : (ℕ → Bool) → ℕ → ℕ), (∀ I, (𝓔 I).IsFinitary ∧ (𝓔 I).IsLarge) ∧
      (∀ ξ x, f ξ (f ξ x) = x) ∧
      ∀ I ξ, (∃ E ∈ (𝓔 I).entourages, graph (f ξ) ⊆ E) ↔ ξ ∈ I := by
  obtain ⟨𝒜, M, h𝒜, hb, htree, hfirst, hM, hdvd⟩ := exists_family_monoid
  refine ⟨fun I => generated (generators M (branchSet '' I)), fun ξ => swap (branchSet ξ),
    fun I => ⟨generated_isFinitary (generators_partialInj ?_), generated_isLarge hdvd _⟩,
    fun ξ => swap_swap (branchSet_even ξ), fun I η => ⟨?_, fun h => ?_⟩⟩
  · rintro _ ⟨ξ, -, rfl⟩
    exact branchSet_even ξ
  · rintro ⟨E, hE, hsub⟩
    by_contra hη
    obtain ⟨p, hp, hηp⟩ := exists_generic h𝒜 (branchSet_even η) fun T h1 h2 =>
      branchSet_diff_infinite h𝒜 hb η h2 h1
    refine graph_swap_not_subset h𝒜 htree hfirst hM hp (branchSet_even η) hηp ?_ E hE hsub
    rintro _ ⟨ξ, hξ, rfl⟩
    refine ⟨branchSet_even ξ, fun hξp => ?_⟩
    obtain ⟨N, hN⟩ := branchSet_inter (ξ := ξ) (η := η) fun h => hη (h ▸ hξ)
    have h1 := Filter.mem_of_superset (Filter.inter_mem hξp hηp) hN
    obtain ⟨A, ⟨n, -, rfl⟩, h2⟩ := (Ultrafilter.finite_sUnion_mem_iff
      ((finite_Iic N).image _)).1 h1
    exact hp.notMem _ (hb _) h2
  · exact ⟨_, mem_generated (Or.inr ⟨_, ⟨η, h, rfl⟩, rfl⟩), subset_union_right⟩

/-- **Theorem 1.** There is a set of `2 ^ 𝔠` pairwise non-asymorphic large finitary coarse
structures on `ℕ`. -/
theorem exists_nonasymorphic : ∃ 𝓢 : Set (CoarseStructure ℕ), #𝓢 = 2 ^ 𝔠 ∧
    (∀ 𝓔 ∈ 𝓢, 𝓔.IsFinitary ∧ 𝓔.IsLarge) ∧ 𝓢.Pairwise fun 𝓔 𝓕 => ¬ 𝓔.Asymorphic 𝓕 := by
  obtain ⟨𝓔, f, h𝓔, -, hf⟩ := exists_independent_involutions
  have hinj : Function.Injective 𝓔 := fun I J h => by
    ext ξ
    rw [← hf I ξ, ← hf J ξ, h]
  let s : Setoid (CoarseStructure ℕ) :=
    ⟨Asymorphic, Asymorphic.refl, Asymorphic.symm, Asymorphic.trans⟩
  let q : Set (ℕ → Bool) → Quotient s := fun I => Quotient.mk s (𝓔 I)
  choose r hr using fun c : range q => c.2
  have hrep : ∀ I, (𝓔 (r ⟨q I, I, rfl⟩)).Asymorphic (𝓔 I) := fun I =>
    Quotient.exact (hr ⟨q I, I, rfl⟩)
  choose σ hσ using hrep
  -- a structure is determined by the representative of its class and the bijection
  have h1 : #(Set (ℕ → Bool)) ≤ #(range q) * #(Equiv.Perm ℕ) := by
    refine (Cardinal.mk_le_of_injective (f := fun I => ((⟨q I, I, rfl⟩ : range q), σ I)) ?_).trans
      (by rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id])
    intro I J h
    simp only [Prod.mk.injEq] at h
    refine hinj (CoarseStructure.ext (Set.ext fun E => ?_))
    have h2 : E = Prod.map (σ I) (σ I) ''
        (Prod.map ((σ I)⁻¹ : Equiv.Perm ℕ) ((σ I)⁻¹ : Equiv.Perm ℕ) '' E) := by
      rw [image_image_perm, mul_inv_cancel, image_one_perm]
    rw [h2, ← hσ I, h.1, h.2, ← hσ J]
  have h2 : #(Set (ℕ → Bool)) = 2 ^ 𝔠 := by simp
  have h3 : #(Equiv.Perm ℕ) = 𝔠 := by
    rw [Cardinal.mk_perm_eq_two_power, Cardinal.mk_nat, Cardinal.two_power_aleph0]
  have h4 : 2 ^ 𝔠 ≤ #(range q) := by
    by_contra! h
    rw [h2, h3] at h1
    exact (h1.trans_lt (Cardinal.mul_lt_of_lt (Cardinal.aleph0_le_continuum.trans
      (Cardinal.cantor _).le) h (Cardinal.cantor _))).false
  have hr' : Function.Injective fun c => 𝓔 (r c) := fun c d h => by
    have h5 : q (r c) = q (r d) := congrArg (Quotient.mk s) h
    rw [hr, hr] at h5
    exact Subtype.ext h5
  refine ⟨range fun c => 𝓔 (r c), le_antisymm ((Cardinal.mk_set_le _).trans mk_coarseStructure_le)
    ?_, ?_, ?_⟩
  · rwa [Cardinal.mk_range_eq _ hr']
  · rintro _ ⟨c, rfl⟩
    exact h𝓔 _
  · rintro _ ⟨c, rfl⟩ _ ⟨d, rfl⟩ hne h
    refine hne ?_
    have h5 : q (r c) = q (r d) := Quotient.sound (s := s) h
    rw [hr, hr] at h5
    rw [Subtype.ext h5]

/-- The number in Theorem 1 is the largest possible one. -/
theorem mk_nonasymorphic_le (𝓢 : Set (CoarseStructure ℕ)) : #𝓢 ≤ 2 ^ 𝔠 :=
  (Cardinal.mk_set_le _).trans mk_coarseStructure_le

/-- The answer to Problem 6.16 is yes: there are continuum many, hence infinitely many, pairwise
non-asymorphic large coarse structures on `ℕ`. -/
theorem problem_6_16 : ∃ 𝓢 : Set (CoarseStructure ℕ), 𝓢.Infinite ∧ #𝓢 = 𝔠 ∧
    (∀ 𝓔 ∈ 𝓢, 𝓔.IsLarge) ∧ 𝓢.Pairwise fun 𝓔 𝓕 => ¬ 𝓔.Asymorphic 𝓕 := by
  obtain ⟨𝓢, h1, h2, h3⟩ := exists_nonasymorphic
  obtain ⟨𝓣, h4, h5⟩ := Cardinal.le_mk_iff_exists_subset.1 (h1 ▸ (Cardinal.cantor 𝔠).le)
  refine ⟨𝓣, ?_, h5, fun 𝓔 h => (h2 𝓔 (h4 h)).2, h3.mono h4⟩
  rw [← infinite_coe_iff, Cardinal.infinite_iff, h5]
  exact Cardinal.aleph0_le_continuum

/-- The answer to Problem 2.11 is no: two finitary coarse structures on `ℕ` with the same close
pairs need not be equal. -/
theorem problem_2_11 : ¬ ∀ 𝓔 𝓕 : CoarseStructure ℕ, 𝓔.IsFinitary → 𝓕.IsFinitary →
    𝓔.DeltaEquiv 𝓕 → 𝓔 = 𝓕 := by
  intro h
  obtain ⟨𝓢, h1, h2, -⟩ := exists_nonasymorphic
  have h1 : 𝓢.Nontrivial := by
    rw [← nontrivial_coe_sort, ← Cardinal.one_lt_iff_nontrivial, h1]
    exact Cardinal.one_lt_aleph0.trans_le
      (Cardinal.aleph0_le_continuum.trans (Cardinal.cantor 𝔠).le)
  obtain ⟨𝓔, h𝓔, 𝓕, h𝓕, hne⟩ := h1
  exact hne (h 𝓔 𝓕 (h2 _ h𝓔).1 (h2 _ h𝓕).1
    (deltaEquiv_of_isLarge (h2 _ h𝓔).1 (h2 _ h𝓔).2 (h2 _ h𝓕).1 (h2 _ h𝓕).2))

/-- The final remark: there is a large finitary coarse structure on `ℕ` for which no entourage
contains the graph of the involution that exchanges `2 * n` and `2 * n + 1` for all `n`. It has the
same close pairs as the structure of all finitary entourages and is different from it. -/
theorem exists_large_not_allFinitary : ∃ 𝓔 : CoarseStructure ℕ, 𝓔.IsFinitary ∧ 𝓔.IsLarge ∧
    (∀ E ∈ 𝓔.entourages, ¬ ∀ n, (2 * n, 2 * n + 1) ∈ E ∧ (2 * n + 1, 2 * n) ∈ E) ∧
    𝓔.DeltaEquiv (allFinitary ℕ) ∧ 𝓔 ≠ allFinitary ℕ := by
  obtain ⟨𝒜, M, h𝒜, hb, htree, hfirst, hM, hdvd⟩ := exists_family_monoid
  obtain ⟨p, hp, hev⟩ := exists_generic h𝒜 Subset.rfl fun T h1 h2 =>
    (branchSet_diff_infinite h𝒜 hb (fun _ => true) h2 h1).mono
      (sdiff_subset_sdiff_left (branchSet_even _))
  have hf : (generated (generators M ∅)).IsFinitary :=
    generated_isFinitary (generators_partialInj fun _ h => h.elim)
  have hl : (generated (generators M ∅)).IsLarge := generated_isLarge hdvd _
  have hnot := graph_swap_not_subset (𝒮 := ∅) h𝒜 htree hfirst hM hp Subset.rfl hev
    fun _ h => h.elim
  refine ⟨generated (generators M ∅), hf, hl, fun E hE h => hnot E hE ?_,
    deltaEquiv_of_isLarge hf hl (fun E hE => hE.2) fun A hA => ?_, fun h => ?_⟩
  · rintro ⟨x, y⟩ hxy
    obtain rfl : y = swap evens x := hxy
    rcases Nat.mod_two_eq_zero_or_one x with hx | hx
    · rw [show swap evens x = x + 1 from swap_of_mem hx, show x = 2 * (x / 2) by omega]
      exact (h (x / 2)).1
    · have h1 : swap evens (2 * (x / 2) + 1) = 2 * (x / 2) :=
        swap_succ_of_mem Subset.rfl (Nat.mul_mod_right 2 _)
      have h2 : 2 * (x / 2) + 1 = x := by omega
      rw [h2] at h1
      change (x, swap evens x) ∈ E
      rw [h1]
      have h3 := (h (x / 2)).2
      rwa [h2] at h3
  · obtain ⟨E, hE, h⟩ := hl A hA
    exact ⟨E, subset_allFinitary hf hE, h⟩
  · have hr : PartialInj (graph (swap evens)) :=
      graph_partialInj (Function.LeftInverse.injective (swap_swap Subset.rfl))
    have h1 := subset_allFinitary (generated_isFinitary (F := {graph (swap evens)})
      (by rintro _ rfl; exact hr)) (mem_generated (mem_singleton _))
    exact hnot _ (h ▸ h1) subset_union_right

/-- The structure of all finitary entourages on `ℕ` is large. -/
theorem allFinitary_isLarge : (allFinitary ℕ).IsLarge := by
  obtain ⟨𝓢, h1, h2, -⟩ := exists_nonasymorphic
  have hne : 𝓢.Nonempty := by
    rw [← nonempty_coe_sort, ← Cardinal.mk_ne_zero_iff, h1]
    exact ((zero_le (a := 𝔠)).trans_lt (Cardinal.cantor 𝔠)).ne'
  obtain ⟨𝓔, h𝓔⟩ := hne
  intro A hA
  obtain ⟨E, hE, h⟩ := (h2 𝓔 h𝓔).2 A hA
  exact ⟨E, subset_allFinitary (h2 𝓔 h𝓔).1 hE, h⟩

/-- The structure generated by the empty set is finitary and not large. So largeness is a real
condition. -/
theorem generated_empty_not_isLarge :
    (generated (∅ : Set (SetRel ℕ ℕ))).IsFinitary ∧
      ¬ (generated (∅ : Set (SetRel ℕ ℕ))).IsLarge := by
  refine ⟨generated_isFinitary fun _ h => h.elim, fun hl => ?_⟩
  have hw : ∀ r : SetRel ℕ ℕ, Words ∅ r → {q ∈ r | q.1 ≠ q.2}.Finite := by
    intro r hr
    induction hr with
    | id => exact finite_empty.subset fun q hq => hq.2 hq.1
    | single a b => exact (finite_singleton (a, b)).subset fun q hq => hq.1
    | base r h => exact h.elim
    | inv r _ ih =>
      exact (ih.image Prod.swap).subset fun q hq => ⟨q.swap, ⟨hq.1, fun h => hq.2 h.symm⟩, rfl⟩
    | comp r s _ _ ih ih' =>
      have h3 : ({q ∈ r ○ s | q.1 ≠ q.2} : Set (ℕ × ℕ)) ⊆
          (fun q : ℕ × ℕ => q) '' {q ∈ s | q.1 ≠ q.2} ∪ {q ∈ r | q.1 ≠ q.2} ∪
            (Prod.fst '' {q ∈ r | q.1 ≠ q.2}) ×ˢ (Prod.snd '' {q ∈ s | q.1 ≠ q.2}) := by
        rintro ⟨x, y⟩ ⟨⟨z, h1, h2⟩, hxy⟩
        by_cases hx : x = z
        · subst hx
          exact Or.inl (Or.inl ⟨_, ⟨h2, hxy⟩, rfl⟩)
        by_cases hy : z = y
        · subst hy
          exact Or.inl (Or.inr ⟨h1, hxy⟩)
        · exact Or.inr ⟨⟨_, ⟨h1, hx⟩, rfl⟩, ⟨_, ⟨h2, hy⟩, rfl⟩⟩
      exact (((ih'.image _).union ih).union ((ih.image _).prod (ih'.image _))).subset h3
  have hA : {n : ℕ | n % 2 = 0}.Infinite :=
    (infinite_range_of_injective (f := fun n : ℕ => 2 * n) fun a b h => by
      dsimp only at h; omega).mono (by rintro _ ⟨n, rfl⟩; exact Nat.mul_mod_right 2 n)
  have hB : {n : ℕ | n % 2 = 1}.Infinite :=
    (infinite_range_of_injective (f := fun n : ℕ => 2 * n + 1) fun a b h => by
      dsimp only at h; omega).mono (by
        rintro _ ⟨n, rfl⟩; change (2 * n + 1) % 2 = 1; omega)
  obtain ⟨E, ⟨-, Φ, h1, h2, h3⟩, h⟩ := hl _ hA
  have hfin : (Prod.snd '' ⋃ r ∈ Φ, {q ∈ r | q.1 ≠ q.2}).Finite :=
    (h1.biUnion fun r hr => hw r (h2 r hr)).image _
  refine hB (hfin.subset fun y hy => ?_)
  obtain ⟨x, hx, hxy⟩ : y ∈ E.image {n : ℕ | n % 2 = 0} := h ▸ mem_univ y
  obtain ⟨r, hr, hr'⟩ := h3 hxy
  have hy' : y % 2 = 1 := hy
  have hx' : x % 2 = 0 := hx
  exact ⟨(x, y), mem_biUnion hr ⟨hr', fun h => by dsimp only at h; omega⟩, rfl⟩

end LargeCoarseStructures
