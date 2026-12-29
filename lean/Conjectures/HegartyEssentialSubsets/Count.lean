import Conjectures.HegartyEssentialSubsets.Upper

/-!
# Counting the crowded essential sets

`proof.md`, section "How many sets can overlap?": the inequalities
`b! ≤ ∏ p(Y) ≤ binom(h + m, m)` (we prove the slightly stronger `binom(h - 1 + m, m)`)
and `m ≤ (k - 1/2) b`, and the combined finite upper bound `essential_family_bound`.
-/

namespace HegartyEssentialSubsets

open Multiset

/-- Multisets of at most `n` members of a finite set `U` of size `m`: there are at most
`binom(n + m, m)` of them, all lying in an explicit finset. -/
theorem exists_multiset_finset (U : Finset ℕ) (n : ℕ) :
    ∃ D : Finset (Multiset ℕ), D.card ≤ (n + U.card).choose U.card ∧
      ∀ s : Multiset ℕ, card s ≤ n → (∀ y ∈ s, y ∈ U) → s ∈ D := by
  classical
  let φ : Sym (Option U) n → Multiset ℕ :=
    fun t => (t : Multiset (Option U)).filterMap (fun o => o.map Subtype.val)
  refine ⟨Finset.univ.image φ, ?_, ?_⟩
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ, Sym.card_sym_eq_choose, Fintype.card_option, Fintype.card_coe]
    rw [show U.card + 1 + n - 1 = n + U.card by omega, Nat.choose_symm_add]
  · intro s hs hsU
    let s' : Multiset U := s.pmap (fun y hy => (⟨y, hy⟩ : U)) hsU
    have hs' : card s' = card s := by simp [s']
    let t : Sym (Option U) n :=
      ⟨s'.map some + replicate (n - card s) none, by simp [hs']; omega⟩
    refine Finset.mem_image.2 ⟨t, Finset.mem_univ _, ?_⟩
    show (s'.map some + replicate (n - card s) none).filterMap _ = s
    rw [Multiset.filterMap_add, Multiset.filterMap_map]
    have h1 : (replicate (n - card s) (none : Option U)).filterMap
        (fun o => o.map Subtype.val) = 0 := by
      rw [Multiset.eq_zero_iff_forall_notMem]
      intro a ha
      obtain ⟨b, hb, hba⟩ := (Multiset.mem_filterMap _ _).1 ha
      rw [Multiset.eq_of_mem_replicate hb] at hba
      simp at hba
    rw [h1, add_zero]
    have h2 : ((fun o : Option U => o.map Subtype.val) ∘ some) = some ∘ Subtype.val := by
      funext x; rfl
    rw [h2, ← Multiset.filterMap_map, Multiset.filterMap_some]
    simp [s', Multiset.map_pmap, Multiset.pmap_eq_map]

/-- **Multiset count.**  For a finite family of sets with witnesses at distinct primes and
union of size `m`, the product of the primes is at most `binom(h - 1 + m, m)`. -/
theorem prod_le_choose {ι : Type*} {A : Set ℕ} {h : ℕ} (hA : OrderAtMost A h)
    (I : Finset ι) (Y : ι → Finset ℕ) (p r : ι → ℕ)
    (hw : ∀ i ∈ I, PrimeWitness A (Y i) (p i) (r i)) (hinj : Set.InjOn p I) :
    ∏ i ∈ I, p i ≤ (h - 1 + (I.biUnion Y).card).choose (I.biUnion Y).card := by
  classical
  obtain ⟨a₀, ha₀A, ha₀U⟩ := (infinite_of_orderAtMost hA).exists_notMem_finset (I.biUnion Y)
  have ha₀Y : ∀ i ∈ I, a₀ ∉ Y i := fun i hi h => ha₀U (Finset.mem_biUnion.2 ⟨i, hi, h⟩)
  obtain ⟨D, hDc, hD⟩ := exists_multiset_finset (I.biUnion Y) (h - 1)
  let Φ : Multiset ℕ → (I → ℕ) := fun s i =>
    ((s.map (fun y : ℕ => (y : ZMod (p i)) - (a₀ : ZMod (p i)))).sum).val
  let T : Finset (I → ℕ) := Fintype.piFinset (fun i : I => Finset.range (p i))
  have hsurj : Set.SurjOn Φ D T := by
    intro x hx
    have hx' : ∀ i : I, x i < p i := fun i => by
      simpa [T] using Fintype.mem_piFinset.1 hx i
    let x' : ι → ℕ := fun i => if hi : i ∈ I then x ⟨i, hi⟩ else 0
    obtain ⟨s, hs, hsU, hsx⟩ := exists_rep_vector hA I Y p r hw hinj ha₀A ha₀Y x'
    refine ⟨s, hD s hs hsU, ?_⟩
    funext i
    simp only [Φ]
    rw [hsx i i.2]
    have hxi : x' i = x i := by simp [x']
    rw [hxi]
    exact ZMod.val_cast_of_lt (hx' i)
  have hcard := Finset.card_le_card_of_surjOn Φ hsurj
  have hT : T.card = ∏ i ∈ I, p i := by
    simp [T, Fintype.card_piFinset, Finset.card_range]
    exact Finset.prod_coe_sort I p
  omega

/-- A finset of positive integers of size `b` has product at least `b!`. -/
theorem factorial_le_prod_nat (T : Finset ℕ) (hT : ∀ x ∈ T, 1 ≤ x) :
    T.card.factorial ≤ ∏ x ∈ T, x := by
  classical
  induction T using Finset.induction_on_max with
  | empty => simp
  | insert a T hlt ih =>
    have haT : a ∉ T := fun h => lt_irrefl a (hlt a h)
    rw [Finset.card_insert_of_notMem haT, Finset.prod_insert haT, Nat.factorial_succ]
    have hsub : T ⊆ Finset.Ico 1 a := fun x hx =>
      Finset.mem_Ico.2 ⟨hT x (Finset.mem_insert_of_mem hx), hlt x hx⟩
    have hc : T.card ≤ a - 1 := by simpa using Finset.card_le_card hsub
    have ha : 1 ≤ a := hT a (Finset.mem_insert_self a T)
    exact Nat.mul_le_mul (by omega) (ih (fun x hx => hT x (Finset.mem_insert_of_mem hx)))

/-- `b! ≤ ∏ p i` for `b` indices with distinct positive values `p i`. -/
theorem factorial_le_prod {ι : Type*} (I : Finset ι) (p : ι → ℕ) (hinj : Set.InjOn p I)
    (hp : ∀ i ∈ I, 1 ≤ p i) : I.card.factorial ≤ ∏ i ∈ I, p i := by
  classical
  rw [← Finset.card_image_of_injOn hinj]
  calc (I.image p).card.factorial ≤ ∏ x ∈ I.image p, x :=
        factorial_le_prod_nat _ (fun x hx => by
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
          exact hp i hi)
    _ = ∏ i ∈ I, p i := Finset.prod_image hinj

/-- **Overlap count.**  If every member of a finite family of sets of size at most `k`
meets another member, then the union has size `m` with `2 m + b ≤ 2 k b`, where `b` is the
number of members. -/
theorem overlap_bound {α : Type*} [DecidableEq α] (C : Finset (Finset α)) (k : ℕ)
    (hk : ∀ Y ∈ C, Y.card ≤ k) (hmeet : ∀ Y ∈ C, ∃ Y' ∈ C, Y' ≠ Y ∧ ¬ Disjoint Y Y') :
    2 * (C.biUnion id).card + C.card ≤ 2 * k * C.card := by
  classical
  set U := C.biUnion id
  let deg : α → ℕ := fun x => (C.filter (fun Y => x ∈ Y)).card
  -- choose a shared element in every member
  have hshare : ∀ Y ∈ C, ∃ x ∈ Y, 2 ≤ deg x := by
    intro Y hY
    obtain ⟨Y', hY', hne, hnd⟩ := hmeet Y hY
    obtain ⟨x, hxY, hxY'⟩ := Finset.not_disjoint_iff.1 hnd
    refine ⟨x, hxY, ?_⟩
    have : ({Y, Y'} : Finset (Finset α)) ⊆ C.filter (fun Z => x ∈ Z) := by
      intro Z hZ
      rcases Finset.mem_insert.1 hZ with rfl | hZ
      · exact Finset.mem_filter.2 ⟨hY, hxY⟩
      · rw [Finset.mem_singleton.1 hZ]; exact Finset.mem_filter.2 ⟨hY', hxY'⟩
    have h2 := Finset.card_le_card this
    rw [Finset.card_pair (Ne.symm hne)] at h2
    exact h2
  rcases C.eq_empty_or_nonempty with hC | ⟨Y₀, hY₀⟩
  · simp [hC, U]
  obtain ⟨x₀, -, -⟩ := hshare Y₀ hY₀
  have : Nonempty α := ⟨x₀⟩
  choose! c hcY hcdeg using hshare
  have hcU : ∀ Y ∈ C, c Y ∈ U := fun Y hY =>
    Finset.mem_biUnion.2 ⟨Y, hY, hcY Y hY⟩
  have hfib := Finset.card_eq_sum_card_fiberwise hcU
  -- incidences
  have hinc : ∑ x ∈ U, deg x = ∑ Y ∈ C, Y.card := by
    simp only [deg, Finset.card_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro Y hY
    rw [← Finset.card_filter]
    congr 1
    ext x
    simp only [Finset.mem_filter, U, Finset.mem_biUnion, id]
    exact ⟨fun h => h.2, fun h => ⟨⟨Y, hY, h⟩, h⟩⟩
  have hpt : ∀ x ∈ U, (C.filter (fun Y => c Y = x)).card + 2 ≤ 2 * deg x := by
    intro x hx
    have hdeg1 : 1 ≤ deg x := by
      obtain ⟨Y, hY, hxY⟩ := Finset.mem_biUnion.1 hx
      exact Finset.card_pos.2 ⟨Y, Finset.mem_filter.2 ⟨hY, hxY⟩⟩
    have hle : (C.filter (fun Y => c Y = x)).card ≤ deg x := by
      apply Finset.card_le_card
      intro Y hY
      obtain ⟨hYC, rfl⟩ := Finset.mem_filter.1 hY
      exact Finset.mem_filter.2 ⟨hYC, hcY Y hYC⟩
    rcases Nat.eq_zero_or_pos (C.filter (fun Y => c Y = x)).card with h0 | hpos
    · omega
    · obtain ⟨Y, hY⟩ := Finset.card_pos.1 hpos
      obtain ⟨hYC, rfl⟩ := Finset.mem_filter.1 hY
      have := hcdeg Y hYC
      omega
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, ← hfib, Finset.sum_const, smul_eq_mul, ← Finset.mul_sum,
    hinc] at hsum
  have hkC : ∑ Y ∈ C, Y.card ≤ C.card * k := by
    simpa using Finset.sum_le_card_nsmul C Finset.card k hk
  nlinarith

/-- **Finite core of the upper estimate** (`proof.md`).  Let `h A` be cofinite and let `F`
be any finite family of essential sets of `A`, each of size at most `k`.  Then `F` splits,
apart from at most `k` sets, into a crowded part `C` and a disjoint part `R` such that
`C` (with union of size `m`) satisfies `2 m + |C| ≤ 2 k |C|` and `|C|! ≤ binom(h - 1 + m, m)`,
while `R` is pairwise disjoint with distinct primes `q Y > k` and
`∑_{Y ∈ R} D_k(q Y) ≤ h - 1`. -/
theorem essential_family_bound {A : Set ℕ} {h k : ℕ} (hA : OrderAtMost A h)
    (F : Finset (Finset ℕ)) (hF : ∀ Y ∈ F, IsEssential A Y ∧ Y.card ≤ k) :
    ∃ (C R : Finset (Finset ℕ)) (q : Finset ℕ → ℕ),
      F.card ≤ C.card + R.card + k ∧ C ⊆ F ∧ R ⊆ F ∧
      2 * (C.biUnion id).card + C.card ≤ 2 * k * C.card ∧
      C.card.factorial ≤ (h - 1 + (C.biUnion id).card).choose (C.biUnion id).card ∧
      (↑R : Set (Finset ℕ)).PairwiseDisjoint id ∧
      (∀ Y ∈ R, (q Y).Prime ∧ k < q Y) ∧ Set.InjOn q R ∧
      ∑ Y ∈ R, minDiam k (q Y) ≤ h - 1 := by
  classical
  have hex : ∀ Y ∈ F, ∃ pr : ℕ × ℕ, PrimeWitness A Y pr.1 pr.2 := fun Y hY => by
    obtain ⟨p, r, hpr⟩ := exists_primeWitness hA (hF Y hY).1
    exact ⟨(p, r), hpr⟩
  choose! pr hpr using hex
  set q : Finset ℕ → ℕ := fun Y => (pr Y).1
  set r : Finset ℕ → ℕ := fun Y => (pr Y).2
  have hinf := infinite_of_orderAtMost hA
  have hinjF : Set.InjOn q F := by
    intro Y hY Y' hY' hq
    exact eq_of_primeWitness hinf (hF Y hY).1.1 (hF Y' hY').1.1 (hpr Y hY)
      (by simpa [q, hq] using hpr Y' hY')
  let crowded : Finset ℕ → Prop := fun Y => ∃ Y' ∈ F, Y' ≠ Y ∧ ¬ Disjoint Y Y'
  set C := F.filter crowded with hCdef
  set R := (F.filter (fun Y => ¬ crowded Y)).filter (fun Y => k < q Y) with hRdef
  let Sm := (F.filter (fun Y => ¬ crowded Y)).filter (fun Y => ¬ k < q Y)
  have hCF : C ⊆ F := Finset.filter_subset _ _
  have hRF : R ⊆ F := fun Y hY => (Finset.mem_filter.1 (Finset.mem_filter.1 hY).1).1
  refine ⟨C, R, q, ?_, hCF, hRF, ?_, ?_, ?_, ?_, hinjF.mono (by exact_mod_cast hRF), ?_⟩
  · -- the sets with small primes
    have hSm : Sm.card ≤ k := by
      have hsub : Sm.image q ⊆ Finset.Icc 2 k := by
        intro x hx
        obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.1 hx
        obtain ⟨hY1, hY2⟩ := Finset.mem_filter.1 hY
        have hp := (hpr Y (Finset.mem_filter.1 hY1).1).1
        exact Finset.mem_Icc.2 ⟨hp.two_le, by simp only [q] at hY2 ⊢; omega⟩
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_image_of_injOn (hinjF.mono (fun Y hY =>
        (Finset.mem_filter.1 (Finset.mem_filter.1 hY).1).1)), Nat.card_Icc] at h1
      exact h1.trans (by omega)
    have h1 : C.card + (F.filter (fun Y => ¬ crowded Y)).card = F.card :=
      Finset.card_filter_add_card_filter_not _
    have h2 : R.card + Sm.card = (F.filter (fun Y => ¬ crowded Y)).card :=
      Finset.card_filter_add_card_filter_not _
    omega
  · apply overlap_bound C k (fun Y hY => (hF Y (hCF hY)).2)
    intro Y hY
    obtain ⟨hYF, Y', hY'F, hne, hnd⟩ := Finset.mem_filter.1 hY
    refine ⟨Y', Finset.mem_filter.2 ⟨hY'F, Y, hYF, hne.symm, fun h => hnd h.symm⟩, hne, hnd⟩
  · have h1 := prod_le_choose hA C id q r (fun Y hY => hpr Y (hCF hY))
      (hinjF.mono (by exact_mod_cast hCF))
    have h2 := factorial_le_prod C q (hinjF.mono (by exact_mod_cast hCF))
      (fun Y hY => (hpr Y (hCF hY)).1.one_lt.le)
    exact h2.trans h1
  · intro Y hY Y' hY' hne
    have hnc : ¬ crowded Y := (Finset.mem_filter.1 (Finset.mem_filter.1 hY).1).2
    by_contra hnd
    exact hnc ⟨Y', hRF hY', hne.symm, hnd⟩
  · intro Y hY
    exact ⟨(hpr Y (hRF hY)).1, (Finset.mem_filter.1 hY).2⟩
  · apply disjoint_cost hA R id q r (fun Y hY => hpr Y (hRF hY))
      (fun Y hY => (hF Y (hRF hY)).1.1) (hinjF.mono (by exact_mod_cast hRF))
    · intro Y hY Y' hY' hne
      have hnc : ¬ crowded Y := (Finset.mem_filter.1 (Finset.mem_filter.1 hY).1).2
      by_contra hnd
      exact hnc ⟨Y', hRF hY', hne.symm, hnd⟩
    · intro Y hY
      exact ⟨(hF Y (hRF hY)).2, (Finset.mem_filter.1 hY).2⟩

end HegartyEssentialSubsets
