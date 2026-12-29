import Conjectures.IndependentPairsMinimal.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Subadditive
import Mathlib.Topology.Separation.Regular

/-!
# Entropy of covers and uniformly positive entropy

The definitions of Kerr and Li, *Independence in topological and C\*-dynamics*
(arXiv:math/0603585, Section 3), and of Zhang and Zhou, *Uniformly positive entropy and mixing in
minimal systems* (arXiv:2611.24665, Section 2), for a self-map `T` of a topological space:

* `coverCount T V n`: the least number of members of `V ∨ T⁻¹ V ∨ … ∨ T⁻ⁿ⁺¹ V` that cover the space,
* `coverEntropy T V`: the topological entropy of the cover `V`,
* `HasUPE T r`: uniformly positive entropy of order `r`, defined with covers by `r` sets,
* `IsEntropyTuple T x`: entropy tuples.

`hasUPE_iff_isEntropyTuple` shows that UPE of order `r` means that all tuples of `r` points that
are not all equal are entropy tuples. `coverEntropy_pos_of_independent` is the elementary direction
of the theorem of Kerr and Li that relates independence to entropy.
-/

namespace UpeHigherMixing

open Filter Topology IndependentPairsMinimal

section Count

variable {X ι κ : Type*}

/-- The names in `S` describe a subfamily of the `n`-fold join of the family `V` that covers the
space: every `x` has a name `c ∈ S` with `T^i x ∈ V (c i)` for all `i < n`. -/
def IsNameCover (T : X → X) (V : ι → Set X) (n : ℕ) (S : Finset (Fin n → ι)) : Prop :=
  ∀ x, ∃ c ∈ S, ∀ i : Fin n, T^[i] x ∈ V (c i)

/-- The least cardinality of a subcover of the join `V ∨ T⁻¹ V ∨ … ∨ T⁻ⁿ⁺¹ V`. -/
noncomputable def coverCount (T : X → X) (V : ι → Set X) (n : ℕ) : ℕ :=
  sInf {m | ∃ S : Finset (Fin n → ι), IsNameCover T V n S ∧ S.card = m}

/-- The topological entropy of the cover `V` with respect to `T`. The upper limit is a limit for
finite covers, by `tendsto_coverEntropy`. -/
noncomputable def coverEntropy (T : X → X) (V : ι → Set X) : ℝ :=
  limsup (fun n : ℕ => Real.log (coverCount T V n) / n) atTop

variable {T : X → X} {V : ι → Set X}

lemma coverCount_le {n : ℕ} {S : Finset (Fin n → ι)} (hS : IsNameCover T V n S) :
    coverCount T V n ≤ S.card := Nat.sInf_le ⟨S, hS, rfl⟩

lemma exists_isNameCover [Finite ι] (hV : ∀ x, ∃ i, x ∈ V i) (T : X → X) (n : ℕ) :
    ∃ S : Finset (Fin n → ι), IsNameCover T V n S ∧ S.card = coverCount T V n := by
  classical
  have := Fintype.ofFinite ι
  refine Nat.sInf_mem (s := {m | ∃ S : Finset (Fin n → ι), IsNameCover T V n S ∧ S.card = m})
    ⟨_, Finset.univ, fun x => ?_, rfl⟩
  choose c hc using fun i : Fin n => hV (T^[i] x)
  exact ⟨c, Finset.mem_univ _, hc⟩

/-- Refining a cover does not decrease the number of names. -/
lemma coverCount_mono [Finite ι] {W : κ → Set X} (hV : ∀ x, ∃ i, x ∈ V i) (f : ι → κ)
    (hf : ∀ i, V i ⊆ W (f i)) (n : ℕ) : coverCount T W n ≤ coverCount T V n := by
  classical
  obtain ⟨S, hS, hc⟩ := exists_isNameCover hV T n
  rw [← hc]
  refine (coverCount_le (S := S.image fun c i => f (c i)) fun x => ?_).trans Finset.card_image_le
  obtain ⟨c, hcS, hx⟩ := hS x
  exact ⟨_, Finset.mem_image_of_mem _ hcS, fun i => hf _ (hx i)⟩

lemma coverCount_add_le [Finite ι] (hV : ∀ x, ∃ i, x ∈ V i) (m n : ℕ) :
    coverCount T V (m + n) ≤ coverCount T V m * coverCount T V n := by
  classical
  obtain ⟨S, hS, hc⟩ := exists_isNameCover hV T m
  obtain ⟨S', hS', hc'⟩ := exists_isNameCover hV T n
  rw [← hc, ← hc', ← Finset.card_product]
  refine (coverCount_le (S := (S ×ˢ S').image fun c => Fin.append c.1 c.2) fun x => ?_).trans
    Finset.card_image_le
  obtain ⟨c, hcS, hx⟩ := hS x
  obtain ⟨c', hcS', hx'⟩ := hS' (T^[m] x)
  refine ⟨_, Finset.mem_image_of_mem _ (Finset.mk_mem_product hcS hcS'), fun i => ?_⟩
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simpa using hx i
  · simpa [Nat.add_comm m, Function.iterate_add_apply] using hx' i

lemma subadditive_log_coverCount [Finite ι] (hV : ∀ x, ∃ i, x ∈ V i) (T : X → X) :
    Subadditive fun n => Real.log (coverCount T V n) := by
  intro m n
  have h := coverCount_add_le (T := T) hV m n
  rcases Nat.eq_zero_or_pos (coverCount T V (m + n)) with h0 | h0
  · simp only [h0, Nat.cast_zero, Real.log_zero]
    exact add_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)
  · have hp := h0.trans_le h
    have h1 : (coverCount T V m : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.pos_of_mul_pos_right hp).ne'
    have h2 : (coverCount T V n : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.pos_of_mul_pos_left hp).ne'
    simp only
    rw [← Real.log_mul h1 h2]
    exact Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast h)

/-- The entropy of a finite cover is a limit. -/
theorem tendsto_coverEntropy [Finite ι] (hV : ∀ x, ∃ i, x ∈ V i) (T : X → X) :
    Tendsto (fun n : ℕ => Real.log (coverCount T V n) / n) atTop (𝓝 (coverEntropy T V)) := by
  have h := (subadditive_log_coverCount hV T).tendsto_lim ⟨0, by
    rintro _ ⟨n, rfl⟩
    exact div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)⟩
  rwa [coverEntropy, h.limsup_eq]

/-- Refining a cover does not decrease its entropy. -/
lemma coverEntropy_mono [Finite ι] [Finite κ] {W : κ → Set X} (hV : ∀ x, ∃ i, x ∈ V i)
    (f : ι → κ) (hf : ∀ i, V i ⊆ W (f i)) : coverEntropy T W ≤ coverEntropy T V := by
  have hW : ∀ x, ∃ i, x ∈ W i := fun x => (hV x).elim fun i hi => ⟨f i, hf i hi⟩
  refine le_of_tendsto_of_tendsto' (tendsto_coverEntropy hW T) (tendsto_coverEntropy hV T)
    fun n => ?_
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rcases Nat.eq_zero_or_pos (coverCount T W n) with h0 | h0
  · simp only [h0, Nat.cast_zero, Real.log_zero]
    exact Real.log_natCast_nonneg _
  · exact Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast coverCount_mono hV f hf n)

end Count

section Independence

variable {X ι : Type*} [AddAction ℤ X]

lemma iterate_one_vadd (n : ℕ) (x : X) : (fun y : X => (1 : ℤ) +ᵥ y)^[n] x = (n : ℤ) +ᵥ x := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, vadd_vadd]; push_cast; rw [add_comm]

/-- An independence set with `m` elements in `[0, n)` for `r` sets `U i` forces `r ^ m` to be at
most `(r - 1) ^ m` times the number of names for the complements. -/
lemma card_pow_le_coverCount_mul [Fintype ι] {U : ι → Set X} (hU : ∀ x, ∃ i, x ∉ U i) {n : ℕ}
    {J : Finset ℤ} (hJ : J.Nonempty) (hJn : J ⊆ Finset.Ico 0 (n : ℤ))
    (hind : IsIndependenceSet U (J : Set ℤ)) :
    Fintype.card ι ^ J.card ≤
      coverCount (fun x : X => (1 : ℤ) +ᵥ x) (fun i => (U i)ᶜ) n *
        (Fintype.card ι - 1) ^ J.card := by
  classical
  obtain ⟨S, hS, hc⟩ := exists_isNameCover (V := fun i => (U i)ᶜ) hU
    (fun x : X => (1 : ℤ) +ᵥ x) n
  have hlt : ∀ j : J, (j : ℤ).toNat < n := fun j => by
    have := Finset.mem_Ico.1 (hJn j.2); omega
  have hsub : (Finset.univ : Finset (J → ι)) ⊆ S.biUnion fun c =>
      Fintype.piFinset fun j : J => Finset.univ.erase (c ⟨_, hlt j⟩) := by
    intro φ _
    obtain ⟨x, hx⟩ := hind J hJ subset_rfl φ
    obtain ⟨c, hcS, hcx⟩ := hS x
    refine Finset.mem_biUnion.2 ⟨c, hcS, Fintype.mem_piFinset.2 fun j => ?_⟩
    refine Finset.mem_erase.2 ⟨fun h => ?_, Finset.mem_univ _⟩
    have h1 := hcx ⟨_, hlt j⟩
    rw [iterate_one_vadd] at h1
    have h2 : (((j : ℤ).toNat : ℕ) : ℤ) = j := by
      have := Finset.mem_Ico.1 (hJn j.2); omega
    simp only [h2] at h1
    exact h1 (h ▸ hx j)
  have h := (Finset.card_le_card hsub).trans (Finset.card_biUnion_le_card_mul _ _
    ((Fintype.card ι - 1) ^ J.card) fun c _ => by simp)
  simpa [hc] using h

/-- **Independence gives entropy.** If at least two sets `U i` without a common point have positive
independence density, then the cover by their complements has positive entropy. -/
theorem coverEntropy_pos_of_independent [Finite ι] [Nontrivial ι] {U : ι → Set X}
    (hU : ∀ x, ∃ i, x ∉ U i) (h : HasPositiveIndependenceDensity ℤ U) :
    0 < coverEntropy (fun x : X => (1 : ℤ) +ᵥ x) (fun i => (U i)ᶜ) := by
  have := Fintype.ofFinite ι
  obtain ⟨q, hq, hF⟩ := h
  set r := Fintype.card ι with hr
  have hr1 : 1 < r := Fintype.one_lt_card
  have hr1' : (1 : ℝ) < r := by exact_mod_cast hr1
  have hcast : ((r - 1 : ℕ) : ℝ) = r - 1 := by push_cast [Nat.cast_sub hr1.le]; ring
  set δ := Real.log r - Real.log ((r - 1 : ℕ) : ℝ) with hδ
  have hδ0 : 0 < δ := sub_pos.2
    (Real.log_lt_log (by rw [hcast]; linarith) (by rw [hcast]; linarith))
  refine (mul_pos hq hδ0).trans_le (ge_of_tendsto (tendsto_coverEntropy (V := fun i => (U i)ᶜ) hU _)
    ((eventually_ge_atTop 1).mono fun n hn => ?_))
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨J, hJn, hJ, hc⟩ := hF (Finset.Ico 0 (n : ℤ)) (Finset.nonempty_Ico.2 (by omega))
  rw [Int.card_Ico, sub_zero, Int.toNat_natCast] at hc
  have hJ0 : 0 < J.card := by
    have : (0 : ℝ) < J.card := (mul_pos hq hn0).trans_le hc
    exact_mod_cast this
  have h1 := card_pow_le_coverCount_mul hU (Finset.card_pos.1 hJ0) hJn hJ
  rw [← hr] at h1
  set N := coverCount (fun x : X => (1 : ℤ) +ᵥ x) (fun i => (U i)ᶜ) n
  have hN : 0 < N := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    rw [h0, zero_mul] at h1
    exact absurd h1 (not_le.2 (pow_pos (by omega) _))
  have h2 : (r : ℝ) ^ J.card ≤ N * ((r - 1 : ℕ) : ℝ) ^ J.card := by exact_mod_cast h1
  have h3 := Real.log_le_log (by positivity) h2
  have h4 : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by rw [hcast]; linarith
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h3
  rw [le_div_iff₀ hn0]
  nlinarith

end Independence

section UPE

variable {X : Type*} [TopologicalSpace X]

/-- Uniformly positive entropy of order `r`: every cover of the space by `r` open sets, none of
which is dense, has positive entropy. -/
def HasUPE (T : X → X) (r : ℕ) : Prop :=
  ∀ V : Fin r → Set X, (∀ i, IsOpen (V i)) → (∀ i, ¬ Dense (V i)) → (∀ x, ∃ i, x ∈ V i) →
    0 < coverEntropy T V

/-- `x` is an entropy tuple: its entries are not all equal, and for all closed pairwise disjoint
neighbourhoods `U p` of the distinct points `p` in the list `x`, the cover by the complements of
the sets `U p` has positive entropy. -/
def IsEntropyTuple {ι : Type*} (T : X → X) (x : ι → X) : Prop :=
  (∃ i j, x i ≠ x j) ∧ ∀ U : Set.range x → Set X, (∀ p, IsClosed (U p) ∧ U p ∈ 𝓝 (p : X)) →
    Pairwise (Function.onFun Disjoint U) → 0 < coverEntropy T fun p => (U p)ᶜ

/-- A cover by non-dense sets has a tuple of points, not all equal, such that the complement of each
set is a neighbourhood of the corresponding point. -/
lemma exists_compl_mem_nhds {r : ℕ} (hr : 0 < r) {V : Fin r → Set X} (hVd : ∀ i, ¬ Dense (V i))
    (hV : ∀ x, ∃ i, x ∈ V i) : ∃ x : Fin r → X, (∀ i, (V i)ᶜ ∈ 𝓝 (x i)) ∧ ∃ i j, x i ≠ x j := by
  have hex : ∀ i, ∃ x, (V i)ᶜ ∈ 𝓝 x := fun i => by
    obtain ⟨x, hx⟩ := not_forall.1 (hVd i)
    rw [mem_closure_iff_nhds] at hx
    push Not at hx
    obtain ⟨t, ht, hte⟩ := hx
    exact ⟨x, mem_of_superset ht fun y hy hy' =>
      Set.eq_empty_iff_forall_notMem.1 hte y ⟨hy, hy'⟩⟩
  choose x hx using hex
  refine ⟨x, hx, ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨i, hi⟩ := hV (x ⟨0, hr⟩)
  rw [hcon ⟨0, hr⟩ i] at hi
  exact mem_of_mem_nhds (hx i) hi

/-- For `r ≥ 1`, UPE of order `r` means that every tuple of `r` points that are not all equal is an
entropy tuple. -/
theorem hasUPE_iff_isEntropyTuple [T2Space X] [CompactSpace X] (T : X → X) {r : ℕ} (hr : 0 < r) :
    HasUPE T r ↔ ∀ x : Fin r → X, (∃ i j, x i ≠ x j) → IsEntropyTuple T x := by
  constructor
  · rintro h x ⟨i, j, hij⟩
    refine ⟨⟨i, j, hij⟩, fun U hU hd => ?_⟩
    have hcov : ∀ y, ∃ a, y ∈ (U ⟨x a, a, rfl⟩)ᶜ := fun y => by
      by_contra hcon
      push Not at hcon
      have h1 := hcon i
      have h2 := hcon j
      rw [Set.mem_compl_iff, not_not] at h1 h2
      exact Set.disjoint_left.1 (hd (i := ⟨x i, i, rfl⟩) (j := ⟨x j, j, rfl⟩)
        (fun h => hij (congrArg Subtype.val h))) h1 h2
    refine (h (fun a => (U ⟨x a, a, rfl⟩)ᶜ) (fun a => (hU _).1.isOpen_compl) (fun a hdense => ?_)
      hcov).trans_le ?_
    · obtain ⟨y, hy, hy'⟩ := mem_closure_iff_nhds.1 (hdense (x a)) _ (hU ⟨x a, a, rfl⟩).2
      exact hy' hy
    · choose g hg using fun p : Set.range x => p.2
      refine coverEntropy_mono (fun y => ?_) g fun p => ?_
      · obtain ⟨a, ha⟩ := hcov y
        exact ⟨_, ha⟩
      · have : (⟨x (g p), g p, rfl⟩ : Set.range x) = p := Subtype.ext (hg p)
        rw [this]
  · intro h V hVo hVd hV
    obtain ⟨x, hx, hne⟩ := exists_compl_mem_nhds hr hVd hV
    obtain ⟨O, hO, hOd⟩ := (Set.finite_range x).t2_separation
    have hC : ∀ p : Set.range x, ∃ C, C ∈ 𝓝 (p : X) ∧ IsClosed C ∧
        C ⊆ O p ∩ ⋂ i, ⋂ _ : x i = p, (V i)ᶜ := fun p => by
      refine exists_mem_nhds_isClosed_subset (inter_mem ((hO p).2.mem_nhds (hO p).1)
        (iInter_mem.2 fun i => iInter_mem.2 fun h => ?_))
      rw [← h]
      exact hx i
    choose C hC1 hC2 hC3 using hC
    refine ((h x hne).2 C (fun p => ⟨hC2 p, hC1 p⟩) fun p p' hp => ?_).trans_le
      (coverEntropy_mono hV (fun i => ⟨x i, i, rfl⟩) fun i y hy hyC => ?_)
    · exact (hOd p.2 p'.2 fun h => hp (Subtype.ext h)).mono
        (fun y hy => (hC3 p hy).1) fun y hy => (hC3 p' hy).1
    · exact Set.mem_iInter₂.1 (hC3 _ hyC).2 i rfl hy

/-- If every tuple of `r ≥ 2` points that are not all equal is an IE-tuple, then the system has UPE
of order `r`. This is the direction of the theorem of Kerr and Li that the example needs. -/
theorem hasUPE_of_isIETuple [AddAction ℤ X] {r : ℕ} (hr : 2 ≤ r)
    (h : ∀ x : Fin r → X, (∃ i j, x i ≠ x j) → IsIETuple ℤ x) :
    HasUPE (fun x : X => (1 : ℤ) +ᵥ x) r := by
  intro V _ hVd hV
  obtain ⟨x, hx, hne⟩ := exists_compl_mem_nhds (by omega) hVd hV
  have : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.2 hr
  have h1 := coverEntropy_pos_of_independent (U := fun i => (V i)ᶜ)
    (fun y => (hV y).imp fun i hi hi' => hi' hi) (h x hne _ hx)
  simpa only [compl_compl] using h1

end UPE

end UpeHigherMixing
