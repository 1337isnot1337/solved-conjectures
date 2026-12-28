import Conjectures.JSetsPrescribedDifferences.Ultra
import Mathlib.Combinatorics.HalesJewett
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Ring

/-!
# Partition regularity of J-sets and CR sets, and the pattern lemma

Partition regularity is proved from the Hales–Jewett theorem. It gives idempotent ultrafilters all
of whose members are J-sets, or CR sets, from a suitable decreasing sequence of sets. The last part
is the lemma of Section 2 of `PROOF.md`.
-/

open Finset Filter

namespace JSetsPrescribedDifferences

section HalesJewett

open Combinatorics

/-- One colour class of a set passes the test of a family of sequences if the set passes that of the
sequences given by all words of a suitable length `n`. The new index set is bounded by `n` times
the bound for the old one. -/
theorem exists_word_length (ι : Type) [Finite ι] : ∃ n, 0 < n ∧ ∀ (A B C : Set ℕ), A ⊆ B ∪ C →
    ∀ (f : ι → ℕ → ℕ) (H : Finset ℕ),
      Passes A (fun (w : Fin n → ι) t => ∑ j : Fin n, f (w j) (n * t + j)) H →
      ∃ H', (Passes B f H' ∨ Passes C f H') ∧ ∀ R, H ⊆ range R → H' ⊆ range (n * R) := by
  classical
  obtain ⟨η, _, hη⟩ := Line.exists_mono_in_high_dimension ι Bool
  let n := Fintype.card η
  let e : η ≃ Fin n := Fintype.equivFin η
  have hn : 0 < n := by
    obtain ⟨l, -⟩ := hη fun _ => true
    obtain ⟨i, -⟩ := l.proper
    exact Fintype.card_pos_iff.2 ⟨i⟩
  refine ⟨n, hn, fun A B C hA f H hH => ?_⟩
  obtain ⟨hne, a, ha, hmem⟩ := hH
  obtain ⟨l, c, hc⟩ := hη fun w =>
    decide (a + ∑ t ∈ H, ∑ j : Fin n, f (w (e.symm j)) (n * t + j) ∈ B)
  let J : Finset (Fin n) := univ.filter fun j => l.idxFun (e.symm j) = none
  let K : ℕ → Fin n → ℕ := fun t j => (l.idxFun (e.symm j)).elim 0 fun y => f y (n * t + j)
  let H' : Finset ℕ := (H ×ˢ J).image fun q => n * q.1 + q.2
  have hinj : Set.InjOn (fun q : ℕ × Fin n => n * q.1 + (q.2 : ℕ)) (H ×ˢ J : Finset _) := by
    rintro ⟨t, j⟩ - ⟨t', j'⟩ - h
    have h : n * t + j = n * t' + j' := h
    have h1 : t = t' := by
      have := congrArg (· / n) h
      simpa [Nat.mul_add_div hn, Nat.div_eq_of_lt j.2, Nat.div_eq_of_lt j'.2] using this
    subst h1
    have : (j : ℕ) = j' := by omega
    rw [Fin.ext this]
  let a' := a + ∑ t ∈ H, ∑ j ∈ univ.filter (fun j => ¬ l.idxFun (e.symm j) = none), K t j
  have key : ∀ x, a + ∑ t ∈ H, ∑ j : Fin n, f (l x (e.symm j)) (n * t + j) =
      a' + ∑ t ∈ H', f x t := by
    intro x
    rw [sum_image hinj, sum_product, add_assoc, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun t _ => ?_
    rw [← sum_filter_add_sum_filter_not univ (fun j => l.idxFun (e.symm j) = none), add_comm]
    congr 1
    · refine sum_congr rfl fun j hj => ?_
      obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (mem_filter.1 hj).2
      simp [K, hy]
    · refine sum_congr rfl fun j hj => ?_
      simp [(mem_filter.1 hj).2]
  have hne' : H'.Nonempty := by
    obtain ⟨i, hi⟩ := l.proper
    exact (hne.product ⟨e i, by simp [J, hi]⟩).image _
  have ha' : 0 < a' := Nat.add_pos_left ha _
  refine ⟨H', ?_, fun R hR => ?_⟩
  · cases c with
    | true =>
      exact Or.inl ⟨hne', a', ha', fun x => by rw [← key]; exact of_decide_eq_true (hc x)⟩
    | false =>
      refine Or.inr ⟨hne', a', ha', fun x => ?_⟩
      rw [← key]
      exact (hA (hmem fun j => l x (e.symm j))).resolve_left (of_decide_eq_false (hc x))
  · intro s hs
    obtain ⟨⟨t, j⟩, hq, rfl⟩ := mem_image.1 hs
    have h1 := mem_range.1 (hR (mem_product.1 hq).1)
    have h2 := j.2
    have h3 : n * (t + 1) ≤ n * R := Nat.mul_le_mul_left n h1
    simp only [mem_range]
    rw [Nat.mul_add] at h3
    omega

end HalesJewett

theorem Passes.comp {A : Set ℕ} {ι κ : Type*} {f : ι → ℕ → ℕ} {H : Finset ℕ} (h : Passes A f H)
    (g : κ → ι) : Passes A (fun i => f (g i)) H :=
  ⟨h.1, h.2.imp fun _ ha => ⟨ha.1, fun i => ha.2 (g i)⟩⟩

theorem IsJSet.exists_passes {A : Set ℕ} (h : IsJSet A) {ι : Type*} [Finite ι] (f : ι → ℕ → ℕ)
    (hf : ∀ i t, 0 < f i t) : ∃ H, Passes A f H := by
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  obtain ⟨H, hH⟩ := h k (fun i => f (e.symm i)) fun i => hf _
  exact ⟨H, by simpa using hH.comp e⟩

theorem IsCR.exists_bound {A : Set ℕ} (h : IsCR A) (ι : Type*) [Finite ι] :
    ∃ R, ∀ f : ι → ℕ → ℕ, (∀ i t, 0 < f i t) → ∃ H ⊆ range R, Passes A f H := by
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  obtain ⟨R, hR⟩ := h k
  refine ⟨R, fun f hf => ?_⟩
  obtain ⟨H, hHR, hH⟩ := hR (fun i => f (e.symm i)) fun i => hf _
  exact ⟨H, hHR, by simpa using hH.comp e⟩

theorem IsCR.isJSet {A : Set ℕ} (h : IsCR A) : IsJSet A := fun k f hf =>
  let ⟨_, hR⟩ := h k
  let ⟨H, _, hH⟩ := hR f hf
  ⟨H, hH⟩

/-- J-sets are partition regular. -/
theorem IsJSet.split {A B C : Set ℕ} (hA : IsJSet A) (h : A ⊆ B ∪ C) : IsJSet B ∨ IsJSet C := by
  by_contra hBC
  simp only [IsJSet, not_or, not_forall] at hBC
  obtain ⟨⟨k, f, hf, h1⟩, l, g, hg, h2⟩ := hBC
  obtain ⟨n, hn, hw⟩ := exists_word_length (Fin k ⊕ Fin l)
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨H, hH⟩ := hA.exists_passes
    (fun (w : Fin n → Fin k ⊕ Fin l) t => ∑ j : Fin n, Sum.elim f g (w j) (n * t + j))
    fun w t => sum_pos (fun j _ => by cases w j; exacts [hf _ _, hg _ _]) univ_nonempty
  obtain ⟨H', h3 | h3, -⟩ := hw A B C h (Sum.elim f g) H hH
  · exact h1 ⟨H', h3.comp Sum.inl⟩
  · exact h2 ⟨H', h3.comp Sum.inr⟩

/-- Combinatorially rich sets are partition regular. -/
theorem IsCR.split {A B C : Set ℕ} (hA : IsCR A) (h : A ⊆ B ∪ C) : IsCR B ∨ IsCR C := by
  by_contra hBC
  simp only [IsCR, CRBound, not_or, not_forall, not_exists] at hBC
  obtain ⟨⟨k, h1⟩, l, h2⟩ := hBC
  obtain ⟨n, hn, hw⟩ := exists_word_length (Fin k ⊕ Fin l)
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨R, hR⟩ := hA.exists_bound (Fin n → Fin k ⊕ Fin l)
  obtain ⟨f, hf, h1⟩ := h1 (n * R)
  obtain ⟨g, hg, h2⟩ := h2 (n * R)
  obtain ⟨H, hHR, hH⟩ := hR
    (fun (w : Fin n → Fin k ⊕ Fin l) t => ∑ j : Fin n, Sum.elim f g (w j) (n * t + j))
    fun w t => sum_pos (fun j _ => by cases w j; exacts [hf _ _, hg _ _]) univ_nonempty
  obtain ⟨H', h3 | h3, h4⟩ := hw A B C h (Sum.elim f g) H hH
  · exact h1 H' ⟨h4 R hHR, h3.comp Sum.inl⟩
  · exact h2 H' ⟨h4 R hHR, h3.comp Sum.inr⟩

/-- The three properties of J-sets and CR sets used to find idempotent ultrafilters. -/
structure Regular (L : Set ℕ → Prop) : Prop where
  empty : ¬ L ∅
  split : ∀ {A B C : Set ℕ}, L A → A ⊆ B ∪ C → L B ∨ L C
  shift : ∀ (x : ℕ) (C : Set ℕ), L {y | x + y ∈ C} → L C

theorem Regular.mono {L : Set ℕ → Prop} (hL : Regular L) {A B : Set ℕ} (hA : L A) (h : A ⊆ B) :
    L B :=
  (hL.split hA (by simpa using h : A ⊆ B ∪ ∅)).resolve_right hL.empty

theorem Passes.shift {x : ℕ} {C : Set ℕ} {ι : Type*} {f : ι → ℕ → ℕ} {H : Finset ℕ}
    (h : Passes {y | x + y ∈ C} f H) : Passes C f H := by
  obtain ⟨hH, a, ha, h⟩ := h
  exact ⟨hH, x + a, by omega, fun i => by rw [add_assoc]; exact h i⟩

theorem not_isJSet_empty : ¬ IsJSet ∅ := fun h => by
  obtain ⟨H, _, a, _, h⟩ := h 1 (fun _ _ => 1) fun _ _ => one_pos
  exact h 0

theorem regular_isJSet : Regular IsJSet where
  empty := not_isJSet_empty
  split := IsJSet.split
  shift _ _ h := fun k f hf => (h k f hf).imp fun _ hH => hH.shift

theorem regular_isCR : Regular IsCR where
  empty h := not_isJSet_empty h.isJSet
  split := IsCR.split
  shift _ _ h := fun k => (h k).imp fun _ hR f hf =>
    (hR f hf).imp fun _ hH => ⟨hH.1, hH.2.shift⟩

section Ultrafilter

attribute [local instance] Ultrafilter.add Ultrafilter.addSemigroup

/-- A decreasing sequence of members of `L` with the concatenation property lies in an idempotent
ultrafilter all of whose members belong to `L`. -/
theorem Regular.exists_idempotent {L : Set ℕ → Prop} (hL : Regular L) (V : ℕ → Set ℕ)
    (hV : Antitone V) (hVL : ∀ m, L (V m))
    (hadd : ∀ m, ∀ x ∈ V m, ∃ n, ∀ y ∈ V n, x + y ∈ V m) :
    ∃ p : Ultrafilter ℕ, p + p = p ∧ (∀ m, V m ∈ p) ∧ ∀ B ∈ p, L B := by
  let F : Filter ℕ :=
    { sets := {S | ∃ m, ¬ L (V m \ S)}
      univ_sets := ⟨0, by simpa using hL.empty⟩
      sets_of_superset := by
        rintro S T ⟨m, hm⟩ hST
        exact ⟨m, fun h => hm (hL.mono h (Set.sdiff_subset_sdiff_right hST))⟩
      inter_sets := by
        rintro S T ⟨m, hm⟩ ⟨n, hn⟩
        refine ⟨max m n, fun h => ?_⟩
        rcases hL.split (B := V m \ S) (C := V n \ T) h (by
          rintro x ⟨hx, hx'⟩
          by_cases hS : x ∈ S
          · exact Or.inr ⟨hV (le_max_right m n) hx, fun hT => hx' ⟨hS, hT⟩⟩
          · exact Or.inl ⟨hV (le_max_left m n) hx, hS⟩) with h | h
        exacts [hm h, hn h] }
  have hF : F.NeBot := by
    refine neBot_iff.2 fun h => ?_
    obtain ⟨m, hm⟩ : (∅ : Set ℕ) ∈ F := h ▸ mem_bot
    exact hm (by simpa using hVL m)
  have hVF : ∀ m, V m ∈ F := fun m => ⟨m, by simpa using hL.empty⟩
  obtain ⟨p, hp⟩ := F.exists_ultrafilter_le
  let S : Set (Ultrafilter ℕ) := {q | (∀ m, V m ∈ q) ∧ ∀ B ∈ q, L B}
  have hS : S = (⋂ m, {q : Ultrafilter ℕ | V m ∈ q}) ∩
      ⋂ (B : Set ℕ) (_ : ¬ L B), {q : Ultrafilter ℕ | Bᶜ ∈ q} := by
    ext q
    simp only [S, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
      Ultrafilter.compl_mem_iff_notMem]
    exact and_congr_right fun _ => forall_congr' fun B => not_imp_not.symm
  obtain ⟨q, hq, hid⟩ := exists_idempotent_in_compact_add_subsemigroup
    (Ultrafilter.continuous_add_left (M := ℕ)) S
    ⟨p, fun m => hp (hVF m), fun B hB => by
      by_contra hLB
      have : Bᶜ ∈ F := ⟨0, fun h => hLB (hL.mono h fun x hx => not_not.1 hx.2)⟩
      exact Ultrafilter.compl_notMem_iff.2 hB (hp this)⟩
    (by
      rw [hS]
      exact ((isClosed_iInter fun m => ultrafilter_isClosed_basic _).inter
        (isClosed_iInter fun B => isClosed_iInter fun _ =>
          ultrafilter_isClosed_basic _)).isCompact)
    (by
      rintro q ⟨hq, -⟩ r ⟨hr, hr'⟩
      refine ⟨fun m => ?_, fun B hB => ?_⟩
      · change ∀ᶠ x : ℕ in (q + r : Ultrafilter ℕ), x ∈ V m
        rw [Ultrafilter.eventually_add]
        filter_upwards [hq m] with x hx
        obtain ⟨n, hn⟩ := hadd m x hx
        filter_upwards [hr n] with y hy using hn y hy
      · change ∀ᶠ x : ℕ in (q + r : Ultrafilter ℕ), x ∈ B at hB
        rw [Ultrafilter.eventually_add] at hB
        obtain ⟨x, hx⟩ := hB.exists
        exact hL.shift x B (hr' _ hx))
  exact ⟨q, hid, hq.1, hq.2⟩

end Ultrafilter

/-! ### Which patterns are needed -/

/-- `P` has minimum zero and no difference in `F`. -/
def Allowed (F : Set ℕ) (P : Finset ℕ) : Prop := 0 ∈ P ∧ ∀ d ∈ diff (P : Set ℕ), d ∉ F

/-- `B` contains translates of all allowed patterns by arbitrarily large positive integers. -/
def HasTranslates (F B : Set ℕ) : Prop :=
  ∀ P, Allowed F P → ∀ N, ∃ T, N < T ∧ ∀ q ∈ P, T + q ∈ B

theorem HasTranslates.passes {F B : Set ℕ} (h : HasTranslates F B) {k : ℕ} (f : Fin k → ℕ → ℕ)
    {H : Finset ℕ} (hH : H.Nonempty) (hF : ∀ i j, ∀ e ∈ F, 0 < e →
      (e : ℤ) ≠ ∑ t ∈ H, ((f i t : ℤ) - f j t)) : Passes B f H := by
  refine ⟨hH, ?_⟩
  let s : Fin k → ℕ := fun i => ∑ t ∈ H, f i t
  rcases isEmpty_or_nonempty (Fin k) with hk | hk
  · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
  obtain ⟨j₀, hj₀⟩ := Finite.exists_min s
  have hP : Allowed F (univ.image fun i => s i - s j₀) := by
    refine ⟨mem_image.2 ⟨j₀, by simp⟩, ?_⟩
    rintro d ⟨hd, a, ha, had⟩ hdF
    simp only [coe_image, coe_univ, Set.image_univ, Set.mem_range] at ha had
    obtain ⟨j, rfl⟩ := ha
    obtain ⟨i, hi⟩ := had
    refine hF i j d hdF hd ?_
    have h1 := hj₀ i
    have h2 := hj₀ j
    have : ((s i : ℕ) : ℤ) = s j + d := by omega
    simp only [s, Nat.cast_sum] at this
    rw [sum_sub_distrib, this]
    ring
  obtain ⟨T, hT, hTB⟩ := h _ hP (s j₀)
  refine ⟨T - s j₀, by omega, fun i => ?_⟩
  have h1 := hTB (s i - s j₀) (mem_image_of_mem _ (mem_univ i))
  have h2 := hj₀ i
  have h3 : T - s j₀ + s i = T + (s i - s j₀) := by omega
  change T - s j₀ + s i ∈ B
  rwa [h3]

/-- The lemma of Section 2 for J-sets. -/
theorem HasTranslates.isJSet {F B : Set ℕ} (h : HasTranslates F B)
    (hF : ∀ x : ℕ → ℕ, (∀ i, 0 < x i) → ∃ I : Finset ℕ, I.Nonempty ∧ ∑ i ∈ I, x i ∉ F) :
    IsJSet B := by
  intro k f _
  obtain ⟨p, hp⟩ := exists_unionIdem
  have h1 : ∀ᶠ H : Finset ℕ in p, ∀ q : Fin k × Fin k, ∑ t ∈ H, ((f q.1 t : ℤ) - f q.2 t) ≠ 0 →
      ∀ e ∈ F, (e : ℤ) ≠ 0 + ∑ t ∈ H, ((f q.1 t : ℤ) - f q.2 t) :=
    eventually_all.2 fun q => hp.eventually_avoid F 0 (fun x hx hc => by
      obtain ⟨I, hI, hIF⟩ := hF x hx
      obtain ⟨e, he, heq⟩ := hc I hI
      rw [zero_add] at heq
      exact hIF (by
        have : ∑ i ∈ I, x i = e :=
          Nat.cast_injective (R := ℤ) (by rw [Nat.cast_sum]; exact heq.symm)
        rwa [this])) _
  obtain ⟨H, hH, hne⟩ := (h1.and hp.ne).exists
  refine ⟨H, h.passes f hne fun i j e he h0 heq => ?_⟩
  exact hH (i, j) (by dsimp only; rw [← heq]; exact_mod_cast h0.ne') e he (by simpa using heq)

/-- If `F` does not contain all subsums of any `r` positive integers, then for any `k`
sequences there is an index set below a uniform bound such that no difference of two of the sums
over it lies in `F`. -/
theorem exists_uniform_bound {F : Set ℕ} {r : ℕ}
    (hF : ∀ x : Fin r → ℕ, (∀ i, 0 < x i) → ∃ I : Finset (Fin r), I.Nonempty ∧ ∑ i ∈ I, x i ∉ F)
    (k : ℕ) : ∃ R, ∀ f : Fin k → ℕ → ℕ, ∃ H ⊆ range R, H.Nonempty ∧ ∀ i j, ∀ e ∈ F, 0 < e →
      (e : ℤ) ≠ ∑ t ∈ H, ((f i t : ℤ) - f j t) := by
  classical
  by_contra hcon
  push Not at hcon
  choose f hf using hcon
  obtain ⟨p, hp⟩ := exists_unionIdem
  let W : Fin k × Fin k → ℕ → Finset ℕ → Prop := fun q R H =>
    ∃ e ∈ F, 0 < e ∧ (e : ℤ) = ∑ t ∈ H, ((f R q.1 t : ℤ) - f R q.2 t)
  have h1 : ∀ᶠ H : Finset ℕ in p, ∃ q, ∀ᶠ R : ℕ in hyperfilter ℕ, W q R H := by
    filter_upwards [hp.ne] with H hH
    rw [← Ultrafilter.eventually_exists_iff]
    filter_upwards [Nat.hyperfilter_le_atTop (eventually_ge_atTop (H.sup id + 1))] with R hR
    obtain ⟨i, j, e, he, h0, heq⟩ := hf R H (fun t ht => by
      have : t ≤ H.sup id := Finset.le_sup (f := id) ht
      exact mem_range.2 (by omega)) hH
    exact ⟨(i, j), e, he, h0, heq⟩
  obtain ⟨q, hq⟩ := Ultrafilter.eventually_exists_iff.1 h1
  obtain ⟨B, hB, hBW⟩ := hp.exists_blocks r _ hq
  have h2 : ∀ᶠ R : ℕ in hyperfilter ℕ, ∀ I : Finset (Fin r), I.Nonempty → W q R (I.biUnion B) :=
    eventually_all.2 fun I => eventually_imp_distrib_left.2 (hBW I)
  obtain ⟨R, hR⟩ := h2.exists
  let g : ℕ → ℤ := fun t => (f R q.1 t : ℤ) - f R q.2 t
  have hpos : ∀ i, 0 < ∑ t ∈ B i, g t := fun i => by
    obtain ⟨e, _, h0, heq⟩ := hR {i} (singleton_nonempty i)
    rw [singleton_biUnion] at heq
    change (e : ℤ) = ∑ t ∈ B i, g t at heq
    omega
  obtain ⟨I, hI, hIF⟩ := hF (fun i => (∑ t ∈ B i, g t).toNat)
    fun i => Int.pos_iff_toNat_pos.1 (hpos i)
  obtain ⟨e, he, h0, heq⟩ := hR I hI
  rw [sum_biUnion fun i _ j _ hij => hB hij] at heq
  apply hIF
  have : ∑ i ∈ I, (∑ t ∈ B i, g t).toNat = e := by
    apply Nat.cast_injective (R := ℤ)
    rw [heq, Nat.cast_sum]
    exact sum_congr rfl fun i _ => Int.toNat_of_nonneg (hpos i).le
  rwa [this]

/-- The lemma of Section 2 for CR sets. -/
theorem HasTranslates.isCR {F B : Set ℕ} (h : HasTranslates F B) {r : ℕ}
    (hF : ∀ x : Fin r → ℕ, (∀ i, 0 < x i) →
      ∃ I : Finset (Fin r), I.Nonempty ∧ ∑ i ∈ I, x i ∉ F) : IsCR B := fun k =>
  (exists_uniform_bound hF k).imp fun _ hR f _ =>
    (hR f).imp fun _ hH => ⟨hH.1, h.passes f hH.2.1 hH.2.2⟩

end JSetsPrescribedDifferences
