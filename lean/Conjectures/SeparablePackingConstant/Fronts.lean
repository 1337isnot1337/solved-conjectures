import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.Cofinite
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Interval.Finset.Nat

/-!
# Fronts and the Nash-Williams theorem

A front on an infinite set `N` of natural numbers is a family of nonempty finite subsets of `N` such
that every infinite subset of `N` has an initial segment in the family and no member is a proper
initial segment of another one. This module proves the Nash-Williams partition theorem for fronts
and the two constructions of fronts that Section 4 of `PROOF.md` uses.
-/

namespace SeparablePackingConstant

open Set Filter

/-- The finite set `s` is an initial segment of `M`. -/
def IsInit (s : Finset ℕ) (M : Set ℕ) : Prop :=
  ↑s ⊆ M ∧ ∀ m ∈ M, ∀ i ∈ s, m ≤ i → m ∈ s

/-- `s < t`: every element of `s` is smaller than every element of `t`. -/
def Before (s t : Finset ℕ) : Prop := ∀ i ∈ s, ∀ j ∈ t, i < j

theorem IsInit.refl (s : Finset ℕ) : IsInit s ↑s := ⟨Subset.rfl, fun _ hm _ _ _ => hm⟩

theorem IsInit.comparable {s t : Finset ℕ} {M : Set ℕ} (hs : IsInit s M) (ht : IsInit t M) :
    IsInit s ↑t ∨ IsInit t ↑s := by
  by_cases h : s ⊆ t
  · exact Or.inl ⟨fun x hx => h hx, fun m hm i hi hmi => hs.2 m (ht.1 hm) i hi hmi⟩
  · obtain ⟨x, hx, hxt⟩ := Finset.not_subset.1 h
    refine Or.inr ⟨fun i hi => ?_, fun m hm i hi hmi => ht.2 m (hs.1 hm) i hi hmi⟩
    by_cases hix : i ≤ x
    · exact hs.2 i (ht.1 hi) x hx hix
    · exact absurd (ht.2 x (hs.1 hx) i hi (not_le.1 hix).le) hxt

/-- A front on `N`. -/
structure IsFront (N : Set ℕ) (F : Set (Finset ℕ)) : Prop where
  nonempty : ∀ s ∈ F, s.Nonempty
  subset : ∀ s ∈ F, ↑s ⊆ N
  exists_init : ∀ M ⊆ N, M.Infinite → ∃ s ∈ F, IsInit s M
  antichain : ∀ s ∈ F, ∀ t ∈ F, IsInit s ↑t → s = t

/-- The members of `F` that lie inside `N'`. -/
def restr (F : Set (Finset ℕ)) (N' : Set ℕ) : Set (Finset ℕ) := {s | s ∈ F ∧ ↑s ⊆ N'}

theorem restr_mono {F : Set (Finset ℕ)} {N N' : Set ℕ} (h : N ⊆ N') : restr F N ⊆ restr F N' :=
  fun _ hs => ⟨hs.1, hs.2.trans h⟩

theorem IsFront.restr {N N' : Set ℕ} {F : Set (Finset ℕ)} (h : IsFront N F) (hN : N' ⊆ N) :
    IsFront N' (restr F N') where
  nonempty := fun s hs => h.nonempty s hs.1
  subset := fun _ hs => hs.2
  exists_init := fun M hM hinf => by
    obtain ⟨s, hs, hsM⟩ := h.exists_init M (hM.trans hN) hinf
    exact ⟨s, ⟨hs, hsM.1.trans hM⟩, hsM⟩
  antichain := fun s hs t ht => h.antichain s hs.1 t ht.1

/-- Every infinite subset of `N` has exactly one initial segment in a front on `N`. -/
theorem IsFront.existsUnique_init {N : Set ℕ} {F : Set (Finset ℕ)} (h : IsFront N F) {M : Set ℕ}
    (hM : M ⊆ N) (hinf : M.Infinite) : ∃! s, s ∈ F ∧ IsInit s M := by
  obtain ⟨s, hs, hsM⟩ := h.exists_init M hM hinf
  refine ⟨s, ⟨hs, hsM⟩, fun t ht => ?_⟩
  rcases ht.2.comparable hsM with h1 | h1
  exacts [h.antichain t ht.1 s hs h1, (h.antichain s hs t ht.1 h1).symm]

theorem infinite_above {M : Set ℕ} (hM : M.Infinite) (s : Finset ℕ) :
    {m | m ∈ M ∧ ∀ i ∈ s, i < m}.Infinite := by
  refine (hM.sdiff (finite_Iic (s.sup id))).mono ?_
  rintro m ⟨hm, hms⟩
  exact ⟨hm, fun i hi => (Finset.le_sup (f := id) hi).trans_lt (not_le.1 hms)⟩

theorem IsFront.exists_above {N : Set ℕ} {F : Set (Finset ℕ)} (h : IsFront N F) {M : Set ℕ}
    (hM : M ⊆ N) (hinf : M.Infinite) (s : Finset ℕ) : ∃ t ∈ SeparablePackingConstant.restr F M,
      Before s t := by
  obtain ⟨t, ht, htM⟩ := h.exists_init {m | m ∈ M ∧ ∀ i ∈ s, i < m} (fun m hm => hM hm.1)
    (infinite_above hinf s)
  exact ⟨t, ⟨ht, fun m hm => (htM.1 hm).1⟩, fun i hi j hj => (htM.1 hj).2 i hi⟩

section nashWilliams

/-- Diagonal sets for an ultrafilter that contains no finite set. -/
theorem exists_diagonal {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ cofinite) {N : Set ℕ}
    (hN : N ∈ U) (A : Finset ℕ → Set ℕ) (hA : ∀ s, A s ∈ U) :
    ∃ M ⊆ N, M.Infinite ∧ ∀ s : Finset ℕ, ↑s ⊆ M → ∀ n ∈ M, (∀ i ∈ s, i < n) → n ∈ A s := by
  obtain ⟨m, hmP, hmr⟩ := exists_seq_of_forall_finset_exists (α := ℕ)
    (fun y => y ∈ N ∧ y ∈ A ∅)
    (fun x y => x < y ∧ ∀ s ∈ (Finset.range (x + 1)).powerset, y ∈ A s) (by
      intro t _
      have h1 : ∀ᶠ y in (U : Filter ℕ), ∀ x ∈ t,
          x < y ∧ ∀ s ∈ (Finset.range (x + 1)).powerset, y ∈ A s := by
        refine (Filter.eventually_all_finset t).2 fun x _ => ?_
        refine Filter.Eventually.and ?_ ((Filter.eventually_all_finset _).2 fun s _ => hA s)
        refine hU ?_
        rw [mem_cofinite]
        exact (finite_Iic x).subset fun y hy => by simpa using hy
      obtain ⟨y, ⟨h2, h3⟩, h4⟩ := ((Filter.Eventually.and hN (hA ∅)).and h1).exists
      exact ⟨y, ⟨h2, h3⟩, h4⟩)
  have hmono : StrictMono m := fun i j hij => (hmr i j hij).1
  refine ⟨range m, ?_, infinite_range_of_injective hmono.injective, ?_⟩
  · rintro _ ⟨i, rfl⟩; exact (hmP i).1
  · rintro s hs _ ⟨j, rfl⟩ hsj
    rcases s.eq_empty_or_nonempty with rfl | hne
    · exact (hmP j).2
    · obtain ⟨i, hi⟩ := hs (s.max'_mem hne)
      have h1 : i < j := hmono.lt_iff_lt.1 (hi ▸ hsj _ (s.max'_mem hne))
      refine (hmr i j h1).2 s (Finset.mem_powerset.2 fun x hx => ?_)
      rw [hi, Finset.mem_range]
      exact Nat.lt_succ_of_le (s.le_max' x hx)

/-- The finite sets from which `U`-almost every path meets `G`. -/
inductive Acc' (U : Ultrafilter ℕ) (G : Set (Finset ℕ)) : Finset ℕ → Prop
  | base {s} (h : s ∈ G) : Acc' U G s
  | step {s} (A : Set ℕ) (hA : A ∈ U) (h : ∀ n ∈ A, Acc' U G (insert n s)) : Acc' U G s

/-- **The Nash-Williams theorem**, for families in which no member is a proper initial segment of
another one. -/
theorem nash_williams {F : Set (Finset ℕ)} (hF : ∀ s ∈ F, ∀ t ∈ F, IsInit s ↑t → s = t)
    (P : Finset ℕ → Prop) {N : Set ℕ} (hN : N.Infinite) :
    ∃ M ⊆ N, M.Infinite ∧ ((∀ s ∈ restr F M, P s) ∨ ∀ s ∈ restr F M, ¬ P s) := by
  classical
  have := hN.cofinite_inf_principal_neBot
  let U : Ultrafilter ℕ := Ultrafilter.of (cofinite ⊓ 𝓟 N)
  have hU : (U : Filter ℕ) ≤ cofinite := (Ultrafilter.of_le _).trans inf_le_left
  have hNU : N ∈ U := (Ultrafilter.of_le (cofinite ⊓ 𝓟 N)).trans inf_le_right (mem_principal_self N)
  set G : Set (Finset ℕ) := {s | s ∈ F ∧ P s} with hG
  let A : Finset ℕ → Set ℕ := fun s =>
    {n | (Acc' U G s → s ∈ G ∨ Acc' U G (insert n s)) ∧ (¬ Acc' U G s → ¬ Acc' U G (insert n s))}
  have hA : ∀ s, A s ∈ U := by
    intro s
    by_cases h : Acc' U G s
    · cases h with
      | base h => exact Filter.mem_of_superset Filter.univ_mem fun n _ =>
          ⟨fun _ => Or.inl h, fun h' => absurd (.base h) h'⟩
      | step B hB h => exact Filter.mem_of_superset hB fun n hn =>
          ⟨fun _ => Or.inr (h n hn), fun h' => absurd (.step B hB h) h'⟩
    · have h1 : {n | Acc' U G (insert n s)}ᶜ ∈ U :=
        Ultrafilter.compl_mem_iff_notMem.2 fun h2 => h (.step _ h2 fun _ hn => hn)
      exact Filter.mem_of_superset h1 fun n hn => ⟨fun h' => absurd h' h, fun _ => hn⟩
  obtain ⟨M, hMN, hMinf, hM⟩ := exists_diagonal hU hNU A hA
  refine ⟨M, hMN, hMinf, ?_⟩
  -- induction along initial segments
  have hind : ∀ Q : Finset ℕ → Prop, Q ∅ → ∀ t : Finset ℕ, ↑t ⊆ M →
      (∀ (s : Finset ℕ) (n : ℕ), (∀ i ∈ s, i < n) → IsInit s ↑t → IsInit (insert n s) ↑t →
        ↑s ⊆ M → n ∈ M → Q s → Q (insert n s)) → Q t := by
    intro Q hQ t ht hstep
    have key : ∀ s : Finset ℕ, IsInit s ↑t → Q s := by
      intro s
      induction s using Finset.induction_on_max with
      | empty => exact fun _ => hQ
      | insert n s hn ih =>
        intro hs
        have hs' : IsInit s ↑t := ⟨fun x hx => hs.1 (by simp [Finset.mem_coe.1 hx]), by
          intro m hm i hi hmi
          have h1 := hs.2 m hm i (Finset.mem_insert_of_mem hi) hmi
          exact (Finset.mem_insert.1 h1).resolve_left (hmi.trans_lt (hn i hi)).ne⟩
        exact hstep s n hn hs' hs (hs'.1.trans ht) (ht (hs.1 (by simp))) (ih hs')
    exact key t (IsInit.refl t)
  by_cases h0 : Acc' U G ∅
  · left
    intro t ht
    by_contra hP
    have htG : t ∉ G := fun h => hP h.2
    have hacc : Acc' U G t := by
      refine hind (Acc' U G) h0 t ht.2 fun s n hn hs hs' hsM hnM h => ?_
      refine ((hM s hsM n hnM hn).1 h).resolve_left fun hsG => ?_
      exact htG (hF s hsG.1 t ht.1 hs ▸ hsG)
    -- no extension of `t` is in `G`
    have hno : ∀ r, Acc' U G r → ¬ IsInit t ↑r := by
      intro r hr
      induction hr with
      | base h => exact fun h' => htG (hF t ht.1 _ h.1 h' ▸ h)
      | @step r B hB _ ih =>
        intro h'
        have h1 : ∀ᶠ n in (U : Filter ℕ), ∀ i ∈ t, i < n :=
          (Filter.eventually_all_finset t).2 fun i _ => hU (by
            rw [mem_cofinite]; exact (finite_Iic i).subset fun y hy => by simpa using hy)
        obtain ⟨n, hn, hnB⟩ := (h1.and hB).exists
        refine ih n hnB ⟨fun x hx => by simp [Finset.mem_coe.1 (h'.1 hx)], ?_⟩
        intro m hm i hi hmi
        rcases Finset.mem_insert.1 (Finset.mem_coe.1 hm) with rfl | hm
        · exact absurd (hn i hi) (not_lt.2 hmi)
        · exact h'.2 m hm i hi hmi
    exact hno t hacc (IsInit.refl t)
  · right
    intro t ht hP
    exact hind (fun s => ¬ Acc' U G s) h0 t ht.2
      (fun s n hn _ _ hsM hnM h => (hM s hsM n hnM hn).2 h) (.base ⟨ht.1, hP⟩)

end nashWilliams

section plus

/-- The family `F⁺` of all unions `s ∪ t` with `s < t` in `F`. -/
def plus (F : Set (Finset ℕ)) : Set (Finset ℕ) := {u | ∃ s ∈ F, ∃ t ∈ F, Before s t ∧ u = s ∪ t}

theorem isInit_union_left {s t : Finset ℕ} (h : Before s t) : IsInit s ↑(s ∪ t) := by
  refine ⟨fun x hx => by simp [Finset.mem_coe.1 hx], fun m hm i hi hmi => ?_⟩
  rcases Finset.mem_union.1 (Finset.mem_coe.1 hm) with h1 | h1
  · exact h1
  · exact absurd (h i hi m h1) (not_lt.2 hmi)

theorem IsInit.trans {s t : Finset ℕ} {M : Set ℕ} (h : IsInit s ↑t) (h' : IsInit t M) :
    IsInit s M :=
  ⟨h.1.trans h'.1, fun m hm i hi hmi => h.2 m (h'.2 m hm i (h.1 hi) hmi) i hi hmi⟩

theorem IsFront.plus_init {N : Set ℕ} {F : Set (Finset ℕ)} (h : IsFront N F) {s t s' t' : Finset ℕ}
    (hs : s ∈ F) (ht : t ∈ F) (hs' : s' ∈ F) (ht' : t' ∈ F) (hst : Before s t)
    (hst' : Before s' t') (hi : IsInit (s ∪ t) ↑(s' ∪ t')) : s = s' ∧ t = t' := by
  have e : s = s' := by
    rcases ((isInit_union_left hst).trans hi).comparable (isInit_union_left hst') with h1 | h1
    exacts [h.antichain s hs s' hs' h1, (h.antichain s' hs' s hs h1).symm]
  subst e
  refine ⟨rfl, h.antichain t ht t' ht' ⟨fun x hx => ?_, fun m hm i hit hmi => ?_⟩⟩
  · have h1 := hi.1 (Finset.mem_coe.2 (Finset.mem_union_right s (Finset.mem_coe.1 hx)))
    exact (Finset.mem_union.1 (Finset.mem_coe.1 h1)).resolve_left fun h2 =>
      lt_irrefl _ (hst x h2 x hx)
  · have h1 := hi.2 m (Finset.mem_coe.2 (Finset.mem_union_right s (Finset.mem_coe.1 hm))) i
      (Finset.mem_union_right s hit) hmi
    exact (Finset.mem_union.1 h1).resolve_left fun h2 => lt_irrefl _ (hst' m h2 m hm)

/-- `F⁺` is again a front. -/
theorem IsFront.plus {N : Set ℕ} {F : Set (Finset ℕ)} (h : IsFront N F) :
    IsFront N (plus F) where
  nonempty := by
    rintro _ ⟨s, hs, t, -, -, rfl⟩
    exact (h.nonempty s hs).mono Finset.subset_union_left
  subset := by
    rintro _ ⟨s, hs, t, ht, -, rfl⟩
    rw [Finset.coe_union]
    exact union_subset (h.subset s hs) (h.subset t ht)
  exists_init := fun M hM hinf => by
    obtain ⟨s, hs, hsM⟩ := h.exists_init M hM hinf
    obtain ⟨t, ht, htM⟩ := h.exists_init {m | m ∈ M ∧ ∀ i ∈ s, i < m} (fun m hm => hM hm.1)
      (infinite_above hinf s)
    refine ⟨s ∪ t, ⟨s, hs, t, ht, fun i hi j hj => (htM.1 hj).2 i hi, rfl⟩, ?_, ?_⟩
    · rw [Finset.coe_union]
      exact union_subset hsM.1 fun x hx => (htM.1 hx).1
    · intro m hm i hi hmi
      rw [Finset.mem_union] at hi ⊢
      by_cases hms : ∀ j ∈ s, j < m
      · rcases hi with hi | hi
        · exact absurd (hms i hi) (not_lt.2 hmi)
        · exact Or.inr (htM.2 m ⟨hm, hms⟩ i hi hmi)
      · push Not at hms
        obtain ⟨j, hj, hjm⟩ := hms
        exact Or.inl (hsM.2 m hm j hj hjm)
  antichain := by
    rintro _ ⟨s, hs, t, ht, hst, rfl⟩ _ ⟨s', hs', t', ht', hst', rfl⟩ hi
    obtain ⟨rfl, rfl⟩ := h.plus_init hs ht hs' ht' hst hst' hi
    rfl

/-- The set `s ∪ t` determines `s` and `t`. -/
theorem IsFront.plus_unique {N : Set ℕ} {F : Set (Finset ℕ)} (h : IsFront N F)
    {s t s' t' : Finset ℕ} (hs : s ∈ F) (ht : t ∈ F) (hs' : s' ∈ F) (ht' : t' ∈ F)
    (hst : Before s t) (hst' : Before s' t') (e : s ∪ t = s' ∪ t') : s = s' ∧ t = t' :=
  h.plus_init hs ht hs' ht' hst hst' (e ▸ IsInit.refl _)

end plus

section diagonal

/-- A strictly increasing choice from a decreasing sequence of infinite sets. -/
theorem exists_diag_seq {N : ℕ → Set ℕ} (hN : ∀ i, (N i).Infinite) :
    ∃ n : ℕ → ℕ, StrictMono n ∧ ∀ i, n i ∈ N i := by
  choose f hf hlt using fun i k => (hN i).exists_gt k
  refine ⟨fun i => Nat.rec (f 0 0) (fun i k => f (i + 1) k) i, strictMono_nat_of_lt_succ
    fun i => hlt _ _, fun i => ?_⟩
  cases i
  exacts [hf _ _, hf _ _]

/-- The tail `{n_j : j > i}`. -/
def tail (n : ℕ → ℕ) (i : ℕ) : Set ℕ := n '' Ioi i

/-- The family of all sets `{n_i} ∪ s` with `s ∈ F_i` and `s ⊆ {n_j : j > i}`. -/
def diagFront (n : ℕ → ℕ) (F : ℕ → Set (Finset ℕ)) : Set (Finset ℕ) :=
  {u | ∃ i, ∃ s ∈ restr (F i) (tail n i), u = insert (n i) s}

variable {n : ℕ → ℕ} {F : ℕ → Set (Finset ℕ)}

theorem lt_of_mem_tail (hn : StrictMono n) {i x : ℕ} (hx : x ∈ tail n i) : n i < x := by
  obtain ⟨j, hj, rfl⟩ := hx
  exact hn hj

theorem mem_tail_of_lt (hn : StrictMono n) {i x : ℕ} (hx : x ∈ range n) (h : n i < x) :
    x ∈ tail n i := by
  obtain ⟨j, rfl⟩ := hx
  exact ⟨j, hn.lt_iff_lt.1 h, rfl⟩

theorem diag_init (hn : StrictMono n) (hF : ∀ i, IsFront (tail n i) (restr (F i) (tail n i)))
    {i j : ℕ} {s t : Finset ℕ} (hs : s ∈ restr (F i) (tail n i)) (ht : t ∈ restr (F j) (tail n j))
    (h : IsInit (insert (n i) s) ↑(insert (n j) t)) : i = j ∧ s = t := by
  have h1 : n j ≤ n i := by
    have := h.1 (Finset.mem_coe.2 (Finset.mem_insert_self _ _))
    rcases Finset.mem_insert.1 (Finset.mem_coe.1 this) with h | h
    exacts [h.ge, (lt_of_mem_tail hn (ht.2 h)).le]
  have h2 : n i ≤ n j := by
    have := h.2 (n j) (by simp) (n i) (by simp) h1
    rcases Finset.mem_insert.1 this with h | h
    exacts [h.ge, (lt_of_mem_tail hn (hs.2 h)).le]
  obtain rfl : i = j := hn.injective (le_antisymm h2 h1)
  refine ⟨rfl, (hF i).antichain s hs t ht ⟨fun x hx => ?_, fun m hm k hk hmk => ?_⟩⟩
  · have := h.1 (Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_coe.1 hx)))
    exact (Finset.mem_insert.1 (Finset.mem_coe.1 this)).resolve_left
      (lt_of_mem_tail hn (hs.2 hx)).ne'
  · have := h.2 m (Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_coe.1 hm))) k
      (Finset.mem_insert_of_mem hk) hmk
    exact (Finset.mem_insert.1 this).resolve_left (lt_of_mem_tail hn (ht.2 hm)).ne'

theorem isFront_diagFront (hn : StrictMono n)
    (hF : ∀ i, IsFront (tail n i) (restr (F i) (tail n i))) :
    IsFront (range n) (diagFront n F) where
  nonempty := by
    rintro _ ⟨i, s, -, rfl⟩
    exact Finset.insert_nonempty _ _
  subset := by
    rintro _ ⟨i, s, hs, rfl⟩
    rw [Finset.coe_insert]
    exact insert_subset (mem_range_self i) (hs.2.trans (image_subset_range _ _))
  exists_init := fun M hM hinf => by
    classical
    obtain ⟨i, hi⟩ := hM (Nat.sInf_mem hinf.nonempty)
    have hinf' := infinite_above hinf {n i}
    simp only [Finset.mem_singleton, forall_eq] at hinf'
    obtain ⟨s, hs, hsM⟩ := (hF i).exists_init {m | m ∈ M ∧ n i < m}
      (fun m hm => mem_tail_of_lt hn (hM hm.1) hm.2) hinf'
    refine ⟨insert (n i) s, ⟨i, s, hs, rfl⟩, ?_, ?_⟩
    · rw [Finset.coe_insert]
      exact insert_subset (hi ▸ Nat.sInf_mem hinf.nonempty) fun x hx => (hsM.1 hx).1
    · intro m hm k hk hmk
      rw [Finset.mem_insert] at hk ⊢
      rcases (hi ▸ Nat.sInf_le hm : n i ≤ m).eq_or_lt with h | h
      · exact Or.inl h.symm
      · rcases hk with rfl | hk
        · exact absurd h (not_lt.2 hmk)
        · exact Or.inr (hsM.2 m ⟨hm, h⟩ k hk hmk)
  antichain := by
    rintro _ ⟨i, s, hs, rfl⟩ _ ⟨j, t, ht, rfl⟩ h
    obtain ⟨rfl, rfl⟩ := diag_init hn hF hs ht h
    rfl

end diagonal

end SeparablePackingConstant
