import Conjectures.Erdos84CycleSets.Cert
import Mathlib.Data.Fintype.Option
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Interval

/-!
# Counting certificates and spectra

Short descriptions of certificates, of multisets of integers and of cycle sets of a rim with few
further paths, and the two counting lemmas for subsets of `{1, …, n}` used in `SQUARE-ROOT.md` and
`POWER.md`.
-/

set_option linter.style.header false

open Finset SimpleGraph

namespace Erdos84CycleSets

/-- The number `f(n)` of sets that occur as the set of cycle lengths of a graph on `n` vertices. -/
noncomputable def numSpectra (n : ℕ) : ℕ :=
  (Set.range (cycleLengths : SimpleGraph (Fin n) → Set ℕ)).ncard

/-! ### Small subsets and multisets -/

/-- The number of subsets with at most `m` elements. -/
lemma card_small_subsets {α : Type*} [DecidableEq α] (s : Finset α) (m : ℕ) :
    #(s.powerset.filter fun t => #t ≤ m) ≤ (#s + 1) ^ m := by
  induction m with
  | zero =>
    have : s.powerset.filter (fun t => #t ≤ 0) ⊆ {∅} := fun t ht => by
      have := (mem_filter.1 ht).2
      simpa using this
    simpa using card_le_card this
  | succ m ih =>
    have : s.powerset.filter (fun t => #t ≤ m + 1) ⊆
        ((insertNone s) ×ˢ (s.powerset.filter fun t => #t ≤ m)).image
          fun p => p.1.elim p.2 fun a => insert a p.2 := by
      intro t ht
      obtain ⟨h1, h2⟩ := mem_filter.1 ht
      rw [mem_powerset] at h1
      rcases t.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
      · exact mem_image.2 ⟨(none, ∅), by simp, rfl⟩
      · refine mem_image.2 ⟨(some a, t.erase a), ?_, insert_erase ha⟩
        simp only [mem_product, some_mem_insertNone, mem_filter, mem_powerset]
        exact ⟨h1 ha, (erase_subset _ _).trans h1, by rw [card_erase_of_mem ha]; omega⟩
    refine (card_le_card this).trans (card_image_le.trans ?_)
    rw [card_product, card_insertNone, pow_succ']
    exact Nat.mul_le_mul_left _ ih

/-- The unions of at most `i` members of a family. -/
def unions {α : Type*} [DecidableEq α] (𝒵 : Finset (Finset α)) : ℕ → Finset (Finset α)
  | 0 => {∅}
  | i + 1 => (insert ∅ 𝒵 ×ˢ unions 𝒵 i).image fun p => p.1 ∪ p.2

lemma card_unions {α : Type*} [DecidableEq α] (𝒵 : Finset (Finset α)) (i : ℕ) :
    #(unions 𝒵 i) ≤ (#𝒵 + 1) ^ i := by
  induction i with
  | zero => simp [unions]
  | succ i ih =>
    refine card_image_le.trans ?_
    rw [card_product, pow_succ']
    exact Nat.mul_le_mul (card_insert_le _ _) ih

lemma unions_mono {α : Type*} [DecidableEq α] (𝒵 : Finset (Finset α)) {i j : ℕ} (h : i ≤ j) :
    unions 𝒵 i ⊆ unions 𝒵 j := by
  induction j, h using Nat.le_induction with
  | base => exact subset_rfl
  | succ j _ ih =>
    exact ih.trans fun Y hY => mem_image.2 ⟨(∅, Y), by simp [hY], by simp⟩

lemma biUnion_mem_unions {α ι : Type*} [DecidableEq α] (𝒵 : Finset (Finset α)) (I : Finset ι)
    (f : ι → Finset α) (hf : ∀ i ∈ I, f i ∈ 𝒵) : I.biUnion f ∈ unions 𝒵 #I := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [unions]
  | insert a I ha ih =>
    rw [biUnion_insert, card_insert_of_notMem ha]
    exact mem_image.2 ⟨(f a, I.biUnion f), mem_product.2 ⟨mem_insert_of_mem
      (hf a (mem_insert_self _ _)), ih fun i hi => hf i (mem_insert_of_mem hi)⟩, rfl⟩

/-- Multisets of integers in `[0, n]` with at most `m` distinct values and multiplicities at most
`n`. -/
def fewValues (n : ℕ) : ℕ → Finset (Multiset ℕ)
  | 0 => {0}
  | m + 1 => ((range (n + 1) ×ˢ range (n + 1)) ×ˢ fewValues n m).image
      fun p => Multiset.replicate p.1.1 p.1.2 + p.2

lemma card_fewValues (n m : ℕ) : #(fewValues n m) ≤ (n + 1) ^ (2 * m) := by
  induction m with
  | zero => simp [fewValues]
  | succ m ih =>
    refine card_image_le.trans ?_
    rw [card_product, card_product, card_range]
    calc (n + 1) * (n + 1) * #(fewValues n m) ≤ (n + 1) * (n + 1) * (n + 1) ^ (2 * m) :=
          Nat.mul_le_mul_left _ ih
      _ = _ := by ring

lemma mem_fewValues {n m : ℕ} {M : Multiset ℕ} (hpos : ∀ x ∈ M, 0 < x) (hsum : M.sum ≤ n)
    (hM : #M.toFinset ≤ m) : M ∈ fewValues n m := by
  induction m generalizing M with
  | zero =>
    have : M = 0 := by simpa using hM
    simp [fewValues, this]
  | succ m ih =>
    rw [fewValues, mem_image]
    rcases M.empty_or_exists_mem with rfl | ⟨v, hv⟩
    · exact ⟨((0, 0), 0), by simp [ih (M := 0) (by simp) (by simp) (by simp)], by simp⟩
    have hle : ∀ {N : Multiset ℕ}, N ≤ M → N.sum ≤ n := fun h => by
      obtain ⟨J, rfl⟩ := Multiset.le_iff_exists_add.1 h
      rw [Multiset.sum_add] at hsum; omega
    have h1 : Multiset.replicate (M.count v) v + M.filter (fun x => ¬ x = v) = M := by
      have := Multiset.filter_add_not (fun x => x = v) M
      rwa [Multiset.filter_eq'] at this
    have h2 := hle (Multiset.le_count_iff_replicate_le.1 (le_refl (M.count v)))
    have h3 := hpos v hv
    have h4 := Multiset.count_pos.2 hv
    rw [Multiset.sum_replicate, smul_eq_mul] at h2
    refine ⟨((M.count v, v), M.filter fun x => ¬ x = v), ?_, h1⟩
    simp only [mem_product, mem_range]
    refine ⟨⟨by nlinarith, by nlinarith⟩, ih (fun x hx => hpos x (Multiset.mem_of_mem_filter hx))
      (hle (Multiset.filter_le _ _)) ?_⟩
    have h5 : (M.filter fun x => ¬ x = v).toFinset ⊆ M.toFinset.erase v := by
      intro x hx
      rw [Multiset.mem_toFinset, Multiset.mem_filter] at hx
      exact mem_erase.2 ⟨hx.2, Multiset.mem_toFinset.2 hx.1⟩
    have h6 := card_le_card h5
    rw [card_erase_of_mem (Multiset.mem_toFinset.2 hv)] at h6
    omega

/-! ### Rims with few further paths -/

lemma cycleLengths_subset_of_hom {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (f : G →g H)
    (hf : Function.Injective f) : cycleLengths G ⊆ cycleLengths H := by
  rintro k ⟨v, p, hp, rfl⟩
  exact ⟨f v, p.map f, hp.map hf, by simp⟩

/-- Apply a map to a short path. -/
def ShortPath.map {V W : Type*} (f : V → W) (p : ShortPath V) : ShortPath W :=
  (f p.1, p.2.1.map f, f p.2.2)

lemma ShortPath.Step.map {V W : Type*} (f : V → W) {p : ShortPath V} {x y : V} (h : p.Step x y) :
    (p.map f).Step (f x) (f y) := by
  obtain ⟨u, w, v⟩ := p
  cases w with
  | none => obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩
  | some w =>
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨rfl, rfl⟩

lemma cycleLengths_unionGraph_subset {V W : Type*} {f : V → W} (hf : Function.Injective f)
    {c : ℕ → V} {c' : ℕ → W} {h : ℕ} (hh : 1 ≤ h) (hc : ∀ i, 1 ≤ i → i ≤ h → c' i = f (c i))
    {P : Set (ShortPath V)} {P' : Set (ShortPath W)} (hP : ∀ p ∈ P, p.map f ∈ P') :
    cycleLengths (unionGraph c h P) ⊆ cycleLengths (unionGraph c' h P') := by
  have key : ∀ x y, ((∃ i, 1 ≤ i ∧ i < h ∧ x = c i ∧ y = c (i + 1)) ∨ (x = c h ∧ y = c 1) ∨
      ∃ p ∈ P, p.Step x y) → (∃ i, 1 ≤ i ∧ i < h ∧ f x = c' i ∧ f y = c' (i + 1)) ∨
      (f x = c' h ∧ f y = c' 1) ∨ ∃ p ∈ P', p.Step (f x) (f y) := by
    rintro x y (⟨i, h1, h2, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨p, hp, h1⟩)
    · exact .inl ⟨i, h1, h2, (hc _ h1 h2.le).symm, (hc _ (by omega) h2).symm⟩
    · exact .inr (.inl ⟨(hc _ hh le_rfl).symm, (hc _ le_rfl hh).symm⟩)
    · exact .inr (.inr ⟨_, hP p hp, h1.map f⟩)
  refine cycleLengths_subset_of_hom ⟨f, fun {x y} hxy => ?_⟩ hf
  rw [unionGraph, fromRel_adj] at hxy ⊢
  exact ⟨fun h => hxy.1 (hf h), hxy.2.imp (key x y) (key y x)⟩

/-- The cycle sets of a rim on vertices of `Fin n` with at most `m` further paths of length one or
two. -/
def unionSpectra (n m : ℕ) : Set (Set ℕ) :=
  {C | ∃ (c : ℕ → Fin n) (h : ℕ) (P : Finset (ShortPath (Fin n))), 3 ≤ h ∧ h ≤ n ∧
    Set.InjOn c (Set.Icc 1 h) ∧ #P ≤ m ∧ C = cycleLengths (unionGraph c h P)}

/-- The rim can be relabelled, so only its length and the further paths matter. -/
lemma exists_unionSpectra (n m : ℕ) : ∃ 𝒞 : Finset (Set ℕ), unionSpectra n m ⊆ 𝒞 ∧
    #𝒞 ≤ (n + 1) ^ (3 * m + 1) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨∅, ?_, by simp⟩
    rintro C ⟨c, h, P, h3, hh, -⟩
    omega
  let c₀ : ℕ → Fin n := fun i => ⟨(i - 1) % n, Nat.mod_lt _ hn⟩
  refine ⟨(range (n + 1) ×ˢ ((univ : Finset (ShortPath (Fin n))).powerset.filter fun P => #P ≤ m)).image
    fun p => cycleLengths (unionGraph c₀ p.1 (p.2 : Set (ShortPath (Fin n)))), ?_, ?_⟩
  · rintro C ⟨c, h, P, h3, hh, hc, hP, rfl⟩
    have hf : Function.Injective fun i : Fin h => c (i + 1) := fun i j hij => by
      have := hc (show (i : ℕ) + 1 ∈ Set.Icc 1 h from ⟨by omega, by omega⟩)
        (show (j : ℕ) + 1 ∈ Set.Icc 1 h from ⟨by omega, by omega⟩) hij
      exact Fin.ext (by omega)
    have hg : Function.Injective fun i : Fin h => c₀ (i + 1) := fun i j hij => by
      simp only [c₀, Fin.mk.injEq, Nat.add_sub_cancel] at hij
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hij
      exact Fin.ext hij
    obtain ⟨σ, hσ'⟩ := Equiv.Perm.exists_extending_pair _ _ hf hg
    have hσ : ∀ i, 1 ≤ i → i ≤ h → c₀ i = σ (c i) := by
      intro i h1 h2
      have := hσ' ⟨i - 1, by omega⟩
      simp only [Nat.sub_add_cancel h1] at this
      exact this.symm
    refine mem_coe.2 (mem_image.2 ⟨(h, P.image (ShortPath.map σ)), ?_, ?_⟩)
    · simp only [mem_product, mem_range, mem_filter, powerset_univ, mem_univ, true_and]
      exact ⟨by omega, card_image_le.trans hP⟩
    · refine Set.Subset.antisymm
        (cycleLengths_unionGraph_subset σ.symm.injective (by omega) (fun i h1 h2 => by
          rw [hσ i h1 h2, Equiv.symm_apply_apply]) fun p hp => ?_)
        (cycleLengths_unionGraph_subset σ.injective (by omega) hσ fun p hp =>
          mem_coe.2 (mem_image_of_mem _ hp))
      obtain ⟨p, hp0, rfl⟩ := mem_image.1 (mem_coe.1 hp)
      have : ShortPath.map σ.symm (ShortPath.map σ p) = p := by
        obtain ⟨u, w, v⟩ := p
        cases w <;> simp [ShortPath.map]
      rw [this]; exact hp0
  · refine card_image_le.trans ?_
    rw [card_product, card_range]
    have h1 := card_small_subsets (univ : Finset (ShortPath (Fin n))) m
    have h2 : #(univ : Finset (ShortPath (Fin n))) + 1 ≤ (n + 1) ^ 3 := by
      rw [card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
      nlinarith
    calc _ ≤ (n + 1) * ((n + 1) ^ 3) ^ m :=
          Nat.mul_le_mul_left _ (h1.trans (Nat.pow_le_pow_left h2 _))
      _ = _ := by rw [← pow_mul]; ring

/-- There are few described sets. -/
lemma exists_descriptions (n q D : ℕ) (hD : 1 ≤ D) : ∃ 𝒞 : Finset (Set ℕ),
    (∀ C, IsDescribed n q D C → C ∈ 𝒞) ∧
      #𝒞 ≤ (n + 1) ^ (3 * (q / D) + 1) + (n + 1) ^ (2 * ⌈3 * √(q : ℝ)⌉₊ + 1) := by
  classical
  obtain ⟨𝒞, h1, h2⟩ := exists_unionSpectra n (q / D)
  refine ⟨𝒞 ∪ (range (n + 1) ×ˢ fewValues n ⌈3 * √(q : ℝ)⌉₊).image
    fun p => {k | ∃ x ∈ subsetSums p.2, k + x = p.1}, ?_, ?_⟩
  · rintro C (⟨c, h, P, h3, hh, hc, hP, rfl⟩ | ⟨h, M, hh, hpos, hM, hsum, rfl⟩)
    · refine mem_union_left _ (h1 ⟨c, h, P, h3, hh, hc, ?_, rfl⟩)
      exact (Nat.le_div_iff_mul_le (by positivity)).2 hP
    · refine mem_union_right _ (mem_image.2 ⟨(h, M), ?_, rfl⟩)
      rw [mem_product, mem_range]
      exact ⟨by omega, mem_fewValues hpos (show M.sum ≤ n by omega) hM⟩
  · refine (card_union_le _ _).trans (Nat.add_le_add h2 (card_image_le.trans ?_))
    rw [card_product, card_range, pow_succ']
    exact Nat.mul_le_mul_left _ (card_fewValues _ _)

/-- There are few certificates. -/
lemma exists_certificates (n q L : ℕ) (hL : 1 ≤ L) : ∃ 𝒞 : Finset (Set ℕ),
    (∀ C, IsCertificate n q L C → C ∈ 𝒞) ∧
      #𝒞 ≤ (n + 1) ^ (3 * (q / L ^ 2) + 1) + (n + 1) ^ (2 * ⌈3 * √(q : ℝ)⌉₊ + 1) :=
  exists_descriptions n q (L ^ 2) (Nat.one_le_pow _ _ hL)

/-! ### Two counting lemmas for binary strings -/

/-- Few sets with many elements have few supersets. -/
lemma card_supersets {U : Finset ℕ} {𝒮 𝒞 : Finset (Finset ℕ)} {q : ℕ} (hS : ∀ S ∈ 𝒮, S ⊆ U)
    (hC : ∀ S ∈ 𝒮, ∃ C ∈ 𝒞, C ⊆ S ∧ q ≤ #C) : #𝒮 ≤ #𝒞 * 2 ^ (#U - q) := by
  classical
  have h1 : 𝒮 ⊆ (𝒞.filter fun C => C ⊆ U ∧ q ≤ #C).biUnion fun C => Icc C U := by
    intro S hS'
    obtain ⟨C, h2, h3, h4⟩ := hC S hS'
    exact mem_biUnion.2 ⟨C, mem_filter.2 ⟨h2, h3.trans (hS S hS'), h4⟩, mem_Icc.2 ⟨h3, hS S hS'⟩⟩
  refine (card_le_card h1).trans ((card_biUnion_le_card_mul _ _ _ fun C hC => ?_).trans
    (Nat.mul_le_mul_right _ (card_filter_le _ _)))
  obtain ⟨-, h2, h3⟩ := mem_filter.1 hC
  rw [card_Icc_finset h2]
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

/-- Subsets that avoid one pattern on each of several disjoint blocks. -/
lemma card_avoiding {ι : Type*} [DecidableEq ι] (I : Finset ι) (b : ι → Finset ℕ)
    (pat : ι → Finset ℕ) {w : ℕ} (hpat : ∀ i ∈ I, pat i ⊆ b i) (hw : ∀ i ∈ I, #(b i) = w)
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (b i) (b j)) :
    ∀ U : Finset ℕ, (∀ i ∈ I, b i ⊆ U) →
      #(U.powerset.filter fun S => ∀ i ∈ I, S ∩ b i ≠ pat i) * 2 ^ (w * #I) ≤
        2 ^ #U * (2 ^ w - 1) ^ #I := by
  induction I using Finset.induction_on with
  | empty => intro U _; simp
  | insert i I hi ih =>
    intro U hU
    have hm : ∀ {j}, j ∈ I → j ∈ insert i I := fun h => mem_insert_of_mem h
    have hi' := mem_insert_self i I
    have hbi := hU i hi'
    have h1 := ih (fun j hj => hpat j (hm hj)) (fun j hj => hw j (hm hj))
      (fun j hj k hk => hd j (hm hj) k (hm hk)) (U \ b i) fun j hj x hx => mem_sdiff.2
        ⟨hU j (hm hj) hx, disjoint_left.1 (hd j (hm hj) i hi' fun h => hi (h ▸ hj)) hx⟩
    set 𝒜 := (U \ b i).powerset.filter fun S => ∀ j ∈ I, S ∩ b j ≠ pat j with h𝒜
    have h2 : #(U.powerset.filter fun S => ∀ j ∈ insert i I, S ∩ b j ≠ pat j) ≤
        #𝒜 * (2 ^ w - 1) := by
      have h3 : #((b i).powerset.erase (pat i)) = 2 ^ w - 1 := by
        rw [card_erase_of_mem (mem_powerset.2 (hpat i hi')), card_powerset, hw i hi']
      rw [← h3, ← card_product]
      refine card_le_card_of_injOn (fun S => (S \ b i, S ∩ b i)) (fun S hS => ?_) ?_
      · obtain ⟨h4, h5⟩ := mem_filter.1 hS
        rw [mem_powerset] at h4
        refine mem_coe.2 (mem_product.2 ⟨mem_filter.2 ⟨mem_powerset.2 (sdiff_subset_sdiff h4 subset_rfl),
          fun j hj => ?_⟩, mem_erase.2 ⟨h5 i hi', mem_powerset.2 inter_subset_right⟩⟩)
        have h6 := hd j (hm hj) i hi' fun h => hi (h ▸ hj)
        have h7 : (S \ b i) ∩ b j = S ∩ b j := by
          ext x
          simp only [mem_inter, mem_sdiff]
          exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, disjoint_left.1 h6 h.2⟩, h.2⟩⟩
        simp only [h7]
        exact h5 j (hm hj)
      · intro S _ S' _ h4
        simp only [Prod.mk.injEq] at h4
        rw [← sdiff_union_inter S (b i), ← sdiff_union_inter S' (b i), h4.1, h4.2]
    have h3 : #(U \ b i) + w = #U := by
      rw [← hw i hi']; exact card_sdiff_add_card_eq_card hbi
    rw [card_insert_of_notMem hi]
    calc _ ≤ #𝒜 * (2 ^ w - 1) * 2 ^ (w * (#I + 1)) := Nat.mul_le_mul_right _ h2
      _ = (#𝒜 * 2 ^ (w * #I)) * 2 ^ w * (2 ^ w - 1) := by rw [Nat.mul_add, pow_add]; ring
      _ ≤ 2 ^ #(U \ b i) * (2 ^ w - 1) ^ #I * 2 ^ w * (2 ^ w - 1) := by gcongr
      _ = _ := by rw [← h3, pow_add]; ring

end Erdos84CycleSets
