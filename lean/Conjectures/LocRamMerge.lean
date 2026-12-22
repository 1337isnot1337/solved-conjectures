import Conjectures.LocRamDetect
import Conjectures.LocRamIndex

/-!
# Merging four cliques

If any short lists in enough branches contain four that are joined completely in
colour `c`, then any cliques of order `a` in enough branches contain a clique of
almost four times that order.
-/

namespace LocRam

open Finset

variable {T : ℕ}

/-- All pairs in `S` have colour `c` after `n` levels. -/
def Mono (n : ℕ) (x : Coin T → Bool) (c : Bool) (S : Finset (Leaf T)) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a ≠ b → col n x a b = c

instance (n : ℕ) (x : Coin T → Bool) (c : Bool) (S : Finset (Leaf T)) :
    Decidable (Mono n x c S) := by unfold Mono; infer_instance

theorem Mono.subset {n : ℕ} {x : Coin T → Bool} {c : Bool} {S S' : Finset (Leaf T)}
    (h : Mono n x c S) (hs : S' ⊆ S) : Mono n x c S' :=
  fun a ha b hb => h a (hs ha) b (hs hb)

/-- A list of `h` leaves in each of `q` distinct branches at depth `j+1`. -/
def Lists (T j q h : ℕ) (g : Fin q → Fin h → Leaf T) : Prop :=
  (∀ i k l, pre (j+1) (g i k) = pre (j+1) (g i l)) ∧
    ∀ i i' k l, pre (j+1) (g i k) = pre (j+1) (g i' l) → i = i'

/-- Test all pairs between two lists. -/
def Lists.full {j q h : ℕ} {g : Fin q → Fin (h+1) → Leaf T} (hg : Lists T j q (h+1) g) :
    Tests T j ((h+1)^2) (Fin q) where
  branch i := g i 0
  inj i i' h := hg.2 i i' 0 0 h
  rel i i' := univ.image fun k : Fin (h+1) × Fin (h+1) => (g i k.1, g i' k.2)
  mem i i' r hr := by
    obtain ⟨k, -, rfl⟩ := mem_image.mp hr
    exact ⟨hg.1 _ _ _, hg.1 _ _ _⟩
  symm i i' r hr := by
    obtain ⟨k, -, rfl⟩ := mem_image.mp hr
    exact mem_image.mpr ⟨k.swap, mem_univ _, rfl⟩
  card i i' := card_image_le.trans (by simp [Fintype.card_prod, sq])

/-- Test the pairs in equal positions of two lists. -/
def Lists.diag {j q h : ℕ} {g : Fin q → Fin (h+1) → Leaf T} (hg : Lists T j q (h+1) g) :
    Tests T j (h+1) (Fin q) where
  branch i := g i 0
  inj i i' h := hg.2 i i' 0 0 h
  rel i i' := univ.image fun k : Fin (h+1) => (g i k, g i' k)
  mem i i' r hr := by
    obtain ⟨k, -, rfl⟩ := mem_image.mp hr
    exact ⟨hg.1 _ _ _, hg.1 _ _ _⟩
  symm i i' r hr := by
    obtain ⟨k, -, rfl⟩ := mem_image.mp hr
    exact mem_image.mpr ⟨k, mem_univ _, rfl⟩
  card i i' := card_image_le.trans (by simp)

/-- Among any lists in `q` branches at level `j`, four are joined completely. -/
def FourGood (x : Coin T → Bool) (n j q h : ℕ) (c : Bool) : Prop :=
  ∀ g : Fin q → Fin (h+1) → Leaf T, Lists T j q (h+1) g →
    ∃ Q : Finset (Fin q), #Q = 4 ∧ ∀ i ∈ Q, ∀ i' ∈ Q, i ≠ i' → ∀ k l, col n x (g i k) (g i' l) = c

theorem noFour_eq_zero {j q h n : ℕ} {g : Fin q → Fin (h+1) → Leaf T}
    (hg : Lists T j q (h+1) g) {c : Bool} {x : Coin T → Bool}
    (h0 : noFour (fun e => hg.full.joined n c e x) = 0) :
    ∃ Q : Finset (Fin q), #Q = 4 ∧
      ∀ i ∈ Q, ∀ i' ∈ Q, i ≠ i' → ∀ k l, col n x (g i k) (g i' l) = c := by
  unfold noFour at h0
  split_ifs at h0 with h1
  · exact absurd h0 one_ne_zero
  push Not at h1
  obtain ⟨Q, hQ, h1⟩ := h1
  refine ⟨Q, (mem_powersetCard.mp hQ).2, fun i hi i' hi' hne k l => ?_⟩
  have h2 := h1 {i, i'} (mem_powersetCard.mpr
    ⟨insert_subset hi (singleton_subset_iff.mpr hi'), card_pair hne⟩)
  exact hg.full.of_joined hne (Bool.eq_true_of_not_eq_false h2) (g i k, g i' l) (mem_image.mpr ⟨(k, l), mem_univ _, rfl⟩)

/-- Every nonempty set of bounded size is the image of a list. -/
theorem exists_list {V : Type*} [DecidableEq V] {W : Finset V} {h : ℕ} (hW : #W ≤ h) (v : V) :
    ∃ g : Fin (h+1) → V, (∀ k, g k ∈ insert v W) ∧ ∀ w ∈ W, ∃ k, g k = w := by
  let e := W.equivFin
  refine ⟨fun k => if hk : k.1 < #W then (e.symm ⟨k.1, hk⟩).1 else v, fun k => ?_, fun w hw => ?_⟩
  · dsimp only; split_ifs with hk
    · exact mem_insert_of_mem (e.symm ⟨k.1, hk⟩).2
    · exact mem_insert_self _ _
  · have := (e ⟨w, hw⟩).2
    refine ⟨⟨(e ⟨w, hw⟩).1, by omega⟩, ?_⟩
    simp [this]

theorem four_merge {n j q h a m s : ℕ} {c : Bool} {x : Coin T → Bool}
    (hgood : FourGood x n j q h c) (b : Fin q → Leaf T)
    (hb : ∀ i i', pre (j+1) (b i) = pre (j+1) (b i') → i = i') (A : Fin q → Finset (Leaf T))
    (hA : ∀ i, #(A i) = a ∧ Mono n x c (A i) ∧ ∀ v ∈ A i, pre (j+1) v = pre (j+1) (b i))
    {z : ℝ} (z0 : 0 ≤ z) (z1 : z ≤ 1)
    (hz : q*(Real.exp (z*a)/2^(h+1))+(q:ℝ)^2*Real.exp (-(z^2*(m+1 : ℕ))) < 1)
    (hs : s+24*m ≤ 4*a) :
    ∃ S ⊆ univ.biUnion A, #S = s ∧ Mono n x c S := by
  let bad (u v : Leaf T) : Prop := col n x u v ≠ c
  choose M hM hMc using fun i i' => exists_max_matching bad (A i) (A i')
  obtain ⟨W, hW, hd⟩ := detect A (m := m+1) (h := h) (fun i => (hA i).1.le) M hM z0 z1
    (by simpa using hz)
  choose g hg1 hg2 using fun i => exists_list (hW i).2 (b i)
  have hgp (i k) : pre (j+1) (g i k) = pre (j+1) (b i) := by
    rcases mem_insert.mp (hg1 i k) with h | h
    · rw [h]
    · exact (hA i).2.2 _ ((hW i).1 h)
  obtain ⟨Q, hQ, hj⟩ := hgood g ⟨fun i k l => by rw [hgp, hgp], fun i i' k l h => by
    rw [hgp, hgp] at h; exact hb _ _ h⟩
  have small (i) (hi : i ∈ Q) (i') (hi' : i' ∈ Q) (hne : i ≠ i') : #(M i i') ≤ m := by
    by_contra! hl
    obtain ⟨r, hr, h1, h2⟩ := hd i i' hne hl
    obtain ⟨k, hk⟩ := hg2 i _ h1
    obtain ⟨l, hl⟩ := hg2 i' _ h2
    exact (hM i i').isBad r hr (hk ▸ hl ▸ hj i hi i' hi' hne k l)
  let cut (i : Fin q) : Finset (Leaf T) :=
    (Q.erase i).biUnion fun i' => (M i i').image Prod.fst ∪ (M i' i).image Prod.snd
  have hcut (i) (hi : i ∈ Q) : #(cut i) ≤ 6*m := by
    refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ (2*m) fun i' hi' => ?_).trans ?_)
    · have hi2 := mem_erase.mp hi'
      refine (card_union_le _ _).trans ?_
      have := (card_image_le (f := Prod.fst)).trans (small i hi i' hi2.2 hi2.1.symm)
      have := (card_image_le (f := Prod.snd)).trans (small i' hi2.2 i hi hi2.1)
      omega
    · rw [card_erase_of_mem hi, hQ, smul_eq_mul]; omega
  let U := Q.biUnion fun i => A i \ cut i
  have hU : s ≤ #U := by
    have hdis : ∀ i ∈ Q, ∀ i' ∈ Q, i ≠ i' → Disjoint (A i \ cut i) (A i' \ cut i') := by
      intro i _ i' _ hne
      rw [disjoint_left]
      intro v hv hv'
      have h1 := (hA i).2.2 v (mem_sdiff.mp hv).1
      have h2 := (hA i').2.2 v (mem_sdiff.mp hv').1
      exact hne (hb _ _ (h1.symm.trans h2))
    rw [card_biUnion hdis]
    have h1 : ∀ i ∈ Q, a-6*m ≤ #(A i \ cut i) := fun i hi => by
      have h2 := le_card_sdiff (cut i) (A i)
      have := hcut i hi
      have := (hA i).1
      omega
    have h2 := card_nsmul_le_sum Q _ _ h1
    rw [hQ, smul_eq_mul] at h2
    omega
  have hUm : Mono n x c U := by
    intro u hu v hv huv
    obtain ⟨i, hi, hu⟩ := mem_biUnion.mp hu
    obtain ⟨i', hi', hv⟩ := mem_biUnion.mp hv
    obtain ⟨hu, hu'⟩ := mem_sdiff.mp hu
    obtain ⟨hv, hv'⟩ := mem_sdiff.mp hv
    by_cases hne : i = i'
    · subst hne; exact (hA i).2.1 u hu v hv huv
    · by_contra hc
      rcases hMc i i' u hu v hv hc with h | h
      · exact hu' (mem_biUnion.mpr ⟨i', mem_erase.mpr ⟨fun h => hne h.symm, hi'⟩,
          mem_union_left _ h⟩)
      · exact hv' (mem_biUnion.mpr ⟨i, mem_erase.mpr ⟨hne, hi⟩, mem_union_right _ h⟩)
  obtain ⟨S, hS, hSc⟩ := exists_subset_card_eq hU
  refine ⟨S, hS.trans fun v hv => ?_, hSc, hUm.subset hS⟩
  obtain ⟨i, _, hv⟩ := mem_biUnion.mp hv
  exact mem_biUnion.mpr ⟨i, mem_univ _, (mem_sdiff.mp hv).1⟩

end LocRam
