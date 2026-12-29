import Conjectures.HegartyEssentialSubsets.Witness
import Mathlib.Data.Sym.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Max

/-!
# The finite core of the upper estimate

`proof.md`, sections "How many sets can overlap?" and "The disjoint part":

* `disjoint_cost`: for pairwise disjoint essential sets of size at most `k` with witness
  primes `p > k`, the diameters add: `∑ D_k(p) ≤ h - 1`;
* `prod_le_choose`: for any finite family with distinct witness primes and union of size
  `m`, the product of the primes is at most `binom(h - 1 + m, m)`;
* `factorial_le_prod`: `b! ≤ ∏ p` for `b` distinct primes;
* `overlap_bound`: if every member of a family of sets of size at most `k` meets another
  member, then `2 m + b ≤ 2 k b`, i.e. `m ≤ (k - 1/2) b`;
* `essential_family_bound`: the combination for an arbitrary finite family of essential
  sets of size at most `k`.
-/

namespace HegartyEssentialSubsets

open Multiset

/-- Some residue needs at least `D_k(N)` terms of a set of at most `k` nonzero residues. -/
theorem exists_far {N k : ℕ} (hkN : k < N) (S : Finset (ZMod N)) (hS : S.card ≤ k)
    (h0 : (0 : ZMod N) ∉ S) :
    ∃ x : ZMod N, ∀ s : Multiset (ZMod N), (∀ a ∈ s, a ∈ S) → s.sum = x →
      minDiam k N ≤ card s := by
  classical
  have : NeZero N := ⟨by omega⟩
  by_contra H
  push Not at H
  have hcov : ∀ x : ZMod N, ∃ s : Multiset (ZMod N), card s ≤ minDiam k N - 1 ∧
      (∀ a ∈ s, a ∈ S) ∧ s.sum = x := by
    intro x
    obtain ⟨s, hs, hsx, hlt⟩ := H x
    exact ⟨s, by omega, hs, hsx⟩
  have hpos : 0 < minDiam k N := by
    obtain ⟨s, -, -, hlt⟩ := H 0
    omega
  have hsub : S ⊆ Finset.univ.erase 0 := fun a ha =>
    Finset.mem_erase.2 ⟨fun h => h0 (h ▸ ha), Finset.mem_univ a⟩
  have hcard : k ≤ (Finset.univ.erase (0 : ZMod N)).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    omega
  obtain ⟨T, hST, hT, hTk⟩ := Finset.exists_subsuperset_card_eq hsub hS hcard
  have hmem : minDiam k N - 1 ∈
      {t | ∃ S : Finset (ZMod N), S.card = k ∧ (0 : ZMod N) ∉ S ∧ CoversWithin S t} := by
    refine ⟨T, hTk, fun h => (Finset.mem_erase.1 (hT h)).1 rfl, fun x => ?_⟩
    obtain ⟨s, hs, hsS, hsx⟩ := hcov x
    exact ⟨s, hs, fun a ha => hST (hsS a ha), hsx⟩
  have : minDiam k N ≤ minDiam k N - 1 := Nat.sInf_le hmem
  omega

/-- For pairwise disjoint sets, the filtered parts of a multiset add up to the part in the
union. -/
theorem sum_card_filter_eq {ι : Type*} (I : Finset ι) (Y : ι → Finset ℕ)
    (hdisj : (↑I : Set ι).PairwiseDisjoint Y) (s : Multiset ℕ) [DecidableEq ι] :
    ∑ i ∈ I, card (s.filter (· ∈ Y i)) = card (s.filter (· ∈ I.biUnion Y)) := by
  induction I using Finset.induction_on with
  | empty => simp
  | insert j I hj ih =>
    rw [Finset.sum_insert hj, ih (hdisj.subset (by simp))]
    have hd : Disjoint (Y j) (I.biUnion Y) := by
      rw [Finset.disjoint_biUnion_right]
      intro i hi
      exact hdisj (by simp) (by simp [hi]) (fun h => hj (h ▸ hi))
    have h2 := Multiset.filter_add_filter (· ∈ Y j) (· ∈ I.biUnion Y) s
    have h3 : s.filter (fun a => a ∈ Y j ∧ a ∈ I.biUnion Y) = 0 :=
      Multiset.filter_eq_nil.2 (fun a _ ha => Finset.disjoint_left.1 hd ha.1 ha.2)
    rw [h3, add_zero] at h2
    rw [← Multiset.card_add, h2]
    congr 1
    apply Multiset.filter_congr
    intro a _
    simp [Finset.biUnion_insert]

/-- For pairwise disjoint sets, the filtered parts of a multiset have total size at most
the size of the multiset. -/
theorem sum_card_filter_le {ι : Type*} (I : Finset ι) (Y : ι → Finset ℕ)
    (hdisj : (↑I : Set ι).PairwiseDisjoint Y) (s : Multiset ℕ) :
    ∑ i ∈ I, card (s.filter (· ∈ Y i)) ≤ card s := by
  classical
  rw [sum_card_filter_eq I Y hdisj s]
  exact Multiset.card_le_card (Multiset.filter_le _ _)

/-- **Disjoint part.**  For pairwise disjoint sets with witnesses at distinct primes `p i`,
each of size at most `k < p i`, the minimum diameters add up to at most `h - 1`. -/
theorem disjoint_cost {ι : Type*} {A : Set ℕ} {h k : ℕ} (hA : OrderAtMost A h)
    (I : Finset ι) (Y : ι → Finset ℕ) (p r : ι → ℕ)
    (hw : ∀ i ∈ I, PrimeWitness A (Y i) (p i) (r i)) (hYA : ∀ i ∈ I, (↑(Y i) : Set ℕ) ⊆ A)
    (hinj : Set.InjOn p I) (hdisj : (↑I : Set ι).PairwiseDisjoint Y) (hk : ∀ i ∈ I, (Y i).card ≤ k ∧ k < p i) :
    ∑ i ∈ I, minDiam k (p i) ≤ h - 1 := by
  classical
  obtain ⟨a₀, ha₀A, ha₀U⟩ := (infinite_of_orderAtMost hA).exists_notMem_finset (I.biUnion Y)
  have ha₀Y : ∀ i ∈ I, a₀ ∉ Y i := fun i hi h => ha₀U (Finset.mem_biUnion.2 ⟨i, hi, h⟩)
  set f : (i : ι) → ℕ → ZMod (p i) := fun i y => (y : ZMod (p i)) - (a₀ : ZMod (p i))
  have hfar : ∀ i ∈ I, ∃ x : ℕ, ∀ s : Multiset (ZMod (p i)),
      (∀ a ∈ s, a ∈ (Y i).image (f i)) → s.sum = (x : ZMod (p i)) →
        minDiam k (p i) ≤ card s := by
    intro i hi
    have : NeZero (p i) := ⟨(hw i hi).1.ne_zero⟩
    have h0 : (0 : ZMod (p i)) ∉ (Y i).image (f i) := by
      intro h0
      obtain ⟨y, hy, hy0⟩ := Finset.mem_image.1 h0
      apply (hw i hi).2.2 y hy
      have : (y : ZMod (p i)) = a₀ := sub_eq_zero.1 hy0
      exact ((ZMod.natCast_eq_natCast_iff _ _ _).1 this).trans
        ((hw i hi).2.1 a₀ ⟨ha₀A, ha₀Y i hi⟩)
    obtain ⟨x, hx⟩ := exists_far (hk i hi).2 _ (Finset.card_image_le.trans (hk i hi).1) h0
    exact ⟨x.val, by simpa [ZMod.natCast_zmod_val] using hx⟩
  choose! x hx using hfar
  obtain ⟨s, hs, hsU, hsx⟩ := exists_rep_vector hA I Y p r hw hinj ha₀A ha₀Y x
  calc ∑ i ∈ I, minDiam k (p i) ≤ ∑ i ∈ I, card (s.filter (· ∈ Y i)) := by
        apply Finset.sum_le_sum
        intro i hi
        have hsplit := Multiset.filter_add_not (· ∈ Y i) s
        have hrest : ((s.filter (fun y => ¬ y ∈ Y i)).map (f i)).sum = 0 := by
          apply Multiset.sum_eq_zero
          intro z hz
          obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
          obtain ⟨hy1, hy2⟩ := Multiset.mem_filter.1 hy
          obtain ⟨j, hj, hyj⟩ := Finset.mem_biUnion.1 (hsU y hy1)
          have hyA : y ∈ A := hYA j hj hyj
          simp [f, cast_eq_of_witness (hw i hi) ⟨ha₀A, ha₀Y i hi⟩ ⟨hyA, hy2⟩]
        have := hsx i hi
        rw [← hsplit, Multiset.map_add, Multiset.sum_add, hrest, add_zero] at this
        have hle := hx i hi ((s.filter (· ∈ Y i)).map (f i)) (fun a ha => by
          obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 ha
          exact Finset.mem_image_of_mem _ (Multiset.mem_filter.1 hy).2) this
        simpa using hle
    _ ≤ card s := sum_card_filter_le I Y hdisj s
    _ ≤ h - 1 := hs

end HegartyEssentialSubsets
