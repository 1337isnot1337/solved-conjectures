import Mathlib.Combinatorics.Matroid.Rank.ENat
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Threshold families, matchings and their sizes

Shared definitions for the Erdős matching bound on matroid bases, covers and chains.
-/

namespace MatroidBasisMatching

open Finset

/-- The `r`-sets of the finite set `V` that contain at least `t` elements of the core `U`. -/
def Thr {V : Type*} [Fintype V] [DecidableEq V] (r t : ℕ) (U : Finset V) : Finset (Finset V) :=
  {B ∈ powersetCard r univ | t ≤ #(B ∩ U)}

/-- `F` has `p` pairwise disjoint members, listed as `f 0, …, f (p - 1)`. -/
def HasMatching {V : Type*} (F : Finset (Finset V)) (p : ℕ) : Prop :=
  ∃ f : Fin p → Finset V, (∀ i, f i ∈ F) ∧ Pairwise fun i j => Disjoint (f i) (f j)

/-- The families `F i` have pairwise disjoint representatives, one from each. -/
def HasRainbow {V ι : Type*} (F : ι → Finset (Finset V)) : Prop :=
  ∃ f : ι → Finset V, (∀ i, f i ∈ F i) ∧ Pairwise fun i j => Disjoint (f i) (f j)

open scoped Classical in
/-- The family of bases of a matroid on a finite type, as a finset of finsets. -/
noncomputable def basisFamily {V : Type*} [Fintype V] (M : Matroid V) : Finset (Finset V) :=
  {B | M.IsBase (B : Set V)}

/-- The number of `r`-subsets of an `n`-set with at least `t` elements in a fixed `m`-subset. -/
def thrCount (n m r t : ℕ) : ℕ := ∑ j ∈ Icc t r, m.choose j * (n - m).choose (r - j)

/-- The written `F_t(n)`: the size of the threshold family with core size `p * t - 1`. -/
def F (p r t n : ℕ) : ℕ := thrCount n (p * t - 1) r t

/-- The larger of the clique and star sizes, for forbidden matching size `p`.
The star term is the written `C(n, r) - C(n - p + 1, r)`. -/
def emcBound (n r p : ℕ) : ℕ :=
  max ((p * r - 1).choose r) (n.choose r - (n + 1 - p).choose r)

section Counting

variable {V : Type*} [DecidableEq V]

lemma card_split (X U : Finset V) (hU : U ⊆ X) (r j : ℕ) (hj : j ≤ r) :
    #{B ∈ powersetCard r X | #(B ∩ U) = j} = (#U).choose j * (#X - #U).choose (r - j) := by
  rw [← card_sdiff_of_subset hU, ← card_powersetCard, ← card_powersetCard, ← card_product]
  refine card_nbij' (fun B => (B ∩ U, B \ U)) (fun P => P.1 ∪ P.2) ?_ ?_ ?_ ?_
  · intro B hB
    simp only [coe_filter, mem_powersetCard, Set.mem_ofPred_eq] at hB
    have := card_inter_add_card_sdiff B U
    simp only [coe_product, Set.mem_prod, mem_coe, mem_powersetCard]
    exact ⟨⟨inter_subset_right, hB.2⟩, sdiff_subset_sdiff hB.1.1 subset_rfl, by omega⟩
  · rintro ⟨P, Q⟩ h
    simp only [coe_product, Set.mem_prod, mem_coe, mem_powersetCard] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    have hd : Disjoint P Q := by
      rw [disjoint_left]; intro x hx hx'
      exact (mem_sdiff.1 (h3 hx')).2 (h1 hx)
    have he : (P ∪ Q) ∩ U = P := by
      ext x
      have a := @h1 x
      have b := @h3 x
      simp only [mem_sdiff] at b
      simp only [mem_inter, mem_union]; tauto
    simp only [coe_filter, mem_powersetCard, Set.mem_ofPred_eq, he]
    refine ⟨⟨union_subset (h1.trans hU) (h3.trans sdiff_subset), ?_⟩, h2⟩
    rw [card_union_of_disjoint hd]; omega
  · intro B _
    simp only
    ext x; simp only [mem_union, mem_inter, mem_sdiff]; tauto
  · rintro ⟨P, Q⟩ h
    simp only [coe_product, Set.mem_prod, mem_coe, mem_powersetCard] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    have a := fun x => @h1 x
    have b := fun x => @h3 x
    simp only [mem_sdiff] at b
    simp only [Prod.mk.injEq]
    constructor <;> ext x <;> simp only [mem_inter, mem_union, mem_sdiff] <;>
      have a := a x <;> have b := b x <;> tauto

/-- Size of a threshold family inside a set `X`. -/
lemma card_thr (X U : Finset V) (hU : U ⊆ X) (r t : ℕ) :
    #{B ∈ powersetCard r X | t ≤ #(B ∩ U)} = thrCount #X #U r t := by
  rw [thrCount, card_eq_sum_card_fiberwise (f := fun B => #(B ∩ U)) (t := Icc t r)]
  · refine sum_congr rfl fun j hj => ?_
    rw [mem_Icc] at hj
    rw [← card_split X U hU r j hj.2, filter_filter]
    congr 1
    ext B; simp only [mem_filter]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by omega, h2⟩
  · intro B hB
    simp only [coe_filter, mem_powersetCard, Set.mem_ofPred_eq] at hB
    simp only [coe_Icc, Set.mem_Icc]
    exact ⟨hB.2, (card_le_card inter_subset_left).trans hB.1.2.le⟩

variable [Fintype V]

lemma mem_Thr {r t : ℕ} {U B : Finset V} : B ∈ Thr r t U ↔ #B = r ∧ t ≤ #(B ∩ U) := by
  simp [Thr, mem_powersetCard]

theorem card_Thr (r t : ℕ) (U : Finset V) :
    #(Thr r t U) = thrCount (Fintype.card V) #U r t := card_thr univ U (subset_univ _) r t

lemma Thr_mono_core {r t : ℕ} {U W : Finset V} (h : U ⊆ W) : Thr r t U ⊆ Thr r t W := by
  intro B hB
  rw [mem_Thr] at *
  exact ⟨hB.1, hB.2.trans (card_le_card (inter_subset_inter_left h))⟩

omit [DecidableEq V] in
lemma mem_basisFamily {M : Matroid V} {B : Finset V} :
    B ∈ basisFamily M ↔ M.IsBase (B : Set V) := by
  classical
  simp [basisFamily]

omit [DecidableEq V] in
lemma basis_card {M : Matroid V} {r : ℕ} (hM : M.eRank = r) {B : Finset V}
    (hB : B ∈ basisFamily M) : #B = r := by
  have := (mem_basisFamily.1 hB).encard_eq_eRank
  rw [hM, Set.encard_coe_eq_coe_finsetCard] at this
  exact_mod_cast this

/-- Any matching in a threshold family has size at most `#U / t`. -/
theorem HasMatching.mul_le {r t k : ℕ} {U : Finset V} (h : HasMatching (Thr r t U) k) :
    k * t ≤ #U := by
  obtain ⟨f, hf, hd⟩ := h
  calc k * t = ∑ _i : Fin k, t := by simp
    _ ≤ ∑ i, #(f i ∩ U) := sum_le_sum fun i _ => (mem_Thr.1 (hf i)).2
    _ = #(univ.biUnion fun i => f i ∩ U) := by
        rw [card_biUnion]
        intro i _ j _ hij
        exact (hd hij).mono inter_subset_left inter_subset_left
    _ ≤ #U := card_le_card (by
        intro x hx
        simp only [mem_biUnion, mem_inter] at hx
        obtain ⟨_, _, _, h⟩ := hx; exact h)

/-- Representatives of threshold families with a common core use `∑ t i` core elements. -/
theorem HasRainbow.sum_le {ι : Type*} [Fintype ι] {r t : ι → ℕ} {U : Finset V}
    (h : HasRainbow fun i => Thr (r i) (t i) U) : ∑ i, t i ≤ #U := by
  classical
  obtain ⟨f, hf, hd⟩ := h
  calc ∑ i, t i ≤ ∑ i, #(f i ∩ U) := sum_le_sum fun i _ => (mem_Thr.1 (hf i)).2
    _ = #(univ.biUnion fun i => f i ∩ U) := by
        rw [card_biUnion]
        intro i _ j _ hij
        exact (hd hij).mono inter_subset_left inter_subset_left
    _ ≤ #U := card_le_card (by
        intro x hx
        simp only [mem_biUnion, mem_inter] at hx
        obtain ⟨_, _, _, h⟩ := hx; exact h)

end Counting

lemma HasMatching.mono {V : Type*} {A B : Finset (Finset V)} (h : A ⊆ B) {p : ℕ}
    (hA : HasMatching A p) : HasMatching B p := by
  obtain ⟨f, hf, hd⟩ := hA; exact ⟨f, fun i => h (hf i), hd⟩

lemma HasMatching.le {V : Type*} {A : Finset (Finset V)} {p q : ℕ} (h : q ≤ p)
    (hA : HasMatching A p) : HasMatching A q := by
  obtain ⟨f, hf, hd⟩ := hA
  exact ⟨fun i => f (Fin.castLE h i), fun i => hf _, fun i j hij => hd (by simpa using hij)⟩

section Numbers

lemma exists_core {n m : ℕ} (h : m ≤ n) : ∃ U : Finset (Fin n), #U = m := by
  obtain ⟨U, -, hU⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (by simpa using h)
  exact ⟨U, hU⟩

theorem thrCount_mono_core {n m m' r t : ℕ} (h : m ≤ m') (h' : m' ≤ n) :
    thrCount n m r t ≤ thrCount n m' r t := by
  obtain ⟨W, hW⟩ := exists_core h'
  obtain ⟨U, hU, hUm⟩ := exists_subset_card_eq (s := W) (by omega : m ≤ #W)
  have := card_le_card (Thr_mono_core (r := r) (t := t) hU)
  simpa [card_Thr, hW, hUm] using this

theorem thrCount_mono_ground {n n' m r t : ℕ} (h : n ≤ n') :
    thrCount n m r t ≤ thrCount n' m r t :=
  sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (by omega))

/-- The sets missing an `m`-set plus those meeting it. -/
theorem thrCount_one {n m r : ℕ} (h : m ≤ n) :
    thrCount n m r 1 + (n - m).choose r = n.choose r := by
  have hv := Nat.add_choose_eq m (n - m) r
  rw [Nat.add_sub_cancel' h, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ'] at hv
  rw [hv, thrCount]
  simp only [Nat.choose_zero_right, one_mul, Nat.sub_zero]
  congr 1
  refine (sum_nbij' (fun j => j + 1) (fun j => j - 1) ?_ ?_ ?_ ?_ ?_).symm <;>
    intro j hj <;> simp only [mem_range, mem_Icc] at * <;> omega

theorem F_one {p r n : ℕ} (hp : 1 ≤ p) (hr : 1 ≤ r) (hn : p * r - 1 ≤ n) :
    F p r 1 n = n.choose r - (n + 1 - p).choose r := by
  have h1 : p ≤ p * r := Nat.le_mul_of_pos_right p hr
  have h := thrCount_one (n := n) (m := p * 1 - 1) (r := r) (by omega)
  rw [show n - (p * 1 - 1) = n + 1 - p by omega] at h
  rw [F]; omega

theorem F_self (p r n : ℕ) : F p r r n = (p * r - 1).choose r := by
  simp [F, thrCount]

theorem emcBound_eq {p r n : ℕ} (hp : 1 ≤ p) (hr : 1 ≤ r) (hn : p * r - 1 ≤ n) :
    emcBound n r p = max (F p r r n) (F p r 1 n) := by
  rw [emcBound, F_self, F_one hp hr hn]

theorem F_mono {p r t n n' : ℕ} (h : n ≤ n') : F p r t n ≤ F p r t n' := thrCount_mono_ground h

end Numbers

end MatroidBasisMatching
