import Conjectures.HornakGroupGraph
import Conjectures.HornakLargeSource
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Tactic

/-!
# The two conjectures of Horňák and Woźniak on decomposable star-like trees

A tree is arbitrarily vertex decomposable (AVD) if for every list of positive integers with sum
its order, its vertex set splits into connected sets of those sizes. This file proves

* `admissible_tripods`: for `2 ≤ a ≤ b ≤ c`, if the five tests hold for `(a,b,c)` at every index
  from 1 to `a+b-2`, then the tripod with arm orders `(a,b,c)` is AVD;
* `admissible_four_arms`: for `2 ≤ a ≤ b ≤ c`, if the five tests hold for `(a,b,c)` and for
  `(2,a,b,c)` at every index from 1 to `a+b-2`, then the four-arm tree with arm orders
  `(2,a,b,c)` is AVD;
* `avd_trees_with_prescribed_arm`: for `A ≥ 1` and `B` a positive multiple of
  `lcm(1,…,2A+1)`, the trees with arm lengths `(A,B,A+B+1)` and `(1,A,B,A+B+1)` are AVD.

Only tests 1, 2 and 5 are used (`avd_tripod_of_threeTests`, `avd_four_arms_of_threeTests`).

The written proof quotes from Barth and coauthors a reduction to parts of sizes `M-1` and `M` and
at most one smaller part. Here `pack_of_tests` proves what is needed from it, under tests 1, 2
and 5. A largest part `M` is reserved for the centre, and the other parts are packed in three bins,
the regular arms `a ≤ b ≤ c`. With an extra arm of length `lam` (0 or 1) that no part fits into,
the bins leave `M-1-lam` places unused.

* If no other part is `M` and some part is `x ≤ M-2`, replace the central part by `M-1` and `x`
  by `x+1`.
* If another part is `M` and there are two parts `z ≤ x ≤ M-2`, merge them when `x+z ≤ M`, and
  otherwise replace `x` and `M` by `x+1` and `M-1` (`Pack.balance`).

A packing of the new list gives one of the old list. The two balancing steps decrease the sum of
the squares of all parts and keep the number of parts; merging decreases that number. The
reduction stops at lists with only the sizes `M-1` and `M` (`regular_base`) or with one smaller
part and a further part `M` (`terminal_pack`). For `M < a` the modules on the exceptional
partition apply; if a part equals `a`, it fills the shortest regular arm and the rest goes in two
bins (`two_bins`); in the remaining cases all other parts are longer than `a`, apart possibly
from the small one, and a second balancing argument applies (`Pack.balance_large`, `large_pack`).

For four arms, a list with a part of size one has this part placed on the one-edge arm, and the
rest is a partition for the tripod. In all other lists every part is longer than that arm.

The graph realization of an assignment and the two arithmetic families are taken from the
`Hornak*` modules of this package.
-/

namespace HornakWozniakAVD

/-! ### Packing the noncentral parts -/

/-- The parts in `L` can be distributed among three bins of capacities `a`, `b` and `c`. -/
def Pack (a b c : ℕ) (L : Multiset ℕ) : Prop :=
  ∃ A B C : Multiset ℕ, L = A+B+C ∧ A.sum ≤ a ∧ B.sum ≤ b ∧ C.sum ≤ c

theorem Pack.swap_left {a b c : ℕ} {L : Multiset ℕ} (h : Pack a b c L) : Pack b a c L := by
  obtain ⟨A,B,C,rfl,hA,hB,hC⟩ := h
  exact ⟨B,A,C,by abel,hB,hA,hC⟩

theorem Pack.swap_right {a b c : ℕ} {L : Multiset ℕ} (h : Pack a b c L) : Pack a c b L := by
  obtain ⟨A,B,C,rfl,hA,hB,hC⟩ := h
  exact ⟨A,C,B,by abel,hA,hC,hB⟩

/-- Remove a given part from the bin containing it. -/
theorem cons_eq_add_three {x : ℕ} {R A B C : Multiset ℕ} (h : x ::ₘ R = A+B+C) :
    (∃ A', A = x ::ₘ A' ∧ R = A'+B+C) ∨ (∃ B', B = x ::ₘ B' ∧ R = A+B'+C) ∨
      (∃ C', C = x ::ₘ C' ∧ R = A+B+C') := by
  have hx : x ∈ A+B+C := h ▸ Multiset.mem_cons_self x R
  rcases Multiset.mem_add.mp hx with hx | hx
  · rcases Multiset.mem_add.mp hx with hx | hx
    · obtain ⟨A',rfl⟩ := Multiset.exists_cons_of_mem hx
      exact Or.inl ⟨A',rfl,by simpa only [Multiset.cons_add,Multiset.cons_inj_right] using h⟩
    · obtain ⟨B',rfl⟩ := Multiset.exists_cons_of_mem hx
      exact Or.inr (Or.inl ⟨B',rfl,by
        simpa only [Multiset.cons_add,Multiset.add_cons,Multiset.cons_inj_right] using h⟩)
  · obtain ⟨C',rfl⟩ := Multiset.exists_cons_of_mem hx
    exact Or.inr (Or.inr ⟨C',rfl,by simpa only [Multiset.add_cons,Multiset.cons_inj_right] using h⟩)

/-- Decreasing one part preserves a packing. -/
theorem Pack.decrease {a b c x y : ℕ} {R : Multiset ℕ} (h : Pack a b c (y ::ₘ R)) (hxy : x ≤ y) :
    Pack a b c (x ::ₘ R) := by
  obtain ⟨A,B,C,hL,hA,hB,hC⟩ := h
  rcases cons_eq_add_three hL with ⟨A',rfl,rfl⟩ | ⟨B',rfl,rfl⟩ | ⟨C',rfl,rfl⟩
  · rw [Multiset.sum_cons] at hA
    exact ⟨x ::ₘ A',B,C,by simp only [Multiset.cons_add],by rw [Multiset.sum_cons]; omega,hB,hC⟩
  · rw [Multiset.sum_cons] at hB
    exact ⟨A,x ::ₘ B',C,by simp only [Multiset.cons_add,Multiset.add_cons],hA,
      by rw [Multiset.sum_cons]; omega,hC⟩
  · rw [Multiset.sum_cons] at hC
    exact ⟨A,B,x ::ₘ C',by simp only [Multiset.add_cons],hA,hB,
      by rw [Multiset.sum_cons]; omega⟩

/-- Splitting one part into two preserves a packing. -/
theorem Pack.split {a b c x y : ℕ} {R : Multiset ℕ} (h : Pack a b c ((x+y) ::ₘ R)) :
    Pack a b c (x ::ₘ y ::ₘ R) := by
  obtain ⟨A,B,C,hL,hA,hB,hC⟩ := h
  rcases cons_eq_add_three hL with ⟨A',rfl,rfl⟩ | ⟨B',rfl,rfl⟩ | ⟨C',rfl,rfl⟩
  · rw [Multiset.sum_cons] at hA
    exact ⟨x ::ₘ y ::ₘ A',B,C,by simp only [Multiset.cons_add],
      by simp only [Multiset.sum_cons]; omega,hB,hC⟩
  · rw [Multiset.sum_cons] at hB
    exact ⟨A,x ::ₘ y ::ₘ B',C,by simp only [Multiset.cons_add,Multiset.add_cons],hA,
      by simp only [Multiset.sum_cons]; omega,hC⟩
  · rw [Multiset.sum_cons] at hC
    exact ⟨A,B,x ::ₘ y ::ₘ C',by simp only [Multiset.add_cons],hA,hB,
      by simp only [Multiset.sum_cons]; omega⟩

/-- The balancing transfer when `M-1` lies in the first bin and `x+1` in the second. Here `A`,
`B` and `C` are the contents of the bins without these two parts. -/
theorem balance_transfer_placed {a b c x z M : ℕ} {R A B C : Multiset ℕ}
    (hR : z ::ₘ R = A+B+C) (hA : A.sum+(M-1) ≤ a) (hB : B.sum+(x+1) ≤ b) (hC : C.sum ≤ c)
    (hzx : z ≤ x) (hxM : x+2 ≤ M) (hxz : M ≤ x+z)
    (hslack : x+M+z+R.sum+M ≤ a+b+c+2) :
    Pack a b c (x ::ₘ M ::ₘ z ::ₘ R) := by
  have hs := congrArg Multiset.sum hR
  simp only [Multiset.sum_cons,Multiset.sum_add] at hs
  by_cases hA' : A.sum+M ≤ a
  · rw [hR]
    exact ⟨M ::ₘ A,x ::ₘ B,C,by simp only [← Multiset.singleton_add]; abel,
      by rw [Multiset.sum_cons]; omega,by rw [Multiset.sum_cons]; omega,hC⟩
  by_cases hB' : B.sum+M ≤ b
  · rw [hR]
    exact ⟨x ::ₘ A,M ::ₘ B,C,by simp only [← Multiset.singleton_add]; abel,
      by rw [Multiset.sum_cons]; omega,by rw [Multiset.sum_cons]; omega,hC⟩
  rcases cons_eq_add_three hR with ⟨A',rfl,rfl⟩ | ⟨B',rfl,rfl⟩ | ⟨C',rfl,rfl⟩ <;>
    simp only [Multiset.sum_cons,Multiset.sum_add] at *
  · exact ⟨M ::ₘ A',x ::ₘ B,z ::ₘ C,by simp only [← Multiset.singleton_add]; abel,
      by rw [Multiset.sum_cons]; omega,by rw [Multiset.sum_cons]; omega,
      by rw [Multiset.sum_cons]; omega⟩
  · exact ⟨z ::ₘ A,M ::ₘ B',x ::ₘ C,by simp only [← Multiset.singleton_add]; abel,
      by rw [Multiset.sum_cons]; omega,by rw [Multiset.sum_cons]; omega,
      by rw [Multiset.sum_cons]; omega⟩
  · exact ⟨x ::ₘ A,z ::ₘ B,M ::ₘ C',by simp only [← Multiset.singleton_add]; abel,
      by rw [Multiset.sum_cons]; omega,by rw [Multiset.sum_cons]; omega,
      by rw [Multiset.sum_cons]; omega⟩

/-- The balancing transfer when `M-1` lies in the first bin. -/
theorem balance_transfer_first {a b c x z M : ℕ} {R A B C : Multiset ℕ}
    (hR : (x+1) ::ₘ z ::ₘ R = A+B+C) (hA : A.sum+(M-1) ≤ a) (hB : B.sum ≤ b) (hC : C.sum ≤ c)
    (hzx : z ≤ x) (hxM : x+2 ≤ M) (hxz : M ≤ x+z)
    (hslack : x+M+z+R.sum+M ≤ a+b+c+2) :
    Pack a b c (x ::ₘ M ::ₘ z ::ₘ R) := by
  rcases cons_eq_add_three hR with ⟨A',rfl,h⟩ | ⟨B',rfl,h⟩ | ⟨C',rfl,h⟩
  · rw [Multiset.sum_cons] at hA
    rw [h]
    exact ⟨x ::ₘ M ::ₘ A',B,C,by simp only [Multiset.cons_add],
      by simp only [Multiset.sum_cons]; omega,hB,hC⟩
  · rw [Multiset.sum_cons] at hB
    exact balance_transfer_placed h hA (by omega) hC hzx hxM hxz hslack
  · rw [Multiset.sum_cons] at hC
    have h' : z ::ₘ R = A+C'+B := by rw [h]; abel
    exact (balance_transfer_placed h' hA (by omega) hB hzx hxM hxz (by omega)).swap_right

/-- **The balancing transfer.** Let `z ≤ x ≤ M-2` with `M ≤ x+z`, and let the three bins leave
at least `M-2` unused places. If the parts can be packed after `x` and `M` have been moved
one step towards each other, then they can be packed. -/
theorem Pack.balance {a b c x z M : ℕ} {R : Multiset ℕ}
    (h : Pack a b c ((x+1) ::ₘ (M-1) ::ₘ z ::ₘ R))
    (hzx : z ≤ x) (hxM : x+2 ≤ M) (hxz : M ≤ x+z)
    (hslack : x+M+z+R.sum+M ≤ a+b+c+2) :
    Pack a b c (x ::ₘ M ::ₘ z ::ₘ R) := by
  rw [Multiset.cons_swap] at h
  obtain ⟨A,B,C,hL,hA,hB,hC⟩ := h
  rcases cons_eq_add_three hL with ⟨A',rfl,h⟩ | ⟨B',rfl,h⟩ | ⟨C',rfl,h⟩
  · rw [Multiset.sum_cons] at hA
    exact balance_transfer_first h (by omega) hB hC hzx hxM hxz hslack
  · rw [Multiset.sum_cons] at hB
    have h' : (x+1) ::ₘ z ::ₘ R = B'+A+C := by rw [h]; abel
    exact (balance_transfer_first h' (by omega) hA hC hzx hxM hxz (by omega)).swap_left
  · rw [Multiset.sum_cons] at hC
    have h' : (x+1) ::ₘ z ::ₘ R = C'+A+B := by rw [h]; abel
    exact (balance_transfer_first h' (by omega) hA hB hzx hxM hxz (by omega)).swap_left.swap_right

/-- If every part is longer than the first bin, that bin is empty. -/
theorem Pack.two_of_large {a b c : ℕ} {L : Multiset ℕ} (h : Pack a b c L)
    (hL : ∀ y ∈ L, a < y) : ∃ B C : Multiset ℕ, L = B+C ∧ B.sum ≤ b ∧ C.sum ≤ c := by
  obtain ⟨A,B,C,rfl,hA,hB,hC⟩ := h
  have hA0 : A = 0 := by
    apply Multiset.eq_zero_of_forall_notMem
    intro y hy
    have h1 := hL y (by simp [hy])
    have h2 := Multiset.le_sum_of_mem hy
    omega
  subst hA0
  exact ⟨B,C,by simp,hB,hC⟩

/-- The two-bin balancing transfer when `M-1` lies in the first of the two bins. -/
theorem large_transfer_first {a b c x M : ℕ} {R B C : Multiset ℕ}
    (hR : (x+1) ::ₘ R = B+C) (hB : B.sum+(M-1) ≤ b) (hC : C.sum ≤ c)
    (hxM : x+2 ≤ M) (hslack : M+R.sum+M ≤ b+c+1) :
    Pack a b c (x ::ₘ M ::ₘ R) := by
  have hR' : (x+1) ::ₘ R = 0+B+C := by simpa using hR
  have hs := congrArg Multiset.sum hR
  simp only [Multiset.sum_cons,Multiset.sum_add] at hs
  rcases cons_eq_add_three hR' with ⟨A',h0,-⟩ | ⟨B',rfl,rfl⟩ | ⟨C',rfl,rfl⟩
  · exact absurd h0.symm (Multiset.cons_ne_zero)
  · rw [Multiset.sum_cons] at hB
    exact ⟨0,x ::ₘ M ::ₘ B',C,by simp only [← Multiset.singleton_add]; abel,by simp,
      by simp only [Multiset.sum_cons]; omega,hC⟩
  · simp only [Multiset.sum_cons,Multiset.sum_add] at *
    by_cases hB' : B.sum+M ≤ b
    · exact ⟨0,M ::ₘ B,x ::ₘ C',by simp only [← Multiset.singleton_add]; abel,by simp,
        by rw [Multiset.sum_cons]; omega,by rw [Multiset.sum_cons]; omega⟩
    · exact ⟨0,x ::ₘ B,M ::ₘ C',by simp only [← Multiset.singleton_add]; abel,by simp,
        by rw [Multiset.sum_cons]; omega,by rw [Multiset.sum_cons]; omega⟩

/-- The balancing transfer when every part of the balanced list is longer than the first bin.
The sizes in `R` and two parts of size `M` have sum at most `b+c+1`. -/
theorem Pack.balance_large {a b c x M : ℕ} {R : Multiset ℕ}
    (h : Pack a b c ((x+1) ::ₘ (M-1) ::ₘ R))
    (hall : ∀ y ∈ (x+1) ::ₘ (M-1) ::ₘ R, a < y)
    (hxM : x+2 ≤ M) (hslack : M+R.sum+M ≤ b+c+1) :
    Pack a b c (x ::ₘ M ::ₘ R) := by
  obtain ⟨B,C,hL,hB,hC⟩ := h.two_of_large hall
  rw [Multiset.cons_swap] at hL
  have hL' : (M-1) ::ₘ (x+1) ::ₘ R = 0+B+C := by simpa using hL
  rcases cons_eq_add_three hL' with ⟨A',h0,-⟩ | ⟨B',rfl,h⟩ | ⟨C',rfl,h⟩
  · exact absurd h0.symm (Multiset.cons_ne_zero)
  · rw [Multiset.sum_cons] at hB
    exact large_transfer_first (by simpa using h) (by omega) hC hxM hslack
  · rw [Multiset.sum_cons] at hC
    have h' : (x+1) ::ₘ R = C'+B := by rw [h]; simp [add_comm]
    exact (large_transfer_first h' (by omega) hB hxM (by omega)).swap_right

/-- Two bins hold every list of positive parts of size at most `M`, one of them smaller than
`M`, that leaves at least `M-2` unused places. -/
theorem two_bins {b c M z : ℕ} {L : Multiset ℕ} (hL : ∀ y ∈ L, 0 < y ∧ y ≤ M)
    (hz : z ∈ L) (hzM : z < M) (hslack : L.sum+M ≤ b+c+2) :
    ∃ B C : Multiset ℕ, L = B+C ∧ B.sum ≤ b ∧ C.sum ≤ c := by
  classical
  have hex : ∃ s, ∃ B C : Multiset ℕ, L = B+C ∧ B.sum+s = b := ⟨b,0,L,by simp,by simp⟩
  obtain ⟨B,C,hBC,hs⟩ := Nat.find_spec hex
  have hmin : ∀ t, t < Nat.find hex → ¬ ∃ B C : Multiset ℕ, L = B+C ∧ B.sum+t = b :=
    fun t ht => Nat.find_min hex ht
  set s := Nat.find hex
  have hsum := congrArg Multiset.sum hBC
  rw [Multiset.sum_add] at hsum
  refine ⟨B,C,hBC,by omega,?_⟩
  by_contra hC
  have hrest : ∀ y ∈ C, s < y := by
    intro y hy
    by_contra hys
    obtain ⟨C',rfl⟩ := Multiset.exists_cons_of_mem hy
    have hy0 := (hL y (by rw [hBC]; simp)).1
    exact hmin (s-y) (by omega) ⟨y ::ₘ B,C',by rw [hBC]; simp,by rw [Multiset.sum_cons]; omega⟩
  have hCne : C ≠ 0 := by rintro rfl; simp at hC
  obtain ⟨y,hy⟩ := Multiset.exists_mem_of_ne_zero hCne
  have hyM := (hL y (by rw [hBC]; simp [hy])).2
  have hys := hrest y hy
  have hsM : M ≤ s+1 := by omega
  have hzB : z ∈ B := by
    rcases Multiset.mem_add.mp (hBC ▸ hz) with h | h
    · exact h
    · have := hrest z h
      omega
  obtain ⟨B',rfl⟩ := Multiset.exists_cons_of_mem hzB
  obtain ⟨C',rfl⟩ := Multiset.exists_cons_of_mem hy
  have hz0 := (hL z hz).1
  rw [Multiset.sum_cons] at hs
  exact hmin (s+z-y) (by omega) ⟨y ::ₘ B',z ::ₘ C',by
    rw [hBC]; simp only [← Multiset.singleton_add]; abel,by rw [Multiset.sum_cons]; omega⟩

/-! ### The two source families -/

/-- The capacities of the star-like tree with regular arms `a`, `b`, `c` and one further arm of
length `lam`, measured in edges. For `lam = 0` this is the tripod. -/
def armLengths (lam a b c : ℕ) : Fin 4 → ℕ := Fin.cases lam ![a,b,c]

theorem sum_armLengths (lam a b c : ℕ) : ∑ j, armLengths lam a b c j = lam+a+b+c := by
  simp [armLengths,Fin.sum_univ_succ]
  omega

/-- Tests 1, 2 and 5 of Horňák and Woźniak for arm lengths `x` measured in edges and all
indices from 1 to `N`. -/
structure ThreeTests {m : ℕ} (x : Fin m → ℕ) (N : ℕ) : Prop where
  one : ∀ k, 1 ≤ k → k ≤ N → (∑ j, x j%k)/k ≤ 1
  two : ∀ k, 1 ≤ k → k ≤ N → (∑ j, x j%k)/k = 1 → ∃ p, (∑ j, x j%k)%k < x p%k
  five : ∀ i, 1 ≤ i → i ≤ N → ∀ f g : ℕ, f ≤ i → 1 ≤ g → f*i+g*(i+1) = 1+∑ j, x j →
    (∑ j, x j%(i+1))/(i+1) = 1 →
    ∃ p, (∑ j, x j%(i+1))%(i+1) < x p%(i+1) ∧ i+1 ≤ x p/i+x p%(i+1)

/-- A realizable partition whose noncentral parts are at most the central part and longer than
the extra arm gives a packing in the regular arms. -/
theorem pack_of_partitionable {lam a b c M : ℕ} {l : List ℕ}
    (hl : ∀ y ∈ l, lam < y ∧ y ≤ M)
    (h : Hornak.Partitionable (armLengths lam a b c) (Fin.cases M l.get)) :
    Pack a b c (l : Multiset ℕ) := by
  classical
  obtain ⟨host,hfit⟩ := Hornak.largest_first_to_assignment (armLengths lam a b c) M l.get
    (fun k => (hl _ (List.get_mem _ _)).2) h
  have hfit' : ∀ j, (((Finset.univ.filter fun k => host k = j).val.map l.get).sum) ≤
      armLengths lam a b c j := by
    intro j
    refine le_trans (le_of_eq ?_) (hfit j)
    change ∑ k ∈ Finset.univ.filter (fun k => host k = j), l.get k = _
    exact Finset.sum_subtype _ (by simp) _
  have h0 : ∀ k, host k ≠ 0 := by
    intro k hk
    have h1 := hfit' 0
    have h2 : l.get k ≤ ((Finset.univ.filter fun k => host k = 0).val.map l.get).sum :=
      Multiset.le_sum_of_mem (Multiset.mem_map_of_mem _ (by simp [hk]))
    have h3 := (hl _ (List.get_mem l k)).1
    change _ ≤ lam at h1
    omega
  refine ⟨_,_,_,?_,hfit' 1,hfit' 2,hfit' 3⟩
  have hlist : (l : Multiset ℕ) = (Finset.univ : Finset (Fin l.length)).val.map l.get := by
    simp [Fin.univ_val_map]
  rw [hlist,← Multiset.map_add,← Multiset.map_add]
  congr 1
  ext k
  have h4 : host k = 0 ∨ host k = 1 ∨ host k = 2 ∨ host k = 3 := by
    generalize host k = t
    fin_cases t <;> simp
  simp only [Multiset.count_add,Finset.filter_val,Multiset.count_filter]
  rcases h4 with h4 | h4 | h4 | h4
  · exact absurd h4 (h0 k)
  all_goals simp [h4]

/-- Test 1 at the modulus one above the test range. -/
theorem carry_above {lam a b c i : ℕ} (hi : 1 ≤ i)
    (hab : a+b+lam ≤ i+1) :
    (∑ j, armLengths lam a b c j%(i+1))/(i+1) ≤ 1 := by
  have hc := Nat.mod_lt c (show 0 < i+1 by omega)
  have ha := Nat.mod_le a (i+1)
  have hb := Nat.mod_le b (i+1)
  have hl := Nat.mod_le lam (i+1)
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul (by omega)]
  simp [armLengths,Fin.sum_univ_succ]
  omega

variable {lam a b c : ℕ}

/-- **Two consecutive sizes.** Under tests 1, 2 and 5, a list with only the sizes `M-1` and `M`
and with a further part `M` at the centre can be packed. -/
theorem regular_base (hlam : lam ≤ 1) (T : ThreeTests (armLengths lam a b c) (a+b))
    {M : ℕ} {L : Multiset ℕ} (hL : ∀ y ∈ L, lam < y ∧ (y+1 = M ∨ y = M))
    (htot : M+L.sum = 1+lam+a+b+c) : Pack a b c L := by
  by_cases hbig : a+b+1+lam ≤ M
  · exact ⟨0,0,L,by simp,by simp,by simp,by omega⟩
  by_cases hM : M ≤ 1
  · have h1 : ∀ y ∈ L, y = 1 := fun y hy => by have := hL y hy; omega
    have hr := Multiset.eq_replicate_card.mpr h1
    have hs : L.sum = Multiset.card L := by
      conv_lhs => rw [hr]
      simp
    by_cases hL0 : L = 0
    · subst hL0
      exact ⟨0,0,0,by simp,by simp,by simp,by simp⟩
    obtain ⟨y,hy⟩ := Multiset.exists_mem_of_ne_zero hL0
    have h2 := hL y hy
    refine ⟨Multiset.replicate a 1,Multiset.replicate b 1,Multiset.replicate c 1,?_,
      by simp,by simp,by simp⟩
    rw [hr,← Multiset.replicate_add,← Multiset.replicate_add]
    congr 1
    omega
  obtain ⟨i,rfl⟩ : ∃ i, M = i+1 := ⟨M-1,by omega⟩
  induction L using Quot.inductionOn with
  | h l =>
  change Pack a b c (l : Multiset ℕ)
  have hl : ∀ y ∈ l, lam < y ∧ (y+1 = i+1 ∨ y = i+1) := hL
  have hvals : ∀ y ∈ l, y = i ∨ y = i+1 := fun y hy => by have := hl y hy; omega
  apply pack_of_partitionable (lam := lam) (M := i+1) (fun y hy => by have := hl y hy; omega)
  have hsum := Hornak.two_value_list_sum l i hvals
  have hsm := sum_armLengths lam a b c
  change (i+1)+(l : Multiset ℕ).sum = _ at htot
  rw [Multiset.sum_coe] at htot
  refine Hornak.regular_partition_from_source5 (armLengths lam a b c) (Fin.cases (i+1) l.get)
    i (l.count i) (l.count (i+1)) (by omega) rfl
    (Hornak.list_fiber_card l i) (Hornak.list_fiber_card l (i+1))
    (fun k => hvals _ (List.get_mem _ _)) (by omega)
    (T.one i (by omega) (by omega)) ?_ (T.five i (by omega) (by omega))
  by_cases hi : i+1 ≤ a+b
  · exact T.one (i+1) (by omega) hi
  · exact carry_above (by omega) (by omega)

/-- **One smaller extra part.** Under tests 1, 2 and 5 and for `M < a`, a list with one part
`z ≤ M-2`, all others of size `M-1` or `M`, and a part `M` at the centre can be packed. -/
theorem exceptional_base (hlam : lam ≤ 1) (hab : a ≤ b) (hbc : b ≤ c)
    (T : ThreeTests (armLengths lam a b c) (a+b))
    {M z : ℕ} {L : Multiset ℕ} (hL : ∀ y ∈ L, lam < y ∧ (y+1 = M ∨ y = M))
    (hz : lam < z) (hzM : z+2 ≤ M) (hMa : M+1 ≤ a)
    (htot : M+z+L.sum = 1+lam+a+b+c) : Pack a b c (z ::ₘ L) := by
  obtain ⟨i,rfl⟩ : ∃ i, M = i+1 := ⟨M-1,by omega⟩
  induction L using Quot.inductionOn with
  | h l =>
  change Pack a b c (z ::ₘ (l : Multiset ℕ))
  rw [Multiset.cons_coe]
  have hl : ∀ y ∈ l, lam < y ∧ (y+1 = i+1 ∨ y = i+1) := hL
  have hvals : ∀ y ∈ l, y = i ∨ y = i+1 := fun y hy => by have := hl y hy; omega
  apply pack_of_partitionable (lam := lam) (M := i+1) (by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · omega
    · have := hl y hy; omega)
  have hsum := Hornak.two_value_list_sum l i hvals
  change (i+1)+z+(l : Multiset ℕ).sum = _ at htot
  rw [Multiset.sum_coe] at htot
  have hres : ∀ k, 2 ≤ k → (∑ j, armLengths lam a b c j%k) = (∑ j, ![a,b,c] j%k)+lam := by
    intro k hk
    have hk' : lam%k = lam := Nat.mod_eq_of_lt (by omega)
    simp [armLengths,Fin.sum_univ_succ,hk']
    omega
  have htwo : ∀ k, 2 ≤ k → k ≤ a+b → ((∑ j, ![a,b,c] j%k)+lam)/k = 1 →
      (∃ p, ((∑ j, ![a,b,c] j%k)+lam)%k < ![a,b,c] p%k) ∨
        ((∑ j, ![a,b,c] j%k)+lam)%k < lam := by
    intro k hk hkN h
    obtain ⟨p,hp⟩ := T.two k (by omega) hkN (by rw [hres k hk]; exact h)
    rw [hres k hk] at hp
    cases p using Fin.cases with
    | zero =>
      right
      have hk' : lam%k = lam := Nat.mod_eq_of_lt (by omega)
      change _ < lam%k at hp
      omega
    | succ p => exact Or.inl ⟨p,hp⟩
  refine Hornak.exceptional_partition_from_source_tests (q := l.length) ![a,b,c]
    (Fin.cases (i+1) (z :: l).get) i z lam (l.count i) (l.count (i+1))
    (by omega) (by omega) (by omega) hlam (by intro p; fin_cases p <;> simp <;> omega)
    (by rw [← hres i (by omega)]; exact T.one i (by omega) (by omega))
    (htwo i (by omega) (by omega))
    (by rw [← hres (i+1) (by omega)]; exact T.one (i+1) (by omega) (by omega))
    (htwo (i+1) (by omega) (by omega))
    (T.five i (by omega) (by omega)) rfl rfl
    (Hornak.list_fiber_card l i) (Hornak.list_fiber_card l (i+1))
    (fun k => hvals _ (List.get_mem _ _)) ?_
  simp [Fin.sum_univ_succ]
  omega

/-! ### The reduction -/

/-- The quantity decreased by a balancing step. -/
def energy (M : ℕ) (L : Multiset ℕ) : ℕ := M*M+(L.map fun x => x*x).sum

theorem square_step {x M : ℕ} (h : x+2 ≤ M) : (x+1)*(x+1)+(M-1)*(M-1) < x*x+M*M := by
  obtain ⟨k,rfl⟩ : ∃ k, M = x+2+k := ⟨M-(x+2),by omega⟩
  have : x+2+k-1 = x+1+k := by omega
  rw [this]
  nlinarith

/-- Under tests 1, 2 and 5, every list with largest part `M` at the centre and all other parts
longer than `a` and than the extra arm can be packed. -/
theorem large_pack (hlam : lam ≤ 1) (T : ThreeTests (armLengths lam a b c) (a+b)) :
    ∀ (e M : ℕ) (L : Multiset ℕ), energy M L = e →
      (∀ y ∈ L, lam < y ∧ a < y ∧ y ≤ M) → M+L.sum = 1+lam+a+b+c → Pack a b c L := by
  intro e
  induction e using Nat.strong_induction_on with
  | h e ih =>
  intro M L he hL htot
  by_cases hsmall : ∃ x ∈ L, x+2 ≤ M
  · obtain ⟨x,hx,hxM⟩ := hsmall
    obtain ⟨R,rfl⟩ := Multiset.exists_cons_of_mem hx
    have hxL := hL x hx
    have hsq := square_step hxM
    by_cases hM : M ∈ R
    · obtain ⟨R,rfl⟩ := Multiset.exists_cons_of_mem hM
      simp only [Multiset.sum_cons] at htot
      simp only [energy,Multiset.map_cons,Multiset.sum_cons] at he
      have hL' : ∀ y ∈ (x+1) ::ₘ (M-1) ::ₘ R, lam < y ∧ a < y ∧ y ≤ M := by
        intro y hy
        rcases Multiset.mem_cons.mp hy with rfl | hy
        · omega
        rcases Multiset.mem_cons.mp hy with rfl | hy
        · omega
        exact hL y (by simp [hy])
      have h := ih _ (by simp only [energy,Multiset.map_cons,Multiset.sum_cons]; omega) M
        ((x+1) ::ₘ (M-1) ::ₘ R) rfl hL' (by simp only [Multiset.sum_cons]; omega)
      exact h.balance_large (fun y hy => (hL' y hy).2.1) hxM (by omega)
    · simp only [Multiset.sum_cons] at htot
      simp only [energy,Multiset.map_cons,Multiset.sum_cons] at he
      have h := ih _ (by simp only [energy,Multiset.map_cons,Multiset.sum_cons]; omega) (M-1)
        ((x+1) ::ₘ R) rfl (by
          intro y hy
          rcases Multiset.mem_cons.mp hy with rfl | hy
          · omega
          have hyM : y ≠ M := fun h => hM (h ▸ hy)
          have := hL y (by simp [hy])
          omega) (by simp only [Multiset.sum_cons]; omega)
      exact h.decrease (by omega)
  · push Not at hsmall
    refine regular_base hlam T (M := M) (fun y hy => ?_) htot
    have h1 := hL y hy
    have h2 := hsmall y hy
    omega

/-- The lists at which the reduction stops: one part `x ≤ M-2`, a further part `M`, and all
remaining parts of size `M-1` or `M`. -/
theorem terminal_pack (hlam : lam ≤ 1) (hab : a ≤ b) (hbc : b ≤ c)
    (T : ThreeTests (armLengths lam a b c) (a+b)) {M x : ℕ} {R : Multiset ℕ}
    (hx : lam < x) (hxM : x+2 ≤ M) (hR : ∀ y ∈ R, lam < y ∧ (y+1 = M ∨ y = M))
    (htot : M+x+M+R.sum = 1+lam+a+b+c) : Pack a b c (x ::ₘ M ::ₘ R) := by
  have hMR : ∀ y ∈ M ::ₘ R, lam < y ∧ (y+1 = M ∨ y = M) := by
    intro y hy
    rcases Multiset.mem_cons.mp hy with rfl | hy
    · omega
    · exact hR y hy
  by_cases hMa : M+1 ≤ a
  · exact exceptional_base hlam hab hbc T hMR hx hxM hMa (by rw [Multiset.sum_cons]; omega)
  by_cases haL : a ∈ M ::ₘ R
  · obtain ⟨Q,hQ⟩ := Multiset.exists_cons_of_mem haL
    have hsQ := congrArg Multiset.sum hQ
    simp only [Multiset.sum_cons] at hsQ
    obtain ⟨B,C,hBC,hB,hC⟩ := two_bins (b := b) (c := c) (M := M) (z := x) (L := x ::ₘ Q) (by
      intro y hy
      rcases Multiset.mem_cons.mp hy with rfl | hy
      · omega
      have := hMR y (by rw [hQ]; simp [hy])
      omega) (by simp) (by omega) (by rw [Multiset.sum_cons]; omega)
    refine ⟨{a},B,C,?_,by simp,hB,hC⟩
    rw [hQ,Multiset.cons_swap,hBC,add_assoc,Multiset.singleton_add]
  have hbig : ∀ y ∈ M ::ₘ R, a < y := by
    intro y hy
    have h1 := hMR y hy
    have h2 : y ≠ a := fun h => haL (h ▸ hy)
    have h3 : M ≠ a := fun h => haL (h ▸ Multiset.mem_cons_self M R)
    omega
  by_cases hxa : x ≤ a
  · have h := large_pack hlam T _ (M+x) (M ::ₘ R) rfl (fun y hy => by
      have h1 := hMR y hy
      have h2 := hbig y hy
      omega) (by rw [Multiset.sum_cons]; omega)
    obtain ⟨B,C,hBC,hB,hC⟩ := h.two_of_large hbig
    exact ⟨{x},B,C,by rw [hBC,add_assoc,Multiset.singleton_add],by simpa using hxa,hB,hC⟩
  · refine large_pack hlam T _ M (x ::ₘ M ::ₘ R) rfl (fun y hy => ?_)
      (by simp only [Multiset.sum_cons]; omega)
    rcases Multiset.mem_cons.mp hy with rfl | hy
    · omega
    have h1 := hMR y hy
    have h2 := hbig y hy
    omega

/-- **The reduction.** Under tests 1, 2 and 5, every list with largest part `M` in the centre
and all other parts longer than the extra arm can be packed in the regular arms. -/
theorem pack_of_tests (hlam : lam ≤ 1) (hab : a ≤ b) (hbc : b ≤ c)
    (T : ThreeTests (armLengths lam a b c) (a+b)) :
    ∀ (n e M : ℕ) (L : Multiset ℕ), Multiset.card L = n → energy M L = e →
      (∀ y ∈ L, lam < y ∧ y ≤ M) → M+L.sum = 1+lam+a+b+c → Pack a b c L := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ihn =>
  intro e
  induction e using Nat.strong_induction_on with
  | h e ih =>
  intro M L hn he hL htot
  by_cases hsmall : ∃ x ∈ L, x+2 ≤ M
  swap
  · push Not at hsmall
    refine regular_base hlam T (M := M) (fun y hy => ?_) htot
    have h1 := hL y hy
    have h2 := hsmall y hy
    omega
  obtain ⟨x,hx,hxM⟩ := hsmall
  obtain ⟨R,rfl⟩ := Multiset.exists_cons_of_mem hx
  have hxL := hL x hx
  by_cases hM : M ∈ R
  swap
  · have hsq := square_step hxM
    simp only [Multiset.sum_cons] at htot
    simp only [energy,Multiset.map_cons,Multiset.sum_cons] at he
    have h := ih _ (by simp only [energy,Multiset.map_cons,Multiset.sum_cons]; omega) (M-1)
      ((x+1) ::ₘ R) (by simpa using hn) rfl (by
        intro y hy
        rcases Multiset.mem_cons.mp hy with rfl | hy
        · omega
        have hyM : y ≠ M := fun h => hM (h ▸ hy)
        have := hL y (by simp [hy])
        omega) (by simp only [Multiset.sum_cons]; omega)
    exact h.decrease (by omega)
  obtain ⟨R,rfl⟩ := Multiset.exists_cons_of_mem hM
  by_cases hz : ∃ z ∈ R, z+2 ≤ M
  swap
  · push Not at hz
    simp only [Multiset.sum_cons] at htot
    refine terminal_pack hlam hab hbc T hxL.1 hxM (fun y hy => ?_) (by omega)
    have h1 := hL y (by simp [hy])
    have h2 := hz y hy
    omega
  obtain ⟨z,hz,hzM⟩ := hz
  obtain ⟨R,rfl⟩ := Multiset.exists_cons_of_mem hz
  -- one step for an ordered pair of small parts
  have key : ∀ u v : ℕ, u+2 ≤ M → v+2 ≤ M → v ≤ u →
      x ::ₘ M ::ₘ z ::ₘ R = u ::ₘ M ::ₘ v ::ₘ R → Pack a b c (u ::ₘ M ::ₘ v ::ₘ R) := by
    intro u v hu hv hvu heq
    rw [heq] at hn he hL htot
    simp only [Multiset.sum_cons] at htot
    simp only [energy,Multiset.map_cons,Multiset.sum_cons] at he
    have huL := hL u (by simp)
    have hvL := hL v (by simp)
    by_cases hmerge : u+v ≤ M
    · have h := ihn (Multiset.card ((u+v) ::ₘ M ::ₘ R))
        (by simp only [Multiset.card_cons] at hn ⊢; omega) _ M ((u+v) ::ₘ M ::ₘ R) rfl rfl (by
          intro y hy
          rcases Multiset.mem_cons.mp hy with rfl | hy
          · omega
          rcases Multiset.mem_cons.mp hy with rfl | hy
          · omega
          exact hL y (by simp [hy])) (by simp only [Multiset.sum_cons]; omega)
      have h' := h.split
      rwa [Multiset.cons_swap v M R] at h'
    · have hsq := square_step hu
      have h := ih _ (by simp only [energy,Multiset.map_cons,Multiset.sum_cons]; omega) M
        ((u+1) ::ₘ (M-1) ::ₘ v ::ₘ R) (by simpa using hn) rfl (by
          intro y hy
          rcases Multiset.mem_cons.mp hy with rfl | hy
          · omega
          rcases Multiset.mem_cons.mp hy with rfl | hy
          · omega
          exact hL y (by
            rcases Multiset.mem_cons.mp hy with rfl | hy
            · simp
            · simp [hy])) (by simp only [Multiset.sum_cons]; omega)
      exact h.balance hvu hu (by omega) (by omega)
  rcases le_total z x with hzx | hxz
  · exact key x z hxM hzM hzx rfl
  · have heq : x ::ₘ M ::ₘ z ::ₘ R = z ::ₘ M ::ₘ x ::ₘ R := by
      simp only [← Multiset.singleton_add]; abel
    rw [heq]
    exact key z x hzM hxM hxz heq

/-! ### Partitions of the actual tree -/

/-- A distribution of the parts in `l` among the arms gives connected parts, with the part `M`
at the centre. -/
theorem partitionable_of_host {m : ℕ} (arms : Fin m → ℕ) {M : ℕ} {l : List ℕ}
    (host : Fin l.length → Fin m) (hpos : ∀ y ∈ l, 0 < y)
    (hfit : ∀ j, (∑ k, if host k = j then l.get k else 0) ≤ arms j)
    (htot : M+l.sum = 1+∑ j, arms j) : Hornak.Partitionable arms (M :: l).get := by
  classical
  have h := Hornak.partition_from_assignment arms M l.get host
    (fun k => hpos _ (List.get_mem _ _)) (fun j => by
      refine le_trans (le_of_eq ?_) (hfit j)
      rw [← Finset.sum_filter]
      exact (Finset.sum_subtype _ (by simp) _).symm)
    (by rw [← List.sum_ofFn,List.ofFn_get]; exact htot)
  have heq : (M :: l).get = (Fin.cases M l.get : Fin (l.length+1) → ℕ) := by
    funext k
    exact Fin.cases rfl (fun _ => rfl) k
  rw [heq]
  exact h

/-- A packing of a list, as an assignment of its positions to the three bins. -/
theorem host_of_pack : ∀ (l : List ℕ) (a b c : ℕ), Pack a b c (l : Multiset ℕ) →
    ∃ host : Fin l.length → Fin 3,
      ∀ j, (∑ k, if host k = j then l.get k else 0) ≤ ![a,b,c] j := by
  intro l
  induction l with
  | nil => exact fun a b c _ => ⟨fun k => 0,fun j => by simp⟩
  | cons x l ih =>
    intro a b c h
    obtain ⟨A,B,C,hL,hA,hB,hC⟩ := h
    rw [← Multiset.cons_coe] at hL
    rcases cons_eq_add_three hL with ⟨A',rfl,h⟩ | ⟨B',rfl,h⟩ | ⟨C',rfl,h⟩
    · rw [Multiset.sum_cons] at hA
      obtain ⟨host,hh⟩ := ih (a-x) b c ⟨A',B,C,h,by omega,hB,hC⟩
      refine ⟨Fin.cons 0 host,fun j => ?_⟩
      have hj := hh j
      change (∑ k : Fin (l.length+1), _) ≤ _
      rw [Fin.sum_univ_succ]
      fin_cases j <;> simp at hj ⊢ <;> omega
    · rw [Multiset.sum_cons] at hB
      obtain ⟨host,hh⟩ := ih a (b-x) c ⟨A,B',C,h,hA,by omega,hC⟩
      refine ⟨Fin.cons 1 host,fun j => ?_⟩
      have hj := hh j
      change (∑ k : Fin (l.length+1), _) ≤ _
      rw [Fin.sum_univ_succ]
      fin_cases j <;> simp at hj ⊢ <;> omega
    · rw [Multiset.sum_cons] at hC
      obtain ⟨host,hh⟩ := ih a b (c-x) ⟨A,B,C',h,hA,hB,by omega⟩
      refine ⟨Fin.cons 2 host,fun j => ?_⟩
      have hj := hh j
      change (∑ k : Fin (l.length+1), _) ≤ _
      rw [Fin.sum_univ_succ]
      fin_cases j <;> simp at hj ⊢ <;> omega

theorem exists_largest_part {t : List ℕ} (ht : 0 < t.sum) :
    ∃ M l, t.Perm (M :: l) ∧ ∀ y ∈ l, y ≤ M := by
  have hne : t.toFinset.Nonempty := by
    rw [List.toFinset_nonempty_iff]
    rintro rfl
    simp at ht
  obtain ⟨M,hM,hmax⟩ := t.toFinset.exists_max_image id hne
  exact ⟨M,t.erase M,List.perm_cons_erase (List.mem_toFinset.mp hM),
    fun y hy => hmax y (List.mem_toFinset.mpr (List.mem_of_mem_erase hy))⟩

/-- Tests 1, 2 and 5 suffice for a tripod with arm lengths `a ≤ b ≤ c`. -/
theorem tripod_partitionable (hab : a ≤ b) (hbc : b ≤ c)
    (T : ThreeTests (armLengths 0 a b c) (a+b)) {t : List ℕ} (hpos : ∀ y ∈ t, 0 < y)
    (htot : t.sum = 1+a+b+c) : Hornak.Partitionable ![a,b,c] t.get := by
  obtain ⟨M,l,hp,hmax⟩ := exists_largest_part (t := t) (by omega)
  have hsum := hp.sum_eq
  rw [List.sum_cons] at hsum
  have hl : ∀ y ∈ l, 0 < y := fun y hy => hpos y (hp.mem_iff.mpr (by simp [hy]))
  have h := pack_of_tests (Nat.zero_le 1) hab hbc T _ _ M (l : Multiset ℕ) rfl rfl
    (fun y hy => ⟨hl y hy,hmax y hy⟩) (by rw [Multiset.sum_coe]; omega)
  obtain ⟨host,hh⟩ := host_of_pack l a b c h
  exact (Hornak.partitionable_list_perm _ _ _ hp).mpr
    (partitionable_of_host _ host hl hh (by simp [Fin.sum_univ_succ]; omega))

/-- Tests 1, 2 and 5 for the tripod and for the four-arm tree suffice for the four-arm tree with
arm lengths `1`, `a ≤ b ≤ c`. -/
theorem four_arms_partitionable (hab : a ≤ b) (hbc : b ≤ c)
    (T₃ : ThreeTests (armLengths 0 a b c) (a+b)) (T₄ : ThreeTests (armLengths 1 a b c) (a+b))
    {t : List ℕ} (hpos : ∀ y ∈ t, 0 < y) (htot : t.sum = 2+a+b+c) :
    Hornak.Partitionable (armLengths 1 a b c) t.get := by
  by_cases h1 : 1 ∈ t
  · have hp1 := List.perm_cons_erase h1
    have hsum1 := hp1.sum_eq
    rw [List.sum_cons] at hsum1
    obtain ⟨M,l,hp,hmax⟩ := exists_largest_part (t := t.erase 1) (by omega)
    have hsum := hp.sum_eq
    rw [List.sum_cons] at hsum
    have hl : ∀ y ∈ l, 0 < y := fun y hy =>
      hpos y (List.mem_of_mem_erase (hp.mem_iff.mpr (by simp [hy])))
    have h := pack_of_tests (Nat.zero_le 1) hab hbc T₃ _ _ M (l : Multiset ℕ) rfl rfl
      (fun y hy => ⟨hl y hy,hmax y hy⟩) (by rw [Multiset.sum_coe]; omega)
    obtain ⟨host,hh⟩ := host_of_pack l a b c h
    have hperm : t.Perm (M :: 1 :: l) := (hp1.trans (hp.cons 1)).trans (List.Perm.swap M 1 l)
    refine (Hornak.partitionable_list_perm _ _ _ hperm).mpr
      (partitionable_of_host (l := 1 :: l) _
        (Fin.cons 0 fun k => (host k).succ : Fin (l.length+1) → Fin 4) ?_ ?_
        (by rw [sum_armLengths,List.sum_cons]; omega))
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact one_pos
      · exact hl y hy
    · intro j
      change (∑ k : Fin (l.length+1), _) ≤ _
      rw [Fin.sum_univ_succ]
      cases j using Fin.cases with
      | zero => simp [armLengths,Fin.succ_ne_zero]
      | succ j =>
        have hj := hh j
        simpa [armLengths,Fin.succ_inj,(Fin.succ_ne_zero j).symm] using hj
  · obtain ⟨M,l,hp,hmax⟩ := exists_largest_part (t := t) (by omega)
    have hsum := hp.sum_eq
    rw [List.sum_cons] at hsum
    have hl : ∀ y ∈ l, 1 < y := by
      intro y hy
      have hyt : y ∈ t := hp.mem_iff.mpr (by simp [hy])
      have h2 := hpos y hyt
      have h3 : y ≠ 1 := fun h => h1 (h ▸ hyt)
      omega
    have h := pack_of_tests le_rfl hab hbc T₄ _ _ M (l : Multiset ℕ) rfl rfl
      (fun y hy => ⟨hl y hy,hmax y hy⟩) (by rw [Multiset.sum_coe]; omega)
    obtain ⟨host,hh⟩ := host_of_pack l a b c h
    refine (Hornak.partitionable_list_perm _ _ _ hp).mpr
      (partitionable_of_host _ (fun k => (host k).succ) (fun y hy => by have := hl y hy; omega) ?_
        (by rw [sum_armLengths]; omega))
    intro j
    cases j using Fin.cases with
    | zero => simp [Fin.succ_ne_zero]
    | succ j => simpa [armLengths,Fin.succ_inj] using hh j

/-! ### The definitions of the conjectures

Arm orders `a j` count the central vertex, as in the paper. -/

/-- The number of vertices of the star-like tree with arm orders `a`. -/
def order {q : ℕ} (a : Fin q → ℕ) : ℕ := 1+(∑ j, (a j-1))

def armResid {q : ℕ} (a : Fin q → ℕ) (i : ℕ) (j : Fin q) : ℕ := (a j-1)%i
def armQuot {q : ℕ} (a : Fin q → ℕ) (i : ℕ) (j : Fin q) : ℕ := (a j-1)/i
/-- The representative of the order modulo `i` that lies between 1 and `i`. -/
def totalResid {q : ℕ} (a : Fin q → ℕ) (i : ℕ) : ℕ := (order a-1)%i+1
def carry {q : ℕ} (a : Fin q → ℕ) (i : ℕ) : ℕ := (∑ j, armResid a i j)/i

/-- `f` parts of size `i` and `g ≥ 1` parts of size `i+1` have total size `order a`. -/
def Counts {q : ℕ} (a : Fin q → ℕ) (i f g : ℕ) : Prop :=
  1 ≤ g ∧ f*i+g*(i+1)=order a

/-- The five tests of Horňák and Woźniak at the index `i`. -/
def tests {q : ℕ} (a : Fin q → ℕ) (i : ℕ) : Prop :=
  (∃! γ : ℕ, γ ≤ 1 ∧ (∑ j, armResid a i j)=totalResid a i-1+γ*i) ∧
  (carry a i=1 → ∃ j, totalResid a i ≤ armResid a i j) ∧
  ((carry a i=0 ∧ ∃ f g, Counts a i f g ∧ g ≤ i) →
    ∃ j, armResid a i j ≤ armQuot a (i+1) j) ∧
  ((carry a i=1 ∧ ∃ f g, Counts a i f g ∧ g ≤ i) →
    totalResid a i-1 ≤ (∑ j, min (armQuot a (i+1) j) (armResid a i j))) ∧
  ((carry a (i+1)=1 ∧ ∃ f g, Counts a i f g ∧ f ≤ i) →
    ∃ j, totalResid a (i+1) ≤ armResid a (i+1) j ∧
      i+1 ≤ armQuot a i j+armResid a (i+1) j)

/-- All five tests hold at every index from 1 to `bound`. -/
def Admissible {q : ℕ} (a : Fin q → ℕ) (bound : ℕ) : Prop :=
  ∀ i : ℕ, 1 ≤ i → i ≤ bound → tests a i

/-- The centre `none`, and `a i - 1` further vertices on arm `i`. -/
abbrev Vertex {q : ℕ} (a : Fin q → ℕ) := Option (Σ i : Fin q, Fin (a i-1))

/-- `v` is the next vertex after `u` on some arm, going away from the centre. -/
def Outward {q : ℕ} {a : Fin q → ℕ} (u v : Vertex a) : Prop :=
  match u,v with
  | none, some y => y.2.val=0
  | some x, some y => x.1=y.1 ∧ y.2.val=x.2.val+1
  | _,_ => False

/-- The star-like tree with arm orders `a`. -/
def tree {q : ℕ} (a : Fin q → ℕ) : SimpleGraph (Vertex a) where
  Adj u v := u ≠ v ∧ (Outward u v ∨ Outward v u)
  symm := ⟨by intro u v h; simpa only [ne_comm,or_comm] using h⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Arbitrary vertex decomposability: for every list `t` of positive integers with sum
`order a`, the vertex set is partitioned into connected sets whose sizes are the entries of `t`,
with multiplicity. -/
def AVD {q : ℕ} (a : Fin q → ℕ) : Prop :=
  ∀ t : List ℕ, t.sum=order a → (∀ x ∈ t, 0 < x) →
    ∃ P : Finset (Finset (Vertex a)),
      (∀ v, ∃! B : Finset (Vertex a), B ∈ P ∧ v ∈ B) ∧
      (∀ B ∈ P, B.Nonempty ∧ ((tree a).induce (B : Set (Vertex a))).Connected) ∧
      P.val.map Finset.card=(t : Multiset ℕ)

/-! ### Comparison with the graph model of the `Hornak` modules -/

/-- Both models have the same edges. -/
theorem tree_eq_graph {q : ℕ} (a : Fin q → ℕ) : tree a = Hornak.graph (fun i => a i-1) := by
  ext u v
  rcases u with - | ⟨i,p⟩ <;> rcases v with - | ⟨j,r⟩
  · simp [tree,Hornak.graph]
  · simp [tree,Outward,Hornak.graph,Hornak.adj]
  · simp [tree,Outward,Hornak.graph,Hornak.adj]
  · constructor
    · rintro ⟨-,h | h⟩
      · exact ⟨h.1,Or.inl h.2.symm⟩
      · exact ⟨h.1.symm,Or.inr h.2.symm⟩
    · rintro ⟨hij,h⟩
      refine ⟨?_,?_⟩
      · intro heq
        cases heq
        omega
      · rcases h with h | h
        · exact Or.inl ⟨hij,h.symm⟩
        · exact Or.inr ⟨hij.symm,h.symm⟩

/-- Partitions given by colourings yield the partitions into finite sets required by `AVD`. -/
theorem avd_of_partitionable {q : ℕ} {a : Fin q → ℕ}
    (h : ∀ t : List ℕ, t.sum=order a → (∀ x ∈ t, 0 < x) →
      Hornak.Partitionable (fun i => a i-1) t.get) : AVD a := by
  classical
  intro t ht hpos
  obtain ⟨color,hcolor⟩ := h t ht hpos
  let f : Fin t.length → Finset (Vertex a) := fun k => Finset.univ.filter fun v => color v = k
  have hf : ∀ k v, v ∈ f k ↔ color v = k := fun k v => by simp [f]
  have hcard : ∀ k, (f k).card = t.get k := by
    intro k
    rw [← (hcolor k).1,Fintype.card_subtype]
  have hne : ∀ k, (f k).Nonempty := by
    intro k
    rw [← Finset.card_pos,hcard]
    exact hpos _ (List.get_mem _ _)
  have hinj : Function.Injective f := by
    intro k l hkl
    obtain ⟨v,hv⟩ := hne k
    exact ((hf k v).mp hv).symm.trans ((hf l v).mp (hkl ▸ hv))
  refine ⟨Finset.univ.map ⟨f,hinj⟩,?_,?_,?_⟩
  · intro v
    refine ⟨f (color v),⟨by simp,by simp [hf]⟩,?_⟩
    rintro B ⟨hB,hv⟩
    obtain ⟨k,-,rfl⟩ := Finset.mem_map.mp hB
    change v ∈ f k at hv
    change f k = _
    rw [(hf k v).mp hv]
  · intro B hB
    obtain ⟨k,-,rfl⟩ := Finset.mem_map.mp hB
    refine ⟨hne k,?_⟩
    have hset : ((f k : Finset (Vertex a)) : Set (Vertex a)) = {v | color v = k} := by
      ext v
      simp [hf]
    change ((tree a).induce ((f k : Finset (Vertex a)) : Set (Vertex a))).Connected
    rw [hset,tree_eq_graph]
    exact (hcolor k).2
  · rw [Finset.map_val,Multiset.map_map]
    have : (Finset.card ∘ (⟨f,hinj⟩ : Fin t.length ↪ Finset (Vertex a))) = t.get := by
      funext k
      exact hcard k
    rw [this]
    simp [Fin.univ_val_map]

/-- The admissibility tests of the paper imply the three tests used here. -/
theorem threeTests_of_admissible {q : ℕ} {a : Fin q → ℕ} {N : ℕ} (h : Admissible a N) :
    ThreeTests (fun j => a j-1) N := by
  have hres : ∀ i, totalResid a i = (∑ j, (a j-1)%i)%i+1 := by
    intro i
    rw [totalResid,order,Nat.add_sub_cancel_left,Finset.sum_nat_mod]
  refine ⟨fun k hk hkN => ?_,fun k hk hkN hc => ?_,fun i hi hiN f g hf hg hfg hc => ?_⟩
  · obtain ⟨γ,⟨hγ,hs⟩,-⟩ := (h k hk hkN).1
    rw [hres,Nat.add_sub_cancel] at hs
    change (∑ j, (a j-1)%k) = _ at hs
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul hk]
    have h1 := Nat.mod_lt (∑ j, (a j-1)%k) hk
    have h2 := Nat.mul_le_mul_right k hγ
    omega
  · obtain ⟨p,hp⟩ := (h k hk hkN).2.1 hc
    rw [hres] at hp
    exact ⟨p,hp⟩
  · obtain ⟨p,hp,hp'⟩ := (h i hi hiN).2.2.2.2 ⟨hc,f,g,⟨hg,hfg⟩,hf⟩
    rw [hres] at hp
    exact ⟨p,hp,hp'⟩

theorem threeTests_with_empty_arm {N : ℕ} (T : ThreeTests ![a,b,c] N) :
    ThreeTests (armLengths 0 a b c) N := by
  have hs : ∀ k, (∑ j, armLengths 0 a b c j%k) = ∑ j, ![a,b,c] j%k := by
    intro k
    rw [Fin.sum_univ_succ]
    simp [armLengths]
  have hs' : (∑ j, armLengths 0 a b c j) = ∑ j, ![a,b,c] j := by
    rw [Fin.sum_univ_succ]
    simp [armLengths]
  refine ⟨fun k hk hkN => ?_,fun k hk hkN hc => ?_,fun i hi hiN f g hf hg hfg hc => ?_⟩
  · rw [hs]
    exact T.one k hk hkN
  · rw [hs] at hc ⊢
    obtain ⟨p,hp⟩ := T.two k hk hkN hc
    exact ⟨p.succ,hp⟩
  · rw [hs] at hc ⊢
    rw [hs'] at hfg
    obtain ⟨p,hp⟩ := T.five i hi hiN f g hf hg hfg hc
    exact ⟨p.succ,hp⟩

theorem tripod_lengths (a b c : ℕ) : (fun i => ![a,b,c] i-1) = ![a-1,b-1,c-1] := by
  funext i
  fin_cases i <;> rfl

theorem four_arm_lengths (a b c : ℕ) :
    (fun i => ![2,a,b,c] i-1) = armLengths 1 (a-1) (b-1) (c-1) := by
  funext i
  fin_cases i <;> rfl

/-- **Tests 1, 2 and 5 suffice for tripods.** -/
theorem avd_tripod_of_threeTests {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (T : ThreeTests ![a-1,b-1,c-1] (a-1+(b-1))) : AVD ![a,b,c] := by
  apply avd_of_partitionable
  intro t ht hpos
  rw [tripod_lengths]
  refine tripod_partitionable (by omega) (by omega) (threeTests_with_empty_arm T) hpos ?_
  rw [ht]
  simp [order,Fin.sum_univ_succ]
  omega

/-- **Tests 1, 2 and 5 suffice for four arms, one of them with a single edge.** -/
theorem avd_four_arms_of_threeTests {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (T₃ : ThreeTests ![a-1,b-1,c-1] (a-1+(b-1)))
    (T₄ : ThreeTests (armLengths 1 (a-1) (b-1) (c-1)) (a-1+(b-1))) : AVD ![2,a,b,c] := by
  apply avd_of_partitionable
  intro t ht hpos
  rw [four_arm_lengths]
  refine four_arms_partitionable (by omega) (by omega) (threeTests_with_empty_arm T₃) T₄ hpos ?_
  rw [ht]
  simp [order,Fin.sum_univ_succ]
  omega

/-- **The first conjecture of Horňák and Woźniak.** Every admissible triple gives an arbitrarily
vertex decomposable tripod. -/
theorem admissible_tripods (a b c : ℕ) (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (H : Admissible ![a,b,c] (a+b-2)) :
    AVD ![a,b,c] := by
  have T := threeTests_of_admissible H
  rw [tripod_lengths,show a+b-2 = a-1+(b-1) by omega] at T
  exact avd_tripod_of_threeTests hab hbc T

/-- **The second conjecture of Horňák and Woźniak.** If `(a,b,c)` and `(2,a,b,c)` are both
admissible, then the four-arm tree is arbitrarily vertex decomposable. -/
theorem admissible_four_arms (a b c : ℕ) (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (H₃ : Admissible ![a,b,c] (a+b-2)) (H₄ : Admissible ![2,a,b,c] (a+b-2)) :
    AVD ![2,a,b,c] := by
  have T₃ := threeTests_of_admissible H₃
  have T₄ := threeTests_of_admissible H₄
  rw [tripod_lengths,show a+b-2 = a-1+(b-1) by omega] at T₃
  rw [four_arm_lengths,show a+b-2 = a-1+(b-1) by omega] at T₄
  exact avd_four_arms_of_threeTests hab hbc T₃ T₄

/-! ### Trees with a prescribed shortest regular arm -/

theorem sum_armLengths_mod (lam a b c k : ℕ) :
    ∑ j, armLengths lam a b c j%k = lam%k+a%k+b%k+c%k := by
  simp [armLengths,Fin.sum_univ_succ]
  omega

/-- A sufficient form of the second inequality in test 5. -/
theorem quotient_bound {x k : ℕ} (hk : 2 ≤ k) (h : k-1 ≤ x/k+x%k) : k ≤ x/(k-1)+x%k := by
  have h1 : x/k+1 ≤ x/(k-1) := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    obtain ⟨m,rfl⟩ : ∃ m, k = m+1 := ⟨k-1,by omega⟩
    have h2 := Nat.div_add_mod x (m+1)
    simp only [Nat.add_sub_cancel] at h ⊢
    nlinarith
  omega

/-- The two-size partition that triggers test 5 forces many parts of the larger size. -/
theorem trigger_bound {H V i f g : ℕ} (hf : f ≤ i) (hg : 1 ≤ g)
    (hfg : f*i+g*(i+1) = 1+(H*(i+1)+V)) (hV : V/(i+1) = 1) : 2*i ≤ H+V := by
  have hV1 : i+1 ≤ V := (Nat.one_le_div_iff (by omega)).mp hV.ge
  have hV2 : V < 2*(i+1) := (Nat.div_lt_iff_lt_mul (by omega)).mp (by omega)
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hV1
  have h1 : (f+g)*(i+1) = (H+1)*(i+1)+(f+1+v) := by nlinarith
  have h2 : f+g = H+2 := by
    apply le_antisymm
    · by_contra h
      have : (H+3)*(i+1) ≤ (f+g)*(i+1) := Nat.mul_le_mul_right _ (by omega)
      nlinarith
    · by_contra h
      have : (f+g)*(i+1) ≤ (H+1)*(i+1) := Nat.mul_le_mul_right _ (by omega)
      omega
  rw [h2] at h1
  have h3 : f+1+v = i+1 := by nlinarith
  omega

/-- The residues and quotients of the arms `A`, `B` and `A+B+1` at a modulus `k ≥ 2`. -/
theorem existence_residues {A B k : ℕ} (hB : 0 < B)
    (hdvd : ∀ m, 1 ≤ m → m ≤ 2*A+1 → m ∣ B) (hk : 2 ≤ k) (hlam : lam ≤ 1) :
    let V := lam+A%k+B%k+(A+B+1)%k
    V < 2*k ∧ (k ≤ V → (V-k < A%k ∨ V-k < B%k ∨ V-k < (A+B+1)%k) ∧
      (2*(k-1) ≤ A/k+B/k+(A+B+1)/k+V →
        (V-k < A%k ∧ k-1 ≤ A/k+A%k) ∨ (V-k < B%k ∧ k-1 ≤ B/k+B%k) ∨
          (V-k < (A+B+1)%k ∧ k-1 ≤ (A+B+1)/k+(A+B+1)%k))) := by
  have hkpos : 0 < k := by omega
  have hA := Nat.div_add_mod A k
  have hBk := Nat.div_add_mod B k
  have hu := Nat.mod_lt A hkpos
  have hb := Nat.mod_lt B hkpos
  -- residue and quotient of the longest arm
  have hC : (A%k+B%k+1 < k ∧ (A+B+1)%k = A%k+B%k+1 ∧ (A+B+1)/k = A/k+B/k) ∨
      (k ≤ A%k+B%k+1 ∧ (A+B+1)%k = A%k+B%k+1-k ∧ (A+B+1)/k = A/k+B/k+1) := by
    by_cases h : A%k+B%k+1 < k
    · left
      have he : A+B+1 = (A%k+B%k+1)+k*(A/k+B/k) := by rw [Nat.mul_add]; omega
      refine ⟨h,?_,?_⟩
      · rw [he,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]
      · rw [he,Nat.add_mul_div_left _ _ hkpos,Nat.div_eq_of_lt h]; omega
    · right
      have he : A+B+1 = (A%k+B%k+1-k)+k*(A/k+B/k+1) := by rw [Nat.mul_add,Nat.mul_add]; omega
      have h' : A%k+B%k+1-k < k := by omega
      refine ⟨by omega,?_,?_⟩
      · rw [he,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h']
      · rw [he,Nat.add_mul_div_left _ _ hkpos,Nat.div_eq_of_lt h']; omega
  by_cases hsmall : k ≤ 2*A+1
  · have hB0 : B%k = 0 := Nat.mod_eq_zero_of_dvd (hdvd k (by omega) hsmall)
    have hq : k-1 ≤ B/k := by
      have hcop : Nat.Coprime k (k-1) := by
        have := (Nat.coprime_self_add_right (m := k-1) (n := 1)).mpr (Nat.coprime_one_right _)
        rw [show k-1+1 = k by omega] at this
        exact this.symm
      have hprod : k*(k-1) ∣ B :=
        hcop.mul_dvd_of_dvd_of_dvd (hdvd k (by omega) hsmall) (hdvd (k-1) (by omega) (by omega))
      rw [Nat.le_div_iff_mul_le hkpos,Nat.mul_comm]
      exact Nat.le_of_dvd hB hprod
    have hAq := Nat.zero_le (A/k)
    omega
  · have hA0 : A%k = A := Nat.mod_eq_of_lt (by omega)
    have hA1 : A/k = 0 := Nat.div_eq_of_lt (by omega)
    omega

/-- Arms of lengths `A`, `B`, `A+B+1` and an optional arm of length one pass the three tests at
every index. -/
theorem existence_tests {A B : ℕ} (hB : 0 < B)
    (hdvd : ∀ m, 1 ≤ m → m ≤ 2*A+1 → m ∣ B) (hlam : lam ≤ 1) (N : ℕ) :
    ThreeTests (armLengths lam A B (A+B+1)) N := by
  refine ⟨fun k hk _ => ?_,fun k hk _ hc => ?_,fun i hi _ f g hf hg hfg hc => ?_⟩
  · rw [sum_armLengths_mod]
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · obtain rfl : k = 1 := by omega
      simp [Nat.mod_one]
    · obtain ⟨h1,-⟩ := existence_residues hB hdvd hk2 hlam
      rw [Nat.mod_eq_of_lt (show lam < k by omega)]
      apply Nat.le_of_lt_succ
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      exact h1
  · rw [sum_armLengths_mod] at hc ⊢
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · obtain rfl : k = 1 := by omega
      simp [Nat.mod_one] at hc
    · obtain ⟨h1,h2⟩ := existence_residues hB hdvd hk2 hlam
      rw [Nat.mod_eq_of_lt (show lam < k by omega)] at hc ⊢
      have hV := (Nat.one_le_div_iff (by omega)).mp hc.ge
      rw [Nat.mod_eq_sub_mod hV,Nat.mod_eq_of_lt (by omega)]
      rcases (h2 hV).1 with h | h | h
      · exact ⟨1,h⟩
      · exact ⟨2,h⟩
      · exact ⟨3,h⟩
  · rw [sum_armLengths_mod] at hc ⊢
    obtain ⟨h1,h2⟩ := existence_residues hB hdvd (show 2 ≤ i+1 by omega) hlam
    rw [Nat.mod_eq_of_lt (show lam < i+1 by omega)] at hc ⊢
    have hV := (Nat.one_le_div_iff (by omega)).mp hc.ge
    have hbound := trigger_bound (H := A/(i+1)+B/(i+1)+(A+B+1)/(i+1)) hf hg (by
      rw [hfg,sum_armLengths]
      have e1 := Nat.div_add_mod' A (i+1)
      have e2 := Nat.div_add_mod' B (i+1)
      have e3 := Nat.div_add_mod' (A+B+1) (i+1)
      rw [Nat.add_mul,Nat.add_mul]
      omega) hc
    rw [Nat.mod_eq_sub_mod hV,Nat.mod_eq_of_lt (by omega)]
    rcases (h2 hV).2 (by simpa using hbound) with h | h | h
    · exact ⟨1,h.1,quotient_bound (by omega) h.2⟩
    · exact ⟨2,h.1,quotient_bound (by omega) h.2⟩
    · exact ⟨3,h.1,quotient_bound (by omega) h.2⟩

/-- **Decomposable trees with a prescribed shortest arm.** Let `A ≥ 1` and let `B` be a positive
multiple of `lcm(1,…,2A+1)`. The tripod and the four-arm tree whose arm lengths in edges are
`(A,B,A+B+1)` and `(1,A,B,A+B+1)` are both arbitrarily vertex decomposable. -/
theorem avd_trees_with_prescribed_arm (A B : ℕ) (hA : 1 ≤ A) (hB : 0 < B)
    (hdvd : (Finset.Icc 1 (2*A+1)).lcm id ∣ B) :
    AVD ![A+1,B+1,A+B+1+1] ∧ AVD ![2,A+1,B+1,A+B+1+1] := by
  have hd : ∀ m, 1 ≤ m → m ≤ 2*A+1 → m ∣ B := fun m h1 h2 =>
    (Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨h1,h2⟩)).trans hdvd
  have hAB : A ≤ B := by
    have := Nat.le_of_dvd hB (hd (2*A+1) (by omega) le_rfl)
    omega
  constructor
  · apply avd_of_partitionable
    intro t ht hpos
    rw [tripod_lengths]
    refine tripod_partitionable (by omega) (by omega)
      (existence_tests hB hd (Nat.zero_le 1) _) hpos ?_
    rw [ht]
    simp [order,Fin.sum_univ_succ]
    omega
  · apply avd_of_partitionable
    intro t ht hpos
    rw [four_arm_lengths]
    refine four_arms_partitionable (by omega) (by omega)
      (existence_tests hB hd (Nat.zero_le 1) _) (existence_tests hB hd le_rfl _) hpos ?_
    rw [ht]
    simp [order,Fin.sum_univ_succ]
    omega

end HornakWozniakAVD
