import Conjectures.HindmanStraussDensityJ.Signs
import Conjectures.PolynomialJSets.Basic

/-!
# Short blocks separated by large gaps

This file constructs the J-set for the example with an empty preimage. The set is a union of finite
blocks. A finite set of offsets is placed infinitely often if its differences are divisible by a
large power of two and avoid the differences between earlier small blocks.
-/

open Finset
open scoped Classical

namespace HindmanStraussDensityJ

/-- The positive differences of two elements of a finite set. -/
def diffs (P : Finset ℕ) : Set ℕ := {r | 0 < r ∧ ∃ u ∈ P, u + r ∈ P}

/-- The differences between elements of two different blocks with at most `h` elements and with
indices less than `n`. Block `i` consists of the numbers `(g i).1 + p` for `p ∈ (g i).2`. -/
def E (g : ℕ → ℕ × Finset ℕ) (n h : ℕ) : Set ℕ :=
  {s | ∃ i j, i < j ∧ j < n ∧ #(g i).2 ≤ h ∧ #(g j).2 ≤ h ∧
    ∃ u ∈ (g i).2, ∃ v ∈ (g j).2, (g j).1 + v = (g i).1 + u + s}

/-- The two tests for the offsets of block `n`. A difference `s` must avoid `E h` for all `h` such
that `2 ^ h` divides some difference `r`. -/
def Test (g : ℕ → ℕ × Finset ℕ) (n : ℕ) (P : Finset ℕ) : Prop :=
  (∀ r ∈ diffs P, 2 ^ #P ∣ r) ∧ ∀ r ∈ diffs P, ∀ s ∈ diffs P, ∀ h, 2 ^ h ∣ r → s ∉ E g n h

/-- The offsets that are proposed at stage `n`. Each finite set is proposed infinitely often. -/
def proposal (n : ℕ) : Finset ℕ := ((Encodable.decode n.unpair.1 : Option (Finset ℕ))).getD ∅

theorem exists_proposal (P : Finset ℕ) (N : ℕ) : ∃ n, N ≤ n ∧ proposal n = P :=
  ⟨Nat.pair (Encodable.encode P) N, Nat.right_le_pair _ _, by simp [proposal]⟩

/-- Each block is short compared with its first element and lies far above the earlier blocks. -/
structure Spaced (g : ℕ → ℕ × Finset ℕ) : Prop where
  offset : ∀ n, ∀ p ∈ (g n).2, 10 * (1 + p) < (g n).1
  gap : ∀ m n, m < n → ∀ q ∈ (g m).2, 10 * ((g m).1 + q) < (g n).1

/-- The requirements for the sequence of blocks in the construction. -/
structure Built (g : ℕ → ℕ × Finset ℕ) : Prop extends Spaced g where
  zero_mem : ∀ n, 0 ∈ (g n).2
  test : ∀ n, Test g n (g n).2
  placed : ∀ n, 0 ∈ proposal n → Test g n (proposal n) → (g n).2 = proposal n

theorem E_congr {g g' : ℕ → ℕ × Finset ℕ} {n : ℕ} (h : ∀ m < n, g m = g' m) (k : ℕ) :
    E g n k = E g' n k := by
  ext s
  refine exists_congr fun i => exists_congr fun j => and_congr_right fun hij =>
    and_congr_right fun hj => ?_
  rw [h i (hij.trans hj), h j hj]

theorem test_congr {g g' : ℕ → ℕ × Finset ℕ} {n : ℕ} (h : ∀ m < n, g m = g' m) (P : Finset ℕ) :
    Test g n P ↔ Test g' n P := by
  unfold Test
  simp only [E_congr h]

theorem test_zero (g : ℕ → ℕ × Finset ℕ) (n : ℕ) : Test g n {0} := by
  have h : ∀ r, r ∉ diffs {0} := by
    rintro r ⟨h1, u, hu, h2⟩
    rw [mem_singleton] at hu h2
    omega
  exact ⟨fun r hr => absurd hr (h r), fun r hr => absurd hr (h r)⟩

theorem exists_built : ∃ g, Built g := by
  obtain ⟨g, hg⟩ := PolynomialJSets.exists_greedy
    (fun n (g : ℕ → ℕ × Finset ℕ) x => 0 ∈ x.2 ∧ (∀ p ∈ x.2, 10 * (1 + p) < x.1) ∧
      (∀ m < n, ∀ q ∈ (g m).2, 10 * ((g m).1 + q) < x.1) ∧ Test g n x.2 ∧
      (0 ∈ proposal n → Test g n (proposal n) → x.2 = proposal n))
    (fun n g g' h x => by
      rintro ⟨h1, h2, h3, h4, h5⟩
      refine ⟨h1, h2, fun m hm => ?_, (test_congr h _).1 h4, fun h6 h7 =>
        h5 h6 ((test_congr h _).2 h7)⟩
      rw [← h m hm]
      exact h3 m hm)
    (fun n g => by
      obtain ⟨P, h1, h2, h3⟩ : ∃ P, 0 ∈ P ∧ Test g n P ∧
          (0 ∈ proposal n → Test g n (proposal n) → P = proposal n) := by
        by_cases h : 0 ∈ proposal n ∧ Test g n (proposal n)
        · exact ⟨_, h.1, h.2, fun _ _ => rfl⟩
        · exact ⟨{0}, mem_singleton_self 0, test_zero g n, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
      refine ⟨(∑ p ∈ P, 10 * (1 + p) + ∑ m ∈ range n, ∑ q ∈ (g m).2, 10 * ((g m).1 + q) + 1, P),
        h1, fun p hp => ?_, fun m hm q hq => ?_, h2, h3⟩
      · have := single_le_sum (f := fun p => 10 * (1 + p)) (fun _ _ => Nat.zero_le _) hp
        dsimp only at this ⊢
        omega
      · have h4 := single_le_sum (f := fun q => 10 * ((g m).1 + q)) (fun _ _ => Nat.zero_le _) hq
        have h5 := single_le_sum (f := fun m => ∑ q ∈ (g m).2, 10 * ((g m).1 + q))
          (fun _ _ => Nat.zero_le _) (mem_range.2 hm)
        dsimp only at h4 h5 ⊢
        omega)
  exact ⟨g, ⟨fun n => (hg n).2.1, fun m n h => (hg n).2.2.1 m h⟩, fun n => (hg n).1,
    fun n => (hg n).2.2.2.1, fun n => (hg n).2.2.2.2⟩

/-- The number `x` belongs to block `i`. -/
def InBlock (g : ℕ → ℕ × Finset ℕ) (i x : ℕ) : Prop := ∃ p ∈ (g i).2, x = (g i).1 + p

/-- The position of an element in its block. -/
noncomputable def rank (P : Finset ℕ) (p : ℕ) : ℕ := #(P.filter (· < p))

theorem rank_lt {P : Finset ℕ} {p : ℕ} (hp : p ∈ P) : rank P p < #P :=
  card_lt_card (filter_ssubset.2 ⟨p, hp, lt_irrefl p⟩)

theorem rank_inj {P : Finset ℕ} {p q : ℕ} (hp : p ∈ P) (hq : q ∈ P) (h : rank P p = rank P q) :
    p = q := by
  have key : ∀ {p q}, p ∈ P → p < q → rank P p < rank P q := fun {p q} hp h =>
    card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun x hx => mem_filter.2
      ⟨(mem_filter.1 hx).1, (mem_filter.1 hx).2.trans h⟩, fun h1 =>
        lt_irrefl p (mem_filter.1 (h1.symm ▸ mem_filter.2 ⟨hp, h⟩ : p ∈ P.filter (· < p))).2⟩)
  rcases lt_trichotomy p q with h1 | h1 | h1
  · exact absurd h (key hp h1).ne
  · exact h1
  · exact absurd h (key hq h1).ne'

namespace Built

variable {g : ℕ → ℕ × Finset ℕ} (hg : Built g)
include hg

theorem le_start (n : ℕ) : n ≤ (g n).1 := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have := hg.gap n (n + 1) (Nat.lt_succ_self n) 0 (hg.zero_mem n)
    omega

/-- Elements of different blocks differ by a factor greater than ten. -/
theorem mul_lt {i j x y : ℕ} (hx : InBlock g i x) (hy : InBlock g j y) (h : i < j) :
    10 * x < (g j).1 ∧ 10 * x < y := by
  obtain ⟨p, hp, rfl⟩ := hx
  obtain ⟨q, hq, rfl⟩ := hy
  have := hg.gap i j h p hp
  omega

theorem bounds {i x : ℕ} (hx : InBlock g i x) : (g i).1 ≤ x ∧ 10 * x < 11 * (g i).1 := by
  obtain ⟨p, hp, rfl⟩ := hx
  have := hg.offset i p hp
  omega

/-- Three terms of a progression in the union of the blocks belong to the same block. -/
theorem progression {t w i₀ i₁ i₂ : ℕ} (h0 : InBlock g i₀ t)
    (h1 : InBlock g i₁ (t + w)) (h2 : InBlock g i₂ (t + 2 * w)) : i₀ = i₁ ∧ i₁ = i₂ := by
  have b0 := hg.bounds h0
  have b1 := hg.bounds h1
  have b2 := hg.bounds h2
  have h3 : i₁ = i₂ := by
    rcases lt_trichotomy i₁ i₂ with h | h | h
    · have := hg.mul_lt h1 h2 h; omega
    · exact h
    · have := hg.mul_lt h2 h1 h; omega
  subst h3
  refine ⟨?_, rfl⟩
  rcases lt_trichotomy i₀ i₁ with h | h | h
  · have := hg.mul_lt h0 h1 h; omega
  · exact h
  · have := hg.mul_lt h1 h0 h; omega

omit hg in
theorem diffs_of {i x r : ℕ} (hr : 0 < r) (hx : InBlock g i x) (hy : InBlock g i (x + r)) :
    r ∈ diffs (g i).2 := by
  obtain ⟨p, hp, rfl⟩ := hx
  obtain ⟨q, hq, h⟩ := hy
  exact ⟨hr, p, hp, by rwa [show p + r = q by omega]⟩

/-- The union of the blocks does not contain the twelve numbers of the example. -/
theorem no_image {a b c d w : ℕ} (ha : 0 < a) (hw : 0 < w) (hab : 2 * a < b) (hbc : 2 * b < c)
    (hd : d + a = c + b) (h : ∀ t ∈ ({a, b, c, d} : Finset ℕ), ∀ j < 3, ∃ i, InBlock g i (t + j * w)) :
    False := by
  -- each of the four numbers is in a block with the difference `w`
  have key : ∀ t ∈ ({a, b, c, d} : Finset ℕ),
      ∃ i, InBlock g i t ∧ w ∈ diffs (g i).2 := by
    intro t ht
    obtain ⟨i₀, h1⟩ := h t ht 0 (by omega)
    obtain ⟨i₁, h2⟩ := h t ht 1 (by omega)
    obtain ⟨i₂, h3⟩ := h t ht 2 (by omega)
    rw [zero_mul, add_zero] at h1
    rw [one_mul] at h2
    obtain ⟨rfl, rfl⟩ := hg.progression h1 h2 h3
    exact ⟨_, h1, diffs_of hw h1 h2⟩
  obtain ⟨i, a1, a2⟩ := key a (by simp)
  obtain ⟨j, b1, b2⟩ := key b (by simp)
  obtain ⟨k, c1, c2⟩ := key c (by simp)
  obtain ⟨l, d1, d2⟩ := key d (by simp)
  have step : ∀ {i j x y}, InBlock g i x → InBlock g j y → 0 < x → 2 * x < y → i < j := by
    intro i j x y hx hy h0 hxy
    rcases lt_trichotomy i j with h | h | h
    · exact h
    · subst h
      have := hg.bounds hx
      have := hg.bounds hy
      omega
    · have := hg.mul_lt hy hx h; omega
  have hij := step a1 b1 ha hab
  have hjk := step b1 c1 (by omega) hbc
  have hkl : k = l := by
    rcases lt_trichotomy k l with h | h | h
    · have := hg.mul_lt c1 d1 h; omega
    · exact h
    · have := hg.mul_lt d1 c1 h; omega
  subst hkl
  -- the difference `b - a` appears in the block of `c` and `d`
  have hs : b - a ∈ diffs (g k).2 := diffs_of (x := c) (by omega) c1
    (by rwa [show c + (b - a) = d by omega])
  refine (hg.test k).2 w c2 (b - a) hs (max #(g i).2 #(g j).2) ?_ ⟨i, j, hij, hjk,
    le_max_left _ _, le_max_right _ _, ?_⟩
  · rcases max_choice #(g i).2 #(g j).2 with h | h <;> rw [h]
    · exact (hg.test i).1 w a2
    · exact (hg.test j).1 w b2
  · obtain ⟨p, hp, rfl⟩ := a1
    obtain ⟨q, hq, rfl⟩ := b1
    exact ⟨p, hp, q, hq, by omega⟩

end Built

namespace Spaced

variable {g : ℕ → ℕ × Finset ℕ} (hg : Spaced g)
include hg

/-- Two differences with the same positions, where the larger one exceeds the smaller one by at most
its size, have the same upper element. This bounds the lower element. -/
theorem compare {i j i' j' u v u' v' D s : ℕ} (hij : i < j) (hij' : i' < j') (hu : u ∈ (g i).2)
    (hv : v ∈ (g j).2) (hu' : u' ∈ (g i').2) (hv' : v' ∈ (g j').2)
    (e : (g j).1 + v = (g i).1 + u + D) (e' : (g j').1 + v' = (g i').1 + u' + (D + s))
    (hs : 0 < s) (hsD : s ≤ D) (r1 : rank (g i).2 u = rank (g i').2 u')
    (r2 : rank (g j).2 v = rank (g j').2 v') :
    (g i).1 + u = (g i').1 + u' + s ∧ (g i).1 + u ≤ 2 * s := by
  have a1 := hg.gap i j hij u hu
  have a2 := hg.gap i' j' hij' u' hu'
  have a3 := hg.offset j v hv
  have a4 := hg.offset j' v' hv'
  have hj : j = j' := by
    rcases lt_trichotomy j j' with h | h | h
    · have := hg.gap j j' h v hv; omega
    · exact h
    · have := hg.gap j' j h v' hv'; omega
  subst hj
  obtain rfl := rank_inj hv hv' r2
  refine ⟨by omega, ?_⟩
  rcases lt_trichotomy i' i with h | h | h
  · have := hg.gap i' i h u' hu'
    have := hg.offset i u hu
    omega
  · subst h
    obtain rfl := rank_inj hu hu' r1
    omega
  · have := hg.gap i i' h u hu
    omega

/-- **The lemma on differences between blocks of bounded size.** For any blocks that are short and
widely spaced they do not contain a translate of all nonempty finite sums of a sequence of positive
integers. -/
theorem no_translate {h c₀ : ℕ} {t : ℕ → ℕ} (ht : ∀ i, 0 < t i)
    (hE : ∀ I : Finset ℕ, I.Nonempty → ∃ n, c₀ + ∑ i ∈ I, t i ∈ E g n h) : False := by
  -- witnesses, with their positions as colours
  have h1 : ∀ I : Finset ℕ, ∃ q : (ℕ × ℕ) × ℕ × ℕ, I.Nonempty → q.1.1 < q.1.2 ∧
      #(g q.1.1).2 ≤ h ∧ #(g q.1.2).2 ≤ h ∧ q.2.1 ∈ (g q.1.1).2 ∧ q.2.2 ∈ (g q.1.2).2 ∧
      (g q.1.2).1 + q.2.2 = (g q.1.1).1 + q.2.1 + (c₀ + ∑ i ∈ I, t i) := by
    intro I
    by_cases hI : I.Nonempty
    · obtain ⟨n, i, j, h1, -, h2, h3, u, hu, v, hv, h4⟩ := hE I hI
      exact ⟨((i, j), u, v), fun _ => ⟨h1, h2, h3, hu, hv, h4⟩⟩
    · exact ⟨((0, 0), 0, 0), fun h => absurd h hI⟩
  choose q hq using h1
  let col : Finset ℕ → Fin (h + 1) × Fin (h + 1) := fun I =>
    (⟨min h (rank (g (q I).1.1).2 (q I).2.1), by omega⟩,
      ⟨min h (rank (g (q I).1.2).2 (q I).2.2), by omega⟩)
  obtain ⟨B, hB, hBlt, k, hk⟩ := PolynomialJSets.hindman_blocks col
  let s : ℕ → ℕ := fun i => ∑ x ∈ B i, t x
  have hs : ∀ i, 1 ≤ s i := fun i => sum_pos (fun x _ => ht x) (hB i)
  let D : Finset ℕ → ℕ := fun I => ∑ i ∈ I, s i
  have hD : ∀ I : Finset ℕ, D I = ∑ x ∈ I.biUnion B, t x := fun I =>
    (PolynomialJSets.sum_blocks hBlt t I).symm
  have hcard : ∀ I : Finset ℕ, #I ≤ D I := fun I => by
    have := card_nsmul_le_sum I s 1 fun i _ => hs i
    simpa using this
  have key : ∀ I K : Finset ℕ, K.Nonempty → I.Nonempty → Disjoint I K → D K ≤ D I →
      D K ≤ (g (q (I.biUnion B)).1.1).1 + (q (I.biUnion B)).2.1 ∧
        (g (q (I.biUnion B)).1.1).1 + (q (I.biUnion B)).2.1 ≤ 2 * D K := by
    intro I K hK hI hIK hle
    have hne : ∀ {I : Finset ℕ}, I.Nonempty → (I.biUnion B).Nonempty := fun h =>
      h.biUnion fun i _ => hB i
    have hI' : (I ∪ K).Nonempty := hI.mono subset_union_left
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hq _ (hne hI)
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hq _ (hne hI')
    have hU : D (I ∪ K) = D I + D K := sum_union hIK
    rw [← hD] at a6 b6
    rw [hU, ← add_assoc c₀] at b6
    have hcol := (hk I hI).trans (hk (I ∪ K) hI').symm
    simp only [col, Prod.mk.injEq, Fin.mk.injEq] at hcol
    have r1 := rank_lt a4
    have r2 := rank_lt a5
    have r3 := rank_lt b4
    have r4 := rank_lt b5
    have hK' : 0 < D K := hK.card_pos.trans_le (hcard K)
    have := hg.compare a1 b1 a4 a5 b4 b5 a6 b6 hK' (by omega) (by omega) (by omega)
    omega
  set d := D {0}
  set K : Finset ℕ := Ico 1 (2 + 2 * d) with hK
  set I : Finset ℕ := Ico (2 + 2 * d) (2 + 2 * d + (d + D K + 1)) with hI
  have h1 : 2 * d + 1 ≤ D K := by
    refine le_trans (le_of_eq ?_) (hcard K)
    rw [hK, Nat.card_Ico]
    omega
  have h2 : d + D K + 1 ≤ D I := by
    refine le_trans (le_of_eq ?_) (hcard I)
    rw [hI, Nat.card_Ico]
    omega
  have hIne : I.Nonempty := nonempty_Ico.2 (by omega)
  have h3 := key I {0} (singleton_nonempty 0) hIne (disjoint_singleton_right.2 fun h => by
    have := (Finset.mem_Ico.1 h).1; omega) (by change d ≤ _; omega)
  have h4 := key I K (nonempty_Ico.2 (by omega)) hIne (Finset.disjoint_left.2 fun x hx hx' => by
    have := (Finset.mem_Ico.1 hx).1
    have := (Finset.mem_Ico.1 hx').2
    omega) (by omega)
  change _ ∧ _ ≤ 2 * d at h3
  omega

end Spaced

end HindmanStraussDensityJ
