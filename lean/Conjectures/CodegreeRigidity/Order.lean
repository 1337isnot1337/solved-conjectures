import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Averages over all vertex orders

`avgGain g T` is the expectation of `g (T')` where `T'` is the set of those elements of `T` that
come before a further element in a uniformly random order of all of them.  The main lemma of this
file, `sum_avgGain_le`, replaces the random order in the proof of Villányi's Lemma 3.2 by an
induction over the last vertex.
-/

open Finset

namespace CodegreeRigidity

set_option linter.unusedSectionVars false

variable {V : Type*} [DecidableEq V]

/-- The expectation of `g` at the set of predecessors: its size is uniform on `0, …, |T|`, and
for a given size all subsets are equally likely. -/
noncomputable def avgGain (g : Finset V → ℝ) (T : Finset V) : ℝ :=
  (∑ A ∈ T.powerset, g A / (T.card.choose A.card : ℝ)) / (T.card + 1)

theorem avgGain_rec (g : Finset V → ℝ) (T : Finset V) :
    ((T.card : ℝ) + 1) * avgGain g T = g T + ∑ u ∈ T, avgGain g (T.erase u) := by
  have h1 : ((T.card : ℝ) + 1) * avgGain g T =
      ∑ A ∈ T.powerset, g A / (T.card.choose A.card : ℝ) := by
    unfold avgGain
    field_simp
  rw [h1, ← Finset.add_sum_erase _ _ (Finset.mem_powerset_self T), Nat.choose_self, Nat.cast_one,
    div_one]
  congr 1
  have h2 : ∀ u ∈ T, avgGain g (T.erase u) =
      ∑ A ∈ T.powerset.erase T, if u ∈ A then 0 else
        g A / ((T.card - 1).choose A.card : ℝ) / T.card := by
    intro u hu
    have hc : (T.erase u).card = T.card - 1 := Finset.card_erase_of_mem hu
    have hpos : 0 < T.card := Finset.card_pos.2 ⟨u, hu⟩
    have hc' : ((T.card - 1 : ℕ) : ℝ) + 1 = T.card := by
      rw [Nat.cast_sub (by omega : 1 ≤ T.card)]; simp
    unfold avgGain
    rw [hc, hc', Finset.sum_div, Finset.sum_ite, Finset.sum_const_zero, zero_add]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext A
    simp only [Finset.mem_powerset, Finset.mem_filter, Finset.mem_erase, Finset.subset_erase]
    constructor
    · rintro ⟨h, h'⟩
      exact ⟨⟨fun e => h' (e ▸ hu), h⟩, h'⟩
    · rintro ⟨⟨_, h⟩, h'⟩
      exact ⟨h, h'⟩
  rw [Finset.sum_congr rfl h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun A hA => ?_
  rw [Finset.mem_erase, Finset.mem_powerset] at hA
  have hlt : A.card < T.card := Finset.card_lt_card (hA.2.ssubset_of_ne hA.1)
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
  have hcard : ({u ∈ T | u ∉ A}).card = T.card - A.card := by
    rw [← Finset.sdiff_eq_filter, Finset.card_sdiff_of_subset hA.2]
  rw [hcard]
  obtain ⟨n, hn⟩ : ∃ n, T.card = n + 1 := ⟨T.card - 1, by omega⟩
  rw [hn] at hlt ⊢
  simp only [Nat.add_sub_cancel]
  have e1 : (n + 1) * n.choose A.card = (n + 1).choose A.card * (n + 1 - A.card) := by
    rw [← Nat.choose_mul_succ_eq, Nat.mul_comm]
  have e2 : ((n : ℝ) + 1) * n.choose A.card = (n + 1).choose A.card * ((n + 1 - A.card : ℕ) : ℝ) :=
    by exact_mod_cast e1
  have p1 : (0 : ℝ) < n.choose A.card := by exact_mod_cast Nat.choose_pos (by omega)
  have p2 : (0 : ℝ) < (n + 1).choose A.card := by exact_mod_cast Nat.choose_pos (by omega)
  have p3 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  push_cast
  field_simp
  linear_combination (g A) * e2

/-- If each vertex `x`, added last to a set `S`, increases `f` by at least `g x` of its
neighbourhood in `S`, then `f` is at least the sum of the average gains. -/
theorem sum_avgGain_le (nb : V → Finset V) (hnb : ∀ x, x ∉ nb x) (f : Finset V → ℝ)
    (g : V → Finset V → ℝ) (U : Finset V) (h0 : 0 ≤ f ∅)
    (h : ∀ S ⊆ U, ∀ x ∈ S, f (S.erase x) + g x (S ∩ nb x) ≤ f S) (S : Finset V) (hS : S ⊆ U) :
    ∑ v ∈ S, avgGain (g v) (S ∩ nb v) ≤ f S := by
  induction hn : S.card generalizing S with
  | zero => rw [Finset.card_eq_zero.1 hn]; simpa using h0
  | succ n ih =>
    have h1 : ∀ x ∈ S, ∑ v ∈ S.erase x, avgGain (g v) (S.erase x ∩ nb v) + g x (S ∩ nb x) ≤ f S :=
      fun x hx => (add_le_add_left (ih (S.erase x) ((Finset.erase_subset _ _).trans hS)
        (by rw [Finset.card_erase_of_mem hx, hn]; rfl)) _).trans (h S hS x hx)
    have h2 := Finset.sum_le_sum h1
    rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib] at h2
    have h3 : ∑ x ∈ S, ∑ v ∈ S.erase x, avgGain (g v) (S.erase x ∩ nb v) =
        ∑ v ∈ S, ∑ x ∈ S.erase v, avgGain (g v) (S.erase x ∩ nb v) := by
      refine Finset.sum_comm' fun x v => ?_
      simp only [Finset.mem_erase]
      constructor
      · rintro ⟨a, b, c⟩; exact ⟨⟨b.symm, a⟩, c⟩
      · rintro ⟨⟨a, b⟩, c⟩; exact ⟨b, a.symm, c⟩
    have h4 : ∀ v ∈ S, ∑ x ∈ S.erase v, avgGain (g v) (S.erase x ∩ nb v) + g v (S ∩ nb v) =
        S.card * avgGain (g v) (S ∩ nb v) := by
      intro v hv
      set T := S ∩ nb v
      have hTS : T ⊆ S.erase v := fun x hx => by
        rw [Finset.mem_inter] at hx
        exact Finset.mem_erase.2 ⟨fun e => hnb v (e ▸ hx.2), hx.1⟩
      have e1 : ∀ x ∈ S.erase v, avgGain (g v) (S.erase x ∩ nb v) = avgGain (g v) (T.erase x) :=
        fun x _ => by rw [Finset.erase_inter]
      rw [Finset.sum_congr rfl e1, ← Finset.sum_sdiff hTS]
      have e2 : ∀ x ∈ S.erase v \ T, avgGain (g v) (T.erase x) = avgGain (g v) T :=
        fun x hx => by rw [Finset.erase_eq_of_notMem (Finset.mem_sdiff.1 hx).2]
      rw [Finset.sum_congr rfl e2, Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff_of_subset hTS,
        Finset.card_erase_of_mem hv]
      have hle : T.card ≤ S.card - 1 := by
        rw [← Finset.card_erase_of_mem hv]; exact Finset.card_le_card hTS
      have hpos : 1 ≤ S.card := by omega
      have hr := avgGain_rec (g v) T
      rw [Nat.cast_sub hle, Nat.cast_sub hpos]
      push_cast
      linarith
    rw [h3, ← Finset.sum_add_distrib, Finset.sum_congr rfl h4, ← Finset.mul_sum] at h2
    have hpos : (0 : ℝ) < S.card := by rw [hn]; positivity
    exact le_of_mul_le_mul_left h2 hpos

theorem avgGain_layers (g : Finset V → ℝ) (T : Finset V) :
    ((T.card : ℝ) + 1) * avgGain g T = ∑ i ∈ Finset.range (T.card + 1),
      (∑ A ∈ T.powersetCard i, g A) / (T.card.choose i : ℝ) := by
  have h1 : ((T.card : ℝ) + 1) * avgGain g T =
      ∑ A ∈ T.powerset, g A / (T.card.choose A.card : ℝ) := by
    unfold avgGain
    field_simp
  rw [h1, Finset.sum_powerset]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun A hA => by rw [(Finset.mem_powersetCard.1 hA).2]

theorem layer_const {T : Finset V} {i : ℕ} (hi : i ≤ T.card) (c : ℝ) (g : Finset V → ℝ)
    (hg : ∀ A ∈ T.powersetCard i, g A = c) :
    (∑ A ∈ T.powersetCard i, g A) / (T.card.choose i : ℝ) = c := by
  rw [Finset.sum_congr rfl hg, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
  have : (0 : ℝ) < T.card.choose i := by exact_mod_cast Nat.choose_pos hi
  field_simp

/-- Villányi's Lemma 2.5: if a clique with at least `d - 1` vertices extends to only one maximal
clique, and `T` is not a clique, then at most the fraction `(n - m) / n` of the `m`-subsets of `T`
are cliques, for `m ≥ d + 1` and `n = |T|`. -/
theorem card_cliques_le (G : SimpleGraph V) (T : Finset V) {d m : ℕ}
    (hT : ¬ G.IsClique (T : Set V))
    (hext : ∀ S ⊆ T, G.IsClique (S : Set V) → d ≤ S.card + 1 → ∀ a ∈ T, ∀ b ∈ T, a ≠ b →
      (∀ s ∈ S, G.Adj a s) → (∀ s ∈ S, G.Adj b s) → G.Adj a b)
    (hm : d + 1 ≤ m) (hmn : m ≤ T.card) (P : Finset V → Prop) [DecidablePred P]
    (hP : ∀ S, P S ↔ G.IsClique (S : Set V)) :
    ({A ∈ T.powersetCard m | P A}).card * T.card ≤ T.card.choose m * (T.card - m) := by
  obtain ⟨m, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
  -- a clique of size `m` does not extend by every vertex of `T`
  have hu : ∀ S ⊆ T, G.IsClique (S : Set V) → S.card = m →
      ∃ u ∈ T, u ∉ S ∧ ¬ G.IsClique (insert u S : Set V) := by
    intro S hS hc hcard
    by_contra hcon
    push Not at hcon
    apply hT
    have hadj : ∀ u ∈ T, u ∉ S → ∀ s ∈ S, G.Adj u s := by
      intro u hu huS s hs
      have := hcon u hu huS
      rw [SimpleGraph.isClique_insert] at this
      exact this.2 s hs (fun e => huS (e ▸ hs))
    intro a ha b hb hab
    by_cases haS : a ∈ S
    · by_cases hbS : b ∈ S
      · exact hc haS hbS hab
      · exact (hadj b hb hbS a haS).symm
    · by_cases hbS : b ∈ S
      · exact hadj a ha haS b hbS
      · exact hext S hS hc (by omega) a ha b hb hab (hadj a ha haS) (hadj b hb hbS)
  set 𝒜 := {A ∈ T.powersetCard m | P A} with h𝒜
  set ℬ := {A ∈ T.powersetCard (m + 1) | P A} with hℬ
  have hA : ∀ S ∈ 𝒜, S ⊆ T ∧ S.card = m ∧ G.IsClique (S : Set V) := by
    intro S hS
    rw [h𝒜, Finset.mem_filter, Finset.mem_powersetCard, hP] at hS
    exact ⟨hS.1.1, hS.1.2, hS.2⟩
  have hB : ∀ S ∈ ℬ, S ⊆ T ∧ S.card = m + 1 ∧ G.IsClique (S : Set V) := by
    intro S hS
    rw [hℬ, Finset.mem_filter, Finset.mem_powersetCard, hP] at hS
    exact ⟨hS.1.1, hS.1.2, hS.2⟩
  have hu' : ∀ S : Finset V, ∃ u, S ∈ 𝒜 →
      u ∈ T ∧ u ∉ S ∧ ¬ G.IsClique (insert u S : Set V) := by
    intro S
    by_cases hS : S ∈ 𝒜
    · obtain ⟨u, h1, h2, h3⟩ := hu S (hA S hS).1 (hA S hS).2.2 (hA S hS).2.1
      exact ⟨u, fun _ => ⟨h1, h2, h3⟩⟩
    · by_cases hV : Nonempty V
      · exact ⟨hV.some, fun h => absurd h hS⟩
      · exfalso
        apply hT
        intro a
        exact absurd ⟨a⟩ hV
  choose u hu' using hu'
  -- double counting
  have hdc : ℬ.card * (m + 1) ≤ 𝒜.card * (T.card - (m + 1)) := by
    refine Finset.card_mul_le_card_mul' (fun S B => S ⊆ B) ?_ ?_
    · intro B hBm
      obtain ⟨hBT, hBc, hBq⟩ := hB B hBm
      have : B.powersetCard m ⊆ Finset.bipartiteBelow (fun S B => S ⊆ B) 𝒜 B := by
        intro S hS
        rw [Finset.mem_powersetCard] at hS
        rw [Finset.mem_bipartiteBelow]
        refine ⟨?_, hS.1⟩
        rw [h𝒜, Finset.mem_filter, Finset.mem_powersetCard, hP]
        exact ⟨⟨hS.1.trans hBT, hS.2⟩, hBq.subset (by exact_mod_cast hS.1)⟩
      have h2 := Finset.card_le_card this
      rwa [Finset.card_powersetCard, hBc, Nat.choose_succ_self_right] at h2
    · intro S hS
      obtain ⟨hST, hSc, hSq⟩ := hA S hS
      obtain ⟨hu1, hu2, hu3⟩ := hu' S hS
      have : Finset.bipartiteAbove (fun S B => S ⊆ B) ℬ S ⊆
          ((T \ S).erase (u S)).image (fun x => insert x S) := by
        intro B hBm
        rw [Finset.mem_bipartiteAbove] at hBm
        obtain ⟨hBT, hBc, hBq⟩ := hB B hBm.1
        obtain ⟨x, hx⟩ : ∃ x, B \ S = {x} := by
          rw [← Finset.card_eq_one, Finset.card_sdiff_of_subset hBm.2]; omega
        have hxB : x ∈ B \ S := by rw [hx]; exact Finset.mem_singleton_self x
        rw [Finset.mem_sdiff] at hxB
        have hBi : insert x S = B := by
          rw [Finset.insert_eq, ← hx, Finset.sdiff_union_of_subset hBm.2]
        rw [Finset.mem_image]
        refine ⟨x, ?_, hBi⟩
        rw [Finset.mem_erase, Finset.mem_sdiff]
        refine ⟨fun e => hu3 ?_, hBT hxB.1, hxB.2⟩
        rw [← e]
        have : (insert x S : Set V) = (B : Set V) := by rw [← hBi]; simp
        rw [this]
        exact hBq
      refine (Finset.card_le_card this).trans (Finset.card_image_le.trans ?_)
      rw [Finset.card_erase_of_mem (Finset.mem_sdiff.2 ⟨hu1, hu2⟩), Finset.card_sdiff_of_subset hST]
      omega
  -- the injection
  have hinj : 𝒜.card + ℬ.card ≤ T.card.choose (m + 1) := by
    have hi : Set.InjOn (fun S => insert (u S) S) (𝒜 : Set (Finset V)) := by
      intro S hS S' hS' he
      by_contra hne
      obtain ⟨hST, hSc, hSq⟩ := hA S hS
      obtain ⟨hST', hSc', hSq'⟩ := hA S' hS'
      obtain ⟨hu1, hu2, hu3⟩ := hu' S hS
      obtain ⟨hu1', hu2', hu3'⟩ := hu' S' hS'
      simp only at he
      have huu : u S ≠ u S' := by
        intro e
        apply hne
        rw [← Finset.erase_insert hu2, he, e, Finset.erase_insert hu2']
      have m1 : u S' ∈ S := by
        have : u S' ∈ insert (u S) S := he ▸ Finset.mem_insert_self _ _
        exact (Finset.mem_insert.1 this).resolve_left huu.symm
      have m2 : u S ∈ S' := by
        have : u S ∈ insert (u S') S' := he ▸ Finset.mem_insert_self _ _
        exact (Finset.mem_insert.1 this).resolve_left huu
      have m3 : ∀ s ∈ S.erase (u S'), s ∈ S' := by
        intro s hs
        rw [Finset.mem_erase] at hs
        have : s ∈ insert (u S') S' := he ▸ Finset.mem_insert_of_mem hs.2
        exact (Finset.mem_insert.1 this).resolve_left hs.1
      have hadj : ∀ s ∈ S.erase (u S'), G.Adj (u S) s := fun s hs =>
        hSq' m2 (m3 s hs) (fun e => hu2 (e ▸ Finset.mem_of_mem_erase hs))
      have hadj' : ∀ s ∈ S.erase (u S'), G.Adj (u S') s := fun s hs =>
        hSq m1 (Finset.mem_of_mem_erase hs) (Finset.ne_of_mem_erase hs).symm
      have hab := hext (S.erase (u S')) ((Finset.erase_subset _ _).trans hST)
        (hSq.subset (by exact_mod_cast Finset.erase_subset _ _))
        (by rw [Finset.card_erase_of_mem m1]; omega) (u S) hu1 (u S') hu1' huu hadj hadj'
      apply hu3
      rw [SimpleGraph.isClique_insert]
      refine ⟨hSq, fun s hs _ => ?_⟩
      by_cases h : s = u S'
      · rw [h]; exact hab
      · exact hadj s (Finset.mem_erase.2 ⟨h, hs⟩)
    rw [← Finset.card_image_of_injOn hi, ← Finset.card_union_of_disjoint, ← Finset.card_powersetCard]
    · apply Finset.card_le_card
      intro B hBm
      rcases Finset.mem_union.1 hBm with h | h
      · obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 h
        obtain ⟨hST, hSc, -⟩ := hA S hS
        obtain ⟨hu1, hu2, -⟩ := hu' S hS
        rw [Finset.mem_powersetCard, Finset.card_insert_of_notMem hu2, hSc]
        exact ⟨Finset.insert_subset hu1 hST, rfl⟩
      · exact Finset.mem_of_mem_filter _ h
    · rw [Finset.disjoint_left]
      intro B hBm hB'
      obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 hBm
      apply (hu' S hS).2.2
      have := (hB _ hB').2.2
      rwa [Finset.coe_insert] at this
  obtain ⟨r, hr⟩ : ∃ r, T.card = m + 1 + r := ⟨T.card - (m + 1), by omega⟩
  have e : T.card - (m + 1) = r := by omega
  rw [e] at hdc ⊢
  calc ℬ.card * T.card = ℬ.card * (m + 1) + ℬ.card * r := by rw [hr]; ring
    _ ≤ 𝒜.card * r + ℬ.card * r := Nat.add_le_add_right hdc _
    _ = (𝒜.card + ℬ.card) * r := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hinj

theorem two_mul_sum_min {d k : ℕ} (h : d ≤ k) :
    2 * ∑ i ∈ Finset.range (k + 1), min (i : ℝ) d = 2 * d * (k + 1) - d * (d + 1) := by
  induction k, h using Nat.le_induction with
  | base =>
    have : ∀ n : ℕ, 2 * ∑ i ∈ Finset.range (n + 1), (i : ℝ) = n * (n + 1) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring
    rw [Finset.sum_congr rfl fun i hi => min_eq_left
      (by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)), this]
    ring
  | succ k hk ih =>
    rw [Finset.sum_range_succ, mul_add, ih, min_eq_right (by exact_mod_cast hk.trans k.le_succ)]
    push_cast
    ring

/-- The gain of a vertex whose earlier neighbours form the set `A`: `min |A| d`, and one more if
`A` has more than `d` elements and is not a clique. -/
noncomputable def cliqueGain (G : SimpleGraph V) (d : ℕ) (A : Finset V) : ℝ :=
  open Classical in
  min (A.card : ℝ) d + if d + 1 ≤ A.card ∧ ¬ G.IsClique (A : Set V) then 1 else 0

/-- Villányi's Lemma 3.2 at one vertex: the average gain is at least `d`. -/
theorem le_avgGain_cliqueGain (G : SimpleGraph V) (T : Finset V) {d : ℕ} (hd : 1 ≤ d)
    (hT : ¬ G.IsClique (T : Set V)) (hk : d * (d + 1) ≤ T.card)
    (hext : ∀ S ⊆ T, G.IsClique (S : Set V) → d ≤ S.card + 1 → ∀ a ∈ T, ∀ b ∈ T, a ≠ b →
      (∀ s ∈ S, G.Adj a s) → (∀ s ∈ S, G.Adj b s) → G.Adj a b) :
    (d : ℝ) ≤ avgGain (cliqueGain G d) T := by
  classical
  set k := T.card with hkdef
  have hdk : d ≤ k := le_trans (by nlinarith) hk
  have hk0 : 0 < k := by omega
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk0
  have hlayer : ∀ i ∈ Finset.range (k + 1), min (i : ℝ) d + (if d + 1 ≤ i then (i : ℝ) / k else 0) ≤
      (∑ A ∈ T.powersetCard i, cliqueGain G d A) / (k.choose i : ℝ) := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hch : (0 : ℝ) < k.choose i := by exact_mod_cast Nat.choose_pos hik
    by_cases hdi : d + 1 ≤ i
    · rw [ite_eq_left hdi]
      have h1 := card_cliques_le G T hT hext hdi hik (fun S => G.IsClique (S : Set V))
        (fun _ => Iff.rfl)
      rw [← hkdef] at h1
      have h1' : ((((T.powersetCard i).filter fun A : Finset V => G.IsClique (A : Set V)).card : ℕ) : ℝ) * k ≤
          k.choose i * (k - i) := by
        rw [← Nat.cast_sub hik]; exact_mod_cast h1
      have h2 : ∑ A ∈ T.powersetCard i, cliqueGain G d A = k.choose i * (min (i : ℝ) d + 1) -
          ((T.powersetCard i).filter fun A : Finset V => G.IsClique (A : Set V)).card := by
        have : ∀ A ∈ T.powersetCard i, cliqueGain G d A =
            (min (i : ℝ) d + 1) - if G.IsClique (A : Set V) then 1 else 0 := by
          intro A hA
          have hc := (Finset.mem_powersetCard.1 hA).2
          unfold cliqueGain
          rw [hc]
          by_cases hq : G.IsClique (A : Set V) <;> simp [hq, hdi]
        rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_powersetCard, nsmul_eq_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero,
          Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [h2, le_div_iff₀ hch]
      have h3 : ((((T.powersetCard i).filter fun A : Finset V => G.IsClique (A : Set V)).card : ℕ) : ℝ) ≤
          k.choose i * (k - i) / k := by rw [le_div_iff₀ hkr]; exact h1'
      have h4 : (k.choose i : ℝ) * (k - i) / k = k.choose i - i / k * k.choose i := by
        field_simp
      nlinarith
    · rw [ite_eq_right hdi, add_zero]
      refine (layer_const hik _ _ fun A hA => ?_).ge
      have hc := (Finset.mem_powersetCard.1 hA).2
      unfold cliqueGain
      rw [hc, ite_eq_right (fun h => hdi h.1), add_zero]
  have hsum := Finset.sum_le_sum hlayer
  rw [← avgGain_layers, ← hkdef, Finset.sum_add_distrib] at hsum
  have hs1 := two_mul_sum_min hdk
  have hs2 : 2 * ∑ i ∈ Finset.range (k + 1), (if d + 1 ≤ i then (i : ℝ) / k else 0) =
      (k * (k + 1) - d * (d + 1)) / k := by
    have : ∀ n : ℕ, d ≤ n → 2 * ∑ i ∈ Finset.range (n + 1), (if d + 1 ≤ i then (i : ℝ) / k else 0) =
        (n * (n + 1) - d * (d + 1)) / k := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base =>
        rw [Finset.sum_eq_zero fun i hi => ite_eq_right (by have := Finset.mem_range.1 hi; omega)]
        simp
      | succ n hn ih =>
        rw [Finset.sum_range_succ, mul_add, ih, ite_eq_left (by omega)]
        push_cast
        field_simp
        ring
    exact this k hdk
  have hkd : (d : ℝ) * (d + 1) ≤ k := by exact_mod_cast hk
  have h5 : (d : ℝ) * (d + 1) ≤ (k * (k + 1) - d * (d + 1)) / k := by
    rw [le_div_iff₀ hkr]
    nlinarith
  have h6 : ((k : ℝ) + 1) * d ≤ (k + 1) * avgGain (cliqueGain G d) T := by nlinarith
  exact le_of_mul_le_mul_left h6 (by positivity)

/-- The average of `min (U + 1) d` for `U` uniform on `0, …, |T|`. -/
theorem le_avgGain_min (T : Finset V) {d : ℕ} (hd : 1 ≤ d) (hT : d ≤ T.card) :
    ((d : ℝ) + 1) / 2 ≤ avgGain (fun A => min ((A.card : ℝ) + 1) d) T := by
  set k := T.card with hk
  have h1 := avgGain_layers (fun A => min ((A.card : ℝ) + 1) d) T
  rw [← hk, Finset.sum_congr rfl fun i hi => layer_const
    (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) (min ((i : ℝ) + 1) d) _
    fun A hA => by rw [(Finset.mem_powersetCard.1 hA).2]] at h1
  have h2 := two_mul_sum_min (d := d) (k := k + 1) (by omega)
  rw [Finset.sum_range_succ'] at h2
  push_cast at h2
  rw [min_eq_left (Nat.cast_nonneg d), add_zero, ← h1] at h2
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hk' : (d : ℝ) ≤ k := by exact_mod_cast hT
  have h3 : ((k : ℝ) + 1) * ((d + 1) / 2) ≤
      (k + 1) * avgGain (fun A => min ((A.card : ℝ) + 1) d) T := by
    nlinarith [mul_nonneg (sub_nonneg.2 hd') (by linarith : (0 : ℝ) ≤ k - (d - 1))]
  exact le_of_mul_le_mul_left h3 (by positivity)

end CodegreeRigidity
