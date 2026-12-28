import Conjectures.EssentialCrMatrixPreimages.Layers
import Conjectures.EssentialCrMatrixPreimages.Scalars
import Conjectures.JSetsPrescribedDifferences.Build
import Mathlib.Data.Fintype.Option

/-!
# Preimages of C-sets under image partition regular matrices

For an image partition regular matrix the preimage of a C-set in the positive integers is a C-set.
This is a theorem of Hindman and Strauss. The proof here handles the layers of the matrix one after
the other, starting from the last one, and uses one test of a J-set for each layer.
-/

open Finset Filter Matrix

namespace EssentialCrMatrixPreimages

open Scalar (toInt toInt_add toInt_injective exists_toInt)

attribute [local instance] Ultrafilter.add

section Sequence

variable {S : Type*} [AddCommSemigroup S] [Scalar S]

/-- If suitable elements exist for all members of an idempotent ultrafilter, then there are
sequences of them all of whose finite sums are suitable. Each element carries a finite set of row
numbers, and these sets are successive. -/
theorem exists_sum_sequence {p : Ultrafilter S} (hp : p + p = p) {T V I : Type*} [AddCommMonoid V]
    [Finite I] (v : T → V) (rows : T → Finset ℕ) (hrows : ∀ τ, (rows τ).Nonempty)
    (L : I → V → ℚ) (hL : ∀ i a b, L i (a + b) = L i a + L i b)
    (hstep : ∀ P ∈ p, ∀ n₀ : ℕ, ∃ τ, (∀ t ∈ rows τ, n₀ ≤ t) ∧
      ∀ i, ∃ y ∈ P, L i (v τ) = (toInt y : ℚ)) {P : Set S} (hP : P ∈ p) (n₀ : ℕ) :
    ∃ τ : ℕ → T, (∀ n, ∀ t ∈ rows (τ n), n₀ ≤ t) ∧
      (∀ m n, m ≠ n → Disjoint (rows (τ m)) (rows (τ n))) ∧
      ∀ F : Finset ℕ, F.Nonempty → ∀ i, ∃ y ∈ P, L i (∑ n ∈ F, v (τ n)) = (toInt y : ℚ) := by
  classical
  have hex : ∀ P ∈ p, ∀ n₀ : ℕ, ∃ τ, (∀ t ∈ rows τ, n₀ ≤ t) ∧
      ∀ i, ∃ y ∈ P, {z | y + z ∈ P} ∈ p ∧ L i (v τ) = (toInt y : ℚ) := fun P hP n₀ => by
    obtain ⟨τ, h1, h2⟩ := hstep _ (star_mem hp hP) n₀
    exact ⟨τ, h1, fun i => (h2 i).imp fun y hy => ⟨hy.1.1, hy.1.2, hy.2⟩⟩
  let Ok : Set S × T → Prop := fun σ => σ.1 ∈ p ∧ (∀ t ∈ rows σ.2, n₀ ≤ t) ∧
    ∀ i, ∃ y ∈ σ.1, {z | y + z ∈ σ.1} ∈ p ∧ L i (v σ.2) = (toInt y : ℚ)
  obtain ⟨τ₀, h1, h2⟩ := hex P hP n₀
  obtain ⟨σ, hσ0, hσ, hR⟩ := JSetsPrescribedDifferences.exists_run Ok
    (fun _ σ σ' => (∀ s ∈ rows σ.2, ∀ t ∈ rows σ'.2, s < t) ∧ σ'.1 ⊆ σ.1 ∧
      ∀ i, ∃ y ∈ σ.1, L i (v σ.2) = (toInt y : ℚ) ∧ ∀ z ∈ σ'.1, y + z ∈ σ.1)
    (P, τ₀) ⟨hP, h1, h2⟩ (by
      rintro - ⟨Q, τ⟩ ⟨hQ, -, h⟩
      choose y hy hy' hyL using h
      have hQ' : Q ∩ ⋂ i, {z | y i + z ∈ Q} ∈ p := inter_mem hQ (iInter_mem.2 hy')
      obtain ⟨τ', h3, h4⟩ := hex _ hQ' (max n₀ ((rows τ).sup id + 1))
      refine ⟨(_, τ'), ⟨hQ', fun t ht => le_trans (le_max_left _ _) (h3 t ht), h4⟩, ?_,
        Set.inter_subset_left, fun i => ⟨y i, hy i, hyL i, fun z hz => ?_⟩⟩
      · intro s hs t ht
        have h5 := le_trans (le_max_right _ _) (h3 t ht)
        have h6 : s ≤ (rows τ).sup id := Finset.le_sup (f := id) hs
        omega
      · exact Set.mem_iInter.1 hz.2 i)
  have hanti : Antitone fun n => (σ n).1 := antitone_nat_of_succ_le fun n => (hR n).2.1
  have hlt : ∀ m n, m < n → ∀ s ∈ rows (σ m).2, ∀ t ∈ rows (σ n).2, s < t := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => exact (hR m).1
    | succ n _ ih =>
      intro s hs t ht
      obtain ⟨u, hu⟩ := hrows (σ n).2
      exact (ih s hs u hu).trans ((hR n).1 u hu t ht)
  refine ⟨fun n => (σ n).2, fun n => (hσ n).2.1, fun m n hmn => ?_, fun F hF => ?_⟩
  · rw [Finset.disjoint_left]
    intro t ht ht'
    rcases lt_or_gt_of_ne hmn with h | h
    · exact lt_irrefl _ (hlt m n h t ht t ht')
    · exact lt_irrefl _ (hlt n m h t ht' t ht)
  · have key : ∀ F : Finset ℕ, F.Nonempty → ∀ n, (∀ m ∈ F, n ≤ m) →
        ∀ i, ∃ y ∈ (σ n).1, L i (∑ m ∈ F, v (σ m).2) = (toInt y : ℚ) := by
      intro F
      induction F using Finset.induction_on_min with
      | empty => exact fun h => absurd h not_nonempty_empty
      | insert a F haF ih =>
        intro _ n hn i
        have ha : a ∉ F := fun h => lt_irrefl _ (haF a h)
        obtain ⟨y, hy, hyL, hy'⟩ := (hR a).2.2 i
        have hna := hanti (hn a (mem_insert_self a F))
        rcases F.eq_empty_or_nonempty with rfl | hF
        · exact ⟨y, hna hy, by simpa using hyL⟩
        · obtain ⟨z, hz, hzL⟩ := ih hF (a + 1) (fun m hm => haF m hm) i
          refine ⟨y + z, hna (hy' z hz), ?_⟩
          rw [sum_insert ha, hL, hyL, hzL, toInt_add]
          push_cast
          rfl
    intro i
    have := key F hF 0 (fun _ _ => Nat.zero_le _) i
    rwa [hσ0] at this

end Sequence

variable {ι κ : Type*} [Fintype κ]

/-- For each member `P` of an idempotent ultrafilter of J-sets and `k` columns of integer vectors
there are a large integer vector `a` and a nonempty set `H` of rows such that, for each column, the
outputs of `a` plus the sum over `H` on the rows of `A` of rank at least `l` belong to `P`. The
proof is by induction on the number `n` of ranks from `l` on. -/
theorem layers_hit [Finite ι] {A : Matrix ι κ ℚ} {ρ : ι → ℕ} {g : ℕ → κ → ℚ}
    (hg : ∀ l j, 0 ≤ g l j)
    (hAg : ∀ l i, (ρ i = l → (A *ᵥ g l) i = 1) ∧ (l < ρ i → (A *ᵥ g l) i = 0))
    {p : Ultrafilter ℕ+} (hp : p + p = p) (hJ : ∀ B ∈ p, IsJSet B) {k : ℕ} (hk : 1 ≤ k)
    (x : ℕ → Fin k → κ → ℤ) {m : ℕ} (hm : ∀ i, ρ i < m) (n : ℕ) : ∀ l, m ≤ l + n →
    ∀ P ∈ p, ∀ N : ℕ, 0 < N → ∀ n₀ K : ℕ, ∃ (a : κ → ℤ) (H : Finset ℕ), H.Nonempty ∧
      (∀ t ∈ H, n₀ ≤ t) ∧ (∀ j, (K : ℤ) ≤ a j) ∧ (∀ j, (N : ℤ) ∣ a j) ∧
      (∀ c j, (N : ℤ) ∣ ∑ t ∈ H, x t c j) ∧
      ∀ c i, l ≤ ρ i → ∃ y ∈ P, im A (a + ∑ t ∈ H, x t c) i = (toInt y : ℚ) := by
  classical
  have := Fintype.ofFinite ι
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  induction n with
  | zero =>
    intro l hl P _ N hN n₀ K
    obtain ⟨n, hn, h⟩ := exists_dvd_sum N hN (Fin k × κ)
    obtain ⟨H, hH, h⟩ := h fun t b => x (n₀ + t) b.1 b.2
    let e : Fin n ↪ ℕ := ⟨fun t => n₀ + t, fun s t h => Fin.ext (by simpa using h)⟩
    refine ⟨fun _ => (N : ℤ) * K, H.map e, hH.map, ?_, fun j => ?_, fun j => dvd_mul_right _ _,
      fun c j => ?_, fun c i hi => absurd (hm i) (by omega)⟩
    · intro t ht
      obtain ⟨s, -, rfl⟩ := mem_map.1 ht
      exact Nat.le_add_right _ _
    · have : K ≤ N * K := Nat.le_mul_of_pos_left K hN
      change (K : ℤ) ≤ N * K
      exact_mod_cast this
    · rw [sum_map]
      exact h (c, j)
  | succ n ih =>
    intro l hl P hP N hN n₀ K
    have ih := ih (l + 1) (by omega)
    rcases isEmpty_or_nonempty {i // ρ i = l} with hR | hR
    · obtain ⟨a, H, h1, h2, h3, h4, h5, h6⟩ := ih P hP N hN n₀ K
      refine ⟨a, H, h1, h2, h3, h4, h5, fun c i hi => h6 c i ?_⟩
      have : ρ i ≠ l := fun h => hR.false ⟨i, h⟩
      omega
    obtain ⟨e, he, hge⟩ := exists_denominator (g l)
    choose g' hg' using hge
    obtain ⟨d, hd, hA⟩ := exists_clear A
    have hdN : 0 < d * (N * e) := by positivity
    -- the items used to form sums
    let T := {τ : (κ → ℤ) × Finset ℕ // τ.2.Nonempty ∧ (∀ j, (K : ℤ) ≤ τ.1 j) ∧
      (∀ j, ((d * (N * e) : ℕ) : ℤ) ∣ τ.1 j) ∧
      ∀ c j, ((d * (N * e) : ℕ) : ℤ) ∣ ∑ t ∈ τ.2, x t c j}
    let v : T → Fin k → κ → ℤ := fun τ c => τ.1.1 + ∑ t ∈ τ.1.2, x t c
    obtain ⟨τ, hτ0, hτd, hτ⟩ := exists_sum_sequence hp (T := T) v (fun τ => τ.1.2)
      (fun τ => τ.2.1) (fun (q : Fin k × {i // l + 1 ≤ ρ i}) w => im A (w q.1) q.2)
      (fun q a b => by rw [Pi.add_apply, map_add, Pi.add_apply])
      (fun P hP n₀ => by
        obtain ⟨a, H, h1, h2, h3, h4, h5, h6⟩ := ih P hP _ hdN n₀ K
        exact ⟨⟨(a, H), h1, h3, h4, h5⟩, h2, fun q => h6 q.1 q.2 q.2.2⟩) hP n₀
    have hv : ∀ n c i, ∃ m : ℤ, im A (v (τ n) c) i = m ∧ ((N * e : ℕ) : ℤ) ∣ m := by
      intro n c
      refine hA _ _ fun j => ?_
      simp only [v, Pi.add_apply, Finset.sum_apply]
      exact dvd_add ((τ n).2.2.2.1 j) ((τ n).2.2.2.2 c j)
    choose μ hμ hμd using hv
    let R := {i // ρ i = l}
    let C : ℕ → ℤ := fun n => (N * e : ℕ) * (1 + ∑ q : Fin k × R, |μ n q.1 q.2|)
    have hNe : (1 : ℤ) ≤ (N * e : ℕ) := by exact_mod_cast Nat.mul_pos hN he
    have hS0 : ∀ n, 0 ≤ ∑ q : Fin k × R, |μ n q.1 q.2| := fun n =>
      sum_nonneg fun _ _ => abs_nonneg _
    have hC : ∀ n (q : Fin k × R), 0 < C n + μ n q.1 q.2 := by
      intro n q
      have h1 : |μ n q.1 q.2| ≤ ∑ q : Fin k × R, |μ n q.1 q.2| :=
        single_le_sum (f := fun q : Fin k × R => |μ n q.1 q.2|) (fun _ _ => abs_nonneg _)
          (mem_univ q)
      have h2 := neg_abs_le (μ n q.1 q.2)
      have h3 : 1 * (1 + ∑ q : Fin k × R, |μ n q.1 q.2|) ≤ C n :=
        mul_le_mul_of_nonneg_right hNe (by linarith [hS0 n])
      linarith
    choose f hf using fun n q => exists_toInt (S := ℕ+) _ (hC n q)
    have hQ := inter_mem hP (multiples_mem hp (N * e) (Nat.mul_pos hN he))
    obtain ⟨b, F, hF, hb⟩ := (hJ _ hQ).good f
    let T₀ : ℤ := toInt b + ∑ n ∈ F, C n
    have hC0 : ∀ n, 0 ≤ C n := fun n => mul_nonneg (by omega) (by linarith [hS0 n])
    have hT0 : 0 ≤ T₀ := add_nonneg (Int.natCast_nonneg _) (sum_nonneg fun n _ => hC0 n)
    have hbT : ∀ q, toInt (shiftSum b (fun n => f n q) F) = T₀ + ∑ n ∈ F, μ n q.1 q.2 := by
      intro q
      rw [toInt_shiftSum, sum_congr rfl fun n _ => hf n q, sum_add_distrib, ← add_assoc]
    have hTd : ((N * e : ℕ) : ℤ) ∣ T₀ := by
      let q : Fin k × R := Classical.arbitrary _
      have h1 : ((N * e : ℕ) : ℤ) ∣ toInt (shiftSum b (fun n => f n q) F) := (hb q).2
      rw [hbT] at h1
      exact (dvd_add_left (dvd_sum fun n _ => hμd n q.1 q.2)).1 h1
    obtain ⟨T₁, hT₁⟩ := hTd
    have hw : ∀ j, (((N * T₁ * g' j : ℤ)) : ℚ) = (T₀ : ℚ) * g l j := by
      intro j
      rw [hT₁]
      push_cast
      rw [← hg']
      ring
    have hw0 : ∀ j, 0 ≤ (N : ℤ) * T₁ * g' j := by
      intro j
      have : (0 : ℚ) ≤ (T₀ : ℚ) * g l j := mul_nonneg (by exact_mod_cast hT0) (hg l j)
      rw [← hw] at this
      exact_mod_cast this
    have hNd : (N : ℤ) ∣ ((d * (N * e) : ℕ) : ℤ) := by
      exact_mod_cast (dvd_mul_right N e).mul_left d
    have hrows : ∀ c, ∑ t ∈ F.biUnion (fun n => (τ n).1.2), x t c =
        ∑ n ∈ F, ∑ t ∈ (τ n).1.2, x t c := fun c =>
      sum_biUnion fun m _ n _ hmn => hτd m n hmn
    refine ⟨(∑ n ∈ F, (τ n).1.1) + fun j => N * T₁ * g' j, F.biUnion fun n => (τ n).1.2,
      ?_, ?_, fun j => ?_, fun j => ?_, fun c j => ?_, fun c i hi => ?_⟩
    · obtain ⟨n, hn⟩ := hF
      obtain ⟨t, ht⟩ := (τ n).2.1
      exact ⟨t, mem_biUnion.2 ⟨n, hn, ht⟩⟩
    · intro t ht
      obtain ⟨n, -, ht⟩ := mem_biUnion.1 ht
      exact hτ0 n t ht
    · obtain ⟨n, hn⟩ := hF
      rw [Pi.add_apply, Finset.sum_apply]
      have h1 : (K : ℤ) ≤ (τ n).1.1 j := (τ n).2.2.1 j
      have h2 : (τ n).1.1 j ≤ ∑ n ∈ F, (τ n).1.1 j :=
        single_le_sum (f := fun n => (τ n).1.1 j)
          (fun n _ => (Int.natCast_nonneg K).trans ((τ n).2.2.1 j)) hn
      have h3 := hw0 j
      linarith
    · rw [Pi.add_apply, Finset.sum_apply]
      exact dvd_add (dvd_sum fun n _ => hNd.trans ((τ n).2.2.2.1 j))
        ((dvd_mul_right _ _).mul_right _)
    · have h1 := congrFun (hrows c) j
      simp only [Finset.sum_apply] at h1
      rw [h1]
      exact dvd_sum fun n _ => hNd.trans ((τ n).2.2.2.2 c j)
    · have h1 : (∑ n ∈ F, (τ n).1.1) + (fun j => N * T₁ * g' j) +
          ∑ t ∈ F.biUnion (fun n => (τ n).1.2), x t c =
          (∑ n ∈ F, v (τ n) c) + fun j => N * T₁ * g' j := by
        rw [hrows]
        simp only [v, sum_add_distrib]
        abel
      rw [h1, map_add, Pi.add_apply, im_of_cast A hw]
      rcases hi.eq_or_lt with hi | hi
      · refine ⟨_, (hb (c, ⟨i, hi.symm⟩)).1, ?_⟩
        rw [hbT, (hAg l i).1 hi.symm, map_sum, Finset.sum_apply, sum_congr rfl fun n _ => hμ n c i]
        push_cast
        ring
      · obtain ⟨y, hy, h2⟩ := hτ F hF (c, ⟨i, hi⟩)
        refine ⟨y, hy, ?_⟩
        rw [(hAg l i).2 hi, mul_zero, add_zero, ← h2]
        simp only [Finset.sum_apply]

/-- The same statement for all rows of an image partition regular matrix. -/
theorem ImagePartitionRegular.exists_hits [Finite ι] {A : Matrix ι κ ℚ}
    (hA : ImagePartitionRegular A) {p : Ultrafilter ℕ+} (hp : p + p = p)
    (hJ : ∀ B ∈ p, IsJSet B) {P : Set ℕ+} (hP : P ∈ p) {k : ℕ} (hk : 1 ≤ k)
    (x : ℕ → Fin k → κ → ℤ) (K : ℕ) : ∃ (a : κ → ℤ) (H : Finset ℕ), H.Nonempty ∧
      (∀ j, (K : ℤ) ≤ a j) ∧ ∀ c, Hits A P (a + ∑ t ∈ H, x t c) := by
  have := Fintype.ofFinite ι
  obtain ⟨ρ, g, hg, hAg⟩ := hA.exists_layers
  obtain ⟨a, H, h1, -, h2, -, -, h3⟩ := layers_hit hg hAg hp hJ hk x (m := univ.sup ρ + 1)
    (fun i => Nat.lt_succ_of_le (Finset.le_sup (mem_univ i))) (univ.sup ρ + 1) 0 (by omega)
    P hP 1 one_pos 0 K
  exact ⟨a, H, h1, h2, fun c i => h3 c i (Nat.zero_le _)⟩

/-- A member of an idempotent ultrafilter of J-sets contains the image of a vector with large
entries. -/
theorem ImagePartitionRegular.exists_large [Finite ι] {A : Matrix ι κ ℚ}
    (hA : ImagePartitionRegular A) {p : Ultrafilter ℕ+} (hp : p + p = p)
    (hJ : ∀ B ∈ p, IsJSet B) {P : Set ℕ+} (hP : P ∈ p) (K : ℕ) :
    ∃ y : κ → ℤ, (∀ j, (K : ℤ) ≤ y j) ∧ Hits A P y := by
  obtain ⟨a, H, -, h1, h2⟩ := hA.exists_hits hp hJ hP le_rfl (fun _ _ => 0) K
  exact ⟨a, h1, by simpa using h2 0⟩

/-- The preimage of a member of an idempotent ultrafilter of J-sets is a J-set. -/
theorem ImagePartitionRegular.isJSet_sol [Finite ι] {A : Matrix ι κ ℚ}
    (hA : ImagePartitionRegular A) {p : Ultrafilter ℕ+} (hp : p + p = p)
    (hJ : ∀ B ∈ p, IsJSet B) {P : Set ℕ+} (hP : P ∈ p) : IsJSet (sol A P : Set (κ → ℕ+)) := by
  intro k hk x
  obtain ⟨a, H, hH, h1, h2⟩ := hA.exists_hits hp hJ hP hk (fun t c j => toInt (x t c j)) 1
  choose b hb using fun j => exists_toInt (S := ℕ+) (a j)
    (by have := h1 j; push_cast at this; omega)
  refine ⟨b, H, hH, fun c => ?_⟩
  change Hits A P _
  rw [toInt_shiftSum_pi, funext hb]
  exact h2 c

end EssentialCrMatrixPreimages
