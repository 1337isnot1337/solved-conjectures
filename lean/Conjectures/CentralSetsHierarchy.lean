import Conjectures.CentralSetsHierarchy.Blocks
import Conjectures.CentralSetsHierarchy.Countable
import Conjectures.CentralSetsHierarchy.Finite
import Mathlib.Algebra.Polynomial.Cardinal

/-!
# Four strictly different conclusions of the central sets theorem

The conditions `Cond1`, `Cond2`, `Cond3` and `Cond4` are defined in
`Conjectures.CentralSetsHierarchy.Defs`. For `i = 1, 2, 3` we give a set of positive integers that
satisfies condition `i` for all integer sequences and all integer polynomials with zero constant
term, with shifts at least two, and fails condition `i + 1` already for positive sequences and the
identity polynomial, even with arbitrary integer shifts. Hence the implications from each
condition to the previous one are strict on the positive integers and on the integers, in the
linear and in the polynomial version.
-/

open Polynomial

namespace CentralSetsHierarchy

local instance : Countable ℤ[X] := by
  rw [← Cardinal.mk_le_aleph0_iff]
  exact Polynomial.cardinalMk_le_max.trans (by simp)

local instance : Nonempty Pol0 := ⟨⟨0, eval_zero⟩⟩

/-- **First separation**: one column at a time does not give mixing of a finite list. -/
theorem exists_cond1_not_cond2 : ∃ A ⊆ Set.Ici (1 : ℤ),
    Cond1 Set.univ (Set.Ici 2) {P | P.eval 0 = 0} A ∧ ¬ Cond2 (Set.Ici 1) Set.univ {X} A := by
  obtain ⟨e, he⟩ := exists_surjective_nat (ℕ × Finset Pol0)
  obtain ⟨L, hL⟩ := exists_scale (sys₁ e) fun _ => 0
  exact ⟨_, hL.outputs_pos, cond1_sys₁ he hL, not_cond2_sys₁ hL⟩

/-- **Second separation**: mixing of a finite list does not give mixing of a countable list. -/
theorem exists_cond2_not_cond3 : ∃ A ⊆ Set.Ici (1 : ℤ),
    Cond2 Set.univ (Set.Ici 2) {P | P.eval 0 = 0} A ∧ ¬ Cond3 (Set.Ici 1) Set.univ {X} A := by
  obtain ⟨e, he⟩ := exists_surjective_nat (ℕ × Finset Pol0)
  obtain ⟨L, hL⟩ := exists_scale (sys₂ e) fun _ => 0
  exact ⟨_, hL.outputs_pos, cond2_sys₂ he hL, not_cond3_sys₂ hL⟩

/-- **Third separation**: mixing of a countable list does not give a simultaneous choice for all
finite sets of sequences. -/
theorem exists_cond3_not_cond4 : ∃ A ⊆ Set.Ici (1 : ℤ),
    Cond3 Set.univ (Set.Ici 2) {P | P.eval 0 = 0} A ∧ ¬ Cond4 (Set.Ici 1) Set.univ {X} A := by
  obtain ⟨e, he⟩ := exists_surjective_nat Pol0
  obtain ⟨D, hD⟩ := not_cond4_sys₃ e
  obtain ⟨L, hL⟩ := exists_scale (sys₃ e) D
  exact ⟨_, hL.outputs_pos, cond3_sys₃ he hL, hD L hL⟩

/-- For entries in `S`, shifts in `B` and polynomials in `𝓣`, each condition implies the previous
one for all sets of integers, and no converse holds, even for sets of positive integers. -/
def StrictHierarchy (S B : Set ℤ) (𝓣 : Set ℤ[X]) : Prop :=
  ((∀ A, Cond4 S B 𝓣 A → Cond3 S B 𝓣 A) ∧ (∀ A, Cond3 S B 𝓣 A → Cond2 S B 𝓣 A) ∧
    ∀ A, Cond2 S B 𝓣 A → Cond1 S B 𝓣 A) ∧
  (∃ A ⊆ Set.Ici (1 : ℤ), Cond1 S B 𝓣 A ∧ ¬ Cond2 S B 𝓣 A) ∧
  (∃ A ⊆ Set.Ici (1 : ℤ), Cond2 S B 𝓣 A ∧ ¬ Cond3 S B 𝓣 A) ∧
  ∃ A ⊆ Set.Ici (1 : ℤ), Cond3 S B 𝓣 A ∧ ¬ Cond4 S B 𝓣 A

/-- The hierarchy is strict whenever all positive entries, all shifts from two on and the identity
polynomial are allowed, and all polynomials have zero constant term. -/
theorem strictHierarchy {S B : Set ℤ} {𝓣 : Set ℤ[X]} (hS : Set.Ici 1 ⊆ S) (hB : Set.Ici 2 ⊆ B)
    (hX : X ∈ 𝓣) (h0 : ∀ P ∈ 𝓣, P.eval 0 = 0) : StrictHierarchy S B 𝓣 := by
  have hS2 : S.Nontrivial := ⟨1, hS (by simp), 2, hS (by simp), by norm_num⟩
  have hX' : ({X} : Set ℤ[X]) ⊆ 𝓣 := Set.singleton_subset_iff.2 hX
  refine ⟨⟨fun A h => h.cond3 hS2, fun A h => h.cond2 hS2.nonempty, fun A h => h.cond1⟩, ?_, ?_, ?_⟩
  · obtain ⟨A, hA, h, h'⟩ := exists_cond1_not_cond2
    exact ⟨A, hA, h.mono (Set.subset_univ _) hB h0,
      fun hc => h' (hc.mono hS (Set.subset_univ _) hX')⟩
  · obtain ⟨A, hA, h, h'⟩ := exists_cond2_not_cond3
    exact ⟨A, hA, h.mono (Set.subset_univ _) hB h0,
      fun hc => h' (hc.mono hS (Set.subset_univ _) hX')⟩
  · obtain ⟨A, hA, h, h'⟩ := exists_cond3_not_cond4
    exact ⟨A, hA, h.mono (Set.subset_univ _) hB h0,
      fun hc => h' (hc.mono hS (Set.subset_univ _) hX')⟩

/-- The linear version on the positive integers. -/
theorem strictHierarchy_nat_linear : StrictHierarchy (Set.Ici 1) (Set.Ici 1) {X} :=
  strictHierarchy subset_rfl (Set.Ici_subset_Ici.2 (by norm_num)) rfl (by simp)

/-- The polynomial version on the positive integers, with nonnegative coefficients. -/
theorem strictHierarchy_nat_polynomial : StrictHierarchy (Set.Ici 1) (Set.Ici 1)
    {P | P.eval 0 = 0 ∧ ∀ n, 0 ≤ P.coeff n} :=
  strictHierarchy subset_rfl (Set.Ici_subset_Ici.2 (by norm_num))
    ⟨eval_X, fun n => by rw [coeff_X]; split_ifs <;> norm_num⟩ fun _ h => h.1

/-- The linear version on the integers. -/
theorem strictHierarchy_int_linear : StrictHierarchy Set.univ Set.univ {X} :=
  strictHierarchy (Set.subset_univ _) (Set.subset_univ _) rfl (by simp)

/-- The polynomial version on the integers. -/
theorem strictHierarchy_int_polynomial :
    StrictHierarchy Set.univ Set.univ {P | P.eval 0 = 0} :=
  strictHierarchy (Set.subset_univ _) (Set.subset_univ _) eval_X fun _ h => h

/-- The classical linear formulation of condition 1 on the positive integers allows signed input
sequences. It still follows from condition 2 for positive sequences, and strictly so. -/
theorem cond1_signed_strict :
    (∀ A, Cond2 (Set.Ici 1) (Set.Ici 1) {X} A → Cond1 Set.univ (Set.Ici 1) {X} A) ∧
    ∃ A ⊆ Set.Ici (1 : ℤ), Cond1 Set.univ (Set.Ici 1) {X} A ∧
      ¬ Cond2 (Set.Ici 1) (Set.Ici 1) {X} A := by
  refine ⟨fun A h => h.cond1_signed, ?_⟩
  obtain ⟨A, hA, h, h'⟩ := exists_cond1_not_cond2
  exact ⟨A, hA, h.mono subset_rfl (Set.Ici_subset_Ici.2 (by norm_num)) (by simp),
    fun hc => h' (hc.mono subset_rfl (Set.subset_univ _) subset_rfl)⟩

/-! ### The formulations for general semigroups

For semigroups that need not be commutative, De, Hindman and Strauss split the shift into `m + 1`
factors and use `m` ordered sets of row indices at each step. We write these conclusions
additively for the positive integers and show that they are the four conditions with shifts at
least two. So the hierarchy is strict for them too, which answers their Question 4.5 for the
countable semigroup of positive integers. -/

/-- The value `a 0 + ∑ f(H 0) + a 1 + ∑ f(H 1) + ⋯ + ∑ f(H (m - 1)) + a m`. -/
def splitVal (m : ℕ) (a : ℕ → ℤ) (H : ℕ → Finset ℕ) (f : ℕ → ℤ) : ℤ :=
  ∑ i ∈ Finset.range m, (a i + ∑ t ∈ H i, f t) + a m

/-- `m ≥ 1`, the shifts `a 0, …, a m` are positive, and `H 0 < ⋯ < H (m - 1)` are nonempty. -/
def IsSplit (m : ℕ) (a : ℕ → ℤ) (H : ℕ → Finset ℕ) : Prop :=
  0 < m ∧ (∀ i ≤ m, 1 ≤ a i) ∧ (∀ i < m, (H i).Nonempty) ∧
    ∀ i, i + 1 < m → ∀ s ∈ H i, ∀ t ∈ H (i + 1), s < t

/-- The last of the `m` sets of the first list precedes the first set of the second list. -/
def SplitLT (m : ℕ) (H H' : ℕ → Finset ℕ) : Prop := ∀ s ∈ H (m - 1), ∀ t ∈ H' 0, s < t

/-- The conclusion of Theorem 4.1 of De, Hindman and Strauss on the positive integers. -/
def SplitCond1 (A : Set ℤ) : Prop :=
  ∀ Z : Finset (ℕ → ℤ), Fam (Set.Ici 1) Z → ∃ (m : ℕ → ℕ) (a : ℕ → ℕ → ℤ) (H : ℕ → ℕ → Finset ℕ),
    (∀ n, IsSplit (m n) (a n) (H n) ∧ SplitLT (m n) (H n) (H (n + 1))) ∧
    ∀ f ∈ Z, ∀ I : Finset ℕ, I.Nonempty → ∑ n ∈ I, splitVal (m n) (a n) (H n) f ∈ A

/-- The conclusion of Theorem 4.2 of De, Hindman and Strauss on the positive integers. -/
def SplitCond2 (A : Set ℤ) : Prop :=
  ∀ Z : Finset (ℕ → ℤ), Fam (Set.Ici 1) Z → ∃ (m : ℕ → ℕ) (a : ℕ → ℕ → ℤ) (H : ℕ → ℕ → Finset ℕ),
    (∀ n, IsSplit (m n) (a n) (H n) ∧ SplitLT (m n) (H n) (H (n + 1))) ∧
    ∀ I : Finset ℕ, I.Nonempty → ∀ f : ℕ → ℕ → ℤ, (∀ n, f n ∈ Z) →
      ∑ n ∈ I, splitVal (m n) (a n) (H n) (f n) ∈ A

/-- The conclusion of Theorem 3.2 of De, Hindman and Strauss on the positive integers. -/
def SplitCond3 (A : Set ℤ) : Prop :=
  ∀ y : ℕ → ℕ → ℤ, (∀ l t, 1 ≤ y l t) → ∃ (m : ℕ → ℕ) (a : ℕ → ℕ → ℤ) (H : ℕ → ℕ → Finset ℕ),
    (∀ n, IsSplit (m n) (a n) (H n) ∧ SplitLT (m n) (H n) (H (n + 1))) ∧
    ∀ j : ℕ → ℕ, (∀ n, j n ≤ n) → ∀ I : Finset ℕ, I.Nonempty →
      ∑ n ∈ I, splitVal (m n) (a n) (H n) (y (j n)) ∈ A

/-- The conclusion of Corollary 3.10 of De, Hindman and Strauss on the positive integers. -/
def SplitCond4 (A : Set ℤ) : Prop :=
  ∃ (m : Finset (ℕ → ℤ) → ℕ) (a : Finset (ℕ → ℤ) → ℕ → ℤ) (H : Finset (ℕ → ℤ) → ℕ → Finset ℕ),
    (∀ G, Fam (Set.Ici 1) G → IsSplit (m G) (a G) (H G)) ∧
    (∀ G G', Fam (Set.Ici 1) G → Fam (Set.Ici 1) G' → G ⊂ G' → SplitLT (m G) (H G) (H G')) ∧
    ∀ (l : ℕ) (G : Fin l → Finset (ℕ → ℤ)) (g : Fin l → ℕ → ℤ), 0 < l → StrictMono G →
      (∀ i, Fam (Set.Ici 1) (G i)) → (∀ i, g i ∈ G i) →
        ∑ i, splitVal (m (G i)) (a (G i)) (H (G i)) (g i) ∈ A

/-- The sum of the pieces of a shift. -/
def joinShift (m : ℕ) (a : ℕ → ℤ) : ℤ := ∑ i ∈ Finset.range (m + 1), a i

/-- The union of the sets of row indices. -/
def joinSet (m : ℕ) (H : ℕ → Finset ℕ) : Finset ℕ := (Finset.range m).biUnion H

section Split

variable {m m' : ℕ} {a a' : ℕ → ℤ} {H H' : ℕ → Finset ℕ}

theorem IsSplit.lt (h : IsSplit m a H) {i j : ℕ} (hij : i < j) (hj : j < m) :
    ∀ s ∈ H i, ∀ t ∈ H j, s < t := by
  induction j with
  | zero => omega
  | succ j ih =>
    intro s hs t ht
    rcases Nat.lt_succ_iff_lt_or_eq.1 hij with hij | rfl
    · obtain ⟨u, hu⟩ := h.2.2.1 j (by omega)
      exact (ih hij (by omega) s hs u hu).trans (h.2.2.2 j hj u hu t ht)
    · exact h.2.2.2 i hj s hs t ht

theorem IsSplit.two_le (h : IsSplit m a H) : 2 ≤ joinShift m a := by
  have h1 := Finset.card_nsmul_le_sum (Finset.range (m + 1)) a 1
    fun i hi => h.2.1 i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
  have h2 := h.1
  simp only [Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one] at h1
  change 2 ≤ ∑ i ∈ Finset.range (m + 1), a i
  have h3 : (1 : ℤ) ≤ m := by exact_mod_cast h2
  linarith

theorem IsSplit.nonempty (h : IsSplit m a H) : (joinSet m H).Nonempty := by
  obtain ⟨t, ht⟩ := h.2.2.1 0 h.1
  exact ⟨t, Finset.mem_biUnion.2 ⟨0, Finset.mem_range.2 h.1, ht⟩⟩

theorem IsSplit.val (h : IsSplit m a H) (f : ℕ → ℤ) :
    splitVal m a H f = joinShift m a + ∑ t ∈ joinSet m H, f t := by
  have hd : Set.PairwiseDisjoint (Finset.range m : Set ℕ) H := by
    intro i hi j hj hij
    rw [Function.onFun, Finset.disjoint_left]
    intro t ht ht'
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact (h.lt hlt (Finset.mem_range.1 hj) t ht t ht').false
    · exact (h.lt hlt (Finset.mem_range.1 hi) t ht' t ht).false
  rw [splitVal, joinShift, joinSet, Finset.sum_biUnion hd, Finset.sum_range_succ,
    Finset.sum_add_distrib]
  ring

theorem IsSplit.join_lt (h : IsSplit m a H) (h' : IsSplit m' a' H') (hl : SplitLT m H H') :
    ∀ s ∈ joinSet m H, ∀ t ∈ joinSet m' H', s < t := by
  intro s hs t ht
  obtain ⟨i, hi, hs⟩ := Finset.mem_biUnion.1 hs
  obtain ⟨j, hj, ht⟩ := Finset.mem_biUnion.1 ht
  rw [Finset.mem_range] at hi hj
  have hm := h.1
  obtain ⟨u, hu⟩ := h.2.2.1 (m - 1) (by omega)
  obtain ⟨u', hu'⟩ := h'.2.2.1 0 h'.1
  have h1 : s ≤ u ∨ i = m - 1 := by
    rcases Nat.lt_or_ge i (m - 1) with hi' | hi'
    · exact Or.inl (h.lt hi' (by omega) s hs u hu).le
    · exact Or.inr (by omega)
  have h2 : s < u' := by
    rcases h1 with h1 | rfl
    · exact h1.trans_lt (hl u hu u' hu')
    · exact hl s hs u' hu'
  rcases Nat.eq_zero_or_pos j with rfl | hj'
  · rcases h1 with h1 | rfl
    · exact h1.trans_lt (hl u hu t ht)
    · exact hl s hs t ht
  · exact h2.trans (h'.lt hj' hj u' hu' t ht)

/-- A shift that is at least two splits as `1 + (b - 1)`. -/
theorem isSplit_one {b : ℤ} {K : Finset ℕ} (hb : 2 ≤ b) (hK : K.Nonempty) :
    IsSplit 1 (fun i => if i = 0 then 1 else b - 1) fun _ => K :=
  ⟨one_pos, fun i _ => by dsimp only; split_ifs <;> omega, fun _ _ => hK, fun i hi => by omega⟩

theorem splitVal_one (b : ℤ) (K : Finset ℕ) (f : ℕ → ℤ) :
    splitVal 1 (fun i => if i = 0 then 1 else b - 1) (fun _ => K) f = b + ∑ t ∈ K, f t := by
  simp [splitVal]
  ring

theorem successive_of_succ {K : ℕ → Finset ℕ} (h : ∀ n, (K n).Nonempty)
    (h' : ∀ n, ∀ s ∈ K n, ∀ t ∈ K (n + 1), s < t) : Successive K := by
  refine ⟨h, fun p n hpn => ?_⟩
  induction n with
  | zero => omega
  | succ n ih =>
    intro s hs t ht
    rcases Nat.lt_succ_iff_lt_or_eq.1 hpn with hpn | rfl
    · obtain ⟨u, hu⟩ := h n
      exact (ih hpn s hs u hu).trans (h' n u hu t ht)
    · exact h' p s hs t ht

theorem successive_join {m : ℕ → ℕ} {a : ℕ → ℕ → ℤ} {H : ℕ → ℕ → Finset ℕ}
    (h : ∀ n, IsSplit (m n) (a n) (H n) ∧ SplitLT (m n) (H n) (H (n + 1))) :
    Successive fun n => joinSet (m n) (H n) :=
  successive_of_succ (fun n => (h n).1.nonempty) fun n => (h n).1.join_lt (h (n + 1)).1 (h n).2

end Split

variable {A : Set ℤ}

theorem fam_insert_one {k : ℕ} {f : Fin k → ℕ → ℤ} (hf : ∀ j t, f j t ∈ Set.Ici (1 : ℤ))
    {Z : Finset (ℕ → ℤ)} (hZ : ∀ g, g ∈ Z ↔ g = (fun _ => 1) ∨ ∃ j, f j = g) :
    Fam (Set.Ici 1) Z := by
  refine ⟨⟨_, (hZ _).2 (Or.inl rfl)⟩, fun g hg t => ?_⟩
  rcases (hZ g).1 hg with rfl | ⟨j, rfl⟩
  exacts [Set.mem_Ici.2 le_rfl, hf j t]

theorem splitCond1_iff : SplitCond1 A ↔ Cond1 (Set.Ici 1) (Set.Ici 2) {X} A := by
  classical
  constructor
  · intro h k f hf T hT
    obtain ⟨m, a, H, h1, h2⟩ := h (insert (fun _ => 1) (Finset.univ.image f))
      (fam_insert_one hf (by simp))
    refine ⟨fun n => joinShift (m n) (a n), fun n => joinSet (m n) (H n),
      fun n => (h1 n).1.two_le, successive_join h1, fun I hI j P hP => ?_⟩
    obtain rfl : P = X := hT hP
    have := h2 (f j) (by simp) I hI
    simpa only [(h1 _).1.val, Finset.sum_add_distrib, eval_X] using this
  · intro h Z hZ
    obtain ⟨b, H, h1, h2, h3⟩ := h Z.card (fun j => Z.equivFin.symm j)
      (fun j => hZ.2 _ (Z.equivFin.symm j).2) {X} (by simp)
    refine ⟨fun _ => 1, fun n i => if i = 0 then 1 else b n - 1, fun n _ => H n,
      fun n => ⟨isSplit_one (h1 n) (h2.1 n), h2.2 n (n + 1) (Nat.lt_succ_self n)⟩,
      fun f hf I hI => ?_⟩
    have := h3 I hI (Z.equivFin ⟨f, hf⟩) X (Finset.mem_singleton_self X)
    simpa only [splitVal_one, Finset.sum_add_distrib, eval_X, Equiv.symm_apply_apply] using this

theorem splitCond2_iff : SplitCond2 A ↔ Cond2 (Set.Ici 1) (Set.Ici 2) {X} A := by
  classical
  constructor
  · intro h k f hf T hT
    obtain ⟨m, a, H, h1, h2⟩ := h (insert (fun _ => 1) (Finset.univ.image f))
      (fam_insert_one hf (by simp))
    refine ⟨fun n => joinShift (m n) (a n), fun n => joinSet (m n) (H n),
      fun n => (h1 n).1.two_le, successive_join h1, fun I hI j P hP => ?_⟩
    obtain rfl : P = X := hT hP
    have := h2 I hI (fun n => f (j n)) (by simp)
    simpa only [(h1 _).1.val, Finset.sum_add_distrib, eval_X] using this
  · intro h Z hZ
    obtain ⟨b, H, h1, h2, h3⟩ := h Z.card (fun j => Z.equivFin.symm j)
      (fun j => hZ.2 _ (Z.equivFin.symm j).2) {X} (by simp)
    refine ⟨fun _ => 1, fun n i => if i = 0 then 1 else b n - 1, fun n _ => H n,
      fun n => ⟨isSplit_one (h1 n) (h2.1 n), h2.2 n (n + 1) (Nat.lt_succ_self n)⟩,
      fun I hI f hf => ?_⟩
    have := h3 I hI (fun n => Z.equivFin ⟨f n, hf n⟩) X (Finset.mem_singleton_self X)
    simpa only [splitVal_one, Finset.sum_add_distrib, eval_X, Equiv.symm_apply_apply] using this

theorem splitCond3_iff : SplitCond3 A ↔ Cond3 (Set.Ici 1) (Set.Ici 2) {X} A := by
  constructor
  · intro h f hf T hT
    obtain ⟨m, a, H, h1, h2⟩ := h f hf
    refine ⟨fun n => joinShift (m n) (a n), fun n => joinSet (m n) (H n),
      fun n => (h1 n).1.two_le, successive_join h1, fun I hI j hj P hP => ?_⟩
    obtain rfl : P = X := hT hP
    have := h2 j hj I hI
    simpa only [(h1 _).1.val, Finset.sum_add_distrib, eval_X] using this
  · intro h y hy
    obtain ⟨b, H, h1, h2, h3⟩ := h y hy {X} (by simp)
    refine ⟨fun _ => 1, fun n i => if i = 0 then 1 else b n - 1, fun n _ => H n,
      fun n => ⟨isSplit_one (h1 n) (h2.1 n), h2.2 n (n + 1) (Nat.lt_succ_self n)⟩,
      fun j hj I hI => ?_⟩
    have := h3 I hI j hj X (Finset.mem_singleton_self X)
    simpa only [splitVal_one, Finset.sum_add_distrib, eval_X] using this

theorem splitCond4_iff : SplitCond4 A ↔ Cond4 (Set.Ici 1) (Set.Ici 2) {X} A := by
  constructor
  · rintro ⟨m, a, H, h1, h2, h3⟩ T hT
    refine ⟨fun G => joinShift (m G) (a G), fun G => joinSet (m G) (H G),
      fun G hG => ⟨(h1 G hG).two_le, (h1 G hG).nonempty⟩,
      fun G G' hG hG' hGG => (h1 G hG).join_lt (h1 G' hG') (h2 G G' hG hG' hGG),
      fun l G g hl hG hGF hg P hP => ?_⟩
    obtain rfl : P = X := hT hP
    have := h3 l G g hl hG hGF hg
    rw [Finset.sum_congr rfl fun i _ => (h1 _ (hGF i)).val (g i)] at this
    simpa only [Finset.sum_add_distrib, eval_X] using this
  · intro h
    obtain ⟨b, H, h1, h2, h3⟩ := h {X} (by simp)
    refine ⟨fun _ => 1, fun G i => if i = 0 then 1 else b G - 1, fun G _ => H G,
      fun G hG => isSplit_one (h1 G hG).1 (h1 G hG).2, h2, fun l G g hl hG hGF hg => ?_⟩
    have := h3 l G g hl hG hGF hg X (Finset.mem_singleton_self X)
    simpa only [splitVal_one, Finset.sum_add_distrib, eval_X] using this

/-- The four conclusions of De, Hindman and Strauss for general semigroups are strictly
increasing in strength already on the positive integers. -/
theorem splitCond_strict :
    ((∀ A, SplitCond4 A → SplitCond3 A) ∧ (∀ A, SplitCond3 A → SplitCond2 A) ∧
      ∀ A, SplitCond2 A → SplitCond1 A) ∧
    (∃ A ⊆ Set.Ici (1 : ℤ), SplitCond1 A ∧ ¬ SplitCond2 A) ∧
    (∃ A ⊆ Set.Ici (1 : ℤ), SplitCond2 A ∧ ¬ SplitCond3 A) ∧
    ∃ A ⊆ Set.Ici (1 : ℤ), SplitCond3 A ∧ ¬ SplitCond4 A := by
  simp only [splitCond1_iff, splitCond2_iff, splitCond3_iff, splitCond4_iff]
  exact strictHierarchy subset_rfl subset_rfl rfl (by simp)

/-! ### Two checks on the definitions, and a remark -/

/-- The set of positive integers satisfies the strongest condition. -/
theorem cond4_pos : Cond4 (Set.Ici 1) (Set.Ici 1) {X} (Set.Ici 1) := by
  intro T hT
  refine ⟨fun _ => 1, fun G => {G.card}, fun G _ => ⟨Set.mem_Ici.2 le_rfl, by simp⟩,
    fun G G' _ _ h s hs t ht => ?_, fun l G g hl _ hGF hg P hP => ?_⟩
  · rw [Finset.mem_singleton.1 hs, Finset.mem_singleton.1 ht]
    exact Finset.card_lt_card h
  · obtain rfl : P = X := hT hP
    have h1 : 0 ≤ ∑ i, ∑ t ∈ ({(G i).card} : Finset ℕ), g i t :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun t _ =>
        zero_le_one.trans ((hGF i).2 _ (hg i) t)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, eval_X,
      Set.mem_Ici]
    omega

/-- The empty set does not satisfy the weakest condition. -/
theorem not_cond1_empty {S B : Set ℤ} {𝓣 : Set ℤ[X]} (hS : S.Nonempty) (hT : 𝓣.Nonempty) :
    ¬ Cond1 S B 𝓣 ∅ := by
  intro h
  obtain ⟨s, hs⟩ := hS
  obtain ⟨P, hP⟩ := hT
  obtain ⟨b, H, -, -, h3⟩ := h 1 (fun _ _ => s) (fun _ _ => hs) {P} (by simpa using hP)
  exact h3 {0} (by simp) 0 P (Finset.mem_singleton_self P)

/-- The remark in Section 5 of `BRANCHES.md`: for a simultaneous choice in a set of positive
integers, the set of single values is a J-set with positive shifts. -/
theorem exists_shift_singles {b : Finset (ℕ → ℤ) → ℤ} {H : Finset (ℕ → ℤ) → Finset ℕ}
    (hH : ∀ G, Fam (Set.Ici 1) G → (H G).Nonempty) (hpos : singles b H ⊆ Set.Ici 1)
    (F : Finset (ℕ → ℤ)) (hF : ∀ f ∈ F, ∀ t, 1 ≤ f t) :
    ∃ c : ℤ, 1 ≤ c ∧ ∃ K : Finset ℕ, K.Nonempty ∧ ∀ f ∈ F, c + ∑ t ∈ K, f t ∈ singles b H := by
  classical
  let G : Finset (ℕ → ℤ) := insert (fun _ => 1) (F.image fun f t => f t + 1)
  have hG : Fam (Set.Ici 1) G := by
    refine ⟨⟨_, Finset.mem_insert_self _ _⟩, fun g hg t => ?_⟩
    rcases Finset.mem_insert.1 hg with rfl | hg
    · exact Set.mem_Ici.2 le_rfl
    · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hg
      have := hF f hf t
      simp only [Set.mem_Ici]; omega
  refine ⟨b G + ∑ t ∈ H G, 1, hpos ⟨G, hG, _, Finset.mem_insert_self _ _, rfl⟩, H G, hH G hG,
    fun f hf => ⟨G, hG, _, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hf), ?_⟩⟩
  simp only [Finset.sum_add_distrib]
  ring

end CentralSetsHierarchy
