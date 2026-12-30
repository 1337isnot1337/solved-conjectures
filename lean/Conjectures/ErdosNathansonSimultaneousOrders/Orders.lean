import Conjectures.ErdosNathansonSimultaneousOrders.Limit
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Instances.ENat

/-!
# The theorem, deduced from the existence of a sparse set
-/

namespace ErdosNathansonSimultaneousOrders

open Finset Filter

/-- `A` is an asymptotic basis of order `j`: every large integer is a sum of exactly `j` elements
of `A`, repetitions allowed. -/
def Basis (A : Set ℕ) (j : ℕ) : Prop :=
  ∀ᶠ n in atTop, SumRep A j n

/-- `j` is the least order of `A`. -/
def LeastOrder (A : Set ℕ) (j : ℕ) : Prop :=
  Basis A j ∧ ∀ i < j, ¬ Basis A i

open scoped Classical in
/-- The number of sums of `j` elements of `A` in `[0, n]`, divided by `n`. -/
noncomputable def sumsetRatio (A : Set ℕ) (j n : ℕ) : ℝ :=
  ((range (n + 1)).filter (SumRep A j)).card / n

/-- The conclusions of the theorem for a set `A`, a least order `h` and an exponent loss `ε`. -/
structure Conclusions (h : ℕ) (ε : ℝ) (A : Set ℕ) : Prop where
  zero_mem : 0 ∈ A
  leastOrder : LeastOrder A h
  basis_succ : Basis A (h + 1)
  minimal : ∀ a ∈ A, ¬ Basis (A \ {a}) h
  minimal_succ : ∀ a ∈ A, ¬ Basis (A \ {a}) (h + 1)
  distinct : ∀ᶠ n in atTop, DSumRep A h n
  deletion : ∀ D : Finset ℕ, D.Nonempty → ↑D ⊆ A → LeastOrder (A \ ↑D) (h + 2)
  deletion_distinct : ∀ D : Finset ℕ, D.Nonempty → ↑D ⊆ A →
    ∀ᶠ n in atTop, DSumRep (A \ ↑D) (h + 2) n
  sidon : Sidon A
  growth : ∃ C : ℝ, ∀ X : ℕ, 1 ≤ X →
    ((A ∩ Set.Iic X).ncard : ℝ) ≤ C * (X : ℝ) ^ (1 / ((h : ℝ) - 1) + ε)
  density : liminf (sumsetRatio A (h - 1)) atTop = 0

/-- Padding a representation with copies of one element. -/
lemma SumRep.add_copies {A : Set ℕ} {j n a : ℕ} (h : SumRep A j n) (ha : a ∈ A) (k : ℕ) :
    SumRep A (j + k) (n + k * a) := by
  obtain ⟨x, hx, hs⟩ := h
  refine ⟨Fin.append x fun _ => a, fun i => ?_, ?_⟩
  · induction i using Fin.addCases with
    | left i => rw [Fin.append_left]; exact hx i
    | right i => rw [Fin.append_right]; exact ha
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, hs, sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul]

/-- A basis of order `j` is a basis of every larger order. -/
lemma Basis.mono {A : Set ℕ} {j k : ℕ} (h : Basis A j) (hjk : j ≤ k) (hA : A.Nonempty) :
    Basis A k := by
  obtain ⟨a, ha⟩ := hA
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hjk
  refine ((tendsto_sub_atTop_nat (i * a)).eventually h).mp ?_
  filter_upwards [eventually_ge_atTop (i * a)] with n hn h'
  have := h'.add_copies ha i
  rwa [Nat.sub_add_cancel hn] at this

/-- A basis of order `j` stays one when the set grows. -/
lemma Basis.mono_set {A B : Set ℕ} {j : ℕ} (h : Basis A j) (hAB : A ⊆ B) : Basis B j :=
  Eventually.mono h fun _ h' => h'.mono hAB

/-- The translate of a representation. -/
lemma sumRep_shift {A : Set ℕ} {m j n : ℕ} (hA : ∀ x ∈ A, m ≤ x) :
    SumRep {x | x + m ∈ A} j n ↔ SumRep A j (n + j * m) := by
  constructor
  · rintro ⟨x, hx, hs⟩
    refine ⟨fun i => x i + m, hx, ?_⟩
    rw [sum_add_distrib, hs, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  · rintro ⟨x, hx, hs⟩
    have h1 : ∀ i, x i - m + m = x i := fun i => Nat.sub_add_cancel (hA _ (hx i))
    refine ⟨fun i => x i - m, fun i => by rw [Set.mem_ofPred_eq, h1]; exact hx i, ?_⟩
    have : ∑ i, (x i - m + m) = n + j * m := by rw [sum_congr rfl fun i _ => h1 i, hs]
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at this
    exact Nat.add_right_cancel this

/-- The translate of a representation with distinct summands. -/
lemma dsumRep_shift {A : Set ℕ} {m j n : ℕ} (hA : ∀ x ∈ A, m ≤ x) :
    DSumRep {x | x + m ∈ A} j n ↔ DSumRep A j (n + j * m) := by
  constructor
  · rintro ⟨x, hi, hx, hs⟩
    refine ⟨fun i => x i + m, fun a b h => hi (Nat.add_right_cancel h), hx, ?_⟩
    rw [sum_add_distrib, hs, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  · rintro ⟨x, hi, hx, hs⟩
    have h1 : ∀ i, x i - m + m = x i := fun i => Nat.sub_add_cancel (hA _ (hx i))
    refine ⟨fun i => x i - m, fun a b h => hi ?_,
      fun i => by rw [Set.mem_ofPred_eq, h1]; exact hx i, ?_⟩
    · dsimp only at h
      rw [← h1 a, ← h1 b, h]
    have : ∑ i, (x i - m + m) = n + j * m := by rw [sum_congr rfl fun i _ => h1 i, hs]
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at this
    exact Nat.add_right_cancel this

/-- Eventual statements are not changed by translation. -/
lemma eventually_shift (p : ℕ → Prop) (k : ℕ) :
    (∀ᶠ n in atTop, p (n + k)) ↔ ∀ᶠ n in atTop, p n := by
  rw [← eventually_map (P := p) (m := fun n => n + k), map_add_atTop_eq_nat]

/-- The theorem for every `h` for which a sparse set with `h - 1` summands exists. -/
theorem conclusions_of_sparse {h : ℕ} (hh : 4 ≤ h) {ε α : ℝ} (hα : 1 / ((h : ℝ) - 1) < α)
    (hα1 : α < 1 / ((h : ℝ) - 2)) (hαε : α < 1 / ((h : ℝ) - 1) + ε) {P R : Set ℕ}
    (hP : P.Infinite) (hPp : ∀ p ∈ P, p.Prime) (hS : Sparse (h - 1) α P R) :
    ∃ A : Set ℕ, Conclusions h ε A := by
  classical
  obtain ⟨w, rfl⟩ : ∃ w, h = w + 1 := ⟨h - 1, by omega⟩
  have hw : 3 ≤ w := by omega
  have hw3 : (3 : ℝ) ≤ w := by exact_mod_cast hw
  have e1 : ((w + 1 : ℕ) : ℝ) - 1 = w := by push_cast; ring
  have e2 : ((w + 1 : ℕ) : ℝ) - 2 = ((w - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ w)]; push_cast; ring
  rw [e1] at hα hαε
  rw [e2] at hα1
  rw [Nat.add_sub_cancel] at hS
  have hα0 : 0 < α := lt_trans (by positivity) hα
  have hw1 : (0 : ℝ) < ((w - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < w - 1)
  have hα1' : ((w - 1 : ℕ) : ℝ) * α < 1 := by
    rw [mul_comm]; exact (lt_div_iff₀ hw1).1 hα1
  obtain ⟨A, hne, hsid, htail, hmin, hdel, hden, C, hC⟩ :=
    exists_basis_of_sparse hw hα0 hα1' hP hPp hS
  set m := sInf A with hm
  have hmA : m ∈ A := Nat.sInf_mem hne
  have hmle : ∀ x ∈ A, m ≤ x := fun x hx => Nat.sInf_le hx
  set B : Set ℕ := {x | x + m ∈ A} with hB
  have h0 : 0 ∈ B := by rwa [hB, Set.mem_ofPred_eq, zero_add]
  have hbas : ∀ (A' : Set ℕ) (j : ℕ), (∀ x ∈ A', m ≤ x) →
      (Basis {x | x + m ∈ A'} j ↔ Basis A' j) := by
    intro A' j hA'
    rw [Basis, Basis, ← eventually_shift (SumRep A' j) (j * m)]
    exact eventually_congr (Eventually.of_forall fun n => sumRep_shift hA')
  have hdist : ∀ (A' : Set ℕ) (j : ℕ), (∀ x ∈ A', m ≤ x) → (∀ᶠ n in atTop, DSumRep A' j n) →
      ∀ᶠ n in atTop, DSumRep {x | x + m ∈ A'} j n := by
    intro A' j hA' h'
    exact ((eventually_shift _ (j * m)).2 h').mono fun n => (dsumRep_shift hA').2
  -- deleting from the translate is translating the deletion
  have himg : ∀ D : Finset ℕ, B \ ↑D = {x | x + m ∈ A \ ↑(D.image (· + m))} := by
    intro D
    ext x
    simp [hB]
  have hsing : ∀ a, B \ {a} = {x | x + m ∈ A \ {a + m}} := by
    intro a
    ext x
    simp [hB]
  have hAd : ∀ (A' : Set ℕ), A' ⊆ A → ∀ x ∈ A', m ≤ x := fun A' h x hx => hmle x (h hx)
  have hw1B : Basis B (w + 1) :=
    (hbas A _ hmle).2 (htail.mono fun n h => h.sumRep)
  -- the density of `w`-fold sums
  have hdenB : ∀ k M, ∃ n, M < n ∧
      k * ((range (n + 1)).filter (SumRep B w)).card ≤ n := by
    intro k M
    obtain ⟨n, hn, h⟩ := hden (2 * k) (M + 2 * (w * m))
    refine ⟨n - w * m, by omega, ?_⟩
    set T := (range (n - w * m + 1)).filter (SumRep B w) with hT
    have h1 := h (T.image (· + w * m)) fun v hv => by
      obtain ⟨u, hu, rfl⟩ := mem_image.1 hv
      obtain ⟨hu1, hu2⟩ := mem_filter.1 hu
      have := mem_range.1 hu1
      exact ⟨by omega, (sumRep_shift hmle).1 hu2⟩
    rw [card_image_of_injective _ (add_left_injective (w * m))] at h1
    have e : 2 * k * T.card = 2 * (k * T.card) := by ring
    omega
  have hdens : liminf (sumsetRatio B w) atTop = 0 := by
    have h0le : ∀ n, 0 ≤ sumsetRatio B w n := fun n =>
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hle2 : ∀ᶠ n in atTop, sumsetRatio B w n ≤ 2 := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [sumsetRatio, div_le_iff₀ (by exact_mod_cast hn)]
      have : ((range (n + 1)).filter (SumRep B w)).card ≤ n + 1 :=
        (card_filter_le _ _).trans (card_range _).le
      exact_mod_cast (by omega : ((range (n + 1)).filter (SumRep B w)).card ≤ 2 * n)
    have hbdd : IsBoundedUnder (· ≥ ·) atTop (sumsetRatio B w) :=
      isBoundedUnder_of ⟨0, h0le⟩
    have hcob : IsCoboundedUnder (· ≥ ·) atTop (sumsetRatio B w) :=
      (isBoundedUnder_of_eventually_le hle2).isCoboundedUnder_ge
    refine le_antisymm ?_ (le_liminf_of_le hcob (Eventually.of_forall h0le))
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    rw [zero_add]
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
    refine liminf_le_of_frequently_le (frequently_atTop.2 fun M => ?_) hbdd
    obtain ⟨n, hn, h⟩ := hdenB (k + 1) M
    refine ⟨n, hn.le, le_trans ?_ hk.le⟩
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    rw [sumsetRatio, div_le_div_iff₀ hn0 (by positivity), one_mul, mul_comm]
    exact_mod_cast h
  have hlow : ∀ i < w + 1, ¬ Basis B i := by
    intro i hi h
    have hbw : Basis B w := h.mono (by omega) ⟨0, h0⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 hbw
    obtain ⟨n, hn, h'⟩ := hdenB 2 (2 * N + 2)
    have h1 : Ico N (n + 1) ⊆ (range (n + 1)).filter (SumRep B w) := by
      intro v hv
      rw [mem_Ico] at hv
      exact mem_filter.2 ⟨mem_range.2 hv.2, hN v hv.1⟩
    have h2 := card_le_card h1
    rw [Nat.card_Ico] at h2
    omega
  have hminB : ∀ a ∈ B, ¬ Basis (B \ {a}) (w + 2) := by
    intro a ha h
    rw [hsing, hbas _ _ (hAd _ Set.sdiff_subset)] at h
    obtain ⟨N, hN⟩ := eventually_atTop.1 h
    obtain ⟨n, hn, h'⟩ := hmin (a + m) ha N
    exact h' (hN n hn.le)
  have hne_del : ∀ D : Finset ℕ, (B \ ↑D).Nonempty := by
    intro D
    have : B.Infinite := by
      intro hf
      obtain ⟨N, hN⟩ := eventually_atTop.1 hw1B
      set F := hf.toFinset with hF
      obtain ⟨x, hx, hs⟩ := hN (max N ((w + 1) * F.sup id + 1)) (le_max_left _ _)
      have h1 : ∑ i, x i ≤ (w + 1) * F.sup id := by
        refine (sum_le_card_nsmul _ _ (F.sup id) fun i _ =>
          le_sup (f := id) (hf.mem_toFinset.2 (hx i))).trans ?_
        rw [card_univ, Fintype.card_fin, smul_eq_mul]
      omega
    exact (this.sdiff D.finite_toSet).nonempty
  refine ⟨B,
    { zero_mem := h0
      leastOrder := ⟨hw1B, hlow⟩
      basis_succ := hw1B.mono (Nat.le_succ _) ⟨0, h0⟩
      minimal := fun a ha h => hminB a ha (h.mono (Nat.le_succ _) ?_)
      minimal_succ := hminB
      distinct := hdist A _ hmle htail
      deletion := fun D hD hDB => ?_
      deletion_distinct := fun D hD hDB => ?_
      sidon := ?_
      growth := ?_
      density := by rwa [Nat.add_sub_cancel] }⟩
  · have := hne_del {a}
    rwa [coe_singleton] at this
  rotate_left
  all_goals try
    have hD' : (D.image (· + m)).Nonempty := hD.image _
    have hDA : ↑(D.image (· + m)) ⊆ A := by
      rw [coe_image]
      rintro _ ⟨x, hx, rfl⟩
      exact hDB hx
  · have h3 := hdist _ _ (hAd _ Set.sdiff_subset) (hdel _ hD' hDA)
    rw [← himg] at h3
    exact h3
  · intro a ha b hb c hc d hd h
    rcases hsid _ ha _ hb _ hc _ hd (by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    exacts [Or.inl ⟨by omega, by omega⟩, Or.inr ⟨by omega, by omega⟩]
  · refine ⟨max C 0 * (1 + m : ℝ) ^ α, fun X hX => ?_⟩
    have h1 : (B ∩ Set.Iic X).ncard ≤ cnt A (X + m) := by
      refine Set.ncard_le_ncard_of_injOn (· + m) (fun x hx => ?_)
        (add_left_injective m).injOn ((Set.finite_Iic _).inter_of_right _)
      exact ⟨hx.1, Nat.add_le_add_right (Set.mem_Iic.1 hx.2) m⟩
    have hX' : (1 : ℝ) ≤ X := by exact_mod_cast hX
    have h2 : ((X + m : ℕ) : ℝ) ^ α ≤ (1 + m : ℝ) ^ α * (X : ℝ) ^ α := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      refine Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ hα0.le
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left hX' (Nat.cast_nonneg (α := ℝ) m)]
    have h3 : (X : ℝ) ^ α ≤ (X : ℝ) ^ (1 / (((w + 1 : ℕ) : ℝ) - 1) + ε) := by
      rw [e1]
      exact Real.rpow_le_rpow_of_exponent_le hX' hαε.le
    calc ((B ∩ Set.Iic X).ncard : ℝ) ≤ cnt A (X + m) := by exact_mod_cast h1
      _ ≤ C * ((X + m : ℕ) : ℝ) ^ α := hC _
      _ ≤ max C 0 * ((1 + m : ℝ) ^ α * (X : ℝ) ^ α) :=
        mul_le_mul (le_max_left _ _) h2 (Real.rpow_nonneg (Nat.cast_nonneg _) _) (le_max_right _ _)
      _ ≤ max C 0 * (1 + m : ℝ) ^ α * (X : ℝ) ^ (1 / (((w + 1 : ℕ) : ℝ) - 1) + ε) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left h3 (by positivity)
  -- finite deletions
  have h3 := (hdist _ _ (hAd _ Set.sdiff_subset) (hdel _ hD' hDA)).mono fun n h => h.sumRep
  rw [← himg] at h3
  refine ⟨h3, fun i hi h => ?_⟩
  obtain ⟨d, hd⟩ := hD
  have h4 : Basis (B \ ↑D) (w + 2) := h.mono (by omega) (hne_del D)
  refine hminB d (hDB hd) (h4.mono_set ?_)
  exact Set.sdiff_subset_sdiff_right (Set.singleton_subset_iff.2 hd)

end ErdosNathansonSimultaneousOrders
