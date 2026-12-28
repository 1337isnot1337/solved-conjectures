import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Conjectures.UnexpectedParametersAcyclic.Balanced
import Conjectures.UnexpectedParametersAcyclic.Counting
import Conjectures.UnexpectedParametersAcyclic.Subdivision

/-!
# Barycentric subdivisions of acyclic Cohen–Macaulay complexes
-/

namespace UnexpectedParametersAcyclic

open Finset HollebenSkeletonQuestions

variable {V : Type*} [Fintype V] [DecidableEq V] {K : Type*} [Field K]
  {Γ : PreAbstractSimplicialComplex V}

/-! ### The dimension of the subdivision -/

theorem card_le_of_subdivision {d : ℕ} (hd : ∀ s ∈ Γ, #s ≤ d + 1) :
    ∀ c ∈ subdivision Γ, #c ≤ d + 1 := by
  intro c hc
  by_contra h
  have h0 : faceCount (subdivision Γ) #c = 0 := by
    rw [faceCount_subdivision Γ (by omega)]
    refine sum_eq_zero fun G _ => chainCount_of_lt _ _ ?_
    have := hd G.1 G.2; omega
  rw [faceCount, Set.ncard_eq_zero (Set.toFinite _)] at h0
  exact Set.notMem_empty c (h0 ▸ ⟨.inr hc, rfl⟩)

theorem exists_card_subdivision {d : ℕ} (hd : ∃ s ∈ Γ, #s = d + 1) :
    ∃ c ∈ subdivision Γ, #c = d + 1 := by
  obtain ⟨s, hs, hc⟩ := hd
  have h0 : faceCount (subdivision Γ) (d + 1) ≠ 0 := by
    rw [faceCount_subdivision Γ (Nat.succ_ne_zero d)]
    refine (sum_pos' (fun _ _ => Nat.zero_le _) ⟨⟨s, hs⟩, mem_univ _, ?_⟩).ne'
    rw [hc, chainCount_self]
    exact Nat.factorial_pos _
  obtain ⟨c, h1, h2⟩ := Set.nonempty_of_ncard_ne_zero h0
  exact ⟨c, h1.resolve_left fun e => by simp [e] at h2, h2⟩

theorem dim_subdivision (hne : ∃ s, s ∈ Γ) : dim (subdivision Γ) = dim Γ :=
  dim_eq (card_le_of_subdivision (dim_spec hne).1) (exists_card_subdivision (dim_spec hne).2)

/-- The barycentric subdivision of a Cohen–Macaulay complex is Cohen–Macaulay. -/
theorem CohenMacaulay.subdivision (h : CohenMacaulay K Γ) (hne : ∃ s, s ∈ Γ) :
    CohenMacaulay K (subdivision Γ) := by
  obtain ⟨ε, hε⟩ := exists_inc K (V ⊕ Finset V)
  obtain ⟨h1, s, hs, hc⟩ := dim_spec hne
  rw [cohenMacaulay_iff (inc_pullSign ((Function.Embedding.subtype _).trans .inr) hε)]
  have h2 := ((cohenMacaulay_iff (inc_pullSign .inl hε) Γ).mp h).cmUpTo (inc_pullSign _ hε)
    (down_faces Γ) ⟨s, .inr hs, hc.ge⟩
  refine (CMUpTo.subdivision hε h2).cmFamily ?_
  rintro c (rfl | hc)
  · simp
  · exact card_le_of_subdivision h1 c hc

/-! ### The degree of the `h`-polynomial -/

omit [DecidableEq V] in
theorem euler_faces (Γ : PreAbstractSimplicialComplex V) :
    euler (faces Γ) = faceSum Γ fun j => (-1) ^ j := rfl

omit [DecidableEq V] in
theorem faceSum_eq_add (f : ℕ → ℤ) : faceSum Γ f = f 0 + ∑ G : Γ, f #G.1 := by
  classical
  have h1 : ({s : Finset V | IsFace Γ s} : Finset _) =
      insert ∅ ((univ : Finset Γ).map (.subtype _)) := by
    ext s
    rw [mem_filter]
    simp [IsFace]
  have h2 : ∅ ∉ (univ : Finset Γ).map (.subtype _) := fun h => by
    obtain ⟨G, -, hG⟩ := mem_map.mp h
    have hG' : G.1 = ∅ := hG
    exact not_nonempty_empty (hG' ▸ (Γ.isRelLowerSet_faces G.2).1)
  rw [faceSum, filter_congr_decidable, h1, sum_insert h2, sum_map]
  rfl

theorem faceSum_subdivision {d : ℕ} (hd : ∀ s ∈ Γ, #s ≤ d + 1) (f : ℕ → ℤ) :
    faceSum (subdivision Γ) f = f 0 + ∑ G : Γ, ∑ k ∈ range (d + 2), f k * chainCount k #G.1 := by
  rw [faceSum_eq (N := d + 2)]
  · rw [sum_range_succ', add_comm, sum_comm, sum_range_succ' _ (d + 1),
      sum_eq_zero (f := fun G : Γ => f 0 * (chainCount 0 #G.1 : ℤ)) fun G _ => by simp [chainCount]]
    have h0 : faceCount (subdivision Γ) 0 = 1 := by
      rw [faceCount, Set.ncard_eq_one]
      refine ⟨∅, ?_⟩
      ext c
      simp only [Set.mem_ofPred_eq, card_eq_zero, Set.mem_singleton_iff]
      exact ⟨fun h => h.2, fun h => ⟨.inl h, h⟩⟩
    rw [h0]
    rw [add_zero, Nat.cast_one, one_mul]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [faceCount_subdivision Γ (Nat.succ_ne_zero k), Nat.cast_sum, sum_mul]
    exact sum_congr rfl fun G _ => mul_comm _ _
  · rintro c (rfl | hc)
    · simp
    · have := card_le_of_subdivision hd c hc; omega

theorem coeff_one_sub_X_pow (n m : ℕ) :
    ((1 - Polynomial.X : Polynomial ℤ) ^ n).coeff m = (-1) ^ m * n.choose m := by
  have h : (1 - Polynomial.X : Polynomial ℤ) ^ n =
      ((1 + Polynomial.X) ^ n).comp (Polynomial.C (-1) * Polynomial.X) := by simp [sub_eq_add_neg]
  rw [h, Polynomial.comp_C_mul_X_coeff, Polynomial.coeff_one_add_X_pow, mul_comm]

open Classical in
/-- The sum over all faces `ρ` of the Euler characteristics of the links. -/
theorem faceSum_neg_two (Γ : PreAbstractSimplicialComplex V) :
    faceSum Γ (fun j => (-2 : ℤ) ^ j) =
      ∑ ρ : Finset V, if ρ ∈ faces Γ then (-1) ^ #ρ * euler (lnk (faces Γ) ρ) else 0 := by
  have h1 : ∀ s : Finset V, (-2 : ℤ) ^ #s = ∑ _ρ ∈ s.powerset, (-1) ^ #s := fun s => by
    rw [sum_const, card_powerset, nsmul_eq_mul, Nat.cast_pow, ← mul_pow]; norm_num
  simp only [faceSum, h1]
  rw [sum_comm' (t' := univ.filter (· ∈ faces Γ))
    (s' := fun ρ => univ.filter fun s => IsFace Γ s ∧ ρ ⊆ s), sum_filter]
  · refine sum_congr rfl fun ρ _ => ?_
    split_ifs with hρ
    · rw [euler, mul_sum]
      refine sum_bij' (fun s _ => s \ ρ) (fun τ _ => τ ∪ ρ) ?_ ?_ ?_ ?_ ?_
      · intro s hs
        obtain ⟨-, h2, h3⟩ := mem_filter.mp hs
        exact mem_filter.mpr ⟨mem_univ _, sdiff_disjoint, by
          rw [sdiff_union_of_subset h3]; exact h2⟩
      · intro τ hτ
        obtain ⟨-, h2, h3⟩ := mem_filter.mp hτ
        exact mem_filter.mpr ⟨mem_univ _, h3, subset_union_right⟩
      · intro s hs
        exact sdiff_union_of_subset (mem_filter.mp hs).2.2
      · intro τ hτ
        exact union_sdiff_cancel_right (mem_filter.mp hτ).2.1
      · intro s hs
        have h3 := (mem_filter.mp hs).2.2
        rw [← pow_add, card_sdiff_of_subset h3, Nat.add_sub_cancel' (card_le_card h3)]
    · rfl
  · intro s ρ
    simp only [mem_filter, mem_univ, true_and, mem_powerset]
    exact ⟨fun h => ⟨h, h.1.mono h.2⟩, fun h => h.1⟩

/-- The number `(-1)^(d+1) ∑ (-2)^#σ` is positive for a `d`-dimensional Cohen–Macaulay complex. -/
theorem exists_faceSum_neg_two (hcm : CohenMacaulay K Γ) {d : ℕ} (hd : ∀ s ∈ Γ, #s ≤ d + 1)
    (hd' : ∃ s ∈ Γ, #s = d + 1) :
    ∃ p : ℕ, 0 < p ∧ faceSum Γ (fun j => (-2 : ℤ) ^ j) = (-1) ^ (d + 1) * p := by
  classical
  obtain ⟨ε, hε⟩ := exists_inc K V
  obtain ⟨F, hF, hFc⟩ := hd'
  have hd0 : ∀ s ∈ faces Γ, #s ≤ d + 1 := by
    rintro s (rfl | hs)
    · simp
    · exact hd s hs
  have hup := ((cohenMacaulay_iff hε Γ).mp hcm).cmUpTo hε (down_faces Γ) ⟨F, .inr hF, hFc.ge⟩
  have key : ∀ ρ, ∃ r : ℕ, (if ρ ∈ faces Γ then (-1) ^ #ρ * euler (lnk (faces Γ) ρ) else 0) =
      (-1) ^ (d + 1) * (r : ℤ) ∧ (ρ = F → 0 < r) := fun ρ => by
    by_cases hρ : ρ ∈ faces Γ
    · rw [ite_eq_left hρ]
      have hle := hd0 ρ hρ
      obtain ⟨r, hr, -⟩ := exists_euler_eq hε ((down_faces Γ).link ρ) (m := d + 1 - #ρ)
        (fun s hs => by
          have := hd0 _ hs.2
          rw [card_union_of_disjoint hs.1] at this
          omega) fun j hj => hup ρ hρ j (by omega)
      refine ⟨r, by rw [hr, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hle], ?_⟩
      rintro rfl
      have h1 : lnk (faces Γ) ρ = {∅} := by
        ext s
        simp only [lnk, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨h1, h2⟩
          have := hd0 _ h2
          rw [card_union_of_disjoint h1, hFc] at this
          exact card_eq_zero.mp (by omega)
        · rintro rfl; exact ⟨disjoint_empty_left _, by simpa using hρ⟩
      rw [h1, hFc, Nat.sub_self, pow_zero, one_mul] at hr
      have h2 : euler ({∅} : Set (Finset V)) = 1 := by
        rw [euler, sum_eq_single ∅] <;> simp +contextual
      rw [h2] at hr
      omega
    · exact ⟨0, by simp [hρ], fun h => absurd (h ▸ .inr hF) hρ⟩
  choose r hr hr' using key
  refine ⟨∑ ρ, r ρ, sum_pos' (fun _ _ => Nat.zero_le _) ⟨F, mem_univ _, hr' F rfl⟩, ?_⟩
  rw [faceSum_neg_two, sum_congr rfl fun ρ _ => hr ρ, ← mul_sum, Nat.cast_sum]

/-- **Lemma 5.** The `h`-polynomial of the barycentric subdivision of a `d`-dimensional acyclic
Cohen–Macaulay complex has degree `d`. -/
theorem natDegree_hPolynomial_subdivision (hcm : CohenMacaulay K Γ) (hac : Acyclic K Γ) {d : ℕ}
    (hd : ∀ s ∈ Γ, #s ≤ d + 1) (hd' : ∃ s ∈ Γ, #s = d + 1) :
    (hPolynomial (subdivision Γ) d).natDegree = d := by
  obtain ⟨ε, hε⟩ := exists_inc K V
  have hd0 : ∀ s ∈ faces Γ, #s ≤ d + 1 := by
    rintro s (rfl | hs)
    · simp
    · exact hd s hs
  have hchi : faceSum Γ (fun j => (-1 : ℤ) ^ j) = 0 := by
    obtain ⟨r, h1, h2⟩ := exists_euler_eq hε (down_faces Γ) hd0
      fun j _ => (acyclic_iff hε Γ).mp hac j
    rw [← euler_faces, h1, h2 ((acyclic_iff hε Γ).mp hac _)]; simp
  obtain ⟨p, hp, hsum⟩ := exists_faceSum_neg_two hcm hd hd'
  have hpos : ∀ G : Γ, #G.1 < d + 2 ∧ #G.1 ≠ 0 := fun G =>
    ⟨by have := hd G.1 G.2; omega, (card_pos.mpr (Γ.isRelLowerSet_faces G.2).1).ne'⟩
  have e1 : faceSum (subdivision Γ) (fun j => (-1 : ℤ) ^ j) = 0 := by
    rw [faceSum_subdivision hd, sum_congr rfl fun G _ =>
      (sum_chainCount #G.1 (d + 1) (hpos G).1 (hpos G).2).1, ← hchi, faceSum_eq_add]
  have e2 : faceSum (subdivision Γ) (fun j => (-1 : ℤ) ^ j * j) = (-1) ^ (d + 1) * p := by
    rw [faceSum_subdivision hd, sum_congr rfl fun G _ =>
      (sum_chainCount #G.1 (d + 1) (hpos G).1 (hpos G).2).2, sum_sub_distrib, ← hsum,
      ← sub_zero (faceSum Γ _), ← hchi, faceSum_eq_add, faceSum_eq_add]
    simp
  have hcard := card_le_of_subdivision hd
  have hlt : ∀ s, IsFace (subdivision Γ) s → #s < d + 2 := by
    rintro s (rfl | hs)
    · simp
    · have := hcard s hs; omega
  have hcoef : ∀ m, (hPolynomial (subdivision Γ) d).coeff m = ∑ j ∈ range (d + 2),
      (faceCount (subdivision Γ) j : ℤ) *
        (Polynomial.X ^ j * (1 - Polynomial.X) ^ (d + 1 - j) : Polynomial ℤ).coeff m := fun m => by
    rw [hPolynomial, Polynomial.finsetSum_coeff]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_assoc, ← nsmul_eq_mul, Polynomial.coeff_smul, nsmul_eq_mul]
  have c1 : (hPolynomial (subdivision Γ) d).coeff (d + 1) = 0 := by
    rw [hcoef]
    have h1 : ∀ j ∈ range (d + 2), (faceCount (subdivision Γ) j : ℤ) *
        (Polynomial.X ^ j * (1 - Polynomial.X) ^ (d + 1 - j) : Polynomial ℤ).coeff (d + 1) =
          (-1) ^ (d + 1) * ((faceCount (subdivision Γ) j : ℤ) * (-1) ^ j) := fun j hj => by
      have hj' : j ≤ d + 1 := by have := mem_range.mp hj; omega
      rw [Polynomial.coeff_X_pow_mul', ite_eq_left hj', coeff_one_sub_X_pow, Nat.choose_self]
      have : (-1 : ℤ) ^ (d + 1 - j) = (-1) ^ (d + 1) * (-1) ^ j := by
        nth_rw 2 [← Nat.sub_add_cancel hj']
        rw [pow_add, mul_assoc, ← pow_add, ← two_mul, pow_mul]; norm_num
      rw [this]; push_cast; ring
    rw [sum_congr rfl h1, ← mul_sum, ← faceSum_eq hlt, e1, mul_zero]
  have c2 : (hPolynomial (subdivision Γ) d).coeff d = p := by
    rw [hcoef]
    have h1 : ∀ j ∈ range (d + 2), (faceCount (subdivision Γ) j : ℤ) *
        (Polynomial.X ^ j * (1 - Polynomial.X) ^ (d + 1 - j) : Polynomial ℤ).coeff d =
          (-1) ^ d * (d + 1) * ((faceCount (subdivision Γ) j : ℤ) * (-1) ^ j) +
          (-1) ^ (d + 1) * ((faceCount (subdivision Γ) j : ℤ) * ((-1) ^ j * j)) := fun j hj => by
      rw [Polynomial.coeff_X_pow_mul']
      rcases Nat.lt_or_ge d j with hlt | hle
      · obtain rfl : j = d + 1 := by have := mem_range.mp hj; omega
        rw [ite_eq_right (by omega)]; push_cast; ring
      · rw [ite_eq_left hle, coeff_one_sub_X_pow]
        have h2 : (d + 1 - j).choose (d - j) = d + 1 - j := by
          rw [show d + 1 - j = d - j + 1 by omega, Nat.choose_succ_self_right]
        have h3 : ((d + 1 - j : ℕ) : ℤ) = d + 1 - j := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        have : (-1 : ℤ) ^ (d - j) = (-1) ^ d * (-1) ^ j := by
          nth_rw 2 [← Nat.sub_add_cancel hle]
          rw [pow_add, mul_assoc, ← pow_add, ← two_mul, pow_mul]; norm_num
        rw [this, h2, h3]; ring
    rw [sum_congr rfl h1, sum_add_distrib, ← mul_sum, ← mul_sum, ← faceSum_eq hlt,
      ← faceSum_eq hlt, e1, e2, mul_zero, zero_add, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
    norm_num
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm
    rcases Nat.eq_or_lt_of_le hm with rfl | hm
    · exact c1
    · rw [hcoef]
      refine sum_eq_zero fun j hj => ?_
      rw [Polynomial.coeff_X_pow_mul']
      split_ifs
      · rw [coeff_one_sub_X_pow, Nat.choose_eq_zero_of_lt
          (by have := mem_range.mp hj; omega)]
        simp
      · simp
  · rw [c2]; exact_mod_cast hp.ne'

/-! ### The numbers of faces -/

theorem faceCount_subdivision_eq {d : ℕ} (hd : ∀ s ∈ Γ, #s ≤ d + 1) {k : ℕ} (hk : k ≠ 0) :
    faceCount (subdivision Γ) k = ∑ j ∈ range (d + 2), faceCount Γ j * chainCount k j := by
  have h0 : chainCount k 0 = 0 := chainCount_of_lt k 0 (Nat.pos_of_ne_zero hk)
  have h1 := faceSum_eq_add (Γ := Γ) fun j => (chainCount k j : ℤ)
  rw [h0, Nat.cast_zero, zero_add, faceSum_eq (N := d + 2)] at h1
  · rw [faceCount_subdivision Γ hk]
    exact_mod_cast h1.symm
  · rintro s (rfl | hs)
    · simp
    · have := hd s hs; omega

/-- **Lemma 6**, for complexes of dimension at most `d = n + 2`. -/
theorem faceCount_subdivision_sub {n : ℕ} (hd : ∀ s ∈ Γ, #s ≤ n + 3) {d F P T : ℚ}
    (hdn : d = n + 2) (hF : F = (n + 3).factorial * faceCount Γ (n + 3))
    (hP : P = (n + 2).factorial * faceCount Γ (n + 2))
    (hT : T = (n + 1).factorial * faceCount Γ (n + 1)) :
    (faceCount (subdivision Γ) (n + 1) : ℚ) - faceCount (subdivision Γ) (n + 2) =
      ((d - 1) * (d - 2) / 8 + (d - 1) / 6 - d / 2) * F + (d - 3) / 2 * P + T := by
  have hz : ∀ k, ∑ j ∈ range k, faceCount Γ j * chainCount k j = 0 := fun k =>
    sum_eq_zero fun j hj => by rw [chainCount_of_lt _ _ (mem_range.mp hj), mul_zero]
  rw [faceCount_subdivision_eq (d := n + 2) hd (by omega : n + 1 ≠ 0),
    faceCount_subdivision_eq (d := n + 2) hd (by omega : n + 2 ≠ 0),
    sum_range_succ, sum_range_succ, sum_range_succ, hz, sum_range_succ, sum_range_succ, hz]
  push_cast
  rw [chainCount_self, chainCount_self, chainCount_pred, chainCount_pred_two,
    show n + 2 + 1 = n + 1 + 2 from rfl, chainCount_pred, hdn, hF, hP, hT]
  push_cast
  ring

/-- If every face with five elements lies in at most three facets, then
`6 f_5 ≤ 3 f_4`. -/
theorem six_mul_faceCount_le (hd : ∀ s ∈ Γ, #s ≤ 6)
    (h : ∀ σ ∈ Γ, #σ = 5 → {F | IsFacet Γ F ∧ σ ⊆ F}.ncard ≤ 3) :
    6 * faceCount Γ 6 ≤ 3 * faceCount Γ 5 := by
  classical
  have hc : ∀ k, faceCount Γ k = #{s : Finset V | IsFace Γ s ∧ #s = k} := fun k => by
    rw [faceCount, ← Set.ncard_coe_finset]; simp
  rw [hc, hc, mul_comm 6, mul_comm 3]
  refine card_mul_le_card_mul (fun F σ : Finset V => σ ⊆ F) (fun F hF => ?_) fun σ hσ => ?_
  · obtain ⟨-, h1, h2⟩ := mem_filter.mp hF
    have : F.powersetCard 5 ⊆ bipartiteAbove (fun F σ : Finset V => σ ⊆ F)
        ({s : Finset V | IsFace Γ s ∧ #s = 5} : Finset _) F := fun σ hσ => by
      obtain ⟨h3, h4⟩ := mem_powersetCard.mp hσ
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, h1.mono h3, h4⟩, h3⟩
    have h5 := card_le_card this
    rw [card_powersetCard, h2] at h5
    exact h5
  · obtain ⟨-, h1, h2⟩ := mem_filter.mp hσ
    refine le_trans ?_ (h σ (h1.resolve_left fun e => by simp [e] at h2) h2)
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard (fun F hF => ?_) (Set.toFinite _)
    obtain ⟨h3, h4⟩ := mem_filter.mp (mem_coe.mp hF)
    obtain ⟨-, h5, h6⟩ := mem_filter.mp h3
    refine ⟨⟨h5, fun G hG hle => ?_⟩, h4⟩
    refine (eq_of_subset_of_card_le hle ?_).ge
    rcases hG with rfl | hG
    · simp
    · rw [h6]; exact hd G hG

theorem faceCount_subdivision_le {d : ℕ} (hd : ∀ s ∈ Γ, #s ≤ d + 1)
    (h : 6 ≤ d ∨ d = 5 ∧ ∀ σ ∈ Γ, #σ = 5 → {F | IsFacet Γ F ∧ σ ⊆ F}.ncard ≤ 3) :
    faceCount (subdivision Γ) d ≤ faceCount (subdivision Γ) (d - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
  have h6 := faceCount_subdivision_sub hd rfl rfl rfl rfl
  have hP : (0 : ℚ) ≤ (n + 2).factorial * faceCount Γ (n + 2) := by positivity
  have hT : (0 : ℚ) ≤ (n + 1).factorial * faceCount Γ (n + 1) := by positivity
  have hF : (0 : ℚ) ≤ (n + 3).factorial * faceCount Γ (n + 3) := by positivity
  suffices (0 : ℚ) ≤ faceCount (subdivision Γ) (n + 1) - faceCount (subdivision Γ) (n + 2) by
    exact_mod_cast sub_nonneg.mp this
  rw [h6]
  rcases h with h | ⟨h, h3⟩
  · have hn : (4 : ℚ) ≤ n := by exact_mod_cast (by omega : 4 ≤ n)
    refine add_nonneg (add_nonneg (mul_nonneg ?_ hF) (mul_nonneg ?_ hP)) hT
    · nlinarith
    · linarith
  · obtain rfl : n = 3 := by omega
    have h7 : (6 : ℚ) * faceCount Γ 6 ≤ 3 * faceCount Γ 5 := by
      exact_mod_cast six_mul_faceCount_le hd h3
    norm_num [Nat.factorial] at hT ⊢
    linarith

/-! ### Theorem 2 -/

/-- The colour of a face of `Γ` is its dimension. -/
def faceColour (Γ : PreAbstractSimplicialComplex V) (d : ℕ) (G : Γ) : Fin (d + 1) :=
  Fin.ofNat (d + 1) (#G.1 - 1)

omit [Fintype V] [DecidableEq V] in
theorem faceColour_eq_iff {d : ℕ} (hd : ∀ s ∈ Γ, #s ≤ d + 1) (G : Γ) (i : Fin (d + 1)) :
    faceColour Γ d G = i ↔ #G.1 = i + 1 := by
  have h1 := hd G.1 G.2
  have h2 := card_pos.mpr (Γ.isRelLowerSet_faces G.2).1
  rw [faceColour, Fin.ext_iff, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

theorem isUnexpected_colourSum (hcm : CohenMacaulay K Γ) (hac : Acyclic K Γ) {d : ℕ}
    (hdim : dim Γ = d)
    (h : 6 ≤ d ∨ d = 5 ∧ ∀ σ ∈ Γ, #σ = 5 → {F | IsFacet Γ F ∧ σ ⊆ F}.ncard ≤ 3) :
    IsUnexpected (subdivision Γ) d 2 d (fun _ => 1) (fun i => colourSum K Γ i) := by
  obtain ⟨h1, h2⟩ := dim_spec hac.nonempty
  rw [hdim] at h1 h2
  have he : (fun i : Fin (d + 1) => colourSum K Γ i) = classSum K (faceColour Γ d) := by
    funext i
    rw [colourSum, classSum]
    refine sum_congr ?_ fun _ _ => rfl
    ext G
    simp [faceColour_eq_iff h1]
  rw [he]
  refine isUnexpected_classSum K (fun G H hne hGH heq => hne ?_)
    (natDegree_hPolynomial_subdivision hcm hac h1 h2) ?_
  · have h3 := (faceColour_eq_iff h1 G _).mp heq
    have h4 := (faceColour_eq_iff h1 H _).mp rfl
    rcases hGH.2 G (by simp) H (by simp) with h5 | h5
    · exact Subtype.ext (eq_of_subset_of_card_le h5 (by omega))
    · exact Subtype.ext (eq_of_subset_of_card_le h5 (by omega)).symm
  · rw [ite_eq_right (by omega)]
    exact faceCount_subdivision_le h1 h

end UnexpectedParametersAcyclic
