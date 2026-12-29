import Conjectures.PolynomialRemovalThresholdsDense.Sampling
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The homomorphism threshold bounds the polynomial removal threshold

Theorem 1.4 of Gishboliner, Jin and Sudakov, `δ_poly(H) ≤ δ_hom(𝓘_H)`, which the written proof cites.
A graph with many edge-disjoint copies of `H` is far from every graph `F` with `H ↛ F`. A random
sample of polynomially many vertices is then not homomorphic to `F` but still has large minimum
degree, hence it receives a homomorphism from `H`.
-/

namespace PolynomialRemovalThresholdsDense

open SimpleGraph Finset

section Far

variable {W V X : Type*} [Fintype V] {H : SimpleGraph W} {G : SimpleGraph V} {F : SimpleGraph X}

open Classical in
/-- Every map to `F` has a bad edge in every copy of `H`. -/
theorem far_of_disjointCopies (hF : ¬ Nonempty (H →g F)) {t : ℝ} (hc : HasDisjointCopies H G t)
    (φ : V → X) :
    t ≤ (univ.filter fun x : V × V => G.Adj x.1 x.2 ∧ ¬ F.Adj (φ x.1) (φ x.2)).card := by
  obtain ⟨C, hC, ht⟩ := hc
  have hbad : ∀ f : Copy H G, ∃ e : W × W, H.Adj e.1 e.2 ∧ ¬ F.Adj (φ (f e.1)) (φ (f e.2)) := by
    intro f
    by_contra hne
    push Not at hne
    exact hF ⟨⟨fun u => φ (f u), fun {u v} h => hne (u, v) h⟩⟩
  choose e he1 he2 using hbad
  refine ht.trans (Nat.cast_le.2 ?_)
  refine card_le_card_of_injOn (fun f => (f (e f).1, f (e f).2)) (fun f _ => ?_) fun f hf f' hf' h => ?_
  · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    exact ⟨f.toHom.map_adj (he1 f), he2 f⟩
  · by_contra hne
    have h1 : s(f (e f).1, f (e f).2) ∈ copyEdges f := ⟨s((e f).1, (e f).2), he1 f, rfl⟩
    have h2 : s(f' (e f').1, f' (e f').2) ∈ copyEdges f' := ⟨s((e f').1, (e f').2), he1 f', rfl⟩
    simp only [Prod.mk.injEq] at h
    rw [← h.1, ← h.2] at h2
    exact Set.disjoint_left.1 (hC hf hf' hne) h1 h2

end Far

/-- The numerical choice of the sample size `m + 1 ≤ C / ε²`. -/
theorem exists_sampleSize (k : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ m j : ℕ, ((m + 1 : ℕ) : ℝ) ≤ C / ε ^ 2 ∧
      (k : ℝ) < j * (ε / 3) ∧
      (2 * ((k : ℝ) + 1)) ^ j * (1 - ε / 3 / 2) ^ (m + 1) ≤ 1 / 4 ∧
      ((m : ℝ) + 1) * Real.exp (1 - c ^ 2 / 8 * m) ≤ 1 / 4 := by
  -- the bound for the degrees holds for all large `m`
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      ((m : ℝ) + 1) * Real.exp (1 - c ^ 2 / 8 * m) ≤ 1 / 4 := by
    set b := c ^ 2 / 8 with hb
    have hb0 : 0 < b := by positivity
    obtain ⟨m₀, hm₀⟩ := exists_nat_ge (4 * (2 * Real.exp 1) * (4 / b ^ 2) + 1)
    refine ⟨m₀, fun m hm => ?_⟩
    have hm1 : (m₀ : ℝ) ≤ m := by exact_mod_cast hm
    have hq : 0 ≤ 4 * (2 * Real.exp 1) * (4 / b ^ 2) := by positivity
    have hm2 : (1 : ℝ) ≤ m := by linarith
    have h1 : (b * m / 2) ^ 2 ≤ Real.exp (b * m) := by
      have h2 := Real.add_one_le_exp (b * m / 2)
      have h3 : 0 ≤ b * m / 2 := by positivity
      calc (b * m / 2) ^ 2 ≤ Real.exp (b * m / 2) ^ 2 := by gcongr; linarith
        _ = Real.exp (b * m) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [Real.exp_sub, mul_div_assoc', div_le_iff₀ (Real.exp_pos _)]
    have h4 : 4 * (2 * Real.exp 1) * (4 / b ^ 2) ≤ m := by linarith
    have h5 : 4 * (2 * Real.exp 1) ≤ m * (b ^ 2 / 4) := by
      have := mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ b ^ 2 / 4)
      refine le_trans (le_of_eq ?_) this
      field_simp
    have h6 : ((m : ℝ) + 1) * Real.exp 1 ≤ 2 * m * Real.exp 1 := by
      gcongr; linarith
    nlinarith
  set K : ℝ := 2 * ((k : ℝ) + 1) with hK
  have hK1 : 1 ≤ K := by rw [hK]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hK0 : 0 < K := by linarith
  set l := Real.log K with hl
  have hl0 : 0 ≤ l := Real.log_nonneg hK1
  refine ⟨6 * ((3 * k + 1) * l + 2) + m₀ + 1, by
    have : (0 : ℝ) ≤ 6 * ((3 * k + 1) * l + 2) + m₀ := by positivity
    linarith, fun ε hε hε1 => ?_⟩
  set A := 6 * ((3 * k + 1) * l + 2) with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨⌊A / ε ^ 2⌋₊ + m₀, ⌊(k : ℝ) / (ε / 3)⌋₊ + 1, ?_, ?_, ?_, hm₀ _ (by omega)⟩
  · push_cast
    have h1 : (⌊A / ε ^ 2⌋₊ : ℝ) ≤ A / ε ^ 2 := Nat.floor_le (by positivity)
    have h2 : (m₀ : ℝ) + 1 ≤ (m₀ + 1) / ε ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have : ε ^ 2 ≤ 1 := pow_le_one₀ hε.le hε1
      nlinarith [(Nat.cast_nonneg m₀ : (0 : ℝ) ≤ m₀)]
    calc _ ≤ A / ε ^ 2 + (m₀ + 1) / ε ^ 2 := by linarith
      _ = _ := by ring
  · have := Nat.lt_floor_add_one ((k : ℝ) / (ε / 3))
    rw [div_lt_iff₀ (by positivity)] at this
    exact_mod_cast this
  · set m := ⌊A / ε ^ 2⌋₊ + m₀
    set j := ⌊(k : ℝ) / (ε / 3)⌋₊ + 1 with hj
    have h1 : A / ε ^ 2 ≤ ((m + 1 : ℕ) : ℝ) := by
      have := Nat.lt_floor_add_one (A / ε ^ 2)
      simp only [m]; push_cast
      linarith [(Nat.cast_nonneg m₀ : (0 : ℝ) ≤ m₀)]
    have h2 : (j : ℝ) ≤ (3 * k + 1) / ε := by
      have h3 : (⌊(k : ℝ) / (ε / 3)⌋₊ : ℝ) ≤ k / (ε / 3) := Nat.floor_le (by positivity)
      rw [hj]; push_cast
      have h4 : (1 : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ hε]; linarith
      calc (⌊(k : ℝ) / (ε / 3)⌋₊ : ℝ) + 1 ≤ k / (ε / 3) + 1 / ε := by linarith
        _ = _ := by field_simp
    have h3 : K ^ j = Real.exp (j * l) := by rw [Real.exp_nat_mul, hl, Real.exp_log hK0]
    have h4 : (1 - ε / 3 / 2) ^ (m + 1) ≤ Real.exp (((m + 1 : ℕ) : ℝ) * -(ε / 6)) := by
      rw [Real.exp_nat_mul]
      refine pow_le_pow_left₀ (by linarith) ?_ _
      have := Real.add_one_le_exp (-(ε / 6))
      linarith
    have h5 : (j : ℝ) * l + ((m + 1 : ℕ) : ℝ) * -(ε / 6) ≤ -2 := by
      have h6 : A / ε ^ 2 * (ε / 6) = ((3 * k + 1) * l + 2) / ε := by
        rw [hA]; field_simp
      have h7 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ ε / 6)
      rw [h6] at h7
      have h8 := mul_le_mul_of_nonneg_right h2 hl0
      have h9 : (2 : ℝ) ≤ 2 / ε := by rw [le_div_iff₀ hε]; linarith
      have h10 : ((3 * k + 1) * l + 2) / ε = (3 * k + 1) / ε * l + 2 / ε := by ring
      linarith
    calc K ^ j * (1 - ε / 3 / 2) ^ (m + 1)
        ≤ Real.exp (j * l) * Real.exp (((m + 1 : ℕ) : ℝ) * -(ε / 6)) := by rw [h3]; gcongr
      _ = Real.exp (j * l + ((m + 1 : ℕ) : ℝ) * -(ε / 6)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-2) := Real.exp_le_exp.2 h5
      _ ≤ 1 / 4 := by
          rw [Real.exp_neg, one_div]
          refine inv_anti₀ (by norm_num) ?_
          have h11 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
          have := Real.add_one_le_exp (1 : ℝ)
          rw [h11]; nlinarith

/-- The hypothesis of the theorem: every graph without a homomorphic image of `H` and with minimum
degree at least `γ n` is homomorphic to `F`. -/
def ForcesHom {W X : Type*} (H : SimpleGraph W) (F : SimpleGraph X) (γ : ℝ) : Prop :=
  ∀ (m : ℕ) (G : SimpleGraph (Fin m)) [DecidableRel G.Adj], γ * m ≤ G.minDegree →
    ¬ Nonempty (H →g G) → Nonempty (G →g F)

section Main

variable {W X V : Type*} [Fintype W] [Fintype X] [Fintype V] {H : SimpleGraph W}
  {F : SimpleGraph X}

open Classical in
/-- At least half of the samples receive a homomorphism from `H`. -/
theorem half_samples [Nonempty V] {G : SimpleGraph V} (hF : ¬ Nonempty (H →g F)) {γ c ε : ℝ}
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hc : 0 < c) (hc1 : c ≤ 1) (hforce : ForcesHom H F γ)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hd : ∀ v, (γ + c) * Fintype.card V ≤ G.degree v)
    (hdis : HasDisjointCopies H G (ε * (Fintype.card V : ℝ) ^ 2)) {m j : ℕ}
    (h1 : (Fintype.card X : ℝ) < j * (ε / 3))
    (h2 : (2 * ((Fintype.card X : ℝ) + 1)) ^ j * (1 - ε / 3 / 2) ^ (m + 1) ≤ 1 / 4)
    (h3 : ((m : ℝ) + 1) * Real.exp (1 - c ^ 2 / 8 * m) ≤ 1 / 4) :
    1 / 2 * (Fintype.card V : ℝ) ^ (m + 1) ≤ (univ.filter fun s : Fin (m + 1) → V =>
      ∃ f : W → Fin (m + 1), IsHom H G (s ∘ f)).card := by
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  set n : ℝ := (Fintype.card V : ℝ) with hndef
  let A := univ.filter fun s : Fin (m + 1) → V => ListCol G F (fun _ => univ) s
  let B := univ.filter fun s : Fin (m + 1) → V => ∃ i,
      ((univ.filter fun j => G.Adj (s i) (s j)).card : ℝ) < γ * (m + 1)
  let C := univ.filter fun s : Fin (m + 1) → V => ∃ f : W → Fin (m + 1), IsHom H G (s ∘ f)
  have hcover : univ ⊆ (A ∪ B) ∪ C := by
    intro s _
    by_cases hB : s ∈ B
    · exact mem_union_left _ (mem_union_right _ hB)
    by_cases hC : s ∈ C
    · exact mem_union_right _ hC
    refine mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨mem_univ _, ?_⟩))
    simp only [B, mem_filter, mem_univ, true_and] at hB
    push Not at hB
    obtain ⟨φ⟩ := hforce (m + 1) (G.comap s) (by
      obtain ⟨i, hi⟩ := (G.comap s).exists_minimal_degree_vertex
      rw [hi, ← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
      have := hB i
      push_cast
      convert this
      exact Iff.rfl) (by
      rintro ⟨f⟩
      exact hC (mem_filter.2 ⟨mem_univ _, f, fun u v huv => f.map_adj huv⟩))
    exact ⟨φ, fun i => mem_univ _, fun i j hij => φ.map_adj hij⟩
  have hA : (A.card : ℝ) ≤ 1 / 4 * n ^ (m + 1) := by
    have h4 := card_listCol_le (G := G) (F := F) (η := ε / 3) (by positivity) (by linarith)
      (fun φ => by
        refine le_trans (le_of_eq (by ring)) (far_of_disjointCopies hF hdis φ)) (m + 1) j
      (fun _ => univ) (by
        rw [sum_const, card_univ, card_univ, nsmul_eq_mul, ← hndef]
        calc n * (Fintype.card X : ℝ) < n * (j * (ε / 3)) := by gcongr
          _ = _ := by ring)
    refine h4.trans ?_
    calc _ = (2 * ((Fintype.card X : ℝ) + 1)) ^ j * (1 - ε / 3 / 2) ^ (m + 1) * n ^ (m + 1) := by
          rw [mul_pow (1 - ε / 3 / 2), ← mul_assoc]
      _ ≤ _ := by gcongr
  have hB : (B.card : ℝ) ≤ 1 / 4 * n ^ (m + 1) := by
    refine (card_lowDegree_le G hγ hγ1 hc hc1 hd m).trans ?_
    calc _ = ((m : ℝ) + 1) * Real.exp (1 - c ^ 2 / 8 * m) * n ^ (m + 1) := by ring
      _ ≤ _ := by gcongr
  have h5 := (card_le_card hcover).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  rw [card_univ, Fintype.card_fun, Fintype.card_fin] at h5
  have h6 : n ^ (m + 1) ≤ A.card + B.card + C.card := by rw [hndef]; exact_mod_cast h5
  change _ ≤ (C.card : ℝ)
  linarith

open Classical in
/-- The number of copies is at least a constant times `S^{-P} n^h`, where `S` is the sample
size. -/
theorem copies_ge_of_samples [Nonempty W] [Nonempty V] {G : SimpleGraph V} {S : ℕ} (hS : 0 < S)
    (hcopy : 0 < G.labelledCopyCount H)
    (h : 1 / 2 * (Fintype.card V : ℝ) ^ S ≤ (univ.filter fun s : Fin S → V =>
      ∃ f : W → Fin S, IsHom H G (s ∘ f)).card) :
    ((1 / (2 * (S : ℝ) ^ Fintype.card W)) ^ (Fintype.card W ^ Fintype.card W) /
      (2 * (Fintype.card W : ℝ) ^ 2)) ^ Fintype.card W * (Fintype.card V : ℝ) ^ Fintype.card W ≤
        G.labelledCopyCount H := by
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hh : 0 < Fintype.card W := Fintype.card_pos
  set n : ℝ := (Fintype.card V : ℝ) with hndef
  set k := Fintype.card W with hk
  have hS1 : (1 : ℝ) ≤ S := by exact_mod_cast hS
  have hh1 : (1 : ℝ) ≤ k := by exact_mod_cast hh
  set β : ℝ := 1 / (2 * (S : ℝ) ^ k) with hβ
  have hβ0 : 0 < β := by positivity
  have hβ1 : β ≤ 1 := by
    rw [hβ, div_le_one (by positivity)]
    linarith [one_le_pow₀ (n := k) hS1]
  -- one map `f` works for many samples
  obtain ⟨f, hf⟩ : ∃ f : W → Fin S,
      β * n ^ S ≤ (univ.filter fun s : Fin S → V => IsHom H G (s ∘ f)).card := by
    by_contra hne
    push Not at hne
    have h1 : (univ.filter fun s : Fin S → V => ∃ f : W → Fin S, IsHom H G (s ∘ f)) ⊆
        univ.biUnion fun f : W → Fin S => univ.filter fun s : Fin S → V => IsHom H G (s ∘ f) := by
      intro s hs
      obtain ⟨f, hf⟩ := (mem_filter.1 hs).2
      exact mem_biUnion.2 ⟨f, mem_univ _, mem_filter.2 ⟨mem_univ _, hf⟩⟩
    have h2 : ((univ.filter fun s : Fin S → V => ∃ f : W → Fin S, IsHom H G (s ∘ f)).card : ℝ) ≤
        ∑ f : W → Fin S, ((univ.filter fun s : Fin S → V => IsHom H G (s ∘ f)).card : ℝ) := by
      exact_mod_cast (card_le_card h1).trans card_biUnion_le
    have hne' : Nonempty (W → Fin S) := ⟨fun _ => ⟨0, hS⟩⟩
    have h3 := sum_lt_sum_of_nonempty (univ_nonempty (α := W → Fin S)) fun f _ => hne f
    rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul] at h3
    have h4 : ((S ^ Fintype.card W : ℕ) : ℝ) * (β * n ^ S) = 1 / 2 * n ^ S := by
      push_cast
      rw [hβ, ← hk]
      field_simp
    linarith
  have h1 := homCount_ge f hβ0 hβ1 hf
  rw [← hndef, ← hk] at h1
  set β' := β ^ (k ^ k) with hβ'
  have hβ'0 : 0 < β' := by positivity
  have hβ'1 : β' ≤ 1 := pow_le_one₀ hβ0.le hβ1
  have h2 : ((univ.filter (IsHom H G)).card : ℝ) * n ≤
      G.labelledCopyCount H * n + k ^ 2 * n ^ k := by
    rw [hndef]
    exact_mod_cast homCount_le H G
  set τ := β' / (2 * (k : ℝ) ^ 2) with hτ
  have hτ0 : 0 < τ := by positivity
  by_cases hbig : 1 ≤ τ * n
  · -- large `n`
    have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hh1
    have h3 : k ^ 2 * n ^ k ≤ β' / 2 * n ^ k * n := by
      have e : β' / 2 = τ * k ^ 2 := by rw [hτ]; field_simp
      rw [e]
      have : 0 ≤ (k : ℝ) ^ 2 * n ^ k := by positivity
      nlinarith
    have h4 : β' / 2 * n ^ k ≤ G.labelledCopyCount H := by
      refine le_of_mul_le_mul_right ?_ hn
      have := mul_le_mul_of_nonneg_right h1 hn.le
      linarith
    refine le_trans ?_ h4
    gcongr
    have h5 : τ ≤ β' / 2 := by
      rw [hτ]
      gcongr
      linarith
    have h6 : τ ≤ 1 := by linarith
    calc τ ^ k ≤ τ ^ 1 := pow_le_pow_of_le_one hτ0.le h6 hh
      _ ≤ _ := by rw [pow_one]; exact h5
  · -- small `n`
    push Not at hbig
    rw [← mul_pow]
    have h3 : (τ * n) ^ k ≤ 1 := pow_le_one₀ (by positivity) hbig.le
    exact h3.trans (by exact_mod_cast hcopy)

/-- **Theorem 1.4 of Gishboliner, Jin and Sudakov**, for one target graph `F`: if `H ↛ F` and every
graph `G` with `H ↛ G` and minimum degree at least `γ n` is homomorphic to `F`, then
`δ_poly(H) ≤ γ`. -/
theorem polyRemovalThreshold_le_of_forcesHom (hF : ¬ Nonempty (H →g F)) {γ : ℝ} (hγ : 0 ≤ γ)
    (hforce : ForcesHom H F γ) : polyRemovalThreshold H ≤ γ := by
  classical
  have hW : Nonempty W := by
    by_contra hW
    rw [not_nonempty_iff] at hW
    exact hF ⟨⟨fun u => isEmptyElim u, fun {u} => isEmptyElim u⟩⟩
  refine le_of_forall_gt_imp_ge_of_dense fun γ' hγ' => ?_
  by_cases hγ1 : 1 ≤ γ'
  · exact (polyRemovalThreshold_le_one H).trans hγ1
  push Not at hγ1
  refine csInf_le ⟨0, fun _ h => h.1⟩ ⟨hγ.trans hγ'.le, hγ1.le, ?_⟩
  obtain ⟨c, hc⟩ : ∃ c, c = γ' - γ := ⟨_, rfl⟩
  have hc0 : 0 < c := by linarith
  obtain ⟨C, hC1, hC⟩ := exists_sampleSize (Fintype.card X) hc0
  set k := Fintype.card W with hk
  have hk0 : 0 < k := Fintype.card_pos
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk0
  -- the constants
  let κ : ℝ := ((1 / (2 * C ^ k)) ^ (k ^ k) / (2 * (k : ℝ) ^ 2)) ^ k
  let P : ℕ := 2 * k * k ^ k * k
  have hκ0 : 0 < κ := by positivity
  have hbase : ∀ ε : ℝ, 0 < ε → ((1 / (2 * (C / ε ^ 2) ^ k)) ^ (k ^ k) / (2 * (k : ℝ) ^ 2)) ^ k =
      κ * ε ^ P := by
    intro ε hε
    have e1 : 1 / (2 * (C / ε ^ 2) ^ k) = 1 / (2 * C ^ k) * ε ^ (2 * k) := by
      rw [div_pow, pow_mul]
      field_simp
    rw [e1, mul_pow, ← pow_mul, mul_div_right_comm, mul_pow, ← pow_mul]
  have hκ1 : κ ≤ 1 := by
    refine pow_le_one₀ (by positivity) ?_
    rw [div_le_one (by positivity)]
    refine (pow_le_one₀ (by positivity) ?_).trans ?_
    · rw [div_le_one (by positivity)]
      linarith [one_le_pow₀ (n := k) hC1]
    · nlinarith
  have hmain : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → κ * ε ^ P ≤ removalDensity ε H γ' := by
    intro ε hε hε1
    refine (isGreatest_removalDensity ε H γ').2 ⟨by positivity, ?_, fun n G hd hdis => ?_⟩
    · nlinarith [pow_le_one₀ (n := P) hε.le hε1, pow_pos hε P]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [Nat.cast_zero, zero_pow (by omega), mul_zero]
      exact Nat.cast_nonneg _
    have hV : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    obtain ⟨m, j, hm, h1, h2, h3⟩ := hC ε hε hε1
    have hdis' : HasDisjointCopies H G (ε * (Fintype.card (Fin n) : ℝ) ^ 2) := by
      rwa [Fintype.card_fin]
    have hdeg : ∀ v, (γ + c) * Fintype.card (Fin n) ≤ G.degree v := by
      intro v
      rw [Fintype.card_fin, hc, add_sub_cancel]
      refine hd.trans ?_
      exact_mod_cast (by convert G.minDegree_le_degree v)
    have h4 := half_samples hF hγ (hγ'.le.trans hγ1.le) hc0 (by linarith) hforce hε hε1 hdeg
      hdis' h1 h2 h3
    have hcopy : 0 < G.labelledCopyCount H := by
      obtain ⟨𝒞, -, h𝒞⟩ := hdis
      have h5 : (0 : ℝ) < 𝒞.card := lt_of_lt_of_le (by positivity) h𝒞
      obtain ⟨f, -⟩ := card_pos.1 (Nat.cast_pos.1 h5)
      exact labelledCopyCount_pos.2 ⟨f⟩
    have h5 := copies_ge_of_samples (by omega) hcopy h4
    rw [← hk, Fintype.card_fin] at h5
    refine le_trans ?_ h5
    rw [← hbase ε hε]
    gcongr
  refine ⟨min κ (1 / (P + 1)), lt_min hκ0 (by positivity), fun ε hε hε1 => ?_⟩
  refine le_trans ?_ (hmain ε hε hε1)
  set μ := min κ (1 / ((P : ℝ) + 1)) with hμ
  have hμ0 : 0 < μ := lt_min hκ0 (by positivity)
  have h1 : (P : ℝ) ≤ 1 / μ := by
    have h2 : μ ≤ 1 / ((P : ℝ) + 1) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h2
    rw [le_div_iff₀ hμ0]
    nlinarith
  have h2 : ε ^ (1 / μ) ≤ ε ^ P := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hε hε1 h1
  exact mul_le_mul (min_le_left _ _) h2 (by positivity) hκ0.le

end Main

end PolynomialRemovalThresholdsDense
