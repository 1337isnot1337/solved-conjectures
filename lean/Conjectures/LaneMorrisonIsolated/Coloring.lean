import Conjectures.LaneMorrisonIsolated.Local
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.EquivFin

/-!
# The colouring lemma

For `0 < η < 1 / 2` there is `a > 0` such that, for all large `k`, every finite graph of maximum
degree at most `a k ^ 3 / log k` has a proper colouring in which no connected induced subgraph on
at most `k` vertices with at least `η k ^ 2` edges is rainbow.
-/

namespace LaneMorrisonIsolated

open Finset Function SimpleGraph Filter Real

section

variable {V : Type*} [Fintype V] [DecidableEq V] {B : SimpleGraph V} [DecidableRel B.Adj]

lemma card_edgesIn_le (X : Finset V) : #(edgesIn B X) ≤ #X ^ 2 := by
  have hsub : edgesIn B X ⊆ (X ×ˢ X).image fun p => s(p.1, p.2) := by
    intro e he
    have h := (mem_filter.1 he).2
    induction e with
    | _ a b =>
      exact mem_image.2 ⟨(a, b), mem_product.2 ⟨h a (Sym2.mem_mk_left _ _),
        h b (Sym2.mem_mk_right _ _)⟩, rfl⟩
  refine (card_le_card hsub).trans (card_image_le.trans ?_)
  rw [card_product, sq]

/-- The probability estimate for one vertex set, with explicit constants. -/
lemma card_staysRainbow_graph {D k N : ℕ} [NeZero N] (hD : ∀ x, B.degree x ≤ D) {X : Finset V}
    (hX : #X ≤ k) (hkD : k ^ 2 ≤ D) (hN : N = 2 ^ 23 * D) {l : ℝ} (hl : 1 ≤ l)
    (hk : (k : ℝ) ^ 2 ≤ exp l) (hkl : (k : ℝ) ≤ l)
    (hM : 10 ^ 5 * l ≤ #(edgesIn B X))
    (hM2 : 11 * l ≤ (#(edgesIn B X) : ℝ) ^ 2 / (10 ^ 4 * N)) :
    (#{ω : Sym2 V → Fin N | StaysRainbow (nbEdges B) (edgesIn B X) ω} : ℝ) ≤
      exp (-(10 * l)) * Fintype.card (Sym2 V → Fin N) := by
  set E := edgesIn B X with hE
  set M := #E with hMdef
  have hMk : M ≤ k ^ 2 := (card_edgesIn_le X).trans (Nat.pow_le_pow_left hX 2)
  have hM5 : 10 ^ 5 ≤ M := by
    have : (10 ^ 5 : ℝ) ≤ M := by linarith
    exact_mod_cast this
  have hMk' : 10 ^ 5 * k ≤ M := by
    have : (10 ^ 5 : ℝ) * k ≤ M := by linarith
    exact_mod_cast this
  obtain ⟨T, hTE, hT⟩ := exists_subset_card_eq (show M / 1000 ≤ #E from Nat.div_le_self _ _)
  set A := E \ T with hA
  have hAcard : #A + M / 1000 = M := by
    rw [hA, card_sdiff_of_subset hTE, hT]; omega
  obtain ⟨m, hm1, hm2⟩ : ∃ m, #A ≤ 16 * m ∧ 16 * m ≤ #A + 16 := ⟨#A / 16 + 1, by omega, by omega⟩
  have hNM : M ≤ N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hNMr : (M : ℝ) ≤ N := by exact_mod_cast hNM
  let ord : Sym2 V → ℕ := fun e => Fintype.equivFin (Sym2 V) e
  have hord : Injective ord := fun a b h => (Fintype.equivFin _).injective (Fin.val_injective h)
  have key := card_staysRainbow_le (C := Fin N) (nb := nbEdges B) (E := E) (A := A) (T := T)
    hord sdiff_subset hTE (by rw [hA, sdiff_union_of_subset hTE]) sdiff_disjoint nbEdges_symm
    notMem_nbEdges (L := M / 2) (d := 2 * D) (d' := 2 * k) (m := m)
    (θ := 1 - M / (5 * N)) (Q := 2 ^ 20) ?_ ?_ (by norm_num) (card_nbEdges_le hD) ?_ ?_ ?_
  · refine key.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    rw [hT]
    have h1 : ((M / 1000 : ℕ) : ℝ) * (2 ^ #A / (2 ^ 20) ^ m) ≤ exp (-(11 * l)) := by
      have h2 : ((M / 1000 : ℕ) : ℝ) ≤ exp l := by
        refine le_trans ?_ hk
        exact_mod_cast (Nat.div_le_self _ _).trans hMk
      have h3 : (2 : ℝ) ^ #A / (2 ^ 20) ^ m ≤ exp (-(12 * l)) := by
        rw [← pow_mul, div_le_iff₀ (by positivity), exp_neg, ← div_eq_inv_mul,
          le_div_iff₀ (exp_pos _)]
        have h4 : exp (12 * l) ≤ 2 ^ (4 * m) := by
          have h5 : exp (12 * l) ≤ exp (4 * m * (1 / 2)) := by
            apply exp_le_exp.2
            have : (#A : ℝ) ≤ 16 * m := by exact_mod_cast hm1
            have h6 : (M : ℝ) ≤ 2 * #A := by
              have : M ≤ 2 * #A := by omega
              exact_mod_cast this
            linarith
          refine h5.trans ?_
          rw [← exp_log (show (0 : ℝ) < 2 ^ (4 * m) by positivity), log_pow]
          apply exp_le_exp.2
          push_cast
          have := log_two_gt_d9
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        calc (2 : ℝ) ^ #A * exp (12 * l) ≤ 2 ^ (16 * m) * 2 ^ (4 * m) := by
              gcongr; norm_num
          _ = 2 ^ (20 * m) := by rw [← pow_add]; congr 1; ring
      calc _ ≤ exp l * exp (-(12 * l)) := by gcongr
        _ = _ := by rw [← exp_add]; congr 1; ring
    have h2 : (1 - (M : ℝ) / (5 * N)) ^ (M / 1000) ≤ exp (-(11 * l)) := by
      have h3 : 1 - (M : ℝ) / (5 * N) ≤ exp (-(M / (5 * N))) := by
        have := add_one_le_exp (-((M : ℝ) / (5 * N)))
        linarith
      have h0 : 0 ≤ 1 - (M : ℝ) / (5 * N) := by
        rw [sub_nonneg, div_le_one (by positivity)]
        linarith
      refine (pow_le_pow_left₀ h0 h3 _).trans ?_
      rw [← exp_nat_mul]
      apply exp_le_exp.2
      have h4 : (M : ℝ) / 2000 ≤ (M / 1000 : ℕ) := by
        have : M ≤ 2000 * (M / 1000) := by omega
        have : (M : ℝ) ≤ 2000 * (M / 1000 : ℕ) := by exact_mod_cast this
        linarith
      have h5 : (M : ℝ) / 2000 * (M / (5 * N)) ≤ (M / 1000 : ℕ) * (M / (5 * N)) := by
        gcongr
      have h6 : (M : ℝ) / 2000 * (M / (5 * N)) = (M : ℝ) ^ 2 / (10 ^ 4 * N) := by
        field_simp; norm_num
      linarith
    have h3 : 2 * exp (-(11 * l)) ≤ exp (-(10 * l)) := by
      have : exp (-(10 * l)) = exp l * exp (-(11 * l)) := by rw [← exp_add]; congr 1; ring
      rw [this]
      gcongr
      linarith [add_one_le_exp l]
    linarith
  · rw [sub_nonneg, div_le_one (by positivity)]
    linarith
  · rw [Fintype.card_fin, hT]
    have h1 : (M : ℝ) - 1 ≤ 2 * (M / 2 : ℕ) := by
      have : M ≤ 2 * (M / 2) + 1 := by omega
      have : (M : ℝ) ≤ 2 * (M / 2 : ℕ) + 1 := by exact_mod_cast this
      linarith
    have h2 : 1000 * ((M / 1000 : ℕ) : ℝ) ≤ M := by exact_mod_cast Nat.mul_div_le M 1000
    have h3 : (1 - (M : ℝ) / (5 * N)) * N = N - M / 5 := by field_simp
    have h4 : (10 ^ 5 : ℝ) ≤ M := by exact_mod_cast hM5
    rw [h3]
    linarith
  · intro e _
    refine (card_le_card (inter_subset_inter_left sdiff_subset)).trans ?_
    exact (card_nbEdges_inter_le e).trans (Nat.mul_le_mul_left 2 hX)
  · rw [Fintype.card_fin]
    have h1 : 2 ^ 20 * (2 * (2 * D) + #A) ≤ N := by omega
    exact_mod_cast h1
  · omega

end

/-- The numerical conditions for the colouring lemma hold for all large `k`. -/
lemma eventually_numbers {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k : ℕ in atTop, 1 ≤ log k ∧ 1 ≤ k ∧ 10 ^ 5 * log k ≤ η * k ∧
      log k ≤ η ^ 2 / 10 ^ 13 * k := by
  have hlog : Tendsto (fun k : ℕ => log k) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsmall : ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, log k ≤ ε * k := by
    intro ε hε
    have := (isLittleO_log_id_atTop.comp_tendsto tendsto_natCast_atTop_atTop).def hε
    filter_upwards [this, hlog.eventually_ge_atTop 0] with k h1 h2
    simpa [abs_of_nonneg h2] using h1
  filter_upwards [hlog.eventually_ge_atTop 1, eventually_ge_atTop 1,
    hsmall (η / 10 ^ 5) (by positivity), hsmall (η ^ 2 / 10 ^ 13) (by positivity)]
    with k h1 h2 h3 h4
  refine ⟨h1, h2, ?_, h4⟩
  have : η / 10 ^ 5 * k * 10 ^ 5 = η * k := by ring
  nlinarith

universe u

/-- **The colouring lemma.** -/
theorem exists_coloring {η : ℝ} (hη : 0 < η) (hη' : η < 1 / 2) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ k : ℕ in atTop, ∀ (V : Type u) [Finite V] (B : SimpleGraph V),
      (∀ x, ((B.neighborSet x).ncard : ℝ) ≤ a * k ^ 3 / log k) →
      ∃ c : Sym2 V → ℕ, IsProper B c ∧ ∀ X : Set V, X.ncard ≤ k → (B.induce X).Connected →
        η * k ^ 2 ≤ {e ∈ B.edgeSet | ∀ v ∈ e, v ∈ X}.ncard →
        ¬ Set.InjOn c {e ∈ B.edgeSet | ∀ v ∈ e, v ∈ X} := by
  refine ⟨η ^ 2 / 10 ^ 13, by positivity, ?_⟩
  filter_upwards [eventually_numbers hη] with k ⟨hl1, hk1, hkη, hka⟩ V _ B hB
  classical
  have := Fintype.ofFinite V
  set a := η ^ 2 / 10 ^ 13 with ha
  have ha0 : 0 < a := by positivity
  have ha1 : a ≤ 1 / 10 ^ 13 := by rw [ha]; gcongr; nlinarith
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hk5 : (10 ^ 13 : ℝ) ≤ k := by nlinarith
  have hl0 : 0 < log k := by linarith
  set R := a * k ^ 3 / log k with hR
  have hkR : (k : ℝ) ^ 2 ≤ R := by
    rw [hR, le_div_iff₀ hl0]
    nlinarith [sq_nonneg (k : ℝ)]
  obtain ⟨D, hD⟩ : ∃ D, D = ⌈R⌉₊ := ⟨_, rfl⟩
  have hRD : R ≤ D := hD ▸ Nat.le_ceil R
  have hDR : (D : ℝ) ≤ 2 * R := by
    have h1 : (D : ℝ) < R + 1 := hD ▸ Nat.ceil_lt_add_one (by positivity)
    nlinarith
  have hkD : k ^ 2 ≤ D := by exact_mod_cast hkR.trans hRD
  have hDk : (D : ℝ) + 1 ≤ k ^ 3 := by
    have h1 : R ≤ a * k ^ 3 := div_le_self (by positivity) hl1
    have h2 : a * k ^ 3 ≤ 1 / 10 ^ 13 * k ^ 3 := by gcongr
    have h3 : (1 : ℝ) ≤ k ^ 3 := one_le_pow₀ hkr
    have h4 : (k : ℝ) ≤ k ^ 3 := by nlinarith [sq_nonneg (k : ℝ)]
    linarith
  have hD0 : 0 < D := lt_of_lt_of_le (by positivity) hkD
  have hdeg : ∀ x, B.degree x ≤ D := by
    intro x
    have := (hB x).trans hRD
    rw [← B.coe_neighborFinset, Set.ncard_coe_finset, card_neighborFinset_eq_degree] at this
    exact_mod_cast this
  have : NeZero (2 ^ 23 * D) := ⟨by positivity⟩
  set l := (k : ℝ) * log k with hl
  have hkl : (k : ℝ) ≤ l := by nlinarith
  let F : Finset (Finset V) := {X | #X ≤ k ∧ (B.induce (X : Set V)).Connected ∧
    η * k ^ 2 ≤ #(edgesIn B X)}
  have hexp : exp (8 * l) = (k : ℝ) ^ (8 * k) := by
    rw [← exp_log (show (0 : ℝ) < k ^ (8 * k) by positivity), log_pow, hl]
    congr 1; push_cast; ring
  have key := exists_repair (N := 2 ^ 23 * D) (D := D) (k := k) hdeg F
    (fun X hX => ⟨(mem_filter.1 hX).2.1, (mem_filter.1 hX).2.2.1⟩) (p := exp (-(10 * l)))
    (exp_pos _).le ?_ ?_ ?_
  · obtain ⟨ω, hω⟩ := key
    refine ⟨fun e => Encodable.encode (α := Fin (2 ^ 23 * D) ⊕ Fin (Fintype.card (Sym2 V)))
      ((repair B ω e).map id (Fintype.equivFin (Sym2 V))), ?_, ?_⟩
    · intro u v w huv huw hvw h
      exact isProper_repair ω u v w huv huw hvw
        (Sum.map_injective.2 ⟨injective_id, (Fintype.equivFin _).injective⟩
          (Encodable.encode_injective h))
    · intro X hXk hXc hXe hinj
      lift X to Finset V using X.toFinite
      have hset : {e ∈ B.edgeSet | ∀ v ∈ e, v ∈ (X : Set V)} = (edgesIn B X : Set (Sym2 V)) := by
        ext e; simp [edgesIn]
      rw [hset] at hXe hinj
      rw [Set.ncard_coe_finset] at hXe hXk
      refine hω X (mem_filter.2 ⟨mem_univ _, hXk, hXc, hXe⟩) ?_
      refine staysRainbow_of_injOn fun e he f hf hef => hinj he hf ?_
      simp only [hef]
  · have h1 : ((k : ℝ) * (D + 1) * (k * D + 1) ^ k) ≤ exp (8 * l) := by
      rw [hexp]
      have h2 : (k : ℝ) * D + 1 ≤ k ^ 4 := by nlinarith
      calc (k : ℝ) * (D + 1) * (k * D + 1) ^ k ≤ k * k ^ 3 * (k ^ 4) ^ k := by gcongr
        _ = k ^ (4 + 4 * k) := by rw [← pow_mul]; ring
        _ ≤ k ^ (8 * k) := pow_le_pow_right₀ hkr (by omega)
    calc _ ≤ exp (-(10 * l)) * exp (8 * l) := by gcongr
      _ = exp (-(2 * l)) := by rw [← exp_add]; congr 1; ring
      _ ≤ 1 / 4 := by
        rw [exp_neg, one_div]
        apply inv_anti₀ (by norm_num)
        linarith [add_one_le_exp (2 * l)]
  · rw [exp_neg, one_div]
    apply inv_anti₀ (by norm_num)
    linarith [add_one_le_exp (10 * l)]
  · intro X hX
    obtain ⟨-, hXk, -, hXe⟩ := mem_filter.1 hX
    refine card_staysRainbow_graph hdeg hXk hkD rfl (l := l) (by linarith) ?_ hkl ?_ ?_
    · have : (k : ℝ) ^ 2 = exp (2 * log k) := by
        rw [two_mul, exp_add, exp_log (by linarith)]; ring
      rw [this]
      apply exp_le_exp.2
      rw [hl]; gcongr; linarith
    · refine le_trans ?_ hXe
      rw [hl]; nlinarith
    · have h1 : (η * k ^ 2) ^ 2 ≤ (#(edgesIn B X) : ℝ) ^ 2 := by gcongr
      rw [le_div_iff₀ (by positivity)]
      refine le_trans ?_ h1
      push_cast
      have h2 : l * (D : ℝ) ≤ 2 * a * k ^ 4 := by
        calc l * (D : ℝ) ≤ l * (2 * R) := by gcongr
          _ = 2 * a * k ^ 4 := by rw [hl, hR]; field_simp
      have h3 : 2 * a * (k : ℝ) ^ 4 = 2 / 10 ^ 13 * (η * k ^ 2) ^ 2 := by rw [ha]; ring
      have h4 : 0 ≤ (η * (k : ℝ) ^ 2) ^ 2 := by positivity
      linarith

end LaneMorrisonIsolated
