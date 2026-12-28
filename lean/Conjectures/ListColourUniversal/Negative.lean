import Conjectures.ListColourUniversal.Groupings
import Conjectures.ListColourUniversal.Rounds
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# No universal graph for lists of size at least three

Section 3 of the written proof. There the bijections `y t` are random, and the expected number of
copies of the first `t` rounds in a fixed countable graph `U` is at most `2 ^ (-t)` for every
starting position. Here all starting positions are weighted at once, with positive weights of finite
sum, and `y t` is chosen one after the other such that the weighted number of copies is at least
halved in every round. This replaces the measure theory.
-/

namespace ListColourUniversal

open Finset
open scoped ENNReal SimpleGraph

universe u

variable {V : Type u} {r e : ℕ}

/-- The weights after the next round. A weight is attached to every pair `(u, v)` of positions of
two consecutive rounds; the next round has position `x` and is attached by the bijection `y`. -/
noncomputable def step (U : SimpleGraph V) (y : Equiv.Perm (Fin r × Fin (e + 3)))
    (μ : (Fin r × Fin (e + 3) → V) × (Fin r × Fin (e + 3) → V) → ℝ≥0∞) :
    (Fin r × Fin (e + 3) → V) × (Fin r × Fin (e + 3) → V) → ℝ≥0∞ := by
  classical
  exact fun P => ∑' u, if (P.2, port u P.1 ∘ y) ∈
    groupings U (univ.image (port u P.1)) r (e + 3) then μ (u, P.1) else 0

/-- The number of extensions, summed over all `y`. -/
lemma sum_extensions_le {U : SimpleGraph V} {B : ℕ} [DecidableEq V]
    (hB : ∀ A : Finset V, #A = r * (e + 3) → (groupings U A r (e + 3)).Finite ∧
      (groupings U A r (e + 3)).ncard ≤ B) (α : Fin r × Fin (e + 3) → V) :
    ∑ y : Equiv.Perm (Fin r × Fin (e + 3)), ∑' x : Fin r × Fin (e + 3) → V,
      Set.indicator {x | (x, α ∘ y) ∈ groupings U (univ.image α) r (e + 3)} (fun _ => (1 : ℝ≥0∞)) x
        ≤ B := by
  classical
  by_cases hα : Function.Injective α
  · obtain ⟨hfin, hcard⟩ := hB (univ.image α) (by
      rw [card_image_of_injective _ hα]; simp)
    set P : Set (Equiv.Perm (Fin r × Fin (e + 3)) × (Fin r × Fin (e + 3) → V)) :=
      {q | (q.2, α ∘ q.1) ∈ groupings U (univ.image α) r (e + 3)}
    have h1 : ∀ y : Equiv.Perm (Fin r × Fin (e + 3)), ∀ x : Fin r × Fin (e + 3) → V,
        Set.indicator {x | (x, α ∘ y) ∈ groupings U (univ.image α) r (e + 3)}
          (fun _ => (1 : ℝ≥0∞)) x = Set.indicator P (fun _ => (1 : ℝ≥0∞)) (y, x) := fun y x => by
      simp only [Set.indicator, P, Set.mem_ofPred_eq]
    simp_rw [h1]
    rw [← tsum_fintype (L := .unconditional _), ← ENNReal.tsum_prod, ← tsum_subtype P]
    rw [ENNReal.tsum_set_one]
    have hPle : P.encard ≤ (groupings U (univ.image α) r (e + 3)).encard := by
      refine Set.encard_le_encard_of_injOn (f := fun q => (q.2, α ∘ q.1)) (fun q hq => hq) ?_
      rintro ⟨y, x⟩ - ⟨y', x'⟩ - h
      simp only [Prod.mk.injEq] at h
      refine Prod.ext (Equiv.ext fun p => hα (congrFun h.2 p)) h.1
    rw [← hfin.cast_ncard_eq] at hPle
    have : P.encard ≤ (B : ℕ∞) := hPle.trans (by exact_mod_cast hcard)
    exact_mod_cast (ENat.toENNReal_le.2 this)
  · refine le_of_eq_of_le (sum_eq_zero fun y _ => ENNReal.tsum_eq_zero.2 fun x => ?_) zero_le
    refine Set.indicator_of_notMem (fun h => hα ?_) _
    have h2 : Function.Injective (α ∘ y) := Set.injOn_univ.1 h.2.2.1.injOn
    intro p q hpq
    have := @h2 (y.symm p) (y.symm q) (by simpa using hpq)
    exact y.symm.injective this

/-- Some choice of the bijection halves the total weight. -/
lemma exists_half {U : SimpleGraph V} {B : ℕ}
    (hB : ∀ A : Finset V, #A = r * (e + 3) → (groupings U A r (e + 3)).Finite ∧
      (groupings U A r (e + 3)).ncard ≤ B) (hBm : 2 * B ≤ (r * (e + 3)).factorial)
    (μ : (Fin r × Fin (e + 3) → V) × (Fin r × Fin (e + 3) → V) → ℝ≥0∞) :
    ∃ y, ∑' P, step U y μ P ≤ (∑' P, μ P) * 2⁻¹ := by
  classical
  by_contra! hcon
  set tot := ∑' P, μ P
  have hlt := ENNReal.sum_lt_sum_of_nonempty
    (s := (univ : Finset (Equiv.Perm (Fin r × Fin (e + 3))))) univ_nonempty fun y _ => hcon y
  have hcard : #(univ : Finset (Equiv.Perm (Fin r × Fin (e + 3)))) = (r * (e + 3)).factorial := by
    rw [card_univ, Fintype.card_perm]; simp
  rw [sum_const, hcard, nsmul_eq_mul] at hlt
  have hstep : ∀ y, ∑' P, step U y μ P = ∑' Q : (Fin r × Fin (e + 3) → V) ×
      (Fin r × Fin (e + 3) → V), μ Q * ∑' x, Set.indicator {x | (x, port Q.1 Q.2 ∘ y) ∈
        groupings U (univ.image (port Q.1 Q.2)) r (e + 3)} (fun _ => (1 : ℝ≥0∞)) x := by
    intro y
    rw [ENNReal.tsum_prod', ENNReal.tsum_prod', ENNReal.tsum_comm (α := Fin r × Fin (e + 3) → V)
      (f := fun u v => μ (u, v) * _)]
    refine tsum_congr fun v => ?_
    simp only [step]
    rw [ENNReal.tsum_comm]
    refine tsum_congr fun u => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun x => ?_
    simp only [Set.indicator, Set.mem_ofPred_eq, mul_ite, mul_one, mul_zero]
  have hle : ∑ y, ∑' P, step U y μ P ≤ tot * B := by
    simp_rw [hstep]
    rw [← tsum_fintype (L := .unconditional _), ENNReal.tsum_comm]
    simp_rw [ENNReal.tsum_mul_left]
    rw [← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun Q => mul_le_mul_right ?_ _
    rw [tsum_fintype]
    exact sum_extensions_le hB _
  have h2 : tot * B ≤ ((r * (e + 3)).factorial : ℝ≥0∞) * (tot * 2⁻¹) := by
    have h3 : (B : ℝ≥0∞) ≤ (r * (e + 3)).factorial * 2⁻¹ := by
      rw [← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (by simp) (by simp)]
      exact_mod_cast (by omega : B * 2 ≤ (r * (e + 3)).factorial)
    calc _ ≤ tot * ((r * (e + 3)).factorial * 2⁻¹) := mul_le_mul_right h3 _
      _ = _ := by ring
  exact absurd (hlt.trans_le (hle.trans h2)) (lt_irrefl _)

/-- The weight of the copy of `G_y` that is given by an embedding `φ` never decreases. -/
lemma weight_le {U : SimpleGraph V} {y : ℕ → Equiv.Perm (Fin r × Fin (e + 3))}
    {μ : ℕ → (Fin r × Fin (e + 3) → V) × (Fin r × Fin (e + 3) → V) → ℝ≥0∞}
    (hμ : ∀ n, μ (n + 1) = step U (y n) (μ n)) (φ : ℕ × Fin r × Fin (e + 3) → V)
    (hφ : Function.Injective φ) (hadj : ∀ v w, (roundGraph y).Adj v w → U.Adj (φ v) (φ w))
    (n : ℕ) : μ 0 (fun q => φ (0, q), fun q => φ (1, q)) ≤
      μ n (fun q => φ (n, q), fun q => φ (n + 1, q)) := by
  classical
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    refine ih.trans ?_
    rw [hμ, step]
    refine le_trans ?_ (ENNReal.le_tsum fun q => φ (n, q))
    have hport : ∀ p, port (fun q => φ (n, q)) (fun q => φ (n + 1, q)) p =
        φ (port (fun q => (n, q)) (fun q => (n + 1, q)) p) := fun p => by
      simp only [port]; split_ifs <;> rfl
    have hinj : Function.Injective (port (fun q => φ (n, q)) fun q => φ (n + 1, q)) := by
      intro p q hpq
      rw [hport, hport] at hpq
      exact port_injective n (hφ hpq)
    refine (ite_eq_left ?_).ge
    refine ⟨fun p q h => ?_, fun p h => ?_, ⟨fun p _ => ?_, fun p _ q _ h => ?_, fun a ha => ?_⟩,
      fun p => ?_, fun b i j hij => ?_⟩
    · exact (Prod.mk.injEq _ _ _ _ ▸ hφ h).2
    · obtain ⟨q, -, hq⟩ := mem_image.1 h
      rw [hport] at hq
      have := congrArg Prod.fst (hφ hq)
      simp only [port] at this
      split_ifs at this <;> (simp at this; try omega)
    · exact mem_coe.2 (mem_image_of_mem _ (mem_univ _))
    · exact (y n).injective (hinj h)
    · obtain ⟨q, -, rfl⟩ := mem_image.1 (mem_coe.1 ha)
      exact ⟨(y n).symm q, Set.mem_univ _, by simp⟩
    · change U.Adj (φ (n + 1 + 1, p)) (port (fun q => φ (n, q)) (fun q => φ (n + 1, q)) (y n p))
      rw [hport]
      refine hadj _ _ ((SimpleGraph.fromRel_adj _ _ _).2 ⟨fun h => ?_, Or.inl (Or.inr
        ⟨n, rfl, rfl⟩)⟩)
      have := congrArg Prod.fst h
      simp only [port] at this
      split_ifs at this <;> (simp at this; try omega)
    · refine hadj _ _ ((SimpleGraph.fromRel_adj _ _ _).2 ⟨fun h => hij ?_, Or.inl (Or.inl
        ⟨rfl, rfl⟩)⟩)
      simpa using h

/-- **Section 3 and the remark on small degrees.** For `d = e + 3` and every countable
`d`-choosable graph `U` some graph `G_y` is not contained in `U`. -/
theorem exists_roundGraph_not_isContained (e : ℕ) : ∃ r, ∀ {V : Type u} [Countable V]
    (U : SimpleGraph V), Choosable U (e + 3) →
      ∃ y : ℕ → Equiv.Perm (Fin r × Fin (e + 3)), ¬ roundGraph y ⊑ U := by
  classical
  obtain ⟨C, hC1, hC⟩ := exists_groupings_const.{u} (d := e + 3) (by omega)
  obtain ⟨r, hr, hrm⟩ := exists_round_size (d := e + 3) (by omega) hC1
  refine ⟨r, fun {V} _ U hU => ?_⟩
  choose Y hY using exists_half (hC hU r hr) hrm
  obtain ⟨w, hw0, hwsum⟩ := ENNReal.exists_pos_sum_of_countable' one_ne_zero
    ((Fin r × Fin (e + 3) → V) × (Fin r × Fin (e + 3) → V))
  let μ : ℕ → (Fin r × Fin (e + 3) → V) × (Fin r × Fin (e + 3) → V) → ℝ≥0∞ := fun n =>
    Nat.rec w (fun _ ν => step U (Y ν) ν) n
  have htot : ∀ n, ∑' P, μ n P ≤ (∑' P, w P) * 2⁻¹ ^ n := by
    intro n
    induction n with
    | zero => simp [μ]
    | succ n ih =>
      refine (hY (μ n)).trans ?_
      rw [pow_succ, ← mul_assoc]
      exact mul_le_mul_left ih _
  refine ⟨fun n => Y (μ n), fun ⟨φ⟩ => ?_⟩
  have hφ := weight_le (U := U) (μ := μ) (fun n => rfl) φ φ.injective
    fun v w h => φ.toHom.map_adj h
  set c := w (fun q => φ (0, q), fun q => φ (1, q))
  have hle : ∀ n, c ≤ 2⁻¹ ^ n := fun n =>
    calc c ≤ _ := hφ n
      _ ≤ ∑' P, μ n P := ENNReal.le_tsum _
      _ ≤ _ := htot n
      _ ≤ 1 * 2⁻¹ ^ n := mul_le_mul_left hwsum.le _
      _ = _ := one_mul _
  have hlim := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
    (ENNReal.inv_lt_one.2 (by norm_num : (1 : ℝ≥0∞) < 2))
  exact absurd (ge_of_tendsto' hlim hle) (not_le.2 (hw0 _))

end ListColourUniversal
