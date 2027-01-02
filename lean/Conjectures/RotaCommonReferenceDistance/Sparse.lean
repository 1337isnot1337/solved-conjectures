import Conjectures.RotaCommonReferenceDistance.Exchange
import Conjectures.RotaCommonReferenceDistance.Shifts
import Mathlib.Tactic.FieldSimp

/-!
# Sparse fundamental-circuit dependencies

The rows are placed by a cyclic Latin square with shifts from `exists_shifts`.  No column has a
directed cycle of dependencies, so every column spans its labels.
-/

open Set

namespace RotaCommonReferenceDistance

variable {α : Type*}

/-- The cell `(i, x)` is special: its label `x ∈ B` is replaced by another element in row `i`. -/
def Special {ι : Type*} (B : Set α) (r : ι → α → α) (c : ι × α) : Prop :=
  c.2 ∈ B ∧ r c.1 c.2 ≠ c.2

/-- The dependency digraph on special cells.  There is an arc from `(i, x)` to `(j, y)`, for
`i ≠ j` and `x ≠ y`, if `y` belongs to the fundamental circuit of the element in `(i, x)`. -/
def Arc {ι : Type*} (M : Matroid α) (B : Set α) (r : ι → α → α) (c c' : ι × α) : Prop :=
  Special B r c ∧ Special B r c' ∧ c.1 ≠ c'.1 ∧ c.2 ≠ c'.2 ∧
    c'.2 ∈ M.fundCircuit (r c.1 c.2) B

section Core

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n]

lemma weight_le {N n m D c δ : ℝ} (hN : 0 < N) (hm : 0 ≤ m) (hD : 0 ≤ D)
    (hn : n ≤ c * N) (h4 : 4 * D < N) (h : 16 * c * (m * D) ≤ δ * (N - 4 * D)) :
    D * (4 / N) < 1 ∧ n * (m * (4 / N * (D * (4 / N) / (1 - D * (4 / N))))) ≤ δ := by
  have h1 : D * (4 / N) < 1 := by rw [← mul_div_assoc, div_lt_one hN]; linarith
  refine ⟨h1, ?_⟩
  have h2 : 0 < N - 4 * D := by linarith
  have h3 : n * (m * (4 / N * (D * (4 / N) / (1 - D * (4 / N))))) =
      n * (16 * (m * D)) / (N * (N - 4 * D)) := by
    have : 1 - D * (4 / N) = (N - 4 * D) / N := by field_simp
    rw [this]
    field_simp
    ring
  rw [h3, div_le_iff₀ (by positivity)]
  calc n * (16 * (m * D)) ≤ c * N * (16 * (m * D)) := by gcongr
    _ = N * (16 * c * (m * D)) := by ring
    _ ≤ N * (δ * (N - 4 * D)) := by gcongr
    _ = _ := by ring

/-- Shifts for which every column spans its labels.  `hcover` says that the labels on which an
entry depends all occur in its column. -/
theorem exists_shifts_closure {M : Matroid α} {e : ZMod n → α} (he : Function.Injective e)
    (hB : M.IsBase (range e)) {r : ι → α → α}
    (hrE : ∀ i x, r i (e x) ∈ M.E)
    (hsp : ∀ i x, r i (e x) ≠ e x →
      r i (e x) ∉ range e ∧ e x ∈ M.fundCircuit (r i (e x)) (range e))
    (K : Finset (ZMod n)) (hK : K.card = Fintype.card ι) (forb : Finset (ι × ZMod n)) {m D U : ℕ}
    (hm : ∀ i, {x | Special (range e) r (i, x)}.ncard ≤ m)
    (hD : ∀ c, {c' | Arc M (range e) r c c'}.ncard ≤ D)
    (hUr : ∀ i, (forb.filter fun p => p.1 = i).card ≤ U)
    (hUc : ∀ d, (forb.filter fun p => p.2 = d).card ≤ U)
    (h4 : D * (4 / (Fintype.card ι : ℝ)) < 1)
    (hQ : U * (4 / (Fintype.card ι : ℝ)) + n * (m * (4 / (Fintype.card ι : ℝ) *
      (D * (4 / (Fintype.card ι : ℝ)) / (1 - D * (4 / (Fintype.card ι : ℝ)))))) ≤ 1 / 16)
    (hcover : ∀ σ : ι → ZMod n, Function.Injective σ → (∀ i, σ i ∈ K) → (∀ i, (i, σ i) ∉ forb) →
      ∀ a j, r j (e (a - σ j)) ≠ e (a - σ j) → ∀ z,
        e z ∈ M.fundCircuit (r j (e (a - σ j))) (range e) → z ≠ a - σ j → ∃ k, a - σ k = z) :
    ∃ σ : ι → ZMod n, Function.Injective σ ∧ (∀ i, σ i ∈ K) ∧ (∀ i, (i, σ i) ∉ forb) ∧
      ∀ a j, e (a - σ j) ∈ M.closure (range fun i => r i (e (a - σ i))) := by
  classical
  let φ : ι × ZMod n → ι × α := fun c => (c.1, e c.2)
  have hφ : Function.Injective φ := fun c c' h =>
    Prod.ext (Prod.ext_iff.1 h).1 (he (Prod.ext_iff.1 h).2)
  have hfin : (range e).Finite := finite_range e
  let sp : Finset (ι × ZMod n) := Finset.univ.filter fun c => Special (range e) r (φ c)
  obtain ⟨σ, h1, h2, h3, h5⟩ := exists_shifts K hK sp (fun c c' => Arc M (range e) r (φ c) (φ c'))
    forb (m := m) (D := D) (fun c c' h => ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, h.2.1⟩, h.2.2.1⟩)
    (by
      intro i
      refine le_trans (ncard_le_ncard_of_injOn (fun c => e c.2) ?_ ?_
        (hfin.subset fun x hx => hx.1)) (hm i)
      · rintro c ⟨hc, rfl⟩
        exact (Finset.mem_filter.1 (Finset.mem_coe.1 hc)).2
      · rintro c ⟨_, hc⟩ c' ⟨_, hc'⟩ h
        exact Prod.ext (hc.trans hc'.symm) (he h))
    (by
      intro c
      refine le_trans (ncard_le_ncard_of_injOn φ (fun c' h => h) hφ.injOn
        (((finite_univ (α := ι)).prod hfin).subset fun x hx => ⟨mem_univ _, hx.2.1.1⟩))
        (hD (φ c)))
    hUr hUc h4 hQ
  refine ⟨σ, h1, h2, h3, fun a j => ?_⟩
  refine label_mem_closure_of_acyclic hB (fun i => e (a - σ i)) (fun i => r i (e (a - σ i)))
    (fun i => hrE _ _) (fun i => or_iff_not_imp_left.2 fun h => hsp _ _ h) ?_ j
  intro S hS hne
  let S' : Finset (ι × ZMod n) := (Finset.univ.filter fun i => i ∈ S).image fun i => (i, a - σ i)
  have hmem : ∀ i ∈ S, (i, a - σ i) ∈ S' := fun i hi =>
    Finset.mem_image.2 ⟨i, by simpa using hi, rfl⟩
  have hspec : ∀ i ∈ S, Special (range e) r (i, e (a - σ i)) := fun i hi =>
    ⟨mem_range_self _, hne i hi⟩
  obtain ⟨c, hc, hc'⟩ := h5 a S' (by
      intro c hc
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hc
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hspec i (by simpa using hi)⟩)
    (by obtain ⟨i, hi⟩ := hS; exact ⟨_, hmem i hi⟩)
    (by
      intro c hc
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hc
      simp)
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hc
  have hi : i ∈ S := by simpa using hi
  refine ⟨i, hi, ?_⟩
  rintro _ hy ⟨z, rfl⟩ hz
  obtain ⟨k, rfl⟩ := hcover σ h1 h2 h3 a i (hne i hi) z hy (fun h => hz (h ▸ rfl))
  refine ⟨k, fun hk => hc' _ (hmem k hk) ⟨hspec i hi, hspec k hk, ?_, hz.symm, hy⟩, rfl⟩
  rintro rfl
  exact hz rfl

omit [Fintype ι] [DecidableEq ι] in
/-- If no cell is special then there are no arcs, so `D` may be replaced by zero. -/
lemma exists_outdegree {M : Matroid α} {B : Set α} (hB : B.Finite) {r : ι → α → α} {m D N k : ℕ}
    (hN : 0 < N)
    (hm : ∀ i, {x | Special B r (i, x)}.ncard ≤ m) (hD : ∀ c, {c' | Arc M B r c c'}.ncard ≤ D)
    (h : (k * m + 4) * D ≤ N) (hk : 0 < k) :
    ∃ D' : ℕ, (∀ c, {c' | Arc M B r c c'}.ncard ≤ D') ∧ 4 * D' < N ∧ (k * m + 4) * D' ≤ N := by
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · refine ⟨0, fun c => ?_, by omega, by omega⟩
    have h1 : {c' | Arc M B r c c'} = ∅ := by
      ext c'
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro hc
      have h2 := hm c'.1
      rw [Nat.le_zero, ncard_eq_zero (hB.subset fun x hx => hx.1)] at h2
      have h3 : c'.2 ∈ {x | Special B r (c'.1, x)} := hc.2.1
      rw [h2] at h3
      exact h3
    rw [h1, ncard_empty]
  · refine ⟨D, hD, ?_, h⟩
    rcases Nat.eq_zero_or_pos D with rfl | hD0
    · omega
    · have : 0 < k * m * D := by positivity
      nlinarith

end Core

/-- **Rota's basis conjecture with sparse dependencies.**  Let `M` have rank `n`, let `B` be a
reference base, and let `r i` be an exchange labelling of the `i`-th input base.  Suppose that
every row has at most `m` special cells and that the dependency digraph has all outdegrees at most
`D`.  If `D = 0` or `(256 m + 4) D ≤ n`, the rows decompose into `n` transversal bases. -/
theorem exists_isTransversalDecomposition_of_sparse (M : Matroid α) (n : ℕ) (hr : M.eRank = n)
    (B : Set α) (hB : M.IsBase B) (Bs : Fin n → Set α) (hBs : ∀ i, M.IsBase (Bs i))
    (r : Fin n → α → α) (hrl : ∀ i, IsExchangeLabelling M B (Bs i) (r i)) (m D : ℕ)
    (hm : ∀ i, {x | Special B r (i, x)}.ncard ≤ m)
    (hD : ∀ c, {c' | Arc M B r c c'}.ncard ≤ D) (h : D = 0 ∨ (256 * m + 4) * D ≤ n) :
    ∃ T : Fin n → Fin n → α, IsTransversalDecomposition M Bs T := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨fun i => i.elim0, fun i => i.elim0, fun a => a.elim0, fun a => a.elim0⟩
  have : NeZero n := ⟨hn.ne'⟩
  have hBn : B.encard = n := hB.encard_eq_eRank.trans hr
  have hBfin : B.Finite := finite_of_encard_eq_coe hBn
  have := hBfin.fintype
  have hBc : Fintype.card B = n := by
    rw [← ENat.card_coe_set_eq, ENat.card_eq_coe_fintype_card] at hBn
    exact_mod_cast hBn
  let E : ZMod n ≃ B := Fintype.equivOfCardEq (by rw [hBc, ZMod.card])
  let e : ZMod n → α := fun x => E x
  have he : range e = B := by
    ext y
    exact ⟨fun ⟨x, hx⟩ => hx ▸ (E x).2, fun hy => ⟨E.symm ⟨y, hy⟩, by simp [e]⟩⟩
  have heinj : Function.Injective e := Subtype.val_injective.comp E.injective
  clear_value e
  subst he
  have heB : ∀ x, e x ∈ range e := mem_range_self
  have h' : (256 * m + 4) * D ≤ n := by
    rcases h with rfl | h
    · simp
    · exact h
  obtain ⟨D', hD', h4, h5⟩ := exists_outdegree hBfin hn hm hD h' (by norm_num)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have h4R : 4 * (D' : ℝ) < n := by exact_mod_cast h4
  have h5R : (256 * (m : ℝ) + 4) * D' ≤ n := by exact_mod_cast h5
  obtain ⟨w1, w2⟩ := weight_le (N := n) (n := n) (m := m) (D := D') (c := 1) (δ := 1 / 16) hnR
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by linarith) h4R (by nlinarith)
  obtain ⟨σ, hσ, -, -, hcl⟩ := exists_shifts_closure heinj hB (r := r)
    (fun i x => (hBs i).subset_ground ((hrl i).bijOn.mapsTo (heB x)))
    (fun i x hx => ⟨(hrl i).notMem (heB x) hx, (hrl i).mem_fundCircuit hB (heB x) hx⟩)
    Finset.univ (by simp [ZMod.card]) ∅ (m := m) (D := D') (U := 0) hm hD' (by simp) (by simp)
    (by simpa using w1) (by simpa using w2)
    (by
      intro σ hσ _ _ a _ _ z _ _
      have hb : Function.Bijective σ := (Fintype.bijective_iff_injective_and_card σ).2
        ⟨hσ, by simp [ZMod.card]⟩
      obtain ⟨k, hk⟩ := hb.2 (a - z)
      exact ⟨k, by rw [hk]; ring⟩)
  have hσb : Function.Bijective σ := (Fintype.bijective_iff_injective_and_card σ).2
    ⟨hσ, by simp [ZMod.card]⟩
  let C : Fin n ≃ ZMod n := Fintype.equivOfCardEq (by simp [ZMod.card])
  have hcol : ∀ a, Function.Injective (fun i => r i (e (a - σ i))) ∧
      M.IsBase (range fun i => r i (e (a - σ i))) := by
    intro a
    refine injective_and_isBase_of_subset_closure hB (by simpa using hr)
      (fun i => (hBs i).subset_ground ((hrl i).bijOn.mapsTo (heB _))) ?_
    rintro _ ⟨x, rfl⟩
    obtain ⟨k, hk⟩ := hσb.2 (a - x)
    have := hcl a k
    rwa [hk, sub_sub_cancel] at this
  refine ⟨fun i a => r i (e (C a - σ i)), fun i => ?_, fun a => (hcol (C a)).1,
    fun a => (hcol (C a)).2⟩
  refine (hrl i).bijOn.comp (f := fun a => e (C a - σ i)) ⟨fun a _ => heB _, ?_, ?_⟩
  · intro a _ b _ hab
    exact C.injective (sub_left_injective (heinj hab))
  · rintro _ ⟨x, rfl⟩
    exact ⟨C.symm (x + σ i), mem_univ _, by simp⟩

end RotaCommonReferenceDistance
