import Conjectures.SudakovDegenerateRamsey.Avg

/-!
# A random greedy process with neutralized vertices

The process assigns values to the elements of `ι` one at a time. The next element may depend on the
values chosen so far. An element `x` normally gets a uniform value from a choice set inside its
target set `T x`; a neutralized element gets a uniform value from the whole of `T x`. This is the
device of Lee for the random embedding of degenerate graphs.
-/

namespace SudakovDegenerateRamsey

open Finset

open scoped Classical

noncomputable section

set_option linter.unusedSectionVars false

variable {V ι : Type*} [Fintype ι]

/-- The rules of the process. -/
structure Rules (V ι : Type*) where
  /-- the target set of an element -/
  T : ι → Finset V
  /-- the next element, for given remaining elements and values -/
  next : Finset ι → (ι → V) → ι
  /-- the choice set, for given remaining elements and values -/
  Ch : Finset ι → (ι → V) → ι → Finset V
  /-- bound for the size of the target set relative to the choice set -/
  ρ : ι → (ι → V) → ℝ

namespace Rules

variable (P : Rules V ι)

/-- The conditions for the comparison with neutralized elements. -/
structure Valid : Prop where
  T_ne : ∀ x, (P.T x).Nonempty
  next_mem : ∀ R φ, R.Nonempty → P.next R φ ∈ R
  Ch_ne : ∀ R φ x, (P.Ch R φ x).Nonempty
  Ch_sub : ∀ R φ x, P.Ch R φ x ⊆ P.T x
  card_le : ∀ R φ x, (#(P.T x) : ℝ) ≤ P.ρ x φ * #(P.Ch R φ x)
  ρ_nonneg : ∀ x φ, 0 ≤ P.ρ x φ
  ρ_dep : ∀ R φ ψ, R.Nonempty → (∀ i, i ∉ R → ψ i = φ i) →
    P.ρ (P.next R φ) ψ = P.ρ (P.next R φ) φ

/-- The set from which the next value is chosen. -/
def src (I : Finset ι) (R : Finset ι) (φ : ι → V) : Finset V :=
  if P.next R φ ∈ I then P.T (P.next R φ) else P.Ch R φ (P.next R φ)

/-- The mean of `F` at the end of the process with neutralized set `I`, from a state with `k`
remaining elements. -/
def run (I : Finset ι) : ℕ → Finset ι → (ι → V) → ((ι → V) → ℝ) → ℝ
  | 0, _, φ, F => F φ
  | k + 1, R, φ, F => (∑ v ∈ P.src I R φ,
      run I k (R.erase (P.next R φ)) (Function.update φ (P.next R φ) v) F) / #(P.src I R φ)

/-- The possible results of the process. -/
def Reach (I : Finset ι) : ℕ → Finset ι → (ι → V) → (ι → V) → Prop
  | 0, _, φ, ψ => ψ = φ
  | k + 1, R, φ, ψ => ∃ v ∈ P.src I R φ,
      Reach I k (R.erase (P.next R φ)) (Function.update φ (P.next R φ) v) ψ

variable {P}

lemma run_mono {I : Finset ι} {k : ℕ} {R : Finset ι} {φ : ι → V} {F G : (ι → V) → ℝ}
    (h : ∀ ψ, P.Reach I k R φ ψ → F ψ ≤ G ψ) : P.run I k R φ F ≤ P.run I k R φ G := by
  induction k generalizing R φ with
  | zero => exact h φ rfl
  | succ k ih =>
    exact div_le_div_of_nonneg_right
      (sum_le_sum fun v hv => ih fun ψ hψ => h ψ ⟨v, hv, hψ⟩) (by positivity)

lemma run_congr {I : Finset ι} {k : ℕ} {R : Finset ι} {φ : ι → V} {F G : (ι → V) → ℝ}
    (h : ∀ ψ, P.Reach I k R φ ψ → F ψ = G ψ) : P.run I k R φ F = P.run I k R φ G :=
  le_antisymm (run_mono fun ψ hψ => (h ψ hψ).le) (run_mono fun ψ hψ => (h ψ hψ).ge)

lemma run_mul_left (I : Finset ι) (k : ℕ) (R : Finset ι) (φ : ι → V) (c : ℝ)
    (F : (ι → V) → ℝ) : P.run I k R φ (fun ψ => c * F ψ) = c * P.run I k R φ F := by
  induction k generalizing R φ with
  | zero => rfl
  | succ k ih => simp only [run, ih, ← mul_sum, mul_div_assoc]

lemma run_add (I : Finset ι) (k : ℕ) (R : Finset ι) (φ : ι → V) (F G : (ι → V) → ℝ) :
    P.run I k R φ (fun ψ => F ψ + G ψ) = P.run I k R φ F + P.run I k R φ G := by
  induction k generalizing R φ with
  | zero => rfl
  | succ k ih => simp only [run, ih, sum_add_distrib, add_div]

lemma run_sum {α : Type*} (I : Finset ι) (k : ℕ) (R : Finset ι) (φ : ι → V) (s : Finset α)
    (F : α → (ι → V) → ℝ) :
    P.run I k R φ (fun ψ => ∑ a ∈ s, F a ψ) = ∑ a ∈ s, P.run I k R φ (F a) := by
  induction k generalizing R φ with
  | zero => rfl
  | succ k ih =>
    simp only [run, ih, ← sum_div]
    rw [sum_comm]

lemma run_nonneg {I : Finset ι} {k : ℕ} {R : Finset ι} {φ : ι → V} {F : (ι → V) → ℝ}
    (h : ∀ ψ, P.Reach I k R φ ψ → 0 ≤ F ψ) : 0 ≤ P.run I k R φ F := by
  have := run_mono (F := fun ψ => 0 * F ψ) (G := F) fun ψ hψ => by simpa using h ψ hψ
  rwa [run_mul_left, zero_mul] at this

lemma Valid.src_ne (hP : P.Valid) (I R : Finset ι) (φ : ι → V) : (P.src I R φ).Nonempty := by
  unfold src; split_ifs
  · exact hP.T_ne _
  · exact hP.Ch_ne _ _ _

lemma Valid.run_const (hP : P.Valid) (I : Finset ι) (k : ℕ) (R : Finset ι) (φ : ι → V) (c : ℝ) :
    P.run I k R φ (fun _ => c) = c := by
  induction k generalizing R φ with
  | zero => rfl
  | succ k ih =>
    have : (0 : ℝ) < #(P.src I R φ) := by exact_mod_cast card_pos.mpr (hP.src_ne I R φ)
    simp only [run, ih, sum_const, nsmul_eq_mul]
    field_simp

/-- The process does not change the values outside the remaining elements. -/
lemma Valid.reach_eq (hP : P.Valid) {I : Finset ι} {k : ℕ} {R : Finset ι} (hk : #R = k)
    {φ ψ : ι → V} (h : P.Reach I k R φ ψ) {i : ι} (hi : i ∉ R) : ψ i = φ i := by
  induction k generalizing R φ with
  | zero => rw [show ψ = φ from h]
  | succ k ih =>
    obtain ⟨v, _, hv⟩ := h
    have hx := hP.next_mem R φ (card_pos.mp (by omega))
    rw [ih (by rw [card_erase_of_mem hx]; omega) hv fun h' => hi (mem_of_mem_erase h'),
      Function.update_of_ne (ne_of_mem_of_not_mem hx hi).symm]

/-- **Comparison.** Neutralizing the elements of `J` costs the product of their ratios. -/
lemma Valid.run_le (hP : P.Valid) {I J : Finset ι} (hIJ : Disjoint I J) {k : ℕ} {R : Finset ι}
    (hk : #R = k) (φ : ι → V) {F : (ι → V) → ℝ} (hF : ∀ ψ, 0 ≤ F ψ) :
    P.run I k R φ F ≤ P.run (I ∪ J) k R φ (fun ψ => F ψ * ∏ x ∈ J ∩ R, P.ρ x ψ) := by
  induction k generalizing R φ with
  | zero => rw [card_eq_zero] at hk; simp [run, hk]
  | succ k ih =>
    have hR : R.Nonempty := card_pos.mp (by omega)
    have hx := hP.next_mem R φ hR
    have hdep := fun ψ => hP.ρ_dep R φ ψ hR
    have hk' : #(R.erase (P.next R φ)) = k := by rw [card_erase_of_mem hx]; omega
    simp only [run, src]
    set x := P.next R φ
    have hprod : ∀ ψ, 0 ≤ F ψ * ∏ y ∈ J ∩ R.erase x, P.ρ y ψ := fun ψ =>
      mul_nonneg (hF ψ) (prod_nonneg fun y _ => hP.ρ_nonneg y ψ)
    by_cases hxJ : x ∈ J
    · have hxI : x ∉ I := disjoint_right.mp hIJ hxJ
      rw [ite_eq_right hxI, ite_eq_left (mem_union_right I hxJ)]
      have hCpos : (0 : ℝ) < #(P.Ch R φ x) := by exact_mod_cast card_pos.mpr (hP.Ch_ne R φ x)
      have hTpos : (0 : ℝ) < #(P.T x) := by exact_mod_cast card_pos.mpr (hP.T_ne x)
      have hJR : J ∩ R = insert x (J ∩ R.erase x) := by
        ext y; simp only [mem_inter, mem_insert, mem_erase]
        by_cases h : y = x
        · subst h; simp [hxJ, hx]
        · simp [h]
      have hnot : x ∉ J ∩ R.erase x := by simp
      have hstep : ∀ v, P.run (I ∪ J) k (R.erase x) (Function.update φ x v)
          (fun ψ => F ψ * ∏ y ∈ J ∩ R, P.ρ y ψ) = P.ρ x φ *
            P.run (I ∪ J) k (R.erase x) (Function.update φ x v)
              (fun ψ => F ψ * ∏ y ∈ J ∩ R.erase x, P.ρ y ψ) := by
        intro v
        rw [← run_mul_left]
        refine run_congr fun ψ hψ => ?_
        have h1 : P.ρ x ψ = P.ρ x φ := by
          refine hdep ψ fun i hi => ?_
          rw [hP.reach_eq hk' hψ fun h' => hi (mem_of_mem_erase h'),
            Function.update_of_ne (ne_of_mem_of_not_mem hx hi).symm]
        rw [hJR, prod_insert hnot, h1]; ring
      simp only [hstep, ← mul_sum]
      set A := ∑ v ∈ P.T x, P.run (I ∪ J) k (R.erase x) (Function.update φ x v)
        (fun ψ => F ψ * ∏ y ∈ J ∩ R.erase x, P.ρ y ψ)
      have hnn : ∀ v, 0 ≤ P.run (I ∪ J) k (R.erase x) (Function.update φ x v)
          (fun ψ => F ψ * ∏ y ∈ J ∩ R.erase x, P.ρ y ψ) := fun v => run_nonneg fun ψ _ => hprod ψ
      have h1 : ∑ v ∈ P.Ch R φ x, P.run I k (R.erase x) (Function.update φ x v) F ≤ A :=
        (sum_le_sum fun v _ => ih hk' _).trans
          (sum_le_sum_of_subset_of_nonneg (hP.Ch_sub R φ x) fun v _ _ => hnn v)
      have h0 : 0 ≤ A := sum_nonneg fun v _ => hnn v
      rw [div_le_div_iff₀ hCpos hTpos]
      calc _ ≤ A * (P.ρ x φ * #(P.Ch R φ x)) :=
            mul_le_mul h1 (hP.card_le R φ x) hTpos.le h0
        _ = _ := by ring
    · have hJR : J ∩ R = J ∩ R.erase x := by
        ext y; simp only [mem_inter, mem_erase]
        by_cases h : y = x
        · subst h; simp [hxJ]
        · simp [h]
      have hsrc : x ∈ I ∪ J ↔ x ∈ I := by simp [hxJ]
      simp only [hsrc, hJR]
      exact div_le_div_of_nonneg_right (sum_le_sum fun v _ => ih hk' _) (by positivity)

/-- Neutralized elements get independent uniform values. -/
lemma Valid.run_eq_score (hP : P.Valid) {I J : Finset ι} (hJI : J ⊆ I) {k : ℕ} {R : Finset ι}
    (hk : #R = k) (φ : ι → V) {f : (ι → V) → ℝ}
    (hf : ∀ y z, (∀ i ∈ J, y i = z i) → f y = f z) :
    P.run I k R φ f = score P.T f Rᶜ φ := by
  induction k generalizing R φ with
  | zero =>
    rw [card_eq_zero] at hk
    rw [hk, compl_empty, score_univ hP.T_ne]; rfl
  | succ k ih =>
    have hR : R.Nonempty := card_pos.mp (by omega)
    have hx := hP.next_mem R φ hR
    have hk' : #(R.erase (P.next R φ)) = k := by rw [card_erase_of_mem hx]; omega
    have hsrc := hP.src_ne I R φ
    simp only [run, ih hk']
    have hs : (0 : ℝ) < #(P.src I R φ) := by exact_mod_cast card_pos.mpr hsrc
    have hc : (R.erase (P.next R φ))ᶜ = insert (P.next R φ) Rᶜ := compl_erase
    have hnot : P.next R φ ∉ Rᶜ := by simpa using hx
    rw [hc, div_eq_iff hs.ne', mul_comm]
    by_cases hxI : P.next R φ ∈ I
    · have : P.src I R φ = P.T (P.next R φ) := ite_eq_left hxI
      rw [this]; exact sum_score P.T f hnot φ
    · rw [← nsmul_eq_mul, ← sum_const]
      refine sum_congr rfl fun a _ => pavg_congr fun y _ => ?_
      rw [piecewise_insert_update _ hnot]
      refine hf _ _ fun i hi => ?_
      have hne : i ≠ P.next R φ := ne_of_mem_of_not_mem (hJI hi) hxI
      by_cases his : i ∈ Rᶜ <;> simp [hne, his]

/-- The mean of `F` at the end of the whole process. -/
def mean (P : Rules V ι) (I : Finset ι) (φ : ι → V) (F : (ι → V) → ℝ) : ℝ :=
  P.run I (Fintype.card ι) univ φ F

lemma Valid.mean_le (hP : P.Valid) {I J : Finset ι} (hIJ : Disjoint I J) (φ : ι → V)
    {F : (ι → V) → ℝ} (hF : ∀ ψ, 0 ≤ F ψ) :
    P.mean I φ F ≤ P.mean (I ∪ J) φ (fun ψ => F ψ * ∏ x ∈ J, P.ρ x ψ) := by
  have := hP.run_le hIJ (R := univ) card_univ φ hF
  rwa [inter_univ] at this

lemma Valid.mean_eq_pavg (hP : P.Valid) {I J : Finset ι} (hJI : J ⊆ I) (φ : ι → V)
    {f : (ι → V) → ℝ} (hf : ∀ y z, (∀ i ∈ J, y i = z i) → f y = f z) :
    P.mean I φ f = pavg P.T f := by
  rw [mean, hP.run_eq_score hJI card_univ φ hf, compl_univ, score_empty]

end Rules

end

end SudakovDegenerateRamsey
