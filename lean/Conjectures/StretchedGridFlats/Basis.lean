import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounded bases over an ordered field

Every subspace of `K ^ N` has a basis with an identity block and with entries bounded by a natural
number that depends only on the dimension of the subspace. This replaces the maximal minors in the
written proof.
-/

namespace StretchedGridFlats

open Finset Module

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- All coordinates of `v` have absolute value at most `R`. -/
def Bdd {ι : Type*} (R : K) (v : ι → K) : Prop := ∀ i, |v i| ≤ R

omit [IsStrictOrderedRing K] in
lemma Bdd.mono {ι : Type*} {R R' : K} {v : ι → K} (h : Bdd R v) (hR : R ≤ R') : Bdd R' v :=
  fun i => (h i).trans hR

lemma Bdd.add {ι : Type*} {R R' : K} {v w : ι → K} (h : Bdd R v) (h' : Bdd R' w) :
    Bdd (R + R') (v + w) :=
  fun i => (abs_add_le _ _).trans (add_le_add (h i) (h' i))

lemma Bdd.smul {ι : Type*} {R c C : K} {v : ι → K} (h : Bdd R v) (hc : |c| ≤ C) :
    Bdd (C * R) (c • v) := fun i => by
  rw [Pi.smul_apply, smul_eq_mul, abs_mul]
  exact mul_le_mul hc (h i) (abs_nonneg _) ((abs_nonneg _).trans hc)

lemma abs_sum_mul_le {ι : Type*} (s : Finset ι) (f g : ι → K) {A B : K} (hA : 0 ≤ A)
    (hf : ∀ i ∈ s, |f i| ≤ A) (hg : ∀ i ∈ s, |g i| ≤ B) :
    |∑ i ∈ s, f i * g i| ≤ s.card * (A * B) := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun i hi => ?_
  rw [abs_mul]
  exact mul_le_mul (hf i hi) (hg i hi) (abs_nonneg _) hA

/-- The bound for the entries of the basis of a space of dimension `r`. -/
def bound : ℕ → ℕ
  | 0 => 1
  | r + 1 => 1 + (r + 1) * bound r

lemma one_le_bound (r : ℕ) : 1 ≤ bound r := by
  cases r <;> simp [bound]

lemma bound_mono : Monotone bound := monotone_nat_of_le_succ fun r => by
  simp only [bound]; nlinarith [one_le_bound r]

/-- A subspace of dimension `r` of `K ^ N` has a basis `β` with entries at most `bound r` and an
identity block in the columns `I`. -/
theorem exists_basis {ι : Type*} [Finite ι] (r : ℕ) : ∀ W : Submodule K (ι → K),
    finrank K W = r → ∃ (I : Fin r → ι) (β : Fin r → ι → K), (∀ i, β i ∈ W) ∧
      (∀ i j, β i (I j) = if i = j then 1 else 0) ∧ (∀ i, Bdd (bound r : K) (β i)) ∧
      ∀ v ∈ W, v = ∑ i, v (I i) • β i := by
  have := Fintype.ofFinite ι
  classical
  induction r with
  | zero =>
    intro W hW
    refine ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, ?_⟩
    intro v hv
    rw [Submodule.finrank_eq_zero.1 hW, Submodule.mem_bot] at hv
    simp [hv]
  | succ r ih =>
    intro W hW
    have hne : W ≠ ⊥ := by
      rintro rfl
      simp at hW
    obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    obtain ⟨n0, hn0⟩ := Function.ne_iff.1 hu0
    obtain ⟨m, -, hm⟩ := exists_max_image univ (fun i => |u i|) ⟨n0, mem_univ _⟩
    have hum : 0 < |u m| := (abs_pos.2 hn0).trans_le (hm n0 (mem_univ _))
    have hum0 : u m ≠ 0 := abs_pos.1 hum
    set l : ι → K := (u m)⁻¹ • u with hl
    have hlW : l ∈ W := W.smul_mem _ hu
    have hlm : l m = 1 := by simp [hl, hum0]
    have hlb : Bdd 1 l := fun i => by
      rw [hl, Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, inv_mul_le_one₀ hum]
      exact hm i (mem_univ _)
    clear_value l
    set W1 : Submodule K (ι → K) := W ⊓ LinearMap.ker (LinearMap.proj m : (ι → K) →ₗ[K] K)
      with hW1
    have hmem1 : ∀ v, v ∈ W1 ↔ v ∈ W ∧ v m = 0 := fun v => by simp [hW1]
    have hr : finrank K W1 = r := by
      have hsup : W1 ⊔ K ∙ l = W := by
        apply le_antisymm
        · exact sup_le inf_le_left ((Submodule.span_singleton_le_iff_mem _ _).2 hlW)
        · intro v hv
          refine Submodule.mem_sup.2 ⟨v - v m • l, (hmem1 _).2 ⟨W.sub_mem hv (W.smul_mem _ hlW),
            by simp [hlm]⟩, v m • l, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _),
            by simp⟩
      have hinf : W1 ⊓ K ∙ l = ⊥ := by
        rw [eq_bot_iff]
        rintro v ⟨hv1, hv2⟩
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv2
        have := ((hmem1 _).1 hv1).2
        simp only [Pi.smul_apply, hlm, smul_eq_mul, mul_one] at this
        simp [this]
      have h := Submodule.finrank_sup_add_finrank_inf_eq W1 (K ∙ l)
      rw [hsup, hinf, finrank_bot, finrank_span_singleton (by
        intro h; rw [h] at hlm; simp at hlm), hW] at h
      omega
    obtain ⟨I, β, hβ, hI, hb, hv⟩ := ih W1 hr
    have hIm : ∀ i, β i m = 0 := fun i => ((hmem1 _).1 (hβ i)).2
    refine ⟨Fin.cons m I, Fin.cons (l - ∑ i, l (I i) • β i) β, ?_, ?_, ?_, ?_⟩
    · refine Fin.cases ?_ fun i => ?_
      · exact W.sub_mem hlW (W.sum_mem fun i _ => W.smul_mem _ ((hmem1 _).1 (hβ i)).1)
      · exact ((hmem1 _).1 (hβ i)).1
    · refine Fin.cases ?_ fun i => ?_
      · refine Fin.cases ?_ fun j => ?_
        · simp [hlm, hIm]
        · simp [hI, (Fin.succ_ne_zero j).symm]
      · refine Fin.cases ?_ fun j => ?_
        · simp [hIm, Fin.succ_ne_zero]
        · simp [hI]
    · refine Fin.cases ?_ fun i => ?_
      · intro n
        simp only [Fin.cons_zero, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        have h1 := abs_sum_mul_le univ (fun i => l (I i)) (fun i => β i n) (zero_le_one (α := K))
          (fun i _ => hlb _) (fun i _ => hb i n)
        have h2 := hlb n
        have h3 := abs_sub (l n) (∑ i, l (I i) * β i n)
        simp only [card_univ, Fintype.card_fin] at h1
        have h4 : (0 : K) ≤ bound r := by positivity
        simp only [bound]
        push_cast
        nlinarith
      · exact (hb i).mono (by exact_mod_cast bound_mono (Nat.le_succ r))
    · intro v hvW
      have h1 := hv (v - v m • l) ((hmem1 _).2 ⟨W.sub_mem hvW (W.smul_mem _ hlW), by simp [hlm]⟩)
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      have h2 : ∑ i, (v - v m • l) (I i) • β i =
          ∑ i, v (I i) • β i - v m • ∑ i, l (I i) • β i := by
        rw [smul_sum, ← sum_sub_distrib]
        refine sum_congr rfl fun i _ => ?_
        rw [smul_smul, ← sub_smul]
        simp
      rw [h2] at h1
      calc v = (v - v m • l) + v m • l := by abel
        _ = _ := by rw [h1, smul_sub]; abel

/-- A functional nearly attains its norm on a subspace. -/
theorem exists_sup {ι : Type*} [Finite ι] : ∃ C : ℕ, 1 ≤ C ∧ ∀ (U : Submodule K (ι → K))
    (l : (ι → K) →ₗ[K] K), ∃ u ∈ U, Bdd 1 u ∧ 0 ≤ l u ∧
      ∀ v ∈ U, ∀ R, 0 ≤ R → Bdd R v → |l v| ≤ C * R * l u := by
  have := Fintype.ofFinite ι
  classical
  set N := Fintype.card ι
  refine ⟨N * bound N + 1, by omega, fun U l => ?_⟩
  obtain ⟨I, β, hβ, hI, hb, hv⟩ := exists_basis (finrank K U) U rfl
  have hrN : finrank K U ≤ N := by
    simpa [N] using Submodule.finrank_le U
  have hB : (0 : K) < bound N := by exact_mod_cast one_le_bound N
  rcases isEmpty_or_nonempty (Fin (finrank K U)) with he | he
  · refine ⟨0, U.zero_mem, fun i => by simp, by simp, fun v hvU R hR _ => ?_⟩
    rw [hv v hvU]
    simp
  obtain ⟨m, -, hm⟩ := exists_max_image univ (fun i => |l (β i)|) univ_nonempty
  set c : K := (if 0 ≤ l (β m) then 1 else -1) * (bound N : K)⁻¹ with hc
  have hlu : l (c • β m) = (bound N : K)⁻¹ * |l (β m)| := by
    rw [map_smul, smul_eq_mul, hc]
    split_ifs with h
    · rw [abs_of_nonneg h]; ring
    · rw [abs_of_neg (not_le.1 h)]; ring
  have hca : |c| ≤ (bound N : K)⁻¹ := by
    rw [hc, abs_mul, abs_of_pos (inv_pos.2 hB)]
    split_ifs <;> simp
  refine ⟨c • β m, U.smul_mem _ (hβ m), ?_, by rw [hlu]; positivity, ?_⟩
  · have := ((hb m).mono (R' := (bound N : K)) (by exact_mod_cast bound_mono hrN)).smul hca
    rwa [inv_mul_cancel₀ hB.ne'] at this
  · intro v hvU R hR hvR
    rw [hlu]
    have h1 : l v = ∑ i, v (I i) * l (β i) := by
      conv_lhs => rw [hv v hvU]
      simp
    have h2 := abs_sum_mul_le univ (fun i => v (I i)) (fun i => l (β i)) hR (fun i _ => hvR _)
      (fun i hi => hm i hi)
    rw [h1]
    refine h2.trans ?_
    simp only [card_univ, Fintype.card_fin]
    have h3 : (finrank K U : K) ≤ N := by exact_mod_cast hrN
    have h4 : 0 ≤ R * |l (β m)| := by positivity
    have h5 : ((N * bound N + 1 : ℕ) : K) * R * ((bound N : K)⁻¹ * |l (β m)|) =
        N * (R * |l (β m)|) + (bound N : K)⁻¹ * (R * |l (β m)|) := by
      push_cast
      field_simp
    rw [h5]
    have : 0 ≤ (bound N : K)⁻¹ * (R * |l (β m)|) := by positivity
    nlinarith

/-- The kernel of a functional that is not zero on `V` has one dimension less. -/
lemma finrank_inf_ker {E : Type*} [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    (V : Submodule K E) (t : E →ₗ[K] K) {w : E} (hw : w ∈ V) (ht : t w = 1) :
    finrank K (V ⊓ LinearMap.ker t : Submodule K E) + 1 = finrank K V := by
  have hsup : (V ⊓ LinearMap.ker t) ⊔ K ∙ w = V := by
    apply le_antisymm
    · exact sup_le inf_le_left ((Submodule.span_singleton_le_iff_mem _ _).2 hw)
    · intro v hv
      refine Submodule.mem_sup.2 ⟨v - t v • w, ⟨V.sub_mem hv (V.smul_mem _ hw), by simp [ht]⟩,
        t v • w, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), by simp⟩
  have hinf : (V ⊓ LinearMap.ker t) ⊓ K ∙ w = ⊥ := by
    rw [eq_bot_iff]
    rintro v ⟨hv1, hv2⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv2
    have := hv1.2
    simp only [SetLike.mem_coe, LinearMap.mem_ker, map_smul, ht, smul_eq_mul, mul_one] at this
    simp [this]
  have h := Submodule.finrank_sup_add_finrank_inf_eq (V ⊓ LinearMap.ker t) (K ∙ w)
  rw [hsup, hinf, finrank_bot, finrank_span_singleton (by
    rintro rfl; simp at ht)] at h
  omega

end StretchedGridFlats
