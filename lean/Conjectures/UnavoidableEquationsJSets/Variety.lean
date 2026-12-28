import Conjectures.PolynomialJSets.Basic
import Conjectures.UnavoidableEquationsJSets.Defs
import Conjectures.JSetsPrescribedDifferences.Ultra
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Finite sums on a variety

Lemma 1 of `PROOF.md`. If `R` vanishes on no polynomial curve of the given degree, an admissible
finite set stays admissible after adding all values of a finite family of polynomials at a suitable
finite sum of the given vectors. The index set is bounded independently of the vectors.
-/

namespace UnavoidableEquationsJSets

open MvPolynomial JSetsPrescribedDifferences
open PolynomialJSets (shift eval_shift totalDegree_shift_sub)

section Ray

variable {σ K : Type*} [Field K]

theorem eval_eq_of_totalDegree_eq_zero {F : MvPolynomial σ K} (h : F.totalDegree = 0)
    (v w : σ → K) : eval v F = eval w F := by
  rw [totalDegree_eq_zero_iff_eq_C.1 h, eval_C, eval_C]

/-- A polynomial of degree at most `D` that vanishes at all nonempty subsums of `D + 1` vectors
vanishes at zero. -/
theorem eval_zero_of_sums : ∀ (D : ℕ) (F : MvPolynomial σ K) (z : ℕ → σ → K), F.totalDegree ≤ D →
    (∀ I ⊆ Finset.range (D + 1), I.Nonempty → eval (∑ i ∈ I, z i) F = 0) → eval 0 F = 0 := by
  intro D
  induction D with
  | zero =>
    intro F z hF h
    rw [eval_eq_of_totalDegree_eq_zero (Nat.le_zero.1 hF) 0 (∑ i ∈ {0}, z i)]
    exact h _ (by simp) (Finset.singleton_nonempty 0)
  | succ D ih =>
    intro F z hF h
    rcases Nat.eq_zero_or_pos F.totalDegree with h0 | h0
    · rw [eval_eq_of_totalDegree_eq_zero h0 0 (∑ i ∈ {0}, z i)]
      exact h _ (by simp) (Finset.singleton_nonempty 0)
    have h1 := totalDegree_shift_sub (z (D + 1)) F h0
    have h2 := ih (shift (z (D + 1)) F - F) z (by omega) fun I hI hI' => by
      have hn : D + 1 ∉ I := fun hn => by simpa using hI hn
      rw [map_sub, eval_shift, h I (hI.trans (Finset.range_mono (by omega))) hI', sub_zero,
        add_comm, ← Finset.sum_insert hn]
      exact h _ (Finset.insert_subset (by simp) (hI.trans (Finset.range_mono (by omega))))
        (Finset.insert_nonempty _ _)
    have h3 := h {D + 1} (by simp) (Finset.singleton_nonempty _)
    rw [Finset.sum_singleton] at h3
    rw [map_sub, eval_shift, zero_add, h3, zero_sub, neg_eq_zero] at h2
    exact h2

theorem totalDegree_shift_le (v : σ → K) (F : MvPolynomial σ K) :
    (shift v F).totalDegree ≤ F.totalDegree := by
  rcases Nat.eq_zero_or_pos F.totalDegree with h | h
  · have h1 := totalDegree_eq_zero_iff_eq_C.1 h
    rw [h1]
    simp [shift]
  · have h1 := totalDegree_shift_sub v F h
    have h2 : shift v F = (shift v F - F) + F := by ring
    rw [h2]
    exact (totalDegree_add _ _).trans (max_le h1.le le_rfl)

theorem shift_shift (v w : σ → K) (F : MvPolynomial σ K) :
    shift v (shift w F) = shift (v + w) F := by
  have : (shift (R := K) v).comp (shift (R := K) w) = shift (R := K) (v + w) := by
    ext i
    simp [shift, add_assoc]
  exact congrArg (fun g => g F) this

/-- A polynomial of degree at most `D` that vanishes at all nonempty subsums of sufficiently many
vectors vanishes at all multiples of one of them. The number of vectors depends only on `D` and the
number of variables. -/
theorem exists_ray [Finite σ] (D : ℕ) : ∃ r : ℕ, ∀ (F : MvPolynomial σ K) (z : ℕ → σ → K),
    F.totalDegree ≤ D → (∀ I ⊆ Finset.range r, I.Nonempty → eval (∑ i ∈ I, z i) F = 0) →
    ∃ j < r, ∀ n : ℕ, eval (n • z j) F = 0 := by
  let V := restrictTotalDegree σ K D
  refine ⟨max (D + 1) (Module.finrank K V + 1), fun F z hF h => ?_⟩
  set r := max (D + 1) (Module.finrank K V + 1)
  have h0 : eval 0 F = 0 := eval_zero_of_sums D F z hF fun I hI =>
    h I (hI.trans (Finset.range_mono (le_max_left _ _)))
  have h' : ∀ I ⊆ Finset.range r, eval (∑ i ∈ I, z i) F = 0 := fun I hI => by
    rcases I.eq_empty_or_nonempty with rfl | hI'
    · simpa using h0
    · exact h I hI hI'
  let S : ℕ → Submodule K (MvPolynomial σ K) := fun j =>
    Submodule.span K ((fun I => shift (∑ i ∈ I, z i) F) '' {I | I ⊆ Finset.range j})
  have hSm : ∀ j, S j ≤ S (j + 1) := fun j => Submodule.span_mono <| Set.image_mono fun I hI =>
    Finset.Subset.trans hI (Finset.range_mono (Nat.le_succ j))
  have hSV : ∀ j, S j ≤ V := fun j => Submodule.span_le.2 <| by
    rintro _ ⟨I, -, rfl⟩
    exact (mem_restrictTotalDegree _ _ _).2 ((totalDegree_shift_le _ _).trans hF)
  have hfin : ∀ j, FiniteDimensional K (S j) := fun j =>
    Submodule.finiteDimensional_of_le (hSV j)
  obtain ⟨j, hj, hSj⟩ : ∃ j < r, S (j + 1) ≤ S j := by
    by_contra hcon
    push Not at hcon
    have h1 : ∀ j ≤ r, j ≤ Module.finrank K (S j) := by
      intro j
      induction j with
      | zero => exact fun _ => Nat.zero_le _
      | succ j ih =>
        intro hj
        have h2 := ih (by omega)
        have h3 := Submodule.finrank_lt_finrank_of_lt
          (lt_of_le_not_ge (hSm j) (hcon j (by omega)))
        omega
    have h2 := h1 r le_rfl
    have h3 := Submodule.finrank_mono (hSV r)
    have h4 : Module.finrank K V + 1 ≤ r := le_max_right _ _
    omega
  have hstep : ∀ g ∈ S j, shift (z j) g ∈ S j := by
    intro g hg
    apply hSj
    induction hg using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨I, hI, rfl⟩ := hx
      have hn : j ∉ I := fun hn => by simpa using hI hn
      refine Submodule.subset_span ⟨insert j I, ?_, ?_⟩
      · exact Finset.insert_subset (by simp)
          (Finset.Subset.trans hI (Finset.range_mono (Nat.le_succ j)))
      · simp only [shift_shift, Finset.sum_insert hn]
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
  have hiter : ∀ n : ℕ, shift (n • z j) F ∈ S j := by
    intro n
    induction n with
    | zero => exact Submodule.subset_span ⟨∅, by simp, by simp⟩
    | succ n ih =>
      rw [succ_nsmul', ← shift_shift]
      exact hstep _ ih
  have hvan : ∀ g ∈ S j, eval 0 g = 0 := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨I, hI, rfl⟩ := hx
      rw [eval_shift, zero_add]
      exact h' I (Finset.Subset.trans hI (Finset.range_mono hj.le))
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul a x _ hx => rw [smul_eval, hx, mul_zero]
  refine ⟨j, hj, fun n => ?_⟩
  have := hvan _ (hiter n)
  rwa [eval_shift, zero_add] at this

end Ray

/-- An evaluation of an integer polynomial, seen in the rationals. -/
theorem cast_mvEval {σ : Type*} (R : MvPolynomial σ ℤ) (x : σ → ℤ) :
    ((eval x R : ℤ) : ℚ) = aeval (fun i => (x i : ℚ)) R := by
  rw [aeval_def, ← eq_intCast (Int.castRingHom ℚ), eval, coe_eval₂Hom, hom_eval₂]
  congr 1

/-- A common tuple of labels `u_i + g_i` describes a solution with values at `v`. -/
def Bad {s : ℕ} (R : MvPolynomial (Fin s) ℤ) {σ : Type*} (u₀ : ℤ) (g₀ : MvPolynomial σ ℤ)
    (u : Fin s → ℤ) (g : Fin s → MvPolynomial σ ℤ) (v : σ → ℤ) : Prop :=
  Rel R (u₀ + eval v g₀) (fun i => u i + eval v (g i)) ∧
    ∃ i, u i + eval v (g i) ≠ u₀ + eval v g₀

/-- The algebraic part of Lemma 1: common labels on sufficiently many blocks give a polynomial
curve. -/
theorem exists_block_count {s : ℕ} {R : MvPolynomial (Fin s) ℤ} {d : ℕ∞} (hR : ¬ Curve R d)
    {σ : Type*} [Finite σ] {P : Set ℤ} (hP : Adm R P) {u₀ : ℤ} (hu₀ : u₀ ∈ P)
    {g₀ : MvPolynomial σ ℤ} {u : Fin s → ℤ} (hu : ∀ i, u i ∈ P) {g : Fin s → MvPolynomial σ ℤ}
    (hg₀ : eval 0 g₀ = 0 ∧ (g₀.totalDegree : ℕ∞) ≤ d)
    (hg : ∀ i, eval 0 (g i) = 0 ∧ ((g i).totalDegree : ℕ∞) ≤ d) :
    ∃ r : ℕ, ∀ z : ℕ → σ → ℤ, ∃ I ⊆ Finset.range r, I.Nonempty ∧
      ¬ Bad R u₀ g₀ u g (∑ i ∈ I, z i) := by
  let ψ : Fin s → MvPolynomial σ ℚ := fun i => map (Int.castRingHom ℚ) (g i - g₀)
  have hψ : ∀ i (v : σ → ℤ), eval (fun j => (v j : ℚ)) (ψ i) =
      ((eval v (g i) - eval v g₀ : ℤ) : ℚ) := by
    intro i v
    rw [← map_sub, cast_mvEval, eval_map, aeval_def]
    rfl
  have hψ0 : ∀ i, eval 0 (ψ i) = 0 := by
    intro i
    have := hψ i 0
    rw [(hg i).1, hg₀.1] at this
    simpa using this
  have hψd : ∀ i, ((ψ i).totalDegree : ℕ∞) ≤ d := by
    intro i
    refine le_trans (Nat.cast_le.2
      ((Finset.sup_mono (support_map_subset _ _)).trans (totalDegree_sub _ _))) ?_
    rcases le_total (g i).totalDegree g₀.totalDegree with h | h
    · rw [max_eq_right h]; exact hg₀.2
    · rw [max_eq_left h]; exact (hg i).2
  let F : MvPolynomial σ ℚ := aeval (fun i => C ((u i - u₀ : ℤ) : ℚ) + ψ i) R
  have hF : ∀ y : σ → ℚ, eval y F = aeval (fun i => ((u i - u₀ : ℤ) : ℚ) + eval y (ψ i)) R := by
    intro y
    simp only [F, aeval_def]
    rw [hom_eval₂]
    congr 1
    · exact RingHom.ext_int _ _
    · funext i
      simp
  have hFz : ∀ v : σ → ℤ, eval (fun j => (v j : ℚ)) F =
      ((eval (fun i => (u i + eval v (g i)) - (u₀ + eval v g₀)) R : ℤ) : ℚ) := by
    intro v
    rw [hF, cast_mvEval]
    congr 2
    funext i
    rw [hψ]
    push_cast
    ring
  obtain ⟨r, hr⟩ := exists_ray (σ := σ) (K := ℚ) F.totalDegree
  refine ⟨r, fun z => ?_⟩
  by_contra hcon
  push Not at hcon
  have hcast : ∀ I : Finset ℕ, ∑ i ∈ I, (fun j => ((z i j : ℤ) : ℚ)) =
      fun j => (((∑ i ∈ I, z i) j : ℤ) : ℚ) := by
    intro I
    funext j
    simp
  obtain ⟨j, hj, hray⟩ := hr F (fun i j => (z i j : ℚ)) le_rfl fun I hI hI' => by
    rw [hcast, hFz, Int.cast_eq_zero]
    exact (hcon I hI hI').1
  have hw : ∀ i, u i = u₀ := by
    refine hP u₀ hu₀ u hu ?_
    have h1 := hray 0
    rw [zero_smul, hF] at h1
    simp only [hψ0, add_zero] at h1
    rw [← cast_mvEval, Int.cast_eq_zero] at h1
    exact h1
  apply hR
  let p : Fin s → Polynomial ℚ := fun i =>
    aeval (fun t => Polynomial.C (z j t : ℚ) * Polynomial.X) (ψ i)
  have hp : ∀ i (n : ℚ), (p i).eval n = eval (n • fun t => (z j t : ℚ)) (ψ i) := by
    intro i n
    simp only [p, aeval_def]
    rw [← Polynomial.coe_evalRingHom, hom_eval₂, eval, coe_eval₂Hom]
    congr 1
    · ext; simp
    · funext t
      simp [mul_comm]
  refine ⟨p, ?_, fun i => ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨i, hi⟩ := (hcon {j} (by simpa using hj) (Finset.singleton_nonempty j)).2
    refine ⟨i, fun h0 => hi ?_⟩
    have h1 := hp i 1
    rw [h0, Polynomial.eval_zero, one_smul, hψ] at h1
    have h2 : eval (z j) (g i) - eval (z j) g₀ = 0 := by exact_mod_cast h1.symm
    rw [Finset.sum_singleton, hw i]
    linarith
  · rw [hp, zero_smul, hψ0]
  · refine le_trans (Nat.cast_le.2 ?_) (hψd i)
    have := aeval_natDegree_le (m := (ψ i).totalDegree) (n := 1) (ψ i) le_rfl
      (fun t => Polynomial.C (z j t : ℚ) * Polynomial.X) fun t =>
        (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
    rwa [mul_one] at this
  · refine Polynomial.eq_zero_of_infinite_isRoot _ <|
      (Set.infinite_range_of_injective (Nat.cast_injective (R := ℚ))).mono ?_
    rintro _ ⟨n, rfl⟩
    have h1 := hray n
    rw [hF] at h1
    simp only [Set.mem_ofPred_eq, Polynomial.IsRoot.def]
    rw [aeval_def, ← Polynomial.coe_evalRingHom, hom_eval₂]
    rw [aeval_def] at h1
    rw [← h1]
    congr 1
    · exact RingHom.ext_int _ _
    · funext i
      simp only [Polynomial.coe_evalRingHom, hp, hw i, sub_self, Int.cast_zero,
        zero_add]
      rw [Nat.cast_smul_eq_nsmul]

open Filter in
/-- **Lemma 1**, with a congruence condition. Let `U` be a finite admissible set and `G` a finite
family of polynomials of degrees at most `d` that vanish at zero. For a suitable `m`, any `m`
integer vectors have a nonempty subsum `y` such that all entries of `y` are divisible by `M` and
`U + {g y : g ∈ G}` is admissible. -/
theorem exists_admissible_sum {s : ℕ} {R : MvPolynomial (Fin s) ℤ} {d : ℕ∞} (hR : ¬ Curve R d)
    {M : ℕ} (hM : 0 < M) {σ : Type} [Finite σ] (U : Finset ℤ) (hU : Adm R U)
    (G : Finset (MvPolynomial σ ℤ))
    (hG : ∀ g ∈ G, eval 0 g = 0 ∧ (g.totalDegree : ℕ∞) ≤ d) :
    ∃ m : ℕ, ∀ v : ℕ → σ → ℤ, ∃ H ⊆ Finset.range m, H.Nonempty ∧
      (∀ i, (M : ℤ) ∣ (∑ h ∈ H, v h) i) ∧
      Adm R {x | ∃ u ∈ U, ∃ g ∈ G, x = u + eval (∑ h ∈ H, v h) g} := by
  classical
  by_contra hcon
  push Not at hcon
  choose v hv using hcon
  have : NeZero M := ⟨hM.ne'⟩
  obtain ⟨p, hp⟩ := exists_unionIdem
  let y : ℕ → Finset ℕ → σ → ℤ := fun m H => ∑ h ∈ H, v m h
  let γ : (σ → ℤ) → σ → ZMod M := fun w i => (w i : ZMod M)
  obtain ⟨c, hc⟩ : ∃ c, ∀ᶠ H : Finset ℕ in p, ∀ᶠ m : ℕ in hyperfilter ℕ, γ (y m H) = c := by
    rw [← Ultrafilter.eventually_exists_iff]
    refine Eventually.of_forall fun H => ?_
    rw [← Ultrafilter.eventually_exists_iff]
    exact Eventually.of_forall fun m => ⟨_, rfl⟩
  have hc0 : c = 0 := by
    obtain ⟨H, h1, h2⟩ := (hc.and ((hp.idem _).1 hc)).exists
    obtain ⟨K, h3, h4, h5⟩ := (hc.and h2).exists
    obtain ⟨m, h1, h3, h5⟩ := (h1.and (h3.and h5)).exists
    have : γ (y m (H ∪ K)) = γ (y m H) + γ (y m K) := by
      funext i
      simp [γ, y, Finset.sum_union h4]
    rw [h1, h3, h5] at this
    simpa using this
  subst hc0
  let Q := (U × G) × (Fin s → U × G)
  let bad : Q → (σ → ℤ) → Prop := fun q w =>
    Bad R q.1.1 q.1.2 (fun i => (q.2 i).1) (fun i => ((q.2 i).2 : MvPolynomial σ ℤ)) w
  obtain ⟨q, hq⟩ : ∃ q, ∀ᶠ H : Finset ℕ in p, ∀ᶠ m : ℕ in hyperfilter ℕ, bad q (y m H) := by
    rw [← Ultrafilter.eventually_exists_iff]
    filter_upwards [hc, hp.ne] with H h1 hH
    rw [← Ultrafilter.eventually_exists_iff]
    filter_upwards [h1, Nat.hyperfilter_le_atTop (eventually_ge_atTop (H.sup id + 1))]
      with m h1 hm
    have h2 := hv m H (fun t ht => by
      have : t ≤ H.sup id := Finset.le_sup (f := id) ht
      exact Finset.mem_range.2 (by omega)) hH fun i =>
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (congrFun h1 i)
    simp only [Adm, not_forall] at h2
    obtain ⟨x₀, ⟨u₀, hu₀, g₀, hg₀, rfl⟩, x, hx, hrel, i, hi⟩ := h2
    choose u hu g hg hx using hx
    refine ⟨((⟨u₀, hu₀⟩, ⟨g₀, hg₀⟩), fun i => (⟨u i, hu i⟩, ⟨g i, hg i⟩)), ?_, i, ?_⟩
    · rwa [funext hx] at hrel
    · rwa [hx i] at hi
  obtain ⟨r, hr⟩ := exists_block_count hR hU q.1.1.2 (g₀ := q.1.2) (u := fun i => (q.2 i).1)
    (fun i => (q.2 i).1.2) (g := fun i => ((q.2 i).2 : MvPolynomial σ ℤ)) (hG _ q.1.2.2)
    fun i => hG _ (q.2 i).2.2
  obtain ⟨B, hB, hBq⟩ := hp.exists_blocks r _ hq
  have h2 : ∀ᶠ m : ℕ in hyperfilter ℕ, ∀ I : Finset (Fin r), I.Nonempty →
      bad q (y m (I.biUnion B)) :=
    eventually_all.2 fun I => eventually_imp_distrib_left.2 (hBq I)
  obtain ⟨m, hm⟩ := h2.exists
  obtain ⟨I, hI, hI', hbad⟩ := hr fun j => if h : j < r then y m (B ⟨j, h⟩) else 0
  let J : Finset (Fin r) := Finset.univ.filter fun j => (j : ℕ) ∈ I
  have hJ : ∑ j ∈ J, y m (B j) = ∑ j ∈ I, if h : j < r then y m (B ⟨j, h⟩) else 0 := by
    refine Finset.sum_bij (fun j _ => (j : ℕ)) (fun j hj => (Finset.mem_filter.1 hj).2)
      (fun _ _ _ _ h => Fin.ext h)
      (fun j hj => ⟨⟨j, Finset.mem_range.1 (hI hj)⟩, by simp [J, hj], rfl⟩) fun j _ => by simp
  apply hbad
  rw [← hJ]
  have h3 := hm J (by
    obtain ⟨j, hj⟩ := hI'
    exact ⟨⟨j, Finset.mem_range.1 (hI hj)⟩, by simp [J, hj]⟩)
  have h4 : y m (J.biUnion B) = ∑ j ∈ J, y m (B j) :=
    Finset.sum_biUnion fun i _ j _ hij => hB hij
  rwa [h4] at h3

end UnavoidableEquationsJSets
