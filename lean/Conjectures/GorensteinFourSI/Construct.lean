import Conjectures.GorensteinFourSI.Defs
import Conjectures.ZanelloLevelInterval.Points
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Every SI-sequence occurs

Let `O` be a finite set of exponent vectors in `n` variables that is closed under decreasing a
coordinate. The sum of the evaluations at the points `(1, a)` for `a ∈ O`, taken in degree `e`,
defines a Gorenstein algebra in `n + 1` variables. The rank of the evaluation in degree `r` is the
number of members of `O` of degree at most `r`. This follows from the products of falling
factorials.
-/

namespace GorensteinFourSI

open MvPolynomial Module
open ZanelloLevelInterval (Pol Fun Form con con_apply pt pt_mem pt_apply con_pt Der der_le con_mem_der
  hilbertFunction IsSystem finrank_pol hilbertFunction_add form_eq_zero)
open ZanelloLevelFirstHalf (firstDiff IsOSequence)
open GorensteinHilbertMinima (cnt deg)

variable {K : Type*} [Field K] {n : ℕ}

/-- The point `(1, a)`. -/
def point (K : Type*) [Field K] (a : Fin n → ℕ) : Fin (n + 1) → K := Fin.cons 1 fun i => (a i : K)

/-- The homogeneous product of falling factorials with exponents `b`, multiplied by a power of the
first variable to have degree `r`. -/
noncomputable def fall (K : Type*) [Field K] (r : ℕ) (b : Fin n → ℕ) :
    MvPolynomial (Fin (n + 1)) K :=
  X 0 ^ (r - deg b) * ∏ i, ∏ t ∈ Finset.range (b i), (X i.succ - C (t : K) * X 0)

theorem fall_mem {r : ℕ} {b : Fin n → ℕ} (h : deg b ≤ r) :
    fall K r b ∈ Pol (Fin (n + 1)) K r := by
  have h1 : (∏ i, ∏ t ∈ Finset.range (b i),
      (X i.succ - C (t : K) * X 0 : MvPolynomial (Fin (n + 1)) K)).IsHomogeneous (deg b) := by
    refine IsHomogeneous.prod _ _ _ fun i _ => ?_
    have h2 := IsHomogeneous.prod (Finset.range (b i))
      (fun t => (X i.succ - C (t : K) * X 0 : MvPolynomial (Fin (n + 1)) K)) (fun _ => 1)
      fun t _ => (isHomogeneous_X K _).sub (isHomogeneous_C_mul_X (t : K) 0)
    simpa using h2
  have h3 := (isHomogeneous_X_pow (R := K) (0 : Fin (n + 1)) (r - deg b)).mul h1
  rwa [Nat.sub_add_cancel h] at h3

theorem eval_fall (r : ℕ) (a b : Fin n → ℕ) : eval (point K a) (fall K r b) =
    ∏ i, ∏ t ∈ Finset.range (b i), ((a i : K) - t) := by
  simp [fall, point, map_prod]

theorem eval_fall_eq_zero {r : ℕ} {a b : Fin n → ℕ} (h : ¬ b ≤ a) :
    eval (point K a) (fall K r b) = 0 := by
  rw [Pi.le_def, not_forall] at h
  obtain ⟨i, hi⟩ := h
  rw [eval_fall]
  exact Finset.prod_eq_zero (Finset.mem_univ i)
    (Finset.prod_eq_zero (Finset.mem_range.2 (not_le.1 hi)) (sub_self _))

theorem eval_fall_self [CharZero K] (r : ℕ) (b : Fin n → ℕ) :
    eval (point K b) (fall K r b) ≠ 0 := by
  rw [eval_fall]
  refine Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun t ht => ?_
  rw [sub_ne_zero]
  exact_mod_cast (Finset.mem_range.1 ht).ne'

/-- The values of a polynomial at the points of `O`. -/
noncomputable def evals (K : Type*) [Field K] (O : Finset (Fin n → ℕ)) :
    MvPolynomial (Fin (n + 1)) K →ₗ[K] O → K :=
  LinearMap.pi fun a => (aeval (point K a.1) : MvPolynomial (Fin (n + 1)) K →ₐ[K] K).toLinearMap

@[simp] theorem evals_apply (O : Finset (Fin n → ℕ)) (f : MvPolynomial (Fin (n + 1)) K) (a : O) :
    evals K O f a = eval (point K a.1) f := by
  rw [← aeval_eq_eval]; rfl

/-- The members of `O` of degree at most `r`. -/
def low (O : Finset (Fin n → ℕ)) (r : ℕ) : Finset (Fin n → ℕ) := {b ∈ O | deg b ≤ r}

theorem mem_low {O : Finset (Fin n → ℕ)} {r : ℕ} {b : Fin n → ℕ} :
    b ∈ low O r ↔ b ∈ O ∧ deg b ≤ r := Finset.mem_filter

/-- The falling factorials with exponents in `O` have linearly independent values on `O`. -/
theorem linearIndependent_fall [CharZero K] (O : Finset (Fin n → ℕ)) (r : ℕ) :
    LinearIndependent K fun b : low O r => evals K O (fall K r b.1) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra! h
  obtain ⟨b0, hb0⟩ := h
  obtain ⟨b, hb⟩ := Finset.exists_minimal (s := ({b | c b ≠ 0} : Finset (low O r)))
    ⟨b0, by simpa using hb0⟩
  have h1 := congrFun hc ⟨b.1, (mem_low.1 b.2).1⟩
  rw [Finset.sum_apply, Finset.sum_eq_single b] at h1
  · simp only [Pi.smul_apply, evals_apply, smul_eq_mul, Pi.zero_apply] at h1
    exact (mul_ne_zero (by simpa using hb.prop) (eval_fall_self r b.1)) h1
  · intro b' _ hb'
    simp only [Pi.smul_apply, evals_apply, smul_eq_mul]
    by_cases h2 : c b' = 0
    · rw [h2, zero_mul]
    · rw [eval_fall_eq_zero, mul_zero]
      intro h3
      exact hb' (le_antisymm h3 (hb.2 (by simpa using h2) h3))
  · simp

/-- The falling factorials of degree at most `r` form a basis of the forms of degree `r`. -/
theorem pol_eq_span_fall [CharZero K] (r : ℕ) :
    Pol (Fin (n + 1)) K r = Submodule.span K
      (Set.range fun b : low (Finset.univ.image fun d : Fin n → Fin (r + 1) => fun i => (d i : ℕ)) r =>
        fall K r b.1) := by
  classical
  set U := Finset.univ.image fun d : Fin n → Fin (r + 1) => fun i => (d i : ℕ)
  have hU : ∀ b : Fin n → ℕ, b ∈ low U r ↔ deg b ≤ r := by
    intro b
    rw [mem_low, and_iff_right_iff_imp]
    intro hb
    refine Finset.mem_image.2 ⟨fun i => ⟨b i, ?_⟩, Finset.mem_univ _, rfl⟩
    exact Nat.lt_succ_of_le ((Finset.single_le_sum (f := b) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)).trans hb)
  have hli : LinearIndependent K fun b : low U r => fall K r b.1 :=
    (linearIndependent_fall (K := K) U r).of_comp (evals K U)
  refine (Submodule.eq_of_le_of_finrank_le ?_ ?_).symm
  · rw [Submodule.span_le]
    rintro _ ⟨b, rfl⟩
    exact fall_mem (mem_low.1 b.2).2
  · rw [finrank_span_eq_card hli, Fintype.card_coe, finrank_pol, ← Finset.card_univ,
      ← Finset.card_finsuppAntidiag_nat_eq_multichoose]
    refine Finset.card_le_card_of_injOn (fun d => fun i : Fin n => d i.succ) (fun d hd => ?_)
      fun d hd d' hd' h => ?_
    · have h1 := (Finset.mem_finsuppAntidiag.1 hd).1
      rw [Fin.sum_univ_succ] at h1
      refine Finset.mem_coe.2 ((hU _).2 ?_)
      change ∑ i : Fin n, d i.succ ≤ r
      omega
    · have h1 := (Finset.mem_finsuppAntidiag.1 hd).1
      have h2 := (Finset.mem_finsuppAntidiag.1 hd').1
      rw [Fin.sum_univ_succ] at h1 h2
      have h3 : ∀ i : Fin n, d i.succ = d' i.succ := fun i => congrFun h i
      simp only [h3] at h1
      ext i
      refine Fin.cases ?_ h3 i
      omega

/-- The rank of the evaluation in degree `r` is the number of members of degree at most `r`. -/
theorem finrank_evals [CharZero K] {O : Finset (Fin n → ℕ)}
    (hO : IsLowerSet (O : Set (Fin n → ℕ))) (r : ℕ) :
    finrank K ((Pol (Fin (n + 1)) K r).map (evals K O)) = (low O r).card := by
  classical
  have h : (Pol (Fin (n + 1)) K r).map (evals K O) =
      Submodule.span K (Set.range fun b : low O r => evals K O (fall K r b.1)) := by
    apply le_antisymm
    · rw [pol_eq_span_fall, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
      by_cases hb : b.1 ∈ O
      · exact Submodule.subset_span ⟨⟨b.1, mem_low.2 ⟨hb, (mem_low.1 b.2).2⟩⟩, rfl⟩
      · have : evals K O (fall K r b.1) = 0 := by
          funext a
          rw [evals_apply, eval_fall_eq_zero fun h => hb (hO h a.2)]
          rfl
        change evals K O (fall K r b.1) ∈ _
        rw [this]
        exact zero_mem _
    · rw [Submodule.span_le]
      rintro _ ⟨b, rfl⟩
      exact ⟨_, fall_mem (mem_low.1 b.2).2, rfl⟩
  rw [h, finrank_span_eq_card (linearIndependent_fall O r), Fintype.card_coe]

/-- The sum of the evaluations at the points of `O` in degree `e`. -/
noncomputable def pointSum (K : Type*) [Field K] (O : Finset (Fin n → ℕ)) (e : ℕ) :
    Fun (Fin (n + 1)) K := ∑ a ∈ O, pt e (point K a)

theorem pointSum_mem (O : Finset (Fin n → ℕ)) (e : ℕ) :
    pointSum K O e ∈ Form (Fin (n + 1)) K e := sum_mem fun _ _ => pt_mem _ _

theorem pointSum_mul (O : Finset (Fin n → ℕ)) {i j e : ℕ} (h : i + j = e)
    {f g : MvPolynomial (Fin (n + 1)) K} (hf : f ∈ Pol (Fin (n + 1)) K i)
    (hg : g ∈ Pol (Fin (n + 1)) K j) :
    pointSum K O e (f * g) = ∑ a, evals K O f a * evals K O g a := by
  subst h
  rw [pointSum, LinearMap.sum_apply, ← Finset.sum_coe_sort O]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [pt_apply _ (IsHomogeneous.mul hf hg), map_mul, evals_apply, evals_apply]

/-- If the evaluation in degree `j` is surjective, the contractions of the sum of evaluations by the
forms of degree `i` have the dimension of the evaluation in degree `i`. -/
theorem finrank_con_of_surjective [CharZero K] {O : Finset (Fin n → ℕ)} {i j e : ℕ}
    (h : i + j = e) (hj : (Pol (Fin (n + 1)) K j).map (evals K O) = ⊤) :
    finrank K ((Pol (Fin (n + 1)) K i).map (con.flip (pointSum K O e))) =
      finrank K ((Pol (Fin (n + 1)) K i).map (evals K O)) := by
  classical
  have h1 := ZanelloLevelFirstHalf.finrank_map_add (Pol (Fin (n + 1)) K i)
    (con.flip (pointSum K O e))
  have h2 := ZanelloLevelFirstHalf.finrank_map_add (Pol (Fin (n + 1)) K i) (evals K O)
  have h3 : Pol (Fin (n + 1)) K i ⊓ LinearMap.ker (con.flip (pointSum K O e)) =
      Pol (Fin (n + 1)) K i ⊓ LinearMap.ker (evals K O) := by
    ext f
    refine and_congr_right fun hf => ?_
    simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.flip_apply]
    constructor
    · intro h4
      funext a
      obtain ⟨g, hg, hga⟩ : Pi.single a 1 ∈ (Pol (Fin (n + 1)) K j).map (evals K O) := by
        rw [hj]; trivial
      have h5 := LinearMap.congr_fun h4 g
      rw [con_apply, pointSum_mul O h hf hg, hga] at h5
      simpa [Pi.single_apply] using h5
    · intro h4
      refine form_eq_zero (j := j) (ZanelloLevelInterval.con_mem (pointSum_mem O e) hf h)
        fun g hg => ?_
      rw [con_apply, pointSum_mul O h hf hg, h4]
      simp
  rw [h3] at h1
  omega

theorem der_span_singleton {σ : Type*} (F : Fun σ K) (i : ℕ) :
    Der i (Submodule.span K {F}) = (Pol σ K i).map (con.flip F) := by
  apply le_antisymm
  · rw [der_le]
    intro g hg G hG
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hG
    exact ⟨c • g, Submodule.smul_mem _ _ hg, by simp⟩
  · rintro _ ⟨g, hg, rfl⟩
    exact con_mem_der hg (Submodule.mem_span_singleton_self F)

/-- Partial sums of the first differences. -/
theorem sum_firstDiff (h : ℕ → ℕ) (r : ℕ) :
    ∑ l ∈ Finset.range (r + 1), firstDiff h l = h r := by
  induction r with
  | zero => simp [firstDiff]
  | succ r ih => rw [Finset.sum_range_succ, ih, firstDiff]; ring

theorem card_low (O : Finset (Fin n → ℕ)) (r : ℕ) :
    (low O r).card = ∑ l ∈ Finset.range (r + 1), cnt O l := by
  classical
  rw [low, Finset.card_eq_sum_card_fiberwise (f := deg) (t := Finset.range (r + 1))
    fun b hb => Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.mem_filter.1 hb).2))]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [cnt, Finset.filter_filter]
  congr 1
  refine Finset.filter_congr fun b _ => ?_
  have := Finset.mem_range.1 hl
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨by omega, h⟩

/-- The sum of the evaluations at the points of an order ideal defines a Gorenstein algebra whose
Hilbert function in the first half counts the members of small degree. -/
theorem exists_gorenstein_of_lowerSet [CharZero K] {O : Finset (Fin n → ℕ)} {e : ℕ} {h : ℕ → ℕ}
    (hO : IsLowerSet (O : Set (Fin n → ℕ))) (hdeg : ∀ a ∈ O, deg a ≤ e / 2)
    (hsymm : ∀ j ≤ e, h j = h (e - j)) (hzero : ∀ j, e < j → h j = 0) (h0 : h 0 = 1)
    (hcnt : ∀ l ≤ e / 2, (cnt O l : ℤ) = firstDiff h l) :
    ∃ I : Ideal (MvPolynomial (Fin (n + 1)) K), IsGorenstein I e ∧ ∀ j, hilbertFunction I j = h j := by
  classical
  have hlow : ∀ r ≤ e / 2, (low O r).card = h r := by
    intro r hr
    have h1 := sum_firstDiff h r
    rw [← Finset.sum_congr rfl fun l hl => hcnt l (by have := Finset.mem_range.1 hl; omega)] at h1
    rw [card_low]
    exact_mod_cast h1
  have hsurj : ∀ r, e / 2 ≤ r → (Pol (Fin (n + 1)) K r).map (evals K O) = ⊤ := by
    intro r hr
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_evals hO, finrank_fintype_fun_eq_card, Fintype.card_coe]
    congr 1
    ext b
    rw [mem_low, and_iff_left_iff_imp]
    exact fun hb => (hdeg b hb).trans hr
  have hrank : ∀ i j, i + j = e → finrank K
      ((Pol (Fin (n + 1)) K i).map (con.flip (pointSum K O e))) = h j := by
    intro i j hij
    rcases le_total (e / 2) j with hj | hj
    · rw [finrank_con_of_surjective hij (hsurj j hj), finrank_evals hO]
      rcases eq_or_lt_of_le hj with hj' | hj'
      · rcases Nat.lt_or_ge (e / 2) i with hi | hi
        · obtain rfl : i = j + 1 := by omega
          have h2 : low O (j + 1) = low O j := by
            ext b
            simp only [mem_low]
            exact and_congr_right fun hb => ⟨fun _ => (hdeg b hb).trans hj, fun h => by omega⟩
          rw [h2, hlow j (by omega)]
        · rw [hlow i hi, hsymm i (by omega)]
          congr 1
          omega
      · rw [hlow i (by omega), hsymm i (by omega)]
        congr 1
        omega
    · rw [← ZanelloLevelFirstHalf.rk_pol (pointSum_mem O e) le_rfl hij,
        ZanelloLevelFirstHalf.rk_comm,
        ZanelloLevelFirstHalf.rk_pol (pointSum_mem O e) le_rfl (by omega : j + i = e),
        finrank_con_of_surjective (by omega : j + i = e) (hsurj i (by omega)), finrank_evals hO,
        hlow j hj]
  have hsys : IsSystem (Submodule.span K {pointSum K O e}) e h := by
    refine ⟨?_, ?_, fun i j hij => by rw [der_span_singleton, hrank i j hij], hzero⟩
    · rw [Submodule.span_singleton_le_iff_mem]
      exact pointSum_mem O e
    · intro h1
      have h2 := hrank e 0 (by omega)
      rw [← der_span_singleton, h1, Der, Submodule.map₂_bot_right, finrank_bot, h0] at h2
      omega
  obtain ⟨I, hI, hIh⟩ := hsys.exists_level
  exact ⟨I, ⟨hI, by rw [hIh, hsymm e le_rfl, Nat.sub_self, h0]⟩, hIh⟩

/-- An order ideal can be written in as many variables as it has members of degree one. -/
theorem exists_reindex {V d : ℕ} {O : Finset (Fin V → ℕ)}
    (hO : IsLowerSet (O : Set (Fin V → ℕ))) (hd : cnt O 1 = d) :
    ∃ O' : Finset (Fin d → ℕ), IsLowerSet (O' : Set (Fin d → ℕ)) ∧ ∀ l, cnt O' l = cnt O l := by
  classical
  let s : Finset (Fin V) := {i | Pi.single i 1 ∈ O}
  have hone : ∀ m : Fin V → ℕ, deg m = 1 → ∃ i, m = Pi.single i 1 := by
    intro m hm
    obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
      by_contra! h
      simp [deg, h] at hm
    refine ⟨i, ?_⟩
    have h1 : m i + ∑ j ∈ Finset.univ.erase i, m j = 1 := by
      rw [Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      exact hm
    have h2 : ∑ j ∈ Finset.univ.erase i, m j = 0 := by omega
    funext j
    by_cases hj : j = i
    · subst hj
      rw [Pi.single_eq_same]
      omega
    · rw [Pi.single_eq_of_ne hj]
      exact Finset.sum_eq_zero_iff.1 h2 j (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)
  have hs : s.card = d := by
    rw [← hd, cnt]
    refine Finset.card_bij (fun i _ => Pi.single i 1) (fun i hi => ?_) (fun i _ j _ h => ?_)
      fun m hm => ?_
    · refine Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hi).2, ?_⟩
      simp [deg]
    · by_contra hij
      have := congrFun h i
      rw [Pi.single_eq_same, Pi.single_eq_of_ne hij] at this
      omega
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hm
      obtain ⟨i, rfl⟩ := hone m h2
      exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩, rfl⟩
  let ι := s.orderEmbOfFin hs
  have hι : ∀ i, ι i ∈ s := fun i => Finset.orderEmbOfFin_mem s hs i
  have hrange : ∀ i ∈ s, ∃ j, ι j = i := fun i hi => by
    have := Finset.range_orderEmbOfFin s hs
    have h2 : i ∈ Set.range ι := by rw [this]; exact hi
    exact h2
  have hsupp : ∀ m ∈ O, ∀ i, i ∉ s → m i = 0 := by
    intro m hm i hi
    by_contra h
    refine hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, hO (a := m) (fun j => ?_) hm⟩)
    by_cases hj : j = i
    · subst hj; rw [Pi.single_eq_same]; exact Nat.one_le_iff_ne_zero.2 h
    · rw [Pi.single_eq_of_ne hj]; exact Nat.zero_le _
  have hdeg : ∀ m ∈ O, deg (m ∘ ι) = deg m := by
    intro m hm
    have h1 : ∑ i ∈ s, m i = deg m :=
      Finset.sum_subset (Finset.subset_univ s) fun i _ hi => hsupp m hm i hi
    rw [← h1, deg]
    refine Finset.sum_bij (fun i _ => ι i) (fun i _ => hι i) (fun i _ j _ h => ι.injective h)
      (fun i hi => ?_) fun i _ => rfl
    obtain ⟨j, hj⟩ := hrange i hi
    exact ⟨j, Finset.mem_univ _, hj⟩
  have hinj : Set.InjOn (fun m : Fin V → ℕ => m ∘ ι) O := by
    intro m hm m' hm' h
    funext i
    by_cases hi : i ∈ s
    · obtain ⟨j, rfl⟩ := hrange i hi
      exact congrFun h j
    · rw [hsupp m hm i hi, hsupp m' hm' i hi]
  refine ⟨O.image fun m => m ∘ ι, ?_, fun l => ?_⟩
  · intro a b hba ha
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 ha
    let m' : Fin V → ℕ := Function.extend ι b 0
    have h1 : m' ∘ ι = b := funext fun i => ι.injective.extend_apply _ _ i
    refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨m', hO (a := m) (fun i => ?_) hm, h1⟩)
    by_cases hi : ∃ j, ι j = i
    · obtain ⟨j, rfl⟩ := hi
      exact (congrFun h1 j).trans_le (hba j)
    · change Function.extend ι b 0 i ≤ _
      rw [Function.extend_apply' _ _ _ hi]
      exact Nat.zero_le _
  · rw [cnt, cnt, Finset.filter_image, Finset.card_image_of_injOn]
    · congr 1
      refine Finset.filter_congr fun m hm => ?_
      rw [hdeg m hm]
    · exact hinj.mono fun m hm => (Finset.mem_filter.1 hm).1

/-- **Every SI-sequence that starts with `1, 4` occurs.** Over a field of characteristic zero it is
the Hilbert function of a standard graded Artinian Gorenstein algebra in four variables. -/
theorem exists_gorenstein [CharZero K] {e : ℕ} {h : ℕ → ℕ} (hh : IsSISequence e h) (h4 : h 1 = 4) :
    ∃ I : Ideal (MvPolynomial (Fin 4) K), IsGorenstein I e ∧ ∀ j, hilbertFunction I j = h j := by
  classical
  have h0 : h 0 = 1 := by
    have := hh.osequence.zero
    rw [firstDiff] at this
    exact_mod_cast this
  have he : 2 ≤ e := by
    by_contra! he
    interval_cases e
    · have := hh.eq_zero 1 (by omega)
      omega
    · have := hh.symm 1 le_rfl
      rw [Nat.sub_self] at this
      omega
  obtain ⟨-, r, O, hO, hc⟩ := isGrowthSequence_iff_isOSequence.1 hh.osequence
  have hc1 : cnt O 1 = 3 := by
    have := hc 1 (by omega)
    rw [firstDiff, h0, h4] at this
    omega
  obtain ⟨O', hO', hc'⟩ := exists_reindex hO hc1
  refine exists_gorenstein_of_lowerSet (O := low O' (e / 2)) (fun a b hba ha => ?_)
    (fun a ha => (mem_low.1 ha).2) hh.symm hh.eq_zero h0 fun l hl => ?_
  · have h1 := mem_low.1 (Finset.mem_coe.1 ha)
    exact Finset.mem_coe.2 (mem_low.2 ⟨hO' hba h1.1,
      (Finset.sum_le_sum fun i _ => hba i).trans h1.2⟩)
  · rw [← hc l hl, ← hc', cnt, cnt, low, Finset.filter_filter]
    congr 2
    refine Finset.filter_congr fun b _ => ?_
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨by omega, h⟩

end GorensteinFourSI
