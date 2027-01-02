import Conjectures.Erdos104UnitCircles.Triples
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Unit circles through points of an algebraic set, in complex form
-/

open MvPolynomial ComplexConjugate Finset

namespace Erdos104UnitCircles

lemma Admissible.sum {κ : ℕ → ℝ} {θ : ℝ} (h : Admissible κ θ) {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    ∑ i ∈ s, κ (f i) ≤ κ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h.nonneg 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    linarith [h.add (f a) (∑ i ∈ s, f i)]

/-- The irreducible factors of a nonzero polynomial, with the sum of their degrees. -/
lemma exists_factor_set {G : MvPolynomial (Fin 2) ℂ} (hG : G ≠ 0) :
    ∃ S : Finset (MvPolynomial (Fin 2) ℂ), (∀ g ∈ S, Irreducible g) ∧
      ∑ g ∈ S, g.totalDegree ≤ G.totalDegree ∧
      ∀ x : Fin 2 → ℂ, aeval x G = 0 → ∃ g ∈ S, aeval x g = 0 := by
  classical
  induction G using WfDvdMonoid.induction_on_irreducible with
  | zero => exact absurd rfl hG
  | unit u hu =>
    exact ⟨∅, by simp, by simp, fun x hx => absurd hx (hu.map (aeval x : _ →ₐ[ℂ] ℂ)).ne_zero⟩
  | mul a i ha hi ih =>
    obtain ⟨S, h1, h2, h3⟩ := ih ha
    refine ⟨insert i S, ?_, ?_, ?_⟩
    · intro g hg
      rcases Finset.mem_insert.mp hg with rfl | hg
      · exact hi
      · exact h1 g hg
    · rw [totalDegree_mul_of_isDomain hi.ne_zero ha]
      by_cases h : i ∈ S
      · rw [Finset.insert_eq_of_mem h]; omega
      · rw [Finset.sum_insert h]; omega
    · intro x hx
      rw [map_mul, mul_eq_zero] at hx
      rcases hx with hx | hx
      · exact ⟨i, Finset.mem_insert_self _ _, hx⟩
      · obtain ⟨g, hg, hx⟩ := h3 x hx
        exact ⟨g, Finset.mem_insert_of_mem hg, hx⟩

/-- The bound for finitely many points on the zero set of one polynomial. -/
theorem card_le_support {κ : ℕ → ℝ} {θ : ℝ} (hκ : Admissible κ θ) {G : MvPolynomial (Fin 2) ℂ}
    (hG : G ≠ 0) {P : Finset ℂ} (hP : ∀ p ∈ P, aeval ![p, conj p] G = 0) {T : Finset ℂ}
    (hT : ∀ c ∈ T, Spans (fun _ => P) c) :
    (#T : ℝ) ≤ κ (6 * G.totalDegree ^ 3) * (#P : ℝ) ^ θ := by
  classical
  obtain ⟨S, hS, hdeg, hzero⟩ := exists_factor_set hG
  let I := Fintype.piFinset fun _ : Fin 3 => S
  let A : (Fin 3 → MvPolynomial (Fin 2) ℂ) → Fin 3 → Finset ℂ := fun g i =>
    P.filter fun p => aeval ![p, conj p] (g i) = 0
  have hcover : T ⊆ I.biUnion fun g => T.filter (Spans (A g)) := by
    intro c hc
    obtain ⟨p, hp, h⟩ := hT c hc
    choose g hg hgz using fun i => hzero _ (hP (p i) (h i).1)
    exact Finset.mem_biUnion.mpr ⟨g, Fintype.mem_piFinset.mpr hg, Finset.mem_filter.mpr ⟨hc, p, hp,
      fun i => ⟨Finset.mem_filter.mpr ⟨(h i).1, hgz i⟩, (h i).2⟩⟩⟩
  have hn : (0 : ℝ) ≤ (#P : ℝ) ^ θ := by positivity
  have hsum : ∑ g ∈ I, 6 * ((g 0).totalDegree * (g 1).totalDegree * (g 2).totalDegree)
      ≤ 6 * G.totalDegree ^ 3 := by
    rw [← Finset.mul_sum]
    refine Nat.mul_le_mul_left _ ((le_of_eq ?_).trans (Nat.pow_le_pow_left hdeg 3))
    have := Finset.prod_univ_sum (fun _ : Fin 3 => S) fun _ g => g.totalDegree
    rw [Fin.prod_univ_three] at this
    rw [pow_three', this]
    exact Finset.sum_congr rfl fun g _ => (Fin.prod_univ_three fun i => (g i).totalDegree).symm
  calc (#T : ℝ) ≤ ∑ g ∈ I, (#(T.filter (Spans (A g))) : ℝ) := by
        exact_mod_cast (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    _ ≤ ∑ g ∈ I, κ (6 * ((g 0).totalDegree * (g 1).totalDegree * (g 2).totalDegree)) * (#P : ℝ) ^ θ := by
        refine Finset.sum_le_sum fun g hg => ?_
        have hg' := Fintype.mem_piFinset.mp hg
        exact card_le_factors hκ (fun i => Finset.filter_subset _ _) (fun i => hS _ (hg' i))
          (fun i p hp => (Finset.mem_filter.mp hp).2) fun c hc => (Finset.mem_filter.mp hc).2
    _ = (∑ g ∈ I, κ (6 * ((g 0).totalDegree * (g 1).totalDegree * (g 2).totalDegree))) * (#P : ℝ) ^ θ :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right ((hκ.sum _ _).trans (hκ.mono hsum)) hn

/-! ### The published incidence bounds -/

/-- The theorem of Raz, Sharir and de Zeeuw (Polynomials vanishing on Cartesian products: The
Elekes–Szabó theorem revisited, arXiv:1504.05012, Theorem 1.1). An irreducible polynomial `F` of degree `d` in three
complex variables that depends on each of them has at most `O(d ^ (13 / 2) * n ^ (11 / 6))` zeros on
every `n × n × n` grid, with an absolute constant, unless its zero set is locally additive. -/
def RazSharirDeZeeuw : Prop :=
  ∃ K : ℝ, ∀ F : MvPolynomial (Fin 3) ℂ, Irreducible F → (∀ i, pderiv i F ≠ 0) →
    (∀ (n : ℕ) (A : Fin 3 → Finset ℂ), (∀ i, #(A i) = n) →
      (#{x ∈ Fintype.piFinset A | eval x F = 0} : ℝ)
        ≤ K * (F.totalDegree : ℝ) ^ (13 / 2 : ℝ) * (n : ℝ) ^ (11 / 6 : ℝ)) ∨
    LocalAddition F

/-- `F` has Schwartz–Zippel power saving on complex grids. -/
def PowerSaving (F : MvPolynomial (Fin 3) ℂ) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (N : ℕ) (A : Fin 3 → Finset ℂ), 1 ≤ N → (∀ i, #(A i) = N) →
    (#{x ∈ Fintype.piFinset A | eval x F = 0} : ℝ) ≤ C * (N : ℝ) ^ (2 - c)

/-- The theorem of Solymosi and Zahl (Improved Elekes–Szabó type estimates using proximity,
arXiv:2211.13294, Theorems 1.3 and 1.4). For an irreducible polynomial in three complex variables either the improved bound holds
on all real grids, with a constant that depends only on the degree, or the polynomial does not involve
one of the variables, or it encodes an additive group structure. In the last two cases it has no
power saving on complex grids, which is the form of the last case used here. -/
def SolymosiZahl : Prop :=
  ∀ d : ℕ, ∃ K : ℝ, ∀ F : MvPolynomial (Fin 3) ℂ, Irreducible F → F.totalDegree = d →
    (∀ A : Fin 3 → Finset ℝ, #(A 0) ≤ #(A 1) → #(A 1) ≤ #(A 2) →
      (#{x ∈ Fintype.piFinset A | eval (fun i => (x i : ℂ)) F = 0} : ℝ)
        ≤ K * (((#(A 0) : ℝ) * #(A 1) * #(A 2)) ^ (4 / 7 : ℝ) + #(A 1) * (#(A 2) : ℝ) ^ (1 / 2 : ℝ))) ∨
    (∃ i, i ∉ F.vars) ∨ ¬ PowerSaving F

lemma rsz_real {K : ℝ} {F : MvPolynomial (Fin 3) ℂ}
    (h : ∀ (n : ℕ) (A : Fin 3 → Finset ℂ), (∀ i, #(A i) = n) →
      (#{x ∈ Fintype.piFinset A | eval x F = 0} : ℝ)
        ≤ K * (F.totalDegree : ℝ) ^ (13 / 2 : ℝ) * (n : ℝ) ^ (11 / 6 : ℝ)) (A : Finset ℝ) :
    (#{x ∈ Fintype.piFinset (fun _ : Fin 3 => A) | eval (fun i => (x i : ℂ)) F = 0} : ℝ)
      ≤ K * (F.totalDegree : ℝ) ^ (13 / 2 : ℝ) * (#A : ℝ) ^ (11 / 6 : ℝ) := by
  classical
  refine le_trans ?_ (h #A (fun _ => A.image ((↑) : ℝ → ℂ)) fun _ =>
    Finset.card_image_of_injective _ Complex.ofReal_injective)
  norm_cast
  refine Finset.card_le_card_of_injOn (fun x i => (x i : ℂ)) (fun x hx => ?_) fun x _ y _ h =>
    funext fun i => Complex.ofReal_injective (congrFun h i)
  obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i =>
    Finset.mem_image_of_mem _ (Fintype.mem_piFinset.mp h1 i), h2⟩

lemma sq_le_rpow (a : ℕ) {θ : ℝ} (hθ : 2 ≤ θ) : (a : ℝ) ^ 2 ≤ (a : ℝ) ^ θ := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simpa using Real.rpow_nonneg le_rfl θ
  · rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast ha) (by exact_mod_cast hθ)

/-- The first estimate gives an admissible constant that is polynomial in the degree. -/
lemma RazSharirDeZeeuw.admissible (h : RazSharirDeZeeuw) :
    ∃ K : ℝ, 0 ≤ K ∧ Admissible (fun δ => K * (δ : ℝ) ^ (13 / 2 : ℝ)) (11 / 6) := by
  obtain ⟨K, hK⟩ := h
  refine ⟨|K| + 2, by positivity, ⟨fun F hF hd hl A => ?_, fun a b => ?_, fun a => ?_, by norm_num⟩⟩
  · refine (rsz_real ((hK F hF hd).resolve_right hl) A).trans ?_
    gcongr
    linarith [le_abs_self K]
  · rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    push_cast
    exact Real.add_rpow_le_rpow_add (by positivity) (by positivity) (by norm_num)
  · have h1 := sq_le_rpow a (θ := 13 / 2) (by norm_num)
    have h2 : 0 ≤ |K| * (a : ℝ) ^ (13 / 2 : ℝ) := by positivity
    linarith

/-- The two estimates together give an admissible constant for the better exponent. -/
lemma SolymosiZahl.admissible (h : SolymosiZahl) (h' : RazSharirDeZeeuw) :
    ∃ κ : ℕ → ℝ, Admissible κ (12 / 7) := by
  obtain ⟨K', hK'⟩ := h'
  choose K hK using h
  let S : ℕ → ℝ := fun δ => ∑ i ∈ Finset.range (δ + 1), 2 * |K i|
  have hS0 : ∀ δ, 0 ≤ S δ := fun δ => Finset.sum_nonneg fun _ _ => by positivity
  have hSm : ∀ a b, S a ≤ S (a + b) := fun a b =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ => by positivity
  refine ⟨fun δ => δ * S δ + 2 * (δ : ℝ) ^ 2, ⟨fun F hF hd hl A => ?_, fun a b => ?_, fun a => ?_,
    by norm_num⟩⟩
  · have h1 := (hK' F hF hd).resolve_right hl
    have hsave : PowerSaving F := by
      refine ⟨|K'| * (F.totalDegree : ℝ) ^ (13 / 2 : ℝ) + 1, 1 / 6, by positivity, by norm_num,
        fun N A _ hA => (h1 N A hA).trans ?_⟩
      have e : (2 - 1 / 6 : ℝ) = 11 / 6 := by norm_num
      rw [e]
      gcongr
      have : K' * (F.totalDegree : ℝ) ^ (13 / 2 : ℝ) ≤ |K'| * (F.totalDegree : ℝ) ^ (13 / 2 : ℝ) := by
        gcongr; exact le_abs_self _
      linarith
    have h2 := ((hK F.totalDegree F hF rfl).resolve_right (by
      rintro (⟨i, hi⟩ | h)
      · exact hd i (pderiv_eq_zero_of_notMem_vars hi)
      · exact h hsave)) (fun _ => A) le_rfl le_rfl
    refine h2.trans ?_
    have hδ : 1 ≤ F.totalDegree := by
      refine Nat.pos_of_ne_zero fun h => hd 0 ?_
      rw [totalDegree_eq_zero_iff_eq_C] at h
      rw [h, pderiv_C]
    set n : ℝ := (#A : ℝ)
    have hn : 0 ≤ n := Nat.cast_nonneg _
    have e1 : (n * n * n) ^ (4 / 7 : ℝ) = n ^ (12 / 7 : ℝ) := by
      rw [show n * n * n = n ^ (3 : ℝ) by norm_cast; ring, ← Real.rpow_mul hn]; norm_num
    have e2 : n * n ^ (1 / 2 : ℝ) ≤ n ^ (12 / 7 : ℝ) := by
      rcases Nat.eq_zero_or_pos #A with h0 | h0
      · simp [n, h0]
      · have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr h0
        calc n * n ^ (1 / 2 : ℝ) = n ^ (1 + 1 / 2 : ℝ) := by
              rw [Real.rpow_add (by linarith), Real.rpow_one]
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    have hp : 0 ≤ n ^ (12 / 7 : ℝ) := by positivity
    have h3 : 2 * |K F.totalDegree| ≤ S F.totalDegree :=
      Finset.single_le_sum (f := fun i => 2 * |K i|) (fun _ _ => by positivity)
        (Finset.mem_range.mpr (Nat.lt_succ_self _))
    have h4 : S F.totalDegree ≤ F.totalDegree * S F.totalDegree :=
      le_mul_of_one_le_left (hS0 _) (by exact_mod_cast hδ)
    rw [e1]
    calc K F.totalDegree * (n ^ (12 / 7 : ℝ) + n * n ^ (1 / 2 : ℝ))
        ≤ |K F.totalDegree| * (n ^ (12 / 7 : ℝ) + n ^ (12 / 7 : ℝ)) :=
          mul_le_mul (le_abs_self _) (by linarith) (by positivity) (abs_nonneg _)
      _ = 2 * |K F.totalDegree| * n ^ (12 / 7 : ℝ) := by ring
      _ ≤ _ := by
        gcongr
        have : 0 ≤ 2 * (F.totalDegree : ℝ) ^ 2 := by positivity
        linarith
  · have h1 := hSm a b
    have h2 := hSm b a
    rw [add_comm b a] at h2
    have h3 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
    have h4 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
    have h5 := mul_le_mul_of_nonneg_left h1 h3
    have h6 := mul_le_mul_of_nonneg_left h2 h4
    push_cast
    nlinarith [mul_nonneg h3 h4]
  · have : 0 ≤ (a : ℝ) * S a := mul_nonneg (Nat.cast_nonneg _) (hS0 _)
    linarith

end Erdos104UnitCircles
