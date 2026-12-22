import Conjectures.JalanMoshkovitzCore
import Conjectures.JalanMoshkovitzScalar
import Conjectures.JalanMoshkovitzEncoder
import Conjectures.JalanMoshkovitzGroups
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Jalan–Moshkovitz: Constant-Bias Logarithmic-Size Expanding Subsets for Finite Abelian Groups

Complete, unconditional Lean 4 formalization of the main theorem of
`results/jalan-moshkovitz-abelian-bias/README.md` and `construction.md`
(answering Jalan–Moshkovitz, FSTTCS 2021, §1.5):

There exist absolute constants `ρ < 1` and `C > 0` such that every nontrivial finite abelian
group `H` of order `N > 1` admits a nonempty symmetric subset `S ⊆ H` of size `|S| ≤ C log N`
satisfying `|(|S|⁻¹ ∑_{s ∈ S} χ(s))| ≤ ρ` for every nontrivial character `χ` (hence `S`
generates `H`), together with the `G^n` corollary `|S| ≤ C n log |G|` and the matching
logarithmic lower bound.
-/

namespace JalanMoshkovitz

open scoped BigOperators

/-! ## 1. Helper arithmetic lemmas for phase and size bounds -/

private theorem cos_pi_div_sixteen_lt_one : Real.cos (Real.pi / 16) < 1 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hlt := Real.strictAntiOn_cos ⟨le_rfl, le_of_lt hpi⟩ ⟨by positivity, by linarith⟩
    (by positivity : 0 < Real.pi / 16)
  simpa [Real.cos_zero] using hlt

private theorem cos_pi_div_sixteen_nonneg : 0 ≤ Real.cos (Real.pi / 16) := by
  apply Real.cos_nonneg_of_mem_Icc
  have hpi : 0 < Real.pi := Real.pi_pos
  constructor <;> linarith

private theorem norm_one_add_char_of_phase {H : Type*} [AddCommGroup H]
    {χ : AddChar H ℂ} {g : H} {x : ℝ}
    (hχ : χ g = Complex.exp (2 * Real.pi * Complex.I * x))
    (hx : (1 / 16 : ℝ) ≤ phaseDist x) :
    ‖(1 : ℂ) + χ g‖ ≤ 2 * Real.cos (Real.pi / 16) := by
  rw [hχ]
  have h := norm_one_add_exp_le_of_phaseDist_ge (x := x) (τ := 1 / 16) (by norm_num) hx
  rwa [show Real.pi * (1 / 16 : ℝ) = Real.pi / 16 by ring] at h

private theorem addChar_map_sum_eq_prod {G : Type*} [AddCommGroup G]
    (χ : AddChar G ℂ) {ι : Type*} (s : Finset ι) (f : ι → G) :
    χ (∑ i ∈ s, f i) = ∏ i ∈ s, χ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

private def cbZModCastEquiv {a b : ℕ} (h : a = b) : ZMod a ≃+ ZMod b :=
  h ▸ AddEquiv.refl (ZMod a)

private theorem cbZModCastEquiv_eq_of_eq {ι : Type*} {n : ι → ℕ} {i j : ι}
    (hij : i = j) (h : n i = n j) (f : ∀ k, ZMod (n k)) :
    cbZModCastEquiv h (f i) = f j := by
  subst hij; rfl

private theorem list_sum_map_finRange (n : ℕ) (f : Fin n → ℕ) :
    ((List.finRange n).map f).sum = ∑ i : Fin n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map, Fin.sum_univ_succ]
    exact congrArg (f 0 + ·) (ih (fun i => f i.succ))

private theorem nat_mul_max_right (a b c : ℕ) : max a b * c = max (a * c) (b * c) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (Nat.mul_le_mul_right c h)]
  · rw [max_eq_left h, max_eq_left (Nat.mul_le_mul_right c h)]

private theorem char_zmod_intCast_phase {k : ℕ} {m : Fin k → ℕ} (hm : ∀ i, 2 ≤ m i)
    {χ : AddChar ((i : Fin k) → ZMod (m i)) ℂ} {c : Fin k → ℤ}
    (hχ : ∀ g : (i : Fin k) → ZMod (m i),
      χ g = Complex.exp (2 * Real.pi * Complex.I *
        ∑ i : Fin k, ((c i : ℝ) / (m i : ℝ)) * ((g i).val : ℝ)))
    (z : Fin k → ℤ) :
    χ (fun i => (z i : ZMod (m i))) =
      Complex.exp (2 * Real.pi * Complex.I *
        ∑ i : Fin k, ((c i : ℝ) / (m i : ℝ)) * (z i : ℝ)) := by
  rw [hχ]
  have hdiff : ∀ i : Fin k, ∃ q : ℤ,
      ((c i : ℝ) / (m i : ℝ)) * ((((z i : ZMod (m i)).val : ℕ) : ℝ)) =
      ((c i : ℝ) / (m i : ℝ)) * (z i : ℝ) + (q : ℝ) := by
    intro i
    have : NeZero (m i) := ⟨by have := hm i; omega⟩
    have hdvd : (m i : ℤ) ∣ (((z i : ZMod (m i)).val : ℤ) - z i) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp
    rcases hdvd with ⟨t, ht⟩
    refine ⟨c i * t, ?_⟩
    have hmi : (m i : ℝ) ≠ 0 := by have := hm i; positivity
    have htR : (((z i : ZMod (m i)).val : ℕ) : ℝ) - (z i : ℝ) = (m i : ℝ) * (t : ℝ) := by
      exact_mod_cast ht
    have hzR : (((z i : ZMod (m i)).val : ℕ) : ℝ) = (z i : ℝ) + (m i : ℝ) * (t : ℝ) := by linarith
    rw [hzR]
    push_cast
    field_simp [hmi]
  choose q hq using hdiff
  have hsum : (∑ i : Fin k, ((c i : ℝ) / (m i : ℝ)) * ((((z i : ZMod (m i)).val : ℕ) : ℝ))) =
      (∑ i : Fin k, ((c i : ℝ) / (m i : ℝ)) * (z i : ℝ)) + ((∑ i : Fin k, q i : ℤ) : ℝ) := by
    simp_rw [hq, Finset.sum_add_distrib]
    push_cast; rfl
  rw [hsum]
  push_cast
  rw [mul_add, Complex.exp_add]
  have hqsum : (∑ i : Fin k, (q i : ℂ)) = ((∑ i : Fin k, q i : ℤ) : ℂ) := (Int.cast_sum _ _).symm
  have h1 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((∑ i : Fin k, q i : ℤ) : ℂ)) = 1 := by
    rw [mul_comm]
    exact Complex.exp_int_mul_two_pi_mul_I (∑ i : Fin k, q i)
  rw [hqsum, h1, mul_one]

/-- Pure-`ℕ` bound for large cyclic factors: if `(L + 1) ^ a ≤ 2 ^ L` with `1 ≤ L`, then
    `a * (1 + Nat.clog 2 a) ≤ 3 * L`. -/
private theorem large_factor_count_mul_clog_le {a L : ℕ} (hL : 1 ≤ L)
    (hpow : (L + 1) ^ a ≤ 2 ^ L) :
    a * (1 + Nat.clog 2 a) ≤ 3 * L := by
  have ha_le_L : a ≤ L := by
    have h1 : 2 ^ a ≤ 2 ^ L := le_trans (Nat.pow_le_pow_left (by omega) a) hpow
    exact (Nat.pow_le_pow_iff_right one_lt_two).mp h1
  have hlog_pos : 1 ≤ Nat.log 2 (L + 1) := Nat.log_pos one_lt_two (by omega)
  have halog : a * Nat.log 2 (L + 1) ≤ L := by
    have h1 : 2 ^ (a * Nat.log 2 (L + 1)) ≤ 2 ^ L := by
      rw [mul_comm, pow_mul]
      exact le_trans (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) a) hpow
    exact (Nat.pow_le_pow_iff_right one_lt_two).mp h1
  have hclog_le : Nat.clog 2 a ≤ Nat.log 2 (L + 1) + 1 := by
    rcases Nat.eq_zero_or_pos a with rfl | ha_pos
    · simp
    · have h1 : Nat.clog 2 a ≤ Nat.log 2 a + 1 := by
        have hlt : a < 2 ^ (Nat.log 2 a + 1) := Nat.lt_pow_succ_log_self one_lt_two a
        exact (Nat.clog_le_iff_le_pow one_lt_two).mpr (le_of_lt hlt)
      have h2 : Nat.log 2 a ≤ Nat.log 2 (L + 1) := Nat.log_mono_right (by omega)
      omega
  nlinarith

private theorem clog_two_mul_le (x y : ℕ) (_hx : 1 ≤ x) (_hy : 1 ≤ y) :
    Nat.clog 2 (x * y) ≤ Nat.clog 2 x + Nat.clog 2 y := by
  rw [Nat.clog_le_iff_le_pow one_lt_two, pow_add]
  exact Nat.mul_le_mul (Nat.le_pow_clog one_lt_two x) (Nat.le_pow_clog one_lt_two y)

private theorem clog_pow_le (x k : ℕ) :
    Nat.clog 2 (x ^ k) ≤ k * Nat.clog 2 x := by
  rw [Nat.clog_le_iff_le_pow one_lt_two, mul_comm, pow_mul]
  exact Nat.pow_le_pow_left (Nat.le_pow_clog one_lt_two x) k

/-! ## 2. Separating list on large cyclic factors (`m i > L`) -/

/-- Mixed-radix place values `w i = ∏_{j < i} m j` and telescoping identity. -/
private def mixedRadixWeight {a : ℕ} (m : Fin a → ℕ) (i : Fin a) : ℕ :=
  ∏ j ∈ Finset.univ.filter (fun j : Fin a => j.val < i.val), m j

private theorem mixedRadixWeight_pos {a : ℕ} {m : Fin a → ℕ} (hm : ∀ i, 1 ≤ m i) (i : Fin a) :
    0 < mixedRadixWeight m i := by
  unfold mixedRadixWeight
  exact Finset.prod_pos (fun j _ => hm j)

private theorem mixedRadixWeight_dvd_of_lt {a : ℕ} (m : Fin a → ℕ) {i j : Fin a} (hij : i.val < j.val) :
    mixedRadixWeight m i * m i ∣ mixedRadixWeight m j := by
  unfold mixedRadixWeight
  set Si := Finset.univ.filter (fun t : Fin a => t.val < i.val)
  set Sj := Finset.univ.filter (fun t : Fin a => t.val < j.val)
  have hi_not : i ∉ Si := by simp [Si]
  have hsub : insert i Si ⊆ Sj := by
    intro t ht
    simp only [Finset.mem_insert, Si, Sj, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    rcases ht with rfl | ht
    · exact hij
    · omega
  rw [mul_comm, ← Finset.prod_insert hi_not]
  exact Finset.prod_dvd_prod_of_subset _ _ _ hsub

private theorem mixedRadix_sum_le :
    ∀ (a : ℕ) (m : Fin a → ℕ), (∀ i, 1 ≤ m i) →
      ∑ i : Fin a, (m i - 1) * mixedRadixWeight m i + 1 = ∏ i : Fin a, m i := by
  intro a
  induction a with
  | zero => intro _ _; simp
  | succ a ih =>
    intro m hm
    rw [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc]
    have hinit : ∀ i : Fin a,
        mixedRadixWeight m i.castSucc = mixedRadixWeight (fun j : Fin a => m j.castSucc) i := by
      intro i
      unfold mixedRadixWeight
      refine Finset.prod_bij (fun j _ => ⟨j.val, by
          have := (Finset.mem_filter.mp (by assumption : j ∈ _)).2; omega⟩) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact hj
      · intro j₁ _ j₂ _ h; exact Fin.ext (congrArg (Fin.val (n := a)) h)
      · intro j hj
        refine ⟨j.castSucc, ?_, by ext; rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact hj
      · intro j hj; rfl
    have hlast : mixedRadixWeight m (Fin.last a) = ∏ j : Fin a, m j.castSucc := by
      unfold mixedRadixWeight
      refine Finset.prod_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro j₁ _ j₂ _ h; exact Fin.ext (congrArg (Fin.val (n := a)) h)
      · intro j _
        exact ⟨j.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, by ext; rfl⟩
      · intro _ _; rfl
    have hsum_init : ∑ i : Fin a, (m i.castSucc - 1) * mixedRadixWeight m i.castSucc =
        ∑ i : Fin a, (m i.castSucc - 1) * mixedRadixWeight (fun j : Fin a => m j.castSucc) i :=
      Finset.sum_congr rfl (fun i _ => by rw [hinit i])
    rw [hsum_init, hlast]
    have hih := ih (fun j : Fin a => m j.castSucc) (fun j => hm j.castSucc)
    have hml : 1 ≤ m (Fin.last a) := hm (Fin.last a)
    set P := ∏ j : Fin a, m j.castSucc
    have hmul : (m (Fin.last a) - 1) * P + P = P * m (Fin.last a) := by
      have : (m (Fin.last a) - 1) + 1 = m (Fin.last a) := by omega
      calc
        (m (Fin.last a) - 1) * P + P = ((m (Fin.last a) - 1) + 1) * P := by ring
        _ = m (Fin.last a) * P := by rw [this]
        _ = P * m (Fin.last a) := mul_comm _ _
    omega

/-- Separating list for the large cyclic factors `m i > L` (`construction.md` §"Large cyclic factors"). -/
theorem exists_large_factors_separating_list
    {δ : ℝ} {D : ℕ} {T : ℕ → ℕ} {C : ∀ n, Fin (T n) → Fin n → ℤ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hD : 2 ≤ D)
    (hT : ∀ n, n ≤ T n ∧ T n ≤ 2 * n)
    (hEnc : ∀ {A : Type} [AddCommGroup A] (L : GroupLength A)
      (n : ℕ), 1 ≤ n → ∀ (x : Fin n → A) {τ : ℝ}, 0 < τ →
      (∃ i : Fin n, τ ≤ L.len (x i)) →
      δ * (T n : ℝ) ≤
        ((Finset.univ.filter (fun r : Fin (T n) =>
          τ / (2 * (D : ℝ)) ^ (2 * Nat.clog 2 n) ≤ L.len (matApply (C n) x r))).card : ℝ))
    {a L : ℕ} (ha : 1 ≤ a) (hL : 1 ≤ L) (m : Fin a → ℕ)
    (hm_gt : ∀ i, L < m i) (hprod_le : ∏ i : Fin a, m i ≤ 2 ^ L) :
    ∃ (G_list : List ((i : Fin a) → ZMod (m i))),
      0 < G_list.length ∧
      G_list.length ≤ 3 * max (1088 * L) (6528 * (7 + 2 * Nat.clog 2 (2 * D)) * L) ∧
      ∀ χ : AddChar ((i : Fin a) → ZMod (m i)) ℂ, χ ≠ 1 →
        (δ / 384) * (G_list.length : ℝ) ≤
          ((G_list.countP (fun g => decide (‖(1 : ℂ) + χ g‖ ≤ 2 * Real.cos (Real.pi / 16)))) : ℝ) := by
  have _ := hδ0
  have hm2 : ∀ i, 2 ≤ m i := fun i => by have := hm_gt i; omega
  -- 1. Small-total-phase list
  set M := ∏ i : Fin a, m i
  have hM2 : 2 ≤ M := by
    have h0 : 2 ≤ m ⟨0, ha⟩ := hm2 ⟨0, ha⟩
    have h1 : m ⟨0, ha⟩ ≤ M := by
      have hdvd : m ⟨0, ha⟩ ∣ M := Finset.dvd_prod_of_mem m (Finset.mem_univ _)
      have hpos : 0 < M := Finset.prod_pos (fun i _ => by have := hm2 i; omega)
      exact Nat.le_of_dvd hpos hdvd
    omega
  obtain ⟨Lu, hLu_pos, hLu_le, _, hLu_good⟩ := exists_scalar_rational_test (Q := 2 * M) (by omega)
  let mkSmall (u : ℚ) : (i : Fin a) → ZMod (m i) :=
    fun i => ((⌊(m i : ℝ) * (mixedRadixWeight m i : ℝ) * (u : ℝ) + 1 / 2⌋ : ℤ) : ZMod (m i))
  let listSmall := Lu.map mkSmall
  have hSmall_pos : 0 < listSmall.length := by simpa [listSmall] using hLu_pos
  have hSmall_len : listSmall.length ≤ 1088 * L := by
    rw [List.length_map]
    have hclog : Nat.clog 2 (2 * M) ≤ L + 1 := by
      rw [Nat.clog_le_iff_le_pow one_lt_two, pow_succ, mul_comm]
      omega
    omega
  -- 2. Large-total-phase list
  set β : ℝ := 1 / (32 * (a : ℝ) * (2 * (D : ℝ)) ^ (2 * Nat.clog 2 a))
  have hDpos : (0 : ℝ) < (D : ℝ) := by positivity
  have hβ0 : 0 < β := by positivity
  have hβ1 : β < 1 / 16 := by
    dsimp [β]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have haR : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    have hDR : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    have hpow : (1 : ℝ) ≤ (2 * (D : ℝ)) ^ (2 * Nat.clog 2 a) :=
      one_le_pow₀ (by linarith)
    nlinarith
  obtain ⟨Ls, hLs_pos, hLs_le, hLs_good⟩ := exists_scalar_int_test hβ0 hβ1
  let mkBig (r : Fin (T a)) (s : ℤ) : (i : Fin a) → ZMod (m i) :=
    fun i => ((s * C a r i : ℤ) : ZMod (m i))
  let listBig : List ((i : Fin a) → ZMod (m i)) :=
    ((List.finRange (T a)).map (fun r => Ls.map (mkBig r))).flatten
  have hTa_ge : a ≤ T a := (hT a).1
  have hTa_le : T a ≤ 2 * a := (hT a).2
  have hBig_len_eq : listBig.length = T a * Ls.length := by
    have haux : ∀ (rs : List (Fin (T a))),
        (rs.map (fun r => Ls.map (mkBig r))).flatten.length = rs.length * Ls.length := by
      intro rs
      induction rs with
      | nil => simp
      | cons r rs ih => simp [ih]; ring
    rw [haux, List.length_finRange]
  have hBig_pos : 0 < listBig.length := by rw [hBig_len_eq]; exact Nat.mul_pos (by omega) hLs_pos
  have hBig_len : listBig.length ≤ 6528 * (7 + 2 * Nat.clog 2 (2 * D)) * L := by
    have hceil_eq : Nat.ceil (2 / β) = 64 * a * (2 * D) ^ (2 * Nat.clog 2 a) := by
      have h2β : 2 / β = ((64 * a * (2 * D) ^ (2 * Nat.clog 2 a) : ℕ) : ℝ) := by
        dsimp [β]
        push_cast
        field_simp
        ring
      rw [h2β, Nat.ceil_natCast]
    have hclog_β : Nat.clog 2 (Nat.ceil (2 / β)) ≤ (7 + 2 * Nat.clog 2 (2 * D)) * (1 + Nat.clog 2 a) := by
      rw [hceil_eq]
      have h1 := clog_two_mul_le (64 * a) ((2 * D) ^ (2 * Nat.clog 2 a))
        (by omega) (Nat.pos_of_ne_zero (by positivity))
      have h2 := clog_two_mul_le 64 a (by norm_num) ha
      have h3 := clog_pow_le (2 * D) (2 * Nat.clog 2 a)
      have h64 : Nat.clog 2 64 = 6 := by decide
      nlinarith
    have hpowL : (L + 1) ^ a ≤ 2 ^ L := by
      have h1 : (L + 1) ^ a ≤ ∏ i : Fin a, m i := by
        calc
          (L + 1) ^ a = ∏ _i : Fin a, (L + 1) := by simp
          _ ≤ ∏ i : Fin a, m i := Finset.prod_le_prod (fun i _ => hm_gt i)
      exact h1.trans hprod_le
    have ha_clog := large_factor_count_mul_clog_le hL hpowL
    rw [hBig_len_eq]
    calc
      T a * Ls.length ≤ (2 * a) * (1088 * Nat.clog 2 (Nat.ceil (2 / β))) :=
        Nat.mul_le_mul hTa_le hLs_le
      _ ≤ (2 * a) * (1088 * ((7 + 2 * Nat.clog 2 (2 * D)) * (1 + Nat.clog 2 a))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hclog_β)
      _ = 2176 * (7 + 2 * Nat.clog 2 (2 * D)) * (a * (1 + Nat.clog 2 a)) := by ring
      _ ≤ 2176 * (7 + 2 * Nat.clog 2 (2 * D)) * (3 * L) :=
        Nat.mul_le_mul_left _ ha_clog
      _ = 6528 * (7 + 2 * Nat.clog 2 (2 * D)) * L := by ring
  -- 3. Balance `listSmall` and `listBig`
  refine ⟨balanceTwoLists listSmall listBig,
    balanceTwoLists_length_pos hSmall_pos hBig_pos, ?_, ?_⟩
  · have hle := balanceTwoLists_length_le hSmall_pos hBig_pos
    have hmax : max listSmall.length listBig.length ≤
        max (1088 * L) (6528 * (7 + 2 * Nat.clog 2 (2 * D)) * L) :=
      max_le_max hSmall_len hBig_len
    omega
  · intro χ hχ
    obtain ⟨c, hc_bds, hc_ne_iff, hχ_eq⟩ := exists_centered_char_coords hm2 χ
    let θ : Fin a → ℝ := fun i => (c i : ℝ) / (m i : ℝ)
    let pred : ((i : Fin a) → ZMod (m i)) → Bool :=
      fun g => decide (‖(1 : ℂ) + χ g‖ ≤ 2 * Real.cos (Real.pi / 16))
    by_cases htot : ∑ i : Fin a, |θ i| ≤ 1 / 4
    · -- Case A: small total phase → use `listSmall`
      set K : ℤ := ∑ i : Fin a, c i * (mixedRadixWeight m i : ℤ)
      have hKne : K ≠ 0 := by
        obtain ⟨i₁, hi₁⟩ := hc_ne_iff.mp hχ
        have hex : ∃ n : ℕ, ∃ hn : n < a, c ⟨n, hn⟩ ≠ 0 := ⟨i₁.val, i₁.isLt, hi₁⟩
        classical
        set n₀ := Nat.find hex
        have hn₀_spec := Nat.find_spec hex
        rcases hn₀_spec with ⟨hn₀_lt, hcn₀⟩
        let i₀ : Fin a := ⟨n₀, hn₀_lt⟩
        have hlt_zero : ∀ j : Fin a, j.val < i₀.val → c j = 0 := by
          intro j hj
          by_contra hne
          exact Nat.find_min hex hj ⟨j.isLt, hne⟩
        intro hK0
        -- Split K into j < i₀ (0), j = i₀ (c i₀ * w i₀), and j > i₀ (divisible by w i₀ * m i₀)
        have hdvd_tail : (mixedRadixWeight m i₀ : ℤ) * (m i₀ : ℤ) ∣
            ∑ j ∈ Finset.univ.filter (fun j : Fin a => i₀.val < j.val),
              c j * (mixedRadixWeight m j : ℤ) := by
          apply Finset.dvd_sum
          intro j hj
          have hij : i₀.val < j.val := (Finset.mem_filter.mp hj).2
          have hd : (mixedRadixWeight m i₀ : ℤ) * (m i₀ : ℤ) ∣ (mixedRadixWeight m j : ℤ) := by
            exact_mod_cast mixedRadixWeight_dvd_of_lt m hij
          exact dvd_mul_of_dvd_right hd (c j)
        have hKsplit : K = c i₀ * (mixedRadixWeight m i₀ : ℤ) +
            ∑ j ∈ Finset.univ.filter (fun j : Fin a => i₀.val < j.val),
              c j * (mixedRadixWeight m j : ℤ) := by
          dsimp [K]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
          congr 1
          rw [← Finset.sum_subset (s₁ := Finset.univ.filter (fun j : Fin a => i₀.val < j.val))
            (s₂ := Finset.univ.erase i₀)]
          · intro j hj
            rw [Finset.mem_erase]
            refine ⟨fun h => by rw [h] at hj; simp at hj, Finset.mem_univ _⟩
          · intro j hj hnot
            rw [Finset.mem_erase] at hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
            have hlt : j.val < i₀.val := by
              have : j.val ≠ i₀.val := fun h => hj.1 (Fin.ext h)
              omega
            simp [hlt_zero j hlt]
        have hdvd_i0 : (mixedRadixWeight m i₀ : ℤ) * (m i₀ : ℤ) ∣
            c i₀ * (mixedRadixWeight m i₀ : ℤ) := by
          have hsum0 : c i₀ * (mixedRadixWeight m i₀ : ℤ) =
              -(∑ j ∈ Finset.univ.filter (fun j : Fin a => i₀.val < j.val),
                c j * (mixedRadixWeight m j : ℤ)) := by linarith
          rw [hsum0]
          exact dvd_neg.mpr hdvd_tail
        have hmi_dvd_c : (m i₀ : ℤ) ∣ c i₀ := by
          rcases hdvd_i0 with ⟨t, ht⟩
          have hwpos : (mixedRadixWeight m i₀ : ℤ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.ne_of_gt (mixedRadixWeight_pos (fun i => by have := hm2 i; omega) i₀))
          refine ⟨t, ?_⟩
          have h1 : (c i₀) * (mixedRadixWeight m i₀ : ℤ) =
              ((m i₀ : ℤ) * t) * (mixedRadixWeight m i₀ : ℤ) := by linarith
          exact mul_right_cancel₀ hwpos h1
        rcases hmi_dvd_c with ⟨t, ht⟩
        have ⟨hlo, hhi⟩ := hc_bds i₀
        have ht0 : t = 0 := by
          have hmpos : (0 : ℤ) < (m i₀ : ℤ) := by have := hm2 i₀; omega
          nlinarith
        exact hcn₀ (by rw [ht, ht0, mul_zero])
      have hK_le : 2 * K.natAbs ≤ 2 * M := by
        have hK_abs : (K.natAbs : ℤ) ≤ (M : ℤ) - 1 := by
          have h1 : |K| ≤ ∑ i : Fin a, |c i * (mixedRadixWeight m i : ℤ)| :=
            Finset.abs_sum_le_sum_abs _ _
          have h2 : ∑ i : Fin a, |c i * (mixedRadixWeight m i : ℤ)| ≤
              ∑ i : Fin a, ((m i - 1 : ℕ) : ℤ) * (mixedRadixWeight m i : ℤ) := by
            apply Finset.sum_le_sum; intro i _
            rw [abs_mul, show |(mixedRadixWeight m i : ℤ)| = (mixedRadixWeight m i : ℤ) from
              abs_of_nonneg (Nat.cast_nonneg _)]
            have ⟨hlo, hhi⟩ := hc_bds i
            have hmi2 := hm2 i
            have habs : |c i| ≤ ((m i - 1 : ℕ) : ℤ) := by
              rw [abs_le]; omega
            exact mul_le_mul_of_nonneg_right habs (Nat.cast_nonneg _)
          have h3 : (∑ i : Fin a, ((m i - 1 : ℕ) : ℤ) * (mixedRadixWeight m i : ℤ)) + 1 = (M : ℤ) := by
            exact_mod_cast mixedRadix_sum_le a m (fun i => by have := hm2 i; omega)
          have hnat : (K.natAbs : ℤ) = |K| := (Int.abs_eq_natAbs K).symm
          linarith
        omega
      have hgood := hLu_good K hKne hK_le
      have hsmall_hits : listSmall.length ≤ 64 * listSmall.countP pred := by
        rw [List.length_map, List.countP_map]
        refine hgood.trans (Nat.mul_le_mul_left 64 ?_)
        apply List.countP_mono_left
        intro u _ hu
        simp only [Function.comp_apply, pred, decide_eq_true_eq] at hu ⊢
        let z : Fin a → ℤ := fun i => ⌊(m i : ℝ) * (mixedRadixWeight m i : ℝ) * (u : ℝ) + 1 / 2⌋
        have hchar_val := char_zmod_intCast_phase hm2 hχ_eq z
        have hphase_err : |(∑ i : Fin a, θ i * (z i : ℝ)) - (K : ℝ) * (u : ℝ)| ≤ 1 / 8 := by
          have hKu : (K : ℝ) * (u : ℝ) = ∑ i : Fin a, θ i * ((m i : ℝ) * (mixedRadixWeight m i : ℝ) * (u : ℝ)) := by
            dsimp [K, θ]; push_cast; rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro i _
            have hmi : (m i : ℝ) ≠ 0 := by have := hm2 i; positivity
            field_simp [hmi]
          rw [hKu, ← Finset.sum_sub_distrib]
          calc
            |∑ i : Fin a, (θ i * (z i : ℝ) - θ i * ((m i : ℝ) * (mixedRadixWeight m i : ℝ) * (u : ℝ)))|
                ≤ ∑ i : Fin a, |θ i * ((z i : ℝ) - (m i : ℝ) * (mixedRadixWeight m i : ℝ) * (u : ℝ))| := by
                  have hrew : ∀ i, θ i * (z i : ℝ) - θ i * ((m i : ℝ) * (mixedRadixWeight m i : ℝ) * (u : ℝ)) =
                      θ i * ((z i : ℝ) - (m i : ℝ) * (mixedRadixWeight m i : ℝ) * (u : ℝ)) := fun _ => by ring
                  simp_rw [hrew]; exact Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ i : Fin a, |θ i| * (1 / 2) := by
                  apply Finset.sum_le_sum; intro i _
                  rw [abs_mul]
                  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
                  have h1 : (z i : ℝ) ≤ (m i : ℝ) * (mixedRadixWeight m i : ℝ) * (u : ℝ) + 1 / 2 :=
                    Int.floor_le _
                  have h2 : (m i : ℝ) * (mixedRadixWeight m i : ℝ) * (u : ℝ) + 1 / 2 < (z i : ℝ) + 1 :=
                    Int.lt_floor_add_one _
                  rw [abs_le]; constructor <;> linarith
            _ = (∑ i : Fin a, |θ i|) * (1 / 2) := (Finset.sum_mul _ _ _).symm
            _ ≤ (1 / 4) * (1 / 2) := by linarith
            _ = 1 / 8 := by norm_num
        have hpd_ge : (1 / 16 : ℝ) ≤ phaseDist (∑ i : Fin a, θ i * (z i : ℝ)) := by
          have htri := phaseDist_add_le (∑ i : Fin a, θ i * (z i : ℝ))
            ((K : ℝ) * (u : ℝ) - ∑ i : Fin a, θ i * (z i : ℝ))
          rw [add_sub_cancel] at htri
          have hdiff_pd : phaseDist ((K : ℝ) * (u : ℝ) - ∑ i : Fin a, θ i * (z i : ℝ)) ≤ 1 / 8 := by
            have h1 := phaseDist_le_abs_sub_int ((K : ℝ) * (u : ℝ) - ∑ i : Fin a, θ i * (z i : ℝ)) 0
            simp only [Int.cast_zero, sub_zero] at h1
            rw [abs_sub_comm] at h1
            exact h1.trans hphase_err
          linarith
        exact norm_one_add_char_of_phase hchar_val hpd_ge
      have hsmall_frac : (δ / 128) * (listSmall.length : ℝ) ≤ (listSmall.countP pred : ℝ) := by
        have hR : (listSmall.length : ℝ) ≤ 64 * (listSmall.countP pred : ℝ) := by exact_mod_cast hsmall_hits
        nlinarith
      have hbal := balanceTwoLists_countP_left pred hSmall_pos hBig_pos hsmall_frac
      simpa only [show δ / 128 / 3 = δ / 384 by ring] using hbal
    · -- Case B: large total phase → use encoder + integer scalar test (`listBig`)
      push Not at htot
      have hex_big : ∃ i : Fin a, 1 / (4 * (a : ℝ)) ≤ phaseDist (θ i) := by
        by_contra hnone
        push Not at hnone
        have hle : ∑ i : Fin a, |θ i| ≤ 1 / 4 := by
          have hpt : ∀ i : Fin a, |θ i| ≤ 1 / (4 * (a : ℝ)) := by
            intro i
            have habs_le : |θ i| ≤ 1 / 2 := by
              have ⟨h1, h2⟩ := hc_bds i
              have hmi : (0 : ℝ) < (m i : ℝ) := by have := hm2 i; positivity
              have h1R : -(m i : ℝ) < 2 * (c i : ℝ) := by exact_mod_cast h1
              have h2R : 2 * (c i : ℝ) ≤ (m i : ℝ) := by exact_mod_cast h2
              dsimp [θ]; rw [abs_div, abs_of_pos hmi, div_le_iff₀ hmi, abs_le]
              constructor <;> linarith
            rw [← phaseDist_of_abs_le_half habs_le]
            exact le_of_lt (hnone i)
          calc
            ∑ i : Fin a, |θ i| ≤ ∑ _i : Fin a, (1 / (4 * (a : ℝ))) := Finset.sum_le_sum (fun i _ => hpt i)
            _ = (a : ℝ) * (1 / (4 * (a : ℝ))) := by simp
            _ = 1 / 4 := by field_simp [show (a : ℝ) ≠ 0 by positivity]
        linarith
      have hEnc_res := hEnc GroupLength.circle a ha θ (by positivity : (0 : ℝ) < 1 / (4 * (a : ℝ))) hex_big
      set GoodRows := Finset.univ.filter (fun r : Fin (T a) =>
        (1 / (4 * (a : ℝ))) / (2 * (D : ℝ)) ^ (2 * Nat.clog 2 a) ≤ phaseDist (matApply (C a) θ r))
      have hGoodRows_ge : δ * (T a : ℝ) ≤ (GoodRows.card : ℝ) := hEnc_res
      have hcount_big : GoodRows.card * Ls.length ≤ 128 * listBig.countP pred := by
        have hflat_count : listBig.countP pred =
            ∑ r : Fin (T a), (Ls.map (mkBig r)).countP pred := by
          have haux : ∀ (rs : List (Fin (T a))),
              (rs.map (fun r => Ls.map (mkBig r))).flatten.countP pred =
              (rs.map (fun r => (Ls.map (mkBig r)).countP pred)).sum := by
            intro rs
            induction rs with
            | nil => simp
            | cons r rs ih => simp [List.countP_append, ih]
          rw [haux, list_sum_map_finRange]
        rw [hflat_count, Finset.mul_sum]
        have hrow_good : ∀ r ∈ GoodRows, Ls.length ≤ 128 * (Ls.map (mkBig r)).countP pred := by
          intro r hr
          have hpd_r : β ≤ phaseDist (matApply (C a) θ r) := by
            have h1 := (Finset.mem_filter.mp hr).2
            have hβ_le : β ≤ (1 / (4 * (a : ℝ))) / (2 * (D : ℝ)) ^ (2 * Nat.clog 2 a) := by
              dsimp [β]
              rw [div_div]
              apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
              have hpos : 0 < (a : ℝ) * (2 * (D : ℝ)) ^ (2 * Nat.clog 2 a) := by positivity
              nlinarith
            exact hβ_le.trans h1
          have hs_good := hLs_good (matApply (C a) θ r) hpd_r
          rw [List.countP_map]
          refine hs_good.trans (Nat.mul_le_mul_left 128 ?_)
          apply List.countP_mono_left
          intro s _ hs
          simp only [Function.comp_apply, pred, decide_eq_true_eq] at hs ⊢
          have hchar_val := char_zmod_intCast_phase hm2 hχ_eq (fun i => s * C a r i)
          have hphase_eq : ∑ i : Fin a, ((c i : ℝ) / (m i : ℝ)) * ((s * C a r i : ℤ) : ℝ) =
              (s : ℝ) * matApply (C a) θ r := by
            unfold matApply
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro i _
            simp only [θ, zsmul_eq_mul, Int.cast_mul]; ring
          rw [hphase_eq] at hchar_val
          exact norm_one_add_char_of_phase hchar_val hs
        calc
          GoodRows.card * Ls.length = ∑ _r ∈ GoodRows, Ls.length := by simp
          _ ≤ ∑ r ∈ GoodRows, 128 * (Ls.map (mkBig r)).countP pred := Finset.sum_le_sum hrow_good
          _ ≤ ∑ r : Fin (T a), 128 * (Ls.map (mkBig r)).countP pred :=
              Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      have hbig_frac : (δ / 128) * (listBig.length : ℝ) ≤ (listBig.countP pred : ℝ) := by
        have h1 : (GoodRows.card : ℝ) * (Ls.length : ℝ) ≤ 128 * (listBig.countP pred : ℝ) := by
          exact_mod_cast hcount_big
        have hlenR : (listBig.length : ℝ) = (T a : ℝ) * (Ls.length : ℝ) := by exact_mod_cast hBig_len_eq
        rw [hlenR]
        have hLsR : (0 : ℝ) ≤ (Ls.length : ℝ) := Nat.cast_nonneg _
        nlinarith
      have hbal := balanceTwoLists_countP_right pred hSmall_pos hBig_pos hbig_frac
      simpa only [show δ / 128 / 3 = δ / 384 by ring] using hbal

/-! ## 3. Separating list on small cyclic factors (`m i ≤ L`) -/

/-- For any nontrivial character `ψ` of a finite abelian group `B`, at least `1/4` of the
    elements `v : B` satisfy `‖1 + ψ v‖ ≤ 2 cos(π/16)` (`construction.md`). -/
private theorem char_good_count_ge_quarter {B : Type*} [AddCommGroup B] [Fintype B]
    (ψ : AddChar B ℂ) (hψ : ψ ≠ 1) :
    (Fintype.card B : ℝ) ≤
      4 * ((Finset.univ.filter (fun v : B => ‖(1 : ℂ) + ψ v‖ ≤ 2 * Real.cos (Real.pi / 16))).card : ℝ) := by
  classical
  obtain ⟨k, m, hm2, _, ⟨e⟩⟩ := exists_invariant_factor_equiv B
  let ψ' : AddChar ((i : Fin k) → ZMod (m i)) ℂ := ψ.compAddMonoidHom e.symm.toAddMonoidHom
  have hψ'_ne : ψ' ≠ 1 := by
    intro h1; apply hψ; ext v
    have := congrArg (fun f : AddChar _ ℂ => f (e v)) h1
    simpa [ψ'] using this
  obtain ⟨c, hc_bds, hc_ne_iff, hψ'_eq⟩ := exists_centered_char_coords hm2 ψ'
  obtain ⟨i₀, hi₀⟩ := hc_ne_iff.mp hψ'_ne
  have : ∀ i, NeZero (m i) := fun i => ⟨by have := hm2 i; omega⟩
  -- For any fixed values on coordinates `≠ i₀`, vary coordinate `i₀ ∈ ZMod (m i₀)`!
  -- Wait: on coordinate `i₀`, `g i₀ ↦ (c i₀ / m i₀) * g i₀` hits every residue multiple of `g = gcd(|c i₀|, m i₀)`,
  -- which is a cyclic subgroup of `ZMod (m i₀)` of order `d = m i₀ / gcd(|c i₀|, m i₀) ≥ 2`!
  set g₀ := Nat.gcd (c i₀).natAbs (m i₀)
  set d := m i₀ / g₀
  have hm0_pos : 0 < m i₀ := by have := hm2 i₀; omega
  have hc0_pos : 0 < (c i₀).natAbs := Int.natAbs_pos.mpr hi₀
  have hc0_lt : (c i₀).natAbs < m i₀ := by
    have ⟨h1, h2⟩ := hc_bds i₀
    have h2a : 2 * ((c i₀).natAbs : ℤ) ≤ (m i₀ : ℤ) := by
      rcases Int.natAbs_eq (c i₀) with h | h <;> omega
    have hmi2 := hm2 i₀
    omega
  have hg0_pos : 0 < g₀ := Nat.gcd_pos_of_pos_right _ hm0_pos
  have hg0_lt : g₀ < m i₀ := by
    have hle : g₀ ≤ (c i₀).natAbs := Nat.gcd_le_left _ hc0_pos
    omega
  have hd_mul : d * g₀ = m i₀ := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hd2 : 2 ≤ d := by
    by_contra hlt
    have hd_le1 : d ≤ 1 := Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)
    have hle : d * g₀ ≤ 1 * g₀ := Nat.mul_le_mul_right g₀ hd_le1
    rw [hd_mul, one_mul] at hle
    exact absurd hle (not_le_of_gt hg0_lt)
  -- For ANY shift `α : ℝ`, among `r ∈ Fin d`, at least `d / 4` satisfy `phaseDist (α + r / d) ≥ 1 / 16`!
  have hshift_quarter : ∀ α : ℝ,
      d ≤ 4 * (Finset.univ.filter (fun r : Fin d => (1 / 16 : ℝ) ≤ phaseDist (α + (r.val : ℝ) / (d : ℝ)))).card := by
    intro α
    -- Bad `r : Fin d` have `phaseDist (α + r / d) < 1 / 16`, i.e., `α + r / d` lies in an open interval
    -- of length `1 / 8` mod `1`. Wait: for any two bad `r₁, r₂`, `phaseDist ((r₁ - r₂) / d) < 1 / 8`,
    -- so at most `⌊d / 8⌋ * 2 + 1` values of `r` can be bad! Even simpler: let `n₀ = ⌊-α * d⌋` (or pick
    -- any bad `r₀`); every bad `r` satisfies `phaseDist ((r - r₀) / d) < 1 / 8`!
    set Bad := Finset.univ.filter (fun r : Fin d => phaseDist (α + (r.val : ℝ) / (d : ℝ)) < 1 / 16)
    have hBad_card : 4 * Bad.card ≤ 3 * d := by
      by_cases hne : Bad.Nonempty
      · obtain ⟨r₀, hr₀⟩ := hne
        have hr₀_lt : phaseDist (α + (r₀.val : ℝ) / (d : ℝ)) < 1 / 16 := (Finset.mem_filter.mp hr₀).2
        have hBad_sub : Bad ⊆ Finset.univ.filter (fun r : Fin d =>
            phaseDist (((r.val : ℝ) - (r₀.val : ℝ)) / (d : ℝ)) < 1 / 8) := by
          intro r hr
          rw [Finset.mem_filter] at hr ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          have hrew : ((r.val : ℝ) - (r₀.val : ℝ)) / (d : ℝ) =
              (α + (r.val : ℝ) / (d : ℝ)) + (-(α + (r₀.val : ℝ) / (d : ℝ))) := by ring
          rw [hrew]
          have htri := phaseDist_add_le (α + (r.val : ℝ) / (d : ℝ)) (-(α + (r₀.val : ℝ) / (d : ℝ)))
          rw [phaseDist_neg] at htri
          linarith [hr.2]
        -- Shift mod d: count `t : Fin d` with `phaseDist (t / d) < 1 / 8`, i.e. `8 * t < d ∨ 8 * (d - t) < d`.
        have hshift_eq : (Finset.univ.filter (fun r : Fin d =>
            phaseDist (((r.val : ℝ) - (r₀.val : ℝ)) / (d : ℝ)) < 1 / 8)).card =
            (Finset.univ.filter (fun t : Fin d => phaseDist ((t.val : ℝ) / (d : ℝ)) < 1 / 8)).card := by
          have : NeZero d := ⟨by omega⟩
          let shift : Fin d ≃ Fin d :=
            { toFun := fun r => ⟨(r.val + d - r₀.val) % d, Nat.mod_lt _ (by omega)⟩
              invFun := fun t => ⟨(t.val + r₀.val) % d, Nat.mod_lt _ (by omega)⟩
              left_inv := fun r => by
                ext; dsimp
                have hr := r.isLt; have hr0 := r₀.isLt
                have : (r.val + d - r₀.val + r₀.val) % d = r.val := by
                  rw [show r.val + d - r₀.val + r₀.val = r.val + d by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
                rwa [Nat.mod_add_mod]
              right_inv := fun t => by
                ext; dsimp
                have ht := t.isLt; have hr0 := r₀.isLt
                have h1 : ((t.val + r₀.val) % d + d - r₀.val) % d = t.val := by
                  have hlt_add : t.val + r₀.val < 2 * d := by omega
                  by_cases h : t.val + r₀.val < d
                  · rw [Nat.mod_eq_of_lt h, show t.val + r₀.val + d - r₀.val = t.val + d by omega,
                      Nat.add_mod_right, Nat.mod_eq_of_lt ht]
                  · have hmod : (t.val + r₀.val) % d = t.val + r₀.val - d := by
                      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
                    rw [hmod, show t.val + r₀.val - d + d - r₀.val = t.val by omega, Nat.mod_eq_of_lt ht]
                exact h1 }
          refine Finset.card_bij (fun r _ => shift r) ?_ ?_ ?_
          · intro r hr
            rw [Finset.mem_filter] at hr ⊢
            refine ⟨Finset.mem_univ _, ?_⟩
            have hdR : (d : ℝ) ≠ 0 := by positivity
            have hrel : ∃ q : ℤ, ((shift r).val : ℝ) / (d : ℝ) =
                ((r.val : ℝ) - (r₀.val : ℝ)) / (d : ℝ) + (q : ℝ) := by
              set qnat : ℕ := (r.val + d - r₀.val) / d
              refine ⟨1 - (qnat : ℤ), ?_⟩
              have hnat : (r.val + d - r₀.val) % d + d * qnat + r₀.val = r.val + d := by
                have hr0 := r₀.isLt
                have hdiv := Nat.div_add_mod (r.val + d - r₀.val) d
                dsimp [qnat]; omega
              have hR : (((r.val + d - r₀.val) % d : ℕ) : ℝ) +
                  (d : ℝ) * (qnat : ℝ) + (r₀.val : ℝ) =
                  (r.val : ℝ) + (d : ℝ) := by exact_mod_cast hnat
              dsimp [shift]
              push_cast
              field_simp [hdR]
              linarith
            rcases hrel with ⟨q, hq⟩
            rw [hq, phaseDist_add_int]
            exact hr.2
          · intro r₁ _ r₂ _ h; exact shift.injective h
          · intro t ht
            refine ⟨shift.symm t, ?_, shift.apply_symm_apply t⟩
            rw [Finset.mem_filter] at ht ⊢
            refine ⟨Finset.mem_univ _, ?_⟩
            have hdR : (d : ℝ) ≠ 0 := by positivity
            have hrel : ∃ q : ℤ, (((shift.symm t).val : ℝ) - (r₀.val : ℝ)) / (d : ℝ) =
                (t.val : ℝ) / (d : ℝ) + (q : ℝ) := by
              set qnat : ℕ := (t.val + r₀.val) / d
              refine ⟨-(qnat : ℤ), ?_⟩
              have hnat : (t.val + r₀.val) % d + d * qnat = t.val + r₀.val := by
                have hdiv := Nat.div_add_mod (t.val + r₀.val) d
                dsimp [qnat]; omega
              have hR : (((t.val + r₀.val) % d : ℕ) : ℝ) +
                  (d : ℝ) * (qnat : ℝ) =
                  (t.val : ℝ) + (r₀.val : ℝ) := by exact_mod_cast hnat
              dsimp [shift]; push_cast; field_simp [hdR]; linarith
            rcases hrel with ⟨q, hq⟩
            rw [hq, phaseDist_add_int]
            exact ht.2
        -- Count `t : Fin d` with `phaseDist (t / d) < 1 / 8`: `t < (d + 7) / 8` or `t > (7 * d) / 8`!
        have hbad0 : 4 * (Finset.univ.filter (fun t : Fin d =>
            phaseDist ((t.val : ℝ) / (d : ℝ)) < 1 / 8)).card ≤ 3 * d := by
          have hsub_nat : (Finset.univ.filter (fun t : Fin d =>
              phaseDist ((t.val : ℝ) / (d : ℝ)) < 1 / 8)).image Fin.val ⊆
              Finset.range ((d + 7) / 8) ∪ Finset.Ico (d - (d - 1) / 8) d := by
            intro n hn
            rcases Finset.mem_image.mp hn with ⟨t, ht, rfl⟩
            have hpd := (Finset.mem_filter.mp ht).2
            have hdR : (0 : ℝ) < (d : ℝ) := by positivity
            rw [phaseDist_eq_min_of_mem_Icc (by positivity)
              (by rw [div_le_one hdR]; exact_mod_cast le_of_lt t.isLt), min_lt_iff] at hpd
            rw [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
            rcases hpd with h1 | h2
            · left
              rw [div_lt_div_iff₀ hdR (by norm_num)] at h1
              have hnat : t.val * 8 < 1 * d := by exact_mod_cast h1
              omega
            · right
              have h2' : 7 / 8 < (t.val : ℝ) / (d : ℝ) := by linarith
              rw [div_lt_div_iff₀ (by norm_num) hdR] at h2'
              have hnat : 7 * d < t.val * 8 := by exact_mod_cast h2'
              exact ⟨by omega, t.isLt⟩
          have hcard := Finset.card_le_card hsub_nat
          rw [Finset.card_image_of_injective _ Fin.val_injective] at hcard
          have hunion := Finset.card_union_le (Finset.range ((d + 7) / 8)) (Finset.Ico (d - (d - 1) / 8) d)
          rw [Finset.card_range, Nat.card_Ico] at hunion
          omega
        have hle := Finset.card_le_card hBad_sub
        rw [hshift_eq] at hle
        omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
    have hcomp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin d)))
      (p := fun r : Fin d => (1 / 16 : ℝ) ≤ phaseDist (α + (r.val : ℝ) / (d : ℝ)))
    have hnot_eq : Finset.univ.filter (fun r : Fin d =>
        ¬ (1 / 16 : ℝ) ≤ phaseDist (α + (r.val : ℝ) / (d : ℝ))) = Bad := by
      ext r; simp [Bad]
    rw [hnot_eq, Finset.card_univ, Fintype.card_fin] at hcomp
    omega
  -- Now transfer to `Π i, ZMod (m i)` by fibering over the other coordinates and varying `g i₀`!
  -- Each fiber over `g_rest` has `m i₀ = d * g₀` values of `g i₀`, and `c i₀ * g i₀ / m i₀ mod 1` hits
  -- each `r / d` (`r ∈ Fin d`) EXACTLY `g₀` times!
  have hpi_good : Fintype.card ((i : Fin k) → ZMod (m i)) ≤
      4 * (Finset.univ.filter (fun g : (i : Fin k) → ZMod (m i) =>
        ‖(1 : ℂ) + ψ' g‖ ≤ 2 * Real.cos (Real.pi / 16))).card := by
    -- Split `g` into `(g_rest, x)` where `x = g i₀ : ZMod (m i₀)`
    let eCoord : ((i : Fin k) → ZMod (m i)) ≃
        ((i : {i : Fin k // i ≠ i₀}) → ZMod (m i.1)) × ZMod (m i₀) :=
      { toFun := fun g => (fun i => g i.1, g i₀)
        invFun := fun p i => if h : i = i₀ then h ▸ p.2 else p.1 ⟨i, h⟩
        left_inv := fun g => by
          funext i; by_cases h : i = i₀
          · subst h; simp
          · simp [h]
        right_inv := fun ⟨r, x⟩ => by
          ext i
          · simp [i.2]
          · simp }
    -- On each fixed `r : Rest`, show `m i₀ ≤ 4 * |{x : ZMod (m i₀) | ‖1 + ψ'(eCoord.symm (r, x))‖ ≤ 2 cos(π/16)}|`!
    have hfiber : ∀ r : (i : {i : Fin k // i ≠ i₀}) → ZMod (m i.1),
        m i₀ ≤ 4 * (Finset.univ.filter (fun x : ZMod (m i₀) =>
          ‖(1 : ℂ) + ψ' (eCoord.symm (r, x))‖ ≤ 2 * Real.cos (Real.pi / 16))).card := by
      intro r
      set α : ℝ := ∑ i : Fin k, if i = i₀ then 0 else ((c i : ℝ) / (m i : ℝ)) * (((eCoord.symm (r, 0) i).val : ℕ) : ℝ)
      -- Show `c i₀ / m i₀ = u / d` where `gcd(|u|, d) = 1`, so `x ↦ (c i₀ * x / m i₀) mod 1` hits each `t/d` (`t ∈ Fin d`) `g₀` times!
      set uZ : ℤ := c i₀ / (g₀ : ℤ)
      have huZ_mul : uZ * (g₀ : ℤ) = c i₀ :=
        Int.ediv_mul_cancel (Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left (c i₀).natAbs (m i₀)))
      have hcop_ud : Nat.Coprime uZ.natAbs d := by
        have h1 : Nat.Coprime ((c i₀).natAbs / g₀) (m i₀ / g₀) := Nat.coprime_div_gcd_div_gcd hg0_pos
        have h2 : uZ.natAbs = (c i₀).natAbs / g₀ := by
          have : uZ.natAbs * g₀ = (c i₀).natAbs := by
            have := congrArg Int.natAbs huZ_mul
            simpa [Int.natAbs_mul] using this
          have hdiv := Nat.div_mul_cancel (Nat.gcd_dvd_left (c i₀).natAbs (m i₀))
          nlinarith
        rwa [h2]
      have : NeZero d := ⟨by omega⟩
      -- Map `x : ZMod (m i₀)` to `((uZ : ZMod d) * (ZMod.castHom (hdvd_d) (ZMod d) x)) : ZMod d`!
      have hd_dvd : d ∣ m i₀ := ⟨g₀, hd_mul.symm⟩
      let proj : ZMod (m i₀) → ZMod d := fun x => (uZ : ZMod d) * ZMod.castHom hd_dvd (ZMod d) x
      have hproj_card : ∀ t : Fin d, (Finset.univ.filter (fun x : ZMod (m i₀) => (proj x).val = t.val)).card = g₀ := by
        intro t
        have hunit : IsUnit (uZ : ZMod d) := by
          rw [← ZMod.natCast_zmod_val (uZ : ZMod d), ZMod.isUnit_iff_coprime]
          have hgcd1 : Int.gcd uZ d = 1 := hcop_ud
          have hdvd_diff : (d : ℤ) ∣ (((uZ : ZMod d).val : ℤ) - uZ) := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp
          rcases hdvd_diff with ⟨q, hq⟩
          have heq : ((uZ : ZMod d).val : ℤ) = uZ + (d : ℤ) * q := by linarith
          have hg : Nat.gcd ((uZ : ZMod d).val) d = 1 := by
            have h1 : Int.gcd ((uZ : ZMod d).val : ℤ) d = Int.gcd (uZ + (d : ℤ) * q) d := by rw [heq]
            have h2 : Int.gcd (uZ + (d : ℤ) * q) d = Int.gcd uZ d := by
              rw [Int.gcd_comm (uZ + (d : ℤ) * q), Int.gcd_comm uZ, add_comm]
              exact Int.gcd_mul_left_add_right (d : ℤ) uZ q
            have h3 : Int.gcd ((uZ : ZMod d).val : ℤ) d = Nat.gcd ((uZ : ZMod d).val) d := rfl
            omega
          exact hg
        let uUnit : (ZMod d)ˣ := hunit.unit
        let t' : ZMod d := uUnit⁻¹ * (t.val : ZMod d)
        have hfilt_eq : Finset.univ.filter (fun x : ZMod (m i₀) => (proj x).val = t.val) =
            Finset.univ.filter (fun x : ZMod (m i₀) => ZMod.castHom hd_dvd (ZMod d) x = t') := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, proj]
          constructor
          · intro h
            have hzd : (uZ : ZMod d) * ZMod.castHom hd_dvd (ZMod d) x = (t.val : ZMod d) := by
              rw [← h]; simp
            have hu_eq : (uZ : ZMod d) = (uUnit : ZMod d) := hunit.unit_spec.symm
            rw [hu_eq] at hzd
            have hmul := congrArg (fun z : ZMod d => (uUnit⁻¹ : ZMod d) * z) hzd
            simpa [t', ← mul_assoc] using hmul
          · intro h
            have hu_eq : (uZ : ZMod d) = (uUnit : ZMod d) := hunit.unit_spec.symm
            rw [h, hu_eq]
            have : (uUnit : ZMod d) * t' = (t.val : ZMod d) := by
              simp [t', ← mul_assoc]
            rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt t.isLt]
        rw [hfilt_eq]
        -- Bijection between `{x : ZMod (m i₀) | castHom x = t'}` and `Fin g₀`: `q ↦ t'.val + q * d`!
        let eFib : Fin g₀ ≃ {x : ZMod (m i₀) // x ∈ Finset.univ.filter (fun x : ZMod (m i₀) =>
            ZMod.castHom hd_dvd (ZMod d) x = t')} :=
          { toFun := fun q => ⟨((t'.val + q.val * d : ℕ) : ZMod (m i₀)), by
              rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
              rw [map_natCast]
              push_cast
              simp⟩
            invFun := fun x => ⟨x.1.val / d, by
              have hlt := ZMod.val_lt x.1
              exact Nat.div_lt_of_lt_mul (by rw [hd_mul]; exact hlt)⟩
            left_inv := fun q => by
              ext; dsimp
              have hlt : t'.val + q.val * d < m i₀ := by
                have ht' := ZMod.val_lt t'; have hq := q.isLt; nlinarith
              rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.add_mul_div_right _ _ (by omega),
                Nat.div_eq_of_lt (ZMod.val_lt t'), zero_add]
            right_inv := fun ⟨x, hx⟩ => by
              ext; dsimp
              have hcast : ZMod.castHom hd_dvd (ZMod d) x = t' := (Finset.mem_filter.mp hx).2
              have hmod : x.val % d = t'.val := by
                have h1 : (ZMod.castHom hd_dvd (ZMod d) x).val = t'.val := congrArg ZMod.val hcast
                have h2 : (ZMod.castHom hd_dvd (ZMod d) x).val = x.val % d := by
                  have hx_eq : x = (x.val : ZMod (m i₀)) := (ZMod.natCast_zmod_val x).symm
                  conv_lhs => rw [hx_eq, map_natCast]
                  rw [ZMod.val_natCast]
                exact h2.symm.trans h1
              have hdiv : x.val % d + x.val / d * d = x.val := by
                have := Nat.div_add_mod x.val d; linarith
              rw [← hmod, hdiv, ZMod.natCast_zmod_val] }
        rw [← Fintype.card_coe, ← Fintype.card_congr eFib, Fintype.card_fin]
      -- Every `x` whose `proj x` lands in a good `t : Fin d` satisfies `‖1 + ψ'(eCoord.symm (r, x))‖ ≤ 2 cos(π/16)`!
      set GoodT := Finset.univ.filter (fun t : Fin d => (1 / 16 : ℝ) ≤ phaseDist (α + (t.val : ℝ) / (d : ℝ)))
      have hsub_fib : GoodT.biUnion (fun t => Finset.univ.filter (fun x : ZMod (m i₀) => (proj x).val = t.val)) ⊆
          Finset.univ.filter (fun x : ZMod (m i₀) =>
            ‖(1 : ℂ) + ψ' (eCoord.symm (r, x))‖ ≤ 2 * Real.cos (Real.pi / 16)) := by
        intro x hx
        rcases Finset.mem_biUnion.mp hx with ⟨t, ht, hxt⟩
        have htx : (proj x).val = t.val := (Finset.mem_filter.mp hxt).2
        have htgood : (1 / 16 : ℝ) ≤ phaseDist (α + (t.val : ℝ) / (d : ℝ)) := (Finset.mem_filter.mp ht).2
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        -- Evaluate `ψ' (eCoord.symm (r, x))`
        have hψx := hψ'_eq (eCoord.symm (r, x))
        have hphase_eq : ∃ q : ℤ,
            (∑ i : Fin k, ((c i : ℝ) / (m i : ℝ)) * (((eCoord.symm (r, x) i).val : ℕ) : ℝ)) =
            (α + (t.val : ℝ) / (d : ℝ)) + (q : ℝ) := by
          have hsum_split :
              (∑ i : Fin k, ((c i : ℝ) / (m i : ℝ)) * (((eCoord.symm (r, x) i).val : ℕ) : ℝ)) =
              α + ((c i₀ : ℝ) / (m i₀ : ℝ)) * (x.val : ℝ) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), add_comm]
            have hi0_val : eCoord.symm (r, x) i₀ = x := by simp [eCoord]
            rw [hi0_val]
            congr 1
            dsimp [α]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
            simp only [↓reduceIte, zero_add]
            apply Finset.sum_congr rfl; intro i hi
            have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
            simp [eCoord, hne]
          rw [hsum_split]
          -- `(c i₀ / m i₀) * x.val = (uZ * x.val) / d`, which equals `t.val / d + integer`!
          have hdvd_t : (d : ℤ) ∣ (uZ * (x.val : ℤ) - (t.val : ℤ)) := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
            have hp : proj x = (t.val : ZMod d) := by rw [← htx]; simp
            have hcast : ZMod.castHom hd_dvd (ZMod d) x = (x.val : ZMod d) := by
              have hx_eq : x = (x.val : ZMod (m i₀)) := (ZMod.natCast_zmod_val x).symm
              conv_lhs => rw [hx_eq]
              exact map_natCast (ZMod.castHom hd_dvd (ZMod d)) x.val
            change (uZ : ZMod d) * ZMod.castHom hd_dvd (ZMod d) x = (t.val : ZMod d) at hp
            rw [hcast] at hp
            push_cast
            exact sub_eq_zero.mpr hp
          rcases hdvd_t with ⟨q, hq⟩
          refine ⟨q, ?_⟩
          have hdR : (d : ℝ) ≠ 0 := by positivity
          have hg0R : (g₀ : ℝ) ≠ 0 := by positivity
          have hmi_eq : (m i₀ : ℝ) = (d : ℝ) * (g₀ : ℝ) := by exact_mod_cast hd_mul.symm
          have hci_eq : (c i₀ : ℝ) = (uZ : ℝ) * (g₀ : ℝ) := by exact_mod_cast huZ_mul.symm
          have hqR : (uZ : ℝ) * (x.val : ℝ) - (t.val : ℝ) = (d : ℝ) * (q : ℝ) := by exact_mod_cast hq
          rw [hmi_eq, hci_eq]
          field_simp [hdR, hg0R]
          linarith
        rcases hphase_eq with ⟨q, hq⟩
        have hpd : (1 / 16 : ℝ) ≤ phaseDist (∑ i : Fin k, ((c i : ℝ) / (m i : ℝ)) * (((eCoord.symm (r, x) i).val : ℕ) : ℝ)) := by
          rw [hq, phaseDist_add_int]; exact htgood
        exact norm_one_add_char_of_phase hψx hpd
      have hcard_disj :
          (GoodT.biUnion (fun t => Finset.univ.filter (fun x : ZMod (m i₀) => (proj x).val = t.val))).card =
          GoodT.card * g₀ := by
        rw [Finset.card_biUnion]
        · simp [hproj_card]
        · intro t₁ _ t₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]; intro x hx1 hx2
          have h1 := (Finset.mem_filter.mp hx1).2
          have h2 := (Finset.mem_filter.mp hx2).2
          exact hne (Fin.ext (h1.symm.trans h2))
      have hle := Finset.card_le_card hsub_fib
      rw [hcard_disj] at hle
      have hsq := hshift_quarter α
      nlinarith [hd_mul]
    -- Sum `hfiber` over all `r`!
    have hsum_all :
        (Finset.univ.filter (fun g : (i : Fin k) → ZMod (m i) =>
          ‖(1 : ℂ) + ψ' g‖ ≤ 2 * Real.cos (Real.pi / 16))).card =
        ∑ r : ((i : {i : Fin k // i ≠ i₀}) → ZMod (m i.1)),
          (Finset.univ.filter (fun x : ZMod (m i₀) =>
            ‖(1 : ℂ) + ψ' (eCoord.symm (r, x))‖ ≤ 2 * Real.cos (Real.pi / 16))).card := by
      simp_rw [Finset.card_filter]
      rw [← Fintype.sum_prod_type']
      exact Fintype.sum_equiv eCoord _ _ (fun g => by simp)
    rw [hsum_all, Fintype.card_congr eCoord, Fintype.card_prod, ZMod.card, Finset.mul_sum]
    calc
      Fintype.card ((i : {i : Fin k // i ≠ i₀}) → ZMod (m i.1)) * m i₀
          = ∑ _r : ((i : {i : Fin k // i ≠ i₀}) → ZMod (m i.1)), m i₀ := by simp
      _ ≤ ∑ r : ((i : {i : Fin k // i ≠ i₀}) → ZMod (m i.1)),
            4 * (Finset.univ.filter (fun x : ZMod (m i₀) =>
              ‖(1 : ℂ) + ψ' (eCoord.symm (r, x))‖ ≤ 2 * Real.cos (Real.pi / 16))).card :=
          Finset.sum_le_sum (fun r _ => hfiber r)
  -- Transfer back to `B` via `e`
  have hcard_eq :
      (Finset.univ.filter (fun v : B => ‖(1 : ℂ) + ψ v‖ ≤ 2 * Real.cos (Real.pi / 16))).card =
      (Finset.univ.filter (fun g : (i : Fin k) → ZMod (m i) =>
        ‖(1 : ℂ) + ψ' g‖ ≤ 2 * Real.cos (Real.pi / 16))).card := by
    refine Finset.card_bij (fun v _ => e v) ?_ ?_ ?_
    · intro v hv; rw [Finset.mem_filter] at hv ⊢; exact ⟨Finset.mem_univ _, by simpa [ψ'] using hv.2⟩
    · intro v₁ _ v₂ _ h; exact e.injective h
    · intro g hg; refine ⟨e.symm g, ?_, e.apply_symm_apply g⟩
      rw [Finset.mem_filter] at hg ⊢; exact ⟨Finset.mem_univ _, by simpa [ψ'] using hg.2⟩
  rw [hcard_eq, Fintype.card_congr e.toEquiv]
  exact_mod_cast hpi_good

/-- Separating list for the small cyclic factors `2 ≤ m i ≤ L` with `m i ∣ m j` for `i ≤ j`
    (`construction.md` §"Small cyclic factors"). -/
theorem exists_small_factors_separating_list
    {δ : ℝ} {D : ℕ} {T : ℕ → ℕ} {C : ∀ n, Fin (T n) → Fin n → ℤ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hD : 2 ≤ D)
    (hT : ∀ n, n ≤ T n ∧ T n ≤ 2 * n)
    (hEnc : ∀ {A : Type} [AddCommGroup A] (L : GroupLength A)
      (n : ℕ), 1 ≤ n → ∀ (x : Fin n → A) {τ : ℝ}, 0 < τ →
      (∃ i : Fin n, τ ≤ L.len (x i)) →
      δ * (T n : ℝ) ≤
        ((Finset.univ.filter (fun r : Fin (T n) =>
          τ / (2 * (D : ℝ)) ^ (2 * Nat.clog 2 n) ≤ L.len (matApply (C n) x r))).card : ℝ))
    {s L : ℕ} (hs : 1 ≤ s) (hL : 1 ≤ L) (m : Fin s → ℕ)
    (hm2 : ∀ i, 2 ≤ m i) (hm_le : ∀ i, m i ≤ L)
    (hm_chain : ∀ i j : Fin s, i ≤ j → m i ∣ m j)
    (hprod_le : ∏ i : Fin s, m i ≤ 2 ^ L) :
    ∃ (G_list : List ((i : Fin s) → ZMod (m i))),
      0 < G_list.length ∧
      G_list.length ≤ 1536 * L ∧
      ∀ χ : AddChar ((i : Fin s) → ZMod (m i)) ℂ, χ ≠ 1 →
        (δ / 32) * (G_list.length : ℝ) ≤
          ((G_list.countP (fun g => decide (‖(1 : ℂ) + χ g‖ ≤ 2 * Real.cos (Real.pi / 16)))) : ℝ) := by
  classical
  have _ := hδ0
  have _ := hδ1
  set b := Nat.clog 2 (2 * L)
  have hb_pos : 1 ≤ b := Nat.clog_pos one_lt_two (by omega)
  set m_cnt := (L + b - 1) / b
  have hm_cnt_pos : 1 ≤ m_cnt := by
    have : b ≤ L + b - 1 := by omega
    exact Nat.div_pos this hb_pos
  have hL_le_mb : L ≤ m_cnt * b := by
    have hdiv : b * m_cnt + (L + b - 1) % b = L + b - 1 := Nat.div_add_mod (L + b - 1) b
    have hmod := Nat.mod_lt (L + b - 1) hb_pos
    have hcomm : b * m_cnt = m_cnt * b := Nat.mul_comm b m_cnt
    omega
  have hmb_lt : m_cnt * b < L + b := by
    have hdiv : b * m_cnt + (L + b - 1) % b = L + b - 1 := Nat.div_add_mod (L + b - 1) b
    have hcomm : b * m_cnt = m_cnt * b := Nat.mul_comm b m_cnt
    omega
  -- Bucket index for each `i : Fin s`: `bkt i = Nat.clog 2 (Nat.clog 2 (m i)) ≤ Nat.clog 2 b`
  set J := Nat.clog 2 b + 1
  let bkt (i : Fin s) : Fin J :=
    ⟨Nat.clog 2 (Nat.clog 2 (m i)), by
      have h1 : Nat.clog 2 (m i) ≤ b := Nat.clog_mono_right 2 (by have := hm_le i; omega)
      have h2 : Nat.clog 2 (Nat.clog 2 (m i)) ≤ Nat.clog 2 b := Nat.clog_mono_right 2 h1
      omega⟩
  let bucketSet (j : Fin J) : Finset (Fin s) := Finset.univ.filter (fun i => bkt i = j)
  let bucketMax (j : Fin J) : ℕ :=
    if h : (bucketSet j).Nonempty then m ((bucketSet j).max' h) else 1
  let copies (j : Fin J) : ℕ := ((bucketSet j).card + m_cnt - 1) / m_cnt
  have hmax_pos : ∀ j : Fin J, 1 ≤ bucketMax j := by
    intro j; dsimp [bucketMax]; split_ifs with h
    · have := hm2 ((bucketSet j).max' h); omega
    · exact le_rfl
  have : ∀ j : Fin J, NeZero (bucketMax j) := fun j => ⟨by have := hmax_pos j; omega⟩
  have hmax_le_pow : ∀ j : Fin J, bucketMax j ≤ 2 ^ (2 ^ j.val) := by
    intro j
    dsimp [bucketMax]
    split_ifs with hne
    · set i := (bucketSet j).max' hne
      have hi_mem : i ∈ bucketSet j := Finset.max'_mem _ hne
      have hbkt_eq : (bkt i).val = j.val := congrArg Fin.val (Finset.mem_filter.mp hi_mem).2
      have h1 : m i ≤ 2 ^ (Nat.clog 2 (m i)) := Nat.le_pow_clog one_lt_two (m i)
      have h2 : Nat.clog 2 (m i) ≤ 2 ^ j.val := by
        rw [← hbkt_eq]; exact Nat.le_pow_clog one_lt_two (Nat.clog 2 (m i))
      exact h1.trans (Nat.pow_le_pow_right (by norm_num) h2)
    · exact Nat.one_le_two_pow
  have hdvd_max : ∀ i : Fin s, m i ∣ bucketMax (bkt i) := by
    intro i
    have hi_mem : i ∈ bucketSet (bkt i) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    have hne : (bucketSet (bkt i)).Nonempty := ⟨i, hi_mem⟩
    dsimp [bucketMax]
    simp only [hne, ↓reduceDIte]
    exact hm_chain i ((bucketSet (bkt i)).max' hne) (Finset.le_max' _ i hi_mem)
  -- Define packing group `B` and bound `Fintype.card B ≤ 2 ^ (8 * b)`
  let B := (j : Fin J) → Fin (copies j) → ZMod (bucketMax j)
  have hB_card_le : Fintype.card B ≤ 2 ^ (8 * b) := by
    have hcard_eq : Fintype.card B = ∏ j : Fin J, (bucketMax j) ^ (copies j) := by
      simp [B]
    have h1 : Fintype.card B ≤ 2 ^ (∑ j : Fin J, copies j * 2 ^ j.val) := by
      rw [hcard_eq, ← Finset.prod_pow_eq_pow_sum]
      apply Finset.prod_le_prod
      intro j _
      rw [mul_comm, pow_mul]
      exact Nat.pow_le_pow_left (hmax_le_pow j) (copies j)
    -- Bound `∑ j, copies j * 2 ^ j.val ≤ 8 * b`
    have hsum_clog : ∑ i : Fin s, Nat.clog 2 (m i) ≤ 2 * L := by
      have hpow : 2 ^ (∑ i : Fin s, Nat.clog 2 (m i)) ≤ 2 ^ (2 * L) := by
        rw [← Finset.prod_pow_eq_pow_sum]
        have hsq : ∏ i : Fin s, 2 ^ Nat.clog 2 (m i) ≤ (∏ i : Fin s, m i) ^ 2 := by
          rw [← Finset.prod_pow]
          apply Finset.prod_le_prod; intro i _
          have hmi2 := hm2 i
          have hpos : 0 < Nat.clog 2 (m i) := Nat.clog_pos one_lt_two (by omega)
          have hlt : 2 ^ (Nat.clog 2 (m i) - 1) < m i :=
            (Nat.lt_clog_iff_pow_lt one_lt_two).mp (by omega)
          have hp : 2 ^ Nat.clog 2 (m i) = 2 * 2 ^ (Nat.clog 2 (m i) - 1) := by
            conv_lhs => rw [show Nat.clog 2 (m i) = (Nat.clog 2 (m i) - 1) + 1 by omega, pow_succ]
            ring
          rw [hp]; nlinarith
        have h2L : (∏ i : Fin s, m i) ^ 2 ≤ 2 ^ (2 * L) := by
          rw [show 2 * L = L * 2 by ring, pow_mul]
          exact Nat.pow_le_pow_left hprod_le 2
        exact hsq.trans h2L
      exact (Nat.pow_le_pow_iff_right one_lt_two).mp hpow
    have ha_pow_sum : ∑ j : Fin J, (bucketSet j).card * 2 ^ j.val ≤ 4 * L := by
      have hrew : ∑ j : Fin J, (bucketSet j).card * 2 ^ j.val =
          ∑ i : Fin s, 2 ^ (bkt i).val := by
        have hfib : ∀ j : Fin J, (bucketSet j).card * 2 ^ j.val =
            ∑ i ∈ bucketSet j, 2 ^ (bkt i).val := by
          intro j
          have hcongr : ∑ i ∈ bucketSet j, 2 ^ (bkt i).val = ∑ _i ∈ bucketSet j, 2 ^ j.val :=
            Finset.sum_congr rfl (fun i hi => by rw [(Finset.mem_filter.mp hi).2])
          rw [hcongr, Finset.sum_const, smul_eq_mul]
        simp_rw [hfib]
        rw [← Finset.sum_biUnion]
        · congr 1; ext i; simp [bucketSet]
        · intro j₁ _ j₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]; intro i h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      rw [hrew]
      have hpt : ∀ i : Fin s, 2 ^ (bkt i).val ≤ 2 * Nat.clog 2 (m i) := by
        intro i
        have hc_pos : 1 ≤ Nat.clog 2 (m i) := Nat.clog_pos one_lt_two (by have := hm2 i; omega)
        dsimp [bkt]
        rcases Nat.eq_zero_or_pos (Nat.clog 2 (Nat.clog 2 (m i))) with h0 | hpos
        · rw [h0]; omega
        · have hlt : 2 ^ (Nat.clog 2 (Nat.clog 2 (m i)) - 1) < Nat.clog 2 (m i) :=
            (Nat.lt_clog_iff_pow_lt one_lt_two).mp (by omega)
          have hp : 2 ^ Nat.clog 2 (Nat.clog 2 (m i)) = 2 * 2 ^ (Nat.clog 2 (Nat.clog 2 (m i)) - 1) := by
            conv_lhs => rw [show Nat.clog 2 (Nat.clog 2 (m i)) = (Nat.clog 2 (Nat.clog 2 (m i)) - 1) + 1 by omega, pow_succ]
            ring
          omega
      calc
        ∑ i : Fin s, 2 ^ (bkt i).val ≤ ∑ i : Fin s, 2 * Nat.clog 2 (m i) :=
          Finset.sum_le_sum (fun i _ => hpt i)
        _ = 2 * ∑ i : Fin s, Nat.clog 2 (m i) := (Finset.mul_sum _ _ _).symm
        _ ≤ 4 * L := by omega
    have hgeom : ∑ j : Fin J, 2 ^ j.val ≤ 4 * b := by
      have hsum_pow : ∀ n : ℕ, ∑ j : Fin n, 2 ^ j.val = 2 ^ n - 1 := by
        intro n
        induction n with
        | zero => simp
        | succ n ihn =>
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last]
          rw [ihn]
          have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
          rw [pow_succ]; omega
      rw [hsum_pow]
      have h2J : 2 ^ J ≤ 4 * b := by
        dsimp [J]
        rw [pow_succ]
        rcases Nat.eq_zero_or_pos (Nat.clog 2 b) with h0 | hpos
        · rw [h0]; omega
        · have hlt : 2 ^ (Nat.clog 2 b - 1) < b := (Nat.lt_clog_iff_pow_lt one_lt_two).mp (by omega)
          have hp : 2 ^ Nat.clog 2 b = 2 * 2 ^ (Nat.clog 2 b - 1) := by
            conv_lhs => rw [show Nat.clog 2 b = (Nat.clog 2 b - 1) + 1 by omega, pow_succ]
            ring
          omega
      omega
    have hexp_le : ∑ j : Fin J, copies j * 2 ^ j.val ≤ 8 * b := by
      have hmul : m_cnt * ∑ j : Fin J, copies j * 2 ^ j.val ≤ m_cnt * (8 * b) := by
        rw [Finset.mul_sum]
        have hstep : ∀ j : Fin J, m_cnt * (copies j * 2 ^ j.val) ≤
            (bucketSet j).card * 2 ^ j.val + m_cnt * 2 ^ j.val := by
          intro j
          have hdiv := Nat.div_add_mod ((bucketSet j).card + m_cnt - 1) m_cnt
          have hcm : m_cnt * copies j ≤ (bucketSet j).card + m_cnt := by
            dsimp [copies]; omega
          calc
            m_cnt * (copies j * 2 ^ j.val) = (m_cnt * copies j) * 2 ^ j.val := by ring
            _ ≤ ((bucketSet j).card + m_cnt) * 2 ^ j.val := Nat.mul_le_mul_right _ hcm
            _ = (bucketSet j).card * 2 ^ j.val + m_cnt * 2 ^ j.val := by ring
        calc
          ∑ j : Fin J, m_cnt * (copies j * 2 ^ j.val)
              ≤ ∑ j : Fin J, ((bucketSet j).card * 2 ^ j.val + m_cnt * 2 ^ j.val) :=
                Finset.sum_le_sum (fun j _ => hstep j)
          _ = (∑ j : Fin J, (bucketSet j).card * 2 ^ j.val) + m_cnt * (∑ j : Fin J, 2 ^ j.val) := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          _ ≤ 4 * L + m_cnt * (4 * b) := Nat.add_le_add ha_pow_sum (Nat.mul_le_mul_left _ hgeom)
          _ ≤ 4 * (m_cnt * b) + m_cnt * (4 * b) := by omega
          _ = m_cnt * (8 * b) := by ring
      exact Nat.le_of_mul_le_mul_left hmul hm_cnt_pos
    exact h1.trans (Nat.pow_le_pow_right (by norm_num) hexp_le)
  -- Surjective projection `π : (Fin m_cnt → B) →+ ((i : Fin s) → ZMod (m i))`
  have hslot_le : ∀ j : Fin J, (bucketSet j).card ≤ Fintype.card (Fin m_cnt × Fin (copies j)) := by
    intro j
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    have hdiv := Nat.div_add_mod ((bucketSet j).card + m_cnt - 1) m_cnt
    have hmod := Nat.mod_lt ((bucketSet j).card + m_cnt - 1) hm_cnt_pos
    dsimp [copies]; omega
  let slot (j : Fin J) : {i : Fin s // i ∈ bucketSet j} ↪ Fin m_cnt × Fin (copies j) :=
    ((Fintype.equivFin _).toEmbedding.trans
      (Fin.castLEEmb (by simpa [Fintype.card_coe] using hslot_le j))).trans
        (Fintype.equivFin (Fin m_cnt × Fin (copies j))).symm.toEmbedding
  have : ∀ i, NeZero (m i) := fun i => ⟨by have := hm2 i; omega⟩
  let π : (Fin m_cnt → B) →+ ((i : Fin s) → ZMod (m i)) :=
    { toFun := fun x i =>
        let j := bkt i
        let p := slot j ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
        ZMod.castHom (hdvd_max i) (ZMod (m i)) (x p.1 j p.2)
      map_zero' := by
        funext i
        change (ZMod.castHom (hdvd_max i) (ZMod (m i))) 0 = 0
        exact map_zero _
      map_add' := fun x y => by
        funext i
        change (ZMod.castHom (hdvd_max i) (ZMod (m i))) (_ + _) = _ + _
        exact map_add _ _ _ }
  have hπ_surj : Function.Surjective π := by
    intro y
    -- Choose preimage in `ZMod (bucketMax j)` for each `i`
    have hlift : ∀ i : Fin s, ∃ z : ZMod (bucketMax (bkt i)),
        ZMod.castHom (hdvd_max i) (ZMod (m i)) z = y i :=
      fun i => ZMod.castHom_surjective (hdvd_max i) (y i)
    choose lift hlift_eq using hlift
    refine ⟨fun k_idx j c_idx =>
      if h : ∃ hi : {i : Fin s // i ∈ bucketSet j}, slot j hi = (k_idx, c_idx) then
        cbZModCastEquiv (congrArg bucketMax (Finset.mem_filter.mp (Classical.choose h).2).2)
          (lift (Classical.choose h).1)
      else 0, ?_⟩
    funext i
    set j := bkt i
    let hi : {t : Fin s // t ∈ bucketSet j} := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    have hex : ∃ hi' : {t : Fin s // t ∈ bucketSet j}, slot j hi' = slot j hi := ⟨hi, rfl⟩
    have hch : Classical.choose hex = hi := (slot j).injective (Classical.choose_spec hex)
    change ZMod.castHom (hdvd_max i) (ZMod (m i))
      (if h : ∃ hi' : {t : Fin s // t ∈ bucketSet j}, slot j hi' = slot j hi then
        cbZModCastEquiv (congrArg bucketMax (Finset.mem_filter.mp (Classical.choose h).2).2)
          (lift (Classical.choose h).1)
      else 0) = y i
    simp only [hex, ↓reduceDIte]
    have hval : cbZModCastEquiv (congrArg bucketMax (Finset.mem_filter.mp (Classical.choose hex).2).2)
        (lift (Classical.choose hex).1) = lift i :=
      cbZModCastEquiv_eq_of_eq (n := fun t => bucketMax (bkt t)) (congrArg Subtype.val hch) _ lift
    rw [hval, hlift_eq i]
  -- Consequently `2 ≤ Fintype.card B` (since `s ≥ 1` gives `2 ≤ |H_small| ≤ |B|^m_cnt`)
  have hB_ge2 : 2 ≤ Fintype.card B := by
    have hle : Fintype.card ((i : Fin s) → ZMod (m i)) ≤ Fintype.card (Fin m_cnt → B) :=
      Fintype.card_le_of_surjective π hπ_surj
    have hge2 : 2 ≤ Fintype.card ((i : Fin s) → ZMod (m i)) := by
      rw [Fintype.card_pi]
      have h0 : 2 ≤ m ⟨0, hs⟩ := hm2 ⟨0, hs⟩
      have hdvd : m ⟨0, hs⟩ ∣ ∏ i : Fin s, Fintype.card (ZMod (m i)) := by
        have : Fintype.card (ZMod (m ⟨0, hs⟩)) = m ⟨0, hs⟩ := by
          have : NeZero (m ⟨0, hs⟩) := ⟨by omega⟩; exact ZMod.card _
        rw [← this]; exact Finset.dvd_prod_of_mem _ (Finset.mem_univ _)
      have hpos : 0 < ∏ i : Fin s, Fintype.card (ZMod (m i)) :=
        Finset.prod_pos (fun i _ => by have : NeZero (m i) := ⟨by have := hm2 i; omega⟩; rw [ZMod.card]; have := hm2 i; omega)
      exact h0.trans (Nat.le_of_dvd hpos hdvd)
    rw [Fintype.card_fun, Fintype.card_fin] at hle
    by_contra hlt
    have h1 : Fintype.card B ≤ 1 := by omega
    have hpow : (Fintype.card B) ^ m_cnt ≤ 1 := by
      calc
        (Fintype.card B) ^ m_cnt ≤ 1 ^ m_cnt := Nat.pow_le_pow_left h1 m_cnt
        _ = 1 := one_pow _
    omega
  -- Greedy list `V : List B` of length `32 * Nat.clog 2 |B|`
  set kB := Nat.clog 2 (Fintype.card B)
  have hkB_pos : 1 ≤ kB := Nat.clog_pos one_lt_two (by omega)
  have hkB_le : kB ≤ 8 * b := (Nat.clog_le_iff_le_pow one_lt_two).mpr hB_card_le
  let Y_B : Finset (AddChar B ℂ) := Finset.univ.filter (fun ψ => ψ ≠ 1)
  let goodB (v : B) (ψ : AddChar B ℂ) : Bool :=
    decide (‖(1 : ℂ) + ψ v‖ ≤ 2 * Real.cos (Real.pi / 16))
  have hgoodB : ∀ ψ ∈ Y_B, ((Finset.univ : Finset B).card : ℝ) ≤
      4 * (((Finset.univ : Finset B).filter (fun v => goodB v ψ)).card : ℝ) := by
    intro ψ hψ
    have hne : ψ ≠ 1 := (Finset.mem_filter.mp hψ).2
    simpa [goodB, Finset.card_univ] using char_good_count_ge_quarter ψ hne
  obtain ⟨V, hV_len, _, hV_pot⟩ := exists_greedy_potential_list (Finset.univ : Finset B)
    (Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp (by omega)))
    Y_B goodB (by norm_num : (1 : ℝ) ≤ 4) hgoodB (32 * kB)
  have hV_good : ∀ ψ : AddChar B ℂ, ψ ≠ 1 → kB ≤ V.countP (fun v => goodB v ψ) := by
    intro ψ hψ
    have hmem : ψ ∈ Y_B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hψ⟩
    set g := V.countP (fun v => goodB v ψ)
    have hsingle : (1 / 2 : ℝ) ^ g ≤ ∑ φ ∈ Y_B, (1 / 2 : ℝ) ^ (V.countP (fun v => goodB v φ)) :=
      Finset.single_le_sum (f := fun φ : AddChar B ℂ => (1 / 2 : ℝ) ^ (V.countP (fun v => goodB v φ)))
        (fun _ _ => by positivity) hmem
    have hYB_lt : (Y_B.card : ℝ) < (2 : ℝ) ^ kB := by
      have h1 : Y_B.card < Fintype.card B := by
        have hlt : Y_B ⊂ Finset.univ := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.subset_univ _, ?_⟩
          intro heq
          have h1mem : (1 : AddChar B ℂ) ∈ Y_B := heq ▸ Finset.mem_univ _
          exact (Finset.mem_filter.mp h1mem).2 rfl
        simpa using Finset.card_lt_card hlt
      have h2 : Fintype.card B ≤ 2 ^ kB := Nat.le_pow_clog one_lt_two _
      exact_mod_cast lt_of_lt_of_le h1 h2
    have hbase : ((7 / 8 : ℝ) ^ 32) < (1 / 4 : ℝ) := by norm_num
    have hpow_lt : ((7 / 8 : ℝ) ^ (32 * kB)) < (1 / 4 : ℝ) ^ kB := by
      rw [pow_mul]
      exact pow_lt_pow_left₀ hbase (by positivity) (by omega)
    have hstep : (1 - 1 / (2 * (4 : ℝ))) = 7 / 8 := by norm_num
    rw [hstep] at hV_pot
    have hbound : (1 / 2 : ℝ) ^ g < (1 / 2 : ℝ) ^ kB := by
      have h1 := hsingle.trans hV_pot
      have h2 : (Y_B.card : ℝ) * (7 / 8 : ℝ) ^ (32 * kB) < (2 : ℝ) ^ kB * (1 / 4 : ℝ) ^ kB := by
        calc
          (Y_B.card : ℝ) * (7 / 8 : ℝ) ^ (32 * kB) < (2 : ℝ) ^ kB * (7 / 8 : ℝ) ^ (32 * kB) :=
            mul_lt_mul_of_pos_right hYB_lt (by positivity)
          _ < (2 : ℝ) ^ kB * (1 / 4 : ℝ) ^ kB :=
            mul_lt_mul_of_pos_left hpow_lt (by positivity)
      have h3 : (2 : ℝ) ^ kB * (1 / 4 : ℝ) ^ kB = (1 / 2 : ℝ) ^ kB := by rw [← mul_pow]; norm_num
      linarith
    by_contra hlt
    push Not at hlt
    have hle := pow_le_pow_of_le_one (a := (1 / 2 : ℝ)) (by positivity) (by norm_num) (le_of_lt hlt)
    linarith
  -- Construct the output list `((C m_cnt r k) • v)_k` projected by `π`
  let mkElem (r : Fin (T m_cnt)) (v : B) : (i : Fin s) → ZMod (m i) :=
    π (fun k_idx => (C m_cnt r k_idx) • v)
  let G_list := ((List.finRange (T m_cnt)).map (fun r => V.map (mkElem r))).flatten
  have hTm_ge : m_cnt ≤ T m_cnt := (hT m_cnt).1
  have hTm_le : T m_cnt ≤ 2 * m_cnt := (hT m_cnt).2
  have hG_len_eq : G_list.length = T m_cnt * V.length := by
    have haux : ∀ (rs : List (Fin (T m_cnt))),
        (rs.map (fun r => V.map (mkElem r))).flatten.length = rs.length * V.length := by
      intro rs
      induction rs with
      | nil => simp
      | cons r rs ih => simp [ih]; ring
    rw [haux, List.length_finRange]
  have hG_pos : 0 < G_list.length := by rw [hG_len_eq, hV_len]; exact Nat.mul_pos (by omega) (by omega)
  have hG_len : G_list.length ≤ 1536 * L := by
    rw [hG_len_eq, hV_len]
    have hb_le_2L : b ≤ 2 * L := by
      have h1 : Nat.clog 2 (2 * L) ≤ 2 * L := by
        have hlt : 2 * L < 2 ^ (2 * L) := Nat.lt_two_pow_self
        exact (Nat.clog_le_iff_le_pow one_lt_two).mpr (le_of_lt hlt)
      exact h1
    have hmb_le_3L : m_cnt * b ≤ 3 * L := by omega
    calc
      T m_cnt * (32 * kB) ≤ (2 * m_cnt) * (32 * (8 * b)) :=
        Nat.mul_le_mul hTm_le (Nat.mul_le_mul_left 32 hkB_le)
      _ = 512 * (m_cnt * b) := by ring
      _ ≤ 512 * (3 * L) := Nat.mul_le_mul_left 512 hmb_le_3L
      _ = 1536 * L := by ring
  refine ⟨G_list, hG_pos, hG_len, ?_⟩
  intro χ hχ
  -- Pull back `χ` via `π` to `(AddChar B ℂ)^m_cnt`
  let ψ : Fin m_cnt → AddChar B ℂ := fun k_idx =>
    (χ.compAddMonoidHom π).compAddMonoidHom (AddMonoidHom.single (fun _ : Fin m_cnt => B) k_idx)
  have hψ_nz : ∃ k_idx : Fin m_cnt, (1 : ℝ) ≤ (GroupLength.discrete (AddChar B ℂ)).len (ψ k_idx) := by
    by_contra hnone
    push Not at hnone
    have hall0 : ∀ k_idx : Fin m_cnt, ψ k_idx = 0 := by
      intro k_idx
      have hlt := hnone k_idx
      dsimp [GroupLength.discrete] at hlt
      split_ifs at hlt with h0
      · exact h0
      · linarith
    apply hχ
    ext y
    obtain ⟨x, rfl⟩ := hπ_surj y
    have hx_sum : x = ∑ k_idx : Fin m_cnt, Pi.single k_idx (x k_idx) := by
      funext j; simp [Pi.single_apply]
    rw [hx_sum, map_sum, addChar_map_sum_eq_prod]
    have hterm : ∀ k_idx : Fin m_cnt, χ (π (Pi.single k_idx (x k_idx))) = 1 := by
      intro k_idx
      have h0 : ψ k_idx = 1 := hall0 k_idx
      have := congrArg (fun f : AddChar B ℂ => f (x k_idx)) h0
      simpa [ψ] using this
    simp [hterm]
  have hEnc_res := hEnc (GroupLength.discrete (AddChar B ℂ)) m_cnt hm_cnt_pos ψ
    zero_lt_one hψ_nz
  set GoodRows := Finset.univ.filter (fun r : Fin (T m_cnt) =>
    (1 : ℝ) / (2 * (D : ℝ)) ^ (2 * Nat.clog 2 m_cnt) ≤
      (GroupLength.discrete (AddChar B ℂ)).len (matApply (C m_cnt) ψ r))
  have hGoodRows_ge : δ * (T m_cnt : ℝ) ≤ (GoodRows.card : ℝ) := hEnc_res
  -- For every `r ∈ GoodRows`, `matApply (C m_cnt) ψ r ≠ 1` and evaluates identically to `χ ∘ mkElem r`!
  have hrow_eval : ∀ (r : Fin (T m_cnt)) (v : B),
      χ (mkElem r v) = (matApply (C m_cnt) ψ r) v := by
    intro r v
    have hvec : (fun k_idx => (C m_cnt r k_idx) • v) =
        ∑ k_idx : Fin m_cnt, Pi.single k_idx ((C m_cnt r k_idx) • v) := by
      funext j; simp [Pi.single_apply]
    dsimp [mkElem, matApply]
    rw [hvec, map_sum, addChar_map_sum_eq_prod]
    have hsum_eval : ∀ (S : Finset (Fin m_cnt)) (f : Fin m_cnt → AddChar B ℂ),
        (∑ k ∈ S, f k) v = ∏ k ∈ S, (f k) v := by
      intro S f
      induction S using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.prod_insert ha]
        exact congrArg ((f a) v * ·) ih
    rw [hsum_eval]
    apply Finset.prod_congr rfl; intro k_idx _
    have hzsmul : ∀ (z : ℤ) (φ : AddChar B ℂ), (z • φ) v = φ (z • v) := by
      intro z φ
      induction z using Int.induction_on with
      | zero => simp
      | succ n ih =>
        rw [add_zsmul, one_zsmul, add_zsmul, one_zsmul, AddChar.map_add_eq_mul]
        change ((n : ℤ) • φ) v * φ v = φ ((n : ℤ) • v) * φ v
        rw [ih]
      | pred n ih =>
        rw [sub_zsmul, one_zsmul, sub_zsmul, one_zsmul, AddChar.map_add_eq_mul]
        have hneg : ((-φ : AddChar B ℂ) v) = φ (-v) := by
          have h1 : (-φ + φ : AddChar B ℂ) v = 1 := by simp
          have h2 : (-φ) v * φ v = 1 := h1
          have h3 : φ (-v) * φ v = 1 := by rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
          have hne : φ v ≠ 0 := by intro h0; rw [h0, mul_zero] at h3; exact zero_ne_one h3
          exact mul_right_cancel₀ hne (h2.trans h3.symm)
        change ((-(n : ℤ)) • φ) v * (-φ) v = φ ((-(n : ℤ)) • v) * φ (-v)
        rw [ih, hneg]
    exact (hzsmul (C m_cnt r k_idx) (ψ k_idx)).symm
  let pred : ((i : Fin s) → ZMod (m i)) → Bool :=
    fun g => decide (‖(1 : ℂ) + χ g‖ ≤ 2 * Real.cos (Real.pi / 16))
  have hcount_ge : GoodRows.card * kB ≤ G_list.countP pred := by
    have hflat_count : G_list.countP pred =
        ∑ r : Fin (T m_cnt), (V.map (mkElem r)).countP pred := by
      have haux : ∀ (rs : List (Fin (T m_cnt))),
          (rs.map (fun r => V.map (mkElem r))).flatten.countP pred =
          (rs.map (fun r => (V.map (mkElem r)).countP pred)).sum := by
        intro rs
        induction rs with
        | nil => simp
        | cons r rs ih => simp [List.countP_append, ih]
      rw [haux, list_sum_map_finRange]
    rw [hflat_count]
    calc
      GoodRows.card * kB = ∑ _r ∈ GoodRows, kB := by simp
      _ ≤ ∑ r ∈ GoodRows, (V.map (mkElem r)).countP pred := by
        apply Finset.sum_le_sum; intro r hr
        have hpos_len : 0 < (GroupLength.discrete (AddChar B ℂ)).len (matApply (C m_cnt) ψ r) := by
          have h1 := (Finset.mem_filter.mp hr).2
          have hpos : (0 : ℝ) < 1 / (2 * (D : ℝ)) ^ (2 * Nat.clog 2 m_cnt) := by positivity
          linarith
        have hr_ne : matApply (C m_cnt) ψ r ≠ 1 := by
          intro h1
          have h0 : matApply (C m_cnt) ψ r = 0 := h1
          rw [h0] at hpos_len
          simp [GroupLength.discrete] at hpos_len
        have hvg := hV_good (matApply (C m_cnt) ψ r) hr_ne
        rw [List.countP_map]
        refine hvg.trans ?_
        apply List.countP_mono_left
        intro v _ hv
        simp only [Function.comp_apply, pred, goodB, decide_eq_true_eq] at hv ⊢
        rwa [hrow_eval r v]
      _ ≤ ∑ r : Fin (T m_cnt), (V.map (mkElem r)).countP pred :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  have hcountR : (GoodRows.card : ℝ) * (kB : ℝ) ≤ (G_list.countP pred : ℝ) := by exact_mod_cast hcount_ge
  have hlenR : (G_list.length : ℝ) = (T m_cnt : ℝ) * (32 * (kB : ℝ)) := by
    rw [hG_len_eq, hV_len]; push_cast; ring
  rw [hlenR]
  have hkBR : (0 : ℝ) ≤ (kB : ℝ) := Nat.cast_nonneg kB
  nlinarith

/-! ## 4. Main Constant-Bias Theorem (`README.md`, `construction.md`) -/

/-- **Main Theorem** (Jalan–Moshkovitz FSTTCS 2021 §1.5; `README.md`, `construction.md`).
    There exist absolute constants `0 ≤ ρ < 1` and `C > 0` such that every nontrivial finite
    abelian group `H` of order `N > 1` admits a nonempty symmetric subset `S ⊆ H` with
    `|S| ≤ C * log N` such that every nontrivial complex additive character has bias at most `ρ`
    on `S` (and consequently `S` generates `H`). -/
theorem jalan_moshkovitz_constant_bias :
    ∃ (ρ C : ℝ), 0 ≤ ρ ∧ ρ < 1 ∧ 0 < C ∧
      ∀ (H : Type*) [AddCommGroup H] [Fintype H] [DecidableEq H],
        1 < Fintype.card H →
        ∃ S : Finset H,
          S.Nonempty ∧
          (∀ s ∈ S, -s ∈ S) ∧
          (S.card : ℝ) ≤ C * Real.log (Fintype.card H) ∧
          (∀ χ : AddChar H ℂ, χ ≠ 1 → charBias χ S ≤ ρ) ∧
          AddSubgroup.closure (S : Set H) = ⊤ := by
  obtain ⟨δ, D, T, C_mat, hδ0, hδ1, hD, hT, hEnc⟩ := exists_universal_encoder.{0}
  set c₁₆ : ℝ := Real.cos (Real.pi / 16)
  have hc0 : 0 ≤ c₁₆ := cos_pi_div_sixteen_nonneg
  have hc_lt1 : c₁₆ < 1 := cos_pi_div_sixteen_lt_one
  set σ : ℝ := δ / 1152
  set ρ : ℝ := 1 - σ * (1 - c₁₆) / 2
  have hρ0 : 0 ≤ ρ := by dsimp [ρ, σ]; nlinarith
  have hρ1 : ρ < 1 := by dsimp [ρ, σ]; nlinarith
  -- Uniform linear constant in `L = Nat.clog 2 N`
  set K_L : ℕ := 3 * max (3 * max 1088 (6528 * (7 + 2 * Nat.clog 2 (2 * D)))) 1536
  set C_const : ℝ := (4 * (K_L : ℝ) + 2) * (2 / Real.log 2)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC_pos : 0 < C_const := by positivity
  refine ⟨ρ, C_const, hρ0, hρ1, hC_pos, ?_⟩
  intro H _ _ _ hN
  set N := Fintype.card H
  set L := Nat.clog 2 N
  have hL1 : 1 ≤ L := Nat.clog_pos one_lt_two hN
  -- Relate `L = Nat.clog 2 N` to `Real.log N`: `L ≤ (2 / log 2) * log N` for `N ≥ 2`!
  have hL_le_log : (L : ℝ) ≤ (2 / Real.log 2) * Real.log (N : ℝ) := by
    have hpow : 2 ^ (L - 1) < N := (Nat.lt_clog_iff_pow_lt one_lt_two).mp (by omega)
    have hpowR : (2 : ℝ) ^ (L - 1) ≤ (N : ℝ) := by exact_mod_cast le_of_lt hpow
    have hlog_le : Real.log ((2 : ℝ) ^ (L - 1)) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by positivity) hpowR
    rw [Real.log_pow] at hlog_le
    have hL1_R : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by rw [Nat.cast_sub hL1, Nat.cast_one]
    rw [hL1_R] at hlog_le
    have hlogN_ge : Real.log 2 ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast (show 2 ≤ N by omega))
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
    nlinarith
  -- Pass to invariant factors `H ≃+ Π i : Fin k, ZMod (m i)`
  obtain ⟨k, m, hm2, hm_chain, ⟨e⟩⟩ := exists_invariant_factor_equiv H
  have : ∀ i, NeZero (m i) := fun i => ⟨by have := hm2 i; omega⟩
  have hprodN : ∏ i : Fin k, m i = N := by
    have h1 := Fintype.card_congr e.toEquiv
    rw [Fintype.card_pi] at h1
    have h2 : ∏ i : Fin k, Fintype.card (ZMod (m i)) = ∏ i : Fin k, m i := by
      apply Finset.prod_congr rfl; intro i _
      exact ZMod.card _
    rw [h2] at h1; exact h1.symm
  have hprod_le : ∏ i : Fin k, m i ≤ 2 ^ L := hprodN.symm ▸ Nat.le_pow_clog one_lt_two N
  -- Split indices into large (`L < m i`) and small (`m i ≤ L`)
  let LargeSet := (Finset.univ : Finset (Fin k)).filter (fun i => L < m i)
  let SmallSet := (Finset.univ : Finset (Fin k)).filter (fun i => m i ≤ L)
  let eLarge : Fin LargeSet.card ≃o {i : Fin k // i ∈ LargeSet} := LargeSet.orderIsoOfFin rfl
  let eSmall : Fin SmallSet.card ≃o {i : Fin k // i ∈ SmallSet} := SmallSet.orderIsoOfFin rfl
  let mL : Fin LargeSet.card → ℕ := fun i => m (eLarge i).1
  let mS : Fin SmallSet.card → ℕ := fun i => m (eSmall i).1
  let H_L := (i : Fin LargeSet.card) → ZMod (mL i)
  let H_S := (i : Fin SmallSet.card) → ZMod (mS i)
  have : ∀ i, NeZero (mL i) := fun i => ⟨by dsimp [mL]; have := hm2 (eLarge i).1; omega⟩
  have : ∀ i, NeZero (mS i) := fun i => ⟨by dsimp [mS]; have := hm2 (eSmall i).1; omega⟩
  have hmL_inv : ∀ (i : Fin k) (hi : i ∈ LargeSet), mL (eLarge.symm ⟨i, hi⟩) = m i := fun i hi => by
    dsimp [mL]; simp
  have hmS_inv : ∀ (i : Fin k) (hi : i ∈ SmallSet), mS (eSmall.symm ⟨i, hi⟩) = m i := fun i hi => by
    dsimp [mS]; simp
  -- Isomorphism `(Π i, ZMod (m i)) ≃+ H_L × H_S`
  let eSplit : ((i : Fin k) → ZMod (m i)) ≃+ H_L × H_S :=
    { toFun := fun x => (fun i => x (eLarge i).1, fun i => x (eSmall i).1)
      invFun := fun p i =>
        if h : L < m i then
          have hmem : i ∈ LargeSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
          cbZModCastEquiv (hmL_inv i hmem) (p.1 (eLarge.symm ⟨i, hmem⟩))
        else
          have hmem : i ∈ SmallSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
          cbZModCastEquiv (hmS_inv i hmem) (p.2 (eSmall.symm ⟨i, hmem⟩))
      left_inv := fun x => by
        funext i
        by_cases h : L < m i
        · simp only [h, ↓reduceDIte]
          have hmem : i ∈ LargeSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
          have h1 : (eLarge (eLarge.symm ⟨i, hmem⟩)).1 = i := by simp
          exact cbZModCastEquiv_eq_of_eq (n := m) h1 (hmL_inv i hmem) x
        · simp only [h, ↓reduceDIte]
          have hmem : i ∈ SmallSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
          have h1 : (eSmall (eSmall.symm ⟨i, hmem⟩)).1 = i := by simp
          exact cbZModCastEquiv_eq_of_eq (n := m) h1 (hmS_inv i hmem) x
      right_inv := fun ⟨pL, pS⟩ => by
        refine Prod.ext ?_ ?_
        · funext i
          have hi : L < m (eLarge i).1 := (Finset.mem_filter.mp (eLarge i).2).2
          simp only [hi, ↓reduceDIte]
          exact cbZModCastEquiv_eq_of_eq (n := mL) (eLarge.symm_apply_apply i)
            (hmL_inv (eLarge i).1 (eLarge i).2) pL
        · funext i
          have hi : ¬ L < m (eSmall i).1 := by
            have := (Finset.mem_filter.mp (eSmall i).2).2; omega
          simp only [hi, ↓reduceDIte]
          exact cbZModCastEquiv_eq_of_eq (n := mS) (eSmall.symm_apply_apply i)
            (hmS_inv (eSmall i).1 (eSmall i).2) pS
      map_add' := fun _ _ => rfl }
  let eFull : H ≃+ H_L × H_S := e.trans eSplit
  have hprod_L : ∏ i : Fin LargeSet.card, mL i ≤ 2 ^ L := by
    have h1 : ∏ i : Fin LargeSet.card, mL i = ∏ i ∈ LargeSet, m i := by
      refine Finset.prod_bij (fun i _ => (eLarge i).1) (fun i _ => (eLarge i).2)
        (fun i₁ _ i₂ _ h => eLarge.injective (Subtype.ext h))
        (fun i hi => ⟨eLarge.symm ⟨i, hi⟩, Finset.mem_univ _, by simp⟩) (fun _ _ => rfl)
    rw [h1]
    exact (Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ _)
      (fun i _ _ => by have := hm2 i; omega)).trans hprod_le
  have hprod_S : ∏ i : Fin SmallSet.card, mS i ≤ 2 ^ L := by
    have h1 : ∏ i : Fin SmallSet.card, mS i = ∏ i ∈ SmallSet, m i := by
      refine Finset.prod_bij (fun i _ => (eSmall i).1) (fun i _ => (eSmall i).2)
        (fun i₁ _ i₂ _ h => eSmall.injective (Subtype.ext h))
        (fun i hi => ⟨eSmall.symm ⟨i, hi⟩, Finset.mem_univ _, by simp⟩) (fun _ _ => rfl)
    rw [h1]
    exact (Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ _)
      (fun i _ _ => by have := hm2 i; omega)).trans hprod_le
  have hLarge_or_Small : 1 ≤ LargeSet.card ∨ 1 ≤ SmallSet.card := by
    by_contra hboth
    push Not at hboth
    have hk0 : k = 0 := by
      have hdisj : Disjoint LargeSet SmallSet := by
        rw [Finset.disjoint_left]; intro i h1 h2
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
      have hunion : LargeSet ∪ SmallSet = Finset.univ := by
        ext i; simp only [LargeSet, SmallSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and, iff_true]; omega
      have hcard := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ, Fintype.card_fin] at hcard
      omega
    subst hk0
    simp at hprodN; omega
  -- Build combined separating list on `H_L × H_S`
  have hcomb_list :
      ∃ G_all : List (H_L × H_S),
        0 < G_all.length ∧
        G_all.length ≤ K_L * L ∧
        ∀ χ : AddChar (H_L × H_S) ℂ, χ ≠ 1 →
          σ * (G_all.length : ℝ) ≤
            ((G_all.countP (fun g => decide (‖(1 : ℂ) + χ g‖ ≤ 2 * c₁₆))) : ℝ) := by
    have hdecomp_char : ∀ χ : AddChar (H_L × H_S) ℂ, χ ≠ 1 →
        χ.compAddMonoidHom (AddMonoidHom.inl H_L H_S) ≠ 1 ∨
        χ.compAddMonoidHom (AddMonoidHom.inr H_L H_S) ≠ 1 := by
      intro χ hχ
      by_contra hboth
      push Not at hboth
      apply hχ
      ext ⟨x, y⟩
      have h1 : χ (x, 0) = 1 := congrArg (fun f : AddChar H_L ℂ => f x) hboth.1
      have h2 : χ (0, y) = 1 := congrArg (fun f : AddChar H_S ℂ => f y) hboth.2
      have hxy : (x, y) = (x, (0 : H_S)) + ((0 : H_L), y) := by ext <;> simp
      rw [hxy, AddChar.map_add_eq_mul, h1, h2, mul_one]; rfl
    by_cases hLc : 1 ≤ LargeSet.card <;> by_cases hSc : 1 ≤ SmallSet.card
    · -- Both large and small parts are nonempty
      obtain ⟨listL, hGL_pos, hGL_le, hGL_good⟩ :=
        exists_large_factors_separating_list hδ0 hδ1 hD hT hEnc hLc hL1 mL
          (fun i => (Finset.mem_filter.mp (eLarge i).2).2) hprod_L
      obtain ⟨listS, hGS_pos, hGS_le, hGS_good⟩ :=
        exists_small_factors_separating_list hδ0 hδ1 hD hT hEnc hSc hL1 mS
          (fun i => hm2 (eSmall i).1)
          (fun i => (Finset.mem_filter.mp (eSmall i).2).2)
          (fun i j hij => hm_chain _ _ (eSmall.monotone hij)) hprod_S
      let EL : List (H_L × H_S) := listL.map (fun x => (x, 0))
      let ES : List (H_L × H_S) := listS.map (fun y => (0, y))
      have hEL_pos : 0 < EL.length := by simpa [EL] using hGL_pos
      have hES_pos : 0 < ES.length := by simpa [ES] using hGS_pos
      refine ⟨balanceTwoLists EL ES, balanceTwoLists_length_pos hEL_pos hES_pos, ?_, ?_⟩
      · have hle := balanceTwoLists_length_le hEL_pos hES_pos
        simp only [EL, ES, List.length_map] at hle
        have hKL : max listL.length listS.length ≤
            max (3 * max 1088 (6528 * (7 + 2 * Nat.clog 2 (2 * D)))) 1536 * L := by
          have h1 : 3 * max (1088 * L) (6528 * (7 + 2 * Nat.clog 2 (2 * D)) * L) =
              3 * max 1088 (6528 * (7 + 2 * Nat.clog 2 (2 * D))) * L := by
            rw [← nat_mul_max_right, mul_assoc]
          rw [h1] at hGL_le
          have h2 := max_le_max hGL_le hGS_le
          rwa [← nat_mul_max_right] at h2
        have h3 := Nat.mul_le_mul_left 3 hKL
        rw [← mul_assoc] at h3
        exact hle.trans h3
      · intro χ hχ
        let pred : (H_L × H_S) → Bool := fun g => decide (‖(1 : ℂ) + χ g‖ ≤ 2 * c₁₆)
        rcases hdecomp_char χ hχ with hχL | hχS
        · have h1 := hGL_good (χ.compAddMonoidHom (AddMonoidHom.inl H_L H_S)) hχL
          have hEL_good : (δ / 384) * (EL.length : ℝ) ≤ (EL.countP pred : ℝ) := by
            simp only [EL, pred, List.length_map, List.countP_map]
            exact h1
          have hbal := balanceTwoLists_countP_left pred hEL_pos hES_pos hEL_good
          simpa only [show δ / 384 / 3 = σ by dsimp [σ]; ring] using hbal
        · have h1 := hGS_good (χ.compAddMonoidHom (AddMonoidHom.inr H_L H_S)) hχS
          have hES_good : (δ / 32) * (ES.length : ℝ) ≤ (ES.countP pred : ℝ) := by
            simp only [ES, pred, List.length_map, List.countP_map]
            exact h1
          have hbal := balanceTwoLists_countP_right pred hEL_pos hES_pos hES_good
          have hge : σ ≤ (δ / 32) / 3 := by dsimp [σ]; linarith
          have hlen_nn : (0 : ℝ) ≤ ((balanceTwoLists EL ES).length : ℝ) := Nat.cast_nonneg _
          nlinarith
    · -- Only large part is nonempty (`H_S` is trivial)
      have hS0 : SmallSet.card = 0 := by omega
      obtain ⟨listL, hGL_pos, hGL_le, hGL_good⟩ :=
        exists_large_factors_separating_list hδ0 hδ1 hD hT hEnc hLc hL1 mL
          (fun i => (Finset.mem_filter.mp (eLarge i).2).2) hprod_L
      let EL : List (H_L × H_S) := listL.map (fun x => (x, 0))
      refine ⟨EL, by simpa [EL] using hGL_pos, ?_, ?_⟩
      · simp only [EL, List.length_map]
        have h1 : 3 * max (1088 * L) (6528 * (7 + 2 * Nat.clog 2 (2 * D)) * L) =
            3 * max 1088 (6528 * (7 + 2 * Nat.clog 2 (2 * D))) * L := by
          rw [← nat_mul_max_right, mul_assoc]
        rw [h1] at hGL_le
        have hKL : 3 * max 1088 (6528 * (7 + 2 * Nat.clog 2 (2 * D))) ≤ K_L := by
          dsimp [K_L]; omega
        exact hGL_le.trans (Nat.mul_le_mul_right L hKL)
      · intro χ hχ
        have hSsub : Subsingleton H_S := by
          refine ⟨fun a b => ?_⟩; funext i; exact Fin.elim0 (hS0 ▸ i)
        have hχL : χ.compAddMonoidHom (AddMonoidHom.inl H_L H_S) ≠ 1 := by
          rcases hdecomp_char χ hχ with h | h
          · exact h
          · exfalso; apply h; ext y
            have hy0 : y = 0 := Subsingleton.elim y 0
            rw [hy0]; simp
        have h1 := hGL_good (χ.compAddMonoidHom (AddMonoidHom.inl H_L H_S)) hχL
        have hge : σ ≤ δ / 384 := by dsimp [σ]; linarith
        have h2 : (δ / 384) * (EL.length : ℝ) ≤
            (EL.countP (fun g => decide (‖(1 : ℂ) + χ g‖ ≤ 2 * c₁₆)) : ℝ) := by
          simp only [EL, List.length_map, List.countP_map]
          exact h1
        have hlen_nn : (0 : ℝ) ≤ (EL.length : ℝ) := Nat.cast_nonneg _
        nlinarith
    · -- Only small part is nonempty (`H_L` is trivial)
      have hL0 : LargeSet.card = 0 := by omega
      obtain ⟨listS, hGS_pos, hGS_le, hGS_good⟩ :=
        exists_small_factors_separating_list hδ0 hδ1 hD hT hEnc hSc hL1 mS
          (fun i => hm2 (eSmall i).1)
          (fun i => (Finset.mem_filter.mp (eSmall i).2).2)
          (fun i j hij => hm_chain _ _ (eSmall.monotone hij)) hprod_S
      let ES : List (H_L × H_S) := listS.map (fun y => (0, y))
      refine ⟨ES, by simpa [ES] using hGS_pos, ?_, ?_⟩
      · simp only [ES, List.length_map]
        have hKL : 1536 ≤ K_L := by dsimp [K_L]; omega
        exact hGS_le.trans (Nat.mul_le_mul_right L hKL)
      · intro χ hχ
        have hLsub : Subsingleton H_L := by
          refine ⟨fun a b => ?_⟩; funext i; exact Fin.elim0 (hL0 ▸ i)
        have hχS : χ.compAddMonoidHom (AddMonoidHom.inr H_L H_S) ≠ 1 := by
          rcases hdecomp_char χ hχ with h | h
          · exfalso; apply h; ext x
            have hx0 : x = 0 := Subsingleton.elim x 0
            rw [hx0]; simp
          · exact h
        have h1 := hGS_good (χ.compAddMonoidHom (AddMonoidHom.inr H_L H_S)) hχS
        have hge : σ ≤ δ / 32 := by dsimp [σ]; linarith
        have h2 : (δ / 32) * (ES.length : ℝ) ≤
            (ES.countP (fun g => decide (‖(1 : ℂ) + χ g‖ ≤ 2 * c₁₆)) : ℝ) := by
          simp only [ES, List.length_map, List.countP_map]
          exact h1
        have hlen_nn : (0 : ℝ) ≤ (ES.length : ℝ) := Nat.cast_nonneg _
        nlinarith
    · exfalso; rcases hLarge_or_Small with h | h <;> omega
  -- Delete zero entries, build disjoint pairs + symmetrize, transfer back to `H`
  obtain ⟨G_all, hGall_pos, hGall_le, hGall_good⟩ := hcomb_list
  let G_nz := G_all.filter (fun g => decide (g ≠ 0))
  have hGnz_le : G_nz.length ≤ G_all.length := List.length_filter_le _ _
  have hGnz_mem : ∀ g ∈ G_nz, g ≠ 0 := fun g hg => of_decide_eq_true (List.mem_filter.mp hg).2
  have hGnz_count : ∀ χ : AddChar (H_L × H_S) ℂ,
      G_all.countP (fun g => decide (‖(1 : ℂ) + χ g‖ ≤ 2 * c₁₆)) =
      G_nz.countP (fun g => decide (‖(1 : ℂ) + χ g‖ ≤ 2 * c₁₆)) := by
    intro χ
    have hzero_bad : ¬ ‖(1 : ℂ) + χ 0‖ ≤ 2 * c₁₆ := by
      rw [AddChar.map_zero_eq_one, show (1 : ℂ) + 1 = (2 : ℂ) by norm_num, Complex.norm_ofNat]
      linarith
    clear hGall_pos hGall_le hGall_good hGnz_le hGnz_mem
    induction G_all with
    | nil => simp [G_nz]
    | cons x xs ih =>
      simp only [G_nz, List.filter_cons, List.countP_cons]
      by_cases hx : x = 0
      · subst hx
        simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
          hzero_bad, add_zero]
        exact ih
      · simp only [ne_eq, hx, not_false_eq_true, decide_true, ↓reduceIte, List.countP_cons]
        exact congrArg (· + _) ih
  have hGnz_pos : 0 < G_nz.length := by
    -- Existence of a nontrivial character on `H_L × H_S` forces at least one hit in `G_nz`!
    have hcard_gt : 1 < Fintype.card (AddChar (H_L × H_S) ℂ) := by
      rw [AddChar.card_eq, ← Fintype.card_congr eFull.toEquiv]; exact hN
    obtain ⟨a_ch, b_ch, hab⟩ := Fintype.one_lt_card_iff.mp hcard_gt
    obtain ⟨χ₀, hχ₀⟩ : ∃ χ₀ : AddChar (H_L × H_S) ℂ, χ₀ ≠ 1 := by
      by_cases ha : a_ch = 1
      · exact ⟨b_ch, fun hb => hab (ha.trans hb.symm)⟩
      · exact ⟨a_ch, ha⟩
    have h1 := hGall_good χ₀ hχ₀
    rw [hGnz_count χ₀] at h1
    have hpos_rhs : (0 : ℝ) < (G_nz.countP (fun g => decide (‖(1 : ℂ) + χ₀ g‖ ≤ 2 * c₁₆)) : ℝ) := by
      have hσp : 0 < σ := by dsimp [σ]; positivity
      have hlenp : (0 : ℝ) < (G_all.length : ℝ) := Nat.cast_pos.mpr hGall_pos
      nlinarith
    have hcnt_pos : 0 < G_nz.countP (fun g => decide (‖(1 : ℂ) + χ₀ g‖ ≤ 2 * c₁₆)) := by
      exact_mod_cast hpos_rhs
    exact lt_of_lt_of_le hcnt_pos (List.countP_le_length)
  -- Convert `G_nz` to `Fin G_nz.length → H_L × H_S`
  let gFun : Fin G_nz.length → H_L × H_S := fun i => G_nz[i]
  have hsep_fin : ∀ χ : AddChar (H_L × H_S) ℂ, χ ≠ 1 →
      σ * (G_nz.length : ℝ) ≤
        ((Finset.univ.filter (fun i : Fin G_nz.length => ‖(1 : ℂ) + χ (gFun i)‖ ≤ 2 * c₁₆)).card : ℝ) := by
    intro χ hχ
    have h1 := hGall_good χ hχ
    rw [hGnz_count χ] at h1
    have hlen_le : (G_nz.length : ℝ) ≤ (G_all.length : ℝ) := by exact_mod_cast hGnz_le
    have hσ_nn : 0 ≤ σ := by dsimp [σ]; positivity
    have hcard_eq : (Finset.univ.filter (fun i : Fin G_nz.length =>
        ‖(1 : ℂ) + χ (gFun i)‖ ≤ 2 * c₁₆)).card =
        G_nz.countP (fun g => decide (‖(1 : ℂ) + χ g‖ ≤ 2 * c₁₆)) := by
      rw [Finset.card_filter]
      have h2 : ∀ (xs : List (H_L × H_S)) (p : H_L × H_S → Bool),
          ∑ i : Fin xs.length, (if p xs[i] then 1 else 0) = xs.countP p := by
        intro xs p
        induction xs with
        | nil => simp
        | cons x xs ih =>
          change ∑ i : Fin (xs.length + 1), (if p (x :: xs)[i.val] = true then 1 else 0) = List.countP p (x :: xs)
          rw [Fin.sum_univ_succ, List.countP_cons]
          simp only [Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ]
          have hsum_eq : (∑ i : Fin xs.length, if p xs[i.val] = true then 1 else 0) = List.countP p xs := ih
          rw [hsum_eq, add_comm]
          by_cases hpx : p x = true <;> simp [hpx]
      have h3 := h2 G_nz (fun g => decide (‖(1 : ℂ) + χ g‖ ≤ 2 * c₁₆))
      simpa [gFun] using h3
    rw [hcard_eq]
    nlinarith
  have hN_split : 1 < Fintype.card (H_L × H_S) := by rwa [← Fintype.card_congr eFull.toEquiv]
  obtain ⟨S_split, hS_ne, hS_sym, hS_card, hS_bias⟩ :=
    exists_symmetric_set_of_separating_list hN_split G_nz.length hGnz_pos gFun
      (fun i => hGnz_mem G_nz[i] (List.getElem_mem _))
      (by dsimp [σ]; positivity) (by dsimp [σ]; linarith) hc0 (le_of_lt hc_lt1) hsep_fin
  -- Map `S_split` back to `H` via `eFull.symm`
  let S : Finset H := S_split.map eFull.symm.toEquiv.toEmbedding
  have hS_ne' : S.Nonempty := hS_ne.map
  have hS_sym' : ∀ s ∈ S, -s ∈ S := by
    intro s hs
    rcases Finset.mem_map.mp hs with ⟨y, hy, rfl⟩
    exact Finset.mem_map.mpr ⟨-y, hS_sym y hy, map_neg eFull.symm y⟩
  have hS_card' : (S.card : ℝ) ≤ C_const * Real.log (Fintype.card H) := by
    rw [Finset.card_map]
    have h1 : S_split.card ≤ 4 * (K_L * L) + 2 := by omega
    have h2 : (S_split.card : ℝ) ≤ (4 * (K_L : ℝ) + 2) * (L : ℝ) := by
      have h1R : (S_split.card : ℝ) ≤ 4 * ((K_L : ℝ) * (L : ℝ)) + 2 := by exact_mod_cast h1
      have hLR : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
      nlinarith
    have hpos_coef : 0 ≤ 4 * (K_L : ℝ) + 2 := by positivity
    calc
      (S_split.card : ℝ) ≤ (4 * (K_L : ℝ) + 2) * (L : ℝ) := h2
      _ ≤ (4 * (K_L : ℝ) + 2) * ((2 / Real.log 2) * Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hL_le_log hpos_coef
      _ = C_const * Real.log (Fintype.card H) := by dsimp [C_const, N]; ring
  have hS_bias' : ∀ χ : AddChar H ℂ, χ ≠ 1 → charBias χ S ≤ ρ := by
    intro χ hχ
    rw [show S = S_split.map eFull.symm.toEquiv.toEmbedding from rfl, charBias_map_equiv]
    apply hS_bias
    intro h1
    apply hχ; ext x
    have := congrArg (fun f : AddChar (H_L × H_S) ℂ => f (eFull x)) h1
    simpa using this
  exact ⟨S, hS_ne', hS_sym', hS_card', hS_bias', generates_of_bias_lt_one hS_ne' hρ1 hS_bias'⟩

/-- **Corollary for `H = G^n`** (the exact open question of Jalan–Moshkovitz, FSTTCS 2021, §1.5):
    uniformly over all nontrivial finite abelian groups `G` and `n ≥ 1`, there is a symmetric
    expanding generating subset `S ⊆ G^n` of size `|S| ≤ C · n · log |G|` with constant bias `≤ ρ < 1`. -/
theorem jalan_moshkovitz_constant_bias_product :
    ∃ (ρ C : ℝ), 0 ≤ ρ ∧ ρ < 1 ∧ 0 < C ∧
      ∀ (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] (n : ℕ),
        1 < Fintype.card G → 1 ≤ n →
        ∃ S : Finset (Fin n → G),
          S.Nonempty ∧
          (∀ s ∈ S, -s ∈ S) ∧
          (S.card : ℝ) ≤ C * (n : ℝ) * Real.log (Fintype.card G) ∧
          (∀ χ : AddChar (Fin n → G) ℂ, χ ≠ 1 → charBias χ S ≤ ρ) ∧
          AddSubgroup.closure (S : Set (Fin n → G)) = ⊤ := by
  obtain ⟨ρ, C, hρ0, hρ1, hC, hmain⟩ := jalan_moshkovitz_constant_bias
  refine ⟨ρ, C, hρ0, hρ1, hC, ?_⟩
  intro G _ _ _ n hG hn
  have hcard : Fintype.card (Fin n → G) = (Fintype.card G) ^ n := by simp
  have hN : 1 < Fintype.card (Fin n → G) := by
    rw [hcard]
    exact one_lt_pow₀ hG (by omega)
  obtain ⟨S, hne, hsym, hsz, hbias, hgen⟩ := hmain (Fin n → G) hN
  refine ⟨S, hne, hsym, ?_, hbias, hgen⟩
  rw [hcard, Nat.cast_pow, Real.log_pow] at hsz
  linarith

end JalanMoshkovitz
