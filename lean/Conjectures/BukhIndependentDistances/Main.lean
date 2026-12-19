import Conjectures.BukhIndependentDistances.Geometry
import Conjectures.BukhIndependentDistances.Indep
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# Bukh independent distances: the final theorem

For every number of colours `q` there are finitely many positive distances, algebraically
independent over `ℚ`, and a finite set of points of `ℝ³` whose distance graph has no proper
`q`-colouring (`finite.md`). Hence no bound on the chromatic number depending only on the
dimension exists, which answers Bukh's question negatively in dimension three and above.
-/

namespace BukhIndependentDistances

open Finset

/-- The distance graph on `ℝⁿ` with forbidden distance set `D`: two distinct points are adjacent
when their Euclidean distance lies in `D`. -/
def distGraph (n : ℕ) (D : Set ℝ) : SimpleGraph (EuclideanSpace ℝ (Fin n)) where
  Adj x y := x ≠ y ∧ dist x y ∈ D
  symm := ⟨fun x y h => ⟨h.1.symm, by rw [dist_comm]; exact h.2⟩⟩
  loopless := ⟨fun x h => h.1 rfl⟩

variable {d : ℕ}

lemma emb_xv_ne_zero (bv : Fin d → ℂ) (hd : 0 < d) (hinj : ∀ x, emb bv x = 0 → x = 0)
    {N : ℕ} (y : Fin d → Fin N) : emb bv (xv y) ≠ 0 := by
  intro h
  have := congrFun (hinj _ h) ⟨0, hd⟩
  unfold xv at this
  simp only [Pi.zero_apply] at this
  omega

lemma sum_sign (ι : Type*) [Fintype ι] [DecidableEq ι] (P : Finset ι) :
    ∑ i, (if i ∈ P then (1 : ℝ) else -1) = 2 * P.card - Fintype.card ι := by
  have : ∀ i, (if i ∈ P then (1 : ℝ) else -1) = 2 * (if i ∈ P then 1 else 0) - 1 := by
    intro i; split_ifs <;> ring
  simp_rw [this]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
  simp

/-- **Main theorem (finite form).** For every `q` there are `k` positive distances, algebraically
independent over `ℚ`, and a finite set of points in `ℝ³` whose distance graph is not
`q`-colourable. -/
theorem exists_finite_not_colorable (q : ℕ) :
    ∃ (k : ℕ) (D : Fin k → ℝ), (∀ i, 0 < D i) ∧ AlgebraicIndependent ℚ D ∧
      ∃ P : Finset (EuclideanSpace ℝ (Fin 3)),
        ¬ ((distGraph 3 (Set.range D)).induce (P : Set (EuclideanSpace ℝ (Fin 3)))).Colorable q := by
  classical
  -- reduce to `q ≥ 1`
  suffices h : ∀ q : ℕ, 0 < q → ∃ (k : ℕ) (D : Fin k → ℝ), (∀ i, 0 < D i) ∧
      AlgebraicIndependent ℚ D ∧ ∃ P : Finset (EuclideanSpace ℝ (Fin 3)),
        ¬ ((distGraph 3 (Set.range D)).induce (P : Set (EuclideanSpace ℝ (Fin 3)))).Colorable q by
    obtain ⟨k, D, hD, hI, P, hP⟩ := h (q + 1) (Nat.succ_pos q)
    exact ⟨k, D, hD, hI, P, fun hc => hP (hc.mono (Nat.le_succ q))⟩
  intro q hq
  obtain ⟨d, S, H, a0, bv, C, hd, hG, hpar, hodd, hC, hinj, hRu, hRc⟩ := construct q hq
  obtain ⟨t0, ht0⟩ := hodd
  have hcard : Fintype.card S.Idx = S.J * S.N ^ d := by simp [Setup.Idx]
  set kk := Fintype.card S.Idx with hkk
  have hb : 2 * (t0 + 1) = kk + 1 := by rw [hcard, ht0]; ring
  have hkpos : (0 : ℝ) < kk := by
    have : 0 < kk := by omega
    exact_mod_cast this
  -- radii
  have hrad : ∀ i, 0 < S.rad bv C i := by
    intro i
    unfold Setup.rad
    have hL : (0 : ℝ) < S.L := by have := hG.L_pos; exact_mod_cast (by omega : 0 < S.L)
    have hCr : (0 : ℝ) < C := by exact_mod_cast hC
    have hE := norm_pos_iff.2 (emb_xv_ne_zero bv hd hinj i.2)
    positivity
  -- choose the distances
  set lo : S.Idx → ℝ := fun i => Real.sqrt (S.rad bv C i ^ 2 * (2 - 1 / kk)) with hlo
  set hi : S.Idx → ℝ := fun i => Real.sqrt (S.rad bv C i ^ 2 * (2 + 1 / kk)) with hhi
  have hk1 : 1 / (kk : ℝ) ≤ 1 := by
    rw [div_le_one hkpos]
    have : 1 ≤ kk := by omega
    exact_mod_cast this
  have hk0 : 0 < 1 / (kk : ℝ) := by positivity
  have hlohi : ∀ i, lo i < hi i := by
    intro i
    have := hrad i
    refine Real.sqrt_lt_sqrt (by nlinarith) ?_
    have : 0 < S.rad bv C i ^ 2 := by positivity
    nlinarith
  obtain ⟨D, hDI, hDmem⟩ := exists_algIndep lo hi hlohi
  have hDpos : ∀ i, 0 < D i := fun i =>
    lt_of_le_of_lt (Real.sqrt_nonneg _) (hDmem i).1
  have hDsq : ∀ i, S.rad bv C i ^ 2 * (2 - 1 / kk) < D i ^ 2 ∧
      D i ^ 2 < S.rad bv C i ^ 2 * (2 + 1 / kk) := by
    intro i
    exact ⟨(Real.sqrt_lt' (hDpos i)).1 (hDmem i).1, (Real.lt_sqrt (hDpos i).le).1 (hDmem i).2⟩
  set t : S.Idx → ℝ := fun i => D i ^ 2 / (2 * S.rad bv C i ^ 2) with ht
  have htD : ∀ i, 2 * t i * S.rad bv C i ^ 2 = D i ^ 2 := by
    intro i
    have := hrad i
    simp only [ht]; field_simp
  have htclose : ∀ i, |t i - 1| < 1 / (2 * kk) := by
    intro i
    have hr := hrad i
    have hr2 : 0 < S.rad bv C i ^ 2 := by positivity
    obtain ⟨h1, h2⟩ := hDsq i
    rw [abs_lt]
    have e1 : t i - 1 = (D i ^ 2 - 2 * S.rad bv C i ^ 2) / (2 * S.rad bv C i ^ 2) := by
      simp only [ht]; field_simp
    have e2 : 1 / (2 * (kk : ℝ)) = (S.rad bv C i ^ 2 * (1 / kk)) / (2 * S.rad bv C i ^ 2) := by
      field_simp
    rw [e1, e2]
    constructor
    · rw [neg_div', div_lt_div_iff_of_pos_right (by positivity)]; nlinarith
    · rw [div_lt_div_iff_of_pos_right (by positivity)]; nlinarith
  have hwt : ∀ P : Finset S.Idx, P.card = t0 + 1 → 0 ≤ S.wt t P := by
    intro P hP
    have hterm : ∀ i, (if i ∈ P then (1 : ℝ) else -1) - 1 / (2 * kk) ≤
        (if i ∈ P then t i else -t i) := by
      intro i
      have := abs_lt.1 (htclose i)
      split_ifs <;> linarith
    have hsum := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset S.Idx)) => hterm i)
    rw [Finset.sum_sub_distrib, sum_sign, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    unfold Setup.wt
    have hPr : (P.card : ℝ) = t0 + 1 := by rw [hP]; push_cast; ring
    have hbr : 2 * ((t0 : ℝ) + 1) = kk + 1 := by exact_mod_cast hb
    rw [hPr, ← hkk] at hsum
    have : (kk : ℝ) * (1 / (2 * kk)) = 1 / 2 := by field_simp
    linarith
  -- the obstruction
  obtain ⟨B, hB⟩ := S.lattice_obstruction hG q hq (t0 + 1) hb hpar
  set Tm := S.T bv C t with hTm
  refine ⟨kk, D ∘ (Fintype.equivFin S.Idx).symm, fun i => hDpos _,
    (algebraicIndependent_equiv (Fintype.equivFin S.Idx).symm).2 hDI, B.image Tm, ?_⟩
  rintro ⟨col⟩
  let c : (S.Lat → ℤ) → Fin q := fun v =>
    if h : Tm v ∈ (B.image Tm : Set (EuclideanSpace ℝ (Fin 3))) then col ⟨Tm v, h⟩ else ⟨0, hq⟩
  obtain ⟨v, hv, ω, hvω, hc⟩ := hB c
  have hm1 : Tm v ∈ (B.image Tm : Set (EuclideanSpace ℝ (Fin 3))) := by
    rw [Finset.coe_image]; exact Set.mem_image_of_mem _ hv
  have hm2 : Tm (v + S.shift (t0 + 1) ω) ∈ (B.image Tm : Set (EuclideanSpace ℝ (Fin 3))) := by
    rw [Finset.coe_image]; exact Set.mem_image_of_mem _ hvω
  have hcol : col ⟨Tm v, hm1⟩ = col ⟨Tm (v + S.shift (t0 + 1) ω), hm2⟩ := by
    simp only [c] at hc
    rwa [dite_eq_left hm1, dite_eq_left hm2] at hc
  have hdist : dist (Tm v) (Tm (v + S.shift (t0 + 1) ω)) = D ω.1.1.2 := by
    have h1 := S.dist_T_shift bv C t (t0 + 1) hb hG.m_pos hRu hRc hwt v ω
    rw [htD] at h1
    exact (pow_left_inj₀ dist_nonneg (hDpos _).le two_ne_zero).1 h1
  have hadj : ((distGraph 3 (Set.range (D ∘ (Fintype.equivFin S.Idx).symm))).induce
      (B.image Tm : Set (EuclideanSpace ℝ (Fin 3)))).Adj ⟨Tm v, hm1⟩
        ⟨Tm (v + S.shift (t0 + 1) ω), hm2⟩ := by
    show (distGraph 3 _).Adj (Tm v) (Tm (v + S.shift (t0 + 1) ω))
    refine ⟨fun h => ?_, ?_⟩
    · have := hDpos ω.1.1.2
      rw [← hdist, h, dist_self] at this
      exact lt_irrefl _ this
    · rw [hdist]
      exact ⟨Fintype.equivFin S.Idx ω.1.1.2, by simp⟩
  exact col.valid hadj hcol

/-- **Bukh's question has a negative answer in `ℝ³`.** There is no bound `C` such that for every
`k` and every `k` positive distances algebraically independent over `ℚ`, every finite point set
of `ℝ³` has a proper `C`-colouring of its distance graph. -/
theorem bukh_question_false_finite :
    ¬ ∃ C : ℕ, ∀ (k : ℕ) (D : Fin k → ℝ), (∀ i, 0 < D i) → AlgebraicIndependent ℚ D →
      ∀ P : Finset (EuclideanSpace ℝ (Fin 3)),
        ((distGraph 3 (Set.range D)).induce (P : Set (EuclideanSpace ℝ (Fin 3)))).Colorable C := by
  rintro ⟨C, hC⟩
  obtain ⟨k, D, hD, hI, P, hP⟩ := exists_finite_not_colorable C
  exact hP (hC k D hD hI P)

/-- **Bukh's question, whole-space form.** The chromatic number of the distance graph of `ℝ³`
with `k` algebraically independent forbidden distances is not bounded independently of `k`. -/
theorem bukh_question_false :
    ¬ ∃ C : ℕ, ∀ (k : ℕ) (D : Fin k → ℝ), (∀ i, 0 < D i) → AlgebraicIndependent ℚ D →
      (distGraph 3 (Set.range D)).Colorable C := by
  rintro ⟨C, hC⟩
  obtain ⟨k, D, hD, hI, P, hP⟩ := exists_finite_not_colorable C
  obtain ⟨col⟩ := hC k D hD hI
  exact hP ⟨col.comp (SimpleGraph.Embedding.induce _).toHom⟩

/-- Zero padding `ℝ³ → ℝⁿ` for `n ≥ 3`. -/
noncomputable def pad (n : ℕ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n => if h : (i : ℕ) < 3 then x.ofLp ⟨i, h⟩ else 0)

lemma dist_pad (n : ℕ) (hn : 3 ≤ n) (x y : EuclideanSpace ℝ (Fin 3)) :
    dist (pad n x) (pad n y) = dist x y := by
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  congr 1
  symm
  refine Fintype.sum_of_injective (Fin.castLE hn) (Fin.castLE_injective hn) _ _ ?_ ?_
  · intro i hi
    have h3 : ¬ (i : ℕ) < 3 := by
      intro h; exact hi ⟨⟨i, h⟩, Fin.ext (by simp)⟩
    simp [pad, h3]
  · intro j
    simp [pad, j.isLt]

lemma colorable_of_dim (n : ℕ) (hn : 3 ≤ n) (D : Set ℝ) (C : ℕ)
    (h : (distGraph n D).Colorable C) : (distGraph 3 D).Colorable C := by
  obtain ⟨col⟩ := h
  refine ⟨col.comp ⟨pad n, fun {x y} hxy => ⟨fun he => hxy.1 ?_, ?_⟩⟩⟩
  · have := dist_pad n hn x y
    rw [he, dist_self] at this
    exact dist_eq_zero.1 this.symm
  · rw [dist_pad n hn]; exact hxy.2

/-- **Bukh's question has a negative answer in every dimension `n ≥ 3`.** -/
theorem bukh_question_false_dim (n : ℕ) (hn : 3 ≤ n) :
    ¬ ∃ C : ℕ, ∀ (k : ℕ) (D : Fin k → ℝ), (∀ i, 0 < D i) → AlgebraicIndependent ℚ D →
      (distGraph n (Set.range D)).Colorable C := by
  rintro ⟨C, hC⟩
  exact bukh_question_false ⟨C, fun k D hD hI => colorable_of_dim n hn _ C (hC k D hD hI)⟩

end BukhIndependentDistances
