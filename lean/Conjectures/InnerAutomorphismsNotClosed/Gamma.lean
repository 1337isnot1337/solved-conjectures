import Conjectures.InnerAutomorphismsNotClosed.Matrices
import Mathlib.LinearAlgebra.Matrix.CharP
import Mathlib.RingTheory.AdjoinRoot

/-!
# Lemma 2

`GamL p` is the group `Γ` over `Λ = 𝔽_p[t]`, `Zc p` its subgroup `Z` and `cong p k` the congruence
subgroup `Γ(k)`.  `jH : SL₃(𝔽_p) → Γ` is the embedding of `H`.

* `lemma2a`, `lemma2b`: parts (a) and (b) of Lemma 2.
* `zc_central`, `zc_le`, `cong_finite`, `cong_one_pow`, `eq_one_of_jH_mem`, `eq_one_of_mem_cong`,
  `mem_zc_of_forall`: the statements of part (c).
-/

namespace InnerAutomorphismsNotClosed

open Matrix Polynomial

variable (p : ℕ) [hp : Fact p.Prime]

/-- The group `Γ` of the written proof. -/
abbrev GamL : Type := Gam (ZMod p)[X]

/-- The finite group `H = SL₃(𝔽_p)`. -/
abbrev HH : Type := SL3 (ZMod p)

/-- The embedding of `H` into `Γ` as the group of constant block diagonal matrices. -/
noncomputable def jH : HH p →* GamL p := (gmap Polynomial.C).comp emb

/-- The congruence subgroup `Γ(k)`. -/
noncomputable def cong (k : ℕ) : Subgroup (GamL p) :=
  (gmap (Ideal.Quotient.mk (Ideal.span {(X : (ZMod p)[X]) ^ k}))).ker

noncomputable instance (k : ℕ) : (cong p k).Normal := MonoidHom.normal_ker _

/-- The central subgroup `Z = {x₀₄(c) : t ∣ c}`. -/
noncomputable def Zc : Subgroup (GamL p) where
  carrier := {g | ∃ c : (ZMod p)[X], X ∣ c ∧ g = xg 0 4 (by decide) (by decide) c}
  one_mem' := ⟨0, dvd_zero _, Subtype.ext (xm_zero 0 4).symm⟩
  mul_mem' := by
    rintro _ _ ⟨c, hc, rfl⟩ ⟨d, hd, rfl⟩
    exact ⟨c + d, dvd_add hc hd, Subtype.ext (xm_add 0 4 c d).symm⟩
  inv_mem' := by
    rintro _ ⟨c, hc, rfl⟩
    exact ⟨-c, (dvd_neg).2 hc, Subtype.ext (xm_neg 0 4 c).symm⟩

variable {p}

theorem mem_cong {k : ℕ} {g : GamL p} :
    g ∈ cong p k ↔ ∀ i j, X ^ k ∣ g.1 i j - (1 : Matrix (Fin 5) (Fin 5) (ZMod p)[X]) i j := by
  have h1 : g ∈ cong p k ↔ ∀ i j, Ideal.Quotient.mk (Ideal.span {(X : (ZMod p)[X]) ^ k}) (g.1 i j) =
      Ideal.Quotient.mk (Ideal.span {(X : (ZMod p)[X]) ^ k})
        ((1 : Matrix (Fin 5) (Fin 5) (ZMod p)[X]) i j) := by
    rw [cong, MonoidHom.mem_ker]
    have e : ∀ i j, (1 : Matrix (Fin 5) (Fin 5) ((ZMod p)[X] ⧸ Ideal.span {(X : (ZMod p)[X]) ^ k})) i j =
        Ideal.Quotient.mk (Ideal.span {(X : (ZMod p)[X]) ^ k})
          ((1 : Matrix (Fin 5) (Fin 5) (ZMod p)[X]) i j) := fun i j => by
      rw [Matrix.one_apply, Matrix.one_apply, apply_ite (Ideal.Quotient.mk _), map_one, map_zero]
    constructor
    · intro h i j
      rw [← e, ← gmap_apply, h]; rfl
    · intro h
      refine Subtype.ext (Subtype.ext (Matrix.ext fun i j => ?_))
      exact (h i j).trans (e i j).symm
  rw [h1]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]

theorem cong_anti {k l : ℕ} (h : k ≤ l) : cong p l ≤ cong p k := fun _ hg =>
  mem_cong.2 fun i j => (pow_dvd_pow _ h).trans (mem_cong.1 hg i j)

/-- **Lemma 2(c)**: `Γ / Γ(k)` is finite. -/
instance cong_finite (k : ℕ) : Finite (GamL p ⧸ cong p k) := by
  have h1 : Module.Finite (ZMod p) ((ZMod p)[X] ⧸ Ideal.span {(X : (ZMod p)[X]) ^ k}) :=
    Polynomial.Monic.finite_adjoinRoot (monic_X_pow k)
  have h2 : Finite ((ZMod p)[X] ⧸ Ideal.span {(X : (ZMod p)[X]) ^ k}) :=
    Module.finite_of_finite (ZMod p)
  have h3 : Finite (SL5 ((ZMod p)[X] ⧸ Ideal.span {(X : (ZMod p)[X]) ^ k})) :=
    inferInstanceAs (Finite {A : Matrix (Fin 5) (Fin 5) _ // A.det = 1})
  exact Finite.of_injective _ (QuotientGroup.kerLift_injective
    (gmap (Ideal.Quotient.mk (Ideal.span {(X : (ZMod p)[X]) ^ k}))))

/-- **Lemma 2(c)**: `⋂ Γ(k) = 1`. -/
theorem eq_one_of_mem_cong {g : GamL p} (h : ∀ k, g ∈ cong p k) : g = 1 := by
  refine Subtype.ext (Subtype.ext (Matrix.ext fun i j => sub_eq_zero.1 ?_))
  by_contra hne
  exact ((monic_X_pow _).not_dvd_of_natDegree_lt hne
    (by rw [natDegree_X_pow]; exact Nat.lt_succ_self _)) (mem_cong.1 (h _) i j)

/-- **Lemma 2(c)**: `Γ(1) / Γ(k)` is a `p`-group. -/
theorem cong_one_pow {g : GamL p} (hg : g ∈ cong p 1) (k : ℕ) : g ^ p ^ k ∈ cong p k := by
  choose M hM using mem_cong.1 hg
  let M' : Matrix (Fin 5) (Fin 5) (ZMod p)[X] := Matrix.of M
  have h1 : (g.1 : Matrix (Fin 5) (Fin 5) (ZMod p)[X]) = 1 + (X : (ZMod p)[X]) • M' := by
    ext1 i j
    rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ← sub_eq_iff_eq_add', hM, pow_one]; rfl
  have h2 : ((g ^ p ^ k : GamL p).1 : Matrix (Fin 5) (Fin 5) (ZMod p)[X]) =
      1 + (X : (ZMod p)[X]) ^ p ^ k • M' ^ p ^ k := by
    rw [Subgroup.coe_pow, SpecialLinearGroup.coe_pow, h1,
      add_pow_char_pow_of_commute _ _ (Commute.one_left _), one_pow, smul_pow]
  refine mem_cong.2 fun i j => ?_
  have h3 : (g ^ p ^ k : GamL p).1 i j = (1 + (X : (ZMod p)[X]) ^ p ^ k • M' ^ p ^ k) i j :=
    congrFun (congrFun h2 i) j
  rw [h3, Matrix.add_apply, add_sub_cancel_left, Matrix.smul_apply, smul_eq_mul]
  exact Dvd.dvd.mul_right (pow_dvd_pow _ (Nat.lt_pow_self hp.1.one_lt).le) _

theorem jH_apply (u : HH p) (i j : Fin 5) : (jH p u).1 i j = C (embMat u.1 i j) := rfl

/-- **Lemma 2(c)**: `H ∩ Γ(1) = 1`. -/
theorem eq_one_of_jH_mem {u : HH p} (h : jH p u ∈ cong p 1) : u = 1 := by
  refine Subtype.ext (Matrix.ext fun i j => ?_)
  have h1 := mem_cong.1 h i.succ.castSucc j.succ.castSucc
  have h2 : embMat u.1 i.succ.castSucc j.succ.castSucc = u.1 i j := by
    fin_cases i <;> fin_cases j <;> rfl
  have h3 : (1 : Matrix (Fin 5) (Fin 5) (ZMod p)[X]) i.succ.castSucc j.succ.castSucc =
      C ((1 : Matrix (Fin 3) (Fin 3) (ZMod p)) i j) := by
    rw [Matrix.one_apply, Matrix.one_apply, apply_ite C, map_one, map_zero]
    simp [Fin.ext_iff]
  rw [jH_apply, h2, h3, ← C_sub, pow_one, X_dvd_iff, coeff_C_zero] at h1
  exact sub_eq_zero.1 h1

theorem jH_injective : Function.Injective (jH p) :=
  (injective_iff_map_eq_one _).2 fun _ h => eq_one_of_jH_mem (h ▸ one_mem _)

theorem xg04_apply (c : (ZMod p)[X]) (i j : Fin 5) :
    (xg 0 4 (by decide) (by decide) c : GamL p).1 i j =
      (1 : Matrix (Fin 5) (Fin 5) (ZMod p)[X]) i j + if 0 = i ∧ 4 = j then c else 0 := by
  rw [Matrix.one_apply]; exact xm_apply (i := 0) (j := 4) (by decide) c i j

/-- **Lemma 2(c)**: `Z ≤ Γ(1)`. -/
theorem zc_le : Zc p ≤ cong p 1 := by
  rintro _ ⟨c, hc, rfl⟩
  refine mem_cong.2 fun i j => ?_
  rw [xg04_apply, add_sub_cancel_left, pow_one]
  split_ifs
  exacts [hc, dvd_zero _]

/-- **Lemma 2(c)**: `Z` is central. -/
theorem zc_central {z : GamL p} (hz : z ∈ Zc p) (g : GamL p) : g * z = z * g := by
  obtain ⟨c, -, rfl⟩ := hz
  refine Subtype.ext (Subtype.ext ?_)
  change g.1.1 * (xm 0 4 c).1 = (xm 0 4 c).1 * g.1.1
  have e : (xm 0 4 c).1 = 1 + Matrix.single 0 4 c := xm_coe (i := 0) (j := 4) (by decide) c
  rw [e, mul_add, add_mul, mul_one, one_mul]
  congr 1
  ext1 i j
  have h1 : g.1.1 i 0 = if i = 0 then 1 else 0 := g.2.1 i
  have h2 : g.1.1 4 j = if j = 4 then 1 else 0 := g.2.2 j
  by_cases hi : i = 0
  · subst hi
    rw [Matrix.single_mul_apply_same, h2]
    by_cases hj : j = 4
    · subst hj; rw [Matrix.mul_single_apply_same, h1]; simp
    · rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hj, ite_eq_right hj, mul_zero]
  · rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ hi]
    by_cases hj : j = 4
    · subst hj; rw [Matrix.mul_single_apply_same, h1, ite_eq_right hi, zero_mul]
    · rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hj]

instance : (Zc p).Normal :=
  ⟨fun z hz g => by rw [zc_central hz, mul_inv_cancel_right]; exact hz⟩

/-- The elements of `Z Γ(k)` are congruent to elements of `Z`. -/
theorem exists_of_mem_sup {k : ℕ} {g : GamL p} (h : g ∈ Zc p ⊔ cong p k) :
    ∃ c : (ZMod p)[X], X ∣ c ∧ ∀ i j, X ^ k ∣ g.1 i j -
      ((1 : Matrix (Fin 5) (Fin 5) (ZMod p)[X]) i j + if 0 = i ∧ 4 = j then c else 0) := by
  obtain ⟨z, hz, g', hg', e⟩ := Subgroup.mem_sup_of_normal_left.1 h
  obtain ⟨c, hc, e'⟩ := hz
  rw [e'] at e
  refine ⟨c, hc, fun i j => ?_⟩
  have h3 : g.1 i j = g'.1 i j + if i = 0 then c * g'.1 4 j else 0 := by
    rw [← e]; exact xm_mul (i := 0) (j := 4) (by decide) c g'.1 i j
  have h4 : (if i = 0 then c * g'.1 4 j else 0) = if 0 = i ∧ 4 = j then c else 0 := by
    rw [g'.2.2 j]
    by_cases hi : i = 0 <;> by_cases hj : j = 4 <;> simp [hi, hj, eq_comm]
  rw [h3, h4, add_sub_add_right_eq_sub]
  exact mem_cong.1 hg' i j

/-- **Lemma 2(c)**: `⋂ Z Γ(k) = Z`. -/
theorem mem_zc_of_forall {g : GamL p} (h : ∀ k, g ∈ Zc p ⊔ cong p k) : g ∈ Zc p := by
  have h1 := fun k => exists_of_mem_sup (h k)
  have h2 : ∀ i j, ¬(0 = i ∧ 4 = j) →
      g.1 i j = (1 : Matrix (Fin 5) (Fin 5) (ZMod p)[X]) i j := by
    intro i j hij
    refine sub_eq_zero.1 ?_
    by_contra hne
    obtain ⟨c, -, hc⟩ := h1 ((g.1 i j - (1 : Matrix (Fin 5) (Fin 5) (ZMod p)[X]) i j).natDegree + 1)
    have h3 := hc i j
    rw [ite_eq_right hij, add_zero] at h3
    exact (monic_X_pow _).not_dvd_of_natDegree_lt hne
      (by rw [natDegree_X_pow]; exact Nat.lt_succ_self _) h3
  refine ⟨g.1 0 4, ?_, ?_⟩
  · obtain ⟨c, hc, h3⟩ := h1 1
    have h4 := h3 0 4
    rw [ite_eq_left ⟨rfl, rfl⟩, pow_one, Matrix.one_apply, ite_eq_right (by decide), zero_add] at h4
    exact (dvd_sub_left hc).1 h4
  · refine Subtype.ext (Subtype.ext (Matrix.ext fun i j => ?_))
    refine Eq.trans ?_ (xg04_apply _ i j).symm
    by_cases hij : 0 = i ∧ 4 = j
    · obtain ⟨rfl, rfl⟩ := hij
      rw [ite_eq_left ⟨rfl, rfl⟩, Matrix.one_apply, ite_eq_right (by decide), zero_add]
    · rw [ite_eq_right hij, add_zero]; exact h2 i j hij

theorem xm_pow {R : Type} [CommRing R] (i j : Fin 5) (c : R) (n : ℕ) : xm i j c ^ n = xm i j (n • c) := by
  induction n with
  | zero => rw [pow_zero, zero_smul, xm_zero]
  | succ n ih => rw [pow_succ, ih, ← xm_add, succ_nsmul]

theorem zc_pow {z : GamL p} (hz : z ∈ Zc p) : z ^ p = 1 := by
  obtain ⟨c, -, rfl⟩ := hz
  refine Subtype.ext ((xm_pow 0 4 c p).trans ?_)
  rw [nsmul_eq_mul, CharP.cast_eq_zero, zero_mul, xm_zero]; rfl

instance : Infinite (Zc p) := by
  refine Infinite.of_injective (fun n : ℕ =>
    (⟨xg 0 4 (by decide) (by decide) (X ^ (n + 1)), _, dvd_pow_self X n.succ_ne_zero, rfl⟩ : Zc p))
    fun m n h => ?_
  have h1 : (xg 0 4 (by decide) (by decide) (X ^ (m + 1)) : GamL p).1 0 4 =
    (xg 0 4 (by decide) (by decide) (X ^ (n + 1)) : GamL p).1 0 4 :=
      congrArg (fun z : Zc p => z.1.1 0 4) h
  rw [xg04_apply, xg04_apply, ite_eq_left ⟨rfl, rfl⟩, ite_eq_left ⟨rfl, rfl⟩] at h1
  have h2 := congrArg natDegree (add_left_cancel h1)
  rw [natDegree_X_pow, natDegree_X_pow] at h2
  exact Nat.succ_injective h2

/-- **Lemma 2(b)**: the normal closure of `x₁₂(1)` in `Γ` is `Γ`. -/
theorem lemma2b : Subgroup.normalClosure {(xg 1 2 (by decide) (by decide) 1 : GamL p)} = ⊤ :=
  eq_top_of_xg_mem (Subgroup.subset_normalClosure rfl)

/-- **Lemma 2(a)**: `Γ` is finitely generated. -/
theorem lemma2a : Group.FG (GamL p) := by
  let T : Set (SL5 (ZMod p)[X]) :=
    (fun q : Fin 5 × Fin 5 × Bool => xm q.1 q.2.1 (if q.2.2 then X else 1)) ''
      {q | q.1 ≠ 4 ∧ q.2.1 ≠ 0 ∧ q.1 ≠ q.2.1}
  have hT : T.Finite := Set.toFinite _
  let N := Subgroup.closure T
  have hone : ∀ i j : Fin 5, i ≠ 4 → j ≠ 0 → i ≠ j → xm i j 1 ∈ N := fun i j h1 h2 h3 =>
    Subgroup.subset_closure ⟨(i, j, false), ⟨h1, h2, h3⟩, by simp⟩
  have hX : ∀ i j : Fin 5, i ≠ 4 → j ≠ 0 → i ≠ j → xm i j X ∈ N := fun i j h1 h2 h3 =>
    Subgroup.subset_closure ⟨(i, j, true), ⟨h1, h2, h3⟩, by simp⟩
  have hcomm : ∀ {i j k : Fin 5}, i ≠ j → j ≠ k → i ≠ k → ∀ {a b : (ZMod p)[X]}, xm i j a ∈ N →
      xm j k b ∈ N → xm i k (a * b) ∈ N := by
    intro i j k h1 h2 h3 a b ha hb
    rw [← xm_comm h1 h2 h3]
    exact mul_mem (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb)
  have hpow : ∀ m : ℕ, ∀ i k : Fin 5, i ≠ 0 → i ≠ 4 → k ≠ 0 → k ≠ 4 → i ≠ k →
      xm i k (X ^ m) ∈ N := by
    intro m
    induction m with
    | zero => intro i k _ h2 h3 _ h5; rw [pow_zero]; exact hone i k h2 h3 h5
    | succ m ih =>
      intro i k h1 h2 h3 h4 h5
      obtain ⟨j, j0, j4, ji, jk⟩ : ∃ j : Fin 5, j ≠ 0 ∧ j ≠ 4 ∧ i ≠ j ∧ j ≠ k := by
        revert i k; decide
      rw [pow_succ]
      exact hcomm ji jk h5 (ih i j h1 h2 j0 j4 ji) (hX j k j4 h3 jk)
  have hall : ∀ i k : Fin 5, i ≠ 0 → i ≠ 4 → k ≠ 0 → k ≠ 4 → i ≠ k → ∀ a : (ZMod p)[X],
      xm i k a ∈ N := by
    intro i k h1 h2 h3 h4 h5 a
    induction a using Polynomial.induction_on' with
    | add a b ha hb => rw [xm_add]; exact mul_mem ha hb
    | monomial n c =>
      have e : monomial n c = c.val • (X : (ZMod p)[X]) ^ n := by
        rw [nsmul_eq_mul, ← C_mul_X_pow_eq_monomial, ← map_natCast C, ZMod.natCast_zmod_val]
      rw [e, ← xm_pow]
      exact pow_mem (hpow n i k h1 h2 h3 h4 h5) _
  have h0 : ∀ j : Fin 5, j ≠ 0 → j ≠ 4 → ∀ a : (ZMod p)[X], xm 0 j a ∈ N := by
    intro j h1 h2 a
    obtain ⟨i, i0, i4, ij⟩ : ∃ i : Fin 5, i ≠ 0 ∧ i ≠ 4 ∧ i ≠ j := by revert j; decide
    rw [← one_mul a]
    exact hcomm i0.symm ij h1.symm (hone 0 i (by decide) i0 i0.symm) (hall i j i0 i4 h1 h2 ij a)
  have h4 : ∀ i : Fin 5, i ≠ 0 → i ≠ 4 → ∀ a : (ZMod p)[X], xm i 4 a ∈ N := by
    intro i h1 h2 a
    obtain ⟨j, j0, j4, ij⟩ : ∃ j : Fin 5, j ≠ 0 ∧ j ≠ 4 ∧ i ≠ j := by revert i; decide
    rw [← mul_one a]
    exact hcomm ij j4 h2 (hall i j h1 h2 j0 j4 ij a) (hone j 4 j4 (by decide) j4)
  have h04 : ∀ a : (ZMod p)[X], xm 0 4 a ∈ N := fun a => by
    rw [← one_mul a]
    exact hcomm (j := 1) (by decide) (by decide) (by decide)
      (hone 0 1 (by decide) (by decide) (by decide)) (h4 1 (by decide) (by decide) a)
  have hN : Gam (ZMod p)[X] = N := by
    refine le_antisymm ?_ ?_
    · rw [gam_eq_elem, Elem, Subgroup.closure_le]
      rintro _ ⟨i, j, a, hi, hj, hij, rfl⟩
      by_cases hi0 : i = 0
      · subst hi0
        by_cases hj4 : j = 4
        · subst hj4; exact h04 a
        · exact h0 j hj hj4 a
      · by_cases hj4 : j = 4
        · subst hj4; exact h4 i hi0 hi a
        · exact hall i j hi0 hi hj hj4 hij a
    · rw [Subgroup.closure_le]
      rintro _ ⟨q, ⟨h1, h2, -⟩, rfl⟩
      exact xm_mem_Gam h1 h2 _
  exact (Group.fg_iff_subgroup_fg _).2 ((Subgroup.fg_iff _).2 ⟨T, hN.symm, hT⟩)

end InnerAutomorphismsNotClosed
