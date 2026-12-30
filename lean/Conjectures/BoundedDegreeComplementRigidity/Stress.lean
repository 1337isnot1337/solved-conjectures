import Conjectures.BoundedDegreeComplementRigidity.Varieties
import Conjectures.RandomGraphRigidity.Clique
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Stresses and dependences

`isRigid_compl_iff` is Lemma 6: the complement of `F` is generically `(n - 1 - k)`-rigid if and only
if for generic `B ∈ ℂ^{n × k}` there is no `W ≠ 0` in `L_F` with `B^T W B = 0`.  "For generic `B`"
means: for all `B` at which a certain nonzero polynomial does not vanish.
`isRigid_compl_of_dim` is Lemma 8.
-/

open Finset Module Matrix

namespace BoundedDegreeComplementRigidity

open CodegreeRigidity (Cfg IsGen IsRigid row rowFun rk rs R)
open RandomGraphRigidity (GenVec stressMat sum_pairs')

set_option linter.unusedSectionVars false

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {d k : ℕ}

/-! ## Dependences and symmetric products -/

section Indep

variable {K : Type*} [Field K] (F : SimpleGraph V) [DecidableRel F.Adj]

theorem edge_not_diag : ∀ e ∈ F.edgeFinset, ¬ e.IsDiag := fun _ he =>
  F.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.1 he)

/-- The matrix `B` has no dependence if and only if the symmetric products `b_i ⊙ b_j`, for the
edges `ij` of `F`, are linearly independent. -/
theorem good_iff_indep (B : Matrix V (Fin k) K) :
    Good F B ↔ LinearIndependent K fun e : F.edgeFinset => RandomGraphRigidity.sy B e := by
  have key : ∀ c : Sym2 V → K, (∀ e, e ∉ F.edgeFinset → c e = 0) → ∀ a b,
      (Bᵀ * (Matrix.of fun i j => c s(i, j)) * B) a b =
        ∑ e ∈ F.edgeFinset, c e * RandomGraphRigidity.sy B e (a, b) := by
    intro c hc a b
    rw [← RandomGraphRigidity.sum_pairs c _ (edge_not_diag F) hc B (a, b), Matrix.mul_assoc]
    simp only [Matrix.mul_apply, transpose_apply, of_apply, mul_sum, mul_assoc]
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro h c hc e
    let c' : Sym2 V → K := fun e => if h : e ∈ F.edgeFinset then c ⟨e, h⟩ else 0
    have hc' : ∀ e, e ∉ F.edgeFinset → c' e = 0 := fun e he => by simp only [c', he, dite_false]
    have h1 := h (Matrix.of fun i j => c' s(i, j))
      ⟨Matrix.IsSymm.ext fun i j => by simp only [of_apply]; rw [Sym2.eq_swap],
        fun i j hij => hc' _ (by simpa using hij)⟩ (by
        ext a b
        rw [key c' hc', ← sum_coe_sort]
        have h2 := congrFun hc (a, b)
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h2
        refine Eq.trans (sum_congr rfl fun e _ => ?_) h2
        simp only [c', e.2, dite_true])
    obtain ⟨e, he⟩ := e
    induction e using Sym2.ind with
    | _ i j =>
      have h2 := congrFun (congrFun h1 i) j
      simpa only [of_apply, c', he, dite_true, Matrix.zero_apply] using h2
  · intro h W hW hB
    let c : Sym2 V → K := Sym2.lift ⟨fun i j => W i j, fun i j => hW.1.apply j i⟩
    have hc : ∀ e, e ∉ F.edgeFinset → c e = 0 := fun e he => by
      induction e using Sym2.ind with
      | _ i j => exact hW.2 i j (by simpa using he)
    have hWc : W = Matrix.of fun i j => c s(i, j) := rfl
    have h1 := h (fun e => c e) (by
      funext ⟨a, b⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [sum_coe_sort F.edgeFinset fun e => c e * RandomGraphRigidity.sy B e (a, b), ← key c hc,
        ← hWc, hB]; rfl)
    ext i j
    by_cases hij : F.Adj i j
    · exact h1 ⟨s(i, j), by simpa using hij⟩
    · exact hW.2 i j hij

/-- Independence over one field gives independence for generic real vectors. -/
theorem good_genVec {B : Matrix V (Fin k) K} (hB : Good F B) {b : V → Fin k → ℝ} (hb : GenVec b) :
    Good F (Matrix.of b) :=
  (good_iff_indep F _).2 (RandomGraphRigidity.sy_indep_of_field hb _ ((good_iff_indep F B).1 hB))

end Indep

/-! ## From independence to rigidity -/

variable (F : SimpleGraph V)

theorem isRigid_of_good_genVec (hn : Fintype.card V = d + 1 + k) {b : V → Fin k → ℝ}
    (hb : GenVec b) (hB : Good F (Matrix.of b)) : IsRigid d Fᶜ := by
  classical
  obtain ⟨p, hp⟩ := CodegreeRigidity.exists_isGen d V
  have hAF : Disjoint Fᶜ.edgeFinset F.edgeFinset := by
    rw [SimpleGraph.disjoint_edgeFinset]; exact disjoint_compl_left
  have h3 := (RandomGraphRigidity.vr_eq_card_iff (RandomGraphRigidity.sy b) F.edgeFinset).2
    ((good_iff_indep F _).1 hB)
  have h5 := RandomGraphRigidity.duality hn hp hb Fᶜ.edgeFinset F.edgeFinset (edge_not_diag _)
    (edge_not_diag _) hAF
  have h6 : #Fᶜ.edgeFinset + #F.edgeFinset = (Fintype.card V).choose 2 := by
    rw [← card_union_of_disjoint hAF, ← SimpleGraph.edgeFinset_sup,
      ← SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
    congr 1
    ext e
    simp only [SimpleGraph.mem_edgeFinset, compl_sup_eq_top]
  rw [h3, h6, SimpleGraph.coe_edgeFinset] at h5
  rw [CodegreeRigidity.isRigid_iff_rk _ hp]
  refine le_antisymm ?_ ?_
  · have := CodegreeRigidity.rk_le_R p (E := Fᶜ.edgeSet) (S := univ)
      (by rw [CodegreeRigidity.clq_univ]; exact Set.subset_univ _)
    rwa [card_univ] at this
  · have h8 := CodegreeRigidity.R_large (d := d) (n := Fintype.card V) (by omega)
    have h10 : (Fintype.card V).choose 2 * 2 = Fintype.card V * (Fintype.card V - 1) := by
      rw [Nat.choose_two_right, Nat.div_mul_cancel (Nat.even_mul_pred_self _).two_dvd]
    have h11 : (k + 1).choose 2 * 2 = (k + 1) * k := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel,
        Nat.div_mul_cancel (by rw [mul_comm]; exact (Nat.even_mul_succ_self k).two_dvd)]
    have h12 : Fintype.card V - 1 = d + k := by omega
    rw [h12] at h10
    rw [hn] at h10 h8 h5 ⊢
    nlinarith

/-! ## From rigidity to independence -/

/-- The equilibrium condition of a stress. -/
theorem stress_sum (q : Cfg d V) {w : Sym2 V → ℝ} {E : Finset (Sym2 V)}
    (hE : ∀ e ∈ E, ¬ e.IsDiag) (hw0 : ∀ e, e ∉ E → w e = 0)
    (hw : ∀ x, ∑ e ∈ E, w e * row q e x = 0) (i : V) (l : Fin d) :
    ∑ j, (if i = j then 0 else w s(i, j)) * (q j l - q i l) = 0 := by
  have h3 := sum_pairs' w E hE hw0
    (fun u v => (if i = u then 1 else 0) * (q u l - q v l)) (fun e => row q e (i, l))
    (fun u v => by simp only [CodegreeRigidity.row_mk, rowFun]; ring)
  rw [hw, Finset.sum_eq_single_of_mem i (mem_univ i) (fun u _ hu => by simp [Ne.symm hu])] at h3
  rw [← neg_eq_zero, ← Finset.sum_neg_distrib, ← h3]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · subst hij; simp
  · simp only [hij, ite_false, ite_true]; ring

/-- The matrix with the rows `(1, …, 1)` and the coordinates of the points. -/
def ptMat (p : Cfg d V) : Matrix (Option (Fin d)) V ℝ :=
  Matrix.of fun o v => o.elim 1 fun l => p v l

/-- Generic points are affinely independent as far as possible. -/
theorem rank_ptMat {p : Cfg d V} (hp : IsGen p) (hn : d + 1 ≤ Fintype.card V) :
    (ptMat p).rank = d + 1 := by
  obtain ⟨φ⟩ : Nonempty (Option (Fin d) ↪ V) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_option, Fintype.card_fin]; exact hn)
  let q : V × Fin d → ℝ := fun x => if φ (some x.2) = x.1 then 1 else 0
  have h := CodegreeRigidity.linearIndependent_generic
    (fun (o : Option (Fin d)) (v : V) => (o.elim 1 fun l => MvPolynomial.X (v, l) :
      MvPolynomial (V × Fin d) ℚ)) q _ hp (by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h1 : ∀ v, c none + ∑ l, c (some l) * q (v, l) = 0 := fun v => by
      have := congrFun hc v
      simpa [Fintype.sum_option] using this
    have h2 : c none = 0 := by
      have := h1 (φ none)
      rwa [Finset.sum_eq_zero fun l _ => by simp [q], add_zero] at this
    rintro (_ | l)
    · exact h2
    · have := h1 (φ (some l))
      rw [h2, zero_add, Finset.sum_eq_single_of_mem l (mem_univ l) fun l' _ hl => by
        simp [q, hl]] at this
      simpa [q] using this)
  have h1 : LinearIndependent ℝ (ptMat p).row := by
    convert h using 1
    funext o v
    cases o <;> simp [ptMat]
  rw [h1.rank_matrix, Fintype.card_option, Fintype.card_fin]

theorem exists_good_of_isRigid (hn : Fintype.card V = d + 1 + k) (h : IsRigid d Fᶜ) :
    ∃ B : Matrix V (Fin k) ℝ, Good F B := by
  classical
  obtain ⟨p, hp⟩ := CodegreeRigidity.exists_isGen d V
  have hrig := (CodegreeRigidity.infRigid_iff_mem Fᶜ p).1 (h p hp)
  let A := ptMat p
  let N := LinearMap.ker A.mulVecLin
  have hN : finrank ℝ N = k := by
    have h1 := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    rw [finrank_fintype_fun_eq_card] at h1
    have h2 : finrank ℝ (LinearMap.range A.mulVecLin) = d + 1 := rank_ptMat hp (by omega)
    change _ + finrank ℝ N = _ at h1
    omega
  let b := Module.finBasisOfFinrankEq ℝ N hN
  let B : Matrix V (Fin k) ℝ := Matrix.of fun i a => (b a).1 i
  have hBmul : ∀ c, B *ᵥ c = (∑ a, c a • b a : N).1 := fun c => by
    funext i
    simp only [B, mulVec, dotProduct, of_apply, Submodule.coe_sum, Submodule.coe_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  have hBr : ∀ x (hx : x ∈ N), B *ᵥ (b.repr ⟨x, hx⟩) = x := fun x hx => by
    rw [hBmul, b.sum_repr]
  refine ⟨B, fun W hW hB => ?_⟩
  ext i₀ j₀
  by_cases hij : F.Adj i₀ j₀
  swap
  · exact hW.2 _ _ hij
  -- the stress on the edge and the complement
  set f := s(i₀, j₀) with hf
  have hfG : f ∉ Fᶜ.edgeFinset := by simp [f, hij]
  have hfd : ¬ f.IsDiag := by simpa [f] using hij.ne
  have hmem : row p f ∈ Submodule.span ℝ (Set.range fun e : Fᶜ.edgeFinset => row p e) := by
    have h1 := hrig i₀ j₀
    unfold rs at h1
    convert h1 using 2
    ext y; simp
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hmem
  let w : Sym2 V → ℝ := fun e => if e = f then 1 else
    if h : e ∈ Fᶜ.edgeFinset then - c ⟨e, h⟩ else 0
  let E := insert f Fᶜ.edgeFinset
  have hE : ∀ e ∈ E, ¬ e.IsDiag := fun e he => by
    rcases mem_insert.1 he with rfl | he
    · exact hfd
    · exact edge_not_diag _ e he
  have hw0 : ∀ e, e ∉ E → w e = 0 := fun e he => by
    simp only [E, mem_insert, not_or] at he
    simp only [w, he.1, he.2, ite_false, dite_false]
  have hw : ∀ x, ∑ e ∈ E, w e * row p e x = 0 := fun x => by
    rw [sum_insert hfG]
    have h1 : ∑ e ∈ Fᶜ.edgeFinset, w e * row p e x = - row p f x := by
      rw [← hc, Finset.sum_apply, ← sum_neg_distrib, ← sum_coe_sort]
      refine sum_congr rfl fun e _ => ?_
      have h2 : (e : Sym2 V) ≠ f := fun h => hfG (h ▸ e.2)
      simp only [w, h2, e.2, ite_false, dite_true, Pi.smul_apply, smul_eq_mul, neg_mul]
    rw [h1]
    simp only [w, ite_true, one_mul, add_neg_cancel]
  have hst := stress_sum p hE hw0 hw
  let Ω := stressMat w
  have hΩs : Ωᵀ = Ω := RandomGraphRigidity.stressMat_symm w
  have hΩA : A * Ω = 0 := by
    have h1 : ∀ o, Ω *ᵥ A o = 0 := by
      rintro (_ | l)
      · funext i
        rw [RandomGraphRigidity.stressMat_mulVec]
        exact Finset.sum_eq_zero fun j _ => by
          change _ * ((1 : ℝ) - 1) = 0
          rw [sub_self, mul_zero]
      · funext i
        rw [RandomGraphRigidity.stressMat_mulVec]
        exact hst i l
    have h2 : Ω * Aᵀ = 0 := by
      ext i o
      exact congrFun (h1 o) i
    have h3 := congrArg transpose h2
    rwa [transpose_mul, transpose_transpose, hΩs, transpose_zero] at h3
  -- the stress matrix has the form `B S B^T`
  let T : Matrix (Fin k) V ℝ := Matrix.of fun a j => b.repr ⟨fun i => Ω i j,
    LinearMap.mem_ker.2 (by funext o; exact congrFun (congrFun hΩA o) j)⟩ a
  have hBT : B * T = Ω := by
    ext i j
    exact congrFun (hBr (fun i => Ω i j) (LinearMap.mem_ker.2 (by
      funext o; exact congrFun (congrFun hΩA o) j))) i
  have hL : ∃ L : Matrix (Fin k) V ℝ, L * B = 1 := by
    have h1 : LinearMap.ker B.mulVecLin = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro c hc
      rw [mulVecLin_apply, hBmul] at hc
      have h2 : ∑ a, c a • b a = 0 := Subtype.ext hc
      exact funext (Fintype.linearIndependent_iff.1 b.linearIndependent c h2)
    obtain ⟨g, hg⟩ := B.mulVecLin.exists_leftInverse_of_injective h1
    refine ⟨LinearMap.toMatrix' g, ?_⟩
    have h2 : LinearMap.toMatrix' (g ∘ₗ B.mulVecLin) = 1 := by rw [hg, LinearMap.toMatrix'_id]
    rwa [LinearMap.toMatrix'_comp, ← Matrix.toLin'_apply', LinearMap.toMatrix'_toLin'] at h2
  obtain ⟨L, hL⟩ := hL
  have hform : Ω = B * (L * Tᵀ) * Bᵀ := by
    have h1 : Ω = Tᵀ * Bᵀ := by rw [← transpose_mul, hBT, hΩs]
    have h2 : T = L * Ω := by rw [← hBT, ← Matrix.mul_assoc, hL, Matrix.one_mul]
    calc Ω = B * T := hBT.symm
      _ = B * (L * (Tᵀ * Bᵀ)) := by rw [← h1, ← h2]
      _ = _ := by simp only [Matrix.mul_assoc]
  have htr : trace (W * Ω) = 0 := by
    rw [hform, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hB,
      Matrix.zero_mul, trace_zero]
  -- only the edge `f` contributes to the trace
  have hterm : ∀ i j, W i j * Ω j i = if s(i, j) = f then W i₀ j₀ else 0 := by
    intro i j
    by_cases hij' : F.Adj i j
    · have h1 : Ω j i = w s(i, j) := by
        simp only [Ω, stressMat, of_apply, hij'.ne', ite_false, sub_zero]
        rw [Sym2.eq_swap]
      rw [h1]
      by_cases h2 : s(i, j) = f
      · rw [ite_eq_left h2]
        have h3 : w s(i, j) = 1 := by simp only [w, h2, ite_true]
        rw [h3, mul_one]
        rcases Sym2.eq_iff.1 h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact hW.1.apply _ _
      · rw [ite_eq_right h2]
        have h3 : s(i, j) ∉ Fᶜ.edgeFinset := by simp [hij']
        simp only [w, h2, h3, ite_false, dite_false, mul_zero]
    · rw [hW.2 i j hij', zero_mul, ite_eq_right]
      intro h2
      rcases Sym2.eq_iff.1 h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hij' hij
      · exact hij' hij.symm
  have h1 : trace (W * Ω) = 2 * W i₀ j₀ := by
    simp only [trace, diag_apply, Matrix.mul_apply, hterm]
    rw [← Fintype.sum_prod_type (f := fun x : V × V => if s(x.1, x.2) = f then W i₀ j₀ else 0),
      ← sum_filter]
    have h2 : (univ.filter fun x : V × V => s(x.1, x.2) = f) = {(i₀, j₀), (j₀, i₀)} := by
      ext ⟨x, y⟩; simp [f]
    rw [h2, sum_const, card_pair (by simp [hij.ne]), nsmul_eq_mul]
    norm_num
  rw [h1] at htr
  exact (mul_eq_zero.1 htr).resolve_left two_ne_zero

/-! ## Lemma 6 and Lemma 8 -/

/-- If some matrix over some field has no dependence, then the complement is rigid. -/
theorem isRigid_of_good (hn : Fintype.card V = d + 1 + k) {K : Type*} [Field K]
    {B : Matrix V (Fin k) K} (hB : Good F B) : IsRigid d Fᶜ := by
  classical
  obtain ⟨b, hb⟩ := RandomGraphRigidity.exists_genVec V k
  exact isRigid_of_good_genVec F hn hb (good_genVec F hB hb)

/-- The symmetric products of the rows of `w`, one for each edge, as the rows of a matrix. -/
def prodMat {A : Type*} [CommRing A] [DecidableRel F.Adj] (w : V × Fin k → A) :
    Matrix F.edgeFinset (Fin k × Fin k) A :=
  Matrix.of fun e => RandomGraphRigidity.sy (mat w) e

theorem map_prodMat {A A' : Type*} [CommRing A] [CommRing A'] [DecidableRel F.Adj] (f : A →+* A')
    (w : V × Fin k → A) : (prodMat F w).map f = prodMat F fun x => f (w x) := by
  ext e x
  exact RandomGraphRigidity.map_sy f _ _ x

theorem good_iff_rank {K : Type*} [Field K] [DecidableRel F.Adj] (w : V × Fin k → K) :
    Good F (mat w) ↔ #F.edgeFinset ≤ (prodMat F w).rank := by
  rw [good_iff_indep, rank_eq_finrank_span_row]
  constructor
  · intro h
    have := finrank_span_eq_card (R := K) h
    rw [Fintype.card_coe] at this
    exact this.ge
  · intro h
    refine linearIndependent_iff_card_le_finrank_span.2 ?_
    rw [Fintype.card_coe]
    exact h

/-- If some real matrix has no dependence, then the generic complex matrix has none. -/
theorem exists_poly_of_good {B : Matrix V (Fin k) ℝ} (hB : Good F B) :
    ∃ g : MvPolynomial (V × Fin k) ℂ, g ≠ 0 ∧ ∀ w : V × Fin k → ℂ, MvPolynomial.aeval w g ≠ 0 →
      Good F (mat w) := by
  classical
  obtain ⟨e, f, h⟩ := (le_rank_iff _).1 ((good_iff_rank F fun x => B x.1 x.2).1 hB)
  let g : MvPolynomial (V × Fin k) ℂ := ((prodMat F MvPolynomial.X).submatrix e f).det
  have hg : ∀ w : V × Fin k → ℂ, MvPolynomial.aeval w g = ((prodMat F w).submatrix e f).det := by
    intro w
    have h1 := map_prodMat F (MvPolynomial.aeval (R := ℂ) w).toRingHom MvPolynomial.X
    have h2 : (fun x => (MvPolynomial.aeval (R := ℂ) w).toRingHom (MvPolynomial.X x)) = w :=
      funext fun x => MvPolynomial.aeval_X w x
    rw [h2] at h1
    rw [← h1, submatrix_map]
    exact RingHom.map_det (MvPolynomial.aeval (R := ℂ) w).toRingHom _
  refine ⟨g, fun h0 => ?_, fun w hw => ?_⟩
  · have h1 := hg fun x => Complex.ofRealHom (B x.1 x.2)
    rw [h0, map_zero, ← map_prodMat F Complex.ofRealHom fun x => B x.1 x.2, submatrix_map,
      ← RingHom.mapMatrix_apply, ← RingHom.map_det] at h1
    exact h ((map_eq_zero _).1 h1.symm)
  · rw [hg] at hw
    exact (good_iff_rank F w).2 ((le_rank_iff _).2 ⟨e, f, hw⟩)

/-- **Lemma 6.**  Let `n = d + 1 + k`.  The complement of `F` is generically `d`-rigid if and only
if for generic `B ∈ ℂ^{n × k}` there is no `W ∈ L_F` with `W ≠ 0` and `B^T W B = 0`. -/
theorem isRigid_compl_iff (hn : Fintype.card V = d + 1 + k) :
    IsRigid d Fᶜ ↔ ∃ g : MvPolynomial (V × Fin k) ℂ, g ≠ 0 ∧
      ∀ w : V × Fin k → ℂ, MvPolynomial.aeval w g ≠ 0 →
        ∀ W ∈ symSpace ℂ F, (mat w)ᵀ * W * mat w = 0 → W = 0 := by
  constructor
  · intro h
    obtain ⟨B, hB⟩ := exists_good_of_isRigid F hn h
    exact exists_poly_of_good F hB
  · rintro ⟨g, hg, h⟩
    obtain ⟨w, hw⟩ : ∃ w : V × Fin k → ℂ, MvPolynomial.aeval w g ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hg (MvPolynomial.funext fun w => by
        rw [map_zero, ← MvPolynomial.coe_aeval_eq_eval]; exact hcon w)
    exact isRigid_of_good F hn (h w hw)

/-- **Lemma 8.**  Let `n = d + 1 + k`.  If `dim X_ρ ≤ c(ρ)` for every `ρ ≥ 1` with `X_ρ ≠ ∅`, then
the complement of `F` is generically `d`-rigid. -/
theorem isRigid_compl_of_dim (hn : Fintype.card V = d + 1 + k)
    (h : ∀ ρ, 1 ≤ ρ → (Xset F ρ).Nonempty → dimVar (Xset F ρ) ≤ (cod k ρ : ℕ)) :
    IsRigid d Fᶜ := by
  let S := MvPolynomial (Option (V × Fin k)) ℂ
  have hy : AlgebraicIndependent ℂ fun o : Option (V × Fin k) =>
      algebraMap S (FractionRing S) (MvPolynomial.X o) :=
    (MvPolynomial.algebraicIndependent_X _ ℂ).map'
      (f := IsScalarTower.toAlgHom ℂ S (FractionRing S)) (IsFractionRing.injective S _)
  exact isRigid_of_good F hn (good_generic F h hy)

end BoundedDegreeComplementRigidity
