import Conjectures.CodegreeRigidity.Extension
import Conjectures.RandomGraphRigidity.Products
import Mathlib.GroupTheory.CosetCover
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Stresses and symmetric products

Let `|V| = d + 1 + k` and let the pairs of `V` be split into `G` and `F`.  The stresses of `G` on a
suitable framework in `ℝ^d` correspond to the symmetric `k × k` matrices that are orthogonal to the
products `b u ⊙ b v`, `{u, v} ∈ F`.  This gives the inequality of (4.1) in the text that is needed
(`duality`), and with `sy_indep` the rigidity of complements of bounded-degree graphs.
-/

open Finset Module Matrix

namespace RandomGraphRigidity

open CodegreeRigidity (Cfg IsGen row rowFun rk rs)

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V] {d k : ℕ}

/-- The coordinates of the vectors are algebraically independent. -/
def GenVec (b : V → Fin k → ℝ) : Prop :=
  AlgebraicIndependent ℚ fun x : V × Fin k => b x.1 x.2

theorem span_genVec {b : V → Fin k → ℝ} (hb : GenVec b) {S : Finset V} (hS : #S = k) :
    Submodule.span ℝ (Set.range fun u : S => b u) = ⊤ := by
  let e := S.equivFinOfCardEq hS
  let q : V × Fin k → ℝ := fun x => if h : x.1 ∈ S then
    (Pi.single (e ⟨x.1, h⟩) 1 : Fin k → ℝ) x.2 else 0
  have h1 := CodegreeRigidity.linearIndependent_generic
    (fun (u : S) (i : Fin k) => (MvPolynomial.X ((u : V), i) : MvPolynomial (V × Fin k) ℚ)) q _ hb
    (by
      simp only [MvPolynomial.aeval_X]
      have : (fun (u : S) (i : Fin k) => q ((u : V), i)) =
          fun u : S => (Pi.single (e u) 1 : Fin k → ℝ) := by
        funext u i; simp [q]
      rw [this]
      exact CodegreeRigidity.linearIndependent_single _ e.injective)
  simp only [MvPolynomial.aeval_X] at h1
  refine h1.span_eq_top_of_card_eq_finrank' ?_
  simp [hS]

/-- Generic vectors have a linear relation in which no coefficient is zero. -/
theorem exists_relation {b : V → Fin k → ℝ} (hb : GenVec b) (hk : k + 1 ≤ Fintype.card V) :
    ∃ c : V → ℝ, (∀ u, c u ≠ 0) ∧ ∑ u, c u • b u = 0 := by
  let Rel : Submodule ℝ (V → ℝ) := LinearMap.ker (Fintype.linearCombination ℝ b)
  have hRel : ∀ c, c ∈ Rel ↔ ∑ u, c u • b u = 0 := fun c => by
    rw [LinearMap.mem_ker, Fintype.linearCombination_apply]
  let P : V → Submodule ℝ Rel := fun u => LinearMap.ker ((LinearMap.proj u).comp Rel.subtype)
  by_contra hcon
  push Not at hcon
  have hcov : (⋃ u, (P u : Set Rel)) = Set.univ := by
    refine Set.eq_univ_of_forall fun c => ?_
    have : ∃ u, c.1 u = 0 := by
      by_contra h
      push Not at h
      exact hcon c.1 h ((hRel _).1 c.2)
    obtain ⟨u, hu⟩ := this
    exact Set.mem_iUnion.2 ⟨u, hu⟩
  obtain ⟨u, hu⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ hcov
  obtain ⟨S, hSu, hS⟩ := Finset.exists_subset_card_eq (s := univ.erase u) (n := k)
    (by rw [card_erase_of_mem (mem_univ u), card_univ]; omega)
  have h1 : b u ∈ Submodule.span ℝ (Set.range fun v : S => b v) := by
    rw [span_genVec hb hS]; trivial
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 h1
  have huS : u ∉ S := fun h => by simpa using hSu h
  let c : V → ℝ := fun v => if h : v ∈ S then - a ⟨v, h⟩ else if v = u then 1 else 0
  have hc : c ∈ Rel := by
    rw [hRel, ← Finset.sum_add_sum_compl S]
    have h2 : ∑ v ∈ S, c v • b v = - b u := by
      rw [← ha, ← Finset.sum_coe_sort, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun v _ => by simp [c]
    have h3 : ∑ v ∈ Sᶜ, c v • b v = b u := by
      rw [Finset.sum_eq_single_of_mem u (mem_compl.2 huS)]
      · simp [c, huS]
      · intro v hv hvu
        simp [c, mem_compl.1 hv, hvu]
    rw [h2, h3, neg_add_cancel]
  have h4 : (⟨c, hc⟩ : Rel) ∈ P u := by rw [hu]; trivial
  have h5 : c u = 0 := h4
  simp [c, huS] at h5

/-- The symmetric matrices that are orthogonal to the products with index in `F`. -/
def dualSym (b : V → Fin k → ℝ) (F : Set (Sym2 V)) : Submodule ℝ (Fin k × Fin k → ℝ) where
  carrier := {S | (∀ x y, S (x, y) = S (y, x)) ∧ ∀ e ∈ F, sy b e ⬝ᵥ S = 0}
  add_mem' ha hb := ⟨fun x y => by simp [ha.1 x y, hb.1 x y], fun e he => by
    rw [dotProduct_add, ha.2 e he, hb.2 e he, add_zero]⟩
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ => dotProduct_zero _⟩
  smul_mem' c a ha := ⟨fun x y => by simp [ha.1 x y], fun e he => by
    rw [dotProduct_smul, ha.2 e he, smul_zero]⟩

theorem finrank_dualSym_le (b : V → Fin k → ℝ) (F : Set (Sym2 V)) :
    finrank ℝ (dualSym b F) + vr (sy b) F ≤ (k + 1).choose 2 := by
  let Sy : Submodule ℝ (Fin k × Fin k → ℝ) := dualSym b ∅
  have h1 : finrank ℝ Sy ≤ (k + 1).choose 2 := by
    let Φ : Sy →ₗ[ℝ] (Sym2 (Fin k) → ℝ) :=
      (LinearMap.funLeft ℝ ℝ fun z : Sym2 (Fin k) => (z.out.1, z.out.2)).comp Sy.subtype
    have hΦ : Function.Injective Φ := by
      intro S T hST
      refine Subtype.ext (funext fun ⟨x, y⟩ => ?_)
      have h2 : S.1 (s(x, y).out.1, s(x, y).out.2) = T.1 (s(x, y).out.1, s(x, y).out.2) :=
        congrFun hST s(x, y)
      have h3 : s(s(x, y).out.1, s(x, y).out.2) = s(x, y) := Quot.out_eq _
      rcases Sym2.eq_iff.1 h3 with ⟨a1, a2⟩ | ⟨a1, a2⟩
      · rwa [a1, a2] at h2
      · rw [a1, a2] at h2
        rw [S.2.1 x y, T.2.1 x y, h2]
    refine (LinearMap.finrank_le_finrank_of_injective hΦ).trans_eq ?_
    rw [Module.finrank_fintype_fun_eq_card, Sym2.card, Fintype.card_fin]
  have h2 : dualSym b F ≤ Sy := fun S hS => ⟨hS.1, fun e he => absurd he (Set.notMem_empty e)⟩
  have h3 : Submodule.span ℝ (sy b '' F) ≤ Sy := by
    rw [Submodule.span_le]
    rintro _ ⟨e, -, rfl⟩
    refine ⟨fun x y => ?_, fun e he => absurd he (Set.notMem_empty e)⟩
    induction e using Sym2.ind with
    | _ u v => simp only [sy_mk]; ring
  have h4 : dualSym b F ⊓ Submodule.span ℝ (sy b '' F) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro S ⟨hS, hS'⟩
    have h5 := (CodegreeRigidity.mem_span_iff_dot _ _).1 hS' S (by
      rintro _ ⟨e, he, rfl⟩; exact hS.2 e he)
    exact dotProduct_self_eq_zero.1 h5
  have h5 := Submodule.finrank_sup_add_finrank_inf_eq (dualSym b F) (Submodule.span ℝ (sy b '' F))
  rw [h4, finrank_bot, add_zero] at h5
  have h6 := Submodule.finrank_mono (sup_le h2 h3)
  unfold vr
  omega

/-- The matrix of a stress: the coefficients off the diagonal, and zero row sums. -/
def stressMat (w : Sym2 V → ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j => (if i = j then 0 else w s(i, j)) -
    if i = j then ∑ l, (if i = l then 0 else w s(i, l)) else 0

theorem stressMat_symm (w : Sym2 V → ℝ) : (stressMat w)ᵀ = stressMat w := by
  ext i j
  simp only [stressMat, transpose_apply, of_apply]
  by_cases h : i = j
  · subst h; rfl
  · simp [h, Ne.symm h, Sym2.eq_swap (a := j)]

theorem stressMat_mulVec (w : Sym2 V → ℝ) (x : V → ℝ) (i : V) :
    (stressMat w *ᵥ x) i = ∑ j, (if i = j then 0 else w s(i, j)) * (x j - x i) := by
  simp only [mulVec, dotProduct, stressMat, of_apply, sub_mul, Finset.sum_sub_distrib, mul_sub,
    ite_mul, zero_mul, Finset.sum_ite_eq, mem_univ, ite_true, Finset.sum_mul]

theorem conj_symm (L : Matrix (Fin k) V ℝ) {W : Matrix V V ℝ} (hW : Wᵀ = W) :
    (L * W * Lᵀ)ᵀ = L * W * Lᵀ := by
  rw [transpose_mul, transpose_mul, transpose_transpose, hW, Matrix.mul_assoc]

/-- **Equation (4.1)** of the text, as the inequality that is used: `|F| - s(F)` bounds the
defect of the rank of `G`. -/
theorem duality (hn : Fintype.card V = d + 1 + k) {p : Cfg d V} (hp : IsGen p)
    {b : V → Fin k → ℝ} (hb : GenVec b) (G F : Finset (Sym2 V)) (hG : ∀ e ∈ G, ¬ e.IsDiag)
    (hF : ∀ e ∈ F, ¬ e.IsDiag) (hGF : Disjoint G F) :
    #G + vr (sy b) (F : Set (Sym2 V)) ≤ rk p (G : Set (Sym2 V)) + (k + 1).choose 2 := by
  classical
  obtain ⟨c, hc0, hc⟩ := exists_relation hb (by omega)
  -- the scaled vectors have sum zero
  let B : Matrix V (Fin k) ℝ := Matrix.of fun i a => c i * b i a
  have hone : Bᵀ *ᵥ (fun _ => 1) = 0 := by
    funext a
    have := congrFun hc a
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    simpa [mulVec, dotProduct, B] using this
  have hM : IsUnit (Bᵀ * B).det := by
    rw [isUnit_iff_ne_zero]
    have h1 := (CodegreeRigidity.linearIndependent_iff_det Bᵀ).1 (by
      rw [Fintype.linearIndependent_iff]
      intro t ht
      have h2 : ∀ i, t ⬝ᵥ b i = 0 := by
        intro i
        have h3 := congrFun ht i
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, transpose_apply,
          B, of_apply] at h3
        have h4 : c i * (t ⬝ᵥ b i) = 0 := by
          rw [← h3, dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ => by ring
        exact (mul_eq_zero.1 h4).resolve_left (hc0 i)
      obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq (s := (univ : Finset V)) (n := k)
        (by rw [card_univ]; omega)
      have h5 : t ∈ Submodule.span ℝ (Set.range fun u : S => b u) := by
        rw [span_genVec hb hS]; trivial
      have h6 := (CodegreeRigidity.mem_span_iff_dot _ _).1 h5 t (by
        rintro _ ⟨u, rfl⟩; rw [dotProduct_comm]; exact h2 u)
      exact fun a => congrFun (dotProduct_self_eq_zero.1 h6) a)
    rwa [transpose_transpose] at h1
  -- the points of the framework
  let U : Submodule ℝ (V → ℝ) := LinearMap.ker Bᵀ.mulVecLin
  have hU : ∀ x, x ∈ U ↔ Bᵀ *ᵥ x = 0 := fun x => by rw [LinearMap.mem_ker, mulVecLin_apply]
  have hUd : finrank ℝ U = d + 1 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker Bᵀ.mulVecLin
    have h2 : LinearMap.range Bᵀ.mulVecLin = ⊤ := by
      rw [LinearMap.range_eq_top]
      intro y
      refine ⟨B *ᵥ ((Bᵀ * B)⁻¹ *ᵥ y), ?_⟩
      rw [mulVecLin_apply, mulVec_mulVec, mulVec_mulVec, mul_nonsing_inv _ hM, one_mulVec]
    rw [h2, finrank_top, Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin] at h1
    change k + finrank ℝ U = _ at h1
    omega
  obtain ⟨q, hq⟩ : ∃ q : Cfg d V, ∀ x ∈ U, ∃ (s : ℝ) (t : Fin d → ℝ),
      x = fun i => s + ∑ l, t l * q i l := by
    let o : U := ⟨fun _ => 1, (hU _).2 hone⟩
    have ho : o ≠ 0 := by
      intro h
      have hV : 0 < Fintype.card V := by omega
      obtain ⟨i⟩ := Fintype.card_pos_iff.1 hV
      have := congrFun (congrArg Subtype.val h) i
      simp [o] at this
    obtain ⟨T, hT⟩ := Submodule.exists_isCompl (Submodule.span ℝ {o})
    have hTd : finrank ℝ T = d := by
      have h1 := Submodule.finrank_add_eq_of_isCompl hT
      rw [finrank_span_singleton ho, hUd] at h1
      omega
    have : Module.Free ℝ T := Module.Free.of_divisionRing ℝ T
    let e := Module.finBasisOfFinrankEq ℝ T hTd
    refine ⟨fun i l => (e l).1.1 i, fun x hx => ?_⟩
    have h1 : (⟨x, hx⟩ : U) ∈ Submodule.span ℝ {o} ⊔ T := by rw [hT.sup_eq_top]; trivial
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 h1
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hy
    refine ⟨s, e.repr ⟨z, hz⟩, ?_⟩
    have h2 := e.sum_repr ⟨z, hz⟩
    have h3 : (fun i => ∑ l, e.repr ⟨z, hz⟩ l * (e l).1.1 i) = z.1 := by
      have h4 := congrArg (fun w : T => (w.1.1 : V → ℝ)) h2
      simp only at h4
      rw [← h4]
      funext i
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul]
    have h5 : x = s • (fun _ => (1 : ℝ)) + z.1 := by
      have := congrArg Subtype.val hyz
      exact this.symm
    funext i
    rw [h5, ← h3]
    simp
  refine le_trans ?_ (Nat.add_le_add_right (CodegreeRigidity.rk_le_gen hp q G) _)
  -- the stresses
  let Lc : (G → ℝ) →ₗ[ℝ] (V × Fin d → ℝ) := Fintype.linearCombination ℝ fun e : G => row q e
  have hLc : finrank ℝ (LinearMap.ker Lc) + rk q (G : Set (Sym2 V)) = #G := by
    have h1 := LinearMap.finrank_range_add_finrank_ker Lc
    have h2 : LinearMap.range Lc = rs q (G : Set (Sym2 V)) := by
      rw [Fintype.range_linearCombination, rs]
      congr 1; ext w; simp
    rw [h2, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h1
    unfold rk
    omega
  let ext : (G → ℝ) → Sym2 V → ℝ := fun w e => if h : e ∈ G then w ⟨e, h⟩ else 0
  have hext0 : ∀ w e, e ∉ G → ext w e = 0 := fun w e he => by simp [ext, he]
  -- the matrix of a stress vanishes on `U`
  have hstress : ∀ w ∈ LinearMap.ker Lc, ∀ x ∈ U, stressMat (ext w) *ᵥ x = 0 := by
    intro w hw x hx
    obtain ⟨s, t, rfl⟩ := hq x hx
    have h1 : ∀ i l, ∑ j, (if i = j then 0 else ext w s(i, j)) * (q j l - q i l) = 0 := by
      intro i l
      have h2 := congrFun (LinearMap.mem_ker.1 hw) (i, l)
      simp only [Lc, Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply] at h2
      have h3 := sum_pairs' (ext w) G hG (hext0 w)
        (fun u v => (if i = u then 1 else 0) * (q u l - q v l)) (fun e => row q e (i, l))
        (fun u v => by simp only [CodegreeRigidity.row_mk, rowFun]; ring)
      rw [← Finset.sum_coe_sort G fun e => ext w e * row q e (i, l)] at h3
      have h4 : ∑ e : G, ext w e * row q e (i, l) = 0 := by
        rw [← h2]; exact Finset.sum_congr rfl fun e _ => by simp [ext]
      rw [h4, Finset.sum_eq_single_of_mem i (mem_univ i)
        (fun u _ hu => by simp [Ne.symm hu])] at h3
      rw [← neg_eq_zero, ← Finset.sum_neg_distrib, ← h3]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i = j
      · subst hij; simp
      · simp only [hij, ite_false, ite_true]; ring
    funext i
    rw [stressMat_mulVec]
    calc _ = ∑ l, t l * ∑ j, (if i = j then 0 else ext w s(i, j)) * (q j l - q i l) := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ => by ring
      _ = 0 := Finset.sum_eq_zero fun l _ => by rw [h1, mul_zero]
  let L : Matrix (Fin k) V ℝ := (Bᵀ * B)⁻¹ * Bᵀ
  have hBL : ∀ w ∈ LinearMap.ker Lc, B * L * stressMat (ext w) = stressMat (ext w) := by
    intro w hw
    set Ω := stressMat (ext w) with hΩ
    have h0 : Bᵀ * (Ω - B * L * Ω) = 0 := by
      rw [Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
      simp only [L]
      rw [← Matrix.mul_assoc, mul_nonsing_inv _ hM, Matrix.one_mul, sub_self]
    have h1 : Ω * (Ω - B * L * Ω) = 0 := by
      ext i j
      have h2 := hstress w hw (fun u => (Ω - B * L * Ω) u j) ((hU _).2 (by
        funext a; exact congrFun (congrFun h0 a) j))
      exact congrFun h2 i
    have h3 : (Ω - B * L * Ω)ᵀ * (Ω - B * L * Ω) = 0 := by
      have h4 : (Ω - B * L * Ω)ᵀ = Ω - (L * Ω)ᵀ * Bᵀ := by
        rw [transpose_sub, stressMat_symm, Matrix.mul_assoc B, transpose_mul B]
      rw [h4, Matrix.sub_mul, h1, Matrix.mul_assoc, h0, Matrix.mul_zero, sub_zero]
    have h5 : Ω - B * L * Ω = 0 := by
      ext i j
      have h6 := congrFun (congrFun h3 j) j
      have h7 : (fun u => (Ω - B * L * Ω) u j) ⬝ᵥ (fun u => (Ω - B * L * Ω) u j) = 0 := h6
      exact congrFun (dotProduct_self_eq_zero.1 h7) i
    exact (sub_eq_zero.1 h5).symm
  let Ψ : (G → ℝ) →ₗ[ℝ] (Fin k × Fin k → ℝ) :=
    { toFun := fun w x => (L * stressMat (ext w) * Lᵀ) x.1 x.2
      map_add' := by
        intro w w'
        have h1 : stressMat (ext (w + w')) = stressMat (ext w) + stressMat (ext w') := by
          have : ext (w + w') = ext w + ext w' := by
            funext e; by_cases h : e ∈ G <;> simp [ext, h]
          rw [this]
          ext i j
          by_cases h : i = j
          · simp only [stressMat, h, of_apply, Matrix.add_apply, ite_true, Pi.add_apply]
            rw [zero_sub, zero_sub, zero_sub, ← neg_add, ← Finset.sum_add_distrib]
            congr 1
            exact Finset.sum_congr rfl fun l _ => by split_ifs <;> simp
          · simp [stressMat, h]
        funext x
        simp only [h1, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, Pi.add_apply]
      map_smul' := by
        intro r w
        have h1 : stressMat (ext (r • w)) = r • stressMat (ext w) := by
          have : ext (r • w) = r • ext w := by
            funext e; by_cases h : e ∈ G <;> simp [ext, h]
          rw [this]
          ext i j
          by_cases h : i = j
          · simp only [stressMat, h, of_apply, Matrix.smul_apply, ite_true, Pi.smul_apply,
              smul_eq_mul]
            rw [zero_sub, zero_sub, mul_neg, Finset.mul_sum]
            congr 1
            exact Finset.sum_congr rfl fun l _ => by split_ifs <;> simp
          · simp [stressMat, h]
        funext x
        simp only [h1, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, Pi.smul_apply,
          RingHom.id_apply] }
  have hΨ : ∀ w ∈ LinearMap.ker Lc,
      B * (Matrix.of fun x y => Ψ w (x, y)) * Bᵀ = stressMat (ext w) := by
    intro w hw
    have h1 : (Matrix.of fun x y => Ψ w (x, y)) = L * stressMat (ext w) * Lᵀ := rfl
    have h2 := congrArg Matrix.transpose (hBL w hw)
    rw [transpose_mul, stressMat_symm, transpose_mul] at h2
    rw [h1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hBL w hw, Matrix.mul_assoc, h2]
  have hmap : ∀ w : LinearMap.ker Lc, Ψ w.1 ∈ dualSym b (F : Set (Sym2 V)) := by
    intro w
    have hsym : ∀ x y, Ψ w.1 (x, y) = Ψ w.1 (y, x) := by
      intro x y
      have h1 : (L * stressMat (ext w.1) * Lᵀ)ᵀ = L * stressMat (ext w.1) * Lᵀ :=
        conj_symm L (stressMat_symm _)
      exact congrFun (congrFun h1 y) x
    refine ⟨hsym, fun e he => ?_⟩
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := fun h => hF _ he (by simp [h])
      have h1 : ∀ i j, (stressMat (ext w.1)) i j =
          c i * c j * ∑ x, ∑ y, b i x * b j y * Ψ w.1 (x, y) := by
        intro i j
        rw [← hΨ w.1 w.2]
        simp only [Matrix.mul_apply, transpose_apply, of_apply, B, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
      have h2 : ∀ i j, i ≠ j → s(i, j) ∈ F → ∑ x, ∑ y, b i x * b j y * Ψ w.1 (x, y) = 0 := by
        intro i j hij hF'
        have h3 := h1 i j
        have h4 : stressMat (ext w.1) i j = 0 := by
          simp [stressMat, hij, hext0 w.1 _ (Finset.disjoint_right.1 hGF hF')]
        rw [h4] at h3
        exact (mul_eq_zero.1 h3.symm).resolve_left (mul_ne_zero (hc0 i) (hc0 j))
      rw [dotProduct, Fintype.sum_prod_type]
      simp only [sy_mk, add_mul, Finset.sum_add_distrib]
      rw [h2 u v huv he, h2 v u huv.symm (by rw [Sym2.eq_swap]; exact he), add_zero]
  have hinj : Function.Injective ((Ψ.comp (LinearMap.ker Lc).subtype).codRestrict _ hmap) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    have h1 : Ψ w.1 = 0 := congrArg Subtype.val hw
    have h2 := hΨ w.1 w.2
    have h3 : (Matrix.of fun x y => Ψ w.1 (x, y)) = 0 := by rw [h1]; rfl
    rw [h3, Matrix.mul_zero, Matrix.zero_mul] at h2
    refine Subtype.ext (funext fun ⟨e, he⟩ => ?_)
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := fun h => hG _ he (by simp [h])
      have h4 := congrFun (congrFun h2 u) v
      simp only [stressMat, of_apply, huv, ite_false, sub_zero, Matrix.zero_apply, ext, he,
        dite_true] at h4
      exact h4.symm
  have h1 := LinearMap.finrank_le_finrank_of_injective hinj
  have h2 := finrank_dualSym_le b (F : Set (Sym2 V))
  omega

end RandomGraphRigidity
