import Conjectures.BoundedDegreeComplementRigidity.Tangent
import Conjectures.BoundedDegreeComplementRigidity.Trace
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# The dimension of the space of tangent matrices

`finrank_Tan_le`: if `W` is a complex symmetric matrix of rank `ρ` supported on a graph with `n`
vertices and maximum degree at most `D`, then `dim (Tan F W) ≤ D ρ (1 - ρ / (2n))`.  These are
Steps 1, 3, 4 and 5 of the proof of Proposition 10.
-/

open Finset Module Matrix
open scoped InnerProductSpace

namespace BoundedDegreeComplementRigidity

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## The filtration by partial kernels -/

/-- The vectors `y` with `(W y)_i = 0` for all `i` below level `c`. -/
def Nsub (W : Matrix V V ℂ) (a : V → ℕ) (c : ℕ) : Submodule ℂ (V → ℂ) where
  carrier := {y | ∀ i, a i < c → (W *ᵥ y) i = 0}
  add_mem' hx hy := fun i hi => by rw [mulVec_add, Pi.add_apply, hx i hi, hy i hi, add_zero]
  zero_mem' := fun i _ => by rw [mulVec_zero, Pi.zero_apply]
  smul_mem' t x hx := fun i hi => by rw [mulVec_smul, Pi.smul_apply, hx i hi, smul_zero]

/-- The kernel of `W`. -/
def Ker (W : Matrix V V ℂ) : Submodule ℂ (V → ℂ) := LinearMap.ker W.mulVecLin

theorem mem_Ker {W : Matrix V V ℂ} {x : V → ℂ} : x ∈ Ker W ↔ W *ᵥ x = 0 := LinearMap.mem_ker

theorem Ker_le_Nsub (W : Matrix V V ℂ) (a : V → ℕ) (c : ℕ) : Ker W ≤ Nsub W a c :=
  fun x hx i _ => by rw [mem_Ker.1 hx]; rfl

theorem Nsub_anti (W : Matrix V V ℂ) (a : V → ℕ) {c c' : ℕ} (h : c ≤ c') :
    Nsub W a c' ≤ Nsub W a c := fun _ hx i hi => hx i (hi.trans_le h)

theorem Nsub_zero (W : Matrix V V ℂ) (a : V → ℕ) : Nsub W a 0 = ⊤ :=
  Submodule.eq_top_iff'.2 fun _ _ hi => absurd hi (Nat.not_lt_zero _)

theorem Nsub_of_lt (W : Matrix V V ℂ) (a : V → ℕ) {m : ℕ} (h : ∀ i, a i < m) :
    Nsub W a m = Ker W :=
  le_antisymm (fun _ hx => mem_Ker.2 (funext fun i => hx i (h i))) (Ker_le_Nsub W a m)

theorem finrank_Ker (W : Matrix V V ℂ) : finrank ℂ (Ker W) + W.rank = Fintype.card V := by
  have := LinearMap.finrank_range_add_finrank_ker W.mulVecLin
  rw [finrank_fintype_fun_eq_card] at this
  rw [add_comm]; exact this

/-- The dimension of the partial kernels. -/
theorem finrank_Nsub {W : Matrix V V ℂ} (hW : W.IsSymm) (a : V → ℕ) (c : ℕ) :
    finrank ℂ (Nsub W a c) + #(below a c) =
      Fintype.card V + finrank ℂ (Ker W ⊓ Csub ℂ (below a c) : Submodule ℂ (V → ℂ)) := by
  -- `W'` consists of the rows below level `c`
  let W' : Matrix V V ℂ := diagonal (fun i => if a i < c then 1 else 0) * W
  have h1 : Nsub W a c = Ker W' := by
    ext y
    rw [mem_Ker]
    constructor
    · intro h; funext i
      rw [← mulVec_mulVec, mulVec_diagonal]
      by_cases hi : a i < c
      · rw [h i hi, mul_zero]; rfl
      · rw [ite_eq_right hi, zero_mul]; rfl
    · intro h i hi
      have := congrFun h i
      rwa [← mulVec_mulVec, mulVec_diagonal, ite_eq_left hi, one_mul] at this
  have h2 := finrank_Ker W'
  have h3 := finrank_Ker W'ᵀ
  rw [rank_transpose] at h3
  -- the kernel of the transpose
  have h4 : ∀ x, W'ᵀ *ᵥ x = W *ᵥ res ℂ (below a c) x := fun x => by
    rw [transpose_mul, diagonal_transpose, hW.eq, ← mulVec_mulVec]
    congr 1
    funext i
    rw [mulVec_diagonal, res_apply]
    simp only [mem_below, ite_mul, one_mul, zero_mul]
  have h5 := LinearMap.finrank_range_add_finrank_ker ((res ℂ (below a c)).domRestrict (Ker W'ᵀ))
  have h6 : LinearMap.range ((res ℂ (below a c)).domRestrict (Ker W'ᵀ)) =
      Ker W ⊓ Csub ℂ (below a c) := by
    rw [LinearMap.range_domRestrict]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨mem_Ker.2 (by rw [← h4]; exact mem_Ker.1 hy), fun i hi => ?_⟩
      rw [res_apply, ite_eq_right hi]
    · rintro ⟨hx, hx'⟩
      have h7 : res ℂ (below a c) x = x := by
        funext i
        rw [res_apply]
        split_ifs with hi
        · rfl
        · exact (hx' i hi).symm
      exact ⟨x, mem_Ker.2 (by rw [h4, h7]; exact mem_Ker.1 hx), h7⟩
  have h8 : finrank ℂ (LinearMap.ker ((res ℂ (below a c)).domRestrict (Ker W'ᵀ))) =
      Fintype.card V - #(below a c) := by
    rw [LinearMap.ker_domRestrict]
    have h9 : (LinearMap.ker (res ℂ (below a c))).comap (Ker W'ᵀ).subtype =
        (Csub ℂ (below a c)ᶜ).comap (Ker W'ᵀ).subtype := by
      congr 1
      ext x
      rw [LinearMap.mem_ker, mem_Csub]
      constructor
      · intro h i hi
        have := congrFun h i
        rwa [res_apply, ite_eq_left (by simpa using hi)] at this
      · intro h; funext i
        rw [res_apply]
        split_ifs with hi
        · exact h i (by simpa using hi)
        · rfl
    have h10 : Csub ℂ (below a c)ᶜ ≤ Ker W'ᵀ := fun x hx => by
      rw [mem_Ker, h4]
      have : res ℂ (below a c) x = 0 := by
        funext i
        rw [res_apply]
        split_ifs with hi
        · exact hx i (by simpa using hi)
        · rfl
      rw [this, mulVec_zero]
    rw [h9, (Submodule.comapSubtypeEquivOfLe h10).finrank_eq]
    refine le_antisymm ((finrank_Csub_le _).trans (card_compl _).le) ?_
    have h11 := finrank_le_card_add (U := (⊤ : Submodule ℂ (V → ℂ)))
      (U' := Csub ℂ (below a c)ᶜ) (below a c) fun x _ h i hi => h i (by simpa using hi)
    rw [finrank_top, finrank_fintype_fun_eq_card] at h11
    omega
  rw [h6, h8] at h5
  have h9 : #(below a c) ≤ Fintype.card V := card_le_univ _
  rw [h1]
  omega

/-! ## Orthogonality -/

/-- The products of Step 1. -/
def prodSet (a : V → ℕ) (K : Submodule ℂ (V → ℂ)) (N : ℕ → Submodule ℂ (V → ℂ)) :
    Set (Sym2 V → ℂ) :=
  {z | ∃ (p : ℕ) (x y : V → ℂ), z = sy x y ∧ y ∈ N (p + 1) ∧ x ∈ Csub ℂ (below a (p + 1)) ∧
    (x ∈ K ∨ x ∈ N (p + 1) ∧ y ∈ Csub ℂ (below a (p + 1)))}

variable (F : SimpleGraph V) [DecidableRel F.Adj]

theorem sum_edges {R : Type*} [AddCommMonoid R] (f : V → V → R) (g : Sym2 V → R)
    (h : ∀ i l, g s(i, l) = f i l + f l i) :
    ∑ e ∈ F.edgeFinset, g e = ∑ i, ∑ l, if F.Adj i l then f i l else 0 := by
  rw [← Fintype.sum_prod_type (f := fun x : V × V => if F.Adj x.1 x.2 then f x.1 x.2 else 0),
    ← sum_filter]
  rw [← sum_fiberwise_of_maps_to (s := univ.filter fun x : V × V => F.Adj x.1 x.2)
    (t := F.edgeFinset) (g := fun x : V × V => s(x.1, x.2)) (fun x hx => by simpa using hx)]
  refine sum_congr rfl fun e he => ?_
  induction e using Sym2.ind with
  | _ i l =>
    have hil : F.Adj i l := by simpa using he
    have h1 : (univ.filter fun x : V × V => F.Adj x.1 x.2).filter
        (fun x => s(x.1, x.2) = s(i, l)) = {(i, l), (l, i)} := by
      ext ⟨x, y⟩
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Sym2.eq_iff,
        Prod.mk.injEq]
      constructor
      · exact fun h => h.2
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨hil, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨hil.symm, Or.inr ⟨rfl, rfl⟩⟩
    rw [h1, sum_pair (by simp [hil.ne]), h]

/-- Two spaces of functions that are orthogonal for the bilinear pairing. -/
theorem finrank_add_le {E : Type*} [Fintype E] (A B : Submodule ℂ (E → ℂ))
    (h : ∀ x ∈ A, ∀ y ∈ B, ∑ e, x e * y e = 0) :
    finrank ℂ A + finrank ℂ B ≤ Fintype.card E := by
  let b := Module.finBasis ℂ A
  let M : Matrix (Fin (finrank ℂ A)) E ℂ := Matrix.of fun r e => (b r).1 e
  have h1 : M.rank = finrank ℂ A := by
    have : LinearIndependent ℂ M.row := b.linearIndependent.map' A.subtype A.ker_subtype
    rw [this.rank_matrix, Fintype.card_fin]
  have h2 := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  have h3 : B ≤ LinearMap.ker M.mulVecLin := fun y hy =>
    LinearMap.mem_ker.2 (funext fun r => h _ (b r).2 y hy)
  have h4 := Submodule.finrank_mono h3
  rw [finrank_fintype_fun_eq_card] at h2
  change M.rank + _ = _ at h2
  omega

theorem finrank_Tan_add_le {W : Matrix V V ℂ} (hW : W.IsSymm) (a : V → ℕ) :
    finrank ℂ (Tan F W) +
      finrank ℂ ((Submodule.span ℂ (prodSet a (Ker W) (Nsub W a))).map (resE F.edgeFinset)) ≤
        #F.edgeFinset := by
  let J : Tan F W →ₗ[ℂ] (F.edgeFinset → ℂ) :=
    { toFun := fun M e => Sym2.lift (⟨fun i l => M.1 i l + M.1 l i, fun _ _ => add_comm _ _⟩ :
        {f : V → V → ℂ // ∀ i l, f i l = f l i}) e.1
      map_add' := fun M M' => by
        funext ⟨e, he⟩
        induction e using Sym2.ind with
        | _ i l => simp only [Submodule.coe_add, Sym2.lift_mk, Matrix.add_apply, Pi.add_apply]; ring
      map_smul' := fun t M => by
        funext ⟨e, he⟩
        induction e using Sym2.ind with
        | _ i l =>
          simp only [Submodule.coe_smul, Sym2.lift_mk, Matrix.smul_apply, Pi.smul_apply,
            smul_eq_mul, RingHom.id_apply]; ring }
  have hsym : ∀ M : Tan F W, ∀ i l, M.1 l i = M.1 i l := fun M i l => M.2.1.1.apply i l
  have hJ : Function.Injective J := by
    rw [injective_iff_map_eq_zero]
    intro M hM
    refine Subtype.ext (Matrix.ext fun i l => ?_)
    by_cases h : F.Adj i l
    · have h1 := congrFun hM ⟨s(i, l), by simpa using h⟩
      change M.1 i l + M.1 l i = 0 at h1
      rw [hsym M i l, ← two_mul] at h1
      exact (mul_eq_zero.1 h1).resolve_left two_ne_zero
    · exact M.2.1.2 i l h
  have h1 := finrank_add_le (LinearMap.range J)
    ((Submodule.span ℂ (prodSet a (Ker W) (Nsub W a))).map (resE F.edgeFinset)) (by
      rintro _ ⟨M, rfl⟩ _ ⟨z, hz, rfl⟩
      induction hz using Submodule.span_induction with
      | zero => simp
      | add x y _ _ hx hy =>
        rw [map_add]; simp only [Pi.add_apply, mul_add, sum_add_distrib]; rw [hx, hy, add_zero]
      | smul t x _ hx =>
        rw [map_smul]; simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ t, ← mul_sum]
        rw [hx, mul_zero]
      | mem z hz =>
        obtain ⟨p, x, y, rfl, hy, hx, h⟩ := hz
        have h2 : x ⬝ᵥ M.1 *ᵥ y = 0 := by
          have hsw : ∀ x, x ᵥ* W = W *ᵥ x := fun x => by
            rw [← vecMul_transpose, hW.eq]
          rcases h with h | ⟨h, h'⟩
          · refine M.2.2 (below a (p + 1)) univ x y hx (fun i hi => absurd (mem_univ i) hi)
              (fun j _ => ?_) fun i hi => hy i (mem_below.1 hi)
            rw [hsw, mem_Ker.1 h]; rfl
          · refine M.2.2 (below a (p + 1)) (below a (p + 1)) x y hx h' (fun j hj => ?_)
              fun i hi => hy i (mem_below.1 hi)
            rw [hsw]; exact h j (mem_below.1 hj)
        have h3 := sum_edges F (fun i l => 2 * (x i * M.1 i l * y l))
          (fun e => Sym2.lift (⟨fun i l => M.1 i l + M.1 l i, fun _ _ => add_comm _ _⟩ :
            {f : V → V → ℂ // ∀ i l, f i l = f l i}) e * sy x y e) (fun i l => by
              simp only [Sym2.lift_mk, sy_mk, hsym M i l]; ring)
        rw [← sum_coe_sort] at h3
        refine h3.trans ?_
        refine Eq.trans ?_ ((congrArg (2 * ·) h2).trans (mul_zero _))
        simp only [dotProduct, mulVec, mul_sum]
        refine sum_congr rfl fun i _ => sum_congr rfl fun l _ => ?_
        split_ifs with hil
        · ring
        · rw [M.2.1.2 i l hil]; ring)
  rwa [LinearMap.finrank_range_of_inj hJ, Fintype.card_coe] at h1

/-- The trace bound for the products of Step 1. -/
theorem sum_le_finrank_prod (a : V → ℕ) (K : Submodule ℂ (V → ℂ)) (N : ℕ → Submodule ℂ (V → ℂ))
    (hN : ∀ c, K ≤ N c) (val : Sym2 V → ℝ)
    (hval : ∀ i l, val s(i, l) = dia (gr K (below a (a i)) (block a (a i))) i *
          dia (gr (N (a i + 1)) (below a (a l)) (block a (a l))) l +
        dia (gr K (below a (a l)) (block a (a l))) l *
          dia (gr (N (a l + 1)) (below a (a i)) (block a (a i))) i -
        dia (gr K (below a (a i)) (block a (a i))) i *
          dia (gr K (below a (a l)) (block a (a l))) l) :
    ∑ e ∈ F.edgeFinset, val e ≤
      finrank ℂ ((Submodule.span ℂ (prodSet a K N)).map (resE F.edgeFinset)) := by
  have hdiag : ∀ e ∈ F.edgeFinset, ¬ e.IsDiag := fun e he =>
    F.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.1 he)
  have h1 : ∀ e : F.edgeFinset, ∃ v ∈ Submodule.span ℂ (leadSet a K N),
      ⟪unitE (e : Sym2 V), frob v⟫_ℂ = ((‖frob v‖ ^ 2 : ℝ) : ℂ) ∧ val e ≤ ‖frob v‖ ^ 2 := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ i l =>
      rw [hval]
      exact exists_witness a hN fun h => hdiag _ he (by simp [h])
  choose v hv hv1 hv2 using h1
  let L : EuclideanSpace ℂ (V × V) →ₗ[ℂ] (F.edgeFinset → ℂ) :=
    LinearMap.pi fun e => (innerₛₗ ℂ (unitE (e : Sym2 V)))
  have h2 := sum_le_finrank ((Submodule.span ℂ (leadSet a K N)).map frob)
    (orthonormal_unitE F.edgeFinset hdiag) L (fun _ _ => rfl) (fun e => frob (v e))
    (fun e => Submodule.mem_map_of_mem (hv e)) hv1
  have h3 : ((Submodule.span ℂ (leadSet a K N)).map frob).map L =
      (Submodule.span ℂ (leadSet a K N)).map (resE F.edgeFinset) := by
    rw [← Submodule.map_comp]
    have : L ∘ₗ frob = ((√2 : ℝ) : ℂ) • resE F.edgeFinset := by
      refine LinearMap.ext fun z => funext fun e => ?_
      exact inner_unitE (hdiag _ e.2) z
    rw [this, Submodule.map_smul _ _ _ (by
      rw [Complex.ofReal_ne_zero]; positivity)]
  rw [h3] at h2
  have h4 := finrank_lead_le a F.edgeFinset (Submodule.span ℂ (prodSet a K N)) (leadSet a K N) (by
    rintro _ ⟨p, q, x, y, rfl, h⟩
    have hb : ∀ {c c' : ℕ}, c ≤ c' → Csub ℂ (below a c ∪ block a c) ≤ Csub ℂ (below a (c' + 1)) :=
      fun {c c'} h => by
        rw [← below_succ]
        exact Csub_mono fun i hi => mem_below.2 (by have := mem_below.1 hi; omega)
    rcases h with ⟨⟨x, hx, rfl⟩, y, hy, rfl⟩ | ⟨rfl, ⟨x, hx, rfl⟩, y, hy, rfl⟩
    · exact ⟨sy x y, Submodule.subset_span ⟨p, x, y, rfl, hy.1, hb le_rfl hx.2, Or.inl hx.1⟩,
        p + q, isLead_sy a hx.2 hy.2⟩
    · exact ⟨sy x y, Submodule.subset_span ⟨p, x, y, rfl, hy.1, hb le_rfl hx.2,
        Or.inr ⟨hx.1, hb le_rfl hy.2⟩⟩, p + p, isLead_sy a hx.2 hy.2⟩)
  calc ∑ e ∈ F.edgeFinset, val e = ∑ e : F.edgeFinset, val e := (sum_coe_sort _ _).symm
    _ ≤ ∑ e : F.edgeFinset, ‖frob (v e)‖ ^ 2 := sum_le_sum fun e _ => hv2 e
    _ ≤ _ := h2
    _ ≤ _ := by exact_mod_cast h4

/-! ## Summation over the vertices -/

theorem dia_eq_one {U : Submodule ℂ (V → ℂ)} {i : V} (h : Pi.single i 1 ∈ U) : dia U i = 1 := by
  have h1 := congrFun ((isProj_proj U).fix _ h) i
  rw [mulVec_single_one, Pi.single_eq_same] at h1
  change proj U i i = 1 at h1
  rw [dia, h1, Complex.one_re]

theorem sum_dia_gr (U : Submodule ℂ (V → ℂ)) {a : V → ℕ} {m : ℕ} (hm : ∀ i, a i < m) :
    ∑ i, dia (gr U (below a (a i)) (block a (a i))) i = finrank ℂ U := by
  have h1 : ∀ c, ∑ i ∈ univ with a i = c, dia (gr U (below a (a i)) (block a (a i))) i =
      finrank ℂ (gr U (below a c) (block a c)) := by
    intro c
    rw [← sum_dia, sum_filter]
    refine sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rw [h]
    · rw [dia, proj_eq_zero (gr_le _ _ _) (by simpa using h), Complex.zero_re]
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := range m) (g := a)
    (fun i _ => mem_range.2 (hm i))]
  simp only [h1]
  have h2 := sum_finrank_gr U a m
  have h3 : below a m = univ := by ext i; simp [hm i]
  rw [h3, Csub_univ, inf_top_eq] at h2
  exact_mod_cast h2

/-- Steps 4 and 5 for a balanced matrix. -/
theorem finrank_Tan_aux {W : Matrix V V ℂ} (hW : W ∈ symSpace ℂ F) {D : ℕ}
    (hD : ∀ i, F.degree i ≤ D) {a : V → ℕ} {μ : ℕ → ℝ} (hμ : Antitone μ)
    (hμ1 : ∀ c, 0 ≤ μ c ∧ μ c ≤ 1)
    (hg : ∀ c, (finrank ℂ (Ker W ⊓ Csub ℂ (below a (c + 1)) : Submodule ℂ (V → ℂ)) : ℝ) -
      finrank ℂ (Ker W ⊓ Csub ℂ (below a c) : Submodule ℂ (V → ℂ)) = μ c * #(block a c))
    {ε : ℝ} (hε : 0 ≤ ε)
    (hu : ∀ i, dia (gr (Ker W) (below a (a i)) (block a (a i))) i ≤ μ (a i) + ε) :
    (finrank ℂ (Tan F W) : ℝ) ≤ D / 2 * (Fintype.card V -
      (finrank ℂ (Ker W) : ℝ) ^ 2 / Fintype.card V) + D / 2 * Fintype.card V * ε := by
  obtain ⟨m, hm⟩ : ∃ m, ∀ i, a i < m :=
    ⟨univ.sup a + 1, fun i => Nat.lt_succ_of_le (le_sup (f := a) (mem_univ i))⟩
  have hbm : below a m = univ := by ext i; simp [hm i]
  have hb0 : below a 0 = ∅ := by ext i; simp
  let u : V → ℝ := fun i => dia (gr (Ker W) (below a (a i)) (block a (a i))) i
  let w : ℕ → V → ℝ := fun c i => dia (gr (Nsub W a c) (below a (a i)) (block a (a i))) i
  have hw0 : ∀ i, w 0 i = 1 := fun i => dia_eq_one (by
    rw [Nsub_zero]
    refine ⟨(Pi.single i 1 : V → ℂ), ⟨trivial, fun j hj => ?_⟩, ?_⟩
    · have : j ≠ i := by
        rintro rfl
        exact hj (mem_union_right _ (mem_block.2 rfl))
      exact Pi.single_eq_of_ne this _
    · funext j
      rw [res_apply]
      split_ifs with h
      · rfl
      · have : j ≠ i := by
          rintro rfl
          exact h (mem_block.2 rfl)
        exact (Pi.single_eq_of_ne (M := fun _ : V => ℂ) this _).symm)
  have hwm : ∀ i, w m i = u i := fun i => by simp only [w, u, Nsub_of_lt W a hm]
  let δ : ℕ → V → ℝ := fun c i => w c i - w (c + 1) i
  have hδ : ∀ c i, 0 ≤ δ c i := fun c i =>
    sub_nonneg.2 (dia_mono (gr_mono (Nsub_anti W a (Nat.le_succ c)) _ _) i)
  have hδs : ∀ c i, ∑ c' ∈ range c, δ c' i = 1 - w c i := fun c i => by
    rw [sum_range_sub' (fun c => w c i), hw0]
  have hblock : ∀ c, (#(below a (c + 1)) : ℝ) = #(below a c) + #(block a c) := fun c => by
    rw [below_succ, card_union_of_disjoint (disjoint_below_block a c)]; push_cast; rfl
  have hδl : ∀ c, ∑ i, δ c i = #(block a c) * (1 - μ c) := by
    intro c
    have h1 : ∀ c, (finrank ℂ (Nsub W a c) : ℝ) + #(below a c) =
        Fintype.card V + finrank ℂ (Ker W ⊓ Csub ℂ (below a c) : Submodule ℂ (V → ℂ)) :=
      fun c => by exact_mod_cast finrank_Nsub hW.1 a c
    simp only [δ, sum_sub_distrib]
    rw [show ∑ i, w c i = _ from sum_dia_gr _ hm, show ∑ i, w (c + 1) i = _ from sum_dia_gr _ hm]
    linarith [h1 c, h1 (c + 1), hg c, hblock c]
  -- the number of edges and the trace
  let f : V → V → ℝ := fun i l => (1 - u i) * (1 - u l) / 2 + u i * (1 - w (a i + 1) l)
  let val : Sym2 V → ℝ := Sym2.lift ⟨fun i l => u i * w (a i + 1) l + u l * w (a l + 1) i -
    u i * u l, fun i l => by ring⟩
  have h1 := sum_le_finrank_prod F a (Ker W) (Nsub W a) (Ker_le_Nsub W a) val fun _ _ => rfl
  have h2 : (finrank ℂ (Tan F W) : ℝ) + finrank ℂ ((Submodule.span ℂ
      (prodSet a (Ker W) (Nsub W a))).map (resE F.edgeFinset)) ≤ #F.edgeFinset := by
    exact_mod_cast finrank_Tan_add_le F hW.1 a
  have h3 : ∑ e ∈ F.edgeFinset, (1 - val e) = ∑ i, ∑ l, if F.Adj i l then f i l else 0 :=
    sum_edges F f _ fun i l => by simp only [val, Sym2.lift_mk, f]; ring
  have h4 : (finrank ℂ (Tan F W) : ℝ) ≤ ∑ i, ∑ l, if F.Adj i l then f i l else 0 := by
    rw [← h3, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]
    linarith
  -- the estimate for one ordered pair
  let S : V → ℝ := fun l => ∑ c ∈ range m, δ c l * ((1 + μ c + ε) / 2)
  have hS : ∀ l, 0 ≤ S l := fun l => sum_nonneg fun c _ =>
    mul_nonneg (hδ c l) (by linarith [(hμ1 c).1])
  have hu0 : ∀ i, 0 ≤ u i := fun i => dia_nonneg _ _
  have h5 : ∀ i l, f i l ≤ S l := by
    intro i l
    have h6 : 1 - u l = ∑ c ∈ range m, δ c l := by rw [hδs, hwm]
    have h7 : 1 - w (a i + 1) l = ∑ c ∈ range m, if c < a i + 1 then δ c l else 0 := by
      rw [← hδs, ← sum_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext c; simp only [mem_range, mem_filter]
      have := hm i; omega
    simp only [f, S]
    rw [h6, h7, mul_sum, mul_sum, sum_div, ← sum_add_distrib]
    refine sum_le_sum fun c _ => ?_
    split_ifs with hc
    · have h8 : u i ≤ μ c + ε := (hu i).trans (by linarith [hμ (show c ≤ a i by omega)])
      nlinarith [hδ c l]
    · nlinarith [hδ c l, hu0 i, (hμ1 c).1, mul_nonneg (hδ c l) (hu0 i),
        mul_nonneg (hδ c l) (hμ1 c).1, mul_nonneg (hδ c l) hε]
  have h6 : ∑ i, ∑ l, (if F.Adj i l then f i l else 0) ≤ D * ∑ l, S l := by
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun l _ => ?_
    calc ∑ i, (if F.Adj i l then f i l else 0) ≤ ∑ i, if F.Adj i l then S l else 0 :=
          sum_le_sum fun i _ => by split_ifs; exacts [h5 i l, le_rfl]
      _ = F.degree l * S l := by
          rw [← sum_filter, sum_const, nsmul_eq_mul, ← F.card_neighborFinset_eq_degree]
          congr 3
          ext i; simp [F.adj_comm]
      _ ≤ D * S l := mul_le_mul_of_nonneg_right (by exact_mod_cast hD l) (hS l)
  -- summation over the levels
  have hn : ∑ c ∈ range m, (#(block a c) : ℝ) = Fintype.card V := by
    have : ∀ c, (#(block a c) : ℝ) = #(below a (c + 1)) - #(below a c) := fun c => by
      rw [hblock]; ring
    simp only [this]
    rw [sum_range_sub (fun c => (#(below a c) : ℝ)), hbm, hb0, card_univ, card_empty]
    simp
  have hκ : ∑ c ∈ range m, #(block a c) * μ c = finrank ℂ (Ker W) := by
    simp only [mul_comm _ (μ _), ← hg]
    rw [sum_range_sub (fun c =>
      (finrank ℂ (Ker W ⊓ Csub ℂ (below a c) : Submodule ℂ (V → ℂ)) : ℝ)), hbm, hb0, Csub_univ,
      Csub_empty, inf_top_eq, inf_bot_eq, finrank_bot]
    simp
  have hcs : (finrank ℂ (Ker W) : ℝ) ^ 2 / Fintype.card V ≤
      ∑ c ∈ range m, #(block a c) * μ c ^ 2 := by
    refine div_le_of_le_mul₀ (by positivity) (sum_nonneg fun _ _ => by positivity) ?_
    rw [← hκ, ← hn, mul_comm (∑ c ∈ range m, #(block a c) * μ c ^ 2)]
    exact sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => by positivity)
      (fun _ _ => by positivity) fun _ _ => le_of_eq (by ring)
  have h7 : ∑ l, S l ≤ (Fintype.card V - ∑ c ∈ range m, #(block a c) * μ c ^ 2) / 2 +
      Fintype.card V / 2 * ε := by
    simp only [S]
    rw [sum_comm, ← hn, ← sum_sub_distrib, sum_div, sum_div, sum_mul, ← sum_add_distrib]
    refine sum_le_sum fun c _ => ?_
    rw [← sum_mul, hδl]
    have h8 : 0 ≤ (#(block a c) : ℝ) * (μ c * ε) :=
      mul_nonneg (by positivity) (mul_nonneg (hμ1 c).1 hε)
    nlinarith
  refine h4.trans (h6.trans ((mul_le_mul_of_nonneg_left h7 (by positivity)).trans ?_))
  have h8 : (0 : ℝ) ≤ D := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hcs h8]

/-! ## Scaling -/

theorem dg_dg {θ φ : V → ℝ} (h : ∀ i, θ i * φ i = 1) (x : V → ℂ) : dg θ (dg φ x) = x := by
  funext i
  rw [dg_apply, dg_apply, ← mul_assoc, ← Complex.ofReal_mul, h, Complex.ofReal_one, one_mul]

theorem dg_mem_Csub {θ φ : V → ℝ} (h : ∀ i, φ i * θ i = 1) {S : Finset V} {x : V → ℂ} :
    dg θ x ∈ Csub ℂ S ↔ x ∈ Csub ℂ S := by
  have h1 : ∀ (θ : V → ℝ) x, x ∈ Csub ℂ S → dg θ x ∈ Csub ℂ S := fun θ x hx i hi => by
    rw [dg_apply, hx i hi, mul_zero]
  exact ⟨fun hx => by rw [← dg_dg h x]; exact h1 φ _ hx, h1 θ x⟩

/-- The matrix `Φ M Φ`. -/
def scale (φ : V → ℝ) (M : Matrix V V ℂ) : Matrix V V ℂ := fun i l => φ i * M i l * φ l

theorem scale_mulVec (φ : V → ℝ) (M : Matrix V V ℂ) (x : V → ℂ) :
    scale φ M *ᵥ x = dg φ (M *ᵥ dg φ x) := by
  funext i
  rw [dg_apply]
  simp only [mulVec, dotProduct, scale, mul_sum, dg_apply]
  exact sum_congr rfl fun _ _ => by ring

theorem vecMul_scale (φ : V → ℝ) (M : Matrix V V ℂ) (x : V → ℂ) :
    x ᵥ* scale φ M = dg φ (dg φ x ᵥ* M) := by
  funext i
  rw [dg_apply]
  simp only [vecMul, dotProduct, scale, mul_sum, dg_apply]
  exact sum_congr rfl fun _ _ => by ring

theorem dot_dg (φ : V → ℝ) (x y : V → ℂ) : x ⬝ᵥ dg φ y = dg φ x ⬝ᵥ y := by
  simp only [dotProduct, dg_apply]
  exact sum_congr rfl fun _ _ => by ring

theorem scale_mem {φ : V → ℝ} {M : Matrix V V ℂ} (hM : M ∈ symSpace ℂ F) :
    scale φ M ∈ symSpace ℂ F :=
  ⟨Matrix.IsSymm.ext fun i l => by simp only [scale]; rw [hM.1.apply]; ring, fun i l h => by
    simp only [scale]; rw [hM.2 i l h]; ring⟩

theorem finrank_Tan_scale {θ φ : V → ℝ} (h : ∀ i, θ i * φ i = 1) (W : Matrix V V ℂ) :
    finrank ℂ (Tan F W) ≤ finrank ℂ (Tan F (scale φ W)) := by
  have hφ : ∀ i, (φ i : ℂ) ≠ 0 := fun i => by
    exact_mod_cast right_ne_zero_of_mul_eq_one (h i)
  let s : Tan F W →ₗ[ℂ] Tan F (scale φ W) :=
    { toFun := fun M => ⟨scale φ M.1, scale_mem F M.2.1, fun S T x y hx hy h1 h2 => by
        rw [scale_mulVec, dot_dg]
        refine M.2.2 S T _ _ (fun i hi => by rw [dg_apply, hx i hi, mul_zero])
          (fun i hi => by rw [dg_apply, hy i hi, mul_zero]) (fun j hj => ?_) fun i hi => ?_
        · have := h1 j hj
          rw [vecMul_scale, dg_apply] at this
          exact (mul_eq_zero.1 this).resolve_left (hφ j)
        · have := h2 i hi
          rw [scale_mulVec, dg_apply] at this
          exact (mul_eq_zero.1 this).resolve_left (hφ i)⟩
      map_add' := fun M M' => Subtype.ext (Matrix.ext fun i l => by
        simp only [scale, Submodule.coe_add, Matrix.add_apply]; ring)
      map_smul' := fun t M => Subtype.ext (Matrix.ext fun i l => by
        simp only [scale, Submodule.coe_smul, Matrix.smul_apply, smul_eq_mul,
          RingHom.id_apply]; ring) }
  refine LinearMap.finrank_le_finrank_of_injective (f := s) fun M M' hs => ?_
  refine Subtype.ext (Matrix.ext fun i l => ?_)
  have h1 : (φ i : ℂ) * M.1 i l * φ l = φ i * M'.1 i l * φ l :=
    congrFun (congrFun (congrArg Subtype.val hs) i) l
  exact mul_left_cancel₀ (hφ i) (mul_right_cancel₀ (hφ l) h1)

theorem Ker_scale {θ φ : V → ℝ} (h : ∀ i, θ i * φ i = 1) (W : Matrix V V ℂ) :
    Ker (scale φ W) = (Ker W).map (dg θ) := by
  have h' : ∀ i, φ i * θ i = 1 := fun i => by rw [mul_comm]; exact h i
  ext x
  rw [mem_Ker, scale_mulVec]
  constructor
  · intro hx
    refine ⟨dg φ x, mem_Ker.2 ?_, dg_dg h x⟩
    rw [← dg_dg h (W *ᵥ dg φ x), hx, map_zero]
  · rintro ⟨y, hy, rfl⟩
    rw [dg_dg h', mem_Ker.1 hy, map_zero]

theorem finrank_map_dg {θ φ : V → ℝ} (h : ∀ i, φ i * θ i = 1) (K : Submodule ℂ (V → ℂ))
    (S : Finset V) : finrank ℂ (K.map (dg θ) ⊓ Csub ℂ S : Submodule ℂ (V → ℂ)) =
      finrank ℂ (K ⊓ Csub ℂ S : Submodule ℂ (V → ℂ)) := by
  have h1 : K.map (dg θ) ⊓ Csub ℂ S = (K ⊓ Csub ℂ S).map (dg θ) := by
    ext x
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hx⟩; exact ⟨y, ⟨hy, (dg_mem_Csub h).1 hx⟩, rfl⟩
    · rintro ⟨y, hy, rfl⟩; exact ⟨⟨y, hy.1, rfl⟩, (dg_mem_Csub h).2 hy.2⟩
  rw [h1]
  exact (Submodule.equivMapOfInjective (dg θ)
    (Function.LeftInverse.injective (g := dg φ) (dg_dg h)) _).finrank_eq.symm

theorem gr_map_dg {θ φ θ' : V → ℝ} (h : ∀ i, φ i * θ i = 1) (K : Submodule ℂ (V → ℂ))
    (S T : Finset V) (hT : ∀ i ∈ T, θ i = θ' i) :
    gr (K.map (dg θ)) S T = (gr K S T).map (dg θ') := by
  have h1 : ∀ x, res ℂ T (dg θ x) = dg θ' (res ℂ T x) := fun x => by
    funext i
    rw [res_apply, dg_apply, dg_apply, res_apply]
    split_ifs with hi
    · rw [hT i hi]
    · rw [mul_zero]
  ext x
  constructor
  · rintro ⟨_, ⟨⟨y, hy, rfl⟩, hx⟩, rfl⟩
    exact ⟨_, ⟨y, ⟨hy, (dg_mem_Csub h).1 hx⟩, rfl⟩, (h1 y).symm⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨dg θ y, ⟨⟨y, hy.1, rfl⟩, (dg_mem_Csub h).2 hy.2⟩, h1 y⟩

/-- **The dimension bound in Proposition 10**, for the space of matrices satisfying (4.1). -/
theorem finrank_Tan_le {W : Matrix V V ℂ} (hW : W ∈ symSpace ℂ F) {D : ℕ}
    (hD : ∀ i, F.degree i ≤ D) :
    (finrank ℂ (Tan F W) : ℝ) ≤ D * W.rank * (1 - W.rank / (2 * Fintype.card V)) := by
  let g : Finset V → ℝ := fun S => finrank ℂ (Ker W ⊓ Csub ℂ S : Submodule ℂ (V → ℂ))
  obtain ⟨a, μ, hμ, hμ1, hss, hg⟩ := exists_chain g
    (fun S T h => by
      exact (Nat.cast_le (α := ℝ)).2
        (Submodule.finrank_mono (inf_le_inf_left (Ker W) (Csub_mono (K := ℂ) h))))
    (by simp only [g]; rw [Csub_empty, inf_bot_eq, finrank_bot, Nat.cast_zero])
    (fun S => (Nat.cast_le (α := ℝ)).2 ((Submodule.finrank_mono inf_le_right).trans
      (finrank_Csub_le S)))
  have hgr : ∀ c, ∀ T ⊆ block a c, (finrank ℂ (gr (Ker W) (below a c) T) : ℝ) =
      g (below a c ∪ T) - g (below a c) := fun c T hT => by
    have := finrank_gr (Ker W) ((disjoint_below_block a c).mono_right hT)
    rw [eq_sub_iff_add_eq]
    simp only [g]
    exact_mod_cast this
  have key : (finrank ℂ (Tan F W) : ℝ) ≤ D / 2 * (Fintype.card V -
      (finrank ℂ (Ker W) : ℝ) ^ 2 / Fintype.card V) := by
    have h1 : ∀ ε : ℝ, 0 < ε → (finrank ℂ (Tan F W) : ℝ) ≤ D / 2 * (Fintype.card V -
        (finrank ℂ (Ker W) : ℝ) ^ 2 / Fintype.card V) + D / 2 * Fintype.card V * ε := by
      intro ε hε
      have h2 : ∀ c, ∃ θ : V → ℝ, (∀ i, 0 < θ i) ∧ ∀ i ∈ block a c,
          |dia ((gr (Ker W) (below a c) (block a c)).map (dg θ)) i - μ c| ≤ ε := fun c =>
        exists_balance (gr_le _ _ _)
          (by rw [hgr c _ subset_rfl, ← below_succ]; exact hg c) (fun T hT => by
            have h3 := Submodule.finrank_mono (gr_inf_le (Ker W) (S := below a c) hT)
            have h4 := hss c T hT
            rw [← hgr c T hT] at h4
            exact le_trans (by exact_mod_cast h3) h4) hε
      choose Θ hΘ0 hΘ using h2
      let θ : V → ℝ := fun i => Θ (a i) i
      let φ : V → ℝ := fun i => (θ i)⁻¹
      have hθ : ∀ i, θ i * φ i = 1 := fun i => mul_inv_cancel₀ (hΘ0 _ _).ne'
      have hφ : ∀ i, φ i * θ i = 1 := fun i => inv_mul_cancel₀ (hΘ0 _ _).ne'
      have h3 := finrank_Tan_aux F (scale_mem F (φ := φ) hW) hD hμ hμ1 (fun c => by
        rw [Ker_scale hθ, finrank_map_dg hφ, finrank_map_dg hφ]; exact hg c) hε.le (fun i => by
        rw [Ker_scale hθ, gr_map_dg hφ _ _ _ (θ' := Θ (a i)) fun j hj => by
          simp only [θ, mem_block.1 hj]]
        linarith [(abs_le.1 (hΘ _ i (mem_block.2 rfl))).2])
      have h4 : finrank ℂ (Ker (scale φ W)) = finrank ℂ (Ker W) := by
        have := finrank_map_dg hφ (Ker W) univ
        rwa [Csub_univ, inf_top_eq, inf_top_eq, ← Ker_scale hθ] at this
      rw [h4] at h3
      exact le_trans (by exact_mod_cast finrank_Tan_scale F hθ W) h3
    refine le_of_forall_pos_le_add fun η hη => ?_
    have h2 : (0 : ℝ) ≤ D / 2 * Fintype.card V := by positivity
    refine (h1 (η / (D / 2 * Fintype.card V + 1)) (by positivity)).trans ?_
    gcongr
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  refine key.trans (le_of_eq ?_)
  have h1 : (finrank ℂ (Ker W) : ℝ) + W.rank = Fintype.card V := by exact_mod_cast finrank_Ker W
  rcases (Nat.cast_nonneg (α := ℝ) (Fintype.card V)).eq_or_lt with h2 | h2
  · have h3 : (W.rank : ℝ) = 0 := by
      have h4 : (0 : ℝ) ≤ W.rank := by positivity
      have h5 : (0 : ℝ) ≤ finrank ℂ (Ker W) := by positivity
      linarith
    rw [h3, ← h2]; simp
  · rw [eq_sub_of_add_eq h1]
    field_simp
    ring

end BoundedDegreeComplementRigidity
