import SquareSpans

/-!
# Ranks of the two square spans

For the dimension claims of #1592, restrict to one orientation of each edge.
Test the dual incidence map on individual edges to compute its kernel.
-/

namespace ConwayNinetyNineTransport.SquareSpans
open SimpleGraph Finset Module
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ε : ℝ}

def edges (G : SimpleGraph V) (ε : ℝ) : Submodule ℝ (V × V → ℝ) where
  carrier := {Z | (∀ x y, ¬ G.Adj x y → Z (x,y) = 0) ∧
    ∀ x y, Z (y,x) = ε * Z (x,y)}
  zero_mem' := by simp
  add_mem' := by
    rintro X Y ⟨p,q⟩ ⟨s,t⟩
    exact ⟨fun x y n => by simp [p x y n,s x y n],
      fun x y => by simp only [Pi.add_apply,q x y,t x y,mul_add]⟩
  smul_mem' := by
    rintro c X ⟨p,q⟩
    exact ⟨fun x y n => by simp [p x y n],
      fun x y => by simp only [Pi.smul_apply,smul_eq_mul,q x y]; ring⟩

def half (G : SimpleGraph V) [DecidableRel G.Adj] : Finset (V × V) :=
  univ.filter fun p => G.Adj p.1 p.2 ∧ Fintype.equivFin V p.1 < Fintype.equivFin V p.2

omit [DecidableEq V] in
theorem half_card (h : G.IsSRGWith 99 14 1 2) : (half G).card = 693 := by
  let B (i j : V) : ℕ :=
    if G.Adj i j ∧ Fintype.equivFin V i < Fintype.equivFin V j then 1 else 0
  have bc : (half G).card = ∑ i, ∑ j, B i j := by
    unfold half
    rw [← Fintype.sum_prod_type (fun p => B p.1 p.2)]
    simp [B]
  have two (i j : V) : B i j + B j i = if G.Adj i j then 1 else 0 := by
    by_cases a : G.Adj i j
    · have ne := (Fintype.equivFin V).injective.ne a.ne
      rcases lt_or_gt_of_ne ne with l|l <;> simp [B, a, a.symm, l, l.not_gt]
    · have b : ¬ G.Adj j i := fun e => a e.symm
      simp [B,a,b]
  have row (i : V) : ∑ j, (B i j + B j i) = 14 := by
    have hh : univ.filter (G.Adj i) = G.neighborFinset i := by ext; simp
    simp_rw [two]
    rw [sum_boole,hh,card_neighborFinset_eq_degree]
    exact h.regular i
  have t : (∑ i, ∑ j, (B i j + B j i)) = 99 * 14 := by simp [row,h.card]
  simp_rw [sum_add_distrib] at t
  rw [sum_comm (f := fun i j => B j i)] at t
  rw [bc]
  omega

theorem edges_rank (h : G.IsSRGWith 99 14 1 2) (sg : ε = 1 ∨ ε = -1) :
    finrank ℝ (edges G ε) = 693 := by
  let L : edges G ε →ₗ[ℝ] (↥(half G) → ℝ) := {
    toFun := fun X p => X.val p.val
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  have inj : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro X hx
    apply Subtype.ext
    funext ⟨i,j⟩
    change X.val (i,j) = 0
    by_cases a : G.Adj i j
    · have ne := (Fintype.equivFin V).injective.ne a.ne
      rcases lt_or_gt_of_ne ne with l|l
      · exact congrFun hx ⟨(i,j),mem_filter.mpr ⟨mem_univ _,a,l⟩⟩
      · have z : X.val (j,i) = 0 :=
          congrFun hx ⟨(j,i),mem_filter.mpr ⟨mem_univ _,a.symm,l⟩⟩
        rw [X.property.2 j i,z,mul_zero]
    exact X.property.1 i j a
  have surj : Function.Surjective L := by
    intro y
    let A (i j : V) := if p : (i,j) ∈ half G then y ⟨_,p⟩ else 0
    let X : V × V → ℝ := fun p => A p.1 p.2 + ε * A p.2 p.1
    have mem : X ∈ edges G ε := by
      constructor
      · intro i j n
        have b : ¬ G.Adj j i := fun e => n e.symm
        simp [X,A,half,n,b]
      · intro i j
        dsimp [X]
        rcases sg with rfl|rfl <;> ring
    refine ⟨⟨_,mem⟩,?_⟩
    funext ⟨⟨i,j⟩,p⟩
    change A i j + ε * A j i = y ⟨(i,j),p⟩
    have lt : Fintype.equivFin V i < Fintype.equivFin V j := (mem_filter.mp p).2.2
    have n : (j,i) ∉ half G := fun pp => lt.not_gt (mem_filter.mp pp).2.2
    simp only [A,dite_eq_left p,dite_eq_right n,mul_zero,add_zero]
  rw [(LinearEquiv.ofBijective L ⟨inj,surj⟩).finrank_eq,finrank_pi,Fintype.card_coe,half_card h]

def incidence (G : SimpleGraph V) (ε : ℝ) : edges G ε →ₗ[ℝ] (V → ℝ) where
  toFun X i := ∑ j, X.val (i,j)
  map_add' := by intros; ext; simp [sum_add_distrib]
  map_smul' := by intros; ext; simp [mul_sum]

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem kernel_rank :
    finrank ℝ (LinearMap.ker (incidence G ε)) = finrank ℝ (flows G ε) := by
  let E := edges G ε
  have f : Submodule.map E.subtype (LinearMap.ker (incidence G ε)) = flows G ε := by
    ext X
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨z.property.1,z.property.2,fun i => congrFun (LinearMap.mem_ker.mp hz) i⟩
    · rintro ⟨p,q,r⟩
      exact ⟨⟨X,p,q⟩,LinearMap.mem_ker.mpr (funext r),rfl⟩
  rw [← f]
  exact (Submodule.equivMapOfInjective E.subtype E.subtype_injective _).finrank_eq

def point (i : V) : V → ℝ := Pi.single i 1

omit [DecidableRel G.Adj] in
theorem relation (sg : ε = 1 ∨ ε = -1)
    (φ : LinearMap.ker (incidence G ε).dualMap) {i j : V} (a : G.Adj i j) :
    φ.val (point i) + ε * φ.val (point j) = 0 := by
  have e : dart ε i j ∈ edges G ε := ⟨fun _ _ n => off_dart a n, rev_dart sg i j⟩
  let d : edges G ε := ⟨_,e⟩
  have t : incidence G ε d = point i + ε • point j := by
    funext k
    change (∑ l, dart ε i j (k,l)) = _
    simpa only [point,Pi.single_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul] using
      (dart_row (ε := ε) i j k)
  have eq : φ.val (incidence G ε d) = 0 := DFunLike.congr_fun (LinearMap.mem_ker.mp φ.property) d
  simpa [t] using eq

theorem point_eq (h : G.IsSRGWith 99 14 1 2) (sg : ε = 1 ∨ ε = -1)
    (φ : LinearMap.ker (incidence G ε).dualMap) (i j : V) :
    φ.val (point i) = φ.val (point j) := by
  by_cases e : i = j
  · rw [e]
  have aux {u : V} (a : G.Adj i u) (b : G.Adj j u) :
      φ.val (point i) = φ.val (point j) := by
    linarith [relation sg φ a,relation sg φ b]
  by_cases a : G.Adj i j
  · exact aux (mate_spec h a).1 (mate_spec h a).2
  obtain ⟨u,_,_,both⟩ := pair_exists h e a
  exact aux ((both u).mpr (Or.inl rfl)).1 ((both u).mpr (Or.inl rfl)).2

theorem detect (h : G.IsSRGWith 99 14 1 2) (sg : ε = 1 ∨ ε = -1)
    (φ : LinearMap.ker (incidence G ε).dualMap) (i : V) (z : φ.val (point i) = 0) : φ = 0 := by
  apply Subtype.ext
  apply (Pi.basisFun ℝ V).ext
  intro j
  change φ.val _ = 0
  rw [Pi.basisFun_apply]
  exact (point_eq h sg φ j i).trans z

theorem skew_nullity (h : G.IsSRGWith 99 14 1 2) :
    finrank ℝ (LinearMap.ker (incidence G (-1)).dualMap) = 1 := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by rw [h.card]; decide)
  let L : LinearMap.ker (incidence G (-1)).dualMap →ₗ[ℝ] ℝ := {
    toFun := fun φ => φ.val (point i)
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  have inj : Function.Injective L := by
    intro φ ψ e
    apply sub_eq_zero.mp
    apply detect h (Or.inr rfl) (φ - ψ) i
    change L φ - L ψ = 0
    exact sub_eq_zero.mpr e
  let σ : Module.Dual ℝ (V → ℝ) := {
    toFun := fun v => ∑ i, v i
    map_add' := by intros; simp [sum_add_distrib]
    map_smul' := by intros; simp [mul_sum] }
  have mem : σ ∈ LinearMap.ker (incidence G (-1)).dualMap := by
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro X
    change (∑ u, ∑ v, X.val (u,v)) = 0
    have neg : (∑ u, ∑ v, X.val (u,v)) = -(∑ u, ∑ v, X.val (u,v)) := by
      calc
        _ = ∑ u, ∑ v, X.val (v,u) := sum_comm
        _ = _ := by
          simp only [← sum_neg_distrib]
          exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by
            rw [X.property.2 u v,neg_one_mul]
    linarith
  have surj : Function.Surjective L := by
    intro c
    refine ⟨c • (⟨_,mem⟩ : LinearMap.ker (incidence G (-1)).dualMap),?_⟩
    rw [map_smul]
    change c * ∑ j, point i j = c
    simp [point,Pi.single_apply]
  rw [(LinearEquiv.ofBijective L ⟨inj,surj⟩).finrank_eq,finrank_self]

theorem symm_nullity (h : G.IsSRGWith 99 14 1 2) :
    finrank ℝ (LinearMap.ker (incidence G 1).dualMap) = 0 := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by rw [h.card]; decide)
  have ni : (G.neighborFinset i).card = 14 := (G.card_neighborFinset_eq_degree i).trans (h.regular i)
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (G.neighborFinset i).card by omega)
  have e : LinearMap.ker (incidence G 1).dualMap = ⊥ := by
    apply eq_bot_iff.mpr
    intro φ hφ
    let t : LinearMap.ker (incidence G 1).dualMap := ⟨φ,hφ⟩
    have z : t.val (point i) = 0 := by
      linarith [relation (Or.inl rfl) t ((G.mem_neighborFinset i j).mp hj),
        point_eq h (Or.inl rfl) t i j]
    exact congrArg Subtype.val (detect h (Or.inl rfl) t i z)
  simp [e]

theorem ranks (h : G.IsSRGWith 99 14 1 2) (sg : ε = 1 ∨ ε = -1) :
    finrank ℝ (squares G ε) + 99 = 693 + finrank ℝ (LinearMap.ker (incidence G ε).dualMap) := by
  have a := (incidence G ε).finrank_range_add_finrank_ker
  have b := (incidence G ε).dualMap.finrank_range_add_finrank_ker
  rw [LinearMap.finrank_range_dualMap_eq_finrank_range,Subspace.dual_finrank_eq,
    finrank_pi,h.card] at b
  rw [edges_rank h sg,kernel_rank,← span_eq h sg] at a
  omega

theorem signed_dimension (h : G.IsSRGWith 99 14 1 2) : finrank ℝ (squares G (-1)) = 595 := by
  have r := ranks h (Or.inr (rfl : (-1 : ℝ) = -1))
  rw [skew_nullity h] at r
  omega

theorem alternating_dimension (h : G.IsSRGWith 99 14 1 2) : finrank ℝ (squares G 1) = 594 := by
  have r := ranks h (Or.inl (rfl : (1 : ℝ) = 1))
  rw [symm_nullity h] at r
  omega

end
end ConwayNinetyNineTransport.SquareSpans
