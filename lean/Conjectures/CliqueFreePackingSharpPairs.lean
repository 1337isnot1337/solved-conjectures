import Conjectures.CliqueFreePackingSharpMeans

/-! # The joint flag calculation for two adjacent cells -/

namespace CliqueFreePacking.Sharp
open Finset Sampling Drift
open scoped Classical
noncomputable section

variable {I : Type} [DecidableEq I]

private theorem idle_union (q : I → ℝ) {U V : Finset I} (h : Disjoint U V) :
    idleMass q (U ∪ V) = idleMass q U * idleMass q V := prod_union h

private theorem erase_cover {S : Finset I} {i : I} (h : i ∈ S) (T : Finset I) :
    S ∪ T = S ∪ T.erase i := by
  ext j
  by_cases e : j = i
  · subst j; simp [h]
  simp [e]

private theorem cancel_two (q : I → ℝ) (hq : ∀ i, q i < 1) (X U W : Finset I)
    (c d : ℝ) (a : Disjoint X U)
    (b : Disjoint (X ∪ U) W) :
    idleMass q (X ∪ U ∪ W) / (idleMass q X * c * d) =
      idleMass q U / c * (idleMass q W / d) := by
  rw [idle_union q b,idle_union q a,mul_assoc,mul_assoc,mul_div_mul_left _ _
    (idle_pos hq X).ne',div_mul_div_comm]

variable {B V : Type} [Fintype B] [Fintype V] [DecidableEq B] [DecidableEq V] {k : ℕ}
    {N : Cell B k V → Finset (Cell B k V)} {q : Cell B k V → ℝ}
    {D : B → Board k V} {θ : ℝ} {i j : Cell B k V}

namespace Rare
variable (h : Rare N q D θ)
include h

theorem cell_mean (hn : Neighbors N D) (hi : i ∈ support D i.1) :
    1 ≤ mean (law q) (cellFlag N q D i) ∧
      mean (law q) (cellFlag N q D i) ≤ 1+32*θ^2 := by
  let U := rowSet D i
  let W := colSet D i
  have ui : i ∈ U := resource_iff.mpr ⟨hi,rfl⟩
  have wi : i ∈ W := resource_iff.mpr ⟨hi,rfl⟩
  have a : Disjoint (N i) U := hn.away i (row_subset _ _)
  have b : Disjoint (N i ∪ U) (W.erase i) := by
    refine disjoint_union_left.mpr ⟨(hn.away i (col_subset _ _)).mono_right (erase_subset _ _),?_⟩
    exact disjoint_left.mpr fun _ hu hw => (mem_erase.mp hw).1
      (different_axes D i hu (mem_erase.mp hw).2)
  have form : cellFlag N q D i = fun ω => clear (N i ∪ U ∪ W) ω /
      (idleMass q (N i) * (1-∑ j ∈ U, q j) * (1-∑ j ∈ W, q j)) := by
    funext ω
    unfold cellFlag cellRetained flag retain
    rw [clear_union,clear_union,div_mul_div_comm,div_mul_div_comm]
  rw [form,clear_expect,erase_cover (mem_union_right (N i) ui) W,cancel_two q h.lt_one _ _ _
    _ _ a b]
  have u := h.ratio_bound (S:=U) (h.rate _ (.inl (row i)))
  have w := h.erased_ratio wi (h.rate _ (.inr (col i)))
  have e := product_close u w (by norm_num) (by linarith only [h.square,w.2])
  exact ⟨e.1,e.2.trans (by linarith only [sq_nonneg θ])⟩

end Rare

private theorem outside_except (hn : Neighbors N D) (hj : j ∈ N i)
    {U : Finset (Cell B k V)} (hu : U ⊆ support D i.1) :
    Disjoint (N i ∪ N j) (U.erase i) := by
  refine disjoint_union_left.mpr ⟨(hn.away _ hu).mono_right (erase_subset _ _),?_⟩
  refine disjoint_left.mpr ?_
  intro l hl he
  obtain ⟨ne,h⟩ := mem_erase.mp he
  exact ne (hn.unique _ _ _ hl (hn.symm _ _ hj) (supported_iff.mp (hu h)).1)

private theorem separate_boards (ne : i.1 ≠ j.1) {U W : Finset (Cell B k V)}
    (hu : U ⊆ support D i.1) (hw : W ⊆ support D j.1) :
    Disjoint (U.erase i) (W.erase j) := by
  refine disjoint_left.mpr ?_
  intro l a b
  exact ne ((supported_iff.mp (hu (mem_erase.mp a).2)).1.symm.trans
    (supported_iff.mp (hw (mem_erase.mp b).2)).1)

omit [DecidableEq B] [DecidableEq V] in
theorem opposite_mem (z : Fin k ⊕ V) (hi : i ∈ support D i.1) : i ∈ opposite D z i := by
  cases z <;> exact resource_iff.mpr ⟨hi,rfl⟩

theorem Rare.pair_mean (h : Rare N q D θ) (hn : Neighbors N D) (z : Fin k ⊕ V)
    (hj : j ∈ N i) :
    let E := mean (law q) (fun ω => testFlag N q D z i ω * cellFlag N q D j ω)
    1 ≤ E ∧ E ≤ 1+32*θ^2 := by
  let U := opposite D z i
  let V' := rowSet D j
  let W := colSet D j
  let X := N i ∪ N j
  let u := 1 - ∑ l ∈ U, q l
  let v := 1 - ∑ l ∈ V', q l
  let w := 1 - ∑ l ∈ W, q l
  have hi := hn.symm _ _ hj
  have us : U ⊆ support D i.1 := opposite_subset _ _ _
  have vs : V' ⊆ support D j.1 := row_subset _ _
  have ws : W ⊆ support D j.1 := col_subset _ _
  have ne := hn.external _ _ hj
  have dx : Disjoint (N i) (N j) :=
    disjoint_left.mpr fun l hl => hn.free i j l hj hl
  have du : Disjoint X (U.erase i) := outside_except hn hj us
  have dv : Disjoint (X ∪ U.erase i) (V'.erase j) := by
    refine disjoint_union_left.mpr ⟨?_,separate_boards ne us vs⟩
    unfold X
    rw [union_comm]
    exact outside_except hn hi vs
  have dw : Disjoint (X ∪ U.erase i ∪ V'.erase j) (W.erase j) := by
    refine disjoint_union_left.mpr ⟨disjoint_union_left.mpr
      ⟨?_,separate_boards ne us ws⟩,?_⟩
    · unfold X
      rw [union_comm]
      exact outside_except hn hi ws
    exact disjoint_left.mpr fun _ hr hc => (mem_erase.mp hr).1
      (different_axes D j (mem_erase.mp hr).2 (mem_erase.mp hc).2)
  have eq : (fun ω => testFlag N q D z i ω * cellFlag N q D j ω) =
      fun ω => clear (X ∪ U ∪ V' ∪ W) ω / (idleMass q X*u*v*w) := by
    funext ω
    simp only [testFlag,testRetained,cellFlag,cellRetained,flag,retain,X,U,V',W,clear_union,
      idle_union q dx,u,v,w,div_eq_mul_inv,mul_inv]
    ring
  dsimp only
  rw [eq,clear_expect,erase_cover (mem_union_right (N i) hi) U,
    erase_cover (mem_union_left (U.erase i) (mem_union_left (N j) hj)) V',
    erase_cover (mem_union_left (V'.erase j)
      (mem_union_left (U.erase i) (mem_union_left (N j) hj))) W]
  have e : idleMass q (X ∪ U.erase i ∪ V'.erase j ∪ W.erase j) /
      (idleMass q X * u * v * w) =
        ratio q U (U.erase i) * ratio q V' (V'.erase j) * ratio q W (W.erase j) := by
    rw [idle_union q dw,idle_union q dv,idle_union q du,
      mul_assoc (idleMass q X),mul_assoc (idleMass q X),mul_assoc (idleMass q X),
      mul_assoc (idleMass q X),mul_div_mul_left _ _ (idle_pos h.lt_one X).ne']
    unfold ratio u v w
    rw [div_mul_div_comm,div_mul_div_comm]
  rw [e]
  have xu := h.erased_ratio (opposite_mem z (hn.mem _ _ hi)) (opposite_rate z h)
  have xv := h.erased_ratio (S:=V') (i:=j) (resource_iff.mpr ⟨hn.mem _ _ hj,rfl⟩)
    (h.rate _ (.inl (row j)))
  have xw := h.erased_ratio (S:=W) (i:=j) (resource_iff.mpr ⟨hn.mem _ _ hj,rfl⟩)
    (h.rate _ (.inr (col j)))
  have r := product_close xu xv (by norm_num) (by linarith only [xv.2,h.square])
  have t := product_close r xw (by norm_num) (by linarith only [xw.2,h.square])
  exact ⟨t.1,t.2.trans (by linarith only [sq_nonneg θ])⟩

end
end CliqueFreePacking.Sharp
