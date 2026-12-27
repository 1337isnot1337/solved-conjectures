import GPComponentForce
import GPDualJoin
import GPDualFloor
import GPDualClique

/-!
# Upper scores at a complete suffix of the separated block

When q contributes no extra place, impose the anchored exclusion
order on W together with q. Otherwise, if q sees the whole suffix,
include q from the start and impose the order on all of the exterior.
For a one-vertex suffix the orientation of score two suffices.
-/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U D E : Arcs V}
    {X W H B : Finset V} {p q : V} {t : ℕ} {r : V → ℕ}

/-- Keep the induced orientation on X and bound the number selected
on H by the anchored exclusion order. -/
private theorem force_anchored (m : MissingDegree U t)
    (o : Orients U E) (part : SourcePiece D E X) (hi : t ≤ score E)
    (sub : H ⊆ univ \ X) (hq : q ∈ H) (p3 : ContainsP3 U H) :
    t + 2 ≤ scoreOn D X + anchoredCap U q H + ((univ \ X) \ H).card := by
  obtain ⟨k, inj, exclude⟩ := leaf_order m.sym m.loopless hq p3
  have missing : Bip.Missing U t := fun F f e => m.miss ⟨F, f, e⟩
  obtain ⟨F, S, of', keep, g, high, fwd⟩ :=
    force_off m.sym missing o hi (fun u v hv e => ((part u v hv).mp e).1)
      (sdiff_disjoint.mono_left sub) k inj
  have preserved : SourcePiece D F X := fun u v hv => (keep u v hv).trans (part u v hv)
  have small := preserved.bound g
  have less : (S ∩ H).card < anchoredCap U q H := by
    refine exclude _ inter_subset_right _ of' ?_ ?_
    · exact fun _ h _ h' _ h'' => general_transitive of' g _ (inter_subset_left h)
        _ (inter_subset_left h') _ (inter_subset_left h'')
    exact fun _ h _ h' => fwd _ h _ (inter_subset_right h')
  have cover : S \ X ⊆ (S ∩ H) ∪ ((univ \ X) \ H) := by
    intro x hx
    obtain ⟨xs, out⟩ := mem_sdiff.mp hx
    by_cases xh : x ∈ H
    · exact mem_union_left _ (mem_inter.mpr ⟨xs, xh⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, out⟩, xh⟩)
  have := (card_le_card cover).trans (card_union_le _ _)
  have := card_inter_add_card_sdiff S X
  omega

private theorem force_exterior (m : MissingDegree U t)
    (o : Orients U E) (part : SourcePiece D E X) (hi : t ≤ score E)
    (p3 : ContainsP3 U (univ \ X)) (bound : scoreOn D X + cap U (univ \ X) ≤ t + 1) :
    False := by
  obtain ⟨z, hz, _⟩ := show ContainsP3 U (univ \ X) from p3
  have limit := force_anchored m o part hi (Subset.refl _) hz p3
  simp at limit
  obtain ⟨T, sub, ⟨F, of', tr, _⟩, size⟩ := anchored_max o z (univ \ X)
  have := trans_bound of' sub tr
  omega

omit [Fintype V] [DecidableEq V] in
private theorem extend_path (h : ContainsP3 U W) (sub : W ⊆ H) : ContainsP3 U H := by
  obtain ⟨a, ha, b, hb, c, hc, rest⟩ := h
  exact ⟨a, sub ha, b, sub hb, c, sub hc, rest⟩

/-- If adding q gives an extra place, the only remaining case is
that q sees the entire final clique. Join it to the prescribed
maximum selection, and force the order on the full exterior. -/
theorem dual_force (m : MissingDegree U t) (cut : Gap.Boundary U X p q)
    (eq : W = ((univ \ X).erase p).erase q)
    (p3 : ContainsP3 U W) (hi : cap U (univ \ X) < t)
    (ord : PathOrder U X r) (sub : B ⊆ X)
    (suffix : ∀ x ∈ X, x ∈ B ↔ X.card - B.card ≤ r x)
    (cl : Clique U B) (adj : ∃ b ∈ B, U b q)
    (size : t = cap U (insert q (W ∪ B)))
    (cases : anchoredCap U q (insert q W) ≤ cap U W ∨ ∀ b ∈ B, U b q) : False := by
  have qw : q ∉ W := by rw [eq]; exact notMem_erase _ _
  have qb : q ∉ B := fun h => cut.qx (sub h)
  have wx : W ⊆ univ \ X := by
    rw [eq]
    exact (erase_subset _ _).trans (erase_subset _ _)
  have dis : Disjoint W X := sdiff_disjoint.mono_left wx
  have sep (w) (hw : w ∈ W) (x) (hx : x ∈ X) (e : U w x) : False := by
    obtain ⟨wq, rest⟩ := mem_erase.mp (show w ∈ ((univ \ X).erase p).erase q from eq ▸ hw)
    exact (cut.adj _ hx _ ((m.sym _ _).mp e)).elim
      (disjoint_left.mp dis hw) (fun h => h.elim (mem_erase.mp rest).1 wq)
  have sb : ∀ w ∈ W, ∀ b ∈ B, ¬ U w b := fun w hw b hb => sep w hw b (sub hb)
  have db := dis.mono_right sub
  have value : t = anchoredCap U q (insert q W) + B.card :=
    size.trans (le_antisymm (dual_ceiling m.sym m.loopless db sb qb adj)
      (dual_floor m.sym m.loopless db sb qw qb cl))
  obtain ⟨L, ol⟩ := simple_orientation U m.sym m.loopless
  have up := anchored_step ol q q W
  rw [anchored_ordinary ol qw] at up
  have path := extend_path p3 wx
  by_cases big : 2 ≤ B.card
  case neg =>
    have total := cap_growth U L ol (univ \ X) univ (subset_univ _)
    rw [Finset.sdiff_sdiff_eq_self (subset_univ _)] at total
    have := m.high
    obtain ⟨D, o, count⟩ := dual_two m.sym m.loopless ord (by omega)
    obtain ⟨E, oe, part, high⟩ := component_seed m.sym o cut eq
    exact force_exterior m oe part (by omega) path (by omega)
  obtain ⟨D, o, count, g⟩ := dual_clique m.sym m.loopless ord sub suffix cl big
  have hq : q ∈ (univ \ X).erase p := by simp [cut.qx, cut.pq.symm]
  have union : insert q W = (univ \ X).erase p := by rw [eq, insert_erase hq]
  by_cases low : anchoredCap U q (insert q W) ≤ cap U W
  · obtain ⟨E, oe, part, high⟩ := component_seed m.sym o cut eq
    have inc : insert q W ⊆ univ \ X := by rw [union]; exact erase_subset _ _
    have small : ((univ \ X) \ insert q W).card ≤ 1 := by
      rw [union]
      apply card_le_one_iff.mpr
      intro a b ha hb
      simp only [mem_sdiff, mem_erase] at ha hb
      grind
    have := force_anchored m oe part (by omega) inc (mem_insert_self ..)
      (extend_path p3 (subset_insert _ _))
    omega
  have all := cases.resolve_left low
  obtain ⟨T, inc, ok, n⟩ := anchored_max o q (insert q W)
  have xt : Disjoint X T := by
    apply disjoint_left.mpr
    intro x hx xt
    rcases mem_insert.mp (inc xt) with rfl | xw
    · exact cut.qx hx
    exact disjoint_left.mp dis xw hx
  have only (x) (hx : x ∈ X) (v) (hv : v ∈ T) (e : U x v) : v = q :=
    (mem_insert.mp (inc hv)).resolve_right (fun vw => sep _ vw _ hx ((m.sym _ _).mp e))
  obtain ⟨F, of', part, good⟩ := dual_join m.sym o sub g xt cut.qx only all ok
  have high := score_bound _ _ good
  rw [card_union_of_disjoint (xt.mono_left sub)] at high
  have outside := cap_growth U D o W _ wx
  have ex : (univ \ X) \ W ⊆ {p,q} := by
    intro v hv
    obtain ⟨vx, vw⟩ := mem_sdiff.mp hv
    rw [eq] at vw
    by_contra miss
    simp only [mem_insert, mem_singleton, not_or] at miss
    exact vw (mem_erase.mpr ⟨miss.2, mem_erase.mpr ⟨miss.1, vx⟩⟩)
  have few := (card_le_card ex).trans_eq (card_pair cut.pq)
  exact force_exterior m of' part (by omega) path (by omega)

end GPInterval.Rank.Pair
