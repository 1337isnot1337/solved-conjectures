import GPComponentTripleCount
import GPComponentSource
import GPComponentTournament

/-!
# Scores from three clique components behind the same pair

Put the prescribed tournament on X and transitive orientations on
the two other cliques. Direct each boundary outwards. The two selected
attachments incur losses in distinct components, so they cannot increase
the sum of the three internal scores.
-/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} {U D E G R : Arcs V} {X C F P Q H : Finset V} {p q : V}

private theorem choose_piece {s : ℕ} (dis : P ≠ Q)
    (mp : Mixed U p P) (mq : Mixed U q Q)
    (normal : ∃ D, Orients U D ∧ scoreOn D H = s)
    (cost : ∀ z, Mixed U z H → ∃ D, Orients U D ∧ scoreOn D H = s ∧ Loss U D z H) :
    ∃ D, Orients U D ∧ scoreOn D H = s ∧
      (P = H → Loss U D p H) ∧ (Q = H → Loss U D q H) := by
  by_cases a : P = H
  · obtain ⟨L, o, v, pay⟩ := cost p (a ▸ mp)
    exact ⟨L, o, v, fun _ => pay, fun b => (dis (a.trans b.symm)).elim⟩
  by_cases b : Q = H
  · obtain ⟨L, o, v, pay⟩ := cost q (b ▸ mq)
    exact ⟨L, o, v, fun e => (a e).elim, fun _ => pay⟩
  obtain ⟨L,o,v⟩ := normal
  exact ⟨L,o,v,fun e => (a e).elim,fun e => (b e).elim⟩

variable [Fintype V]

private theorem choose_full (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (dis : P ≠ Q) (mp : Mixed U p P) (mq : Mixed U q Q) (cl : Clique U H) :
    ∃ D, Orients U D ∧ scoreOn D H = H.card ∧
      (P = H → Loss U D p H) ∧ (Q = H → Loss U D q H) := by
  apply choose_piece dis mp mq
  · obtain ⟨D,o,_,step⟩ := key_order sym loopless (fun _ => 0)
    refine ⟨D,o,transitive_score ?_⟩
    intro x hx y _ z hz xy yz
    obtain ⟨ne,arc⟩ := step _ _ _ xy yz
    exact arc (cl _ hx _ hz ne)
  intro z mix
  obtain ⟨D,o,tr,loss⟩ := loss_transitive sym loopless cl mix
  exact ⟨D,o,transitive_score tr,loss⟩

variable [DecidableEq V]

private theorem put_three (sym : ∀ u v, U u v ↔ U v u) (split : ComponentSplit U X C F p q)
    (o : Orients U D) (e : Orients U E) (g : Orients U G) :
    ∃ R, Orients U R ∧ SourcePiece D R X ∧ SourcePiece E R C ∧ SourcePiece G R F := by
  obtain ⟨A,oa,x,_⟩ := add_source sym o o X
  obtain ⟨B,ob,c,same⟩ := add_source sym e oa C
  have xc : Disjoint X C := split.outside.mono_right subset_union_left
  have xf : Disjoint X F := split.outside.mono_right subset_union_right
  have x' := x.preserve ob xc
    (fun v hv w hw => split.separate v hv w (mem_union_left F hw)) sym same
  obtain ⟨R,orr,f,same'⟩ := add_source sym g ob F
  exact ⟨R,orr,x'.preserve orr xf
    (fun v hv w hw => split.separate v hv w (mem_union_right C hw)) sym same',
    c.preserve orr split.dis split.sep sym same',f⟩

private theorem three_lower (split : ComponentSplit U X C F p q)
    (x : SourcePiece D R X) (c : SourcePiece E R C) (f : SourcePiece G R F) :
    scoreOn E C + scoreOn G F + scoreOn D X ≤ score R := by
  obtain ⟨S,sx,gs,ex⟩ := x.realize
  obtain ⟨T,tc,gt,ec⟩ := c.realize
  obtain ⟨Z,zf,gz,ef⟩ := f.realize
  have both := c.union tc gt gz (fun v hv => f.separate split.dis.symm v (zf hv))
  have all : General R (S ∪ (T ∪ Z)) := by
    apply x.union sx gs both
    intro v hv
    rcases mem_union.mp hv with h | h
    · exact c.separate (split.outside.mono_right subset_union_left).symm v (tc h)
    exact f.separate (split.outside.mono_right subset_union_right).symm v (zf h)
  have dis₁ := split.dis.mono tc zf
  have dis₂ := split.outside.mono sx (union_subset_union tc zf)
  have h := score_bound R _ all
  rw [card_union_of_disjoint dis₂, card_union_of_disjoint dis₁, ex, ec, ef, Nat.add_comm] at h
  exact h

/-- Three separated cliques realize the full sizes of C and F plus
any prescribed score of X between three and its order. -/
theorem component_triple (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (split : ComponentSplit U X C F p q) (s : ℕ) (lo : 3 ≤ s) (hi : s ≤ X.card) :
    ∃ D, Orients U D ∧ score D = C.card + F.card + s := by
  obtain ⟨P,hp,Q,hq,dis,mp,mq⟩ := split.assign
  obtain ⟨D,od,dx,xp,xq⟩ := choose_piece dis mp mq
    (clique_score sym loopless split.clX s (by omega) hi)
    (fun _ mix => loss_tournament sym loopless split.clX mix s lo hi)
  obtain ⟨E,oe,ec,cp,cq⟩ := choose_full sym loopless dis mp mq split.clC
  obtain ⟨G,og,gf,fp,fq⟩ := choose_full sym loopless dis mp mq split.clF
  obtain ⟨R,o,x,c,f⟩ := put_three sym split od oe og
  refine ⟨R,o,?_⟩
  rw [← ec, ← gf, ← dx]
  refine le_antisymm ?_ (three_lower split x c f)
  obtain ⟨S,gs,sz⟩ := score_max R
  rw [← sz]
  have pc : p ∉ C := fun h => ((split.exterior p).mp (mem_union_left F h)).2.1 rfl
  have qc : q ∉ C := fun h => ((split.exterior q).mp (mem_union_left F h)).1 rfl
  have pf : p ∉ F := fun h => ((split.exterior p).mp (mem_union_right C h)).2.1 rfl
  have qf : q ∉ F := fun h => ((split.exterior q).mp (mem_union_right C h)).1 rfl
  exact split.count S hp hq dis _ _ _ (x.bound gs) (c.bound gs) (f.bound gs)
    (fun e => x.loss o split.cut.px (xp e) gs) (fun e => x.loss o split.cut.qx (xq e) gs)
    (fun e => c.loss o pc (cp e) gs) (fun e => c.loss o qc (cq e) gs)
    (fun e => f.loss o pf (fp e) gs) (fun e => f.loss o qf (fq e) gs)

end GPInterval.Rank.Pair
