import GPHamChoose
import GPPivotLabel
import GPPivotRestore
import GPPivotOrder
import GPPivotSplit
import GPPivotOmitBase

/-!
# Restoring a fully selected neighbourhood

After the last pivot, the remaining selected arcs respect the direct
labels. Restoring the pivots as sinks handles the larger selection.
For the smaller selection the head of a crossing arc is isolated from
the remaining selected vertices, so it can be added as a source.
-/

namespace GPInterval.Rank.Pair.Top
open Finset

variable {V : Type*} [DecidableEq V] {U D : Arcs V} {J B S N T : Finset V}
  {e i v : V} {r k p L : V → ℕ} {t : ℕ}

/-- Adjoining a vertex with no edges to the remaining set places no
further conditions on transitivity or on the labels. -/
private theorem isolated_source (sym : ∀ x y, U x y ↔ U y x) (o : Orients U D)
    (tr : TransitiveOn D T) (mono : ∀ x ∈ T, ∀ y ∈ T, D x y → L y ≤ L x)
    (out : v ∉ T) (iso : ∀ x ∈ T, ¬ U v x) :
    ∃ E, Orients U E ∧ TransitiveOn E (insert v T) ∧ (∀ x, ¬ E x v) ∧
      ∀ x ∈ insert v T, ∀ y ∈ insert v T, E x y → L y ≤ L x := by
  obtain ⟨E,oe,same,src,_⟩ := Track.make_source U D sym o v {v} (by simp [General])
    (mem_singleton_self _)
  have ne {x} (hx : x ∈ T) : x ≠ v := fun eq => out (eq ▸ hx)
  have inside {x y} (hx : x ∈ insert v T) (hy : y ∈ insert v T) (xy : E x y) :
      x ∈ T ∧ y ∈ T ∧ D x y := by
    have yt := (mem_insert.mp hy).resolve_left (fun h => src _ (h ▸ xy))
    have xt := (mem_insert.mp hx).resolve_left
      (fun h => iso _ yt (h ▸ (oe _ _).1 xy))
    exact ⟨xt,yt,(same _ _ (ne xt) (ne yt)).mpr xy⟩
  refine ⟨E,oe,?_,src,?_⟩
  · intro x hx y hy z hz xy yz
    obtain ⟨xt,yt,arc⟩ := inside hx hy xy
    obtain ⟨_,zt,next⟩ := inside hy hz yz
    exact (same _ _ (ne xt) (ne zt)).mp (tr _ xt _ yt _ zt arc next)
  intro x hx y hy xy
  obtain ⟨xt,yt,arc⟩ := inside hx hy xy
  exact mono _ xt _ yt arc

private theorem remaining_eq_sdiff (N T : Finset V) (p : V → ℕ) :
    remaining N p (N.sup p + 1) T = T \ N := by
  ext x
  rw [mem_remaining, mem_sdiff]
  exact and_congr_right fun _ => not_congr
    ⟨And.left, fun hx => ⟨hx,Nat.lt_succ_of_le (le_sup (f := p) hx)⟩⟩

variable [Fintype V]

/-- Adjacent vertices still present after all pivots agree on all of N.
Within this class a rise in labels would reverse the selected arc. -/
private theorem remaining_transitive (ctx : Exterior U t J B) (po : PivotOrder U N p L k)
    (pick : Chosen U t J B e r k D S) (all : N ⊆ S ∩ J) :
    let R := remaining N p (N.sup p + 1) (S ∩ J)
    TransitiveOn D R ∧ ∀ x ∈ R, ∀ y ∈ R, D x y → L y ≤ L x := by
  dsimp only
  rw [remaining_eq_sdiff]
  have sub : (S ∩ J) \ N ⊆ S := sdiff_subset.trans inter_subset_left
  have tr := general_transitive pick.o pick.gen
  refine ⟨fun x hx y hy z hz => tr x (sub hx) y (sub hy) z (sub hz), ?_⟩
  intro x hx y hy xy
  obtain ⟨xt,xn⟩ := mem_sdiff.mp hx
  obtain ⟨yt,yn⟩ := mem_sdiff.mp hy
  have agree (z : V) (hz : z ∈ N) : U z y ↔ U z x :=
    (pick.separate ctx po (m := p z + 1) (fun _ h => all h.1) xt yt
      (fun h => xn h.1) (fun h => yn h.1) ((pick.o _ _).1 xy) z
      ⟨hz,Nat.lt_succ_self _⟩).symm
  exact le_of_not_gt fun gt => (po.tie _ _ yn xn agree gt).not_ge (pick.forward ctx xt yt xy)

/-- At the smaller size the first neighbour of any selected nonpivot
would be a selected pivot, giving a forbidden two-edge geodesic. -/
private theorem no_contact (he : e ∈ B) (es : e ∈ S)
    (nbor : ∀ x, x ∈ N ↔ x ∈ J ∧ U e x) (po : PivotOrder U N p L k)
    (pick : Chosen U t J B e r k D S) (all : N ⊆ S ∩ J)
    (x : V) (hx : x ∈ (S ∩ J) \ N) (z : V) (hz : z ∈ N) : ¬ U z x := by
  intro zx
  obtain ⟨xt,xn⟩ := mem_sdiff.mp hx
  obtain ⟨u,hu,ux,no⟩ := first_neighbour p (U := U) (N := N) (x := x) ⟨z,hz,zx⟩
  obtain ⟨uj,eu⟩ := (nbor _).mp hu
  exact pick.no_cross he es (all hu) xt eu
    (fun ex => xn ((nbor _).mpr ⟨inter_subset_right xt,ex⟩))
    (pick.early _ uj _ xt (po.pivot_lt hu xn no) ux)

/-- A locked crossing lands outside the selection. If its head saw
a remaining vertex, the resulting three-edge walk would be shortest. -/
private theorem isolated_head (ctx : Exterior U t J B) (he : e ∈ B) (es : e ∈ S)
    (nbor : ∀ x, x ∈ N ↔ x ∈ J ∧ U e x) (po : PivotOrder U N p L k)
    (pick : Chosen U t J B e r k D S) (all : N ⊆ S ∩ J)
    (hi : i ∈ N) (hv : v ∈ J \ N) (arc : D i v) :
    v ∉ S ∩ J ∧ ∀ y ∈ (S ∩ J) \ N, ¬ U v y := by
  obtain ⟨vj,vn⟩ := mem_sdiff.mp hv
  have avoid := no_contact he es nbor po pick all
  have iv := (pick.o i v).1 arc
  refine ⟨fun vt => avoid v (mem_sdiff.mpr ⟨vt,vn⟩) i hi iv, ?_⟩
  intro y hy vy
  obtain ⟨yt,yn⟩ := mem_sdiff.mp hy
  have lt := po.seen_lt vn yn (m := p i + 1) ⟨i,⟨hi,Nat.lt_succ_self _⟩,iv⟩
    (fun ⟨x,hx,xy⟩ => avoid y hy x hx.1 xy)
  obtain ⟨ij,ei⟩ := (nbor _).mp hi
  exact pick.no_three ctx he es (all hi) yt (fun h => yn (h ▸ hi))
    (fun ey => yn ((nbor _).mpr ⟨inter_subset_right yt,ey⟩))
    (fun n nj en => avoid y hy n ((nbor n).mpr ⟨nj,en⟩)) (i := 1) (j := 2)
    rfl ⟨i,pick.into e he i ij ei,rfl⟩ ⟨v,arc,y,pick.early v vj y yt lt vy,rfl⟩

/-- With all pivots selected, restoring them as successive sinks rules
out the larger intersection size, even without a prescribed crossing. -/
theorem all_pivots_low (ctx : Exterior U t J B) (ord : PathOrder U B r)
    (he : e ∈ B) (first : r e = 0) (nbor : ∀ x, x ∈ N ↔ x ∈ J ∧ U e x)
    (lab : Direct U B r L) (po : PivotOrder U N p L k)
    (pick : Chosen U t J B e r k D S) (all : N ⊆ S ∩ J) :
    (S ∩ J).card + 2 = t ∧ e ∈ S := by
  refine (pick.count ctx).resolve_left ?_
  intro large
  have sel : ∀ x, Past N p (N.sup p + 1) x → x ∈ S ∩ J := fun _ h => all h.1
  obtain ⟨tr,mono⟩ := remaining_transitive ctx po pick all
  obtain ⟨E,oe,te,down⟩ := restore_plain ctx.sym po.inj sel (pick.split ctx po sel)
    pick.o tr mono (by
      intro z hz y _ _
      rw [direct_one lab he first ((nbor z).mp hz.1).2]
      exact lab.pos y)
  exact entry_direct ctx ord he first inter_subset_right large.ge oe te lab down

/-- At the smaller size adjoin the isolated head of the crossing as a
source. A restored pivot sees only other pivots and possibly this source,
so all newly oriented arcs still respect the direct labels. -/
theorem all_pivots (ctx : Exterior U t J B) (ord : PathOrder U B r)
    (he : e ∈ B) (first : r e = 0) (nbor : ∀ x, x ∈ N ↔ x ∈ J ∧ U e x)
    (lab : Direct U B r L) (po : PivotOrder U N p L k)
    (pick : Chosen U t J B e r k D S) (all : N ⊆ S ∩ J)
    (cross : ∃ i ∈ N, ∃ v ∈ J \ N, D i v) : False := by
  obtain ⟨small,es⟩ := all_pivots_low ctx ord he first nbor lab po pick all
  obtain ⟨i,hi,v,hv,arc⟩ := cross
  obtain ⟨out,iso⟩ := isolated_head ctx he es nbor po pick all hi hv arc
  have sel : ∀ x, Past N p (N.sup p + 1) x → x ∈ S ∩ J := fun _ h => all h.1
  have rest := remaining_transitive ctx po pick all
  obtain ⟨E,oe,te,src,mono⟩ := isolated_source ctx.sym pick.o rest.1 rest.2
    (v := v) (by rw [remaining_eq_sdiff]; exact fun h => out (sdiff_subset h)) (by rwa [remaining_eq_sdiff])
  have one (x : V) (hx : x ∈ N) := direct_one lab he first ((nbor x).mp hx).2
  have eq (z : V) (hz : Past N p (N.sup p + 1) z) (y : V) (hy : y ∈ S ∩ J)
      (zy : U z y) : L z = L y := by
    have yn : y ∈ N := by
      by_contra no
      exact no_contact he es nbor po pick all y (mem_sdiff.mpr ⟨hy,no⟩) z hz.1 zy
    exact (one z hz.1).trans (one y yn).symm
  obtain ⟨F,of',tf,down⟩ := restore_source ctx.sym po.inj sel (pick.split ctx po sel)
    out oe te src mono eq (fun z hz _ => (one z hz.1).le.trans (lab.pos v))
  exact entry_direct ctx ord he first (insert_subset (mem_sdiff.mp hv).1 inter_subset_right)
    (by rw [card_insert_of_notMem out]; omega) of' tf lab down

end GPInterval.Rank.Pair.Top
