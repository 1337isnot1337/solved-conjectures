import GPCutSink

/-!
# The score after the endpoint change

Two selected points on each side would give a rooted pair that
extends to a third selected point. The only remaining distribution
of four would put three on A away from z, including the new sink L.
Then an old shortest path through the other three still works, or a
surviving shortest path into L contains two of them.
-/

namespace GPInterval.Rank.Joint.Sink
open Finset Two

variable {V : Type*} {U D E : Arcs V} {A B S T : Finset V}
  {z a b c L R : V} {r : V → ℕ}

private theorem ordered (d : Sink U D E A B z r L R) (sub : T ⊆ A) (big : 1 < T.card) :
    ∃ a ∈ T, ∃ c ∈ T, r a < r c := by
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp big
  have diff : r x ≠ r y := fun eq => ne (d.ord.inj _ (sub hx) _ (sub hy) eq)
  rcases lt_or_gt_of_ne diff with h | h
  · exact ⟨x,hx,y,hy,h⟩
  exact ⟨y,hy,x,hx,h⟩

private theorem line (d : Sink U D E A B z r L R) (g : General E S)
    (sub : T ⊆ S) (inside : T ⊆ A) (out : L ∉ T) : T.card ≤ 2 :=
  line_bound (r := r) g sub
    (fun _ hx _ hy => d.ord.inj _ (inside hx) _ (inside hy))
    (fun _ hx _ hy => d.up (inside hx) (ne_of_mem_of_not_mem hx out) (inside hy))

theorem right_bound [DecidableEq V] (d : Sink U D E A B z r L R) (g : General E S)
    (big : 1 < (S \ B).card) : (S ∩ B).card ≤ 1 := by
  by_contra! pair
  obtain ⟨a,ha,c,hc,lt⟩ := d.ordered (fun _ h => (d.j.off_right h).1) big
  obtain ⟨ha,na,sa⟩ := d.j.off_right ha
  obtain ⟨hc,nc,sc⟩ := d.j.off_right hc
  obtain ⟨b,hb,u,hu,ne⟩ := one_lt_card.mp pair
  obtain ⟨sb,hb⟩ := mem_inter.mp hb
  obtain ⟨su,hu⟩ := mem_inter.mp hu
  have cl : c ≠ L := by intro eq; rw [eq,d.first] at lt; omega
  have cz := d.to_cut hc cl
  have end_case {x y : V} (hx : x ∈ B) (sx : x ∈ S) (hy : y ∈ B) (sy : y ∈ S)
      (xy : x ≠ y) (h : Between E x y z) : False := by
    by_cases al : a = L
    · exact d.j.block_end d.mv.o g ha na sa hx sx hy sy xy (d.from_cut ha (.inl al)) h
    have after := d.past g ha na al sa hc nc cl sc lt hb sb
    exact d.j.block_end d.mv.o g hc nc sc hx sx hy sy xy (d.from_cut hc (.inr after.le)) h
  rcases d.right.pair _ hb _ hu ne with h | h | h | h
  · exact d.j.block_start d.mv.o g hc nc sc hb sb hu su ne cz h
  · exact d.j.block_start d.mv.o g hc nc sc hu su hb sb ne.symm cz h
  · exact end_case hb sb hu su ne h
  exact end_case hu su hb sb ne.symm h

variable [Fintype V]

/-- An old witness on the three nonsink vertices survives unless the
new sink itself lies on a forbidden triple. -/
theorem exclude [DecidableEq V] (d : Sink U D E A B z r L R)
    (small : score D ≤ 2) (g : General E S) (sl : L ∈ S)
    (ha : a ∈ (S \ B).erase L) (hc : c ∈ (S \ B).erase L) (lt : r a < r c)
    (hb : b ∈ S ∩ B) (nb : b ≠ z) : False := by
  obtain ⟨al,ha⟩ := mem_erase.mp ha
  obtain ⟨cl,hc⟩ := mem_erase.mp hc
  obtain ⟨ha,na,sa⟩ := d.j.off_right ha
  obtain ⟨hc,nc,sc⟩ := d.j.off_right hc
  obtain ⟨sb,hb⟩ := mem_inter.mp hb
  have ba := ne_of_mem_of_not_mem hb (d.j.out ha na)
  have bc := ne_of_mem_of_not_mem hb (d.j.out hc nc)
  have bl := ne_of_mem_of_not_mem hb (d.j.out d.hl d.left_ne)
  have ac := ne_of_apply_ne r lt.ne
  have after := d.past g ha na al sa hc nc cl sc lt hb sb
  have via := d.j.flip.prepend d.o hb d.hl (d.strong _ _) (d.late hc after).1
  have from_b {u} (ul : u ≠ L) (path : Between D b L u) : False :=
    g _ sb _ sc _ sl bc cl bl (d.protect bl cl ul via path)
  have into_b {u} (hu : u ∈ A) (ul : u ≠ L) (path : Between D u L b) : False :=
    d.avoid_z hu ul (d.j.flip.to_z d.o hb d.hl path)
  rcases score_triples D univ small b (mem_univ _) a (mem_univ _) c (mem_univ _)
      ba bc ac with h | h | h | h | h | h
  · exact g _ sb _ sa _ sc ba ac bc ((d.mv.transfer bl al cl h).resolve_right (from_b cl))
  · exact g _ sb _ sc _ sa bc ac.symm ba ((d.mv.transfer bl cl al h).resolve_right (from_b al))
  · exact d.j.flip.no_middle d.o hb nb ha hc h
  · exact g _ sa _ sc _ sb ac bc.symm ba.symm
      ((d.mv.transfer al cl bl h).resolve_right (into_b ha al))
  · exact d.j.flip.no_middle d.o hb nb hc ha h
  exact g _ sc _ sa _ sb ac.symm ba.symm bc.symm
    ((d.mv.transfer cl al bl h).resolve_right (into_b hc cl))

theorem upper (d : Sink U D E A B z r L R) (small : score D ≤ 2) : score E ≤ 3 := by
  classical
  obtain ⟨S,g,size⟩ := score_max E
  by_contra! large
  have total := card_inter_add_card_sdiff S B
  have few := d.right.two (S ∩ B) inter_subset_right (sub_general g inter_subset_left)
  have one := d.right_bound g (by omega)
  have left : S \ B ⊆ A := fun _ h => (d.j.off_right h).1
  have hl : L ∈ S \ B := by
    by_contra no
    have := d.line g sdiff_subset left no
    omega
  have cut := card_erase_of_mem hl
  have sub : (S \ B).erase L ⊆ S \ B := erase_subset _ _
  have := d.line g (sub.trans sdiff_subset) (sub.trans left) (notMem_erase _ _)
  obtain ⟨a,ha,c,hc,lt⟩ := d.ordered (sub.trans left) (by omega)
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (S ∩ B).card by omega)
  apply d.exclude small g (d.j.off_right hl).2.2 ha hc lt hb
  intro eq
  have all : S ⊆ A := by
    intro x hx
    by_cases h : x ∈ B
    · rw [card_le_one.mp one x (mem_inter.mpr ⟨hx,h⟩) b hb,eq]
      exact d.j.za
    exact left (mem_sdiff.mpr ⟨hx,h⟩)
  have := d.line g (erase_subset L S) ((erase_subset L S).trans all) (notMem_erase _ _)
  have := card_erase_of_mem (d.j.off_right hl).2.2
  omega

end GPInterval.Rank.Joint.Sink
