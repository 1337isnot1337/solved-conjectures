import Conjectures.KitaevRestoreOne
import Conjectures.KitaevTwoAttachments

/-!
# Restoring a pair of trees

Grow both trees through the remaining matching. A successful path or
an edge switch leaves one tree and two tours. In the remaining case
either both trees meet the current tour, or one tree can be omitted.
-/

namespace KitaevTours.Surplus
open Finset Exposure
open scoped Classical
noncomputable section

variable {V : Type*} [DecidableEq V] {G H : SimpleGraph V} {D : SemiTransitive G}
    {T : Tour V} {p : ℕ} {r s : V} {X Y A B C E P Q R K : Finset V}

namespace TwoTrees

private theorem shuffle (A B C E : Finset V) :
    (A ∪ C) ∪ (B ∪ E) = (A ∪ B) ∪ (C ∪ E) := by
  ext x
  simp only [mem_union]
  tauto

private theorem separate (ab : Disjoint (A ∪ C) (B ∪ E))
    (ac : Disjoint A C) (be : Disjoint B E) : Disjoint (A ∪ B) (C ∪ E) :=
  disjoint_union_left.mpr ⟨disjoint_union_right.mpr
    ⟨ac,ab.mono subset_union_left subset_union_right⟩,disjoint_union_right.mpr
    ⟨ab.symm.mono subset_union_left subset_union_right,be⟩⟩

private theorem partial_matching {K L : Finset V} {f g : V → V}
    (kp : K ⊆ P) (py : P ⊆ Y) (sep : Disjoint P L)
    (first : MatchingOn G (P \ K) f) (rest : MatchingOn G (Y \ (L ∪ P)) g) :
    ∃ m, MatchingOn G (Y \ (L ∪ K)) m := by
  have eq : Y \ (L ∪ K) = (P \ K) ∪ (Y \ (L ∪ P)) := by
    ext x
    have h₁ : x ∈ P → x ∉ L := fun hx => disjoint_left.mp sep hx
    have h₂ : x ∈ P → x ∈ Y := fun hx => py hx
    have h₃ : x ∈ K → x ∈ P := fun hx => kp hx
    simp only [mem_sdiff,mem_union]
    tauto
  rw [eq]
  exact MatchingOn.join (disjoint_left.mpr fun _ hp hy =>
    (mem_sdiff.mp hy).2 (mem_union_right _ (mem_sdiff.mp hp).1)) ⟨f,first⟩ ⟨g,rest⟩

theorem Ready.double (ready : Ready D P Q) (zone : Region G H X Y)
    (active : Active G H X Y T.nodes.toFinset R P Q)
    (ty : T.nodes.toFinset ⊆ Y) (good : Tour.Good D.costs T p) : Double D H X Y := by
  obtain ⟨r,A,B,C,E,ac,be,rfl,rfl,cover,tree⟩ := ready
  have ab := (active.tree.apart zone.independent active.marked).mono_left active.marked
  have sep := separate ab ac be
  have inside := active.inside
  have free := active.free
  obtain ⟨g,paired⟩ := active.paired
  rw [shuffle A B C E] at inside free paired
  obtain ⟨U,q,other,sub,f,first⟩ := cover.mono
    ((crossing_mono active.marked).trans zone.cross)
  have ty' : A ∪ B ⊆ Y := subset_union_left.trans inside
  refine ⟨T,U,p,q,r,C,E,good,other,free.mono_right (sub.trans subset_union_left),
    union_subset ty (sub.trans ty'),tree,subset_union_right.trans active.marked,
    subset_union_right.trans inside,disjoint_union_left.mpr
      ⟨free.mono_right subset_union_right,sep.mono_left sub⟩,?_⟩
  rw [union_right_comm]
  rw [union_comm (A ∪ B),← union_assoc] at paired
  exact partial_matching sub ty'
    (disjoint_union_right.mpr ⟨(free.mono_right subset_union_left).symm,sep⟩)
    first paired

variable [Fintype V]

private theorem omit_side (good : Tour.Good D.costs T p)
    (first : Grown G {r} A B) (last : Grown G {s} C E)
    (ce : Disjoint C E) (sep : Disjoint (A ∪ B) (C ∪ E))
    (admissible : Admissible D.costs A) (degree : 2 ≤ (neighbors G A).card)
    (free : Disjoint T.nodes.toFinset ((A ∪ B) ∪ (C ∪ E)))
    (labels : neighbors G A = B)
    (rest : D.EvenCover (univ \ (T.nodes.toFinset ∪ ((A ∪ B) ∪ (C ∪ E))))) :
    WithinBound G := by
  have ne : A.Nonempty := ⟨r,first.roots_subset (mem_singleton_self _)⟩
  have sc : s ∈ C := last.roots_subset (mem_singleton_self _)
  have sq : s ∈ C ∪ E := mem_union_left _ sc
  have sn := disjoint_right.mp (free.mono_right subset_union_right) sq
  obtain ⟨g,paths⟩ := last.routes D ce
  obtain ⟨f,matching⟩ := singleton_rest (g := g) (A := C) (P := C ∪ E)
    (F := D.costs) (fun x hx y hy => (paths x hx y hy).forget_chain) sc
  have large : 2 ≤ T.nodes.length := by
    rw [good.size]
    have := good.positive
    omega
  obtain ⟨U,len,mem,cost⟩ := insert_single D.costs T (Tour.price_pos _ _ large good.unique) s
  have eq : U.nodes.toFinset = insert s T.nodes.toFinset := by
    ext x
    rw [List.mem_toFinset,mem,mem_insert,List.mem_toFinset]
  have un : U.nodes.Nodup := by
    apply (Multiset.toFinset_card_eq_card_iff_nodup (m := (U.nodes : Multiset V))).mp
    change U.nodes.toFinset.card = U.nodes.length
    rw [eq,card_insert_of_notMem sn,List.toFinset_card_of_nodup good.unique,len]
  have paid : (neighbors G A).card + 1 ≤ A.card := by
    have := first.size
    rw [card_singleton] at this
    rw [labels]
    omega
  have := good.cheap
  have := good.size
  refine omit_partition (e := 1) admissible ne degree (by omega) paid
    un (by omega) (by omega) ?_ ?_
  · rw [eq,labels]
    exact disjoint_insert_left.mpr ⟨disjoint_right.mp sep sq,free.mono_right subset_union_left⟩
  have split : univ \ (U.nodes.toFinset ∪ (A ∪ neighbors G A)) =
      ((C ∪ E) \ {s}) ∪ (univ \ (T.nodes.toFinset ∪ ((A ∪ B) ∪ (C ∪ E)))) := by
    rw [eq,labels]
    ext x
    have h₁ : x ∈ C ∪ E → x ∉ A ∪ B := fun h => disjoint_right.mp sep h
    have h₂ : x ∈ C ∪ E → x ∉ T.nodes.toFinset :=
      fun h => disjoint_right.mp free (mem_union_right _ h)
    have h₃ : x = s → x ∈ C ∪ E := fun e => e.symm ▸ sq
    simp only [mem_sdiff,mem_insert,mem_union,mem_singleton,mem_univ] at h₁ h₂ h₃ ⊢
    grind
  rw [split]
  refine .join ?_ (.matching D matching) rest
  exact disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2
    (mem_union_right _ (mem_union_right _ (mem_sdiff.mp h).1))

private theorem labels_only (tree : Grown G {r} A B)
    (closed : ∀ x ∈ A ∪ C, ∀ y, G.Adj x y → y ∈ T.nodes.toFinset ∪ (B ∪ E))
    (cross : ∀ t ∈ E, ∀ x ∈ A, ¬G.Adj x t)
    (miss : ¬∃ i ∈ T.nodes, ∃ a ∈ A, G.Adj i a) :
    neighbors G A = B := by
  ext x
  constructor
  · intro hx
    obtain ⟨a,ha,e⟩ := mem_neighbors.mp hx
    rcases mem_union.mp (closed a (mem_union_left _ ha) x e) with ht|h
    · exact (miss ⟨x,List.mem_toFinset.mp ht,a,ha,e.symm⟩).elim
    exact (mem_union.mp h).resolve_right (fun he => cross _ he _ ha e)
  intro hb
  exact mem_neighbors.mpr (tree.label hb)

private theorem separated (D : SemiTransitive G) (zone : Region G H X Y)
    (degree : ∀ a ∈ X, 2 ≤ (neighbors G {a}).card)
    (first : Grown G {r} A B) (last : Grown G {s} C E)
    (ac : Disjoint A C) (be : Disjoint B E)
    (active : Active G H X Y T.nodes.toFinset R (A ∪ C) (B ∪ E))
    (closed : ∀ x ∈ A ∪ C, ∀ y, G.Adj x y → y ∈ T.nodes.toFinset ∪ (B ∪ E))
    (fail : ¬Admissible D.costs (A ∪ C))
    (good : Tour.Good D.costs T p) (ty : T.nodes.toFinset ⊆ Y)
    (earlier : D.EvenCover (univ \ Y))
    (none : ¬Ready D (A ∪ C) (B ∪ E)) :
    Covered H D.costs Y ∨ WithinBound G := by
  have ax := active.marked
  have ind (x) (hx : x ∈ A ∪ C) (y) (hy : y ∈ A ∪ C) : ¬G.Adj x y :=
    zone.independent x (ax hx) y (ax hy)
  have apart := (active.tree.apart zone.independent ax).mono_left ax
  have ab := apart.mono subset_union_left subset_union_left
  have ce := apart.mono subset_union_right subset_union_right
  have sep := separate apart ac be
  have bad : ¬Covered (crossing G (A ∪ C)) D.costs (A ∪ B) :=
    fun cover => none ⟨s,A,B,C,E,ac,be,rfl,rfl,cover,last⟩
  have bad' : ¬Covered (crossing G (A ∪ C)) D.costs (C ∪ E) :=
    fun cover => none ⟨r,C,E,A,B,ac.symm,be.symm,union_comm _ _,union_comm _ _,cover,first⟩
  have free := active.free
  have rest := active.even_rest zone ty earlier
  rw [shuffle A B C E] at free rest
  by_cases hit : ∃ i ∈ T.nodes, ∃ a ∈ A, G.Adj i a
  · by_cases hit' : ∃ i ∈ T.nodes, ∃ a ∈ C, G.Adj i a
    · left
      apply active.close zone ty
      rw [shuffle A B C E]
      exact (attached D first last ab ce sep ind fail bad bad' good free hit hit').mono
        (crossing_mono ax)
    have cross (t) (ht : t ∈ B) (x) (hx : x ∈ C) (e : G.Adj x t) :=
      none (switch D first last apart ind ac be fail ht hx e)
    have ad := (last.cross_outcomes D ce subset_union_right ind).resolve_left bad'
    have ne : C.Nonempty := ⟨s,last.roots_subset (mem_singleton_self _)⟩
    rw [union_comm A C,union_comm B E] at closed
    rw [union_comm (A ∪ B) (C ∪ E)] at free rest
    exact .inr (omit_side good last first ab sep.symm ad
      (degree_bound degree (subset_union_right.trans ax) ne) free
      (labels_only last closed cross hit') rest)
  have cross (t) (ht : t ∈ E) (x) (hx : x ∈ A) (e : G.Adj x t) : False := by
    rw [union_comm A C,union_comm B E] at apart none
    rw [union_comm A C] at ind fail
    exact none (switch D last first apart ind ac.symm be.symm fail ht hx e)
  have ad := (first.cross_outcomes D ab subset_union_left ind).resolve_left bad
  have ne : A.Nonempty := ⟨r,first.roots_subset (mem_singleton_self _)⟩
  exact .inr (omit_side good first last ce sep ad
    (degree_bound degree (subset_union_left.trans ax) ne) free
    (labels_only first closed cross hit) rest)

end TwoTrees

variable [Fintype V]

/-- Recover a good tour and a matching on the whole region, or prove
the desired word bound directly by omission. -/
theorem Active.restore_two (zone : Region G H X Y)
    (degree : ∀ a ∈ X, 2 ≤ (neighbors G {a}).card)
    (twins : ∀ a ∈ X, ∀ b ∈ X, a ≠ b → neighbors G {a} ≠ neighbors G {b})
    (earlier : D.EvenCover (univ \ Y))
    (initial : Active G H X Y T.nodes.toFinset R A B) (two : R.card = 2)
    (fail : ¬Admissible D.costs A) (good : Tour.Good D.costs T p)
    (ty : T.nodes.toFinset ⊆ Y) :
    Covered H D.costs Y ∨ WithinBound G := by
  obtain ⟨P,Q,ap,_,active,closed⟩ := initial.regrow zone
  have bad : ¬Admissible D.costs P := by
    rintro ⟨g,h⟩
    exact fail ⟨g,fun x hx y hy => h x (ap hx) y (ap hy)⟩
  by_cases ready : TwoTrees.Ready D P Q
  · exact (ready.double zone active ty good).restore zone degree twins earlier
  obtain ⟨r,s,ne,rfl⟩ := card_eq_two.mp two
  obtain ⟨J,K,C,E,first,last,ac,be,rfl,rfl⟩ := active.tree.split ne
  exact TwoTrees.separated D zone degree first last ac be active closed bad good ty earlier ready

end
end KitaevTours.Surplus
