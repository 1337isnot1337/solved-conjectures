import GPModuleEnds
import GPModuleGlue
import GPModuleLift
import GPAlmost

/-!
# Upper scores outside a module

Represent B by a single vertex z. A missing score forces the end
cliques in every order on A, hence also in every order on the subtype
with z removed. The one-vertex argument then provides a maximum set
containing the sink z. Replace it by a maximum selection in B.
-/

namespace GPInterval.Rank.Pair.Top
open Finset

variable {V : Type*} {U : Arcs V} {A B : Finset V} {z : V}

/-- Removing the distinguished point from the subtype restores exactly
the orders on A. Only ranks on the path itself matter. -/
private theorem outer_order {H : Finset V} {Q : Finset ↥H}
    (mem : ∀ x : ↥H, x ∈ Q ↔ (x : V) ∈ A) (sub : A ⊆ H) (count : Q.card = A.card)
    {r : ↥H → ℕ} {s : V → ℕ} (eq : ∀ x : ↥H, s x = r x) :
    PathOrder (fun x y : ↥H => U x y) Q r ↔ PathOrder U A s := by
  constructor
  · intro ord
    constructor
    · intro x hx
      exact (eq ⟨x,sub hx⟩).trans_lt ((ord.lt _ ((mem _).mpr hx)).trans_eq count)
    · intro i hi
      obtain ⟨x,hx,rx⟩ := ord.onto i (hi.trans_eq count.symm)
      exact ⟨x,(mem x).mp hx,(eq x).trans rx⟩
    · intro x hx y hy h
      exact congrArg Subtype.val (ord.inj ⟨x,sub hx⟩ ((mem _).mpr hx) ⟨y,sub hy⟩ ((mem _).mpr hy)
        ((eq _).symm.trans (h.trans (eq ⟨y,sub hy⟩))))
    intro x hx y hy h
    exact ord.next ⟨x,sub hx⟩ ((mem _).mpr hx) ⟨y,sub hy⟩ ((mem _).mpr hy)
      ((congrArg (· + 1) (eq _)).symm.trans (h.trans (eq ⟨y,sub hy⟩)))
  intro ord
  constructor
  · intro x hx
    exact (eq x).symm.trans_lt ((ord.lt _ ((mem _).mp hx)).trans_eq count.symm)
  · intro i hi
    obtain ⟨x,hx,rx⟩ := ord.onto i (hi.trans_eq count)
    exact ⟨⟨x,sub hx⟩,(mem _).mpr hx,(eq ⟨x,sub hx⟩).symm.trans rx⟩
  · intro x hx y hy h
    exact Subtype.ext (ord.inj x ((mem x).mp hx) y ((mem y).mp hy)
      ((eq x).trans (h.trans (eq y).symm)))
  intro x hx y hy h
  exact ord.next x ((mem x).mp hx) y ((mem y).mp hy)
    ((congrArg (· + 1) (eq x)).trans (h.trans (eq y).symm))

variable [Fintype V] [DecidableEq V]

/-- End cliques avoiding the contact set produce an orientation of A
with exactly s−1 selections compatible with the projected sink. -/
private theorem outer_sink (sym : ∀ x y, U x y ↔ U y x) (loopless : ∀ x, ¬ U x x)
    (hz : z ∉ A) (touch : ∃ a ∈ A, U a z) (path : HasPath U A) (s : ℕ)
    (lo : 3 ≤ s) (hi : s ≤ A.card + 1)
    (ends : ∀ r, PathOrder U A r →
      Clique U (before A r (s-2)) ∧ ∀ x ∈ before A r (s-2), ¬ U z x) :
    ∃ D, Orients U D ∧ scoreOn D A ≤ s ∧ sinkScore U D A z + 1 = s := by
  let H := insert z A
  let W : Arcs ↥H := fun x y => U x y
  let w : ↥H := ⟨z,mem_insert_self ..⟩
  let Q : Finset ↥H := univ \ {w}
  have sub : A ⊆ H := subset_insert _ _
  have mem (x : ↥H) : x ∈ Q ↔ (x : V) ∈ A := by
    have xh := mem_insert.mp x.2
    have ne : (x : V) ∈ A → (x : V) ≠ z := fun h e => hz (e ▸ h)
    simp only [Q,mem_sdiff,mem_univ,true_and,mem_singleton,Subtype.ext_iff,w]
    exact ⟨fun h => xh.resolve_left h, ne⟩
  have n : Fintype.card ↥H = A.card + 1 := (Fintype.card_coe H).trans (card_insert_of_notMem hz)
  have count : Q.card = A.card := by
    have eq : Q.card + 1 = Fintype.card ↥H := by
      rw [show Q = _ from sdiff_singleton_eq_erase _ _,card_erase_add_one (mem_univ _),card_univ]
    omega
  have pt : HasPath W Q := by
    obtain ⟨s,ord⟩ := path
    exact ⟨fun x => s x,(outer_order mem sub count fun _ => rfl).mpr ord⟩
  have tw : ∃ v, W w v := by
    obtain ⟨a,ha,az⟩ := touch
    exact ⟨⟨a,sub ha⟩,(sym _ _).mp az⟩
  have es (r : ↥H → ℕ) (ord : PathOrder W Q r) :
      Clique W (before Q r (s-2)) ∧ ∀ x ∈ before Q r (s-2), ¬ W w x := by
    let f := fun x => if h : x ∈ H then r ⟨x,h⟩ else 0
    have fe (x : ↥H) : f x = r x := by simp [f,x.2]
    obtain ⟨cl,anti⟩ := ends f ((outer_order mem sub count fe).mp ord)
    have inc (x : ↥H) (hx : x ∈ before Q r (s-2)) : (x : V) ∈ before A f (s-2) :=
      mem_filter.mpr ⟨(mem x).mp (mem_filter.mp hx).1, (fe x).trans_lt (mem_filter.mp hx).2⟩
    exact ⟨fun x hx y hy ne => cl x (inc x hx) y (inc y hy) (mt Subtype.ext ne),
      fun x hx => anti x (inc x hx)⟩
  obtain ⟨E,S,o,sink,g,ws,card,scoreE⟩ := apex_selected_sink (U := W) (fun x y => sym x y)
    (fun x => loopless x) w pt tw s lo (hi.trans_eq n.symm) es
  obtain ⟨D,od,bound,eq⟩ := module_project sym loopless hz o sink g ws (card.trans scoreE.symm)
  exact ⟨D,od,bound.trans_eq scoreE,eq.trans scoreE⟩

/-- Every score from the module capacity plus two to the full capacity
occurs when the vertices outside the module admit a spanning path. -/
theorem module_high (cut : ModuleCut U A B) (hz : z ∈ B) (touch : ∃ a ∈ A, U a z)
    (path : HasPath U A) (t : ℕ) (lo : cap U B + 2 ≤ t) (hi : t ≤ cap U univ) :
    ∃ F, Orients U F ∧ score F = t := by
  by_contra missing
  have miss : Bip.Missing U t := fun D o eq => missing ⟨D,o,eq⟩
  have nt : ¬ HasPath U univ := by
    intro all
    have size := hi.trans (capacity_le_card U univ)
    rw [card_univ] at size
    exact missing ((traceable_spectrum U cut.sym cut.loopless all (by omega) t).mpr ⟨by omega,hi⟩)
  have za : z ∉ A := disjoint_right.mp cut.dis hz
  obtain ⟨E,e,eq⟩ := module_capacity cut.sym cut.loopless B
  have pos : 1 ≤ cap U B := by
    have b := scoreOn_bound E B {z} (singleton_subset_iff.mpr hz) (by simp [General])
    rwa [card_singleton,eq] at b
  let s := t - cap U B + 1
  have bound := hi.trans (module_bound cut)
  have ends := module_ends cut hz nt t lo hi miss
  rw [show t - cap U B - 1 = s - 2 by unfold s; omega] at ends
  obtain ⟨D,o,left,right⟩ := outer_sink cut.sym cut.loopless za touch path s
    (by unfold s; omega) (by unfold s; omega) ends
  obtain ⟨F,f,val⟩ := module_glue cut hz o e
  exact miss F f (by unfold s at *; omega)

end GPInterval.Rank.Pair.Top
