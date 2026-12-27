import GPHamSuffix
import GPHamCross
import GPPivotAll
import GPPivotOmit

/-!
# Interval spectra for graphs with a Hamilton path

Prescribe a first pivot and retain its outgoing arcs. Separation
at that pivot rules out an induced three-vertex path inside the
neighbourhood. The same order rules out a crossing to its complement.
A shortest suffix reaching the target capacity needs such a crossing.
-/

namespace GPInterval.Rank.Pair.Top
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U D : Arcs V}
    {J B N : Finset V} {t : ℕ} {e i : V} {r : V → ℕ}

/-- The first pivot can neither begin an induced three-vertex path
inside the neighbourhood nor send an arc out of it within J. -/
theorem first_pivot (ctx : Exterior U t J B) (ord : PathOrder U B r)
    (he : e ∈ B) (first : r e = 0) (d : Initial U t J B e r D)
    (nbor : ∀ x, x ∈ N ↔ x ∈ J ∧ U e x) (hi : i ∈ N) :
    (∀ x ∈ N, ∀ y ∈ N, U i x → U x y → i ≠ y → U i y) ∧
      (∀ v ∈ J, v ∉ N → ¬ D i v) := by
  obtain ⟨L,lab⟩ := direct_exists U B r
  obtain ⟨p,inj,zero⟩ := index_first i
  obtain ⟨k,po⟩ := pivot_order U N p L inj.injOn
  obtain ⟨E,S,pick,keep⟩ := choose_first (i := i) (k := k) ctx ord he first d
    (fun _ _ ne => po.first hi zero ne)
  have all : N ⊆ S ∩ J := fun w hw => Classical.byContradiction fun out =>
    pivot_omit ctx ord he first pick nbor lab po ⟨w,hw,out⟩
  constructor
  · intro x hx y hy ix xy iy
    have later (z : V) (ne : i ≠ z) : ¬ Past N p 1 z := by
      intro past
      exact ne (inj (show p i = p z by have := past.2; omega))
    have nx := later x (fun h => ctx.loopless i (h.symm ▸ ix))
    have agree := pick.separate (m := 1) ctx po (fun _ h => all h.1) (all hx) (all hy)
      nx (later y iy) xy
    exact (agree i ⟨hi, by omega⟩).mp ix
  · intro v vj vn iv
    exact all_pivots ctx ord he first nbor lab po pick all
      ⟨i,hi,v,mem_sdiff.mpr ⟨vj,vn⟩,keep v iv⟩

/-- If the first vertex of the exterior raises the capacity, its
neighbours in the interior form a union of complete components. -/
theorem pivot_components (ctx : Exterior U t J B) (ord : PathOrder U B r)
    (he : e ∈ B) (first : r e = 0) (tight : cap U (insert e J) = t)
    (nbor : ∀ x, x ∈ N ↔ x ∈ J ∧ U e x) :
    ¬ ContainsP3 U N ∧ ∀ v ∈ J, v ∉ N → ¬ ∃ i ∈ N, U v i := by
  obtain ⟨D,d⟩ := initial ctx ord he first tight
  have cl : ¬ ContainsP3 U N := by
    rintro ⟨a,ha,b,hb,c,hc,ab,bc,ac,miss⟩
    exact miss ((first_pivot ctx ord he first d nbor ha).1 b hb c hc ab bc ac)
  refine ⟨cl, ?_⟩
  intro v vj vn contact
  have nj : N ⊆ J := fun x hx => ((nbor x).mp hx).1
  exact crossing_contradiction ctx ord he first tight nj cl vj vn contact
    (fun _ ini _ ni => (first_pivot ctx ord he first ini nbor ni).2)

end GPInterval.Rank.Pair.Top

namespace GPInterval.Rank
open Finset
variable {V : Type*} [Fintype V]

/-- A finite simple graph with a Hamilton path and at least two
vertices realizes exactly the scores from two to its capacity. -/
theorem traceable_spectrum (U : Arcs V) (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) (path : HasPath U univ)
    (size : 2 ≤ Fintype.card V) (t : ℕ) :
    (∃ D, Orients U D ∧ score D = t) ↔ 2 ≤ t ∧ t ≤ cap U univ := by
  classical
  constructor
  · rintro ⟨D, o, rfl⟩
    exact (Track.traceable_no_consecutive U sym loopless path size).1 D o
  rintro ⟨lo,hi⟩
  by_contra missing
  have miss : Bip.Missing U t := fun D o eq => missing ⟨D,o,eq⟩
  obtain ⟨J,B,e,r,ctx,ord,he,first,tight,ne,out⟩ :=
    Pair.Top.ham_suffix sym loopless path lo hi miss
  obtain ⟨cl,closed⟩ := Pair.Top.pivot_components (N := J.filter (U e))
    ctx ord he first tight (fun _ => mem_filter)
  obtain ⟨v,hv,vn,contact⟩ := out _ (filter_subset _ _) ne cl
  exact closed v hv vn contact

/-- The interval conjecture holds for every graph with a Hamilton path,
including the cases of zero and one vertex. -/
theorem traceable_interval (U : Arcs V) (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) (path : HasPath U univ) : Interval U := by
  intro D E od oe t lo hi
  by_cases size : 2 ≤ Fintype.card V
  · have spec := traceable_spectrum U sym loopless path size
    exact (spec t).mpr ⟨((spec _).mp ⟨D, od, rfl⟩).1.trans lo,
      hi.trans ((spec _).mp ⟨E, oe, rfl⟩).2⟩
  obtain ⟨S, _, eq⟩ := score_max E
  have := card_le_univ S
  by_cases dt : score D = t
  · exact ⟨D, od, dt⟩
  exact ⟨E, oe, by omega⟩

end GPInterval.Rank
