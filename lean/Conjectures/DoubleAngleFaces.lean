import Conjectures.DoubleAngleRay
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Multiset.Basic

/-!
The ray identity proves actual set coverage and pairwise disjoint
interiors. Passing from open to closed triangles uses a segment from
each boundary point toward the centroid.
-/

namespace DoubleAngle
open Filter Set
open scoped Topology
noncomputable section

structure Triangle where
  a : P
  b : P
  c : P

def closed (t : Triangle) : Set P := {p |
  0 ≤ det t.b t.c p ∧ 0 ≤ det t.c t.a p ∧ 0 ≤ det t.a t.b p}

def inside (t : Triangle) : Set P := {p |
  0 < det t.b t.c p ∧ 0 < det t.c t.a p ∧ 0 < det t.a t.b p}

def twice (t : Triangle) := det t.a t.b t.c
def arc (t : Triangle) (e : Edge) := face e t.a t.b t.c
def total (ts : List Triangle) (e : Edge) := (ts.map (arc · e)).sum
def unionOf (ts : List Triangle) : Set P := {p | ∃ t ∈ ts, p ∈ closed t}

theorem det_cont (a b : P) : Continuous (det a b) := by
  unfold det
  fun_prop

theorem closed_tri (t : Triangle) : IsClosed (closed t) :=
  (isClosed_le continuous_const (det_cont t.b t.c)).inter
    ((isClosed_le continuous_const (det_cont t.c t.a)).inter
      (isClosed_le continuous_const (det_cont t.a t.b)))

theorem closed_union (ts : List Triangle) : IsClosed (unionOf ts) := by
  induction ts with
  | nil => simp [unionOf]
  | cons a l ih =>
    have h : unionOf (a::l) = closed a ∪ unionOf l := by
      ext p
      simp [unionOf,or_and_right,exists_or]
    rw [h]
    exact (closed_tri a).union ih

def center (t : Triangle) : P :=
  ((t.a.1+t.b.1+t.c.1)/3,(t.a.2+t.b.2+t.c.2)/3)

theorem center_in {t : Triangle} (ht : 0 < twice t) : center t ∈ inside t := by
  unfold twice det at ht
  change 0 < det _ _ _ ∧ 0 < det _ _ _ ∧ 0 < det _ _ _
  simp only [det,center]
  constructor
  · linarith
  constructor <;> linarith

def line (p q : P) (r : ℝ) : P :=
  ((1-r)*p.1+r*q.1,(1-r)*p.2+r*q.2)

theorem cont_line (p q : P) : Tendsto (line p q) (𝓝[>] (0:ℝ)) (𝓝 p) := by
  have h : Continuous (line p q) := by unfold line; fun_prop
  have e : line p q 0 = p := by simp [line]
  simpa only [e] using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))

theorem line_det (a b p q : P) (r : ℝ) :
    det a b (line p q r) = (1-r)*det a b p + r*det a b q := by
  simp only [line,det]
  ring

theorem extend {t : Triangle} {U : Set P} (ht : 0 < twice t)
    (hU : IsClosed U) (h : inside t ⊆ U) : closed t ⊆ U := by
  intro p hp
  refine hU.mem_of_tendsto (cont_line p (center t)) ?_
  filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 1)] with r hr
  apply h
  have hc := center_in ht
  have f (a b : P) (l : 0 ≤ det a b p) (m : 0 < det a b (center t)) :
      0 < det a b (line p (center t) r) := by
    rw [line_det]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hr.2) l) (mul_pos hr.1 m)
  exact ⟨f _ _ hp.1 hc.1, f _ _ hp.2.1 hc.2.1, f _ _ hp.2.2 hc.2.2⟩

theorem interior_sub {t : Triangle} (ht : 0 < twice t) : interior (closed t) ⊆ inside t := by
  intro p hp
  have h := interior_subset hp
  have hc := center_in ht
  have hg : ∀ᶠ r in 𝓝[>] (0:ℝ), line p (center t) (-r) ∈ closed t := by
    have e : Continuous (fun r => line p (center t) (-r)) := by unfold line; fun_prop
    have e' := (e.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rw [neg_zero,show line p (center t) 0 = p by simp [line]] at e'
    exact e' (mem_interior_iff_mem_nhds.mp hp)
  obtain ⟨r,hr,he⟩ := (hg.and self_mem_nhdsWithin).exists
  have f (a b : P) (l : 0 ≤ det a b p) (m : 0 < det a b (center t))
      (k : 0 ≤ det a b (line p (center t) (-r))) : 0 < det a b p := by
    rcases l.eq_or_lt with l|l
    · rw [line_det,← l,mul_zero,zero_add,neg_mul] at k
      linarith [mul_pos (show 0 < r from he) m]
    exact l
  exact ⟨f _ _ h.1 hc.1 hr.1,f _ _ h.2.1 hc.2.1 hr.2.1,f _ _ h.2.2 hc.2.2 hr.2.2⟩

theorem count_bounds {t : Triangle} (ht : 0 < twice t) (p : P) :
    (0 ≤ arc t (ray p) ∧ arc t (ray p) ≤ 1) ∧
    (0 < arc t (ray p) → p ∈ closed t) ∧
    (p ∈ inside t → arc t (ray p) = 1) := by
  have h := correct (a := t.a) (b := t.b) (c := t.c) ht p
  exact ⟨h.1,h.2.1,fun he => h.2.2 he.1 he.2.1 he.2.2⟩

def GeometricTiling (t : Triangle) (l : List Triangle) : Prop :=
  closed t = unionOf l ∧
  l.Pairwise (fun r s => Disjoint (interior (closed r)) (interior (closed s)))

theorem count_list {l : List Triangle} (h : ∀ t ∈ l, 0 < twice t) (p : P) :
    0 ≤ total l (ray p) ∧
    (0 < total l (ray p) → p ∈ unionOf l) ∧
    ∀ t ∈ l, p ∈ inside t → 1 ≤ total l (ray p) := by
  induction l with
  | nil => simp [total]
  | cons t l ih =>
    have a := count_bounds (h t List.mem_cons_self) p
    have b := ih (fun _ e => h _ (List.mem_cons_of_mem _ e))
    rw [show total (t::l) (ray p) = arc t (ray p) + total l (ray p) by simp [total]]
    refine ⟨add_nonneg a.1.1 b.1,?_,?_⟩
    · intro he
      by_cases f : 0 < arc t (ray p)
      · exact ⟨t,List.mem_cons_self,a.2.1 f⟩
      obtain ⟨u,hu,v⟩ := b.2.1 (by linarith)
      exact ⟨u,List.mem_cons_of_mem _ hu,v⟩
    · intro u hu v
      rcases List.mem_cons.mp hu with rfl|i
      · rw [a.2.2 v]
        exact le_add_of_nonneg_right b.1
      exact (b.2.2 u i v).trans (le_add_of_nonneg_left a.1.1)

theorem disjoint_list {l : List Triangle} (h : ∀ t ∈ l, 0 < twice t)
    (bound : ∀ p, total l (ray p) ≤ 1) :
    l.Pairwise (fun r s => Disjoint (interior (closed r)) (interior (closed s))) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons t l ih =>
    have ht := h t List.mem_cons_self
    have rest : ∀ s ∈ l, 0 < twice s := fun _ e => h _ (List.mem_cons_of_mem _ e)
    have b (p : P) : arc t (ray p) + total l (ray p) ≤ 1 := by
      simpa [total] using bound p
    refine List.pairwise_cons.mpr ⟨?_,ih rest (fun p =>
      (le_add_of_nonneg_left (count_bounds ht p).1.1).trans (b p))⟩
    intro s hs
    apply Set.disjoint_left.mpr
    intro p hp hq
    have e := (count_bounds ht p).2.2 (interior_sub ht hp)
    have f := (count_list rest p).2.2 s hs (interior_sub (rest _ hs) hq)
    linarith [b p]

theorem geometric {t : Triangle} {l : List Triangle} (ht : 0 < twice t)
    (h : ∀ s ∈ l, 0 < twice s) (e : ∀ f, total l f = arc t f) :
    GeometricTiling t l := by
  refine ⟨Subset.antisymm ?_ ?_,disjoint_list h (fun p =>
    (e (ray p)).le.trans (count_bounds ht p).1.2)⟩
  · refine extend ht (closed_union _) ?_
    intro p hp
    exact (count_list h p).2.1 (by rw [e,(count_bounds ht p).2.2 hp]; norm_num)
  · rintro p ⟨s,hs,hp⟩
    refine extend (h s hs) (closed_tri t) ?_ hp
    intro q hq
    exact (count_bounds ht q).2.1 (by
      rw [← e]
      exact lt_of_lt_of_le zero_lt_one ((count_list h q).2.2 _ hs hq))

end
end DoubleAngle
