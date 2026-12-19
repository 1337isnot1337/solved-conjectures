import Conjectures.Asides.Xkcd2529Box

/-! # Entering and leaving the box without changing the endpoints -/

namespace MarbleWalk.Patterns
open Slots

theorem head_keep {a : Path} (b : Path) (ha : a ≠ []) : (a ++ b).head? = a.head? := by
  cases a
  · contradiction
  · rfl

theorem last_keep (a : Path) {b : Path} (hb : b ≠ []) : (a ++ b).getLast? = b.getLast? := by
  rw [← List.head?_reverse, List.reverse_append,head_keep _ (by simpa),List.head?_reverse]

def Order (r : Path) (p q : Point) :=
  ∃ a b c : Path, r = a ++ b ++ c ∧ a.getLast? = some p ∧ c.head? = some q

theorem order {p q : Point} {r : Path} (hp : p ∈ r) (hq : q ∈ r) (ne : p ≠ q) :
    Order r p q ∨ Order r.reverse p q := by
  obtain ⟨a,c,rfl⟩ := List.mem_iff_append.mp hp
  rcases List.mem_append.mp hq with hq|hq
  · obtain ⟨d,b,rfl⟩ := List.mem_iff_append.mp hq
    right
    refine ⟨c.reverse ++ [p],b.reverse,q :: d.reverse,?_,by simp,rfl⟩
    simp [List.append_assoc]
  · obtain ⟨b,d,hd⟩ := List.mem_iff_append.mp ((List.mem_cons.mp hq).resolve_left ne.symm)
    left
    refine ⟨a ++ [p],b,q :: d,?_,by simp,rfl⟩
    simp [hd,List.append_assoc]

structure Route (f : Bool) (z p q : Point) (v : Path) : Prop where
  chain : v.IsChain Adj
  simple : v.Nodup
  first : v.head? = some p
  last : v.getLast? = some q
  inside : ∀ x ∈ v, -z + x ∈ box
  short : v.length ≤ 96
  pat : Has f v

private theorem reverse_chain {a : Path} (h : a.IsChain Adj) : a.reverse.IsChain Adj :=
  List.isChain_reverse.mpr (h.imp fun _ _ e => e.symm)

private theorem assemble {r v : Path} {p q : Point} {f : Bool}
    (ho : Order r p q) (fit : Fit r v) (hv : Has f v) : ∃ w, Route f 0 p q w := by
  obtain ⟨a,b,c,rfl,ha,hc⟩ := ho
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := fit
  have a0 : a ≠ [] := by intro e; simp [e] at ha
  have c0 : c ≠ [] := by intro e; simp [e] at hc
  rw [List.append_assoc, head_keep _ a0] at h₅
  rw [last_keep _ c0] at h₆
  have e : (a.reverse ++ v).IsChain Adj := by
    refine (reverse_chain (List.isChain_append.mp (List.isChain_append.mp h₁).1).1).append h₃ ?_
    rw [List.getLast?_reverse]
    exact h₅
  refine ⟨a.reverse ++ v ++ c.reverse,⟨?_,?_,?_,?_,?_,?_,hv.lift (List.infix_append _ _ _)⟩⟩
  · refine e.append (reverse_chain (List.isChain_append.mp h₁).2.1) ?_
    rw [last_keep _ h₄,List.head?_reverse]
    exact h₆
  · obtain ⟨hr,hv',sep⟩ := List.nodup_append.mp h₂
    obtain ⟨hab,hd,hsep⟩ := List.nodup_append.mp hr
    refine List.nodup_append.mpr ⟨List.nodup_append.mpr
      ⟨List.nodup_reverse.mpr hab.of_append_left,hv',?_⟩,List.nodup_reverse.mpr hd,?_⟩
    · intro x hx y hy
      exact sep x (List.mem_append_left _ (List.mem_append_left _ (List.mem_reverse.mp hx))) y hy
    · intro x hx y hy
      rcases List.mem_append.mp hx with hx|hx
      · exact hsep x (List.mem_append_left _ (List.mem_reverse.mp hx)) y (List.mem_reverse.mp hy)
      · exact Ne.symm (sep y (List.mem_append_right _ (List.mem_reverse.mp hy)) x hx)
  · rw [List.append_assoc,head_keep _ (by simpa),List.head?_reverse,ha]
  · rw [last_keep _ (by simpa),List.getLast?_reverse,hc]
  · intro x hx
    rw [neg_zero,zero_add]
    apply h₇
    simp only [List.mem_append,List.mem_reverse] at hx ⊢
    tauto
  · simp only [List.length_append,List.length_reverse] at h₈ ⊢
    omega

theorem route_zero {p q : Point} (hp : p ∈ border) (hq : q ∈ border) (ne : p ≠ q) (f : Bool) :
    ∃ w, Route f 0 p q w := by
  rcases order hp hq ne with h|h
  · exact assemble h (fit_across f) ((shape_has f).lift (List.infix_append _ _ _))
  · exact assemble h (fit_around f) ((shape_has f).lift (List.infix_append _ _ _))

theorem route {z p q : Point} (hp : -z+p ∈ border) (hq : -z+q ∈ border) (ne : p ≠ q)
    (f : Bool) : ∃ w, Route f z p q w := by
  obtain ⟨w,h⟩ := route_zero hp hq (fun e => ne (add_left_cancel e)) f
  refine ⟨shift z w,shift_chain _ h.chain,(shift_nodup _ _).mpr h.simple,?_,?_,?_,
    by simpa using h.short,h.pat.shifted _⟩
  · simp [shift,h.first]
  · simp [shift,h.last]
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := shift_mem.mp hx
    simpa using h.inside y hy

end MarbleWalk.Patterns
