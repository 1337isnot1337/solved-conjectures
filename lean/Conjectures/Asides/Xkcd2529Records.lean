import Conjectures.Asides.Xkcd2529Locality
import Conjectures.Asides.Xkcd2529Splice

/-! # A bounded record distinguishes the predecessors of an edited walk -/

namespace MarbleWalk.Patterns
open Finset Polynomial

private def words (L : ℕ) : ℕ → Finset Path
  | 0 => {[]}
  | m+1 => insert [] ((vertices L ×ˢ words L m).image fun t => t.1 :: t.2)

private theorem mem_words {w : Path} {L m : ℕ} (len : w.length ≤ m)
    (bounded : ∀ x ∈ w, x ∈ vertices L) : w ∈ words L m := by
  induction m generalizing w with
  | zero =>
    have he : w = [] := List.length_eq_zero_iff.mp (by omega)
    simp [he,words]
  | succ m ih =>
    cases w with
    | nil => simp [words]
    | cons x w =>
      rw [words]
      refine mem_insert_of_mem (mem_image.mpr ⟨(x,w),mem_product.mpr ⟨bounded _ List.mem_cons_self,
        ih (by simpa using len) ?_⟩,rfl⟩)
      exact fun p hp => bounded p (List.mem_cons_of_mem _ hp)

abbrev Tag := Point × Path × ℕ

def tags (L : ℕ) : Finset Tag := vertices L ×ˢ words L L ×ˢ range (L+1)

def tag (p q : Point) (u v : Path) : Tag := (q-p,shift (-p) u,v.length)

def Records (w : Path) (p : Point) (w' : Path) (q : Point) (r : Tag) :=
  ∃ a u v b : Path, w = a ++ u ++ b ∧ w' = a ++ v ++ b ∧
    v.head? = some p ∧ tag p q u v = r

variable {w a b u v w' z : Path} {f : Bool} {L : ℕ} {p p' q : Point} {r : Tag}

theorem Patch.record (h : Patch f L w p u v) (hc : w.IsChain Adj) (hq : q ∈ v) :
    tag p q u v ∈ tags L := by
  refine mem_product.mpr ⟨mem_vertices.mpr ((near_head h.chain h.vfirst hq).trans h.newLen),
    mem_product.mpr ⟨mem_words (by simpa [tag] using h.oldLen) ?_,
      mem_range.mpr (Nat.lt_succ_of_le h.newLen)⟩⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := shift_mem.mp hx
  rw [mem_vertices,add_comm,← sub_eq_add_neg]
  exact (near_head (factor_chain hc h.old) h.first hy).trans h.oldLen

theorem Records.unique (h : Records w p z q r) (h' : Records w' p' z q r)
    (hn : z.Nodup) : w = w' ∧ p = p' := by
  obtain ⟨a,u,v,b,rfl,ez,ev,rfl⟩ := h
  obtain ⟨a',u',v',b',rfl,ez',ev',er⟩ := h'
  simp only [tag,Prod.mk.injEq] at er
  obtain ⟨eq,ex,el⟩ := er
  have hp : p' = p := sub_right_injective.eq_iff.mp eq
  subst p'
  have he := shift_injective _ ex
  subst u'
  have ha : a = a' := by
    obtain ⟨t,et⟩ := List.head?_eq_some_iff.mp ev
    obtain ⟨t',et'⟩ := List.head?_eq_some_iff.mp ev'
    rw [et,List.append_assoc,List.cons_append] at ez
    rw [et',List.append_assoc,List.cons_append] at ez'
    exact (pivot_unique (ez ▸ hn) (ez.symm.trans ez')).1
  subst a'
  have hb := (List.append_inj (ez.symm.trans ez')
    (by simp only [List.length_append,el])).2
  exact ⟨by rw [hb],rfl⟩

end MarbleWalk.Patterns
