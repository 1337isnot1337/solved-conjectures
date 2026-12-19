import Conjectures.Asides.Xkcd2529Run

/-! # Replacing an internal piece of a self-avoiding walk -/

namespace MarbleWalk

/-- Occurrences of a specified vertex have a unique prefix and suffix. -/
theorem pivot_unique {a b c d : Path} {p : Point} (h : (a ++ p :: b).Nodup)
    (e : a ++ p :: b = c ++ p :: d) : a = c ∧ b = d := by
  have sep {l r : Path} {p : Point} (hn : (l ++ p :: r).Nodup) : p ∉ l :=
    fun hp => (List.nodup_append.mp hn).2.2 p hp p List.mem_cons_self rfl
  have h' : (c ++ p :: d).Nodup := e ▸ h
  rcases List.append_eq_append_iff.mp e with ⟨t,rfl,ht⟩ | ⟨t,rfl,ht⟩
  · cases t with
    | nil => exact ⟨by simp, (List.cons.inj ht).2⟩
    | cons q t =>
      have he := (List.cons.inj ht).1
      exact (sep h' (List.mem_append_right _ (by simp [he]))).elim
  · cases t with
    | nil => exact ⟨by simp, (List.cons.inj ht).2.symm⟩
    | cons q t =>
      have he := (List.cons.inj ht).1
      exact (sep h (List.mem_append_right _ (by simp [he]))).elim

namespace Detour

def segment (p q : Point) (u : Path) := [p] ++ u ++ [q]

def orient (f : Bool) (u : Path) := if f then u.reverse else u

@[simp] theorem mem_orient {f : Bool} {u : Path} {p : Point} :
    p ∈ orient f u ↔ p ∈ u := by cases f <;> simp [orient]

@[simp] theorem length_orient (f : Bool) (u : Path) : (orient f u).length = u.length := by
  cases f <;> simp [orient]

@[simp] theorem nodup_orient {f : Bool} {u : Path} : (orient f u).Nodup ↔ u.Nodup := by
  cases f <;> simp [orient]

theorem chain_orient (f : Bool) {u : Path} (h : u.IsChain Adj) : (orient f u).IsChain Adj := by
  cases f
  · exact h
  · exact List.isChain_reverse.mpr (h.imp fun _ _ e => e.symm)

theorem tall_orient (f : Bool) {r : ℕ} {x : ℤ} {u : Path} (h : Tall r x u) :
    Tall r x (orient f u) := by
  cases f
  · exact h
  · obtain ⟨t,ht,hl,hx⟩ := h
    exact ⟨t.reverse,ht.reverse,by simpa,fun p hp => hx p (List.mem_reverse.mp hp)⟩

def plug (a b : Path) (p q : Point) (f : Bool) (u : Path) :=
  a ++ orient f (segment p q u) ++ b

theorem plug_eq (a b : Path) (p q : Point) (f : Bool) (u : Path) :
    plug a b p q f u =
    (a ++ [if f then q else p]) ++ orient f u ++ ((if f then p else q) :: b) := by
  cases f <;> simp [plug, segment, orient, List.append_assoc]

theorem plug_unique {a b c d : Path} {p q : Point} {f : Bool} {u : Path}
    (h : (plug a b p q f u).Nodup) (e : plug a b p q f u = plug c d p q f u) :
    a = c ∧ b = d := by
  rw [plug_eq] at h
  rw [plug_eq, plug_eq] at e
  simp only [List.append_assoc, List.singleton_append] at h e
  obtain ⟨ha,hb⟩ := pivot_unique h e
  exact ⟨ha,(List.cons.inj (List.append_cancel_left hb)).2⟩

theorem mem_plug {a b u : Path} {p q z : Point} {f : Bool} :
    z ∈ plug a b p q f u ↔ z ∈ a ∨ z = p ∨ z ∈ u ∨ z = q ∨ z ∈ b := by
  simp [plug, segment, or_assoc]

theorem segment_in_plug (a b : Path) (p q : Point) (f : Bool) (u : Path) :
    orient f u <:+: plug a b p q f u := by
  rw [plug_eq]
  exact List.infix_append _ _ _

private theorem same_last (p q : Point) (f : Bool) (u v : Path) :
    (orient f (segment p q v)).getLast? = (orient f (segment p q u)).getLast? := by
  cases f with
  | false => exact (List.getLast?_concat).trans List.getLast?_concat.symm
  | true =>
    change (segment p q v).reverse.getLast? = (segment p q u).reverse.getLast?
    rw [List.getLast?_reverse, List.getLast?_reverse]
    rfl

private theorem replace_chain {a b u v : Path} {p q : Point} {f : Bool}
    (h : (plug a b p q f u).IsChain Adj) (hv : (segment p q v).IsChain Adj) :
    (plug a b p q f v).IsChain Adj := by
  have he : (orient f (segment p q v)).head? = (orient f (segment p q u)).head? := by
    cases f <;> simp [orient, segment]
  have le := same_last p q f u v
  obtain ⟨hl,hb,hend⟩ := List.isChain_append.mp h
  obtain ⟨ha,_,hstart⟩ := List.isChain_append.mp hl
  refine List.IsChain.append ?_ hb ?_
  · apply ha.append (chain_orient _ hv)
    rwa [he]
  · rwa [List.getLast?_append, le, ← List.getLast?_append]

private theorem replace_simple {a b u v : Path} {p q : Point} {f : Bool}
    (h : (plug a b p q f u).Nodup) (hv : v.Nodup)
    (fresh : ∀ z ∈ v, z ∉ plug a b p q f u) : (plug a b p q f v).Nodup := by
  rw [plug_eq] at h fresh ⊢
  obtain ⟨hl,hb,hb'⟩ := List.nodup_append.mp h
  obtain ⟨ha,_,_⟩ := List.nodup_append.mp hl
  rw [List.nodup_append, List.nodup_append, nodup_orient]
  refine ⟨⟨ha,hv,?_⟩,hb,?_⟩
  · intro x hx y hy e
    subst y
    exact fresh _ (mem_orient.mp hy) (List.mem_append_left _ (List.mem_append_left _ hx))
  · intro x hx y hy e
    rcases List.mem_append.mp hx with hx|hx
    · exact hb' _ (List.mem_append_left _ hx) y hy e
    · subst y
      exact fresh _ (mem_orient.mp hx) (List.mem_append_right _ hy)

theorem replace {a b u v : Path} {p q : Point} {f : Bool} {n k : ℕ}
    (h : SAW n (plug a b p q f u)) (hv : (segment p q v).IsChain Adj) (hd : v.Nodup)
    (fresh : ∀ z ∈ v, z ∉ plug a b p q f u) (len : v.length = u.length + k) :
    SAW (n+k) (plug a b p q f v) := by
  refine saw_iff.mpr ⟨?_,replace_chain h.chain hv,?_,replace_simple h.2.2 hd fresh⟩
  · have := h.1
    simp only [plug, segment, List.length_append, length_orient] at this ⊢
    omega
  · have := h.last
    simp only [plug, List.getLast?_append, same_last p q f u v] at this ⊢
    exact this

end Detour
end MarbleWalk
