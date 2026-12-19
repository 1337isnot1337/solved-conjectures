import Conjectures.Asides.Xkcd2529Splice

/-!
# Exposed sites of a walk

Start at the highest point in an interior column. Follow a horizontal
edge and, if necessary, climb to the top of the next column. Two strict
increases in succession force either a corner or a free vertical edge.
-/

namespace MarbleWalk.Detour

def Occurs (w u : Path) : Prop := u <:+: w ∨ u.reverse <:+: w
def Edge (w : Path) (p q : Point) := Occurs w [p,q]

theorem Edge.symm {w : Path} {p q : Point} (h : Edge w p q) : Edge w q p := Or.symm h

theorem Edge.mem {w : Path} {p q : Point} (h : Edge w p q) : q ∈ w := by
  rcases h with h|h <;> exact h.subset (by simp)

theorem Occurs.place {w : Path} {p q : Point} {u : Path} (h : Occurs w (segment p q u)) :
    ∃ a b f, w = plug a b p q f u := by
  rcases h with ⟨a,b,e⟩|⟨a,b,e⟩
  · exact ⟨a,b,false,e.symm⟩
  · exact ⟨a,b,true,e.symm⟩

private theorem corner {w : Path} {p m q : Point} (hn : w.Nodup) (hne : p ≠ q)
    (a : Edge w p m) (b : Edge w m q) : Occurs w [p,m,q] := by
  have aft {p q : Point} {a b c d : Path} (e : w = a ++ p :: m :: b)
      (f : w = c ++ m :: q :: d) : [p,m,q] <:+: w := by
    have e' : w = (a ++ [p]) ++ m :: b := by simpa using e
    obtain ⟨_,rfl⟩ := pivot_unique (p := m) (e' ▸ hn) (e'.symm.trans f)
    exact ⟨a,d,by simpa using e.symm⟩
  have both {p q : Point} {a b c d : Path} (e : w = a ++ p :: m :: b)
      (f : w = c ++ q :: m :: d) : p = q := by
    have e' : w = (a ++ [p]) ++ m :: b := by simpa using e
    have f' : w = (c ++ [q]) ++ m :: d := by simpa using f
    have h := (pivot_unique (p := m) (e' ▸ hn) (e'.symm.trans f')).1
    simpa using congrArg List.getLast? h
  rcases a with ⟨a,b₁,e⟩|⟨a,b₁,e⟩ <;> rcases b with ⟨c,d,f⟩|⟨c,d,f⟩
  · exact Or.inl (aft (a := a) (b := b₁) (c := c) (d := d)
      (by simpa using e.symm) (by simpa using f.symm))
  · exact (hne (both (a := a) (b := b₁) (c := c) (d := d)
      (by simpa using e.symm) (by simpa using f.symm))).elim
  · have he : w = a ++ m :: p :: b₁ := by simpa using e.symm
    have hf : w = c ++ m :: q :: d := by simpa using f.symm
    exact (hne (List.cons.inj (pivot_unique (p := m) (he ▸ hn) (he.symm.trans hf)).2).1).elim
  · exact Or.inr (aft (p := q) (q := p) (a := c) (b := d) (c := a) (d := b₁)
      (by simpa using f.symm) (by simpa using e.symm))

private theorem around {n : ℕ} {w : Path} (hw : SAW n w) {p : Point}
    (hp : p ∈ w) (h₁ : p ≠ tip w) (h₂ : p ≠ origin) :
    ∃ a b, Edge w p a ∧ Edge w p b ∧ Adj p a ∧ Adj p b ∧ a ≠ b := by
  obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp hp
  have hu : ∃ a t, u = t ++ [a] := by
    cases e : u.getLast? with
    | none =>
      have : u = [] := by simpa using e
      exact (h₁ (by rw [this]; rfl)).elim
    | some a => exact ⟨a,List.getLast?_eq_some_iff.mp e⟩
  obtain ⟨a,t,rfl⟩ := hu
  cases v with
  | nil =>
    have := hw.last
    simp at this
    contradiction
  | cons b s =>
    simp only [List.append_assoc, List.singleton_append] at hw
    have h := (List.isChain_append.mp hw.chain).2.1
    rw [List.isChain_cons_cons, List.isChain_cons_cons] at h
    have hn := hw.2.2.of_append_right
    refine ⟨a,b,Or.inr ⟨t,b::s,by simp⟩, Or.inl ⟨t ++ [a],s,by simp⟩, h.1.symm, h.2.1, ?_⟩
    intro he
    exact (List.nodup_cons.mp hn).1 (by simp [he])

def Ceil (w : Path) (x y : ℤ) := ∀ p ∈ w, p.1 = x → p.2 ≤ y
def Top (w : Path) (x y : ℤ) := (x,y) ∈ w ∧ Ceil w x y
def Sign (d : ℤ) : Prop := d = 1 ∨ d = -1

theorem exists_top {w : Path} {p : Point} (hp : p ∈ w) :
    ∃ y, Top w p.1 y ∧ p.2 ≤ y := by
  let s := w.toFinset.filter fun q => q.1 = p.1
  have mem {q : Point} : q ∈ s ↔ q ∈ w ∧ q.1 = p.1 := by simp [s]
  obtain ⟨q,hq,e⟩ := Finset.exists_max_image s Prod.snd ⟨p,mem.mpr ⟨hp,rfl⟩⟩
  refine ⟨q.2,⟨?_, fun r hr eq => e r (mem.mpr ⟨hr,eq⟩)⟩,e p (mem.mpr ⟨hp,rfl⟩)⟩
  obtain ⟨hw,eq⟩ := mem.mp hq
  rwa [← eq]

def Free (w : Path) (x : ℤ) := x ≠ (tip w).1 ∧ x ≠ 0

private theorem top_edges {w : Path} {n : ℕ} (hw : SAW n w) {x y : ℤ} (ht : Top w x y)
    (hx : Free w x) :
    ∃ a b, Edge w (x,y) a ∧ Edge w (x,y) b ∧ a ≠ b ∧
      (a = (x,y-1) ∨ a = (x+1,y) ∨ a = (x-1,y)) ∧
      (b = (x,y-1) ∨ b = (x+1,y) ∨ b = (x-1,y)) := by
  obtain ⟨a,b,ha,hb,ea,eb,ne⟩ := around hw ht.1
    (fun e => hx.1 (congrArg Prod.fst e)) (fun e => hx.2 (congrArg Prod.fst e))
  have test (p : Point) (h : Edge w (x,y) p) (e : Adj (x,y) p) :
      p = (x,y-1) ∨ p = (x+1,y) ∨ p = (x-1,y) := by
    have := ht.2 p h.mem
    rcases p with ⟨i,j⟩
    simp only [Adj, Prod.mk.injEq] at e this ⊢
    omega
  exact ⟨a,b,ha,hb,ne,test _ ha ea,test _ hb eb⟩

private theorem horizontal {w : Path} {n : ℕ} (hw : SAW n w) {x y : ℤ} (ht : Top w x y)
    (hx : Free w x) : ∃ d, Sign d ∧ Edge w (x,y) (x+d,y) := by
  obtain ⟨a,b,ha,hb,ne,ea,eb⟩ := top_edges hw ht hx
  rcases ea with rfl|rfl|rfl
  · rcases eb with rfl|rfl|rfl
    · contradiction
    · exact ⟨1, Or.inl rfl,hb⟩
    · exact ⟨-1, Or.inr rfl,hb⟩
  · exact ⟨1, Or.inl rfl,ha⟩
  · exact ⟨-1, Or.inr rfl,ha⟩

private theorem forced {w : Path} {n : ℕ} (hw : SAW n w) {x y d : ℤ} (ht : Top w x y)
    (hx : Free w x) (hd : Sign d) (absent : (x-d,y) ∉ w) :
    Edge w (x,y) (x+d,y) ∧ Edge w (x,y) (x,y-1) := by
  obtain ⟨a,b,ha,hb,ne,ea,eb⟩ := top_edges hw ht hx
  have opt (p : Point) (h : Edge w (x,y) p)
      (e : p = (x,y-1) ∨ p = (x+1,y) ∨ p = (x-1,y)) :
      p = (x,y-1) ∨ p = (x+d,y) := by
    have hn : p ≠ (x-d,y) := fun eq => absent (eq ▸ h.mem)
    rcases p with ⟨i,j⟩
    simp only [Ne, Prod.mk.injEq, Sign] at hn hd e ⊢
    omega
  have oa := opt a ha ea
  have ob := opt b hb eb
  rcases oa with rfl|rfl <;> rcases ob with rfl|rfl <;> tauto


inductive Kind
  | flat | stair | wrap
  deriving DecidableEq

def delta : Kind → ℕ
  | .stair => 1
  | _ => 0

def left : Kind → ℤ → ℤ → ℤ → Point
  | .wrap, x,y,d => (x+2*d, y+1)
  | _, x,y,_ => (x,y)

def right : Kind → ℤ → ℤ → ℤ → Point
  | .flat, x,y,d => (x+d,y)
  | .stair, x,y,d => (x+d,y+1)
  | .wrap, x,y,d => (x+2*d,y+2)

def middle : Kind → ℤ → ℤ → ℤ → Path
  | .stair, x,y,d => [(x+d,y)]
  | _, _,_,_ => []

def old (s : Kind) (x y d : ℤ) := segment (left s x y d) (right s x y d) (middle s x y d)

/-- Each starting column has an exposed pattern in that column or one over. -/
theorem exposed {w : Path} {n : ℕ} (hw : SAW n w) (z : ℤ) (hz : ∃ p ∈ w, p.1 = z)
    (free : ∀ x : ℤ, (x-z).natAbs ≤ 2 → Free w x) :
    ∃ (s : Kind) (d x y : ℤ), Sign d ∧ (x = z ∨ x = z+d) ∧
      Ceil w x y ∧ Ceil w (x+d) (y+delta s) ∧ Occurs w (old s x y d) := by
  obtain ⟨p,hp,ep⟩ := hz
  obtain ⟨u,hu,_⟩ := exists_top hp
  rw [ep] at hu
  obtain ⟨d,hd,eu⟩ := horizontal hw hu (free z (by simp))
  obtain ⟨v,hv,le⟩ := exists_top eu.mem
  change Top w (z+d) v at hv
  change u ≤ v at le
  rcases le.eq_or_lt with rfl | lt
  · exact ⟨.flat,d,z,u,hd,Or.inl rfl,hu.2,by simpa [delta] using hv.2,eu⟩
  have e₁ : (z+d-z).natAbs ≤ 2 := by unfold Sign at hd; omega
  have hv' : (z+d-d,v) ∉ w := by
    intro h
    have a := hu.2 _ h (by simp)
    exact lt.not_ge a
  have ev := (forced hw hv (free _ e₁) hd hv').1
  obtain ⟨t,ht,le⟩ := exists_top ev.mem
  change Top w (z+d+d) t at ht
  change v ≤ t at le
  rcases le.eq_or_lt with rfl|lt'
  · exact ⟨.flat,d,z+d,v,hd,Or.inr rfl,hv.2,by simpa [delta] using ht.2,ev⟩
  have e₂ : (z+d+d-z).natAbs ≤ 2 := by unfold Sign at hd; omega
  have ht' : (z+d+d-d,t) ∉ w := by
    intro h
    exact lt'.not_ge (hv.2 _ h (by simp))
  have et := (forced hw ht (free _ e₂) hd ht').2
  by_cases close : t = v+1
  · subst t
    rw [add_sub_cancel_right] at et
    refine ⟨.stair,d,z+d,v,hd,Or.inr rfl,hv.2,ht.2,?_⟩
    exact corner hw.2.2 (by simp [left, right]) ev et.symm
  · refine ⟨.wrap,d,z,t-2,hd,Or.inl rfl,?_,?_,?_⟩
    · exact fun p hp ep => le_trans (hu.2 _ hp ep) (by omega)
    · exact fun p hp ep => le_trans (hv.2 _ hp ep) (by omega)
    · change Edge w (z+2*d,t-2+1) (z+2*d,t-2+2)
      rw [show z+2*d = z+d+d by omega, show t-2+1 = t-1 by omega, sub_add_cancel]
      exact et.symm

end MarbleWalk.Detour
