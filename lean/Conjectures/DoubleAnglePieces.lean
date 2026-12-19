import Conjectures.DoubleAngleFaces

/-!
Gluing certificates keep track of boundary integrals for every
segment functional. The determinant is one such functional. It counts
tiles once the common positive area is fixed.
-/

namespace DoubleAngle
noncomputable section

def sm (r : ℝ) (p : P) : P := (r*p.1,r*p.2)
def cross (a b : P) := a.1*b.2-a.2*b.1
def sq (a : P) := a.1^2 + a.2^2
def sideSq (a b : P) := sq (b-a)
def sides (t : Triangle) : Multiset ℝ :=
  {sideSq t.a t.b,sideSq t.b t.c,sideSq t.c t.a}

def areaForm : Edge where
  val := cross
  line a b c h := by unfold det at h; unfold cross; linarith

theorem area_face (t : Triangle) : arc t areaForm = twice t := by
  simp only [twice,arc,face,areaForm,cross,det]
  ring

abbrev Chain := Edge → ℝ

def tri (a b c : P) : Chain := fun e => face e a b c
def quad (a b c d : P) : Chain := fun e => e.val a b + e.val b c + e.val c d + e.val d a
def cell (p x y : P) : Chain := quad p (p+x) (p+x+y) (p+y)

structure Tile where
  sizes : Multiset ℝ
  area : ℝ

def Matches (s : Tile) (t : Triangle) := sides t = s.sizes ∧ twice t = s.area
def Pieces (s : Tile) (F : Chain) : Prop :=
  ∃ ts : List Triangle, (∀ t ∈ ts, Matches s t) ∧ ∀ e, total ts e = F e

def Tiling (s : Tile) (T : Triangle) (n : ℕ) : Prop :=
  0 < s.area ∧ 0 < twice T ∧
    ∃ ts : List Triangle, ts.length = n ∧ (∀ t ∈ ts, Matches s t) ∧ GeometricTiling T ts

theorem empty (s : Tile) : Pieces s (fun _ => 0) :=
  ⟨[],by simp,by simp [total]⟩

theorem unit {s : Tile} {a b c : P} (h : Matches s ⟨a,b,c⟩) : Pieces s (tri a b c) :=
  ⟨[⟨a,b,c⟩],by simpa using h,by simp [total,arc,tri]⟩

theorem Pieces.join {s : Tile} {F G : Chain} (f : Pieces s F) (g : Pieces s G) :
    Pieces s (fun e => F e + G e) := by
  obtain ⟨xs,hx,fx⟩ := f
  obtain ⟨ys,hy,gy⟩ := g
  refine ⟨xs++ys,fun t h => (List.mem_append.mp h).elim (hx t) (hy t),fun e => ?_⟩
  change total (xs++ys) e = F e + G e
  rw [← fx e,← gy e]
  simp [total]

theorem Pieces.congr {s : Tile} {F G : Chain} (f : Pieces s F) (h : ∀ e, F e = G e) :
    Pieces s G := (funext h : F = G) ▸ f

theorem count_tiles {s : Tile} {ts : List Triangle} (h : ∀ t ∈ ts, Matches s t) :
    total ts areaForm = ts.length * s.area := by
  induction ts with
  | nil => simp [total]
  | cons t l ih =>
    have b := ih (fun _ ht => h _ (List.mem_cons_of_mem _ ht))
    rw [show total (t::l) areaForm = arc t areaForm + total l areaForm by simp [total],
      area_face,(h t List.mem_cons_self).2,b,List.length_cons]
    push_cast
    ring

theorem realize {s : Tile} {a b c : P} {n : ℕ}
    (f : Pieces s (tri a b c)) (h : 0 < s.area) (hn : 0 < n)
    (ha : det a b c = n * s.area) : Tiling s ⟨a,b,c⟩ n := by
  obtain ⟨l,hl,e⟩ := f
  have hc : 0 < twice ⟨a,b,c⟩ := show 0 < det a b c from ha.symm ▸
    mul_pos (by exact_mod_cast hn) h
  refine ⟨h,hc,l,?_,hl,geometric hc (fun t ht => h.trans_eq (hl t ht).2.symm) e⟩
  have hh : (l.length:ℝ)*s.area = n*s.area := by
    rw [← count_tiles hl,e,← ha]
    exact area_face ⟨a,b,c⟩
  exact_mod_cast mul_right_cancel₀ h.ne' hh

def Basic (s : Tile) (x y : P) :=
  ({sq x, sq (y-x),sq y} : Multiset ℝ) = s.sizes ∧ cross x y = s.area

theorem basic_tri {s : Tile} {x y : P} (h : Basic s x y) (p : P) :
    Pieces s (tri p (p+x) (p+y)) := by
  apply unit
  refine ⟨?_,?_⟩
  · change ({sq (p+x-p),sq (p+y-(p+x)),sq (p-(p+y))} : Multiset ℝ) = _
    rw [add_sub_cancel_left,add_sub_add_left_eq_sub,show p-(p+y) = -y by abel]
    rw [show sq (-y) = sq y by simp [sq]]
    exact h.1
  · rw [← h.2]
    simp only [twice,det,Prod.fst_add,Prod.snd_add,cross]
    ring

theorem basic_cell {s : Tile} {x y : P} (h : Basic s x y) (p : P) : Pieces s (cell p x y) := by
  have g : Basic s (-x) (-y) := by
    refine ⟨?_,?_⟩
    · rw [← h.1,show -y - -x = -(y-x) by abel]
      simp [sq]
      ring
    · rw [← h.2]
      simp [cross]
  have h' := basic_tri g (p+x+y)
  rw [show p+x+y+ -x = p+y by abel,show p+x+y+ -y = p+x by abel] at h'
  refine ((basic_tri h p).join h').congr fun e => ?_
  simp only [cell,quad,tri,face]
  rw [e.flip (p+y) (p+x)]
  ring

end
end DoubleAngle
