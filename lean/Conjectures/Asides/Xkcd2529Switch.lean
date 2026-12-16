import Conjectures.Asides.Xkcd2529Pieces

/-! # A two-slot switch and its inverse -/

namespace MarbleWalk.Slots

def offset (f : Bool) := if f then 2 else 0

/-- The second slot starts two vertices later after the first slot grows. -/
def ready (f : Bool) (i m : ℕ) (w : Path) :=
  occurs w f i ∧ occurs w (!f) (m + offset f)

structure Parts where
  a : Path
  b : Path
  c : Path
  x : Point
  y : Point

def Parts.fits (d : Parts) (i m : ℕ) := d.a.length = i ∧ d.a.length + 16 + d.b.length = m

def Parts.pack (d : Parts) (f : Bool) :=
  d.a ++ slot f d.x ++ d.b ++ slot (!f) d.y ++ d.c

theorem size_eq (f : Bool) : size f = 16 + offset f := by cases f <;> rfl

theorem Parts.boundary {d : Parts} {i m : ℕ} (e : d.fits i m) (f : Bool) :
    (d.a ++ slot f d.x ++ d.b).length = m + offset f := by
  rw [List.length_append,List.length_append,slot_length,size_eq]
  obtain ⟨_,h⟩ := e
  omega

theorem Parts.ready {d : Parts} {i m : ℕ} (e : d.fits i m) (f : Bool) :
    Slots.ready f i m (d.pack f) := by
  refine ⟨occurs_iff.mpr ⟨d.a,d.b ++ slot (!f) d.y ++ d.c,d.x,e.1,?_⟩,
    occurs_iff.mpr ⟨_,_,d.y,boundary e f,rfl⟩⟩
  simp only [pack,List.append_assoc]

theorem decompose {i m : ℕ} (hi : i + 16 ≤ m) {f : Bool} {w : Path} (h : ready f i m w) :
    ∃ d : Parts, d.fits i m ∧ w = d.pack f := by
  obtain ⟨a,r,x,ha,e⟩ := occurs_iff.mp h.1
  obtain ⟨s,c,y,hs,e'⟩ := occurs_iff.mp h.2
  have hp : (a ++ slot f x).length ≤ s.length := by
    rw [List.length_append,slot_length,size_eq]
    omega
  have u := e.symm.trans e'
  rw [List.append_assoc s] at u
  rcases List.append_eq_append_iff.mp u with ⟨t,ht,et⟩|⟨t,ht,et⟩
  · subst s
    rw [List.length_append,List.length_append,slot_length,size_eq] at hs
    exact ⟨⟨a,t,c,x,y⟩,⟨ha,by dsimp; omega⟩,e'⟩
  · have hu := congrArg List.length ht
    simp only [List.length_append] at hu hp
    have he := List.append_inj_left u (by rw [List.length_append]; omega)
    subst s
    rw [List.length_append,slot_length,size_eq] at hs
    exact ⟨⟨a,[],c,x,y⟩,⟨ha,by simp; omega⟩,by simpa only [Parts.pack,List.append_nil] using e'⟩

theorem Parts.repack {i m : ℕ} {d e : Parts} (hd : d.fits i m) (he : e.fits i m)
    {f : Bool} (h : d.pack f = e.pack f) (g : Bool) : d.pack g = e.pack g := by
  have eq {x y : Point} {l r : Path} {b : Bool} (h : slot b x ++ l = slot b y ++ r) :
      x = y ∧ l = r := by
    obtain ⟨e₁,e₂⟩ := List.append_inj h (by simp)
    have hxy := congrArg List.head? e₁
    rw [slot_head,slot_head,Option.some.injEq] at hxy
    exact ⟨add_right_cancel hxy,e₂⟩
  simp only [pack,List.append_assoc] at h ⊢
  obtain ⟨ea,h⟩ := List.append_inj h (hd.1.trans he.1.symm)
  obtain ⟨ex,h⟩ := eq h
  have eb : d.b.length = e.b.length := by have := hd.2; have := he.2; rw [ea] at *; omega
  obtain ⟨eb,h⟩ := List.append_inj h eb
  obtain ⟨ey,ec⟩ := eq h
  rw [ea,ex,eb,ey,ec]

theorem Parts.safe (d : Parts) {n : ℕ} {f : Bool} (hw : SAW n (d.pack f)) (g : Bool) :
    SAW n (d.pack g) := by
  let v := d.a ++ slot g d.x ++ d.b ++ slot (!f) d.y ++ d.c
  have len (u : Bool) : (d.pack u).length = d.a.length + d.b.length + d.c.length + 34 := by
    cases u <;> simp only [pack,List.length_append,slot_length] <;> unfold size <;> simp <;> omega
  have hv : SAW (v.length-1) v := by
    unfold v
    rw [List.append_assoc _ _ d.c,List.append_assoc _ d.b]
    unfold pack at hw
    rw [List.append_assoc _ _ d.c,List.append_assoc _ d.b] at hw
    apply substitute hw
    simp only [List.length_append,slot_length,size_eq]
    omega
  apply substitute hv
  change (d.pack g).length = n + 1
  rw [len, ← len f]
  exact hw.1

def Switch (i m : ℕ) (w v : Path) :=
  ∃ d : Parts, d.fits i m ∧ w = d.pack false ∧ v = d.pack true

namespace Switch

variable {i m n : ℕ} {w v z : Path}

theorem forward (hi : i+16 ≤ m) (hw : SAW n w) (h : ready false i m w) :
    ∃ v, SAW n v ∧ ready true i m v ∧ Switch i m w v := by
  obtain ⟨d,hd,rfl⟩ := decompose hi h
  exact ⟨_, d.safe hw true,Parts.ready hd _,d,hd,rfl,rfl⟩

theorem backward (hi : i+16 ≤ m) (hv : SAW n v) (h : ready true i m v) :
    ∃ w, SAW n w ∧ ready false i m w ∧ Switch i m w v := by
  obtain ⟨d,hd,rfl⟩ := decompose hi h
  exact ⟨_, d.safe hv false,Parts.ready hd _,d,hd,rfl,rfl⟩

theorem unique (h : Switch i m w v) (h' : Switch i m w z) : v = z := by
  obtain ⟨d,hd,e,rfl⟩ := h
  obtain ⟨d',hd',e',rfl⟩ := h'
  exact Parts.repack hd hd' (e.symm.trans e') _

theorem injective (h : Switch i m w v) (h' : Switch i m z v) : w = z := by
  obtain ⟨d,hd,rfl,e⟩ := h
  obtain ⟨d',hd',rfl,e'⟩ := h'
  exact Parts.repack hd hd' (e.symm.trans e') _


theorem before {j l : ℕ} (h : Switch i m w v) (hj : j+l ≤ i) :
    piece w j l = piece v j l := by
  obtain ⟨d,⟨ha,_⟩,rfl,rfl⟩ := h
  simp only [Parts.pack,List.append_assoc,piece_initial (hj.trans_eq ha.symm)]

theorem after {j l : ℕ} (h : Switch i m w v) (hj : m+18 ≤ j) :
    piece w j l = piece v j l := by
  obtain ⟨d,hd,rfl,rfl⟩ := h
  have endlen (f : Bool) :
      (d.a ++ slot f d.x ++ d.b ++ slot (!f) d.y).length = m+18 := by
    rw [List.length_append,Parts.boundary hd,slot_length,add_assoc]
    cases f <;> rfl
  rw [Parts.pack,Parts.pack,piece_final ((endlen false).trans_le hj),
    piece_final ((endlen true).trans_le hj),endlen,endlen]

theorem middle {j l : ℕ} (h : Switch i m w v) (hj : i+16 ≤ j) (hj' : j+l ≤ m) :
    piece w j l = piece v (j+2) l := by
  obtain ⟨d,hd,rfl,rfl⟩ := h
  have endlen (f : Bool) : (d.a ++ slot f d.x).length = i+16+offset f := by
    rw [List.length_append,hd.1,slot_length,size_eq,add_assoc]
  have h₁ : j+l ≤ (d.a ++ slot false d.x ++ d.b).length :=
    hj'.trans_eq (Parts.boundary hd false).symm
  have h₂ : j+2+l ≤ (d.a ++ slot true d.x ++ d.b).length := by
    rw [Parts.boundary hd,show offset true = 2 from rfl]; omega
  rw [Parts.pack,Parts.pack,List.append_assoc _ _ d.c,List.append_assoc _ _ d.c,
    piece_initial h₁,piece_initial h₂,piece_final ((endlen false).trans_le hj),
    piece_final ((endlen true).trans_le (Nat.add_le_add_right hj 2)),endlen,endlen]
  change piece d.b (j-(i+16)) l = piece d.b (j+2-(i+16+2)) l
  rw [Nat.add_sub_add_right]

end Switch
end MarbleWalk.Slots
