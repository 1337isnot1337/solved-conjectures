import Conjectures.Asides.Xkcd2529Slots

/-! # Windows of vertices and occurrences of the guarded patterns -/

namespace MarbleWalk

/-- The window consists of l vertices, starting at the zero-based index i. -/
def piece (w : Path) (i l : ℕ) := (w.drop i).take l

def site (w : Path) (i : ℕ) := w[i]?.getD origin

theorem site_eq {w : Path} {i : ℕ} (hi : i < w.length) : site w i = w[i] := by
  rw [site, List.getElem?_eq_getElem hi]
  rfl

theorem piece_site {w v : Path} {i j : ℕ} (h : piece w i 1 = piece v j 1) :
    site w i = site v j := by
  have e := congrArg List.head? h
  simp only [piece, List.head?_take, List.head?_drop, Nat.one_ne_zero, ite_false] at e
  rw [site,site,e]

theorem site_mem {w : Path} {i j l : ℕ} (h : i ≤ j) (h' : j < i+l) (hj : j < w.length) :
    site w j ∈ piece w i l := by
  have hle : j-i < (piece w i l).length := by
    rw [piece,List.length_take,List.length_drop]
    omega
  rw [site_eq hj]
  have := List.getElem_mem hle
  simp only [piece,List.getElem_take,List.getElem_drop,Nat.add_sub_of_le h] at this
  exact this

theorem piece_shift (w : Path) (i l : ℕ) (x : Point) :
    piece (shift x w) i l = shift x (piece w i l) := by
  simp only [piece,shift,List.map_take,List.map_drop]

theorem piece_piece (w : Path) {i l j t : ℕ} (h : j+t ≤ l) :
    piece (piece w i l) j t = piece w (i+j) t := by
  simp only [piece,List.drop_take,List.drop_drop,List.take_take,min_eq_left (show t ≤ l-j by omega)]

theorem piece_initial {a b : Path} {i l : ℕ} (h : i+l ≤ a.length) :
    piece (a ++ b) i l = piece a i l := by
  rw [piece,List.drop_append_of_le_length (by omega : i ≤ a.length),
    List.take_append_of_le_length (by rw [List.length_drop]; omega)]
  rfl

theorem piece_final {a b : Path} {i l : ℕ} (h : a.length ≤ i) :
    piece (a ++ b) i l = piece b (i-a.length) l := by
  rw [piece, ← Nat.add_sub_of_le h, ← List.drop_drop, List.drop_left, Nat.add_sub_cancel_left]
  rfl

theorem piece_split {w u : Path} {i : ℕ} (hu : 0 < u.length) :
    piece w i u.length = u ↔ ∃ a b : Path, a.length = i ∧ w = a ++ u ++ b := by
  constructor
  · intro he
    have hi : i ≤ w.length := by
      have h := congrArg List.length he
      rw [piece,List.length_take,List.length_drop] at h
      omega
    refine ⟨w.take i, (w.drop i).drop u.length, by simp [hi],?_⟩
    conv => rhs; arg 1; arg 2; rw [← he]
    rw [List.append_assoc, piece, List.take_append_drop,List.take_append_drop]
  · rintro ⟨a,b,ha,rfl⟩
    rw [piece,List.append_assoc,List.drop_left' ha,List.take_left]

namespace Slots

def occurs (w : Path) (f : Bool) (i : ℕ) := ∃ x, piece w i (size f) = slot f x

theorem occurs_iff {w : Path} {i : ℕ} {f : Bool} :
    occurs w f i ↔ ∃ (a b : Path) (x : Point), a.length = i ∧ w = a ++ slot f x ++ b := by
  constructor
  · rintro ⟨x,hx⟩
    rw [← slot_length f x, piece_split (by rw [slot_length]; cases f <;> decide)] at hx
    obtain ⟨a,b,h⟩ := hx
    exact ⟨a,b,x,h⟩
  · rintro ⟨a,b,x,h⟩
    exact ⟨x, by rw [← slot_length f x,piece_split (by rw [slot_length]; cases f <;> decide)]
                 exact ⟨a,b,h⟩⟩

theorem occurs_same {w v : Path} {i j : ℕ} {f : Bool}
    (h : piece w i (size f) = piece v j (size f)) : occurs w f i ↔ occurs v f j := by
  unfold occurs
  rw [h]

theorem occurs_shift (w : Path) (f : Bool) (i : ℕ) (x : Point) :
    occurs (shift x w) f i ↔ occurs w f i := by
  unfold occurs
  rw [piece_shift]
  have e (v y : Point) : shift v (slot f y) = slot f (v+y) := by
    simp [slot,shift,Function.comp_def,add_assoc]
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨-x+y,by rw [← e,← hy,shift_cancel]⟩
  · rintro ⟨y,hy⟩
    exact ⟨x+y,by rw [hy,e]⟩

end Slots
end MarbleWalk
