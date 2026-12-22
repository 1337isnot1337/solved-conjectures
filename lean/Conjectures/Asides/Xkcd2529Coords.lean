import Conjectures.Asides.Xkcd2529Four

/-! # Coordinates at the midpoint and exact site codes -/

namespace MarbleWalk

/-- In particular, the finite diamond used in the matrix formulation suffices. -/
theorem SAW.diamond {n : ℕ} {w : Path} (h : SAW n w) (p : Point) (hp : p ∈ w) :
    p.1.natAbs + p.2.natAbs ≤ n := by
  induction n generalizing w p with
  | zero =>
    rw [← mem_walks, walks, List.mem_singleton] at h
    subst w
    simp [origin] at hp
    simp [hp]
  | succ n ih =>
    cases w with
    | nil => simp at hp
    | cons q t =>
      rw [← mem_walks, walks, mem_step, mem_walks] at h
      rcases List.mem_cons.mp hp with rfl | hpt
      · have hq : t.headD origin ∈ t := by
          cases t with
          | nil => have := h.1.1; simp at this
          | cons u us => simp
        have := ih h.1 _ hq
        have e := h.2.1
        unfold Adj at e
        omega
      · exact (ih h.1 p hpt).trans (Nat.le_succ _)

namespace Example

def vertex (w : Path) (i : ℕ) : Point := w[i]?.getD origin

def one (l : Pair) (i : ℕ) := vertex l.1 i
def two (l : Pair) (i : ℕ) := tip l.1 + vertex l.2 i

theorem block_shape {a : Path} (ha : SAW 4 a) :
    ∃ p q r s : Point, a = [p,q,r,s,origin] := by
  have hl := ha.1
  obtain ⟨p,t₁,rfl,h₁⟩ := List.length_eq_succ_iff.mp hl
  obtain ⟨q,t₂,rfl,h₂⟩ := List.length_eq_succ_iff.mp h₁
  obtain ⟨r,t₃,rfl,h₃⟩ := List.length_eq_succ_iff.mp h₂
  obtain ⟨s,t₄,rfl,h₄⟩ := List.length_eq_succ_iff.mp h₃
  obtain ⟨x,t,rfl,h⟩ := List.length_eq_succ_iff.mp h₄
  rw [List.length_eq_zero_iff] at h
  subst t
  have := ha.last
  simp at this
  exact ⟨p,q,r,s,by rw [this]⟩

theorem block_body {a : Path} (ha : SAW 4 a) :
    a.dropLast = [vertex a 0, vertex a 1, vertex a 2, vertex a 3] := by
  obtain ⟨p,q,r,s,rfl⟩ := block_shape ha
  rfl

theorem marked_sites {q : Quad} (hq : q ∈ grid) :
    let a := tip q.1.1
    let c := tip q.2.1
    let d := tip q.2.2
    let p := -(a + tip q.1.2)
    marks 4 4 (assemble q) = [p + (c+d), p+c, p+origin, p+a] := by
  rcases q with ⟨⟨a,b⟩,⟨c,d⟩⟩
  obtain ⟨hl,hr⟩ := List.mem_product.mp hq
  obtain ⟨ha,hb⟩ := mem_pairs.mp hl
  obtain ⟨hc,hd⟩ := mem_pairs.mp hr
  obtain ⟨a₀,a₁,a₂,a₃,rfl⟩ := block_shape ha
  obtain ⟨b₀,b₁,b₂,b₃,rfl⟩ := block_shape hb
  obtain ⟨c₀,c₁,c₂,c₃,rfl⟩ := block_shape hc
  obtain ⟨d₀,d₁,d₂,d₃,rfl⟩ := block_shape hd
  simp [assemble, leg, join, turn, tip, shift, marks, origin_zero]

/-- The coordinate digit used for a single block is in 0 through 8. -/
def digit (z : ℤ) := (z + 4).toNat
def x (w : Path) := digit (vertex w 0).1
def y (w : Path) := digit (vertex w 0).2
def pt (i : ℕ) (w : Path) := digit (vertex w i).1 * 17 + digit (vertex w i).2

def Box (n : ℕ) (p : Point) : Prop := p.1.natAbs ≤ n ∧ p.2.natAbs ≤ n

theorem vertex_box {a : Path} (ha : SAW 4 a) (i : ℕ) : Box 4 (vertex a i) := by
  unfold vertex
  by_cases hi : i < a.length
  · rw [List.getElem?_eq_getElem hi]
    have := ha.diamond _ (List.getElem_mem hi)
    change Box 4 a[i]
    unfold Box
    omega
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hi)]
    exact ⟨by decide, by decide⟩

theorem vertex_zero (a : Path) : vertex a 0 = tip a := by cases a <;> rfl

theorem tip_box {a : Path} (ha : SAW 4 a) : Box 4 (tip a) := by
  rw [← vertex_zero]
  exact vertex_box ha 0

theorem x_eq {a : Path} (ha : SAW 4 a) : (x a : ℤ) = (tip a).1 + 4 := by
  have h := (tip_box ha).1
  rw [x, vertex_zero, digit]
  omega

theorem y_eq {a : Path} (ha : SAW 4 a) : (y a : ℤ) = (tip a).2 + 4 := by
  have h := (tip_box ha).2
  rw [y, vertex_zero, digit]
  omega

theorem digits_le {a : Path} (ha : SAW 4 a) : x a ≤ 8 ∧ y a ≤ 8 := by
  have h₁ := x_eq ha
  have h₂ := y_eq ha
  have ⟨h₃,h₄⟩ := tip_box ha
  omega

/-- A half-walk remains in [-8,8]², so base 17 is injective. -/
def site (p : Point) := (p.1 + 8).toNat * 17 + (p.2 + 8).toNat

theorem site_inj {p q : Point} (hp : Box 8 p) (hq : Box 8 q) :
    site p = site q ↔ p = q := by
  unfold Box at *
  unfold site
  constructor
  · intro h
    apply Prod.ext <;> omega
  · rintro rfl
    rfl

theorem site_lt {p : Point} (hp : Box 8 p) : site p < 289 := by
  unfold Box at hp
  unfold site
  omega

theorem one_box {l : Pair} (hl : l ∈ pairs) (i : ℕ) : Box 8 (one l i) := by
  have h := vertex_box (mem_pairs.mp hl).1 i
  unfold one Box at *
  omega

theorem two_box {l : Pair} (hl : l ∈ pairs) (i : ℕ) : Box 8 (two l i) := by
  have h := tip_box (mem_pairs.mp hl).1
  have h' := vertex_box (mem_pairs.mp hl).2 i
  simp only [Box, two, Prod.fst_add, Prod.snd_add] at *
  omega

theorem site_one {l : Pair} (hl : l ∈ pairs) (i : ℕ) : site (one l i) = pt i l.1 + 72 := by
  have h := vertex_box (mem_pairs.mp hl).1 i
  unfold Box at h
  unfold site one pt digit
  omega

theorem site_two {l : Pair} (hl : l ∈ pairs) (i : ℕ) :
    site (two l i) = pt 0 l.1 + pt i l.2 := by
  have h := tip_box (mem_pairs.mp hl).1
  have h' := vertex_box (mem_pairs.mp hl).2 i
  simp only [site, two, pt, digit, vertex_zero, Box, Prod.fst_add, Prod.snd_add] at *
  omega

end Example
end MarbleWalk
