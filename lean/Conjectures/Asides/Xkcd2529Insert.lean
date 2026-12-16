import Conjectures.Asides.Xkcd2529Tower
import Mathlib.Data.Fintype.Prod

/-! # Inserting and recovering a single detour -/

namespace MarbleWalk.Detour

def before (s : Kind) (x y d : ℤ) (a b : Path) (f : Bool) :=
  plug a b (left s x y d) (right s x y d) f (middle s x y d)

def after (s : Kind) (x y d : ℤ) (a b : Path) (f : Bool) (r : ℕ) :=
  plug a b (left s x y d) (right s x y d) f (body s x y d r)

theorem insert_ok {n r : ℕ} {s : Kind} {x y d : ℤ} {a b : Path} {f : Bool}
    (hw : SAW n (before s x y d a b f)) (hd : Sign d)
    (h₁ : Ceil (before s x y d a b f) x y)
    (h₂ : Ceil (before s x y d a b f) (x+d) (y+delta s)) :
    SAW (n + 2*(r+2)) (after s x y d a b f r) := by
  refine replace hw (body_chain s x y d r hd) (body_nodup s x y d r hd) ?_
    (body_length s x y d r)
  intro p hp hw'
  rcases body_mem hp with ⟨e,h,_⟩|⟨e,h,_⟩
  · exact h.not_ge (h₁ p hw' e)
  · exact h.not_ge (h₂ p hw' e)

/-- An insertion in a low-scoring walk creates a long run at x.
Any long run in the output lies in one of the two new columns. -/
theorem locate {r : ℕ} {s : Kind} {x y d : ℤ} {a b : Path} {f : Bool}
    (low : ∀ z, ¬ Tall (r+1) z (before s x y d a b f)) :
    Tall (r+1) x (after s x y d a b f r) ∧
      ∀ z, Tall (r+1) z (after s x y d a b f r) → z = x ∨ z = x+d := by
  refine ⟨(tall_orient f (body_tall _ _ _ _ _)).lift (segment_in_plug _ _ _ _ _ _), ?_⟩
  intro z hz
  have h := low z
  rw [before,plug_eq] at h
  rw [after,plug_eq] at hz
  have hn : orient f (body s x y d r) ≠ [] := by
    cases f <;> simp [orient,body_ne_nil]
  obtain ⟨p,hp,rfl⟩ := Tall.touches hn hz h
  rcases body_mem (mem_orient.mp hp) with hp|hp
  · exact Or.inl hp.1
  · exact Or.inr hp.1

theorem recover_height {r : ℕ} {s : Kind} {x y d : ℤ} {a b : Path} {f : Bool}
    (h : Ceil (before s x y d a b f) x y) :
    Top (after s x y d a b f r) x (peak s y r) := by
  constructor
  · rw [after,mem_plug]
    exact Or.inr (Or.inr (Or.inl (body_high _ _ _ _ _)))
  · intro p hp he
    by_cases hb : p ∈ body s x y d r
    · exact (body_mem hb).elim (fun e => e.2.2) (fun e => e.2.2)
    · have hw : p ∈ before s x y d a b f := by
        rw [after,mem_plug] at hp
        rw [before,mem_plug]
        tauto
      exact (h p hw he).trans (by unfold peak; omega)

abbrev Code := Kind × ℤ × Bool × Bool
def codes : Finset Code :=
  ({.flat,.stair,.wrap} : Finset Kind) ×ˢ ({1,-1} : Finset ℤ) ×ˢ
    (Finset.univ : Finset Bool) ×ˢ (Finset.univ : Finset Bool)

theorem codes_card : codes.card = 24 := by decide +kernel

def base (z d : ℤ) (shifted : Bool) := if shifted then z+d else z

def Insert (r : ℕ) (w : Path) (z : ℤ) (s : Kind) (d : ℤ) (f shifted : Bool) (v : Path) : Prop :=
  let x := base z d shifted
  ∃ y a b, Ceil w x y ∧ w = before s x y d a b f ∧ v = after s x y d a b f r

theorem can_insert {w : Path} {n : ℕ} (hw : SAW n w) (r : ℕ)
    {z : ℤ} (hz : ∃ p ∈ w, p.1 = z) (free : ∀ x : ℤ, (x-z).natAbs ≤ 2 → Free w x) :
    ∃ v ∈ space (n + 2*(r+2)), ∃ t ∈ codes, Insert r w z t.1 t.2.1 t.2.2.1 t.2.2.2 v := by
  obtain ⟨s,d,x,y,hd,hx,h₁,h₂,ho⟩ := exposed hw z hz free
  obtain ⟨a,b,f,he⟩ := Occurs.place ho
  have ew : w = before s x y d a b f := he
  obtain ⟨b₀,rfl⟩ : ∃ g, x = base z d g := by
    rcases hx with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  subst w
  refine ⟨_, mem_space.mpr (insert_ok hw hd h₁ h₂), (s,d,f,b₀), ?_, y,a,b,h₁,rfl,rfl⟩
  cases s <;> simp [codes, Sign] at hd ⊢ <;> exact hd

/-- Only 24 codes are needed. With the code and output known, the long
columns recover the horizontal position, the peak recovers the height,
and simplicity recovers the unique occurrence of the replacement. -/
theorem recover {w w' v : Path} {z z' d : ℤ} {s : Kind} {f g : Bool} {r : ℕ}
    (low : ∀ t, ¬Tall (r+1) t w) (low' : ∀ t, ¬Tall (r+1) t w') (hv : v.Nodup)
    (hw : Insert r w z s d f g v) (hw' : Insert r w' z' s d f g v) :
    w = w' ∧ z = z' := by
  obtain ⟨y,a,b,h₁,rfl,rfl⟩ := hw
  obtain ⟨y',a',b',h₂,rfl,e⟩ := hw'
  have ha := locate low
  have hb := locate low'
  rw [← e] at hb
  have coloc : base z d g = base z' d g := by
    have h := ha.2 _ hb.1
    have h' := hb.2 _ ha.1
    omega
  have ez : z = z' := by cases g <;> simpa [base] using coloc
  subst z'
  have ta := recover_height (r := r) h₁
  have tb := recover_height (r := r) h₂
  rw [← e] at tb
  have ey : y = y' := by
    have h := ta.2 _ tb.1 rfl
    have h' := tb.2 _ ta.1 rfl
    change peak s y' r ≤ peak s y r at h
    change peak s y r ≤ peak s y' r at h'
    unfold peak at h h'
    omega
  subst y'
  obtain ⟨rfl,rfl⟩ := plug_unique hv e
  exact ⟨rfl,rfl⟩

end MarbleWalk.Detour
