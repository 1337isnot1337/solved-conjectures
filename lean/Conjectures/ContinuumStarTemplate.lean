import Conjectures.ContinuumStarChoices
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Tactic.Linarith

/-!
A template with no countable coloring. A directed step shifts the
interlacing window by s or s+1 positions. An odd closed walk of at most
2s−1 steps cannot cancel the accumulated shift.
-/
namespace ContinuumStar
noncomputable section

universe u
abbrev V (C : Type u) := X C × P C
variable {C : Type u}

def span (s : ℕ) := (2*s+1)*(s+1)

def Rising (s : ℕ) (x : X C) : Prop :=
  ∀ i j, i < j → j ≤ span s → Below (x i) (x j)

structure Link (s : ℕ) (x y : X C) : Prop where
  left : Rising s x
  right : Rising s y
  start : Below (x 0) (y 0)
  lo : ∀ i ≤ span s, Below (x (i+s)) (y i)
  hi : ∀ i ≤ span s, Below (y i) (x (i+(s+1)))

theorem Link.asymm {s : ℕ} {x y : X C} (h : Link s x y) : ¬ Link s y x :=
  fun g => (h.start.trans g.start).ne rfl

theorem monochrome (s : ℕ) (c : X C → C) : ∃ x y, Link s x y ∧ c x = c y := by
  obtain ⟨x,he,ho⟩ := weave (span s+s+2) s c
  refine ⟨x false,x true,?_, he⟩
  refine ⟨fun i j hi hj => ?_, fun i j hi hj => ?_, ?_, fun i hi => ?_, fun i hi => ?_⟩
  · exact ho _ _ _ _ (by omega) (by omega) (by simp [slot]; omega)
  · exact ho _ _ _ _ (by omega) (by omega) (by simp [slot]; omega)
  · exact ho _ _ _ _ (by omega) (by omega) (by simp [slot])
  · exact ho _ _ _ _ (by omega) (by omega) (by simp [slot])
  exact ho _ _ _ _ (by omega) (by omega) (by simp [slot]; omega)

def graph (C : Type u) (s : ℕ) : SimpleGraph (V C) where
  Adj x y := Link s x.1 y.1 ∨ Link s y.1 x.1
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨fun _ h => by rcases h with h|h <;> exact h.start.ne rfl⟩

private def Weak (x y : P C) := x = y ∨ Below x y

private theorem before {x y z : P C} (h : Below x y) (g : Weak y z) : Weak x z := by
  rcases g with rfl|g
  · exact Or.inr h
  exact Or.inr (h.trans g)

private theorem after {x y z : P C} (h : Weak x y) (g : Below y z) : Weak x z := by
  rcases h with rfl|h
  · exact Or.inr g
  exact Or.inr (h.trans g)

private theorem impossible {x y : P C} (h : Weak x y) (g : Below y x) : False := by
  rcases h with rfl|h
  · exact g.ne rfl
  exact (h.trans g).ne rfl

variable {s : ℕ} {x y : V C}

private theorem shifts (p : (graph C s).Walk x y) :
    ∃ a b : ℕ, a+b = p.length ∧ ∀ i, i+p.length*(s+1) ≤ span s →
      Weak (x.1 (i+a*s)) (y.1 (i+b*(s+1))) ∧
      Weak (y.1 (i+b*s)) (x.1 (i+a*(s+1))) := by
  induction p with
  | nil => exact ⟨0,0,rfl,fun i _ => by simp only [zero_mul,add_zero]; exact ⟨.inl rfl,.inl rfl⟩⟩
  | @cons x y z h p ih =>
    obtain ⟨a,b,hab,hw⟩ := ih
    have ha : a*(s+1) ≤ p.length*(s+1) := Nat.mul_le_mul_right _ (by omega)
    have has : a*s ≤ a*(s+1) := Nat.mul_le_mul_left _ (by omega)
    rw [SimpleGraph.Walk.length_cons]
    rcases h with h|h
    · refine ⟨a+1,b,by omega,fun i hi => ?_⟩
      rw [Nat.add_mul, one_mul] at hi
      obtain ⟨hx,hy⟩ := hw i (by omega)
      rw [Nat.add_mul a 1 s, Nat.add_mul a 1 (s+1), one_mul, one_mul, ← add_assoc, ← add_assoc]
      exact ⟨before (h.lo _ (by omega)) hx, after hy (h.hi _ (by omega))⟩
    refine ⟨a,b+1,by omega,fun i hi => ?_⟩
    rw [Nat.add_mul, one_mul] at hi
    have hx := (hw (i+(s+1)) (by omega)).1
    have hy := (hw (i+s) (by omega)).2
    have hl := before (h.hi (i+a*s) (by omega)) (z:=z.1 (i+(s+1)+b*(s+1)))
      (by rwa [add_right_comm i (a*s) (s+1)])
    rw [add_right_comm i s (a*(s+1))] at hy
    have hr := after hy (h.lo (i+a*(s+1)) (by omega))
    constructor
    · rw [show i+(b+1)*(s+1) = i+(s+1)+b*(s+1) by rw [Nat.add_mul,one_mul]; omega]
      exact hl
    rw [show i+(b+1)*s = i+s+b*s by rw [Nat.add_mul,one_mul]; omega]
    exact hr

theorem no_odd_walk (p : (graph C s).Walk x x) {k : ℕ} (hk : k < s) :
    p.length ≠ 2*k+1 := by
  intro he
  obtain ⟨a,b,hab,hw⟩ := shifts p
  have hn : p.length*(s+1) ≤ span s := Nat.mul_le_mul_right _ (by omega)
  obtain ⟨h1,h2⟩ := hw 0 (by omega)
  simp only [zero_add] at h1 h2
  have rise : Rising s x.1 := by
    cases p with
    | nil => simp at he
    | cons h _ => rcases h with h|h; exact h.left; exact h.right
  have step (a b : ℕ) (h : a+b = p.length) (hb : b < a)
      (w : Weak (x.1 (a*s)) (x.1 (b*(s+1)))) : False := by
    have hlt : b*(s+1) < a*s := by
      have hs := Nat.mul_le_mul_right s (show b+1 ≤ a by omega)
      rw [Nat.add_mul,one_mul] at hs
      rw [Nat.mul_add,mul_one]
      omega
    have hu : a*s ≤ span s := (Nat.mul_le_mul (by omega : a ≤ p.length)
      (by omega : s ≤ s+1)).trans hn
    exact impossible w (rise _ _ hlt hu)
  rcases (show b < a ∨ a < b by omega) with h|h
  · exact step a b hab h h1
  exact step b a (by omega) h h2

end
end ContinuumStar
