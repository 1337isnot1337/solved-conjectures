import Conjectures.SquareBracketWalk
import Conjectures.SquareBracketReflect

/-! A closure point with the three reflection properties used in the oscillation argument. -/

namespace SquareBracket
open Cardinal Set
open scoped Classical
noncomputable section

variable {K I : Type} [LinearOrder K]
  [LinearOrder I]

lemma listBound {x₀ : K} {L : List K} (h : ∀ x ∈ L, x < x₀)
    {z : K} (hz : z < x₀) : ∃ y < x₀, z ≤ y ∧ ∀ x ∈ L, x ≤ y := by
  induction L with
  | nil => exact ⟨z,hz,le_rfl,by simp⟩
  | cons a L ih =>
    obtain ⟨y,hy,hz',hL⟩ := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    refine ⟨max y a,max_lt hy (h _ List.mem_cons_self),hz'.trans (le_max_left _ _),?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with h'|h'
    · exact h'.trans_le (le_max_right _ _)
    · exact (hL x h').trans (le_max_left _ _)

lemma listWeak [OrderBot K] (L : List K) : ∃ y, ∀ x ∈ L, x ≤ y := by
  induction L with
  | nil => exact ⟨⊥,by simp⟩
  | cons a L ih =>
    obtain ⟨y,h⟩ := ih
    exact ⟨max a y,by simp; exact fun x hx => Or.inr (h x hx)⟩

section
omit [LinearOrder K]
lemma val_eq {α : Type} {u v : K → α} {L : List K} (h : L.map u = L.map v) :
    ∀ x ∈ L, u x = v x := List.map_inj_left.mp h

def Target (S : Set K) (l : ℕ) (L : List K) : Prop :=
  ∃ u v z, L = u ++ z :: v ∧ u.length = l ∧ z ∈ S

lemma Target.append {S : Set K} {l : ℕ} {L : List K} (h : Target S l L) (R : List K) :
    Target S l (L ++ R) := by
  obtain ⟨u,v,z,rfl,e,hz⟩ := h
  exact ⟨u,v++R,z,by simp,e,hz⟩

lemma Target.endpt {S : Set K} {l : ℕ} {L : List K} {x : K} (h : Target S l (L ++ [x]))
    (R : List K) : Target S l (L ++ x :: R) := by
  simpa using h.append R

end

namespace Frame
variable [OrderBot I] [WellFoundedLT I] [WellFoundedLT K] (d : Frame I K)

def vals (a : K) (L : List K) := L.map (d.rank a)

def liftTest (A : Set K) : Test I K :=
  fun _ g L u _ i _ => {z | ∃ a ∈ A, z ≤ a ∧ d.vals a L = u ∧
    ∀ x, g < x → x < z → i < d.rank a x}

def pickTest (A : Set K) : Test I K :=
  fun x _ L u _ _ _ => {a ∈ A | x < a ∧ d.vals a L = u}

def repeatTest (A S : Set K) : Test I K :=
  fun y g L u v _ l => {z | ∃ a ∈ A, ∃ b ∈ A,
    z < a ∧ z < b ∧ d.vals a L = u ∧ d.vals b L = v ∧ d.lows z b = L ∧
    Target S l (d.tr z b ++ [z]) ∧
    (∀ x, y < x → x < z → g ≤ d.low x z) ∧
    ∀ x, g ≤ x → x < z → d.rank a x = d.rank b x}

structure Nice (A S : Set K) (δ : K) : Prop where
  tall : Tall I δ
  pick : Reflects (d.pickTest A) δ
  grow : Reflects (d.repeatTest A S) δ
  many : ∀ x < δ, ∃ y < δ, x < y ∧ Tall I y ∧ Reflects (d.liftTest A) y

variable [OrderBot K]
theorem nice_exists {S : Set K} (hs : Often I S) (A : Set K) :
    ∃ δ ∈ S, d.Nice A S δ := by
  obtain ⟨f,hf⟩ := d.reflector (d.pickTest A)
  obtain ⟨g,hg⟩ := d.reflector (d.repeatTest A S)
  obtain ⟨k,hk⟩ := d.many_closed (d.liftTest A)
  obtain ⟨δ,hδ,ht,h⟩ := hs (fun x => max (f x) (max (g x) (k x)))
  have aux : ∀ x < δ, f x < δ ∧ g x < δ ∧ k x < δ := by
    intro x hx
    simpa only [max_lt_iff] using h x hx
  exact ⟨δ,hδ,ht,hf δ (fun x hx => (aux x hx).1),hg δ (fun x hx => (aux x hx).2.1),
    hk δ (fun x hx => (aux x hx).2.2)⟩

end Frame

end
end SquareBracket
