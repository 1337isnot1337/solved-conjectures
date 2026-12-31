import WildColumnAffine

/-! # Reversing the cyclic order of the teams -/

namespace WildExchange.Pairs
open Cyclic
open Fin.CommRing

def sign (b : Bool) (j : Layer) := if b then -j else j

theorem twice (b : Bool) (j : Layer) : sign b (sign b j) = j := by
  cases b <;> simp [sign]

def face (b : Bool) : Equiv.Perm Point :=
  Equiv.optionCongr (Equiv.prodCongr (Equiv.refl Block) (⟨sign b,sign b,twice b,twice b⟩ :
    Equiv.Perm Layer))

theorem face_some (b i k) : face b (some (i,k)) = some (i,sign b k) := rfl

theorem undo_face (b : Bool) : (face b).symm = face b := rfl

def flipVector (b : Bool) (v : Vector3) := tab fun k => get v (sign b k)

private theorem flip_basic (b : Bool) (j : Layer) (v : Vector3) (p : Point) :
    face b (basic j v (face b p)) = basic (sign b j) (flipVector b v) p := by
  have equiv : ∀ k j, sign b k = j ↔ k = sign b j := by
    intro k l
    constructor
    · intro e
      rw [← e,twice]
    intro e
    rw [e,twice]
  have key : ∀ i k, sign b (2*i-k) = 2*sign b i-sign b k := by
    intro i k
    cases b <;> simp [sign]
    ring
  have root : face b none = none := rfl
  rcases p with _|⟨i,k⟩
  · simp only [root,basic,face_some,flipVector,at_tab,twice]
  simp only [face_some,basic,flipVector,at_tab,twice,equiv,key]
  split_ifs <;> simp only [root,face_some,key,twice]

private theorem flip_switch (b : Bool) (j l : Layer) (v : Vector3) (d : Block) (p : Point) :
    face b (switch j l v d (face b p)) =
      switch (sign b j) (sign b l) (flipVector b v) d p := by
  rcases p with _|⟨i,k⟩
  · exact flip_basic b j v none
  rw [face_some,switch,switch]
  have eq : get (flipVector b v) k = get v (sign b k) := at_tab _ _
  rw [eq]
  split <;> rw [← face_some,flip_basic]

def asKind : Bool → Kind → Kind
  | false,r => r
  | true,.forward => .backward
  | true,.backward => .forward
  | true,.plain => .plain

def home : Bool → Kind → Layer → Layer
  | false,_,j => j
  | true,.plain,j => -j
  | true,_,j => -(j+1)

def rotate (b : Bool) (t : Trial) : Trial := (t.1,flipVector b t.2)

theorem flip_partner (b : Bool) (r : Kind) (j : Layer) (t : Trial) :
    (fun p => (face b).symm (partner r j t (face b p))) =
      partner (asKind b r) (home b r j) (rotate b t) := by
  have e : -(j+1)+1 = -j := by ring
  funext p
  cases b <;> cases r <;>
    simp only [undo_face,partner,flip_basic,flip_switch,asKind,home,rotate,
      sign,Bool.false_eq_true,ite_false,ite_true,e]

abbrev Choice := Bool × Layer × Change
def transform (x : Choice) := (rename x.2.1 x.2.2).trans (face x.1)
def applyAt (x : Choice) := template.trans (transform x)

end WildExchange.Pairs
