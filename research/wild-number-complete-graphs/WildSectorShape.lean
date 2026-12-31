import WildSectorFlags

/-!
# The three alternatives on a sector

Sector zero is the three origins with the root. The other
five sectors are triangular prisms on opposite offsets. The
six choices for one matching are independent of one another.
-/

namespace WildExchange.Sectors
open WildFour Cyclic Pairs

abbrev Radius := Fin 6
abbrev Choices := Radius → Layer
abbrev Marks := Point → ℕ

def radius (v : Vector3) : Point → Radius
  | none => 0
  | some (i,k) =>
    let u := (i-get v k).val
    ⟨min u (11-u),by omega⟩

def column (v : Vector3) (f : Choices) (x : Point) :=
  basic (f (radius v x)) v x

private def offset (d : Radius) : Block := ⟨d.val,by omega⟩

private def atPoint (v : Vector3) (x : Block) (k : Layer) : Point :=
  some (get v k + x,k)

private theorem location : ∀ (v : Block) (d : Radius),
    min ((v + offset d) - v).val (11-((v + offset d) - v).val) = d.val ∧
    min ((v + -offset d) - v).val (11-((v + -offset d) - v).val) = d.val := by
  decide +kernel

private theorem plus (v : Vector3) (d : Radius) (k : Layer) :
    radius v (atPoint v (offset d) k) = d :=
  Fin.ext (location _ _).1

private theorem minus (v : Vector3) (d : Radius) (k : Layer) :
    radius v (atPoint v (-offset d) k) = d :=
  Fin.ext (location _ _).2

private def home (v : Vector3) (d : Radius) (j : Layer) :=
  if d = 0 then none else atPoint v (-offset d) j

private theorem diagonal (v : Vector3) (d : Radius) (f : Choices) :
    column v f (atPoint v (offset d) (f d)) = home v d (f d) := by
  rw [column, plus]
  have calc1 : ∀ (a : Block) (k : Radius), a + offset k = a ↔ k = 0 := by decide +kernel
  have calc2 : ∀ (a b : Block), reflect a (a+b) = a + -b := by decide +kernel
  simp only [home,atPoint,basic,ite_true,calc1,calc2]

private theorem across (v : Vector3) (d : Radius) (f : Choices) (x : Block)
    (r : radius v (atPoint v x (f d + 1)) = d) :
    column v f (atPoint v x (f d+1)) = atPoint v x (f d+2) := by
  rw [column,r]
  have neq : ∀ j : Layer, j + 1 ≠ j := by decide
  have next : ∀ j : Layer, 2*j-(j+1) = j+2 := by decide
  have sum : ∀ a b c : Block, a+b-a+c = c+b := by decide +kernel
  simp only [atPoint,basic,ite_eq_right (neq _),next,sum]

private def same (g : Marks) (x y : Point) := width ^^^ (g x ^^^ g y)

def sector (g : Marks) (v : Vector3) (d : Radius) (j : Layer) :=
  let link := fun x => same g (atPoint v x (j+1)) (atPoint v x (j+2))
  let a := offset d
  same g (atPoint v a j) (home v d j) &&& link a &&& link (-a)

theorem sector_bit (g : Marks) (v : Vector3) (f : Choices) (i : Fin 2048)
    (eq : ∀ x, (g x).testBit i.val = (g (column v f x)).testBit i.val)
    (d : Radius) : (sector g v d (f d)).testBit i.val = true := by
  have h (x y : Point) (e : column v f x = y) :
      (same g x y).testBit i.val = true := by
    rw [same,Nat.testBit_xor,Nat.testBit_xor,eq x,e,width_bit,decide_eq_true i.isLt]
    simp
  rw [sector,Nat.testBit_and,Nat.testBit_and,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨h _ _ (diagonal v d f),h _ _ (across v d f _ (plus _ _ _))⟩,
    h _ _ (across v d f _ (minus _ _ _))⟩

end WildExchange.Sectors
