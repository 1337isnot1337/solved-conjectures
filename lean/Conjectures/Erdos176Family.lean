import Conjectures.Erdos176GridWords
import Conjectures.Erdos176Compact
import Conjectures.Erdos176Three
import Mathlib.Data.Fintype.BigOperators

/-!
# Words of tuples and incidence counts

On a block at level i we require the quotient by A_(i+2) to be
constant. Divisibility implies that all coordinates past i+2 are
constant. Specifying one letter then fixes the whole tail.
-/
namespace E176
noncomputable section
open Finset
open scoped Classical

structure Family where
  B : ℕ → ℕ
  D : ℕ → ℕ
  g : ∀ i, Grid (B i) (D i)
  capacity : ∀ i, 2 * (B i * (g (i+1)).A) < (Q (B i) (D i))^(D i)
  nested : ∀ i l, i+3 ≤ l → (g (i+2)).A ∣ (g l).H

namespace Family
variable (F : Family)

abbrev Tuple := (l : ℕ) → Label (F.D l)
abbrev Block (i : ℕ) := Fin (F.B i) → F.Tuple
def letter (n : ℤ) : F.Tuple := fun l => (F.g l).mark n
def word (i : ℕ) (a : ℤ) (d : ℕ) : F.Block i :=
  fun j => F.letter (pt a d j.val)
def flat (i : ℕ) (a : ℤ) (d : ℕ) : Prop :=
  ∀ j : Fin (F.B i), pt a d j.val / ((F.g (i+2)).A:ℤ) = a / ((F.g (i+2)).A:ℤ)
def Step (i d : ℕ) : Prop := (F.g i).A ≤ d ∧ d < (F.g (i+1)).A
def allowed (i : ℕ) (v : F.Block i) : Prop :=
  ∃ a d, F.Step i d ∧ F.flat i a d ∧ v = F.word i a d
abbrev Piece (i : ℕ) := {v : F.Block i // F.allowed i v}
abbrev Event := (i : ℕ) × F.Piece i

theorem sparse (e : F.Event) : Sparse e.2.val := by
  rcases e with ⟨i,⟨v,a,d,⟨ha,hd⟩,_,rfl⟩⟩
  have h : 2*(F.B i*d) < (F.g i).A*(Q (F.B i) (F.D i))^(F.D i) :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hd.le))
      ((F.capacity i).trans_le (Nat.le_mul_of_pos_left _ (F.g i).ha))
  exact fun j k l hj hk eq₁ eq₂ =>
    (F.g i).sparse_word a d ha h j k l hj hk (congrFun eq₁ i) (congrFun eq₂ i)

theorem fixed {i l : ℕ} (hl : i+3 ≤ l) (v : F.Piece i) (j k : Fin (F.B i)) :
    v.val j l = v.val k l := by
  rcases v with ⟨v,a,d,_,h,rfl⟩
  obtain ⟨t,ht⟩ := F.nested i l hl
  change (F.g l).mark (pt a d j.val) = (F.g l).mark (pt a d k.val)
  unfold Grid.mark Grid.idx
  rw [ht,Nat.cast_mul,← Int.ediv_ediv_of_nonneg (by positivity),
    ← Int.ediv_ediv_of_nonneg (by positivity),h j,h k]

def menu (i l : ℕ) := Classical.choose ((F.g l).words (F.B i))

theorem menu_card (i l : ℕ) :
    (F.menu i l).card ≤ Grid.size (F.B l) (F.B i) ^ (1452*F.D l^2) :=
  (Classical.choose_spec ((F.g l).words (F.B i))).1

def code {i : ℕ} (v : F.Piece i) : (l : Fin (i+3)) → ↥(F.menu i l.val) := by
  intro l
  refine ⟨fun j => v.val j l.val,?_⟩
  rcases v with ⟨v,a,d,_,_,rfl⟩
  exact (Classical.choose_spec ((F.g l.val).words (F.B i))).2 a d

theorem separate {i : ℕ} {x : F.Tuple} (v u : F.Piece i)
    (hv : ∃ j, v.val j = x) (hu : ∃ j, u.val j = x) (e : F.code v = F.code u) : v = u := by
  obtain ⟨j,hj⟩ := hv
  obtain ⟨k,hk⟩ := hu
  apply Subtype.ext
  funext r l
  by_cases h : l < i+3
  · exact congrFun (congrArg Subtype.val (congrFun e ⟨l,h⟩)) r
  rw [F.fixed (not_lt.mp h) v r j,F.fixed (not_lt.mp h) u r k,hj,hk]

def complexity (i : ℕ) :=
  ∏ l ∈ range (i+3), Grid.size (F.B l) (F.B i) ^ (1452*F.D l^2)

theorem incidence {i : ℕ} {x : F.Tuple} (K : Finset F.Event)
    (hl : ∀ e ∈ K, e.1 = i) (hx : ∀ e ∈ K, ∃ j, e.2.val j = x) :
    K.card ≤ F.complexity i := by
  have extract (e : K) : ∃ v : F.Piece i, e.val = ⟨i,v⟩ ∧ ∃ j, v.val j = x := by
    obtain ⟨⟨l,v⟩,h⟩ := e
    have el : l = i := hl _ h
    subst l
    exact ⟨v,rfl,hx _ h⟩
  choose f hf hg using extract
  have hi : Function.Injective (fun e => F.code (f e)) := by
    intro u v h
    have he := F.separate _ _ (hg u) (hg v) h
    exact Subtype.ext ((hf u).trans (by rw [he]; exact (hf v).symm))
  have hsize := Fintype.card_le_of_injective _ hi
  rw [Fintype.card_coe,Fintype.card_pi] at hsize
  unfold complexity
  rw [← Fin.prod_univ_eq_prod_range]
  refine hsize.trans (prod_le_prod fun l _ => ?_)
  rw [Fintype.card_coe]
  exact F.menu_card _ _

end Family
end
end E176
