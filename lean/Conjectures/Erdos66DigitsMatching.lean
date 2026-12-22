module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/DigitsMatching.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66DigitsLabels

/-! At a fixed ordinary integer sum, equal final labels force the same
path of carries and the same two word codes. The map to word pairs is
injective on each such class. -/

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Erdos66.Digit.Encoding
open Plane Remote

variable {m : Fin 16 → ℕ} {p : ℕ} [Fact p.Prime] {Q K H : ℕ}
    {x y : ℕ × ℕ} {E : Encoding m p}

def remPair (E : Encoding m p) (x : ℕ × ℕ) := (x.1%E.q,x.2%E.q)

def readPair (E : Encoding m p) (x : ℕ × ℕ) := E.reads (E.remPair x)

def bitPair (E : Encoding m p) (x : ℕ × ℕ) := E.path (E.remPair x)

def atDigit (E : Encoding m p) (Q : ℕ) (x : ℕ × ℕ) := x.1 ∈ E.D Q ∧ x.2 ∈ E.D Q

theorem atDigit.lo (h : E.atDigit Q x) : x.1 < Q := (E.mem_D.mp h.1).1
theorem atDigit.hi (h : E.atDigit Q x) : x.2 < Q := (E.mem_D.mp h.2).1

theorem remPair_sum (E : Encoding m p) (x : ℕ × ℕ) :
    ((E.remPair x).1+(E.remPair x).2)%E.q = (x.1+x.2)%E.q := by
  exact (Nat.add_mod x.1 x.2 E.q).symm

theorem atDigit.mem (h : E.atDigit Q x) :
    E.remPair x ∈ E.outer_pairs E.q ((x.1+x.2)%E.q) :=
  mem_outer_pairs.mpr ⟨⟨((E.mem_D_mod _ _).mp h.1).2,
    ((E.mem_D_mod _ _).mp h.2).2⟩,E.remPair_sum x⟩

theorem atDigit.branch (h : E.atDigit Q x) :
    E.readPair x ∈ E.branches ((x.1+x.2)%E.q) (E.bitPair x) := E.reads_mem h.mem

namespace Labeling
variable (Z : E.Labeling Q K H)

structure Same (x y : ℕ × ℕ) : Prop where
  src : E.atDigit Q x
  dst : E.atDigit Q y
  add : x.1+x.2 = y.1+y.2
  left : Z.tile.τ x.1 = Z.tile.τ y.1
  right : Z.tile.τ x.2 = Z.tile.τ y.2

variable {Z}

theorem Same.path (h : Z.Same x y) : E.bitPair x = E.bitPair y := by
  have h₁ := E.coinSum_bits (E.remPair_sum x)
  have h₂ := E.coinSum_bits (E.remPair_sum y)
  rw [h.add] at h₁
  exact E.unique_bits h₁ h₂ (Z.coins_eq h.src.lo h.dst.lo h.left)
    (Z.coins_eq h.src.hi h.dst.hi h.right)

theorem Same.code (h : Z.Same x y) :
    codes E.A E.shifts (E.readPair x) = codes E.A E.shifts (E.readPair y) :=
  Prod.ext (Z.letters_eq h.src.lo h.dst.lo h.left) (Z.letters_eq h.src.hi h.dst.hi h.right)

theorem Same.recover (h : Z.Same x y) (hr : E.readPair x = E.readPair y) : x = y :=
  Prod.ext (Z.recover h.src.lo h.dst.lo h.left (congrArg Prod.fst hr))
    (Z.recover h.src.hi h.dst.hi h.right (congrArg Prod.snd hr))

theorem Same.branch (h : Z.Same x y) :
    E.readPair x ∈ E.branches ((y.1+y.2)%E.q) (E.bitPair y) := by
  have hx := h.src.branch
  rwa [h.add,h.path] at hx

theorem Same.repeated (h : Z.Same y x) (hne : y ≠ x) :
    E.remPair x ∈ E.bad ((x.1+x.2)%E.q) := by
  refine mem_filter.mpr ⟨h.dst.mem,?_⟩
  exact mem_repeatedPairs.mpr ⟨h.dst.branch,E.readPair y,h.branch,mt h.recover hne,h.code⟩

variable (Z)

theorem weight_class {θ : ℝ} (hA : ∀ i, (E.A i).Good θ) (hf : PrefixShift E.shifts)
    (S : Finset (ℕ × ℕ)) (hs : ∀ x ∈ S, ∀ y ∈ S, Z.Same x y) : #S ≤ 2^16 := by
  rcases S.eq_empty_or_nonempty with he | ⟨y,hy⟩
  · simp [he]
  let t := (y.1+y.2)%E.q
  have H := wordPairs_weight hA hf (Nat.mod_lt t E.I_pos) (E.target t (E.bitPair y))
    (codes E.A E.shifts (E.readPair y))
  refine le_trans (card_le_card_of_injOn E.readPair ?_ ?_) H
  · intro x hx
    have h := hs x hx y hy
    exact mem_filter.mpr ⟨h.branch,h.code⟩
  · exact fun x hx y hy ↦ (hs x hx y hy).recover

theorem edge {θ : ℝ} (hA : ∀ i, (E.A i).Good θ) (hf : PrefixShift E.shifts)
    (t : ℕ) (e : Bool) (u v : Fin Q) :
    (Z.tile.table Z.tile).entry t false e u v ≤ 2^16 := by
  let A := Z.tile.table Z.tile
  have hmem {x : ℕ × ℕ} (hx : x ∈ (A.fiber u v).pairs t false e) :
      E.atDigit Q x ∧ x.1+x.2 = t+Q*e.toNat ∧ Z.tile.τ x.1 = u ∧ Z.tile.τ x.2 = v := by
    obtain ⟨⟨ha,hb⟩,hs⟩ := Block.mem_pairs.mp hx
    obtain ⟨ha,hu⟩ := (A.mem_fiber_left u v _).mp ha
    obtain ⟨hb,hv⟩ := (A.mem_fiber_right u v _).mp hb
    exact ⟨⟨ha,hb⟩,hs,hu,hv⟩
  refine Z.weight_class hA hf ((A.fiber u v).pairs t false e) ?_
  intro x hx y hy
  obtain ⟨hx,hx',hl,hr⟩ := hmem hx
  obtain ⟨hy,hy',hl',hr'⟩ := hmem hy
  exact ⟨hx,hy,hx'.trans hy'.symm,hl.trans hl'.symm,hr.trans hr'.symm⟩

end Labeling
end Erdos66.Digit.Encoding
