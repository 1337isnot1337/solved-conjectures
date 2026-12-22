import Conjectures.CompoundTraceBinaryDivision

/-! Euclid's algorithm on fixed-width Boolean words. Once the operands
are ordered, the remainder is less than half the larger operand. Its
bit length drops by at least one. -/

namespace CompoundTrace.RandomTape.Binary
open Encoding

def euclid (w : ℕ) : ℕ → List Bool → List Bool → Node
  | 0, x, _ => ⟨x,1⟩
  | k+1, x, y =>
    let z := cmp y (word w 0).bits true
    let r := if z.yes then (⟨x,1⟩ : Node) else
      let t := longDiv w y x
      let p := euclid w k y t.rem
      ⟨p.bits,t.work+p.work⟩
    ⟨r.bits,(w+1)+z.work+1+r.work⟩

def euclidCost (w k : ℕ) := 1+k*((w+1)+5*w+1+divisionCost w w)

variable {a b w : ℕ}

private theorem remainder_size (hp : 0 < b) (hb : b ≤ a) : (a%b).size < a.size := by
  have h1 := Nat.le_mul_of_pos_right b (Nat.div_pos hb hp)
  have h2 := Nat.mod_add_div a b
  have h3 := Nat.mod_lt a hp
  have h4 := Nat.lt_size_self a
  cases he : a.size with
  | zero => rw [he,pow_zero] at h4; omega
  | succ s =>
    rw [he,pow_succ] at h4
    exact Nat.lt_succ_of_le (Nat.size_le.mpr (by omega))

theorem euclid_spec (ha : a.size ≤ w) (hb : b.size ≤ w)
    (k : ℕ) (hk : a.size+b.size+(if a < b then 1 else 0) ≤ k) :
    let y := euclid w k (word w a).bits (word w b).bits
    y.bits = (word w (Nat.gcd a b)).bits ∧ y.work ≤ euclidCost w k := by
  induction k generalizing a b with
  | zero =>
    have : b = 0 := by
      have hz : b.size ≤ 0 := by omega
      rw [Nat.size_le,pow_zero] at hz
      omega
    simp [this,euclid,euclidCost]
  | succ k ih =>
    have hz : (0:ℕ).size ≤ w := by simp
    dsimp only [euclid]
    rw [cmp_word hb hz]
    unfold euclidCost
    rw [Nat.succ_mul k]
    rcases Nat.eq_zero_or_pos b with he|hp
    · subst b
      simp only [le_refl,decide_true,ite_true,Nat.gcd_zero_right]
      exact ⟨trivial,by omega⟩
    have ht := (Nat.size_le_size (Nat.mod_le a b)).trans ha
    have hu := Nat.mod_lt a hp
    have h : b.size + (a%b).size + (if b < a%b then 1 else 0) ≤ k := by
      have hh := Nat.size_le_size (Nat.mod_le a b)
      rw [ite_eq_right (not_lt.mpr hu.le)]
      rcases lt_or_ge a b with h|h
      · rw [ite_eq_left h] at hk
        omega
      have := remainder_size hp h
      omega
    obtain ⟨hr,hc⟩ := ih hb ht h
    obtain ⟨_,hm,hw⟩ := div_word ha hb hp
    have he : Nat.gcd a b = Nat.gcd b (a%b) := by
      rw [Nat.gcd_comm a b,Nat.gcd_rec b a,Nat.gcd_comm]
    unfold euclidCost at hc
    simp only [not_le.mpr hp,decide_false,Bool.false_eq_true,ite_false,hm,hr,he]
    exact ⟨trivial,by omega⟩

def common (w : ℕ) := euclid w (2*w+1)

theorem common_spec (ha : a.size ≤ w) (hb : b.size ≤ w) :
    let y := common w (word w a).bits (word w b).bits
    y.bits = (word w (Nat.gcd a b)).bits ∧ y.work ≤ euclidCost w (2*w+1) :=
  euclid_spec ha hb (2*w+1) (by split <;> omega)

end CompoundTrace.RandomTape.Binary
