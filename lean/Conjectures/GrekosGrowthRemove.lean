import Conjectures.GrekosGrowthTarget

/-! A high target is covered with h terms while the mark is present,
or k terms without it. At the forced multiple N every shorter
representation would give a forbidden complete row. -/

namespace GrekosOrderGrowth
open Finset
open scoped Classical
noncomputable section

variable {P S T : Set ℕ} {h k m R b H N : ℕ}

namespace GapRows.Correct

variable {a : Scheme (Fin m ⊕ Fin m)}
    (c : Correct a P S h k b) (d : Device a P T m R (k-1) H N)
include c d

theorem omission (hh : 3 ≤ h) (h0 : 0 ∈ S) (hs : P ⊆ S) (hu : k ≤ 2*h-2) :
    ¬ Rep ({x | x < H ∧ x ∈ S} ∪ T) (k-1) N := by
  rintro ⟨x,hx,e⟩
  have allowed (j) : x j < H ∨ x j ∈ T :=
    (hx j).imp (fun p => p.1) id
  have mem (j) : x j ∈ S := (hx j).elim (fun p => p.2) (fun p => hs (d.sub p).2)
  obtain ⟨i,f,hf⟩ := d.force x allowed e
  have hl : a.len i ≤ k-1 := by simpa using Fintype.card_le_of_embedding f
  exact c.forbidden i hl (complement_of_row mem e d.target f hf h0 (by
    have := (c.lengths i).1
    omega))

theorem cover_base (hh : 3 ≤ h) (hm : 0 < m) (hb : b ≤ R) (n : ℕ) (hn : H ≤ n) :
    Rep (insert b T) h n := by
  let y : Fin m := ⟨n % m,Nat.mod_lt _ hm⟩
  have hy : y.val ≡ n [MOD m] := Nat.mod_modEq n m
  rcases c.first y with ⟨l,t⟩ | ⟨l,t⟩
  · have r := d.cover (.inl y) n hn 0 (Nat.zero_le _) (by
      rw [add_zero]
      exact t.trans hy)
    rw [l,Nat.sub_zero] at r
    exact r.map_set (Set.subset_insert _ _)
  have r := d.cover (.inl y) n hn b hb (t.trans hy)
  have h₁ : b ≤ n := hb.trans (d.high.le.trans hn)
  have e := GapRows.add_term (r.map_set (Set.subset_insert b T)) (Set.mem_insert b T)
  rw [l,Nat.sub_add_cancel (by omega),Nat.add_sub_of_le h₁] at e
  exact e

theorem cover_extra (hm : 0 < m) (n : ℕ) (hn : H ≤ n) : Rep T k n := by
  let y : Fin m := ⟨n % m,Nat.mod_lt _ hm⟩
  obtain ⟨l,t⟩ := c.second y
  have r := d.cover (.inr y) n hn 0 (Nat.zero_le _) (by
    rw [add_zero]
    exact t.trans (Nat.mod_modEq n m))
  rwa [l,Nat.sub_zero] at r

theorem gap (hh : 3 ≤ h) (op : Ordinary P h m) (hs : P ⊆ S)
    (hu : k ≤ 2*h-2) (hb : b ≤ R) : Gap P S T h k m R b H N :=
  ⟨d.high,d.last,d.target,d.sub,c.cover_base d hh op.pos hb,c.cover_extra d op.pos,
    c.omission d hh (hs op.zero) hs hu⟩

end GapRows.Correct
end
end GrekosOrderGrowth
