import WildDensityStates

/-! # Allow up to h witnesses to a rooted triple -/

noncomputable section
namespace WildExchange.Double.Density
open Finset WildFour
open scoped Classical

variable {V C : Type*} (F : Factorization V C) (Q : Layout V)

def slots (i : Block) : Finset (Fin 3) :=
  univ.filter fun j => ∃ c, frozen F Q (i,j) c

theorem slot {p : Port} {c} (k : frozen F Q p c) : p.2 ∈ slots F Q p.1 :=
  mem_filter.mpr ⟨mem_univ _,c,k⟩

def limit (h : ℕ) := ∀ R : Layout V, R none = Q none → ∀ i, (slots F R i).card ≤ h

theorem three : limit F Q 3 :=
  fun R _ i => (card_le_univ (slots F R i)).trans (by decide)

def active (H E : Finset Block) :=
  (turn H E).filter fun p => p.1.2 ∈ slots F Q p.1.1

def bound (h k : ℕ) := if k = 2 then 0 else if k = 3 then 24*h else 6*h

variable {F Q} {P : Layout V} {g : Guard} {h : ℕ}

theorem active_cost (m : g ∈ marks F Q) (hi : number F Q ≤ 4)
    (cap : limit F P h) (root : Q none = P none) :
    (active F Q (zone g) (locked F Q \ zone g)).card ≤ bound h (number F Q) := by
  let H := zone g
  let E := locked F Q \ H
  let A := band E (slots F Q)
  let B := fun p : Port => if E.card = 2 then ports (E.erase p.1) else available H p
  have sub : active F Q H E ⊆ band A B := by
    rintro ⟨⟨i,a⟩,v⟩ hk
    obtain ⟨k,on⟩ := mem_filter.mp hk
    obtain ⟨u,f⟩ := mem_filter.mp k
    obtain ⟨_,b,d,z⟩ := bridge_iff.mp u
    change E ⊆ {i,v.1} at z
    change i ≠ v.1 at d
    refine member.mpr ⟨member.mpr ⟨f,on⟩,?_⟩
    unfold B
    split
    next e =>
      have eq := eq_of_subset_of_card_le z ((card_pair d).le.trans e.ge)
      exact (at_port _ _).mpr (mem_erase.mpr ⟨Ne.symm d,by rw [eq]; simp⟩)
    exact available_iff.mpr ⟨b,d⟩
  have small : A.card ≤ E.card*h := by
    rw [show A = band E (slots F Q) from rfl,size,← Nat.nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun i _ => cap Q root i
  obtain ⟨sz,cover⟩ := marked m
  have val : ∀ p ∈ A, (B p).card = if E.card = 2 then 3 else 24 := by
    rintro ⟨i,a⟩ r
    have z : i ∈ E := (member.mp r).1
    unfold B
    split
    next e =>
      change (ports (E.erase i)).card = 3
      rw [positions,card_erase_of_mem z,e]
    exact room_count sz (mem_sdiff.mp z).2
  have cnt := card_sdiff_add_card_eq_card cover
  change E.card + H.card = number F Q at cnt
  change H.card = 2 at sz
  apply (card_le_card sub).trans
  rw [size,sum_congr rfl val,sum_const,Nat.nsmul_eq_mul]
  have reduced : E.card = 0 ∨ E.card = 1 ∨ E.card = 2 := by omega
  rcases reduced with e|e|e
  · rw [e,zero_mul] at small
    rw [Nat.eq_zero_of_le_zero small,zero_mul]
    exact Nat.zero_le _
  · rw [e,one_mul] at small
    simp [bound,e,show number F Q = 3 by omega]
    omega
  rw [e] at small
  simp [bound,e,show number F Q = 4 by omega]
  omega

end WildExchange.Double.Density
