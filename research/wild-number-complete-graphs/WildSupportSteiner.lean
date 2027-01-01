import WildSupportSquares

/-!
# Steiner support and changes of matching colours

Index colours by their mates at the root if necessary. We allow an
arbitrary set of changed colours. Entirely changed old blocks give
a correction to both the distinct and the singly labelled counts.
-/

namespace WildFour.Factorization.Rooted.Design
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype V] [Fintype C] [DecidableEq C]
  (F : Factorization V C) (z : V)

/-- At the minimum support size every block is triply labelled. -/
theorem all_three (nv : Fintype.card V = 34) :
    (blocks F z).card = 176 ↔ ∀ T ∈ blocks F z, wt F z T = 3 := by
  rw [← sum_eq_sum_iff_of_le (s := blocks F z) (fun T ht => wt_le F z (mem_filter.mp ht).1),
    labels F z nv, sum_const_nat (fun _ _ => rfl)]
  omega

/-- The support is a Steiner triple system precisely at the lower endpoint. -/
theorem steiner_iff (nv : Fintype.card V = 34) :
    (blocks F z).card = 176 ↔
      ∀ P ∈ (pool z).powersetCard 2, (through F z P).card = 1 := by
  constructor
  · intro h P hp
    have eq := pair_labels F z hp
    rw [sum_const_nat (s := through F z P)
      (fun T ht => (all_three F z nv).mp h T (mem_filter.mp ht).1)] at eq
    omega
  intro h
  have eq := incidences F z 2 (fun _ => 1)
  simp only [sum_const, Nat.nsmul_eq_mul, mul_one] at eq
  rw [sum_const_nat h,card_powersetCard,size z nv,show Nat.choose 33 2 = 528 by decide,
    show Nat.choose 3 2 = 3 by decide] at eq
  omega

/-- Count the old blocks all three of whose labels belong to S. -/
def fullyChanged (S : Finset C) :=
  ((blocks F z).filter fun T => (S ∩ F.doubles (insert z T)).card = 3).card

private theorem changed_labels (nv : Fintype.card V = 34) (old : (blocks F z).card = 176)
    (S : Finset C) :
    (∑ T ∈ blocks F z, (S ∩ F.doubles (insert z T)).card) ≤ 16 * S.card := by
  have row (c : C) (_ : c ∈ S) :
      ((blocks F z).filter fun T => c ∈ F.doubles (insert z T)).card ≤ 16 := by
    have hx : F.mate c z ∈ pool z := mem_erase.mpr ⟨F.ne c z,mem_univ _⟩
    have eq := point_labels F z nv hx
    rw [sum_const_nat (s := through F z {F.mate c z})
      (fun T ht => (all_three F z nv).mp old T (mem_filter.mp ht).1)] at eq
    refine (card_le_card (t := through F z {F.mate c z}) ?_).trans (by omega)
    intro T ht
    obtain ⟨hT,hc⟩ := mem_filter.mp ht
    have hh := (closes F z (mem_filter.mp hT).1 c).mp hc z (mem_insert_self ..)
    exact mem_filter.mpr ⟨hT,singleton_subset_iff.mpr
      ((mem_insert.mp hh).resolve_left (F.ne c z))⟩
  have h := sum_le_sum row
  rw [sum_const_nat (fun _ _ => rfl),Nat.mul_comm] at h
  simp_rw [card_filter] at h
  rw [sum_comm] at h
  exact (sum_congr rfl fun _ _ => by rw [← card_filter,filter_mem_eq_inter]).le.trans h

variable (G : Factorization V C)

omit [DecidableEq C] in
private theorem transfer_sum (f : ℕ → ℕ) (zero : f 0 = 0) :
    (∑ T ∈ blocks F z, f (wt G z T)) ≤ ∑ T ∈ blocks G z, f (wt G z T) := by
  change _ ≤ ∑ T ∈ faces G z (pool z), f (wt G z T)
  rw [faces,sum_filter_of_ne (fun _ _ ne => Nat.pos_of_ne_zero
    (fun eq => ne ((congrArg f eq).trans zero)))]
  exact sum_le_sum_of_subset (filter_subset ..)

/-- Let b count the old blocks with three changed colours. Any old block
with at least two unchanged colours stays multiply labelled. A block with
fewer unchanged colours consumes a pair of changed colours, or three
pairs if it contributes to b. -/
theorem redraw (nv : Fintype.card V = 34) (old : (blocks F z).card = 176)
    (S : Finset C) (keep : ∀ c ∉ S, G.mate c = F.mate c) :
    let b := fullyChanged F z S
    let r := S.card
    let m := (blocks G z).card
    m + b ≤ 176 + 16 * r ∧
    176 + 2 * b ≤ hist G z 2 + hist G z 3 + r.choose 2 ∧
    hist G z 1 + 3 * b ≤ 16 * r + r.choose 2 ∧
    m + 4 * b ≤ 176 + hist G z 2 + r * (r - 1) := by
  let k := fun T => (S ∩ F.doubles (insert z T)).card
  have row (T) (ht : T ∈ blocks F z) :
      2 + (if k T = 3 then 1 else 0) ≤ k T + (wt G z T - 1) ∧
      1 + 2 * (if k T = 3 then 1 else 0) ≤
        (k T).choose 2 + (if 2 ≤ wt G z T then 1 else 0) := by
    have sub : F.doubles (insert z T) \ S ⊆ G.doubles (insert z T) := by
      intro c hc
      obtain ⟨h,no⟩ := mem_sdiff.mp hc
      rw [closes G z (mem_filter.mp ht).1, keep c no]
      exact (closes F z (mem_filter.mp ht).1 c).mp h
    have bound := card_le_card sub
    have eq := card_sdiff_add_card_inter (F.doubles (insert z T)) S
    rw [inter_comm, show (F.doubles (insert z T)).card = 3 from
      (all_three F z nv).mp old T ht] at eq
    change _ + k T = 3 at eq
    change _ ≤ wt G z T at bound
    have cases : k T = 0 ∨ k T = 1 ∨ k T = 2 ∨ k T = 3 := by omega
    by_cases h : 2 ≤ wt G z T <;> rcases cases with e|e|e|e <;>
      rw [e] <;> simp [Nat.choose,h] <;> omega
  have a := sum_le_sum (s := blocks F z) fun T ht => (row T ht).1
  have b := sum_le_sum (s := blocks F z) fun T ht => (row T ht).2
  rw [sum_add_distrib,sum_add_distrib,sum_const_nat (fun _ _ => rfl),old,← card_filter] at a
  rw [sum_add_distrib,sum_add_distrib,sum_const_nat (fun _ _ => rfl),old,← mul_sum,
    ← card_filter] at b
  have one := changed_labels F z nv old S
  have two := card_filter_le (S.powersetCard 2) (· ∈ squares F z)
  rw [square_count_on F z S,card_powersetCard] at two
  have excess := transfer_sum F z G (fun u => u - 1) rfl
  have many := transfer_sum F z G (fun u => if 2 ≤ u then 1 else 0) rfl
  have total : (∑ T ∈ blocks G z, (wt G z T - 1)) + (blocks G z).card = 528 := by
    rw [← labels G z nv,show (blocks G z).card = ∑ _ ∈ blocks G z, 1 by simp,
      ← sum_add_distrib]
    exact sum_congr rfl fun T ht => Nat.sub_add_cancel (block G z ht).2.2
  have apart : (∑ T ∈ blocks G z, if 2 ≤ wt G z T then 1 else 0) + hist G z 1 =
      (blocks G z).card := by
    rw [hist,card_filter,← sum_add_distrib,sum_const_nat (m := 1) ?_,mul_one]
    intro T ht
    have := (block G z ht).2.2
    split_ifs <;> omega
  have counts := distribution G z (show blocks G z ⊆ blocks G z from Subset.rfl)
  dsimp only at counts
  rw [labels G z nv] at counts
  have choose : 2 * S.card.choose 2 ≤ S.card * (S.card - 1) := by
    rw [Nat.choose_two_right]
    omega
  dsimp only [k] at a b
  dsimp only [fullyChanged, hist] at apart ⊢
  omega

end WildFour.Factorization.Rooted.Design
