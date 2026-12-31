import WildDensityCount

/-!
# Pairs of directed exchanges on four different rows

There is one arrow per source position. Keep both orientations if
two arrows have opposite directions. For each arrow, inclusion-exclusion
over the rows it meets counts its possible partners.
-/

noncomputable section
namespace WildExchange.Double.Density
open Finset

variable (f : Port → Port)

def arrivals (i : Block) := (univ.filter fun p => (f p).1 = i).card
def hit (i : Block) := depart i ∪ univ.filter fun p => (f p).1 = i
def copies (p : Port) := hit f p.1 ∩ hit f (f p).1
def repeats (p : Port) := (copies f p).card - 1
def compatible (p : Port) := (hit f p.1 ∪ hit f (f p).1)ᶜ
def arrows := band univ (compatible f)

theorem mem_hit (i : Block) (p : Port) :
    p ∈ hit f i ↔ p.1 = i ∨ (f p).1 = i := by
  simp [hit,mem_depart]

theorem arrows_sep (far : Far f) {p q} (m : (p,q) ∈ arrows f) :
    separated (p,f p) (q,f q) := by
  have h := (member.mp m).2
  simp only [compatible,mem_compl,mem_union,mem_hit,not_or] at h
  exact ⟨(far p).symm,(far q).symm,Ne.symm h.1.1,Ne.symm h.1.2,Ne.symm h.2.1,Ne.symm h.2.2⟩

theorem hit_size (far : Far f) (i : Block) : (hit f i).card = 3 + arrivals f i := by
  have d : Disjoint (depart i) (univ.filter fun p => (f p).1 = i) :=
    disjoint_left.mpr fun p h k => far p ((mem_filter.mp k).2.trans ((mem_depart _ _).mp h).symm)
  rw [hit,card_union_of_disjoint d,card_depart]
  rfl

private theorem by_row (map : Port → Block) (g : Block → ℕ) :
    ∑ p, g (map p) = ∑ i, (univ.filter fun p => map p = i).card * g i := by
  have h : ∀ p ∈ univ, map p ∈ univ := fun _ _ => mem_univ _
  rw [← sum_fiberwise_of_maps_to h]
  refine sum_congr rfl fun i _ => ?_
  rw [← Nat.nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun _ hp => congrArg g (mem_filter.mp hp).2

theorem arrivals_sum : ∑ i, arrivals f i = 33 := by
  have e := by_row (fun p => (f p).1) (fun _ => 1)
  simp only [sum_const,card_univ,Nat.nsmul_eq_mul,mul_one] at e
  exact e.symm

private theorem totals (far : Far f) :
    (∑ p : Port, ((hit f p.1).card + (hit f (f p).1).card)) =
      297 + ∑ i, arrivals f i * arrivals f i := by
  have out (i : Block) : (univ.filter fun p : Port => p.1 = i).card = 3 := by
    rw [show (univ.filter fun p : Port => p.1 = i) = depart i by ext; simp [mem_depart]]
    exact card_depart _
  rw [sum_add_distrib,by_row Prod.fst (fun i => (hit f i).card),
    by_row (fun p => (f p).1) (fun i => (hit f i).card),← sum_add_distrib]
  have eq (i : Block) :
      3*(hit f i).card + arrivals f i*(hit f i).card =
      9+6*arrivals f i+arrivals f i*arrivals f i := by
    rw [hit_size f far]; ring
  simp_rw [out]
  change ∑ i, (3*(hit f i).card + arrivals f i*(hit f i).card) = _
  simp_rw [eq]
  rw [sum_add_distrib,sum_add_distrib,sum_const,Nat.nsmul_eq_mul,← mul_sum,arrivals_sum]
  rfl

theorem account (far : Far f) :
    (arrows f).card + (∑ i, arrivals f i * arrivals f i) = 825 + ∑ p, repeats f p := by
  have one (p : Port) : (compatible f p).card + ((hit f p.1).card + (hit f (f p).1).card)
      = 34 + repeats f p := by
    have pos : 0 < (copies f p).card := card_pos.mpr ⟨p,by simp [copies,mem_hit]⟩
    have eq := card_union_add_card_inter (hit f p.1) (hit f (f p).1)
    have com := card_add_card_compl (hit f p.1 ∪ hit f (f p).1)
    change _ = 33 at com
    unfold compatible repeats
    unfold copies at pos ⊢
    omega
  have z := sum_congr (s₁ := univ) rfl (fun p _ => one p)
  rw [sum_add_distrib,totals f far,sum_add_distrib,sum_const,Nat.nsmul_eq_mul,
    show (univ : Finset Port).card = 33 by decide +kernel] at z
  rw [arrows,size]
  omega

end WildExchange.Double.Density
