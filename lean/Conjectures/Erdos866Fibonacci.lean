import Conjectures.Erdos866Labels

/-!
Sharp extremal theorem for triangle-free sets of halves. The Fibonacci
values start with 1,2. Thus the duplicated 1 is counted only once.
-/
namespace E866
open Finset

def F (i : ℕ) := Nat.fib (i+2)
def fibs (n : ℕ) := ((range n).image F).filter (· ≤ n)
def z (n : ℕ) := (fibs n).card

theorem strict : StrictMono F := Nat.fib_add_two_strictMono

theorem step (i : ℕ) : F (i+2) = F i + F (i+1) := Nat.fib_add_two

theorem grow (i : ℕ) : i < F i := by
  induction i with
  | zero => decide
  | succ i ih => exact Nat.lt_of_le_of_lt ih (strict (Nat.lt_succ_self i))

theorem mem_fibs {n x : ℕ} : x ∈ fibs n ↔ x ≤ n ∧ ∃ i, F i = x := by
  simp only [fibs, mem_filter, mem_image, mem_range]
  constructor
  · rintro ⟨⟨i,_,he⟩,hx⟩
    exact ⟨hx,i,he⟩
  rintro ⟨hx,i,rfl⟩
  exact ⟨⟨i,(grow i).trans_le hx,rfl⟩,hx⟩

theorem fibs_subset (n : ℕ) : fibs n ⊆ Icc 1 n := by
  intro x hx
  obtain ⟨h,i,rfl⟩ := mem_fibs.mp hx
  exact mem_Icc.mpr ⟨(show 1 ≤ i+1 by omega).trans (grow i),h⟩

theorem z_large {n t : ℕ} (hn : F t ≤ n) : t ≤ z n := by
  have sub : (range t).image F ⊆ fibs n := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact mem_fibs.mpr ⟨(strict (mem_range.mp hi)).le.trans hn,i,rfl⟩
  simpa only [z, card_image_of_injective _ strict.injective, card_range] using card_le_card sub

theorem fibs_free (n : ℕ) : Free (fibs n) := by
  intro a ha b hb c hc h1 h2
  obtain ⟨_,i,rfl⟩ := mem_fibs.mp ha
  obtain ⟨_,j,rfl⟩ := mem_fibs.mp hb
  obtain ⟨_,k,rfl⟩ := mem_fibs.mp hc
  have hij := strict.lt_iff_lt.mp h1
  have hjk := strict.lt_iff_lt.mp h2
  calc
    _ ≤ F (k-2) + F (k-2+1) := Nat.add_le_add
      (strict.monotone (by omega)) (strict.monotone (by omega))
    _ = F k := by rw [← step, Nat.sub_add_cancel (by omega : 2 ≤ k)]

theorem free_bound {E : Finset ℕ} {n : ℕ} (he : E ⊆ Icc 1 n) (hf : Free E) :
    E.card ≤ z n := by
  let e := E.orderEmbOfFin rfl
  have hem (i : Fin E.card) : e i ∈ E := orderEmbOfFin_mem E rfl i
  have pos (i : Fin E.card) := (mem_Icc.mp (he (hem i))).1
  have bound (i : ℕ) (hi : i < E.card) : F i ≤ e ⟨i,hi⟩ := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      match i with
      | 0 => exact pos _
      | 1 =>
        have hlt := e.strictMono (show (⟨0,by omega⟩ : Fin E.card) < ⟨1,hi⟩ from Nat.zero_lt_one)
        exact lt_of_le_of_lt (pos _) hlt
      | j+2 =>
        let a : Fin E.card := ⟨j,by omega⟩
        let b : Fin E.card := ⟨j+1,by omega⟩
        let c : Fin E.card := ⟨j+2,hi⟩
        have h1 : a < b := Nat.lt_succ_self _
        have h2 : b < c := Nat.lt_succ_self _
        rw [step]
        have ha : F j ≤ e a := ih j (by omega) (by omega)
        have hb : F (j+1) ≤ e b := ih (j+1) (by omega) (by omega)
        exact (Nat.add_le_add ha hb).trans
          (hf _ (hem a) _ (hem b) _ (hem c) (e.strictMono h1) (e.strictMono h2))
  have sub : (range E.card).image F ⊆ fibs n := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact mem_fibs.mpr ⟨(bound i (mem_range.mp hi)).trans (mem_Icc.mp (he (hem _))).2,i,rfl⟩
  simpa only [z, card_image_of_injective _ strict.injective, card_range] using card_le_card sub

theorem unpack {E : Finset ℕ} {n : ℕ} (he : E ⊆ Icc 1 n) :
    pack n E ⊆ Icc 1 (2*n) ∧ halves n (pack n E) = E := by
  constructor
  · intro x hx
    rcases mem_union.mp hx with ho|hd
    · exact (mem_filter.mp ho).1
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hd
    have := mem_Icc.mp (he ha)
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  ext a
  rw [mem_half]
  constructor
  · rintro ⟨_,_,hm⟩
    rcases mem_union.mp hm with ho|hd
    · have := (mem_filter.mp ho).2
      omega
    obtain ⟨b,hb,heq⟩ := mem_image.mp hd
    rwa [show a = b by omega]
  intro ha
  exact ⟨(mem_Icc.mp (he ha)).1, (mem_Icc.mp (he ha)).2,
    mem_union_right _ (mem_image_of_mem _ ha)⟩

/-- Erlbacher's example attains the Fibonacci lower bound for every n. -/
theorem lower (n : ℕ) :
    ∃ A ⊆ Icc 1 (2*n), ¬Witness A ∧ A.card = n + z n := by
  obtain ⟨h,h'⟩ := unpack (fibs_subset n)
  exact ⟨_,h,free_avoids h (by rw [h']; exact fibs_free n),pack_card _ _⟩

end E866
