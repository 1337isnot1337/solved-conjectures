import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Union
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The positive five-summand version of Erdős 866. We distinguish the
summand set from the set of available labels. Only the five summands
have to be distinct.
-/
namespace E866
open Finset

def Witness (A : Finset ℕ) : Prop :=
  ∃ S : Finset ℕ, S.card = 5 ∧ (∀ x ∈ S, 0 < x) ∧
    ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x+y ∈ A

def halves (n : ℕ) (A : Finset ℕ) : Finset ℕ := (Icc 1 n).filter fun x => 2*x ∈ A
def odds (n : ℕ) : Finset ℕ := (Icc 1 (2*n)).filter fun x => x%2 = 1
def holes (n : ℕ) (A : Finset ℕ) := odds n \ A

def Free (E : Finset ℕ) : Prop :=
  ∀ a ∈ E, ∀ b ∈ E, ∀ c ∈ E, a < b → b < c → a+b ≤ c

variable {n : ℕ} {A S : Finset ℕ}

theorem mem_half {a : ℕ} : a ∈ halves n A ↔ 1 ≤ a ∧ a ≤ n ∧ 2*a ∈ A := by
  simp only [halves, mem_filter, mem_Icc, and_assoc]

theorem odds_card (n : ℕ) : (odds n).card = n := by
  have he : odds n = (range n).image (fun i => 2*i+1) := by
    ext x
    simp only [odds, mem_filter, mem_Icc, mem_image, mem_range]
    constructor
    · intro h
      exact ⟨x/2, by omega, by omega⟩
    rintro ⟨i,hi,rfl⟩
    omega
  rw [he, card_image_of_injective _ (by intro a b h; dsimp at h; omega), card_range]

def pack (n : ℕ) (E : Finset ℕ) := odds n ∪ E.image (fun x => 2*x)

theorem pack_card (n : ℕ) (E : Finset ℕ) : (pack n E).card = n + E.card := by
  have hs : Disjoint (odds n) (E.image (fun x => 2*x)) := by
    rw [disjoint_left]
    intro x hx he
    obtain ⟨a,_,rfl⟩ := mem_image.mp he
    have := (mem_filter.mp hx).2
    omega
  rw [pack, card_union_of_disjoint hs, odds_card, card_image_of_injective _ (by intro a b h; dsimp at h; omega)]

theorem partition (ha : A ⊆ Icc 1 (2*n)) :
    A ∪ holes n A = pack n (halves n A) := by
  ext x
  simp only [holes, pack, odds, mem_union, mem_sdiff, mem_filter, mem_Icc, mem_image, mem_half]
  constructor
  · rintro (hx | hx)
    · have := mem_Icc.mp (ha hx)
      by_cases h : x%2 = 1
      · exact Or.inl ⟨this,h⟩
      have he : 2*(x/2) = x := by omega
      exact Or.inr ⟨x/2, ⟨by omega, by omega, he.symm ▸ hx⟩, he⟩
    exact Or.inl hx.1
  rintro (ho | ⟨y,⟨_,_,hy⟩,rfl⟩)
  · exact or_iff_not_imp_left.mpr (fun h => ⟨ho,h⟩)
  exact Or.inl hy

theorem count (ha : A ⊆ Icc 1 (2*n)) :
    A.card + (holes n A).card = n + (halves n A).card := by
  have hh : Disjoint A (holes n A) :=
    disjoint_left.mpr (fun _ hx hy => (mem_sdiff.mp hy).2 hx)
  rw [← card_union_of_disjoint hh, partition ha, pack_card]

theorem triple (hs : 3 ≤ S.card) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a < b ∧ b < c := by
  let e := S.orderEmbOfFin rfl
  let i : Fin S.card := ⟨0,by omega⟩
  let j : Fin S.card := ⟨1,by omega⟩
  let k : Fin S.card := ⟨2,by omega⟩
  exact ⟨e i, orderEmbOfFin_mem _ _ _, e j, orderEmbOfFin_mem _ _ _,
    e k, orderEmbOfFin_mem _ _ _, e.strictMono (show i < j from Nat.zero_lt_one),
    e.strictMono (show j < k from Nat.lt_succ_self 1)⟩

theorem make {x y z u v : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hu : 0 < u) (hv : 0 < v)
    (hxy : x ≠ y) (hxz : x ≠ z) (hxu : x ≠ u) (hxv : x ≠ v)
    (hyz : y ≠ z) (hyu : y ≠ u) (hyv : y ≠ v) (hzu : z ≠ u) (hzv : z ≠ v) (huv : u ≠ v)
    (axy : x+y ∈ A) (axz : x+z ∈ A) (axu : x+u ∈ A) (axv : x+v ∈ A)
    (ayz : y+z ∈ A) (ayu : y+u ∈ A) (ayv : y+v ∈ A)
    (azu : z+u ∈ A) (azv : z+v ∈ A) (auv : u+v ∈ A) :
    Witness A := by
  refine ⟨{x,y,z,u,v}, ?_, ?_, ?_⟩
  · simp [hxy,hxz,hxu,hxv,hyz,hyu,hyv,hzu,hzv,huv]
  · simp [hx,hy,hz,hu,hv]
  intro a ha b hb hne
  simp only [mem_insert, mem_singleton] at ha hb
  rcases ha with rfl|rfl|rfl|rfl|rfl <;>
    rcases hb with rfl|rfl|rfl|rfl|rfl <;>
    first | exact (hne rfl).elim | assumption | rwa [add_comm]

theorem free_avoids (ha : A ⊆ Icc 1 (2*n)) (h : Free (halves n A)) : ¬ Witness A := by
  rintro ⟨S,hs,hpos,hpair⟩
  let S₀ := S.filter fun x => x%2 = 0
  let S₁ := S.filter fun x => ¬x%2 = 0
  have hh : S₀.card + S₁.card = 5 :=
    (card_filter_add_card_filter_not (s:=S) (fun x => x%2 = 0)).trans hs
  have he : ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, x < y ∧ y < z ∧ x%2 = y%2 ∧ y%2 = z%2 := by
    rcases (show 3 ≤ S₀.card ∨ 3 ≤ S₁.card by omega) with h0|h0
    · obtain ⟨x,hx,y,hy,z,hz,hxy,hyz⟩ := triple h0
      exact ⟨x,(mem_filter.mp hx).1,y,(mem_filter.mp hy).1,z,(mem_filter.mp hz).1,
        hxy,hyz,(mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm,
        (mem_filter.mp hy).2.trans (mem_filter.mp hz).2.symm⟩
    obtain ⟨x,hx,y,hy,z,hz,hxy,hyz⟩ := triple h0
    simp only [S₁, mem_filter] at hx hy hz
    exact ⟨x,hx.1,y,hy.1,z,hz.1,hxy,hyz,by omega,by omega⟩
  obtain ⟨x,hx,y,hy,z,hz,hxy,hyz,h1,h2⟩ := he
  have mem (a b : ℕ) (hap : a ∈ S) (hbp : b ∈ S) (hlt : a < b) (he : a%2 = b%2) :
      (a+b)/2 ∈ halves n A := by
    have hm := hpair a hap b hbp hlt.ne
    have := mem_Icc.mp (ha hm)
    exact mem_half.mpr ⟨by omega,by omega,by rw [show 2*((a+b)/2) = a+b by omega]; exact hm⟩
  have hp := hpos x hx
  have hr := h _ (mem _ _ hx hy hxy h1) _ (mem _ _ hx hz (hxy.trans hyz) (h1.trans h2))
    _ (mem _ _ hy hz hyz h2) (by omega) (by omega)
  omega

end E866
