import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

/-! Recording a short subword and separating nearby words by greedy coloring. -/

noncomputable section
namespace RuzsaUniform.Blocks
open Finset

variable {m r : ℕ} {D : Type*} [Fintype D] [Nonempty D]

private def subword (S : Finset (Fin m)) (hs : S.card ≤ r) : (S → D) ↪ (Fin r → D) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    simp only [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
    exact Nat.pow_le_pow_right Fintype.card_pos hs))

def record (r : ℕ) (S : Finset (Fin m)) (x : Fin m → D) : Fin r → D :=
  if h : S.card ≤ r then subword S h (fun i => x i) else fun _ => Classical.arbitrary D

theorem record_eq {S : Finset (Fin m)} (hs : S.card ≤ r) {x y : Fin m → D}
    (h : record r S x = record r S y) {i} (hi : i ∈ S) : x i = y i := by
  simp only [record, dite_eq_left hs] at h
  exact congrFun ((subword S hs).injective h) ⟨i,hi⟩

variable [DecidableEq D]

def diff (x y : Fin m → D) := univ.filter fun i => x i ≠ y i

omit [Fintype D] [Nonempty D] in
theorem diff_comm (x y : Fin m → D) : diff x y = diff y x := by
  ext i; simp [diff, ne_comm]

private theorem neighbors (x : Fin m → D) (S : Finset (Fin m → D)) (r : ℕ) :
    (S.filter fun y => (diff x y).card ≤ r).card ≤ 2^m * (Fintype.card D)^r := by
  let enc (y : Fin m → D) := (diff x y, record r (diff x y) y)
  suffices Set.InjOn enc ↑(S.filter fun y => (diff x y).card ≤ r) by
    simpa [Fintype.card_fun] using
      card_le_card_of_injOn (t := univ) enc (fun _ _ => mem_univ _) this
  intro y hy z _ he
  obtain ⟨e,h⟩ := Prod.mk.inj he
  rw [← e] at h
  funext i
  by_cases hi : i ∈ diff x y
  · exact record_eq (mem_filter.mp hy).2 h hi
  · have hj := hi
    rw [e] at hj
    simp [diff] at hi hj
    exact hi.symm.trans hj

/-- No two distinct words of one color differ in at most r blocks. -/
theorem hamming (m r : ℕ) :
    ∃ f : (Fin m → D) → Fin (2^m * (Fintype.card D)^r + 1),
      ∀ x y, f x = f y → (diff x y).card ≤ r → x = y := by
  classical
  let K := 2^m * (Fintype.card D)^r
  suffices ∀ S : Finset (Fin m → D), ∃ f : (Fin m → D) → Fin (K+1),
      ∀ x ∈ S, ∀ y ∈ S, f x = f y → (diff x y).card ≤ r → x = y by
    simpa using this univ
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | @insert x S hx ih =>
    obtain ⟨f,hf⟩ := ih
    let B := (S.filter fun y => (diff x y).card ≤ r).image f
    have hB : B.card ≤ K := card_image_le.trans (neighbors x S r)
    obtain ⟨c,hc⟩ : ∃ c : Fin (K+1), c ∉ B := by
      by_contra! h
      have e := card_le_card (show univ ⊆ B from fun i _ => h i)
      rw [card_univ, Fintype.card_fin] at e
      omega
    let g (y : Fin m → D) := if y = x then c else f y
    have hg (y) (hy : y ∈ S) : g y = f y := ite_eq_right (by rintro rfl; contradiction)
    have hne (y) (hy : y ∈ S) (he : g x = g y) (hd : (diff x y).card ≤ r) : False := by
      rw [hg y hy, show g x = c from ite_eq_left rfl] at he
      exact hc (mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,hd⟩,he.symm⟩)
    refine ⟨g, fun y hy z hz he hd => ?_⟩
    rcases mem_insert.mp hy with rfl|hyS <;> rcases mem_insert.mp hz with rfl|hzS
    · rfl
    · exact (hne _ hzS he hd).elim
    · exact (hne _ hyS he.symm (by rw [diff_comm]; exact hd)).elim
    · rw [hg y hyS, hg z hzS] at he
      exact hf y hyS z hzS he hd

end RuzsaUniform.Blocks
