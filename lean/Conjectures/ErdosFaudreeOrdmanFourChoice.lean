import Conjectures.ErdosFaudreeOrdmanFourRows

/-! Relabel a choice of one weak edge from each square to a
representative. Four-bit blocks store the images of 0 through 15. -/

namespace ErdosFaudreeOrdmanRectangle.Four
open Finset Lift
noncomputable section

def shuffle : ℕ → ℕ
  | 0 => 18364758544493064720
  | 1 => 18364683486789906960
  | 2 => 18355225778678027280
  | 3 => 18355113192123290640
  | 4 => 18336085189344794640
  | 5 => 18336047660493215760
  | 6 => 18297203519274627360
  | 7 => 18297128461571469600
  | 8 => 18282904370552071200
  | 9 => 18282773019571545120
  | 10 => 18263763781218838560
  | 11 => 18263707487941470240
  | 12 => 18152560703022715200
  | 13 => 18152448116467978560
  | 14 => 18147794320115196480
  | 15 => 18147662969134670400
  | 16 => 18119083436115347520
  | 17 => 18119064671689558080
  | 18 => 17863200012815733120
  | 19 => 17863162483964154240
  | 20 => 17858433629908214400
  | 21 => 17858377336630846080
  | 22 => 17848863335241598080
  | 23 => 17848844570815808640
  | _ => 0

def pick : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, 0, 0 => (0, 0)
  | 0, 0, 1 => (1, 0)
  | 0, 0, 2 => (1, 6)
  | 0, 0, 3 => (2, 0)
  | 0, 1, 0 => (1, 2)
  | 0, 1, 1 => (3, 0)
  | 0, 1, 2 => (4, 0)
  | 0, 1, 3 => (1, 3)
  | 0, 2, 0 => (1, 8)
  | 0, 2, 1 => (4, 2)
  | 0, 2, 2 => (2, 18)
  | 0, 2, 3 => (5, 0)
  | 0, 3, 0 => (2, 2)
  | 0, 3, 1 => (1, 5)
  | 0, 3, 2 => (5, 2)
  | 0, 3, 3 => (4, 9)
  | 1, 0, 0 => (1, 12)
  | 1, 0, 1 => (4, 6)
  | 1, 0, 2 => (3, 6)
  | 1, 0, 3 => (1, 13)
  | 1, 1, 0 => (2, 1)
  | 1, 1, 1 => (1, 1)
  | 1, 1, 2 => (1, 7)
  | 1, 1, 3 => (0, 1)
  | 1, 2, 0 => (4, 14)
  | 1, 2, 1 => (5, 5)
  | 1, 2, 2 => (1, 18)
  | 1, 2, 3 => (2, 13)
  | 1, 3, 0 => (5, 7)
  | 1, 3, 1 => (2, 5)
  | 1, 3, 2 => (4, 13)
  | 1, 3, 3 => (1, 15)
  | 2, 0, 0 => (1, 14)
  | 2, 0, 1 => (2, 4)
  | 2, 0, 2 => (4, 12)
  | 2, 0, 3 => (5, 6)
  | 2, 1, 0 => (4, 8)
  | 2, 1, 1 => (1, 4)
  | 2, 1, 2 => (5, 3)
  | 2, 1, 3 => (2, 3)
  | 2, 2, 0 => (3, 8)
  | 2, 2, 1 => (1, 10)
  | 2, 2, 2 => (1, 20)
  | 2, 2, 3 => (4, 16)
  | 2, 3, 0 => (1, 16)
  | 2, 3, 1 => (0, 4)
  | 2, 3, 2 => (2, 16)
  | 2, 3, 3 => (1, 17)
  | 3, 0, 0 => (2, 12)
  | 3, 0, 1 => (5, 4)
  | 3, 0, 2 => (1, 19)
  | 3, 0, 3 => (4, 15)
  | 3, 1, 0 => (5, 1)
  | 3, 1, 1 => (4, 3)
  | 3, 1, 2 => (2, 19)
  | 3, 1, 3 => (1, 9)
  | 3, 2, 0 => (1, 22)
  | 3, 2, 1 => (2, 22)
  | 3, 2, 2 => (0, 18)
  | 3, 2, 3 => (1, 23)
  | 3, 3, 0 => (4, 17)
  | 3, 3, 1 => (1, 11)
  | 3, 3, 2 => (1, 21)
  | 3, 3, 3 => (3, 9)
  | _, _, _ => (0, 0)

def perm (m i : ℕ) := (shuffle m >>> (4*i)) &&& 15

def action (m : ℕ) : Prop :=
  (∀ i ∈ range 16, perm m i < 16) ∧
  (∀ i ∈ range 16, ∀ j ∈ range 16, (perm m i &&& perm m j ≠ 0 ↔ i &&& j ≠ 0)) ∧
  ∀ w ∈ range 4, ∃ k ∈ range 4, ∀ i ∈ range 16, ∀ j ∈ range 16,
    hits 15 (arm k) (perm m i) (perm m j) → hits 15 (arm w) i j

def works (p q r : ℕ) : Prop :=
  let t := (pick p q r).1
  let m := (pick p q r).2
  t < 6 ∧ m < 24 ∧ ∀ i ∈ range 16, ∀ j ∈ range 16,
    weak (p0 t) (p1 t) (p2 t) (perm m i) (perm m j) → weak p q r i j

instance (m : ℕ) : Decidable (action m) := by unfold action; infer_instance
instance (p q r : ℕ) : Decidable (works p q r) := by unfold works; infer_instance

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

theorem actions (m : ℕ) (hm : m < 24) : action m := by
  have h : ∀ m ∈ range 24, action m := by decide +kernel
  exact h _ (mem_range.mpr hm)

theorem choices (p q r : ℕ) (hp : p ∈ range 4) (hq : q ∈ range 4) (hr : r ∈ range 4) :
    works p q r := by
  have h : ∀ p ∈ range 4, ∀ q ∈ range 4, ∀ r ∈ range 4, works p q r := by decide +kernel
  exact h p hp q hq r hr

theorem choose (w p q r : ℕ) (hw : w < 4)
    (hp : p ∈ range 4) (hq : q ∈ range 4) (hr : r ∈ range 4) :
    ∃ t < 6, ∃ k ∈ range 4, ∃ f : Face → ℕ, (∀ i, f i ∈ range 16) ∧
      (∀ i j, f i &&& f j ≠ 0 ↔ meet (masks 4) i j) ∧
      ∀ i j, discount t k (f i) (f j) → hits 15 (arm w) (code i) (code j) ∨
        weak p q r (code i) (code j) := by
  obtain ⟨ht,hm,ok⟩ := choices p q r hp hq hr
  obtain ⟨size,adj,arms⟩ := actions _ hm
  obtain ⟨k,hk,ak⟩ := arms w (mem_range.mpr hw)
  have c (i : Face) := mem_range.mpr (small i)
  refine ⟨_,ht,k,hk,fun i => perm (pick p q r).2 (code i),fun i =>
    mem_range.mpr (size _ (c i)),fun i j => (adj _ (c i) _ (c j)).trans (touch i j).symm,?_⟩
  exact fun i j h => Or.imp (ak _ (c i) _ (c j)) (ok _ (c i) _ (c j)) h

end
end ErdosFaudreeOrdmanRectangle.Four
