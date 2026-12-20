import Conjectures.YanPengPlaceBoxes
import Conjectures.YanPengCoreLocal

namespace YanPengSparsePerfection.Turan
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {r t n m q : ℕ} {G P : Graph V} {U W e : Finset V}
  {F : Graph (Fin t)} {a b : Fin t} {x y : V} {c : V → Fin q}

namespace Place
variable {A : Box V a b m} {i j : Fin t} {T : Finset (Fin t)}

def absent (r : ℕ) (c : V → Fin q) (W : Finset V) (G : Graph V) :=
  completeParts r c W \ G

def weak (r t n : ℕ) (c : V → Fin q) (W : Finset V) (G : Graph V) (z : V) :=
  W.filter fun u => c u ≠ c z ∧ ¬ Strong r t n G z u

def weakPairs (r t n : ℕ) (c : V → Fin q) (W : Finset V) (G : Graph V) :=
  W.biUnion fun z => (weak r t n c W G z).image fun u => ({z,u} : Finset V)

def missedLink (r : ℕ) (W : Finset V) (G : Graph V) (x : V) :=
  (powersetCard (r-1) W).filter fun s => insert x s ∉ G

theorem absent_card {δ : ℝ} (hr : 1 ≤ r)
    (holes : ∀ z ∈ W, ((star (absent r c W G) z).card:ℝ) ≤ δ*(W.card:ℝ)^(r-1)) :
    ((absent r c W G).card:ℝ) ≤ δ*(W.card:ℝ)^r := by
  let M := absent r c W G
  have sub : M ⊆ W.biUnion (star M) := by
    intro T h
    obtain ⟨hu,he,_⟩ := mem_completeParts.mp (mem_sdiff.mp h).1
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < T.card from he.symm ▸ hr)
    exact mem_biUnion.mpr ⟨z,hu hz,mem_star.mpr ⟨h,hz⟩⟩
  have h : M.card ≤ ∑ z ∈ W, (star M z).card := (card_le_card sub).trans card_biUnion_le
  have le : (M.card:ℝ) ≤ ∑ z ∈ W, ((star M z).card:ℝ) := by exact_mod_cast h
  refine (le.trans (sum_le_sum holes)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have eq : (W.card:ℝ)^r = (W.card:ℝ)^(r-1)*W.card := by rw [← pow_succ,Nat.sub_add_cancel hr]
  rw [eq]
  exact le_of_eq (by ring)

theorem weakPairs_card {δ : ℝ}
    (few : ∀ z ∈ W, ((weak r t n c W G z).card:ℝ) ≤ δ*W.card) :
    ((weakPairs r t n c W G).card:ℝ) ≤ δ*(W.card:ℝ)^2 := by
  have h : (weakPairs r t n c W G).card ≤ ∑ z ∈ W, (weak r t n c W G z).card :=
    card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)
  have le : ((weakPairs r t n c W G).card:ℝ) ≤ ∑ z ∈ W, ((weak r t n c W G z).card:ℝ) := by
    exact_mod_cast h
  refine (le.trans (sum_le_sum few)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem weakPairs_size (h : e ∈ weakPairs r t n c W G) : e.card ≤ 2 := by
  obtain ⟨z,_,hz⟩ := mem_biUnion.mp h
  obtain ⟨w,_,rfl⟩ := mem_image.mp hz
  exact (card_insert_le _ _).trans (by simp)

theorem absent_size (h : e ∈ absent r c W G) : e.card = r :=
  (mem_completeParts.mp (mem_sdiff.mp h).1).2.1

def rate (r : ℕ) : ℝ := (r:ℝ)^r * (8*(K r:ℝ))^r

def gap (r q : ℕ) : ℝ := (r:ℝ)^2 / q

end Place

end
end YanPengSparsePerfection.Turan
