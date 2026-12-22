import Conjectures.YanPengPlaceCost
import Conjectures.YanPengCoreExtend

namespace YanPengSparsePerfection.Turan
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {r t n m q : ℕ} {G P : Graph V} {U W e : Finset V}
  {F : Graph (Fin t)} {a b : Fin t} {x y : V} {c : V → Fin q}

namespace Place
variable {A : Box V a b m} {i j : Fin t} {T : Finset (Fin t)}

def budget (F : Graph (Fin t)) (a b : Fin t) (r : ℕ) : ℝ :=
  ((F.card:ℝ) + (slots a b).offDiag.card) * rate r

theorem Allowed.hit (h : Allowed r n G W e c x y A) (ne : a ≠ b)
    (hx : x ∈ e) (hy : y ∈ e) (ω : Draw (slots a b) m) :
    e ∩ univ.image (place A x y ω) = ({a,b} : Finset _).image (place A x y ω) := by
  ext z
  constructor
  · intro hz
    obtain ⟨he,hu⟩ := mem_inter.mp hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    apply mem_image_of_mem
    by_contra no
    have hi : i ∈ slots a b := by simpa [mem_slots] using no
    rw [place_slot ω hi] at he
    exact h.avoid _ he
  · intro hz
    refine mem_inter.mpr ⟨?_,image_subset_image (subset_univ _) hz⟩
    simp [place_a,place_b ne] at hz
    rcases hz with rfl|rfl
    · exact hx
    · exact hy

theorem Ready.extended [Nonempty (Draw (slots a b) m)] {δ : ℝ}
    (h : Ready r U.card G W e c x y A δ) (uf : IsUniform r F)
    (hab : ({a,b} : Finset _) ∈ missing F)
    (ug : IsUniform r G) (onU : On G U) (he : e ∈ G) (hd : 0 ≤ δ)
    (cheap : (degree F a:ℝ)*(gap r q*rate r) ≤ 1/4)
    (low : δ * budget F a b r ≤ 1/4) : Extended F G := by
  let X (ω : Draw (slots a b) m) := ∃ T ∈ F, T.image (place A x y ω) ∉ G
  let Y (ω : Draw (slots a b) m) := ∃ p ∈ (slots a b).offDiag,
    ¬ Strong r t U.card G (place A x y ω p.1) (place A x y ω p.2)
  have small : freq (fun ω => X ω ∨ Y ω) < 1 := by
    refine lt_of_le_of_lt ((freq_pair X Y).trans
      (add_le_add (h.edge_cost uf hab hd) h.pairs_cost)) ?_
    unfold budget at low
    linarith
  obtain ⟨ω,good⟩ := exists_avoid small
  have core : Core F G (place A x y ω) :=
    ⟨h.inj h.ne h.xe h.ye h.apart ω,fun T ht => by
      by_contra miss
      exact good (.inl ⟨T,ht,miss⟩)⟩
  refine extend_one ug onU core hab he (h.hit h.ne h.xe h.ye ω) (h.all_strong ω ?_)
  intro p hp
  by_contra miss
  exact good (.inr ⟨p,hp,miss⟩)

end Place

end
end YanPengSparsePerfection.Turan
