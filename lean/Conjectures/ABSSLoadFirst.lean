import Conjectures.ABSSLoadCell

namespace ABSS
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V}

namespace State

variable {B d Q : ℝ} {S : State G} {b : Bool} {x : V} {z : Cell V}

theorem arc_first (sh : Shape G B d Q) (hx : x ∈ S.live b)
    {U : Finset V} {n : ℝ} (sz : (U.card:ℝ) ≤ n) :
    (((S.arcs b x).filter fun a => a.1 ∈ U).card:ℝ) ≤ n*(d*Q) := by
  apply size_start (U:=S.line b x ∩ U) (T:=fun i => S.clash (cell b x i))
    _ (size_le sz (fun _ h => (mem_inter.mp h).2)) _ (mul_nonneg sh.d0 sh.q0)
  · intro a h
    obtain ⟨h1,h2⟩ := mem_filter.mp h
    obtain ⟨u,v⟩ := mem_sigma.mp h1
    exact ⟨mem_inter.mpr ⟨u,h2⟩,v⟩
  · intro i hi
    exact S.clash_size sh (S.valid.mpr ⟨hx,(mem_inter.mp hi).1⟩)

theorem arc_second (sh : Shape G B d Q) (hx : x ∈ S.live b) {U : Finset (Cell V)}
    {n : ℝ} (cap : ∀ a, S.allowed a → ((S.clash a ∩ U).card:ℝ) ≤ n) (pos : 0 ≤ n) :
    (((S.arcs b x).filter fun a => a.2 ∈ U).card:ℝ) ≤ 2*B*n := by
  apply size_start (T:=fun i => S.clash (cell b x i) ∩ U) _ (S.line_size sh b x) _ pos
  · intro a h
    obtain ⟨h1,h2⟩ := mem_filter.mp h
    obtain ⟨u,v⟩ := mem_sigma.mp h1
    exact ⟨u,mem_inter.mpr ⟨v,h2⟩⟩
  · exact fun _ hi => cap _ (S.valid.mpr ⟨hx,hi⟩)

theorem arc_last (sh : Shape G B d Q) (hx : x ∈ S.live b) (z : Cell V) :
    (((S.arcs b x).filter fun a => a.2 ∈ {c ∈ S.cells | c.1 = z.1 ∨ c.2 = z.2}).card:ℝ)
      ≤ 2*B*(d+Q) := by
  apply arc_second sh hx _ (add_nonneg sh.d0 sh.q0)
  intro a va
  apply union_size (S.clash_line_size sh va true z.2) (S.clash_line_size sh va false z.1)
  intro c hc
  obtain ⟨h,u⟩ := mem_inter.mp hc
  rcases (mem_filter.mp u).2 with e|e
  · exact Or.inr (mem_filter.mpr ⟨h,e⟩)
  · exact Or.inl (mem_filter.mpr ⟨h,e⟩)

end State

end
end ABSS
