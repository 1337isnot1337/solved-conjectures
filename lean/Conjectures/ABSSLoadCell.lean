import Conjectures.ABSSGramLoad

namespace ABSS
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V}

namespace State

variable {B d Q : ℝ} {S : State G} {b : Bool} {x : V}

theorem size_arcs (sh : Shape G B d Q) (hx : x ∈ S.live b) :
    ((S.arcs b x).card:ℝ) ≤ 2*(B*d*Q) := by
  rw [show 2*(B*d*Q) = (2*B)*(d*Q) by ring]
  exact sigma_size (S.line b x) (fun i => S.clash (cell b x i)) (S.line_size sh b x)
    (fun i hi => S.clash_size sh (S.valid.mpr ⟨hx,hi⟩)) (mul_nonneg sh.d0 sh.q0)

omit [Fintype V] [DecidableEq V] in
theorem size_start {F : Finset (Arc V)}
    {U : Finset V} {m n : ℝ} {T : V → Finset (Cell V)}
    (sub : ∀ a ∈ F, a.1 ∈ U ∧ a.2 ∈ T a.1)
    (sz : (U.card:ℝ) ≤ m) (cap : ∀ i ∈ U, ((T i).card:ℝ) ≤ n)
    (pos : 0 ≤ n) : (F.card:ℝ) ≤ m*n :=
  size_le (sigma_size U T sz cap pos) fun a h => mem_sigma.mpr (sub a h)

theorem size_end (sh : Shape G B d Q) {F : Finset (Arc V)}
    {U : Finset (Cell V)} {n : ℝ}
    (sub : ∀ a ∈ F, a ∈ S.arcs b x ∧ a.2 ∈ U)
    (sz : (U.card:ℝ) ≤ n) (valid : ∀ a ∈ U, S.allowed a) :
    (F.card:ℝ) ≤ n*(d+Q) := by
  refine by_fibers F U Sigma.snd (fun a ha => (sub a ha).2) sz ?_ (add_nonneg sh.d0 sh.q0)
  intro c hc
  apply le_trans _ (S.touch_bound sh (valid c hc) b x)
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn Sigma.fst
  · intro a h
    obtain ⟨ha,eq⟩ := mem_filter.mp h
    obtain ⟨hi,_,e⟩ := S.arc.mp (sub a ha).1
    rw [eq] at e
    exact mem_filter.mpr ⟨hi,G.symm e⟩
  · rintro ⟨i,z⟩ h ⟨j,y⟩ k e
    have m : z = c := (mem_filter.mp h).2
    have l : y = c := (mem_filter.mp k).2
    have t : i = j := e
    rw [m,l,t]

end State

end
end ABSS
