import TriangleEdgeStep

/-! Low degrees and the extremal two-step deletion. -/

open Finset SimpleGraph
open scoped Classical
namespace TriangleFreeIndependenceRatio.Edge
noncomputable section

universe u
variable {V : Type u} {G : SimpleGraph V} {S T A B : Finset V} {v w x y z : V}

def Prior (G : SimpleGraph V) (b : ℤ) (S : Finset V) :=
  ∀ T ⊂ S, 0 ≤ score G b T

/-- Any vertex of degree at most one pays at least b - 4. -/
theorem leaf (ht : G.CliqueFree 3) {b : ℤ} (hb : 5 ≤ b)
    (pr : Prior G b S) (hv : v ∈ S) (dv : d G S v ≤ 1) :
    b - 4 ≤ score G b S := by
  have h := step ht hv hb
  have p := pr _ (smaller G hv)
  by_cases k : d G S v = 0
  · rw [k] at h
    norm_num at h
    omega
  have k₁ : d G S v = 1 := by omega
  rw [k₁] at h
  norm_num at h
  obtain ⟨x, hx⟩ := card_eq_one.mp k₁
  have vx : G.Adj v x := (mem_nb.mp (show x ∈ nb G S v by simp [hx])).2
  have k₂ : weight G S v = d G S x := by simp [weight, hx]
  have := positive_degree hv vx.symm
  omega

theorem min_two (ht : G.CliqueFree 3) {b : ℤ} (hb : 5 ≤ b)
    (pr : Prior G b S) (h : score G b S ≤ b - 5) : MinDegreeAtLeast G S 2 := by
  intro v hv
  by_contra! he
  have := leaf ht hb pr hv (by omega)
  omega

theorem Prior.down {b : ℤ} (h : Prior G b S) (sub : T ⊂ S) : Prior G b T :=
  fun _ hu => h _ (Finset.ssubset_of_subset_of_ssubset hu.1 sub)

/-- In a chain of three degree-two vertices, removing the closed
neighbourhood of one end leaves the other end with at most one neighbour. -/
theorem three_twos (ht : G.CliqueFree 3) {b : ℤ} (hb : 5 ≤ b)
    (pr : Prior G b S) (low : MinDegreeAtLeast G S 2) (hv : v ∈ S) (dv : d G S v = 2)
    (ha : ∀ a ∈ nb G S v, d G S a = 2) :
    b - 5 ≤ score G b S ∧ (score G b S ≤ b - 5 →
      ∃ T ⊂ S, #T + 5 = #S ∧ e G T + 5 = e G S ∧ score G b T ≤ 0) := by
  obtain ⟨x, y, ne, eq⟩ := card_eq_two.mp dv
  have ux : x ∈ nb G S v := by simp [eq]
  have uy : y ∈ nb G S v := by simp [eq]
  obtain ⟨hx, vx⟩ := mem_nb.mp ux
  obtain ⟨hy, vy⟩ := mem_nb.mp uy
  have dx := ha x ux
  have dy := ha y uy
  let R := rest G S x
  have sub : R ⊂ S := smaller G hx
  have yr : y ∈ R := outside ht vx.symm vy hy ne.symm
  have y₁ : d G R y ≤ 1 := by
    have h := lost sub.1 hv (away vx.symm) vy.symm
    omega
  have w : 4 ≤ weight G S x := by
    have k := sum_bound (v := x) low
    change d G S x * 2 ≤ weight G S x at k
    omega
  have a : score G b R + weight G S x - 5 ≤ score G b S := by
    have h := step ht hx hb
    rw [dx] at h
    simpa [R] using h
  have b₁ := leaf ht hb (pr.down sub) yr y₁
  refine ⟨by omega, fun h => ?_⟩
  have p := step ht yr hb
  have sub' := smaller G yr
  have ss := Finset.ssubset_of_subset_of_ssubset sub'.1 sub
  have p' := pr _ ss
  have yd : d G R y = 1 := by
    by_contra! he
    have hz : d G R y = 0 := by omega
    rw [hz] at p
    norm_num at p
    omega
  rw [yd] at p
  norm_num at p
  have wd : 1 ≤ weight G R y := by
    obtain ⟨z, ze⟩ := card_eq_one.mp yd
    have yz : G.Adj y z := (mem_nb.mp (show z ∈ nb G R y by simp [ze])).2
    simpa [weight, ze] using positive_degree yr yz.symm
  have n₁ : #R + (d G S x + 1) = #S := step_size G hx
  have m₁ : e G R + weight G S x = e G S := step_edges ht hx
  have n₂ := step_size G yr
  have m₂ := step_edges ht yr
  exact ⟨_, ss, by omega, by omega, by omega⟩

/-- The general bound has at least one unit of slack at minimum degree two. -/
theorem min_three (ht : G.CliqueFree 3) (pr : Prior G 6 S)
    (strong : ∀ T ⊂ S, score G 6 T ≤ 0 → MinDegreeAtLeast G T 3)
    (h : score G 6 S ≤ 0) : MinDegreeAtLeast G S 3 := by
  have low := min_two ht (b := 6) (by decide) pr (by omega)
  have cap : ∀ a ∈ S, d G S a = 2 → weight G S a ≤ 5 := by
    intro a ha da
    have k := step ht ha (b := 6) (by decide)
    have := pr _ (smaller G ha)
    omega
  intro v hv
  by_contra! hn
  have dv : d G S v = 2 := by have := low v hv; omega
  by_cases all : ∀ a ∈ nb G S v, d G S a = 2
  · have := (three_twos ht (b := 6) (by decide) pr low hv dv all).1
    omega
  push Not at all
  obtain ⟨x, hx, dx⟩ := all
  obtain ⟨hx, vx⟩ := mem_nb.mp hx
  obtain ⟨y, hy, vy, _, _, wy⟩ := two dv hx vx
  have lo := low x hx
  have ly := low y hy
  have wc := cap _ hv dv
  have dy : d G S y = 2 := by omega
  obtain ⟨z, hz, yz, nz, _, wz⟩ := two dy hv vy.symm
  have a := cap _ hy dy
  have v₁ := step ht hv (b := 6) (by decide)
  have q := strong _ (smaller G hv) (by omega)
  have qz := q z (outside ht vy yz hz nz)
  have t := lost (smaller G hv).1 hy (away vy) yz.symm
  omega

/-- When five vertices and five edges disappear at minimum degree two,
the deletion has no crossing edges. -/
theorem closed_five (low : MinDegreeAtLeast G S 2) (sub : T ⊆ S)
    (n : #T + 5 = #S) (m : e G T + 5 = e G S) :
    (∀ x ∈ T, d G T x = d G S x) ∧ ∀ x ∈ S \ T, d G S x = 2 := by
  have a : (∑ x ∈ T, d G T x) ≤ ∑ x ∈ T, d G S x :=
    sum_le_sum fun x _ => mono G sub x
  have b : ∀ x ∈ S \ T, 2 ≤ d G S x := fun x hx => low x (mem_sdiff.mp hx).1
  have c := sum_le_sum b
  have ns := card_sdiff_add_card_eq_card sub
  have t : (∑ _ ∈ S \ T, (2 : ℕ)) = 10 := by simp; omega
  have k := sum_sdiff (f := d G S) sub
  rw [sum_d] at k
  have sm := sum_d G T
  exact ⟨(sum_eq_sum_iff_of_le (fun x _ => mono G sub x) (s := T)).mp (by omega),
    fun x hx => ((sum_eq_sum_iff_of_le b).mp (by omega) x hx).symm⟩

end
end TriangleFreeIndependenceRatio.Edge
