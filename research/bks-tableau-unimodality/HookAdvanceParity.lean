import HookAdvanceEnd

/-!
# The two possible spacings when the last three degrees are nongaps

The equality case of the integer sumset bound is needed only at
spacing one or two. Translate by the penultimate gain on one side
to propagate that spacing down the other side.
-/

namespace HookAudit.Gaps
open Finset

variable {G T X Y : Finset ℕ} {N D u v : ℕ}

theorem SpanData.add (a : SpanData G T X Y N D) (ok : N ∉ G)
    {i j} (hi : i ∈ X) (hj : j ∈ Y) : i+j ∈ T := by
  by_contra no
  exact ok (a.missed _ hi _ hj no).2.1

private theorem previous (a : SpanData G T X Y N D) (hu : u ∈ X)
    (top : ∀ i ∈ X, i ≤ u) (hv : v ∈ Y) (high : ∀ i ∈ Y, i ≤ v)
    (third : D-2 ∈ T) {k : ℕ} (e : u+v+2 = D+k) :
    ∀ i ∈ X, k < i → i-k ∈ X := by
  intro i hi lt
  have term := a.ends hu top hv high
  have ux := (a.left _ hu).2.1
  have boundK : k ≤ v := by have := (a.range _ (a.right _ hv).1).1; omega
  have ui := top _ hi
  have bound := (a.right _ hv).2.2
  have pos := (a.range _ (a.right _ hv).1).1
  have s : i+(v-k) ∈ T := by
    by_cases le : v ≤ k
    · rw [Nat.sub_eq_zero_of_le le,add_zero]
      exact (a.left _ hi).1
    have pred := a.late hu top third (by omega) (by omega)
    rw [show D-2-u = v-k by omega] at pred
    exact a.add (a.longest hu top hv high) hi pred
  have l := a.reverse.late hv high s (by omega) (by omega)
  rwa [show i-k = i+(v-k)-v by omega]

private theorem full (a : SpanData G T X Y N D) (hu : u ∈ X)
    (top : ∀ i ∈ X, i ≤ u) (hv : v ∈ Y) (high : ∀ i ∈ Y, i ≤ v)
    (third : D-2 ∈ T) (e : u+v+1 = D) :
    X = Icc 1 u := by
  have pred := previous a hu top hv high third (k := 1) (by omega)
  have fill (r : ℕ) (lt : r < u) : u-r ∈ X := by
    induction r with
    | zero => exact hu
    | succ r ih =>
      rw [show u-(r+1) = u-r-1 by omega]
      exact pred _ (ih (by omega)) (by omega)
  ext i
  rw [mem_Icc]
  constructor
  · exact fun h => ⟨(a.range _ (a.left _ h).1).1,top _ h⟩
  rintro ⟨l,h⟩
  rw [← Nat.sub_sub_self h]
  exact fill _ (by omega)

private theorem even (a : SpanData G T X Y N D) (hu : u ∈ X)
    (top : ∀ i ∈ X, i ≤ u) (hv : v ∈ Y) (high : ∀ i ∈ Y, i ≤ v)
    (third : D-2 ∈ T) (e : D = N+1) (s : u+v = D) :
    ∀ i ∈ X, i%2 = 0 := by
  have ux := (a.left _ hu).2.1
  have vy := (a.right _ hv).2.1
  have pred := previous a hu top hv high third (k := 2) (by omega)
  have no : 1 ∉ X := by
    intro one
    have j := a.reverse.prefix hv high 1 (a.left _ one).1 (by omega)
    have near : u-1 ∈ X := by
      by_cases small : u ≤ 2
      · rwa [show u-1 = 1 by omega]
      have t := a.add (a.longest hu top hv high) (pred _ hu (by omega)) j
      rw [show u-2+1 = u-1 by omega] at t
      exact a.prefix hu top _ t (by omega)
    exact (a.joint _ near _ hv).1 (by omega)
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    have := (a.range _ (a.left _ hi).1).1
    by_cases l : 2 < i
    · have := ih _ (show i-2 < i by omega) (pred i hi l)
      omega
    have ne : i ≠ 1 := fun eq => no (eq ▸ hi)
    omega

theorem SpanData.spacing (a : SpanData G T X Y N D) (third : D-2 ∈ T) :
    (D = N ∧ ∀ i, 1 ≤ i → i ≤ D → i ∈ T) ∨
    (D = N+1 ∧ D%2 = 0 ∧ ∀ i ∈ T, i ≠ N → i%2 = 0) := by
  let u := X.max' a.nonempty
  let v := Y.max' a.reverse.nonempty
  have hu : u ∈ X := max'_mem _ _
  have hv : v ∈ Y := max'_mem _ _
  have top : ∀ i ∈ X, i ≤ u := fun i h => le_max' _ _ h
  have high : ∀ i ∈ Y, i ≤ v := fun i h => le_max' _ _ h
  rcases a.ends hu top hv high with ⟨e,s⟩|⟨e,s⟩
  · have x := full a hu top hv high third (by omega)
    have y := full a.reverse hv high hu top third (by omega)
    left
    refine ⟨e,?_⟩
    intro i l h
    by_cases f : i ≤ u
    · exact (a.left i (by rw [x]; exact mem_Icc.mpr ⟨l,f⟩)).1
    by_cases b : i = D
    · exact b ▸ a.last
    have m : i-u ∈ Y := by rw [y]; exact mem_Icc.mpr ⟨by omega,by omega⟩
    have r := a.add (a.longest hu top hv high) hu m
    rwa [Nat.add_sub_of_le (by omega : u ≤ i)] at r
  have x := even a hu top hv high third e s
  have y := even a.reverse hv high hu top third e (by omega)
  have := x _ hu
  have := y _ hv
  right
  refine ⟨e,by omega,?_⟩
  intro i hi ne
  rcases a.chain hu top i hi ne with m|⟨j,hj,rfl⟩
  · exact x i m
  have := y _ hj
  omega

end HookAudit.Gaps
