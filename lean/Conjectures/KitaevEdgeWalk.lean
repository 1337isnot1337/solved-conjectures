import Conjectures.KitaevLast
import Conjectures.KitaevOpenWord

/-! Interpolation using only the edge inequalities. Among the letters
still to be advanced choose one of smallest count, breaking ties by
a linear extension. -/

namespace KitaevTours.Last
open Finset Costs OpenList
open scoped Classical
noncomputable section

variable {V : Type*} {G : SimpleGraph V} {D : SemiTransitive G} {h g b : V → ℕ}

def Legal (D : SemiTransitive G) (h : V → ℕ) : Prop :=
  ∀ x y, G.Adj x y → h x ≤ h y + D.costs.c x y

theorem of_legal (p : D.costs.Legal h) : Legal D h := fun x y _ => p x y

theorem max_legal (p : Legal D h) (q : Legal D g) : Legal D (fun x => max (h x) (g x)) := by
  intro x y e
  have := p x y e
  have := q x y e
  dsimp only
  omega

theorem constant (D : SemiTransitive G) (k : ℕ) : Legal D (fun _ => k) :=
  fun _ _ _ => Nat.le_add_right _ _

variable [DecidableEq V] {u v w : List V}

def Route (D : SemiTransitive G) (h g : V → ℕ) (w : List V) : Prop :=
  after h w = g ∧ ∀ p q, w = p ++ q → Legal D (after h p)

theorem Route.join (hu : Route D h g u) (hv : Route D g b v) : Route D h b (u ++ v) := by
  refine ⟨by rw [after_append,hu.1,hv.1],?_⟩
  intro p q he
  rcases List.append_eq_append_iff.mp he with ⟨s,rfl,_⟩ | ⟨s,hs,_⟩
  · rw [after_append,hu.1]
    exact hv.2 _ _ (by assumption)
  exact hu.2 _ _ hs

theorem Route.edge (p : Route D h g w) {x y : V} (e : G.Adj x y) : Alternates x y w := by
  intro a b c eq
  have l := p.2 a (b ++ c) (by rw [eq,List.append_assoc])
  have r := p.2 (a ++ b) c eq
  have := (D.pair_iff x y e.ne).mpr e
  have xy := l x y e
  have yx := l y x e.symm
  have uv := r x y e
  have vu := r y x e.symm
  simp only [after,List.count_append] at xy yx uv vu
  omega

variable [Fintype V]

private theorem move (p : Legal D h) (q : Legal D g) (some : ∃ x, h x < g x) :
    ∃ x, h x < g x ∧ Legal D (after h [x]) := by
  let U := univ.filter fun x => h x < g x
  obtain ⟨z,hz⟩ := some
  have pos : U.Nonempty := ⟨z,mem_filter.mpr ⟨mem_univ _,hz⟩⟩
  obtain ⟨a,ha,small⟩ := U.exists_min_image h pos
  let W := U.filter fun x => h x = h a
  obtain ⟨x,hx,first⟩ := W.exists_min_image (number D univ) ⟨a,mem_filter.mpr ⟨ha,rfl⟩⟩
  obtain ⟨hu,eq⟩ := mem_filter.mp hx
  have less := (mem_filter.mp hu).2
  refine ⟨x,less,?_⟩
  intro i j e
  have orig := p i j e
  by_cases he : x = i
  · subst i
    simp only [after,List.count_cons_self,List.count_cons_of_ne e.ne,List.count_nil,add_zero]
    by_contra! bad
    have limit := q x j e
    have hj : j ∈ U := mem_filter.mpr ⟨mem_univ _,by omega⟩
    have := small j hj
    have zero : D.costs.c x j = 0 := by omega
    have reach : D.Reach j x := by
      simp only [SemiTransitive.costs,SemiTransitive.entry] at zero
      split at zero
      · assumption
      split at zero <;> contradiction
    exact (not_lt.mpr (first j (mem_filter.mpr ⟨hj,by omega⟩))) (increasing reach e.ne.symm)
  simp only [after,List.count_cons_of_ne he,List.count_nil,add_zero]
  omega

theorem interpolate {h g : V → ℕ} (hh : Legal D h) (hg : Legal D g) (hle : ∀ x, h x ≤ g x) :
    ∃ w, Route D h g w := by
  by_cases hn : ∃ x, h x < g x
  · obtain ⟨x,hx,hstep⟩ := move hh hg hn
    have hm (y) : after h [x] y ≤ g y := by
      by_cases he : x = y
      · subst y
        simpa [after] using Nat.succ_le_of_lt hx
      simpa [after,List.count_cons_of_ne he] using hle y
    obtain ⟨w,hw⟩ := interpolate hstep hg hm
    refine ⟨[x] ++ w,Route.join (g:=after h [x]) ⟨rfl,?_⟩ hw⟩
    intro p q he
    cases p with
    | nil => simpa using hh
    | cons a p =>
      simp at he
      obtain ⟨rfl,rfl,rfl⟩ := he
      exact hstep
  push Not at hn
  have he : h = g := funext fun x => (hle x).antisymm (hn x)
  subst g
  exact ⟨[],by simp [Route,hh]⟩
termination_by ∑ i, (g i - h i)
decreasing_by
  apply sum_lt_sum
  · intro i _
    unfold after
    omega
  refine ⟨x,mem_univ _,?_⟩
  simp [after]
  omega

/-- Interpolate a finite increasing sequence of legal vectors and
retain a witness for every intermediate vector. -/
theorem through (f : ℕ → V → ℕ) (legal : ∀ k, Legal D (f k))
    (mono : ∀ k x, f k x ≤ f (k+1) x) (n : ℕ) :
    ∃ w, Route D (f 0) (f n) w ∧ ∀ m ≤ n, Hit (f 0) w (f m) := by
  induction n with
  | zero =>
    refine ⟨[],by simp [Route,legal],?_⟩
    intro m hm
    rw [show m = 0 by omega]
    exact Hit.end_of (after_nil _)
  | succ n ih =>
    obtain ⟨w,hw,seen⟩ := ih
    obtain ⟨s,hs⟩ := interpolate (legal n) (legal _) (mono n)
    refine ⟨w ++ s,hw.join hs,fun m hm => ?_⟩
    rcases Nat.eq_or_lt_of_le hm with rfl|lt
    · exact Hit.end_of (hw.join hs).1
    exact (seen m (by omega)).left s

end
end KitaevTours.Last
