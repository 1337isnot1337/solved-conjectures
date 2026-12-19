import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.Count

/-! The count-vector construction in the proof of Kitaev's half-order bound.
The tour need not be simple. Only the directed triangle inequality and
the two possible round-trip costs enter the construction. -/

namespace KitaevTours

open Finset

variable {V : Type*}

/-- The two letters alternate if their counts differ by at most one in
every contiguous block. A block between two successive equal letters in
the two-letter projection detects any failure of alternation. -/
def Alternates [DecidableEq V] (x y : V) (w : List V) : Prop :=
  ∀ p q r : List V, w = p ++ q ++ r →
    q.count x ≤ q.count y + 1 ∧ q.count y ≤ q.count x + 1

/-- Between every two occurrences of x there is a y. -/
def Separated (x y : V) (w : List V) : Prop :=
  ∀ p q r, w = p ++ x :: (q ++ x :: r) → y ∈ q

section
variable [DecidableEq V] {x y : V} {w : List V}

private theorem block_bound (h : Separated x y w) :
    w.count x ≤ w.count y + 1 ∧
    ((∀ p q, w = p ++ x :: q → y ∈ p) → w.count x ≤ w.count y) := by
  induction w with
  | nil => simp
  | cons a w ih =>
    have ht : Separated x y w := fun p q r he => h (a :: p) q r (by rw [he]; rfl)
    obtain ⟨hle,hstrong⟩ := ih ht
    by_cases ha : a = x
    · subst a
      have hc := hstrong (fun p q he => h [] p q (by rw [he]; rfl))
      constructor
      · rw [List.count_cons_self, List.count_cons]
        omega
      · intro hf
        exact (List.not_mem_nil (hf [] w rfl)).elim
    rw [List.count_cons_of_ne ha]
    by_cases hb : a = y
    · subst a
      rw [List.count_cons_self]
      exact ⟨by omega, fun _ => hle⟩
    rw [List.count_cons_of_ne hb]
    refine ⟨hle, fun hf => hstrong ?_⟩
    intro p q he
    exact (List.mem_cons.mp (hf (a :: p) q (by rw [he]; rfl))).resolve_left (Ne.symm hb)

private theorem separated_of_bound (hne : x ≠ y)
    (hb : ∀ p q r, w = p ++ q ++ r → q.count x ≤ q.count y + 1) :
    Separated x y w := by
  intro p q r he
  have := hb p (x :: (q ++ [x])) r (by simp [he])
  simp only [List.count_cons_self, List.count_cons_of_ne hne, List.count_append,
    List.count_nil] at this
  exact List.count_pos_iff.mp (by omega)

theorem alternates_iff (hne : x ≠ y) :
    Alternates x y w ↔ Separated x y w ∧ Separated y x w := by
  constructor
  · exact fun h => ⟨separated_of_bound hne (fun p q r he => (h p q r he).1),
      separated_of_bound hne.symm (fun p q r he => (h p q r he).2)⟩
  rintro ⟨hx,hy⟩ p q r rfl
  have sub {i j : V} (h : Separated i j (p ++ q ++ r)) : Separated i j q := by
    intro a b c he
    exact h (p ++ a) b (c ++ r) (by simp [he])
  exact ⟨(block_bound (sub hx)).1,(block_bound (sub hy)).1⟩

end

structure Costs (V : Type*) where
  c : V → V → ℕ
  diag : ∀ x, c x x = 0
  tri : ∀ x y z, c x z ≤ c x y + c y z
  pair : ∀ x y, x ≠ y → c x y + c y x = 1 ∨ c x y + c y x = 2

namespace Costs
variable (D : Costs V) {h g : V → ℕ}

def Legal (h : V → ℕ) : Prop := ∀ x y, h x ≤ h y + D.c x y

variable [DecidableEq V]

def after (h : V → ℕ) (w : List V) (x : V) := h x + w.count x

def Walk (h g : V → ℕ) (w : List V) : Prop :=
  after h w = g ∧ ∀ p q, w = p ++ q → D.Legal (after h p)

@[simp] theorem after_nil (h : V → ℕ) : after h [] = h := by
  funext x; simp [after]

theorem after_append (h : V → ℕ) (u v : List V) :
    after h (u ++ v) = after (after h u) v := by
  funext x
  simp [after, add_assoc]

theorem join {k : V → ℕ} {u v : List V} (hu : D.Walk h g u) (hv : D.Walk g k v) :
    D.Walk h k (u ++ v) := by
  refine ⟨by rw [after_append, hu.1, hv.1], ?_⟩
  intro p q he
  rcases List.append_eq_append_iff.mp he with ⟨s,rfl,_⟩ | ⟨s,hs,_⟩
  · rw [after_append, hu.1]
    exact hv.2 _ _ (by assumption)
  · exact hu.2 _ _ hs

variable [Fintype V]

/-- If an unfinished coordinate is blocked, it is blocked by another
unfinished coordinate with larger total slack. -/
private theorem move (hh : D.Legal h) (hg : D.Legal g) (hne : ∃ x, h x < g x) :
    ∃ x, h x < g x ∧ D.Legal (after h [x]) := by
  let S := univ.filter fun x => h x < g x
  let slack (x y : V) := h y + D.c x y - h x
  have hS : S.Nonempty := by
    obtain ⟨x,hx⟩ := hne
    exact ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  obtain ⟨x,hx,hmax⟩ := exists_max_image S (fun x => ∑ z, slack x z) hS
  have hxg := (mem_filter.mp hx).2
  refine ⟨x,hxg,?_⟩
  intro i j
  by_cases hi : x = i
  · subst i
    by_cases hj : x = j
    · subst j
      exact Nat.le_add_right _ _
    simp only [after, List.count_cons_self, List.count_cons_of_ne hj, List.count_nil, add_zero]
    by_contra! hbad
    have ht : h x = h j + D.c x j := by have := hh x j; omega
    have hjg : h j < g j := by have := hg x j; omega
    apply (not_lt_of_ge (hmax j (mem_filter.mpr ⟨mem_univ _,hjg⟩)))
    apply sum_lt_sum
    · intro z _
      dsimp [slack]
      have := D.tri x j z
      omega
    · refine ⟨x,mem_univ _,?_⟩
      dsimp [slack]
      rw [D.diag]
      have := D.pair x j hj
      omega
  simp only [after, List.count_cons_of_ne hi, List.count_nil, add_zero]
  have := hh i j
  omega

theorem walk {h : V → ℕ} (hh : D.Legal h) (hg : D.Legal g) (hle : ∀ x, h x ≤ g x) :
    ∃ w, D.Walk h g w := by
  by_cases hn : ∃ x, h x < g x
  · obtain ⟨x,hx,hstep⟩ := D.move hh hg hn
    have hm : ∀ y, after h [x] y ≤ g y := by
      intro y
      by_cases he : x = y
      · subst y
        simpa [after] using Nat.succ_le_of_lt hx
      simpa [after, List.count_cons_of_ne he] using hle y
    obtain ⟨w,hw⟩ := walk hstep hg hm
    refine ⟨[x] ++ w,D.join (g := after h [x]) ⟨rfl,?_⟩ hw⟩
    intro p q he
    cases p with
    | nil => simpa using hh
    | cons a p =>
      simp at he
      obtain ⟨rfl,rfl,rfl⟩ := he
      exact hstep
  push Not at hn
  have he : h = g := funext fun x => Nat.le_antisymm (hle x) (hn x)
  subst g
  refine ⟨[],by simp [hh,Walk]⟩
termination_by ∑ i, (g i - h i)
decreasing_by
  apply sum_lt_sum
  · intro i _
    unfold after
    omega
  · refine ⟨x,mem_univ _,?_⟩
    simp [after]
    omega


def point (v : V) (t : ℕ) (x : V) := D.c x v + t

omit [Fintype V] [DecidableEq V] in
theorem legal_point (v : V) (t : ℕ) : D.Legal (D.point v t) := by
  intro x y
  unfold point
  have := D.tri x y v
  omega

/-- Sum directed costs on the way from z to u through the reversed list. -/
def cost (u : V) (z : V) : List V → ℕ
  | [] => D.c z u
  | v :: vs => D.c v u + cost v z vs

def Visits (h : V → ℕ) (w : List V) (v : V) :=
  ∃ p q t, w = p ++ q ∧ after h p = D.point v t

theorem realize (u z : V) (vs : List V) (t : ℕ) :
    ∃ w, D.Walk (D.point u t) (D.point z (t + D.cost u z vs)) w ∧
      ∀ x ∈ u :: vs, D.Visits (D.point u t) w x := by
  induction vs generalizing u t with
  | nil =>
    obtain ⟨w,hw⟩ := D.walk (D.legal_point u t) (D.legal_point z (t + D.c z u))
      (fun x => by unfold point; have := D.tri x z u; omega)
    refine ⟨w,hw,?_⟩
    intro x hx
    obtain rfl := List.mem_singleton.mp hx
    exact ⟨[],w,t,rfl,by funext i; simp [after]⟩
  | cons v vs ih =>
    obtain ⟨w,hw⟩ := D.walk (D.legal_point u t) (D.legal_point v (t + D.c v u))
      (fun x => by unfold point; have := D.tri x v u; omega)
    obtain ⟨w',hw',hv⟩ := ih v (t + D.c v u)
    refine ⟨w ++ w',by rw [cost,← add_assoc]; exact D.join hw hw',?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨[],_,t,rfl,by funext i; simp [after]⟩
    obtain ⟨p,q,s,rfl,he⟩ := hv x hx
    exact ⟨w ++ p,q,s,(List.append_assoc ..).symm,by rw [after_append,hw.1,he]⟩

omit [Fintype V] in
theorem edge_alternates {w : List V} (hw : D.Walk h g w)
    (x y : V) (he : D.c x y + D.c y x = 1) : Alternates x y w := by
  intro p q r hr
  have a := hw.2 p (q ++ r) (by rw [hr,List.append_assoc])
  have b := hw.2 (p ++ q) r hr
  have a₁ := a x y
  have a₂ := a y x
  have b₁ := b x y
  have b₂ := b y x
  simp only [after,List.count_append] at a₁ a₂ b₁ b₂
  omega

omit [Fintype V] in
theorem visits_force {w : List V} {x y : V}
    (hx : D.Visits h w x) (hy : D.Visits h w y) (ha : Alternates x y w) :
    D.c x y + D.c y x ≤ 1 := by
  obtain ⟨p,q,t,hp,ep⟩ := hx
  obtain ⟨r,s,u,hr,er⟩ := hy
  have e₁ := congrFun ep x
  have e₂ := congrFun ep y
  have e₃ := congrFun er x
  have e₄ := congrFun er y
  simp only [after,point,D.diag] at e₁ e₂ e₃ e₄
  rcases List.append_eq_append_iff.mp (hp.symm.trans hr) with ⟨l,rfl,_⟩ | ⟨l,rfl,_⟩
  · have := ha p l s hr
    simp only [List.count_append] at e₃ e₄
    omega
  · have := ha r l q hp
    simp only [List.count_append] at e₁ e₂
    omega

/-- A closed tour covering every vertex produces a uniform word of
exactly its cost. Cost-one round trips are precisely the alternating pairs. -/
theorem tour_word (u : V) (vs : List V) (cover : ∀ v, v ∈ u :: vs) :
    ∃ w : List V, (∀ x, w.count x = D.cost u u vs) ∧
      ∀ x y, x ≠ y → (Alternates x y w ↔ D.c x y + D.c y x = 1) := by
  obtain ⟨w,hw,hv⟩ := D.realize u u vs 0
  refine ⟨w,?_,?_⟩
  · intro x
    have := congrFun hw.1 x
    simpa [after,point] using this
  intro x y hne
  refine ⟨fun ha => ?_,D.edge_alternates hw x y⟩
  have := D.visits_force (hv x (cover x)) (hv y (cover y)) ha
  have := D.pair x y hne
  omega

theorem cost_pos [Nontrivial V] (u : V) (vs : List V) (cover : ∀ v, v ∈ u :: vs) :
    0 < D.cost u u vs := by
  obtain ⟨x,hx⟩ := exists_ne u
  obtain ⟨w,hw,hv⟩ := D.realize u u vs 0
  obtain ⟨p,q,t,rfl,he⟩ := hv x (cover x)
  have e₁ := congrFun he x
  have e₂ := congrFun he u
  have e₃ := congrFun hw.1 u
  simp only [after, point, D.diag, List.count_append] at e₁ e₂ e₃
  have := D.pair x u hx
  omega

end Costs
end KitaevTours
