import Conjectures.KitaevEvenInsert

/-! Averages of exchange costs with an equality case at any chosen cut.
The two sums charge each vertex once for its incoming and outgoing step. -/

namespace KitaevTours.Last
open Finset
open scoped Classical
noncomputable section

variable {V : Type*} {F : Costs V} {T U : Tour V} {a b : V}

def Cut (F : Costs V) (T : Tour V) (a b : V) :=
  ∃ ys, ((a :: ys) ++ [b]).Perm T.nodes ∧ F.cost a b ys + F.c a b = T.price F

theorem any_cut (F : Costs V) (T : Tour V) (large : 2 ≤ T.nodes.length) :
    ∃ a b, Cut F T a b := by
  obtain ⟨a,b,vs,p,h,_⟩ := OpenList.weighted_cut F T (fun _ => 0) 0 0 large (by simp)
  exact ⟨a,b,vs,p,h⟩

private theorem concat (F : Costs V) (x y z : V) (xs ys : List V) :
    F.cost x z (xs ++ y :: ys) = F.cost x y xs + F.cost y z ys := by
  induction xs generalizing x with
  | nil => rfl
  | cons v vs ih => simp only [List.cons_append,Costs.cost,ih,add_assoc]

private theorem turn_list (x : V) (xs : List V) : (xs ++ [x]).Perm (x :: xs) :=
  List.perm_append_comm (l₂:=[x])

def total (xs : List V) (f : V → ℕ) := (xs.map f).sum

theorem total_cons (x : V) (xs : List V) (f : V → ℕ) :
    total (x :: xs) f = f x + total xs f := rfl

theorem total_append (xs ys : List V) (f : V → ℕ) :
    total (xs ++ ys) f = total xs f + total ys f := by simp [total]

theorem total_add (xs : List V) (f g : V → ℕ) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [total_cons,ih]; omega

private theorem segment (f g : V → ℕ) (r L : ℕ)
    (rule : ∀ x y, Cut F T x y → r + L*F.c x y ≤ f x + g y)
    (u z : V) (vs ws : List V) (p : (u :: (vs ++ z :: ws)).Perm T.nodes)
    (eq : F.cost u z vs + F.cost z u ws = T.price F) :
    (vs.length+1)*r + L*F.cost u z vs ≤
      f z + g u + total vs f + total vs g := by
  induction vs generalizing u ws with
  | nil =>
    have h := rule z u ⟨ws,(turn_list u _).trans p,by rw [Costs.cost] at eq; omega⟩
    simpa [total,Costs.cost] using h
  | cons v vs ih =>
    rw [Costs.cost] at eq
    have h := rule v u ⟨vs ++ z :: ws,(turn_list u _).trans p,by rw [concat]; omega⟩
    have perm : (v :: (vs ++ z :: (ws ++ [u]))).Perm T.nodes := by
      apply List.Perm.trans _ p
      simpa only [List.cons_append,List.append_assoc] using turn_list u (v :: (vs ++ z :: ws))
    have lower := ih v (ws ++ [u]) perm (by rw [concat F z u v ws [],Costs.cost]; omega)
    rw [List.length_cons,Nat.add_mul,one_mul,Costs.cost,Nat.mul_add,total_cons,total_cons]
    omega

theorem average_at (f g : V → ℕ) (r L : ℕ)
    (rule : ∀ x y, Cut F T x y → r + L*F.c x y ≤ f x + g y)
    (ab : Cut F T a b) :
    T.nodes.length*r + L*T.price F + (f a + g b) ≤
      total T.nodes f + total T.nodes g + (r + L*F.c a b) := by
  obtain ⟨vs,p,eq⟩ := ab
  have lower := segment f g r L rule a b vs [] p eq
  have sz := p.length_eq
  simp only [List.length_append,List.length_cons,List.length_nil,zero_add] at sz
  have ef : total T.nodes f = total ((a :: vs) ++ [b]) f := (p.map f).sum_eq.symm
  have eg : total T.nodes g = total ((a :: vs) ++ [b]) g := (p.map g).sum_eq.symm
  rw [ef,eg,← sz,← eq,Nat.add_mul,one_mul,Nat.mul_add,total_append,total_append]
  simp only [total_cons,show total [] f = 0 from rfl,show total [] g = 0 from rfl]
  omega

theorem average (f g : V → ℕ) (r L : ℕ)
    (rule : ∀ x y, Cut F T x y → r + L*F.c x y ≤ f x + g y)
    (large : 2 ≤ T.nodes.length) :
    T.nodes.length*r + L*T.price F ≤ total T.nodes f + total T.nodes g := by
  obtain ⟨a,b,c⟩ := any_cut F T large
  have := average_at f g r L rule c
  have := rule a b c
  omega

theorem cross_bound (F : Costs V) (xs ys : List V) :
    total xs (fun x => total ys (F.c x)) + total xs (fun x => total ys (fun y => F.c y x)) ≤
      2*xs.length*ys.length := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    have pair : total ys (F.c x) + total ys (fun y => F.c y x) ≤ 2*ys.length := by
      clear ih
      induction ys with
      | nil => simp [total]
      | cons y ys ih =>
        have : F.c x y + F.c y x ≤ 2 := by
          by_cases e : x = y
          · simp [e,F.diag]
          have := F.pair x y e
          omega
        rw [total_cons,total_cons,List.length_cons]
        omega
    rw [total_cons,total_cons,List.length_cons,Nat.mul_add,mul_one,Nat.add_mul]
    omega

theorem exact_cross (hs : T.nodes.length = 2*T.price F) (ht : U.nodes.length = 2*U.price F)
    (rule : ∀ a b, Cut F T a b → ∀ c d, Cut F U c d →
      F.c a b + F.c c d + 1 ≤ F.c c b + F.c a d)
    (ab : Cut F T a b) {c d : V} (cd : Cut F U c d) :
    F.c c b + F.c a d = F.c a b + F.c c d + 1 := by
  let f (x : V) := total U.nodes (F.c x)
  let g (x : V) := total U.nodes (fun y => F.c y x)
  let r := U.nodes.length + U.price F
  have big : 2 ≤ U.nodes.length := by
    obtain ⟨vs,p,_⟩ := cd
    rw [← p.length_eq,List.length_append,List.length_cons,List.length_singleton]
    omega
  have low (x y : V) (p : Cut F T x y) (u v : V) (q : Cut F U u v) :
      F.c x y + 1 + 1*F.c u v ≤ F.c u y + F.c x v := by
    have := rule x y p u v q
    omega
  have first (x y : V) (p : Cut F T x y) :
      r + U.nodes.length * F.c x y ≤ f x + g y := by
    have h := average (fun u => F.c u y) (F.c x) _ _ (low x y p) big
    rw [Nat.mul_add,mul_one,one_mul] at h
    unfold f g r
    omega
  have outer := average_at f g r U.nodes.length first ab
  have inner := average_at (fun u => F.c u b) (F.c a) _ _ (low a b ab) cd
  have upper : total T.nodes f + total T.nodes g ≤ 2*T.nodes.length*U.nodes.length :=
    cross_bound F _ _
  have eq : T.nodes.length*r + U.nodes.length*T.price F = 2*T.nodes.length*U.nodes.length := by
    unfold r
    rw [hs,ht]
    ring
  rw [eq] at outer
  rw [Nat.mul_add,mul_one,one_mul,one_mul] at inner
  have := rule a b ab c d cd
  unfold f g r at outer
  unfold f g at upper
  omega

end
end KitaevTours.Last
