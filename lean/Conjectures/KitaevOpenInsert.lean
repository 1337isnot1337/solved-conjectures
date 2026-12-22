import Conjectures.KitaevOpenCost
import Mathlib.Tactic.Linarith

/-! Insertion in an open list. If no placement of a block meets the
budget, sum the mandatory increases over all slots, including both ends.
For a matched edge the two possible orientations are added together. -/

namespace KitaevTours.OpenList
open scoped Classical
noncomputable section

variable {V : Type*} {G : SimpleGraph V} {S : Finset V} {F : Costs V}
  {a b : V} {xs : List V}

def countIn (S : Finset V) : List V → ℕ
  | [] => 0
  | v :: vs => (if v ∈ S then 1 else 0) + countIn S vs

private def incoming (G : SimpleGraph V) (S : Finset V) (F : Costs V) (p : Option V) (a : V) :=
  p.elim 0 fun v => step G S F v a

private def segment (G : SimpleGraph V) (S : Finset V) (F : Costs V) (p : Option V)
    (xs : List V) := p.elim (price G S F xs) fun v => cost G S F v xs

private theorem start (p : Option V) (v : V) (vs : List V) :
    segment G S F p (v::vs) = incoming G S F p v + cost G S F v vs := by
  cases p <;> simp [segment,incoming,price,cost]

private def charge (G : SimpleGraph V) (S : Finset V) (F : Costs V) (a b : V) : List V → ℕ
  | [] => 0
  | v :: vs => step G S F b v + step G S F v a + charge G S F a b vs

private theorem all_slots (block : List V) (r k : ℕ)
    (inside : ∀ p ys, segment G S F p (block ++ ys) = incoming G S F p a + r + cost G S F b ys)
    (p : Option V)
    (bad : ∀ ys, ys.Perm (block ++ xs) →
      segment G S F p xs + k < segment G S F p ys) :
    (xs.length+1)*(k+1) + segment G S F p xs ≤
      incoming G S F p a + (xs.length+1)*r + charge G S F a b xs := by
  induction xs generalizing p with
  | nil =>
    have h := bad _ (List.Perm.refl _)
    rw [inside,cost] at h
    simp only [List.length_nil,zero_add,one_mul,charge]
    omega
  | cons v vs ih =>
    have ht := ih (some v) (by
      intro ys hys
      have h := bad (v::ys) ((hys.cons v).trans List.perm_middle.symm)
      rw [start,start] at h
      change cost G S F v vs + k < cost G S F v ys
      omega)
    have h := bad _ (List.Perm.refl _)
    rw [inside,cost,start] at h
    change (vs.length+1)*(k+1) + cost G S F v vs ≤
      step G S F v a + (vs.length+1)*r + charge G S F a b vs at ht
    rw [start,charge,List.length_cons,Nat.add_mul,Nat.add_mul (vs.length+1) 1 r]
    simp only [one_mul] at *
    omega

private theorem opposite (graph : ∀ x y, x ≠ y → (F.c x y + F.c y x = 1 ↔ G.Adj x y))
    (x y : V) :
    step G S F x y + step G S F y x ≤ 2 + (if x ∈ S then 1 else 0) := by
  by_cases eq : x = y
  · subst y
    simp [step,F.diag]
  by_cases adj : G.Adj x y
  · have h := (graph x y eq).mpr adj
    simp only [step,adj,adj.symm,and_true]
    split_ifs <;> omega
  have h := F.pair x y eq
  have rev : ¬G.Adj y x := fun he => adj he.symm
  simp only [step,adj,rev,and_false,ite_false]
  omega

private theorem single_bound (graph : ∀ x y, x ≠ y → (F.c x y + F.c y x = 1 ↔ G.Adj x y))
    (a : V) (xs : List V) :
    charge G S F a a xs ≤ 2 * xs.length + countIn S xs := by
  induction xs with
  | nil => simp [charge,countIn]
  | cons v vs ih =>
    have h := opposite (S:=S) graph v a
    rw [charge,List.length_cons,countIn]
    omega

private theorem pair_bound (graph : ∀ x y, x ≠ y → (F.c x y + F.c y x = 1 ↔ G.Adj x y))
    (ha : a ∉ S) (hb : b ∉ S) (xs : List V) :
    charge G S F a b xs + charge G S F b a xs ≤ 4 * xs.length := by
  induction xs with
  | nil => simp [charge]
  | cons v vs ih =>
    have h := opposite (S:=S) graph a v
    have g := opposite (S:=S) graph b v
    rw [ite_eq_right ha] at h
    rw [ite_eq_right hb] at g
    rw [charge,charge,List.length_cons]
    omega

/-- The incoming cost of a vertex across the old list. Differences of
these potentials telescope when the cuts run around an inserted tour. -/
def potential (G : SimpleGraph V) (S : Finset V) (F : Costs V) (a : V) : List V → ℕ
  | [] => 0
  | x :: xs => step G S F x a + potential G S F a xs

private theorem charge_le (graph : ∀ x y, x ≠ y → (F.c x y + F.c y x = 1 ↔ G.Adj x y))
    (hb : b ∉ S) (a : V) (xs : List V) :
    charge G S F a b xs + potential G S F b xs ≤ 2*xs.length + potential G S F a xs := by
  induction xs with
  | nil => simp [potential,charge]
  | cons x xs ih =>
    have h := opposite (S:=S) graph b x
    rw [ite_eq_right hb] at h
    rw [charge,potential,potential,List.length_cons]
    omega

private theorem inside_cost (G : SimpleGraph V) (S : Finset V) (F : Costs V)
    (a b : V) (vs : List V) (out : ∀ x ∈ a :: vs, x ∉ S) (ys : List V) :
    cost G S F a ((vs ++ [b]) ++ ys) = F.cost a b vs + cost G S F b ys := by
  induction vs generalizing a with
  | nil => simp [cost,step,out a List.mem_cons_self,Costs.cost]
  | cons v vs ih =>
    have h := ih v (fun x hx => out x (List.mem_cons_of_mem _ hx))
    simp only [List.cons_append,cost,step,ite_eq_right (show ¬(a ∈ S ∧ G.Adj a v) from
      fun e => out a List.mem_cons_self e.1),add_zero,h,Costs.cost,add_assoc]

theorem slot_bound (graph : ∀ x y, x ≠ y → (F.c x y + F.c y x = 1 ↔ G.Adj x y))
    (a b : V) (vs : List V) (out : ∀ x ∈ (a :: vs) ++ [b], x ∉ S)
    (k : ℕ) (bad : ∀ ys, ys.Perm (((a :: vs) ++ [b]) ++ xs) →
      price G S F xs + k < price G S F ys) :
    (xs.length+1)*(k+1) + price G S F xs + potential G S F b xs ≤
      (xs.length+1)*F.cost a b vs + 2*xs.length + potential G S F a xs := by
  have inside (p : Option V) (ys : List V) :
      segment G S F p (((a :: vs) ++ [b]) ++ ys) =
        incoming G S F p a + F.cost a b vs + cost G S F b ys := by
    rw [List.cons_append,List.cons_append,start,inside_cost G S F a b vs
      (fun x hx => out x (List.mem_append_left _ hx)),add_assoc]
  have h : (xs.length+1)*(k+1) + price G S F xs ≤
      0 + (xs.length+1)*F.cost a b vs + charge G S F a b xs :=
    all_slots (G:=G) (S:=S) (F:=F) (a:=a) (b:=b) (xs:=xs)
      ((a :: vs) ++ [b]) (F.cost a b vs) k inside none bad
  have := charge_le graph (out b (by simp)) a xs
  omega

theorem insert_vertex (graph : ∀ x y, x ≠ y → (F.c x y + F.c y x = 1 ↔ G.Adj x y))
    (a : V) {r : ℕ} (hr : 1 ≤ r) (h : price G S F xs + 2 ≤ r + countIn S xs) :
    ∃ ys, List.Perm ys (a :: xs) ∧ price G S F ys + 2 ≤ r + countIn S xs + 1 := by
  by_contra! hn
  let k := r + countIn S xs - 1 - price G S F xs
  have ht := all_slots (G:=G) (S:=S) (F:=F) (a:=a) (b:=a) (xs:=xs) [a] 0 k
    (fun p ys => by simp only [List.cons_append,List.nil_append,start,add_zero]) none (by
      intro ys hy
      have hh := hn ys hy
      change price G S F xs + k < price G S F ys
      unfold k
      omega)
  change (xs.length+1)*(k+1) + price G S F xs ≤ 0 + _ + _ at ht
  have hk : 1 ≤ k := by unfold k; omega
  have hs := single_bound (S:=S) graph a xs
  rcases hk.eq_or_lt with he|he
  · have he' : price G S F xs + 2 = r + countIn S xs := by unfold k at he; omega
    rw [← he] at ht
    omega
  have hlen : countIn S xs ≤ xs.length := by
    clear ht hn hs h hk he
    induction xs with
    | nil => simp [countIn]
    | cons v vs ih => rw [countIn,List.length_cons]; split <;> omega
  have := Nat.mul_le_mul_left (xs.length+1) (show 3 ≤ k+1 by omega)
  omega

theorem insert_matched (graph : ∀ x y, x ≠ y → (F.c x y + F.c y x = 1 ↔ G.Adj x y))
    (ha : a ∉ S) (hb : b ∉ S) (adj : G.Adj a b)
    {r : ℕ} (h : price G S F xs ≤ r) (size : xs.length ≤ 2*r+2) :
    ∃ ys, List.Perm ys (a :: b :: xs) ∧ price G S F ys ≤ r+1 := by
  by_contra! hn
  let k := r + 1 - price G S F xs
  have bad (ys : List V) (hy : ys.Perm (a::b::xs)) : price G S F xs + k < price G S F ys := by
    have := hn ys hy
    unfold k
    omega
  have aux (x y : V) (perm : List.Perm (x::y::xs) (a::b::xs)) :
      (xs.length+1)*(k+1) + price G S F xs ≤
        0 + (xs.length+1)*step G S F x y + charge G S F x y xs := by
    exact all_slots (G:=G) (S:=S) (F:=F) (a:=x) (b:=y) (xs:=xs) [x,y] (step G S F x y) k
      (fun p ys => by simp only [List.cons_append,List.nil_append,start,cost,add_assoc])
      none (fun ys hy => bad ys (hy.trans perm))
  have pair : step G S F a b + step G S F b a = 1 := by
    simp only [step,ha,hb,false_and,ite_false,add_zero]
    rw [add_comm]
    exact (graph _ _ adj.ne).mpr adj
  have eq := congrArg (fun t => (xs.length+1)*t) pair
  simp only [Nat.mul_add,mul_one] at eq
  have left := aux a b (List.Perm.refl _)
  have right := aux b a (List.Perm.swap _ _ _)
  have both := pair_bound graph ha hb xs
  by_cases full : price G S F xs = r
  · have he : k = 1 := by unfold k; omega
    rw [he] at left right
    omega
  have := Nat.mul_le_mul_left (xs.length+1) (show 3 ≤ k+1 by unfold k; omega)
  omega

end
end KitaevTours.OpenList
