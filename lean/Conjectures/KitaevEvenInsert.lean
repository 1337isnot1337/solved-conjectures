import Conjectures.KitaevOpenInsert
import Conjectures.KitaevTriple

/-!
# Inserting an arbitrary even tour into an open list

A weighted average over cuts selects a block with a favorable sum of
cross costs. Then the average over slots applies to that one block.
-/

namespace KitaevTours.OpenList
open scoped Classical
noncomputable section

variable {V : Type*} {G : SimpleGraph V} {F : Costs V} {S : Finset V}

private theorem concat (F : Costs V) (x y z : V) (xs ys : List V) :
    F.cost x z (xs ++ y :: ys) = F.cost x y xs + F.cost y z ys := by
  induction xs generalizing x with
  | nil => rfl
  | cons v vs ih => simp only [List.cons_append,Costs.cost,ih,add_assoc]

private theorem turn_list (x : V) (xs : List V) : (xs ++ [x]).Perm (x :: xs) :=
  List.perm_append_comm (l₂:=[x])

/-- If the sum of the weighted steps covers the target, one step pays
for the target and the change in potential. The return segment records
the complementary path at the chosen cut. -/
private theorem search (F : Costs V) (q : V → ℕ) (L t : ℕ) (u z : V) (vs ws : List V)
    (h : (vs.length+1)*t + q z ≤ L * F.cost u z vs + q u) :
    ∃ a b ys, ((a :: ys) ++ [b]).Perm (u :: (vs ++ z :: ws)) ∧
      F.cost a b ys + F.c a b = F.cost u z vs + F.cost z u ws ∧
      t + q a ≤ L * F.c a b + q b := by
  induction vs generalizing u ws with
  | nil =>
    simp only [List.length_nil,zero_add,one_mul,Costs.cost] at h
    exact ⟨z,u,ws,turn_list u (z :: ws),Nat.add_comm _ _,h⟩
  | cons v vs ih =>
    rw [Costs.cost,List.length_cons,Nat.add_mul,one_mul,Nat.mul_add] at h
    by_cases e : t + q v ≤ L * F.c v u + q u
    · refine ⟨v,u,vs ++ z :: ws,turn_list u _,?_,e⟩
      rw [concat,Costs.cost]
      omega
    obtain ⟨a,b,ys,perm,eq,ineq⟩ := ih v (ws ++ [u]) (by omega)
    rw [concat F z u v ws [],Costs.cost] at eq
    refine ⟨a,b,ys,perm.trans ?_,?_,ineq⟩
    · simpa only [List.cons_append,List.append_assoc] using turn_list u (v :: (vs ++ z :: ws))
    rw [Costs.cost]
    omega

theorem weighted_cut (F : Costs V) (T : Tour V) (q : V → ℕ) (L t : ℕ)
    (large : 2 ≤ T.nodes.length) (h : T.nodes.length*t ≤ L*T.price F) :
    ∃ a b ys, ((a :: ys) ++ [b]).Perm T.nodes ∧
      F.cost a b ys + F.c a b = T.price F ∧ t + q a ≤ L * F.c a b + q b := by
  obtain ⟨u,vs⟩ := T
  cases vs with
  | nil => simp [Tour.nodes] at large
  | cons v vs =>
    change (vs.length+1+1)*t ≤ L*(F.c v u + F.cost v u vs) at h
    rw [Nat.add_mul,one_mul,Nat.mul_add] at h
    by_cases e : t + q v ≤ L * F.c v u + q u
    · exact ⟨v,u,vs,turn_list u _,Nat.add_comm _ _,e⟩
    obtain ⟨a,b,ys,perm,eq,ineq⟩ := search F q L t v u vs [] (by omega)
    rw [Costs.cost] at eq
    exact ⟨a,b,ys,perm.trans (turn_list u (v :: vs)),eq.trans (Nat.add_comm _ _),ineq⟩

theorem insert_even (graph : ∀ x y, x ≠ y → (F.c x y + F.c y x = 1 ↔ G.Adj x y))
    (T : Tour V) (out : ∀ v ∈ T.nodes, v ∉ S) {m : ℕ} (len : T.nodes.length = 2*m)
    (cheap : T.price F ≤ m) (xs : List V) {r : ℕ}
    (bound : price G S F xs ≤ r) (size : xs.length ≤ 2*r+2) :
    ∃ ys, ys.Perm (T.nodes ++ xs) ∧ price G S F ys ≤ r+m := by
  let L := xs.length+1
  let q (v : V) := 2*potential G S F v xs
  let t := if T.price F = m then L else 0
  have large : 2 ≤ T.nodes.length := by
    simp only [Tour.nodes,List.length_cons] at len ⊢
    omega
  have h : T.nodes.length*t ≤ (2*L)*T.price F := by
    unfold t
    split
    · next he => rw [len,he]; exact le_of_eq (by ring)
    simp
  obtain ⟨a,b,vs,perm,eq,paid⟩ := weighted_cut F T q (2*L) t large h
  by_contra! bad
  let k := r+m-price G S F xs
  have all := slot_bound (xs:=xs) graph a b vs (fun x hx => out x (perm.mem_iff.mp hx)) k
    (fun ys hy => by
      have := bad ys (hy.trans (perm.append_right xs))
      unfold k
      omega)
  have e₁ := congrArg (fun n => L*n) eq
  have e₂ := congrArg (fun n => L*n) (show k + price G S F xs = r+m by unfold k; omega)
  simp only [Nat.mul_add] at e₁ e₂
  have slack : L*price G S F xs + (r-price G S F xs) ≤ L*r := by
    have z := Nat.mul_le_mul_left xs.length bound
    unfold L
    rw [Nat.add_mul,Nat.add_mul xs.length 1 r,one_mul,one_mul]
    omega
  have slack' : L*T.price F + (m-T.price F) ≤ L*m := by
    have z := Nat.mul_le_mul_left xs.length cheap
    unfold L
    rw [Nat.add_mul,Nat.add_mul xs.length 1 m,one_mul,one_mul]
    omega
  have save : 2*(L*T.price F) + L ≤ 2*(L*m) + t := by
    unfold t
    split
    · next he => rw [he]
    next he =>
      have hh := Nat.mul_le_mul_left L (show T.price F + 1 ≤ m by omega)
      rw [Nat.mul_add,mul_one] at hh
      omega
  change L*(k+1) + _ + _ ≤ L*_ + _ + _ at all
  rw [Nat.mul_add,mul_one] at all
  unfold q at paid
  rw [Nat.mul_assoc] at paid
  have : L = xs.length+1 := rfl
  omega

end
end KitaevTours.OpenList
