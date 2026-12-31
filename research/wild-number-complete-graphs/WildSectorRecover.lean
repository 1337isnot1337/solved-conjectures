import WildSectorFamily

/-!
# Recovering the schedule

A colour using two different homes specifies all three origins.
Hence if each origin has a prism which actually changes, even
the unlabelled collection of partner maps determines the schedule.
-/

namespace WildExchange.Sectors.Rows
open Cyclic Pairs

private theorem birth {v w : Vector3} {f g : Choices}
    (h : column v f = column w g) (d : Radius) :
    get v (f d) = get w (f d) ∧
      get v (f d+2) - get v (f d+1) = get w (f d+2) - get w (f d+1) := by
  let a : Block := ⟨d.val,by omega⟩
  let j := f d
  have take (k : Layer) :
      basic j v (some (get v k+a,k)) = basic j w (some (get v k+a,k)) := by
    have at_d : radius v (some (get v k+a,k)) = d := by
      have calc1 : ∀ (i : Block) (b : Radius),
          min ((i+⟨b.val,by omega⟩)-i).val (11-((i+⟨b.val,by omega⟩)-i).val) = b.val :=
        by decide +kernel
      exact Fin.ext (calc1 (get v k) d)
    have e := congrFun h (some (get v k+a,k))
    rw [column,column,at_d] at e
    rw [← same_layer _ _ _ _ _ e] at e
    exact e
  constructor
  · have e := take j
    have inj : ∀ a b c : Block, reflect a c = reflect b c → a = b := by decide +kernel
    simp only [basic,ite_true] at e
    split_ifs at e with p q q
    · exact p.symm.trans q
    exact inj _ _ _ (congrArg Prod.fst (Option.some.inj e))
  have e := take (j+1)
  have ne : ∀ i : Layer, i+1 ≠ i := by decide
  have opp : ∀ i : Layer, 2*i-(i+1) = i+2 := by decide
  have arith : ∀ x y z : Block, x-y+z = x+(z-y) := by decide +kernel
  simp only [basic,ite_eq_right (ne j),opp,arith,Option.some.injEq,Prod.mk.injEq,and_true] at e
  exact add_left_cancel e

theorem recovered {v w : Vector3} {f g : Choices}
    (h : column v f = column w g) {d : Radius} (ne : f d ≠ f 0) : v = w := by
  obtain ⟨x,y⟩ := birth h 0
  have z := (birth h d).1
  generalize f 0 = i at x y ne
  generalize f d = j at z ne
  have opt : ∀ k l : Layer, l ≠ k → l = k+1 ∨ l = k+2 := by decide
  have a : get v (i+1) = get w (i+1) ∧ get v (i+2) = get w (i+2) := by
    rcases opt i j ne with rfl|rfl
    · rw [z] at y
      exact ⟨z,sub_left_inj.mp y⟩
    rw [z] at y
    exact ⟨sub_right_inj.mp y,z⟩
  have all : ∀ k l : Layer, l = k ∨ l = k+1 ∨ l = k+2 := by decide
  suffices t : get v = get w from congrArg tab t
  funext k
  rcases all i k with rfl|rfl|rfl
  · exact x
  · exact a.1
  exact a.2

abbrev Active := Block → {g : Fin 5 → Equiv.Perm Layer // g ≠ fun _ => Equiv.refl Layer}

def active (g : Active) : Plan := fun t => (g t).val

theorem active_count : Fintype.card Active = (6^5-1)^11 := by
  simp [Active,Block,Layer,Fintype.card_subtype_compl,Fintype.card_perm]
  decide +kernel

theorem recover_rows {b c u v : Row} (g : Active) (k : Plan)
    (same : ∀ p, ∃ q, mate b c (active g) p = mate u v k q) : b = u ∧ c = v := by
  have eq (t : Block) : b t = u t ∧ c t = v t := by
    have ex : ∃ (d : Fin 5) (j : Layer), active g t d j ≠ j := by
      by_contra! all
      exact (g t).property (funext fun d => Equiv.ext fun j => all d j)
    obtain ⟨d,j,e⟩ := ex
    obtain ⟨q,h⟩ := same (t,j)
    let r : Radius := ⟨d.val+1,by omega⟩
    have m : select (active g) (t,j) r ≠ select (active g) (t,j) 0 := by
      have pos : r ≠ 0 := fun h => by
        have ne := congrArg Fin.val h
        simp [r] at ne
      have a : (⟨(r.val-1)%5,Nat.mod_lt _ (by decide)⟩ : Fin 5) = d :=
        Fin.ext (by simp [r])
      simpa only [select,choose,ite_eq_right pos,a,ite_true,Equiv.refl_apply] using e
    have z : point b c t = point u v q.1 := recovered h m
    simp only [point,Prod.mk.injEq] at z
    rw [z.1]
    rw [z.1] at z
    exact z.2
  exact ⟨funext fun t => (eq t).1,funext fun t => (eq t).2⟩

end WildExchange.Sectors.Rows
