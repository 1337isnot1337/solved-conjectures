import SparseColourCost

/-!
# Thinning a partial colouring

Choose a uniform function into a set of t labels and keep one label.
Over all functions a vertex has retention probability 1/t, an edge
1/t². The last theorem compares the minima, allowing the colouring
on the thin set to depend on the sample.
-/

namespace SparseColour
open Finset
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {t : ℕ}

def thin (A : Finset V) (i : Fin t) (l : V → Fin t) := A.filter (fun x => l x = i)

private theorem one_coordinate (x : V) (i : Fin t) (choices : V → Finset (Fin t))
    (full : choices x = univ) :
    t * ((Fintype.piFinset choices).filter (fun l => l x = i)).card =
      (Fintype.piFinset choices).card := by
  have h : i ∈ choices x := by simp [full]
  rw [Fintype.card_filter_piFinset_eq_of_mem _ _ h, Fintype.card_piFinset]
  have e := mul_prod_erase univ (fun y => (choices y).card) (mem_univ x)
  simpa only [full,card_univ,Fintype.card_fin] using e

private theorem one (x : V) (i : Fin t) :
    t * (univ.filter (fun l : V → Fin t => l x = i)).card =
      Fintype.card (V → Fin t) := by
  simpa only [Fintype.piFinset_univ,card_univ] using
    one_coordinate x i (fun _ => univ) rfl

private theorem two (x y : V) (ne : x ≠ y) (i : Fin t) :
    t*t * (univ.filter (fun l : V → Fin t => l x = i ∧ l y = i)).card =
      Fintype.card (V → Fin t) := by
  let u : V → Finset (Fin t) := fun _ => univ
  have e := one_coordinate y i (Function.update u x {i})
    (by rw [Function.update_of_ne ne.symm])
  have h : i ∈ u x := mem_univ _
  rw [Fintype.piFinset_update_singleton_eq_filter_piFinset_eq u x h] at e
  simp only [u,Fintype.piFinset_univ,filter_filter] at e
  rw [mul_assoc,e,one]

private theorem count {W : Type*} (P : W → (V → Fin t) → Prop)
    [∀ x, DecidablePred (P x)] (m : ℕ) (A : Finset W)
    (freq : ∀ x ∈ A, m * (univ.filter (P x)).card = Fintype.card (V → Fin t)) :
    m * (∑ l : V → Fin t, (A.filter fun x => P x l).card) =
      Fintype.card (V → Fin t) * A.card := by
  simp only [card_filter]
  rw [sum_comm, mul_sum]
  simp_rw [← card_filter]
  rw [sum_const_nat freq, mul_comm]

theorem charge_thin (G : SimpleGraph V) {k : ℕ} (A : Finset V)
    (i : Fin t) (f : V → Option (Fin k)) :
    t*t * (∑ l, charge G 1 (thin A i l) f) =
      Fintype.card (V → Fin t) * charge G t A f := by
  have h (l) : holes f (thin A i l) = (holes f A).filter (fun x => l x = i) := by
    ext; simp [thin,holes,and_assoc,and_comm]
  have c (l) : conflicts G f (thin A i l) =
      (conflicts G f A).filter (fun e => l e.1 = i ∧ l e.2 = i) := by
    ext ⟨x,y⟩; simp [thin,conflicts,arcs,and_assoc,and_comm,and_left_comm]
  have a := count (fun x l => l x = i) t (holes f A) (fun x _ => one x i)
  have b := count (fun e : V × V => fun l => l e.1 = i ∧ l e.2 = i) (t*t)
    (conflicts G f A) (fun e he => two _ _ (mem_filter.mp (mem_filter.mp he).1).2.ne i)
  simp only [charge,h,c,sum_add_distrib,← mul_sum]
  rw [mul_add, b]
  have ha := congrArg (fun n : ℕ => 2*t*n) a
  nlinarith only [ha]

theorem cost_thin (G : SimpleGraph V) (k : ℕ) (A : Finset V) (i : Fin t) :
    t*t * (∑ l, cost G k 1 (thin A i l)) ≤
      Fintype.card (V → Fin t) * cost G k t A := by
  obtain ⟨f,hf⟩ := attain G k t A
  rw [← hf, ← charge_thin G A i]
  exact Nat.mul_le_mul_left _ (sum_le_sum fun l _ => cost_le G 1 (thin A i l) f)

/-- At unit hole price one can repair every paid conflict without
increasing the bill. Use the lower-ranked endpoint of each bad edge. -/
theorem repair (G : SimpleGraph V) (k : ℕ) (A : Finset V) :
    ∃ f : V → Option (Fin k), conflicts G f A = ∅ ∧
      2*(holes f A).card = cost G k 1 A := by
  obtain ⟨u,hu⟩ := attain G k 1 A
  let r := Fintype.equivFin V
  let L := (conflicts G u A).filter (fun e => r e.1 < r e.2)
  let R := L.image Prod.swap
  let D := L.image Prod.fst
  have less {x y} (m : (x,y) ∈ L) : r x < r y := (mem_filter.mp m).2
  have dis : Disjoint L R := by
    apply disjoint_left.mpr
    intro p hp mp
    obtain ⟨⟨x,y⟩,m,rfl⟩ := mem_image.mp mp
    exact (less m).not_ge (less hp).le
  have turn {x y} (m : (x,y) ∈ conflicts G u A) : (y,x) ∈ conflicts G u A := by
    obtain ⟨a,h,e⟩ := mem_filter.mp m
    obtain ⟨b,c,adj⟩ := (mem_arcs G).mp a
    exact mem_filter.mpr ⟨(mem_arcs G).mpr ⟨c,b,adj.symm⟩,e ▸ h,e.symm⟩
  have inc : L ∪ R ⊆ conflicts G u A := by
    rintro p hp
    rcases mem_union.mp hp with m|m
    · exact (mem_filter.mp m).1
    obtain ⟨⟨x,y⟩,b,rfl⟩ := mem_image.mp m
    exact turn (mem_filter.mp b).1
  have bound := card_le_card inc
  have size : R.card = L.card := card_image_of_injective _ (show
    Function.Injective (@Prod.swap V V) from (Equiv.prodComm V V).injective)
  rw [card_union_of_disjoint dis, size] at bound
  let f (x : V) := if x ∈ D then none else u x
  have om : holes f A ⊆ holes u A ∪ D := by
    intro x m
    obtain ⟨xA,h⟩ := mem_filter.mp m
    by_cases b : x ∈ D
    · exact mem_union_right _ b
    exact mem_union_left _ (mem_filter.mpr ⟨xA, by simpa [f,b] using h⟩)
  have proper : conflicts G f A = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro ⟨x,y⟩ m
    obtain ⟨a,h,e⟩ := mem_filter.mp m
    change f x ≠ none at h
    change f x = f y at e
    have xd : x ∉ D := fun b => h (ite_eq_left b)
    have yd : y ∉ D := fun b => h (e.trans (ite_eq_left b))
    have bad : (x,y) ∈ conflicts G u A :=
      mem_filter.mpr ⟨a,by simpa [f,xd] using h,by simpa [f,xd,yd] using e⟩
    have ne := (mem_arcs G).mp a |>.2.2.ne
    rcases lt_or_gt_of_ne (r.injective.ne ne) with l|l
    · exact xd (mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨bad,l⟩,rfl⟩)
    · exact yd (mem_image.mpr ⟨(y,x),mem_filter.mpr ⟨turn bad,l⟩,rfl⟩)
  have hd : D.card ≤ L.card := card_image_le
  have c := (card_le_card om).trans (card_union_le _ _)
  have lo := cost_le G 1 A f
  simp only [charge,mul_one,proper,card_empty,add_zero] at hu lo
  exact ⟨f,proper,by omega⟩

end
end SparseColour
