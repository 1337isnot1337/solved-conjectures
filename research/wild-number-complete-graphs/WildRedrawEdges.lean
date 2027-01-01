import WildSupportSteiner

/-!
# Ordinary matching edges retained after a redraw

Name the colours before and after by the same root mates. For one
colour, an old and a new label on the same triple are precisely a
common ordinary edge. Count both of its endpoints.
-/

namespace WildFour.Factorization.Rooted.Design.Redraw
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype V] [Fintype C]
  (F G : Factorization V C) (z : V)

/-- Endpoints of ordinary edges that are unchanged in colour d. -/
def kept (d : C) :=
  ((pool z).erase (F.mate d z)).filter fun x => G.mate d x = F.mate d x

private def triple (d : C) (x : V) : Finset V := {F.mate d z,x,F.mate d x}

omit [Fintype C] in
private theorem ordinary {d : C} {x : V} (hx : x ∈ (pool z).erase (F.mate d z)) :
    triple F z d x ∈ (pool z).powersetCard 3 := by
  obtain ⟨out,inX⟩ := mem_erase.mp hx
  have ne := (mem_erase.mp inX).1
  have other : F.mate d x ≠ z := fun e => out ((F.invol d x).symm.trans (congrArg _ e))
  refine mem_powersetCard.mpr ⟨?_,card_eq_three.mpr
    ⟨_,_,_,out.symm,(F.mate_inj d).ne ne.symm,(F.ne d x).symm,rfl⟩⟩
  simp [triple,insert_subset_iff,pool,F.ne,ne,other]

theorem mate_mem {T : Finset V} (h : T ∈ (pool z).powersetCard 3) {d : C}
    (hd : d ∈ F.doubles (insert z T)) : F.mate d z ∈ T :=
  (mem_insert.mp ((closes F z h d).mp hd z (mem_insert_self ..))).resolve_left (F.ne d z)

private theorem recover {T : Finset V} (ht : T ∈ (pool z).powersetCard 3) {d : C}
    (hd : d ∈ F.doubles (insert z T)) {x : V} (hx : x ∈ T.erase (F.mate d z)) :
    triple F z d x = T := by
  obtain ⟨sub,size⟩ := mem_powersetCard.mp ht
  have inX := (mem_erase.mp hx).2
  have ne : F.mate d x ≠ z := fun e =>
    (mem_erase.mp hx).1 ((F.invol d x).symm.trans (congrArg _ e))
  have other := (mem_insert.mp ((closes F z ht d).mp hd x (mem_insert_of_mem inX))).resolve_left ne
  have card := (mem_powersetCard.mp (ordinary F z (erase_subset_erase _ sub hx))).2
  exact eq_of_subset_of_card_le (insert_subset (mate_mem F z ht hd)
    (insert_subset inX (singleton_subset_iff.mpr other))) (by rw [size,card])

private theorem two [DecidableEq C] (d : C) (name : G.mate d z = F.mate d z) :
    (kept F G z d).card = 2 * ((blocks F z).filter fun T =>
      d ∈ F.doubles (insert z T) ∧ d ∈ G.doubles (insert z T)).card := by
  let B := (blocks F z).filter fun T =>
    d ∈ F.doubles (insert z T) ∧ d ∈ G.doubles (insert z T)
  have maps : Set.MapsTo (triple F z d) (kept F G z d : Set V) B := by
    intro x hx
    obtain ⟨ok,agree⟩ := mem_filter.mp hx
    have h := ordinary F z ok
    have a : d ∈ F.doubles (insert z (triple F z d x)) := by
      rw [closes F z h]
      simp [triple,F.invol]
    have b : d ∈ G.doubles (insert z (triple F z d x)) := by
      rw [closes G z h]
      simp [triple,← name,← agree,G.invol]
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨h,card_pos.mpr ⟨d,a⟩⟩,a,b⟩
  rw [card_eq_sum_card_fiberwise maps,Nat.mul_comm]
  refine sum_const_nat fun T ht => ?_
  obtain ⟨old,a,b⟩ := mem_filter.mp ht
  have h := (mem_filter.mp old).1
  have eq : (kept F G z d).filter (fun x => triple F z d x = T) = T.erase (F.mate d z) := by
    ext x
    rw [mem_filter]
    constructor
    · rintro ⟨hx,rfl⟩
      exact mem_erase.mpr ⟨(mem_erase.mp (mem_filter.mp hx).1).1,by simp [triple]⟩
    intro hx
    have x₁ := recover F z h a hx
    have x₂ := recover G z h b (show x ∈ T.erase (G.mate d z) by rw [name]; exact hx)
    refine ⟨mem_filter.mpr ⟨erase_subset_erase _ (mem_powersetCard.mp h).1 hx,?_⟩,x₁⟩
    have m : G.mate d x ∈ triple F z d x := by rw [x₁,← x₂]; simp [triple]
    have ne : x ≠ z := (mem_erase.mp ((mem_powersetCard.mp h).1 (mem_erase.mp hx).2)).1
    simpa [triple,← name,(G.mate_inj d).ne ne,G.ne] using m
  rw [eq,card_erase_of_mem (mate_mem F z h a),(mem_powersetCard.mp h).2]

variable [DecidableEq C] (S : Finset C)

/-- The number λ of ordinary edges that retain their label in S. -/
def unchanged := ∑ T ∈ blocks F z,
  (S ∩ F.doubles (insert z T) ∩ G.doubles (insert z T)).card

theorem endpoints (names : ∀ d, G.mate d z = F.mate d z) :
    (∑ d ∈ S, (kept F G z d).card) = 2 * unchanged F G z S := by
  rw [sum_congr rfl (fun d _ => two F G z d (names d)),← mul_sum]
  simp_rw [card_filter]
  rw [sum_comm,unchanged]
  refine congrArg (2 * ·) (sum_congr rfl fun T _ => ?_)
  rw [← card_filter]
  apply congrArg Finset.card
  ext d
  simp

theorem label_total (nv : Fintype.card V = 34) :
    (∑ T ∈ blocks F z, (S ∩ F.doubles (insert z T)).card) = 16 * S.card := by
  have h := endpoints F F z S (fun _ => rfl)
  have row (d : C) (_ : d ∈ S) : (kept F F z d).card = 32 := by
    rw [kept,filter_true_of_mem (fun _ _ => rfl),
      card_erase_of_mem (show F.mate d z ∈ pool z by simp [pool,F.ne]),size z nv]
  rw [sum_const_nat row] at h
  simp only [unchanged,inter_assoc,inter_self] at h
  omega

end WildFour.Factorization.Rooted.Design.Redraw
