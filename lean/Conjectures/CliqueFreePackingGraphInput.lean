import Conjectures.CliqueFreePackingConflictGraph

/-!
# Applying the weighted graph adjustment lemma

Work on just the active cells, with their original normalized
weights. Extend the resulting multipliers by one, the rates of
drops by zero, and every list of flags by the empty list outside
this graph. The local budgets see only active neighbors.
-/

namespace CliqueFreePacking.Drift
open Finset Real Sampling Filter
open scoped Classical
noncomputable section

variable {B V I : Type} [Fintype B] [Fintype V] {k : ℕ} {G : SimpleGraph V}
    {D : B → Board k V} {x : Cell B k V → ℝ} {A g Λ : ℝ} {r : ℕ}

def group {B W : Type} [Fintype W] (part : W → B) (t : B) :=
  univ.filter fun i => part i = t

theorem group_mem {B W : Type} [Fintype W] {part : W → B} {t : B} {i : W} :
    i ∈ group part t ↔ part i = t :=
  mem_filter.trans (and_iff_right (mem_univ _))

structure GraphOperations {W B : Type} [Fintype W] [DecidableEq W] [Fintype I]
    (H : SimpleGraph W) (part : W → B) (w : W → ℝ)
    (d : Adjustment W I) (J : W → Finset I) (center : I → W) (A g Λ : ℝ) : Prop where
  off : ∀ i a, a ∉ J i → d.mult a i = 1
  covered : ∀ a, ∃ i, a ∈ J i
  rate : ∀ i, d.drop i + ∑ a ∈ J i, d.rate a ≤ Λ^4
  upper : ∀ a i, d.mult a i ≤ upper A Λ
  count : ∀ t a, readsCount (group part t) J a ≤ supportCap Λ
  weight : ∀ a, ∑ i, w i * incident (J i) a ≤ supportCap Λ
  budget : ∀ i, d.Budget (neighbors H) w Λ g i
  location : ∀ i, ∀ a ∈ J i, center a ∈ reach (closedNeighbors H) (radius Λ) i

def GraphAdjustments (r : ℕ) (A g Λ : ℝ) :=
  ∀ {W B : Type} [Fintype W] [Fintype B] [DecidableEq W] [DecidableEq B]
    (H : SimpleGraph W) (part : W → B) (w : W → ℝ),
    NoClique H r → PartMatching H part →
    (∀ i, 0 < w i ∧ w i ≤ 1) → (∀ i, load (neighbors H) w i ≤ Λ) →
    ∃ (I : Type) (fi : Fintype I),
      letI := fi
      ∃ (d : Adjustment W I) (J : W → Finset I) (center : I → W),
        GraphOperations H part w d J center A g Λ

variable [DecidableEq B] [DecidableEq V]

def extendFlags (J : Active D → Finset I) (i : Cell B k V) :=
  if hi : i ∈ support D i.1 then J ⟨i,hi⟩ else ∅

def extendAdjustment (d : Adjustment (Active D) I) : Adjustment (Cell B k V) I where
  drop i := if hi : i ∈ support D i.1 then d.drop ⟨i,hi⟩ else 0
  rate := d.rate
  mult a i := if hi : i ∈ support D i.1 then d.mult a ⟨i,hi⟩ else 1
  drop_nonneg i := by split; exact d.drop_nonneg _; exact le_rfl
  rate_nonneg := d.rate_nonneg
  mult_nonneg a i := by split; exact d.mult_nonneg _ _; exact zero_le_one

theorem extend_read (J : Active D → Finset I) (i : Active D) :
    extendFlags J i.val = J i := dite_eq_left i.property

theorem extend_drop (d : Adjustment (Active D) I) (i : Active D) :
    (extendAdjustment d).drop i.val = d.drop i := dite_eq_left i.property

theorem extend_mult (d : Adjustment (Active D) I) (a : I) (i : Active D) :
    (extendAdjustment d).mult a i.val = d.mult a i := dite_eq_left i.property

omit [DecidableEq B] [DecidableEq V] in
private theorem at_home {i : Cell B k V} {t : B} (h : i ∈ support D t) :
    i ∈ support D i.1 := by
  rw [(supported_iff.mp h).1]
  exact h

theorem extend_count (J : Active D → Finset I) (t : B) (a : I) :
    readsCount (group (owner D) t) J a = readsCount (support D t) (extendFlags J) a := by
  unfold readsCount
  refine congrArg Nat.cast (card_bij (fun i _ => i.val) ?_ (fun _ _ _ _ e => Subtype.ext e) ?_)
  · intro i hi
    obtain ⟨h,h'⟩ := mem_filter.mp hi
    have he : i.val.1 = t := (group_mem (part:=owner D)).mp h
    refine mem_filter.mpr ⟨?_,by rw [extend_read]; exact h'⟩
    rw [← he]
    exact i.property
  intro j hj
  obtain ⟨h,h'⟩ := mem_filter.mp hj
  refine ⟨⟨j,at_home h⟩,mem_filter.mpr ⟨group_mem.mpr (supported_iff.mp h).1,?_⟩,rfl⟩
  rw [← extend_read J ⟨j,at_home h⟩]
  exact h'

theorem extend_weight (J : Active D → Finset I) (x : Cell B k V → ℝ) (a : I) :
    (∑ i : Active D, x i.val * incident (J i) a) =
      ∑ i, x i * incident (extendFlags J i) a := by
  let S := univ.filter fun i : Cell B k V => i ∈ support D i.1
  have sub : ∑ i ∈ S, x i * incident (extendFlags J i) a =
      ∑ i, x i * incident (extendFlags J i) a := by
    refine sum_subset (subset_univ _) ?_
    intro i _ hi
    have hn : i ∉ support D i.1 := fun e => hi (mem_filter.mpr ⟨mem_univ _,e⟩)
    simp [extendFlags,hn,incident]
  rw [← sub]
  refine sum_bij (fun i _ => i.val) (fun i _ => mem_filter.mpr ⟨mem_univ _,i.property⟩)
    (fun _ _ _ _ e => Subtype.ext e) ?_ (fun i _ => by rw [extend_read])
  exact fun j hj => ⟨⟨j,(mem_filter.mp hj).2⟩,mem_univ _,rfl⟩

variable [Fintype I]

theorem extend_budget (d : Adjustment (Active D) I) (i : Active D)
    (budget : d.Budget (neighbors (conflictGraph G D)) (fun j => x j.val) Λ g i) :
    (extendAdjustment d).Budget (boardNeighbors G D) x Λ g i.val := by
  let N := neighbors (conflictGraph G D)
  let N' := boardNeighbors G D
  let w := fun j : Active D => x j.val
  have hm (a) : d.multiplierCost N w a i =
      (extendAdjustment d).multiplierCost N' x a i.val := by
    unfold Adjustment.multiplierCost w
    rw [extend_mult]
    refine congrArg (_ + ·) (congrArg (x i.val * ·) (sum_neighbors G fun j => ?_))
    rw [extend_mult]
  have hd : (∑ j ∈ N i, d.drop j * w j) =
      ∑ j ∈ N' i.val, (extendAdjustment d).drop j * x j := by
    exact sum_neighbors G fun j => by rw [extend_drop]
  dsimp only [N,N',w] at hm hd
  unfold Adjustment.Budget at budget ⊢
  simp only [hm,triangles_active,load_active,hd] at budget
  rw [extend_drop]
  exact budget

theorem GraphAdjustments.boards (input : GraphAdjustments r A g Λ) (hA : 0 ≤ A) :
    LocalAdjustments r A g Λ := by
  intro B V _ _ _ _ k G D x free matching _ hx light
  have pos (i : Active D) : 0 < x i.val ∧ x i.val ≤ 1 :=
    ⟨(hx _).2.2.mp i.property,(hx _).2.1⟩
  have cap (i : Active D) :
      load (neighbors (conflictGraph G D)) (fun j => x j.val) i ≤ Λ :=
    (load_active G x i).le.trans (light _ i.property)
  obtain ⟨I,fi,d,J,c,o⟩ := input (conflictGraph G D) (owner D) (fun i => x i.val)
    (conflict_free free D) (conflict_matching matching) pos cap
  let _ := fi
  refine ⟨I,fi,extendAdjustment d,extendFlags J,fun a => owner D (c a),?_,?_⟩
  · refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · intro i a ha
      by_cases hi : i ∈ support D i.1
      · let j : Active D := ⟨i,hi⟩
        rw [show i = j.val from rfl,extend_mult]
        exact o.off j a (by rw [← extend_read J j]; exact ha)
      exact dite_eq_right hi
    · intro a
      obtain ⟨i,hi⟩ := o.covered a
      exact ⟨i.val,by rw [extend_read]; exact hi⟩
    · intro i
      by_cases hi : i ∈ support D i.1
      · let j : Active D := ⟨i,hi⟩
        rw [show i = j.val from rfl,extend_drop,extend_read]
        exact o.rate j
      simp only [extendAdjustment,extendFlags,dite_eq_right hi,sum_empty,add_zero]
      positivity
    · intro a i
      by_cases hi : i ∈ support D i.1
      · exact (extend_mult d a ⟨i,hi⟩).le.trans (o.upper a _)
      have e : (extendAdjustment d).mult a i = 1 := dite_eq_right hi
      rw [e]
      exact one_le_exp_iff.mpr (mul_nonneg hA (sq_nonneg _))
    · intro t a
      rw [← extend_count]
      exact o.count t a
    · intro a
      rw [← extend_weight]
      exact o.weight a
    intro t i hi
    exact extend_budget d ⟨i,at_home hi⟩ (o.budget _)
  intro i hi a ha
  let j : Active D := ⟨i,hi⟩
  have hj : a ∈ J j := by rw [← extend_read J j]; exact ha
  exact project_reach (o.location j a hj)

theorem packing_of_graph_adjustments (hA : 0 ≤ A) (hg : 1 ≤ g)
    (input : ∀ᶠ Λ : ℝ in atTop, GraphAdjustments r A g Λ) :
    ∀ᶠ d : ℝ in atTop, Packing r (1000*exp (2*(g+1))) d :=
  packing_of_adjustments hA hg (input.mono fun _ h => h.boards hA)

end
end CliqueFreePacking.Drift
