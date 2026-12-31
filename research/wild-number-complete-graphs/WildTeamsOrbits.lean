import WildTeamsThirtyOne
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators

/-!
# Forgetting the slot labels

The first nine rows are AAB, BBC, CCA in three groups. Two transversal
seeds follow in team order, with a designated point in the first one.
As in the order-21 count, the binding constraint on multiplicity is the
number of row and slot permutations that can be read back.
-/

namespace WildExchange.Teams
open Finset Cyclic

def label (p : Port) : ℕ := if p.1.val < 9 then team p else p.2.val

structure Ordered (T : Point → ℕ) (a : Point) (P : Line) : Prop where
  root : P none = none
  fixed : P (some (9,0)) = a
  groups : ∀ p, T (P (some p)) = label p

private def read (P Q : Line) (p : Port) :=
  (P.symm (Q (some p))).getD (0,0)

variable {T : Point → ℕ} {a : Point} {P Q : Line}

private theorem actual (h : Ordered T a P) (k : Ordered T a Q) (p : Port) :
    P (some (read P Q p)) = Q (some p) := by
  have ne : P.symm (Q (some p)) ≠ none := by
    intro e
    have t : Q (some p) = Q none := (P.symm_apply_eq.mp e).trans (h.root.trans k.root.symm)
    cases Q.injective t
  obtain ⟨u,hu⟩ := Option.ne_none_iff_exists'.mp ne
  unfold read
  rw [hu]
  exact (P.symm_apply_eq.mp hu).symm

private theorem reads (h : Ordered T a P) (k : Ordered T a Q)
    (same : together P = together Q) (p q : Port) :
    (read P Q p).1 = (read P Q q).1 ↔ p.1 = q.1 := by
  have step : together P (P (some (read P Q p))) (P (some (read P Q q))) ↔
      together Q (Q (some p)) (Q (some q)) := by rw [actual h k,actual h k,same]
  simpa only [together,name,Equiv.symm_apply_apply,Option.map_some,Option.some.injEq] using step

private def atRow (i j : Fin 3) : Block := ⟨3*i.val+j.val,by omega⟩
private def groupOf (b : Block) : Fin 3 := ⟨b.val/3%3,by omega⟩
private def indexOf (b : Block) : Fin 3 := ⟨b.val%3,by omega⟩
private def bit (i : Fin 3) : Fin 2 := ⟨i.val%2,by omega⟩
private def flip (v : Fin 2) := if v = 0 then Equiv.refl (Fin 3) else Equiv.swap 0 1

private theorem identity_rows : ∀ i j,
    groupOf (atRow i j) = i ∧ indexOf (atRow i j) = j ∧ (atRow i j).val < 9 := by
  decide +kernel

private theorem split_at : ∀ b : Block, b.val < 9 → atRow (groupOf b) (indexOf b) = b := by
  decide +kernel

/-- Only the three rows of one type and the first two slots can move.
The point a distinguishes the transversal seeds. -/
private theorem finite_rows : ∀ b d : Block, ∀ i j k : Fin 3,
    (b = 9 ↔ d = 9) → i ≠ j → i ≠ k → j ≠ k →
    label (b,0) = label (d,i) → label (b,1) = label (d,j) → label (b,2) = label (d,k) →
    if b.val < 9 then
      d = atRow (groupOf b) (indexOf d) ∧
        flip (bit i) 0 = i ∧ flip (bit i) 1 = j ∧ flip (bit i) 2 = k
    else d = b ∧ i = 0 ∧ j = 1 ∧ k = 2 := by decide +kernel

private def target (P Q : Line) (b : Block) := (read P Q (b,0)).1
private def state (P Q : Line) (b : Block) := bit (read P Q (b,0)).2

private theorem rows (h : Ordered T a P) (k : Ordered T a Q)
    (same : together P = together Q) (b : Block) :
    if b.val < 9 then
      target P Q b = atRow (groupOf b) (indexOf (target P Q b)) ∧
        ∀ i, read P Q (b,i) = (target P Q b,flip (state P Q b) i)
    else ∀ i, read P Q (b,i) = (b,i) := by
  let d := target P Q b
  let f (i : Fin 3) := (read P Q (b,i)).2
  have pull (i) : read P Q (b,i) = (d,f i) :=
    Prod.ext ((reads h k same _ _).mpr rfl) rfl
  have inj : Function.Injective f := by
    intro i j e
    have r := (actual h k (b,i)).symm.trans ((congrArg (fun p => P (some p))
      ((pull i).trans ((congrArg (Prod.mk d) e).trans (pull j).symm))).trans (actual h k (b,j)))
    exact congrArg Prod.snd (Option.some.inj (Q.injective r))
  have lab (i) : label (b,i) = label (d,f i) := by
    rw [← pull,← k.groups,← h.groups,actual h k]
  have seed : b = 9 ↔ d = 9 := by
    have t := (reads h k same (b,0) (9,0)).symm
    have fixed : read P Q (9,0) = (9,0) := by
      simp [read,k.fixed,← h.fixed]
    rw [fixed] at t
    exact t
  have z := finite_rows b d (f 0) (f 1) (f 2) seed (inj.ne (by decide))
    (inj.ne (by decide)) (inj.ne (by decide)) (lab 0) (lab 1) (lab 2)
  split
  · rw [ite_eq_left ‹b.val < 9›] at z
    refine ⟨z.1,?_⟩
    intro i
    rw [pull]
    refine Prod.ext rfl ?_
    change f i = flip (bit (f 0)) i
    fin_cases i
    · exact z.2.1.symm
    · exact z.2.2.1.symm
    exact z.2.2.2.symm
  rw [ite_eq_right ‹¬b.val < 9›] at z
  intro i
  rw [pull,z.1]
  refine Prod.ext rfl ?_
  change f i = i
  fin_cases i
  · exact z.2.1
  · exact z.2.2.1
  exact z.2.2.2


private abbrev Style := (Fin 3 → Equiv.Perm (Fin 3)) × (Fin 3 → Fin 3 → Fin 2)

private def reorder (P : Line) (e : Style) : Point → Point
  | none => P none
  | some (b,i) =>
    let u := groupOf b
    let v := indexOf b
    if b.val < 9 then P (some (atRow u (e.1 u v),flip (e.2 u v) i))
    else P (some (b,i))

private theorem code (h : Ordered T a P) (k : Ordered T a Q)
    (same : together P = together Q) : ∃ e : Style, reorder P e = Q := by
  let f := fun u v => indexOf (target P Q (atRow u v))
  have result (u v) : target P Q (atRow u v) = atRow u (f u v) := by
    have r := rows h k same (atRow u v)
    rw [ite_eq_left (identity_rows u v).2.2,(identity_rows u v).1] at r
    exact r.1
  have inj (u) : Function.Injective (f u) := by
    intro v w e
    have ht : target P Q (atRow u v) = target P Q (atRow u w) := by
      rw [result,result,e]
    have eq : atRow u v = atRow u w :=
      (reads h k same (atRow u v,0) (atRow u w,0)).mp ht
    exact (identity_rows u v).2.1.symm.trans
      ((congrArg indexOf eq).trans (identity_rows u w).2.1)
  let σ := fun u => Equiv.ofBijective (f u) (Finite.injective_iff_bijective.mp (inj u))
  let e : Style := (σ,fun u v => state P Q (atRow u v))
  refine ⟨e,?_⟩
  funext p
  rcases p with _|⟨b,i⟩
  · exact h.root.trans k.root.symm
  have t := rows h k same b
  rw [← actual h k]
  unfold reorder
  dsimp only
  split
  · have hb := ‹b.val < 9›
    rw [ite_eq_left hb] at t
    change P (some (atRow (groupOf b) (f (groupOf b) (indexOf b)),
      flip (state P Q (atRow (groupOf b) (indexOf b))) i)) = _
    rw [← result,split_at b hb,t.2]
  rw [ite_eq_right ‹¬b.val < 9›] at t
  rw [t]

theorem multiplicity (L : Finset Line) (fix : ∀ Q ∈ L, Ordered T a Q)
    (same : ∀ P ∈ L, ∀ Q ∈ L, together P = together Q) : L.card ≤ 110592 := by
  classical
  rcases L.eq_empty_or_nonempty with rfl|⟨P,hp⟩
  · simp
  have ex (Q : ↥L) : ∃ e : Style, reorder P e = Q.val :=
    code (fix P hp) (fix Q.val Q.property) (same P hp _ Q.property)
  choose g hg using ex
  have inj : Function.Injective g := by
    intro X Y eq
    apply Subtype.ext
    apply Equiv.ext
    exact congrFun ((hg X).symm.trans ((congrArg (reorder P) eq).trans (hg Y)))
  have h := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_coe] at h
  refine h.trans ?_
  simp only [Style,Fintype.card_prod,Fintype.card_fun,Fintype.card_perm,Fintype.card_fin]
  decide

/-- The partition is recorded by its unlabelled same-block relation. -/
theorem distinct_count (L : Finset Line) (fix : ∀ Q ∈ L, Ordered T a Q)
    [DecidableEq (Point → Point → Prop)] :
    L.card ≤ (L.image together).card * 110592 := by
  have hs : ∀ P ∈ L, together P ∈ L.image together :=
    fun _ h => mem_image_of_mem _ h
  have h := sum_fiberwise_of_maps_to hs (fun _ : Line => (1 : ℕ))
  simp only [sum_const,Nat.nsmul_eq_mul,mul_one] at h
  rw [← h,← Nat.nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro t _
  refine multiplicity _ (T := T) (a := a)
    (fun Q hQ => fix Q (mem_filter.mp hQ).1) ?_
  exact fun _ hp _ hq => (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
end WildExchange.Teams
