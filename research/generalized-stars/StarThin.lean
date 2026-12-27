import StarCounts
import Mathlib.Data.List.Permutation
import Mathlib.Data.List.FinRange

/-! # Thinning with a bound depending on the later position

A common heavy later coordinate can be thinned to a small support on every
prefix. Its bound uses only the levels up to the chosen position. The
initial density tests always refer to the original relation.
-/

namespace Stars
open Finset

private theorem largeCell {V I : Type*} [DecidableEq V] [Fintype I]
    {X : Finset V} (ne : X.Nonempty) (P : I → V → Prop)
    (cover : ∀ x ∈ X, ∃ i, P i x) :
    ∃ i, ∃ S ⊆ X, X.card ≤ Fintype.card I * S.card ∧ S.Nonempty ∧
      ∀ x ∈ S, P i x := by
  classical
  let cells := fun i => X.filter (P i)
  obtain ⟨x, hx⟩ := ne
  obtain ⟨j, _⟩ := cover x hx
  obtain ⟨i, _, hi⟩ := univ.exists_max_image (fun i => (cells i).card) ⟨j, mem_univ _⟩
  have sub : X ⊆ univ.biUnion cells := by
    intro z hz
    obtain ⟨k, hk⟩ := cover z hz
    exact mem_biUnion.mpr ⟨k, mem_univ _, mem_filter.mpr ⟨hz, hk⟩⟩
  have bound : X.card ≤ Fintype.card I * (cells i).card := calc
    _ ≤ (univ.biUnion cells).card := card_le_card sub
    _ ≤ ∑ k, (cells k).card := card_biUnion_le
    _ ≤ ∑ _k : I, (cells i).card := sum_le_sum hi
    _ = _ := by simp
  have pos := lt_of_lt_of_le (card_pos.mpr ⟨x, hx⟩) bound
  refine ⟨i, cells i, filter_subset _ _, bound, card_pos.mp ?_, ?_⟩
  · exact Nat.pos_of_mul_pos_left pos
  · intro z hz
    exact (mem_filter.mp hz).2

variable {A : Type*} [DecidableEq A]

/-- Values whose multiplicity in F exceeds the indicated fraction of its size. -/
private def heavy {V : Type*} (F : Finset V) (f : V → A) (N : ℕ) : Finset A :=
  (F.image f).filter fun a => F.card < N * (F.filter fun z => f z = a).card

private theorem heavy_bound {V : Type*} (F : Finset V) (f : V → A) (N : ℕ) :
    (heavy F f N).card ≤ N := by
  by_cases h : F.Nonempty
  · let H := heavy F f N
    apply Nat.le_of_mul_le_mul_right _ (card_pos.mpr h)
    calc
      H.card * F.card = ∑ _a ∈ H, F.card := by simp
      _ ≤ ∑ a ∈ H, N * (F.filter fun z => f z = a).card :=
        sum_le_sum fun _ ha => (mem_filter.mp ha).2.le
      _ = N * (F.filter fun z => f z ∈ H).card := by
        rw [← mul_sum, sum_card_fiberwise_eq_card_filter]
      _ ≤ N * F.card := Nat.mul_le_mul_left _ (card_le_card (filter_subset _ _))
  · simp [not_nonempty_iff_eq_empty.mp h, heavy]

/-- Distribute H into C blocks with capacity Q by embedding it in a rectangle. -/
private theorem blocks {C Q : ℕ} (hc : 0 < C) (H : Finset A) (bound : H.card ≤ C * Q) :
    ∃ colour : A → Fin C, ∀ c, (H.filter fun a => colour a = c).card ≤ Q := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card H ≤ Fintype.card (Fin C × Fin Q) by simpa using bound)
  let colour : A → Fin C := fun a => if h : a ∈ H then (e ⟨a, h⟩).1 else ⟨0, hc⟩
  refine ⟨colour, fun c => ?_⟩
  let B := H.filter fun a => colour a = c
  let inc : B → H := fun b => ⟨b.val, (mem_filter.mp b.property).1⟩
  have fst (b : B) : (e (inc b)).1 = c := by
    have p := mem_filter.mp b.property
    simpa [colour, inc, p.1] using p.2
  have inj : Function.Injective (fun b : B => (e (inc b)).2) := by
    intro b b' h
    have eq := e.injective (Prod.ext ((fst b).trans (fst b').symm) h)
    exact Subtype.ext (congrArg (fun b : H => b.val) eq)
  simpa [B] using Fintype.card_le_of_injective _ inj

variable {r C : ℕ} {R X : Finset (Fin r → A)} {d : ℕ → ℕ}

/-- Keep one common failing split and later coordinate. Within every prefix
fiber keep one block of its heavy outcomes, using the same block number
for every fiber. The capacity is the product for this interval of levels. -/
theorem level_thin_order (l : List (Fin r)) (hc : 0 < C) (ne : X.Nonempty) (sub : X ⊆ R)
    (bad : ∀ x ∈ X, ¬ LevelWorks R d C l x) :
    ∃ S ⊆ X, X.card ≤ (r*r*C) * S.card ∧ ∃ i, 1 ≤ i ∧ i < r ∧ 1 < d i ∧
      ∃ y ∈ l.drop i, ∀ x ∈ S,
        ((fiber S (l.take i).toFinset x).image (fun z => z y)).card ≤
          blockProduct d i (l.idxOf y + 1) := by
  let P := fun (p : Fin r × Fin r) (x : Fin r → A) =>
    let i := p.1.val
    let F := fiber R (l.take i).toFinset x
    1 ≤ i ∧ 1 < d i ∧ p.2 ∈ l.drop i ∧
      F.card < C * blockProduct d i (l.idxOf p.2 + 1) * (F.filter fun z => z p.2 = x p.2).card
  have cover : ∀ x ∈ X, ∃ p, P p x := by
    intro x hx
    have fail := bad x hx
    unfold LevelWorks at fail
    push Not at fail
    obtain ⟨i, hi, hir, hdi, y, hy, hv⟩ := fail
    exact ⟨(⟨i, hir⟩, y), hi, hdi, hy, Nat.lt_of_not_ge hv⟩
  obtain ⟨⟨u, y⟩, Y, yx, first, yn, hy⟩ := largeCell ne P cover
  let i := u.val
  let T := (l.take i).toFinset
  let Q := blockProduct d i (l.idxOf y + 1)
  let f := fun z : Fin r → A => z y
  let H := fun F => heavy F f (C*Q)
  choose colour small using fun F => blocks hc (H F) (heavy_bound F f (C*Q))
  obtain ⟨c, S, sy, second, _, hs⟩ := largeCell yn
    (fun c x => colour (fiber R T x) (f x) = c) (fun x _ => ⟨_, rfl⟩)
  obtain ⟨x, hx⟩ := yn
  obtain ⟨hi, hdi, later, _⟩ := hy x hx
  refine ⟨S, sy.trans yx, ?_, i, hi, u.isLt, hdi, y, later, fun x hx => ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_fin] at first second
    rw [mul_assoc]
    exact first.trans (Nat.mul_le_mul_left _ second)
  · apply le_trans _ (small (fiber R T x) c)
    apply card_le_card
    intro a ha
    obtain ⟨z, hz, rfl⟩ := mem_image.mp ha
    obtain ⟨zs, eq⟩ := mem_fiber.mp hz
    rw [fiber_eq R eq]
    have zR := sub (yx (sy zs))
    exact mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_image_of_mem _ (mem_fiber.mpr ⟨zR, Agree.refl _ _⟩),
        (hy z (sy zs)).2.2.2⟩, hs z zs⟩

end Stars

/-!
# A single good order or a simultaneous interval obstruction

An order witnessing the first alternative always measures conditional
counts in the original relation. In the second alternative the support
bounds are hereditary, so thinning at a later order retains earlier bounds.
-/

namespace Stars
open Finset

variable {r C : ℕ} {A : Type*} [DecidableEq A] {R X : Finset (Fin r → A)} {d : ℕ → ℕ}

private def badAt (S : Finset (Fin r → A)) (d : ℕ → ℕ) (l : List (Fin r)) : Prop :=
  ∃ i, 1 ≤ i ∧ i < r ∧ 1 < d i ∧ ∃ y ∈ l.drop i, ∀ x ∈ S,
    ((fiber S (l.take i).toFinset x).image (fun z => z y)).card ≤ blockProduct d i (l.idxOf y + 1)

private theorem badAt_subset {S : Finset (Fin r → A)} {l : List (Fin r)}
    (sub : S ⊆ X) (h : badAt X d l) : badAt S d l := by
  obtain ⟨i,lo,hi,act,y,hy,small⟩ := h
  refine ⟨i,lo,hi,act,y,hy,fun x hx => ?_⟩
  have fibers : fiber S (l.take i).toFinset x ⊆ fiber X (l.take i).toFinset x := by
    intro z hz
    obtain ⟨zs,eq⟩ := mem_fiber.mp hz
    exact mem_fiber.mpr ⟨sub zs,eq⟩
  exact (card_le_card (image_subset_image fibers)).trans (small x (sub hx))

/-- Each order costs at most a factor of r²C. -/
private theorem thin_many (orders : List (List (Fin r))) (hc : 0 < C)
    (ne : X.Nonempty) (sub : X ⊆ R)
    (bad : ∀ l ∈ orders, ∀ x ∈ X, ¬ LevelWorks R d C l x) :
    ∃ S ⊆ X, X.card ≤ (r*r*C)^orders.length * S.card ∧ ∀ l ∈ orders, badAt S d l := by
  induction orders with
  | nil => exact ⟨X,Subset.refl _,by simp,by simp⟩
  | cons l t ih =>
    obtain ⟨Y,yx,bound,other⟩ := ih (fun k hk => bad k (List.mem_cons_of_mem _ hk))
    have yn : Y.Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty.mp h, card_empty, Nat.mul_zero] at bound
      exact (card_pos.mpr ne).not_ge bound
    obtain ⟨S,sy,step,here⟩ := level_thin_order l hc yn (yx.trans sub)
      (fun x hx => bad l List.mem_cons_self x (yx hx))
    refine ⟨S,sy.trans yx,?_,?_⟩
    · rw [List.length_cons, Nat.pow_succ, Nat.mul_assoc]
      exact bound.trans (Nat.mul_le_mul_left _ step)
    intro k hk
    rcases List.mem_cons.mp hk with rfl | h
    · exact here
    exact badAt_subset sy (other k h)

omit [DecidableEq A] in
private theorem order_iff (l : List (Fin r)) :
    l ∈ (List.finRange r).permutations ↔ l.Nodup ∧ l.toFinset = univ := by
  rw [List.mem_permutations]
  have nd := List.nodup_finRange r
  constructor
  · intro h
    refine ⟨h.nodup_iff.mpr nd, eq_univ_of_forall fun x => ?_⟩
    exact List.mem_toFinset.mpr (h.mem_iff.mpr (List.mem_finRange x))
  rintro ⟨hl,all⟩
  apply (List.perm_ext_iff_of_nodup hl nd).mpr
  intro x
  have hx : x ∈ l.toFinset := all.symm ▸ mem_univ x
  exact iff_of_true (List.mem_toFinset.mp hx) (List.mem_finRange x)

/-- If at least half the relation works in some order, one order accounts
for at least a 1/(2r!) fraction of the relation. Otherwise thin the common
failures once per permutation. -/
theorem level_pigeon (R : Finset (Fin r → A)) (d : ℕ → ℕ) (hc : 0 < C) (ne : R.Nonempty) :
    (∃ l : List (Fin r), l.Nodup ∧ l.toFinset = univ ∧
      ∃ X ⊆ R, (∀ x ∈ X, LevelWorks R d C l x) ∧ R.card ≤ 2 * r.factorial * X.card) ∨
    ∃ S ⊆ R, Obstructing S d ∧ R.card ≤ 2 * (r*r*C)^r.factorial * S.card := by
  classical
  let orders := (List.finRange r).permutations
  let P := orders.toFinset
  let good (l : List (Fin r)) := R.filter (LevelWorks R d C l)
  let G := P.biUnion good
  have len : orders.length = r.factorial := by
    simp only [orders,List.length_permutations,List.length_finRange]
  have count : P.card = r.factorial :=
    (List.toFinset_card_of_nodup (List.nodup_permutations _ (List.nodup_finRange r))).trans len
  by_cases half : R.card ≤ 2 * G.card
  · have pos : P.Nonempty := card_pos.mp (count.symm ▸ Nat.factorial_pos r)
    obtain ⟨l,hl,best⟩ := exists_max_image P (fun k => (good k).card) pos
    obtain ⟨nd,all⟩ := (order_iff l).mp (List.mem_toFinset.mp hl)
    have bound : G.card ≤ P.card * (good l).card :=
      card_biUnion_le.trans (sum_le_card_nsmul P (fun k => (good k).card) _ best)
    refine .inl ⟨l,nd,all,good l,filter_subset _ _,fun _ hx => (mem_filter.mp hx).2,?_⟩
    rw [← count, Nat.mul_assoc]
    exact half.trans (Nat.mul_le_mul_left 2 bound)
  · have sub : G ⊆ R := biUnion_subset.mpr fun l _ => filter_subset _ _
    have split := card_sdiff_add_card_eq_card sub
    have rp := card_pos.mpr ne
    have nonempty : (R \ G).Nonempty := card_pos.mp (by omega)
    have bad (l) (hl : l ∈ orders) (x) (hx : x ∈ R \ G) : ¬ LevelWorks R d C l x := by
      obtain ⟨xr,xg⟩ := mem_sdiff.mp hx
      intro w
      exact xg (mem_biUnion.mpr ⟨l,List.mem_toFinset.mpr hl,mem_filter.mpr ⟨xr,w⟩⟩)
    obtain ⟨S,ss,bound,hit⟩ := thin_many orders hc nonempty sdiff_subset bad
    refine .inr ⟨S,ss.trans sdiff_subset,?_,?_⟩
    · intro l nd enum
      obtain ⟨i,lo,_,active,y,hy,small⟩ := hit l ((order_iff l).mpr ⟨nd,enum⟩)
      obtain ⟨k,hk,entry⟩ := List.mem_drop_iff_getElem.mp hy
      have idx : l.idxOf y = i + k := by
        rw [← entry]
        exact nd.idxOf_getElem _ _
      have length : l.length = Fintype.card (Fin r) := by
        rw [← List.toFinset_card_of_nodup nd, enum, card_univ]
      exact ⟨i,l.idxOf y + 1,lo,by omega,by omega,active,y,
        List.getElem?_idxOf (List.drop_subset _ _ hy),small⟩
    rw [len] at bound
    rw [Nat.mul_assoc 2]
    exact (show R.card ≤ 2*(R \ G).card by omega).trans (Nat.mul_le_mul_left _ bound)

end Stars
