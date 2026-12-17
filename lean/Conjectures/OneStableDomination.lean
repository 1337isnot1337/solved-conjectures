import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-!
# One-stable dominating sets

The definitions and statement are the catalogue mission for issue #995.
The history records the forced vertices and the new vertex bought at each.
At each step we maximize the number of forced incidences up to that step.
The budget is charged by columns and the lower bound by rows of this matrix.
-/


namespace Prove2MeOneStableDomination

abbrev Strategy := (n : ℕ) → SimpleGraph (Fin n) → Finset (Fin n)

def Dominates {n : ℕ} (G : SimpleGraph (Fin n)) (D : Finset (Fin n)) : Prop :=
  ∀ v, v ∈ D ∨ ∃ u ∈ D, G.Adj v u

noncomputable def optimum {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  sInf {k : ℕ | ∃ D : Finset (Fin n), Dominates G D ∧ D.card=k}

noncomputable def earlierNeighbors {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    ℕ := by
  classical
  exact (Finset.univ.filter (fun u : Fin n => u<v ∧ G.Adj v u)).card

noncomputable def arrivalDegree {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  Finset.univ.sup (earlierNeighbors G)

def previous {n : ℕ} (G : SimpleGraph (Fin (n+1))) : SimpleGraph (Fin n) :=
  G.comap Fin.castSucc

def lift {n : ℕ} (D : Finset (Fin n)) : Finset (Fin (n+1)) :=
  D.map ⟨Fin.castSucc, Fin.castSucc_injective _⟩

def recourse (S : Strategy) {n : ℕ} (G : SimpleGraph (Fin (n+1))) : ℕ :=
  let old := lift (S n (previous G))
  let new := S (n+1) G
  (old \ new).card+(new \ old).card

noncomputable def ratio (d : ℕ) : ℝ :=
  2*(d : ℝ)+1/2+Real.sqrt (3*(d : ℝ)^2+3*(d : ℝ)+1/4)

open Finset
open scoped Classical
noncomputable section

variable {n : ℕ}

/-- A closed neighbourhood restricted to vertices already available. -/
def can (G : SimpleGraph (Fin n)) (v w : Fin n) : Prop :=
  w = v ∨ (w < v ∧ G.Adj v w)

def tally (G : SimpleGraph (Fin n)) (F : Finset (Fin n)) (v w : Fin n) :=
  (F.filter fun i => i ≤ v ∧ can G i w).card

structure Run (G : SimpleGraph (Fin n)) where
  forced : Finset (Fin n)
  buy : Fin n → Fin n
  inj : Set.InjOn buy ↑forced
  max : ∀ v ∈ forced, ∀ w, can G v w → tally G forced v w ≤ tally G forced v (buy v)
  cover : Dominates G (forced.image buy)

def Run.chosen {G : SimpleGraph (Fin n)} (r : Run G) := r.forced.image r.buy

variable {G : SimpleGraph (Fin (n+1))}

@[simp] private theorem lift_cast (s : Finset (Fin n)) (v : Fin n) :
    v.castSucc ∈ lift s ↔ v ∈ s := by
  simp [lift]

@[simp] private theorem cast_can (v w : Fin n) :
    can G v.castSucc w.castSucc ↔ can (previous G) v w := by
  simp [can, previous]

@[simp] private theorem cast_tally (F : Finset (Fin n)) (v w : Fin n) :
    tally G (lift F) v.castSucc w.castSucc = tally (previous G) F v w := by
  unfold tally
  have eq : (lift F).filter (fun i => i ≤ v.castSucc ∧ can G i w.castSucc) =
      lift (F.filter fun i => i ≤ v ∧ can (previous G) i w) := by
    simp [lift, filter_map]
  rw [eq]
  exact card_map _

@[simp] private theorem last_tally (F : Finset (Fin (n+1))) (v : Fin n) (w : Fin (n+1)) :
    tally G (insert (Fin.last n) F) v.castSucc w = tally G F v.castSucc w := by
  simp [tally, filter_insert, not_le.mpr (Fin.castSucc_lt_last v)]

private theorem old_max (r : Run (previous G)) (v : Fin n) (hv : v ∈ r.forced)
    (w : Fin (n+1)) (hw : can G v.castSucc w) :
    tally G (lift r.forced) v.castSucc w ≤
      tally G (lift r.forced) v.castSucc (r.buy v).castSucc := by
  induction w using Fin.lastCases with
  | last =>
    rcases hw with h | ⟨h, _⟩
    · exact (ne_of_lt (Fin.castSucc_lt_last v) h.symm).elim
    · exact (not_lt_of_ge (Fin.le_last _) h).elim
  | cast w =>
    rw [cast_tally, cast_tally]
    exact r.max v hv w ((cast_can v w).mp hw)

private theorem lifted_chosen (r : Run (previous G)) (p : Fin (n+1) → Fin (n+1))
    (hp : ∀ i, p (Fin.castSucc i) = (r.buy i).castSucc) :
    (lift r.forced).image p = lift r.chosen := by
  ext x
  simp [Run.chosen, lift, hp]

private theorem grow (r : Run (previous G)) :
    ∃ s : Run G, lift r.chosen ⊆ s.chosen ∧ (s.chosen \ lift r.chosen).card ≤ 1 := by
  let t := Fin.last n
  let R := univ.filter (can G t)
  let F := insert t (lift r.forced)
  have ht : t ∈ R := mem_filter.mpr ⟨mem_univ _, Or.inl rfl⟩
  obtain ⟨x, hx, hbest⟩ := exists_max_image R (tally G F t) ⟨t, ht⟩
  let p : Fin (n+1) → Fin (n+1) := Fin.lastCases x (fun i => (r.buy i).castSucc)
  have hp : ∀ i, p (Fin.castSucc i) = (r.buy i).castSucc := by simp [p]
  have pt : p t = x := by simp [p, t]
  have himg := lifted_chosen r p hp
  have hnew : F.image p = insert x (lift r.chosen) := by unfold F; rw [image_insert, himg, pt]
  have hinj : Set.InjOn p ↑(lift r.forced) := by
    intro i hi j hj h
    obtain ⟨i, hif, rfl⟩ := mem_map.mp hi
    obtain ⟨j, hjf, rfl⟩ := mem_map.mp hj
    change p i.castSucc = p j.castSucc at h
    rw [hp, hp] at h
    exact congrArg Fin.castSucc (r.inj hif hjf (Fin.castSucc_injective _ h))
  have hmax : ∀ v ∈ lift r.forced, ∀ w, can G v w →
      tally G (lift r.forced) v w ≤ tally G (lift r.forced) v (p v) := by
    intro v hv w hw
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hv
    change tally G _ i.castSucc _ ≤ tally G _ i.castSucc (p i.castSucc)
    rw [hp]
    exact old_max r i hi w hw
  have cover : ∀ D : Finset (Fin (n+1)), lift r.chosen ⊆ D →
      (∃ y ∈ D, can G t y) → Dominates G D := by
    intro D sub ht v
    induction v using Fin.lastCases with
    | last =>
      obtain ⟨y, hy, h⟩ := ht
      rcases h with rfl | ⟨_, e⟩
      · exact Or.inl hy
      · exact Or.inr ⟨_, hy, e⟩
    | cast i =>
      rcases r.cover i with h | ⟨u, h, e⟩
      · exact Or.inl (sub ((lift_cast r.chosen i).mpr h))
      · exact Or.inr ⟨_, sub ((lift_cast r.chosen u).mpr h), e⟩
  by_cases hit : ∃ y ∈ lift r.chosen, can G t y
  · have hc : Dominates G ((lift r.forced).image p) := by rw [himg]; exact cover _ (by rfl) hit
    refine ⟨⟨lift r.forced, p, hinj, hmax, hc⟩, ?_⟩
    change lift r.chosen ⊆ (lift r.forced).image p ∧ ((lift r.forced).image p \ lift r.chosen).card ≤ 1
    simp [himg]
  · have fresh : x ∉ (lift r.forced).image p := by
      rw [himg]
      exact fun h => hit ⟨x, h, (mem_filter.mp hx).2⟩
    have hinj' : Set.InjOn p ↑F := by
      intro i hi j hj h
      rcases mem_insert.mp hi with rfl | hi <;> rcases mem_insert.mp hj with rfl | hj
      · rfl
      · exact (fresh (mem_image.mpr ⟨_, hj, h.symm.trans pt⟩)).elim
      · exact (fresh (mem_image.mpr ⟨_, hi, h.trans pt⟩)).elim
      · exact hinj hi hj h
    have hmax' : ∀ v ∈ F, ∀ w, can G v w → tally G F v w ≤ tally G F v (p v) := by
      intro v hv w hw
      rcases mem_insert.mp hv with hv | hv
      · subst v
        rw [pt]
        exact hbest w (mem_filter.mpr ⟨mem_univ _, hw⟩)
      · obtain ⟨i, hi, rfl⟩ := mem_map.mp hv
        change tally G (insert (Fin.last n) _) i.castSucc _ ≤
          tally G (insert (Fin.last n) _) i.castSucc _
        rw [last_tally, last_tally]
        exact hmax _ ((lift_cast _ i).mpr hi) w hw
    have hc : Dominates G (F.image p) := by
      rw [hnew]
      exact cover _ (subset_insert _ _) ⟨x, mem_insert_self .., (mem_filter.mp hx).2⟩
    refine ⟨⟨F, p, hinj', hmax', hc⟩, ?_⟩
    change lift r.chosen ⊆ F.image p ∧ _
    rw [hnew]
    refine ⟨subset_insert _ _, ?_⟩
    change (F.image p \ _).card ≤ 1
    rw [hnew]
    exact card_le_one.mpr (by
      intro a ha b hb
      exact ((mem_insert.mp (mem_sdiff.mp ha).1).resolve_right (mem_sdiff.mp ha).2).trans
        ((mem_insert.mp (mem_sdiff.mp hb).1).resolve_right (mem_sdiff.mp hb).2).symm)

private def play : ∀ (n : ℕ) (G : SimpleGraph (Fin n)), Run G
  | 0, _ => ⟨∅, id, by simp, by simp, fun v => Fin.elim0 v⟩
  | n+1, G => (grow (play n (previous G))).choose

private def algorithm : Strategy := fun n G => (play n G).chosen

private theorem stable (n : ℕ) (G : SimpleGraph (Fin (n+1))) :
    lift (algorithm n (previous G)) ⊆ algorithm (n+1) G ∧ recourse algorithm G ≤ 1 := by
  have h := (grow (G := G) (play n (previous G))).choose_spec
  unfold recourse algorithm
  have e : play (n+1) G = (grow (G := G) (play n (previous G))).choose := by rw [play]
  simp only [e, sdiff_eq_empty_iff_subset.mpr h.1, card_empty, zero_add]
  exact h


/-- The sum of the within-fibre ranks is triangular. -/
private theorem ranks (A : Finset (Fin n)) :
    A.card^2 + A.card = 2 * ∑ v ∈ A, (A.filter (· ≤ v)).card := by
  induction A using Finset.induction_on_max with
  | empty => simp
  | insert a s h ih =>
    have ha : a ∉ s := fun ha => (lt_irrefl a) (h a ha)
    have eq : (insert a s).filter (· ≤ a) = insert a s := by
      apply filter_true_of_mem
      intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · exact le_rfl
      · exact (h _ hi).le
    have swap : ∑ i ∈ s, ((insert a s).filter (· ≤ i)).card =
        ∑ i ∈ s, (s.filter (· ≤ i)).card := by
      apply sum_congr rfl
      intro i hi
      rw [filter_insert, ite_eq_right (not_le.mpr (h i hi))]
    rw [sum_insert ha, eq, swap, card_insert_of_notMem ha]
    nlinarith

variable {H : SimpleGraph (Fin n)}

private theorem score_budget (r : Run H) :
    ∑ v ∈ r.forced, tally H r.forced v (r.buy v) ≤ (arrivalDegree H + 1) * r.forced.card := by
  let col := fun w => (r.forced.filter fun i => can H i w).card
  calc
    _ ≤ ∑ v ∈ r.forced, col (r.buy v) := by
      refine sum_le_sum fun v _ => card_le_card ?_
      exact fun i hi => mem_filter.mpr ⟨(mem_filter.mp hi).1, (mem_filter.mp hi).2.2⟩
    _ = ∑ w ∈ r.chosen, col w := (sum_image r.inj).symm
    _ ≤ ∑ w, col w := sum_le_sum_of_subset (subset_univ _)
    _ = ∑ v ∈ r.forced, (univ.filter (can H v)).card := by
      simp only [col, card_filter]
      rw [sum_comm]
    _ ≤ ∑ _v ∈ r.forced, (arrivalDegree H + 1) := by
      refine sum_le_sum fun v _ => ?_
      have sub : univ.filter (can H v) ⊆ insert v (univ.filter fun u => u < v ∧ H.Adj v u) := by
        intro i hi
        rcases (mem_filter.mp hi).2 with h | h
        · exact mem_insert.mpr (Or.inl h)
        · exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _, h⟩))
      have le : earlierNeighbors H v ≤ arrivalDegree H := le_sup (f := earlierNeighbors H) (mem_univ v)
      exact (card_le_card sub).trans ((card_insert_le ..).trans (Nat.add_le_add_right le _))
    _ = _ := by simp [mul_comm]

private theorem assigned {S : Finset (Fin n)} (dom : Dominates H S) :
    ∃ f : Fin n → Fin n, ∀ v, f v ∈ S ∧ (f v = v ∨ H.Adj v (f v)) := by
  have ex : ∀ v, ∃ w ∈ S, w = v ∨ H.Adj v w := by
    intro v
    rcases dom v with hv | ⟨u, hu, he⟩
    · exact ⟨v, hv, Or.inl rfl⟩
    · exact ⟨u, hu, Or.inr he⟩
  exact Classical.axiomOfChoice ex

private theorem fibres_card {S : Finset (Fin n)} {f : Fin n → Fin n} (hf : ∀ v, f v ∈ S)
    (A : Finset (Fin n)) : (∑ w ∈ S, (A.filter fun v => f v = w).card) = A.card := by
  rw [sum_card_fiberwise_eq_card_filter, filter_true_of_mem (fun i _ => hf i)]

/-- Charge all forward assignments to earlier neighbours of the optimum. -/
private theorem forward_bound (r : Run H) {S : Finset (Fin n)} {f : Fin n → Fin n}
    (hf : ∀ v, f v ∈ S ∧ (f v = v ∨ H.Adj v (f v))) :
    r.forced.card ≤ (r.forced.filter fun v => f v ≤ v).card + arrivalDegree H * S.card := by
  let B := r.forced.filter fun v => v < f v
  have bound : B.card ≤ arrivalDegree H * S.card := by
    rw [← fibres_card (fun v => (hf v).1) B]
    calc
      _ ≤ ∑ _ ∈ S, arrivalDegree H := by
        refine sum_le_sum fun w _ => ?_
        refine le_trans ?_ (le_sup (f := earlierNeighbors H) (mem_univ w))
        refine card_le_card ?_
        intro i hi
        obtain ⟨hib, rfl⟩ := mem_filter.mp hi
        have elt := (mem_filter.mp hib).2
        exact mem_filter.mpr ⟨mem_univ _, elt, ((hf i).2.resolve_left (ne_of_gt elt)).symm⟩
      _ = _ := by simp [mul_comm]
  have cut := card_filter_add_card_filter_not (s := r.forced) (fun v => v < f v)
  simp only [not_lt] at cut
  unfold B at bound
  omega

private theorem backward_bound (r : Run H) {S : Finset (Fin n)} {f : Fin n → Fin n}
    (hf : ∀ v, f v ∈ S ∧ (f v = v ∨ H.Adj v (f v))) :
    let a := (r.forced.filter fun v => f v ≤ v).card
    a^2 + a * S.card ≤ 2 * (arrivalDegree H + 1) * r.forced.card * S.card := by
  let A := r.forced.filter fun v => f v ≤ v
  let T := fun w => A.filter fun v => f v = w
  let cost := fun v => tally H r.forced v (r.buy v)
  have key : ∀ w ∈ S, (T w).card ^ 2 + (T w).card ≤ 2 * ∑ i ∈ T w, cost i := by
    intro w _
    rw [ranks]
    apply Nat.mul_le_mul_left
    refine sum_le_sum fun i hi => ?_
    have inc : ∀ j ∈ T w, j ∈ r.forced ∧ can H j w := by
      intro j hj
      obtain ⟨hja, rfl⟩ := mem_filter.mp hj
      obtain ⟨hjf, le⟩ := mem_filter.mp hja
      exact ⟨hjf, (hf j).2.imp_right fun e => ⟨lt_of_le_of_ne le e.ne.symm, e⟩⟩
    refine le_trans ?_ (r.max i (inc i hi).1 w (inc i hi).2)
    apply card_le_card
    intro j hj
    obtain ⟨hj, le⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨(inc j hj).1, le, (inc j hj).2⟩
  have fiber : ∑ w ∈ S, ∑ v ∈ T w, cost v = ∑ v ∈ A, cost v :=
    sum_fiberwise_of_maps_to (fun v _ => (hf v).1) cost
  have eq : ∑ w ∈ S, (T w).card = A.card := fibres_card (fun v => (hf v).1) A
  have agg := sum_le_sum key
  rw [sum_add_distrib, eq, ← mul_sum, fiber] at agg
  have small : ∑ v ∈ A, cost v ≤ (arrivalDegree H + 1) * r.forced.card :=
    (sum_le_sum_of_subset (filter_subset _ _)).trans (score_budget r)
  have cs := sq_sum_le_card_mul_sum_sq (s := S) (f := fun w => (T w).card)
  rw [eq, Nat.cast_id] at cs
  change A.card^2 + A.card * S.card ≤ _
  nlinarith [Nat.mul_le_mul_left S.card (agg.trans (Nat.mul_le_mul_left 2 small))]

private theorem quadratic (u a d k : ℕ) (h : u ≤ a + d*k)
    (b : a^2 + a*k ≤ 2*(d+1)*u*k) : (u : ℝ) ≤ ratio d * k := by
  have h' : (u : ℝ) ≤ a + (d : ℝ) * k := by exact_mod_cast h
  have b' : (a : ℝ)^2 + (a : ℝ)*k ≤ 2*((d : ℝ)+1)*u*k := by exact_mod_cast b
  let q := 3*(d : ℝ)^2 + 3*(d : ℝ) + 1/4
  have hq : 0 ≤ q := by unfold q; positivity
  have sq : ((a : ℝ) - (d+1/2 : ℝ)*k)^2 ≤ (Real.sqrt q * k)^2 := by
    rw [mul_pow, Real.sq_sqrt hq]
    unfold q
    nlinarith only [b', mul_le_mul_of_nonneg_left h'
      (show 0 ≤ 2*((d : ℝ)+1)*k by positivity)]
  have small := (le_abs_self _).trans (sq_le_sq.mp sq)
  rw [abs_of_nonneg (by positivity : 0 ≤ Real.sqrt q * k)] at small
  unfold ratio
  unfold q at small
  linarith

theorem one_stable_approximation :
    ∃ S : Strategy,
      (∀ n (G : SimpleGraph (Fin n)),
        Dominates G (S n G) ∧ ((S n G).card : ℝ) ≤ ratio (arrivalDegree G)*optimum G) ∧
      (∀ n (G : SimpleGraph (Fin (n+1))),
        lift (S n (previous G)) ⊆ S (n+1) G ∧ recourse S G ≤ 1) := by
  refine ⟨algorithm, ?_, stable⟩
  intro n G
  let r := play n G
  refine ⟨r.cover, ?_⟩
  have opt : ∃ S, Dominates G S ∧ S.card = optimum G :=
    Nat.sInf_mem (s := {k : ℕ | ∃ S : Finset (Fin n), Dominates G S ∧ S.card = k})
      ⟨_, r.chosen, r.cover, rfl⟩
  obtain ⟨S, hs, hcard⟩ := opt
  obtain ⟨f, hf⟩ := assigned hs
  change ((r.forced.image r.buy).card : ℝ) ≤ _
  rw [card_image_of_injOn r.inj, ← hcard]
  exact quadratic _ _ _ _ (forward_bound r hf) (backward_bound r hf)

end
end Prove2MeOneStableDomination
