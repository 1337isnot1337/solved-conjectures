/-
An optimal online matching policy for nested hidden sets, after
`results/random-order-online-matching/policy.md`.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace NestedHiddenPolicy

open Finset

noncomputable section

/-- A request names a pool and the chance `μ m` of each particular neighbour set of size `m`
inside the pool. -/
structure Request where
  pool : ℕ
  μ : ℕ → ℝ

variable {A : Type} [Fintype A] [DecidableEq A] (T : Finset (A → ℕ))

/-- The weight left after seeing the neighbours `S` of a request from pool `j`: a label of
type `t` lies in the pools numbered `t` and above. -/
def seen (j : ℕ) (S : Finset A) (w : (A → ℕ) → ℝ) : (A → ℕ) → ℝ :=
  fun τ => if ∀ x ∈ S, τ x ≤ j then w τ else 0

/-- The total weight. -/
def mass (w : (A → ℕ) → ℝ) : ℝ := ∑ τ ∈ T, w τ

/-- The hypotheses on the requests: nonnegative chances which sum to one on every
assignment. -/
def Proper (rs : List Request) : Prop :=
  ∀ r ∈ rs, (∀ m, 0 ≤ r.μ m) ∧
    ∀ τ ∈ T, ∑ S : Finset A, r.μ S.card * (if ∀ x ∈ S, τ x ≤ r.pool then 1 else 0) = 1

/-- The best choice between passing and matching a free neighbour. -/
def best (pass : ℝ) (options : Finset A) (take : A → ℝ) : ℝ :=
  (insert pass (options.image take)).max' (insert_nonempty _ _)

omit [Fintype A] [DecidableEq A] in
theorem le_best_pass (pass : ℝ) (o : Finset A) (take : A → ℝ) : pass ≤ best pass o take :=
  le_max' _ _ (mem_insert_self _ _)

omit [Fintype A] [DecidableEq A] in
theorem le_best_take (pass : ℝ) {o : Finset A} (take : A → ℝ) {x : A} (h : x ∈ o) :
    take x ≤ best pass o take :=
  le_max' _ _ (mem_insert_of_mem (mem_image_of_mem _ h))

omit [Fintype A] [DecidableEq A] in
theorem best_le {pass b : ℝ} {o : Finset A} {take : A → ℝ} (hp : pass ≤ b)
    (ht : ∀ x ∈ o, take x ≤ b) : best pass o take ≤ b := by
  refine max'_le _ _ _ fun y hy => ?_
  rcases mem_insert.1 hy with rfl | hy
  · exact hp
  · obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    exact ht x hx

/-- The optimal unnormalised expected number of further matches, with free labels `F`. -/
def value : List Request → Finset A → ((A → ℕ) → ℝ) → ℝ
  | [], _, _ => 0
  | r :: rs, F, w => ∑ S : Finset A, r.μ S.card *
      best (value rs F (seen r.pool S w)) (S ∩ F)
        fun x => mass T (seen r.pool S w) + value rs (F.erase x) (seen r.pool S w)

/-- The smallest pool in which each label has appeared, after seeing `S` from pool `j`. -/
def lower (j : ℕ) (S : Finset A) (cap : A → ℕ) : A → ℕ :=
  fun x => if x ∈ S then min (cap x) j else cap x

/-- A neighbour of largest cap. -/
noncomputable def pick (cap : A → ℕ) (o : Finset A) (h : o.Nonempty) : A :=
  (exists_max_image o cap h).choose

omit [Fintype A] [DecidableEq A] in
theorem pick_mem (cap : A → ℕ) (o : Finset A) (h : o.Nonempty) : pick cap o h ∈ o :=
  (exists_max_image o cap h).choose_spec.1

omit [Fintype A] [DecidableEq A] in
theorem le_pick (cap : A → ℕ) (o : Finset A) (h : o.Nonempty) {x : A} (hx : x ∈ o) :
    cap x ≤ cap (pick cap o h) :=
  (exists_max_image o cap h).choose_spec.2 x hx

/-- The policy which matches a free neighbour of largest cap whenever there is one. -/
noncomputable def greedy : List Request → Finset A → (A → ℕ) → ((A → ℕ) → ℝ) → ℝ
  | [], _, _, _ => 0
  | r :: rs, F, cap, w => ∑ S : Finset A, r.μ S.card *
      if h : (S ∩ F).Nonempty then
        mass T (seen r.pool S w)
          + greedy rs (F.erase (pick (lower r.pool S cap) (S ∩ F) h)) (lower r.pool S cap)
              (seen r.pool S w)
      else greedy rs F (lower r.pool S cap) (seen r.pool S w)

/-- A deterministic policy sees the earlier neighbour sets and the present one. Its earlier
choices are determined by these. -/
abbrev Policy (A : Type) := List (Finset A) → Finset A → Option A

/-- The unnormalised expected number of matches of a policy. An illegal choice is a pass. -/
def play (π : Policy A) : List Request → List (Finset A) → Finset A → ((A → ℕ) → ℝ) → ℝ
  | [], _, _, _ => 0
  | r :: rs, h, F, w => ∑ S : Finset A, r.μ S.card *
      match π h S with
      | some x =>
        if x ∈ S ∩ F then
          mass T (seen r.pool S w) + play π rs (h ++ [S]) (F.erase x) (seen r.pool S w)
        else play π rs (h ++ [S]) F (seen r.pool S w)
      | none => play π rs (h ++ [S]) F (seen r.pool S w)

theorem proper_head {r : Request} {rs : List Request} (h : Proper T (r :: rs)) :
    (∀ m, 0 ≤ r.μ m) ∧
      ∀ τ ∈ T, ∑ S : Finset A, r.μ S.card * (if ∀ x ∈ S, τ x ≤ r.pool then 1 else 0) = 1 :=
  h r List.mem_cons_self

theorem proper_tail {r : Request} {rs : List Request} (h : Proper T (r :: rs)) : Proper T rs :=
  fun q hq => h q (List.mem_cons_of_mem _ hq)

theorem seen_nonneg {j : ℕ} {S : Finset A} {w : (A → ℕ) → ℝ} (hw : ∀ τ, 0 ≤ w τ)
    (τ : A → ℕ) : 0 ≤ seen j S w τ := by
  rw [seen]
  split_ifs
  exacts [hw τ, le_rfl]

/-- No policy does better than the optimal value. -/
theorem play_le_value (π : Policy A) {rs : List Request} (ok : Proper T rs)
    (h : List (Finset A)) (F : Finset A) (w : (A → ℕ) → ℝ) :
    play T π rs h F w ≤ value T rs F w := by
  induction rs generalizing h F w with
  | nil => exact le_rfl
  | cons r rs ih =>
    have ih := ih (proper_tail T ok)
    refine sum_le_sum fun S _ => mul_le_mul_of_nonneg_left ?_ ((proper_head T ok).1 _)
    have pass : play T π rs (h ++ [S]) F (seen r.pool S w)
        ≤ best (value T rs F (seen r.pool S w)) (S ∩ F)
          fun x => mass T (seen r.pool S w) + value T rs (F.erase x) (seen r.pool S w) :=
      (ih _ _ _).trans (le_best_pass _ _ _)
    split
    · next x _ =>
      split_ifs with hx
      · refine le_trans ?_ (le_best_take _ _ hx)
        exact add_le_add le_rfl (ih _ _ _)
      · exact pass
    · exact pass

/-- The chances of the neighbour sets preserve the total weight. -/
theorem sum_mass {r : Request} {rs : List Request} (ok : Proper T (r :: rs))
    (w : (A → ℕ) → ℝ) : ∑ S : Finset A, r.μ S.card * mass T (seen r.pool S w) = mass T w := by
  simp only [mass, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun τ hτ => ?_
  have : ∀ S : Finset A, r.μ S.card * seen r.pool S w τ
      = r.μ S.card * (if ∀ x ∈ S, τ x ≤ r.pool then 1 else 0) * w τ := by
    intro S
    rw [seen]
    split_ifs <;> ring
  simp only [this, ← sum_mul, (proper_head T ok).2 τ hτ, one_mul]

/-- Matching now costs at most the one match already gained. -/
theorem value_le_match {rs : List Request} (ok : Proper T rs) (F : Finset A) (v : A)
    (w : (A → ℕ) → ℝ) (hw : ∀ τ, 0 ≤ w τ) :
    value T rs F w ≤ mass T w + value T rs (F.erase v) w := by
  induction rs generalizing F w with
  | nil =>
    simp only [value, add_zero]
    exact sum_nonneg fun τ _ => hw τ
  | cons r rs ih =>
    have ih := ih (proper_tail T ok)
    rw [value, value, ← sum_mass T ok w, ← sum_add_distrib]
    refine sum_le_sum fun S _ => ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ ((proper_head T ok).1 _)
    set w' := seen r.pool S w with hw'
    have pos : ∀ τ, 0 ≤ w' τ := seen_nonneg hw
    refine best_le ((ih F w' pos).trans (add_le_add le_rfl (le_best_pass _ _ _))) fun x hx => ?_
    refine add_le_add le_rfl ?_
    by_cases e : x = v
    · subst e
      exact le_best_pass _ _ _
    refine (ih (F.erase x) w' pos).trans ?_
    rw [erase_right_comm]
    refine le_best_take (o := S ∩ F.erase v) _
      (fun y => mass T w' + value T rs ((F.erase v).erase y) w') ?_
    rw [mem_inter] at hx ⊢
    exact ⟨hx.1, mem_erase.2 ⟨e, hx.2⟩⟩

omit [Fintype A] [DecidableEq A] in
theorem mass_add (a b : (A → ℕ) → ℝ) : mass T (a + b) = mass T a + mass T b :=
  sum_add_distrib

theorem seen_add (j : ℕ) (S : Finset A) (a b : (A → ℕ) → ℝ) :
    seen j S (a + b) = seen j S a + seen j S b := by
  funext τ
  simp only [seen, Pi.add_apply]
  split_ifs <;> simp

/-- The value of a fixed rule is additive in the weight. -/
theorem greedy_add (rs : List Request) (F : Finset A) (cap : A → ℕ) (a b : (A → ℕ) → ℝ) :
    greedy T rs F cap (a + b) = greedy T rs F cap a + greedy T rs F cap b := by
  induction rs generalizing F cap a b with
  | nil => simp [greedy]
  | cons r rs ih =>
    simp only [greedy, ← sum_add_distrib, ← mul_add]
    refine sum_congr rfl fun S _ => congrArg _ ?_
    rw [seen_add, mass_add]
    split_ifs
    · rw [ih]
      ring
    · rw [ih]

theorem greedy_zero (rs : List Request) (F : Finset A) (cap : A → ℕ) :
    greedy T rs F cap 0 = 0 := by
  have h := greedy_add T rs F cap 0 0
  rw [add_zero] at h
  linarith

theorem greedy_sum {ι : Type*} (I : Finset ι) (a : ι → (A → ℕ) → ℝ) (rs : List Request)
    (F : Finset A) (cap : A → ℕ) :
    greedy T rs F cap (∑ i ∈ I, a i) = ∑ i ∈ I, greedy T rs F cap (a i) := by
  classical
  induction I using Finset.induction with
  | empty => simp [greedy_zero]
  | insert i I hi ih => rw [sum_insert hi, sum_insert hi, greedy_add, ih]

/-- The optimal value is subadditive in the weight. -/
theorem value_add_le {rs : List Request} (ok : Proper T rs) (F : Finset A)
    (a b : (A → ℕ) → ℝ) : value T rs F (a + b) ≤ value T rs F a + value T rs F b := by
  induction rs generalizing F a b with
  | nil => simp [value]
  | cons r rs ih =>
    have ih := ih (proper_tail T ok)
    simp only [value, ← sum_add_distrib, ← mul_add]
    refine sum_le_sum fun S _ => mul_le_mul_of_nonneg_left ?_ ((proper_head T ok).1 _)
    rw [seen_add, mass_add]
    refine best_le ((ih _ _ _).trans (add_le_add (le_best_pass _ _ _) (le_best_pass _ _ _)))
      fun x hx => ?_
    have h := ih (F.erase x) (seen r.pool S a) (seen r.pool S b)
    refine le_trans ?_ (add_le_add (le_best_take _ _ hx) (le_best_take _ _ hx))
    linarith

theorem value_zero {rs : List Request} (F : Finset A) : value T rs F 0 = 0 := by
  induction rs generalizing F with
  | nil => rfl
  | cons r rs ih =>
    refine sum_eq_zero fun S _ => ?_
    have e : seen r.pool S (0 : (A → ℕ) → ℝ) = 0 := by
      funext τ
      simp [seen]
    have m : mass T (0 : (A → ℕ) → ℝ) = 0 := by simp [mass]
    have z : best (0 : ℝ) (S ∩ F) (fun _ => 0) = 0 :=
      le_antisymm (best_le le_rfl fun _ _ => le_rfl) (le_best_pass _ _ _)
    rw [e, m]
    simp only [ih, add_zero, z, mul_zero]

theorem value_sum_le {ι : Type*} (I : Finset ι) (a : ι → (A → ℕ) → ℝ) {rs : List Request}
    (ok : Proper T rs) (F : Finset A) :
    value T rs F (∑ i ∈ I, a i) ≤ ∑ i ∈ I, value T rs F (a i) := by
  classical
  induction I using Finset.induction with
  | empty => simp [value_zero]
  | insert i I hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (value_add_le T ok F _ _).trans (add_le_add le_rfl ih)

/-- Relabelling the labels does not change the optimal value. -/
theorem value_relabel (inv : ∀ (σ : Equiv.Perm A), ∀ τ ∈ T, τ ∘ σ ∈ T) (σ : Equiv.Perm A)
    (rs : List Request) (F : Finset A) (w : (A → ℕ) → ℝ) :
    value T rs (F.image σ) (fun τ => w (τ ∘ σ)) = value T rs F w := by
  induction rs generalizing F w with
  | nil => rfl
  | cons r rs ih =>
    have img : ∀ S : Finset A, (S.image σ).card = S.card := fun S =>
      card_image_of_injective _ σ.injective
    rw [value, value]
    symm
    refine Fintype.sum_equiv σ.finsetCongr _ _ fun S => ?_
    have e : σ.finsetCongr S = S.image σ := by
      rw [Equiv.finsetCongr_apply, map_eq_image]
      rfl
    have sw : seen r.pool (S.image σ) (fun τ => w (τ ∘ σ))
        = fun τ => seen r.pool S w (τ ∘ σ) := by
      funext τ
      simp only [seen, forall_mem_image, Function.comp_apply]
    have mw : ∀ u : (A → ℕ) → ℝ, mass T (fun τ => u (τ ∘ σ)) = mass T u := by
      intro u
      refine sum_bij (fun τ _ => τ ∘ σ) (fun τ h => inv σ τ h) (fun a _ b _ h => ?_)
        (fun b hb => ⟨b ∘ σ.symm, inv σ.symm b hb, by funext x; simp⟩) fun _ _ => rfl
      funext x
      simpa using congrFun h (σ.symm x)
    rw [e, img, sw, mw]
    congr 1
    have opts : S.image σ ∩ F.image σ = (S ∩ F).image σ := (image_inter _ _ σ.injective).symm
    have take : ∀ x, value T rs ((F.image σ).erase (σ x)) (fun τ => seen r.pool S w (τ ∘ σ))
        = value T rs (F.erase x) (seen r.pool S w) := by
      intro x
      rw [← image_erase σ.injective, ih]
    have moved : ((S ∩ F).image σ).image (fun x =>
          mass T (seen r.pool S w)
            + value T rs ((F.image σ).erase x) (fun τ => seen r.pool S w (τ ∘ σ)))
        = (S ∩ F).image fun x =>
          mass T (seen r.pool S w) + value T rs (F.erase x) (seen r.pool S w) := by
      rw [image_image]
      exact image_congr fun x _ => congrArg _ (take x)
    rw [ih, opts]
    unfold best
    simp only [moved]

/-- The weights reached in play: every free label is within its cap, and the rest of the
weight does not depend on the types of the free labels. -/
def Reachable (F : Finset A) (cap : A → ℕ) (w : (A → ℕ) → ℝ) : Prop :=
  ∃ g : (A → ℕ) → ℝ, (∀ τ, 0 ≤ g τ) ∧ (∀ τ τ', (∀ x ∉ F, τ x = τ' x) → g τ = g τ') ∧
    ∀ τ, w τ = if ∀ x ∈ F, τ x ≤ cap x then g τ else 0

namespace Reachable

variable {F : Finset A} {cap : A → ℕ} {w : (A → ℕ) → ℝ}

theorem nonneg (h : Reachable F cap w) (τ : A → ℕ) : 0 ≤ w τ := by
  obtain ⟨g, g0, -, e⟩ := h
  rw [e]
  split_ifs
  exacts [g0 τ, le_rfl]

theorem observe (h : Reachable F cap w) (j : ℕ) (S : Finset A) :
    Reachable F (lower j S cap) (seen j S w) := by
  obtain ⟨g, g0, dep, e⟩ := h
  refine ⟨fun τ => if ∀ x ∈ S, x ∉ F → τ x ≤ j then g τ else 0, fun τ => ?_,
    fun τ τ' a => ?_, fun τ => ?_⟩
  · dsimp only
    split_ifs
    exacts [g0 τ, le_rfl]
  · have : (∀ x ∈ S, x ∉ F → τ x ≤ j) ↔ ∀ x ∈ S, x ∉ F → τ' x ≤ j := by
      constructor <;> intro c x xS xF
      · rw [← a x xF]
        exact c x xS xF
      · rw [a x xF]
        exact c x xS xF
    simp only [this, dep τ τ' a]
  · have split : (∀ x ∈ F, τ x ≤ lower j S cap x) ∧ (∀ x ∈ S, x ∉ F → τ x ≤ j)
        ↔ (∀ x ∈ S, τ x ≤ j) ∧ ∀ x ∈ F, τ x ≤ cap x := by
      constructor
      · rintro ⟨a, b⟩
        refine ⟨fun x xS => ?_, fun x xF => ?_⟩
        · by_cases xF : x ∈ F
          · have := a x xF
            rw [lower, ite_eq_left xS] at this
            exact this.trans (min_le_right _ _)
          · exact b x xS xF
        · have := a x xF
          rw [lower] at this
          split_ifs at this
          exacts [this.trans (min_le_left _ _), this]
      · rintro ⟨a, b⟩
        refine ⟨fun x xF => ?_, fun x xS _ => a x xS⟩
        rw [lower]
        split_ifs with xS
        exacts [le_min (b x xF) (a x xS), b x xF]
    rw [seen, e, ← ite_and, ← ite_and]
    exact if_congr split.symm rfl rfl

/-- Any condition on the type of one label may be imposed once it is no longer free. -/
theorem lose (h : Reachable F cap w) (v : A) (P : ℕ → Prop) [DecidablePred P] :
    Reachable (F.erase v) cap (fun τ => if P (τ v) then w τ else 0) := by
  obtain ⟨g, g0, dep, e⟩ := h
  refine ⟨fun τ => if P (τ v) ∧ (v ∈ F → τ v ≤ cap v) then g τ else 0, fun τ => ?_,
    fun τ τ' a => ?_, fun τ => ?_⟩
  · dsimp only
    split_ifs
    exacts [g0 τ, le_rfl]
  · have ev : τ v = τ' v := a v (notMem_erase _ _)
    have : g τ = g τ' := dep τ τ' fun x xF => a x fun m => xF (mem_of_mem_erase m)
    simp only [ev, this]
  · have split : (∀ x ∈ F.erase v, τ x ≤ cap x) ∧ P (τ v) ∧ (v ∈ F → τ v ≤ cap v)
        ↔ P (τ v) ∧ ∀ x ∈ F, τ x ≤ cap x := by
      constructor
      · rintro ⟨a, p, b⟩
        refine ⟨p, fun x xF => ?_⟩
        by_cases ev : x = v
        · subst ev
          exact b xF
        · exact a x (mem_erase.2 ⟨ev, xF⟩)
      · rintro ⟨p, a⟩
        exact ⟨fun x xF => a x (mem_of_mem_erase xF), p, fun m => a v m⟩
    dsimp only
    rw [e, ← ite_and, ← ite_and]
    exact if_congr split.symm rfl rfl

theorem erase (h : Reachable F cap w) (v : A) : Reachable (F.erase v) cap w := by
  simpa using h.lose v fun _ => True

end Reachable

/-- Keeping a label known to be in pool `i`, instead of one of type `s > i`, is at least as
good: swap the two labels in what is observed from the pools which contain both. -/
theorem simulate {rs : List Request} (ok : Proper T rs) {u v : A} {i s : ℕ} (hs : i < s)
    (F : Finset A) (hu : u ∉ F) (hv : v ∉ F) (w : (A → ℕ) → ℝ)
    (supp : ∀ τ, w τ ≠ 0 → τ v = s ∧ τ u ≤ i) :
    value T rs (insert v F) w ≤ value T rs (insert u F) w := by
  induction rs generalizing F w with
  | nil => exact le_rfl
  | cons r rs ih =>
    have ih := ih (proper_tail T ok)
    set φ : Equiv.Perm A := if s ≤ r.pool then Equiv.swap u v else 1 with hφ
    rw [value, value, ← Equiv.sum_comp φ.finsetCongr fun S : Finset A => r.μ S.card *
      best (value T rs (insert u F) (seen r.pool S w)) (S ∩ insert u F)
        fun x => mass T (seen r.pool S w) + value T rs ((insert u F).erase x) (seen r.pool S w)]
    refine sum_le_sum fun S _ => ?_
    have e : φ.finsetCongr S = S.image φ := by
      rw [Equiv.finsetCongr_apply, map_eq_image]
      rfl
    rw [e, card_image_of_injective _ φ.injective]
    refine mul_le_mul_of_nonneg_left ?_ ((proper_head T ok).1 _)
    have supp' : ∀ τ, seen r.pool S w τ ≠ 0 → τ v = s ∧ τ u ≤ i := by
      intro τ h
      rw [seen] at h
      split_ifs at h
      exacts [supp τ h, absurd rfl h]
    have eraseF : ∀ x ∈ F, (insert v F).erase x = insert v (F.erase x) ∧
        (insert u F).erase x = insert u (F.erase x) := fun x hx =>
      ⟨erase_insert_of_ne fun h : v = x => hv (h ▸ hx),
        erase_insert_of_ne fun h : u = x => hu (h ▸ hx)⟩
    have keep : ∀ x ∈ F, value T rs ((insert v F).erase x) (seen r.pool S w)
        ≤ value T rs ((insert u F).erase x) (seen r.pool S w) := by
      intro x hx
      rw [(eraseF x hx).1, (eraseF x hx).2]
      exact ih _ (fun h => hu (mem_of_mem_erase h)) (fun h => hv (mem_of_mem_erase h)) _ supp'
    by_cases big : s ≤ r.pool
    · -- both labels lie in this pool, so swapping them leaves the likelihood unchanged
      have sw : φ = Equiv.swap u v := by rw [hφ, ite_eq_left big]
      have same : seen r.pool (S.image φ) w = seen r.pool S w := by
        funext τ
        by_cases h : w τ = 0
        · simp [seen, h]
        obtain ⟨a, b⟩ := supp τ h
        have inpool : ∀ y, τ (φ y) ≤ r.pool ↔ τ y ≤ r.pool := by
          intro y
          rw [sw, Equiv.swap_apply_def]
          split_ifs with h1 h2
          · subst h1; omega
          · subst h2; omega
          · rfl
        simp only [seen, forall_mem_image, inpool]
      have fix : ∀ x ∈ F, φ x = x := fun x hx => by
        rw [sw]
        exact Equiv.swap_apply_of_ne_of_ne (fun h => hu (h ▸ hx)) (fun h => hv (h ▸ hx))
      rw [same]
      refine best_le ((ih F hu hv _ supp').trans (le_best_pass _ _ _)) fun x hx => ?_
      rw [mem_inter, mem_insert] at hx
      rcases hx with ⟨xS, rfl | xF⟩
      · have m : u ∈ S.image φ ∩ insert u F := by
          refine mem_inter.2 ⟨mem_image.2 ⟨x, xS, ?_⟩, mem_insert_self _ _⟩
          rw [sw, Equiv.swap_apply_right]
        refine le_trans ?_ (le_best_take _ _ m)
        rw [erase_insert hv, erase_insert hu]
      · have m : x ∈ S.image φ ∩ insert u F :=
          mem_inter.2 ⟨mem_image.2 ⟨x, xS, fix x xF⟩, mem_insert_of_mem xF⟩
        refine le_trans ?_ (le_best_take _ _ m)
        exact add_le_add le_rfl (keep x xF)
    · have e1 : S.image φ = S := by
        rw [hφ, ite_eq_right big]
        exact image_id
      rw [e1]
      by_cases vS : v ∈ S
      · -- the pool does not contain `v`
        have z : seen r.pool S w = 0 := by
          funext τ
          rw [seen]
          split_ifs with c
          · by_contra h
            have := c v vS
            have := (supp τ h).1
            omega
          · rfl
        have m0 : mass T (0 : (A → ℕ) → ℝ) = 0 := by simp [mass]
        rw [z, m0]
        simp only [value_zero, add_zero]
        exact (best_le le_rfl fun _ _ => le_rfl).trans (le_best_pass _ _ _)
      · refine best_le ((ih F hu hv _ supp').trans (le_best_pass _ _ _)) fun x hx => ?_
        rw [mem_inter, mem_insert] at hx
        rcases hx with ⟨xS, rfl | xF⟩
        · exact absurd xS vS
        have m : x ∈ S ∩ insert u F := mem_inter.2 ⟨xS, mem_insert_of_mem xF⟩
        refine le_trans ?_ (le_best_take _ _ m)
        exact add_le_add le_rfl (keep x xF)

/-- The two statements proved together: the rule is optimal, and among two free labels it is
better to keep the one with the smaller cap. -/
theorem optimal_and_compare (inv : ∀ (σ : Equiv.Perm A), ∀ τ ∈ T, τ ∘ σ ∈ T)
    {rs : List Request} (ok : Proper T rs) :
    (∀ F cap w, Reachable F cap w → value T rs F w = greedy T rs F cap w) ∧
    ∀ F cap w, Reachable F cap w → ∀ u ∈ F, ∀ v ∈ F, cap u ≤ cap v →
      value T rs (F.erase u) w ≤ value T rs (F.erase v) w := by
  induction rs with
  | nil => exact ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ => le_rfl⟩
  | cons r rs ih =>
    have tail := proper_tail T ok
    obtain ⟨opt, comp⟩ := ih tail
    have optimal : ∀ F cap w, Reachable F cap w →
        value T (r :: rs) F w = greedy T (r :: rs) F cap w := by
      intro F cap w h
      rw [value, greedy]
      refine sum_congr rfl fun S _ => congrArg _ ?_
      have h' := h.observe r.pool S
      split_ifs with ne
      · set y := pick (lower r.pool S cap) (S ∩ F) ne with hy
        have ym := pick_mem (lower r.pool S cap) (S ∩ F) ne
        rw [← hy] at ym
        rw [← opt _ _ _ (h'.erase y)]
        refine le_antisymm (best_le ?_ fun x hx => add_le_add le_rfl ?_) ?_
        rotate_left 2
        · exact le_best_take _ (fun x => mass T (seen r.pool S w)
            + value T rs (F.erase x) (seen r.pool S w)) ym
        · exact value_le_match T tail F y _ h'.nonneg
        · exact comp F _ _ h' x (mem_of_mem_inter_right hx) y (mem_of_mem_inter_right ym)
            (le_pick _ _ ne hx)
      · rw [← opt _ _ _ h', best]
        rw [not_nonempty_iff_eq_empty.1 ne]
        simp
    refine ⟨optimal, fun F cap w h u hu v hv le => ?_⟩
    by_cases uv : u = v
    · rw [uv]
    -- split the weight according to the type of `v`
    set i := cap u with hi
    set low : (A → ℕ) → ℝ := fun τ => if τ v ≤ i then w τ else 0 with hlow
    set exact' : ℕ → (A → ℕ) → ℝ := fun s τ => if τ v = s then w τ else 0 with hex
    set types := (T.image fun τ => τ v).filter fun s => i < s with htypes
    have parts : ∀ τ ∈ T, w τ = (low + ∑ s ∈ types, exact' s) τ := by
      intro τ hτ
      simp only [Pi.add_apply, Finset.sum_apply, hlow, hex, sum_ite_eq]
      by_cases c : τ v ≤ i
      · rw [ite_eq_left c, ite_eq_right, add_zero]
        rw [htypes, mem_filter]
        exact fun h => absurd h.2 (not_lt.2 c)
      · rw [ite_eq_right c, ite_eq_left, zero_add]
        exact mem_filter.2 ⟨mem_image_of_mem _ hτ, not_le.1 c⟩
    have onT : ∀ (rs' : List Request) (F' : Finset A) (a b : (A → ℕ) → ℝ),
        (∀ τ ∈ T, a τ = b τ) → value T rs' F' a = value T rs' F' b := by
      intro rs'
      induction rs' with
      | nil => exact fun _ _ _ _ => rfl
      | cons q qs ih' =>
        intro F' a b e
        have es : ∀ S : Finset A, ∀ τ ∈ T, seen q.pool S a τ = seen q.pool S b τ := by
          intro S τ hτ
          simp only [seen, e τ hτ]
        refine sum_congr rfl fun S _ => ?_
        have m : mass T (seen q.pool S a) = mass T (seen q.pool S b) :=
          sum_congr rfl (es S)
        simp only [ih' _ _ _ (es S), m]
    have rest : value T (r :: rs) (F.erase v) w
        = value T (r :: rs) (F.erase v) low
          + ∑ s ∈ types, value T (r :: rs) (F.erase v) (exact' s) := by
      have rlow : Reachable (F.erase v) cap low := h.lose v fun t => t ≤ i
      have rex : ∀ s, Reachable (F.erase v) cap (exact' s) := fun s => h.lose v fun t => t = s
      have gT : ∀ (rs' : List Request) (F' : Finset A) (c : A → ℕ) (a b : (A → ℕ) → ℝ),
          (∀ τ ∈ T, a τ = b τ) → greedy T rs' F' c a = greedy T rs' F' c b := by
        intro rs'
        induction rs' with
        | nil => exact fun _ _ _ _ _ => rfl
        | cons q qs ih' =>
          intro F' c a b e
          have es : ∀ S : Finset A, ∀ τ ∈ T, seen q.pool S a τ = seen q.pool S b τ := by
            intro S τ hτ
            simp only [seen, e τ hτ]
          refine sum_congr rfl fun S _ => congrArg _ ?_
          have m : mass T (seen q.pool S a) = mass T (seen q.pool S b) :=
            sum_congr rfl (es S)
          split_ifs
          · rw [m, ih' _ _ _ _ (es S)]
          · rw [ih' _ _ _ _ (es S)]
      rw [optimal _ _ _ (h.erase v), gT _ _ _ _ _ parts, greedy_add, greedy_sum,
        optimal _ _ _ rlow]
      exact congrArg _ (sum_congr rfl fun s _ => (optimal _ _ _ (rex s)).symm)
    rw [rest, onT _ _ _ _ parts]
    refine (value_add_le T ok _ _ _).trans (add_le_add ?_
      ((value_sum_le T _ _ ok _).trans (sum_le_sum fun s hs => ?_)))
    · -- when `v` is also in pool `i` the two labels are interchangeable
      have sym : (fun τ => low (τ ∘ Equiv.swap u v)) = low := by
        funext τ
        obtain ⟨g, -, dep, e⟩ := h
        have gs : g (τ ∘ Equiv.swap u v) = g τ := by
          refine dep _ _ fun x xF => ?_
          rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (fun c => xF (by rw [c]; exact hu))
            fun c => xF (by rw [c]; exact hv)]
        have key : ∀ σ : A → ℕ, (σ v ≤ i ∧ ∀ x ∈ F, σ x ≤ cap x) ↔
            σ u ≤ i ∧ σ v ≤ i ∧ ∀ x ∈ F, x ≠ u → x ≠ v → σ x ≤ cap x := by
          intro σ
          constructor
          · rintro ⟨a, b⟩
            exact ⟨b u hu, a, fun x xF _ _ => b x xF⟩
          · rintro ⟨a, b, c⟩
            refine ⟨b, fun x xF => ?_⟩
            by_cases xu : x = u
            · rw [xu]; exact a
            by_cases xv : x = v
            · rw [xv]; exact b.trans le
            exact c x xF xu xv
        have cond : ((τ ∘ Equiv.swap u v) v ≤ i ∧ ∀ x ∈ F, (τ ∘ Equiv.swap u v) x ≤ cap x)
            ↔ τ v ≤ i ∧ ∀ x ∈ F, τ x ≤ cap x := by
          rw [key, key]
          have others : (∀ x ∈ F, x ≠ u → x ≠ v → (τ ∘ Equiv.swap u v) x ≤ cap x)
              ↔ ∀ x ∈ F, x ≠ u → x ≠ v → τ x ≤ cap x := by
            refine forall₂_congr fun x _ => imp_congr_right fun a => imp_congr_right fun b => ?_
            rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne a b]
          rw [others, Function.comp_apply, Function.comp_apply, Equiv.swap_apply_left,
            Equiv.swap_apply_right]
          exact and_left_comm
        simp only [hlow, e, ← ite_and, gs]
        exact if_congr cond rfl rfl
      have img : (F.erase u).image (Equiv.swap u v) = F.erase v := by
        ext x
        simp only [mem_image, mem_erase]
        constructor
        · rintro ⟨y, ⟨yu, yF⟩, rfl⟩
          by_cases yv : y = v
          · rw [yv, Equiv.swap_apply_right]
            exact ⟨uv, hu⟩
          rw [Equiv.swap_apply_of_ne_of_ne yu yv]
          exact ⟨yv, yF⟩
        · rintro ⟨xv, xF⟩
          by_cases xu : x = u
          · exact ⟨v, ⟨Ne.symm uv, hv⟩, by rw [Equiv.swap_apply_right, xu]⟩
          exact ⟨x, ⟨xu, xF⟩, Equiv.swap_apply_of_ne_of_ne xu xv⟩
      have := value_relabel T inv (Equiv.swap u v) (r :: rs) (F.erase u) low
      rw [img, sym] at this
      exact this.ge
    · have is : i < s := (mem_filter.1 hs).2
      have eu : F.erase u = insert v ((F.erase u).erase v) :=
        (insert_erase (mem_erase.2 ⟨Ne.symm uv, hv⟩)).symm
      have ev : F.erase v = insert u ((F.erase u).erase v) := by
        rw [erase_right_comm, insert_erase (mem_erase.2 ⟨uv, hu⟩)]
      rw [eu, ev, ← eu]
      have goal := simulate T ok (u := u) (v := v) is ((F.erase u).erase v)
        (fun c => (mem_erase.1 (mem_of_mem_erase c)).1 rfl) (notMem_erase _ _) (exact' s)
        fun τ c => by
          simp only [hex] at c
          split_ifs at c with a
          · refine ⟨a, ?_⟩
            obtain ⟨g, -, -, e⟩ := h
            rw [e] at c
            split_ifs at c with b
            exacts [b u hu, absurd rfl c]
          · exact absurd rfl c
      rwa [← eu] at goal

/-- **The largest-cap rule is optimal.** For any set of type assignments closed under
relabelling, any sequence of requests and any policy, matching a free neighbour of largest cap
whenever possible gives at least as many matches in expectation. -/
theorem greedy_optimal (inv : ∀ (σ : Equiv.Perm A), ∀ τ ∈ T, τ ∘ σ ∈ T)
    {rs : List Request} (ok : Proper T rs) (k : ℕ) (hk : ∀ τ ∈ T, ∀ x, τ x ≤ k)
    (π : Policy A) :
    play T π rs [] univ (fun _ => 1) ≤ greedy T rs univ (fun _ => k) (fun _ => 1) := by
  classical
  refine (play_le_value T π ok _ _ _).trans ?_
  set w : (A → ℕ) → ℝ := fun τ => if ∀ x, τ x ≤ k then 1 else 0 with hw
  have reach : Reachable (univ : Finset A) (fun _ => k) w :=
    ⟨fun _ => 1, fun _ => zero_le_one, fun _ _ _ => rfl, fun τ => by
      simp only [hw, mem_univ, true_implies]⟩
  have same : ∀ τ ∈ T, (fun _ => (1 : ℝ)) τ = w τ := fun τ hτ => by
    simp only [hw, ite_eq_left (hk τ hτ)]
  have onT : ∀ (rs' : List Request) (F' : Finset A) (c : A → ℕ) (a b : (A → ℕ) → ℝ),
      (∀ τ ∈ T, a τ = b τ) →
        value T rs' F' a = value T rs' F' b ∧ greedy T rs' F' c a = greedy T rs' F' c b := by
    intro rs'
    induction rs' with
    | nil => exact fun _ _ _ _ _ => ⟨rfl, rfl⟩
    | cons q qs ih =>
      intro F' c a b e
      have es : ∀ S : Finset A, ∀ τ ∈ T, seen q.pool S a τ = seen q.pool S b τ := by
        intro S τ hτ
        simp only [seen, e τ hτ]
      have m : ∀ S : Finset A, mass T (seen q.pool S a) = mass T (seen q.pool S b) :=
        fun S => sum_congr rfl (es S)
      constructor
      · refine sum_congr rfl fun S _ => ?_
        simp only [fun F'' => (ih F'' c _ _ (es S)).1, m]
      · refine sum_congr rfl fun S _ => congrArg _ ?_
        split_ifs
        · rw [m, (ih _ _ _ _ (es S)).2]
        · rw [(ih _ _ _ _ (es S)).2]
  rw [(onT rs univ (fun _ => k) _ _ same).1, (onT rs univ (fun _ => k) _ _ same).2]
  exact ((optimal_and_compare T inv ok).1 _ _ _ reach).le

end

end NestedHiddenPolicy
