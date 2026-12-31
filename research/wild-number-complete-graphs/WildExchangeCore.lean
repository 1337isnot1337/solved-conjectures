import WildExchangeBudget
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Pi

/-! A reversible repair graph can keep offering choices even after a colour
has been specified at each step. The input degree inequality uses the
whole vertex set only. -/

namespace WildExchange
open Finset

variable {V C : Type*} [DecidableEq V]

def near (A : V → Finset V) (S : Finset V) (v : V) := S.filter (· ∈ A v)

def degrees (A : V → Finset V) (S : Finset V) := ∑ v ∈ S, (near A S v).card

variable {A : V → Finset V} {S : Finset V}

theorem delete_bound (sym : ∀ x y, y ∈ A x ↔ x ∈ A y) {v : V} (hv : v ∈ S) :
    degrees A S ≤ degrees A (S.erase v) + 2 * (near A S v).card := by
  let T := S.erase v
  have step (w : V) : (near A S w).card ≤
      (near A T w).card + if w ∈ A v then 1 else 0 := by
    have e : near A T w = (near A S w).erase v := filter_erase _ _ _
    rw [e]
    by_cases h : w ∈ A v
    · have mem : v ∈ near A S w := mem_filter.mpr ⟨hv, (sym v w).mp h⟩
      rw [card_erase_of_mem mem, ite_eq_left h]
      omega
    · have miss : v ∉ near A S w := fun h' => h ((sym v w).mpr (mem_filter.mp h').2)
      rw [erase_eq_of_notMem miss, ite_eq_right h, add_zero]
  have h := sum_le_sum (s := T) fun w _ => step w
  rw [sum_add_distrib, ← sum_filter, sum_const, Nat.nsmul_eq_mul, mul_one] at h
  have hn : (near A T v).card ≤ (near A S v).card :=
    card_le_card (filter_subset_filter _ (erase_subset v S))
  change (∑ w ∈ T, (near A S w).card) ≤ degrees A T + (near A T v).card at h
  change (∑ w ∈ S, (near A S w).card) ≤ degrees A T + 2 * (near A S v).card
  rw [← sum_erase_add _ _ hv]
  change (∑ w ∈ T, (near A S w).card) + _ ≤ _
  omega

theorem retain (sym : ∀ x y, y ∈ A x ↔ x ∈ A y) (weight : V → ℕ)
    (large : 2 * (∑ v ∈ S, weight v) < degrees A S) :
    ∃ U ⊆ S, U.Nonempty ∧ ∀ v ∈ U, weight v < (near A U v).card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases ok : ∀ v ∈ S, weight v < (near A S v).card
    · refine ⟨S, Subset.rfl, ?_, ok⟩
      by_contra hempty
      rw [not_nonempty_iff_eq_empty.mp hempty] at large
      simp [degrees] at large
    push Not at ok
    obtain ⟨v, hv, hlow⟩ := ok
    have hcut := delete_bound sym hv
    rw [← sum_erase_add _ _ hv] at large
    obtain ⟨U, hs, hp⟩ := ih (S.erase v) (erase_ssubset hv) (by omega)
    exact ⟨U, hs.trans (erase_subset _ _), hp⟩

/-- B v bounds neighbours of v carrying one particular label, uniformly
in that label. The surviving graph offers r + 1 choices after any exclusion. -/
theorem protected_core [DecidableEq C] (sym : ∀ x y, y ∈ A x ↔ x ∈ A y)
    (label : V → C) (B : V → ℕ) (r : ℕ)
    (cap : ∀ v ∈ S, ∀ d, ((near A S v).filter fun w => label w = d).card ≤ B v)
    (large : 2 * (∑ v ∈ S, (B v + r)) < degrees A S) :
    ∃ U ⊆ S, U.Nonempty ∧ ∀ v ∈ U, ∀ d, r + 1 ≤
      ((near A U v).filter fun w => label w ≠ d).card := by
  obtain ⟨U, hs, hn, hdeg⟩ := retain sym (fun v => B v + r) large
  refine ⟨U, hs, hn, ?_⟩
  intro v hv d
  have h := hdeg v hv
  have hu : near A U v ⊆ near A S v := filter_subset_filter _ hs
  have he : ((near A U v).filter fun w => label w = d).card ≤ B v :=
    (card_le_card (filter_subset_filter _ hu)).trans (cap v (hs hv) d)
  have both := card_filter_add_card_filter_not (s := near A U v) (fun w => label w = d)
  simp only [ne_eq]
  omega

/-- J is the set of cost-one moves to isolated triples and label is the
new failed colour. Charge up to u per *distinct* label before using the
excess over u in the score. The raw prices have denominator 72. -/
theorem isolated_score {M : Type*} [Fintype C] [DecidableEq C]
    (R J : Finset M) (fail : M → Finset C) (label : M → C)
    (isolations : C → ℕ) (u σ score internal : ℕ)
    (positive : ∀ s ∈ R, 0 < (fail s).card)
    (partition : (cheap R fail).card = internal + J.card)
    (bound : ∀ d, (J.filter fun s => label s = d).card ≤ isolations d)
    (estimate : σ + 72 * total R fail + 72 * ∑ d, (isolations d - u) ≤
      score + 144 * R.card) :
    σ ≤ score + 72 * (internal + u * (J.image label).card) := by
  have hj : J.card ≤ ∑ d ∈ J.image label, (u + (isolations d - u)) := by
    rw [card_eq_sum_card_image label J]
    exact sum_le_sum fun d _ => (bound d).trans (by omega)
  rw [sum_add_distrib, sum_const, Nat.nsmul_eq_mul, Nat.mul_comm _ u] at hj
  have he : ∑ d ∈ J.image label, (isolations d - u) ≤ ∑ d, (isolations d - u) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
  have := cheap_bound positive
  omega

/-- A lower bound on the sum of internal degrees plus credit for
distinct labels beyond t gives either a dense subgraph or at least L
centres with more than t labels. -/
theorem isolated_core (sym : ∀ x y, y ∈ A x ↔ x ∈ A y)
    (j : V → ℕ) (r t u B L : ℕ)
    (cap : ∀ v ∈ S, j v ≤ B)
    (pos : 0 < u * (B - t))
    (large : 2 * (S.card * r) + u * (B - t) * L ≤
      degrees A S + u * ∑ v ∈ S, (j v - t)) :
    (∃ U ⊆ S, U.Nonempty ∧ ∀ v ∈ U, r + 1 ≤ (near A U v).card) ∨
      L ≤ (S.filter fun v => t < j v).card := by
  by_cases h : 2 * (S.card * r) < degrees A S
  · left
    apply retain sym (fun _ => r)
    rwa [sum_const, Nat.nsmul_eq_mul]
  right
  have step : ∑ v ∈ S, (j v - t) ≤ ∑ v ∈ S, if t < j v then B - t else 0 := by
    refine sum_le_sum fun v hv => ?_
    have := cap v hv
    split <;> omega
  rw [← sum_filter, sum_const, Nat.nsmul_eq_mul, Nat.mul_comm _ (B - t)] at step
  have hs := Nat.mul_le_mul_left u step
  rw [← Nat.mul_assoc] at hs
  apply Nat.le_of_mul_le_mul_left _ pos
  omega

/-- Deleting an arbitrary set of vertices costs at most twice the
original degree bound per vertex. In the application the bound is 270. -/
theorem remove_vertices (sym : ∀ x y, y ∈ A x ↔ x ∈ A y) (T : Finset V)
    (bound : ∀ v ∈ S, (near A S v).card ≤ 270) :
    degrees A S ≤ degrees A (S \ T) + 540 * T.card := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert v T hv ih =>
    have e : S \ insert v T = (S \ T).erase v := by
      ext z
      simp only [mem_sdiff, mem_insert, mem_erase]
      tauto
    rw [e, card_insert_of_notMem hv, Nat.mul_add]
    by_cases h : v ∈ S \ T
    · have step := delete_bound sym h
      have sub : near A (S \ T) v ⊆ near A S v :=
        filter_subset_filter _ sdiff_subset
      have := (card_le_card sub).trans (bound v (mem_sdiff.mp h).1)
      omega
    · rw [erase_eq_of_notMem h]
      omega

/-- Charge at most u hits for each protected colour and then the
excess over u summed over all colours. -/
def coverage [Fintype C] (m u : ℕ) (D : C → ℕ) : ℕ :=
  m * u + ∑ d, (D d - u)

theorem covered [Fintype C] [DecidableEq C] (N : Finset V) (label : V → C)
    {D : C → ℕ} (cap : ∀ d, (N.filter fun w => label w = d).card ≤ D d)
    (u : ℕ) {m : ℕ} (B : Finset C) (small : B.card ≤ m) :
    (N.filter fun w => label w ∈ B).card ≤ coverage m u D := by
  have count : (N.filter fun w => label w ∈ B).card ≤ ∑ d ∈ B, (u + (D d - u)) := by
    have sub : (N.filter fun w => label w ∈ B) ⊆ B.biUnion (fun d => N.filter fun w => label w = d) := by
      intro w hw
      obtain ⟨hn,hb⟩ := mem_filter.mp hw
      exact mem_biUnion.mpr ⟨label w,hb,mem_filter.mpr ⟨hn,rfl⟩⟩
    exact (card_le_card sub).trans (card_biUnion_le.trans
      (sum_le_sum fun d _ => (cap d).trans (by omega)))
  rw [sum_add_distrib, sum_const, Nat.nsmul_eq_mul] at count
  exact count.trans (Nat.add_le_add (Nat.mul_le_mul_right _ small)
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _))

/-- Give a nonisolating failure weight 3, and an isolation weight 6,
3 or 2 according as the isolated triple has one, two or three labels.
Each labelled isolation counts once per label. A single nonisolating
failure is the only way for a repair to cost less than 6 in these units. -/
theorem weighted_failure (a s b t : ℕ) (pos : 0 < a+s+b+t)
    (two : 0 < b → 2 ≤ b) (three : 0 < t → 3 ≤ t) :
    6 ≤ 3*a + 6*s + 3*b + 2*t + if a = 1 ∧ s+b+t = 0 then 3 else 0 := by
  split <;> omega

/-- Sum over repairs, then include the penalty for protecting m colours.
The input estimate uses prices scaled by 72 and costs scaled by 3. -/
theorem internal_score {M : Type*} [Fintype C] (R : Finset M) (a s b t : M → ℕ)
    (D : C → ℕ) (m u σ price : ℕ)
    (pos : ∀ i ∈ R, 0 < a i + s i + b i + t i)
    (two : ∀ i ∈ R, 0 < b i → 2 ≤ b i)
    (three : ∀ i ∈ R, 0 < t i → 3 ≤ t i)
    (estimate : σ + 144 * (m * u) + 24 * (∑ i ∈ R, (3*a i + 6*s i + 3*b i + 2*t i)) +
      144 * (∑ d, (D d - u)) ≤ price + 144 * R.card) :
    σ + 144 * coverage m u D ≤ price +
      72 * (R.filter fun i => a i = 1 ∧ s i + b i + t i = 0).card := by
  have h := sum_le_sum fun i hi =>
    weighted_failure (a i) (s i) (b i) (t i) (pos i hi) (two i hi) (three i hi)
  rw [sum_const, Nat.nsmul_eq_mul, sum_add_distrib, ← sum_filter, sum_const,
    Nat.nsmul_eq_mul] at h
  unfold coverage
  omega

/-- Exclude any set of up to m labels. B only needs to control the
total number of neighbours carrying those labels in the original set. -/
theorem avoid_labels [DecidableEq C] (sym : ∀ x y, y ∈ A x ↔ x ∈ A y)
    (label : V → C) (B : V → ℕ) (r m : ℕ)
    (cap : ∀ v ∈ S, ∀ D : Finset C, D.card ≤ m →
      ((near A S v).filter fun w => label w ∈ D).card ≤ B v)
    (large : 2 * (∑ v ∈ S, (B v + r)) < degrees A S) :
    ∃ U ⊆ S, U.Nonempty ∧ ∀ v ∈ U, ∀ D : Finset C, D.card ≤ m →
      r + 1 ≤ ((near A U v).filter fun w => label w ∉ D).card := by
  obtain ⟨U,hs,hn,hdeg⟩ := retain sym (fun v => B v + r) large
  refine ⟨U,hs,hn,?_⟩
  intro v hv D hd
  have h := hdeg v hv
  have hu : near A U v ⊆ near A S v := filter_subset_filter _ hs
  have he : ((near A U v).filter fun w => label w ∈ D).card ≤ B v :=
    (card_le_card (filter_subset_filter _ hu)).trans (cap v (hs hv) D hd)
  have both := card_filter_add_card_filter_not (s := near A U v) (fun w => label w ∈ D)
  omega

/-- Sum the local score inequalities, then prune. The charge bound
is the input from the marked enumeration. -/
theorem core_of_score [Fintype C] [DecidableEq C]
    (sym : ∀ x y, y ∈ A x ↔ x ∈ A y)
    (label : V → C) (D : V → C → ℕ) (u price : V → ℕ) (m r σ : ℕ)
    (cap : ∀ v ∈ S, ∀ d, ((near A S v).filter fun w => label w = d).card ≤ D v d)
    (estimate : ∀ v ∈ S, σ + 144 * coverage m (u v) (D v) ≤
      price v + 72 * (near A S v).card)
    (charge : (∑ v ∈ S, price v) + 144 * (S.card * r) < S.card * σ) :
    ∃ U ⊆ S, U.Nonempty ∧ ∀ v ∈ U, ∀ B : Finset C, B.card ≤ m →
      r + 1 ≤ ((near A U v).filter fun w => label w ∉ B).card := by
  apply avoid_labels sym label (fun v => coverage m (u v) (D v)) r m
  · exact fun v hv => covered _ label (cap v hv) (u v)
  have h := sum_le_sum estimate
  rw [sum_add_distrib, sum_const, Nat.nsmul_eq_mul, ← mul_sum,
    sum_add_distrib, ← mul_sum] at h
  unfold degrees
  rw [sum_add_distrib, sum_const, Nat.nsmul_eq_mul]
  omega

/-- Remember m predecessors. Repeating a state produces a periodic
walk on which any m+2 consecutive labels are distinct. -/
theorem periodic {U : Finset V} (label : V → C) (m : ℕ) (start : U.Nonempty)
    (distinct : ∀ v ∈ U, ∀ w ∈ near A U v, label w ≠ label v)
    (more : ∀ v ∈ U, ∀ D : Finset C, D.card ≤ m → ∃ w ∈ near A U v, label w ∉ D) :
    ∃ f : ℕ → V, ∃ p > 0, ∀ n : ℕ, f (n+p) = f n ∧ f n ∈ U ∧ f (n+1) ∈ A (f n) ∧
      ∀ k, 0 < k → k ≤ m+1 → label (f (n+k)) ≠ label (f n) := by
  classical
  let T := Fin (m+1) → ↥U
  have take (e : T) : ∃ z : ↥U, z.val ∈ near A U (e 0).val ∧
      ∀ j : Fin m, label z.val ≠ label (e j.succ).val := by
    let bad := fun j : Fin m => label (e j.succ).val
    have card : (univ.image bad).card ≤ m := card_image_le.trans (by simp)
    obtain ⟨z,hz,ne⟩ := more (e 0).val (e 0).property (univ.image bad) card
    exact ⟨⟨z,(mem_filter.mp hz).1⟩,hz,fun j eq =>
      ne (mem_image.mpr ⟨j,mem_univ _,eq.symm⟩)⟩
  let step (e : T) : T := Fin.cases (take e).choose fun i => e i.castSucc
  obtain ⟨x,hx⟩ := start
  let path : ℕ → T := Nat.rec (motive := fun _ => T) (fun _ => ⟨x,hx⟩) (fun _ e => step e)
  have move (n) : path (n+1) = step (path n) := rfl
  have history (n k : ℕ) (hk : k ≤ m) :
      path (n+k) ⟨k,by omega⟩ = path n 0 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [← Nat.add_assoc,move]
      change step _ (Fin.succ ⟨k,hk⟩) = _
      simp only [step, Fin.cases_succ]
      exact ih (by omega)
  have rep : ∃ i j, i < j ∧ path i = path j := by
    obtain ⟨i,j,ne,e⟩ := Finite.exists_ne_map_eq_of_infinite path
    rcases lt_or_gt_of_ne ne with l | l
    · exact ⟨i,j,l,e⟩
    · exact ⟨j,i,l,e.symm⟩
  obtain ⟨i,j,lt,eq⟩ := rep
  have repeatEq (n) : path (j+n) = path (i+n) := by
    induction n with
    | zero => exact eq.symm
    | succ n ih => exact congrArg step ih
  refine ⟨fun n => (path (i+n) 0).val, j-i, by omega, ?_⟩
  intro n
  dsimp only
  rw [show i+(n+(j-i))=j+n by omega, repeatEq]
  have next := (take (path (i+n))).choose_spec
  refine ⟨rfl, (path (i+n) 0).property, (mem_filter.mp next.1).2, ?_⟩
  intro k hk size
  match k with
  | 0 => omega
  | 1 => exact distinct _ (path (i+n) 0).property _ next.1
  | a+2 =>
    have prev := history (i+n) (a+1) (by omega)
    have new := (take (path (i+n+(a+1)))).choose_spec.2 ⟨a,by omega⟩
    change label (path (i+n+(a+1)+1) 0).val ≠
      label (path (i+n+(a+1)) ⟨a+1,by omega⟩).val at new
    rw [prev] at new
    rw [show i+(n+(a+2)) = i+n+(a+1)+1 by omega]
    exact new

end WildExchange
