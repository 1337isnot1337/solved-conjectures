import Mathlib
import Definitions.Def_Prove2MeHornakWozniakAVD

open Prove2MeHornakWozniakAVD
open scoped BigOperators

-- ==== BEGIN HornakGraph ====

/-! The literal star-like tree, with arm lengths measured in edges. -/
namespace Hornak

abbrev Vertex {m : ℕ} (arms : Fin m → ℕ) := Option (Σ i, Fin (arms i))

def adj {m : ℕ} {arms : Fin m → ℕ} : Vertex arms → Vertex arms → Prop
  | none, some ⟨_, p⟩ => p.val = 0
  | some ⟨_, p⟩, none => p.val = 0
  | some ⟨i, p⟩, some ⟨j, q⟩ => i = j ∧ (p.val + 1 = q.val ∨ q.val + 1 = p.val)
  | none, none => False

def graph {m : ℕ} (arms : Fin m → ℕ) : SimpleGraph (Vertex arms) where
  Adj := adj
  symm := by
    constructor
    intro a b h
    cases a with
    | none => cases b with
      | none => exact h
      | some b => rcases b with ⟨i,p⟩; exact h
    | some a =>
      rcases a with ⟨i,p⟩
      cases b with
      | none => exact h
      | some b =>
        rcases b with ⟨j,q⟩
        exact ⟨h.1.symm, h.2.symm⟩
  loopless := by
    constructor
    intro a h
    cases a with
    | none => exact h
    | some a =>
      rcases a with ⟨i,p⟩
      rcases h.2 with h | h <;> omega

/-- A partition is represented by its class label; each fiber must have the
specified size and induce a connected graph. -/
def Partitionable {m : ℕ} (arms : Fin m → ℕ) {p : ℕ} (sizes : Fin p → ℕ) : Prop :=
  ∃ color : Vertex arms → Fin p,
    ∀ i, Fintype.card {v : Vertex arms // color v = i} = sizes i ∧
      ((graph arms).induce {v | color v = i}).Connected

def AVD {m : ℕ} (arms : Fin m → ℕ) : Prop :=
  ∀ (p : ℕ) (sizes : Fin p → ℕ),
    (∀ i, 0 < sizes i) → (∑ i, sizes i) = Fintype.card (Vertex arms) →
      Partitionable arms sizes

theorem vertex_card {m : ℕ} (arms : Fin m → ℕ) :
    Fintype.card (Vertex arms) = 1 + ∑ i, arms i := by
  simp [Vertex, Fintype.card_option, Fintype.card_sigma, Nat.add_comm]

theorem central_adj {m : ℕ} {arms : Fin m → ℕ} (i : Fin m) (p : Fin (arms i)) :
    (graph arms).Adj none (some ⟨i,p⟩) ↔ p.val = 0 := Iff.rfl

theorem arm_adj {m : ℕ} {arms : Fin m → ℕ} (i : Fin m) (p q : Fin (arms i)) :
    (graph arms).Adj (some ⟨i,p⟩) (some ⟨i,q⟩) ↔
      p.val + 1 = q.val ∨ q.val + 1 = p.val := by
  simp [graph, adj]

theorem graph_connected {m : ℕ} (arms : Fin m → ℕ) : (graph arms).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨none, ?_⟩
  intro v
  cases v with
  | none => exact SimpleGraph.Reachable.rfl
  | some v =>
    rcases v with ⟨i,p⟩
    have h : ∀ n (hn : n < arms i), (graph arms).Reachable none (some ⟨i,⟨n,hn⟩⟩) := by
      intro n
      induction n with
      | zero =>
        intro hn
        apply SimpleGraph.Adj.reachable
        simp [graph, adj]
      | succ n ih =>
        intro hn
        have prior := ih (by omega)
        apply prior.trans
        apply SimpleGraph.Adj.reachable
        simp [graph, adj]
    exact h p.val p.isLt

def branch {m : ℕ} {arms : Fin m → ℕ} : Vertex arms → Option (Fin m)
  | none => none
  | some ⟨i,_⟩ => some i

theorem adjacent_same_branch {m : ℕ} {arms : Fin m → ℕ} {x y : Vertex arms}
    (hx : x ≠ none) (hy : y ≠ none) (h : (graph arms).Adj x y) :
    branch x = branch y := by
  cases x with
  | none => contradiction
  | some x =>
    cases y with
    | none => contradiction
    | some y =>
      rcases x with ⟨i,p⟩
      rcases y with ⟨j,q⟩
      simp only [graph, adj] at h
      simp [branch, h.1]

/-- A connected piece that does not contain the center lies in one arm. -/
theorem connected_piece_one_arm {m : ℕ} {arms : Fin m → ℕ} (s : Set (Vertex arms))
    (hcenter : none ∉ s) (hconn : ((graph arms).induce s).Connected)
    {x y : Vertex arms} (hx : x ∈ s) (hy : y ∈ s) : branch x = branch y := by
  have hp := hconn.preconnected ⟨x,hx⟩ ⟨y,hy⟩
  rw [SimpleGraph.reachable_iff_reflTransGen] at hp
  have inv : ∀ a b : {v // v ∈ s},
      Relation.ReflTransGen ((graph arms).induce s).Adj a b → branch a.val = branch b.val := by
    intro a b h
    induction h with
    | refl => rfl
    | @tail b c hpath hedge ih =>
      apply ih.trans
      apply adjacent_same_branch (by intro h; exact hcenter (h ▸ b.property))
        (by intro h; exact hcenter (h ▸ c.property))
      exact hedge
  exact inv ⟨x,hx⟩ ⟨y,hy⟩ hp

theorem connected_piece_has_arm {m : ℕ} {arms : Fin m → ℕ} (s : Set (Vertex arms))
    (hcenter : none ∉ s) (hconn : ((graph arms).induce s).Connected) :
    ∃ i : Fin m, ∀ y ∈ s, branch y = some i := by
  obtain ⟨⟨x,hx⟩⟩ := hconn.nonempty
  cases x with
  | none => exact (hcenter hx).elim
  | some x =>
    rcases x with ⟨i,p⟩
    refine ⟨i, ?_⟩
    intro y hy
    have h := connected_piece_one_arm s hcenter hconn hx hy
    simpa [branch] using h.symm

end Hornak
-- ==== END HornakGraph ====

-- ==== BEGIN HornakPacking ====

/-! Exact allocation of fixed-size pieces among finite arm capacities. -/
namespace Hornak
open scoped BigOperators

/-- Any number up to the total capacity can be distributed among the bins. -/
theorem allocate {α : Type*} [DecidableEq α] (s : Finset α) (capacity : α → ℕ)
    (a : ℕ) (ha : a ≤ ∑ i ∈ s, capacity i) :
    ∃ used : α → ℕ, (∀ i ∈ s, used i ≤ capacity i) ∧
      (∑ i ∈ s, used i) = a := by
  induction s using Finset.induction_on generalizing a with
  | empty =>
    have hz : a = 0 := by simpa using ha
    subst a
    exact ⟨fun _ => 0, by simp⟩
  | @insert x s hx ih =>
    simp only [Finset.sum_insert hx] at ha
    let t := min a (capacity x)
    have hrest : a - t ≤ ∑ i ∈ s, capacity i := by
      dsimp [t]
      omega
    obtain ⟨used, hb, he⟩ := ih (a-t) hrest
    refine ⟨Function.update used x t, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · simp only [Function.update_self]
        exact Nat.min_le_right _ _
      · rw [Function.update_of_ne (by intro h; subst i; exact hx hi)]
        exact hb i hi
    · rw [Finset.sum_insert hx, Function.update_self]
      have hsum : (∑ i ∈ s, Function.update used x t i) = ∑ i ∈ s, used i := by
        apply Finset.sum_congr rfl
        intro i hi
        have hne : i ≠ x := by intro h; subst i; exact hx hi
        exact Function.update_of_ne hne t used
      rw [hsum, he]
      dsimp [t]
      omega

theorem allocate_iff {α : Type*} [DecidableEq α] (s : Finset α) (capacity : α → ℕ) (a : ℕ) :
    (∃ used : α → ℕ, (∀ i ∈ s, used i ≤ capacity i) ∧ (∑ i ∈ s, used i) = a) ↔
      a ≤ ∑ i ∈ s, capacity i := by
  constructor
  · rintro ⟨used, hb, he⟩
    rw [← he]
    exact Finset.sum_le_sum (fun i hi => hb i hi)
  · exact allocate s capacity a

/-- Once the larger pieces are assigned, the number of smaller pieces that
fits in an arm is exactly its remaining capacity divided by their size. -/
theorem arm_capacity_iff (x i b a : ℕ) (hi : 0 < i) (hb : b*(i+1) ≤ x) :
    a*i + b*(i+1) ≤ x ↔ a ≤ (x-b*(i+1))/i := by
  rw [Nat.le_div_iff_mul_le hi]
  omega

/-- The written proof's fixed-larger-pieces allocation criterion, for an
arbitrary finite set of arms and every positive smaller piece size. -/
theorem fixed_large_packing_iff {α : Type*} [DecidableEq α] (s : Finset α)
    (capacity large : α → ℕ) (i a : ℕ) (hi : 0 < i)
    (hb : ∀ j ∈ s, large j*(i+1) ≤ capacity j) :
    (∃ small : α → ℕ, (∀ j ∈ s, small j*i + large j*(i+1) ≤ capacity j) ∧
      (∑ j ∈ s, small j) = a) ↔
    a ≤ ∑ j ∈ s, (capacity j-large j*(i+1))/i := by
  constructor
  · rintro ⟨small, hs, hsum⟩
    apply (allocate_iff s (fun j => (capacity j-large j*(i+1))/i) a).mp
    refine ⟨small, ?_, hsum⟩
    intro j hj
    exact (arm_capacity_iff _ _ _ _ hi (hb j hj)).mp (hs j hj)
  · intro ha
    obtain ⟨small, hs, hsum⟩ := allocate s (fun j => (capacity j-large j*(i+1))/i) a ha
    refine ⟨small, ?_, hsum⟩
    intro j hj
    exact (arm_capacity_iff _ _ _ _ hi (hb j hj)).mpr (hs j hj)

/-- Quotient-and-remainder form of the two-size capacity condition. The
second inequality is the exact carry allowance in a single arm. -/
theorem two_size_capacity_iff (x i a b : ℕ) (hi : 0 < i) :
    a*i + b*(i+1) ≤ x ↔
      a+b ≤ x/i ∧ b ≤ x%i + i*(x/i-(a+b)) := by
  have hdiv : (x/i)*i + x%i = x := by simpa [Nat.mul_comm] using Nat.div_add_mod x i
  constructor
  · intro h
    have hab : a+b ≤ x/i := by
      apply (Nat.le_div_iff_mul_le hi).2
      nlinarith
    have hsub : x/i-(a+b)+(a+b)=x/i := Nat.sub_add_cancel hab
    constructor
    · exact hab
    · nlinarith
  · rintro ⟨hab, hcarry⟩
    have hsub : x/i-(a+b)+(a+b)=x/i := Nat.sub_add_cancel hab
    nlinarith

/-- The nonnegative ceiling cost for placing `b` larger pieces. -/
def carryCost (i u b : ℕ) : ℕ := (b-u+(i-1))/i

theorem carryCost_le_iff (i u b c : ℕ) (hi : 0 < i) :
    carryCost i u b ≤ c ↔ b ≤ u+i*c := by
  unfold carryCost
  rw [Nat.div_le_iff_le_mul hi]
  have hi1 : i-1+1=i := by omega
  have hright : c*i+i-1+1=c*i+i := by omega
  by_cases h : b ≤ u
  · simp only [Nat.sub_eq_zero_of_le h, zero_add]
    constructor <;> intro hc <;> nlinarith
  · have hsub : b-u+u=b := Nat.sub_add_cancel (by omega)
    constructor <;> intro hc <;> nlinarith

theorem two_size_capacity_with_cost (x i a b : ℕ) (hi : 0 < i) :
    a*i+b*(i+1) ≤ x ↔ a+b+carryCost i (x%i) b ≤ x/i := by
  rw [two_size_capacity_iff x i a b hi]
  constructor
  · rintro ⟨hab,hcarry⟩
    have hc := (carryCost_le_iff i (x%i) b (x/i-(a+b)) hi).2 hcarry
    omega
  · intro h
    have hab : a+b ≤ x/i := by omega
    refine ⟨hab, ?_⟩
    apply (carryCost_le_iff i (x%i) b (x/i-(a+b)) hi).1
    omega

/-- Exact capacity formula, with truncation avoided by the feasibility
hypothesis for the already placed larger pieces. -/
theorem remaining_capacity_with_cost (x i b : ℕ) (hi : 0 < i)
    (hb : b*(i+1) ≤ x) :
    (x-b*(i+1))/i + b + carryCost i (x%i) b = x/i := by
  let c := carryCost i (x%i) b
  have hcost : b+c ≤ x/i := by
    have h := (two_size_capacity_with_cost x i 0 b hi).1 (by simpa using hb)
    simpa [c] using h
  have hlo : (x-b*(i+1))/i + b+c ≤ x/i := by
    have hdiv := Nat.div_mul_le_self (x-b*(i+1)) i
    have hfeas : ((x-b*(i+1))/i)*i + b*(i+1) ≤ x := by omega
    exact (two_size_capacity_with_cost x i ((x-b*(i+1))/i) b hi).1 hfeas
  have hfeas : (x/i-(b+c))*i+b*(i+1) ≤ x := by
    apply (two_size_capacity_with_cost x i (x/i-(b+c)) b hi).2
    dsimp [c] at *
    omega
  have hhi : x/i-(b+c) ≤ (x-b*(i+1))/i :=
    (arm_capacity_iff x i b _ hi hb).1 hfeas
  dsimp [c] at *
  omega

theorem sum_remaining_capacity_with_cost {α : Type*} (s : Finset α)
    (capacity large : α → ℕ) (i : ℕ) (hi : 0 < i)
    (hb : ∀ j ∈ s, large j*(i+1) ≤ capacity j) :
    (∑ j ∈ s, (capacity j-large j*(i+1))/i) + (∑ j ∈ s, large j) +
      (∑ j ∈ s, carryCost i (capacity j%i) (large j)) =
        ∑ j ∈ s, capacity j/i := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  exact remaining_capacity_with_cost (capacity j) i (large j) hi (hb j hj)

theorem fixed_large_budget_iff {α : Type*} [DecidableEq α] (s : Finset α)
    (capacity large : α → ℕ) (i a : ℕ) (hi : 0 < i)
    (hb : ∀ j ∈ s, large j*(i+1) ≤ capacity j) :
    (∃ small : α → ℕ, (∀ j ∈ s, small j*i + large j*(i+1) ≤ capacity j) ∧
      (∑ j ∈ s, small j) = a) ↔
    a + (∑ j ∈ s, large j) + (∑ j ∈ s, carryCost i (capacity j%i) (large j)) ≤
      ∑ j ∈ s, capacity j/i := by
  rw [fixed_large_packing_iff s capacity large i a hi hb]
  have h := sum_remaining_capacity_with_cost s capacity large i hi hb
  omega

/-- Maximum larger-piece count in one arm for a specified carry budget. -/
def armAllowance (x i c : ℕ) : ℕ := min (x/(i+1)) (x%i+i*c)

theorem armAllowance_iff (x i b c : ℕ) (hi : 0 < i) :
    b ≤ armAllowance x i c ↔ b*(i+1) ≤ x ∧ carryCost i (x%i) b ≤ c := by
  simp only [armAllowance, le_min_iff, Nat.le_div_iff_mul_le (by omega : 0 < i+1),
    carryCost_le_iff i (x%i) b c hi]

theorem armAllowance_mono (x i c d : ℕ) (h : c ≤ d) :
    armAllowance x i c ≤ armAllowance x i d := by
  unfold armAllowance
  exact min_le_min le_rfl (Nat.add_le_add_left (Nat.mul_le_mul_left i h) _)

theorem armAllowance_step (x i c : ℕ) :
    armAllowance x i (c+1) ≤ armAllowance x i c+i := by
  unfold armAllowance
  simp only [Nat.mul_add, Nat.mul_one]
  omega

theorem sum_update_balance {α : Type*} [DecidableEq α] (s : Finset α)
    (f : α → ℕ) (j : α) (hj : j ∈ s) (v : ℕ) :
    (∑ i ∈ s, Function.update f j v i) + f j = (∑ i ∈ s, f i) + v := by
  have h := Finset.sum_erase_add s f hj
  have h' := Finset.sum_erase_add s (Function.update f j v) hj
  have he : (∑ i ∈ s.erase j, Function.update f j v i) = ∑ i ∈ s.erase j, f i := by
    apply Finset.sum_congr rfl
    intro i hi
    have hn : i ≠ j := (Finset.mem_erase.mp hi).1
    exact Function.update_of_ne hn v f
  rw [he, Function.update_self] at h'
  omega

/-- Removing one unit of total carry budget loses at most one piece-size
unit of larger-piece capacity. -/
theorem allowance_remove_one {α : Type*} [DecidableEq α] (s : Finset α)
    (capacity budget : α → ℕ) (i K : ℕ) (hbudget : (∑ j ∈ s, budget j) = K+1) :
    ∃ reduced : α → ℕ,
      (∀ j ∈ s, reduced j ≤ budget j) ∧
      (∑ j ∈ s, reduced j) = K ∧
      (∑ j ∈ s, armAllowance (capacity j) i (budget j)) ≤
        (∑ j ∈ s, armAllowance (capacity j) i (reduced j)) + i := by
  have hex : ∃ j ∈ s, 0 < budget j := by
    by_contra h
    push Not at h
    have hz : (∑ j ∈ s, budget j) = 0 := Finset.sum_eq_zero (fun j hj => by have := h j hj; omega)
    omega
  obtain ⟨j,hj,hjpos⟩ := hex
  let reduced := Function.update budget j (budget j-1)
  refine ⟨reduced, ?_, ?_, ?_⟩
  · intro k hk
    by_cases he : k = j
    · subst k
      simp [reduced]
    · simp [reduced, Function.update_of_ne he]
  · have h := sum_update_balance s budget j hj (budget j-1)
    dsimp [reduced]
    omega
  · let f := fun k => armAllowance (capacity k) i (budget k)
    have hf : (fun k => armAllowance (capacity k) i (reduced k)) =
        Function.update f j (armAllowance (capacity j) i (budget j-1)) := by
      funext k
      by_cases he : k = j
      · subst k
        simp [f, reduced]
      · simp [f, reduced, Function.update_of_ne he]
    rw [hf]
    change (∑ k ∈ s, armAllowance (capacity k) i (budget k)) ≤
      (∑ k ∈ s, Function.update f j (armAllowance (capacity j) i (budget j-1)) k) + i
    have hsum := sum_update_balance s f j hj (armAllowance (capacity j) i (budget j-1))
    have hstep := armAllowance_step (capacity j) i (budget j-1)
    have hindex : budget j-1+1 = budget j := by omega
    rw [hindex] at hstep
    change (∑ k ∈ s, Function.update f j (armAllowance (capacity j) i (budget j-1)) k) +
      armAllowance (capacity j) i (budget j) =
        (∑ k ∈ s, armAllowance (capacity k) i (budget k)) +
          armAllowance (capacity j) i (budget j-1) at hsum
    omega

end Hornak
-- ==== END HornakPacking ====

-- ==== BEGIN HornakMaximum ====

/-! The finite maximum M(K) and its one-step carry-budget bound. -/
namespace Hornak
open scoped BigOperators

noncomputable def choices (m K : ℕ) : Finset (Fin m → Fin (K+1)) := by
  classical
  exact Finset.univ.filter (fun f => (∑ j, (f j).val) ≤ K)

noncomputable def score {m K : ℕ} (capacity : Fin m → ℕ) (i : ℕ)
    (f : Fin m → Fin (K+1)) : ℕ :=
  ∑ j, armAllowance (capacity j) i (f j).val

noncomputable def maxLarge {m : ℕ} (capacity : Fin m → ℕ) (i K : ℕ) : ℕ :=
  (choices m K).sup (score capacity i)

theorem score_le_maxLarge {m : ℕ} (capacity budget : Fin m → ℕ) (i K : ℕ)
    (hb : (∑ j, budget j) ≤ K) :
    (∑ j, armAllowance (capacity j) i (budget j)) ≤ maxLarge capacity i K := by
  classical
  let f : Fin m → Fin (K+1) := fun j => ⟨budget j, by
    have h := Finset.single_le_sum (s := Finset.univ) (f := budget)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    omega⟩
  have hf : f ∈ choices m K := by
    simp [choices, f, hb]
  have h := Finset.le_sup (f := score capacity i) hf
  simpa [score, f, maxLarge] using h

theorem maxLarge_mono {m : ℕ} (capacity : Fin m → ℕ) (i K : ℕ) :
    maxLarge capacity i K ≤ maxLarge capacity i (K+1) := by
  classical
  unfold maxLarge
  apply Finset.sup_le
  intro f hf
  have h := (Finset.mem_filter.mp hf).2
  exact score_le_maxLarge capacity (fun j => (f j).val) i (K+1) (by omega)

theorem maxLarge_step {m : ℕ} (capacity : Fin m → ℕ) (i K : ℕ) :
    maxLarge capacity i (K+1) ≤ maxLarge capacity i K + i := by
  classical
  unfold maxLarge at ⊢
  apply Finset.sup_le
  intro f hf
  have h := (Finset.mem_filter.mp hf).2
  by_cases hsmall : (∑ j, (f j).val) ≤ K
  · have hx := score_le_maxLarge capacity (fun j => (f j).val) i K hsmall
    dsimp [score] at ⊢
    unfold maxLarge at hx
    omega
  · have heq : (∑ j, (f j).val) = K+1 := by omega
    obtain ⟨reduced, _, hsum, hscore⟩ :=
      allowance_remove_one Finset.univ capacity (fun j => (f j).val) i K heq
    have hmax := score_le_maxLarge capacity reduced i K (by simpa using hsum.le)
    dsimp [score] at ⊢
    unfold maxLarge at hmax
    omega

/-- The maximum has the exact allocation meaning used in the paper: the
larger pieces fit within the given carry-cost budget. -/
theorem large_packing_iff {m : ℕ} (capacity : Fin m → ℕ) (i K b : ℕ) (hi : 0 < i) :
    (∃ large : Fin m → ℕ, (∑ j, large j) = b ∧
      (∀ j, large j*(i+1) ≤ capacity j) ∧
      (∑ j, carryCost i (capacity j%i) (large j)) ≤ K) ↔
    b ≤ maxLarge capacity i K := by
  classical
  constructor
  · rintro ⟨large, hsum, hfit, hcost⟩
    rw [← hsum]
    calc
      (∑ j, large j) ≤ ∑ j, armAllowance (capacity j) i (carryCost i (capacity j%i) (large j)) := by
        apply Finset.sum_le_sum
        intro j _
        exact (armAllowance_iff _ _ _ _ hi).2 ⟨hfit j, le_rfl⟩
      _ ≤ maxLarge capacity i K := score_le_maxLarge capacity
        (fun j => carryCost i (capacity j%i) (large j)) i K hcost
  · intro hb
    have hne : (choices m K).Nonempty := by
      let zero : Fin m → Fin (K+1) := fun _ => ⟨0, by omega⟩
      refine ⟨zero, ?_⟩
      simp [choices, zero]
    obtain ⟨f,hf,hmax⟩ := Finset.exists_mem_eq_sup (choices m K) hne (score capacity i)
    have hbudget := (Finset.mem_filter.mp hf).2
    have hb' : b ≤ ∑ j, armAllowance (capacity j) i (f j).val := by
      simpa [maxLarge, score, hmax] using hb
    obtain ⟨large, hlarge, hsum⟩ := allocate Finset.univ
      (fun j => armAllowance (capacity j) i (f j).val) b hb'
    refine ⟨large, hsum, ?_, ?_⟩
    · intro j
      exact ((armAllowance_iff _ _ _ _ hi).1 (hlarge j (Finset.mem_univ j))).1
    · calc
        (∑ j, carryCost i (capacity j%i) (large j)) ≤ ∑ j, (f j).val := by
          apply Finset.sum_le_sum
          intro j _
          exact ((armAllowance_iff _ _ _ _ hi).1 (hlarge j (Finset.mem_univ j))).2
        _ ≤ K := hbudget

/-- Complete two-size arm-packing criterion from Section 1, with the
nonnegative budget `K` expressed by its exact additive equation. -/
theorem two_size_packing_iff {m : ℕ} (capacity : Fin m → ℕ) (i a b K : ℕ)
    (hi : 0 < i) (hbudget : a+b+K = ∑ j, capacity j/i) :
    (∃ small large : Fin m → ℕ,
      (∑ j, small j) = a ∧ (∑ j, large j) = b ∧
      ∀ j, small j*i+large j*(i+1) ≤ capacity j) ↔
    b ≤ maxLarge capacity i K := by
  classical
  constructor
  · rintro ⟨small,large,hsmall,hlarge,hfit⟩
    have hb : ∀ j ∈ Finset.univ, large j*(i+1) ≤ capacity j := by
      intro j _
      have h := hfit j
      omega
    have hcost := (fixed_large_budget_iff Finset.univ capacity large i a hi hb).1
      ⟨small, (fun j _ => hfit j), hsmall⟩
    apply (large_packing_iff capacity i K b hi).1
    refine ⟨large, hlarge, (fun j => hb j (Finset.mem_univ j)), ?_⟩
    rw [hlarge, ← hbudget] at hcost
    omega
  · intro hb
    obtain ⟨large,hlarge,hfit,hcost⟩ := (large_packing_iff capacity i K b hi).2 hb
    have hb' : ∀ j ∈ Finset.univ, large j*(i+1) ≤ capacity j := fun j _ => hfit j
    have h := (fixed_large_budget_iff Finset.univ capacity large i a hi hb').2 (by
      rw [hlarge, ← hbudget]
      omega)
    obtain ⟨small,hfit',hsmall⟩ := h
    exact ⟨small,large,hsmall,hlarge,fun j => hfit' j (Finset.mem_univ j)⟩

/-- Transfer feasibility from one endpoint to the next smaller larger-piece
count while preserving the total number of occupied vertices. -/
theorem transfer_to_fewer_large {m : ℕ} (capacity : Fin m → ℕ) (i a b K : ℕ)
    (hi : 0 < i) (hbudget : (a+i+1)+b+K = ∑ j, capacity j/i)
    (hfeasible : ∃ small large : Fin m → ℕ,
      (∑ j, small j) = a ∧ (∑ j, large j) = b+i ∧
      ∀ j, small j*i+large j*(i+1) ≤ capacity j) :
    ∃ small large : Fin m → ℕ,
      (∑ j, small j) = a+i+1 ∧ (∑ j, large j) = b ∧
      ∀ j, small j*i+large j*(i+1) ≤ capacity j := by
  have hbigger : a+(b+i)+(K+1) = ∑ j, capacity j/i := by omega
  have h := (two_size_packing_iff capacity i a (b+i) (K+1) hi hbigger).1 hfeasible
  have hstep := maxLarge_step capacity i K
  apply (two_size_packing_iff capacity i (a+i+1) b K hi hbudget).2
  omega

end Hornak
-- ==== END HornakMaximum ====

-- ==== BEGIN HornakResidues ====

/-! Residue identities used by the endpoint and explicit-family arguments. -/
namespace Hornak

theorem consecutive_quotient_threshold (k h v : ℕ) (hk : 2 ≤ k) :
    k ≤ (h*k+v)/(k-1)+v ↔ k-1 ≤ h+v := by
  have hk' : 0 < k-1 := by omega
  have hk'' : k-1+1 = k := by omega
  constructor
  · intro hbound
    by_contra hsmall
    have hlt : (h*k+v)/(k-1) < h+1 := by
      apply (Nat.div_lt_iff_lt_mul hk').2
      nlinarith
    omega
  · intro hlarge
    have hle : h+1 ≤ (h*k+v)/(k-1) := by
      apply (Nat.le_div_iff_mul_le hk').2
      nlinarith
    omega

/-- Complementary capacity formula in additive form, which remains valid
when the number of smaller pieces exceeds the larger-piece quotient. -/
theorem remaining_large_capacity (x i a : ℕ) (ha : a*i ≤ x) :
    (x-a*i)/(i+1)+a = x/(i+1)+(x%(i+1)+a)/(i+1) := by
  have hpos : 0 < i+1 := by omega
  have hsub := Nat.sub_add_cancel ha
  have hsum : x+a = (x-a*i)+a*(i+1) := by nlinarith
  have hfirst : (x+a)/(i+1) = (x-a*i)/(i+1)+a := by
    rw [hsum, Nat.add_mul_div_right _ _ hpos]
  have hdiv := Nat.div_add_mod x (i+1)
  have hsum' : x+a = (x%(i+1)+a)+(i+1)*(x/(i+1)) := by nlinarith
  have hsecond : (x+a)/(i+1) = x/(i+1)+(x%(i+1)+a)/(i+1) := by
    rw [hsum', Nat.add_mul_div_left _ _ hpos]
    omega
  omega

theorem complementary_carry_le_one (i v a : ℕ) (hv : v < i+1) (ha : a ≤ i) :
    (v+a)/(i+1) ≤ 1 := by
  have h : (v+a)/(i+1) < 2 := by
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < i+1)).2
    omega
  omega

theorem complementary_carry_iff (i v a : ℕ) (hv : v < i+1) :
    1 ≤ (v+a)/(i+1) ↔ (i+1)-v ≤ a := by
  rw [Nat.le_div_iff_mul_le (by omega : 0 < i+1)]
  simp only [one_mul]
  omega

theorem fixed_small_packing_iff {α : Type*} [DecidableEq α] (s : Finset α)
    (capacity small : α → ℕ) (i b : ℕ)
    (ha : ∀ j ∈ s, small j*i ≤ capacity j) :
    (∃ large : α → ℕ, (∀ j ∈ s, small j*i + large j*(i+1) ≤ capacity j) ∧
      (∑ j ∈ s, large j) = b) ↔
    b ≤ ∑ j ∈ s, (capacity j-small j*i)/(i+1) := by
  constructor
  · rintro ⟨large,hfit,hsum⟩
    apply (allocate_iff s (fun j => (capacity j-small j*i)/(i+1)) b).1
    refine ⟨large, ?_, hsum⟩
    intro j hj
    rw [Nat.le_div_iff_mul_le (by omega : 0 < i+1)]
    have h := hfit j hj
    have hs := ha j hj
    omega
  · intro hb
    obtain ⟨large,hfit,hsum⟩ := allocate s (fun j => (capacity j-small j*i)/(i+1)) b hb
    refine ⟨large, ?_, hsum⟩
    intro j hj
    have h := (Nat.le_div_iff_mul_le (by omega : 0 < i+1)).1 (hfit j hj)
    have hs := ha j hj
    omega

theorem complementary_sum_capacity {α : Type*} (s : Finset α)
    (capacity small : α → ℕ) (i : ℕ) (ha : ∀ j ∈ s, small j*i ≤ capacity j) :
    (∑ j ∈ s, (capacity j-small j*i)/(i+1)) + (∑ j ∈ s, small j) =
      (∑ j ∈ s, capacity j/(i+1)) +
        (∑ j ∈ s, (capacity j%(i+1)+small j)/(i+1)) := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  exact remaining_large_capacity (capacity j) i (small j) (ha j hj)

/-- A prescribed minimum in one arm can be reserved before distributing
all remaining pieces, provided the total capacity is sufficient. -/
theorem allocate_with_minimum {α : Type*} [DecidableEq α] (s : Finset α)
    (capacity : α → ℕ) (a jmin : ℕ) (j : α) (hj : j ∈ s)
    (hmin : jmin ≤ capacity j) (hma : jmin ≤ a) (htotal : a ≤ ∑ k ∈ s, capacity k) :
    ∃ used : α → ℕ, (∀ k ∈ s, used k ≤ capacity k) ∧
      (∑ k ∈ s, used k) = a ∧ jmin ≤ used j := by
  let cap' := Function.update capacity j (capacity j-jmin)
  have hcap := sum_update_balance s capacity j hj (capacity j-jmin)
  have hrest : a-jmin ≤ ∑ k ∈ s, cap' k := by
    dsimp [cap']
    omega
  obtain ⟨used, hb, hsum⟩ := allocate s cap' (a-jmin) hrest
  let out := Function.update used j (used j+jmin)
  refine ⟨out, ?_, ?_, ?_⟩
  · intro k hk
    by_cases he : k = j
    · subst k
      have hh := hb j hj
      simp only [cap', Function.update_self] at hh
      simp only [out, Function.update_self]
      omega
    · have hh := hb k hk
      simp only [cap', Function.update_of_ne he] at hh
      simp only [out, Function.update_of_ne he]
      exact hh
  · have h := sum_update_balance s used j hj (used j+jmin)
    dsimp [out]
    omega
  · simp [out]

/-- If the baseline quotient capacity suffices, no carry condition is needed. -/
theorem packing_baseline {m : ℕ} (capacity : Fin m → ℕ) (i a b : ℕ)
    (hi : 0 < i) (ha : a ≤ ∑ j, capacity j/i)
    (hb : a+b ≤ ∑ j, capacity j/(i+1)) :
    ∃ small large : Fin m → ℕ,
      (∑ j, small j) = a ∧ (∑ j, large j) = b ∧
      ∀ j, small j*i + large j*(i+1) ≤ capacity j := by
  obtain ⟨small,hs,hsum⟩ := allocate Finset.univ (fun j => capacity j/i) a ha
  have hfit : ∀ j ∈ Finset.univ, small j*i ≤ capacity j := by
    intro j hj
    exact (Nat.le_div_iff_mul_le hi).1 (hs j hj)
  have hrem := complementary_sum_capacity Finset.univ capacity small i hfit
  rw [hsum] at hrem
  have hlarge : b ≤ ∑ j, (capacity j-small j*i)/(i+1) := by omega
  obtain ⟨large,hlfit,hlsum⟩ := (fixed_small_packing_iff Finset.univ capacity small i b hfit).2 hlarge
  exact ⟨small,large,hsum,hlsum,fun j => hlfit j (Finset.mem_univ j)⟩

/-- One designated carry supplies one extra larger-piece slot. -/
theorem packing_one_carry {m : ℕ} (capacity : Fin m → ℕ) (i a b : ℕ)
    (hi : 0 < i) (ha : a ≤ ∑ j, capacity j/i)
    (hb : a+b ≤ (∑ j, capacity j/(i+1))+1) (p : Fin m)
    (hmin : (i+1)-capacity p%(i+1) ≤ a)
    (hcap : (i+1)-capacity p%(i+1) ≤ capacity p/i) :
    ∃ small large : Fin m → ℕ,
      (∑ j, small j) = a ∧ (∑ j, large j) = b ∧
      ∀ j, small j*i + large j*(i+1) ≤ capacity j := by
  obtain ⟨small,hs,hsum,hminimum⟩ := allocate_with_minimum Finset.univ
    (fun j => capacity j/i) a ((i+1)-capacity p%(i+1)) p (Finset.mem_univ p) hcap hmin ha
  have hfit : ∀ j ∈ Finset.univ, small j*i ≤ capacity j := by
    intro j hj
    exact (Nat.le_div_iff_mul_le hi).1 (hs j hj)
  have hv : capacity p%(i+1) < i+1 := Nat.mod_lt _ (by omega)
  have hc : 1 ≤ (capacity p%(i+1)+small p)/(i+1) :=
    (complementary_carry_iff i _ _ hv).2 hminimum
  have hcsum : 1 ≤ ∑ j, (capacity j%(i+1)+small j)/(i+1) := by
    calc
      1 ≤ (capacity p%(i+1)+small p)/(i+1) := hc
      _ ≤ ∑ j, (capacity j%(i+1)+small j)/(i+1) :=
        Finset.single_le_sum (f := fun j => (capacity j%(i+1)+small j)/(i+1))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)
  have hrem := complementary_sum_capacity Finset.univ capacity small i hfit
  rw [hsum] at hrem
  have hlarge : b ≤ ∑ j, (capacity j-small j*i)/(i+1) := by omega
  obtain ⟨large,hlfit,hlsum⟩ := (fixed_small_packing_iff Finset.univ capacity small i b hfit).2 hlarge
  exact ⟨small,large,hsum,hlsum,fun j => hlfit j (Finset.mem_univ j)⟩

/-- The two endpoint cases in Section 2, stated as an exact packing theorem.
The carry witness is the contribution of the arithmetic admissibility test. -/
theorem regular_endpoint_packing {m : ℕ} (capacity : Fin m → ℕ) (i a b γ : ℕ)
    (hi : 0 < i) (ha : a ≤ ∑ j, capacity j/i) (hγ : γ ≤ 1)
    (hb : a+b = (∑ j, capacity j/(i+1))+γ)
    (hcarry : γ = 1 → ∃ p : Fin m,
      (i+1)-capacity p%(i+1) ≤ a ∧
      (i+1)-capacity p%(i+1) ≤ capacity p/i) :
    ∃ small large : Fin m → ℕ,
      (∑ j, small j) = a ∧ (∑ j, large j) = b ∧
      ∀ j, small j*i + large j*(i+1) ≤ capacity j := by
  by_cases hz : γ = 0
  · apply packing_baseline capacity i a b hi ha
    omega
  · have he : γ = 1 := by omega
    obtain ⟨p,hmin,hcap⟩ := hcarry he
    apply packing_one_carry capacity i a b hi ha (by omega) p hmin hcap

theorem transfer_many_fewer_large {m : ℕ} (capacity : Fin m → ℕ)
    (i a b K t : ℕ) (hi : 0 < i)
    (hbudget : (a+t*(i+1))+b+K = ∑ j, capacity j/i)
    (hfeasible : ∃ small large : Fin m → ℕ,
      (∑ j, small j) = a ∧ (∑ j, large j) = b+t*i ∧
      ∀ j, small j*i+large j*(i+1) ≤ capacity j) :
    ∃ small large : Fin m → ℕ,
      (∑ j, small j) = a+t*(i+1) ∧ (∑ j, large j) = b ∧
      ∀ j, small j*i+large j*(i+1) ≤ capacity j := by
  induction t generalizing a with
  | zero => simpa using hfeasible
  | succ t ih =>
    have hintermediate : ∃ small large : Fin m → ℕ,
        (∑ j, small j) = a+i+1 ∧ (∑ j, large j) = b+t*i ∧
        ∀ j, small j*i+large j*(i+1) ≤ capacity j := by
      apply transfer_to_fewer_large capacity i a (b+t*i) (K+t) hi
      · simp only [Nat.succ_mul, Nat.mul_add, Nat.mul_one] at hbudget ⊢
        omega
      · simpa only [Nat.succ_mul, Nat.add_assoc] using hfeasible
    have hb : ((a+i+1)+t*(i+1))+b+K = ∑ j, capacity j/i := by
      simp only [Nat.succ_mul] at hbudget
      omega
    have hresult := ih (a+i+1) hb hintermediate
    simpa only [Nat.succ_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hresult

end Hornak
-- ==== END HornakResidues ====

-- ==== BEGIN HornakSegments ====

/-! Connected intervals in the actual star-like graph. -/
namespace Hornak

def armSegment {m : ℕ} {arms : Fin m → ℕ} (i : Fin m) (lo hi : ℕ) : Set (Vertex arms) :=
  {v | ∃ p : Fin (arms i), v = some ⟨i,p⟩ ∧ lo ≤ p.val ∧ p.val < hi}

theorem armSegment_member {m : ℕ} {arms : Fin m → ℕ} (i : Fin m)
    (lo hi : ℕ) (p : Fin (arms i)) (hl : lo ≤ p.val) (hh : p.val < hi) :
    some ⟨i,p⟩ ∈ armSegment i lo hi := ⟨p,rfl,hl,hh⟩

theorem armSegment_connected {m : ℕ} {arms : Fin m → ℕ} (i : Fin m)
    (lo hi : ℕ) (hlo : lo < hi) (hhi : hi ≤ arms i) :
    ((graph arms).induce (armSegment i lo hi)).Connected := by
  let root : {v // v ∈ armSegment i lo hi} :=
    ⟨some ⟨i,⟨lo, by omega⟩⟩, armSegment_member (arms := arms) i lo hi ⟨lo, by omega⟩ (by simp) hlo⟩
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨root, ?_⟩
  intro v
  obtain ⟨p,hv,hpl,hph⟩ := v.property
  have hreach : ∀ n (hl : lo ≤ n) (hn : n < hi),
      ((graph arms).induce (armSegment i lo hi)).Reachable root
        ⟨some ⟨i,⟨n, by omega⟩⟩, armSegment_member (arms := arms) i lo hi ⟨n, by omega⟩ hl hn⟩ := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hl hn
      by_cases he : n = lo
      · subst n
        exact SimpleGraph.Reachable.rfl
      · have hprev := ih (n-1) (by omega) (by omega) (by omega)
        apply hprev.trans
        apply SimpleGraph.Adj.reachable
        change (graph arms).Adj (some ⟨i,⟨n-1, by omega⟩⟩) (some ⟨i,⟨n, by omega⟩⟩)
        simp only [graph, adj, true_and]
        omega
  have h := hreach p.val hpl hph
  convert h using 1
  apply Subtype.ext
  exact hv

def position {m : ℕ} {arms : Fin m → ℕ} : Vertex arms → ℕ
  | none => 0
  | some ⟨_,p⟩ => p.val

theorem armSegment_card {m : ℕ} {arms : Fin m → ℕ} (i : Fin m)
    (lo hi : ℕ) (hlo : lo ≤ hi) (hhi : hi ≤ arms i) :
    Nat.card {v : Vertex arms // v ∈ armSegment i lo hi} = hi-lo := by
  classical
  have bounds (v : {v : Vertex arms // v ∈ armSegment i lo hi}) :
      lo ≤ position v.val ∧ position v.val < hi := by
    obtain ⟨p,hp,hl,hh⟩ := v.property
    rw [hp]
    exact ⟨hl,hh⟩
  let e : Fin (hi-lo) ≃ {v : Vertex arms // v ∈ armSegment i lo hi} := {
    toFun t := ⟨some ⟨i,⟨lo+t.val, by omega⟩⟩,
      armSegment_member (arms := arms) i lo hi ⟨lo+t.val, by omega⟩ (by simp) (by change lo+t.val < hi; have ht := t.isLt; omega)⟩
    invFun v := ⟨position v.val-lo, by have h := bounds v; omega⟩
    left_inv := by
      intro t
      apply Fin.ext
      simp [position]
    right_inv := by
      intro v
      apply Subtype.ext
      obtain ⟨p,hp,hl,hh⟩ := v.property
      change some ⟨i,⟨lo+(position v.val-lo), _⟩⟩ = v.val
      have hpos : position v.val = p.val := by rw [hp]; rfl
      have heq : (⟨lo+(position v.val-lo), by have h := bounds v; omega⟩ : Fin (arms i)) = p := by
        apply Fin.ext
        simp only [hpos]
        omega
      calc
        some ⟨i,⟨lo+(position v.val-lo), _⟩⟩ = some ⟨i,p⟩ := by rw [heq]
        _ = v.val := hp.symm
  }
  exact (Nat.card_congr e).symm.trans (by simp)

/-- The center together with an initial segment of each arm. -/
def centralSet {m : ℕ} {arms : Fin m → ℕ} (cut : Fin m → ℕ) : Set (Vertex arms)
  | none => True
  | some ⟨i,p⟩ => p.val < cut i

theorem centralSet_connected {m : ℕ} {arms : Fin m → ℕ} (cut : Fin m → ℕ) :
    ((graph arms).induce (centralSet (arms := arms) cut)).Connected := by
  let root : {v // v ∈ centralSet (arms := arms) cut} := ⟨none, trivial⟩
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨root, ?_⟩
  intro v
  rcases v with ⟨v,hv⟩
  cases v with
  | none => exact SimpleGraph.Reachable.rfl
  | some v =>
    rcases v with ⟨i,p⟩
    have hreach : ∀ n (hn : n < arms i) (hc : n < cut i),
        ((graph arms).induce (centralSet (arms := arms) cut)).Reachable root
          ⟨some ⟨i,⟨n,hn⟩⟩, hc⟩ := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro hn hc
        by_cases he : n = 0
        · subst n
          apply SimpleGraph.Adj.reachable
          change (graph arms).Adj none (some ⟨i,⟨0,hn⟩⟩)
          rfl
        · have hprev := ih (n-1) (by omega) (by omega) (by omega)
          apply hprev.trans
          apply SimpleGraph.Adj.reachable
          change (graph arms).Adj (some ⟨i,⟨n-1, by omega⟩⟩) (some ⟨i,⟨n,hn⟩⟩)
          simp only [graph, adj, true_and]
          omega
    exact hreach p.val p.isLt hv

theorem centralSet_card {m : ℕ} {arms : Fin m → ℕ} (cut : Fin m → ℕ)
    (hcut : ∀ i, cut i ≤ arms i) :
    Nat.card {v : Vertex arms // v ∈ centralSet (arms := arms) cut} = 1 + ∑ i, cut i := by
  classical
  let e : Vertex cut ≃ {v : Vertex arms // v ∈ centralSet (arms := arms) cut} := {
    toFun := fun v => match v with
      | none => ⟨none, trivial⟩
      | some ⟨i,p⟩ => ⟨some ⟨i,⟨p.val, lt_of_lt_of_le p.isLt (hcut i)⟩⟩, p.isLt⟩
    invFun := fun v => match v with
      | ⟨none,_⟩ => none
      | ⟨some ⟨i,p⟩,h⟩ => some ⟨i,⟨p.val,h⟩⟩
    left_inv := by
      intro v
      cases v with
      | none => rfl
      | some v => rcases v with ⟨i,p⟩; rfl
    right_inv := by
      intro ⟨v,h⟩
      cases v with
      | none => rfl
      | some v => rcases v with ⟨i,p⟩; rfl
  }
  calc
    Nat.card {v : Vertex arms // v ∈ centralSet (arms := arms) cut} = Nat.card (Vertex cut) :=
      (Nat.card_congr e).symm
    _ = Fintype.card (Vertex cut) := Nat.card_eq_fintype_card
    _ = 1 + ∑ i, cut i := vertex_card cut

/-- A finite disjoint connected set cover with the specified cardinalities is
an actual connected-fiber partition of the star graph. -/
theorem partition_of_sets {m p : ℕ} (arms : Fin m → ℕ) (sizes : Fin p → ℕ)
    (pieces : Fin p → Set (Vertex arms))
    (hcover : ∀ v, ∃ i, v ∈ pieces i)
    (hdisj : ∀ i j v, v ∈ pieces i → v ∈ pieces j → i = j)
    (hsize : ∀ i, Nat.card (pieces i) = sizes i)
    (hconn : ∀ i, ((graph arms).induce (pieces i)).Connected) :
    Partitionable arms sizes := by
  classical
  let color : Vertex arms → Fin p := fun v => Classical.choose (hcover v)
  have hcolor (v : Vertex arms) : v ∈ pieces (color v) := Classical.choose_spec (hcover v)
  have hfiber (i : Fin p) : {v : Vertex arms | color v = i} = pieces i := by
    ext v
    constructor
    · intro h
      rw [← h]
      exact hcolor v
    · intro h
      exact hdisj (color v) i v (hcolor v) h
  refine ⟨color, ?_⟩
  intro i
  constructor
  · have hcard : Nat.card {v : Vertex arms // color v = i} = Nat.card (pieces i) := by
      apply Nat.card_congr
      exact Equiv.setCongr (hfiber i)
    simpa [Nat.card_eq_fintype_card] using hcard.trans (hsize i)
  · rw [hfiber i]
    exact hconn i

theorem armSegment_iff {m : ℕ} {arms : Fin m → ℕ} (i : Fin m)
    (lo hi : ℕ) (v : Vertex arms) :
    v ∈ armSegment i lo hi ↔ branch v = some i ∧ lo ≤ position v ∧ position v < hi := by
  cases v with
  | none => simp [armSegment, branch]
  | some v =>
    rcases v with ⟨j,p⟩
    constructor
    · rintro ⟨q,h,hl,hh⟩
      have he : j = i := by
        have h' := Option.some.inj h
        exact congrArg Sigma.fst h'
      subst j
      have hp : p = q := by
        have h' := Option.some.inj h
        exact eq_of_heq (Sigma.mk.inj_iff.mp h').2
      subst q
      exact ⟨rfl,hl,hh⟩
    · rintro ⟨he,hl,hh⟩
      simp only [branch, Option.some.injEq] at he
      subst j
      exact ⟨p,rfl,hl,hh⟩

theorem centralSet_member {m : ℕ} {arms : Fin m → ℕ} (cut : Fin m → ℕ)
    (v : Vertex arms) : v ∈ centralSet (arms := arms) cut ↔
      v = none ∨ ∃ i, branch v = some i ∧ position v < cut i := by
  cases v with
  | none => change True ↔ _; simp
  | some v =>
    rcases v with ⟨j,p⟩
    change p.val < cut j ↔ _
    simp only [Option.some_ne_none, false_or, branch, Option.some.injEq, position]
    constructor
    · intro h
      exact ⟨j,rfl,h⟩
    · rintro ⟨i,h,hp⟩
      subst i
      exact hp

/-- A numerical tiling of the arm suffixes realizes an actual connected
partition, with the unoccupied prefixes forming the central piece. -/
theorem partition_of_interval_tiling {m p : ℕ} (arms cut : Fin m → ℕ)
    (host : Fin p → Fin m) (lo hi : Fin p → ℕ)
    (hcut : ∀ i, cut i ≤ arms i)
    (hinterval : ∀ k, cut (host k) ≤ lo k ∧ lo k < hi k ∧ hi k ≤ arms (host k))
    (hcover : ∀ i n, cut i ≤ n → n < arms i →
      ∃ k, host k = i ∧ lo k ≤ n ∧ n < hi k)
    (hdisj : ∀ k l, k ≠ l → host k = host l → hi k ≤ lo l ∨ hi l ≤ lo k) :
    Partitionable arms (Fin.cases (1 + ∑ i, cut i) (fun k => hi k-lo k)) := by
  classical
  let pieces : Fin (p+1) → Set (Vertex arms) := Fin.cases
    (centralSet (arms := arms) cut) (fun k => armSegment (host k) (lo k) (hi k))
  have hsep (k : Fin p) : Disjoint (centralSet (arms := arms) cut) (armSegment (host k) (lo k) (hi k)) := by
    rw [Set.disjoint_left]
    intro v hv hs
    obtain ⟨hbranch, hl, _⟩ := (armSegment_iff (host k) (lo k) (hi k) v).1 hs
    rcases (centralSet_member cut v).1 hv with hv | ⟨i,hi',hc⟩
    · subst v
      simp [branch] at hbranch
    · have he : i = host k := by simpa [hbranch] using hi'.symm
      subst i
      have := (hinterval k).1
      omega
  apply partition_of_sets arms _ pieces
  · intro v
    by_cases hc : v ∈ centralSet (arms := arms) cut
    · exact ⟨0,hc⟩
    · cases v with
      | none => exact (hc trivial).elim
      | some v =>
        rcases v with ⟨i,q⟩
        have hq : cut i ≤ q.val := by
          by_contra hh
          apply hc
          change q.val < cut i
          omega
        obtain ⟨k,hhost,hl,hh⟩ := hcover i q.val hq q.isLt
        refine ⟨k.succ, ?_⟩
        change some ⟨i,q⟩ ∈ armSegment (host k) (lo k) (hi k)
        apply (armSegment_iff _ _ _ _).2
        simp [branch, position, hhost, hl, hh]
  · intro x y v hx hy
    cases x using Fin.cases with
    | zero =>
      cases y using Fin.cases with
      | zero => rfl
      | succ k => exact ((Set.disjoint_left.mp (hsep k)) hx hy).elim
    | succ k =>
      cases y using Fin.cases with
      | zero => exact ((Set.disjoint_left.mp (hsep k)) hy hx).elim
      | succ l =>
        by_cases he : k = l
        · subst l
          rfl
        · change v ∈ armSegment (host k) (lo k) (hi k) at hx
          change v ∈ armSegment (host l) (lo l) (hi l) at hy
          obtain ⟨hk,hlk,huk⟩ := (armSegment_iff _ _ _ _).1 hx
          obtain ⟨hl,hll,hul⟩ := (armSegment_iff _ _ _ _).1 hy
          have hosts : host k = host l := Option.some.inj (hk.symm.trans hl)
          rcases hdisj k l he hosts with h | h <;> omega
  · intro x
    cases x using Fin.cases with
    | zero => exact centralSet_card cut hcut
    | succ k => exact armSegment_card (host k) (lo k) (hi k) (by have := hinterval k; omega) (hinterval k).2.2
  · intro x
    cases x using Fin.cases with
    | zero => exact centralSet_connected cut
    | succ k => exact armSegment_connected (host k) (lo k) (hi k) (hinterval k).2.1 (hinterval k).2.2

/-- Connected partitions are invariant under any reordering of their sizes. -/
theorem partitionable_reorder {m p q : ℕ} (arms : Fin m → ℕ)
    (sizes : Fin p → ℕ) (sizes' : Fin q → ℕ)
    (hcounts : ∀ n, Nat.card {j // sizes j = n} = Nat.card {j // sizes' j = n})
    (hpart : Partitionable arms sizes) : Partitionable arms sizes' := by
  classical
  let fibers (n : ℕ) : {j // sizes j = n} ≃ {j // sizes' j = n} :=
    Fintype.equivOfCardEq (by simpa [Nat.card_eq_fintype_card] using hcounts n)
  let e : Fin p ≃ Fin q := Equiv.ofFiberEquiv fibers
  have emap (j : Fin p) : sizes' (e j) = sizes j := Equiv.ofFiberEquiv_map fibers j
  obtain ⟨color,hcolor⟩ := hpart
  refine ⟨fun v => e (color v), ?_⟩
  intro j
  have heq : {v : Vertex arms | e (color v) = j} = {v | color v = e.symm j} := by
    ext v
    constructor
    · intro h
      apply e.injective
      simpa using h
    · intro h
      change color v = e.symm j at h
      change e (color v) = j
      rw [h, e.apply_symm_apply]
  have hcard : Fintype.card {v : Vertex arms // e (color v) = j} =
      Fintype.card {v : Vertex arms // color v = e.symm j} :=
    Fintype.card_congr (Equiv.setCongr heq)
  have hsize : sizes' j = sizes (e.symm j) := by simpa using emap (e.symm j)
  constructor
  · rw [hcard, (hcolor (e.symm j)).1, hsize]
  · rw [heq]
    exact (hcolor (e.symm j)).2

end Hornak
-- ==== END HornakSegments ====

-- ==== BEGIN HornakTiling ====

/-! Canonical consecutive placement of the two piece sizes in one arm. -/
namespace Hornak

def pieceStart (i small n : ℕ) : ℕ :=
  if n < small then n*i else small*i+(n-small)*(i+1)

def pieceLen (i small n : ℕ) : ℕ := if n < small then i else i+1

theorem pieceLen_pos (i small n : ℕ) (hi : 0 < i) : 0 < pieceLen i small n := by
  unfold pieceLen
  split_ifs <;> omega

theorem piece_end_le (i small large n : ℕ) (hn : n < small+large) :
    pieceStart i small n + pieceLen i small n ≤ small*i + large*(i+1) := by
  unfold pieceStart pieceLen
  by_cases h : n < small
  · simp only [if_pos h]
    have hm : (n+1)*i ≤ small*i := Nat.mul_le_mul_right i (by omega)
    nlinarith
  · simp only [if_neg h]
    have hs : n-small < large := by omega
    have hm : (n-small+1)*(i+1) ≤ large*(i+1) := Nat.mul_le_mul_right (i+1) (by omega)
    nlinarith

theorem pieces_ordered (i small n r : ℕ) (hnr : n < r) :
    pieceStart i small n + pieceLen i small n ≤ pieceStart i small r := by
  unfold pieceStart pieceLen
  by_cases hn : n < small <;> by_cases hr : r < small
  · simp only [if_pos hn, if_pos hr]
    have hm : (n+1)*i ≤ r*i := Nat.mul_le_mul_right i (by omega)
    nlinarith
  · simp only [if_pos hn, if_neg hr]
    have hm : (n+1)*i ≤ small*i := Nat.mul_le_mul_right i (by omega)
    nlinarith
  · omega
  · simp only [if_neg hn, if_neg hr]
    have hm : (n-small+1)*(i+1) ≤ (r-small)*(i+1) := Nat.mul_le_mul_right (i+1) (by omega)
    nlinarith

theorem pieces_cover (i small large q : ℕ) (hi : 0 < i)
    (hq : q < small*i+large*(i+1)) :
    ∃ n, n < small+large ∧ pieceStart i small n ≤ q ∧
      q < pieceStart i small n + pieceLen i small n := by
  by_cases h : q < small*i
  · let n := q/i
    have hn : n < small := (Nat.div_lt_iff_lt_mul hi).2 (by simpa [Nat.mul_comm] using h)
    have hdiv := Nat.div_add_mod q i
    have hmod := Nat.mod_lt q hi
    refine ⟨n, by omega, ?_, ?_⟩
    · simp only [pieceStart, if_pos hn]
      dsimp [n]
      nlinarith [Nat.zero_le (q%i)]
    · simp only [pieceStart, pieceLen, if_pos hn]
      dsimp [n]
      nlinarith
  · let t := q-small*i
    let n := small+t/(i+1)
    have ht : t < large*(i+1) := by dsimp [t]; omega
    have hn : t/(i+1) < large := (Nat.div_lt_iff_lt_mul (by omega : 0 < i+1)).2 ht
    have hdiv := Nat.div_add_mod t (i+1)
    have hmod := Nat.mod_lt t (by omega : 0 < i+1)
    have hsub : t+small*i=q := by dsimp [t]; omega
    have hns : ¬ n < small := by dsimp only [n]; exact Nat.not_lt_of_ge (Nat.le_add_right _ _)
    refine ⟨n, by dsimp [n]; exact Nat.add_lt_add_left hn small, ?_, ?_⟩
    · simp only [pieceStart, if_neg hns]
      dsimp [n]
      simp only [Nat.add_sub_cancel_left]
      nlinarith [Nat.zero_le (t%(i+1))]
    · simp only [pieceStart, pieceLen, if_neg hns]
      dsimp [n]
      simp only [Nat.add_sub_cancel_left]
      nlinarith

/-- Every feasible numerical allocation gives an actual connected partition:
one central piece and the specified small and large segments on each arm. -/
theorem realize_allocations {m : ℕ} (arms small large : Fin m → ℕ) (i : ℕ)
    (hi : 0 < i) (hfit : ∀ j, small j*i+large j*(i+1) ≤ arms j) :
    let cut : Fin m → ℕ := fun j => arms j-(small j*i+large j*(i+1))
    let labels := Σ j, Fin (small j+large j)
    let e := Fintype.equivFin labels
    Partitionable arms (Fin.cases (1+∑ j, cut j)
      (fun k => pieceLen i (small (e.symm k).1) (e.symm k).2.val)) := by
  classical
  dsimp only
  let cut : Fin m → ℕ := fun j => arms j-(small j*i+large j*(i+1))
  let labels := Σ j, Fin (small j+large j)
  let e := Fintype.equivFin labels
  let host := fun k : Fin (Fintype.card labels) => (e.symm k).1
  let lo := fun k : Fin (Fintype.card labels) =>
    cut (host k)+pieceStart i (small (host k)) (e.symm k).2.val
  let high := fun k : Fin (Fintype.card labels) =>
    lo k+pieceLen i (small (host k)) (e.symm k).2.val
  change Partitionable arms (Fin.cases (1+∑ j, cut j) (fun k => pieceLen i (small (host k)) (e.symm k).2.val))
  have hcut (j : Fin m) : cut j ≤ arms j := Nat.sub_le _ _
  have htotal (j : Fin m) : cut j+(small j*i+large j*(i+1)) = arms j := by
    dsimp [cut]
    exact Nat.sub_add_cancel (hfit j)
  have hinter (k : Fin (Fintype.card labels)) :
      cut (host k) ≤ lo k ∧ lo k < high k ∧ high k ≤ arms (host k) := by
    have hn := (e.symm k).2.isLt
    have hend := piece_end_le i (small (host k)) (large (host k)) (e.symm k).2.val hn
    have hpositive := pieceLen_pos i (small (host k)) (e.symm k).2.val hi
    dsimp [lo,high]
    have htotal' := htotal (host k)
    omega
  have hcover (j : Fin m) (n : ℕ) (hn : cut j ≤ n) (hbound : n < arms j) :
      ∃ k, host k = j ∧ lo k ≤ n ∧ n < high k := by
    have hused : n-cut j < small j*i+large j*(i+1) := by have := htotal j; omega
    obtain ⟨r,hr,hrlo,hrhi⟩ := pieces_cover i (small j) (large j) (n-cut j) hi hused
    let label : labels := ⟨j,⟨r,hr⟩⟩
    refine ⟨e label, ?_, ?_, ?_⟩
    · simp [host, label]
    · change cut ((e.symm (e label)).1) + pieceStart i (small (e.symm (e label)).1) (e.symm (e label)).2.val ≤ n
      rw [e.symm_apply_apply]
      change cut j + pieceStart i (small j) r ≤ n
      omega
    · change n < cut ((e.symm (e label)).1) + pieceStart i (small (e.symm (e label)).1) (e.symm (e label)).2.val + pieceLen i (small (e.symm (e label)).1) (e.symm (e label)).2.val
      rw [e.symm_apply_apply]
      change n < cut j + pieceStart i (small j) r + pieceLen i (small j) r
      omega
  have hdisj (k l : Fin (Fintype.card labels)) (hne : k ≠ l) (hsame : host k = host l) :
      high k ≤ lo l ∨ high l ≤ lo k := by
    have hidx : (e.symm k).2.val ≠ (e.symm l).2.val := by
      intro he
      apply hne
      apply e.symm.injective
      change (e.symm k).1 = (e.symm l).1 at hsame
      apply Sigma.ext hsame
      apply (Fin.heq_ext_iff (congrArg (fun j => small j+large j) hsame)).2
      exact he
    rcases lt_or_gt_of_ne hidx with h | h
    · left
      have hh := pieces_ordered i (small (host k)) (e.symm k).2.val (e.symm l).2.val h
      dsimp [high,lo]
      rw [← hsame]
      omega
    · right
      have hh := pieces_ordered i (small (host l)) (e.symm l).2.val (e.symm k).2.val h
      dsimp [high,lo]
      rw [hsame]
      omega
  have h := partition_of_interval_tiling arms cut host lo high hcut hinter hcover hdisj
  simpa only [high, lo, Nat.add_sub_cancel_left] using h

theorem center_size_of_allocation {m : ℕ} (arms small large : Fin m → ℕ)
    (i a b center : ℕ) (hfit : ∀ j, small j*i+large j*(i+1) ≤ arms j)
    (ha : (∑ j, small j) = a) (hb : (∑ j, large j) = b)
    (htotal : center+a*i+b*(i+1) = 1+∑ j, arms j) :
    1+(∑ j, (arms j-(small j*i+large j*(i+1)))) = center := by
  have hsum : (∑ j, (arms j-(small j*i+large j*(i+1)))) +
      (∑ j, (small j*i+large j*(i+1))) = ∑ j, arms j := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    exact Nat.sub_add_cancel (hfit j)
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ha, hb] at hsum
  omega

theorem realize_allocations_with_center {m : ℕ} (arms small large : Fin m → ℕ)
    (i a b center : ℕ) (hi : 0 < i)
    (hfit : ∀ j, small j*i+large j*(i+1) ≤ arms j)
    (ha : (∑ j, small j) = a) (hb : (∑ j, large j) = b)
    (htotal : center+a*i+b*(i+1) = 1+∑ j, arms j) :
    let labels := Σ j, Fin (small j+large j)
    let e := Fintype.equivFin labels
    Partitionable arms (Fin.cases center
      (fun k => pieceLen i (small (e.symm k).1) (e.symm k).2.val)) := by
  have hcenter := center_size_of_allocation arms small large i a b center hfit ha hb htotal
  have h := realize_allocations arms small large i hi hfit
  dsimp only at h ⊢
  rw [← hcenter]
  exact h

theorem small_piece_count {m : ℕ} (small large : Fin m → ℕ) (i : ℕ) :
    let labels := Σ j, Fin (small j+large j)
    let e := Fintype.equivFin labels
    Nat.card {k : Fin (Fintype.card labels) //
      pieceLen i (small (e.symm k).1) (e.symm k).2.val = i} = ∑ j, small j := by
  classical
  dsimp only
  let labels := Σ j, Fin (small j+large j)
  let e := Fintype.equivFin labels
  let e0 : {k : Fin (Fintype.card labels) //
      pieceLen i (small (e.symm k).1) (e.symm k).2.val = i} ≃
      {z : labels // z.2.val < small z.1} :=
    Equiv.subtypeEquiv e.symm (by
      intro k
      simp only [pieceLen]
      split_ifs <;> omega)
  let e1 : {z : labels // z.2.val < small z.1} ≃ Σ j, Fin (small j) := {
    toFun := fun z => ⟨z.val.1,⟨z.val.2.val,z.property⟩⟩
    invFun := fun z => ⟨⟨z.1,⟨z.2.val, by have := z.2.isLt; omega⟩⟩, z.2.isLt⟩
    left_inv := by intro ⟨⟨j,n⟩,h⟩; rfl
    right_inv := by intro ⟨j,n⟩; rfl
  }
  calc
    Nat.card {k : Fin (Fintype.card labels) //
      pieceLen i (small (e.symm k).1) (e.symm k).2.val = i} = Nat.card (Σ j, Fin (small j)) :=
        Nat.card_congr (e0.trans e1)
    _ = ∑ j, small j := by simp [Nat.card_eq_fintype_card, Fintype.card_sigma]

theorem large_piece_count {m : ℕ} (small large : Fin m → ℕ) (i : ℕ) :
    let labels := Σ j, Fin (small j+large j)
    let e := Fintype.equivFin labels
    Nat.card {k : Fin (Fintype.card labels) //
      pieceLen i (small (e.symm k).1) (e.symm k).2.val = i+1} = ∑ j, large j := by
  classical
  dsimp only
  let labels := Σ j, Fin (small j+large j)
  let e := Fintype.equivFin labels
  let e0 : {k : Fin (Fintype.card labels) //
      pieceLen i (small (e.symm k).1) (e.symm k).2.val = i+1} ≃
      {z : labels // small z.1 ≤ z.2.val} :=
    Equiv.subtypeEquiv e.symm (by
      intro k
      simp only [pieceLen]
      split_ifs <;> omega)
  let e1 : {z : labels // small z.1 ≤ z.2.val} ≃ Σ j, Fin (large j) := {
    toFun := fun z => ⟨z.val.1,⟨z.val.2.val-small z.val.1, by have := z.val.2.isLt; have := z.property; omega⟩⟩
    invFun := fun z => ⟨⟨z.1,⟨small z.1+z.2.val, by have := z.2.isLt; omega⟩⟩, by simp⟩
    left_inv := by
      intro ⟨⟨j,n⟩,h⟩
      apply Subtype.ext
      change (⟨j,⟨small j+(n.val-small j), _⟩⟩ : labels) = ⟨j,n⟩
      congr 1
      apply Fin.ext
      change small j ≤ n.val at h
      change small j+(n.val-small j) = n.val
      omega
    right_inv := by
      intro ⟨j,n⟩
      change (⟨j,⟨small j+n.val-small j, _⟩⟩ : Σ j, Fin (large j)) = ⟨j,n⟩
      congr 1
      apply Fin.ext
      simp
  }
  calc
    Nat.card {k : Fin (Fintype.card labels) //
      pieceLen i (small (e.symm k).1) (e.symm k).2.val = i+1} = Nat.card (Σ j, Fin (large j)) :=
        Nat.card_congr (e0.trans e1)
    _ = ∑ j, large j := by simp [Nat.card_eq_fintype_card, Fintype.card_sigma]

/-- Numeric two-size arm allocations realize a connected graph partition
with the exact prescribed center, small-piece count and large-piece count. -/
theorem packing_realizes_partition {m : ℕ} (arms : Fin m → ℕ)
    (i a b center : ℕ) (hi : 0 < i)
    (htotal : center+a*i+b*(i+1) = 1+∑ j, arms j)
    (hfeasible : ∃ small large : Fin m → ℕ,
      (∑ j, small j) = a ∧ (∑ j, large j) = b ∧
      ∀ j, small j*i+large j*(i+1) ≤ arms j) :
    ∃ (p : ℕ) (sizes : Fin (p+1) → ℕ),
      sizes 0 = center ∧
      Nat.card {k : Fin p // sizes k.succ = i} = a ∧
      Nat.card {k : Fin p // sizes k.succ = i+1} = b ∧
      (∀ k : Fin p, sizes k.succ = i ∨ sizes k.succ = i+1) ∧
      Partitionable arms sizes := by
  classical
  obtain ⟨small,large,ha,hb,hfit⟩ := hfeasible
  let labels := Σ j, Fin (small j+large j)
  let e := Fintype.equivFin labels
  let sizes : Fin (Fintype.card labels+1) → ℕ := Fin.cases center
    (fun k => pieceLen i (small (e.symm k).1) (e.symm k).2.val)
  refine ⟨Fintype.card labels,sizes,rfl,?_,?_,?_,?_⟩
  · have h := small_piece_count small large i
    dsimp only at h
    simpa [sizes, labels, e, ha] using h
  · have h := large_piece_count small large i
    dsimp only at h
    simpa [sizes, labels, e, hb] using h
  · intro k
    change pieceLen i (small (e.symm k).1) (e.symm k).2.val = i ∨
      pieceLen i (small (e.symm k).1) (e.symm k).2.val = i+1
    unfold pieceLen
    split_ifs <;> simp
  · exact realize_allocations_with_center arms small large i a b center hi hfit ha hb htotal

theorem size_fiber_card_succ {p : ℕ} (sizes : Fin (p+1) → ℕ) (n : ℕ) :
    Nat.card {j // sizes j = n} = (if sizes 0 = n then 1 else 0) +
      Nat.card {k : Fin p // sizes k.succ = n} := by
  classical
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter,
    Fin.sum_univ_succ]

theorem two_value_fiber_counts {p q : ℕ} (f : Fin p → ℕ) (g : Fin q → ℕ) (i : ℕ)
    (hf : ∀ k, f k = i ∨ f k = i+1) (hg : ∀ k, g k = i ∨ g k = i+1)
    (hsmall : Nat.card {k // f k = i} = Nat.card {k // g k = i})
    (hlarge : Nat.card {k // f k = i+1} = Nat.card {k // g k = i+1}) :
    ∀ n, Nat.card {k // f k = n} = Nat.card {k // g k = n} := by
  intro n
  by_cases hs : n = i
  · subst n
    exact hsmall
  by_cases hl : n = i+1
  · subst n
    exact hlarge
  have hfzero : IsEmpty {k // f k = n} := ⟨fun k => by
    rcases hf k.val with h | h <;> rw [k.property] at h <;> omega⟩
  have hgzero : IsEmpty {k // g k = n} := ⟨fun k => by
    rcases hg k.val with h | h <;> rw [k.property] at h <;> omega⟩
  rw [Nat.card_eq_zero.mpr (Or.inl hfzero), Nat.card_eq_zero.mpr (Or.inl hgzero)]

theorem centered_sizes_reorder {m p q : ℕ} (arms : Fin m → ℕ)
    (sizes : Fin (p+1) → ℕ) (sizes' : Fin (q+1) → ℕ) (i : ℕ)
    (hcenter : sizes 0 = sizes' 0)
    (hf : ∀ k : Fin p, sizes k.succ = i ∨ sizes k.succ = i+1)
    (hg : ∀ k : Fin q, sizes' k.succ = i ∨ sizes' k.succ = i+1)
    (hsmall : Nat.card {k : Fin p // sizes k.succ = i} = Nat.card {k : Fin q // sizes' k.succ = i})
    (hlarge : Nat.card {k : Fin p // sizes k.succ = i+1} = Nat.card {k : Fin q // sizes' k.succ = i+1})
    (hpart : Partitionable arms sizes) : Partitionable arms sizes' := by
  apply partitionable_reorder arms sizes sizes' _ hpart
  intro n
  rw [size_fiber_card_succ, size_fiber_card_succ, hcenter]
  congr 1
  exact two_value_fiber_counts (fun k => sizes k.succ) (fun k => sizes' k.succ)
    i hf hg hsmall hlarge n

/-- A feasible allocation realizes any ordering of the requested two-size
parts, after choosing the zeroth label for the central part. -/
theorem partition_from_packing {m q : ℕ} (arms : Fin m → ℕ)
    (sizes : Fin (q+1) → ℕ) (i a b center : ℕ) (hi : 0 < i)
    (hcenter : sizes 0 = center)
    (hsmall : Nat.card {k : Fin q // sizes k.succ = i} = a)
    (hlarge : Nat.card {k : Fin q // sizes k.succ = i+1} = b)
    (hvalues : ∀ k : Fin q, sizes k.succ = i ∨ sizes k.succ = i+1)
    (htotal : center+a*i+b*(i+1) = 1+∑ j, arms j)
    (hfeasible : ∃ small large : Fin m → ℕ,
      (∑ j, small j) = a ∧ (∑ j, large j) = b ∧
      ∀ j, small j*i+large j*(i+1) ≤ arms j) :
    Partitionable arms sizes := by
  obtain ⟨p,values,hc,hs,hl,hv,hpart⟩ :=
    packing_realizes_partition arms i a b center hi htotal hfeasible
  exact centered_sizes_reorder arms values sizes i (hc.trans hcenter.symm) hv hvalues
    (hs.trans hsmall.symm) (hl.trans hlarge.symm) hpart

end Hornak
-- ==== END HornakTiling ====

-- ==== BEGIN HornakEndpoint ====

/-! Arithmetic transfer between arbitrary two-consecutive-size partitions. -/
namespace Hornak

theorem equal_size_counts (i a b a' b' : ℕ) (hi : 0 < i)
    (horder : b ≤ b') (htotal : a*i+b*(i+1) = a'*i+b'*(i+1)) :
    ∃ t, b' = b+t*i ∧ a = a'+t*(i+1) := by
  have ha : a' ≤ a := by nlinarith
  have hdiff : (a-a')*i = (b'-b)*(i+1) := by
    have ha' := Nat.sub_add_cancel ha
    have hb' := Nat.sub_add_cancel horder
    nlinarith
  have hcop : i.Coprime (i+1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right i)
  have hdvd : i ∣ (b'-b)*(i+1) := by
    rw [← hdiff]
    exact Nat.dvd_mul_left i (a-a')
  have hd : i ∣ b'-b := hcop.dvd_of_dvd_mul_right hdvd
  obtain ⟨t,ht⟩ := hd
  refine ⟨t, ?_, ?_⟩
  · have hb' := Nat.sub_add_cancel horder
    nlinarith
  · have ha' := Nat.sub_add_cancel ha
    nlinarith

/-- For the same total occupied size, feasibility at a larger admissible
larger-piece count implies feasibility at every smaller one with a budget. -/
theorem transfer_equal_total {m : ℕ} (capacity : Fin m → ℕ)
    (i a b a' b' K : ℕ) (hi : 0 < i) (horder : b ≤ b')
    (htotal : a*i+b*(i+1) = a'*i+b'*(i+1))
    (hbudget : a+b+K = ∑ j, capacity j/i)
    (hfeasible : ∃ small large : Fin m → ℕ,
      (∑ j, small j) = a' ∧ (∑ j, large j) = b' ∧
      ∀ j, small j*i+large j*(i+1) ≤ capacity j) :
    ∃ small large : Fin m → ℕ,
      (∑ j, small j) = a ∧ (∑ j, large j) = b ∧
      ∀ j, small j*i+large j*(i+1) ≤ capacity j := by
  obtain ⟨t,hb,ha⟩ := equal_size_counts i a b a' b' hi horder htotal
  subst b'
  subst a
  exact transfer_many_fewer_large capacity i a' b K t hi hbudget hfeasible

theorem arm_quotient_sum_identity {m : ℕ} (capacity : Fin m → ℕ) (i : ℕ) :
    (∑ j, capacity j/i)*i + (∑ j, capacity j%i) = ∑ j, capacity j := by
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simpa [Nat.mul_comm] using Nat.div_add_mod (capacity j) i

theorem regular_budget_nonnegative {m : ℕ} (capacity : Fin m → ℕ) (i a b : ℕ)
    (_hi : 0 < i) (hres : (∑ j, capacity j%i) < 2*i)
    (htotal : (i+1)+a*i+b*(i+1) = 1+∑ j, capacity j) :
    a+b ≤ ∑ j, capacity j/i := by
  have hq := arm_quotient_sum_identity capacity i
  by_contra h
  nlinarith

/-- The regular two-size case follows from the residue bound and the
explicit carry witness at the largest larger-piece endpoint. -/
theorem regular_two_size_packing {m : ℕ} (capacity : Fin m → ℕ)
    (i a b ae be γ : ℕ) (hi : 0 < i)
    (hres : (∑ j, capacity j%i) < 2*i)
    (htotal : (i+1)+a*i+b*(i+1) = 1+∑ j, capacity j)
    (hendpoint_total : a*i+b*(i+1) = ae*i+be*(i+1))
    (horder : b ≤ be)
    (hae : ae ≤ ∑ j, capacity j/i) (hγ : γ ≤ 1)
    (hendpoint : ae+be = (∑ j, capacity j/(i+1))+γ)
    (hcarry : γ = 1 → ∃ p : Fin m,
      (i+1)-capacity p%(i+1) ≤ ae ∧
      (i+1)-capacity p%(i+1) ≤ capacity p/i) :
    ∃ small large : Fin m → ℕ,
      (∑ j, small j) = a ∧ (∑ j, large j) = b ∧
      ∀ j, small j*i+large j*(i+1) ≤ capacity j := by
  have hq := regular_budget_nonnegative capacity i a b hi hres htotal
  have hbudget : a+b+((∑ j, capacity j/i)-(a+b)) = ∑ j, capacity j/i := by omega
  have hfeasible := regular_endpoint_packing capacity i ae be γ hi hae hγ hendpoint hcarry
  exact transfer_equal_total capacity i a b ae be _ hi horder hendpoint_total hbudget hfeasible

theorem regular_two_size_partition {m q : ℕ} (arms : Fin m → ℕ)
    (sizes : Fin (q+1) → ℕ) (i a b ae be γ : ℕ) (hi : 0 < i)
    (hcenter : sizes 0 = i+1)
    (hsmall : Nat.card {k : Fin q // sizes k.succ = i} = a)
    (hlarge : Nat.card {k : Fin q // sizes k.succ = i+1} = b)
    (hvalues : ∀ k : Fin q, sizes k.succ = i ∨ sizes k.succ = i+1)
    (hres : (∑ j, arms j%i) < 2*i)
    (htotal : (i+1)+a*i+b*(i+1) = 1+∑ j, arms j)
    (hendpoint_total : a*i+b*(i+1) = ae*i+be*(i+1)) (horder : b ≤ be)
    (hae : ae ≤ ∑ j, arms j/i) (hγ : γ ≤ 1)
    (hendpoint : ae+be = (∑ j, arms j/(i+1))+γ)
    (hcarry : γ = 1 → ∃ p : Fin m,
      (i+1)-arms p%(i+1) ≤ ae ∧ (i+1)-arms p%(i+1) ≤ arms p/i) :
    Partitionable arms sizes := by
  apply partition_from_packing arms sizes i a b (i+1) hi hcenter hsmall hlarge hvalues htotal
  exact regular_two_size_packing arms i a b ae be γ hi hres htotal hendpoint_total
    horder hae hγ hendpoint hcarry

/-- The endpoint with at most `i` small pieces has the quotient and
remainder described in the proof, for any total arm quotient and residue. -/
theorem endpoint_arithmetic (i ae be H V : ℕ) (ha : ae ≤ i)
    (htotal : (i+1)+ae*i+be*(i+1) = 1+H*(i+1)+V) :
    ae+(V%(i+1))+1 = i+1 ∧ ae+be = H+V/(i+1) := by
  have hpos : 0 < i+1 := by omega
  have hmod : V%(i+1) < i+1 := Nat.mod_lt _ hpos
  have hdiv := Nat.div_add_mod V (i+1)
  have hmult : (i+1) ∣ H*(i+1)+(1+V+ae) := by
    refine ⟨ae+be+1, ?_⟩
    nlinarith
  have hV : (i+1) ∣ 1+V+ae := (Nat.dvd_add_iff_right (Nat.dvd_mul_left (i+1) H)).2 hmult
  have hV' : (i+1) ∣ ((V/(i+1))*(i+1))+(1+V%(i+1)+ae) := by
    convert hV using 1
    nlinarith
  have hsmall : (i+1) ∣ 1+V%(i+1)+ae :=
    (Nat.dvd_add_iff_right (Nat.dvd_mul_left (i+1) (V/(i+1)))).2 hV'
  obtain ⟨t,ht⟩ := hsmall
  have htpos : 0 < t := by
    by_contra hn
    have : t = 0 := by omega
    subst t
    simp at ht
  have htone : t = 1 := by
    by_contra htne
    have ht2 : 2 ≤ t := by omega
    nlinarith
  subst t
  constructor <;> nlinarith

/-- The paper's residue bound and its fifth-test witness imply the entire
regular two-size connected-partition case, without a separate endpoint
hypothesis. The larger central part is the zeroth label. -/
theorem regular_case_from_tests {m q : ℕ} (arms : Fin m → ℕ)
    (sizes : Fin (q+1) → ℕ) (i a b : ℕ) (hi : 0 < i)
    (hcenter : sizes 0 = i+1)
    (hsmall : Nat.card {k : Fin q // sizes k.succ = i} = a)
    (hlarge : Nat.card {k : Fin q // sizes k.succ = i+1} = b)
    (hvalues : ∀ k : Fin q, sizes k.succ = i ∨ sizes k.succ = i+1)
    (htotal : (i+1)+a*i+b*(i+1) = 1+∑ j, arms j)
    (htest_i : (∑ j, arms j%i)/i ≤ 1)
    (htest_j : (∑ j, arms j%(i+1))/(i+1) ≤ 1)
    (htest5 : (∑ j, arms j%(i+1))/(i+1) = 1 →
      ∃ p : Fin m, (∑ j, arms j%(i+1))%(i+1) < arms p%(i+1) ∧
        i+1 ≤ arms p/i+arms p%(i+1)) :
    Partitionable arms sizes := by
  let ae := a%(i+1)
  let be := b+(a/(i+1))*i
  let U := ∑ j, arms j%i
  let V := ∑ j, arms j%(i+1)
  let H := ∑ j, arms j/(i+1)
  have hres : U < 2*i := by
    have hdiv : U/i < 2 := by dsimp [U]; omega
    have h := (Nat.div_lt_iff_lt_mul hi).1 hdiv
    nlinarith
  have haelt : ae ≤ i := by
    have h := Nat.mod_lt a (by omega : 0 < i+1)
    dsimp [ae]
    omega
  have heq : a*i+b*(i+1) = ae*i+be*(i+1) := by
    have h := Nat.div_add_mod a (i+1)
    dsimp [ae,be]
    nlinarith
  have heptotal : (i+1)+ae*i+be*(i+1) = 1+∑ j, arms j := by omega
  have horder : b ≤ be := by dsimp [be]; omega
  have hae : ae ≤ ∑ j, arms j/i := by
    have h := regular_budget_nonnegative arms i ae be hi hres heptotal
    omega
  have hq := arm_quotient_sum_identity arms (i+1)
  have hformula : ae+(V%(i+1))+1 = i+1 ∧ ae+be = H+V/(i+1) := by
    apply endpoint_arithmetic i ae be H V haelt
    dsimp [H,V]
    nlinarith
  apply regular_two_size_partition arms sizes i a b ae be (V/(i+1)) hi
    hcenter hsmall hlarge hvalues hres htotal heq horder hae htest_j hformula.2
  intro hγ
  obtain ⟨p,hv,hqv⟩ := htest5 hγ
  have hf := hformula.1
  change ae + ((∑ j, arms j%(i+1))%(i+1))+1 = i+1 at hf
  have hp : arms p%(i+1) < i+1 := Nat.mod_lt _ (by omega)
  refine ⟨p, ?_, ?_⟩ <;> omega

end Hornak
-- ==== END HornakEndpoint ====

-- ==== BEGIN HornakExtraTiling ====

/-! Realizing an additional exceptional piece on a chosen arm. -/
namespace Hornak

/-- Two-size pieces plus one exceptional piece can be realized as connected
segments whenever their numerical arm allocation fits. -/
theorem realize_extra_allocation {m : ℕ} (arms small large : Fin m → ℕ)
    (i extra : ℕ) (p : Fin m) (hi : 0 < i) (hextra : 0 < extra)
    (hfit : ∀ j, small j*i+large j*(i+1)+(if j=p then extra else 0) ≤ arms j) :
    let cut : Fin m → ℕ := fun j => arms j-(small j*i+large j*(i+1)+(if j=p then extra else 0))
    let labels := Σ j, Fin (small j+large j)
    let e := Fintype.equivFin labels
    Partitionable arms (Fin.cases (1+∑ j, cut j) (Fin.cases extra
      (fun k => pieceLen i (small (e.symm k).1) (e.symm k).2.val))) := by
  classical
  dsimp only
  let off : Fin m → ℕ := fun j => if j=p then extra else 0
  let cut : Fin m → ℕ := fun j => arms j-(small j*i+large j*(i+1)+off j)
  let labels := Σ j, Fin (small j+large j)
  let e := Fintype.equivFin labels
  let regHost := fun k : Fin (Fintype.card labels) => (e.symm k).1
  let host : Fin (Fintype.card labels+1) → Fin m := Fin.cases p regHost
  let regLo := fun k : Fin (Fintype.card labels) =>
    cut (regHost k)+off (regHost k)+pieceStart i (small (regHost k)) (e.symm k).2.val
  let lo : Fin (Fintype.card labels+1) → ℕ := Fin.cases (cut p) regLo
  let high : Fin (Fintype.card labels+1) → ℕ := Fin.cases (cut p+extra)
    (fun k => regLo k+pieceLen i (small (regHost k)) (e.symm k).2.val)
  change Partitionable arms (Fin.cases (1+∑ j, cut j) (Fin.cases extra
    (fun k => pieceLen i (small (regHost k)) (e.symm k).2.val)))
  have hcut (j : Fin m) : cut j ≤ arms j := Nat.sub_le _ _
  have htotal (j : Fin m) : cut j+(small j*i+large j*(i+1)+off j) = arms j := by
    dsimp [cut,off]
    exact Nat.sub_add_cancel (hfit j)
  have hinter (k : Fin (Fintype.card labels+1)) :
      cut (host k) ≤ lo k ∧ lo k < high k ∧ high k ≤ arms (host k) := by
    cases k using Fin.cases with
    | zero =>
      change cut p ≤ cut p ∧ cut p < cut p+extra ∧ cut p+extra ≤ arms p
      have h := htotal p
      simp only [off, ite_true] at h
      omega
    | succ k =>
      change cut (regHost k) ≤ regLo k ∧ regLo k < regLo k+pieceLen i (small (regHost k)) (e.symm k).2.val ∧
        regLo k+pieceLen i (small (regHost k)) (e.symm k).2.val ≤ arms (regHost k)
      have hn := (e.symm k).2.isLt
      have hend := piece_end_le i (small (regHost k)) (large (regHost k)) (e.symm k).2.val hn
      have hpositive := pieceLen_pos i (small (regHost k)) (e.symm k).2.val hi
      have h := htotal (regHost k)
      dsimp [regLo]
      omega
  have hcover (j : Fin m) (n : ℕ) (hn : cut j ≤ n) (hbound : n < arms j) :
      ∃ k, host k = j ∧ lo k ≤ n ∧ n < high k := by
    by_cases hfirst : n < cut j+off j
    · have hj : j = p := by
        by_contra h
        have ho : off j = 0 := by simp [off,h]
        omega
      subst j
      refine ⟨0,rfl,hn,?_⟩
      change n < cut p+extra
      simpa [off] using hfirst
    · have hbase : cut j+off j ≤ n := by omega
      have hused : n-(cut j+off j) < small j*i+large j*(i+1) := by
        have h := htotal j
        omega
      obtain ⟨r,hr,hrlo,hrhi⟩ := pieces_cover i (small j) (large j)
        (n-(cut j+off j)) hi hused
      let label : labels := ⟨j,⟨r,hr⟩⟩
      refine ⟨(e label).succ, ?_, ?_, ?_⟩
      · change regHost (e label) = j
        simp [regHost,label]
      · change regLo (e label) ≤ n
        change cut ((e.symm (e label)).1)+off ((e.symm (e label)).1)+
          pieceStart i (small (e.symm (e label)).1) (e.symm (e label)).2.val ≤ n
        rw [e.symm_apply_apply]
        change cut j+off j+pieceStart i (small j) r ≤ n
        omega
      · change n < regLo (e label)+pieceLen i (small (regHost (e label))) (e.symm (e label)).2.val
        change n < cut ((e.symm (e label)).1)+off ((e.symm (e label)).1)+
          pieceStart i (small (e.symm (e label)).1) (e.symm (e label)).2.val+
          pieceLen i (small (e.symm (e label)).1) (e.symm (e label)).2.val
        rw [e.symm_apply_apply]
        change n < cut j+off j+pieceStart i (small j) r+pieceLen i (small j) r
        omega
  have hdisj (k l : Fin (Fintype.card labels+1)) (hne : k ≠ l) (hsame : host k = host l) :
      high k ≤ lo l ∨ high l ≤ lo k := by
    cases k using Fin.cases with
    | zero =>
      cases l using Fin.cases with
      | zero => exact (hne rfl).elim
      | succ l =>
        left
        change p = regHost l at hsame
        change cut p+extra ≤ regLo l
        dsimp [regLo]
        rw [← hsame]
        simp [off]
    | succ k =>
      cases l using Fin.cases with
      | zero =>
        right
        change regHost k = p at hsame
        change cut p+extra ≤ regLo k
        dsimp [regLo]
        rw [hsame]
        simp [off]
      | succ l =>
        change regHost k = regHost l at hsame
        have hidx : (e.symm k).2.val ≠ (e.symm l).2.val := by
          intro he
          apply hne
          congr 1
          apply e.symm.injective
          change (e.symm k).1 = (e.symm l).1 at hsame
          apply Sigma.ext hsame
          apply (Fin.heq_ext_iff (congrArg (fun j => small j+large j) hsame)).2
          exact he
        rcases lt_or_gt_of_ne hidx with h | h
        · left
          have hh := pieces_ordered i (small (regHost k)) (e.symm k).2.val (e.symm l).2.val h
          change regLo k+pieceLen i (small (regHost k)) (e.symm k).2.val ≤ regLo l
          dsimp [regLo]
          rw [← hsame]
          omega
        · right
          have hh := pieces_ordered i (small (regHost l)) (e.symm l).2.val (e.symm k).2.val h
          change regLo l+pieceLen i (small (regHost l)) (e.symm l).2.val ≤ regLo k
          dsimp [regLo]
          rw [hsame]
          omega
  have h := partition_of_interval_tiling arms cut host lo high hcut hinter hcover hdisj
  have hsizes : (fun k => high k-lo k) = Fin.cases extra
      (fun k => pieceLen i (small (regHost k)) (e.symm k).2.val) := by
    funext k
    cases k using Fin.cases with
    | zero => simp [high,lo]
    | succ k => simp [high,lo]
  rw [hsizes] at h
  exact h

theorem extra_center_size {m : ℕ} (arms small large : Fin m → ℕ)
    (i extra a b center : ℕ) (p : Fin m)
    (hfit : ∀ j, small j*i+large j*(i+1)+(if j=p then extra else 0) ≤ arms j)
    (ha : (∑ j, small j) = a) (hb : (∑ j, large j) = b)
    (htotal : center+extra+a*i+b*(i+1) = 1+∑ j, arms j) :
    1+(∑ j, (arms j-(small j*i+large j*(i+1)+(if j=p then extra else 0)))) = center := by
  have hsum : (∑ j, (arms j-(small j*i+large j*(i+1)+(if j=p then extra else 0)))) +
      (∑ j, (small j*i+large j*(i+1)+(if j=p then extra else 0))) = ∑ j, arms j := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    exact Nat.sub_add_cancel (hfit j)
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ha, hb] at hsum
  have he : (∑ j : Fin m, if j=p then extra else 0) = extra := by simp
  rw [he] at hsum
  omega

theorem realize_extra_with_center {m : ℕ} (arms small large : Fin m → ℕ)
    (i extra a b center : ℕ) (p : Fin m) (hi : 0 < i) (hextra : 0 < extra)
    (hfit : ∀ j, small j*i+large j*(i+1)+(if j=p then extra else 0) ≤ arms j)
    (ha : (∑ j, small j) = a) (hb : (∑ j, large j) = b)
    (htotal : center+extra+a*i+b*(i+1) = 1+∑ j, arms j) :
    let labels := Σ j, Fin (small j+large j)
    let e := Fintype.equivFin labels
    Partitionable arms (Fin.cases center (Fin.cases extra
      (fun k => pieceLen i (small (e.symm k).1) (e.symm k).2.val))) := by
  have hcenter := extra_center_size arms small large i extra a b center p hfit ha hb htotal
  have h := realize_extra_allocation arms small large i extra p hi hextra hfit
  dsimp only at h ⊢
  rw [← hcenter]
  exact h

theorem extra_packing_realizes_partition {m : ℕ} (arms : Fin m → ℕ)
    (i extra a b center : ℕ) (p : Fin m) (hi : 0 < i) (hextra : 0 < extra)
    (htotal : center+extra+a*i+b*(i+1) = 1+∑ j, arms j)
    (hfeasible : ∃ small large : Fin m → ℕ,
      (∑ j, small j) = a ∧ (∑ j, large j) = b ∧
      ∀ j, small j*i+large j*(i+1)+(if j=p then extra else 0) ≤ arms j) :
    ∃ (q : ℕ) (sizes : Fin (q+2) → ℕ),
      sizes 0 = center ∧ sizes 1 = extra ∧
      Nat.card {k : Fin q // sizes k.succ.succ = i} = a ∧
      Nat.card {k : Fin q // sizes k.succ.succ = i+1} = b ∧
      (∀ k : Fin q, sizes k.succ.succ = i ∨ sizes k.succ.succ = i+1) ∧
      Partitionable arms sizes := by
  classical
  obtain ⟨small,large,ha,hb,hfit⟩ := hfeasible
  let labels := Σ j, Fin (small j+large j)
  let e := Fintype.equivFin labels
  let sizes : Fin (Fintype.card labels+2) → ℕ := Fin.cases center (Fin.cases extra
    (fun k => pieceLen i (small (e.symm k).1) (e.symm k).2.val))
  refine ⟨Fintype.card labels,sizes,rfl,rfl,?_,?_,?_,?_⟩
  · have h := small_piece_count small large i
    dsimp only at h
    simpa [sizes,labels,e,ha] using h
  · have h := large_piece_count small large i
    dsimp only at h
    simpa [sizes,labels,e,hb] using h
  · intro k
    change pieceLen i (small (e.symm k).1) (e.symm k).2.val = i ∨
      pieceLen i (small (e.symm k).1) (e.symm k).2.val = i+1
    unfold pieceLen
    split_ifs <;> simp
  · exact realize_extra_with_center arms small large i extra a b center p hi hextra hfit ha hb htotal

theorem two_centers_reorder {m p q : ℕ} (arms : Fin m → ℕ)
    (sizes : Fin (p+2) → ℕ) (sizes' : Fin (q+2) → ℕ) (i : ℕ)
    (hcenter : sizes 0 = sizes' 0) (hextra : sizes 1 = sizes' 1)
    (hf : ∀ k : Fin p, sizes k.succ.succ = i ∨ sizes k.succ.succ = i+1)
    (hg : ∀ k : Fin q, sizes' k.succ.succ = i ∨ sizes' k.succ.succ = i+1)
    (hsmall : Nat.card {k : Fin p // sizes k.succ.succ = i} = Nat.card {k : Fin q // sizes' k.succ.succ = i})
    (hlarge : Nat.card {k : Fin p // sizes k.succ.succ = i+1} = Nat.card {k : Fin q // sizes' k.succ.succ = i+1})
    (hpart : Partitionable arms sizes) : Partitionable arms sizes' := by
  apply partitionable_reorder arms sizes sizes' _ hpart
  intro n
  rw [size_fiber_card_succ sizes n, size_fiber_card_succ sizes' n, hcenter]
  congr 1
  rw [size_fiber_card_succ (fun k => sizes k.succ) n,
    size_fiber_card_succ (fun k => sizes' k.succ) n]
  simp only [Fin.succ_zero_eq_one, hextra]
  congr 1
  exact two_value_fiber_counts (fun k => sizes k.succ.succ) (fun k => sizes' k.succ.succ)
    i hf hg hsmall hlarge n

theorem extra_partition_from_packing {m q : ℕ} (arms : Fin m → ℕ)
    (sizes : Fin (q+2) → ℕ) (i extra a b center : ℕ) (p : Fin m)
    (hi : 0 < i) (hextra : 0 < extra)
    (hcenter : sizes 0 = center) (hextrasize : sizes 1 = extra)
    (hsmall : Nat.card {k : Fin q // sizes k.succ.succ = i} = a)
    (hlarge : Nat.card {k : Fin q // sizes k.succ.succ = i+1} = b)
    (hvalues : ∀ k : Fin q, sizes k.succ.succ = i ∨ sizes k.succ.succ = i+1)
    (htotal : center+extra+a*i+b*(i+1) = 1+∑ j, arms j)
    (hfeasible : ∃ small large : Fin m → ℕ,
      (∑ j, small j) = a ∧ (∑ j, large j) = b ∧
      ∀ j, small j*i+large j*(i+1)+(if j=p then extra else 0) ≤ arms j) :
    Partitionable arms sizes := by
  obtain ⟨r,values,hc,he,hs,hl,hv,hpart⟩ :=
    extra_packing_realizes_partition arms i extra a b center p hi hextra htotal hfeasible
  exact two_centers_reorder arms values sizes i (hc.trans hcenter.symm) (he.trans hextrasize.symm)
    hv hvalues (hs.trans hsmall.symm) (hl.trans hlarge.symm) hpart

/-- Placing the exceptional piece first reduces exactly one arm capacity;
any subsequent two-size packing of those reduced arms realizes the graph. -/
theorem extra_partition_from_reduced_packing {m q : ℕ} (arms : Fin m → ℕ)
    (sizes : Fin (q+2) → ℕ) (i extra a b center : ℕ) (p : Fin m)
    (hi : 0 < i) (hextra : 0 < extra) (hcap : extra ≤ arms p)
    (hcenter : sizes 0 = center) (hextrasize : sizes 1 = extra)
    (hsmall : Nat.card {k : Fin q // sizes k.succ.succ = i} = a)
    (hlarge : Nat.card {k : Fin q // sizes k.succ.succ = i+1} = b)
    (hvalues : ∀ k : Fin q, sizes k.succ.succ = i ∨ sizes k.succ.succ = i+1)
    (htotal : center+extra+a*i+b*(i+1) = 1+∑ j, arms j)
    (hfeasible : ∃ small large : Fin m → ℕ,
      (∑ j, small j) = a ∧ (∑ j, large j) = b ∧
      ∀ j, small j*i+large j*(i+1) ≤ arms j-(if j=p then extra else 0)) :
    Partitionable arms sizes := by
  apply extra_partition_from_packing arms sizes i extra a b center p hi hextra
    hcenter hextrasize hsmall hlarge hvalues htotal
  obtain ⟨small,large,ha,hb,hfit⟩ := hfeasible
  refine ⟨small,large,ha,hb,?_⟩
  intro j
  by_cases h : j = p
  · subst j
    have h := hfit p
    simp only [ite_true] at h ⊢
    omega
  · have hh := hfit j
    simp [h] at hh ⊢
    exact hh

end Hornak
-- ==== END HornakExtraTiling ====

-- ==== BEGIN HornakExtraResidues ====

/-! Quotient and carry identities for the exceptional-piece argument. -/
namespace Hornak

theorem consecutive_quotient_order (x i : ℕ) (hi : 0 < i) : x/(i+1) ≤ x/i := by
  apply (Nat.le_div_iff_mul_le hi).2
  have h := Nat.div_mul_le_self x (i+1)
  nlinarith

theorem residue_decomposition (x i : ℕ) (hi : 0 < i) :
    let q := x/i
    let h := x/(i+1)
    let u := x%i
    let v := x%(i+1)
    let w := h+v
    x = i*h+w ∧ w = i*(q-h)+u := by
  dsimp only
  have hiq := Nat.div_add_mod x i
  have hjq := Nat.div_add_mod x (i+1)
  have hqh := consecutive_quotient_order x i hi
  have hsub := Nat.sub_add_cancel hqh
  constructor <;> nlinarith

theorem can_create_carry_iff (x i : ℕ) (hi : 0 < i) :
    (i+1)-x%(i+1) ≤ x/i ↔ i ≤ x/(i+1)+x%(i+1) := by
  have hv : x%(i+1) < i+1 := Nat.mod_lt _ (by omega)
  have hdiv := Nat.div_add_mod x (i+1)
  have h := consecutive_quotient_threshold (i+1) (x/(i+1)) (x%(i+1)) (by omega)
  have he : (x/(i+1))*(i+1)+x%(i+1) = x := by nlinarith
  rw [he] at h
  simp only [Nat.add_sub_cancel] at h
  omega

theorem carry_arm_remainder (x i : ℕ) (hi : 0 < i)
    (hw : i ≤ x/(i+1)+x%(i+1)) :
    x-((i+1)-x%(i+1))*i =
      (x/(i+1)+x%(i+1)-i)*(i+1) := by
  have hv : x%(i+1) < i+1 := Nat.mod_lt _ (by omega)
  have hdiv := Nat.div_add_mod x (i+1)
  have hsub := Nat.sub_add_cancel hw
  have hvsub : (i+1)-x%(i+1)+x%(i+1) = i+1 := by omega
  have hnonneg : ((i+1)-x%(i+1))*i ≤ x := by
    have h := (can_create_carry_iff x i hi).2 hw
    exact (Nat.le_div_iff_mul_le hi).1 h
  have hxsub := Nat.sub_add_cancel hnonneg
  nlinarith

/-- Removing less than one larger piece loses at most one larger-piece
quotient slot, and leaves at least as many smaller-piece slots. -/
theorem quotient_after_extra (x i extra : ℕ) (hi : 0 < i)
    (he : extra ≤ i+1) (hcap : extra ≤ x) :
    x/(i+1)-1 ≤ (x-extra)/(i+1) ∧ x/(i+1)-1 ≤ (x-extra)/i := by
  have hj : 0 < i+1 := by omega
  have hfloor := Nat.div_mul_le_self x (i+1)
  have hsub := Nat.sub_add_cancel hcap
  by_cases hz : x/(i+1) = 0
  · simp [hz]
  · have hp : 0 < x/(i+1) := Nat.pos_of_ne_zero hz
    have heq : x/(i+1)-1+1 = x/(i+1) := by omega
    have hbound : (x/(i+1)-1)*(i+1) ≤ x-extra := by nlinarith
    constructor
    · exact (Nat.le_div_iff_mul_le hj).2 hbound
    · apply (Nat.le_div_iff_mul_le hi).2
      nlinarith

def reducedArm {m : ℕ} (arms : Fin m → ℕ) (p : Fin m) (extra : ℕ) : Fin m → ℕ :=
  Function.update arms p (arms p-extra)

theorem reduced_quotient_sum_lower {m : ℕ} (arms : Fin m → ℕ) (p : Fin m)
    (i extra : ℕ) (hi : 0 < i) (he : extra ≤ i+1) (hcap : extra ≤ arms p) :
    (∑ j, arms j/(i+1)) ≤ (∑ j, reducedArm arms p extra j/(i+1))+1 ∧
    (∑ j, arms j/(i+1)) ≤ (∑ j, reducedArm arms p extra j/i)+1 := by
  classical
  let f : Fin m → ℕ := fun j => arms j/(i+1)
  let z := (arms p-extra)/(i+1)
  have hz : arms p/(i+1)-1 ≤ z := (quotient_after_extra (arms p) i extra hi he hcap).1
  have hfun : (fun j => reducedArm arms p extra j/(i+1)) = Function.update f p z := by
    funext j
    by_cases h : j=p
    · subst j
      simp [reducedArm, f, z]
    · simp [reducedArm, f, z, h]
  have hsum := sum_update_balance Finset.univ f p (Finset.mem_univ p) z
  have hfirst : (∑ j, arms j/(i+1)) ≤ (∑ j, reducedArm arms p extra j/(i+1))+1 := by
    rw [hfun]
    change (∑ j, arms j/(i+1)) ≤ (∑ j, Function.update f p z j)+1
    change (∑ j, Function.update f p z j)+arms p/(i+1) = (∑ j, arms j/(i+1))+z at hsum
    omega
  constructor
  · exact hfirst
  · have hmono : (∑ j, reducedArm arms p extra j/(i+1)) ≤
        ∑ j, reducedArm arms p extra j/i := by
      apply Finset.sum_le_sum
      intro j _
      exact consecutive_quotient_order _ _ hi
    omega

/-- The zero-carry exceptional endpoint: one reserved larger-piece slot
absorbs the loss from placing the exceptional piece on any fitting arm. -/
theorem extra_baseline_packing {m : ℕ} (arms : Fin m → ℕ) (p : Fin m)
    (i extra a b : ℕ) (hi : 0 < i) (he : extra ≤ i+1) (hcap : extra ≤ arms p)
    (hbudget : a+b+1 ≤ ∑ j, arms j/(i+1)) :
    ∃ small large : Fin m → ℕ,
      (∑ j, small j) = a ∧ (∑ j, large j) = b ∧
      ∀ j, small j*i+large j*(i+1) ≤ reducedArm arms p extra j := by
  have h := reduced_quotient_sum_lower arms p i extra hi he hcap
  apply packing_baseline (reducedArm arms p extra) i a b hi <;> omega

theorem extra_baseline_partition {m q : ℕ} (arms : Fin m → ℕ)
    (sizes : Fin (q+2) → ℕ) (i extra a b center : ℕ) (p : Fin m)
    (hi : 0 < i) (hextra : 0 < extra) (he : extra ≤ i+1) (hcap : extra ≤ arms p)
    (hcenter : sizes 0 = center) (hextrasize : sizes 1 = extra)
    (hsmall : Nat.card {k : Fin q // sizes k.succ.succ = i} = a)
    (hlarge : Nat.card {k : Fin q // sizes k.succ.succ = i+1} = b)
    (hvalues : ∀ k : Fin q, sizes k.succ.succ = i ∨ sizes k.succ.succ = i+1)
    (htotal : center+extra+a*i+b*(i+1) = 1+∑ j, arms j)
    (hbudget : a+b+1 ≤ ∑ j, arms j/(i+1)) : Partitionable arms sizes := by
  apply extra_partition_from_reduced_packing arms sizes i extra a b center p hi hextra hcap
    hcenter hextrasize hsmall hlarge hvalues htotal
  obtain ⟨small,large,ha,hb,hfit⟩ := extra_baseline_packing arms p i extra a b hi he hcap hbudget
  refine ⟨small,large,ha,hb,?_⟩
  intro j
  have h := hfit j
  by_cases hj : j = p
  · subst j
    simpa [reducedArm] using h
  · simpa [reducedArm, hj] using h

theorem quotient_unchanged_of_residue (x i extra : ℕ) (hres : extra ≤ x%(i+1)) :
    (x-extra)/(i+1) = x/(i+1) := by
  have hj : 0 < i+1 := by omega
  have hv := Nat.mod_lt x hj
  have hdiv := Nat.div_add_mod x (i+1)
  have hx : extra ≤ x := hres.trans (Nat.mod_le _ _)
  have hsub := Nat.sub_add_cancel hx
  have hvsub := Nat.sub_add_cancel hres
  have hrep : x-extra = (i+1)*(x/(i+1))+(x%(i+1)-extra) := by nlinarith
  rw [hrep, Nat.mul_add_div hj]
  have hlt : x%(i+1)-extra < i+1 := by omega
  rw [Nat.div_eq_of_lt hlt, add_zero]

theorem reduced_quotient_sum_no_loss {m : ℕ} (arms : Fin m → ℕ) (p : Fin m)
    (i extra : ℕ) (hi : 0 < i) (hres : extra ≤ arms p%(i+1)) :
    (∑ j, arms j/(i+1)) = (∑ j, reducedArm arms p extra j/(i+1)) ∧
    (∑ j, arms j/(i+1)) ≤ (∑ j, reducedArm arms p extra j/i) := by
  have he := quotient_unchanged_of_residue (arms p) i extra hres
  have hfun : (fun j => reducedArm arms p extra j/(i+1)) = (fun j => arms j/(i+1)) := by
    funext j
    by_cases h : j=p
    · subst j
      simpa [reducedArm] using he
    · simp [reducedArm, h]
  constructor
  · rw [hfun]
  · rw [← hfun]
    apply Finset.sum_le_sum
    intro j _
    exact consecutive_quotient_order _ _ hi

theorem extra_no_loss_packing {m : ℕ} (arms : Fin m → ℕ) (p : Fin m)
    (i extra a b : ℕ) (hi : 0 < i) (hres : extra ≤ arms p%(i+1))
    (hbudget : a+b ≤ ∑ j, arms j/(i+1)) :
    ∃ small large : Fin m → ℕ,
      (∑ j, small j) = a ∧ (∑ j, large j) = b ∧
      ∀ j, small j*i+large j*(i+1) ≤ reducedArm arms p extra j := by
  have h := reduced_quotient_sum_no_loss arms p i extra hi hres
  apply packing_baseline (reducedArm arms p extra) i a b hi <;> omega

theorem extra_no_loss_partition {m q : ℕ} (arms : Fin m → ℕ)
    (sizes : Fin (q+2) → ℕ) (i extra a b center : ℕ) (p : Fin m)
    (hi : 0 < i) (hextra : 0 < extra) (hres : extra ≤ arms p%(i+1))
    (hcenter : sizes 0 = center) (hextrasize : sizes 1 = extra)
    (hsmall : Nat.card {k : Fin q // sizes k.succ.succ = i} = a)
    (hlarge : Nat.card {k : Fin q // sizes k.succ.succ = i+1} = b)
    (hvalues : ∀ k : Fin q, sizes k.succ.succ = i ∨ sizes k.succ.succ = i+1)
    (htotal : center+extra+a*i+b*(i+1) = 1+∑ j, arms j)
    (hbudget : a+b ≤ ∑ j, arms j/(i+1)) : Partitionable arms sizes := by
  have hcap : extra ≤ arms p := hres.trans (Nat.mod_le _ _)
  apply extra_partition_from_reduced_packing arms sizes i extra a b center p hi hextra hcap
    hcenter hextrasize hsmall hlarge hvalues htotal
  obtain ⟨small,large,ha,hb,hfit⟩ := extra_no_loss_packing arms p i extra a b hi hres hbudget
  refine ⟨small,large,ha,hb,?_⟩
  intro j
  have h := hfit j
  by_cases hj : j = p
  · subst j
    simpa [reducedArm] using h
  · simpa [reducedArm, hj] using h

/-- When the exceptional piece wraps the larger-size residue, its quotient
falls by exactly one and the wrapped residue is explicit. -/
theorem quotient_and_residue_after_wrap (x i extra : ℕ)
    (he : extra ≤ i+1) (hcap : extra ≤ x) (hwrap : x%(i+1) < extra) :
    (x-extra)/(i+1)+1 = x/(i+1) ∧
    (x-extra)%(i+1) = x%(i+1)+(i+1)-extra := by
  have hj : 0 < i+1 := by omega
  have hdiv := Nat.div_add_mod x (i+1)
  have hmod := Nat.mod_lt x hj
  have hpos : 0 < x/(i+1) := by
    by_cases hz : x/(i+1) = 0
    · simp [hz] at hdiv
      have hh : x%(i+1) = x := by simpa using hdiv
      omega
    · exact Nat.pos_of_ne_zero hz
  have hsub := Nat.sub_add_cancel hcap
  have hq : x/(i+1)-1+1=x/(i+1) := by omega
  have hrem : x%(i+1)+(i+1)-extra < i+1 := by omega
  have hremplus : (x%(i+1)+(i+1)-extra)+extra=x%(i+1)+(i+1) := by omega
  have hrep : x-extra = (i+1)*(x/(i+1)-1)+(x%(i+1)+(i+1)-extra) := by nlinarith
  constructor
  · rw [hrep, Nat.mul_add_div hj, Nat.div_eq_of_lt hrem, add_zero]
    omega
  · rw [hrep, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]

theorem small_slots_after_wrap (x i extra : ℕ) (hi : 0 < i)
    (hcap : extra ≤ x) (hw : extra ≤ x/(i+1)+x%(i+1)) :
    x/(i+1) ≤ (x-extra)/i := by
  have hdiv := Nat.div_add_mod x (i+1)
  have hsub := Nat.sub_add_cancel hcap
  apply (Nat.le_div_iff_mul_le hi).2
  nlinarith

end Hornak
-- ==== END HornakExtraResidues ====

-- ==== BEGIN HornakWrap ====

/-! The wrapped-residue exceptional-piece endpoint. -/
namespace Hornak

theorem wrapped_sum_relations {m : ℕ} (arms : Fin m → ℕ) (p : Fin m)
    (i extra : ℕ) (hi : 0 < i) (he : extra ≤ i+1) (hcap : extra ≤ arms p)
    (hwrap : arms p%(i+1) < extra)
    (hw : extra ≤ arms p/(i+1)+arms p%(i+1)) :
    (∑ j, reducedArm arms p extra j/(i+1))+1 = ∑ j, arms j/(i+1) ∧
    (∑ j, arms j/(i+1)) ≤ ∑ j, reducedArm arms p extra j/i ∧
    (i+1)-reducedArm arms p extra p%(i+1) = extra-arms p%(i+1) := by
  classical
  have hlocal := quotient_and_residue_after_wrap (arms p) i extra he hcap hwrap
  let f : Fin m → ℕ := fun j => arms j/(i+1)
  let z := (arms p-extra)/(i+1)
  have hfun : (fun j => reducedArm arms p extra j/(i+1)) = Function.update f p z := by
    funext j
    by_cases h : j=p
    · subst j
      simp [reducedArm, f, z]
    · simp [reducedArm, f, z, h]
  have hsum := sum_update_balance Finset.univ f p (Finset.mem_univ p) z
  have hz : z+1 = arms p/(i+1) := hlocal.1
  have hlarge : (∑ j, reducedArm arms p extra j/(i+1))+1 = ∑ j, arms j/(i+1) := by
    rw [hfun]
    change (∑ j, Function.update f p z j)+1 = ∑ j, arms j/(i+1)
    change (∑ j, Function.update f p z j)+arms p/(i+1) = (∑ j, arms j/(i+1))+z at hsum
    omega
  have hsmall : (∑ j, arms j/(i+1)) ≤ ∑ j, reducedArm arms p extra j/i := by
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : j=p
    · subst j
      simpa [reducedArm] using small_slots_after_wrap (arms p) i extra hi hcap hw
    · have h := consecutive_quotient_order (arms j) i hi
      simpa [reducedArm,hj] using h
  refine ⟨hlarge,hsmall,?_⟩
  simp only [reducedArm, Function.update_self]
  rw [hlocal.2]
  omega

theorem extra_wrapped_packing {m : ℕ} (arms : Fin m → ℕ) (p : Fin m)
    (i extra a b : ℕ) (hi : 0 < i) (he : extra ≤ i+1) (hcap : extra ≤ arms p)
    (hwrap : arms p%(i+1) < extra)
    (hw : extra ≤ arms p/(i+1)+arms p%(i+1))
    (hmin : extra-arms p%(i+1) ≤ a)
    (hbudget : a+b ≤ ∑ j, arms j/(i+1)) :
    ∃ small large : Fin m → ℕ,
      (∑ j, small j) = a ∧ (∑ j, large j) = b ∧
      ∀ j, small j*i+large j*(i+1) ≤ reducedArm arms p extra j := by
  have h := wrapped_sum_relations arms p i extra hi he hcap hwrap hw
  have hv : arms p%(i+1) < i+1 := Nat.mod_lt _ (by omega)
  have hlocal : arms p/(i+1) ≤ reducedArm arms p extra p/i := by
    simpa [reducedArm] using small_slots_after_wrap (arms p) i extra hi hcap hw
  apply packing_one_carry (reducedArm arms p extra) i a b hi (by omega) (by omega) p
  · rw [h.2.2]
    exact hmin
  · rw [h.2.2]
    omega

theorem extra_wrapped_partition {m q : ℕ} (arms : Fin m → ℕ)
    (sizes : Fin (q+2) → ℕ) (i extra a b center : ℕ) (p : Fin m)
    (hi : 0 < i) (hextra : 0 < extra) (he : extra ≤ i+1) (hcap : extra ≤ arms p)
    (hwrap : arms p%(i+1) < extra)
    (hw : extra ≤ arms p/(i+1)+arms p%(i+1))
    (hmin : extra-arms p%(i+1) ≤ a)
    (hbudget : a+b ≤ ∑ j, arms j/(i+1))
    (hcenter : sizes 0 = center) (hextrasize : sizes 1 = extra)
    (hsmall : Nat.card {k : Fin q // sizes k.succ.succ = i} = a)
    (hlarge : Nat.card {k : Fin q // sizes k.succ.succ = i+1} = b)
    (hvalues : ∀ k : Fin q, sizes k.succ.succ = i ∨ sizes k.succ.succ = i+1)
    (htotal : center+extra+a*i+b*(i+1) = 1+∑ j, arms j) : Partitionable arms sizes := by
  apply extra_partition_from_reduced_packing arms sizes i extra a b center p hi hextra hcap
    hcenter hextrasize hsmall hlarge hvalues htotal
  obtain ⟨small,large,ha,hb,hfit⟩ := extra_wrapped_packing arms p i extra a b hi he hcap hwrap hw hmin hbudget
  refine ⟨small,large,ha,hb,?_⟩
  intro j
  have h := hfit j
  by_cases hj : j = p
  · subst j
    simpa [reducedArm] using h
  · simpa [reducedArm, hj] using h

end Hornak
-- ==== END HornakWrap ====

-- ==== BEGIN HornakChooseArm ====

/-! Finite residue inequalities for selecting an exceptional-piece arm. -/
namespace Hornak

/-- The fallback in the wrapped `rho = 1` case, isolated as an exact
three-arm arithmetic lemma. -/
theorem choose_wrapped_arm_fallback
    (i extra lam r H u0 u1 u2 v0 v1 v2 w0 w1 w2 : ℕ)
    (hextra : extra < i) (_hr : 0 < r)
    (hrdef : i+r = v0+v1+v2+lam)
    (hsmall : H+v0+v1+v2+lam < 2*i)
    (hsize : i+extra ≤ H+v0+v1+v2+lam)
    (hsum : w0+w1+w2 = H+v0+v1+v2)
    (hv0 : v0 < extra) (hv1 : v1 < extra) (_hv2 : v2 < extra)
    (hw0 : v0 ≤ w0 ∧ w0 ≤ H+v0) (hw1 : v1 ≤ w1 ∧ w1 ≤ H+v1)
    (hw2 : v2 ≤ w2 ∧ w2 ≤ H+v2)
    (hu0 : w0 < i → u0 = w0) (hu1 : w1 < i → u1 = w1) (hu2 : w2 < i → u2 = w2)
    (h01 : u0+u1+lam < i) (h02 : u0+u2+lam < i) (h12 : u1+u2+lam < i) :
    (r ≤ v0 ∧ extra ≤ w0) ∨ (r ≤ v1 ∧ extra ≤ w1) ∨ (r ≤ v2 ∧ extra ≤ w2) := by
  by_contra hn
  push Not at hn
  have hw0i : w0 < i := by
    by_cases hv : r ≤ v0
    · have := hn.1 hv
      omega
    · omega
  have hw1i : w1 < i := by
    by_cases hv : r ≤ v1
    · have := hn.2.1 hv
      omega
    · omega
  have hw2i : w2 < i := by
    by_cases hv : r ≤ v2
    · have := hn.2.2 hv
      omega
    · omega
  have h0 := hu0 hw0i
  have h1 := hu1 hw1i
  have h2 := hu2 hw2i
  omega

/-- If the residue excess is nonpositive, some arm still has enough
quotient-plus-residue to receive the exceptional piece. -/
theorem choose_wrapped_arm_nonpositive
    (i extra lam H u0 u1 u2 v0 v1 v2 w0 w1 w2 : ℕ)
    (hextra : extra < i)
    (hsize : i+extra ≤ H+v0+v1+v2+lam)
    (hsum : w0+w1+w2 = H+v0+v1+v2)
    (hu0 : w0 < i → u0 = w0) (hu1 : w1 < i → u1 = w1) (hu2 : w2 < i → u2 = w2)
    (h01 : u0+u1+lam < i) (_h02 : u0+u2+lam < i) (_h12 : u1+u2+lam < i) :
    extra ≤ w0 ∨ extra ≤ w1 ∨ extra ≤ w2 := by
  by_contra hn
  push Not at hn
  have h0 := hu0 (by omega)
  have h1 := hu1 (by omega)
  have h2 := hu2 (by omega)
  omega

theorem residue_eq_w_of_small (x i : ℕ) (hi : 0 < i)
    (hw : x/(i+1)+x%(i+1) < i) :
    x%i = x/(i+1)+x%(i+1) := by
  have h := (residue_decomposition x i hi).1
  conv_lhs => rw [h]
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hw]

/-- The chosen-arm existence step for the `rho = 1` wrapped case. The
prior-carry input is exactly the exceptional test used in the large-sum
branch of the written proof. -/
theorem choose_wrapped_arm (arms : Fin 3 → ℕ) (i extra lam a : ℕ)
    (hi : 0 < i) (hextra : extra < i)
    (hv : ∀ p, arms p%(i+1) < extra)
    (hpairs : ∀ p q : Fin 3, p ≠ q → arms p%i+arms q%i+lam < i)
    (hend : a+(∑ p, arms p%(i+1))+lam = i+extra)
    (hH : a ≤ ∑ p, arms p/(i+1))
    (hprior : 0 < (∑ p, arms p%(i+1))+lam-i →
      2*i ≤ (∑ p, arms p/(i+1))+(∑ p, arms p%(i+1))+lam →
      ∃ p, (∑ p, arms p%(i+1))+lam-i ≤ arms p%(i+1) ∧
        i ≤ arms p/(i+1)+arms p%(i+1)) :
    ∃ p, extra ≤ arms p/(i+1)+arms p%(i+1) ∧ extra-arms p%(i+1) ≤ a := by
  let u : Fin 3 → ℕ := fun p => arms p%i
  let v : Fin 3 → ℕ := fun p => arms p%(i+1)
  let h : Fin 3 → ℕ := fun p => arms p/(i+1)
  let w : Fin 3 → ℕ := fun p => h p+v p
  let H := ∑ p, h p
  let V := ∑ p, v p
  have hsum : w 0+w 1+w 2 = H+v 0+v 1+v 2 := by simp [H,w,Fin.sum_univ_three]; omega
  have hV : V = v 0+v 1+v 2 := by simp [V,Fin.sum_univ_three]
  have hHbounds (p : Fin 3) : h p ≤ H := by
    exact Finset.single_le_sum (f := h) (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)
  have hw (p : Fin 3) : v p ≤ w p ∧ w p ≤ H+v p := by dsimp [w]; have := hHbounds p; omega
  have hu (p : Fin 3) : w p < i → u p = w p := by
    intro hw'
    exact residue_eq_w_of_small (arms p) i hi hw'
  have hpair01 : u 0+u 1+lam < i := hpairs 0 1 (by decide)
  have hpair02 : u 0+u 2+lam < i := hpairs 0 2 (by decide)
  have hpair12 : u 1+u 2+lam < i := hpairs 1 2 (by decide)
  have hsize : i+extra ≤ H+V+lam := by dsimp [H,V,h,v] at *; omega
  by_cases hnonpos : V+lam ≤ i
  · have hc := choose_wrapped_arm_nonpositive i extra lam H
      (u 0) (u 1) (u 2) (v 0) (v 1) (v 2) (w 0) (w 1) (w 2)
      hextra (by omega) hsum (hu 0) (hu 1) (hu 2) hpair01 hpair02 hpair12
    rcases hc with hc | hc | hc
    · refine ⟨0,hc,?_⟩; dsimp [V,v] at *; omega
    · refine ⟨1,hc,?_⟩; dsimp [V,v] at *; omega
    · refine ⟨2,hc,?_⟩; dsimp [V,v] at *; omega
  · have hrpos : 0 < V+lam-i := by omega
    by_cases hbig : 2*i ≤ H+V+lam
    · obtain ⟨p,hv',hw'⟩ := hprior hrpos hbig
      refine ⟨p,by omega,?_⟩
      dsimp [V,v] at *
      omega
    · have hrdef : i+(V+lam-i) = v 0+v 1+v 2+lam := by omega
      have hc := choose_wrapped_arm_fallback i extra lam (V+lam-i) H
        (u 0) (u 1) (u 2) (v 0) (v 1) (v 2) (w 0) (w 1) (w 2)
        hextra hrpos hrdef (by omega) (by omega) hsum (hv 0) (hv 1) (hv 2)
        (hw 0) (hw 1) (hw 2) (hu 0) (hu 1) (hu 2) hpair01 hpair02 hpair12
      rcases hc with hc | hc | hc
      · refine ⟨0,hc.2,?_⟩; dsimp [V,v] at *; omega
      · refine ⟨1,hc.2,?_⟩; dsimp [V,v] at *; omega
      · refine ⟨2,hc.2,?_⟩; dsimp [V,v] at *; omega

/-- The wrapped `rho = 1` endpoint, with the arm-selection proof discharged. -/
theorem extra_rho_one_wrapped_partition {q : ℕ} (arms : Fin 3 → ℕ)
    (sizes : Fin (q+2) → ℕ) (i extra lam a b center : ℕ)
    (hi : 0 < i) (hextra0 : 0 < extra) (hextra : extra < i)
    (harms : ∀ p, i+2 ≤ arms p)
    (hv : ∀ p, arms p%(i+1) < extra)
    (hpairs : ∀ p q : Fin 3, p ≠ q → arms p%i+arms q%i+lam < i)
    (hend : a+(∑ p, arms p%(i+1))+lam = i+extra)
    (hbudget : a+b ≤ ∑ p, arms p/(i+1))
    (hprior : 0 < (∑ p, arms p%(i+1))+lam-i →
      2*i ≤ (∑ p, arms p/(i+1))+(∑ p, arms p%(i+1))+lam →
      ∃ p, (∑ p, arms p%(i+1))+lam-i ≤ arms p%(i+1) ∧
        i ≤ arms p/(i+1)+arms p%(i+1))
    (hcenter : sizes 0 = center) (hextrasize : sizes 1 = extra)
    (hsmall : Nat.card {k : Fin q // sizes k.succ.succ = i} = a)
    (hlarge : Nat.card {k : Fin q // sizes k.succ.succ = i+1} = b)
    (hvalues : ∀ k : Fin q, sizes k.succ.succ = i ∨ sizes k.succ.succ = i+1)
    (htotal : center+extra+a*i+b*(i+1) = 1+∑ j, arms j) :
    Partitionable arms sizes := by
  have hH : a ≤ ∑ p, arms p/(i+1) := by omega
  obtain ⟨p,hw,hmin⟩ := choose_wrapped_arm arms i extra lam a hi hextra hv hpairs hend hH hprior
  have hcap : extra ≤ arms p := by have := harms p; omega
  exact extra_wrapped_partition arms sizes i extra a b center p hi hextra0 (by omega) hcap
    (hv p) hw hmin hbudget hcenter hextrasize hsmall hlarge hvalues htotal

/-- The paper's fifth-test witness supplies the prior-carry condition used
in the large-sum branch of the wrapped endpoint. -/
theorem prior_carry_from_test5 (arms : Fin 3 → ℕ) (i lam : ℕ) (hi : 0 < i)
    (hpair : arms 0%(i+1)+arms 1%(i+1)+lam < i+1)
    (htest5 : ((∑ p, arms p%(i+1))+lam)/(i+1) = 1 →
      2*i ≤ (∑ p, arms p/(i+1))+(∑ p, arms p%(i+1))+lam →
      ∃ p, ((∑ p, arms p%(i+1))+lam)%(i+1) < arms p%(i+1) ∧
        i+1 ≤ arms p/i+arms p%(i+1)) :
    0 < (∑ p, arms p%(i+1))+lam-i →
      2*i ≤ (∑ p, arms p/(i+1))+(∑ p, arms p%(i+1))+lam →
      ∃ p, (∑ p, arms p%(i+1))+lam-i ≤ arms p%(i+1) ∧
        i ≤ arms p/(i+1)+arms p%(i+1) := by
  intro hr hsum
  let T := (∑ p, arms p%(i+1))+lam
  have hj : 0 < i+1 := by omega
  have hv : arms 2%(i+1) < i+1 := Nat.mod_lt _ hj
  have hbound : T < 2*(i+1) := by dsimp [T]; rw [Fin.sum_univ_three]; omega
  have hlow : i+1 ≤ T := by omega
  have hdivlo : 1 ≤ T/(i+1) := by
    apply (Nat.le_div_iff_mul_le hj).2
    omega
  have hdivhi : T/(i+1) < 2 := (Nat.div_lt_iff_lt_mul hj).2 hbound
  have hdiv : T/(i+1) = 1 := by omega
  have hrem := Nat.div_add_mod T (i+1)
  have hgamma := hdiv
  dsimp [T] at hgamma
  obtain ⟨p,hv',hqv⟩ := htest5 hgamma hsum
  have hq : (i+1)-arms p%(i+1) ≤ arms p/i := Nat.sub_le_of_le_add hqv
  have hw := (can_create_carry_iff (arms p) i hi).1 hq
  refine ⟨p,?_,hw⟩
  change T%(i+1) < arms p%(i+1) at hv'
  rw [hdiv] at hrem
  omega

theorem extra_rho_one_wrapped_from_test5 {q : ℕ} (arms : Fin 3 → ℕ)
    (sizes : Fin (q+2) → ℕ) (i extra lam a b center : ℕ)
    (hi : 0 < i) (hextra0 : 0 < extra) (hextra : extra < i)
    (harms : ∀ p, i+2 ≤ arms p)
    (hv : ∀ p, arms p%(i+1) < extra)
    (hpairs : ∀ p q : Fin 3, p ≠ q → arms p%i+arms q%i+lam < i)
    (hpairj : arms 0%(i+1)+arms 1%(i+1)+lam < i+1)
    (hend : a+(∑ p, arms p%(i+1))+lam = i+extra)
    (hbudget : a+b ≤ ∑ p, arms p/(i+1))
    (htest5 : ((∑ p, arms p%(i+1))+lam)/(i+1) = 1 →
      2*i ≤ (∑ p, arms p/(i+1))+(∑ p, arms p%(i+1))+lam →
      ∃ p, ((∑ p, arms p%(i+1))+lam)%(i+1) < arms p%(i+1) ∧
        i+1 ≤ arms p/i+arms p%(i+1))
    (hcenter : sizes 0 = center) (hextrasize : sizes 1 = extra)
    (hsmall : Nat.card {k : Fin q // sizes k.succ.succ = i} = a)
    (hlarge : Nat.card {k : Fin q // sizes k.succ.succ = i+1} = b)
    (hvalues : ∀ k : Fin q, sizes k.succ.succ = i ∨ sizes k.succ.succ = i+1)
    (htotal : center+extra+a*i+b*(i+1) = 1+∑ j, arms j) : Partitionable arms sizes := by
  apply extra_rho_one_wrapped_partition arms sizes i extra lam a b center hi hextra0 hextra
    harms hv hpairs hend hbudget (prior_carry_from_test5 arms i lam hi hpairj htest5)
    hcenter hextrasize hsmall hlarge hvalues htotal

theorem extra_rho_one_from_test5 {q : ℕ} (arms : Fin 3 → ℕ)
    (sizes : Fin (q+2) → ℕ) (i extra lam a b center : ℕ)
    (hi : 0 < i) (hextra0 : 0 < extra) (hextra : extra < i)
    (harms : ∀ p, i+2 ≤ arms p)
    (hpairs : ∀ p q : Fin 3, p ≠ q → arms p%i+arms q%i+lam < i)
    (hpairj : arms 0%(i+1)+arms 1%(i+1)+lam < i+1)
    (hend : a+(∑ p, arms p%(i+1))+lam = i+extra)
    (hbudget : a+b ≤ ∑ p, arms p/(i+1))
    (htest5 : ((∑ p, arms p%(i+1))+lam)/(i+1) = 1 →
      2*i ≤ (∑ p, arms p/(i+1))+(∑ p, arms p%(i+1))+lam →
      ∃ p, ((∑ p, arms p%(i+1))+lam)%(i+1) < arms p%(i+1) ∧
        i+1 ≤ arms p/i+arms p%(i+1))
    (hcenter : sizes 0 = center) (hextrasize : sizes 1 = extra)
    (hsmall : Nat.card {k : Fin q // sizes k.succ.succ = i} = a)
    (hlarge : Nat.card {k : Fin q // sizes k.succ.succ = i+1} = b)
    (hvalues : ∀ k : Fin q, sizes k.succ.succ = i ∨ sizes k.succ.succ = i+1)
    (htotal : center+extra+a*i+b*(i+1) = 1+∑ j, arms j) : Partitionable arms sizes := by
  by_cases h : ∃ p : Fin 3, extra ≤ arms p%(i+1)
  · obtain ⟨p,hres⟩ := h
    exact extra_no_loss_partition arms sizes i extra a b center p hi hextra0 hres
      hcenter hextrasize hsmall hlarge hvalues htotal hbudget
  · have hv : ∀ p : Fin 3, arms p%(i+1) < extra := by
      intro p
      by_contra hn
      exact h ⟨p,by omega⟩
    exact extra_rho_one_wrapped_from_test5 arms sizes i extra lam a b center hi hextra0 hextra
      harms hv hpairs hpairj hend hbudget htest5 hcenter hextrasize hsmall hlarge hvalues htotal

end Hornak
-- ==== END HornakChooseArm ====

-- ==== BEGIN HornakCarries ====

/-! Simultaneous carry reservations for several arms. -/
namespace Hornak

theorem allocate_with_lower {α : Type*} [DecidableEq α] (s : Finset α)
    (capacity lower : α → ℕ) (a : ℕ)
    (hbound : ∀ j ∈ s, lower j ≤ capacity j)
    (hlow : (∑ j ∈ s, lower j) ≤ a) (htotal : a ≤ ∑ j ∈ s, capacity j) :
    ∃ used : α → ℕ, (∀ j ∈ s, lower j ≤ used j ∧ used j ≤ capacity j) ∧
      (∑ j ∈ s, used j) = a := by
  let remaining := fun j => capacity j-lower j
  have hsum : (∑ j ∈ s, remaining j)+(∑ j ∈ s, lower j) = ∑ j ∈ s, capacity j := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    exact Nat.sub_add_cancel (hbound j hj)
  obtain ⟨used,hu,hs⟩ := allocate s remaining (a-(∑ j ∈ s, lower j)) (by omega)
  refine ⟨fun j => used j+lower j, ?_, ?_⟩
  · intro j hj
    have h := hu j hj
    have h' := hbound j hj
    dsimp [remaining] at h
    change lower j ≤ used j+lower j ∧ used j+lower j ≤ capacity j
    omega
  · rw [Finset.sum_add_distrib, hs]
    omega

/-- Any specified set of arms can simultaneously supply one carry each,
provided their minimum costs fit among the smaller pieces. -/
theorem packing_with_carries {m : ℕ} (capacity : Fin m → ℕ) (S : Finset (Fin m))
    (i a b : ℕ) (hi : 0 < i) (ha : a ≤ ∑ j, capacity j/i)
    (hb : a+b ≤ (∑ j, capacity j/(i+1))+S.card)
    (hcost : (∑ j ∈ S, ((i+1)-capacity j%(i+1))) ≤ a)
    (hcap : ∀ j ∈ S, (i+1)-capacity j%(i+1) ≤ capacity j/i) :
    ∃ small large : Fin m → ℕ,
      (∑ j, small j) = a ∧ (∑ j, large j) = b ∧
      ∀ j, small j*i+large j*(i+1) ≤ capacity j := by
  classical
  let lower : Fin m → ℕ := fun j => if j ∈ S then (i+1)-capacity j%(i+1) else 0
  have hbound : ∀ j ∈ Finset.univ, lower j ≤ capacity j/i := by
    intro j _
    by_cases hj : j ∈ S
    · simp [lower,hj,hcap j hj]
    · simp [lower,hj]
  have hlower : (∑ j, lower j) = ∑ j ∈ S, ((i+1)-capacity j%(i+1)) := by
    simp [lower, Finset.sum_ite_mem]
  obtain ⟨small,hs,hsum⟩ := allocate_with_lower Finset.univ (fun j => capacity j/i) lower a
    hbound (by rw [hlower]; exact hcost) ha
  have hfit : ∀ j ∈ Finset.univ, small j*i ≤ capacity j := by
    intro j hj
    exact (Nat.le_div_iff_mul_le hi).1 (hs j hj).2
  have hcarry (j : Fin m) (hj : j ∈ S) : 1 ≤ (capacity j%(i+1)+small j)/(i+1) := by
    apply (complementary_carry_iff i _ _ (Nat.mod_lt _ (by omega))).2
    have h := (hs j (Finset.mem_univ j)).1
    simpa [lower,hj] using h
  have hcsum : S.card ≤ ∑ j, (capacity j%(i+1)+small j)/(i+1) := by
    calc
      S.card = ∑ j, if j ∈ S then 1 else 0 := by simp [Finset.sum_ite_mem]
      _ ≤ ∑ j, (capacity j%(i+1)+small j)/(i+1) := by
        apply Finset.sum_le_sum
        intro j _
        by_cases hj : j ∈ S
        · simpa [hj] using hcarry j hj
        · simp [hj]
  have hrem := complementary_sum_capacity Finset.univ capacity small i hfit
  rw [hsum] at hrem
  have hlarge : b ≤ ∑ j, (capacity j-small j*i)/(i+1) := by omega
  obtain ⟨large,hlfit,hlsum⟩ := (fixed_small_packing_iff Finset.univ capacity small i b hfit).2 hlarge
  exact ⟨small,large,hsum,hlsum,fun j => hlfit j (Finset.mem_univ j)⟩

theorem quotient_strict_of_carry (x i : ℕ) (hi : 0 < i)
    (hw : i ≤ x/(i+1)+x%(i+1)) : x/(i+1)+1 ≤ x/i := by
  apply (Nat.le_div_iff_mul_le hi).2
  have h := (residue_decomposition x i hi).1
  nlinarith

theorem reduced_quotients_gain_one {m : ℕ} (arms : Fin m → ℕ) (p q : Fin m)
    (i extra : ℕ) (hi : 0 < i) (hpq : p ≠ q)
    (hres : extra ≤ arms q%(i+1))
    (hw : i ≤ arms p/(i+1)+arms p%(i+1)) :
    (∑ j, arms j/(i+1))+1 ≤ ∑ j, reducedArm arms q extra j/i := by
  have heq : (arms q-extra)/(i+1) = arms q/(i+1) := quotient_unchanged_of_residue (arms q) i extra hres
  have hle (j : Fin m) : arms j/(i+1) ≤ reducedArm arms q extra j/i := by
    by_cases hj : j=q
    · subst j
      have h := consecutive_quotient_order (arms q-extra) i hi
      simpa [reducedArm, heq] using h
    · have h := consecutive_quotient_order (arms j) i hi
      simpa [reducedArm,hj] using h
  have hlt : arms p/(i+1) < reducedArm arms q extra p/i := by
    have h := quotient_strict_of_carry (arms p) i hi hw
    simp only [reducedArm, Function.update_of_ne hpq]
    omega
  have hsum : (∑ j, arms j/(i+1)) < ∑ j, reducedArm arms q extra j/i := by
    apply Finset.sum_lt_sum (fun j _ => hle j)
    exact ⟨p,Finset.mem_univ p,hlt⟩
  omega

/-- A nonwrapping placement on one arm and a carry in another handle the
first rho-two subcase. -/
theorem extra_one_carry_no_loss_packing {m : ℕ} (arms : Fin m → ℕ) (p q : Fin m)
    (i extra a b : ℕ) (hi : 0 < i) (hpq : p ≠ q)
    (hres : extra ≤ arms q%(i+1)) (hw : i ≤ arms p/(i+1)+arms p%(i+1))
    (hmin : (i+1)-arms p%(i+1) ≤ a)
    (hbudget : a+b ≤ (∑ j, arms j/(i+1))+1) :
    ∃ small large : Fin m → ℕ,
      (∑ j, small j) = a ∧ (∑ j, large j) = b ∧
      ∀ j, small j*i+large j*(i+1) ≤ reducedArm arms q extra j := by
  have hlarge := (reduced_quotient_sum_no_loss arms q i extra hi hres).1
  have hsmall := reduced_quotients_gain_one arms p q i extra hi hpq hres hw
  have hpfit : (i+1)-reducedArm arms q extra p%(i+1) ≤ reducedArm arms q extra p/i := by
    have h := (can_create_carry_iff (arms p) i hi).2 hw
    simpa [reducedArm,hpq] using h
  have hpmin : (i+1)-reducedArm arms q extra p%(i+1) ≤ a := by
    simpa [reducedArm,hpq] using hmin
  apply packing_one_carry (reducedArm arms q extra) i a b hi (by omega) (by omega) p hpmin hpfit

theorem reduced_quotients_gain_one_self {m : ℕ} (arms : Fin m → ℕ) (p : Fin m)
    (i extra : ℕ) (hi : 0 < i) (hres : extra ≤ arms p%(i+1))
    (hw : i+extra ≤ arms p/(i+1)+arms p%(i+1)) :
    (∑ j, arms j/(i+1))+1 ≤ ∑ j, reducedArm arms p extra j/i := by
  have heq := quotient_unchanged_of_residue (arms p) i extra hres
  have hcap : extra ≤ arms p := hres.trans (Nat.mod_le _ _)
  have hle (j : Fin m) : arms j/(i+1) ≤ reducedArm arms p extra j/i := by
    by_cases hj : j=p
    · subst j
      have h := consecutive_quotient_order (arms p-extra) i hi
      simpa [reducedArm,heq] using h
    · have h := consecutive_quotient_order (arms j) i hi
      simpa [reducedArm,hj] using h
  have hlt : arms p/(i+1) < reducedArm arms p extra p/i := by
    have h := (residue_decomposition (arms p) i hi).1
    have hsub := Nat.sub_add_cancel hcap
    have hh : (arms p/(i+1)+1)*i ≤ arms p-extra := by nlinarith
    have hh' := (Nat.le_div_iff_mul_le hi).2 hh
    simp only [reducedArm, Function.update_self]
    omega
  have hsum : (∑ j, arms j/(i+1)) < ∑ j, reducedArm arms p extra j/i := by
    apply Finset.sum_lt_sum (fun j _ => hle j)
    exact ⟨p,Finset.mem_univ p,hlt⟩
  omega

theorem extra_one_carry_same_arm_packing {m : ℕ} (arms : Fin m → ℕ) (p : Fin m)
    (i extra a b : ℕ) (hi : 0 < i) (hres : extra ≤ arms p%(i+1))
    (hw : i+extra ≤ arms p/(i+1)+arms p%(i+1))
    (hmin : (i+1)-(arms p%(i+1)-extra) ≤ a)
    (hbudget : a+b ≤ (∑ j, arms j/(i+1))+1) :
    ∃ small large : Fin m → ℕ,
      (∑ j, small j) = a ∧ (∑ j, large j) = b ∧
      ∀ j, small j*i+large j*(i+1) ≤ reducedArm arms p extra j := by
  have hlarge := (reduced_quotient_sum_no_loss arms p i extra hi hres).1
  have hsmall := reduced_quotients_gain_one_self arms p i extra hi hres hw
  have hcap : extra ≤ arms p := hres.trans (Nat.mod_le _ _)
  have hdiv := Nat.div_add_mod (arms p) (i+1)
  have hv := Nat.mod_lt (arms p) (by omega : 0 < i+1)
  have hsub := Nat.sub_add_cancel hcap
  have hvsub := Nat.sub_add_cancel hres
  have hrep : arms p-extra = (i+1)*(arms p/(i+1))+(arms p%(i+1)-extra) := by nlinarith
  have hrem : (arms p-extra)%(i+1) = arms p%(i+1)-extra := by
    rw [hrep, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hquot := quotient_unchanged_of_residue (arms p) i extra hres
  have hgood : i ≤ (arms p-extra)/(i+1)+(arms p-extra)%(i+1) := by rw [hquot,hrem]; omega
  have hpfit : (i+1)-reducedArm arms p extra p%(i+1) ≤ reducedArm arms p extra p/i := by
    have h := (can_create_carry_iff (arms p-extra) i hi).2 hgood
    simpa [reducedArm] using h
  have hpmin : (i+1)-reducedArm arms p extra p%(i+1) ≤ a := by
    simpa [reducedArm,hrem] using hmin
  apply packing_one_carry (reducedArm arms p extra) i a b hi (by omega) (by omega) p hpmin hpfit

theorem reduced_quotients_gain_one_wrap {m : ℕ} (arms : Fin m → ℕ) (p q : Fin m)
    (i extra : ℕ) (hi : 0 < i) (hpq : p ≠ q) (hcap : extra ≤ arms q)
    (hwq : extra ≤ arms q/(i+1)+arms q%(i+1))
    (hwp : i ≤ arms p/(i+1)+arms p%(i+1)) :
    (∑ j, arms j/(i+1))+1 ≤ ∑ j, reducedArm arms q extra j/i := by
  have hle (j : Fin m) : arms j/(i+1) ≤ reducedArm arms q extra j/i := by
    by_cases hj : j=q
    · subst j
      simpa [reducedArm] using small_slots_after_wrap (arms q) i extra hi hcap hwq
    · have h := consecutive_quotient_order (arms j) i hi
      simpa [reducedArm,hj] using h
  have hlt : arms p/(i+1) < reducedArm arms q extra p/i := by
    have h := quotient_strict_of_carry (arms p) i hi hwp
    simp only [reducedArm, Function.update_of_ne hpq]
    omega
  have hsum : (∑ j, arms j/(i+1)) < ∑ j, reducedArm arms q extra j/i := by
    apply Finset.sum_lt_sum (fun j _ => hle j)
    exact ⟨p,Finset.mem_univ p,hlt⟩
  omega

theorem extra_two_carry_wrap_packing {m : ℕ} (arms : Fin m → ℕ) (p q : Fin m)
    (i extra a b : ℕ) (hi : 0 < i) (he : extra ≤ i+1) (hpq : p ≠ q)
    (hcap : extra ≤ arms q) (hwrap : arms q%(i+1) < extra)
    (hwq : extra ≤ arms q/(i+1)+arms q%(i+1))
    (hwp : i ≤ arms p/(i+1)+arms p%(i+1))
    (hcost : ((i+1)-arms p%(i+1))+(extra-arms q%(i+1)) ≤ a)
    (hbudget : a+b ≤ (∑ j, arms j/(i+1))+1) :
    ∃ small large : Fin m → ℕ,
      (∑ j, small j) = a ∧ (∑ j, large j) = b ∧
      ∀ j, small j*i+large j*(i+1) ≤ reducedArm arms q extra j := by
  classical
  let S : Finset (Fin m) := {p,q}
  have hlarge := (wrapped_sum_relations arms q i extra hi he hcap hwrap hwq).1
  have hsmall := reduced_quotients_gain_one_wrap arms p q i extra hi hpq hcap hwq hwp
  have hpfit : (i+1)-reducedArm arms q extra p%(i+1) ≤ reducedArm arms q extra p/i := by
    have h := (can_create_carry_iff (arms p) i hi).2 hwp
    simpa [reducedArm,hpq] using h
  have hqfit : (i+1)-reducedArm arms q extra q%(i+1) ≤ reducedArm arms q extra q/i := by
    have h := (wrapped_sum_relations arms q i extra hi he hcap hwrap hwq).2.2
    have hlocal : arms q/(i+1) ≤ reducedArm arms q extra q/i := by
      simpa [reducedArm] using small_slots_after_wrap (arms q) i extra hi hcap hwq
    rw [h]
    omega
  have hqcost := (wrapped_sum_relations arms q i extra hi he hcap hwrap hwq).2.2
  have hpCost : (i+1)-reducedArm arms q extra p%(i+1) = (i+1)-arms p%(i+1) := by
    simp [reducedArm,hpq]
  apply packing_with_carries (reducedArm arms q extra) S i a b hi (by omega)
  · simp [S,hpq]
    omega
  · simp [S,hpq,hpCost,hqcost]
    exact hcost
  · intro j hj
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact hpfit
    · exact hqfit

theorem residue_eq_w_mod (x i : ℕ) (hi : 0 < i) :
    x%i = (x/(i+1)+x%(i+1))%i := by
  have h := (residue_decomposition x i hi).1
  conv_lhs => rw [h]
  rw [Nat.mul_add_mod]

theorem residue_eq_w_sub (x i extra : ℕ) (hi : 0 < i) (hextra : extra < i)
    (hlow : i ≤ x/(i+1)+x%(i+1))
    (hhigh : x/(i+1)+x%(i+1) < i+extra) :
    x%i = x/(i+1)+x%(i+1)-i := by
  rw [residue_eq_w_mod x i hi, Nat.mod_eq_sub_mod hlow,
    Nat.mod_eq_of_lt (by omega : x/(i+1)+x%(i+1)-i < i)]

end Hornak
-- ==== END HornakCarries ====

-- ==== BEGIN HornakRhoTwo ====

/-! Selection of one or two carry arms in the rho-two endpoint. -/
namespace Hornak

theorem rho_two_selection (arms : Fin 3 → ℕ) (i extra lam a : ℕ) (p : Fin 3)
    (hi : 0 < i) (hextra : extra < i) (_hlam : lam ≤ 1)
    (hpairsu : ∀ j k : Fin 3, j ≠ k → arms j%i+arms k%i+lam < i)
    (hpairsv : ∀ j k : Fin 3, j ≠ k → arms j%(i+1)+arms k%(i+1)+lam < i+1)
    (hrdef : i+((∑ j, arms j%(i+1))+lam-i) = (∑ j, arms j%(i+1))+lam)
    (_hrlarge : extra < (∑ j, arms j%(i+1))+lam-i)
    (hend : a+((∑ j, arms j%(i+1))+lam-i) = i+1+extra)
    (hH : a ≤ (∑ j, arms j/(i+1))+1)
    (hpv : (∑ j, arms j%(i+1))+lam-i ≤ arms p%(i+1))
    (hpw : i ≤ arms p/(i+1)+arms p%(i+1)) :
    (∃ q, q ≠ p ∧ extra ≤ arms q%(i+1)) ∨
    i+extra ≤ arms p/(i+1)+arms p%(i+1) ∨
    ∃ q, q ≠ p ∧ extra ≤ arms q/(i+1)+arms q%(i+1) ∧ arms q%(i+1) < extra ∧
      ((i+1)-arms p%(i+1))+(extra-arms q%(i+1)) ≤ a := by
  classical
  by_cases hv : ∃ q, q ≠ p ∧ extra ≤ arms q%(i+1)
  · exact Or.inl hv
  right
  by_cases hw : i+extra ≤ arms p/(i+1)+arms p%(i+1)
  · exact Or.inl hw
  right
  have hvq : ∀ q, q ≠ p → arms q%(i+1) < extra := by
    intro q hq
    by_contra h
    exact hv ⟨q,hq,by omega⟩
  have hcost (q : Fin 3) (hq : q ≠ p) :
      ((i+1)-arms p%(i+1))+(extra-arms q%(i+1)) ≤ a := by
    have hvp : arms p%(i+1) < i+1 := Nat.mod_lt _ (by omega)
    have hvq' : arms q%(i+1) < extra := hvq q hq
    have hpv' := hpv
    have h0 := hpairsv 0 1 (by decide)
    have h1 := hpairsv 0 2 (by decide)
    have h2 := hpairsv 1 2 (by decide)
    fin_cases p <;> fin_cases q <;> simp_all [Fin.sum_univ_three] <;> omega
  by_cases hother : ∃ q, q ≠ p ∧ extra ≤ arms q/(i+1)+arms q%(i+1)
  · obtain ⟨q,hq,hwq⟩ := hother
    exact ⟨q,hq,hwq,hvq q hq,hcost q hq⟩
  · exfalso
    have hlow (q : Fin 3) (hq : q ≠ p) : arms q/(i+1)+arms q%(i+1) < extra := by
      by_contra h
      exact hother ⟨q,hq,by omega⟩
    let u : Fin 3 → ℕ := fun j => arms j%i
    let w : Fin 3 → ℕ := fun j => arms j/(i+1)+arms j%(i+1)
    have hup : u p = w p-i := residue_eq_w_sub (arms p) i extra hi hextra hpw (by omega)
    have huother (j : Fin 3) (hj : j ≠ p) : u j = w j := by
      apply residue_eq_w_of_small (arms j) i hi
      have := hlow j hj
      omega
    have hall (j : Fin 3) : u j < extra := by
      by_cases hj : j=p
      · subst j
        have h := hup
        dsimp [w] at h
        omega
      · have h := huother j hj
        have h' := hlow j hj
        dsimp [w] at h
        omega
    have hsumw : (∑ j, w j) = (∑ j, arms j/(i+1))+(∑ j, arms j%(i+1)) := by
      simp [w, Finset.sum_add_distrib]
    have hsumu : (∑ j, u j)+i = ∑ j, w j := by
      let f : Fin 3 → ℕ := Function.update w p (w p-i)
      have hfun : u = f := by
        funext j
        by_cases hj : j=p
        · subst j
          simpa [f] using hup
        · simpa [f,hj] using huother j hj
      rw [hfun]
      have h := sum_update_balance Finset.univ w p (Finset.mem_univ p) (w p-i)
      change (∑ j, f j)+w p = (∑ j, w j)+(w p-i) at h
      have hpwi : i ≤ w p := hpw
      omega
    have hp01 := hpairsu 0 1 (by decide)
    have hlt : (∑ j, u j)+lam < i+extra := by
      have hu2 := hall 2
      simp only [Fin.sum_univ_three]
      change u 0+u 1+lam < i at hp01
      omega
    have hge : i+extra ≤ (∑ j, u j)+lam := by
      rw [hsumw] at hsumu
      omega
    omega

theorem extra_rho_two_packing (arms : Fin 3 → ℕ) (i extra lam a b : ℕ)
    (hi : 0 < i) (hextra : extra < i) (hlam : lam ≤ 1)
    (harms : ∀ p, i+2 ≤ arms p)
    (hpairsu : ∀ j k : Fin 3, j ≠ k → arms j%i+arms k%i+lam < i)
    (hpairsv : ∀ j k : Fin 3, j ≠ k → arms j%(i+1)+arms k%(i+1)+lam < i+1)
    (hrdef : i+((∑ j, arms j%(i+1))+lam-i) = (∑ j, arms j%(i+1))+lam)
    (hrlarge : extra < (∑ j, arms j%(i+1))+lam-i)
    (hend : a+((∑ j, arms j%(i+1))+lam-i) = i+1+extra)
    (hH : a ≤ (∑ j, arms j/(i+1))+1)
    (hbudget : a+b ≤ (∑ j, arms j/(i+1))+1)
    (htest5 : ((∑ p, arms p%(i+1))+lam)/(i+1) = 1 →
      2*i ≤ (∑ p, arms p/(i+1))+(∑ p, arms p%(i+1))+lam →
      ∃ p, ((∑ p, arms p%(i+1))+lam)%(i+1) < arms p%(i+1) ∧
        i+1 ≤ arms p/i+arms p%(i+1)) :
    ∃ q : Fin 3, ∃ small large : Fin 3 → ℕ,
      (∑ j, small j) = a ∧ (∑ j, large j) = b ∧
      ∀ j, small j*i+large j*(i+1) ≤ reducedArm arms q extra j := by
  have hrpos : 0 < (∑ j, arms j%(i+1))+lam-i := by omega
  have hsum : 2*i ≤ (∑ j, arms j/(i+1))+(∑ j, arms j%(i+1))+lam := by omega
  have hprior := prior_carry_from_test5 arms i lam hi (hpairsv 0 1 (by decide)) htest5
  obtain ⟨p,hpv,hpw⟩ := hprior hrpos hsum
  have hselect := rho_two_selection arms i extra lam a p hi hextra hlam hpairsu hpairsv
    hrdef hrlarge hend hH hpv hpw
  rcases hselect with ⟨q,hqp,hres⟩ | hself | ⟨q,hqp,hwq,hwrap,hcost⟩
  · refine ⟨q,?_⟩
    have hpq : p ≠ q := Ne.symm hqp
    apply extra_one_carry_no_loss_packing arms p q i extra a b hi hpq hres hpw
      (by omega) hbudget
  · refine ⟨p,?_⟩
    have hres : extra ≤ arms p%(i+1) := by omega
    have hmin : (i+1)-(arms p%(i+1)-extra) ≤ a := by omega
    exact extra_one_carry_same_arm_packing arms p i extra a b hi hres hself hmin hbudget
  · refine ⟨q,?_⟩
    have hpq : p ≠ q := Ne.symm hqp
    have hcap : extra ≤ arms q := by have h := harms q; omega
    exact extra_two_carry_wrap_packing arms p q i extra a b hi (by omega) hpq hcap hwrap hwq hpw hcost hbudget

theorem extra_rho_two_partition {q : ℕ} (arms : Fin 3 → ℕ)
    (sizes : Fin (q+2) → ℕ) (i extra lam a b center : ℕ)
    (hi : 0 < i) (hextra0 : 0 < extra) (hextra : extra < i) (hlam : lam ≤ 1)
    (harms : ∀ p, i+2 ≤ arms p)
    (hpairsu : ∀ j k : Fin 3, j ≠ k → arms j%i+arms k%i+lam < i)
    (hpairsv : ∀ j k : Fin 3, j ≠ k → arms j%(i+1)+arms k%(i+1)+lam < i+1)
    (hrdef : i+((∑ j, arms j%(i+1))+lam-i) = (∑ j, arms j%(i+1))+lam)
    (hrlarge : extra < (∑ j, arms j%(i+1))+lam-i)
    (hend : a+((∑ j, arms j%(i+1))+lam-i) = i+1+extra)
    (hH : a ≤ (∑ j, arms j/(i+1))+1)
    (hbudget : a+b ≤ (∑ j, arms j/(i+1))+1)
    (htest5 : ((∑ p, arms p%(i+1))+lam)/(i+1) = 1 →
      2*i ≤ (∑ p, arms p/(i+1))+(∑ p, arms p%(i+1))+lam →
      ∃ p, ((∑ p, arms p%(i+1))+lam)%(i+1) < arms p%(i+1) ∧
        i+1 ≤ arms p/i+arms p%(i+1))
    (hcenter : sizes 0 = center) (hextrasize : sizes 1 = extra)
    (hsmall : Nat.card {k : Fin q // sizes k.succ.succ = i} = a)
    (hlarge : Nat.card {k : Fin q // sizes k.succ.succ = i+1} = b)
    (hvalues : ∀ k : Fin q, sizes k.succ.succ = i ∨ sizes k.succ.succ = i+1)
    (htotal : center+extra+a*i+b*(i+1) = 1+∑ j, arms j) : Partitionable arms sizes := by
  obtain ⟨p,small,large,ha,hb,hfit⟩ := extra_rho_two_packing arms i extra lam a b hi hextra hlam
    harms hpairsu hpairsv hrdef hrlarge hend hH hbudget htest5
  have hcap : extra ≤ arms p := by have h := harms p; omega
  apply extra_partition_from_reduced_packing arms sizes i extra a b center p hi hextra0 hcap
    hcenter hextrasize hsmall hlarge hvalues htotal
  refine ⟨small,large,ha,hb,?_⟩
  intro j
  have h := hfit j
  by_cases hj : j=p
  · subst j
    simpa [reducedArm] using h
  · simpa [reducedArm,hj] using h

end Hornak
-- ==== END HornakRhoTwo ====

-- ==== BEGIN HornakReservedArm ====

/-! Reserve one entire arm for the central connected piece. -/
namespace Hornak

theorem extra_partition_with_reserved_arm {m q : ℕ} (arms : Fin m → ℕ)
    (sizes : Fin (q+2) → ℕ) (i extra a b center leaf : ℕ) (p : Fin m)
    (hi : 0 < i) (hextra : 0 < extra) (hcap : extra ≤ arms p)
    (hcenter : sizes 0 = center) (hextrasize : sizes 1 = extra)
    (hsmall : Nat.card {k : Fin q // sizes k.succ.succ = i} = a)
    (hlarge : Nat.card {k : Fin q // sizes k.succ.succ = i+1} = b)
    (hvalues : ∀ k : Fin q, sizes k.succ.succ = i ∨ sizes k.succ.succ = i+1)
    (htotal : center+extra+a*i+b*(i+1) = 1+leaf+∑ j, arms j)
    (hfeasible : ∃ small large : Fin m → ℕ,
      (∑ j, small j) = a ∧ (∑ j, large j) = b ∧
      ∀ j, small j*i+large j*(i+1) ≤ reducedArm arms p extra j) :
    Partitionable (Fin.cases leaf arms) sizes := by
  classical
  let allArms : Fin (m+1) → ℕ := Fin.cases leaf arms
  change Partitionable allArms sizes
  have hp : extra ≤ allArms p.succ := by simpa [allArms] using hcap
  have ht : center+extra+a*i+b*(i+1) = 1+∑ j, allArms j := by
    simpa [allArms, Fin.sum_univ_succ, Nat.add_assoc] using htotal
  apply extra_partition_from_reduced_packing allArms sizes i extra a b center p.succ
    hi hextra hp hcenter hextrasize hsmall hlarge hvalues ht
  obtain ⟨small,large,ha,hb,hfit⟩ := hfeasible
  refine ⟨Fin.cases 0 small,Fin.cases 0 large,?_,?_,?_⟩
  · simpa [Fin.sum_univ_succ] using ha
  · simpa [Fin.sum_univ_succ] using hb
  · intro j
    cases j using Fin.cases with
    | zero => simp
    | succ j =>
      change small j*i+large j*(i+1) ≤ arms j-(if j.succ=p.succ then extra else 0)
      have h := hfit j
      by_cases hj : j=p
      · subst j
        simpa [reducedArm] using h
      · simpa [reducedArm,hj] using h

theorem extra_rho_one_packing (arms : Fin 3 → ℕ) (i extra lam a b : ℕ)
    (hi : 0 < i) (hextra : extra < i) (harms : ∀ p, i+2 ≤ arms p)
    (hpairs : ∀ p q : Fin 3, p ≠ q → arms p%i+arms q%i+lam < i)
    (hpairj : arms 0%(i+1)+arms 1%(i+1)+lam < i+1)
    (hend : a+(∑ p, arms p%(i+1))+lam = i+extra)
    (hbudget : a+b ≤ ∑ p, arms p/(i+1))
    (htest5 : ((∑ p, arms p%(i+1))+lam)/(i+1) = 1 →
      2*i ≤ (∑ p, arms p/(i+1))+(∑ p, arms p%(i+1))+lam →
      ∃ p, ((∑ p, arms p%(i+1))+lam)%(i+1) < arms p%(i+1) ∧
        i+1 ≤ arms p/i+arms p%(i+1)) :
    ∃ p : Fin 3, ∃ small large : Fin 3 → ℕ,
      (∑ j, small j) = a ∧ (∑ j, large j) = b ∧
      ∀ j, small j*i+large j*(i+1) ≤ reducedArm arms p extra j := by
  by_cases h : ∃ p : Fin 3, extra ≤ arms p%(i+1)
  · obtain ⟨p,hres⟩ := h
    exact ⟨p,extra_no_loss_packing arms p i extra a b hi hres hbudget⟩
  · have hv : ∀ p : Fin 3, arms p%(i+1) < extra := by
      intro p
      by_contra hn
      exact h ⟨p,by omega⟩
    have hH : a ≤ ∑ p, arms p/(i+1) := by omega
    have hprior := prior_carry_from_test5 arms i lam hi hpairj htest5
    obtain ⟨p,hw,hmin⟩ := choose_wrapped_arm arms i extra lam a hi hextra hv hpairs hend hH hprior
    have hcap : extra ≤ arms p := by have h := harms p; omega
    exact ⟨p,extra_wrapped_packing arms p i extra a b hi (by omega) hcap (hv p) hw hmin hbudget⟩

theorem rho_one_reserved_partition {q : ℕ} (arms : Fin 3 → ℕ)
    (sizes : Fin (q+2) → ℕ) (i extra lam a b center leaf : ℕ)
    (hi : 0 < i) (hextra0 : 0 < extra) (hextra : extra < i)
    (harms : ∀ p, i+2 ≤ arms p)
    (hpairs : ∀ p q : Fin 3, p ≠ q → arms p%i+arms q%i+lam < i)
    (hpairj : arms 0%(i+1)+arms 1%(i+1)+lam < i+1)
    (hend : a+(∑ p, arms p%(i+1))+lam = i+extra)
    (hbudget : a+b ≤ ∑ p, arms p/(i+1))
    (htest5 : ((∑ p, arms p%(i+1))+lam)/(i+1) = 1 →
      2*i ≤ (∑ p, arms p/(i+1))+(∑ p, arms p%(i+1))+lam →
      ∃ p, ((∑ p, arms p%(i+1))+lam)%(i+1) < arms p%(i+1) ∧
        i+1 ≤ arms p/i+arms p%(i+1))
    (hcenter : sizes 0 = center) (hextrasize : sizes 1 = extra)
    (hsmall : Nat.card {k : Fin q // sizes k.succ.succ = i} = a)
    (hlarge : Nat.card {k : Fin q // sizes k.succ.succ = i+1} = b)
    (hvalues : ∀ k : Fin q, sizes k.succ.succ = i ∨ sizes k.succ.succ = i+1)
    (htotal : center+extra+a*i+b*(i+1) = 1+leaf+∑ j, arms j) :
    Partitionable (Fin.cases leaf arms) sizes := by
  obtain ⟨p,hpack⟩ := extra_rho_one_packing arms i extra lam a b hi hextra harms hpairs
    hpairj hend hbudget htest5
  have hcap : extra ≤ arms p := by have h := harms p; omega
  exact extra_partition_with_reserved_arm arms sizes i extra a b center leaf p hi hextra0 hcap
    hcenter hextrasize hsmall hlarge hvalues htotal hpack

theorem rho_two_reserved_partition {q : ℕ} (arms : Fin 3 → ℕ)
    (sizes : Fin (q+2) → ℕ) (i extra lam a b center leaf : ℕ)
    (hi : 0 < i) (hextra0 : 0 < extra) (hextra : extra < i) (hlam : lam ≤ 1)
    (harms : ∀ p, i+2 ≤ arms p)
    (hpairsu : ∀ j k : Fin 3, j ≠ k → arms j%i+arms k%i+lam < i)
    (hpairsv : ∀ j k : Fin 3, j ≠ k → arms j%(i+1)+arms k%(i+1)+lam < i+1)
    (hrdef : i+((∑ j, arms j%(i+1))+lam-i) = (∑ j, arms j%(i+1))+lam)
    (hrlarge : extra < (∑ j, arms j%(i+1))+lam-i)
    (hend : a+((∑ j, arms j%(i+1))+lam-i) = i+1+extra)
    (hH : a ≤ (∑ j, arms j/(i+1))+1)
    (hbudget : a+b ≤ (∑ j, arms j/(i+1))+1)
    (htest5 : ((∑ p, arms p%(i+1))+lam)/(i+1) = 1 →
      2*i ≤ (∑ p, arms p/(i+1))+(∑ p, arms p%(i+1))+lam →
      ∃ p, ((∑ p, arms p%(i+1))+lam)%(i+1) < arms p%(i+1) ∧
        i+1 ≤ arms p/i+arms p%(i+1))
    (hcenter : sizes 0 = center) (hextrasize : sizes 1 = extra)
    (hsmall : Nat.card {k : Fin q // sizes k.succ.succ = i} = a)
    (hlarge : Nat.card {k : Fin q // sizes k.succ.succ = i+1} = b)
    (hvalues : ∀ k : Fin q, sizes k.succ.succ = i ∨ sizes k.succ.succ = i+1)
    (htotal : center+extra+a*i+b*(i+1) = 1+leaf+∑ j, arms j) :
    Partitionable (Fin.cases leaf arms) sizes := by
  obtain ⟨p,hpack⟩ := extra_rho_two_packing arms i extra lam a b hi hextra hlam harms hpairsu hpairsv
    hrdef hrlarge hend hH hbudget htest5
  have hcap : extra ≤ arms p := by have h := harms p; omega
  exact extra_partition_with_reserved_arm arms sizes i extra a b center leaf p hi hextra0 hcap
    hcenter hextrasize hsmall hlarge hvalues htotal hpack

theorem rho_zero_reserved_partition {m q : ℕ} (arms : Fin m → ℕ)
    (sizes : Fin (q+2) → ℕ) (i extra a b center leaf : ℕ) (p : Fin m)
    (hi : 0 < i) (hextra : 0 < extra) (he : extra ≤ i+1) (hcap : extra ≤ arms p)
    (hbudget : a+b+1 ≤ ∑ j, arms j/(i+1))
    (hcenter : sizes 0 = center) (hextrasize : sizes 1 = extra)
    (hsmall : Nat.card {k : Fin q // sizes k.succ.succ = i} = a)
    (hlarge : Nat.card {k : Fin q // sizes k.succ.succ = i+1} = b)
    (hvalues : ∀ k : Fin q, sizes k.succ.succ = i ∨ sizes k.succ.succ = i+1)
    (htotal : center+extra+a*i+b*(i+1) = 1+leaf+∑ j, arms j) :
    Partitionable (Fin.cases leaf arms) sizes := by
  exact extra_partition_with_reserved_arm arms sizes i extra a b center leaf p hi hextra hcap
    hcenter hextrasize hsmall hlarge hvalues htotal
    (extra_baseline_packing arms p i extra a b hi he hcap hbudget)

end Hornak
-- ==== END HornakReservedArm ====

-- ==== BEGIN HornakLargest ====

/-! Deriving the largest-count exceptional endpoint from any given counts. -/
namespace Hornak

theorem exceptional_endpoint_arithmetic (i extra lam H V a b : ℕ)
    (hi : 0 < i) (hextra : 0 < extra) (he : extra < i)
    (hV : V+lam < 2*(i+1))
    (htotal : (i+1)+extra+a*i+b*(i+1) = 1+lam+H*(i+1)+V) :
    ∃ ae be rho, ae ≤ i ∧ b ≤ be ∧ rho ≤ 2 ∧
      a*i+b*(i+1) = ae*i+be*(i+1) ∧
      ae+V+lam+1 = rho*(i+1)+extra ∧
      ae+be+1 = H+rho := by
  let ae := a%(i+1)
  let be := b+(a/(i+1))*i
  let S := ae+V+lam+1
  have hj : 0 < i+1 := by omega
  have hadiv := Nat.div_add_mod a (i+1)
  have haelt : ae ≤ i := by have h := Nat.mod_lt a hj; dsimp [ae]; omega
  have heq : a*i+b*(i+1) = ae*i+be*(i+1) := by
    dsimp [ae,be]
    nlinarith
  have hbe : b ≤ be := by dsimp [be]; omega
  have htotale : (i+1)+extra+ae*i+be*(i+1) = 1+lam+H*(i+1)+V := by omega
  have hS : S+H*(i+1) = extra+(ae+be+1)*(i+1) := by dsimp [S]; nlinarith
  have hexlt : extra < i+1 := by omega
  have hmod : S%(i+1) = extra := by
    have hm := congrArg (fun n : ℕ => n%(i+1)) hS
    simpa [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_of_lt hexlt] using hm
  have hSge : extra ≤ S := by
    by_contra hn
    have hSlt : S < i+1 := by omega
    rw [Nat.mod_eq_of_lt hSlt] at hmod
    omega
  have hmodeq : Nat.ModEq (i+1) S extra := by
    change S%(i+1) = extra%(i+1)
    simpa [Nat.mod_eq_of_lt hexlt] using hmod
  have hdiff := Nat.ModEq.sub hSge (le_refl extra) hmodeq (Nat.ModEq.refl extra)
  have hdiv : (i+1) ∣ S-extra := by
    apply Nat.dvd_of_mod_eq_zero
    simpa [Nat.ModEq] using hdiff
  obtain ⟨rho,hrho⟩ := hdiv
  have hSsub := Nat.sub_add_cancel hSge
  have hSform : S = rho*(i+1)+extra := by nlinarith
  have hbound : rho ≤ 2 := by
    by_contra hn
    have h3 : 3 ≤ rho := by omega
    dsimp [S] at hSform
    nlinarith only [haelt, hV, hextra, he, h3, hSform]
  refine ⟨ae,be,rho,haelt,hbe,hbound,heq,?_,?_⟩
  · exact hSform
  · have hprod : (H+rho)*(i+1) = (ae+be+1)*(i+1) := by nlinarith only [hS,hSform]
    exact (Nat.eq_of_mul_eq_mul_right hj hprod).symm

/-- Every input count pair has a feasible largest-larger-piece endpoint,
under the stated three-arm residue and fifth-test hypotheses. -/
theorem exceptional_largest_packing (arms : Fin 3 → ℕ) (i extra lam a b : ℕ)
    (hi : 0 < i) (hextra : 0 < extra) (he : extra < i) (hlam : lam ≤ 1)
    (harms : ∀ p, i+2 ≤ arms p)
    (hpairsu : ∀ j k : Fin 3, j ≠ k → arms j%i+arms k%i+lam < i)
    (hpairsv : ∀ j k : Fin 3, j ≠ k → arms j%(i+1)+arms k%(i+1)+lam < i+1)
    (htest5 : ((∑ p, arms p%(i+1))+lam)/(i+1) = 1 →
      2*i ≤ (∑ p, arms p/(i+1))+(∑ p, arms p%(i+1))+lam →
      ∃ p, ((∑ p, arms p%(i+1))+lam)%(i+1) < arms p%(i+1) ∧
        i+1 ≤ arms p/i+arms p%(i+1))
    (htotal : (i+1)+extra+a*i+b*(i+1) = 1+lam+∑ j, arms j) :
    ∃ ae be, ae ≤ i ∧ b ≤ be ∧ a*i+b*(i+1) = ae*i+be*(i+1) ∧
      ∃ p : Fin 3, ∃ small large : Fin 3 → ℕ,
        (∑ j, small j) = ae ∧ (∑ j, large j) = be ∧
        ∀ j, small j*i+large j*(i+1) ≤ reducedArm arms p extra j := by
  let H := ∑ j, arms j/(i+1)
  let V := ∑ j, arms j%(i+1)
  have hV : V+lam < 2*(i+1) := by
    have hp := hpairsv 0 1 (by decide)
    have hv := Nat.mod_lt (arms 2) (by omega : 0 < i+1)
    dsimp [V]
    rw [Fin.sum_univ_three]
    omega
  have hsum := arm_quotient_sum_identity arms (i+1)
  have htotal' : (i+1)+extra+a*i+b*(i+1) = 1+lam+H*(i+1)+V := by
    dsimp [H,V]
    omega
  obtain ⟨ae,be,rho,hae,hbe,hrho,heq,hendpoint,hcounts⟩ :=
    exceptional_endpoint_arithmetic i extra lam H V a b hi hextra he hV htotal'
  refine ⟨ae,be,hae,hbe,heq,?_⟩
  interval_cases rho
  · let p : Fin 3 := 0
    have hcap : extra ≤ arms p := by have h := harms p; omega
    refine ⟨p,?_⟩
    apply extra_baseline_packing arms p i extra ae be hi (by omega) hcap
    dsimp [H] at hcounts
    omega
  · have hend : ae+(∑ p, arms p%(i+1))+lam = i+extra := by dsimp [V] at hendpoint; omega
    have hbudget : ae+be ≤ ∑ p, arms p/(i+1) := by dsimp [H] at hcounts; omega
    exact extra_rho_one_packing arms i extra lam ae be hi he harms hpairsu
      (hpairsv 0 1 (by decide)) hend hbudget htest5
  · have hrdef : i+((∑ j, arms j%(i+1))+lam-i) = (∑ j, arms j%(i+1))+lam := by
      dsimp [V] at hendpoint
      omega
    have hrlarge : extra < (∑ j, arms j%(i+1))+lam-i := by
      dsimp [V] at hendpoint
      omega
    have hend : ae+((∑ j, arms j%(i+1))+lam-i) = i+1+extra := by
      dsimp [V] at hendpoint
      omega
    have hH : ae ≤ (∑ j, arms j/(i+1))+1 := by dsimp [H] at hcounts; omega
    have hbudget : ae+be ≤ (∑ j, arms j/(i+1))+1 := by dsimp [H] at hcounts; omega
    exact extra_rho_two_packing arms i extra lam ae be hi he hlam harms hpairsu hpairsv
      hrdef hrlarge hend hH hbudget htest5

theorem quotient_loses_at_most_one (x d extra : ℕ) (hd : 0 < d)
    (he : extra ≤ d) (hcap : extra ≤ x) : x/d ≤ (x-extra)/d+1 := by
  have hfloor := Nat.div_mul_le_self x d
  have hsub := Nat.sub_add_cancel hcap
  by_cases hz : x/d = 0
  · simp [hz]
  · have hp : 0 < x/d := Nat.pos_of_ne_zero hz
    have hq : x/d-1+1=x/d := by omega
    have hbound : (x/d-1)*d ≤ x-extra := by nlinarith
    have hh := (Nat.le_div_iff_mul_le hd).2 hbound
    omega

theorem reduced_small_sum_lower {m : ℕ} (arms : Fin m → ℕ) (p : Fin m)
    (i extra : ℕ) (hi : 0 < i) (he : extra ≤ i) (hcap : extra ≤ arms p) :
    (∑ j, arms j/i) ≤ (∑ j, reducedArm arms p extra j/i)+1 := by
  classical
  let f : Fin m → ℕ := fun j => arms j/i
  let z := (arms p-extra)/i
  have hz : arms p/i ≤ z+1 := quotient_loses_at_most_one (arms p) i extra hi he hcap
  have hfun : (fun j => reducedArm arms p extra j/i) = Function.update f p z := by
    funext j
    by_cases h : j=p
    · subst j
      simp [reducedArm, f, z]
    · simp [reducedArm, f, z, h]
  rw [hfun]
  change (∑ j, arms j/i) ≤ (∑ j, Function.update f p z j)+1
  have hsum := sum_update_balance Finset.univ f p (Finset.mem_univ p) z
  change (∑ j, Function.update f p z j)+arms p/i = (∑ j, arms j/i)+z at hsum
  omega

/-- All count pairs with one unit of small-quotient slack transfer from the
largest endpoint, regardless of which arm that endpoint selects. -/
theorem exceptional_positive_budget_packing (arms : Fin 3 → ℕ) (i extra lam a b : ℕ)
    (hi : 0 < i) (hextra : 0 < extra) (he : extra < i) (hlam : lam ≤ 1)
    (harms : ∀ p, i+2 ≤ arms p)
    (hpairsu : ∀ j k : Fin 3, j ≠ k → arms j%i+arms k%i+lam < i)
    (hpairsv : ∀ j k : Fin 3, j ≠ k → arms j%(i+1)+arms k%(i+1)+lam < i+1)
    (htest5 : ((∑ p, arms p%(i+1))+lam)/(i+1) = 1 →
      2*i ≤ (∑ p, arms p/(i+1))+(∑ p, arms p%(i+1))+lam →
      ∃ p, ((∑ p, arms p%(i+1))+lam)%(i+1) < arms p%(i+1) ∧
        i+1 ≤ arms p/i+arms p%(i+1))
    (htotal : (i+1)+extra+a*i+b*(i+1) = 1+lam+∑ j, arms j)
    (hslack : a+b+1 ≤ ∑ j, arms j/i) :
    ∃ p : Fin 3, ∃ small large : Fin 3 → ℕ,
      (∑ j, small j) = a ∧ (∑ j, large j) = b ∧
      ∀ j, small j*i+large j*(i+1) ≤ reducedArm arms p extra j := by
  obtain ⟨ae,be,hae,hbe,heq,p,small,large,hs,hl,hfit⟩ :=
    exceptional_largest_packing arms i extra lam a b hi hextra he hlam harms hpairsu hpairsv htest5 htotal
  have hcap : extra ≤ arms p := by have h := harms p; omega
  have hq := reduced_small_sum_lower arms p i extra hi (by omega) hcap
  have hb : a+b ≤ ∑ j, reducedArm arms p extra j/i := by omega
  have hbudget : a+b+((∑ j, reducedArm arms p extra j/i)-(a+b)) =
      ∑ j, reducedArm arms p extra j/i := by omega
  refine ⟨p,?_⟩
  exact transfer_equal_total (reducedArm arms p extra) i a b ae be _ hi hbe heq hbudget
    ⟨small,large,hs,hl,hfit⟩

end Hornak
-- ==== END HornakLargest ====

-- ==== BEGIN HornakZero ====

/-! The zero-carry packing criterion for exceptional central pieces. -/
namespace Hornak

theorem zero_budget_packing_iff {m : ℕ} (capacity : Fin m → ℕ) (i a b : ℕ)
    (hi : 0 < i) (hbudget : a+b = ∑ j, capacity j/i) :
    (∃ small large : Fin m → ℕ,
      (∑ j, small j) = a ∧ (∑ j, large j) = b ∧
      ∀ j, small j*i+large j*(i+1) ≤ capacity j) ↔
    b ≤ ∑ j, min (capacity j/(i+1)) (capacity j%i) := by
  classical
  have hequiv : b ≤ maxLarge capacity i 0 ↔
      b ≤ ∑ j, min (capacity j/(i+1)) (capacity j%i) := by
    constructor
    · intro hb
      obtain ⟨large,hs,hfit,hcost⟩ := (large_packing_iff capacity i 0 b hi).2 hb
      rw [← hs]
      apply Finset.sum_le_sum
      intro j _
      have hz : carryCost i (capacity j%i) (large j) = 0 := by
        have h := Finset.single_le_sum (fun k _ => Nat.zero_le (carryCost i (capacity k%i) (large k))) (Finset.mem_univ j)
        omega
      have h := (armAllowance_iff (capacity j) i (large j) 0 hi).2 ⟨hfit j, by omega⟩
      simpa [armAllowance] using h
    · intro hb
      obtain ⟨large,hlarge,hs⟩ := allocate Finset.univ
        (fun j => min (capacity j/(i+1)) (capacity j%i)) b hb
      apply (large_packing_iff capacity i 0 b hi).1
      refine ⟨large,hs,?_,?_⟩
      · intro j
        have h := hlarge j (Finset.mem_univ j)
        have h' : large j ≤ armAllowance (capacity j) i 0 := by simpa [armAllowance] using h
        exact ((armAllowance_iff _ _ _ _ hi).1 h').1
      · apply le_of_eq
        apply Finset.sum_eq_zero
        intro j _
        have h := hlarge j (Finset.mem_univ j)
        have h' : large j ≤ armAllowance (capacity j) i 0 := by simpa [armAllowance] using h
        have hh := ((armAllowance_iff _ _ _ _ hi).1 h').2
        omega
  have hbudget' : a+b+0 = ∑ j, capacity j/i := by simpa using hbudget
  exact (two_size_packing_iff capacity i a b 0 hi hbudget').trans hequiv

/-- Only arms whose consecutive quotients coincide can lose zero-cost
larger-piece capacity, and their loss is bounded by the larger residue. -/
theorem zero_budget_arm_deficit (x i : ℕ) (hi : 0 < i) :
    x%i ≤ min (x/(i+1)) (x%i) +
      if x/i = x/(i+1) then x%(i+1) else 0 := by
  have h := residue_decomposition x i hi
  dsimp only at h
  have hmod := Nat.mod_lt x (by omega : 0 < i+1)
  have horder := consecutive_quotient_order x i hi
  by_cases heq : x/i = x/(i+1)
  · simp only [heq, ↓reduceIte]
    have hh : x/(i+1)+x%(i+1) = x%i := by
      rw [heq, Nat.sub_self, Nat.mul_zero, Nat.zero_add] at h
      exact h.2
    omega
  · simp only [heq, ↓reduceIte, add_zero]
    have hpos : 1 ≤ x/i-x/(i+1) := by omega
    have hbound : x%i ≤ x/(i+1) := by nlinarith [h.2]
    exact (Nat.min_eq_right hbound).symm.le

/-- A bound on the residues of equal-quotient arms suffices at zero budget. -/
theorem zero_budget_packing_of_deficit {m : ℕ} (capacity : Fin m → ℕ)
    (i a b lam : ℕ) (hi : 0 < i)
    (hbudget : a+b = ∑ j, capacity j/i)
    (hresidue : (∑ j, capacity j%i)+lam = b+i)
    (hdeficit : (∑ j, if capacity j/i = capacity j/(i+1)
      then capacity j%(i+1) else 0)+lam ≤ i) :
    ∃ small large : Fin m → ℕ,
      (∑ j, small j) = a ∧ (∑ j, large j) = b ∧
      ∀ j, small j*i+large j*(i+1) ≤ capacity j := by
  apply (zero_budget_packing_iff capacity i a b hi hbudget).2
  have hsum : (∑ j, capacity j%i) ≤
      (∑ j, min (capacity j/(i+1)) (capacity j%i)) +
      (∑ j, if capacity j/i = capacity j/(i+1) then capacity j%(i+1) else 0) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun j _ => zero_budget_arm_deficit (capacity j) i hi)
  omega

/-- If at most one arm has equal consecutive quotients, its residue alone
fits in the available zero-budget deficit. -/
theorem three_arm_deficit_of_two_positive (capacity : Fin 3 → ℕ) (i lam : ℕ)
    (hi : 0 < i) (hlam : lam ≤ 1)
    (htwo : ∀ j k : Fin 3, j ≠ k →
      capacity j/i ≠ capacity j/(i+1) ∨ capacity k/i ≠ capacity k/(i+1)) :
    (∑ j, if capacity j/i = capacity j/(i+1)
      then capacity j%(i+1) else 0)+lam ≤ i := by
  have h01 := htwo 0 1 (by decide)
  have h02 := htwo 0 2 (by decide)
  have h12 := htwo 1 2 (by decide)
  have h0 := Nat.mod_lt (capacity 0) (by omega : 0 < i+1)
  have h1 := Nat.mod_lt (capacity 1) (by omega : 0 < i+1)
  have h2 := Nat.mod_lt (capacity 2) (by omega : 0 < i+1)
  have hv : ∀ j, capacity j/i = capacity j/(i+1) → capacity j%(i+1) < i := by
    intro j heq
    have h := residue_decomposition (capacity j) i hi
    dsimp only at h
    simp only [heq, Nat.sub_self, Nat.mul_zero, Nat.zero_add] at h
    have hm := Nat.mod_lt (capacity j) hi
    have hh : capacity j%(i+1) ≤ capacity j%i := by
      rw [← h.2]
      exact Nat.le_add_left _ _
    exact lt_of_le_of_lt hh hm
  by_cases e0 : capacity 0/i = capacity 0/(i+1) <;>
    by_cases e1 : capacity 1/i = capacity 1/(i+1) <;>
    by_cases e2 : capacity 2/i = capacity 2/(i+1) <;>
    simp only [Fin.sum_univ_three, e0, e1, e2, ite_true, ite_false]
  all_goals first
    | have hx := hv 0 (by assumption); omega
    | have hx := hv 1 (by assumption); omega
    | have hx := hv 2 (by assumption); omega
    | omega

/-- Reserving fewer vertices than the small residue leaves its quotient
unchanged and cannot create a new equal-quotient arm. -/
theorem reserve_preserves_small_quotient (x i extra : ℕ) (hi : 0 < i)
    (hrem : extra ≤ x%i) : (x-extra)/i = x/i := by
  have hmod := Nat.mod_lt x hi
  have hdiv := Nat.div_add_mod x i
  have hx : extra ≤ x := by omega
  have hremainder : x = (x/i)*i+x%i := by nlinarith
  have hsub : x-extra = (x/i)*i+(x%i-extra) := by omega
  rw [hsub, Nat.mul_comm (x/i) i, Nat.mul_add_div, Nat.div_eq_of_lt (by omega : x%i-extra < i), add_zero]
  exact hi

/-- Two already-positive quotient gaps remain positive after reserving a
piece in an arm whose small residue is large enough. -/
theorem reserve_preserves_two_positive (arms : Fin 3 → ℕ) (p : Fin 3)
    (i extra : ℕ) (hi : 0 < i) (hrem : extra ≤ arms p%i)
    (htwo : ∀ j k : Fin 3, j ≠ k →
      arms j/i ≠ arms j/(i+1) ∨ arms k/i ≠ arms k/(i+1)) :
    ∀ j k : Fin 3, j ≠ k →
      reducedArm arms p extra j/i ≠ reducedArm arms p extra j/(i+1) ∨
      reducedArm arms p extra k/i ≠ reducedArm arms p extra k/(i+1) := by
  have hkeep : ∀ j, arms j/i ≠ arms j/(i+1) →
      reducedArm arms p extra j/i ≠ reducedArm arms p extra j/(i+1) := by
    intro j hj
    by_cases hp : j=p
    · subst j
      have hq := reserve_preserves_small_quotient (arms p) i extra hi hrem
      have hsmall := consecutive_quotient_order (arms p) i hi
      have hlarge : (arms p-extra)/(i+1) ≤ arms p/(i+1) := Nat.div_le_div_right (Nat.sub_le _ _)
      simp only [reducedArm, Function.update_self, hq]
      omega
    · simpa [reducedArm, Function.update_of_ne hp] using hj
  intro j k hjk
  rcases htwo j k hjk with h | h
  · exact Or.inl (hkeep j h)
  · exact Or.inr (hkeep k h)

theorem reserve_small_residue (x i extra : ℕ) (hi : 0 < i)
    (hrem : extra ≤ x%i) : (x-extra)%i+extra = x%i := by
  have hmod := Nat.mod_lt x hi
  have hdiv := Nat.div_add_mod x i
  have hsub : x-extra = i*(x/i)+(x%i-extra) := by omega
  rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : x%i-extra < i)]
  omega

theorem reserve_small_sums {m : ℕ} (arms : Fin m → ℕ) (p : Fin m)
    (i extra : ℕ) (hi : 0 < i) (hrem : extra ≤ arms p%i) :
    (∑ j, reducedArm arms p extra j/i) = ∑ j, arms j/i ∧
    (∑ j, reducedArm arms p extra j%i)+extra = ∑ j, arms j%i := by
  classical
  have hq := reserve_preserves_small_quotient (arms p) i extra hi hrem
  have hu := reserve_small_residue (arms p) i extra hi hrem
  have hfunq : (fun j => reducedArm arms p extra j/i) = fun j => arms j/i := by
    funext j
    by_cases hp : j=p
    · subst j
      simpa [reducedArm] using hq
    · simp [reducedArm, Function.update_of_ne hp]
  have hfunu : (fun j => reducedArm arms p extra j%i) =
      Function.update (fun j => arms j%i) p ((arms p-extra)%i) := by
    funext j
    by_cases hp : j=p
    · subst j
      simp [reducedArm]
    · simp [reducedArm, hp]
  constructor
  · rw [hfunq]
  · rw [hfunu]
    change (∑ j, Function.update (fun j => arms j%i) p ((arms p-extra)%i) j)+extra = ∑ j, arms j%i
    have hs := sum_update_balance Finset.univ (fun j => arms j%i) p
      (Finset.mem_univ p) ((arms p-extra)%i)
    change (∑ j, Function.update (fun j => arms j%i) p ((arms p-extra)%i) j)+arms p%i =
      (∑ j, arms j%i)+(arms p-extra)%i at hs
    omega

/-- Zero-budget exceptional packing when two original arms have positive
quotient gaps and the selected arm has sufficient small residue. -/
theorem exceptional_zero_two_positive (arms : Fin 3 → ℕ) (p : Fin 3)
    (i extra lam a b : ℕ) (hi : 0 < i) (hlam : lam ≤ 1)
    (hrem : extra ≤ arms p%i)
    (htwo : ∀ j k : Fin 3, j ≠ k →
      arms j/i ≠ arms j/(i+1) ∨ arms k/i ≠ arms k/(i+1))
    (hbudget : a+b = ∑ j, arms j/i)
    (hresidue : (∑ j, arms j%i)+lam = b+i+extra) :
    ∃ small large : Fin 3 → ℕ,
      (∑ j, small j) = a ∧ (∑ j, large j) = b ∧
      ∀ j, small j*i+large j*(i+1) ≤ reducedArm arms p extra j := by
  have hs := reserve_small_sums arms p i extra hi hrem
  have hp := reserve_preserves_two_positive arms p i extra hi hrem htwo
  apply zero_budget_packing_of_deficit (reducedArm arms p extra) i a b lam hi
  · omega
  · omega
  · exact three_arm_deficit_of_two_positive (reducedArm arms p extra) i lam hi hlam hp

/-- In the zero-slack regime, the total equation and pairwise residue
bounds force every arm to have room in its small residue for the extra piece. -/
theorem exceptional_zero_residue_bounds (arms : Fin 3 → ℕ) (i extra lam a b : ℕ)
    (_hi : 0 < i)
    (hpairsu : ∀ j k : Fin 3, j ≠ k → arms j%i+arms k%i+lam < i)
    (htotal : (i+1)+extra+a*i+b*(i+1) = 1+lam+∑ j, arms j)
    (hbudget : a+b = ∑ j, arms j/i) :
    (∑ j, arms j%i)+lam = b+i+extra ∧ ∀ p, extra < arms p%i := by
  have hsum := arm_quotient_sum_identity arms i
  have heq : (∑ j, arms j%i)+lam = b+i+extra := by
    rw [← hbudget] at hsum
    nlinarith
  refine ⟨heq,?_⟩
  intro p
  fin_cases p
  · change extra < arms 0%i
    have h := hpairsu 1 2 (by decide)
    rw [Fin.sum_univ_three] at heq
    omega
  · change extra < arms 1%i
    have h := hpairsu 0 2 (by decide)
    rw [Fin.sum_univ_three] at heq
    omega
  · change extra < arms 2%i
    have h := hpairsu 0 1 (by decide)
    rw [Fin.sum_univ_three] at heq
    omega

/-- The two-positive-gap branch follows directly from the original total
and pairwise residue test, with no separately supplied endpoint equations. -/
theorem exceptional_zero_two_positive_from_tests (arms : Fin 3 → ℕ)
    (i extra lam a b : ℕ) (hi : 0 < i) (hlam : lam ≤ 1)
    (hpairsu : ∀ j k : Fin 3, j ≠ k → arms j%i+arms k%i+lam < i)
    (htwo : ∀ j k : Fin 3, j ≠ k →
      arms j/i ≠ arms j/(i+1) ∨ arms k/i ≠ arms k/(i+1))
    (htotal : (i+1)+extra+a*i+b*(i+1) = 1+lam+∑ j, arms j)
    (hbudget : a+b = ∑ j, arms j/i) :
    ∃ p : Fin 3, ∃ small large : Fin 3 → ℕ,
      (∑ j, small j) = a ∧ (∑ j, large j) = b ∧
      ∀ j, small j*i+large j*(i+1) ≤ reducedArm arms p extra j := by
  obtain ⟨hres,hrem⟩ := exceptional_zero_residue_bounds arms i extra lam a b hi hpairsu htotal hbudget
  refine ⟨0,?_⟩
  exact exceptional_zero_two_positive arms 0 i extra lam a b hi hlam (by have h := hrem 0; omega)
    htwo hbudget hres

/-- If a reserved arm still has equal quotients, it had equal quotients
before reservation and its large residue has not increased. -/
theorem reserve_equal_gap_residue_le (x i extra : ℕ) (hi : 0 < i)
    (hrem : extra ≤ x%i)
    (heq : (x-extra)/i = (x-extra)/(i+1)) :
    x/i = x/(i+1) ∧ (x-extra)%(i+1) ≤ x%(i+1) := by
  have hq := reserve_preserves_small_quotient x i extra hi hrem
  have horder := consecutive_quotient_order x i hi
  have hmono : (x-extra)/(i+1) ≤ x/(i+1) := Nat.div_le_div_right (Nat.sub_le _ _)
  have heq0 : x/i = x/(i+1) := by omega
  have hh : (x-extra)/(i+1) = x/(i+1) := by omega
  have hdiv0 := Nat.div_add_mod x (i+1)
  have hdiv1 := Nat.div_add_mod (x-extra) (i+1)
  have hcap : extra ≤ x := by have h := Nat.mod_le x i; omega
  have hsub := Nat.sub_add_cancel hcap
  constructor
  · exact heq0
  · rw [hh] at hdiv1
    omega

/-- Reservation cannot increase the total zero-gap residue deficit. -/
theorem reserve_deficit_le {m : ℕ} (arms : Fin m → ℕ) (p : Fin m)
    (i extra : ℕ) (hi : 0 < i) (hrem : extra ≤ arms p%i) :
    (∑ j, if reducedArm arms p extra j/i = reducedArm arms p extra j/(i+1)
      then reducedArm arms p extra j%(i+1) else 0) ≤
    (∑ j, if arms j/i = arms j/(i+1) then arms j%(i+1) else 0) := by
  apply Finset.sum_le_sum
  intro j _
  by_cases hp : j=p
  · subst j
    simp only [reducedArm, Function.update_self]
    by_cases heq : (arms p-extra)/i = (arms p-extra)/(i+1)
    · obtain ⟨hprev,hres⟩ := reserve_equal_gap_residue_le (arms p) i extra hi hrem heq
      simp [heq,hprev,hres]
    · simp [heq]
  · simp [reducedArm, Function.update_of_ne hp]

/-- Any original zero-gap deficit bound survives reservation and yields a
zero-budget exceptional packing. -/
theorem exceptional_zero_of_original_deficit (arms : Fin 3 → ℕ) (p : Fin 3)
    (i extra lam a b : ℕ) (hi : 0 < i) (hrem : extra ≤ arms p%i)
    (hbudget : a+b = ∑ j, arms j/i)
    (hresidue : (∑ j, arms j%i)+lam = b+i+extra)
    (hdeficit : (∑ j, if arms j/i = arms j/(i+1)
      then arms j%(i+1) else 0)+lam ≤ i) :
    ∃ small large : Fin 3 → ℕ,
      (∑ j, small j) = a ∧ (∑ j, large j) = b ∧
      ∀ j, small j*i+large j*(i+1) ≤ reducedArm arms p extra j := by
  have hs := reserve_small_sums arms p i extra hi hrem
  have hd := reserve_deficit_le arms p i extra hi hrem
  apply zero_budget_packing_of_deficit (reducedArm arms p extra) i a b lam hi
  · omega
  · omega
  · omega

end Hornak
-- ==== END HornakZero ====

-- ==== BEGIN HornakOne ====

namespace Hornak

/-- A positive-gap arm contributes no deficit; a bound on the other two
large residues controls the whole three-arm deficit. -/
theorem three_arm_deficit_of_one_positive (arms : Fin 3 → ℕ) (p : Fin 3)
    (i lam : ℕ) (hp : arms p/i ≠ arms p/(i+1))
    (hother : ∀ j k : Fin 3, j ≠ p → k ≠ p → j ≠ k →
      arms j%(i+1)+arms k%(i+1)+lam ≤ i) :
    (∑ j, if arms j/i = arms j/(i+1) then arms j%(i+1) else 0)+lam ≤ i := by
  fin_cases p
  · have hh := hother 1 2 (by decide) (by decide) (by decide)
    simp only [Fin.sum_univ_three] at ⊢
    have hp' : arms 0/i ≠ arms 0/(i+1) := by simpa using hp
    simp only [hp', ite_false]
    split_ifs <;> omega
  · have hh := hother 0 2 (by decide) (by decide) (by decide)
    simp only [Fin.sum_univ_three] at ⊢
    have hp' : arms 1/i ≠ arms 1/(i+1) := by simpa using hp
    simp only [hp', ite_false]
    split_ifs <;> omega
  · have hh := hother 0 1 (by decide) (by decide) (by decide)
    simp only [Fin.sum_univ_three] at ⊢
    have hp' : arms 2/i ≠ arms 2/(i+1) := by simpa using hp
    simp only [hp', ite_false]
    split_ifs <;> omega


theorem residue_gap_lower (x i : ℕ) (hi : 0 < i) :
    x%i ≤ x/(i+1)+x%(i+1) ∧
    (x/i ≠ x/(i+1) → i+x%i ≤ x/(i+1)+x%(i+1)) := by
  have h := (residue_decomposition x i hi).2
  have horder := consecutive_quotient_order x i hi
  constructor
  · nlinarith
  · intro hn
    have hp : 1 ≤ x/i-x/(i+1) := by omega
    nlinarith

theorem one_gap_sum_lower (arms : Fin 3 → ℕ) (p : Fin 3) (i : ℕ)
    (hi : 0 < i) (hp : arms p/i ≠ arms p/(i+1)) :
    i+(∑ j, arms j%i) ≤ (∑ j, arms j/(i+1))+(∑ j, arms j%(i+1)) := by
  have h0 := residue_gap_lower (arms 0) i hi
  have h1 := residue_gap_lower (arms 1) i hi
  have h2 := residue_gap_lower (arms 2) i hi
  fin_cases p
  · have hp' : arms 0/i ≠ arms 0/(i+1) := by simpa using hp
    have hh := h0.2 hp'
    simp only [Fin.sum_univ_three]
    omega
  · have hp' : arms 1/i ≠ arms 1/(i+1) := by simpa using hp
    have hh := h1.2 hp'
    simp only [Fin.sum_univ_three]
    omega
  · have hp' : arms 2/i ≠ arms 2/(i+1) := by simpa using hp
    have hh := h2.2 hp'
    simp only [Fin.sum_univ_three]
    omega

/-- Under the fifth test, the two arms other than a unique positive-gap
arm have total larger residue at most the available zero-budget deficit. -/
theorem one_gap_other_bound (arms : Fin 3 → ℕ) (p : Fin 3) (i extra lam : ℕ)
    (hi : 0 < i) (hp : arms p/i ≠ arms p/(i+1))
    (hunique : ∀ j, j ≠ p → arms j/i = arms j/(i+1))
    (hu : i+extra ≤ (∑ j, arms j%i)+lam)
    (hpairsv : ∀ j k : Fin 3, j ≠ k → arms j%(i+1)+arms k%(i+1)+lam < i+1)
    (htest5 : ((∑ j, arms j%(i+1))+lam)/(i+1) = 1 →
      2*i ≤ (∑ j, arms j/(i+1))+(∑ j, arms j%(i+1))+lam →
      ∃ j, ((∑ k, arms k%(i+1))+lam)%(i+1) < arms j%(i+1) ∧
        i+1 ≤ arms j/i+arms j%(i+1)) :
    ∀ j k : Fin 3, j ≠ p → k ≠ p → j ≠ k →
      arms j%(i+1)+arms k%(i+1)+lam ≤ i := by
  let V := ∑ j, arms j%(i+1)
  have hV : V+lam < 2*(i+1) := by
    have hh := hpairsv 0 1 (by decide)
    have hv := Nat.mod_lt (arms 2) (by omega : 0 < i+1)
    dsimp [V]
    rw [Fin.sum_univ_three]
    omega
  by_cases hlow : V+lam ≤ i
  · intro j k hj hk hjk
    have hsum : arms j%(i+1)+arms k%(i+1) ≤ V := by
      dsimp [V]
      have hh := Finset.sum_le_sum_of_subset_of_nonneg (f := fun l : Fin 3 => arms l%(i+1))
        (show ({j,k} : Finset (Fin 3)) ⊆ Finset.univ from Finset.subset_univ _)
        (fun _ _ _ => Nat.zero_le _)
      simpa [hjk] using hh
    omega
  · have hcarry : (V+lam)/(i+1) = 1 := by
      apply Nat.div_eq_of_lt_le <;> omega
    have hbig : 2*i ≤ (∑ j, arms j/(i+1))+V+lam := by
      have hh := one_gap_sum_lower arms p i hi hp
      omega
    obtain ⟨w,hwres,hwcap⟩ := htest5 (by simpa [V] using hcarry) (by simpa [V] using hbig)
    have hwp : w=p := by
      by_contra hn
      have heq := hunique w hn
      have hd := (residue_decomposition (arms w) i hi).2
      simp only [heq, Nat.sub_self, Nat.mul_zero, Nat.zero_add] at hd
      have hmod := Nat.mod_lt (arms w) hi
      omega
    subst w
    change (V+lam)%(i+1) < arms p%(i+1) at hwres
    have hmod := Nat.div_add_mod (V+lam) (i+1)
    rw [hcarry] at hmod
    have hoff : V+lam ≤ i+arms p%(i+1) := by omega
    intro j k hj hk hjk
    have hh := Finset.sum_le_sum_of_subset_of_nonneg (f := fun l : Fin 3 => arms l%(i+1))
      (show ({p,j,k} : Finset (Fin 3)) ⊆ Finset.univ from Finset.subset_univ _)
      (fun _ _ _ => Nat.zero_le _)
    have hsum : arms p%(i+1)+arms j%(i+1)+arms k%(i+1) ≤ V := by
      simpa [V, hj.symm, hk.symm, hjk, Nat.add_assoc] using hh
    omega

/-- Zero-slack exceptional packing with exactly one positive quotient gap. -/
theorem exceptional_zero_one_positive_from_tests (arms : Fin 3 → ℕ) (p : Fin 3)
    (i extra lam a b : ℕ) (hi : 0 < i) (hp : arms p/i ≠ arms p/(i+1))
    (hunique : ∀ j, j ≠ p → arms j/i = arms j/(i+1))
    (hpairsu : ∀ j k : Fin 3, j ≠ k → arms j%i+arms k%i+lam < i)
    (hpairsv : ∀ j k : Fin 3, j ≠ k → arms j%(i+1)+arms k%(i+1)+lam < i+1)
    (htest5 : ((∑ j, arms j%(i+1))+lam)/(i+1) = 1 →
      2*i ≤ (∑ j, arms j/(i+1))+(∑ j, arms j%(i+1))+lam →
      ∃ j, ((∑ k, arms k%(i+1))+lam)%(i+1) < arms j%(i+1) ∧
        i+1 ≤ arms j/i+arms j%(i+1))
    (htotal : (i+1)+extra+a*i+b*(i+1) = 1+lam+∑ j, arms j)
    (hbudget : a+b = ∑ j, arms j/i) :
    ∃ selected : Fin 3, ∃ small large : Fin 3 → ℕ,
      (∑ j, small j) = a ∧ (∑ j, large j) = b ∧
      ∀ j, small j*i+large j*(i+1) ≤ reducedArm arms selected extra j := by
  obtain ⟨hres,hrem⟩ := exceptional_zero_residue_bounds arms i extra lam a b hi hpairsu htotal hbudget
  have hu : i+extra ≤ (∑ j, arms j%i)+lam := by omega
  have hother := one_gap_other_bound arms p i extra lam hi hp hunique hu hpairsv htest5
  have hdef := three_arm_deficit_of_one_positive arms p i lam hp hother
  refine ⟨p,?_⟩
  exact exceptional_zero_of_original_deficit arms p i extra lam a b hi
    (by have h := hrem p; omega) hbudget hres hdef

/-- At zero budget, equal consecutive quotients in every arm make every
larger-piece slot free of carry cost. -/
theorem zero_budget_all_equal {m : ℕ} (capacity : Fin m → ℕ) (i a b : ℕ)
    (hi : 0 < i) (heq : ∀ j, capacity j/i = capacity j/(i+1))
    (hbudget : a+b = ∑ j, capacity j/i) :
    ∃ small large : Fin m → ℕ,
      (∑ j, small j) = a ∧ (∑ j, large j) = b ∧
      ∀ j, small j*i+large j*(i+1) ≤ capacity j := by
  apply (zero_budget_packing_iff capacity i a b hi hbudget).2
  have hmin : ∀ j, min (capacity j/(i+1)) (capacity j%i) = capacity j/i := by
    intro j
    have hh := (residue_decomposition (capacity j) i hi).2
    simp only [heq j, Nat.sub_self, Nat.mul_zero, Nat.zero_add] at hh
    rw [Nat.min_eq_left (by omega), ← heq j]
  simp only [hmin]
  omega

/-- Zero-slack exceptional packing when all original quotient gaps vanish. -/
theorem exceptional_zero_no_positive_from_tests (arms : Fin 3 → ℕ)
    (i extra lam a b : ℕ) (hi : 0 < i)
    (heq : ∀ j, arms j/i = arms j/(i+1))
    (hpairsu : ∀ j k : Fin 3, j ≠ k → arms j%i+arms k%i+lam < i)
    (htotal : (i+1)+extra+a*i+b*(i+1) = 1+lam+∑ j, arms j)
    (hbudget : a+b = ∑ j, arms j/i) :
    ∃ selected : Fin 3, ∃ small large : Fin 3 → ℕ,
      (∑ j, small j) = a ∧ (∑ j, large j) = b ∧
      ∀ j, small j*i+large j*(i+1) ≤ reducedArm arms selected extra j := by
  obtain ⟨hres,hrem⟩ := exceptional_zero_residue_bounds arms i extra lam a b hi hpairsu htotal hbudget
  let p : Fin 3 := 0
  have hr : extra ≤ arms p%i := by have h := hrem p; omega
  have hs := reserve_small_sums arms p i extra hi hr
  have hbudget' : a+b = ∑ j, reducedArm arms p extra j/i := by omega
  have hres' : (∑ j, reducedArm arms p extra j%i)+lam = b+i := by omega
  refine ⟨p,?_⟩
  by_cases hp : reducedArm arms p extra p/i = reducedArm arms p extra p/(i+1)
  · apply zero_budget_all_equal (reducedArm arms p extra) i a b hi _ hbudget'
    intro j
    by_cases hj : j=p
    · simpa [hj] using hp
    · simpa [reducedArm, Function.update_of_ne hj] using heq j
  · apply zero_budget_packing_of_deficit (reducedArm arms p extra) i a b lam hi hbudget' hres'
    apply three_arm_deficit_of_one_positive (reducedArm arms p extra) p i lam hp
    intro j k hj hk hjk
    have hjv : arms j%(i+1) ≤ arms j%i := by
      have hh := (residue_decomposition (arms j) i hi).2
      simp only [heq j, Nat.sub_self, Nat.mul_zero, Nat.zero_add] at hh
      rw [← hh]
      exact Nat.le_add_left _ _
    have hkv : arms k%(i+1) ≤ arms k%i := by
      have hh := (residue_decomposition (arms k) i hi).2
      simp only [heq k, Nat.sub_self, Nat.mul_zero, Nat.zero_add] at hh
      rw [← hh]
      exact Nat.le_add_left _ _
    have hpair := hpairsu j k hjk
    simp only [reducedArm, Function.update_of_ne hj, Function.update_of_ne hk]
    omega

theorem fin_three_cover (p j k l : Fin 3) (hpj : p ≠ j) (hpk : p ≠ k) (hjk : j ≠ k) :
    l = p ∨ l = j ∨ l = k := by
  fin_cases p <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp_all

/-- All zero-slack exceptional packings follow from the residue tests and
fifth-test witness, by the zero-, one-, and two-gap cases. -/
theorem exceptional_zero_packing_from_tests (arms : Fin 3 → ℕ)
    (i extra lam a b : ℕ) (hi : 0 < i) (hlam : lam ≤ 1)
    (hpairsu : ∀ j k : Fin 3, j ≠ k → arms j%i+arms k%i+lam < i)
    (hpairsv : ∀ j k : Fin 3, j ≠ k → arms j%(i+1)+arms k%(i+1)+lam < i+1)
    (htest5 : ((∑ j, arms j%(i+1))+lam)/(i+1) = 1 →
      2*i ≤ (∑ j, arms j/(i+1))+(∑ j, arms j%(i+1))+lam →
      ∃ j, ((∑ k, arms k%(i+1))+lam)%(i+1) < arms j%(i+1) ∧
        i+1 ≤ arms j/i+arms j%(i+1))
    (htotal : (i+1)+extra+a*i+b*(i+1) = 1+lam+∑ j, arms j)
    (hbudget : a+b = ∑ j, arms j/i) :
    ∃ selected : Fin 3, ∃ small large : Fin 3 → ℕ,
      (∑ j, small j) = a ∧ (∑ j, large j) = b ∧
      ∀ j, small j*i+large j*(i+1) ≤ reducedArm arms selected extra j := by
  by_cases htwo : ∀ j k : Fin 3, j ≠ k →
      arms j/i ≠ arms j/(i+1) ∨ arms k/i ≠ arms k/(i+1)
  · exact exceptional_zero_two_positive_from_tests arms i extra lam a b hi hlam hpairsu htwo htotal hbudget
  · push Not at htwo
    obtain ⟨j,k,hjk,hj,hk⟩ := htwo
    by_cases hall : ∀ t, arms t/i = arms t/(i+1)
    · exact exceptional_zero_no_positive_from_tests arms i extra lam a b hi hall hpairsu htotal hbudget
    · push Not at hall
      obtain ⟨p,hp⟩ := hall
      have hpj : p ≠ j := by intro h; subst p; exact hp hj
      have hpk : p ≠ k := by intro h; subst p; exact hp hk
      have hunique : ∀ t, t ≠ p → arms t/i = arms t/(i+1) := by
        intro t ht
        rcases fin_three_cover p j k t hpj hpk hjk with he | he | he
        · exact (ht he).elim
        · simpa [he] using hj
        · simpa [he] using hk
      exact exceptional_zero_one_positive_from_tests arms p i extra lam a b hi hp hunique
        hpairsu hpairsv htest5 htotal hbudget

/-- The pairwise small-residue test makes the exceptional packing budget
nonnegative for every input count pair. -/
theorem exceptional_budget_nonnegative (arms : Fin 3 → ℕ) (i extra lam a b : ℕ)
    (hi : 0 < i)
    (hpairsu : ∀ j k : Fin 3, j ≠ k → arms j%i+arms k%i+lam < i)
    (htotal : (i+1)+extra+a*i+b*(i+1) = 1+lam+∑ j, arms j) :
    a+b ≤ ∑ j, arms j/i := by
  have h01 := hpairsu 0 1 (by decide)
  have h2 := Nat.mod_lt (arms 2) hi
  have hU : (∑ j, arms j%i)+lam < 2*i := by
    rw [Fin.sum_univ_three]
    omega
  have hsum := arm_quotient_sum_identity arms i
  by_contra hn
  have hq : (∑ j, arms j/i)+1 ≤ a+b := by omega
  nlinarith

/-- Every exceptional count pair packs under the stated residue and fifth
 test hypotheses; the proof covers zero and positive quotient slack. -/
theorem exceptional_packing_from_tests (arms : Fin 3 → ℕ) (i extra lam a b : ℕ)
    (hi : 0 < i) (hextra : 0 < extra) (he : extra < i) (hlam : lam ≤ 1)
    (harms : ∀ p, i+2 ≤ arms p)
    (hpairsu : ∀ j k : Fin 3, j ≠ k → arms j%i+arms k%i+lam < i)
    (hpairsv : ∀ j k : Fin 3, j ≠ k → arms j%(i+1)+arms k%(i+1)+lam < i+1)
    (htest5 : ((∑ j, arms j%(i+1))+lam)/(i+1) = 1 →
      2*i ≤ (∑ j, arms j/(i+1))+(∑ j, arms j%(i+1))+lam →
      ∃ j, ((∑ k, arms k%(i+1))+lam)%(i+1) < arms j%(i+1) ∧
        i+1 ≤ arms j/i+arms j%(i+1))
    (htotal : (i+1)+extra+a*i+b*(i+1) = 1+lam+∑ j, arms j) :
    ∃ selected : Fin 3, ∃ small large : Fin 3 → ℕ,
      (∑ j, small j) = a ∧ (∑ j, large j) = b ∧
      ∀ j, small j*i+large j*(i+1) ≤ reducedArm arms selected extra j := by
  have hb := exceptional_budget_nonnegative arms i extra lam a b hi hpairsu htotal
  by_cases hz : a+b = ∑ j, arms j/i
  · exact exceptional_zero_packing_from_tests arms i extra lam a b hi hlam hpairsu hpairsv htest5 htotal hz
  · exact exceptional_positive_budget_packing arms i extra lam a b hi hextra he hlam harms
      hpairsu hpairsv htest5 htotal (by omega)

/-- The exceptional-size tests construct connected partitions of the
four-arm graph with the extra arm wholly contained in the center. -/
theorem exceptional_partition_with_reserved_arm_from_tests {q : ℕ} (arms : Fin 3 → ℕ)
    (sizes : Fin (q+2) → ℕ) (i extra lam a b : ℕ)
    (hi : 0 < i) (hextra : 0 < extra) (he : extra < i) (hlam : lam ≤ 1)
    (harms : ∀ p, i+2 ≤ arms p)
    (hpairsu : ∀ j k : Fin 3, j ≠ k → arms j%i+arms k%i+lam < i)
    (hpairsv : ∀ j k : Fin 3, j ≠ k → arms j%(i+1)+arms k%(i+1)+lam < i+1)
    (htest5 : ((∑ j, arms j%(i+1))+lam)/(i+1) = 1 →
      2*i ≤ (∑ j, arms j/(i+1))+(∑ j, arms j%(i+1))+lam →
      ∃ j, ((∑ k, arms k%(i+1))+lam)%(i+1) < arms j%(i+1) ∧
        i+1 ≤ arms j/i+arms j%(i+1))
    (hcenter : sizes 0 = i+1) (hextrasize : sizes 1 = extra)
    (hsmall : Nat.card {k : Fin q // sizes k.succ.succ = i} = a)
    (hlarge : Nat.card {k : Fin q // sizes k.succ.succ = i+1} = b)
    (hvalues : ∀ k : Fin q, sizes k.succ.succ = i ∨ sizes k.succ.succ = i+1)
    (htotal : (i+1)+extra+a*i+b*(i+1) = 1+lam+∑ j, arms j) :
    Partitionable (Fin.cases lam arms) sizes := by
  obtain ⟨p,small,large,hs,hl,hfit⟩ := exceptional_packing_from_tests arms i extra lam a b
    hi hextra he hlam harms hpairsu hpairsv htest5 htotal
  apply extra_partition_with_reserved_arm arms sizes i extra a b (i+1) lam p hi hextra
    (by have h := harms p; omega) hcenter hextrasize hsmall hlarge hvalues htotal
  exact ⟨small,large,hs,hl,hfit⟩

/-- The corresponding exceptional-size graph partition for a tripod. -/
theorem exceptional_partition_from_tests {q : ℕ} (arms : Fin 3 → ℕ)
    (sizes : Fin (q+2) → ℕ) (i extra a b : ℕ)
    (hi : 0 < i) (hextra : 0 < extra) (he : extra < i)
    (harms : ∀ p, i+2 ≤ arms p)
    (hpairsu : ∀ j k : Fin 3, j ≠ k → arms j%i+arms k%i < i)
    (hpairsv : ∀ j k : Fin 3, j ≠ k → arms j%(i+1)+arms k%(i+1) < i+1)
    (htest5 : (∑ j, arms j%(i+1))/(i+1) = 1 →
      2*i ≤ (∑ j, arms j/(i+1))+(∑ j, arms j%(i+1)) →
      ∃ j, (∑ k, arms k%(i+1))%(i+1) < arms j%(i+1) ∧
        i+1 ≤ arms j/i+arms j%(i+1))
    (hcenter : sizes 0 = i+1) (hextrasize : sizes 1 = extra)
    (hsmall : Nat.card {k : Fin q // sizes k.succ.succ = i} = a)
    (hlarge : Nat.card {k : Fin q // sizes k.succ.succ = i+1} = b)
    (hvalues : ∀ k : Fin q, sizes k.succ.succ = i ∨ sizes k.succ.succ = i+1)
    (htotal : (i+1)+extra+a*i+b*(i+1) = 1+∑ j, arms j) :
    Partitionable arms sizes := by
  obtain ⟨p,small,large,hs,hl,hfit⟩ := exceptional_packing_from_tests arms i extra 0 a b
    hi hextra he (by omega) harms (by simpa using hpairsu) (by simpa using hpairsv)
    (by simpa using htest5) (by simpa using htotal)
  apply extra_partition_from_reduced_packing arms sizes i extra a b (i+1) p hi hextra
    (by have h := harms p; omega) hcenter hextrasize hsmall hlarge hvalues htotal
  refine ⟨small,large,hs,hl,?_⟩
  intro j
  by_cases hj : j=p
  · subst j
    simpa [reducedArm] using hfit p
  · simpa [reducedArm, hj] using hfit j

end Hornak
-- ==== END HornakOne ====

-- ==== BEGIN HornakWeak ====

/-! The original admissibility tests imply a weaker residue bound than the
pairwise hypotheses used in the initial exceptional-case formalization. -/
namespace Hornak

def WeakResidue (arms : Fin 3 → ℕ) (k lam : ℕ) : Prop :=
  ∃ p : Fin 3, (∑ j, arms j%k)+lam < k+arms p%k

theorem weak_residue_total_lt (arms : Fin 3 → ℕ) (k lam : ℕ)
    (hk : 0 < k) (hweak : WeakResidue arms k lam) :
    (∑ j, arms j%k)+lam < 2*k := by
  obtain ⟨p,hp⟩ := hweak
  have hh := Nat.mod_lt (arms p) hk
  omega

theorem weak_residue_select (arms : Fin 3 → ℕ) (k lam extra : ℕ)
    (hweak : WeakResidue arms k lam)
    (hlower : k+extra ≤ (∑ j, arms j%k)+lam) :
    ∃ p, extra < arms p%k := by
  obtain ⟨p,hp⟩ := hweak
  exact ⟨p,by omega⟩

/-- Tests 1 and 2 imply the residue bound used in the paper. The
one-edge arm is allowed to be the test witness. -/
theorem weak_residue_from_tests (arms : Fin 3 → ℕ) (k lam : ℕ)
    (hk : 2 ≤ k) (hlam : lam ≤ 1)
    (hcarry : ((∑ j, arms j%k)+lam)/k ≤ 1)
    (htest2 : ((∑ j, arms j%k)+lam)/k = 1 →
      (∃ p, ((∑ j, arms j%k)+lam)%k < arms p%k) ∨
      ((∑ j, arms j%k)+lam)%k < lam) :
    WeakResidue arms k lam := by
  let S := (∑ j, arms j%k)+lam
  change S/k ≤ 1 at hcarry
  change S/k = 1 → (∃ p, S%k < arms p%k) ∨ S%k < lam at htest2
  have hd := Nat.div_add_mod S k
  have hr := Nat.mod_lt S (by omega : 0 < k)
  by_cases hz : S/k = 0
  · refine ⟨0,?_⟩
    have hS : S < k := by rcases Nat.div_eq_zero_iff.mp hz with h | h <;> omega
    dsimp [S] at hS
    omega
  · have hone : S/k = 1 := Nat.le_antisymm hcarry (Nat.one_le_iff_ne_zero.mpr hz)
    have hw := htest2 hone
    have hS : S = k+S%k := by rw [hone] at hd; omega
    rcases hw with ⟨p,hp⟩ | hleaf
    · refine ⟨p,?_⟩
      change S < k+arms p%k
      omega
    · have hzero : S%k = 0 := by omega
      have hlamone : lam = 1 := by omega
      have hsum : (∑ j, arms j%k) = k-1 := by
        change (∑ j, arms j%k)+lam = k+S%k at hS
        omega
      have hpos : ∃ p : Fin 3, 0 < arms p%k := by
        by_contra hn
        push Not at hn
        have hh : (∑ j, arms j%k) = 0 := Finset.sum_eq_zero (fun p _ => by have h := hn p; omega)
        omega
      obtain ⟨p,hp⟩ := hpos
      refine ⟨p,?_⟩
      omega

theorem one_gap_other_bound_weak (arms : Fin 3 → ℕ) (p : Fin 3) (i extra lam : ℕ)
    (hi : 0 < i) (hp : arms p/i ≠ arms p/(i+1))
    (hunique : ∀ j, j ≠ p → arms j/i = arms j/(i+1))
    (hu : i+extra ≤ (∑ j, arms j%i)+lam)
    (hweak : WeakResidue arms (i+1) lam)
    (htest5 : ((∑ j, arms j%(i+1))+lam)/(i+1) = 1 →
      2*i ≤ (∑ j, arms j/(i+1))+(∑ j, arms j%(i+1))+lam →
      ∃ j, ((∑ k, arms k%(i+1))+lam)%(i+1) < arms j%(i+1) ∧
        i+1 ≤ arms j/i+arms j%(i+1)) :
    ∀ j k : Fin 3, j ≠ p → k ≠ p → j ≠ k →
      arms j%(i+1)+arms k%(i+1)+lam ≤ i := by
  let V := ∑ j, arms j%(i+1)
  have hV : V+lam < 2*(i+1) := by
    exact weak_residue_total_lt arms (i+1) lam (by omega) hweak
  by_cases hlow : V+lam ≤ i
  · intro j k hj hk hjk
    have hsum : arms j%(i+1)+arms k%(i+1) ≤ V := by
      dsimp [V]
      have hh := Finset.sum_le_sum_of_subset_of_nonneg (f := fun l : Fin 3 => arms l%(i+1))
        (show ({j,k} : Finset (Fin 3)) ⊆ Finset.univ from Finset.subset_univ _)
        (fun _ _ _ => Nat.zero_le _)
      simpa [hjk] using hh
    omega
  · have hcarry : (V+lam)/(i+1) = 1 := by
      apply Nat.div_eq_of_lt_le <;> omega
    have hbig : 2*i ≤ (∑ j, arms j/(i+1))+V+lam := by
      have hh := one_gap_sum_lower arms p i hi hp
      omega
    obtain ⟨w,hwres,hwcap⟩ := htest5 (by simpa [V] using hcarry) (by simpa [V] using hbig)
    have hwp : w=p := by
      by_contra hn
      have heq := hunique w hn
      have hd := (residue_decomposition (arms w) i hi).2
      simp only [heq, Nat.sub_self, Nat.mul_zero, Nat.zero_add] at hd
      have hmod := Nat.mod_lt (arms w) hi
      omega
    subst w
    change (V+lam)%(i+1) < arms p%(i+1) at hwres
    have hmod := Nat.div_add_mod (V+lam) (i+1)
    rw [hcarry] at hmod
    have hoff : V+lam ≤ i+arms p%(i+1) := by omega
    intro j k hj hk hjk
    have hh := Finset.sum_le_sum_of_subset_of_nonneg (f := fun l : Fin 3 => arms l%(i+1))
      (show ({p,j,k} : Finset (Fin 3)) ⊆ Finset.univ from Finset.subset_univ _)
      (fun _ _ _ => Nat.zero_le _)
    have hsum : arms p%(i+1)+arms j%(i+1)+arms k%(i+1) ≤ V := by
      simpa [V, hj.symm, hk.symm, hjk, Nat.add_assoc] using hh
    omega


theorem weak_zero_residue_and_arm (arms : Fin 3 → ℕ) (i extra lam a b : ℕ)
    (hweak : WeakResidue arms i lam)
    (htotal : (i+1)+extra+a*i+b*(i+1) = 1+lam+∑ j, arms j)
    (hbudget : a+b = ∑ j, arms j/i) :
    (∑ j, arms j%i)+lam = b+i+extra ∧
    ∃ p, extra < arms p%i ∧ (∑ j, arms j%i)+lam < i+arms p%i := by
  have hsum := arm_quotient_sum_identity arms i
  have heq : (∑ j, arms j%i)+lam = b+i+extra := by
    rw [← hbudget] at hsum
    nlinarith
  obtain ⟨p,hp⟩ := hweak
  exact ⟨heq,p,by omega,hp⟩

/-- The zero-slack case with at least two positive quotient gaps, under
exactly the weaker residue consequence of tests 1 and 2. -/
theorem exceptional_zero_two_positive_weak (arms : Fin 3 → ℕ)
    (i extra lam a b : ℕ) (hi : 0 < i) (hlam : lam ≤ 1)
    (hweak : WeakResidue arms i lam)
    (htwo : ∀ j k : Fin 3, j ≠ k →
      arms j/i ≠ arms j/(i+1) ∨ arms k/i ≠ arms k/(i+1))
    (htotal : (i+1)+extra+a*i+b*(i+1) = 1+lam+∑ j, arms j)
    (hbudget : a+b = ∑ j, arms j/i) :
    ∃ p : Fin 3, ∃ small large : Fin 3 → ℕ,
      (∑ j, small j) = a ∧ (∑ j, large j) = b ∧
      ∀ j, small j*i+large j*(i+1) ≤ reducedArm arms p extra j := by
  obtain ⟨hres,p,hrem,_⟩ := weak_zero_residue_and_arm arms i extra lam a b hweak htotal hbudget
  exact ⟨p,exceptional_zero_two_positive arms p i extra lam a b hi hlam (by omega) htwo hbudget hres⟩

/-- The zero-slack case with exactly one positive quotient gap, using the
original weaker residue bounds and the fifth-test witness. -/
theorem exceptional_zero_one_positive_weak (arms : Fin 3 → ℕ) (p : Fin 3)
    (i extra lam a b : ℕ) (hi : 0 < i) (hp : arms p/i ≠ arms p/(i+1))
    (hunique : ∀ j, j ≠ p → arms j/i = arms j/(i+1))
    (hu : WeakResidue arms i lam) (hv : WeakResidue arms (i+1) lam)
    (htest5 : ((∑ j, arms j%(i+1))+lam)/(i+1) = 1 →
      2*i ≤ (∑ j, arms j/(i+1))+(∑ j, arms j%(i+1))+lam →
      ∃ j, ((∑ k, arms k%(i+1))+lam)%(i+1) < arms j%(i+1) ∧
        i+1 ≤ arms j/i+arms j%(i+1))
    (htotal : (i+1)+extra+a*i+b*(i+1) = 1+lam+∑ j, arms j)
    (hbudget : a+b = ∑ j, arms j/i) :
    ∃ selected : Fin 3, ∃ small large : Fin 3 → ℕ,
      (∑ j, small j) = a ∧ (∑ j, large j) = b ∧
      ∀ j, small j*i+large j*(i+1) ≤ reducedArm arms selected extra j := by
  obtain ⟨hres,selected,hrem,_⟩ := weak_zero_residue_and_arm arms i extra lam a b hu htotal hbudget
  have hupper : i+extra ≤ (∑ j, arms j%i)+lam := by omega
  have hother := one_gap_other_bound_weak arms p i extra lam hi hp hunique hupper hv htest5
  have hdef := three_arm_deficit_of_one_positive arms p i lam hp hother
  exact ⟨selected,exceptional_zero_of_original_deficit arms selected i extra lam a b hi
    (by omega) hbudget hres hdef⟩

/-- Zero-slack packing when no original quotient gap is positive, using
only the weaker residue condition from tests 1 and 2. -/
theorem exceptional_zero_no_positive_weak (arms : Fin 3 → ℕ)
    (i extra lam a b : ℕ) (hi : 0 < i)
    (heq : ∀ j, arms j/i = arms j/(i+1))
    (hu : WeakResidue arms i lam)
    (htotal : (i+1)+extra+a*i+b*(i+1) = 1+lam+∑ j, arms j)
    (hbudget : a+b = ∑ j, arms j/i) :
    ∃ selected : Fin 3, ∃ small large : Fin 3 → ℕ,
      (∑ j, small j) = a ∧ (∑ j, large j) = b ∧
      ∀ j, small j*i+large j*(i+1) ≤ reducedArm arms selected extra j := by
  obtain ⟨hres,p,hrem,hweak⟩ := weak_zero_residue_and_arm arms i extra lam a b hu htotal hbudget
  have hr : extra ≤ arms p%i := by omega
  have hs := reserve_small_sums arms p i extra hi hr
  have hbudget' : a+b = ∑ j, reducedArm arms p extra j/i := by omega
  have hres' : (∑ j, reducedArm arms p extra j%i)+lam = b+i := by omega
  refine ⟨p,?_⟩
  by_cases hp : reducedArm arms p extra p/i = reducedArm arms p extra p/(i+1)
  · apply zero_budget_all_equal (reducedArm arms p extra) i a b hi _ hbudget'
    intro j
    by_cases hj : j=p
    · simpa [hj] using hp
    · simpa [reducedArm, Function.update_of_ne hj] using heq j
  · apply zero_budget_packing_of_deficit (reducedArm arms p extra) i a b lam hi hbudget' hres'
    apply three_arm_deficit_of_one_positive (reducedArm arms p extra) p i lam hp
    intro j k hj hk hjk
    have hjv : arms j%(i+1) ≤ arms j%i := by
      have hh := (residue_decomposition (arms j) i hi).2
      simp only [heq j, Nat.sub_self, Nat.mul_zero, Nat.zero_add] at hh
      rw [← hh]
      exact Nat.le_add_left _ _
    have hkv : arms k%(i+1) ≤ arms k%i := by
      have hh := (residue_decomposition (arms k) i hi).2
      simp only [heq k, Nat.sub_self, Nat.mul_zero, Nat.zero_add] at hh
      rw [← hh]
      exact Nat.le_add_left _ _
    have hh := Finset.sum_le_sum_of_subset_of_nonneg (f := fun l : Fin 3 => arms l%i)
      (show ({p,j,k} : Finset (Fin 3)) ⊆ Finset.univ from Finset.subset_univ _)
      (fun _ _ _ => Nat.zero_le _)
    have hsum : arms p%i+arms j%i+arms k%i ≤ ∑ l, arms l%i := by
      simpa [hj.symm, hk.symm, hjk, Nat.add_assoc] using hh
    simp only [reducedArm, Function.update_of_ne hj, Function.update_of_ne hk]
    omega

theorem exceptional_zero_packing_weak (arms : Fin 3 → ℕ)
    (i extra lam a b : ℕ) (hi : 0 < i) (hlam : lam ≤ 1)
    (hu : WeakResidue arms i lam)
    (hv : WeakResidue arms (i+1) lam)
    (htest5 : ((∑ j, arms j%(i+1))+lam)/(i+1) = 1 →
      2*i ≤ (∑ j, arms j/(i+1))+(∑ j, arms j%(i+1))+lam →
      ∃ j, ((∑ k, arms k%(i+1))+lam)%(i+1) < arms j%(i+1) ∧
        i+1 ≤ arms j/i+arms j%(i+1))
    (htotal : (i+1)+extra+a*i+b*(i+1) = 1+lam+∑ j, arms j)
    (hbudget : a+b = ∑ j, arms j/i) :
    ∃ selected : Fin 3, ∃ small large : Fin 3 → ℕ,
      (∑ j, small j) = a ∧ (∑ j, large j) = b ∧
      ∀ j, small j*i+large j*(i+1) ≤ reducedArm arms selected extra j := by
  by_cases htwo : ∀ j k : Fin 3, j ≠ k →
      arms j/i ≠ arms j/(i+1) ∨ arms k/i ≠ arms k/(i+1)
  · exact exceptional_zero_two_positive_weak arms i extra lam a b hi hlam hu htwo htotal hbudget
  · push Not at htwo
    obtain ⟨j,k,hjk,hj,hk⟩ := htwo
    by_cases hall : ∀ t, arms t/i = arms t/(i+1)
    · exact exceptional_zero_no_positive_weak arms i extra lam a b hi hall hu htotal hbudget
    · push Not at hall
      obtain ⟨p,hp⟩ := hall
      have hpj : p ≠ j := by intro h; subst p; exact hp hj
      have hpk : p ≠ k := by intro h; subst p; exact hp hk
      have hunique : ∀ t, t ≠ p → arms t/i = arms t/(i+1) := by
        intro t ht
        rcases fin_three_cover p j k t hpj hpk hjk with he | he | he
        · exact (ht he).elim
        · simpa [he] using hj
        · simpa [he] using hk
      exact exceptional_zero_one_positive_weak arms p i extra lam a b hi hp hunique
        hu hv htest5 htotal hbudget


/-- Zero-slack exceptional partitions on the graph, with a short arm
reserved in the center, under the source-level weaker residue bounds. -/
theorem exceptional_zero_partition_weak {q : ℕ} (arms : Fin 3 → ℕ)
    (sizes : Fin (q+2) → ℕ) (i extra lam a b : ℕ)
    (hi : 0 < i) (hextra : 0 < extra) (he : extra < i) (hlam : lam ≤ 1)
    (harms : ∀ p, i+2 ≤ arms p)
    (hu : WeakResidue arms i lam) (hv : WeakResidue arms (i+1) lam)
    (htest5 : ((∑ j, arms j%(i+1))+lam)/(i+1) = 1 →
      2*i ≤ (∑ j, arms j/(i+1))+(∑ j, arms j%(i+1))+lam →
      ∃ j, ((∑ k, arms k%(i+1))+lam)%(i+1) < arms j%(i+1) ∧
        i+1 ≤ arms j/i+arms j%(i+1))
    (hcenter : sizes 0 = i+1) (hextrasize : sizes 1 = extra)
    (hsmall : Nat.card {k : Fin q // sizes k.succ.succ = i} = a)
    (hlarge : Nat.card {k : Fin q // sizes k.succ.succ = i+1} = b)
    (hvalues : ∀ k : Fin q, sizes k.succ.succ = i ∨ sizes k.succ.succ = i+1)
    (htotal : (i+1)+extra+a*i+b*(i+1) = 1+lam+∑ j, arms j)
    (hbudget : a+b = ∑ j, arms j/i) :
    Partitionable (Fin.cases lam arms) sizes := by
  obtain ⟨p,small,large,hs,hl,hfit⟩ := exceptional_zero_packing_weak arms i extra lam a b
    hi hlam hu hv htest5 htotal hbudget
  apply extra_partition_with_reserved_arm arms sizes i extra a b (i+1) lam p hi hextra
    (by have h := harms p; omega) hcenter hextrasize hsmall hlarge hvalues htotal
  exact ⟨small,large,hs,hl,hfit⟩

end Hornak
-- ==== END HornakWeak ====

-- ==== BEGIN HornakWeakEndpoint ====

namespace Hornak

theorem choose_wrapped_arm_fallback_weak
    (i extra lam r H u0 u1 u2 v0 v1 v2 w0 w1 w2 : ℕ)
    (hextra : extra < i) (_hr : 0 < r)
    (hrdef : i+r = v0+v1+v2+lam)
    (hsmall : H+v0+v1+v2+lam < 2*i)
    (hsize : i+extra ≤ H+v0+v1+v2+lam)
    (hsum : w0+w1+w2 = H+v0+v1+v2)
    (_hv0 : v0 < extra) (_hv1 : v1 < extra) (_hv2 : v2 < extra)
    (hw0 : v0 ≤ w0 ∧ w0 ≤ H+v0) (hw1 : v1 ≤ w1 ∧ w1 ≤ H+v1)
    (hw2 : v2 ≤ w2 ∧ w2 ≤ H+v2)
    (hu0 : w0 < i → u0 = w0) (hu1 : w1 < i → u1 = w1) (hu2 : w2 < i → u2 = w2)
    (hpair : u0+u1+lam < i ∨ u0+u2+lam < i ∨ u1+u2+lam < i) :
    (r ≤ v0 ∧ extra ≤ w0) ∨ (r ≤ v1 ∧ extra ≤ w1) ∨ (r ≤ v2 ∧ extra ≤ w2) := by
  by_contra hn
  push Not at hn
  have hw0i : w0 < i := by
    by_cases hv : r ≤ v0
    · have := hn.1 hv
      omega
    · omega
  have hw1i : w1 < i := by
    by_cases hv : r ≤ v1
    · have := hn.2.1 hv
      omega
    · omega
  have hw2i : w2 < i := by
    by_cases hv : r ≤ v2
    · have := hn.2.2 hv
      omega
    · omega
  have h0 := hu0 hw0i
  have h1 := hu1 hw1i
  have h2 := hu2 hw2i
  rcases hpair with hpair | hpair | hpair <;> omega

/-- If the residue excess is nonpositive, some arm still has enough
quotient-plus-residue to receive the exceptional piece. -/
theorem choose_wrapped_arm_nonpositive_weak
    (i extra lam H u0 u1 u2 v0 v1 v2 w0 w1 w2 : ℕ)
    (hextra : extra < i)
    (hsize : i+extra ≤ H+v0+v1+v2+lam)
    (hsum : w0+w1+w2 = H+v0+v1+v2)
    (hu0 : w0 < i → u0 = w0) (hu1 : w1 < i → u1 = w1) (hu2 : w2 < i → u2 = w2)
    (hpair : u0+u1+lam < i ∨ u0+u2+lam < i ∨ u1+u2+lam < i) :
    extra ≤ w0 ∨ extra ≤ w1 ∨ extra ≤ w2 := by
  by_contra hn
  push Not at hn
  have h0 := hu0 (by omega)
  have h1 := hu1 (by omega)
  have h2 := hu2 (by omega)
  rcases hpair with hpair | hpair | hpair <;> omega


theorem weak_residue_pair_disjunction (arms : Fin 3 → ℕ) (i lam : ℕ)
    (hweak : WeakResidue arms i lam) :
    arms 0%i+arms 1%i+lam < i ∨ arms 0%i+arms 2%i+lam < i ∨
      arms 1%i+arms 2%i+lam < i := by
  obtain ⟨p,hp⟩ := hweak
  simp only [Fin.sum_univ_three] at hp
  fin_cases p
  · right; right
    change arms 0%i+arms 1%i+arms 2%i+lam < i+arms 0%i at hp
    omega
  · right; left
    change arms 0%i+arms 1%i+arms 2%i+lam < i+arms 1%i at hp
    omega
  · left
    change arms 0%i+arms 1%i+arms 2%i+lam < i+arms 2%i at hp
    omega

theorem choose_wrapped_arm_weak (arms : Fin 3 → ℕ) (i extra lam a : ℕ)
    (hi : 0 < i) (hextra : extra < i)
    (hv : ∀ p, arms p%(i+1) < extra)
    (hweak : WeakResidue arms i lam)
    (hend : a+(∑ p, arms p%(i+1))+lam = i+extra)
    (hH : a ≤ ∑ p, arms p/(i+1))
    (hprior : 0 < (∑ p, arms p%(i+1))+lam-i →
      2*i ≤ (∑ p, arms p/(i+1))+(∑ p, arms p%(i+1))+lam →
      ∃ p, (∑ p, arms p%(i+1))+lam-i ≤ arms p%(i+1) ∧
        i ≤ arms p/(i+1)+arms p%(i+1)) :
    ∃ p, extra ≤ arms p/(i+1)+arms p%(i+1) ∧ extra-arms p%(i+1) ≤ a := by
  let u : Fin 3 → ℕ := fun p => arms p%i
  let v : Fin 3 → ℕ := fun p => arms p%(i+1)
  let h : Fin 3 → ℕ := fun p => arms p/(i+1)
  let w : Fin 3 → ℕ := fun p => h p+v p
  let H := ∑ p, h p
  let V := ∑ p, v p
  have hsum : w 0+w 1+w 2 = H+v 0+v 1+v 2 := by simp [H,w,Fin.sum_univ_three]; omega
  have hV : V = v 0+v 1+v 2 := by simp [V,Fin.sum_univ_three]
  have hHbounds (p : Fin 3) : h p ≤ H := by
    exact Finset.single_le_sum (f := h) (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)
  have hw (p : Fin 3) : v p ≤ w p ∧ w p ≤ H+v p := by dsimp [w]; have := hHbounds p; omega
  have hu (p : Fin 3) : w p < i → u p = w p := by
    intro hw'
    exact residue_eq_w_of_small (arms p) i hi hw'
  have hpair : u 0+u 1+lam < i ∨ u 0+u 2+lam < i ∨ u 1+u 2+lam < i := by
    exact weak_residue_pair_disjunction arms i lam hweak
  have hsize : i+extra ≤ H+V+lam := by dsimp [H,V,h,v] at *; omega
  by_cases hnonpos : V+lam ≤ i
  · have hc := choose_wrapped_arm_nonpositive_weak i extra lam H
      (u 0) (u 1) (u 2) (v 0) (v 1) (v 2) (w 0) (w 1) (w 2)
      hextra (by omega) hsum (hu 0) (hu 1) (hu 2) hpair
    rcases hc with hc | hc | hc
    · refine ⟨0,hc,?_⟩; dsimp [V,v] at *; omega
    · refine ⟨1,hc,?_⟩; dsimp [V,v] at *; omega
    · refine ⟨2,hc,?_⟩; dsimp [V,v] at *; omega
  · have hrpos : 0 < V+lam-i := by omega
    by_cases hbig : 2*i ≤ H+V+lam
    · obtain ⟨p,hv',hw'⟩ := hprior hrpos hbig
      refine ⟨p,by omega,?_⟩
      dsimp [V,v] at *
      omega
    · have hrdef : i+(V+lam-i) = v 0+v 1+v 2+lam := by omega
      have hc := choose_wrapped_arm_fallback_weak i extra lam (V+lam-i) H
        (u 0) (u 1) (u 2) (v 0) (v 1) (v 2) (w 0) (w 1) (w 2)
        hextra hrpos hrdef (by omega) (by omega) hsum (hv 0) (hv 1) (hv 2)
        (hw 0) (hw 1) (hw 2) (hu 0) (hu 1) (hu 2) hpair
      rcases hc with hc | hc | hc
      · refine ⟨0,hc.2,?_⟩; dsimp [V,v] at *; omega
      · refine ⟨1,hc.2,?_⟩; dsimp [V,v] at *; omega
      · refine ⟨2,hc.2,?_⟩; dsimp [V,v] at *; omega


theorem prior_carry_from_test5_weak (arms : Fin 3 → ℕ) (i lam : ℕ) (hi : 0 < i)
    (hweak : WeakResidue arms (i+1) lam)
    (htest5 : ((∑ p, arms p%(i+1))+lam)/(i+1) = 1 →
      2*i ≤ (∑ p, arms p/(i+1))+(∑ p, arms p%(i+1))+lam →
      ∃ p, ((∑ p, arms p%(i+1))+lam)%(i+1) < arms p%(i+1) ∧
        i+1 ≤ arms p/i+arms p%(i+1)) :
    0 < (∑ p, arms p%(i+1))+lam-i →
      2*i ≤ (∑ p, arms p/(i+1))+(∑ p, arms p%(i+1))+lam →
      ∃ p, (∑ p, arms p%(i+1))+lam-i ≤ arms p%(i+1) ∧
        i ≤ arms p/(i+1)+arms p%(i+1) := by
  intro hr hsum
  let T := (∑ p, arms p%(i+1))+lam
  have hj : 0 < i+1 := by omega
  have hbound : T < 2*(i+1) := by
    exact weak_residue_total_lt arms (i+1) lam hj hweak
  have hlow : i+1 ≤ T := by omega
  have hdivlo : 1 ≤ T/(i+1) := by
    apply (Nat.le_div_iff_mul_le hj).2
    omega
  have hdivhi : T/(i+1) < 2 := (Nat.div_lt_iff_lt_mul hj).2 hbound
  have hdiv : T/(i+1) = 1 := by omega
  have hrem := Nat.div_add_mod T (i+1)
  have hgamma := hdiv
  dsimp [T] at hgamma
  obtain ⟨p,hv',hqv⟩ := htest5 hgamma hsum
  have hq : (i+1)-arms p%(i+1) ≤ arms p/i := Nat.sub_le_of_le_add hqv
  have hw := (can_create_carry_iff (arms p) i hi).1 hq
  refine ⟨p,?_,hw⟩
  change T%(i+1) < arms p%(i+1) at hv'
  rw [hdiv] at hrem
  omega

theorem extra_rho_one_packing_weak (arms : Fin 3 → ℕ) (i extra lam a b : ℕ)
    (hi : 0 < i) (hextra : extra < i) (harms : ∀ p, i+2 ≤ arms p)
    (hu : WeakResidue arms i lam)
    (hvweak : WeakResidue arms (i+1) lam)
    (hend : a+(∑ p, arms p%(i+1))+lam = i+extra)
    (hbudget : a+b ≤ ∑ p, arms p/(i+1))
    (htest5 : ((∑ p, arms p%(i+1))+lam)/(i+1) = 1 →
      2*i ≤ (∑ p, arms p/(i+1))+(∑ p, arms p%(i+1))+lam →
      ∃ p, ((∑ p, arms p%(i+1))+lam)%(i+1) < arms p%(i+1) ∧
        i+1 ≤ arms p/i+arms p%(i+1)) :
    ∃ p : Fin 3, ∃ small large : Fin 3 → ℕ,
      (∑ j, small j) = a ∧ (∑ j, large j) = b ∧
      ∀ j, small j*i+large j*(i+1) ≤ reducedArm arms p extra j := by
  by_cases h : ∃ p : Fin 3, extra ≤ arms p%(i+1)
  · obtain ⟨p,hres⟩ := h
    exact ⟨p,extra_no_loss_packing arms p i extra a b hi hres hbudget⟩
  · have hv : ∀ p : Fin 3, arms p%(i+1) < extra := by
      intro p
      by_contra hn
      exact h ⟨p,by omega⟩
    have hH : a ≤ ∑ p, arms p/(i+1) := by omega
    have hprior := prior_carry_from_test5_weak arms i lam hi hvweak htest5
    obtain ⟨p,hw,hmin⟩ := choose_wrapped_arm_weak arms i extra lam a hi hextra hv hu hend hH hprior
    have hcap : extra ≤ arms p := by have h := harms p; omega
    exact ⟨p,extra_wrapped_packing arms p i extra a b hi (by omega) hcap (hv p) hw hmin hbudget⟩


theorem rho_two_selection_weak (arms : Fin 3 → ℕ) (i extra lam a : ℕ) (p : Fin 3)
    (hi : 0 < i) (hextra : extra < i) (_hlam : lam ≤ 1)
    (huweak : WeakResidue arms i lam)
    (hrdef : i+((∑ j, arms j%(i+1))+lam-i) = (∑ j, arms j%(i+1))+lam)
    (_hrlarge : extra < (∑ j, arms j%(i+1))+lam-i)
    (hend : a+((∑ j, arms j%(i+1))+lam-i) = i+1+extra)
    (hH : a ≤ (∑ j, arms j/(i+1))+1)
    (hpv : (∑ j, arms j%(i+1))+lam-i ≤ arms p%(i+1))
    (hpw : i ≤ arms p/(i+1)+arms p%(i+1)) :
    (∃ q, q ≠ p ∧ extra ≤ arms q%(i+1)) ∨
    i+extra ≤ arms p/(i+1)+arms p%(i+1) ∨
    ∃ q, q ≠ p ∧ extra ≤ arms q/(i+1)+arms q%(i+1) ∧ arms q%(i+1) < extra ∧
      ((i+1)-arms p%(i+1))+(extra-arms q%(i+1)) ≤ a := by
  classical
  by_cases hv : ∃ q, q ≠ p ∧ extra ≤ arms q%(i+1)
  · exact Or.inl hv
  right
  by_cases hw : i+extra ≤ arms p/(i+1)+arms p%(i+1)
  · exact Or.inl hw
  right
  have hvq : ∀ q, q ≠ p → arms q%(i+1) < extra := by
    intro q hq
    by_contra h
    exact hv ⟨q,hq,by omega⟩
  have hcost (q : Fin 3) (hq : q ≠ p) :
      ((i+1)-arms p%(i+1))+(extra-arms q%(i+1)) ≤ a := by
    have hvp : arms p%(i+1) < i+1 := Nat.mod_lt _ (by omega)
    have hvq' : arms q%(i+1) < extra := hvq q hq
    have hpv' := hpv
    have hv0 := hvq 0
    have hv1 := hvq 1
    have hv2 := hvq 2
    fin_cases p <;> fin_cases q <;> simp_all [Fin.sum_univ_three] <;> omega
  by_cases hother : ∃ q, q ≠ p ∧ extra ≤ arms q/(i+1)+arms q%(i+1)
  · obtain ⟨q,hq,hwq⟩ := hother
    exact ⟨q,hq,hwq,hvq q hq,hcost q hq⟩
  · exfalso
    have hlow (q : Fin 3) (hq : q ≠ p) : arms q/(i+1)+arms q%(i+1) < extra := by
      by_contra h
      exact hother ⟨q,hq,by omega⟩
    let u : Fin 3 → ℕ := fun j => arms j%i
    let w : Fin 3 → ℕ := fun j => arms j/(i+1)+arms j%(i+1)
    have hup : u p = w p-i := residue_eq_w_sub (arms p) i extra hi hextra hpw (by omega)
    have huother (j : Fin 3) (hj : j ≠ p) : u j = w j := by
      apply residue_eq_w_of_small (arms j) i hi
      have := hlow j hj
      omega
    have hall (j : Fin 3) : u j < extra := by
      by_cases hj : j=p
      · subst j
        have h := hup
        dsimp [w] at h
        omega
      · have h := huother j hj
        have h' := hlow j hj
        dsimp [w] at h
        omega
    have hsumw : (∑ j, w j) = (∑ j, arms j/(i+1))+(∑ j, arms j%(i+1)) := by
      simp [w, Finset.sum_add_distrib]
    have hsumu : (∑ j, u j)+i = ∑ j, w j := by
      let f : Fin 3 → ℕ := Function.update w p (w p-i)
      have hfun : u = f := by
        funext j
        by_cases hj : j=p
        · subst j
          simpa [f] using hup
        · simpa [f,hj] using huother j hj
      rw [hfun]
      have h := sum_update_balance Finset.univ w p (Finset.mem_univ p) (w p-i)
      change (∑ j, f j)+w p = (∑ j, w j)+(w p-i) at h
      have hpwi : i ≤ w p := hpw
      omega
    have hlt : (∑ j, u j)+lam < i+extra := by
      obtain ⟨j,hj⟩ := huweak
      have h := hall j
      change (∑ j, u j)+lam < i+u j at hj
      omega
    have hge : i+extra ≤ (∑ j, u j)+lam := by
      rw [hsumw] at hsumu
      omega
    omega


theorem extra_rho_two_packing_weak (arms : Fin 3 → ℕ) (i extra lam a b : ℕ)
    (hi : 0 < i) (hextra : extra < i) (hlam : lam ≤ 1)
    (harms : ∀ p, i+2 ≤ arms p)
    (huweak : WeakResidue arms i lam)
    (hvweak : WeakResidue arms (i+1) lam)
    (hrdef : i+((∑ j, arms j%(i+1))+lam-i) = (∑ j, arms j%(i+1))+lam)
    (hrlarge : extra < (∑ j, arms j%(i+1))+lam-i)
    (hend : a+((∑ j, arms j%(i+1))+lam-i) = i+1+extra)
    (hH : a ≤ (∑ j, arms j/(i+1))+1)
    (hbudget : a+b ≤ (∑ j, arms j/(i+1))+1)
    (htest5 : ((∑ p, arms p%(i+1))+lam)/(i+1) = 1 →
      2*i ≤ (∑ p, arms p/(i+1))+(∑ p, arms p%(i+1))+lam →
      ∃ p, ((∑ p, arms p%(i+1))+lam)%(i+1) < arms p%(i+1) ∧
        i+1 ≤ arms p/i+arms p%(i+1)) :
    ∃ q : Fin 3, ∃ small large : Fin 3 → ℕ,
      (∑ j, small j) = a ∧ (∑ j, large j) = b ∧
      ∀ j, small j*i+large j*(i+1) ≤ reducedArm arms q extra j := by
  have hrpos : 0 < (∑ j, arms j%(i+1))+lam-i := by omega
  have hsum : 2*i ≤ (∑ j, arms j/(i+1))+(∑ j, arms j%(i+1))+lam := by omega
  have hprior := prior_carry_from_test5_weak arms i lam hi hvweak htest5
  obtain ⟨p,hpv,hpw⟩ := hprior hrpos hsum
  have hselect := rho_two_selection_weak arms i extra lam a p hi hextra hlam huweak
    hrdef hrlarge hend hH hpv hpw
  rcases hselect with ⟨q,hqp,hres⟩ | hself | ⟨q,hqp,hwq,hwrap,hcost⟩
  · refine ⟨q,?_⟩
    have hpq : p ≠ q := Ne.symm hqp
    apply extra_one_carry_no_loss_packing arms p q i extra a b hi hpq hres hpw
      (by omega) hbudget
  · refine ⟨p,?_⟩
    have hres : extra ≤ arms p%(i+1) := by omega
    have hmin : (i+1)-(arms p%(i+1)-extra) ≤ a := by omega
    exact extra_one_carry_same_arm_packing arms p i extra a b hi hres hself hmin hbudget
  · refine ⟨q,?_⟩
    have hpq : p ≠ q := Ne.symm hqp
    have hcap : extra ≤ arms q := by have h := harms q; omega
    exact extra_two_carry_wrap_packing arms p q i extra a b hi (by omega) hpq hcap hwrap hwq hpw hcost hbudget


theorem exceptional_largest_packing_weak (arms : Fin 3 → ℕ) (i extra lam a b : ℕ)
    (hi : 0 < i) (hextra : 0 < extra) (he : extra < i) (hlam : lam ≤ 1)
    (harms : ∀ p, i+2 ≤ arms p)
    (huweak : WeakResidue arms i lam)
    (hvweak : WeakResidue arms (i+1) lam)
    (htest5 : ((∑ p, arms p%(i+1))+lam)/(i+1) = 1 →
      2*i ≤ (∑ p, arms p/(i+1))+(∑ p, arms p%(i+1))+lam →
      ∃ p, ((∑ p, arms p%(i+1))+lam)%(i+1) < arms p%(i+1) ∧
        i+1 ≤ arms p/i+arms p%(i+1))
    (htotal : (i+1)+extra+a*i+b*(i+1) = 1+lam+∑ j, arms j) :
    ∃ ae be, ae ≤ i ∧ b ≤ be ∧ a*i+b*(i+1) = ae*i+be*(i+1) ∧
      ∃ p : Fin 3, ∃ small large : Fin 3 → ℕ,
        (∑ j, small j) = ae ∧ (∑ j, large j) = be ∧
        ∀ j, small j*i+large j*(i+1) ≤ reducedArm arms p extra j := by
  let H := ∑ j, arms j/(i+1)
  let V := ∑ j, arms j%(i+1)
  have hV : V+lam < 2*(i+1) := by
    exact weak_residue_total_lt arms (i+1) lam (by omega) hvweak
  have hsum := arm_quotient_sum_identity arms (i+1)
  have htotal' : (i+1)+extra+a*i+b*(i+1) = 1+lam+H*(i+1)+V := by
    dsimp [H,V]
    omega
  obtain ⟨ae,be,rho,hae,hbe,hrho,heq,hendpoint,hcounts⟩ :=
    exceptional_endpoint_arithmetic i extra lam H V a b hi hextra he hV htotal'
  refine ⟨ae,be,hae,hbe,heq,?_⟩
  interval_cases rho
  · let p : Fin 3 := 0
    have hcap : extra ≤ arms p := by have h := harms p; omega
    refine ⟨p,?_⟩
    apply extra_baseline_packing arms p i extra ae be hi (by omega) hcap
    dsimp [H] at hcounts
    omega
  · have hend : ae+(∑ p, arms p%(i+1))+lam = i+extra := by dsimp [V] at hendpoint; omega
    have hbudget : ae+be ≤ ∑ p, arms p/(i+1) := by dsimp [H] at hcounts; omega
    exact extra_rho_one_packing_weak arms i extra lam ae be hi he harms huweak hvweak hend hbudget htest5
  · have hrdef : i+((∑ j, arms j%(i+1))+lam-i) = (∑ j, arms j%(i+1))+lam := by
      dsimp [V] at hendpoint
      omega
    have hrlarge : extra < (∑ j, arms j%(i+1))+lam-i := by
      dsimp [V] at hendpoint
      omega
    have hend : ae+((∑ j, arms j%(i+1))+lam-i) = i+1+extra := by
      dsimp [V] at hendpoint
      omega
    have hH : ae ≤ (∑ j, arms j/(i+1))+1 := by dsimp [H] at hcounts; omega
    have hbudget : ae+be ≤ (∑ j, arms j/(i+1))+1 := by dsimp [H] at hcounts; omega
    exact extra_rho_two_packing_weak arms i extra lam ae be hi he hlam harms huweak hvweak
      hrdef hrlarge hend hH hbudget htest5


theorem exceptional_positive_budget_packing_weak (arms : Fin 3 → ℕ) (i extra lam a b : ℕ)
    (hi : 0 < i) (hextra : 0 < extra) (he : extra < i) (hlam : lam ≤ 1)
    (harms : ∀ p, i+2 ≤ arms p)
    (huweak : WeakResidue arms i lam)
    (hvweak : WeakResidue arms (i+1) lam)
    (htest5 : ((∑ p, arms p%(i+1))+lam)/(i+1) = 1 →
      2*i ≤ (∑ p, arms p/(i+1))+(∑ p, arms p%(i+1))+lam →
      ∃ p, ((∑ p, arms p%(i+1))+lam)%(i+1) < arms p%(i+1) ∧
        i+1 ≤ arms p/i+arms p%(i+1))
    (htotal : (i+1)+extra+a*i+b*(i+1) = 1+lam+∑ j, arms j)
    (hslack : a+b+1 ≤ ∑ j, arms j/i) :
    ∃ p : Fin 3, ∃ small large : Fin 3 → ℕ,
      (∑ j, small j) = a ∧ (∑ j, large j) = b ∧
      ∀ j, small j*i+large j*(i+1) ≤ reducedArm arms p extra j := by
  obtain ⟨ae,be,hae,hbe,heq,p,small,large,hs,hl,hfit⟩ :=
    exceptional_largest_packing_weak arms i extra lam a b hi hextra he hlam harms huweak hvweak htest5 htotal
  have hcap : extra ≤ arms p := by have h := harms p; omega
  have hq := reduced_small_sum_lower arms p i extra hi (by omega) hcap
  have hb : a+b ≤ ∑ j, reducedArm arms p extra j/i := by omega
  have hbudget : a+b+((∑ j, reducedArm arms p extra j/i)-(a+b)) =
      ∑ j, reducedArm arms p extra j/i := by omega
  refine ⟨p,?_⟩
  exact transfer_equal_total (reducedArm arms p extra) i a b ae be _ hi hbe heq hbudget
    ⟨small,large,hs,hl,hfit⟩


theorem exceptional_budget_nonnegative_weak (arms : Fin 3 → ℕ) (i extra lam a b : ℕ)
    (hi : 0 < i)
    (huweak : WeakResidue arms i lam)
    (htotal : (i+1)+extra+a*i+b*(i+1) = 1+lam+∑ j, arms j) :
    a+b ≤ ∑ j, arms j/i := by
  have hU := weak_residue_total_lt arms i lam hi huweak
  have hsum := arm_quotient_sum_identity arms i
  by_contra hn
  have hq : (∑ j, arms j/i)+1 ≤ a+b := by omega
  nlinarith


theorem exceptional_packing_weak (arms : Fin 3 → ℕ) (i extra lam a b : ℕ)
    (hi : 0 < i) (hextra : 0 < extra) (he : extra < i) (hlam : lam ≤ 1)
    (harms : ∀ p, i+2 ≤ arms p)
    (huweak : WeakResidue arms i lam)
    (hvweak : WeakResidue arms (i+1) lam)
    (htest5 : ((∑ j, arms j%(i+1))+lam)/(i+1) = 1 →
      2*i ≤ (∑ j, arms j/(i+1))+(∑ j, arms j%(i+1))+lam →
      ∃ j, ((∑ k, arms k%(i+1))+lam)%(i+1) < arms j%(i+1) ∧
        i+1 ≤ arms j/i+arms j%(i+1))
    (htotal : (i+1)+extra+a*i+b*(i+1) = 1+lam+∑ j, arms j) :
    ∃ selected : Fin 3, ∃ small large : Fin 3 → ℕ,
      (∑ j, small j) = a ∧ (∑ j, large j) = b ∧
      ∀ j, small j*i+large j*(i+1) ≤ reducedArm arms selected extra j := by
  have hb := exceptional_budget_nonnegative_weak arms i extra lam a b hi huweak htotal
  by_cases hz : a+b = ∑ j, arms j/i
  · exact exceptional_zero_packing_weak arms i extra lam a b hi hlam huweak hvweak htest5 htotal hz
  · exact exceptional_positive_budget_packing_weak arms i extra lam a b hi hextra he hlam harms
      huweak hvweak htest5 htotal (by omega)


theorem exceptional_partition_with_reserved_arm_weak {q : ℕ} (arms : Fin 3 → ℕ)
    (sizes : Fin (q+2) → ℕ) (i extra lam a b : ℕ)
    (hi : 0 < i) (hextra : 0 < extra) (he : extra < i) (hlam : lam ≤ 1)
    (harms : ∀ p, i+2 ≤ arms p)
    (huweak : WeakResidue arms i lam)
    (hvweak : WeakResidue arms (i+1) lam)
    (htest5 : ((∑ j, arms j%(i+1))+lam)/(i+1) = 1 →
      2*i ≤ (∑ j, arms j/(i+1))+(∑ j, arms j%(i+1))+lam →
      ∃ j, ((∑ k, arms k%(i+1))+lam)%(i+1) < arms j%(i+1) ∧
        i+1 ≤ arms j/i+arms j%(i+1))
    (hcenter : sizes 0 = i+1) (hextrasize : sizes 1 = extra)
    (hsmall : Nat.card {k : Fin q // sizes k.succ.succ = i} = a)
    (hlarge : Nat.card {k : Fin q // sizes k.succ.succ = i+1} = b)
    (hvalues : ∀ k : Fin q, sizes k.succ.succ = i ∨ sizes k.succ.succ = i+1)
    (htotal : (i+1)+extra+a*i+b*(i+1) = 1+lam+∑ j, arms j) :
    Partitionable (Fin.cases lam arms) sizes := by
  obtain ⟨p,small,large,hs,hl,hfit⟩ := exceptional_packing_weak arms i extra lam a b
    hi hextra he hlam harms huweak hvweak htest5 htotal
  apply extra_partition_with_reserved_arm arms sizes i extra a b (i+1) lam p hi hextra
    (by have h := harms p; omega) hcenter hextrasize hsmall hlarge hvalues htotal
  exact ⟨small,large,hs,hl,hfit⟩


theorem exceptional_partition_weak {q : ℕ} (arms : Fin 3 → ℕ)
    (sizes : Fin (q+2) → ℕ) (i extra a b : ℕ)
    (hi : 0 < i) (hextra : 0 < extra) (he : extra < i)
    (harms : ∀ p, i+2 ≤ arms p)
    (huweak : WeakResidue arms i 0)
    (hvweak : WeakResidue arms (i+1) 0)
    (htest5 : (∑ j, arms j%(i+1))/(i+1) = 1 →
      2*i ≤ (∑ j, arms j/(i+1))+(∑ j, arms j%(i+1)) →
      ∃ j, (∑ k, arms k%(i+1))%(i+1) < arms j%(i+1) ∧
        i+1 ≤ arms j/i+arms j%(i+1))
    (hcenter : sizes 0 = i+1) (hextrasize : sizes 1 = extra)
    (hsmall : Nat.card {k : Fin q // sizes k.succ.succ = i} = a)
    (hlarge : Nat.card {k : Fin q // sizes k.succ.succ = i+1} = b)
    (hvalues : ∀ k : Fin q, sizes k.succ.succ = i ∨ sizes k.succ.succ = i+1)
    (htotal : (i+1)+extra+a*i+b*(i+1) = 1+∑ j, arms j) :
    Partitionable arms sizes := by
  obtain ⟨p,small,large,hs,hl,hfit⟩ := exceptional_packing_weak arms i extra 0 a b
    hi hextra he (by omega) harms huweak hvweak
    (by simpa using htest5) (by simpa using htotal)
  apply extra_partition_from_reduced_packing arms sizes i extra a b (i+1) p hi hextra
    (by have h := harms p; omega) hcenter hextrasize hsmall hlarge hvalues htotal
  refine ⟨small,large,hs,hl,?_⟩
  intro j
  by_cases hj : j=p
  · subst j
    simpa [reducedArm] using hfit p
  · simpa [reducedArm, hj] using hfit j


end Hornak
-- ==== END HornakWeakEndpoint ====

-- ==== BEGIN HornakRegularSource ====

/-! The original fifth-test trigger for the regular two-size case. -/
namespace Hornak

theorem regular_case_from_conditional_test5 {m q : ℕ} (arms : Fin m → ℕ)
    (sizes : Fin (q+1) → ℕ) (i a b : ℕ) (hi : 0 < i)
    (hcenter : sizes 0 = i+1)
    (hsmall : Nat.card {k : Fin q // sizes k.succ = i} = a)
    (hlarge : Nat.card {k : Fin q // sizes k.succ = i+1} = b)
    (hvalues : ∀ k : Fin q, sizes k.succ = i ∨ sizes k.succ = i+1)
    (htotal : (i+1)+a*i+b*(i+1) = 1+∑ j, arms j)
    (htest_i : (∑ j, arms j%i)/i ≤ 1)
    (htest_j : (∑ j, arms j%(i+1))/(i+1) ≤ 1)
    (htest5 : (∑ j, arms j%(i+1))/(i+1) = 1 →
      2*i ≤ (∑ j, arms j/(i+1))+(∑ j, arms j%(i+1)) →
      ∃ p : Fin m, (∑ j, arms j%(i+1))%(i+1) < arms p%(i+1) ∧
        i+1 ≤ arms p/i+arms p%(i+1)) :
    Partitionable arms sizes := by
  apply regular_case_from_tests arms sizes i a b hi hcenter hsmall hlarge hvalues htotal htest_i htest_j
  intro hgamma
  apply htest5 hgamma
  let ae := a%(i+1)
  let be := b+(a/(i+1))*i
  let H := ∑ j, arms j/(i+1)
  let V := ∑ j, arms j%(i+1)
  have ha : ae ≤ i := by
    have h := Nat.mod_lt a (by omega : 0 < i+1)
    dsimp [ae]
    omega
  have hadiv := Nat.div_add_mod a (i+1)
  have heq : a*i+b*(i+1) = ae*i+be*(i+1) := by dsimp [ae,be]; nlinarith
  have hs := arm_quotient_sum_identity arms (i+1)
  have heptotal : (i+1)+ae*i+be*(i+1) = 1+H*(i+1)+V := by
    dsimp [H,V] at *
    omega
  obtain ⟨hr,hcounts⟩ := endpoint_arithmetic i ae be H V ha heptotal
  have hdiv := Nat.div_add_mod V (i+1)
  change V/(i+1) = 1 at hgamma
  rw [hgamma] at hcounts hdiv
  change 2*i ≤ H+V
  omega

/-- When the source fifth-test arithmetic trigger holds, the required
partition with at most `i` small parts actually exists. -/
theorem fifth_test_count_trigger {m : ℕ} (arms : Fin m → ℕ) (i : ℕ)
    (hi : 0 < i)
    (hgamma : (∑ j, arms j%(i+1))/(i+1) = 1)
    (hbig : 2*i ≤ (∑ j, arms j/(i+1))+(∑ j, arms j%(i+1))) :
    ∃ a b : ℕ, a ≤ i ∧ 1 ≤ b ∧
      a*i+b*(i+1) = 1+∑ j, arms j := by
  let H := ∑ j, arms j/(i+1)
  let V := ∑ j, arms j%(i+1)
  let r := V%(i+1)
  let a := i-r
  let b := H+2-a
  have hr : r ≤ i := by
    have h := Nat.mod_lt V (by omega : 0 < i+1)
    dsimp [r]
    omega
  have hdiv := Nat.div_add_mod V (i+1)
  change V/(i+1) = 1 at hgamma
  rw [hgamma] at hdiv
  have hav : a+r=i := by dsimp [a]; omega
  have hb : 1 ≤ b := by dsimp [b,a] at *; omega
  have hba : b+a = H+2 := by dsimp [b]; omega
  have hs := arm_quotient_sum_identity arms (i+1)
  have hv : V = i+1+r := by dsimp [r]; omega
  change H*(i+1)+V = ∑ j, arms j at hs
  refine ⟨a,b,by dsimp [a]; omega,hb,?_⟩
  nlinarith

/-- The existential trigger in source test 5 supplies the witness needed
by the regular and exceptional arithmetic constructions. -/
theorem fifth_test_witness_from_source {m : ℕ} (arms : Fin m → ℕ) (i : ℕ)
    (hi : 0 < i)
    (hsource : ∀ a b : ℕ, a ≤ i → 1 ≤ b →
      a*i+b*(i+1) = 1+∑ j, arms j →
      (∑ j, arms j%(i+1))/(i+1) = 1 →
      ∃ p : Fin m, (∑ j, arms j%(i+1))%(i+1) < arms p%(i+1) ∧
        i+1 ≤ arms p/i+arms p%(i+1)) :
    (∑ j, arms j%(i+1))/(i+1) = 1 →
    2*i ≤ (∑ j, arms j/(i+1))+(∑ j, arms j%(i+1)) →
    ∃ p : Fin m, (∑ j, arms j%(i+1))%(i+1) < arms p%(i+1) ∧
      i+1 ≤ arms p/i+arms p%(i+1) := by
  intro hgamma hbig
  obtain ⟨a,b,ha,hb,ht⟩ := fifth_test_count_trigger arms i hi hgamma hbig
  exact hsource a b ha hb ht hgamma

/-- In the four-arm case, source test 5 cannot choose the one-edge arm
when the small part size is at least two. -/
theorem fifth_test_regular_witness_with_leaf (arms : Fin 3 → ℕ) (i lam : ℕ)
    (hi : 2 ≤ i) (hlam : lam ≤ 1)
    (hsource : ∀ a b : ℕ, a ≤ i → 1 ≤ b →
      a*i+b*(i+1) = 1+∑ j, (Fin.cases lam arms : Fin 4 → ℕ) j →
      (∑ j, (Fin.cases lam arms : Fin 4 → ℕ) j%(i+1))/(i+1) = 1 →
      ∃ p : Fin 4, (∑ j, (Fin.cases lam arms : Fin 4 → ℕ) j%(i+1))%(i+1) < (Fin.cases lam arms : Fin 4 → ℕ) p%(i+1) ∧
        i+1 ≤ (Fin.cases lam arms : Fin 4 → ℕ) p/i+(Fin.cases lam arms : Fin 4 → ℕ) p%(i+1)) :
    ((∑ j, arms j%(i+1))+lam)/(i+1) = 1 →
    2*i ≤ (∑ j, arms j/(i+1))+(∑ j, arms j%(i+1))+lam →
    ∃ p : Fin 3, ((∑ j, arms j%(i+1))+lam)%(i+1) < arms p%(i+1) ∧
      i+1 ≤ arms p/i+arms p%(i+1) := by
  intro hgamma hbig
  have hli : lam/i = 0 := Nat.div_eq_of_lt (by omega)
  have hlj : lam/(i+1) = 0 := Nat.div_eq_of_lt (by omega)
  have hlr : lam%(i+1) = lam := Nat.mod_eq_of_lt (by omega)
  have hresums : (∑ j, (Fin.cases lam arms : Fin 4 → ℕ) j%(i+1)) =
      lam+(∑ j, arms j%(i+1)) := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cases_zero, Fin.cases_succ, hlr]
  have hquots : (∑ j, (Fin.cases lam arms : Fin 4 → ℕ) j/(i+1)) =
      ∑ j, arms j/(i+1) := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cases_zero, Fin.cases_succ, hlj, zero_add]
  have hgam : (∑ j, (Fin.cases lam arms : Fin 4 → ℕ) j%(i+1))/(i+1) = 1 := by
    rw [hresums, Nat.add_comm]
    exact hgamma
  have hsum : 2*i ≤ (∑ j, (Fin.cases lam arms : Fin 4 → ℕ) j/(i+1))+
      (∑ j, (Fin.cases lam arms : Fin 4 → ℕ) j%(i+1)) := by
    rw [hquots, hresums]
    omega
  obtain ⟨p,hres,hcap⟩ := fifth_test_witness_from_source (Fin.cases lam arms : Fin 4 → ℕ) i (by omega) hsource hgam hsum
  cases p using Fin.cases with
  | zero =>
    simp only [Fin.cases_zero, hli, hlr] at hcap
    omega
  | succ p =>
    refine ⟨p,?_,?_⟩
    · rw [hresums, Nat.add_comm] at hres
      simpa only [Fin.cases_succ] using hres
    · simpa using hcap

/-- The regular two-size graph case with the literal count-based source
test-5 trigger. -/
theorem regular_partition_from_source5 {m q : ℕ} (arms : Fin m → ℕ)
    (sizes : Fin (q+1) → ℕ) (i a b : ℕ) (hi : 0 < i)
    (hcenter : sizes 0 = i+1)
    (hsmall : Nat.card {k : Fin q // sizes k.succ = i} = a)
    (hlarge : Nat.card {k : Fin q // sizes k.succ = i+1} = b)
    (hvalues : ∀ k : Fin q, sizes k.succ = i ∨ sizes k.succ = i+1)
    (htotal : (i+1)+a*i+b*(i+1) = 1+∑ j, arms j)
    (htest_i : (∑ j, arms j%i)/i ≤ 1)
    (htest_j : (∑ j, arms j%(i+1))/(i+1) ≤ 1)
    (hsource5 : ∀ a b : ℕ, a ≤ i → 1 ≤ b →
      a*i+b*(i+1) = 1+∑ j, arms j →
      (∑ j, arms j%(i+1))/(i+1) = 1 →
      ∃ p : Fin m, (∑ j, arms j%(i+1))%(i+1) < arms p%(i+1) ∧
        i+1 ≤ arms p/i+arms p%(i+1)) :
    Partitionable arms sizes := by
  exact regular_case_from_conditional_test5 arms sizes i a b hi hcenter hsmall hlarge
    hvalues htotal htest_i htest_j (fifth_test_witness_from_source arms i hi hsource5)

/-- The exceptional-size graph case using tests 1, 2, and the literal
count-based trigger of source test 5, with the short arm in the center. -/
theorem exceptional_partition_from_source_tests {q : ℕ} (arms : Fin 3 → ℕ)
    (sizes : Fin (q+2) → ℕ) (i extra lam a b : ℕ)
    (hi : 2 ≤ i) (hextra : 0 < extra) (he : extra < i) (hlam : lam ≤ 1)
    (harms : ∀ p, i+2 ≤ arms p)
    (hcarryi : ((∑ j, arms j%i)+lam)/i ≤ 1)
    (htest2i : ((∑ j, arms j%i)+lam)/i = 1 →
      (∃ p, ((∑ j, arms j%i)+lam)%i < arms p%i) ∨ ((∑ j, arms j%i)+lam)%i < lam)
    (hcarryj : ((∑ j, arms j%(i+1))+lam)/(i+1) ≤ 1)
    (htest2j : ((∑ j, arms j%(i+1))+lam)/(i+1) = 1 →
      (∃ p, ((∑ j, arms j%(i+1))+lam)%(i+1) < arms p%(i+1)) ∨
        ((∑ j, arms j%(i+1))+lam)%(i+1) < lam)
    (hsource5 : ∀ a b : ℕ, a ≤ i → 1 ≤ b →
      a*i+b*(i+1) = 1+∑ j, (Fin.cases lam arms : Fin 4 → ℕ) j →
      (∑ j, (Fin.cases lam arms : Fin 4 → ℕ) j%(i+1))/(i+1) = 1 →
      ∃ p : Fin 4, (∑ j, (Fin.cases lam arms : Fin 4 → ℕ) j%(i+1))%(i+1) < (Fin.cases lam arms : Fin 4 → ℕ) p%(i+1) ∧
        i+1 ≤ (Fin.cases lam arms : Fin 4 → ℕ) p/i+(Fin.cases lam arms : Fin 4 → ℕ) p%(i+1))
    (hcenter : sizes 0 = i+1) (hextrasize : sizes 1 = extra)
    (hsmall : Nat.card {k : Fin q // sizes k.succ.succ = i} = a)
    (hlarge : Nat.card {k : Fin q // sizes k.succ.succ = i+1} = b)
    (hvalues : ∀ k : Fin q, sizes k.succ.succ = i ∨ sizes k.succ.succ = i+1)
    (htotal : (i+1)+extra+a*i+b*(i+1) = 1+lam+∑ j, arms j) :
    Partitionable (Fin.cases lam arms) sizes := by
  have hu := weak_residue_from_tests arms i lam hi hlam hcarryi htest2i
  have hv := weak_residue_from_tests arms (i+1) lam (by omega) hlam hcarryj htest2j
  have hw := fifth_test_regular_witness_with_leaf arms i lam hi hlam hsource5
  exact exceptional_partition_with_reserved_arm_weak arms sizes i extra lam a b (by omega)
    hextra he hlam harms hu hv hw hcenter hextrasize hsmall hlarge hvalues htotal

/-- The exceptional-size tripod partition from the literal source tests. -/
theorem exceptional_tripod_partition_from_source_tests {q : ℕ} (arms : Fin 3 → ℕ)
    (sizes : Fin (q+2) → ℕ) (i extra a b : ℕ)
    (hi : 2 ≤ i) (hextra : 0 < extra) (he : extra < i)
    (harms : ∀ p, i+2 ≤ arms p)
    (hcarryi : (∑ j, arms j%i)/i ≤ 1)
    (htest2i : (∑ j, arms j%i)/i = 1 →
      ∃ p, (∑ j, arms j%i)%i < arms p%i)
    (hcarryj : (∑ j, arms j%(i+1))/(i+1) ≤ 1)
    (htest2j : (∑ j, arms j%(i+1))/(i+1) = 1 →
      ∃ p, (∑ j, arms j%(i+1))%(i+1) < arms p%(i+1))
    (hsource5 : ∀ a b : ℕ, a ≤ i → 1 ≤ b →
      a*i+b*(i+1) = 1+∑ j, arms j →
      (∑ j, arms j%(i+1))/(i+1) = 1 →
      ∃ p : Fin 3, (∑ j, arms j%(i+1))%(i+1) < arms p%(i+1) ∧
        i+1 ≤ arms p/i+arms p%(i+1))
    (hcenter : sizes 0 = i+1) (hextrasize : sizes 1 = extra)
    (hsmall : Nat.card {k : Fin q // sizes k.succ.succ = i} = a)
    (hlarge : Nat.card {k : Fin q // sizes k.succ.succ = i+1} = b)
    (hvalues : ∀ k : Fin q, sizes k.succ.succ = i ∨ sizes k.succ.succ = i+1)
    (htotal : (i+1)+extra+a*i+b*(i+1) = 1+∑ j, arms j) :
    Partitionable arms sizes := by
  have hu : WeakResidue arms i 0 := weak_residue_from_tests arms i 0 hi (by omega)
    (by simpa using hcarryi) (by simpa using htest2i)
  have hv : WeakResidue arms (i+1) 0 := weak_residue_from_tests arms (i+1) 0 (by omega) (by omega)
    (by simpa using hcarryj) (by simpa using htest2j)
  have hw := fifth_test_witness_from_source arms i (by omega) hsource5
  exact exceptional_partition_weak arms sizes i extra a b (by omega) hextra he harms hu hv hw
    hcenter hextrasize hsmall hlarge hvalues htotal

end Hornak
-- ==== END HornakRegularSource ====

-- ==== BEGIN HornakReductionArithmetic ====

/-! Arithmetic for the subset-sum transformations in the Barth tripod
reduction. These lemmas do not assert the graph reduction itself. -/
namespace Hornak

def InMiddleWindow (middle short largest value : ℕ) : Prop :=
  middle+short+1 ≤ value+largest ∧ value ≤ middle

/-- A subset sum using the raised small part in the balanced partition
can be converted to one using either original part. -/
theorem middle_window_raise_small (middle short largest small large base : ℕ)
    (hsmall : short+1 ≤ small) (horder : small+2 ≤ large)
    (hmax : large ≤ largest)
    (hnew : InMiddleWindow middle short largest (base+small+1)) :
    InMiddleWindow middle short largest (base+small) ∨
      InMiddleWindow middle short largest (base+large) := by
  unfold InMiddleWindow at *
  omega

/-- The symmetric step for a subset using the lowered larger part. -/
theorem middle_window_lower_large (middle short largest small large base : ℕ)
    (hsmall : short+1 ≤ small) (horder : small+2 ≤ large)
    (hmax : large ≤ largest)
    (hnew : InMiddleWindow middle short largest (base+large-1)) :
    InMiddleWindow middle short largest (base+small) ∨
      InMiddleWindow middle short largest (base+large) := by
  unfold InMiddleWindow at *
  omega

def HasMiddleWindowSubset (middle short largest : ℕ) (parts : List ℕ) : Prop :=
  ∃ chosen : List ℕ, chosen.Sublist parts ∧ InMiddleWindow middle short largest chosen.sum

/-- Balancing two noncentral parts cannot create a middle-window subset
unless the original partition already had one. This formalizes the
subset-sum core of Claim 4 in the tripod reduction. -/
theorem middle_window_balance_transfer (middle short largest small large : ℕ)
    (rest : List ℕ) (hsmall : short+1 ≤ small) (horder : small+2 ≤ large)
    (hmax : large ≤ largest)
    (hnew : HasMiddleWindowSubset middle short largest ((small+1)::(large-1)::rest)) :
    HasMiddleWindowSubset middle short largest (small::large::rest) := by
  obtain ⟨chosen,hsub,hwindow⟩ := hnew
  rcases List.sublist_cons_iff.mp hsub with hskip | ⟨chosen',rfl,hkeep⟩
  · rcases List.sublist_cons_iff.mp hskip with hskip | ⟨tail,rfl,hkeep⟩
    · exact ⟨chosen,hskip.cons large |>.cons small,hwindow⟩
    · simp only [List.sum_cons] at hwindow
      rcases middle_window_lower_large middle short largest small large tail.sum hsmall horder hmax
          (by convert hwindow using 1; omega) with hs | hl
      · refine ⟨small::tail, (hkeep.cons large).cons_cons small,?_⟩
        simpa [List.sum_cons, Nat.add_comm] using hs
      · refine ⟨large::tail, (hkeep.cons_cons large).cons small,?_⟩
        simpa [List.sum_cons, Nat.add_comm] using hl
  · rcases List.sublist_cons_iff.mp hkeep with hskip | ⟨tail,rfl,hkeep⟩
    · simp only [List.sum_cons] at hwindow
      rcases middle_window_raise_small middle short largest small large chosen'.sum hsmall horder hmax
          (by simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hwindow) with hs | hl
      · refine ⟨small::chosen', (hskip.cons large).cons_cons small,?_⟩
        simpa [List.sum_cons, Nat.add_comm] using hs
      · refine ⟨large::chosen', (hskip.cons_cons large).cons small,?_⟩
        simpa [List.sum_cons, Nat.add_comm] using hl
    · have ht : tail.Sublist rest := List.cons_sublist_cons.mp hkeep
      refine ⟨small::large::tail, (ht.cons_cons large).cons_cons small,?_⟩
      simp only [List.sum_cons] at hwindow ⊢
      have heq : small+(large+tail.sum) = (small+1)+((large-1)+tail.sum) := by omega
      rw [heq]
      exact hwindow

/-- Decreasing the largest part and raising a smaller one cannot create a
middle-window subset where none existed before. -/
theorem middle_window_largest_transfer (middle short largest small : ℕ)
    (rest : List ℕ) (hlargest : 0 < largest)
    (hnew : HasMiddleWindowSubset middle short (largest-1) ((small+1)::rest)) :
    HasMiddleWindowSubset middle short largest (small::rest) := by
  obtain ⟨chosen,hsub,hwindow⟩ := hnew
  rcases List.sublist_cons_iff.mp hsub with hskip | ⟨tail,rfl,hkeep⟩
  · refine ⟨chosen,hskip.cons small,?_⟩
    unfold InMiddleWindow at *
    omega
  · refine ⟨small::tail,hkeep.cons_cons small,?_⟩
    simp only [List.sum_cons] at hwindow ⊢
    unfold InMiddleWindow at *
    omega

/-- The balancing operation preserves total size and strictly decreases
squared size whenever the two parts differ by at least two. -/
theorem balance_parts_measure (small large : ℕ) (h : small+2 ≤ large) :
    (small+1)+(large-1) = small+large ∧
    (small+1)^2+(large-1)^2 < small^2+large^2 := by
  have hs : large-1+1=large := by omega
  constructor
  · omega
  · nlinarith

/-- Balancing the largest part with a smaller part has the same strict
termination measure. -/
theorem reduce_largest_measure (small largest : ℕ) (h : small+2 ≤ largest) :
    (small+1)+(largest-1) = small+largest ∧
    (small+1)^2+(largest-1)^2 < small^2+largest^2 :=
  balance_parts_measure small largest h

end Hornak
-- ==== END HornakReductionArithmetic ====

-- ==== BEGIN HornakListTiling ====

/-! Prefix sums for tiling arms with arbitrary positive piece lengths. -/
namespace Hornak

def listPrefix (xs : List ℕ) (n : ℕ) : ℕ := (xs.take n).sum

theorem list_prefix_step (xs : List ℕ) (k : Fin xs.length) :
    listPrefix xs (k.val+1) = listPrefix xs k.val+xs.getD k.val 0 := by
  unfold listPrefix
  rw [List.take_succ_eq_append_getElem k.isLt, List.sum_append]
  simp [List.getD_eq_getElem?_getD]

theorem list_prefix_monotone (xs : List ℕ) : Monotone (listPrefix xs) := by
  intro a b hab
  unfold listPrefix
  have heq : b = a+(b-a) := by omega
  rw [heq, List.take_add, List.sum_append]
  omega

theorem list_piece_ordered (xs : List ℕ) (k l : Fin xs.length) (h : k < l) :
    listPrefix xs k.val+xs.getD k.val 0 ≤ listPrefix xs l.val := by
  rw [← list_prefix_step xs k]
  exact list_prefix_monotone xs (by omega)

theorem list_piece_cover (xs : List ℕ) (hpos : ∀ x ∈ xs, 0 < x)
    (n : ℕ) (hn : n < xs.sum) :
    ∃ k : Fin xs.length, listPrefix xs k.val ≤ n ∧ n < listPrefix xs k.val+xs.getD k.val 0 := by
  induction xs generalizing n with
  | nil => simp at hn
  | cons x xs ih =>
    have hx : 0 < x := hpos x (by simp)
    by_cases h : n < x
    · refine ⟨⟨0,by simp⟩,?_,?_⟩ <;> simp [listPrefix, h]
    · have hn' : n-x < xs.sum := by simp only [List.sum_cons] at hn; omega
      obtain ⟨k,hklo,hkhi⟩ := ih (fun y hy => hpos y (by simp [hy])) (n-x) hn'
      refine ⟨k.succ,?_,?_⟩
      · simp only [Fin.val_succ, listPrefix, List.take_succ_cons, List.sum_cons] at ⊢
        change x+listPrefix xs k.val ≤ n
        omega
      · simp only [Fin.val_succ, listPrefix, List.take_succ_cons, List.sum_cons] at ⊢
        change n < x+listPrefix xs k.val+xs.getD k.val 0
        omega

theorem list_piece_end_le (xs : List ℕ) (k : Fin xs.length) :
    listPrefix xs k.val+xs.getD k.val 0 ≤ xs.sum := by
  rw [← list_prefix_step xs k]
  have h := list_prefix_monotone xs (show k.val+1 ≤ xs.length by omega)
  simpa [listPrefix] using h

/-- Any lists of positive pieces whose sums fit the arms produce actual
connected graph partitions, with the unused prefixes joined at the center. -/
theorem realize_list_allocations {m : ℕ} (arms : Fin m → ℕ) (pieces : Fin m → List ℕ)
    (hpos : ∀ j x, x ∈ pieces j → 0 < x)
    (hfit : ∀ j, (pieces j).sum ≤ arms j) :
    let cut : Fin m → ℕ := fun j => arms j-(pieces j).sum
    let labels := Σ j, Fin (pieces j).length
    let e := Fintype.equivFin labels
    Partitionable arms (Fin.cases (1+∑ j, cut j)
      (fun k => (pieces (e.symm k).1).getD (e.symm k).2.val 0)) := by
  classical
  dsimp only
  let cut : Fin m → ℕ := fun j => arms j-(pieces j).sum
  let labels := Σ j, Fin (pieces j).length
  let e := Fintype.equivFin labels
  let host := fun k : Fin (Fintype.card labels) => (e.symm k).1
  let lo := fun k : Fin (Fintype.card labels) =>
    cut (host k)+listPrefix (pieces (host k)) (e.symm k).2.val
  let high := fun k : Fin (Fintype.card labels) =>
    lo k+(pieces (host k)).getD (e.symm k).2.val 0
  change Partitionable arms (Fin.cases (1+∑ j, cut j)
    (fun k => (pieces (host k)).getD (e.symm k).2.val 0))
  have hcut (j : Fin m) : cut j ≤ arms j := Nat.sub_le _ _
  have htotal (j : Fin m) : cut j+(pieces j).sum = arms j := by
    dsimp [cut]
    exact Nat.sub_add_cancel (hfit j)
  have hinter (k : Fin (Fintype.card labels)) :
      cut (host k) ≤ lo k ∧ lo k < high k ∧ high k ≤ arms (host k) := by
    have hend := list_piece_end_le (pieces (host k)) (e.symm k).2
    have hp : 0 < (pieces (host k)).getD (e.symm k).2.val 0 := by
      have hh := hpos (host k) _ (List.get_mem (pieces (host k)) (e.symm k).2)
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (e.symm k).2.isLt]
      exact hh
    dsimp [lo,high]
    have ht := htotal (host k)
    omega
  have hcover (j : Fin m) (n : ℕ) (hn : cut j ≤ n) (hbound : n < arms j) :
      ∃ k, host k = j ∧ lo k ≤ n ∧ n < high k := by
    have hused : n-cut j < (pieces j).sum := by have := htotal j; omega
    obtain ⟨r,hrlo,hrhi⟩ := list_piece_cover (pieces j) (hpos j) (n-cut j) hused
    let label : labels := ⟨j,r⟩
    refine ⟨e label, ?_, ?_, ?_⟩
    · simp [host, label]
    · change cut ((e.symm (e label)).1) + listPrefix (pieces (e.symm (e label)).1) (e.symm (e label)).2.val ≤ n
      rw [e.symm_apply_apply]
      change cut j+listPrefix (pieces j) r.val ≤ n
      omega
    · change n < cut ((e.symm (e label)).1) + listPrefix (pieces (e.symm (e label)).1) (e.symm (e label)).2.val + (pieces (e.symm (e label)).1).getD (e.symm (e label)).2.val 0
      have he : e.symm (e label) = label := e.symm_apply_apply label
      have hsnd := congrArg (fun z : labels => z.2.val) he
      have hfst := congrArg (fun z : labels => z.1) he
      change (e.symm (e label)).2.val = r.val at hsnd
      change (e.symm (e label)).1 = j at hfst
      rw [hsnd, hfst]
      omega
  have hdisj (k l : Fin (Fintype.card labels)) (hne : k ≠ l) (hsame : host k = host l) :
      high k ≤ lo l ∨ high l ≤ lo k := by
    have hidx : (e.symm k).2.val ≠ (e.symm l).2.val := by
      intro he
      apply hne
      apply e.symm.injective
      change (e.symm k).1 = (e.symm l).1 at hsame
      apply Sigma.ext hsame
      apply (Fin.heq_ext_iff (congrArg (fun j => (pieces j).length) hsame)).2
      exact he
    rcases lt_or_gt_of_ne hidx with h | h
    · left
      have hl : (e.symm l).2.val < (pieces (host k)).length := by
        rw [hsame]
        exact (e.symm l).2.isLt
      have hh := list_piece_ordered (pieces (host k)) (e.symm k).2 ⟨(e.symm l).2.val,hl⟩ (by exact h)
      dsimp [high,lo]
      rw [← hsame]
      simpa only [Fin.val_mk, Nat.add_assoc] using Nat.add_le_add_left hh (cut (host k))
    · right
      have hk : (e.symm k).2.val < (pieces (host l)).length := by
        rw [← hsame]
        exact (e.symm k).2.isLt
      have hh := list_piece_ordered (pieces (host l)) (e.symm l).2 ⟨(e.symm k).2.val,hk⟩ (by exact h)
      dsimp [high,lo]
      rw [hsame]
      simpa only [Fin.val_mk, Nat.add_assoc] using Nat.add_le_add_left hh (cut (host l))
  have h := partition_of_interval_tiling arms cut host lo high hcut hinter hcover hdisj
  simpa only [high, lo, Nat.add_sub_cancel_left] using h

end Hornak
-- ==== END HornakListTiling ====

-- ==== BEGIN HornakReductionGraph ====

/-! Structural steps for reducing arbitrary connected partitions to arm
packing and finite subset sums. -/
namespace Hornak

/-- Every noncentral connected class in a graph partition has a unique
host arm. -/
theorem partition_hosts {m p : ℕ} (arms : Fin m → ℕ) (sizes : Fin p → ℕ)
    (hpart : Partitionable arms sizes) :
    ∃ color : Vertex arms → Fin p,
      (∀ k, Fintype.card {v : Vertex arms // color v = k} = sizes k ∧
        ((graph arms).induce {v | color v = k}).Connected) ∧
      ∃ host : {k : Fin p // k ≠ color none} → Fin m,
        ∀ (k : {k : Fin p // k ≠ color none}) v, color v = k.val →
          branch v = some (host k) := by
  classical
  obtain ⟨color,hcolor⟩ := hpart
  refine ⟨color,hcolor,?_⟩
  have hhost (k : {k : Fin p // k ≠ color none}) :
      ∃ i : Fin m, ∀ v, color v = k.val → branch v = some i := by
    apply connected_piece_has_arm {v | color v = k.val}
    · change color none ≠ k.val
      exact Ne.symm k.property
    · exact (hcolor k.val).2
  choose host hhost using hhost
  exact ⟨host,hhost⟩

/-- Vertices in a specified arm are in bijection with positions along it. -/
noncomputable def armVertexEquiv {m : ℕ} (arms : Fin m → ℕ) (i : Fin m) :
    Fin (arms i) ≃ {v : Vertex arms // branch v = some i} := by
  let f : Fin (arms i) → {v : Vertex arms // branch v = some i} :=
    fun p => ⟨some ⟨i,p⟩,rfl⟩
  apply Equiv.ofBijective f
  constructor
  · intro p q h
    have hh := congrArg Subtype.val h
    have hs := Option.some.inj hh
    exact (Sigma.mk.inj_iff.mp hs).2 |> eq_of_heq
  · rintro ⟨v,hv⟩
    cases v with
    | none => simp [branch] at hv
    | some v =>
      rcases v with ⟨j,p⟩
      have hj : j=i := by simpa [branch] using hv
      subst j
      exact ⟨p,rfl⟩

/-- The total cardinality of a collection of distinct noncentral classes
hosted by one arm is at most the size of that arm. -/
theorem hosted_classes_fit {m p : ℕ} (arms : Fin m → ℕ)
    (sizes : Fin p → ℕ) (color : Vertex arms → Fin p)
    (hcard : ∀ k, Fintype.card {v : Vertex arms // color v = k} = sizes k)
    (host : {k : Fin p // k ≠ color none} → Fin m)
    (hhost : ∀ (k : {k : Fin p // k ≠ color none}) v, color v = k.val →
      branch v = some (host k)) (i : Fin m) :
    (∑ k : {k : {k : Fin p // k ≠ color none} // host k = i}, sizes k.val.val) ≤ arms i := by
  classical
  let I := {k : {k : Fin p // k ≠ color none} // host k = i}
  let V := Σ k : I, {v : Vertex arms // color v = k.val.val}
  let f : V → {v : Vertex arms // branch v = some i} := fun z =>
    ⟨z.2.val, by have h := hhost z.1.val z.2.val z.2.property; simpa [z.1.property] using h⟩
  have hinj : Function.Injective f := by
    intro x y hxy
    have hv : x.2.val = y.2.val := congrArg Subtype.val hxy
    have hk : x.1 = y.1 := by
      apply Subtype.ext
      apply Subtype.ext
      have hx := x.2.property
      have hy := y.2.property
      rw [hv] at hx
      exact hx.symm.trans hy
    cases x with
    | mk xk xv =>
      cases y with
      | mk yk yv =>
        dsimp at hk
        subst yk
        have he : xv = yv := Subtype.ext hv
        subst yv
        rfl
  have hle := Fintype.card_le_of_injective f hinj
  have hV : Fintype.card V = ∑ k : I, sizes k.val.val := by
    simp only [V, Fintype.card_sigma]
    apply Finset.sum_congr rfl
    intro k _
    exact hcard k.val.val
  have htarget : Fintype.card {v : Vertex arms // branch v = some i} = arms i := by
    simpa using (Fintype.card_congr (armVertexEquiv arms i)).symm
  rw [hV, htarget] at hle
  exact hle

/-- Every connected partition induces an arm packing of all classes
except the one containing the center. -/
theorem partition_induces_arm_packing {m p : ℕ} (arms : Fin m → ℕ) (sizes : Fin p → ℕ)
    (hpart : Partitionable arms sizes) :
    ∃ color : Vertex arms → Fin p,
      (∀ k, Fintype.card {v : Vertex arms // color v = k} = sizes k ∧
        ((graph arms).induce {v | color v = k}).Connected) ∧
      ∃ host : {k : Fin p // k ≠ color none} → Fin m,
        ∀ i : Fin m,
          (∑ k : {k : {k : Fin p // k ≠ color none} // host k = i}, sizes k.val.val) ≤ arms i := by
  obtain ⟨color,hcolor,host,hhost⟩ := partition_hosts arms sizes hpart
  refine ⟨color,hcolor,host,?_⟩
  intro i
  exact hosted_classes_fit arms sizes color (fun k => (hcolor k).1) host hhost i

end Hornak
-- ==== END HornakReductionGraph ====

-- ==== BEGIN HornakAssignment ====

/-! Converting a finite arm assignment into lists of pieces. -/
namespace Hornak

noncomputable def hostPieceList {m q : ℕ} (host : Fin q → Fin m)
    (sizes : Fin q → ℕ) (j : Fin m) : List ℕ :=
  List.ofFn (fun k : Fin (Fintype.card {t // host t = j}) =>
    sizes ((Fintype.equivFin {t // host t = j}).symm k).val)

theorem host_piece_list_sum {m q : ℕ} (host : Fin q → Fin m)
    (sizes : Fin q → ℕ) (j : Fin m) :
    (hostPieceList host sizes j).sum = ∑ t : {t // host t = j}, sizes t.val := by
  classical
  unfold hostPieceList
  rw [List.sum_ofFn]
  exact Fintype.sum_equiv (Fintype.equivFin {t // host t = j}).symm _ _ (by intro k; rfl)

theorem host_piece_list_positive {m q : ℕ} (host : Fin q → Fin m)
    (sizes : Fin q → ℕ) (hpos : ∀ t, 0 < sizes t) (j : Fin m) :
    ∀ x ∈ hostPieceList host sizes j, 0 < x := by
  intro x hx
  rcases List.mem_ofFn.mp hx with ⟨k,rfl⟩
  exact hpos _

noncomputable def hostPieceIndexEquiv {m q : ℕ} (host : Fin q → Fin m)
    (sizes : Fin q → ℕ) (j : Fin m) :
    Fin (hostPieceList host sizes j).length ≃ {t // host t = j} := by
  let hc : (hostPieceList host sizes j).length = Fintype.card {t // host t = j} := by
    simp [hostPieceList]
  exact (finCongr hc).trans (Fintype.equivFin {t // host t = j}).symm

theorem host_piece_index_value {m q : ℕ} (host : Fin q → Fin m)
    (sizes : Fin q → ℕ) (j : Fin m) (k : Fin (hostPieceList host sizes j).length) :
    (hostPieceList host sizes j).getD k.val 0 = sizes (hostPieceIndexEquiv host sizes j k).val := by
  classical
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem k.isLt]
  simp only [Option.getD_some]
  unfold hostPieceList at *
  rw [List.getElem_ofFn]
  congr 2

/-- Reindexing piece labels by a bijection preserves graph realizability. -/
theorem partitionable_relabel {m p q : ℕ} (arms : Fin m → ℕ)
    (sizes : Fin p → ℕ) (sizes' : Fin q → ℕ) (e : Fin p ≃ Fin q)
    (he : ∀ k, sizes' (e k) = sizes k)
    (hpart : Partitionable arms sizes) : Partitionable arms sizes' := by
  obtain ⟨color,hcolor⟩ := hpart
  refine ⟨fun v => e (color v),?_⟩
  intro k
  have hset : {v : Vertex arms | e (color v) = k} = {v | color v = e.symm k} := by
    ext v
    constructor
    · intro h
      apply e.injective
      simpa using h
    · intro h
      change color v = e.symm k at h
      change e (color v) = k
      rw [h,e.apply_symm_apply]
  have hcard : Fintype.card {v : Vertex arms // e (color v) = k} =
      Fintype.card {v : Vertex arms // color v = e.symm k} :=
    Fintype.card_congr (Equiv.subtypeEquivRight (fun v => by have := congrArg (fun S : Set (Vertex arms) => v ∈ S) hset; simpa using this))
  have hs : sizes' k = sizes (e.symm k) := by simpa using he (e.symm k)
  constructor
  · rw [hcard, (hcolor (e.symm k)).1, hs]
  · rw [hset]
    exact (hcolor (e.symm k)).2

/-- Any capacity-respecting assignment of positive noncentral parts to
arms gives a connected graph partition with the requested central size. -/
theorem partition_from_assignment {m q : ℕ} (arms : Fin m → ℕ)
    (center : ℕ) (sizes : Fin q → ℕ) (host : Fin q → Fin m)
    (hpos : ∀ k, 0 < sizes k)
    (hfit : ∀ j, (∑ t : {t // host t = j}, sizes t.val) ≤ arms j)
    (htotal : center+(∑ k, sizes k) = 1+∑ j, arms j) :
    Partitionable arms (Fin.cases center sizes) := by
  classical
  let pieces := hostPieceList host sizes
  let cut : Fin m → ℕ := fun j => arms j-(pieces j).sum
  let labels := Σ j, Fin (pieces j).length
  let e := Fintype.equivFin labels
  have hp : ∀ j x, x ∈ pieces j → 0 < x := host_piece_list_positive host sizes hpos
  have hf : ∀ j, (pieces j).sum ≤ arms j := by
    intro j
    rw [host_piece_list_sum]
    exact hfit j
  have hpSum : (∑ j, (pieces j).sum) = ∑ k, sizes k := by
    simp only [pieces, host_piece_list_sum]
    calc
      (∑ j, ∑ t : {t // host t = j}, sizes t.val) =
          ∑ z : (Σ j, {t // host t = j}), sizes z.2.val :=
        (Fintype.sum_sigma (fun z : (Σ j, {t // host t = j}) => sizes z.2.val)).symm
      _ = ∑ k, sizes k := (Equiv.sigmaFiberEquiv host).sum_comp sizes
  have hc : 1+∑ j, cut j = center := by
    have hsum : (∑ j, cut j)+(∑ j, (pieces j).sum) = ∑ j, arms j := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      dsimp [cut]
      exact Nat.sub_add_cancel (hf j)
    omega
  have hpart := realize_list_allocations arms pieces hp hf
  change Partitionable arms (Fin.cases (1+∑ j, cut j)
    (fun k => (pieces (e.symm k).1).getD (e.symm k).2.val 0)) at hpart
  let labelsEquiv : labels ≃ Fin q :=
    (Equiv.sigmaCongrRight (hostPieceIndexEquiv host sizes)).trans (Equiv.sigmaFiberEquiv host)
  let indexEquiv : Fin (Fintype.card labels) ≃ Fin q := e.symm.trans labelsEquiv
  let fullEquiv : Fin (Fintype.card labels+1) ≃ Fin (q+1) :=
    (finSuccEquiv _).trans ((Equiv.optionCongr indexEquiv).trans (finSuccEquiv _).symm)
  apply partitionable_relabel arms _ (Fin.cases center sizes) fullEquiv _ hpart
  intro k
  cases k using Fin.cases with
  | zero =>
    change center = 1+∑ j, cut j
    exact hc.symm
  | succ k =>
    change sizes (indexEquiv k) = (pieces (e.symm k).1).getD (e.symm k).2.val 0
    change sizes (hostPieceIndexEquiv host sizes (e.symm k).1 (e.symm k).2).val = _
    exact (host_piece_index_value host sizes (e.symm k).1 (e.symm k).2).symm

/-- A connected partition whose first part contains the center induces a
capacity-respecting assignment of all other parts. -/
theorem centered_partition_to_assignment {m q : ℕ} (arms : Fin m → ℕ)
    (center : ℕ) (sizes : Fin q → ℕ)
    (color : Vertex arms → Fin (q+1))
    (hcolor : ∀ k, Fintype.card {v : Vertex arms // color v = k} = Fin.cases center sizes k ∧
      ((graph arms).induce {v | color v = k}).Connected)
    (hcenter : color none = 0) :
    ∃ host : Fin q → Fin m, ∀ j,
      (∑ t : {t // host t = j}, sizes t.val) ≤ arms j := by
  classical
  have hhost (k : {k : Fin (q+1) // k ≠ color none}) :
      ∃ i : Fin m, ∀ v, color v = k.val → branch v = some i := by
    apply connected_piece_has_arm {v | color v = k.val}
    · change color none ≠ k.val
      exact Ne.symm k.property
    · exact (hcolor k.val).2
  choose host0 hhost using hhost
  let step : Fin q → {k : Fin (q+1) // k ≠ color none} := fun k =>
    ⟨k.succ, by rw [hcenter]; exact Fin.succ_ne_zero k⟩
  have hstep : Function.Bijective step := by
    constructor
    · intro a b hab
      have hh := congrArg Subtype.val hab
      exact (Fin.succ_injective q) hh
    · rintro ⟨k,hk⟩
      cases k using Fin.cases with
      | zero => exact (hk hcenter.symm).elim
      | succ k => exact ⟨k,Subtype.ext rfl⟩
  let e : Fin q ≃ {k : Fin (q+1) // k ≠ color none} := Equiv.ofBijective step hstep
  let host : Fin q → Fin m := fun k => host0 (e k)
  refine ⟨host,?_⟩
  intro j
  let ej : {t // host t = j} ≃ {k : {k : Fin (q+1) // k ≠ color none} // host0 k = j} :=
    Equiv.subtypeEquiv e (fun _ => Iff.rfl)
  have hh := hosted_classes_fit arms (Fin.cases center sizes) color
    (fun k => (hcolor k).1) host0 hhost j
  have heq : (∑ t : {t // host t = j}, sizes t.val) =
      ∑ k : {k : {k : Fin (q+1) // k ≠ color none} // host0 k = j},
        Fin.cases center sizes k.val.val := by
    apply Fintype.sum_equiv ej
    intro t
    rfl
  rw [heq]
  exact hh

/-- Replacing one assigned part by a no-larger former center part keeps
every arm within capacity and transfers the size difference to the center. -/
theorem assignment_swap_larger_center {m q : ℕ} (arms : Fin m → ℕ)
    (center : ℕ) (sizes : Fin q → ℕ) (host : Fin q → Fin m) (t : Fin q)
    (hlarge : center ≤ sizes t)
    (hfit : ∀ j, (∑ k : {k // host k = j}, sizes k.val) ≤ arms j) :
    (∀ j, (∑ k : {k // host k = j}, (Function.update sizes t center) k.val) ≤ arms j) ∧
    sizes t+(∑ k, (Function.update sizes t center) k) = center+∑ k, sizes k := by
  classical
  constructor
  · intro j
    calc
      (∑ k : {k // host k = j}, (Function.update sizes t center) k.val) ≤
          ∑ k : {k // host k = j}, sizes k.val := by
        apply Finset.sum_le_sum
        intro k _
        by_cases h : k.val=t
        · subst t
          simpa using hlarge
        · simp [Function.update_of_ne h]
      _ ≤ arms j := hfit j
  · have hh := sum_update_balance Finset.univ sizes t (Finset.mem_univ t) center
    change (∑ k, Function.update sizes t center k)+sizes t = (∑ k, sizes k)+center at hh
    omega

/-- Label the indices other than a chosen center by a standard finite type. -/
noncomputable def otherLabelsEquiv {q : ℕ} (c : Fin (q+1)) :
    Fin q ≃ {k : Fin (q+1) // k ≠ c} := by
  let f : Fin q → {k : Fin (q+1) // k ≠ c} := fun k => ⟨c.succAbove k, Fin.succAbove_ne c k⟩
  apply Equiv.ofBijective f
  constructor
  · intro a b hab
    have hh := congrArg Subtype.val hab
    exact Fin.succAbove_right_injective hh
  · rintro ⟨k,hk⟩
    let e := finSuccEquiv' c
    cases he : e k with
    | none =>
      have hh := e.symm_apply_apply k
      rw [he, finSuccEquiv'_symm_none] at hh
      exact (hk hh.symm).elim
    | some t =>
      refine ⟨t,?_⟩
      apply Subtype.ext
      have hh := e.symm_apply_apply k
      rw [he, finSuccEquiv'_symm_some] at hh
      exact hh

/-- Every connected partition can be encoded as a finite arm assignment,
with the actual central class singled out. -/
theorem partition_assignment_at_center {m q : ℕ} (arms : Fin m → ℕ)
    (sizes : Fin (q+1) → ℕ) (hpart : Partitionable arms sizes) :
    ∃ c : Fin (q+1), ∃ host : Fin q → Fin m,
      ∀ j, (∑ t : {t // host t = j}, sizes (otherLabelsEquiv c t.val).val) ≤ arms j := by
  classical
  obtain ⟨color,hcolor,host0,hhost⟩ := partition_hosts arms sizes hpart
  let c := color none
  let e := otherLabelsEquiv c
  let host : Fin q → Fin m := fun k => host0 (e k)
  refine ⟨c,host,?_⟩
  intro j
  let ej : {t // host t = j} ≃ {k : {k : Fin (q+1) // k ≠ color none} // host0 k = j} :=
    Equiv.subtypeEquiv e (fun _ => Iff.rfl)
  have hh := hosted_classes_fit arms sizes color (fun k => (hcolor k).1) host0 hhost j
  have heq : (∑ t : {t // host t = j}, sizes (e t.val).val) =
      ∑ k : {k : {k : Fin (q+1) // k ≠ color none} // host0 k = j}, sizes k.val.val := by
    apply Fintype.sum_equiv ej
    intro t
    rfl
  exact heq.trans_le hh

/-- Swapping the former center label with a target label reindexes the
remaining labels without losing or duplicating any part. -/
noncomputable def swapOtherLabels {q : ℕ} (c t : Fin (q+1)) :
    {k : Fin (q+1) // k ≠ c} ≃ {k : Fin (q+1) // k ≠ t} := by
  classical
  apply Equiv.subtypeEquiv (Equiv.swap c t)
  intro k
  simp only [ne_eq, Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]

/-- When the target part is no smaller than the old central part, the
old arm allocation can be reindexed to reserve the target for the center. -/
theorem assignment_reserve_target {m q : ℕ} (arms : Fin m → ℕ)
    (sizes : Fin (q+1) → ℕ) (c t : Fin (q+1))
    (host : {k : Fin (q+1) // k ≠ c} → Fin m)
    (hlarge : sizes c ≤ sizes t)
    (hfit : ∀ j, (∑ k : {k : {k : Fin (q+1) // k ≠ c} // host k = j}, sizes k.val.val) ≤ arms j) :
    ∃ host' : {k : Fin (q+1) // k ≠ t} → Fin m,
      ∀ j, (∑ k : {k : {k : Fin (q+1) // k ≠ t} // host' k = j}, sizes k.val.val) ≤ arms j := by
  classical
  let e := swapOtherLabels c t
  let host' : {k : Fin (q+1) // k ≠ t} → Fin m := fun k => host (e.symm k)
  refine ⟨host',?_⟩
  intro j
  let ej : {k : {k : Fin (q+1) // k ≠ c} // host k = j} ≃
      {k : {k : Fin (q+1) // k ≠ t} // host' k = j} :=
    Equiv.subtypeEquiv e (by intro k; simp [host'])
  have hs : (∑ k : {k : {k : Fin (q+1) // k ≠ t} // host' k = j}, sizes k.val.val) =
      ∑ k : {k : {k : Fin (q+1) // k ≠ c} // host k = j}, sizes (e k.val).val := by
    symm
    exact Fintype.sum_equiv ej _ _ (by intro k; rfl)
  rw [hs]
  calc
    (∑ k : {k : {k : Fin (q+1) // k ≠ c} // host k = j}, sizes (e k.val).val) ≤
        ∑ k : {k : {k : Fin (q+1) // k ≠ c} // host k = j}, sizes k.val.val := by
      apply Finset.sum_le_sum
      intro k _
      change sizes ((Equiv.swap c t) k.val.val) ≤ sizes k.val.val
      by_cases ht : k.val.val=t
      · subst t
        simpa using hlarge
      · have hc : k.val.val ≠ c := k.val.property
        rw [Equiv.swap_apply_of_ne_of_ne hc ht]
    _ ≤ arms j := hfit j

/-- The arm assignment induced by any partition can reserve any largest
part for the center. -/
theorem partition_assigns_with_largest_center {m q : ℕ} (arms : Fin m → ℕ)
    (sizes : Fin (q+1) → ℕ) (t : Fin (q+1))
    (hmax : ∀ k, sizes k ≤ sizes t) (hpart : Partitionable arms sizes) :
    ∃ host : {k : Fin (q+1) // k ≠ t} → Fin m,
      ∀ j, (∑ k : {k : {k : Fin (q+1) // k ≠ t} // host k = j}, sizes k.val.val) ≤ arms j := by
  classical
  obtain ⟨color,hcolor,host,hhost⟩ := partition_hosts arms sizes hpart
  have hfit := hosted_classes_fit arms sizes color (fun k => (hcolor k).1) host hhost
  exact assignment_reserve_target arms sizes (color none) t host (hmax (color none)) hfit

end Hornak
-- ==== END HornakAssignment ====

-- ==== BEGIN HornakSubset ====

/-! Subset-sum characterization ingredients for the tripod reduction. -/
namespace Hornak

/-- If every part is larger than the short arm, any realizable partition
has a subset of noncentral parts in the Barth middle-arm window. -/
theorem tripod_partition_has_middle_subset {q : ℕ} (arms : Fin 3 → ℕ)
    (sizes : Fin (q+1) → ℕ) (t : Fin (q+1))
    (hmax : ∀ k, sizes k ≤ sizes t)
    (hshort : ∀ k, arms 2 < sizes k)
    (htotal : (∑ k, sizes k) = 1+∑ j, arms j)
    (hpart : Partitionable arms sizes) :
    ∃ chosen : Finset {k : Fin (q+1) // k ≠ t},
      InMiddleWindow (arms 1) (arms 2) (sizes t) (∑ k ∈ chosen, sizes k.val) := by
  classical
  obtain ⟨host,hfit⟩ := partition_assigns_with_largest_center arms sizes t hmax hpart
  let I := {k : Fin (q+1) // k ≠ t}
  let chosen : Finset I := Finset.univ.filter (fun k => host k = 1)
  have hno : IsEmpty {k : I // host k = 2} := by
    constructor
    rintro ⟨k,hk⟩
    have hh : (∑ u : {u : I // host u = 2}, sizes u.val.val) ≤ arms 2 := hfit 2
    have hsingle : sizes k.val ≤ ∑ u : {u : I // host u = 2}, sizes u.val.val := by
      have hu : (⟨k,hk⟩ : {u : I // host u = 2}) ∈ Finset.univ := Finset.mem_univ _
      exact Finset.single_le_sum (f := fun u : {u : I // host u = 2} => sizes u.val.val)
        (fun _ _ => Nat.zero_le _) hu
    have h := hshort k.val
    omega
  have hzero : (∑ k : {k : I // host k = 2}, sizes k.val.val) = 0 := by
    exact Fintype.sum_empty _
  have hrest : (∑ k : I, sizes k.val)+sizes t = ∑ k, sizes k := by
    have he := Finset.sum_erase_add Finset.univ sizes (Finset.mem_univ t)
    have hs : (∑ k ∈ Finset.univ.erase t, sizes k) = ∑ k : I, sizes k.val := by
      apply Finset.sum_subtype
      intro k
      simp
    omega
  have hall : (∑ k : I, sizes k.val) = ∑ j : Fin 3, ∑ k : {k : I // host k = j}, sizes k.val.val := by
    calc
      (∑ k : I, sizes k.val) = ∑ z : (Σ j : Fin 3, {k : I // host k = j}), sizes z.2.val.val :=
        ((Equiv.sigmaFiberEquiv host).sum_comp (fun k : I => sizes k.val)).symm
      _ = ∑ j : Fin 3, ∑ k : {k : I // host k = j}, sizes k.val.val :=
        Fintype.sum_sigma _
  have hchosen : (∑ k ∈ chosen, sizes k.val) =
      ∑ k : {k : I // host k = 1}, sizes k.val.val := by
    apply Finset.sum_subtype
    intro k
    simp [chosen]
  refine ⟨chosen,?_⟩
  unfold InMiddleWindow
  rw [hchosen]
  have hm : (∑ k : {k : I // host k = 1}, sizes k.val.val) ≤ arms 1 := hfit 1
  have hl : (∑ k : {k : I // host k = 0}, sizes k.val.val) ≤ arms 0 := hfit 0
  rw [Fin.sum_univ_three] at hall
  rw [hzero] at hall
  have ht := htotal
  rw [Fin.sum_univ_three] at ht
  omega

/-- A middle-window subset gives a capacity-respecting assignment on the
two longer arms and hence a connected tripod partition. -/
theorem middle_subset_realizes_tripod {q : ℕ} (arms : Fin 3 → ℕ)
    (sizes : Fin (q+1) → ℕ) (t : Fin (q+1))
    (hpos : ∀ k, 0 < sizes k)
    (htotal : (∑ k, sizes k) = 1+∑ j, arms j)
    (chosen : Finset {k : Fin (q+1) // k ≠ t})
    (hwindow : InMiddleWindow (arms 1) (arms 2) (sizes t) (∑ k ∈ chosen, sizes k.val)) :
    Partitionable arms sizes := by
  classical
  let I := {k : Fin (q+1) // k ≠ t}
  let e : Fin q ≃ I := otherLabelsEquiv t
  let rest : Fin q → ℕ := fun k => sizes (e k).val
  let host : Fin q → Fin 3 := fun k => if e k ∈ chosen then 1 else 0
  have hrest : (∑ k, rest k)+sizes t = ∑ k, sizes k := by
    have he := Finset.sum_erase_add Finset.univ sizes (Finset.mem_univ t)
    have hs : (∑ k ∈ Finset.univ.erase t, sizes k) = ∑ k : I, sizes k.val := by
      apply Finset.sum_subtype
      intro k
      simp
    have hr : (∑ k, rest k) = ∑ k : I, sizes k.val := e.sum_comp (fun k => sizes k.val)
    omega
  have hchosen : (∑ k : {k // host k = 1}, rest k.val) = ∑ k ∈ chosen, sizes k.val := by
    let ej : {k // host k = 1} ≃ {k : I // k ∈ chosen} :=
      Equiv.subtypeEquiv e (by intro k; simp [host])
    calc
      (∑ k : {k // host k = 1}, rest k.val) = ∑ k : {k : I // k ∈ chosen}, sizes k.val.val := by
        apply Fintype.sum_equiv ej
        intro k
        rfl
      _ = ∑ k ∈ chosen, sizes k.val := by
        symm
        exact Finset.sum_subtype chosen (by intro k; rfl) (fun k => sizes k.val)
  have hsum : (∑ k : {k // host k = 0}, rest k.val) +
      (∑ k : {k // host k = 1}, rest k.val) = ∑ k, rest k := by
    have he := (Equiv.sigmaFiberEquiv host).sum_comp rest
    rw [Fintype.sum_sigma, Fin.sum_univ_three] at he
    have hz : IsEmpty {k // host k = 2} := by
      constructor
      rintro ⟨k,hk⟩
      dsimp [host] at hk
      split_ifs at hk <;> contradiction
    have hzsum : (∑ k : {k // host k = 2}, rest k.val) = 0 := Fintype.sum_empty _
    change (∑ k : {k // host k = 0}, rest k.val) +
      (∑ k : {k // host k = 1}, rest k.val) +
      (∑ k : {k // host k = 2}, rest k.val) = ∑ k, rest k at he
    rw [hzsum] at he
    omega
  have hf : ∀ j, (∑ k : {k // host k = j}, rest k.val) ≤ arms j := by
    intro j
    fin_cases j
    · change (∑ k : {k // host k = 0}, rest k.val) ≤ arms 0
      unfold InMiddleWindow at hwindow
      have ht := htotal
      rw [Fin.sum_univ_three] at ht
      omega
    · change (∑ k : {k // host k = 1}, rest k.val) ≤ arms 1
      unfold InMiddleWindow at hwindow
      omega
    · change (∑ k : {k // host k = 2}, rest k.val) ≤ arms 2
      have hz : IsEmpty {k // host k = 2} := by
        constructor
        rintro ⟨k,hk⟩
        dsimp [host] at hk
        split_ifs at hk <;> contradiction
      simp
  have ht : sizes t+(∑ k, rest k) = 1+∑ j, arms j := by omega
  have hp : ∀ k, 0 < rest k := fun k => hpos _
  have hpart := partition_from_assignment arms (sizes t) rest host hp hf ht
  let full : Fin (q+1) ≃ Fin (q+1) := (finSuccEquiv q).trans (finSuccEquiv' t).symm
  apply partitionable_relabel arms (Fin.cases (sizes t) rest) sizes full _ hpart
  intro k
  cases k using Fin.cases with
  | zero => rfl
  | succ k => rfl

/-- Barth's middle-window criterion for tripod partitions whose parts all
exceed the shortest arm, with an arbitrary choice of a largest part. -/
theorem tripod_middle_subset_iff {q : ℕ} (arms : Fin 3 → ℕ)
    (sizes : Fin (q+1) → ℕ) (t : Fin (q+1))
    (hmax : ∀ k, sizes k ≤ sizes t)
    (hshort : ∀ k, arms 2 < sizes k)
    (htotal : (∑ k, sizes k) = 1+∑ j, arms j) :
    Partitionable arms sizes ↔
      ∃ chosen : Finset {k : Fin (q+1) // k ≠ t},
        InMiddleWindow (arms 1) (arms 2) (sizes t) (∑ k ∈ chosen, sizes k.val) := by
  constructor
  · exact tripod_partition_has_middle_subset arms sizes t hmax hshort htotal
  · rintro ⟨chosen,hwindow⟩
    exact middle_subset_realizes_tripod arms sizes t (fun k => by have h := hshort k; omega)
      htotal chosen hwindow

end Hornak
-- ==== END HornakSubset ====

-- ==== BEGIN HornakCoarsen ====

/-! Refining arm-assigned pieces, a step in Barth's partition reduction. -/
namespace Hornak

/-- When the first part is largest, a realizable partition has an arm
assignment for all the remaining parts with that part reserved centrally. -/
theorem largest_first_to_assignment {m q : ℕ} (arms : Fin m → ℕ)
    (center : ℕ) (sizes : Fin q → ℕ)
    (hmax : ∀ k, sizes k ≤ center)
    (hpart : Partitionable arms (Fin.cases center sizes)) :
    ∃ host : Fin q → Fin m, ∀ j,
      (∑ k : {k // host k = j}, sizes k.val) ≤ arms j := by
  classical
  have hmax' : ∀ k : Fin (q+1), (Fin.cases center sizes : Fin (q+1) → ℕ) k ≤ center := by
    intro k
    cases k using Fin.cases with
    | zero => exact le_rfl
    | succ k => exact hmax k
  obtain ⟨host0,hfit⟩ := partition_assigns_with_largest_center arms (Fin.cases center sizes) 0 hmax' hpart
  let step : Fin q → {k : Fin (q+1) // k ≠ 0} := fun k => ⟨k.succ,Fin.succ_ne_zero k⟩
  have hstep : Function.Bijective step := by
    constructor
    · intro a b hab
      exact (Fin.succ_injective q) (congrArg Subtype.val hab)
    · rintro ⟨k,hk⟩
      cases k using Fin.cases with
      | zero => exact (hk rfl).elim
      | succ k => exact ⟨k,Subtype.ext rfl⟩
  let e : Fin q ≃ {k : Fin (q+1) // k ≠ 0} := Equiv.ofBijective step hstep
  let host : Fin q → Fin m := fun k => host0 (e k)
  refine ⟨host,?_⟩
  intro j
  let ej : {k // host k = j} ≃ {k : {k : Fin (q+1) // k ≠ 0} // host0 k = j} :=
    Equiv.subtypeEquiv e (fun _ => Iff.rfl)
  have heq : (∑ k : {k // host k = j}, sizes k.val) =
      ∑ k : {k : {k : Fin (q+1) // k ≠ 0} // host0 k = j}, Fin.cases center sizes k.val.val := by
    apply Fintype.sum_equiv ej
    intro k
    rfl
  rw [heq]
  exact hfit j

/-- Grouping indices and then assigning groups to arms preserves the
sum of sizes in every arm. -/
theorem grouped_arm_sum {m q r : ℕ} (sizes : Fin q → ℕ)
    (group : Fin q → Fin r) (host : Fin r → Fin m) (j : Fin m) :
    (∑ k : {k // host (group k) = j}, sizes k.val) =
      ∑ u : {u // host u = j}, ∑ k : {k // group k = u.val}, sizes k.val := by
  classical
  let A := {k // host (group k) = j}
  let B := Σ u : {u // host u = j}, {k // group k = u.val}
  let e : B ≃ A := {
    toFun := fun z => ⟨z.2.val, by rw [z.2.property]; exact z.1.property⟩
    invFun := fun k => ⟨⟨group k.val,k.property⟩,⟨k.val,rfl⟩⟩
    left_inv := by
      rintro ⟨⟨u,hu⟩,⟨k,hk⟩⟩
      dsimp
      change group k = u at hk
      subst u
      rfl
    right_inv := by
      rintro ⟨k,hk⟩
      rfl }
  calc
    (∑ k : A, sizes k.val) = ∑ z : B, sizes (e z).val := (e.sum_comp _).symm
    _ = ∑ u : {u // host u = j}, ∑ k : {k // group k = u.val}, sizes k.val :=
      Fintype.sum_sigma _

/-- Splitting each noncentral coarse part into positive smaller pieces
preserves realizability when the central part is a largest coarse part. -/
theorem refine_noncentral_parts {m q r : ℕ} (arms : Fin m → ℕ)
    (center : ℕ) (sizes : Fin q → ℕ) (group : Fin q → Fin r)
    (hpos : ∀ k, 0 < sizes k)
    (hmax : ∀ u, (∑ k : {k // group k = u}, sizes k.val) ≤ center)
    (htotal : center+(∑ k, sizes k) = 1+∑ j, arms j)
    (hcoarse : Partitionable arms (Fin.cases center
      (fun u => ∑ k : {k // group k = u}, sizes k.val))) :
    Partitionable arms (Fin.cases center sizes) := by
  let coarse : Fin r → ℕ := fun u => ∑ k : {k // group k = u}, sizes k.val
  obtain ⟨host,hfit⟩ := largest_first_to_assignment arms center coarse hmax hcoarse
  let host' : Fin q → Fin m := fun k => host (group k)
  apply partition_from_assignment arms center sizes host' hpos _ htotal
  intro j
  rw [grouped_arm_sum sizes group host j]
  exact hfit j

/-- The sum of pieces assigned to an arm after joining two independent
assignments is the sum of the two corresponding arm loads. -/
theorem joined_assignment_load {m q r : ℕ} (left : Fin q → ℕ) (right : Fin r → ℕ)
    (hostL : Fin q → Fin m) (hostR : Fin r → Fin m) (j : Fin m) :
    let size : Fin (q+r) → ℕ := fun k => Sum.elim left right (finSumFinEquiv.symm k)
    let host : Fin (q+r) → Fin m := fun k => Sum.elim hostL hostR (finSumFinEquiv.symm k)
    (∑ k : {k // host k = j}, size k.val) =
      (∑ k : {k // hostL k = j}, left k.val)+(∑ k : {k // hostR k = j}, right k.val) := by
  classical
  dsimp only
  have hL : (∑ k : {k // hostL k = j}, left k.val) =
      ∑ k, if hostL k = j then left k else 0 := by
    rw [← Finset.sum_filter]
    symm
    exact Finset.sum_subtype _ (by simp) left
  have hR : (∑ k : {k // hostR k = j}, right k.val) =
      ∑ k, if hostR k = j then right k else 0 := by
    rw [← Finset.sum_filter]
    symm
    exact Finset.sum_subtype _ (by simp) right
  have hAll : (∑ k : {k // Sum.elim hostL hostR (finSumFinEquiv.symm k) = j},
      Sum.elim left right (finSumFinEquiv.symm k.val)) =
      ∑ k : Fin (q+r), if Sum.elim hostL hostR (finSumFinEquiv.symm k) = j
        then Sum.elim left right (finSumFinEquiv.symm k) else 0 := by
    rw [← Finset.sum_filter]
    symm
    exact Finset.sum_subtype _ (by simp) _
  rw [hAll,hL,hR,Fin.sum_univ_add]
  simp only [← finSumFinEquiv_apply_left, ← finSumFinEquiv_apply_right,
    Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]

/-- A free arm can hold additional positive pieces while the other
assigned pieces remain on their existing arms. -/
theorem append_on_free_short_arm {q r : ℕ} (arms : Fin 3 → ℕ)
    (center : ℕ) (sizes : Fin q → ℕ) (extra : Fin r → ℕ) (host : Fin q → Fin 3)
    (hpos : ∀ k, 0 < sizes k) (hepos : ∀ k, 0 < extra k)
    (hfit : ∀ j, (∑ k : {k // host k = j}, sizes k.val) ≤ arms j)
    (hno : IsEmpty {k // host k = 2})
    (hefit : (∑ k, extra k) ≤ arms 2)
    (htotal : center+(∑ k, sizes k)+(∑ u, extra u) = 1+∑ j, arms j) :
    Partitionable arms (Fin.cases center
      (fun k : Fin (q+r) => Sum.elim sizes extra (finSumFinEquiv.symm k))) := by
  classical
  let joined : Fin (q+r) → ℕ := fun k => Sum.elim sizes extra (finSumFinEquiv.symm k)
  let assigned : Fin (q+r) → Fin 3 := fun k => Sum.elim host (fun _ => 2) (finSumFinEquiv.symm k)
  have hjpos : ∀ k, 0 < joined k := by
    intro k
    dsimp [joined]
    cases finSumFinEquiv.symm k with
    | inl k => exact hpos k
    | inr k => exact hepos k
  have hjfit : ∀ j, (∑ k : {k // assigned k = j}, joined k.val) ≤ arms j := by
    intro j
    have he := joined_assignment_load sizes extra host (fun _ => (2 : Fin 3)) j
    change (∑ k : {k // assigned k = j}, joined k.val) = _ at he
    rw [he]
    fin_cases j
    · change (∑ k : {k // host k = 0}, sizes k.val) +
        (∑ k : {k : Fin r // (2 : Fin 3) = 0}, extra k.val) ≤ arms 0
      have hz : IsEmpty {k : Fin r // (2 : Fin 3) = 0} := ⟨fun k => by have h := k.property; contradiction⟩
      have hzsum : (∑ k : {k : Fin r // (2 : Fin 3) = 0}, extra k.val) = 0 := Fintype.sum_empty _
      rw [hzsum, add_zero]
      exact hfit 0
    · change (∑ k : {k // host k = 1}, sizes k.val) +
        (∑ k : {k : Fin r // (2 : Fin 3) = 1}, extra k.val) ≤ arms 1
      have hz : IsEmpty {k : Fin r // (2 : Fin 3) = 1} := ⟨fun k => by have h := k.property; contradiction⟩
      have hzsum : (∑ k : {k : Fin r // (2 : Fin 3) = 1}, extra k.val) = 0 := Fintype.sum_empty _
      rw [hzsum, add_zero]
      exact hfit 1
    · change (∑ k : {k // host k = 2}, sizes k.val) +
        (∑ k : {k : Fin r // (2 : Fin 3) = 2}, extra k.val) ≤ arms 2
      have hz : (∑ k : {k // host k = 2}, sizes k.val) = 0 := Fintype.sum_empty _
      rw [hz,zero_add]
      have hh : (∑ k : {k : Fin r // (2 : Fin 3) = 2}, extra k.val) = ∑ k, extra k := by
        apply Fintype.sum_equiv (Equiv.subtypeUnivEquiv (fun _ : Fin r => rfl))
        intro k
        rfl
      rw [hh]
      exact hefit
  have hjsum : (∑ k, joined k) = (∑ k, sizes k)+(∑ k, extra k) := by
    rw [Fin.sum_univ_add]
    simp [joined, ← finSumFinEquiv_apply_left, ← finSumFinEquiv_apply_right]
  have hjtotal : center+(∑ k, joined k) = 1+∑ j, arms j := by rw [hjsum]; omega
  exact partition_from_assignment arms center joined assigned hjpos hjfit hjtotal



/-- If all noncentral coarse parts exceed the short arm, the central
coarse part can be split and the removed pieces placed on that arm. -/
theorem refine_center_on_short_arm {q r : ℕ} (arms : Fin 3 → ℕ)
    (center : ℕ) (sizes : Fin q → ℕ) (extra : Fin r → ℕ)
    (hpos : ∀ k, 0 < sizes k) (hepos : ∀ k, 0 < extra k)
    (hshort : ∀ k, arms 2 < sizes k)
    (hefit : (∑ k, extra k) ≤ arms 2)
    (hmax : ∀ k, sizes k ≤ center+∑ u, extra u)
    (htotal : center+(∑ k, sizes k)+(∑ u, extra u) = 1+∑ j, arms j)
    (hcoarse : Partitionable arms (Fin.cases (center+∑ u, extra u) sizes)) :
    Partitionable arms (Fin.cases center
      (fun k : Fin (q+r) => Sum.elim sizes extra (finSumFinEquiv.symm k))) := by
  classical
  obtain ⟨host,hfit⟩ := largest_first_to_assignment arms (center+∑ u, extra u) sizes hmax hcoarse
  have hno : IsEmpty {k // host k = 2} := by
    constructor
    rintro ⟨k,hk⟩
    have hu : (⟨k,hk⟩ : {k // host k = 2}) ∈ Finset.univ := Finset.mem_univ _
    have hs : sizes k ≤ ∑ k : {k // host k = 2}, sizes k.val :=
      Finset.single_le_sum (f := fun k : {k // host k = 2} => sizes k.val)
        (fun _ _ => Nat.zero_le _) hu
    have hh := hfit 2
    have hl := hshort k
    omega
  exact append_on_free_short_arm arms center sizes extra host hpos hepos hfit hno hefit htotal


/-- A coarse tripod partition can be refined in every noncentral class
and in the central class when the latter's discarded pieces fit on the
otherwise unused shortest arm. -/
theorem refine_all_parts_with_short_arm {q r s : ℕ} (arms : Fin 3 → ℕ)
    (center : ℕ) (sizes : Fin q → ℕ) (extra : Fin s → ℕ) (group : Fin q → Fin r)
    (hpos : ∀ k, 0 < sizes k) (hepos : ∀ k, 0 < extra k)
    (hshort : ∀ u, arms 2 < ∑ k : {k // group k = u}, sizes k.val)
    (hefit : (∑ k, extra k) ≤ arms 2)
    (hmax : ∀ u, (∑ k : {k // group k = u}, sizes k.val) ≤ center+∑ k, extra k)
    (htotal : center+(∑ k, sizes k)+(∑ k, extra k) = 1+∑ j, arms j)
    (hcoarse : Partitionable arms (Fin.cases (center+∑ k, extra k)
      (fun u => ∑ k : {k // group k = u}, sizes k.val))) :
    Partitionable arms (Fin.cases center
      (fun k : Fin (q+s) => Sum.elim sizes extra (finSumFinEquiv.symm k))) := by
  classical
  let coarse : Fin r → ℕ := fun u => ∑ k : {k // group k = u}, sizes k.val
  obtain ⟨host,hfit⟩ := largest_first_to_assignment arms (center+∑ k, extra k) coarse hmax hcoarse
  have hno : ∀ u, host u ≠ 2 := by
    intro u hu
    have hm : (⟨u,hu⟩ : {u // host u = 2}) ∈ Finset.univ := Finset.mem_univ _
    have hs : coarse u ≤ ∑ u : {u // host u = 2}, coarse u.val :=
      Finset.single_le_sum (f := fun u : {u // host u = 2} => coarse u.val)
        (fun _ _ => Nat.zero_le _) hm
    have hh := hfit 2
    have hl := hshort u
    change arms 2 < coarse u at hl
    omega
  let host' : Fin q → Fin 3 := fun k => host (group k)
  have hf : ∀ j, (∑ k : {k // host' k = j}, sizes k.val) ≤ arms j := by
    intro j
    rw [grouped_arm_sum sizes group host j]
    exact hfit j
  have hz : IsEmpty {k // host' k = 2} := ⟨fun k => hno (group k.val) k.property⟩
  exact append_on_free_short_arm arms center sizes extra host' hpos hepos hf hz hefit htotal

end Hornak
-- ==== END HornakCoarsen ====

-- ==== BEGIN HornakSubsetList ====

/-! Translate between list subpartitions and finite sets of positions. -/
namespace Hornak

theorem list_window_iff_index_subset (middle short largest : ℕ) (parts : List ℕ) :
    HasMiddleWindowSubset middle short largest parts ↔
      ∃ chosen : Finset (Fin parts.length),
        InMiddleWindow middle short largest (∑ k ∈ chosen, parts[k]) := by
  classical
  constructor
  · rintro ⟨chosen,hsub,hwindow⟩
    obtain ⟨indices,heq,hord⟩ := List.sublist_eq_map_getElem hsub
    refine ⟨indices.toFinset,?_⟩
    rw [List.sum_toFinset _ hord.nodup, ← heq]
    exact hwindow
  · rintro ⟨chosen,hwindow⟩
    let indices := (List.finRange parts.length).filter (fun k => k ∈ chosen)
    have hnodup : indices.Nodup := List.Sublist.nodup (by exact List.filter_sublist) (List.nodup_finRange _)
    have hset : indices.toFinset = chosen := by
      ext k
      simp [indices]
    have hsum : (indices.map parts.get).sum = ∑ k ∈ chosen, parts[k] := by
      rw [← List.sum_toFinset parts.get hnodup, hset]
      rfl
    refine ⟨indices.map parts.get,?_,?_⟩
    · have hs : indices.Sublist (List.finRange parts.length) := by
        dsimp [indices]
        exact List.filter_sublist
      have h := hs.map parts.get
      simpa [List.map_get_finRange] using h
    · rw [hsum]
      exact hwindow

theorem middle_window_subsets_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (f : α → ℕ) (g : β → ℕ) (middle short largest : ℕ)
    (he : ∀ k, f k = g (e k)) :
    (∃ chosen : Finset α, InMiddleWindow middle short largest (∑ k ∈ chosen, f k)) ↔
    (∃ chosen : Finset β, InMiddleWindow middle short largest (∑ k ∈ chosen, g k)) := by
  classical
  constructor
  · rintro ⟨chosen,h⟩
    refine ⟨chosen.map e.toEmbedding,?_⟩
    rw [Finset.sum_map]
    change InMiddleWindow middle short largest (∑ k ∈ chosen, g (e k))
    have hs : (∑ k ∈ chosen, g (e k)) = ∑ k ∈ chosen, f k := by
      apply Finset.sum_congr rfl
      intro k _
      exact (he k).symm
    rw [hs]
    exact h
  · rintro ⟨chosen,h⟩
    refine ⟨chosen.map e.symm.toEmbedding,?_⟩
    rw [Finset.sum_map]
    change InMiddleWindow middle short largest (∑ k ∈ chosen, f (e.symm k))
    have hs : (∑ k ∈ chosen, f (e.symm k)) = ∑ k ∈ chosen, g k := by
      apply Finset.sum_congr rfl
      intro k _
      simpa using he (e.symm k)
    rw [hs]
    exact h

/-- The graph-theoretic middle-window characterization expressed in the
list form used by the reduction's balancing transformations. -/
theorem tripod_list_middle_iff (arms : Fin 3 → ℕ) (largest : ℕ) (parts : List ℕ)
    (hmax : ∀ k : Fin parts.length, parts[k] ≤ largest)
    (hshort : arms 2 < largest ∧ ∀ k : Fin parts.length, arms 2 < parts[k])
    (htotal : largest+parts.sum = 1+∑ j, arms j) :
    Partitionable arms (Fin.cases largest parts.get) ↔
      HasMiddleWindowSubset (arms 1) (arms 2) largest parts := by
  classical
  let sizes : Fin (parts.length+1) → ℕ := Fin.cases largest parts.get
  have hm : ∀ k, sizes k ≤ sizes 0 := by
    intro k
    cases k using Fin.cases with
    | zero => exact le_rfl
    | succ k => exact hmax k
  have hs : ∀ k, arms 2 < sizes k := by
    intro k
    cases k using Fin.cases with
    | zero => exact hshort.1
    | succ k => exact hshort.2 k
  have ht : (∑ k, sizes k) = 1+∑ j, arms j := by
    rw [Fin.sum_univ_succ]
    change largest+(∑ k : Fin parts.length, parts.get k) = _
    rw [← List.sum_ofFn, List.ofFn_get]
    exact htotal
  have hg := tripod_middle_subset_iff arms sizes 0 hm hs ht
  have hb := list_window_iff_index_subset (arms 1) (arms 2) largest parts
  let e := otherLabelsEquiv (0 : Fin (parts.length+1))
  have he : ∀ k : Fin parts.length, parts[k] = sizes (e k).val := by intro k; rfl
  have hfin := middle_window_subsets_equiv e (fun k => parts[k]) (fun k => sizes k.val)
    (arms 1) (arms 2) largest he
  exact hg.trans (hfin.symm.trans hb.symm)

/-- Barth's balancing step for two noncentral parts, lifted from the
subset-sum lemma to actual tripod graph partitions. -/
theorem tripod_balance_noncentral (arms : Fin 3 → ℕ) (largest small large : ℕ)
    (rest : List ℕ) (hshort : arms 2 < small)
    (horder : small+2 ≤ large) (hmax : large ≤ largest)
    (hrestmax : ∀ x ∈ rest, x ≤ largest)
    (hrestshort : ∀ x ∈ rest, arms 2 < x)
    (htotal : largest+(small::large::rest).sum = 1+∑ j, arms j)
    (hnew : Partitionable arms (Fin.cases largest ((small+1)::(large-1)::rest).get)) :
    Partitionable arms (Fin.cases largest (small::large::rest).get) := by
  let old := small::large::rest
  let new := (small+1)::(large-1)::rest
  have hmaxold : ∀ k : Fin old.length, old[k] ≤ largest := by
    intro k
    have hh : old[k] ∈ old := List.get_mem old k
    simp only [old, List.mem_cons] at hh
    change old[k] = small ∨ old[k] = large ∨ old[k] ∈ rest at hh
    rcases hh with h | h | h
    · omega
    · omega
    · exact hrestmax _ h
  have hmaxnew : ∀ k : Fin new.length, new[k] ≤ largest := by
    intro k
    have hh : new[k] ∈ new := List.get_mem new k
    simp only [new, List.mem_cons] at hh
    change new[k] = small+1 ∨ new[k] = large-1 ∨ new[k] ∈ rest at hh
    rcases hh with h | h | h
    · omega
    · omega
    · exact hrestmax _ h
  have hshortold : arms 2 < largest ∧ ∀ k : Fin old.length, arms 2 < old[k] := by
    constructor
    · omega
    · intro k
      have hh : old[k] ∈ old := List.get_mem old k
      simp only [old, List.mem_cons] at hh
      change old[k] = small ∨ old[k] = large ∨ old[k] ∈ rest at hh
      rcases hh with h | h | h
      · omega
      · omega
      · exact hrestshort _ h
  have hshortnew : arms 2 < largest ∧ ∀ k : Fin new.length, arms 2 < new[k] := by
    constructor
    · omega
    · intro k
      have hh : new[k] ∈ new := List.get_mem new k
      simp only [new, List.mem_cons] at hh
      change new[k] = small+1 ∨ new[k] = large-1 ∨ new[k] ∈ rest at hh
      rcases hh with h | h | h
      · omega
      · omega
      · exact hrestshort _ h
  have htotalnew : largest+new.sum = 1+∑ j, arms j := by
    simp only [new, List.sum_cons] at htotal ⊢
    omega
  have hwindow := (tripod_list_middle_iff arms largest new hmaxnew hshortnew htotalnew).1 hnew
  have hold := middle_window_balance_transfer (arms 1) (arms 2) largest small large rest
    (by omega) horder hmax hwindow
  exact (tripod_list_middle_iff arms largest old hmaxold hshortold htotal).2 hold

/-- Barth's balancing step between the largest part and a smaller part,
lifted to actual tripod graph partitions. -/
theorem tripod_balance_largest (arms : Fin 3 → ℕ) (largest small : ℕ)
    (rest : List ℕ) (hshort : arms 2 < small)
    (hgap : small+2 ≤ largest)
    (hrestmax : ∀ x ∈ rest, x ≤ largest-1)
    (hrestshort : ∀ x ∈ rest, arms 2 < x)
    (htotal : largest+(small::rest).sum = 1+∑ j, arms j)
    (hnew : Partitionable arms (Fin.cases (largest-1) ((small+1)::rest).get)) :
    Partitionable arms (Fin.cases largest (small::rest).get) := by
  let old := small::rest
  let new := (small+1)::rest
  have hmaxold : ∀ k : Fin old.length, old[k] ≤ largest := by
    intro k
    have hh : old[k] ∈ old := List.get_mem old k
    simp only [old, List.mem_cons] at hh
    change old[k] = small ∨ old[k] ∈ rest at hh
    rcases hh with h | h
    · omega
    · have := hrestmax _ h; omega
  have hmaxnew : ∀ k : Fin new.length, new[k] ≤ largest-1 := by
    intro k
    have hh : new[k] ∈ new := List.get_mem new k
    simp only [new, List.mem_cons] at hh
    change new[k] = small+1 ∨ new[k] ∈ rest at hh
    rcases hh with h | h
    · omega
    · exact hrestmax _ h
  have hshortold : arms 2 < largest ∧ ∀ k : Fin old.length, arms 2 < old[k] := by
    constructor
    · omega
    · intro k
      have hh : old[k] ∈ old := List.get_mem old k
      simp only [old, List.mem_cons] at hh
      change old[k] = small ∨ old[k] ∈ rest at hh
      rcases hh with h | h
      · omega
      · exact hrestshort _ h
  have hshortnew : arms 2 < largest-1 ∧ ∀ k : Fin new.length, arms 2 < new[k] := by
    constructor
    · omega
    · intro k
      have hh : new[k] ∈ new := List.get_mem new k
      simp only [new, List.mem_cons] at hh
      change new[k] = small+1 ∨ new[k] ∈ rest at hh
      rcases hh with h | h
      · omega
      · exact hrestshort _ h
  have htotalnew : (largest-1)+new.sum = 1+∑ j, arms j := by
    simp only [new, List.sum_cons] at htotal ⊢
    omega
  have hwindow := (tripod_list_middle_iff arms (largest-1) new hmaxnew hshortnew htotalnew).1 hnew
  have hold := middle_window_largest_transfer (arms 1) (arms 2) largest small rest (by omega) hwindow
  exact (tripod_list_middle_iff arms largest old hmaxold hshortold htotal).2 hold

theorem list_fiber_card (parts : List ℕ) (n : ℕ) :
    Nat.card {k : Fin parts.length // parts[k] = n} = parts.count n := by
  classical
  let v : List.Vector ℕ parts.length := ⟨parts,rfl⟩
  have h := Fin.card_filter_univ_eq_vector_get_eq_count n v
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  change (Finset.univ.filter (fun k : Fin parts.length => parts.get k = n)).card = parts.count n at ⊢
  change (Finset.univ.filter (fun k : Fin parts.length => parts.get k = n)).card = parts.count n at h
  exact h

/-- Permuting noncentral parts leaves graph realizability unchanged. -/
theorem tripod_partition_list_perm {m : ℕ} (arms : Fin m → ℕ) (center : ℕ)
    (left right : List ℕ) (hp : left.Perm right) :
    Partitionable arms (Fin.cases center left.get) ↔
      Partitionable arms (Fin.cases center right.get) := by
  constructor <;> intro hpart
  · apply partitionable_reorder arms (Fin.cases center left.get) (Fin.cases center right.get) _ hpart
    intro n
    rw [size_fiber_card_succ, size_fiber_card_succ]
    congr 1
    change Nat.card {k : Fin left.length // left[k] = n} = Nat.card {k : Fin right.length // right[k] = n}
    rw [list_fiber_card, list_fiber_card]
    exact hp.count_eq n
  · apply partitionable_reorder arms (Fin.cases center right.get) (Fin.cases center left.get) _ hpart
    intro n
    rw [size_fiber_card_succ, size_fiber_card_succ]
    congr 1
    change Nat.card {k : Fin right.length // right[k] = n} = Nat.card {k : Fin left.length // left[k] = n}
    rw [list_fiber_card, list_fiber_card]
    exact (hp.count_eq n).symm

end Hornak
-- ==== END HornakSubsetList ====

-- ==== BEGIN HornakLargeReduction ====

/-! Iterating the large-part balancing transformations in Barth's tripod
reduction. -/
namespace Hornak

def partEnergy (center : ℕ) (parts : List ℕ) : ℕ :=
  center^2+(parts.map (fun x => x^2)).sum

theorem part_energy_perm (center : ℕ) {left right : List ℕ} (hp : left.Perm right) :
    partEnergy center left = partEnergy center right := by
  unfold partEnergy
  rw [(hp.map (fun x => x^2)).sum_eq]

theorem singleton_partition {m : ℕ} (arms : Fin m → ℕ) (n : ℕ)
    (htotal : n = 1+∑ j, arms j) :
    Partitionable arms (fun _ : Fin 1 => n) := by
  refine ⟨fun _ => 0,?_⟩
  intro k
  have hk : k = 0 := Subsingleton.elim _ _
  subst k
  constructor
  · have hset : {v : Vertex arms | (0 : Fin 1) = 0} = Set.univ := by ext v; simp
    have hcard : Fintype.card {v : Vertex arms // (0 : Fin 1) = 0} = Fintype.card (Vertex arms) := by
      exact Fintype.card_congr (Equiv.subtypeUnivEquiv (fun _ => rfl))
    rw [hcard,vertex_card,← htotal]
  · have hset : {v : Vertex arms | (0 : Fin 1) = 0} = Set.univ := by ext v; simp
    rw [hset]
    exact (SimpleGraph.induceUnivIso (graph arms)).connected_iff.2 (graph_connected arms)

theorem list_two_distinct_to_front (parts : List ℕ) (small large : ℕ)
    (hs : small ∈ parts) (hl : large ∈ parts) (hne : large ≠ small) :
    ∃ rest, parts.Perm (small::large::rest) := by
  have hp := List.perm_cons_erase hs
  have hl' : large ∈ parts.erase small := (List.mem_erase_of_ne hne).2 hl
  exact ⟨(parts.erase small).erase large, hp.trans ((List.perm_cons_erase hl').cons small)⟩

theorem list_exists_minimum (parts : List ℕ) (hne : parts ≠ []) :
    ∃ x, x ∈ parts ∧ ∀ y ∈ parts, x ≤ y := by
  refine ⟨parts.min hne, List.min_mem hne,?_⟩
  intro y hy
  exact List.min_le_of_mem hy

/-- If all consecutive-size partitions are realizable, every partition
whose parts are all larger than the shortest arm is realizable. -/
theorem large_parts_from_consecutive (arms : Fin 3 → ℕ) (hshortpos : 0 < arms 2)
    (hbalanced : ∀ i : ℕ, 0 < i → ∀ rest : List ℕ,
      (∀ x ∈ rest, x = i ∨ x = i+1) →
      (i+1)+rest.sum = 1+∑ j, arms j →
      Partitionable arms (Fin.cases (i+1) rest.get)) :
    ∀ largest : ℕ, ∀ parts : List ℕ,
      (∀ x ∈ parts, x ≤ largest) →
      arms 2 < largest → (∀ x ∈ parts, arms 2 < x) →
      largest+parts.sum = 1+∑ j, arms j →
      Partitionable arms (Fin.cases largest parts.get) := by
  have main : ∀ fuel : ℕ, ∀ largest : ℕ, ∀ parts : List ℕ,
      partEnergy largest parts = fuel →
      (∀ x ∈ parts, x ≤ largest) →
      arms 2 < largest → (∀ x ∈ parts, arms 2 < x) →
      largest+parts.sum = 1+∑ j, arms j →
      Partitionable arms (Fin.cases largest parts.get) := by
    intro fuel
    induction fuel using Nat.strong_induction_on with
    | h fuel ih =>
      intro largest parts henergy hmax hlargest hsmall htotal
      by_cases hempty : parts = []
      · subst parts
        have ht : largest = 1+∑ j, arms j := by simpa using htotal
        have hs : (Fin.cases largest ([] : List ℕ).get : Fin 1 → ℕ) = fun _ => largest := by
          funext k
          fin_cases k
          rfl
        change Partitionable arms (Fin.cases largest ([] : List ℕ).get : Fin 1 → ℕ)
        rw [hs]
        exact singleton_partition arms largest ht
      · obtain ⟨small,hmem,hmin⟩ := list_exists_minimum parts hempty
        have hsmall0 : arms 2 < small := hsmall small hmem
        have hmax0 : small ≤ largest := hmax small hmem
        by_cases hgap : ∃ large ∈ parts, small+2 ≤ large
        · obtain ⟨large,hlmem,horder⟩ := hgap
          have hlarge : large ≤ largest := hmax large hlmem
          obtain ⟨rest,hperm⟩ := list_two_distinct_to_front parts small large hmem hlmem (by omega)
          have hrestmax : ∀ x ∈ rest, x ≤ largest := by
            intro x hx
            apply hmax x
            apply hperm.mem_iff.mpr
            simp [hx]
          have hrestsmall : ∀ x ∈ rest, arms 2 < x := by
            intro x hx
            apply hsmall x
            apply hperm.mem_iff.mpr
            simp [hx]
          have ht : largest+(small::large::rest).sum = 1+∑ j, arms j := by
            rw [← hperm.sum_eq]
            exact htotal
          have hnewenergy : partEnergy largest ((small+1)::(large-1)::rest) < fuel := by
            have he : partEnergy largest (small::large::rest) = fuel :=
              (part_energy_perm largest hperm).symm.trans henergy
            have hm := (balance_parts_measure small large horder).2
            dsimp [partEnergy] at he ⊢
            simp only [List.map_cons, List.sum_cons] at he ⊢
            omega
          have hnewmax : ∀ x ∈ (small+1)::(large-1)::rest, x ≤ largest := by
            intro x hx
            simp only [List.mem_cons] at hx
            rcases hx with hx | hx | hx
            · subst x; omega
            · subst x; omega
            · exact hrestmax x hx
          have hnewsmall : ∀ x ∈ (small+1)::(large-1)::rest, arms 2 < x := by
            intro x hx
            simp only [List.mem_cons] at hx
            rcases hx with hx | hx | hx
            · subst x; omega
            · subst x; omega
            · exact hrestsmall x hx
          have htnew : largest+((small+1)::(large-1)::rest).sum = 1+∑ j, arms j := by
            simp only [List.sum_cons] at ht ⊢
            omega
          have hnew := ih _ hnewenergy largest ((small+1)::(large-1)::rest) rfl
            hnewmax hlargest hnewsmall htnew
          have hold := tripod_balance_noncentral arms largest small large rest hsmall0 horder hlarge
            hrestmax hrestsmall ht hnew
          exact (tripod_partition_list_perm arms largest parts (small::large::rest) hperm).2 hold
        · have hclose : ∀ x ∈ parts, x = small ∨ x = small+1 := by
            intro x hx
            have hl := hmin x hx
            have hn : ¬ small+2 ≤ x := by intro h; exact hgap ⟨x,hx,h⟩
            omega
          by_cases hc : largest = small
          · subst largest
            have hi : 0 < small-1 := by omega
            have he : small-1+1 = small := by omega
            have hall : ∀ x ∈ parts, x = small-1 ∨ x = small-1+1 := by
              intro x hx
              have hxmax := hmax x hx
              have hxmin := hmin x hx
              right
              omega
            have ht : (small-1+1)+parts.sum = 1+∑ j, arms j := by omega
            have hp := hbalanced (small-1) hi parts hall ht
            rw [he] at hp
            exact hp
          · by_cases hnext : largest = small+1
            · subst largest
              exact hbalanced small (by omega) parts hclose htotal
            · have hlargegap : small+2 ≤ largest := by omega
              let rest := parts.erase small
              have hperm : parts.Perm (small::rest) := List.perm_cons_erase hmem
              have hrestmax : ∀ x ∈ rest, x ≤ largest-1 := by
                intro x hx
                have hxp : x ∈ parts := hperm.mem_iff.mpr (by simp [hx])
                rcases hclose x hxp with h | h <;> omega
              have hrestsmall : ∀ x ∈ rest, arms 2 < x := by
                intro x hx
                apply hsmall x
                apply hperm.mem_iff.mpr
                simp [hx]
              have ht : largest+(small::rest).sum = 1+∑ j, arms j := by
                rw [← hperm.sum_eq]
                exact htotal
              have hnewenergy : partEnergy (largest-1) ((small+1)::rest) < fuel := by
                have he : partEnergy largest (small::rest) = fuel :=
                  (part_energy_perm largest hperm).symm.trans henergy
                have hm := (balance_parts_measure small largest hlargegap).2
                dsimp [partEnergy] at he ⊢
                simp only [List.map_cons, List.sum_cons] at he ⊢
                omega
              have hnewmax : ∀ x ∈ (small+1)::rest, x ≤ largest-1 := by
                intro x hx
                simp only [List.mem_cons] at hx
                rcases hx with hx | hx
                · subst x; omega
                · exact hrestmax x hx
              have hnewsmall : ∀ x ∈ (small+1)::rest, arms 2 < x := by
                intro x hx
                simp only [List.mem_cons] at hx
                rcases hx with hx | hx
                · subst x; omega
                · exact hrestsmall x hx
              have htnew : largest-1+((small+1)::rest).sum = 1+∑ j, arms j := by
                simp only [List.sum_cons] at ht ⊢
                omega
              have hnew := ih _ hnewenergy (largest-1) ((small+1)::rest) rfl
                hnewmax (by omega) hnewsmall htnew
              have hold := tripod_balance_largest arms largest small rest hsmall0 hlargegap
                hrestmax hrestsmall ht hnew
              exact (tripod_partition_list_perm arms largest parts (small::rest) hperm).2 hold
  intro largest parts hmax hlargest hsmall htotal
  exact main (partEnergy largest parts) largest parts rfl hmax hlargest hsmall htotal

end Hornak
-- ==== END HornakLargeReduction ====

-- ==== BEGIN HornakRange ====

/-! Handling indices outside the source admissibility range. -/
namespace Hornak

/-- If all noncentral parts fit on the first arm, assign them there and
put the rest of the graph in the central part. -/
theorem all_parts_on_first_arm (arms : Fin 3 → ℕ) (center : ℕ) (parts : List ℕ)
    (hpos : ∀ x ∈ parts, 0 < x) (hfit : parts.sum ≤ arms 0)
    (htotal : center+parts.sum = 1+∑ j, arms j) :
    Partitionable arms (Fin.cases center parts.get) := by
  classical
  let host : Fin parts.length → Fin 3 := fun _ => 0
  have hp : ∀ k, 0 < parts.get k := fun k => hpos _ (List.get_mem _ _)
  have hf : ∀ j, (∑ k : {k // host k = j}, parts.get k.val) ≤ arms j := by
    intro j
    fin_cases j
    · change (∑ k : {k : Fin parts.length // (0 : Fin 3) = 0}, parts.get k.val) ≤ arms 0
      have hs : (∑ k : {k : Fin parts.length // (0 : Fin 3) = 0}, parts.get k.val) = parts.sum := by
        calc
          (∑ k : {k : Fin parts.length // (0 : Fin 3) = 0}, parts.get k.val) =
              ∑ k : Fin parts.length, parts.get k :=
            (Equiv.subtypeUnivEquiv (fun _ : Fin parts.length => rfl)).sum_comp parts.get
          _ = parts.sum := by rw [← List.sum_ofFn, List.ofFn_get]
      omega
    · change (∑ k : {k : Fin parts.length // (0 : Fin 3) = 1}, parts.get k.val) ≤ arms 1
      have hz : IsEmpty {k : Fin parts.length // (0 : Fin 3) = 1} := ⟨fun k => by have h := k.property; contradiction⟩
      have hs : (∑ k : {k : Fin parts.length // (0 : Fin 3) = 1}, parts.get k.val) = 0 := Fintype.sum_empty _
      rw [hs]
      omega
    · change (∑ k : {k : Fin parts.length // (0 : Fin 3) = 2}, parts.get k.val) ≤ arms 2
      have hz : IsEmpty {k : Fin parts.length // (0 : Fin 3) = 2} := ⟨fun k => by have h := k.property; contradiction⟩
      have hs : (∑ k : {k : Fin parts.length // (0 : Fin 3) = 2}, parts.get k.val) = 0 := Fintype.sum_empty _
      rw [hs]
      omega
  have ht : center+(∑ k : Fin parts.length, parts.get k) = 1+∑ j, arms j := by
    rw [← List.sum_ofFn, List.ofFn_get]
    exact htotal
  exact partition_from_assignment arms center parts.get host hp hf ht

theorem large_center_realizes_tripod (arms : Fin 3 → ℕ) (center : ℕ) (parts : List ℕ)
    (hpos : ∀ x ∈ parts, 0 < x)
    (hcenter : 1+arms 1+arms 2 ≤ center)
    (htotal : center+parts.sum = 1+∑ j, arms j) :
    Partitionable arms (Fin.cases center parts.get) := by
  apply all_parts_on_first_arm arms center parts hpos _ htotal
  rw [Fin.sum_univ_three] at htotal
  omega

/-- Only consecutive-size tests up to the sum of the two shorter arms
are needed for the large-part tripod reduction. -/
theorem large_parts_from_bounded_consecutive (arms : Fin 3 → ℕ) (hshortpos : 0 < arms 2)
    (hbalanced : ∀ i : ℕ, 0 < i → i ≤ arms 1+arms 2 → ∀ rest : List ℕ,
      (∀ x ∈ rest, x = i ∨ x = i+1) →
      (i+1)+rest.sum = 1+∑ j, arms j →
      Partitionable arms (Fin.cases (i+1) rest.get)) :
    ∀ largest : ℕ, ∀ parts : List ℕ,
      (∀ x ∈ parts, x ≤ largest) →
      arms 2 < largest → (∀ x ∈ parts, arms 2 < x) →
      largest+parts.sum = 1+∑ j, arms j →
      Partitionable arms (Fin.cases largest parts.get) := by
  apply large_parts_from_consecutive arms hshortpos
  intro i hi rest hvalues htotal
  by_cases hbound : i ≤ arms 1+arms 2
  · exact hbalanced i hi hbound rest hvalues htotal
  · apply large_center_realizes_tripod arms (i+1) rest
    · intro x hx
      rcases hvalues x hx with h | h <;> omega
    · omega
    · exact htotal

end Hornak
-- ==== END HornakRange ====

-- ==== BEGIN HornakLargeSource ====

/-! Applying source tests to the large-part tripod reduction. -/
namespace Hornak

theorem two_value_list_sum (parts : List ℕ) (i : ℕ)
    (hvalues : ∀ x ∈ parts, x = i ∨ x = i+1) :
    parts.sum = parts.count i*i+parts.count (i+1)*(i+1) := by
  induction parts with
  | nil => simp
  | cons x xs ih =>
    have hx := hvalues x (by simp)
    have hxs : ∀ y ∈ xs, y = i ∨ y = i+1 := fun y hy => hvalues y (by simp [hy])
    have hh := ih hxs
    rcases hx with hx | hx
    · subst x
      simp [hh, Nat.add_mul, Nat.mul_add]
      omega
    · subst x
      simp [hh, Nat.add_mul, Nat.mul_add]
      omega

def RegularSourceAt (arms : Fin 3 → ℕ) (i : ℕ) : Prop :=
  (∑ j, arms j%i)/i ≤ 1 ∧
  (∑ j, arms j%(i+1))/(i+1) ≤ 1 ∧
  ∀ a b : ℕ, a ≤ i → 1 ≤ b →
    a*i+b*(i+1) = 1+∑ j, arms j →
    (∑ j, arms j%(i+1))/(i+1) = 1 →
    ∃ p : Fin 3, (∑ j, arms j%(i+1))%(i+1) < arms p%(i+1) ∧
      i+1 ≤ arms p/i+arms p%(i+1)

theorem regular_source_realizes_list (arms : Fin 3 → ℕ) (i : ℕ) (hi : 0 < i)
    (hsource : RegularSourceAt arms i) (parts : List ℕ)
    (hvalues : ∀ x ∈ parts, x = i ∨ x = i+1)
    (htotal : (i+1)+parts.sum = 1+∑ j, arms j) :
    Partitionable arms (Fin.cases (i+1) parts.get) := by
  let a := parts.count i
  let b := parts.count (i+1)
  have hsmall : Nat.card {k : Fin parts.length // (Fin.cases (i+1) parts.get : Fin (parts.length+1) → ℕ) k.succ = i} = a := by
    change Nat.card {k : Fin parts.length // parts[k] = i} = a
    exact list_fiber_card parts i
  have hlarge : Nat.card {k : Fin parts.length // (Fin.cases (i+1) parts.get : Fin (parts.length+1) → ℕ) k.succ = i+1} = b := by
    change Nat.card {k : Fin parts.length // parts[k] = i+1} = b
    exact list_fiber_card parts (i+1)
  have hvals : ∀ k : Fin parts.length, (Fin.cases (i+1) parts.get : Fin (parts.length+1) → ℕ) k.succ = i ∨
      (Fin.cases (i+1) parts.get : Fin (parts.length+1) → ℕ) k.succ = i+1 := by
    intro k
    exact hvalues _ (List.get_mem _ _)
  have hsum := two_value_list_sum parts i hvalues
  have ht : (i+1)+a*i+b*(i+1) = 1+∑ j, arms j := by dsimp [a,b]; omega
  exact regular_partition_from_source5 arms (Fin.cases (i+1) parts.get) i a b hi rfl
    hsmall hlarge hvals ht hsource.1 hsource.2.1 hsource.2.2

/-- Source tests across the finite regular range imply every tripod
partition with all parts larger than the shortest arm is realizable. -/
theorem large_parts_from_regular_source (arms : Fin 3 → ℕ) (hshortpos : 0 < arms 2)
    (hsource : ∀ i, 0 < i → i ≤ arms 1+arms 2 → RegularSourceAt arms i) :
    ∀ largest : ℕ, ∀ parts : List ℕ,
      (∀ x ∈ parts, x ≤ largest) →
      arms 2 < largest → (∀ x ∈ parts, arms 2 < x) →
      largest+parts.sum = 1+∑ j, arms j →
      Partitionable arms (Fin.cases largest parts.get) := by
  apply large_parts_from_bounded_consecutive arms hshortpos
  intro i hi hbound parts hvalues htotal
  exact regular_source_realizes_list arms i hi (hsource i hi hbound) parts hvalues htotal

end Hornak
-- ==== END HornakLargeSource ====

-- ==== BEGIN HornakAdmissibleRange ====

/-! The next-modulus endpoint in the finite source-test range. -/
namespace Hornak

theorem next_modulus_carry_at_upper (arms : Fin 3 → ℕ) (i : ℕ)
    (hi : i = arms 1+arms 2) :
    (∑ j, arms j%(i+1))/(i+1) ≤ 1 := by
  have h1 : arms 1 < i+1 := by omega
  have h2 : arms 2 < i+1 := by omega
  have h0 := Nat.mod_lt (arms 0) (by omega : 0 < i+1)
  have hsum : (∑ j, arms j%(i+1)) < 2*(i+1) := by
    rw [Fin.sum_univ_three, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
    omega
  have hh := (Nat.div_lt_iff_lt_mul (by omega : 0 < i+1)).2 hsum
  omega

/-- The one additional carry bound needed at the upper endpoint follows
from the two shorter arm lengths, so the original finite range suffices. -/
theorem regular_source_from_index_range (arms : Fin 3 → ℕ)
    (hcarry : ∀ k, 0 < k → k ≤ arms 1+arms 2 → (∑ j, arms j%k)/k ≤ 1)
    (hsource5 : ∀ i, 0 < i → i ≤ arms 1+arms 2 → ∀ a b : ℕ, a ≤ i → 1 ≤ b →
      a*i+b*(i+1) = 1+∑ j, arms j →
      (∑ j, arms j%(i+1))/(i+1) = 1 →
      ∃ p : Fin 3, (∑ j, arms j%(i+1))%(i+1) < arms p%(i+1) ∧
        i+1 ≤ arms p/i+arms p%(i+1)) :
    ∀ i, 0 < i → i ≤ arms 1+arms 2 → RegularSourceAt arms i := by
  intro i hi hb
  refine ⟨hcarry i hi hb,?_,hsource5 i hi hb⟩
  by_cases h : i = arms 1+arms 2
  · exact next_modulus_carry_at_upper arms i h
  · exact hcarry (i+1) (by omega) (by omega)

/-- Every large-part tripod partition is realized under tests 1 and 5
in the original finite index range. -/
theorem large_parts_from_index_range (arms : Fin 3 → ℕ) (hshortpos : 0 < arms 2)
    (hcarry : ∀ k, 0 < k → k ≤ arms 1+arms 2 → (∑ j, arms j%k)/k ≤ 1)
    (hsource5 : ∀ i, 0 < i → i ≤ arms 1+arms 2 → ∀ a b : ℕ, a ≤ i → 1 ≤ b →
      a*i+b*(i+1) = 1+∑ j, arms j →
      (∑ j, arms j%(i+1))/(i+1) = 1 →
      ∃ p : Fin 3, (∑ j, arms j%(i+1))%(i+1) < arms p%(i+1) ∧
        i+1 ≤ arms p/i+arms p%(i+1)) :
    ∀ largest : ℕ, ∀ parts : List ℕ,
      (∀ x ∈ parts, x ≤ largest) →
      arms 2 < largest → (∀ x ∈ parts, arms 2 < x) →
      largest+parts.sum = 1+∑ j, arms j →
      Partitionable arms (Fin.cases largest parts.get) := by
  exact large_parts_from_regular_source arms hshortpos (regular_source_from_index_range arms hcarry hsource5)

end Hornak
-- ==== END HornakAdmissibleRange ====

-- ==== BEGIN HornakGrouping ====

/-! Greedy grouping of small parts around a larger sentinel. -/
namespace Hornak

def groupPieces (g : ℕ × List ℕ) : List ℕ := g.1::g.2

def groupSize (g : ℕ × List ℕ) : ℕ := g.1+g.2.sum

/-- Group an arbitrary list around a final part exceeding the threshold.
Each group exceeds the threshold and has all but its designated anchor
adding to at most the threshold. -/
theorem greedy_groups (threshold : ℕ) (pending rest : List ℕ) (sentinel : ℕ)
    (hpending : pending.sum ≤ threshold) (hsentinel : threshold < sentinel) :
    ∃ groups : List (ℕ × List ℕ),
      (groups.flatMap groupPieces).Perm (pending++rest++[sentinel]) ∧
      ∀ g ∈ groups, threshold < groupSize g ∧ g.2.sum ≤ threshold := by
  induction rest generalizing pending with
  | nil =>
    refine ⟨[(sentinel,pending)],?_,?_⟩
    · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, groupPieces]
      simpa using (List.perm_append_comm (l₁ := [sentinel]) (l₂ := pending))
    · intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      subst g
      simp only [groupSize]
      omega
  | cons x xs ih =>
    by_cases hfit : pending.sum+x ≤ threshold
    · obtain ⟨groups,hperm,hgroups⟩ := ih (pending++[x]) (by simpa using hfit)
      refine ⟨groups,?_,hgroups⟩
      simpa [List.append_assoc] using hperm
    · obtain ⟨groups,hperm,hgroups⟩ := ih [] (by simp)
      refine ⟨(x,pending)::groups,?_,?_⟩
      · simp only [List.flatMap_cons, groupPieces]
        have htail : groups.flatMap groupPieces |>.Perm (xs++[sentinel]) := by simpa using hperm
        have h1 := (List.Perm.refl (x::pending)).append htail
        have h2 : ((x::pending)++(xs++[sentinel])).Perm (pending++(x::xs)++[sentinel]) := by
          simpa [List.append_assoc] using
            (List.perm_middle (a := x) (l₁ := pending) (l₂ := xs++[sentinel])).symm
        exact h1.trans h2
      · intro g hg
        simp only [List.mem_cons] at hg
        rcases hg with rfl | hg
        · simp only [groupSize]
          omega
        · exact hgroups g hg

end Hornak
-- ==== END HornakGrouping ====

-- ==== BEGIN HornakGroupGraph ====

/-! Finite-index encoding of greedy groups for graph refinement. -/
namespace Hornak

/-- The fiber over an index of a dependent sum is the corresponding type. -/
noncomputable def sigmaFirstFiberEquiv {α : Type*} (β : α → Type*) (a : α) :
    {z : (Σ x, β x) // z.1 = a} ≃ β a where
  toFun z := z.property ▸ z.val.2
  invFun b := ⟨⟨a,b⟩,rfl⟩
  left_inv := by
    rintro ⟨⟨x,b⟩,h⟩
    dsimp at h
    subst x
    rfl
  right_inv := by intro b; rfl

/-- Flattening a list of finite groups and reindexing its members
preserves the sum of each group. -/
theorem indexed_group_sum (groups : List (ℕ × List ℕ))
    (j : Fin groups.length) :
    let labels := Σ u : Fin groups.length, Fin (groupPieces (groups.get u)).length
    let e := Fintype.equivFin labels
    let size : Fin (Fintype.card labels) → ℕ := fun k =>
      (groupPieces (groups.get (e.symm k).1)).getD (e.symm k).2.val 0
    let group : Fin (Fintype.card labels) → Fin groups.length := fun k => (e.symm k).1
    (∑ k : {k // group k = j}, size k.val) = groupSize (groups.get j) := by
  classical
  dsimp only
  let labels := Σ u : Fin groups.length, Fin (groupPieces (groups.get u)).length
  let e := Fintype.equivFin labels
  let group : Fin (Fintype.card labels) → Fin groups.length := fun k => (e.symm k).1
  let size : Fin (Fintype.card labels) → ℕ := fun k =>
    (groupPieces (groups.get (e.symm k).1)).getD (e.symm k).2.val 0
  let f : Fin (groupPieces (groups.get j)).length → {k // group k = j} := fun k =>
    ⟨e ⟨j,k⟩, by simp [group]⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b hab
      have hh := congrArg Subtype.val hab
      apply e.injective at hh
      exact Fin.ext ((Fin.heq_ext_iff rfl).mp (Sigma.mk.inj_iff.mp hh).2)
    · rintro ⟨k,hk⟩
      rcases hval : e.symm k with ⟨u,v⟩
      have hz : u = j := by simpa [group,hval] using hk
      subst u
      refine ⟨v,?_⟩
      apply Subtype.ext
      have hh := e.apply_symm_apply k
      rw [hval] at hh
      exact hh
  let ef := Equiv.ofBijective f hf
  have hsum : (∑ k : {k // group k = j}, size k.val) =
      ∑ k : Fin (groupPieces (groups.get j)).length, (groupPieces (groups.get j)).get k := by
    symm
    apply Fintype.sum_equiv ef
    intro k
    change (groupPieces (groups.get j)).get k =
      (groupPieces (groups.get (e.symm (e ⟨j,k⟩)).1)).getD (e.symm (e ⟨j,k⟩)).2.val 0
    have he : e.symm (e ⟨j,k⟩) = ⟨j,k⟩ := e.symm_apply_apply _
    have hidx := congrArg (fun z : labels => z.2.val) he
    have hfst := congrArg (fun z : labels => z.1) he
    change (e.symm (e ⟨j,k⟩)).2.val = k.val at hidx
    change (e.symm (e ⟨j,k⟩)).1 = j at hfst
    rw [hidx,hfst]
    simp [List.getD_eq_getElem?_getD]
  rw [hsum, ← List.sum_ofFn, List.ofFn_get]
  cases groups.get j with
  | mk anchor extras => simp [groupPieces,groupSize]


theorem indexed_group_weight_sum (weight : ℕ → ℕ) (groups : List (ℕ × List ℕ))
    (j : Fin groups.length) :
    let labels := Σ u : Fin groups.length, Fin (groupPieces (groups.get u)).length
    let e := Fintype.equivFin labels
    let size : Fin (Fintype.card labels) → ℕ := fun k =>
      (groupPieces (groups.get (e.symm k).1)).getD (e.symm k).2.val 0
    let group : Fin (Fintype.card labels) → Fin groups.length := fun k => (e.symm k).1
    (∑ k : {k // group k = j}, weight (size k.val)) =
      ((groupPieces (groups.get j)).map weight).sum := by
  classical
  dsimp only
  let labels := Σ u : Fin groups.length, Fin (groupPieces (groups.get u)).length
  let e := Fintype.equivFin labels
  let group : Fin (Fintype.card labels) → Fin groups.length := fun k => (e.symm k).1
  let size : Fin (Fintype.card labels) → ℕ := fun k =>
    (groupPieces (groups.get (e.symm k).1)).getD (e.symm k).2.val 0
  let f : Fin (groupPieces (groups.get j)).length → {k // group k = j} := fun k =>
    ⟨e ⟨j,k⟩, by simp [group]⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b hab
      have hh := congrArg Subtype.val hab
      apply e.injective at hh
      exact Fin.ext ((Fin.heq_ext_iff rfl).mp (Sigma.mk.inj_iff.mp hh).2)
    · rintro ⟨k,hk⟩
      rcases hval : e.symm k with ⟨u,v⟩
      have hz : u = j := by simpa [group,hval] using hk
      subst u
      refine ⟨v,?_⟩
      apply Subtype.ext
      have hh := e.apply_symm_apply k
      rw [hval] at hh
      exact hh
  let ef := Equiv.ofBijective f hf
  have hsum : (∑ k : {k // group k = j}, weight (size k.val)) =
      ∑ k : Fin (groupPieces (groups.get j)).length, weight ((groupPieces (groups.get j)).get k) := by
    symm
    apply Fintype.sum_equiv ef
    intro k
    change weight ((groupPieces (groups.get j)).get k) =
      weight ((groupPieces (groups.get (e.symm (e ⟨j,k⟩)).1)).getD (e.symm (e ⟨j,k⟩)).2.val 0)
    have he : e.symm (e ⟨j,k⟩) = ⟨j,k⟩ := e.symm_apply_apply _
    have hidx := congrArg (fun z : labels => z.2.val) he
    have hfst := congrArg (fun z : labels => z.1) he
    change (e.symm (e ⟨j,k⟩)).2.val = k.val at hidx
    change (e.symm (e ⟨j,k⟩)).1 = j at hfst
    rw [hidx,hfst]
    simp [List.getD_eq_getElem?_getD]
  rw [hsum, ← List.sum_ofFn]
  congr 1
  rw [List.ofFn_eq_map]
  change (List.finRange (groupPieces (groups.get j)).length).map (weight ∘ (groupPieces (groups.get j)).get) = _
  rw [← List.map_map, List.map_get_finRange]

theorem list_count_indicator (xs : List ℕ) (n : ℕ) :
    (xs.map (fun x => if x=n then 1 else 0)).sum = xs.count n := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases h : x=n <;> simp [h,ih, Nat.add_comm]

/-- Reindexing all members of a list of groups preserves their multiset
of piece sizes. -/
theorem indexed_groups_perm_flatten (groups : List (ℕ × List ℕ)) :
    let labels := Σ u : Fin groups.length, Fin (groupPieces (groups.get u)).length
    let e := Fintype.equivFin labels
    let size : Fin (Fintype.card labels) → ℕ := fun k =>
      (groupPieces (groups.get (e.symm k).1)).getD (e.symm k).2.val 0
    (List.ofFn size).Perm (groups.flatMap groupPieces) := by
  classical
  dsimp only
  let labels := Σ u : Fin groups.length, Fin (groupPieces (groups.get u)).length
  let e := Fintype.equivFin labels
  let size : Fin (Fintype.card labels) → ℕ := fun k =>
    (groupPieces (groups.get (e.symm k).1)).getD (e.symm k).2.val 0
  let group : Fin (Fintype.card labels) → Fin groups.length := fun k => (e.symm k).1
  apply List.perm_iff_count.mpr
  intro n
  have hf : (List.ofFn size).count n = ∑ k, if size k=n then 1 else 0 := by
    rw [← list_count_indicator]
    rw [List.map_ofFn, List.sum_ofFn]
    rfl
  rw [hf, ← Fintype.sum_fiberwise group (fun k => if size k=n then 1 else 0)]
  have hgroups : (∑ j, ∑ k : {k // group k = j}, if size k.val=n then 1 else 0) =
      ∑ j : Fin groups.length, (groupPieces (groups.get j)).count n := by
    apply Finset.sum_congr rfl
    intro j _
    rw [← list_count_indicator]
    exact indexed_group_weight_sum (fun x => if x=n then 1 else 0) groups j
  rw [hgroups, List.count_flatMap]
  rw [← List.sum_ofFn]
  congr 1
  rw [List.ofFn_eq_map]
  change (List.finRange groups.length).map ((List.count n ∘ groupPieces) ∘ groups.get) = _
  rw [← List.map_map, List.map_get_finRange]

/-- A permutation of a complete list of part sizes preserves graph
realizability, including a change in which label is first. -/
theorem partitionable_list_perm {m : ℕ} (arms : Fin m → ℕ) (left right : List ℕ)
    (hp : left.Perm right) : Partitionable arms left.get ↔ Partitionable arms right.get := by
  constructor <;> intro hpart
  · apply partitionable_reorder arms left.get right.get _ hpart
    intro n
    change Nat.card {k : Fin left.length // left[k] = n} = Nat.card {k : Fin right.length // right[k] = n}
    rw [list_fiber_card, list_fiber_card]
    exact hp.count_eq n
  · apply partitionable_reorder arms right.get left.get _ hpart
    intro n
    change Nat.card {k : Fin right.length // right[k] = n} = Nat.card {k : Fin left.length // left[k] = n}
    rw [list_fiber_card, list_fiber_card]
    exact (hp.count_eq n).symm

theorem partitionable_ofFn {m n : ℕ} (arms : Fin m → ℕ) (sizes : Fin n → ℕ)
    (hpart : Partitionable arms sizes) : Partitionable arms (List.ofFn sizes).get := by
  let e : Fin n ≃ Fin (List.ofFn sizes).length := (finCongr List.length_ofFn).symm
  apply partitionable_relabel arms sizes (List.ofFn sizes).get e _ hpart
  intro k
  rw [List.get_ofFn]
  congr 1

/-- A realizable partition into grouped parts can be refined to the
original pieces when the central group's non-anchor pieces fit in the
short arm and all other coarse groups exceed that arm. -/
theorem refine_grouped_tripod (arms : Fin 3 → ℕ) (central : ℕ × List ℕ)
    (groups : List (ℕ × List ℕ))
    (hpos : ∀ g ∈ groups, ∀ x ∈ groupPieces g, 0 < x)
    (hepos : ∀ x ∈ central.2, 0 < x)
    (hshort : ∀ g ∈ groups, arms 2 < groupSize g)
    (hefit : central.2.sum ≤ arms 2)
    (hmax : ∀ g ∈ groups, groupSize g ≤ groupSize central)
    (htotal : groupSize central+(groups.map groupSize).sum = 1+∑ j, arms j)
    (hcoarse : Partitionable arms (Fin.cases (groupSize central) (fun j => groupSize (groups.get j)))) :
    Partitionable arms (central.1::(groups.flatMap groupPieces++central.2)).get := by
  classical
  let labels := Σ u : Fin groups.length, Fin (groupPieces (groups.get u)).length
  let e := Fintype.equivFin labels
  let size : Fin (Fintype.card labels) → ℕ := fun k =>
    (groupPieces (groups.get (e.symm k).1)).getD (e.symm k).2.val 0
  let group : Fin (Fintype.card labels) → Fin groups.length := fun k => (e.symm k).1
  let extra : Fin central.2.length → ℕ := central.2.get
  have hp : ∀ k, 0 < size k := by
    intro k
    have hg : groups.get (e.symm k).1 ∈ groups := List.get_mem _ _
    have hv := hpos _ hg _ (List.get_mem (groupPieces (groups.get (e.symm k).1)) (e.symm k).2)
    dsimp [size]
    simpa [List.getD_eq_getElem?_getD, (e.symm k).2.isLt] using hv
  have hep : ∀ k, 0 < extra k := fun k => hepos _ (List.get_mem _ _)
  have hsumGroup : ∀ j : Fin groups.length,
      (∑ k : {k // group k = j}, size k.val) = groupSize (groups.get j) := indexed_group_sum groups
  have hsg : (∑ k, size k) = (groups.map groupSize).sum := by
    rw [← Fintype.sum_fiberwise group size]
    simp_rw [hsumGroup]
    rw [← List.sum_ofFn]
    congr 1
    rw [List.ofFn_eq_map]
    change (List.finRange groups.length).map (groupSize ∘ groups.get) = _
    rw [← List.map_map, List.map_get_finRange]
  have hesum : (∑ k, extra k) = central.2.sum := by
    rw [← List.sum_ofFn, List.ofFn_get]
  have hs : ∀ j : Fin groups.length, arms 2 < ∑ k : {k // group k = j}, size k.val := by
    intro j
    rw [hsumGroup]
    exact hshort _ (List.get_mem _ _)
  have hm : ∀ j : Fin groups.length, (∑ k : {k // group k = j}, size k.val) ≤ central.1+∑ k, extra k := by
    intro j
    rw [hsumGroup,hesum]
    exact hmax _ (List.get_mem _ _)
  have ht : central.1+(∑ k, size k)+(∑ k, extra k) = 1+∑ j, arms j := by
    rw [hsg,hesum]
    dsimp [groupSize] at htotal
    omega
  have hc : Partitionable arms (Fin.cases (central.1+∑ k, extra k)
      (fun j => ∑ k : {k // group k = j}, size k.val)) := by
    simp only [hesum, hsumGroup]
    exact hcoarse
  have hp' := refine_all_parts_with_short_arm arms central.1 size extra group hp hep hs
    (by simpa [hesum] using hefit) hm ht hc
  let joined : Fin (Fintype.card labels+central.2.length) → ℕ := fun k =>
    Sum.elim size extra (finSumFinEquiv.symm k)
  have hlist := partitionable_ofFn arms (Fin.cases central.1 joined) hp'
  have hperm : (List.ofFn (Fin.cases central.1 joined)).Perm
      (central.1::(groups.flatMap groupPieces++central.2)) := by
    rw [List.ofFn_succ]
    change (central.1::List.ofFn joined).Perm (central.1::(groups.flatMap groupPieces++central.2))
    apply List.Perm.cons
    rw [List.ofFn_add]
    have heqL : (List.ofFn fun i : Fin (Fintype.card labels) => joined (Fin.castLE (Nat.le_add_right _ _) i)) = List.ofFn size := by
      congr 1
      funext i
      have hc : Fin.castLE (Nat.le_add_right _ _) i = Fin.castAdd central.2.length i := by apply Fin.ext; rfl
      rw [hc]
      simp [joined, ← finSumFinEquiv_apply_left]
    have heqR : (List.ofFn fun i : Fin central.2.length => joined (Fin.natAdd (Fintype.card labels) i)) = central.2 := by
      calc
        (List.ofFn fun i : Fin central.2.length => joined (Fin.natAdd (Fintype.card labels) i)) = List.ofFn extra := by
          congr 1
          funext i
          simp [joined, ← finSumFinEquiv_apply_right]
        _ = central.2 := List.ofFn_get central.2
    rw [heqL,heqR]
    exact (indexed_groups_perm_flatten groups).append_right central.2
  exact (partitionable_list_perm arms _ _ hperm).1 hlist

theorem group_flat_sum (groups : List (ℕ × List ℕ)) :
    (groups.flatMap groupPieces).sum = (groups.map groupSize).sum := by
  induction groups with
  | nil => rfl
  | cons g gs ih =>
    cases g with
    | mk a xs => simp [groupPieces,groupSize,ih,Nat.add_assoc]

/-- Choose a group with largest total size. -/
theorem exists_largest_group (groups : List (ℕ × List ℕ)) (hne : groups ≠ []) :
    ∃ central ∈ groups, ∀ g ∈ groups, groupSize g ≤ groupSize central := by
  let values := groups.map groupSize
  have hv : values ≠ [] := by simpa [values] using hne
  have hm : values.max hv ∈ values := List.max_mem hv
  obtain ⟨central,hcentral,heq⟩ := List.mem_map.mp hm
  refine ⟨central,hcentral,?_⟩
  intro g hg
  have h : groupSize g ≤ values.max hv := by
    apply List.le_max_of_mem
    exact List.mem_map.mpr ⟨g,hg,rfl⟩
  rw [heq]
  exact h

/-- Source tests 1 and 5 realize every positive tripod partition that
contains at least one part larger than the shortest arm. -/
theorem tripod_with_large_part_from_source (arms : Fin 3 → ℕ) (hshortpos : 0 < arms 2)
    (hcarry : ∀ k, 0 < k → k ≤ arms 1+arms 2 → (∑ j, arms j%k)/k ≤ 1)
    (hsource5 : ∀ i, 0 < i → i ≤ arms 1+arms 2 → ∀ a b : ℕ, a ≤ i → 1 ≤ b →
      a*i+b*(i+1) = 1+∑ j, arms j →
      (∑ j, arms j%(i+1))/(i+1) = 1 →
      ∃ p : Fin 3, (∑ j, arms j%(i+1))%(i+1) < arms p%(i+1) ∧
        i+1 ≤ arms p/i+arms p%(i+1))
    (sentinel : ℕ) (parts : List ℕ) (hsentinel : arms 2 < sentinel)
    (hpos : ∀ x ∈ parts, 0 < x)
    (htotal : sentinel+parts.sum = 1+∑ j, arms j) :
    Partitionable arms (Fin.cases sentinel parts.get) := by
  classical
  obtain ⟨groups,hperm,hgroups⟩ := greedy_groups (arms 2) [] parts sentinel (by simp) hsentinel
  have hperm : (groups.flatMap groupPieces).Perm (parts++[sentinel]) := by simpa using hperm
  have hne : groups ≠ [] := by
    intro he
    subst groups
    have hh := hperm.length_eq
    simp at hh
  obtain ⟨central,hcentral,hmax⟩ := exists_largest_group groups hne
  let others := groups.erase central
  have hgroupperm : groups.Perm (central::others) := List.perm_cons_erase hcentral
  have hother (g) (hg : g ∈ others) : g ∈ groups :=
    hgroupperm.mem_iff.mpr (by simp [hg])
  have hpieces (g) (hg : g ∈ groups) (x) (hx : x ∈ groupPieces g) : 0 < x := by
    have hflat : x ∈ groups.flatMap groupPieces := List.mem_flatMap.mpr ⟨g,hg,hx⟩
    have horig := hperm.mem_iff.mp hflat
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at horig
    rcases horig with h | h
    · exact hpos x h
    · subst x; omega
  have hotherpos : ∀ g ∈ others, ∀ x ∈ groupPieces g, 0 < x := by
    intro g hg x hx
    exact hpieces g (hother g hg) x hx
  have hcentralpos : ∀ x ∈ central.2, 0 < x := by
    intro x hx
    apply hpieces central hcentral x
    simp [groupPieces,hx]
  have hothershort : ∀ g ∈ others, arms 2 < groupSize g := by
    intro g hg
    exact (hgroups g (hother g hg)).1
  have hcenterfit : central.2.sum ≤ arms 2 := (hgroups central hcentral).2
  have hcentershort : arms 2 < groupSize central := (hgroups central hcentral).1
  have hothermax : ∀ g ∈ others, groupSize g ≤ groupSize central := by
    intro g hg
    exact hmax g (hother g hg)
  have htotalGroups : groupSize central+(others.map groupSize).sum = 1+∑ j, arms j := by
    have hs := hperm.sum_eq
    rw [group_flat_sum] at hs
    have hgs := (hgroupperm.map groupSize).sum_eq
    simp only [List.map_cons, List.sum_cons] at hgs
    simp only [List.sum_append, List.sum_cons, List.sum_nil, add_zero] at hs
    omega
  let coarseParts := others.map groupSize
  have hcoarsemax : ∀ x ∈ coarseParts, x ≤ groupSize central := by
    intro x hx
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hx
    exact hothermax g hg
  have hcoarseshort : ∀ x ∈ coarseParts, arms 2 < x := by
    intro x hx
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hx
    exact hothershort g hg
  have hcoarse' := large_parts_from_index_range arms hshortpos hcarry hsource5
    (groupSize central) coarseParts hcoarsemax hcentershort hcoarseshort htotalGroups
  have hcoarse : Partitionable arms (Fin.cases (groupSize central) (fun j => groupSize (others.get j))) := by
    let len : coarseParts.length+1 = others.length+1 := by simp [coarseParts]
    let ee : Fin (coarseParts.length+1) ≃ Fin (others.length+1) := finCongr len
    apply partitionable_relabel arms (Fin.cases (groupSize central) coarseParts.get)
      (Fin.cases (groupSize central) (fun j => groupSize (others.get j))) ee _ hcoarse'
    intro k
    cases k using Fin.cases with
    | zero => simp [ee]
    | succ k =>
      simp [ee, coarseParts, finCongr_apply, List.getElem_map]
  have hrefined := refine_grouped_tripod arms central others hotherpos hcentralpos hothershort
    hcenterfit hothermax htotalGroups hcoarse
  have hflatperm : (central.1::(others.flatMap groupPieces++central.2)).Perm (sentinel::parts) := by
    have hgflat := hgroupperm.flatMap (fun g _ => List.Perm.refl (groupPieces g))
    have hswap : (central.1::(others.flatMap groupPieces++central.2)).Perm
        ((central::others).flatMap groupPieces) := by
      simp only [List.flatMap_cons,groupPieces]
      exact (List.perm_append_comm (l₁ := others.flatMap groupPieces) (l₂ := central.2)).cons central.1
    have hend : (parts++[sentinel]).Perm (sentinel::parts) := by
      simp
    exact hswap.trans (hgflat.symm.trans (hperm.trans hend))
  have hp := (partitionable_list_perm arms _ _ hflatperm).1 hrefined
  have heq : (sentinel::parts).get = (Fin.cases sentinel parts.get : Fin (parts.length+1) → ℕ) := by
    funext k
    cases k using Fin.cases with
    | zero => rfl
    | succ k => rfl
  rw [heq] at hp
  exact hp

end Hornak
-- ==== END HornakGroupGraph ====

-- ==== BEGIN HornakWozniakAVD ====

/-!
# The two conjectures of Horňák and Woźniak on decomposable star-like trees

A tree is arbitrarily vertex decomposable (AVD) if for every list of positive integers with sum
its order, its vertex set splits into connected sets of those sizes. This file proves

* `admissible_tripods`: for `2 ≤ a ≤ b ≤ c`, if the five tests hold for `(a,b,c)` at every index
  from 1 to `a+b-2`, then the tripod with arm orders `(a,b,c)` is AVD;
* `admissible_four_arms`: for `2 ≤ a ≤ b ≤ c`, if the five tests hold for `(a,b,c)` and for
  `(2,a,b,c)` at every index from 1 to `a+b-2`, then the four-arm tree with arm orders
  `(2,a,b,c)` is AVD;
* `avd_trees_with_prescribed_arm`: for `A ≥ 1` and `B` a positive multiple of
  `lcm(1,…,2A+1)`, the trees with arm lengths `(A,B,A+B+1)` and `(1,A,B,A+B+1)` are AVD.

Only tests 1, 2 and 5 are used (`avd_tripod_of_threeTests`, `avd_four_arms_of_threeTests`).

The written proof quotes from Barth and coauthors a reduction to parts of sizes `M-1` and `M` and
at most one smaller part. Here `pack_of_tests` proves what is needed from it, under tests 1, 2
and 5. A largest part `M` is reserved for the centre, and the other parts are packed in three bins,
the regular arms `a ≤ b ≤ c`. With an extra arm of length `lam` (0 or 1) that no part fits into,
the bins leave `M-1-lam` places unused.

* If no other part is `M` and some part is `x ≤ M-2`, replace the central part by `M-1` and `x`
  by `x+1`.
* If another part is `M` and there are two parts `z ≤ x ≤ M-2`, merge them when `x+z ≤ M`, and
  otherwise replace `x` and `M` by `x+1` and `M-1` (`Pack.balance`).

A packing of the new list gives one of the old list. The two balancing steps decrease the sum of
the squares of all parts and keep the number of parts; merging decreases that number. The
reduction stops at lists with only the sizes `M-1` and `M` (`regular_base`) or with one smaller
part and a further part `M` (`terminal_pack`). For `M < a` the modules on the exceptional
partition apply; if a part equals `a`, it fills the shortest regular arm and the rest goes in two
bins (`two_bins`); in the remaining cases all other parts are longer than `a`, apart possibly
from the small one, and a second balancing argument applies (`Pack.balance_large`, `large_pack`).

For four arms, a list with a part of size one has this part placed on the one-edge arm, and the
rest is a partition for the tripod. In all other lists every part is longer than that arm.

The graph realization of an assignment and the two arithmetic families are taken from the
`Hornak*` modules of this package.
-/

namespace HornakWozniakAVD

/-! ### Packing the noncentral parts -/

/-- The parts in `L` can be distributed among three bins of capacities `a`, `b` and `c`. -/
def Pack (a b c : ℕ) (L : Multiset ℕ) : Prop :=
  ∃ A B C : Multiset ℕ, L = A+B+C ∧ A.sum ≤ a ∧ B.sum ≤ b ∧ C.sum ≤ c

theorem Pack.swap_left {a b c : ℕ} {L : Multiset ℕ} (h : Pack a b c L) : Pack b a c L := by
  obtain ⟨A,B,C,rfl,hA,hB,hC⟩ := h
  exact ⟨B,A,C,by abel,hB,hA,hC⟩

theorem Pack.swap_right {a b c : ℕ} {L : Multiset ℕ} (h : Pack a b c L) : Pack a c b L := by
  obtain ⟨A,B,C,rfl,hA,hB,hC⟩ := h
  exact ⟨A,C,B,by abel,hA,hC,hB⟩

/-- Remove a given part from the bin containing it. -/
theorem cons_eq_add_three {x : ℕ} {R A B C : Multiset ℕ} (h : x ::ₘ R = A+B+C) :
    (∃ A', A = x ::ₘ A' ∧ R = A'+B+C) ∨ (∃ B', B = x ::ₘ B' ∧ R = A+B'+C) ∨
      (∃ C', C = x ::ₘ C' ∧ R = A+B+C') := by
  have hx : x ∈ A+B+C := h ▸ Multiset.mem_cons_self x R
  rcases Multiset.mem_add.mp hx with hx | hx
  · rcases Multiset.mem_add.mp hx with hx | hx
    · obtain ⟨A',rfl⟩ := Multiset.exists_cons_of_mem hx
      exact Or.inl ⟨A',rfl,by simpa only [Multiset.cons_add,Multiset.cons_inj_right] using h⟩
    · obtain ⟨B',rfl⟩ := Multiset.exists_cons_of_mem hx
      exact Or.inr (Or.inl ⟨B',rfl,by
        simpa only [Multiset.cons_add,Multiset.add_cons,Multiset.cons_inj_right] using h⟩)
  · obtain ⟨C',rfl⟩ := Multiset.exists_cons_of_mem hx
    exact Or.inr (Or.inr ⟨C',rfl,by simpa only [Multiset.add_cons,Multiset.cons_inj_right] using h⟩)

/-- Decreasing one part preserves a packing. -/
theorem Pack.decrease {a b c x y : ℕ} {R : Multiset ℕ} (h : Pack a b c (y ::ₘ R)) (hxy : x ≤ y) :
    Pack a b c (x ::ₘ R) := by
  obtain ⟨A,B,C,hL,hA,hB,hC⟩ := h
  rcases cons_eq_add_three hL with ⟨A',rfl,rfl⟩ | ⟨B',rfl,rfl⟩ | ⟨C',rfl,rfl⟩
  · rw [Multiset.sum_cons] at hA
    exact ⟨x ::ₘ A',B,C,by simp only [Multiset.cons_add],by rw [Multiset.sum_cons]; omega,hB,hC⟩
  · rw [Multiset.sum_cons] at hB
    exact ⟨A,x ::ₘ B',C,by simp only [Multiset.cons_add,Multiset.add_cons],hA,
      by rw [Multiset.sum_cons]; omega,hC⟩
  · rw [Multiset.sum_cons] at hC
    exact ⟨A,B,x ::ₘ C',by simp only [Multiset.add_cons],hA,hB,
      by rw [Multiset.sum_cons]; omega⟩

/-- Splitting one part into two preserves a packing. -/
theorem Pack.split {a b c x y : ℕ} {R : Multiset ℕ} (h : Pack a b c ((x+y) ::ₘ R)) :
    Pack a b c (x ::ₘ y ::ₘ R) := by
  obtain ⟨A,B,C,hL,hA,hB,hC⟩ := h
  rcases cons_eq_add_three hL with ⟨A',rfl,rfl⟩ | ⟨B',rfl,rfl⟩ | ⟨C',rfl,rfl⟩
  · rw [Multiset.sum_cons] at hA
    exact ⟨x ::ₘ y ::ₘ A',B,C,by simp only [Multiset.cons_add],
      by simp only [Multiset.sum_cons]; omega,hB,hC⟩
  · rw [Multiset.sum_cons] at hB
    exact ⟨A,x ::ₘ y ::ₘ B',C,by simp only [Multiset.cons_add,Multiset.add_cons],hA,
      by simp only [Multiset.sum_cons]; omega,hC⟩
  · rw [Multiset.sum_cons] at hC
    exact ⟨A,B,x ::ₘ y ::ₘ C',by simp only [Multiset.add_cons],hA,hB,
      by simp only [Multiset.sum_cons]; omega⟩

/-- The balancing transfer when `M-1` lies in the first bin and `x+1` in the second. Here `A`,
`B` and `C` are the contents of the bins without these two parts. -/
theorem balance_transfer_placed {a b c x z M : ℕ} {R A B C : Multiset ℕ}
    (hR : z ::ₘ R = A+B+C) (hA : A.sum+(M-1) ≤ a) (hB : B.sum+(x+1) ≤ b) (hC : C.sum ≤ c)
    (hzx : z ≤ x) (hxM : x+2 ≤ M) (hxz : M ≤ x+z)
    (hslack : x+M+z+R.sum+M ≤ a+b+c+2) :
    Pack a b c (x ::ₘ M ::ₘ z ::ₘ R) := by
  have hs := congrArg Multiset.sum hR
  simp only [Multiset.sum_cons,Multiset.sum_add] at hs
  by_cases hA' : A.sum+M ≤ a
  · rw [hR]
    exact ⟨M ::ₘ A,x ::ₘ B,C,by simp only [← Multiset.singleton_add]; abel,
      by rw [Multiset.sum_cons]; omega,by rw [Multiset.sum_cons]; omega,hC⟩
  by_cases hB' : B.sum+M ≤ b
  · rw [hR]
    exact ⟨x ::ₘ A,M ::ₘ B,C,by simp only [← Multiset.singleton_add]; abel,
      by rw [Multiset.sum_cons]; omega,by rw [Multiset.sum_cons]; omega,hC⟩
  rcases cons_eq_add_three hR with ⟨A',rfl,rfl⟩ | ⟨B',rfl,rfl⟩ | ⟨C',rfl,rfl⟩ <;>
    simp only [Multiset.sum_cons,Multiset.sum_add] at *
  · exact ⟨M ::ₘ A',x ::ₘ B,z ::ₘ C,by simp only [← Multiset.singleton_add]; abel,
      by rw [Multiset.sum_cons]; omega,by rw [Multiset.sum_cons]; omega,
      by rw [Multiset.sum_cons]; omega⟩
  · exact ⟨z ::ₘ A,M ::ₘ B',x ::ₘ C,by simp only [← Multiset.singleton_add]; abel,
      by rw [Multiset.sum_cons]; omega,by rw [Multiset.sum_cons]; omega,
      by rw [Multiset.sum_cons]; omega⟩
  · exact ⟨x ::ₘ A,z ::ₘ B,M ::ₘ C',by simp only [← Multiset.singleton_add]; abel,
      by rw [Multiset.sum_cons]; omega,by rw [Multiset.sum_cons]; omega,
      by rw [Multiset.sum_cons]; omega⟩

/-- The balancing transfer when `M-1` lies in the first bin. -/
theorem balance_transfer_first {a b c x z M : ℕ} {R A B C : Multiset ℕ}
    (hR : (x+1) ::ₘ z ::ₘ R = A+B+C) (hA : A.sum+(M-1) ≤ a) (hB : B.sum ≤ b) (hC : C.sum ≤ c)
    (hzx : z ≤ x) (hxM : x+2 ≤ M) (hxz : M ≤ x+z)
    (hslack : x+M+z+R.sum+M ≤ a+b+c+2) :
    Pack a b c (x ::ₘ M ::ₘ z ::ₘ R) := by
  rcases cons_eq_add_three hR with ⟨A',rfl,h⟩ | ⟨B',rfl,h⟩ | ⟨C',rfl,h⟩
  · rw [Multiset.sum_cons] at hA
    rw [h]
    exact ⟨x ::ₘ M ::ₘ A',B,C,by simp only [Multiset.cons_add],
      by simp only [Multiset.sum_cons]; omega,hB,hC⟩
  · rw [Multiset.sum_cons] at hB
    exact balance_transfer_placed h hA (by omega) hC hzx hxM hxz hslack
  · rw [Multiset.sum_cons] at hC
    have h' : z ::ₘ R = A+C'+B := by rw [h]; abel
    exact (balance_transfer_placed h' hA (by omega) hB hzx hxM hxz (by omega)).swap_right

/-- **The balancing transfer.** Let `z ≤ x ≤ M-2` with `M ≤ x+z`, and let the three bins leave
at least `M-2` unused places. If the parts can be packed after `x` and `M` have been moved
one step towards each other, then they can be packed. -/
theorem Pack.balance {a b c x z M : ℕ} {R : Multiset ℕ}
    (h : Pack a b c ((x+1) ::ₘ (M-1) ::ₘ z ::ₘ R))
    (hzx : z ≤ x) (hxM : x+2 ≤ M) (hxz : M ≤ x+z)
    (hslack : x+M+z+R.sum+M ≤ a+b+c+2) :
    Pack a b c (x ::ₘ M ::ₘ z ::ₘ R) := by
  rw [Multiset.cons_swap] at h
  obtain ⟨A,B,C,hL,hA,hB,hC⟩ := h
  rcases cons_eq_add_three hL with ⟨A',rfl,h⟩ | ⟨B',rfl,h⟩ | ⟨C',rfl,h⟩
  · rw [Multiset.sum_cons] at hA
    exact balance_transfer_first h (by omega) hB hC hzx hxM hxz hslack
  · rw [Multiset.sum_cons] at hB
    have h' : (x+1) ::ₘ z ::ₘ R = B'+A+C := by rw [h]; abel
    exact (balance_transfer_first h' (by omega) hA hC hzx hxM hxz (by omega)).swap_left
  · rw [Multiset.sum_cons] at hC
    have h' : (x+1) ::ₘ z ::ₘ R = C'+A+B := by rw [h]; abel
    exact (balance_transfer_first h' (by omega) hA hB hzx hxM hxz (by omega)).swap_left.swap_right

/-- If every part is longer than the first bin, that bin is empty. -/
theorem Pack.two_of_large {a b c : ℕ} {L : Multiset ℕ} (h : Pack a b c L)
    (hL : ∀ y ∈ L, a < y) : ∃ B C : Multiset ℕ, L = B+C ∧ B.sum ≤ b ∧ C.sum ≤ c := by
  obtain ⟨A,B,C,rfl,hA,hB,hC⟩ := h
  have hA0 : A = 0 := by
    apply Multiset.eq_zero_of_forall_notMem
    intro y hy
    have h1 := hL y (by simp [hy])
    have h2 := Multiset.le_sum_of_mem hy
    omega
  subst hA0
  exact ⟨B,C,by simp,hB,hC⟩

/-- The two-bin balancing transfer when `M-1` lies in the first of the two bins. -/
theorem large_transfer_first {a b c x M : ℕ} {R B C : Multiset ℕ}
    (hR : (x+1) ::ₘ R = B+C) (hB : B.sum+(M-1) ≤ b) (hC : C.sum ≤ c)
    (hxM : x+2 ≤ M) (hslack : M+R.sum+M ≤ b+c+1) :
    Pack a b c (x ::ₘ M ::ₘ R) := by
  have hR' : (x+1) ::ₘ R = 0+B+C := by simpa using hR
  have hs := congrArg Multiset.sum hR
  simp only [Multiset.sum_cons,Multiset.sum_add] at hs
  rcases cons_eq_add_three hR' with ⟨A',h0,-⟩ | ⟨B',rfl,rfl⟩ | ⟨C',rfl,rfl⟩
  · exact absurd h0.symm (Multiset.cons_ne_zero)
  · rw [Multiset.sum_cons] at hB
    exact ⟨0,x ::ₘ M ::ₘ B',C,by simp only [← Multiset.singleton_add]; abel,by simp,
      by simp only [Multiset.sum_cons]; omega,hC⟩
  · simp only [Multiset.sum_cons,Multiset.sum_add] at *
    by_cases hB' : B.sum+M ≤ b
    · exact ⟨0,M ::ₘ B,x ::ₘ C',by simp only [← Multiset.singleton_add]; abel,by simp,
        by rw [Multiset.sum_cons]; omega,by rw [Multiset.sum_cons]; omega⟩
    · exact ⟨0,x ::ₘ B,M ::ₘ C',by simp only [← Multiset.singleton_add]; abel,by simp,
        by rw [Multiset.sum_cons]; omega,by rw [Multiset.sum_cons]; omega⟩

/-- The balancing transfer when every part of the balanced list is longer than the first bin.
The sizes in `R` and two parts of size `M` have sum at most `b+c+1`. -/
theorem Pack.balance_large {a b c x M : ℕ} {R : Multiset ℕ}
    (h : Pack a b c ((x+1) ::ₘ (M-1) ::ₘ R))
    (hall : ∀ y ∈ (x+1) ::ₘ (M-1) ::ₘ R, a < y)
    (hxM : x+2 ≤ M) (hslack : M+R.sum+M ≤ b+c+1) :
    Pack a b c (x ::ₘ M ::ₘ R) := by
  obtain ⟨B,C,hL,hB,hC⟩ := h.two_of_large hall
  rw [Multiset.cons_swap] at hL
  have hL' : (M-1) ::ₘ (x+1) ::ₘ R = 0+B+C := by simpa using hL
  rcases cons_eq_add_three hL' with ⟨A',h0,-⟩ | ⟨B',rfl,h⟩ | ⟨C',rfl,h⟩
  · exact absurd h0.symm (Multiset.cons_ne_zero)
  · rw [Multiset.sum_cons] at hB
    exact large_transfer_first (by simpa using h) (by omega) hC hxM hslack
  · rw [Multiset.sum_cons] at hC
    have h' : (x+1) ::ₘ R = C'+B := by rw [h]; simp [add_comm]
    exact (large_transfer_first h' (by omega) hB hxM (by omega)).swap_right

/-- Two bins hold every list of positive parts of size at most `M`, one of them smaller than
`M`, that leaves at least `M-2` unused places. -/
theorem two_bins {b c M z : ℕ} {L : Multiset ℕ} (hL : ∀ y ∈ L, 0 < y ∧ y ≤ M)
    (hz : z ∈ L) (hzM : z < M) (hslack : L.sum+M ≤ b+c+2) :
    ∃ B C : Multiset ℕ, L = B+C ∧ B.sum ≤ b ∧ C.sum ≤ c := by
  classical
  have hex : ∃ s, ∃ B C : Multiset ℕ, L = B+C ∧ B.sum+s = b := ⟨b,0,L,by simp,by simp⟩
  obtain ⟨B,C,hBC,hs⟩ := Nat.find_spec hex
  have hmin : ∀ t, t < Nat.find hex → ¬ ∃ B C : Multiset ℕ, L = B+C ∧ B.sum+t = b :=
    fun t ht => Nat.find_min hex ht
  set s := Nat.find hex
  have hsum := congrArg Multiset.sum hBC
  rw [Multiset.sum_add] at hsum
  refine ⟨B,C,hBC,by omega,?_⟩
  by_contra hC
  have hrest : ∀ y ∈ C, s < y := by
    intro y hy
    by_contra hys
    obtain ⟨C',rfl⟩ := Multiset.exists_cons_of_mem hy
    have hy0 := (hL y (by rw [hBC]; simp)).1
    exact hmin (s-y) (by omega) ⟨y ::ₘ B,C',by rw [hBC]; simp,by rw [Multiset.sum_cons]; omega⟩
  have hCne : C ≠ 0 := by rintro rfl; simp at hC
  obtain ⟨y,hy⟩ := Multiset.exists_mem_of_ne_zero hCne
  have hyM := (hL y (by rw [hBC]; simp [hy])).2
  have hys := hrest y hy
  have hsM : M ≤ s+1 := by omega
  have hzB : z ∈ B := by
    rcases Multiset.mem_add.mp (hBC ▸ hz) with h | h
    · exact h
    · have := hrest z h
      omega
  obtain ⟨B',rfl⟩ := Multiset.exists_cons_of_mem hzB
  obtain ⟨C',rfl⟩ := Multiset.exists_cons_of_mem hy
  have hz0 := (hL z hz).1
  rw [Multiset.sum_cons] at hs
  exact hmin (s+z-y) (by omega) ⟨y ::ₘ B',z ::ₘ C',by
    rw [hBC]; simp only [← Multiset.singleton_add]; abel,by rw [Multiset.sum_cons]; omega⟩

/-! ### The two source families -/

/-- The capacities of the star-like tree with regular arms `a`, `b`, `c` and one further arm of
length `lam`, measured in edges. For `lam = 0` this is the tripod. -/
def armLengths (lam a b c : ℕ) : Fin 4 → ℕ := Fin.cases lam ![a,b,c]

theorem sum_armLengths (lam a b c : ℕ) : ∑ j, armLengths lam a b c j = lam+a+b+c := by
  simp [armLengths,Fin.sum_univ_succ]
  omega

/-- Tests 1, 2 and 5 of Horňák and Woźniak for arm lengths `x` measured in edges and all
indices from 1 to `N`. -/
structure ThreeTests {m : ℕ} (x : Fin m → ℕ) (N : ℕ) : Prop where
  one : ∀ k, 1 ≤ k → k ≤ N → (∑ j, x j%k)/k ≤ 1
  two : ∀ k, 1 ≤ k → k ≤ N → (∑ j, x j%k)/k = 1 → ∃ p, (∑ j, x j%k)%k < x p%k
  five : ∀ i, 1 ≤ i → i ≤ N → ∀ f g : ℕ, f ≤ i → 1 ≤ g → f*i+g*(i+1) = 1+∑ j, x j →
    (∑ j, x j%(i+1))/(i+1) = 1 →
    ∃ p, (∑ j, x j%(i+1))%(i+1) < x p%(i+1) ∧ i+1 ≤ x p/i+x p%(i+1)

/-- A realizable partition whose noncentral parts are at most the central part and longer than
the extra arm gives a packing in the regular arms. -/
theorem pack_of_partitionable {lam a b c M : ℕ} {l : List ℕ}
    (hl : ∀ y ∈ l, lam < y ∧ y ≤ M)
    (h : Hornak.Partitionable (armLengths lam a b c) (Fin.cases M l.get)) :
    Pack a b c (l : Multiset ℕ) := by
  classical
  obtain ⟨host,hfit⟩ := Hornak.largest_first_to_assignment (armLengths lam a b c) M l.get
    (fun k => (hl _ (List.get_mem _ _)).2) h
  have hfit' : ∀ j, (((Finset.univ.filter fun k => host k = j).val.map l.get).sum) ≤
      armLengths lam a b c j := by
    intro j
    refine le_trans (le_of_eq ?_) (hfit j)
    change ∑ k ∈ Finset.univ.filter (fun k => host k = j), l.get k = _
    exact Finset.sum_subtype _ (by simp) _
  have h0 : ∀ k, host k ≠ 0 := by
    intro k hk
    have h1 := hfit' 0
    have h2 : l.get k ≤ ((Finset.univ.filter fun k => host k = 0).val.map l.get).sum :=
      Multiset.le_sum_of_mem (Multiset.mem_map_of_mem _ (by simp [hk]))
    have h3 := (hl _ (List.get_mem l k)).1
    change _ ≤ lam at h1
    omega
  refine ⟨_,_,_,?_,hfit' 1,hfit' 2,hfit' 3⟩
  have hlist : (l : Multiset ℕ) = (Finset.univ : Finset (Fin l.length)).val.map l.get := by
    simp [Fin.univ_val_map]
  rw [hlist,← Multiset.map_add,← Multiset.map_add]
  congr 1
  ext k
  have h4 : host k = 0 ∨ host k = 1 ∨ host k = 2 ∨ host k = 3 := by
    generalize host k = t
    fin_cases t <;> simp
  simp only [Multiset.count_add,Finset.filter_val,Multiset.count_filter]
  rcases h4 with h4 | h4 | h4 | h4
  · exact absurd h4 (h0 k)
  all_goals simp [h4]

/-- Test 1 at the modulus one above the test range. -/
theorem carry_above {lam a b c i : ℕ} (hi : 1 ≤ i)
    (hab : a+b+lam ≤ i+1) :
    (∑ j, armLengths lam a b c j%(i+1))/(i+1) ≤ 1 := by
  have hc := Nat.mod_lt c (show 0 < i+1 by omega)
  have ha := Nat.mod_le a (i+1)
  have hb := Nat.mod_le b (i+1)
  have hl := Nat.mod_le lam (i+1)
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul (by omega)]
  simp [armLengths,Fin.sum_univ_succ]
  omega

variable {lam a b c : ℕ}

/-- **Two consecutive sizes.** Under tests 1, 2 and 5, a list with only the sizes `M-1` and `M`
and with a further part `M` at the centre can be packed. -/
theorem regular_base (hlam : lam ≤ 1) (T : ThreeTests (armLengths lam a b c) (a+b))
    {M : ℕ} {L : Multiset ℕ} (hL : ∀ y ∈ L, lam < y ∧ (y+1 = M ∨ y = M))
    (htot : M+L.sum = 1+lam+a+b+c) : Pack a b c L := by
  by_cases hbig : a+b+1+lam ≤ M
  · exact ⟨0,0,L,by simp,by simp,by simp,by omega⟩
  by_cases hM : M ≤ 1
  · have h1 : ∀ y ∈ L, y = 1 := fun y hy => by have := hL y hy; omega
    have hr := Multiset.eq_replicate_card.mpr h1
    have hs : L.sum = Multiset.card L := by
      conv_lhs => rw [hr]
      simp
    by_cases hL0 : L = 0
    · subst hL0
      exact ⟨0,0,0,by simp,by simp,by simp,by simp⟩
    obtain ⟨y,hy⟩ := Multiset.exists_mem_of_ne_zero hL0
    have h2 := hL y hy
    refine ⟨Multiset.replicate a 1,Multiset.replicate b 1,Multiset.replicate c 1,?_,
      by simp,by simp,by simp⟩
    rw [hr,← Multiset.replicate_add,← Multiset.replicate_add]
    congr 1
    omega
  obtain ⟨i,rfl⟩ : ∃ i, M = i+1 := ⟨M-1,by omega⟩
  induction L using Quot.inductionOn with
  | h l =>
  change Pack a b c (l : Multiset ℕ)
  have hl : ∀ y ∈ l, lam < y ∧ (y+1 = i+1 ∨ y = i+1) := hL
  have hvals : ∀ y ∈ l, y = i ∨ y = i+1 := fun y hy => by have := hl y hy; omega
  apply pack_of_partitionable (lam := lam) (M := i+1) (fun y hy => by have := hl y hy; omega)
  have hsum := Hornak.two_value_list_sum l i hvals
  have hsm := sum_armLengths lam a b c
  change (i+1)+(l : Multiset ℕ).sum = _ at htot
  rw [Multiset.sum_coe] at htot
  refine Hornak.regular_partition_from_source5 (armLengths lam a b c) (Fin.cases (i+1) l.get)
    i (l.count i) (l.count (i+1)) (by omega) rfl
    (Hornak.list_fiber_card l i) (Hornak.list_fiber_card l (i+1))
    (fun k => hvals _ (List.get_mem _ _)) (by omega)
    (T.one i (by omega) (by omega)) ?_ (T.five i (by omega) (by omega))
  by_cases hi : i+1 ≤ a+b
  · exact T.one (i+1) (by omega) hi
  · exact carry_above (by omega) (by omega)

/-- **One smaller extra part.** Under tests 1, 2 and 5 and for `M < a`, a list with one part
`z ≤ M-2`, all others of size `M-1` or `M`, and a part `M` at the centre can be packed. -/
theorem exceptional_base (hlam : lam ≤ 1) (hab : a ≤ b) (hbc : b ≤ c)
    (T : ThreeTests (armLengths lam a b c) (a+b))
    {M z : ℕ} {L : Multiset ℕ} (hL : ∀ y ∈ L, lam < y ∧ (y+1 = M ∨ y = M))
    (hz : lam < z) (hzM : z+2 ≤ M) (hMa : M+1 ≤ a)
    (htot : M+z+L.sum = 1+lam+a+b+c) : Pack a b c (z ::ₘ L) := by
  obtain ⟨i,rfl⟩ : ∃ i, M = i+1 := ⟨M-1,by omega⟩
  induction L using Quot.inductionOn with
  | h l =>
  change Pack a b c (z ::ₘ (l : Multiset ℕ))
  rw [Multiset.cons_coe]
  have hl : ∀ y ∈ l, lam < y ∧ (y+1 = i+1 ∨ y = i+1) := hL
  have hvals : ∀ y ∈ l, y = i ∨ y = i+1 := fun y hy => by have := hl y hy; omega
  apply pack_of_partitionable (lam := lam) (M := i+1) (by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · omega
    · have := hl y hy; omega)
  have hsum := Hornak.two_value_list_sum l i hvals
  change (i+1)+z+(l : Multiset ℕ).sum = _ at htot
  rw [Multiset.sum_coe] at htot
  have hres : ∀ k, 2 ≤ k → (∑ j, armLengths lam a b c j%k) = (∑ j, ![a,b,c] j%k)+lam := by
    intro k hk
    have hk' : lam%k = lam := Nat.mod_eq_of_lt (by omega)
    simp [armLengths,Fin.sum_univ_succ,hk']
    omega
  have htwo : ∀ k, 2 ≤ k → k ≤ a+b → ((∑ j, ![a,b,c] j%k)+lam)/k = 1 →
      (∃ p, ((∑ j, ![a,b,c] j%k)+lam)%k < ![a,b,c] p%k) ∨
        ((∑ j, ![a,b,c] j%k)+lam)%k < lam := by
    intro k hk hkN h
    obtain ⟨p,hp⟩ := T.two k (by omega) hkN (by rw [hres k hk]; exact h)
    rw [hres k hk] at hp
    cases p using Fin.cases with
    | zero =>
      right
      have hk' : lam%k = lam := Nat.mod_eq_of_lt (by omega)
      change _ < lam%k at hp
      omega
    | succ p => exact Or.inl ⟨p,hp⟩
  refine Hornak.exceptional_partition_from_source_tests (q := l.length) ![a,b,c]
    (Fin.cases (i+1) (z :: l).get) i z lam (l.count i) (l.count (i+1))
    (by omega) (by omega) (by omega) hlam (by intro p; fin_cases p <;> simp <;> omega)
    (by rw [← hres i (by omega)]; exact T.one i (by omega) (by omega))
    (htwo i (by omega) (by omega))
    (by rw [← hres (i+1) (by omega)]; exact T.one (i+1) (by omega) (by omega))
    (htwo (i+1) (by omega) (by omega))
    (T.five i (by omega) (by omega)) rfl rfl
    (Hornak.list_fiber_card l i) (Hornak.list_fiber_card l (i+1))
    (fun k => hvals _ (List.get_mem _ _)) ?_
  simp [Fin.sum_univ_succ]
  omega

/-! ### The reduction -/

/-- The quantity decreased by a balancing step. -/
def energy (M : ℕ) (L : Multiset ℕ) : ℕ := M*M+(L.map fun x => x*x).sum

theorem square_step {x M : ℕ} (h : x+2 ≤ M) : (x+1)*(x+1)+(M-1)*(M-1) < x*x+M*M := by
  obtain ⟨k,rfl⟩ : ∃ k, M = x+2+k := ⟨M-(x+2),by omega⟩
  have : x+2+k-1 = x+1+k := by omega
  rw [this]
  nlinarith

/-- Under tests 1, 2 and 5, every list with largest part `M` at the centre and all other parts
longer than `a` and than the extra arm can be packed. -/
theorem large_pack (hlam : lam ≤ 1) (T : ThreeTests (armLengths lam a b c) (a+b)) :
    ∀ (e M : ℕ) (L : Multiset ℕ), energy M L = e →
      (∀ y ∈ L, lam < y ∧ a < y ∧ y ≤ M) → M+L.sum = 1+lam+a+b+c → Pack a b c L := by
  intro e
  induction e using Nat.strong_induction_on with
  | h e ih =>
  intro M L he hL htot
  by_cases hsmall : ∃ x ∈ L, x+2 ≤ M
  · obtain ⟨x,hx,hxM⟩ := hsmall
    obtain ⟨R,rfl⟩ := Multiset.exists_cons_of_mem hx
    have hxL := hL x hx
    have hsq := square_step hxM
    by_cases hM : M ∈ R
    · obtain ⟨R,rfl⟩ := Multiset.exists_cons_of_mem hM
      simp only [Multiset.sum_cons] at htot
      simp only [energy,Multiset.map_cons,Multiset.sum_cons] at he
      have hL' : ∀ y ∈ (x+1) ::ₘ (M-1) ::ₘ R, lam < y ∧ a < y ∧ y ≤ M := by
        intro y hy
        rcases Multiset.mem_cons.mp hy with rfl | hy
        · omega
        rcases Multiset.mem_cons.mp hy with rfl | hy
        · omega
        exact hL y (by simp [hy])
      have h := ih _ (by simp only [energy,Multiset.map_cons,Multiset.sum_cons]; omega) M
        ((x+1) ::ₘ (M-1) ::ₘ R) rfl hL' (by simp only [Multiset.sum_cons]; omega)
      exact h.balance_large (fun y hy => (hL' y hy).2.1) hxM (by omega)
    · simp only [Multiset.sum_cons] at htot
      simp only [energy,Multiset.map_cons,Multiset.sum_cons] at he
      have h := ih _ (by simp only [energy,Multiset.map_cons,Multiset.sum_cons]; omega) (M-1)
        ((x+1) ::ₘ R) rfl (by
          intro y hy
          rcases Multiset.mem_cons.mp hy with rfl | hy
          · omega
          have hyM : y ≠ M := fun h => hM (h ▸ hy)
          have := hL y (by simp [hy])
          omega) (by simp only [Multiset.sum_cons]; omega)
      exact h.decrease (by omega)
  · push Not at hsmall
    refine regular_base hlam T (M := M) (fun y hy => ?_) htot
    have h1 := hL y hy
    have h2 := hsmall y hy
    omega

/-- The lists at which the reduction stops: one part `x ≤ M-2`, a further part `M`, and all
remaining parts of size `M-1` or `M`. -/
theorem terminal_pack (hlam : lam ≤ 1) (hab : a ≤ b) (hbc : b ≤ c)
    (T : ThreeTests (armLengths lam a b c) (a+b)) {M x : ℕ} {R : Multiset ℕ}
    (hx : lam < x) (hxM : x+2 ≤ M) (hR : ∀ y ∈ R, lam < y ∧ (y+1 = M ∨ y = M))
    (htot : M+x+M+R.sum = 1+lam+a+b+c) : Pack a b c (x ::ₘ M ::ₘ R) := by
  have hMR : ∀ y ∈ M ::ₘ R, lam < y ∧ (y+1 = M ∨ y = M) := by
    intro y hy
    rcases Multiset.mem_cons.mp hy with rfl | hy
    · omega
    · exact hR y hy
  by_cases hMa : M+1 ≤ a
  · exact exceptional_base hlam hab hbc T hMR hx hxM hMa (by rw [Multiset.sum_cons]; omega)
  by_cases haL : a ∈ M ::ₘ R
  · obtain ⟨Q,hQ⟩ := Multiset.exists_cons_of_mem haL
    have hsQ := congrArg Multiset.sum hQ
    simp only [Multiset.sum_cons] at hsQ
    obtain ⟨B,C,hBC,hB,hC⟩ := two_bins (b := b) (c := c) (M := M) (z := x) (L := x ::ₘ Q) (by
      intro y hy
      rcases Multiset.mem_cons.mp hy with rfl | hy
      · omega
      have := hMR y (by rw [hQ]; simp [hy])
      omega) (by simp) (by omega) (by rw [Multiset.sum_cons]; omega)
    refine ⟨{a},B,C,?_,by simp,hB,hC⟩
    rw [hQ,Multiset.cons_swap,hBC,add_assoc,Multiset.singleton_add]
  have hbig : ∀ y ∈ M ::ₘ R, a < y := by
    intro y hy
    have h1 := hMR y hy
    have h2 : y ≠ a := fun h => haL (h ▸ hy)
    have h3 : M ≠ a := fun h => haL (h ▸ Multiset.mem_cons_self M R)
    omega
  by_cases hxa : x ≤ a
  · have h := large_pack hlam T _ (M+x) (M ::ₘ R) rfl (fun y hy => by
      have h1 := hMR y hy
      have h2 := hbig y hy
      omega) (by rw [Multiset.sum_cons]; omega)
    obtain ⟨B,C,hBC,hB,hC⟩ := h.two_of_large hbig
    exact ⟨{x},B,C,by rw [hBC,add_assoc,Multiset.singleton_add],by simpa using hxa,hB,hC⟩
  · refine large_pack hlam T _ M (x ::ₘ M ::ₘ R) rfl (fun y hy => ?_)
      (by simp only [Multiset.sum_cons]; omega)
    rcases Multiset.mem_cons.mp hy with rfl | hy
    · omega
    have h1 := hMR y hy
    have h2 := hbig y hy
    omega

/-- **The reduction.** Under tests 1, 2 and 5, every list with largest part `M` in the centre
and all other parts longer than the extra arm can be packed in the regular arms. -/
theorem pack_of_tests (hlam : lam ≤ 1) (hab : a ≤ b) (hbc : b ≤ c)
    (T : ThreeTests (armLengths lam a b c) (a+b)) :
    ∀ (n e M : ℕ) (L : Multiset ℕ), Multiset.card L = n → energy M L = e →
      (∀ y ∈ L, lam < y ∧ y ≤ M) → M+L.sum = 1+lam+a+b+c → Pack a b c L := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ihn =>
  intro e
  induction e using Nat.strong_induction_on with
  | h e ih =>
  intro M L hn he hL htot
  by_cases hsmall : ∃ x ∈ L, x+2 ≤ M
  swap
  · push Not at hsmall
    refine regular_base hlam T (M := M) (fun y hy => ?_) htot
    have h1 := hL y hy
    have h2 := hsmall y hy
    omega
  obtain ⟨x,hx,hxM⟩ := hsmall
  obtain ⟨R,rfl⟩ := Multiset.exists_cons_of_mem hx
  have hxL := hL x hx
  by_cases hM : M ∈ R
  swap
  · have hsq := square_step hxM
    simp only [Multiset.sum_cons] at htot
    simp only [energy,Multiset.map_cons,Multiset.sum_cons] at he
    have h := ih _ (by simp only [energy,Multiset.map_cons,Multiset.sum_cons]; omega) (M-1)
      ((x+1) ::ₘ R) (by simpa using hn) rfl (by
        intro y hy
        rcases Multiset.mem_cons.mp hy with rfl | hy
        · omega
        have hyM : y ≠ M := fun h => hM (h ▸ hy)
        have := hL y (by simp [hy])
        omega) (by simp only [Multiset.sum_cons]; omega)
    exact h.decrease (by omega)
  obtain ⟨R,rfl⟩ := Multiset.exists_cons_of_mem hM
  by_cases hz : ∃ z ∈ R, z+2 ≤ M
  swap
  · push Not at hz
    simp only [Multiset.sum_cons] at htot
    refine terminal_pack hlam hab hbc T hxL.1 hxM (fun y hy => ?_) (by omega)
    have h1 := hL y (by simp [hy])
    have h2 := hz y hy
    omega
  obtain ⟨z,hz,hzM⟩ := hz
  obtain ⟨R,rfl⟩ := Multiset.exists_cons_of_mem hz
  -- one step for an ordered pair of small parts
  have key : ∀ u v : ℕ, u+2 ≤ M → v+2 ≤ M → v ≤ u →
      x ::ₘ M ::ₘ z ::ₘ R = u ::ₘ M ::ₘ v ::ₘ R → Pack a b c (u ::ₘ M ::ₘ v ::ₘ R) := by
    intro u v hu hv hvu heq
    rw [heq] at hn he hL htot
    simp only [Multiset.sum_cons] at htot
    simp only [energy,Multiset.map_cons,Multiset.sum_cons] at he
    have huL := hL u (by simp)
    have hvL := hL v (by simp)
    by_cases hmerge : u+v ≤ M
    · have h := ihn (Multiset.card ((u+v) ::ₘ M ::ₘ R))
        (by simp only [Multiset.card_cons] at hn ⊢; omega) _ M ((u+v) ::ₘ M ::ₘ R) rfl rfl (by
          intro y hy
          rcases Multiset.mem_cons.mp hy with rfl | hy
          · omega
          rcases Multiset.mem_cons.mp hy with rfl | hy
          · omega
          exact hL y (by simp [hy])) (by simp only [Multiset.sum_cons]; omega)
      have h' := h.split
      rwa [Multiset.cons_swap v M R] at h'
    · have hsq := square_step hu
      have h := ih _ (by simp only [energy,Multiset.map_cons,Multiset.sum_cons]; omega) M
        ((u+1) ::ₘ (M-1) ::ₘ v ::ₘ R) (by simpa using hn) rfl (by
          intro y hy
          rcases Multiset.mem_cons.mp hy with rfl | hy
          · omega
          rcases Multiset.mem_cons.mp hy with rfl | hy
          · omega
          exact hL y (by
            rcases Multiset.mem_cons.mp hy with rfl | hy
            · simp
            · simp [hy])) (by simp only [Multiset.sum_cons]; omega)
      exact h.balance hvu hu (by omega) (by omega)
  rcases le_total z x with hzx | hxz
  · exact key x z hxM hzM hzx rfl
  · have heq : x ::ₘ M ::ₘ z ::ₘ R = z ::ₘ M ::ₘ x ::ₘ R := by
      simp only [← Multiset.singleton_add]; abel
    rw [heq]
    exact key z x hzM hxM hxz heq

/-! ### Partitions of the actual tree -/

/-- A distribution of the parts in `l` among the arms gives connected parts, with the part `M`
at the centre. -/
theorem partitionable_of_host {m : ℕ} (arms : Fin m → ℕ) {M : ℕ} {l : List ℕ}
    (host : Fin l.length → Fin m) (hpos : ∀ y ∈ l, 0 < y)
    (hfit : ∀ j, (∑ k, if host k = j then l.get k else 0) ≤ arms j)
    (htot : M+l.sum = 1+∑ j, arms j) : Hornak.Partitionable arms (M :: l).get := by
  classical
  have h := Hornak.partition_from_assignment arms M l.get host
    (fun k => hpos _ (List.get_mem _ _)) (fun j => by
      refine le_trans (le_of_eq ?_) (hfit j)
      rw [← Finset.sum_filter]
      exact (Finset.sum_subtype _ (by simp) _).symm)
    (by rw [← List.sum_ofFn,List.ofFn_get]; exact htot)
  have heq : (M :: l).get = (Fin.cases M l.get : Fin (l.length+1) → ℕ) := by
    funext k
    exact Fin.cases rfl (fun _ => rfl) k
  rw [heq]
  exact h

/-- A packing of a list, as an assignment of its positions to the three bins. -/
theorem host_of_pack : ∀ (l : List ℕ) (a b c : ℕ), Pack a b c (l : Multiset ℕ) →
    ∃ host : Fin l.length → Fin 3,
      ∀ j, (∑ k, if host k = j then l.get k else 0) ≤ ![a,b,c] j := by
  intro l
  induction l with
  | nil => exact fun a b c _ => ⟨fun k => 0,fun j => by simp⟩
  | cons x l ih =>
    intro a b c h
    obtain ⟨A,B,C,hL,hA,hB,hC⟩ := h
    rw [← Multiset.cons_coe] at hL
    rcases cons_eq_add_three hL with ⟨A',rfl,h⟩ | ⟨B',rfl,h⟩ | ⟨C',rfl,h⟩
    · rw [Multiset.sum_cons] at hA
      obtain ⟨host,hh⟩ := ih (a-x) b c ⟨A',B,C,h,by omega,hB,hC⟩
      refine ⟨Fin.cons 0 host,fun j => ?_⟩
      have hj := hh j
      change (∑ k : Fin (l.length+1), _) ≤ _
      rw [Fin.sum_univ_succ]
      fin_cases j <;> simp at hj ⊢ <;> omega
    · rw [Multiset.sum_cons] at hB
      obtain ⟨host,hh⟩ := ih a (b-x) c ⟨A,B',C,h,hA,by omega,hC⟩
      refine ⟨Fin.cons 1 host,fun j => ?_⟩
      have hj := hh j
      change (∑ k : Fin (l.length+1), _) ≤ _
      rw [Fin.sum_univ_succ]
      fin_cases j <;> simp at hj ⊢ <;> omega
    · rw [Multiset.sum_cons] at hC
      obtain ⟨host,hh⟩ := ih a b (c-x) ⟨A,B,C',h,hA,hB,by omega⟩
      refine ⟨Fin.cons 2 host,fun j => ?_⟩
      have hj := hh j
      change (∑ k : Fin (l.length+1), _) ≤ _
      rw [Fin.sum_univ_succ]
      fin_cases j <;> simp at hj ⊢ <;> omega

theorem exists_largest_part {t : List ℕ} (ht : 0 < t.sum) :
    ∃ M l, t.Perm (M :: l) ∧ ∀ y ∈ l, y ≤ M := by
  have hne : t.toFinset.Nonempty := by
    rw [List.toFinset_nonempty_iff]
    rintro rfl
    simp at ht
  obtain ⟨M,hM,hmax⟩ := t.toFinset.exists_max_image id hne
  exact ⟨M,t.erase M,List.perm_cons_erase (List.mem_toFinset.mp hM),
    fun y hy => hmax y (List.mem_toFinset.mpr (List.mem_of_mem_erase hy))⟩

/-- Tests 1, 2 and 5 suffice for a tripod with arm lengths `a ≤ b ≤ c`. -/
theorem tripod_partitionable (hab : a ≤ b) (hbc : b ≤ c)
    (T : ThreeTests (armLengths 0 a b c) (a+b)) {t : List ℕ} (hpos : ∀ y ∈ t, 0 < y)
    (htot : t.sum = 1+a+b+c) : Hornak.Partitionable ![a,b,c] t.get := by
  obtain ⟨M,l,hp,hmax⟩ := exists_largest_part (t := t) (by omega)
  have hsum := hp.sum_eq
  rw [List.sum_cons] at hsum
  have hl : ∀ y ∈ l, 0 < y := fun y hy => hpos y (hp.mem_iff.mpr (by simp [hy]))
  have h := pack_of_tests (Nat.zero_le 1) hab hbc T _ _ M (l : Multiset ℕ) rfl rfl
    (fun y hy => ⟨hl y hy,hmax y hy⟩) (by rw [Multiset.sum_coe]; omega)
  obtain ⟨host,hh⟩ := host_of_pack l a b c h
  exact (Hornak.partitionable_list_perm _ _ _ hp).mpr
    (partitionable_of_host _ host hl hh (by simp [Fin.sum_univ_succ]; omega))

/-- Tests 1, 2 and 5 for the tripod and for the four-arm tree suffice for the four-arm tree with
arm lengths `1`, `a ≤ b ≤ c`. -/
theorem four_arms_partitionable (hab : a ≤ b) (hbc : b ≤ c)
    (T₃ : ThreeTests (armLengths 0 a b c) (a+b)) (T₄ : ThreeTests (armLengths 1 a b c) (a+b))
    {t : List ℕ} (hpos : ∀ y ∈ t, 0 < y) (htot : t.sum = 2+a+b+c) :
    Hornak.Partitionable (armLengths 1 a b c) t.get := by
  by_cases h1 : 1 ∈ t
  · have hp1 := List.perm_cons_erase h1
    have hsum1 := hp1.sum_eq
    rw [List.sum_cons] at hsum1
    obtain ⟨M,l,hp,hmax⟩ := exists_largest_part (t := t.erase 1) (by omega)
    have hsum := hp.sum_eq
    rw [List.sum_cons] at hsum
    have hl : ∀ y ∈ l, 0 < y := fun y hy =>
      hpos y (List.mem_of_mem_erase (hp.mem_iff.mpr (by simp [hy])))
    have h := pack_of_tests (Nat.zero_le 1) hab hbc T₃ _ _ M (l : Multiset ℕ) rfl rfl
      (fun y hy => ⟨hl y hy,hmax y hy⟩) (by rw [Multiset.sum_coe]; omega)
    obtain ⟨host,hh⟩ := host_of_pack l a b c h
    have hperm : t.Perm (M :: 1 :: l) := (hp1.trans (hp.cons 1)).trans (List.Perm.swap M 1 l)
    refine (Hornak.partitionable_list_perm _ _ _ hperm).mpr
      (partitionable_of_host (l := 1 :: l) _
        (Fin.cons 0 fun k => (host k).succ : Fin (l.length+1) → Fin 4) ?_ ?_
        (by rw [sum_armLengths,List.sum_cons]; omega))
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact one_pos
      · exact hl y hy
    · intro j
      change (∑ k : Fin (l.length+1), _) ≤ _
      rw [Fin.sum_univ_succ]
      cases j using Fin.cases with
      | zero => simp [armLengths,Fin.succ_ne_zero]
      | succ j =>
        have hj := hh j
        simpa [armLengths,Fin.succ_inj,(Fin.succ_ne_zero j).symm] using hj
  · obtain ⟨M,l,hp,hmax⟩ := exists_largest_part (t := t) (by omega)
    have hsum := hp.sum_eq
    rw [List.sum_cons] at hsum
    have hl : ∀ y ∈ l, 1 < y := by
      intro y hy
      have hyt : y ∈ t := hp.mem_iff.mpr (by simp [hy])
      have h2 := hpos y hyt
      have h3 : y ≠ 1 := fun h => h1 (h ▸ hyt)
      omega
    have h := pack_of_tests le_rfl hab hbc T₄ _ _ M (l : Multiset ℕ) rfl rfl
      (fun y hy => ⟨hl y hy,hmax y hy⟩) (by rw [Multiset.sum_coe]; omega)
    obtain ⟨host,hh⟩ := host_of_pack l a b c h
    refine (Hornak.partitionable_list_perm _ _ _ hp).mpr
      (partitionable_of_host _ (fun k => (host k).succ) (fun y hy => by have := hl y hy; omega) ?_
        (by rw [sum_armLengths]; omega))
    intro j
    cases j using Fin.cases with
    | zero => simp [Fin.succ_ne_zero]
    | succ j => simpa [armLengths,Fin.succ_inj] using hh j

/-! ### The definitions of the conjectures

Arm orders `a j` count the central vertex, as in the paper. -/

/-- The number of vertices of the star-like tree with arm orders `a`. -/
def order {q : ℕ} (a : Fin q → ℕ) : ℕ := 1+(∑ j, (a j-1))

def armResid {q : ℕ} (a : Fin q → ℕ) (i : ℕ) (j : Fin q) : ℕ := (a j-1)%i
def armQuot {q : ℕ} (a : Fin q → ℕ) (i : ℕ) (j : Fin q) : ℕ := (a j-1)/i
/-- The representative of the order modulo `i` that lies between 1 and `i`. -/
def totalResid {q : ℕ} (a : Fin q → ℕ) (i : ℕ) : ℕ := (order a-1)%i+1
def carry {q : ℕ} (a : Fin q → ℕ) (i : ℕ) : ℕ := (∑ j, armResid a i j)/i

/-- `f` parts of size `i` and `g ≥ 1` parts of size `i+1` have total size `order a`. -/
def Counts {q : ℕ} (a : Fin q → ℕ) (i f g : ℕ) : Prop :=
  1 ≤ g ∧ f*i+g*(i+1)=order a

/-- The five tests of Horňák and Woźniak at the index `i`. -/
def tests {q : ℕ} (a : Fin q → ℕ) (i : ℕ) : Prop :=
  (∃! γ : ℕ, γ ≤ 1 ∧ (∑ j, armResid a i j)=totalResid a i-1+γ*i) ∧
  (carry a i=1 → ∃ j, totalResid a i ≤ armResid a i j) ∧
  ((carry a i=0 ∧ ∃ f g, Counts a i f g ∧ g ≤ i) →
    ∃ j, armResid a i j ≤ armQuot a (i+1) j) ∧
  ((carry a i=1 ∧ ∃ f g, Counts a i f g ∧ g ≤ i) →
    totalResid a i-1 ≤ (∑ j, min (armQuot a (i+1) j) (armResid a i j))) ∧
  ((carry a (i+1)=1 ∧ ∃ f g, Counts a i f g ∧ f ≤ i) →
    ∃ j, totalResid a (i+1) ≤ armResid a (i+1) j ∧
      i+1 ≤ armQuot a i j+armResid a (i+1) j)

/-- All five tests hold at every index from 1 to `bound`. -/
def Admissible {q : ℕ} (a : Fin q → ℕ) (bound : ℕ) : Prop :=
  ∀ i : ℕ, 1 ≤ i → i ≤ bound → tests a i

/-- The centre `none`, and `a i - 1` further vertices on arm `i`. -/
abbrev Vertex {q : ℕ} (a : Fin q → ℕ) := Option (Σ i : Fin q, Fin (a i-1))

/-- `v` is the next vertex after `u` on some arm, going away from the centre. -/
def Outward {q : ℕ} {a : Fin q → ℕ} (u v : Vertex a) : Prop :=
  match u,v with
  | none, some y => y.2.val=0
  | some x, some y => x.1=y.1 ∧ y.2.val=x.2.val+1
  | _,_ => False

/-- The star-like tree with arm orders `a`. -/
def tree {q : ℕ} (a : Fin q → ℕ) : SimpleGraph (Vertex a) where
  Adj u v := u ≠ v ∧ (Outward u v ∨ Outward v u)
  symm := ⟨by intro u v h; simpa only [ne_comm,or_comm] using h⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Arbitrary vertex decomposability: for every list `t` of positive integers with sum
`order a`, the vertex set is partitioned into connected sets whose sizes are the entries of `t`,
with multiplicity. -/
def AVD {q : ℕ} (a : Fin q → ℕ) : Prop :=
  ∀ t : List ℕ, t.sum=order a → (∀ x ∈ t, 0 < x) →
    ∃ P : Finset (Finset (Vertex a)),
      (∀ v, ∃! B : Finset (Vertex a), B ∈ P ∧ v ∈ B) ∧
      (∀ B ∈ P, B.Nonempty ∧ ((tree a).induce (B : Set (Vertex a))).Connected) ∧
      P.val.map Finset.card=(t : Multiset ℕ)

/-! ### Comparison with the graph model of the `Hornak` modules -/

/-- Both models have the same edges. -/
theorem tree_eq_graph {q : ℕ} (a : Fin q → ℕ) : tree a = Hornak.graph (fun i => a i-1) := by
  ext u v
  rcases u with - | ⟨i,p⟩ <;> rcases v with - | ⟨j,r⟩
  · simp [tree,Hornak.graph]
  · simp [tree,Outward,Hornak.graph,Hornak.adj]
  · simp [tree,Outward,Hornak.graph,Hornak.adj]
  · constructor
    · rintro ⟨-,h | h⟩
      · exact ⟨h.1,Or.inl h.2.symm⟩
      · exact ⟨h.1.symm,Or.inr h.2.symm⟩
    · rintro ⟨hij,h⟩
      refine ⟨?_,?_⟩
      · intro heq
        cases heq
        omega
      · rcases h with h | h
        · exact Or.inl ⟨hij,h.symm⟩
        · exact Or.inr ⟨hij.symm,h.symm⟩

/-- Partitions given by colourings yield the partitions into finite sets required by `AVD`. -/
theorem avd_of_partitionable {q : ℕ} {a : Fin q → ℕ}
    (h : ∀ t : List ℕ, t.sum=order a → (∀ x ∈ t, 0 < x) →
      Hornak.Partitionable (fun i => a i-1) t.get) : AVD a := by
  classical
  intro t ht hpos
  obtain ⟨color,hcolor⟩ := h t ht hpos
  let f : Fin t.length → Finset (Vertex a) := fun k => Finset.univ.filter fun v => color v = k
  have hf : ∀ k v, v ∈ f k ↔ color v = k := fun k v => by simp [f]
  have hcard : ∀ k, (f k).card = t.get k := by
    intro k
    rw [← (hcolor k).1,Fintype.card_subtype]
  have hne : ∀ k, (f k).Nonempty := by
    intro k
    rw [← Finset.card_pos,hcard]
    exact hpos _ (List.get_mem _ _)
  have hinj : Function.Injective f := by
    intro k l hkl
    obtain ⟨v,hv⟩ := hne k
    exact ((hf k v).mp hv).symm.trans ((hf l v).mp (hkl ▸ hv))
  refine ⟨Finset.univ.map ⟨f,hinj⟩,?_,?_,?_⟩
  · intro v
    refine ⟨f (color v),⟨by simp,by simp [hf]⟩,?_⟩
    rintro B ⟨hB,hv⟩
    obtain ⟨k,-,rfl⟩ := Finset.mem_map.mp hB
    change v ∈ f k at hv
    change f k = _
    rw [(hf k v).mp hv]
  · intro B hB
    obtain ⟨k,-,rfl⟩ := Finset.mem_map.mp hB
    refine ⟨hne k,?_⟩
    have hset : ((f k : Finset (Vertex a)) : Set (Vertex a)) = {v | color v = k} := by
      ext v
      simp [hf]
    change ((tree a).induce ((f k : Finset (Vertex a)) : Set (Vertex a))).Connected
    rw [hset,tree_eq_graph]
    exact (hcolor k).2
  · rw [Finset.map_val,Multiset.map_map]
    have : (Finset.card ∘ (⟨f,hinj⟩ : Fin t.length ↪ Finset (Vertex a))) = t.get := by
      funext k
      exact hcard k
    rw [this]
    simp [Fin.univ_val_map]

/-- The admissibility tests of the paper imply the three tests used here. -/
theorem threeTests_of_admissible {q : ℕ} {a : Fin q → ℕ} {N : ℕ} (h : Admissible a N) :
    ThreeTests (fun j => a j-1) N := by
  have hres : ∀ i, totalResid a i = (∑ j, (a j-1)%i)%i+1 := by
    intro i
    rw [totalResid,order,Nat.add_sub_cancel_left,Finset.sum_nat_mod]
  refine ⟨fun k hk hkN => ?_,fun k hk hkN hc => ?_,fun i hi hiN f g hf hg hfg hc => ?_⟩
  · obtain ⟨γ,⟨hγ,hs⟩,-⟩ := (h k hk hkN).1
    rw [hres,Nat.add_sub_cancel] at hs
    change (∑ j, (a j-1)%k) = _ at hs
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul hk]
    have h1 := Nat.mod_lt (∑ j, (a j-1)%k) hk
    have h2 := Nat.mul_le_mul_right k hγ
    omega
  · obtain ⟨p,hp⟩ := (h k hk hkN).2.1 hc
    rw [hres] at hp
    exact ⟨p,hp⟩
  · obtain ⟨p,hp,hp'⟩ := (h i hi hiN).2.2.2.2 ⟨hc,f,g,⟨hg,hfg⟩,hf⟩
    rw [hres] at hp
    exact ⟨p,hp,hp'⟩

theorem threeTests_with_empty_arm {N : ℕ} (T : ThreeTests ![a,b,c] N) :
    ThreeTests (armLengths 0 a b c) N := by
  have hs : ∀ k, (∑ j, armLengths 0 a b c j%k) = ∑ j, ![a,b,c] j%k := by
    intro k
    rw [Fin.sum_univ_succ]
    simp [armLengths]
  have hs' : (∑ j, armLengths 0 a b c j) = ∑ j, ![a,b,c] j := by
    rw [Fin.sum_univ_succ]
    simp [armLengths]
  refine ⟨fun k hk hkN => ?_,fun k hk hkN hc => ?_,fun i hi hiN f g hf hg hfg hc => ?_⟩
  · rw [hs]
    exact T.one k hk hkN
  · rw [hs] at hc ⊢
    obtain ⟨p,hp⟩ := T.two k hk hkN hc
    exact ⟨p.succ,hp⟩
  · rw [hs] at hc ⊢
    rw [hs'] at hfg
    obtain ⟨p,hp⟩ := T.five i hi hiN f g hf hg hfg hc
    exact ⟨p.succ,hp⟩

theorem tripod_lengths (a b c : ℕ) : (fun i => ![a,b,c] i-1) = ![a-1,b-1,c-1] := by
  funext i
  fin_cases i <;> rfl

theorem four_arm_lengths (a b c : ℕ) :
    (fun i => ![2,a,b,c] i-1) = armLengths 1 (a-1) (b-1) (c-1) := by
  funext i
  fin_cases i <;> rfl

/-- **Tests 1, 2 and 5 suffice for tripods.** -/
theorem avd_tripod_of_threeTests {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (T : ThreeTests ![a-1,b-1,c-1] (a-1+(b-1))) : AVD ![a,b,c] := by
  apply avd_of_partitionable
  intro t ht hpos
  rw [tripod_lengths]
  refine tripod_partitionable (by omega) (by omega) (threeTests_with_empty_arm T) hpos ?_
  rw [ht]
  simp [order,Fin.sum_univ_succ]
  omega

/-- **Tests 1, 2 and 5 suffice for four arms, one of them with a single edge.** -/
theorem avd_four_arms_of_threeTests {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (T₃ : ThreeTests ![a-1,b-1,c-1] (a-1+(b-1)))
    (T₄ : ThreeTests (armLengths 1 (a-1) (b-1) (c-1)) (a-1+(b-1))) : AVD ![2,a,b,c] := by
  apply avd_of_partitionable
  intro t ht hpos
  rw [four_arm_lengths]
  refine four_arms_partitionable (by omega) (by omega) (threeTests_with_empty_arm T₃) T₄ hpos ?_
  rw [ht]
  simp [order,Fin.sum_univ_succ]
  omega

/-- **The first conjecture of Horňák and Woźniak.** Every admissible triple gives an arbitrarily
vertex decomposable tripod. -/
theorem admissible_tripods (a b c : ℕ) (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (H : Admissible ![a,b,c] (a+b-2)) :
    AVD ![a,b,c] := by
  have T := threeTests_of_admissible H
  rw [tripod_lengths,show a+b-2 = a-1+(b-1) by omega] at T
  exact avd_tripod_of_threeTests hab hbc T

/-- **The second conjecture of Horňák and Woźniak.** If `(a,b,c)` and `(2,a,b,c)` are both
admissible, then the four-arm tree is arbitrarily vertex decomposable. -/
theorem admissible_four_arms (a b c : ℕ) (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (H₃ : Admissible ![a,b,c] (a+b-2)) (H₄ : Admissible ![2,a,b,c] (a+b-2)) :
    AVD ![2,a,b,c] := by
  have T₃ := threeTests_of_admissible H₃
  have T₄ := threeTests_of_admissible H₄
  rw [tripod_lengths,show a+b-2 = a-1+(b-1) by omega] at T₃
  rw [four_arm_lengths,show a+b-2 = a-1+(b-1) by omega] at T₄
  exact avd_four_arms_of_threeTests hab hbc T₃ T₄

/-! ### Trees with a prescribed shortest regular arm -/

theorem sum_armLengths_mod (lam a b c k : ℕ) :
    ∑ j, armLengths lam a b c j%k = lam%k+a%k+b%k+c%k := by
  simp [armLengths,Fin.sum_univ_succ]
  omega

/-- A sufficient form of the second inequality in test 5. -/
theorem quotient_bound {x k : ℕ} (hk : 2 ≤ k) (h : k-1 ≤ x/k+x%k) : k ≤ x/(k-1)+x%k := by
  have h1 : x/k+1 ≤ x/(k-1) := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    obtain ⟨m,rfl⟩ : ∃ m, k = m+1 := ⟨k-1,by omega⟩
    have h2 := Nat.div_add_mod x (m+1)
    simp only [Nat.add_sub_cancel] at h ⊢
    nlinarith
  omega

/-- The two-size partition that triggers test 5 forces many parts of the larger size. -/
theorem trigger_bound {H V i f g : ℕ} (hf : f ≤ i) (hg : 1 ≤ g)
    (hfg : f*i+g*(i+1) = 1+(H*(i+1)+V)) (hV : V/(i+1) = 1) : 2*i ≤ H+V := by
  have hV1 : i+1 ≤ V := (Nat.one_le_div_iff (by omega)).mp hV.ge
  have hV2 : V < 2*(i+1) := (Nat.div_lt_iff_lt_mul (by omega)).mp (by omega)
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hV1
  have h1 : (f+g)*(i+1) = (H+1)*(i+1)+(f+1+v) := by nlinarith
  have h2 : f+g = H+2 := by
    apply le_antisymm
    · by_contra h
      have : (H+3)*(i+1) ≤ (f+g)*(i+1) := Nat.mul_le_mul_right _ (by omega)
      nlinarith
    · by_contra h
      have : (f+g)*(i+1) ≤ (H+1)*(i+1) := Nat.mul_le_mul_right _ (by omega)
      omega
  rw [h2] at h1
  have h3 : f+1+v = i+1 := by nlinarith
  omega

/-- The residues and quotients of the arms `A`, `B` and `A+B+1` at a modulus `k ≥ 2`. -/
theorem existence_residues {A B k : ℕ} (hB : 0 < B)
    (hdvd : ∀ m, 1 ≤ m → m ≤ 2*A+1 → m ∣ B) (hk : 2 ≤ k) (hlam : lam ≤ 1) :
    let V := lam+A%k+B%k+(A+B+1)%k
    V < 2*k ∧ (k ≤ V → (V-k < A%k ∨ V-k < B%k ∨ V-k < (A+B+1)%k) ∧
      (2*(k-1) ≤ A/k+B/k+(A+B+1)/k+V →
        (V-k < A%k ∧ k-1 ≤ A/k+A%k) ∨ (V-k < B%k ∧ k-1 ≤ B/k+B%k) ∨
          (V-k < (A+B+1)%k ∧ k-1 ≤ (A+B+1)/k+(A+B+1)%k))) := by
  have hkpos : 0 < k := by omega
  have hA := Nat.div_add_mod A k
  have hBk := Nat.div_add_mod B k
  have hu := Nat.mod_lt A hkpos
  have hb := Nat.mod_lt B hkpos
  -- residue and quotient of the longest arm
  have hC : (A%k+B%k+1 < k ∧ (A+B+1)%k = A%k+B%k+1 ∧ (A+B+1)/k = A/k+B/k) ∨
      (k ≤ A%k+B%k+1 ∧ (A+B+1)%k = A%k+B%k+1-k ∧ (A+B+1)/k = A/k+B/k+1) := by
    by_cases h : A%k+B%k+1 < k
    · left
      have he : A+B+1 = (A%k+B%k+1)+k*(A/k+B/k) := by rw [Nat.mul_add]; omega
      refine ⟨h,?_,?_⟩
      · rw [he,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]
      · rw [he,Nat.add_mul_div_left _ _ hkpos,Nat.div_eq_of_lt h]; omega
    · right
      have he : A+B+1 = (A%k+B%k+1-k)+k*(A/k+B/k+1) := by rw [Nat.mul_add,Nat.mul_add]; omega
      have h' : A%k+B%k+1-k < k := by omega
      refine ⟨by omega,?_,?_⟩
      · rw [he,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h']
      · rw [he,Nat.add_mul_div_left _ _ hkpos,Nat.div_eq_of_lt h']; omega
  by_cases hsmall : k ≤ 2*A+1
  · have hB0 : B%k = 0 := Nat.mod_eq_zero_of_dvd (hdvd k (by omega) hsmall)
    have hq : k-1 ≤ B/k := by
      have hcop : Nat.Coprime k (k-1) := by
        have := (Nat.coprime_self_add_right (m := k-1) (n := 1)).mpr (Nat.coprime_one_right _)
        rw [show k-1+1 = k by omega] at this
        exact this.symm
      have hprod : k*(k-1) ∣ B :=
        hcop.mul_dvd_of_dvd_of_dvd (hdvd k (by omega) hsmall) (hdvd (k-1) (by omega) (by omega))
      rw [Nat.le_div_iff_mul_le hkpos,Nat.mul_comm]
      exact Nat.le_of_dvd hB hprod
    have hAq := Nat.zero_le (A/k)
    omega
  · have hA0 : A%k = A := Nat.mod_eq_of_lt (by omega)
    have hA1 : A/k = 0 := Nat.div_eq_of_lt (by omega)
    omega

/-- Arms of lengths `A`, `B`, `A+B+1` and an optional arm of length one pass the three tests at
every index. -/
theorem existence_tests {A B : ℕ} (hB : 0 < B)
    (hdvd : ∀ m, 1 ≤ m → m ≤ 2*A+1 → m ∣ B) (hlam : lam ≤ 1) (N : ℕ) :
    ThreeTests (armLengths lam A B (A+B+1)) N := by
  refine ⟨fun k hk _ => ?_,fun k hk _ hc => ?_,fun i hi _ f g hf hg hfg hc => ?_⟩
  · rw [sum_armLengths_mod]
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · obtain rfl : k = 1 := by omega
      simp [Nat.mod_one]
    · obtain ⟨h1,-⟩ := existence_residues hB hdvd hk2 hlam
      rw [Nat.mod_eq_of_lt (show lam < k by omega)]
      apply Nat.le_of_lt_succ
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      exact h1
  · rw [sum_armLengths_mod] at hc ⊢
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · obtain rfl : k = 1 := by omega
      simp [Nat.mod_one] at hc
    · obtain ⟨h1,h2⟩ := existence_residues hB hdvd hk2 hlam
      rw [Nat.mod_eq_of_lt (show lam < k by omega)] at hc ⊢
      have hV := (Nat.one_le_div_iff (by omega)).mp hc.ge
      rw [Nat.mod_eq_sub_mod hV,Nat.mod_eq_of_lt (by omega)]
      rcases (h2 hV).1 with h | h | h
      · exact ⟨1,h⟩
      · exact ⟨2,h⟩
      · exact ⟨3,h⟩
  · rw [sum_armLengths_mod] at hc ⊢
    obtain ⟨h1,h2⟩ := existence_residues hB hdvd (show 2 ≤ i+1 by omega) hlam
    rw [Nat.mod_eq_of_lt (show lam < i+1 by omega)] at hc ⊢
    have hV := (Nat.one_le_div_iff (by omega)).mp hc.ge
    have hbound := trigger_bound (H := A/(i+1)+B/(i+1)+(A+B+1)/(i+1)) hf hg (by
      rw [hfg,sum_armLengths]
      have e1 := Nat.div_add_mod' A (i+1)
      have e2 := Nat.div_add_mod' B (i+1)
      have e3 := Nat.div_add_mod' (A+B+1) (i+1)
      rw [Nat.add_mul,Nat.add_mul]
      omega) hc
    rw [Nat.mod_eq_sub_mod hV,Nat.mod_eq_of_lt (by omega)]
    rcases (h2 hV).2 (by simpa using hbound) with h | h | h
    · exact ⟨1,h.1,quotient_bound (by omega) h.2⟩
    · exact ⟨2,h.1,quotient_bound (by omega) h.2⟩
    · exact ⟨3,h.1,quotient_bound (by omega) h.2⟩

/-- **Decomposable trees with a prescribed shortest arm.** Let `A ≥ 1` and let `B` be a positive
multiple of `lcm(1,…,2A+1)`. The tripod and the four-arm tree whose arm lengths in edges are
`(A,B,A+B+1)` and `(1,A,B,A+B+1)` are both arbitrarily vertex decomposable. -/
theorem avd_trees_with_prescribed_arm (A B : ℕ) (hA : 1 ≤ A) (hB : 0 < B)
    (hdvd : (Finset.Icc 1 (2*A+1)).lcm id ∣ B) :
    AVD ![A+1,B+1,A+B+1+1] ∧ AVD ![2,A+1,B+1,A+B+1+1] := by
  have hd : ∀ m, 1 ≤ m → m ≤ 2*A+1 → m ∣ B := fun m h1 h2 =>
    (Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨h1,h2⟩)).trans hdvd
  have hAB : A ≤ B := by
    have := Nat.le_of_dvd hB (hd (2*A+1) (by omega) le_rfl)
    omega
  constructor
  · apply avd_of_partitionable
    intro t ht hpos
    rw [tripod_lengths]
    refine tripod_partitionable (by omega) (by omega)
      (existence_tests hB hd (Nat.zero_le 1) _) hpos ?_
    rw [ht]
    simp [order,Fin.sum_univ_succ]
    omega
  · apply avd_of_partitionable
    intro t ht hpos
    rw [four_arm_lengths]
    refine four_arms_partitionable (by omega) (by omega)
      (existence_tests hB hd (Nat.zero_le 1) _) (existence_tests hB hd le_rfl _) hpos ?_
    rw [ht]
    simp [order,Fin.sum_univ_succ]
    omega

end HornakWozniakAVD
-- ==== END HornakWozniakAVD ====

theorem solution (a b c : ℕ) (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (H : Prove2MeHornakWozniakAVD.Admissible ![a,b,c] (a+b-2)) :
    Prove2MeHornakWozniakAVD.AVD ![a,b,c] := by
  exact HornakWozniakAVD.admissible_tripods a b c ha hab hbc H
