import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Pairing
import Mathlib.Basic.Countable.Basic
import Mathlib.Data.List.GetD
import Mathlib.Order.OrderIsoNat
import Mathlib.Order.WellFoundedSet
import Mathlib.Logic.Equiv.List

/-!
# Partition relations and shift-invariant sequences

`ErdosProp α` is the partition relation `α → (ω)^{<ω}_2`. This file replaces the elementary shifts
of Section 2 of the written proof by sequences `x₀ < x₁ < ⋯` for which countably many properties do
not change when the first term is dropped.

* `exists_indiscernible`: under the partition relation there are sequences for which all strictly
  increasing subsequences have the same countably many properties.
* `exists_descent`: among the sequences that are invariant under the shift there is one on which
  countably many given regressive functions are constant. This uses only a least first term.
* `exists_homogeneous_family`: such a sequence is homogeneous for a given coloring. So without the
  partition relation there are countably many properties that no increasing sequence keeps under the
  shift.
-/

universe u

namespace KrillTreeErdosPosa

open Set

/-- The partition relation `α → (ω)^{<ω}_2`: every coloring of the finite subsets of `α` with two
colors has an infinite set `H` such that the color of a finite subset of `H` depends only on its
size. -/
def ErdosProp (α : Type u) : Prop :=
  ∀ F : Finset α → Bool, ∃ H : Set α, H.Infinite ∧
    ∀ s t : Finset α, (s : Set α) ⊆ H → (t : Set α) ⊆ H → s.card = t.card → F s = F t

variable {α : Type u}

/-- The sequence without its first `n` terms. -/
def sh (x : ℕ → α) (n : ℕ) : ℕ → α := fun k => x (n + k)

@[simp] theorem sh_apply (x : ℕ → α) (n k : ℕ) : sh x n k = x (n + k) := rfl

@[simp] theorem sh_zero (x : ℕ → α) : sh x 0 = x := by funext k; simp

@[simp] theorem sh_sh (x : ℕ → α) (m n : ℕ) : sh (sh x m) n = sh x (m + n) := by
  funext k; simp [Nat.add_assoc]

theorem StrictMono.sh [Preorder α] {x : ℕ → α} (h : StrictMono x) (n : ℕ) : StrictMono (sh x n) :=
  fun _ _ hab => h (Nat.add_lt_add_left hab n)

/-- The value of `P` depends only on finitely many terms. -/
def FinDep {β : Type*} (P : (ℕ → α) → β) : Prop :=
  ∃ N, ∀ x y : ℕ → α, (∀ i < N, x i = y i) → P x = P y

theorem FinDep.sh {β : Type*} {P : (ℕ → α) → β} (h : FinDep P) (n : ℕ) :
    FinDep fun x => P (sh x n) := by
  obtain ⟨N, hN⟩ := h
  exact ⟨n + N, fun x y hxy => hN _ _ fun i hi => hxy _ (by omega)⟩

theorem FinDep.comp {β γ : Type*} {P : (ℕ → α) → β} (h : FinDep P) (g : β → γ) :
    FinDep fun x => g (P x) := by
  obtain ⟨N, hN⟩ := h
  exact ⟨N, fun x y hxy => congrArg g (hN x y hxy)⟩

theorem FinDep.map₂ {β γ δ : Type*} {P : (ℕ → α) → β} {Q : (ℕ → α) → γ} (hP : FinDep P)
    (hQ : FinDep Q) (g : β → γ → δ) : FinDep fun x => g (P x) (Q x) := by
  obtain ⟨N, hN⟩ := hP
  obtain ⟨M, hM⟩ := hQ
  refine ⟨max N M, fun x y hxy => ?_⟩
  change g (P x) (Q x) = g (P y) (Q y)
  rw [hN x y fun i hi => hxy i (lt_max_of_lt_left hi),
    hM x y fun i hi => hxy i (lt_max_of_lt_right hi)]

theorem finDep_eval (n : ℕ) : FinDep fun x : ℕ → α => x n :=
  ⟨n + 1, fun _ _ h => h n (by omega)⟩

theorem finDep_const {β : Type*} (b : β) : FinDep fun _ : ℕ → α => b := ⟨0, fun _ _ _ => rfl⟩

/-- Finitely many coordinates of a sequence of finitely dependent values. -/
theorem FinDep.subst {β γ : Type*} {P : (ℕ → β) → γ} (hP : FinDep P) {G : (ℕ → α) → ℕ → β}
    (hG : ∀ n, FinDep fun x => G x n) : FinDep fun x => P (G x) := by
  obtain ⟨N, hN⟩ := hP
  choose M hM using hG
  refine ⟨(Finset.range N).sup M, fun x y hxy => hN _ _ fun i hi => hM i x y fun j hj => ?_⟩
  exact hxy j (hj.trans_le (Finset.le_sup (f := M) (Finset.mem_range.2 hi)))

/-- The set of the first `k` terms. -/
def blk [DecidableEq α] (x : ℕ → α) (k : ℕ) : Finset α := (Finset.range k).image x

theorem finDep_blk [DecidableEq α] (k : ℕ) : FinDep fun x : ℕ → α => blk x k :=
  ⟨k, fun x y h => Finset.image_congr fun i hi => h i (by simpa using hi)⟩

section Order

variable [LinearOrder α]

theorem sort_image {x : ℕ → α} (hx : StrictMono x) (M : ℕ) :
    (blk x M).sort (· ≤ ·) = (List.range M).map x := by
  have h1 : blk x M = ((List.range M).map x).toFinset := by
    ext a; simp [blk]
  rw [h1]
  refine (List.toFinset_sort (· ≤ ·) ?_).2 ?_
  · exact List.nodup_range.map hx.injective
  · rw [List.pairwise_map]
    exact List.pairwise_lt_range.imp fun h => (hx h).le

theorem exists_strictMono_of_infinite [WellFoundedLT α] {H : Set α} (hH : H.Infinite) :
    ∃ x : ℕ → α, StrictMono x ∧ ∀ n, x n ∈ H := by
  have := hH.to_subtype
  let f := Infinite.natEmbedding H
  obtain ⟨g, hg | hg⟩ := exists_increasing_or_nonincreasing_subseq (· < ·) fun n => (f n).1
  · exact ⟨fun n => (f (g n)).1, fun m n h => hg m n h, fun n => (f (g n)).2⟩
  · exfalso
    have : ∀ m n, m < n → (f (g n)).1 < (f (g m)).1 := fun m n h =>
      lt_of_le_of_ne (not_lt.1 (hg m n h)) fun h' =>
        h.ne' (g.injective (f.injective (Subtype.ext h')))
    exact (RelEmbedding.natGT (r := ((· < ·) : α → α → Prop)) (fun n => (f (g n)).1)
      fun n => this n (n + 1) (Nat.lt_succ_self n)).not_wellFounded
        (wellFounded_lt (α := α))

/-- Indiscernible sequences for countably many finitely dependent properties. -/
theorem exists_indiscernible [WellFoundedLT α] (hα : ErdosProp α) {ι : Type*} [Countable ι]
    (P : ι → (ℕ → α) → Prop) (hP : ∀ i, FinDep (P i)) :
    ∃ x : ℕ → α, StrictMono x ∧ ∀ i, ∀ a : ℕ → ℕ, StrictMono a → (P i (x ∘ a) ↔ P i x) := by
  classical
  obtain ⟨e, he⟩ := Countable.exists_injective_nat ι
  choose N hN using hP
  let M : ι → ℕ := fun i => 2 * Nat.pair (e i) (N i)
  have hM : ∀ i, 2 * N i ≤ M i := fun i => Nat.mul_le_mul_left 2 (Nat.right_le_pair _ _)
  have hMi : Function.Injective M := fun i j h => by
    have h' : Nat.pair (e i) (N i) = Nat.pair (e j) (N j) := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos 1) h
    exact he (Nat.pair_eq_pair.1 h').1
  obtain ⟨a₀⟩ : Nonempty α := by
    obtain ⟨H, hH, -⟩ := hα fun _ => true
    exact ⟨hH.nonempty.some⟩
  let str : List α → ℕ → α := fun l k => l.getD k a₀
  let F : Finset α → Bool := fun s => decide (∃ i, s.card = M i ∧
    (P i (str (s.sort (· ≤ ·))) ↔ P i (sh (str (s.sort (· ≤ ·))) (N i))))
  obtain ⟨H, hH, hF⟩ := hα F
  obtain ⟨x, hx, hxH⟩ := exists_strictMono_of_infinite hH
  have hstr : ∀ d : ℕ → ℕ, StrictMono d → ∀ m, ∀ k < m,
      str ((blk (x ∘ d) m).sort (· ≤ ·)) k = x (d k) := by
    intro d hd m k hk
    simp only [str]
    rw [sort_image (hx.comp hd)]
    simp [List.getD, hk]
  have hcard : ∀ d : ℕ → ℕ, StrictMono d → ∀ m, (blk (x ∘ d) m).card = m := fun d hd m => by
    rw [blk, Finset.card_image_of_injective _ (hx.comp hd).injective, Finset.card_range]
  have hval : ∀ i, ∀ d : ℕ → ℕ, StrictMono d →
      (F (blk (x ∘ d) (M i)) = true ↔ (P i (x ∘ d) ↔ P i (x ∘ sh d (N i)))) := by
    intro i d hd
    have h1 : P i (str ((blk (x ∘ d) (M i)).sort (· ≤ ·))) = P i (x ∘ d) :=
      hN i _ _ fun k hk => hstr d hd _ k (by have := hM i; omega)
    have h2 : P i (sh (str ((blk (x ∘ d) (M i)).sort (· ≤ ·))) (N i)) = P i (x ∘ sh d (N i)) :=
      hN i _ _ fun k hk => hstr d hd _ _ (by have := hM i; omega)
    simp only [F, decide_eq_true_eq, hcard d hd]
    constructor
    · rintro ⟨j, hj, h⟩
      obtain rfl := hMi hj
      rwa [h1, h2] at h
    · intro h
      exact ⟨i, rfl, by rwa [h1, h2]⟩
  have hsub : ∀ d : ℕ → ℕ, ∀ m, ((blk (x ∘ d) m : Finset α) : Set α) ⊆ H := by
    intro d m a ha
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 ha)
    exact hxH _
  have hconst : ∀ i, ∀ d d' : ℕ → ℕ, StrictMono d → StrictMono d' →
      ((P i (x ∘ d) ↔ P i (x ∘ sh d (N i))) ↔ (P i (x ∘ d') ↔ P i (x ∘ sh d' (N i)))) := by
    intro i d d' hd hd'
    rw [← hval i d hd, ← hval i d' hd',
      hF _ _ (hsub d _) (hsub d' _) ((hcard d hd _).trans (hcard d' hd' _).symm)]
  -- gluing two increasing sequences
  have glue : ∀ i, ∀ a : ℕ → ℕ, StrictMono a → ∀ b : ℕ → ℕ, StrictMono b → a (N i) ≤ b 0 →
      ∃ d : ℕ → ℕ, StrictMono d ∧ P i (x ∘ d) = P i (x ∘ a) ∧ x ∘ sh d (N i) = x ∘ b := by
    intro i a ha b hb hab
    refine ⟨fun k => if k < N i then a k else b (k - N i), ?_, ?_, ?_⟩
    · intro k l hkl
      dsimp only
      split_ifs with h1 h2 h2
      · exact ha hkl
      · exact (ha h1).trans_le (hab.trans (hb.monotone (Nat.zero_le _)))
      · omega
      · exact hb (by omega)
    · exact hN i _ _ fun k hk => by simp [hk]
    · funext k
      have h1 : ¬ (N i + k < N i) := by omega
      simp [h1]
  have htrue : ∀ i, ∀ d : ℕ → ℕ, StrictMono d → (P i (x ∘ d) ↔ P i (x ∘ sh d (N i))) := by
    intro i d hd
    by_contra hn
    have hd1 := StrictMono.sh hd (N i)
    obtain ⟨c, hc, hc1, hc2⟩ := glue i d hd (sh (sh d (N i)) (N i)) (StrictMono.sh hd1 _)
      (hd.monotone (by omega))
    have h1 := (hconst i d _ hd hd1).not.1 hn
    have h2 := (hconst i d _ hd hc).not.1 hn
    rw [hc1, hc2] at h2
    tauto
  refine ⟨x, hx, fun i a ha => ?_⟩
  let b : ℕ → ℕ := fun k => a (N i) + N i + k
  have hb : StrictMono b := fun k l h => by simp only [b]; omega
  obtain ⟨c, hc, hc1, hc2⟩ := glue i a ha b hb (by simp only [b]; omega)
  obtain ⟨d, hd, hd1, hd2⟩ := glue i id strictMono_id b hb (by simp only [b, id]; omega)
  have h1 := htrue i c hc
  have h2 := htrue i d hd
  rw [hc1, hc2] at h1
  rw [hd1, hd2] at h2
  exact h1.trans h2.symm

/-- All the given properties are invariant under shifts of `x`. -/
def Inv {ι : Type*} (P : ι → (ℕ → α) → Prop) (x : ℕ → α) : Prop :=
  ∀ i n, P i (sh x n) ↔ P i x

/-- The sequence of the values of `c` on the shifts of `x`. -/
def seqOf (c : (ℕ → α) → α) (x : ℕ → α) : ℕ → α := fun n => c (sh x n)

omit [LinearOrder α] in
theorem sh_seqOf (c : (ℕ → α) → α) (x : ℕ → α) (n : ℕ) : sh (seqOf c x) n = seqOf c (sh x n) := by
  funext k; simp [seqOf]

/-- Iterated application of the functions in a list, the last one first. -/
def act {κ : Type*} (c : κ → (ℕ → α) → α) (l : List κ) (x : ℕ → α) : ℕ → α :=
  l.foldr (fun j y => seqOf (c j) y) x

omit [LinearOrder α] in
theorem act_append {κ : Type*} (c : κ → (ℕ → α) → α) (l : List κ) (j : κ) (x : ℕ → α) :
    act c (l ++ [j]) x = act c l (seqOf (c j) x) := by
  simp [act]

omit [LinearOrder α] in
theorem sh_act {κ : Type*} (c : κ → (ℕ → α) → α) (l : List κ) (x : ℕ → α) (n : ℕ) :
    sh (act c l x) n = act c l (sh x n) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    change sh (seqOf (c j) (act c l x)) n = seqOf (c j) (act c l (sh x n))
    rw [sh_seqOf, ih]

omit [LinearOrder α] in
theorem finDep_act {κ : Type*} (c : κ → (ℕ → α) → α) (hc : ∀ j, FinDep (c j)) (l : List κ) (n : ℕ) :
    FinDep fun x => act c l x n := by
  induction l generalizing n with
  | nil => exact finDep_eval n
  | cons j l ih =>
    change FinDep fun x => c j (sh (act c l x) n)
    exact (hc j).subst (G := fun x => sh (act c l x) n) fun k => ih (n + k)

/-- For countably many properties `P` and functions `c` there are countably many properties `Q`
with the following effect. If some increasing sequence keeps all `Q` when its first term is dropped,
there is an increasing sequence that keeps all `P` under all shifts and on which every `c j` that
is regressive is constant. -/
theorem exists_descent [WellFoundedLT α] {ι κ : Type} [Countable ι] [Countable κ]
    (P : ι → (ℕ → α) → Prop) (hP : ∀ i, FinDep (P i)) (c : κ → (ℕ → α) → α)
    (hc : ∀ j, FinDep (c j)) :
    ∃ Q : (List κ × ℕ × (ι ⊕ κ ⊕ Bool)) → (ℕ → α) → Prop, (∀ q, FinDep (Q q)) ∧
      ∀ x : ℕ → α, StrictMono x → (∀ q, Q q (sh x 1) ↔ Q q x) →
        ∃ y : ℕ → α, StrictMono y ∧ Inv P y ∧
          ∀ j m, c j (sh y m) < y m → ∀ n, c j (sh y n) = c j y := by
  let R : (ι ⊕ κ ⊕ Bool) → (ℕ → α) → Prop
    | Sum.inl i => P i
    | Sum.inr (Sum.inl j) => fun x => c j x < x 0
    | Sum.inr (Sum.inr true) => fun x => x 0 < x 1
    | Sum.inr (Sum.inr false) => fun x => x 0 = x 1
  have hR : ∀ r, FinDep (R r)
    | Sum.inl i => hP i
    | Sum.inr (Sum.inl j) => (hc j).map₂ (finDep_eval 0) (· < ·)
    | Sum.inr (Sum.inr true) => (finDep_eval 0).map₂ (finDep_eval 1) (· < ·)
    | Sum.inr (Sum.inr false) => (finDep_eval 0).map₂ (finDep_eval 1) (· = ·)
  let Q : (List κ × ℕ × (ι ⊕ κ ⊕ Bool)) → (ℕ → α) → Prop :=
    fun q x => R q.2.2 (act c q.1 (sh x q.2.1))
  refine ⟨Q, fun q => ?_, fun x hx hxQ => ?_⟩
  · exact (hR q.2.2).subst (G := fun x => act c q.1 (sh x q.2.1)) fun n =>
      (finDep_act c hc q.1 n).sh q.2.1
  -- invariance of everything in the closure
  let I : (ℕ → α) → Prop := fun y => ∀ l r n, R r (act c l (sh y n)) ↔ R r (act c l y)
  have hxI : I x := by
    intro l r n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← ih]
      have := hxQ (l, n, r)
      simpa [Q, Nat.add_comm] using this
  have hne : {a : α | ∃ y, StrictMono y ∧ I y ∧ y 0 = a}.Nonempty := ⟨x 0, x, hx, hxI, rfl⟩
  obtain ⟨y, hy, hyI, hy0⟩ := (wellFounded_lt (α := α)).min_mem _ hne
  refine ⟨y, hy, fun i n => hyI [] (Sum.inl i) n, fun j m hjm => ?_⟩
  have hreg : c j y < y 0 := by
    have := (hyI [] (Sum.inr (Sum.inl j)) m).1
    exact this (by simpa [R, act] using hjm)
  let z := seqOf (c j) y
  have hz : ∀ n, sh z n = act c [j] (sh y n) := fun n => by
    rw [← sh_act]; rfl
  have hlt : ∀ n, z n < z (n + 1) ↔ z 0 < z 1 := fun n => by
    have := hyI [j] (Sum.inr (Sum.inr true)) n
    rw [← hz] at this
    exact this
  have heq : ∀ n, z n = z (n + 1) ↔ z 0 = z 1 := fun n => by
    have := hyI [j] (Sum.inr (Sum.inr false)) n
    rw [← hz] at this
    exact this
  rcases lt_trichotomy (z 0) (z 1) with h | h | h
  · exfalso
    have hzm : StrictMono z := strictMono_nat_of_lt_succ fun n => (hlt n).2 h
    have hzI : I z := by
      intro l r n
      have h1 := hyI (l ++ [j]) r n
      rw [act_append, act_append, ← sh_seqOf] at h1
      exact h1
    refine (wellFounded_lt (α := α)).not_lt_min _ (show z 0 ∈ {a : α | ∃ y, StrictMono y ∧ I y ∧ y 0 = a}
      from ⟨z, hzm, hzI, rfl⟩) ?_
    rw [← hy0]
    simpa [z, seqOf] using hreg
  · intro n
    have : ∀ n, z n = z 0 := fun n => by
      induction n with
      | zero => rfl
      | succ n ih => rw [← ih]; exact ((heq n).2 h).symm
    simpa [z, seqOf] using this n
  · exfalso
    have : ∀ n, z (n + 1) < z n := fun n =>
      lt_of_le_of_ne (not_lt.1 fun h' => h.not_gt ((hlt n).1 h')) fun h' =>
        h.ne' ((heq n).1 h'.symm)
    exact (RelEmbedding.natGT (r := ((· < ·) : α → α → Prop)) z this).not_wellFounded
      (wellFounded_lt (α := α))

/-- Under the partition relation the conclusion of `exists_descent` holds outright. -/
theorem exists_descent_of_erdosProp [WellFoundedLT α] (hα : ErdosProp α) {ι κ : Type} [Countable ι]
    [Countable κ] (P : ι → (ℕ → α) → Prop) (hP : ∀ i, FinDep (P i)) (c : κ → (ℕ → α) → α)
    (hc : ∀ j, FinDep (c j)) :
    ∃ y : ℕ → α, StrictMono y ∧ Inv P y ∧
      ∀ j m, c j (sh y m) < y m → ∀ n, c j (sh y n) = c j y := by
  obtain ⟨Q, hQ, h⟩ := exists_descent P hP c hc
  obtain ⟨x, hx, hx'⟩ := exists_indiscernible hα Q hQ
  exact h x hx fun q => hx' q (fun k => 1 + k) fun a b hab => Nat.add_lt_add_left hab 1

/-- If the partition relation fails, there are countably many properties that no increasing
sequence keeps when its first term is dropped. -/
theorem exists_homogeneous_family [WellFoundedLT α] (hα : ¬ ErdosProp α) :
    ∃ Q : ℕ → (ℕ → α) → Prop, (∀ q, FinDep (Q q)) ∧
      ∀ x : ℕ → α, StrictMono x → ∃ q, ¬ (Q q (sh x 1) ↔ Q q x) := by
  classical
  unfold ErdosProp at hα
  push Not at hα
  obtain ⟨F, hF⟩ := hα
  let Bad : ℕ → (ℕ → α) → List α → Prop := fun k y L => (∀ a ∈ L, a < y 0) ∧
    F (L.toFinset ∪ blk y k) ≠ F (L.toFinset ∪ blk (sh y 1) k)
  let L : ℕ → (ℕ → α) → List α := fun k y => if h : ∃ L, Bad k y L then h.choose else []
  have hL : ∀ k, FinDep (L k) := by
    intro k
    refine ⟨k + 2, fun x y hxy => ?_⟩
    have h0 : x 0 = y 0 := hxy 0 (by omega)
    have h1 : blk x k = blk y k := Finset.image_congr fun i hi => hxy i (by
      have : i < k := by simpa using hi
      omega)
    have h2 : blk (sh x 1) k = blk (sh y 1) k := Finset.image_congr fun i hi => hxy (1 + i) (by
      have : i < k := by simpa using hi
      omega)
    have : Bad k x = Bad k y := by
      funext L; simp only [Bad, h0, h1, h2]
    simp only [L, this]
  let P : (ℕ × Option ℕ) → (ℕ → α) → Prop
    | (k, none) => fun y => F ((L k y).toFinset ∪ blk y k) = true
    | (k, some r) => fun y => (L k y).length = r
  have hP : ∀ i, FinDep (P i)
    | (k, none) => (hL k).map₂ (finDep_blk k) fun l b => F (l.toFinset ∪ b) = true
    | (k, some r) => (hL k).comp fun l => l.length = r
  let c : (ℕ × ℕ) → (ℕ → α) → α := fun p y => (L p.1 y).getD p.2 (y 0)
  have hc : ∀ j, FinDep (c j) := fun p =>
    (hL p.1).map₂ (finDep_eval 0) fun l a => l.getD p.2 a
  obtain ⟨Q, hQ, hQ'⟩ := exists_descent P hP c hc
  obtain ⟨f, hf⟩ := exists_surjective_nat (List (ℕ × ℕ) × ℕ × ((ℕ × Option ℕ) ⊕ (ℕ × ℕ) ⊕ Bool))
  refine ⟨fun n => Q (f n), fun n => hQ _, fun x hx => ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨y, hy, hyP, hyc⟩ := hQ' x hx fun q => by
    obtain ⟨n, rfl⟩ := hf q
    exact hcon n
  -- blocks may be shifted
  have key : ∀ k m, ∀ S : List α, (∀ a ∈ S, a < y m) →
      F (S.toFinset ∪ blk (sh y m) k) = F (S.toFinset ∪ blk (sh y (m + 1)) k) := by
    intro k m S hS
    by_contra hne
    have hex : ∃ S, Bad k (sh y m) S := ⟨S, by simpa using hS, by simpa using hne⟩
    have hb : Bad k (sh y m) (L k (sh y m)) := by
      simp only [L, hex, ↓reduceDIte]; exact hex.choose_spec
    have hlen : ∀ n, (L k (sh y n)).length = (L k y).length := fun n =>
      (hyP (k, some (L k y).length) n).2 rfl
    have hLL : L k (sh y (m + 1)) = L k (sh y m) := by
      refine List.ext_getElem ((hlen _).trans (hlen _).symm) fun i h1 h2 => ?_
      have e1 : c (k, i) (sh y (m + 1)) = (L k (sh y (m + 1)))[i] := by simp [c, List.getD, h1]
      have e2 : c (k, i) (sh y m) = (L k (sh y m))[i] := by simp [c, List.getD, h2]
      have hlt : c (k, i) (sh y m) < y m := by
        rw [e2]; simpa using hb.1 _ (List.getElem_mem h2)
      have := hyc (k, i) m hlt
      rw [← e1, ← e2, this, this]
    have h1 := (hyP (k, none) (m + 1)).trans (hyP (k, none) m).symm
    simp only [P, hLL] at h1
    apply hb.2
    rw [sh_sh, Bool.eq_iff_iff]
    exact h1.symm
  have key' : ∀ k m d, ∀ S : List α, (∀ a ∈ S, a < y m) →
      F (S.toFinset ∪ blk (sh y m) k) = F (S.toFinset ∪ blk (sh y (m + d)) k) := by
    intro k m d S hS
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [ih]
      exact key k (m + d) S fun a ha => (hS a ha).trans_le (hy.monotone (by omega))
  have main : ∀ t : Finset ℕ, ∀ m, ∀ S : List α, (∀ a ∈ S, a < y m) → (∀ i ∈ t, m ≤ i) →
      F (S.toFinset ∪ t.image y) = F (S.toFinset ∪ blk (sh y m) t.card) := by
    intro t
    induction t using Finset.induction_on_min with
    | empty => intro m S _ _; simp [blk]
    | insert a t hat ih =>
      intro m S hS hm
      have ham : m ≤ a := hm a (Finset.mem_insert_self _ _)
      have h1 := ih (a + 1) (y a :: S) (by
        intro b hb
        rcases List.mem_cons.1 hb with rfl | hb
        · exact hy (Nat.lt_succ_self a)
        · exact (hS b hb).trans (hy (by omega))) (fun i hi => hat i hi)
      have h2 : (y a :: S).toFinset ∪ t.image y = S.toFinset ∪ (insert a t).image y := by
        ext b; simp
      have h3 : (y a :: S).toFinset ∪ blk (sh y (a + 1)) t.card =
          S.toFinset ∪ blk (sh y a) (t.card + 1) := by
        ext b
        simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_insert, blk, Finset.mem_image,
          Finset.mem_range, sh_apply, List.mem_toFinset]
        constructor
        · rintro ((rfl | h) | ⟨i, hi, rfl⟩)
          · exact Or.inr ⟨0, by omega, rfl⟩
          · exact Or.inl h
          · exact Or.inr ⟨i + 1, by omega, congrArg y (by omega)⟩
        · rintro (h | ⟨i, hi, rfl⟩)
          · exact Or.inl (Or.inr h)
          · rcases i with _ | i
            · exact Or.inl (Or.inl rfl)
            · exact Or.inr ⟨i, by omega, congrArg y (by omega)⟩
      rw [← h2, h1, h3, Finset.card_insert_of_notMem fun h => (hat a h).false]
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ham
      exact (key' _ m d S hS).symm
  obtain ⟨s, t, hs, ht, hst, hne⟩ := hF (range y) (infinite_range_of_injective hy.injective)
  have hpre : ∀ s : Finset α, (s : Set α) ⊆ range y → F s = F (blk y s.card) := by
    intro s hs
    obtain ⟨t, -, rfl⟩ := Finset.subset_set_image_iff.1 (by rwa [image_univ] : (s : Set α) ⊆ y '' univ)
    have := main t 0 [] (by simp) (by simp)
    rw [Finset.card_image_of_injective _ hy.injective]
    simpa using this
  exact hne (by rw [hpre s hs, hpre t ht, hst])

end Order

end KrillTreeErdosPosa
