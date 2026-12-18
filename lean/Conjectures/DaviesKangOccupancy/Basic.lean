import Conjectures.DaviesKangOccupancy.Scalar
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Finset.Preimage
import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Davies–Kang occupancy: the hard-core model on a finite graph

Weighted sums over independent sets, insertion, perturbation identities and transport.
-/

open Finset
open scoped Classical

noncomputable section

set_option linter.unusedSectionVars false

namespace DaviesKangOccupancy

universe u

variable {V : Type u} [Fintype V]

/-- `I` is an independent set of `G`. -/
def Indep (G : SimpleGraph V) (I : Finset V) : Prop := ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v

theorem indep_iff_isIndepSet (G : SimpleGraph V) (I : Finset V) :
    Indep G I ↔ G.IsIndepSet (I : Set V) := by
  constructor
  · intro h u hu v hv _; exact h u hu v hv
  · intro h u hu v hv huv
    exact h hu hv (G.ne_of_adj huv) huv

/-- weight `∏_{i ∈ I} x_i`. -/
def wt (x : V → ℝ) (I : Finset V) : ℝ := ∏ i ∈ I, x i

/-- weighted sum of `f` over independent sets satisfying `P`. -/
def S (G : SimpleGraph V) (x : V → ℝ) (P : Finset V → Prop) (f : Finset V → ℝ) : ℝ :=
  ∑ I ∈ univ.filter (fun I => Indep G I ∧ P I), wt x I * f I

/-- closed neighbourhood. -/
def nb (G : SimpleGraph V) (v : V) : Finset V := univ.filter (fun u => u = v ∨ G.Adj v u)

/-- partition function. -/
def Z (G : SimpleGraph V) (x : V → ℝ) : ℝ := S G x (fun _ => True) (fun _ => 1)

/-- unnormalised first moment. -/
def Y (G : SimpleGraph V) (x : V → ℝ) : ℝ := S G x (fun _ => True) (fun I => (I.card : ℝ))

/-- unnormalised second moment. -/
def Y2 (G : SimpleGraph V) (x : V → ℝ) : ℝ := S G x (fun _ => True) (fun I => (I.card : ℝ) ^ 2)

/-- the occupancy `E|I|` of the hard-core measure. -/
def occ (G : SimpleGraph V) (x : V → ℝ) : ℝ := Y G x / Z G x

/-- the variance of `|I|`. -/
def var (G : SimpleGraph V) (x : V → ℝ) : ℝ := Y2 G x / Z G x - (Y G x / Z G x) ^ 2

/-- closed neighbourhood activity sum. -/
def sN (G : SimpleGraph V) (x : V → ℝ) (v : V) : ℝ := ∑ u ∈ nb G v, x u

/-- the conjectured lower bound. -/
def bnd (G : SimpleGraph V) (x : V → ℝ) : ℝ := ∑ v, x v / (1 + sN G x v)

/-- unnormalised vacancy weight. -/
def Zv (G : SimpleGraph V) (x : V → ℝ) (v : V) : ℝ :=
  S G x (fun J => Disjoint J (nb G v)) (fun _ => 1)

/-- vacancy probability `a_v`. -/
def vac (G : SimpleGraph V) (x : V → ℝ) (v : V) : ℝ := Zv G x v / Z G x

/-- the inserted sum `E_v f`. -/
def Ev (G : SimpleGraph V) (x : V → ℝ) (v : V) (f : Finset V → ℝ) : ℝ :=
  S G x (fun J => Disjoint J (nb G v)) (fun J => f (insert v J))

/-- transitivity of adjacency: a disjoint union of cliques. -/
def Cluster (G : SimpleGraph V) : Prop :=
  ∀ u v w, G.Adj u v → G.Adj v w → u ≠ w → G.Adj u w

/-! ### basic lemmas -/

theorem mem_nb {G : SimpleGraph V} {v u : V} : u ∈ nb G v ↔ u = v ∨ G.Adj v u := by
  simp [nb]

theorem self_mem_nb (G : SimpleGraph V) (v : V) : v ∈ nb G v := mem_nb.2 (Or.inl rfl)

theorem mem_nb_comm {G : SimpleGraph V} {v u : V} : u ∈ nb G v ↔ v ∈ nb G u := by
  rw [mem_nb, mem_nb]
  constructor
  · rintro (h | h)
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  · rintro (h | h)
    · exact Or.inl h.symm
    · exact Or.inr h.symm

theorem S_def (G : SimpleGraph V) (x : V → ℝ) (P : Finset V → Prop) (f : Finset V → ℝ) :
    S G x P f = ∑ I, if Indep G I ∧ P I then wt x I * f I else 0 := by
  rw [S, sum_filter]

theorem S_congr {G : SimpleGraph V} {x : V → ℝ} {P Q : Finset V → Prop} {f g : Finset V → ℝ}
    (hPQ : ∀ I, Indep G I → (P I ↔ Q I)) (hfg : ∀ I, Indep G I → P I → f I = g I) :
    S G x P f = S G x Q g := by
  rw [S_def, S_def]
  apply sum_congr rfl
  intro I _
  by_cases h : Indep G I
  · by_cases hp : P I
    · simp [h, hp, (hPQ I h).1 hp, hfg I h hp]
    · simp [h, hp, show ¬ Q I from fun hq => hp ((hPQ I h).2 hq)]
  · simp [h]

theorem S_false {G : SimpleGraph V} {x : V → ℝ} {P : Finset V → Prop} {f : Finset V → ℝ}
    (h : ∀ I, Indep G I → ¬ P I) : S G x P f = 0 := by
  rw [S_def]
  apply sum_eq_zero
  intro I _
  by_cases hI : Indep G I
  · simp [hI, h I hI]
  · simp [hI]

theorem S_split (G : SimpleGraph V) (x : V → ℝ) (P : Finset V → Prop) (f : Finset V → ℝ)
    (Q : Finset V → Prop) :
    S G x P f = S G x (fun I => P I ∧ ¬ Q I) f + S G x (fun I => P I ∧ Q I) f := by
  rw [S_def, S_def, S_def, ← sum_add_distrib]
  apply sum_congr rfl
  intro I _
  by_cases h1 : Indep G I <;> by_cases h2 : P I <;> by_cases h3 : Q I <;> simp [h1, h2, h3]

theorem S_add (G : SimpleGraph V) (x : V → ℝ) (P : Finset V → Prop) (f g : Finset V → ℝ) :
    S G x P (fun I => f I + g I) = S G x P f + S G x P g := by
  rw [S_def, S_def, S_def, ← sum_add_distrib]
  apply sum_congr rfl
  intro I _
  split_ifs <;> ring

theorem S_sub (G : SimpleGraph V) (x : V → ℝ) (P : Finset V → Prop) (f g : Finset V → ℝ) :
    S G x P (fun I => f I - g I) = S G x P f - S G x P g := by
  rw [S_def, S_def, S_def, ← sum_sub_distrib]
  apply sum_congr rfl
  intro I _
  split_ifs <;> ring

theorem S_mul_const (G : SimpleGraph V) (x : V → ℝ) (P : Finset V → Prop) (f : Finset V → ℝ)
    (c : ℝ) : S G x P (fun I => f I * c) = S G x P f * c := by
  rw [S_def, S_def, sum_mul]
  apply sum_congr rfl
  intro I _
  split_ifs <;> ring

theorem S_const_mul (G : SimpleGraph V) (x : V → ℝ) (P : Finset V → Prop) (f : Finset V → ℝ)
    (c : ℝ) : S G x P (fun I => c * f I) = c * S G x P f := by
  rw [S_def, S_def, mul_sum]
  apply sum_congr rfl
  intro I _
  split_ifs <;> ring

theorem S_sum {ι : Type*} (s : Finset ι) (G : SimpleGraph V) (x : V → ℝ) (P : Finset V → Prop)
    (f : ι → Finset V → ℝ) :
    S G x P (fun I => ∑ i ∈ s, f i I) = ∑ i ∈ s, S G x P (f i) := by
  rw [S_def]
  simp_rw [S_def]
  rw [sum_comm]
  apply sum_congr rfl
  intro I _
  split_ifs
  · rw [mul_sum]
  · simp

theorem S_ite (G : SimpleGraph V) (x : V → ℝ) (P Q : Finset V → Prop) (f : Finset V → ℝ) :
    S G x P (fun I => if Q I then f I else 0) = S G x (fun I => P I ∧ Q I) f := by
  rw [S_def, S_def]
  apply sum_congr rfl
  intro I _
  by_cases h1 : Indep G I <;> by_cases h2 : P I <;> by_cases h3 : Q I <;> simp [h1, h2, h3]

theorem wt_nonneg {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) (I : Finset V) : 0 ≤ wt x I :=
  prod_nonneg fun i _ => hx i

theorem wt_pos {x : V → ℝ} (hx : ∀ v, 0 < x v) (I : Finset V) : 0 < wt x I :=
  prod_pos fun i _ => hx i

theorem S_nonneg {G : SimpleGraph V} {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) {P : Finset V → Prop}
    {f : Finset V → ℝ} (hf : ∀ I, Indep G I → P I → 0 ≤ f I) : 0 ≤ S G x P f := by
  rw [S]
  apply sum_nonneg
  intro I hI
  simp only [mem_filter, mem_univ, true_and] at hI
  exact mul_nonneg (wt_nonneg hx I) (hf I hI.1 hI.2)

theorem S_mono {G : SimpleGraph V} {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) {P : Finset V → Prop}
    {f g : Finset V → ℝ} (hfg : ∀ I, Indep G I → P I → f I ≤ g I) :
    S G x P f ≤ S G x P g := by
  rw [S, S]
  apply sum_le_sum
  intro I hI
  simp only [mem_filter, mem_univ, true_and] at hI
  exact mul_le_mul_of_nonneg_left (hfg I hI.1 hI.2) (wt_nonneg hx I)

theorem S_le_of_imp {G : SimpleGraph V} {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) {P Q : Finset V → Prop}
    {f : Finset V → ℝ} (hPQ : ∀ I, Indep G I → P I → Q I)
    (hf : ∀ I, Indep G I → Q I → 0 ≤ f I) : S G x P f ≤ S G x Q f := by
  rw [S_def, S_def]
  apply sum_le_sum
  intro I _
  by_cases h1 : Indep G I
  · by_cases h2 : P I
    · simp [h1, h2, hPQ I h1 h2]
    · by_cases h3 : Q I
      · simp only [h1, h2, h3, and_false, and_self]
        simp only [ite_false, ite_true]
        exact mul_nonneg (wt_nonneg hx I) (hf I h1 h3)
      · simp [h1, h2, h3]
  · simp [h1]

theorem indep_empty (G : SimpleGraph V) : Indep G ∅ := by simp [Indep]

theorem S_one_ge {G : SimpleGraph V} {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) {P : Finset V → Prop}
    (hP : P ∅) : 1 ≤ S G x P (fun _ => 1) := by
  rw [S]
  have hmem : (∅ : Finset V) ∈ univ.filter (fun I => Indep G I ∧ P I) := by
    simp [indep_empty, hP]
  rw [← sum_erase_add _ _ hmem]
  have : 0 ≤ ∑ I ∈ (univ.filter (fun I => Indep G I ∧ P I)).erase ∅, wt x I * 1 :=
    sum_nonneg fun I _ => by rw [mul_one]; exact wt_nonneg hx I
  simp only [wt, prod_empty, mul_one] at this ⊢
  linarith

theorem Z_pos {G : SimpleGraph V} {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) : 0 < Z G x :=
  lt_of_lt_of_le one_pos (S_one_ge hx trivial)

theorem one_le_Z {G : SimpleGraph V} {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) : 1 ≤ Z G x :=
  S_one_ge hx trivial

theorem one_le_Zv {G : SimpleGraph V} {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) (v : V) :
    1 ≤ Zv G x v := S_one_ge hx (disjoint_empty_left _)

/-- **Insertion**: sets containing `v` correspond to sets avoiding `N[v]`. -/
theorem S_insert (G : SimpleGraph V) (x : V → ℝ) (P : Finset V → Prop) (f : Finset V → ℝ)
    (v : V) :
    S G x (fun I => P I ∧ v ∈ I) f =
      x v * S G x (fun J => Disjoint J (nb G v) ∧ P (insert v J)) (fun J => f (insert v J)) := by
  rw [S, S, mul_sum]
  symm
  apply sum_nbij' (fun J => insert v J) (fun I => I.erase v)
  · intro J hJ
    simp only [mem_filter, mem_univ, true_and] at hJ ⊢
    obtain ⟨hind, hdis, hP⟩ := hJ
    refine ⟨?_, hP, mem_insert_self _ _⟩
    intro a ha b hb hab
    rw [mem_insert] at ha hb
    have hnot : ∀ w ∈ J, ¬ G.Adj v w := fun w hw hvw =>
      disjoint_left.1 hdis hw (mem_nb.2 (Or.inr hvw))
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact G.irrefl hab
    · exact hnot b hb hab
    · exact hnot a ha hab.symm
    · exact hind a ha b hb hab
  · intro I hI
    simp only [mem_filter, mem_univ, true_and] at hI ⊢
    obtain ⟨hind, hP, hv⟩ := hI
    refine ⟨fun a ha b hb => hind a (mem_of_mem_erase ha) b (mem_of_mem_erase hb), ?_, ?_⟩
    · rw [disjoint_left]
      intro a ha hab
      rcases mem_nb.1 hab with rfl | hadj
      · exact (notMem_erase a I) ha
      · exact hind v hv a (mem_of_mem_erase ha) hadj
    · rwa [insert_erase hv]
  · intro J hJ
    simp only [mem_filter, mem_univ, true_and] at hJ
    have : v ∉ J := fun h => disjoint_left.1 hJ.2.1 h (self_mem_nb G v)
    exact erase_insert this
  · intro I hI
    simp only [mem_filter, mem_univ, true_and] at hI
    exact insert_erase hI.2.2
  · intro J hJ
    simp only [mem_filter, mem_univ, true_and] at hJ
    have : v ∉ J := fun h => disjoint_left.1 hJ.2.1 h (self_mem_nb G v)
    rw [wt, wt, prod_insert this]
    ring

/-- weights agreeing on all possible members give the same sum. -/
theorem S_local {G : SimpleGraph V} {x x' : V → ℝ} {P : Finset V → Prop} {f : Finset V → ℝ}
    (h : ∀ I, Indep G I → P I → ∀ u ∈ I, x u = x' u) : S G x P f = S G x' P f := by
  rw [S, S]
  apply sum_congr rfl
  intro I hI
  simp only [mem_filter, mem_univ, true_and] at hI
  rw [wt, wt, prod_congr rfl (h I hI.1 hI.2)]


theorem card_eq_sum_ite (I : Finset V) : (I.card : ℝ) = ∑ v, if v ∈ I then (1 : ℝ) else 0 := by
  rw [sum_boole]
  congr
  ext v; simp

/-- `S G x P (v ∈ ·)` via insertion with trivial filter. -/
theorem S_mem (G : SimpleGraph V) (x : V → ℝ) (v : V) :
    S G x (fun I => v ∈ I) (fun _ => 1) = x v * Zv G x v := by
  have := S_insert G x (fun _ => True) (fun _ => 1) v
  simp only [true_and, and_true] at this
  rw [this, Zv]

theorem Y_eq_sum (G : SimpleGraph V) (x : V → ℝ) : Y G x = ∑ v, x v * Zv G x v := by
  rw [Y]
  have : S G x (fun _ => True) (fun I => (I.card : ℝ)) =
      S G x (fun _ => True) (fun I => ∑ v, if v ∈ I then (1 : ℝ) else 0) := by
    apply S_congr (fun _ _ => Iff.rfl); intro I _ _; exact card_eq_sum_ite I
  rw [this, S_sum]
  apply sum_congr rfl
  intro v _
  rw [← S_mem, S_def, S_def]
  apply sum_congr rfl
  intro I _
  by_cases h : Indep G I <;> by_cases h' : v ∈ I <;> simp [h, h']

theorem occ_eq_sum (G : SimpleGraph V) (x : V → ℝ) : occ G x = ∑ v, x v * vac G x v := by
  rw [occ, Y_eq_sum, div_eq_mul_inv, sum_mul]
  apply sum_congr rfl
  intro v _
  rw [vac]; ring

/-- a finset all of whose distinct members are adjacent. -/
def IsCliqueF (G : SimpleGraph V) (Q : Finset V) : Prop := ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → G.Adj u v

theorem clique_subset_nb {G : SimpleGraph V} {Q : Finset V} (hQ : IsCliqueF G Q) {v : V}
    (hv : v ∈ Q) : Q ⊆ nb G v := by
  intro w hw
  rw [mem_nb]
  by_cases h : w = v
  · exact Or.inl h
  · exact Or.inr (hQ v hv w hw (Ne.symm h))

/-- decomposition of a sum by the (at most one) member in a clique. -/
theorem S_clique_decomp (G : SimpleGraph V) (y : V → ℝ) (f : Finset V → ℝ) (Q : Finset V)
    (hQ : IsCliqueF G Q) (P : Finset V → Prop) :
    S G y P f = S G y (fun I => P I ∧ Disjoint I Q) f +
      ∑ v ∈ Q, y v * S G y (fun J => Disjoint J (nb G v) ∧ P (insert v J))
        (fun J => f (insert v J)) := by
  induction Q using Finset.induction_on generalizing P with
  | empty =>
    simp only [sum_empty, add_zero]
    exact S_congr (fun I _ => by simp) (fun _ _ _ => rfl)
  | insert a Q haQ ih =>
    have hQ' : IsCliqueF G Q := fun u hu v hv huv =>
      hQ u (mem_insert_of_mem hu) v (mem_insert_of_mem hv) huv
    rw [S_split G y P f (fun I => a ∈ I), ih hQ' (fun I => P I ∧ a ∉ I), sum_insert haQ]
    have e1 : S G y (fun I => (P I ∧ a ∉ I) ∧ Disjoint I Q) f =
        S G y (fun I => P I ∧ Disjoint I (insert a Q)) f := by
      apply S_congr (fun I _ => ?_) (fun _ _ _ => rfl)
      rw [disjoint_insert_right]; tauto
    have e2 : ∀ v ∈ Q, S G y (fun J => Disjoint J (nb G v) ∧ (P (insert v J) ∧ a ∉ insert v J))
        (fun J => f (insert v J)) = S G y (fun J => Disjoint J (nb G v) ∧ P (insert v J))
        (fun J => f (insert v J)) := by
      intro v hv
      apply S_congr (fun J _ => ?_) (fun _ _ _ => rfl)
      constructor
      · rintro ⟨h1, h2, _⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        refine ⟨h1, h2, ?_⟩
        rw [mem_insert]
        rintro (rfl | ha)
        · exact haQ hv
        · have : a ∈ nb G v := clique_subset_nb hQ (mem_insert_of_mem hv) (mem_insert_self a Q)
          exact disjoint_left.1 h1 ha this
    rw [e1, sum_congr rfl (fun v hv => by rw [e2 v hv]), S_insert]
    ring

/-- **Clique perturbation**: changing activities on a clique `Q`. -/
theorem S_clique_perturb (G : SimpleGraph V) (x x' : V → ℝ) (f : Finset V → ℝ) (Q : Finset V)
    (hQ : IsCliqueF G Q) (hx : ∀ u, u ∉ Q → x' u = x u) (P : Finset V → Prop) :
    S G x' P f = S G x P f + ∑ v ∈ Q, (x' v - x v) *
      S G x (fun J => Disjoint J (nb G v) ∧ P (insert v J)) (fun J => f (insert v J)) := by
  rw [S_clique_decomp G x' f Q hQ P, S_clique_decomp G x f Q hQ P]
  have e1 : S G x' (fun I => P I ∧ Disjoint I Q) f = S G x (fun I => P I ∧ Disjoint I Q) f := by
    apply S_local
    intro I _ hI u hu
    exact hx u (disjoint_left.1 hI.2 hu)
  have e2 : ∀ v ∈ Q, S G x' (fun J => Disjoint J (nb G v) ∧ P (insert v J))
      (fun J => f (insert v J)) = S G x (fun J => Disjoint J (nb G v) ∧ P (insert v J))
      (fun J => f (insert v J)) := by
    intro v hv
    apply S_local
    intro I _ hI u hu
    exact hx u (fun huQ => disjoint_left.1 hI.1 hu (clique_subset_nb hQ hv huQ))
  rw [e1, sum_congr rfl (fun v hv => by rw [e2 v hv])]
  rw [add_assoc]
  congr 1
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro v _
  ring

/-- the doubly inserted sum `E_{ik} f`. -/
def Eik (G : SimpleGraph V) (x : V → ℝ) (i k : V) (f : Finset V → ℝ) : ℝ :=
  S G x (fun J => Disjoint J (nb G i) ∧ Disjoint J (nb G k)) (fun J => f (insert i (insert k J)))

/-- **Path perturbation**: activities changed on a path `i - j - k` with `ik` a nonedge. -/
theorem S_path_perturb (G : SimpleGraph V) (x x' : V → ℝ) (f : Finset V → ℝ) {i j k : V}
    (hij : G.Adj i j) (hjk : G.Adj j k) (hik : ¬ G.Adj i k) (hik' : i ≠ k)
    (hx : ∀ u, u ≠ i → u ≠ j → u ≠ k → x' u = x u) :
    S G x' (fun _ => True) f = S G x (fun _ => True) f + (x' i - x i) * Ev G x i f +
      (x' j - x j) * Ev G x j f + (x' k - x k) * Ev G x k f +
      (x' i - x i) * (x' k - x k) * Eik G x i k f := by
  set x1 : V → ℝ := Function.update x' k (x k) with hx1
  have hji : j ≠ i := (G.ne_of_adj hij).symm
  have hjk' : j ≠ k := G.ne_of_adj hjk
  have hQk : IsCliqueF G {k} := by intro u hu v hv huv; simp at hu hv; subst hu; subst hv; exact absurd rfl huv
  have hQij : IsCliqueF G {i, j} := by
    intro u hu v hv huv
    simp only [mem_insert, mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact absurd rfl huv
    · exact hij
    · exact hij.symm
    · exact absurd rfl huv
  -- step 1: x' vs x1 differ only at k
  have s1 := S_clique_perturb G x1 x' f {k} hQk (fun u hu => by
    simp only [mem_singleton] at hu; rw [hx1, Function.update_of_ne hu]) (fun _ => True)
  -- step 2: x1 vs x differ only on {i,j}
  have hx1x : ∀ u, u ∉ ({i, j} : Finset V) → x1 u = x u := by
    intro u hu
    simp only [mem_insert, mem_singleton, not_or] at hu
    by_cases huk : u = k
    · subst huk; rw [hx1, Function.update_self]
    · rw [hx1, Function.update_of_ne huk]; exact hx u hu.1 hu.2 huk
  have s2 := S_clique_perturb G x x1 f {i, j} hQij hx1x (fun _ => True)
  have s3 := S_clique_perturb G x x1 (fun J => f (insert k J)) {i, j} hQij hx1x
    (fun J => Disjoint J (nb G k) ∧ True)
  rw [sum_singleton] at s1
  rw [sum_pair hji.symm] at s2 s3
  have hx1k : x1 k = x k := by rw [hx1, Function.update_self]
  have hx1i : x1 i = x' i := by rw [hx1, Function.update_of_ne hik']
  have hx1j : x1 j = x' j := by rw [hx1, Function.update_of_ne hjk']
  rw [hx1k] at s1
  rw [hx1i, hx1j] at s2 s3
  -- the j-term in s3 vanishes
  have z3 : S G x (fun J => Disjoint J (nb G j) ∧ (Disjoint (insert j J) (nb G k) ∧ True))
      (fun J => f (insert k (insert j J))) = 0 := by
    apply S_false
    intro J _ ⟨_, h, _⟩
    exact disjoint_left.1 h (mem_insert_self j J) (mem_nb.2 (Or.inr hjk.symm))
  rw [z3, mul_zero, add_zero] at s3
  -- the i-term in s3 is Eik
  have e3 : S G x (fun J => Disjoint J (nb G i) ∧ (Disjoint (insert i J) (nb G k) ∧ True))
      (fun J => f (insert k (insert i J))) = Eik G x i k f := by
    rw [Eik]
    apply S_congr
    · intro J _
      rw [disjoint_insert_left]
      have : i ∉ nb G k := by
        rw [mem_nb]; rintro (h | h)
        · exact hik' h
        · exact hik h.symm
      tauto
    · intro J _ _; rw [insert_comm]
  rw [e3] at s3
  have hEv : ∀ v, S G x (fun J => Disjoint J (nb G v) ∧ True) (fun J => f (insert v J)) =
      Ev G x v f := fun v => S_congr (fun _ _ => by simp) (fun _ _ _ => rfl)
  rw [hEv, hEv] at s2
  rw [hEv] at s3
  rw [s1, s2, s3]
  ring


/-! ### cluster graphs attain equality -/

theorem cluster_nb_eq {G : SimpleGraph V} (hG : Cluster G) {i v : V} (hv : v ∈ nb G i) :
    nb G v = nb G i := by
  rcases mem_nb.1 hv with rfl | hiv
  · rfl
  ext w
  rw [mem_nb, mem_nb]
  constructor
  · rintro (rfl | hvw)
    · exact Or.inr hiv
    · by_cases hwi : w = i
      · exact Or.inl hwi
      · exact Or.inr (hG i v w hiv hvw (Ne.symm hwi))
  · rintro (rfl | hiw)
    · exact Or.inr hiv.symm
    · by_cases hwv : w = v
      · exact Or.inl hwv
      · exact Or.inr (hG v i w hiv.symm hiw (fun h' => hwv h'.symm))

theorem cluster_nb_clique {G : SimpleGraph V} (hG : Cluster G) (i : V) : IsCliqueF G (nb G i) := by
  intro u hu w hw huw
  rcases mem_nb.1 hu with rfl | hiu <;> rcases mem_nb.1 hw with rfl | hiw
  · exact absurd rfl huw
  · exact hiw
  · exact hiu.symm
  · exact hG u i w hiu.symm hiw huw

theorem cluster_Z {G : SimpleGraph V} (hG : Cluster G) (x : V → ℝ) (i : V) :
    Z G x = Zv G x i * (1 + sN G x i) := by
  rw [Z, S_clique_decomp G x _ (nb G i) (cluster_nb_clique hG i) (fun _ => True)]
  have e1 : S G x (fun I => True ∧ Disjoint I (nb G i)) (fun _ => 1) = Zv G x i :=
    S_congr (fun _ _ => by simp) (fun _ _ _ => rfl)
  have e2 : ∀ v ∈ nb G i, S G x (fun J => Disjoint J (nb G v) ∧ True) (fun _ => 1) = Zv G x i := by
    intro v hv
    rw [Zv, cluster_nb_eq hG hv]
    exact S_congr (fun _ _ => by simp) (fun _ _ _ => rfl)
  rw [e1, sum_congr rfl (fun v hv => by rw [e2 v hv]), sN, ← sum_mul]
  ring

theorem sN_nonneg {G : SimpleGraph V} {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) (v : V) : 0 ≤ sN G x v :=
  sum_nonneg fun u _ => hx u

theorem cluster_occ_eq {G : SimpleGraph V} (hG : Cluster G) {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) :
    occ G x = bnd G x := by
  rw [occ_eq_sum, bnd]
  apply sum_congr rfl
  intro v _
  rw [vac, cluster_Z hG x v]
  have h1 : 0 < Zv G x v := lt_of_lt_of_le one_pos (one_le_Zv hx v)
  have h2 : 0 < 1 + sN G x v := by have := sN_nonneg (G := G) hx v; linarith
  field_simp

/-! ### transport along embeddings -/

section transport

variable {W : Type u} [Fintype W]

theorem S_card_transport' (G : SimpleGraph V) (f : W ↪ V) (x : V → ℝ)
    (hx : ∀ v, v ∉ Set.range f → x v = 0) (P : Finset V → Prop) (φ : ℕ → ℝ) :
    S G x P (fun I => φ I.card) =
      S (G.comap f) (x ∘ f) (fun J => P (J.map f)) (fun J => φ J.card) := by
  rw [S_def, S_def]
  have hind : ∀ J : Finset W, Indep (G.comap f) J ↔ Indep G (J.map f) := by
    intro J
    constructor
    · intro hJ a ha b hb hab
      rw [mem_map] at ha hb
      obtain ⟨a', ha', rfl⟩ := ha
      obtain ⟨b', hb', rfl⟩ := hb
      exact hJ a' ha' b' hb' (by simpa using hab)
    · intro hJ a ha b hb hab
      exact hJ (f a) (mem_map_of_mem f ha) (f b) (mem_map_of_mem f hb) (by simpa using hab)
  have e1 : ∀ J : Finset W,
      (if Indep (G.comap f) J ∧ P (J.map f) then wt (x ∘ f) J * φ J.card else 0)
      = (fun I => if Indep G I ∧ P I then wt x I * φ I.card else 0) (J.map f) := by
    intro J
    by_cases h : Indep (G.comap f) J
    · have h' := (hind J).1 h
      by_cases hp : P (J.map f)
      · simp [h, h', hp, wt, prod_map, card_map]
      · simp [h, h', hp]
    · have h' : ¬ Indep G (J.map f) := fun h'' => h ((hind J).2 h'')
      simp [h, h']
  rw [sum_congr rfl (fun J _ => e1 J)]
  rw [← sum_image (s := univ) (g := fun J : Finset W => J.map f)
    (f := fun I => if Indep G I ∧ P I then wt x I * φ I.card else 0)
    (fun J _ J' _ h => Finset.map_injective f h)]
  symm
  apply sum_subset (subset_univ _)
  intro I _ hnot
  by_cases hall : ∀ v ∈ I, v ∈ Set.range f
  · exfalso
    apply hnot
    have hsub : I ⊆ univ.map f := by
      intro v hv
      obtain ⟨w, rfl⟩ := hall v hv
      exact mem_map_of_mem f (mem_univ w)
    obtain ⟨J, _, rfl⟩ := subset_map_iff.1 hsub
    exact mem_image_of_mem _ (mem_univ J)
  · push Not at hall
    obtain ⟨v, hv, hvr⟩ := hall
    rw [wt, prod_eq_zero hv (hx v hvr)]
    simp

theorem S_card_transport (G : SimpleGraph V) (f : W ↪ V) (x : V → ℝ)
    (hx : ∀ v, v ∉ Set.range f → x v = 0) (φ : ℕ → ℝ) :
    S G x (fun _ => True) (fun I => φ I.card) =
      S (G.comap f) (x ∘ f) (fun _ => True) (fun J => φ J.card) :=
  S_card_transport' G f x hx (fun _ => True) φ

theorem sN_transport (G : SimpleGraph V) (f : W ↪ V) (x : V → ℝ)
    (hx : ∀ v, v ∉ Set.range f → x v = 0) (w : W) :
    sN G x (f w) = sN (G.comap f) (x ∘ f) w := by
  rw [sN, sN]
  have : ∑ u ∈ nb (G.comap f) w, (x ∘ f) u = ∑ u ∈ (nb (G.comap f) w).map f, x u := by
    rw [sum_map]; rfl
  rw [this]
  symm
  apply sum_subset
  · intro u hu
    rw [mem_map] at hu
    obtain ⟨u', hu', rfl⟩ := hu
    rw [mem_nb] at hu' ⊢
    rcases hu' with rfl | h
    · exact Or.inl rfl
    · exact Or.inr (by simpa using h)
  · intro u hu hnot
    apply hx
    rintro ⟨u', rfl⟩
    apply hnot
    rw [mem_map]
    refine ⟨u', ?_, rfl⟩
    rw [mem_nb] at hu ⊢
    rcases hu with h | h
    · exact Or.inl (f.injective h)
    · exact Or.inr (by simpa using h)

theorem bnd_transport (G : SimpleGraph V) (f : W ↪ V) (x : V → ℝ)
    (hx : ∀ v, v ∉ Set.range f → x v = 0) :
    bnd G x = bnd (G.comap f) (x ∘ f) := by
  rw [bnd, bnd]
  have : ∑ v, x v / (1 + sN G x v) = ∑ v ∈ univ.map f, x v / (1 + sN G x v) := by
    symm
    apply sum_subset (subset_univ _)
    intro v _ hv
    rw [hx v (fun ⟨w, hw⟩ => hv (hw ▸ mem_map_of_mem f (mem_univ w))), zero_div]
  rw [this, sum_map]
  apply sum_congr rfl
  intro w _
  rw [sN_transport G f x hx w]
  rfl

theorem occ_transport (G : SimpleGraph V) (f : W ↪ V) (x : V → ℝ)
    (hx : ∀ v, v ∉ Set.range f → x v = 0) :
    occ G x = occ (G.comap f) (x ∘ f) := by
  rw [occ, occ, Y, Y, Z, Z]
  rw [S_card_transport G f x hx (fun n => (n : ℝ)),
    S_card_transport G f x hx (fun _ => (1 : ℝ))]

end transport

/-! ### crude bounds -/

theorem Z_le_prod {G : SimpleGraph V} {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) :
    Z G x ≤ ∏ v, (1 + x v) := by
  rw [prod_one_add, powerset_univ, Z, S_def]
  apply sum_le_sum
  intro I _
  split_ifs
  · simp [wt]
  · exact wt_nonneg hx I

theorem prod_le_exp {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) :
    ∏ v, (1 + x v) ≤ Real.exp (∑ v, x v) := by
  rw [Real.exp_sum]
  apply Finset.prod_le_prod₀ (fun v _ => by linarith [hx v])
  intro v _
  have := Real.add_one_le_exp (x v)
  linarith

theorem bnd_le_sum {G : SimpleGraph V} {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) :
    bnd G x ≤ ∑ v, x v := by
  apply sum_le_sum
  intro v _
  have := sN_nonneg (G := G) hx v
  rw [div_le_iff₀ (by linarith)]
  nlinarith [hx v]

theorem sN_le_sum {G : SimpleGraph V} {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) (v : V) :
    sN G x v ≤ ∑ u, x u :=
  sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun u _ _ => hx u)

theorem bnd_ge {G : SimpleGraph V} {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) :
    (∑ v, x v) / (1 + ∑ v, x v) ≤ bnd G x := by
  have hT : 0 ≤ ∑ v, x v := sum_nonneg fun v _ => hx v
  rw [div_eq_mul_inv, sum_mul, bnd]
  apply sum_le_sum
  intro v _
  have := sN_le_sum (G := G) hx v
  have h0 := sN_nonneg (G := G) hx v
  rw [← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (hx v) (by linarith) (by linarith)

theorem occ_ge_exp {G : SimpleGraph V} {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) :
    Real.exp (-(∑ v, x v)) * bnd G x ≤ occ G x := by
  have hZ := Z_pos (G := G) hx
  have hZe : Z G x ≤ Real.exp (∑ v, x v) := (Z_le_prod hx).trans (prod_le_exp hx)
  have hT : 0 ≤ ∑ v, x v := sum_nonneg fun v _ => hx v
  have h1 : (∑ v, x v) / Z G x ≤ occ G x := by
    rw [occ, Y_eq_sum]
    apply div_le_div_of_nonneg_right _ hZ.le
    apply sum_le_sum
    intro v _
    have := one_le_Zv (G := G) hx v
    nlinarith [hx v]
  have h2 : Real.exp (-(∑ v, x v)) * (∑ v, x v) ≤ (∑ v, x v) / Z G x := by
    rw [Real.exp_neg, inv_mul_eq_div]
    exact div_le_div_of_nonneg_left hT hZ hZe
  have h3 := bnd_le_sum (G := G) hx
  have h4 : Real.exp (-(∑ v, x v)) * bnd G x ≤ Real.exp (-(∑ v, x v)) * (∑ v, x v) :=
    mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
  linarith

end DaviesKangOccupancy
