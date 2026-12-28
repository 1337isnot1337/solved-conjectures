import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Four conclusions of the central sets theorem: definitions and implications

The four conditions are properties of a set `A` of integers. They have three further parameters:
the set `S` of integers allowed as entries of the input sequences, the set `B` of integers allowed
as shifts, and the set `𝓣` of polynomials from which the finite family is taken. For the versions
on the positive integers take `S = B = Set.Ici 1`, for those on the integers `S = B = Set.univ`.
The linear versions have `𝓣 = {X}`.

Rows and terms of sequences are numbered from zero.
-/

open Polynomial Finset

namespace CentralSetsHierarchy

/-- Successive nonempty finite sets of row indices, `H 0 < H 1 < ⋯`. -/
def Successive (H : ℕ → Finset ℕ) : Prop :=
  (∀ n, (H n).Nonempty) ∧ ∀ m n, m < n → ∀ s ∈ H m, ∀ t ∈ H n, s < t

/-- Condition 1: for a finite list of sequences, one constant column at a time. -/
def Cond1 (S B : Set ℤ) (𝓣 : Set ℤ[X]) (A : Set ℤ) : Prop :=
  ∀ (k : ℕ) (f : Fin k → ℕ → ℤ), (∀ j t, f j t ∈ S) → ∀ T : Finset ℤ[X], (T : Set ℤ[X]) ⊆ 𝓣 →
    ∃ (b : ℕ → ℤ) (H : ℕ → Finset ℕ), (∀ n, b n ∈ B) ∧ Successive H ∧
      ∀ I : Finset ℕ, I.Nonempty → ∀ j : Fin k, ∀ P ∈ T,
        ∑ n ∈ I, b n + P.eval (∑ n ∈ I, ∑ t ∈ H n, f j t) ∈ A

/-- Condition 2: for a finite list of sequences, the column may change at every step. -/
def Cond2 (S B : Set ℤ) (𝓣 : Set ℤ[X]) (A : Set ℤ) : Prop :=
  ∀ (k : ℕ) (f : Fin k → ℕ → ℤ), (∀ j t, f j t ∈ S) → ∀ T : Finset ℤ[X], (T : Set ℤ[X]) ⊆ 𝓣 →
    ∃ (b : ℕ → ℤ) (H : ℕ → Finset ℕ), (∀ n, b n ∈ B) ∧ Successive H ∧
      ∀ I : Finset ℕ, I.Nonempty → ∀ j : ℕ → Fin k, ∀ P ∈ T,
        ∑ n ∈ I, b n + P.eval (∑ n ∈ I, ∑ t ∈ H n, f (j n) t) ∈ A

/-- Condition 3: for an infinite list of sequences `f 0, f 1, …`, any of the columns `0, …, n` may
be used at step `n`. With steps numbered from one these are the first `n` columns. -/
def Cond3 (S B : Set ℤ) (𝓣 : Set ℤ[X]) (A : Set ℤ) : Prop :=
  ∀ f : ℕ → ℕ → ℤ, (∀ j t, f j t ∈ S) → ∀ T : Finset ℤ[X], (T : Set ℤ[X]) ⊆ 𝓣 →
    ∃ (b : ℕ → ℤ) (H : ℕ → Finset ℕ), (∀ n, b n ∈ B) ∧ Successive H ∧
      ∀ I : Finset ℕ, I.Nonempty → ∀ j : ℕ → ℕ, (∀ n, j n ≤ n) → ∀ P ∈ T,
        ∑ n ∈ I, b n + P.eval (∑ n ∈ I, ∑ t ∈ H n, f (j n) t) ∈ A

/-- A finite nonempty set of sequences with all entries in `S`. -/
def Fam (S : Set ℤ) (G : Finset (ℕ → ℤ)) : Prop := G.Nonempty ∧ ∀ f ∈ G, ∀ t, f t ∈ S

/-- Condition 4: a shift `b G` and a finite nonempty set `H G` of row indices are chosen for all
finite nonempty sets `G` of sequences at once. They work along every strictly increasing chain
of such sets, with a free choice of a sequence from each set. -/
def Cond4 (S B : Set ℤ) (𝓣 : Set ℤ[X]) (A : Set ℤ) : Prop :=
  ∀ T : Finset ℤ[X], (T : Set ℤ[X]) ⊆ 𝓣 →
    ∃ (b : Finset (ℕ → ℤ) → ℤ) (H : Finset (ℕ → ℤ) → Finset ℕ),
      (∀ G, Fam S G → b G ∈ B ∧ (H G).Nonempty) ∧
      (∀ G G', Fam S G → Fam S G' → G ⊂ G' → ∀ s ∈ H G, ∀ t ∈ H G', s < t) ∧
      ∀ (l : ℕ) (G : Fin l → Finset (ℕ → ℤ)) (g : Fin l → ℕ → ℤ), 0 < l → StrictMono G →
        (∀ i, Fam S (G i)) → (∀ i, g i ∈ G i) → ∀ P ∈ T,
          ∑ i, b (G i) + P.eval (∑ i, ∑ t ∈ H (G i), g i t) ∈ A

variable {S S' B B' : Set ℤ} {𝓣 𝓣' : Set ℤ[X]} {A : Set ℤ}

/-! ### Changing the parameters -/

theorem Cond1.mono (h : Cond1 S B 𝓣 A) (hS : S' ⊆ S) (hB : B ⊆ B') (hP : 𝓣' ⊆ 𝓣) :
    Cond1 S' B' 𝓣' A := by
  intro k f hf T hT
  obtain ⟨b, H, h1, h2, h3⟩ := h k f (fun j t => hS (hf j t)) T (hT.trans hP)
  exact ⟨b, H, fun n => hB (h1 n), h2, h3⟩

theorem Cond2.mono (h : Cond2 S B 𝓣 A) (hS : S' ⊆ S) (hB : B ⊆ B') (hP : 𝓣' ⊆ 𝓣) :
    Cond2 S' B' 𝓣' A := by
  intro k f hf T hT
  obtain ⟨b, H, h1, h2, h3⟩ := h k f (fun j t => hS (hf j t)) T (hT.trans hP)
  exact ⟨b, H, fun n => hB (h1 n), h2, h3⟩

theorem Cond3.mono (h : Cond3 S B 𝓣 A) (hS : S' ⊆ S) (hB : B ⊆ B') (hP : 𝓣' ⊆ 𝓣) :
    Cond3 S' B' 𝓣' A := by
  intro f hf T hT
  obtain ⟨b, H, h1, h2, h3⟩ := h f (fun j t => hS (hf j t)) T (hT.trans hP)
  exact ⟨b, H, fun n => hB (h1 n), h2, h3⟩

theorem Cond4.mono (h : Cond4 S B 𝓣 A) (hS : S' ⊆ S) (hB : B ⊆ B') (hP : 𝓣' ⊆ 𝓣) :
    Cond4 S' B' 𝓣' A := by
  intro T hT
  obtain ⟨b, H, h1, h2, h3⟩ := h T (hT.trans hP)
  have hF : ∀ G, Fam S' G → Fam S G := fun G hG => ⟨hG.1, fun f hf t => hS (hG.2 f hf t)⟩
  exact ⟨b, H, fun G hG => ⟨hB (h1 G (hF G hG)).1, (h1 G (hF G hG)).2⟩,
    fun G G' hG hG' => h2 G G' (hF G hG) (hF G' hG'),
    fun l G g hl hG hG' => h3 l G g hl hG fun i => hF _ (hG' i)⟩

/-! ### The implications -/

theorem Cond2.cond1 (h : Cond2 S B 𝓣 A) : Cond1 S B 𝓣 A := by
  intro k f hf T hT
  obtain ⟨b, H, h1, h2, h3⟩ := h k f hf T hT
  exact ⟨b, H, h1, h2, fun I hI j P hP => h3 I hI (fun _ => j) P hP⟩

theorem Cond3.cond2 (hS : S.Nonempty) (h : Cond3 S B 𝓣 A) : Cond2 S B 𝓣 A := by
  intro k f hf T hT
  obtain ⟨s, hs⟩ := hS
  obtain ⟨b, H, h1, h2, h3⟩ := h (fun j t => if hj : j < k then f ⟨j, hj⟩ t else s)
    (fun j t => by split_ifs; exacts [hf _ _, hs]) T hT
  refine ⟨fun n => b (n + k), fun n => H (n + k), fun n => h1 _,
    ⟨fun n => h2.1 _, fun m n hmn => h2.2 _ _ (by omega)⟩, fun I hI j P hP => ?_⟩
  have := h3 (I.map (addRightEmbedding k)) (by simpa using hI)
    (fun n => if n < k then 0 else j (n - k))
    (fun n => by split_ifs; exacts [Nat.zero_le _, by have := (j (n - k)).2; omega])
    P hP
  simpa using this

/-- A strictly increasing chain of families, the `n`th of which contains `f 0, …, f n`. -/
theorem exists_chain (hS : S.Nontrivial) (f : ℕ → ℕ → ℤ) (hf : ∀ j t, f j t ∈ S) :
    ∃ G : ℕ → Finset (ℕ → ℤ), StrictMono G ∧ (∀ n, Fam S (G n)) ∧ ∀ n, ∀ j ≤ n, f j ∈ G n := by
  classical
  obtain ⟨a, ha, c, hc, hac⟩ := hS
  have fresh : ∀ G : Finset (ℕ → ℤ), ∃ e : ℕ → ℤ, e ∉ G ∧ ∀ t, e t ∈ S := by
    intro G
    have : Function.Injective fun (n t : ℕ) => if t = n then a else c := by
      intro m n hmn
      by_contra hne
      have := congrFun hmn m
      simp [hne, hac] at this
    obtain ⟨n, hn⟩ := (Set.infinite_range_of_injective this).exists_notMem_finset G
    obtain ⟨⟨m, rfl⟩, hm⟩ := hn
    exact ⟨_, hm, fun t => by dsimp only; split_ifs <;> assumption⟩
  choose e he heS using fresh
  let G : ℕ → Finset (ℕ → ℤ) := fun n =>
    Nat.rec {f 0} (fun n G => insert (f (n + 1)) (insert (e G) G)) n
  have hG : ∀ n, G (n + 1) = insert (f (n + 1)) (insert (e (G n)) (G n)) := fun n => rfl
  have hlt : StrictMono G := strictMono_nat_of_lt_succ fun n => by
    rw [hG]
    exact (Finset.ssubset_insert (he _)).trans_subset (Finset.subset_insert _ _)
  have hmem : ∀ n, f n ∈ G n := by
    rintro (_ | n)
    · exact Finset.mem_singleton_self _
    · rw [hG]; exact Finset.mem_insert_self _ _
  refine ⟨G, hlt, fun n => ⟨⟨_, hmem n⟩, ?_⟩, fun n j hj => hlt.monotone hj (hmem j)⟩
  induction n with
  | zero => intro g hg; rw [Finset.mem_singleton.1 hg]; exact hf 0
  | succ n ih =>
    intro g hg
    rw [hG, Finset.mem_insert, Finset.mem_insert] at hg
    rcases hg with rfl | rfl | hg
    exacts [hf _, heS _, ih g hg]

/-- The conclusion of condition 4 for a finite part of an infinite chain. -/
theorem chain_mem {T : Finset ℤ[X]} {b : Finset (ℕ → ℤ) → ℤ} {H : Finset (ℕ → ℤ) → Finset ℕ}
    (h : ∀ (l : ℕ) (G : Fin l → Finset (ℕ → ℤ)) (g : Fin l → ℕ → ℤ), 0 < l → StrictMono G →
        (∀ i, Fam S (G i)) → (∀ i, g i ∈ G i) → ∀ P ∈ T,
          ∑ i, b (G i) + P.eval (∑ i, ∑ t ∈ H (G i), g i t) ∈ A)
    {G : ℕ → Finset (ℕ → ℤ)} (hG : StrictMono G) (hGF : ∀ n, Fam S (G n)) {g : ℕ → ℕ → ℤ}
    (hg : ∀ n, g n ∈ G n) {I : Finset ℕ} (hI : I.Nonempty) {P : ℤ[X]} (hP : P ∈ T) :
    ∑ n ∈ I, b (G n) + P.eval (∑ n ∈ I, ∑ t ∈ H (G n), g n t) ∈ A := by
  have := h I.card (fun i => G (I.orderEmbOfFin rfl i)) (fun i => g (I.orderEmbOfFin rfl i))
    hI.card_pos (hG.comp (I.orderEmbOfFin rfl).strictMono) (fun i => hGF _) (fun i => hg _) P hP
  have key : ∀ φ : ℕ → ℤ, ∑ i, φ (I.orderEmbOfFin rfl i) = ∑ n ∈ I, φ n := by
    intro φ
    conv_rhs => rw [← Finset.map_orderEmbOfFin_univ I rfl, Finset.sum_map]
    rfl
  rwa [key fun n => b (G n), key fun n => ∑ t ∈ H (G n), g n t] at this

theorem Cond4.cond3 (hS : S.Nontrivial) (h : Cond4 S B 𝓣 A) : Cond3 S B 𝓣 A := by
  intro f hf T hT
  obtain ⟨b, H, h1, h2, h3⟩ := h T hT
  obtain ⟨G, hG, hGF, hGf⟩ := exists_chain hS f hf
  exact ⟨fun n => b (G n), fun n => H (G n), fun n => (h1 _ (hGF n)).1,
    ⟨fun n => (h1 _ (hGF n)).2, fun m n hmn => h2 _ _ (hGF m) (hGF n) (hG hmn)⟩,
    fun I hI j hj P hP => chain_mem h3 hG hGF (fun n => hGf _ _ (hj n)) hI hP⟩

/-- In the classical linear formulation on the positive integers condition 1 allows signed input
sequences. It still follows from condition 2 for positive sequences: make the entries of each
input row positive by a common correction, and add the corrections to the shifts. -/
theorem Cond2.cond1_signed (h : Cond2 (Set.Ici 1) (Set.Ici 1) {X} A) :
    Cond1 Set.univ (Set.Ici 1) {X} A := by
  intro k f _ T hT
  obtain ⟨b, H, h1, h2, h3⟩ := h k (fun j t => f j t + (∑ i, |f i t| + 1)) (fun j t => by
    have := Finset.single_le_sum (f := fun i => |f i t|) (fun i _ => abs_nonneg _)
      (Finset.mem_univ j)
    have := neg_abs_le (f j t)
    simp only [Set.mem_Ici]; linarith) T hT
  refine ⟨fun n => b n + ∑ t ∈ H n, (∑ i, |f i t| + 1), H, fun n => ?_, h2, fun I hI j P hP => ?_⟩
  · have : 0 ≤ ∑ t ∈ H n, (∑ i, |f i t| + 1) := by positivity
    have := h1 n
    simp only [Set.mem_Ici] at *; linarith
  · have h4 := h3 I hI (fun _ => j) P hP
    obtain rfl : P = X := hT hP
    simp only [eval_X, Finset.sum_add_distrib] at h4 ⊢
    convert h4 using 1
    ring

end CentralSetsHierarchy
