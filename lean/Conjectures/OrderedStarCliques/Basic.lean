import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-!
# Ordered stars: realizations and flexible sets

`C x y` is the palette of the pair `x y`. `Realize C S Γ` says that `S` has an ordering in which
every vertex except the last carries a star to all later vertices, with the colors of the stars
distinct, available and exactly the members of `Γ`.
-/

namespace OrderedStarCliques

open Finset

variable {V ι : Type*} [DecidableEq V] [DecidableEq ι]

/-- `S` can be ordered so that its ordered stars use precisely the colors `Γ`. -/
inductive Realize (C : V → V → Finset ι) : Finset V → Finset ι → Prop
  | single (x : V) : Realize C {x} ∅
  | cons {x : V} {c : ι} {S : Finset V} {Γ : Finset ι} (hx : x ∉ S) (hc : c ∉ Γ)
      (h : ∀ v ∈ S, c ∈ C x v) (hS : Realize C S Γ) : Realize C (insert x S) (insert c Γ)

variable {C : V → V → Finset ι}

theorem Realize.card_eq {S : Finset V} {Γ : Finset ι} (h : Realize C S Γ) :
    S.card = Γ.card + 1 := by
  induction h with
  | single x => simp
  | cons hx hc _ _ ih => rw [card_insert_of_notMem hx, card_insert_of_notMem hc, ih]

/-- The ordering behind a realization, first vertex first. -/
theorem Realize.exists_fun {S : Finset V} {Γ : Finset ι} (h : Realize C S Γ) :
    ∀ k, Γ.card = k → ∃ (w : Fin (k + 1) → V) (c : Fin k → ι),
      Function.Injective w ∧ Function.Injective c ∧ (∀ i, w i ∈ S) ∧ (∀ i, c i ∈ Γ) ∧
      ∀ (i : Fin k) (j : Fin (k + 1)), i.castSucc < j → c i ∈ C (w i.castSucc) (w j) := by
  induction h with
  | single x =>
    rintro k rfl
    exact ⟨fun _ => x, fun i => i.elim0, fun a b _ => Subsingleton.elim (α := Fin 1) a b,
      fun a => a.elim0, by simp, fun i => i.elim0, fun i => i.elim0⟩
  | @cons x c S Γ hx hc hv _ ih =>
    rintro k hk
    rw [card_insert_of_notMem hc] at hk
    obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    obtain ⟨w, d, hw, hd, hwS, hdΓ, had⟩ := ih k (by omega)
    refine ⟨Fin.cons x w, Fin.cons c d, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Fin.cons_injective_iff]
      exact ⟨by rintro ⟨i, rfl⟩; exact hx (hwS i), hw⟩
    · rw [Fin.cons_injective_iff]
      exact ⟨by rintro ⟨i, rfl⟩; exact hc (hdΓ i), hd⟩
    · intro i; refine Fin.cases ?_ (fun i => ?_) i
      · simp
      · simpa using Or.inr (hwS i)
    · intro i; refine Fin.cases ?_ (fun i => ?_) i
      · simp
      · simpa using Or.inr (hdΓ i)
    · intro i j
      refine Fin.cases ?_ (fun i => ?_) i
      · refine Fin.cases ?_ (fun j => ?_) j
        · intro h; simp at h
        · intro _; simpa using hv _ (hwS j)
      · refine Fin.cases ?_ (fun j => ?_) j
        · intro h; simp at h
        · intro h
          rw [Fin.castSucc_succ, Fin.succ_lt_succ_iff] at h
          simpa [Fin.castSucc_succ] using had i j h

/-- An explicitly ordered list of stars gives a realization. -/
theorem Realize.of_fun : ∀ (k : ℕ) (w : Fin (k + 1) → V) (c : Fin k → ι),
    Function.Injective w → Function.Injective c →
    (∀ (i : Fin k) (j : Fin (k + 1)), i.castSucc < j → c i ∈ C (w i.castSucc) (w j)) →
    Realize C (univ.image w) (univ.image c) := by
  intro k
  induction k with
  | zero =>
    intro w c _ _ _
    have h1 : (univ.image w) = {w 0} := by ext; simp
    have h2 : (univ.image c) = ∅ := by simp
    rw [h1, h2]; exact .single _
  | succ k ih =>
    intro w c hw hc h
    have h1 : univ.image w = insert (w 0) (univ.image fun i : Fin (k + 1) => w i.succ) := by
      ext y; simp [Fin.exists_fin_succ (n := k + 1), eq_comm]
    have h2 : univ.image c = insert (c 0) (univ.image fun i : Fin k => c i.succ) := by
      ext y; simp [Fin.exists_fin_succ (n := k), eq_comm]
    rw [h1, h2]
    refine .cons ?_ ?_ ?_ (ih _ _ ?_ ?_ ?_)
    · simp only [mem_image, mem_univ, true_and, not_exists]
      intro i hi; exact Fin.succ_ne_zero _ (hw hi)
    · simp only [mem_image, mem_univ, true_and, not_exists]
      intro i hi; exact Fin.succ_ne_zero _ (hc hi)
    · intro v hv
      simp only [mem_image, mem_univ, true_and] at hv
      obtain ⟨i, rfl⟩ := hv
      simpa using h 0 i.succ (by simp)
    · intro a b hab; exact Fin.succ_injective _ (hw hab)
    · intro a b hab; exact Fin.succ_injective _ (hc hab)
    · intro i j hij
      have := h i.succ j.succ (by rw [Fin.castSucc_succ, Fin.succ_lt_succ_iff]; exact hij)
      simpa [Fin.castSucc_succ] using this

theorem Realize.mono {C' : V → V → Finset ι} {S : Finset V} {Γ : Finset ι} (h : Realize C S Γ)
    (hC : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → C x y ⊆ C' x y) : Realize C' S Γ := by
  induction h with
  | single x => exact .single x
  | cons hx hc hv _ ih =>
    refine .cons hx hc (fun v hv' => hC _ (mem_insert_self _ _) _ (mem_insert_of_mem hv') ?_
      (hv v hv')) (ih fun a ha b hb => hC a (mem_insert_of_mem ha) b (mem_insert_of_mem hb))
    rintro rfl; exact hx hv'

/-- Transport along an injective map of the vertices. -/
theorem Realize.map {W : Type*} [DecidableEq W] {C' : W → W → Finset ι} {f : V → W}
    {S : Finset V} {Γ : Finset ι} (h : Realize C S Γ) (hf : Set.InjOn f S)
    (hC : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → C x y ⊆ C' (f x) (f y)) :
    Realize C' (S.image f) Γ := by
  induction h with
  | single x => rw [image_singleton]; exact .single _
  | @cons x c S Γ hx hc hv _ ih =>
    rw [image_insert]
    refine .cons ?_ hc ?_ (ih (hf.mono (by simp))
      fun a ha b hb => hC a (mem_insert_of_mem ha) b (mem_insert_of_mem hb))
    · intro h
      obtain ⟨y, hy, hxy⟩ := mem_image.1 h
      have := hf (by simp [hy]) (by simp) hxy
      exact hx (this ▸ hy)
    · intro v hv'
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hv'
      exact hC _ (mem_insert_self _ _) _ (mem_insert_of_mem hy) (by rintro rfl; exact hx hy)
        (hv y hy)

/-- Put the vertices of `R` first, each with its own color. -/
theorem Realize.union {S₀ : Finset V} {Γ₀ : Finset ι} (h : Realize C S₀ Γ₀) (R : Finset V)
    (g : V → ι) (hg : Set.InjOn g R) (hd : Disjoint R S₀) (hΓ : ∀ r ∈ R, g r ∉ Γ₀)
    (hc : ∀ r ∈ R, ∀ v ∈ R ∪ S₀, v ≠ r → g r ∈ C r v) :
    Realize C (R ∪ S₀) (R.image g ∪ Γ₀) := by
  induction R using Finset.induction_on with
  | empty => simpa using h
  | insert r R hr ih =>
    rw [insert_union, image_insert, insert_union]
    rw [disjoint_insert_left] at hd
    refine .cons ?_ ?_ ?_ (ih (hg.mono (by simp)) hd.2 (fun a ha => hΓ a (mem_insert_of_mem ha)) ?_)
    · simp [hr, hd.1]
    · simp only [mem_union, mem_image, not_or, not_exists, not_and]
      refine ⟨fun a ha hag => hr ?_, hΓ r (mem_insert_self _ _)⟩
      rw [← hg (by simp [ha]) (by simp) hag]; exact ha
    · intro v hv
      refine hc r (mem_insert_self _ _) v (by rw [insert_union]; exact mem_insert_of_mem hv) ?_
      rintro rfl
      rcases mem_union.1 hv with h | h
      · exact hr h
      · exact hd.1 h
    · intro a ha v hv hva
      exact hc a (mem_insert_of_mem ha) v (by rw [insert_union]; exact mem_insert_of_mem hv) hva

/-- No ordered stars on `q + 1` vertices. -/
def PatFree (q : ℕ) (C : V → V → Finset ι) : Prop :=
  ∀ S Γ, Realize C S Γ → S.card ≠ q + 1

/-- Whatever at most `q + 1 - |S|` colors are excluded, `S` carries ordered stars in others. -/
def Flex (q : ℕ) (C : V → V → Finset ι) (S : Finset V) : Prop :=
  ∀ B : Finset ι, B.card + S.card ≤ q + 1 → ∃ Γ, Disjoint Γ B ∧ Realize C S Γ

theorem flex_singleton (q : ℕ) (x : V) : Flex q C {x} :=
  fun _ _ => ⟨∅, by simp, .single x⟩

theorem PatFree.card_ne {q : ℕ} (h : PatFree q C) {S : Finset V} (hS : Flex q C S) :
    S.card ≠ q + 1 := by
  intro hc
  obtain ⟨Γ, -, hΓ⟩ := hS ∅ (by simp [hc])
  exact h S Γ hΓ hc

section
variable [Fintype ι]

/-- Number of colors missing on a pair. -/
def dfc (C : V → V → Finset ι) (x y : V) : ℕ := (C x y)ᶜ.card

/-- Colors common to all pairs from `x` to `S`. -/
def common (C : V → V → Finset ι) (x : V) (S : Finset V) : Finset ι :=
  univ.filter fun c => ∀ v ∈ S, c ∈ C x v

omit [DecidableEq V] in
theorem common_compl (x : V) (S : Finset V) :
    (common C x S)ᶜ = S.biUnion fun v => (C x v)ᶜ := by
  ext c; simp [common]

omit [DecidableEq V] in
theorem card_le_common_add (x : V) (S : Finset V) :
    Fintype.card ι ≤ (common C x S).card + ∑ v ∈ S, dfc C x v := by
  rw [← card_add_card_compl (common C x S), common_compl]
  exact Nat.add_le_add_left card_biUnion_le _

theorem Flex.insert {q : ℕ} {S : Finset V} (hS : Flex q C S) {x : V} (hx : x ∉ S)
    (h : q < (common C x S).card + S.card) : Flex q C (insert x S) := by
  intro B hB
  rw [card_insert_of_notMem hx] at hB
  obtain ⟨c, hc, hcB⟩ : ∃ c ∈ common C x S, c ∉ B :=
    exists_mem_notMem_of_card_lt_card (by omega)
  obtain ⟨Γ, h1, h2⟩ := hS (Insert.insert c B) (by rw [card_insert_of_notMem hcB]; omega)
  rw [disjoint_insert_right] at h1
  refine ⟨Insert.insert c Γ, disjoint_insert_left.2 ⟨hcB, h1.2⟩, .cons hx h1.1 ?_ h2⟩
  exact (mem_filter.1 hc).2

/-- A flexible set of the largest size, among those of size at most `q`, has many missing
incidences at every other vertex. -/
theorem exists_max_flex {q : ℕ} (hq : 1 ≤ q) (hqs : q ≤ Fintype.card ι) (hfree : PatFree q C)
    {U : Finset V} (hU : U.Nonempty) :
    ∃ S ⊆ U, S.Nonempty ∧ S.card ≤ q ∧
      ∀ x ∈ U, x ∉ S → Fintype.card ι - q + S.card ≤ ∑ v ∈ S, dfc C x v := by
  classical
  obtain ⟨u, hu⟩ := hU
  let F := U.powerset.filter fun S => S.Nonempty ∧ S.card ≤ q ∧ Flex q C S
  obtain ⟨S, hS, hmax⟩ := F.exists_max_image card
    ⟨{u}, by simp only [F, mem_filter, mem_powerset, singleton_subset_iff]
             exact ⟨hu, by simp, by simpa using hq, flex_singleton _ _⟩⟩
  simp only [F, mem_filter, mem_powerset] at hS hmax
  refine ⟨S, hS.1, hS.2.1, hS.2.2.1, fun x hx hxS => ?_⟩
  by_contra! hlt
  have h1 := card_le_common_add (C := C) x S
  have hfl : Flex q C (insert x S) := hS.2.2.2.insert hxS (by omega)
  have h2 := hfree.card_ne hfl
  rw [card_insert_of_notMem hxS] at h2
  have h3 := hmax (insert x S) ⟨insert_subset hx hS.1, by simp,
    by rw [card_insert_of_notMem hxS]; have := hS.2.2.1; omega, hfl⟩
  rw [card_insert_of_notMem hxS] at h3
  omega

/-- A clique whose pairs have every color realizes any set of colors of the right size. -/
theorem realize_full {Q : Finset V} (hfull : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → C x y = univ)
    {Γ : Finset ι} (hc : Q.card = Γ.card + 1) : Realize C Q Γ := by
  induction Γ using Finset.induction_on generalizing Q with
  | empty =>
    obtain ⟨x, rfl⟩ := card_eq_one.1 (by simpa using hc)
    exact .single x
  | insert c Γ hcΓ ih =>
    rw [card_insert_of_notMem hcΓ] at hc
    obtain ⟨x, hx⟩ : Q.Nonempty := card_pos.1 (by omega)
    rw [← insert_erase hx]
    refine .cons (notMem_erase _ _) hcΓ (fun v hv => ?_) (ih ?_ ?_)
    · rw [hfull x hx v (mem_of_mem_erase hv) (ne_of_mem_erase hv).symm]; exact mem_univ _
    · exact fun a ha b hb => hfull a (mem_of_mem_erase ha) b (mem_of_mem_erase hb)
    · rw [card_erase_of_mem hx]; omega

end

end OrderedStarCliques
