import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Choose
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Pruning bad leaves in the dense hypergraph embedding

The list of branching numbers runs from the root down. At each retained
node we choose distinct original children, and make a separate choice
of subtree under each of them. The resulting embedding of paths sends
every leaf of the smaller tree to a good leaf of the original tree.
-/

namespace UnavoidablePruning
open Finset
open scoped Classical
noncomputable section

def half (m : ℕ) := (m+1)/2

def Leaf : List ℕ → Type
  | [] => Unit
  | m :: ms => Fin m × Leaf ms

instance leafFintype : (ms : List ℕ) → Fintype (Leaf ms)
  | [] => inferInstanceAs (Fintype Unit)
  | m :: ms => @instFintypeProd (Fin m) (Leaf ms) _ (leafFintype ms)

theorem leaf_count (ms : List ℕ) : Fintype.card (Leaf ms) = ms.prod := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    change Fintype.card (Fin m × Leaf ms) = m * ms.prod
    rw [Fintype.card_prod,Fintype.card_fin,ih]

/-- The first component selects children. The second component gives
one subtree for each of the selected children. -/
def Selection : List ℕ → Type
  | [] => Unit
  | m :: ms => (Fin (half m) ↪ Fin m) × (Fin (half m) → Selection ms)

def embed : (ms : List ℕ) → Selection ms → Leaf (ms.map half) ↪ Leaf ms
  | [],_ => Function.Embedding.refl _
  | _ :: ms,f =>
    ⟨fun p => (f.1 p.1,embed ms (f.2 p.1) p.2),by
      rintro ⟨j,x⟩ ⟨k,y⟩ h
      have hjk : j = k := f.1.injective (congrArg Prod.fst h)
      subst k
      have hxy : x = y := (embed ms (f.2 j)).injective (congrArg Prod.snd h)
      rw [hxy]⟩

def badCount (ms : List ℕ) (bad : Leaf ms → Prop) := (univ.filter bad).card

private theorem filtered_prod {α β : Type} [Fintype α] [Fintype β] (p : α × β → Prop) :
    (univ.filter p).card = ∑ i : α, (univ.filter fun j : β => p (i,j)).card := by
  simp only [card_filter,Fintype.sum_prod_type]

theorem badCount_cons (m : ℕ) (ms : List ℕ) (bad : Leaf (m :: ms) → Prop) :
    badCount (m :: ms) bad = ∑ i : Fin m, badCount ms (fun p => bad (i,p)) := by
  exact filtered_prod (fun p : Fin m × Leaf ms => bad p)

/-- At the next level, at least half of the children meet the tighter
count threshold needed by the induction. -/
private theorem choose_children {m t n : ℕ} (loss : Fin m → ℕ)
    (h : 2*t * ∑ i, loss i < m*n) :
    ∃ e : Fin (half m) ↪ Fin m, ∀ i, t * loss (e i) < n := by
  let G := univ.filter fun i => t * loss i < n
  let B := univ.filter fun i => ¬ (t * loss i < n)
  have hc : G.card + B.card = m := by
    simpa only [card_univ,Fintype.card_fin] using
      (card_filter_add_card_filter_not (s := univ) (fun i => t * loss i < n))
  have hm : half m ≤ G.card := by
    by_contra! hn
    unfold half at hn
    have hk : m ≤ 2 * B.card := by omega
    apply (not_lt_of_ge _ h)
    calc
      m*n ≤ 2 * B.card * n := Nat.mul_le_mul_right _ hk
      _ = 2 * ∑ _i ∈ B, n := by simp [mul_assoc]
      _ ≤ 2 * ∑ i ∈ B, t * loss i :=
        Nat.mul_le_mul_left _ (sum_le_sum fun i hi => le_of_not_gt (mem_filter.mp hi).2)
      _ = 2*t * ∑ i ∈ B, loss i := by rw [← mul_sum,mul_assoc]
      _ ≤ 2*t * ∑ i, loss i :=
        Nat.mul_le_mul_left _ (sum_le_sum_of_subset (subset_univ B))
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (half m)) ≤ Fintype.card G by simpa using hm)
  exact ⟨e.trans (Function.Embedding.subtype _),fun i => (mem_filter.mp (e i).property).2⟩

/-- Fewer than 2^(-r) of the leaves are bad. Retain exactly ceil(m/2)
children at each node of branching m, with every retained path good. -/
theorem prune (ms : List ℕ) (bad : Leaf ms → Prop)
    (h : 2^ms.length * badCount ms bad < ms.prod) :
    ∃ f : Selection ms, ∀ p, ¬ bad (embed ms f p) := by
  induction ms with
  | nil =>
    refine ⟨(),fun p hp => ?_⟩
    have hc : 0 < badCount [] bad := card_pos.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,hp⟩⟩
    simp only [List.length_nil,pow_zero,one_mul,List.prod_nil] at h
    omega
  | cons m ms ih =>
    rw [List.length_cons,pow_succ',badCount_cons,List.prod_cons] at h
    obtain ⟨e,he⟩ := choose_children _ h
    have sub (i : Fin (half m)) :
        ∃ f : Selection ms, ∀ p, ¬ bad (e i,embed ms f p) :=
      ih (fun q => bad (e i,q)) (he i)
    choose f hf using sub
    refine ⟨(e,f),?_⟩
    rintro ⟨i,p⟩
    exact hf i p

/-- Paths visit the same vertex at depth k precisely when they agree
on the first k choices of child. -/
def same : (ms : List ℕ) → ℕ → Leaf ms → Leaf ms → Prop
  | [],_,_,_ => True
  | _ :: _,0,_,_ => True
  | _ :: ms,k+1,p,q => p.1 = q.1 ∧ same ms k p.2 q.2

theorem same_embed (ms : List ℕ) (f : Selection ms) (k : ℕ) (p q : Leaf (ms.map half)) :
    same ms k (embed ms f p) (embed ms f q) ↔ same (ms.map half) k p q := by
  induction ms generalizing k with
  | nil => exact Iff.rfl
  | cons m ms ih =>
    cases k with
    | zero => exact Iff.rfl
    | succ k =>
      obtain ⟨i,p⟩ := p
      obtain ⟨j,q⟩ := q
      change (f.1 i = f.1 j ∧ same ms k (embed ms (f.2 i) p) (embed ms (f.2 j) q)) ↔
        i = j ∧ same (ms.map half) k p q
      rw [f.1.injective.eq_iff]
      by_cases h : i = j
      · subst j
        rw [ih]
      simp [h]

variable {Ω : Type*}

/-- A path is bad if a distinct node at some positive level has the
same label as the node on the path. -/
def collision (ms : List ℕ) (label : ℕ → Leaf ms → Ω) (p : Leaf ms) : Prop :=
  ∃ k, 0 < k ∧ k ≤ ms.length ∧ ∃ q, label k p = label k q ∧ ¬ same ms k p q

/-- For labels consistent along prefixes, pruning gives an injective
labelling at every level. Distinct levels may use separate alphabets. -/
theorem labelled_prune (ms : List ℕ) (label : ℕ → Leaf ms → Ω)
    (consistent : ∀ k, 0 < k → k ≤ ms.length → ∀ p q, same ms k p q → label k p = label k q)
    (h : 2^ms.length * badCount ms (collision ms label) < ms.prod) :
    ∃ f : Selection ms, ∀ k, 0 < k → k ≤ ms.length → ∀ p q,
      label k (embed ms f p) = label k (embed ms f q) ↔ same (ms.map half) k p q := by
  obtain ⟨f,hf⟩ := prune ms _ h
  refine ⟨f,fun k hk ht p q => ?_⟩
  rw [← same_embed ms f]
  exact ⟨fun he => Classical.byContradiction fun hn => hf p ⟨k,hk,ht,embed ms f q,he,hn⟩,
    consistent k hk ht _ _⟩

end
end UnavoidablePruning
