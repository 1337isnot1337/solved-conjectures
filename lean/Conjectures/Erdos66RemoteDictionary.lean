module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/RemoteDictionary.lean
-- Import paths adapted for the shared package.

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Option
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! A dictionary for each coordinate and one list of the nonzero entries.
The labels need no global inverse. An entry uses only local witnesses for
the preimages of its two labels. -/

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Erdos66.Remote.Records

theorem slots {X Y : Type*} {S : Finset X} {L : ℕ} (hs : S.card ≤ L)
    (g : Y → X) (hg : ∀ x ∈ S, ∃ y, g y = x) :
    ∃ f : Fin L → Option Y, ∀ x, x ∈ S ↔ ∃ i y, f i = some y ∧ g y = x := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card S ≤ Fintype.card (Fin L) by simpa)
  choose b hb using (fun x : S ↦ hg x x.property)
  let f := Function.extend e (fun x ↦ some (b x)) (fun _ ↦ none)
  have he (x : S) : f (e x) = some (b x) := e.injective.extend_apply _ _ _
  refine ⟨f,fun x ↦ ⟨?_,?_⟩⟩
  · intro hx
    let z : S := ⟨x,hx⟩
    exact ⟨e z,b z,he z,hb z⟩
  · rintro ⟨i,y,hy,rfl⟩
    by_cases hi : ∃ z, e z = i
    · obtain ⟨z,rfl⟩ := hi
      rw [he] at hy
      rw [← Option.some.inj hy,hb]
      exact z.property
    · have h0 : f i = none := Function.extend_apply' _ _ _ hi
      simp [h0] at hy

theorem dictionary {X : Type*} {U A : Finset X} {K : ℕ}
    (ha : 0 < A.card) (hu : U ⊆ A) (hk : U.card ≤ K) :
    ∃ d : Fin K → A, ∀ x ∈ U, ∃ i, (d i).val = x := by
  obtain ⟨a,ha⟩ := card_pos.mp ha
  obtain ⟨f,hf⟩ := slots hk (fun y : A ↦ y.val) (fun x hx ↦ ⟨⟨x,hu hx⟩,rfl⟩)
  refine ⟨fun i ↦ (f i).getD ⟨a,ha⟩,?_⟩
  intro x hx
  obtain ⟨i,y,he,rfl⟩ := (hf x).mp hx
  exact ⟨i,by simp [he]⟩

abbrev Dict (K : Fin 16 → ℕ) (A : Fin 16 → Finset (ℕ × ℕ)) :=
  ∀ i, Fin (K i) → A i

abbrev Packet (K : Fin 16 → ℕ) (G : ℕ) (J : Type) :=
  Bool × J × J × (∀ i, Fin (K i)) × Fin (G+1)

abbrev Table (Q : ℕ) := Bool → Fin Q → Fin Q → ℕ

abbrev Data (Q : ℕ) := Bool × Fin Q × Fin Q × ℕ

abbrev Book (K : Fin 16 → ℕ) (A : Fin 16 → Finset (ℕ × ℕ)) (L G : ℕ) (J : Type) :=
  Dict K A × (Fin L → Option (Packet K G J))

variable {J : Type} {Q L G : ℕ} {K : Fin 16 → ℕ} {A : Fin 16 → Finset (ℕ × ℕ)}

def entries (r : Table Q) : Finset (Data Q) :=
  ((univ : Finset (Bool × Fin Q × Fin Q)).filter
    (fun x ↦ 0 < r x.1 x.2.1 x.2.2)).image
      (fun x ↦ (x.1,x.2.1,x.2.2,r x.1 x.2.1 x.2.2))

theorem mem_entries {r : Table Q} {e : Bool} {x y : Fin Q} {n : ℕ} :
    (e,x,y,n) ∈ entries r ↔ 0 < n ∧ r e x y = n := by
  constructor
  · intro h
    obtain ⟨⟨e',x',y'⟩,ha,he⟩ := mem_image.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl,rfl,rfl,rfl⟩ := he
    exact ⟨(mem_filter.mp ha).2,rfl⟩
  · rintro ⟨h,rfl⟩
    exact mem_image.mpr ⟨(e,x,y),mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩

theorem entries_card (r : Table Q) :
    (entries r).card ≤ ∑ e, ∑ x, ∑ y, r e x y := by
  refine card_image_le.trans ?_
  rw [card_eq_sum_ones,sum_filter]
  have h : (∑ i : Bool × Fin Q × Fin Q, r i.1 i.2.1 i.2.2) = ∑ e, ∑ x, ∑ y, r e x y := by
    simp only [Fintype.sum_prod_type]
  refine le_trans ?_ h.le
  exact sum_le_sum fun _ _ ↦ by split_ifs <;> omega

def unpack (encode : J → (Fin 16 → ℕ) → Fin Q) (d : Dict K A) (z : Packet K G J) :
    Data Q :=
  let u := fun i ↦ (d i (z.2.2.2.1 i)).val
  (z.1,encode z.2.1 (fun i ↦ (u i).1),encode z.2.2.1 (fun i ↦ (u i).2),z.2.2.2.2.val)

def realizes (encode : J → (Fin 16 → ℕ) → Fin Q) (b : Book K A L G J) (r : Table Q) :=
  ∀ a, a ∈ entries r ↔ ∃ i z, b.2 i = some z ∧ unpack encode b.1 z = a

theorem unique {encode : J → (Fin 16 → ℕ) → Fin Q} {b : Book K A L G J} {r r' : Table Q}
    (h : realizes encode b r) (h' : realizes encode b r') : r = r' := by
  funext e x y
  have he (n : ℕ) := (h (e,x,y,n)).trans (h' (e,x,y,n)).symm
  simp only [mem_entries] at he
  by_cases hr : 0 < r e x y
  · exact ((he _).mp ⟨hr,rfl⟩).2.symm
  by_cases hr' : 0 < r' e x y
  · exact ((he _).mpr ⟨hr',rfl⟩).2
  omega

theorem book_exists {U : Fin 16 → Finset (ℕ × ℕ)} {r : Table Q}
    (encode : J → (Fin 16 → ℕ) → Fin Q)
    (ha : ∀ i, 0 < (A i).card) (hu : ∀ i, U i ⊆ A i ∧ (U i).card ≤ K i)
    (hl : (∑ e, ∑ x, ∑ y, r e x y) ≤ L) (hg : ∀ e x y, r e x y ≤ G)
    (hw : ∀ e x y, 0 < r e x y → ∃ a b : J, ∃ u v : Fin 16 → ℕ,
      encode a u = x ∧ encode b v = y ∧ ∀ i, (u i,v i) ∈ U i) :
    ∃ b : Book K A L G J, realizes encode b r := by
  choose d hd using fun i ↦ dictionary (ha i) (hu i).1 (hu i).2
  have h : ∀ z ∈ entries r, ∃ v : Packet K G J, unpack encode d v = z := by
    rintro ⟨e,x,y,n⟩ hz
    obtain ⟨hn,rfl⟩ := mem_entries.mp hz
    obtain ⟨a,b,u,v,hx,hy,huv⟩ := hw e x y hn
    choose t ht using fun i ↦ hd i _ (huv i)
    refine ⟨(e,a,b,t,⟨r e x y,Nat.lt_succ_of_le (hg e x y)⟩),?_⟩
    simp [unpack,ht,hx,hy]
  obtain ⟨f,hf⟩ := slots ((entries_card r).trans hl) (unpack encode d) h
  exact ⟨(d,f),hf⟩

end Erdos66.Remote.Records
