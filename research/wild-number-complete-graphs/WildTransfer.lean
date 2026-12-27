import WildTransferBounds
import WildTransferLocal
import WildTransferSplit
import WildTransferAssign
import WildTransferOld

/-! # Sixteen starts of score at most 46 through a prescribed root

The checked slot prices apply to every actual productive core. The
per-core transfer inequality therefore holds without an additional
hypothesis. The split need not extend to a solution on the last nine
vertices.
-/

namespace WildFour.Factorization.Rooted
open Finset WildExtensions Transfer

variable {V C : Type*} [DecidableEq V] [Fintype V] [Fintype C]
  (F : Factorization V C) (z : V) (nv : Fintype.card V = 16)

include nv

/-- The transfer input to the double count, for every productive core. -/
theorem productive_transfer (U : Finset V) (size : U.card = 6) (root : z ∈ U)
    (nt : F.NoTriple U) (few : (F.doubles U).card ≤ 2) :
    surplus F z U ≤
      ∑ x ∈ univ \ U, if insert x U ∈ qualifying F z then fee F z (insert x U) x else 0 := by
  classical
  obtain ⟨r,f,a,b,m⟩ := old_model F size root nt few
  obtain ⟨es,ready,unique⟩ := assign m size nt
  refine transfer_of_cheap nv size nt m es (fun x hx => (ready x hx).2.2) unique ?_
  intro x hx cheap
  obtain ⟨ad,acc,_⟩ := ready x hx
  obtain ⟨out,clean⟩ := mem_filter.mp hx
  have ext := (mem_sdiff.mp out).2
  have win := local_win (verified m.standard) ad cheap
  rw [qualifying, mem_filter, mem_powersetCard]
  exact ⟨⟨subset_univ _, by rw [card_insert_of_notMem ext,size]⟩, mem_insert_of_mem root,
    clean, wins_split m ext clean ad acc win⟩

/-- Count starts, with each six-set counted once. -/
theorem sixteen_starts : 16 ≤ (starts F z).card :=
  starts_of_transfer F z nv (productive_transfer F z nv)

/-- The same result on ordinary vertices, with the score and split
requirements displayed explicitly. -/
theorem sixteen_splits :
    ∃ S : Finset (Finset V), 16 ≤ S.card ∧ ∀ U ∈ S, U.card = 6 ∧ z ∉ U ∧
      F.NoTriple (insert z U) ∧
      ∃ A B : Finset V, A.card = 3 ∧ B.card = 3 ∧ Disjoint A B ∧ U = A ∪ B ∧
        (F.doubles (insert z A)).card = 0 ∧ (F.doubles (insert z B)).card = 0 ∧
        36 + ((F.doubles (insert z U)).filter fun c => z ∈ F.ends (insert z U) c).card +
          3 * ((F.doubles (insert z U)).filter fun c =>
            ((F.ends (insert z U) c) ∩ A).card = 2 ∧
            ((F.ends (insert z U) c) ∩ B).card = 2).card ≤ 46 := by
  classical
  refine ⟨starts F z, sixteen_starts F z nv, ?_⟩
  intro U hu
  obtain ⟨T, ht, rfl⟩ := mem_image.mp hu
  rw [qualifying, mem_filter, mem_powersetCard] at ht
  obtain ⟨⟨_, size⟩, root, nt, split⟩ := ht
  rw [insert_erase root, card_erase_of_mem root, size]
  exact ⟨rfl, notMem_erase _ _, nt, split⟩

end WildFour.Factorization.Rooted
