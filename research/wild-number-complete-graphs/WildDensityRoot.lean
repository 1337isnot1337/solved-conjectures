import WildDensitySlots
import WildDensityPlant

/-! # Multiplicities on four-sets containing the root -/

noncomputable section
namespace WildExchange.Double.Density
open Finset WildFour
open scoped Classical

variable {V C : Type*} (F : Factorization V C) (P : Layout V)

def group (i : Block) :=
  insert (P none) ((univ : Finset (Fin 3)).image fun j => P (some (i,j)))

theorem group_size (i : Block) : (group P i).card = 4 := by
  have inj : Function.Injective fun j => P (some (i,j)) := fun _ _ e =>
    congrArg Prod.snd (Option.some.inj (P.injective e))
  unfold group
  rw [card_insert_of_notMem (by simp),card_image_of_injective _ inj]
  rfl

private theorem internal (p : Port) (c : C) (k : frozen F P p c) :
    ∀ x ∈ group P p.1, F.mate c x ∈ group P p.1 := by
  have r : F.mate c (P none) = P (some p) := P.symm_apply_eq.mp k.1
  have e : F.mate c (P (some (left p))) = P (some (right p)) := P.symm_apply_eq.mp k.2
  have mem (q : Port) (eq : q.1 = p.1) : P (some q) ∈ group P p.1 :=
    mem_insert_of_mem (mem_image.mpr ⟨q.2,mem_univ _,by rw [← eq]⟩)
  intro x hx
  rcases mem_insert.mp hx with a|a
  · rw [a,r]
    exact mem p rfl
  obtain ⟨i,_,rfl⟩ := mem_image.mp a
  have split : ∀ q : Port, ∀ j, (q.1,j) = q ∨ (q.1,j) = left q ∨ (q.1,j) = right q :=
    by decide +kernel
  rcases split p i with g|g|g
  · rw [g,← r,F.invol]
    exact mem_insert_self _ _
  · rw [g,e]
    exact mem _ rfl
  rw [g,← e,F.invol]
  exact mem _ rfl

private theorem chosen {i j} (m : j ∈ slots F P i) : ∃ c, frozen F P (i,j) c :=
  (mem_filter.mp m).2

variable [Fintype C]

theorem slots_le (i : Block) : (slots F P i).card ≤ (F.doubles (group P i)).card := by
  let f := fun j => hue F P (i,j)
  have inj : Function.Injective f := by
    intro a b h
    exact congrArg Prod.snd (Option.some.inj (((at_root F P (i,a)).symm.trans
      (congrArg (fun c => step F P c none) h)).trans (at_root F P (i,b))))
  have sub : (slots F P i).image f ⊆ F.doubles (group P i) := by
    intro c hc
    obtain ⟨j,m,rfl⟩ := mem_image.mp hc
    obtain ⟨d,z⟩ := chosen F P m
    have eq : f j = d := (F.edge d _ _ (P.injective.ne (by simp))).mpr (P.symm_apply_eq.mp z.1)
    have e : F.ends (group P i) d = group P i := filter_eq_self.mpr (internal F P (i,j) d z)
    rw [eq]
    exact mem_filter.mpr ⟨mem_univ _,(congrArg Finset.card e).trans (group_size P i)⟩
  rw [← card_image_of_injective (slots F P i) inj]
  exact card_le_card sub

theorem from_root {j : ℕ}
    (cap : ∀ U : Finset V, P none ∈ U → U.card = 4 → (F.doubles U).card ≤ j) :
    limit F P j := by
  intro Q eq i
  exact (slots_le F Q i).trans (cap _ (by rw [← eq]; exact mem_insert_self _ _) (group_size Q i))

end WildExchange.Double.Density
