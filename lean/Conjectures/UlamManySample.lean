import Conjectures.UlamManyHost
import Conjectures.UlamSubsetBound

namespace Ulam
open Finset Function Filter
open scoped Classical
noncomputable section

variable {V X Y I : Type} {a n k m : ℕ}

namespace Examples
open Real
variable {M u S L : ℕ}

theorem many_sample (S : Finset (Fin n)) (B : System (Fin n))
    (tr : Triple B) (size : B.card = m) (supp : ∀ e ∈ B, e ⊆ S)
    (hk : 0 < k) (hu : 0 < u) (ht : 0 < n.choose 3) (hm : 2*m ≤ n.choose 3)
    (space : (n:ℝ)^(S.card*k) < exp u)
    (mean : 9*(m:ℝ)*(2*m/(n.choose 3:ℝ))^k ≤ u) :
    ∃ H : Fin (k+1) → System (Fin n), Inputs H m ∧ ∀ F, Piece H F → F.card ≤ u := by
  obtain ⟨lift,ex⟩ := extend_map S
  let J := (univ : Finset (Maps k S))
  let T := (univ : Finset (Fin n)).powersetCard 3
  have t : T.card = n.choose 3 := by rw [card_powersetCard,card_univ,Fintype.card_fin]
  let f (j : Maps k S) (i : Fin k) (e : Finset (Fin n)) :=
    e.map (lift (j i)).toEmbedding
  have maps (j : Maps k S) (_ : j ∈ J) (i : Fin k) :
      Set.MapsTo (f j i) ↑B ↑T ∧ Set.InjOn (f j i) ↑B := by
    refine ⟨?_,(Finset.map_injective (lift (j i)).toEmbedding).injOn⟩
    intro e he
    exact mem_powersetCard.mpr ⟨subset_univ _,by unfold f; rw [card_map,tr e he]⟩
  have sp : (J.card:ℝ) < exp u := by
    refine lt_of_le_of_lt ?_ space
    have count := maps_count (k := k) S
    rw [Fintype.card_fin] at count
    rw [show J = univ from rfl,card_univ]
    exact_mod_cast count
  obtain ⟨A,a,b⟩ := sparse_sample T J (fun _ => B) f hk hu (by rwa [t]) (by rwa [t])
    (fun _ _ => size.le) maps sp (by rwa [t])
  let H : Fin (k+1) → System (Fin n) := Fin.cons B A
  have ok : Inputs H m := by
    intro i
    refine Fin.cases ?_ ?_ i
    · exact ⟨tr,size⟩
    · intro j
      rw [show H j.succ = A j by simp [H]]
      exact ⟨fun _ he => (mem_powersetCard.mp ((a j).1 he)).2,(a j).2⟩
  refine ⟨H,ok,?_⟩
  intro F hF
  choose p hp using hF
  let g := fun e : Finset (Fin n) => e.map (p 0).toEmbedding
  have sub : F.image g ⊆ B := image_subset_iff.mpr (hp 0)
  let j : Maps k S := fun i =>
    ⟨fun v => p i.succ ((p 0).symm v.val),
      (p i.succ).injective.comp ((p 0).symm.injective.comp Subtype.val_injective)⟩
  have match' (i : Fin k) (e) (he : e ∈ F) :
      f j i (g e) = e.map (p i.succ).toEmbedding := by
    unfold f g
    rw [Finset.map_map,Finset.map_eq_image,Finset.map_eq_image]
    apply image_congr
    intro v hv
    have vs : p 0 v ∈ S := supp _ (hp 0 e he) (mem_map_of_mem _ hv)
    exact (ex (j i) ⟨p 0 v,vs⟩).trans (congrArg (p i.succ) ((p 0).symm_apply_apply v))
  have w : (F.image g).card ≤ u := by
    refine b j (mem_univ _) _ sub fun i => image_subset_iff.mpr ?_
    intro e he
    obtain ⟨v,hv,rfl⟩ := mem_image.mp he
    rw [match' i _ hv]
    simpa only [H,Fin.cons_succ] using hp i.succ v hv
  rw [card_image_of_injective _ (Finset.map_injective (p 0).toEmbedding)] at w
  exact w

end Examples
end
end Ulam
