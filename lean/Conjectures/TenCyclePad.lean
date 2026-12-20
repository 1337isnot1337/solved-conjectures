import Conjectures.TenCycleSubfamily

/-! Extending the point type by an arbitrary number of unused points. -/

namespace DukeErdosRodlTenCycles.Sample
open Finset
open scoped Classical
noncomputable section

variable {Λ P U : Type} {pts : Λ → Finset P} {r D C : ℕ}

def enlarge (pts : Λ → Finset P) (e : P ↪ U) (i : Λ) := (pts i).map e

theorem from_old (e : P ↪ U) {i : Λ} {x : U} (hx : x ∈ enlarge pts e i) :
    ∃ y ∈ pts i, e y = x := mem_map.mp hx

@[simp] theorem old_mem (e : P ↪ U) (i : Λ) (x : P) :
    e x ∈ enlarge pts e i ↔ x ∈ pts i := mem_map' e

@[simp] theorem meet_old (e : P ↪ U) (i j : Λ) :
    Meets (enlarge pts e) i j ↔ Meets pts i j := by
  constructor
  · rintro ⟨x,hx,hx'⟩
    obtain ⟨y,hy,rfl⟩ := from_old e hx
    exact ⟨y,hy,(old_mem _ _ _).mp hx'⟩
  rintro ⟨x,hx,hx'⟩
  exact ⟨e x,(old_mem _ _ _).mpr hx,(old_mem _ _ _).mpr hx'⟩

theorem enlarged (h : LineHyp pts r) (e : P ↪ U) : LineHyp (enlarge pts e) r := by
  refine ⟨fun i => (card_map _).trans (h.card i),?_,?_⟩
  · intro i j x y ne ax ay bx by'
    obtain ⟨a,ha,rfl⟩ := from_old e ax
    obtain ⟨b,hb,rfl⟩ := from_old e ay
    exact h.linear i j a b (ne ∘ congrArg e) ha hb ((old_mem _ _ _).mp bx)
      ((old_mem _ _ _).mp by')
  intro i j k x y z ij jk ik xi xj yj yk zi zk
  obtain ⟨a,ha,rfl⟩ := from_old e xi
  obtain ⟨b,hb,rfl⟩ := from_old e yj
  obtain ⟨c,hc,rfl⟩ := from_old e zi
  simpa only [EmbeddingLike.apply_eq_iff_eq] using
    h.tri i j k a b c ij jk ik ha ((old_mem _ _ _).mp xj) hb ((old_mem _ _ _).mp yk)
      hc ((old_mem _ _ _).mp zk)

variable [Fintype Λ] [Fintype P] [Fintype U] [DecidableEq P] [DecidableEq U]

theorem Sparse.pad (s : Sparse pts r D C) (e : P ↪ U) (hd : 0 < D) (hr : 0 < r) :
    Sparse (enlarge pts e) r D C := by
  refine ⟨enlarged s.toLineHyp e,?_,?_,?_,?_⟩
  · intro x
    by_cases hx : ∃ y, e y = x
    · obtain ⟨a,rfl⟩ := hx
      simpa only [old_mem] using s.degree a
    have h : ∀ i, x ∉ enlarge pts e i := fun i hi => by
      obtain ⟨a,_,ha⟩ := from_old e hi
      exact hx ⟨a,ha⟩
    simp [h]
  · intro x y ne
    rcases (Zset (enlarge pts e) x y).eq_empty_or_nonempty with hz|⟨z,hz⟩
    · rw [hz,card_empty,Nat.cast_zero]
      positivity
    obtain ⟨_,_,i,j,_,hi,_,_,hj⟩ := mem_Zset.mp hz
    obtain ⟨a,_,rfl⟩ := from_old e hi
    obtain ⟨b,_,rfl⟩ := from_old e hj
    have sub : Zset (enlarge pts e) (e a) (e b) ⊆ (Zset pts a b).map e := by
      intro u hu
      obtain ⟨na,nb,L,R,lr,al,ul,ur,br⟩ := mem_Zset.mp hu
      obtain ⟨c,cl,rfl⟩ := from_old e ul
      refine mem_map.mpr ⟨c,mem_Zset.mpr ⟨na ∘ congrArg e,nb ∘ congrArg e,L,R,lr,
        (old_mem _ _ _).mp al,cl,(old_mem _ _ _).mp ur,(old_mem _ _ _).mp br⟩,rfl⟩
    exact lt_of_le_of_lt (Nat.cast_le.mpr ((card_le_card sub).trans_eq (card_map _)))
      (s.routes _ _ (ne ∘ congrArg e))
  · simpa only [meet_old] using s.pair
  simpa only [meet_old] using s.pack

end
end DukeErdosRodlTenCycles.Sample
