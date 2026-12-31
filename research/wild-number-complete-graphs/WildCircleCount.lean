import WildCircleMoves

/-!
# Two wins around a common layout

Drop the last outcome when a regular colour is present.
-/

namespace WildExchange.Cyclic
open WildFour Finset

set_option maxRecDepth 5000
variable {C : Type*} [Fintype C] (F : Factorization Point C)

private noncomputable def wins (g : Action) : Finset (Fin 5) := by
  classical
  exact univ.filter fun i => bad F ((outcome i).trans (relabel g)) = ∅

private noncomputable def risks (s : Bool) (c : C) : Finset (Action × Fin 5) := by
  classical
  exact univ.filter fun p => p.2 ∈ options s ∧ Fails F ((outcome p.2).trans (relabel p.1)) c

omit [Fintype C] in
private theorem mem_risk (s : Bool) (c : C) (g : Action) (i : Fin 5) :
    (g,i) ∈ risks F s c ↔ i ∈ options s ∧ Fails F ((outcome i).trans (relabel g)) c := by
  classical
  simp [risks]

omit [Fintype C] in
private theorem limit (c : C) (s : Bool) (ok : allowed (F.mate c))
    (reg : (∃ h, regular (F.mate c) h) → s = false) :
    (risks F s c).card ≤ if s then 33 else 30 := by
  rcases ok with ⟨h,r⟩ | ⟨a,b,z,ne,e⟩
  · have eq : risks F s c = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro ⟨g,i⟩ hg
      obtain ⟨inside,fail⟩ := (mem_risk F s c g i).mp hg
      rw [reg ⟨h,r⟩] at inside
      have valid : i ≠ 4 := (mem_erase.mp inside).1
      exact regular_ok F c (outcome i) (relabel g) (resident i valid) (regular_pull r g) fail
    simp [eq]
  let bucket := fun i => (holes i).image (Prod.mk i)
  have ub : ((options s).biUnion bucket).card ≤ (if s then 33 else 30) := calc
    _ ≤ ∑ i ∈ options s, (bucket i).card := card_biUnion_le
    _ ≤ ∑ i ∈ options s, (holes i).card := sum_le_sum fun _ _ => card_image_le
    _ = _ := losses s
  refine le_trans ?_ ub
  refine card_le_card_of_injOn (fun p => (p.2,params a b z p.1)) ?_ ?_
  · rintro ⟨g,i⟩ hg
    obtain ⟨hi,shut⟩ := (mem_risk F s c g i).mp hg
    have fail := (mapTest_iff F c (outcome i) (relabel g)).mpr shut
    rw [e,split_pull] at fail
    exact mem_biUnion.mpr ⟨i,hi,mem_image.mpr
      ⟨params a b z g,(missed_iff i _ _ _ ((row g).symm.injective.ne ne)).mp fail,rfl⟩⟩
  intro u _ v _ he
  exact Prod.ext (unique_params ne z (Prod.mk.inj he).2) (Prod.mk.inj he).1
private theorem many (ok : fits F) (s : Bool) (X : Finset C)
    (outside : ∀ c ∉ X, s = false ∧ ∃ h, regular (F.mate c) h)
    (reg : ∀ c, (∃ h, regular (F.mate c) h) → s = false)
    (room : X.card * (if s then 33 else 30) + 330 < 330*(if s then 5 else 4)) :
    ∃ g, 1 < (wins F g).card := by
  classical
  let U := X.biUnion (risks F s)
  have lostCount : U.card ≤ X.card*(if s then 33 else 30) := calc
    _ ≤ ∑ c ∈ X, (risks F s c).card := card_biUnion_le
    _ ≤ ∑ _c ∈ X, (if s then 33 else 30) := sum_le_sum fun c _ => limit F c s (ok c) (reg c)
    _ = _ := by simp
  let pairs := (univ : Finset Action) ×ˢ options s
  let winners := fun g => (wins F g).image (Prod.mk g)
  have cover : pairs ⊆ U ∪ univ.biUnion winners := by
    rintro ⟨g,i⟩ hw
    have valid := (mem_product.mp hw).2
    apply mem_union.mpr
    by_cases h : (g,i) ∈ U
    · exact Or.inl h
    right
    refine mem_biUnion.mpr ⟨g,mem_univ _,mem_image.mpr ⟨i,?_,rfl⟩⟩
    refine mem_filter.mpr ⟨mem_univ _,eq_empty_of_forall_notMem ?_⟩
    intro c hc
    have fail := (mem_bad F ((outcome i).trans (relabel g)) c).mp hc
    by_cases inside : c ∈ X
    · exact h (mem_biUnion.mpr ⟨c,inside,(mem_risk F s c g i).mpr ⟨valid,fail⟩⟩)
    obtain ⟨e,h',r⟩ := outside c inside
    rw [e] at valid
    exact regular_ok F c (outcome i) (relabel g) (resident i (mem_erase.mp valid).1)
      (regular_pull (h := h') r g) fail
  by_contra! small
  have top : (univ.biUnion winners).card ≤ 330 := calc
    _ ≤ ∑ g, (winners g).card := card_biUnion_le
    _ ≤ ∑ _g : Action, 1 := sum_le_sum fun g _ => card_image_le.trans (small g)
    _ = _ := by simp [Action,Block,Layer]
  have size : pairs.card = 330*(if s then 5 else 4) := by
    simp [pairs,option_count,Action,Block,Layer]
  exact room.not_ge (size.symm.le.trans ((card_le_card cover).trans
    ((card_union_le _ _).trans (Nat.add_le_add lostCount top))))

theorem winners (nc : Fintype.card C = 33) (ok : fits F) :
    ∃ (g : Action) (i j : Fin 5), i < j ∧
      bad F ((outcome i).trans (relabel g)) = ∅ ∧
      bad F ((outcome j).trans (relabel g)) = ∅ := by
  classical
  have large : ∃ g, 1 < (wins F g).card := by
    by_cases r : ∃ c h, regular (F.mate c) h
    · obtain ⟨c,h,r⟩ := r
      refine many F ok false (univ.erase c) ?_ (by simp) (by simp [card_erase_of_mem,nc])
      intro d hd
      have : d = c := by simpa using hd
      subst d
      exact ⟨rfl,h,r⟩
    exact many F ok true univ (by simp)
      (fun c h => (r ⟨c,h⟩).elim) (by simp [nc])
  obtain ⟨g,hg⟩ := large
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp hg
  have wi := (mem_filter.mp hi).2
  have wj := (mem_filter.mp hj).2
  rcases lt_or_gt_of_ne ne with h|h
  · exact ⟨g,i,j,h,wi,wj⟩
  exact ⟨g,j,i,h,wj,wi⟩
end WildExchange.Cyclic
