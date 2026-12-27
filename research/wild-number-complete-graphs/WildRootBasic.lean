import WildRootDefs

/-! # Face sums and weighted degrees in the rooted links -/

namespace WildFour.Factorization.Rooted
open Finset
variable {V C : Type*} [DecidableEq V]

theorem face_sum {S : Finset V} (k : ℕ) (w : Finset V → Finset V → ℕ) :
    (∑ Q ∈ S.powersetCard (k+1), ∑ T ∈ Q.powersetCard k, w Q T) =
      ∑ T ∈ S.powersetCard k, ∑ a ∈ S \ T, w (insert a T) T := by
  calc
    _ = ∑ Q ∈ S.powersetCard (k+1), ∑ T ∈ S.powersetCard k,
        if T ⊆ Q then w Q T else 0 := by
          refine sum_congr rfl fun Q hQ => ?_
          rw [← sum_filter]
          have eq : (S.powersetCard k).filter (· ⊆ Q) = Q.powersetCard k := by
            ext T
            simp only [mem_filter, mem_powersetCard]
            exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h =>
              ⟨⟨h.1.trans (mem_powersetCard.mp hQ).1,h.2⟩,h.1⟩⟩
          rw [eq]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun T hT => ?_
      obtain ⟨sub, card⟩ := mem_powersetCard.mp hT
      rw [← sum_filter]
      symm
      apply sum_bij (fun a _ => insert a T)
      · intro a ha
        obtain ⟨hin,out⟩ := mem_sdiff.mp ha
        exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset_iff.mpr ⟨hin,sub⟩,
          by rw [card_insert_of_notMem out, card]⟩, subset_insert ..⟩
      · intro a ha b _ eq
        exact (mem_insert.mp (eq ▸ mem_insert_self a T : a ∈ insert b T)).resolve_right
          (mem_sdiff.mp ha).2
      · intro Q hQ
        obtain ⟨hQ,subQ⟩ := mem_filter.mp hQ
        obtain ⟨qs,qc⟩ := mem_powersetCard.mp hQ
        obtain ⟨a,ha,out⟩ := exists_mem_notMem_of_card_lt_card (show T.card < Q.card by omega)
        exact ⟨a, mem_sdiff.mpr ⟨qs ha,out⟩, eq_of_subset_of_card_le
          (insert_subset_iff.mpr ⟨ha,subQ⟩) (by rw [card_insert_of_notMem out]; omega)⟩
      · intros; rfl

variable [Fintype V] [Fintype C] (F : Factorization V C) (z : V)

theorem pool_size (nv : Fintype.card V = 16) : (pool z).card = 15 := by
  rw [pool, card_erase_of_mem (mem_univ _), card_univ, nv]

variable [DecidableEq C]

omit [Fintype V] in
theorem doubles_eq_link {z a b c : V} (sz : ({z,a,b,c} : Finset V).card = 4) :
    (F.doubles {z,a,b,c}).card = F.link z a b c := by
  have sep : z ≠ a ∧ z ≠ b ∧ z ≠ c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
    simp only [card_insert_eq_ite, card_singleton, mem_insert, mem_singleton] at sz
    split_ifs at sz <;> first | contradiction | tauto
  obtain ⟨za,zb,zc,ab,ac,bc⟩ := sep
  have cab := mt (F.colour_inj za zb) ab
  have cac := mt (F.colour_inj za zc) ac
  have cbc := mt (F.colour_inj zb zc) bc
  let S : Finset V := {z,a,b,c}
  have test (d : C) :
      (F.ends S d).card = 4 ↔
      (F.colour z a = d ∧ F.colour b c = d) ∨
      (F.colour z b = d ∧ F.colour a c = d) ∨
      (F.colour z c = d ∧ F.colour a b = d) := by
    have covers : (F.ends S d).card = 4 ↔ ∀ u ∈ S, F.mate d u ∈ S := by
      have : S.card = 4 := sz
      rw [← this, ends, card_filter_eq_iff]
    rw [covers]
    have edge {u v : V} (h : F.colour u v = d) (ne : u ≠ v) :
        F.mate d u = v ∧ F.mate d v = u :=
      ⟨(F.edge d _ _ ne).mp h, (F.edge d _ _ ne.symm).mp ((F.symm _ _).trans h)⟩
    constructor
    · intro all
      have hz := all z (by simp [S])
      have ha := all a (by simp [S])
      have hb := all b (by simp [S])
      have hc := all c (by simp [S])
      simp only [S, mem_insert, mem_singleton] at hz ha hb hc
      have ne := F.ne d
      have rev {u v : V} (e : F.mate d u = v) : F.mate d v = u := by rw [←e, F.invol]
      have inj (u v : V) (e : F.mate d u = F.mate d v) : u = v := F.mate_inj d e
      rw [F.edge d z a za, F.edge d z b zb, F.edge d z c zc,
        F.edge d a b ab, F.edge d a c ac, F.edge d b c bc]
      grind
    rintro (⟨x,y⟩ | ⟨x,y⟩ | ⟨x,y⟩)
    · obtain ⟨x1,x2⟩ := edge x za
      obtain ⟨y1,y2⟩ := edge y bc
      simp [S,x1,x2,y1,y2]
    · obtain ⟨x1,x2⟩ := edge x zb
      obtain ⟨y1,y2⟩ := edge y ac
      simp [S,x1,x2,y1,y2]
    · obtain ⟨x1,x2⟩ := edge x zc
      obtain ⟨y1,y2⟩ := edge y ab
      simp [S,x1,x2,y1,y2]
  change (F.doubles S).card = _
  have entry (d : C) :
      (if (F.ends S d).card = 4 then 1 else 0) =
      (if F.colour z a = d then if F.colour b c = d then 1 else 0 else 0) +
      (if F.colour z b = d then if F.colour a c = d then 1 else 0 else 0) +
      (if F.colour z c = d then if d = F.colour a b then 1 else 0 else 0) := by
    simp only [test]
    split_ifs <;> grind
  rw [doubles, card_filter, link, ite_eq_left ⟨za,zb,zc,ab,ac,bc⟩]
  simp_rw [entry]
  simp only [sum_add_distrib, sum_ite_eq, mem_univ, ↓reduceIte]

theorem wt_eq_link {a b c : V} (h : ({a,b,c} : Finset V) ∈ (pool z).powersetCard 3) :
    wt F z {a,b,c} = F.link z a b c := by
  obtain ⟨sub, card⟩ := mem_powersetCard.mp h
  have out : z ∉ ({a,b,c} : Finset V) := fun hz => notMem_erase z _ (sub hz)
  apply doubles_eq_link
  rw [card_insert_of_notMem out, card]

theorem pair_mass {P : Finset V} (hp : P ∈ (pool z).powersetCard 2) :
    (∑ a ∈ pool z \ P, wt F z (insert a P)) = 3 := by
  obtain ⟨sub, card⟩ := mem_powersetCard.mp hp
  obtain ⟨a,b,ab,rfl⟩ := card_eq_two.mp card
  have za := (mem_erase.mp (sub (mem_insert_self a _))).1.symm
  have zb := (mem_erase.mp (sub (mem_insert_of_mem (mem_singleton_self b)))).1.symm
  rw [← F.link_sum za zb ab]
  calc
    _ = ∑ v ∈ pool z \ ({a,b} : Finset V), F.link z a b v := by
      refine sum_congr rfl fun v hv => ?_
      obtain ⟨vin,out⟩ := mem_sdiff.mp hv
      have ht : ({v,a,b} : Finset V) ∈ (pool z).powersetCard 3 := mem_powersetCard.mpr
        ⟨insert_subset_iff.mpr ⟨vin,sub⟩, by rw [card_insert_of_notMem out, card]⟩
      rw [wt_eq_link F z ht, F.link_swap z v a b, F.link_flip z a v b]
    _ = _ := by
      apply sum_subset (subset_univ _)
      intro v _ out
      simp only [mem_sdiff, pool, mem_erase, mem_univ, and_true, mem_insert,
        mem_singleton] at out
      simp only [link]
      split <;> grind

theorem wt_le {T : Finset V} (ht : T ∈ (pool z).powersetCard 3) : wt F z T ≤ 3 := by
  obtain ⟨a,b,c,_,_,_,rfl⟩ := card_eq_three.mp (mem_powersetCard.mp ht).2
  rw [wt_eq_link F z ht, link]
  split_ifs <;> omega

omit [DecidableEq C] in
theorem nb_symm (x : V) {y a : V} (hy : y ∈ (pool z).erase x) (ha : a ∈ (pool z).erase x) :
    a ∈ nb F z x y ↔ y ∈ nb F z x a := by
  simp only [nb, mem_filter, hy, ha, true_and, pair_comm y a, ne_comm]

theorem nb_le {x y : V} (hx : x ∈ pool z) (hy : y ∈ (pool z).erase x) :
    (nb F z x y).card ≤ 3 := by
  obtain ⟨yx,hy⟩ := mem_erase.mp hy
  have hp : ({x,y} : Finset V) ∈ (pool z).powersetCard 2 :=
    mem_powersetCard.mpr ⟨insert_subset_iff.mpr ⟨hx,singleton_subset_iff.mpr hy⟩,
      card_eq_two.mpr ⟨x,y,yx.symm,rfl⟩⟩
  rw [← pair_mass F z hp]
  have eq : (nb F z x y).card = ∑ _ ∈ nb F z x y, 1 := by simp
  rw [eq]
  calc
    _ ≤ ∑ a ∈ nb F z x y, wt F z (insert a ({x,y} : Finset V)) := by
      apply sum_le_sum
      intro a ha
      rw [insert_comm a x, pair_comm a y]
      exact (mem_filter.mp ha).2.2
    _ ≤ _ := by
      apply sum_le_sum_of_subset
      intro a ha
      obtain ⟨hin,ay,_⟩ := mem_filter.mp ha
      obtain ⟨ax,hin⟩ := mem_erase.mp hin
      exact mem_sdiff.mpr ⟨hin, by simp [ax,ay]⟩

end WildFour.Factorization.Rooted
