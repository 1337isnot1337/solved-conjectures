import WildRepairSupply

/-! # The extra changes cannot imitate another original exchange -/

namespace WildExchange.Double
attribute [local irreducible] independent
open Finset WildFour

variable {V C : Type*} {F : Factorization V C} {P : Layout V}
variable {f : Port → Port} {A : Finset Block} {e : Token × Token}

theorem mix_reverse {Q : Layout V} {i j} (h : mix P Q i j) : mix P Q j i := by
  obtain ⟨a,b,ha,hb,eq⟩ := h
  exact ⟨b,a,hb,ha,Eq.symm eq⟩

theorem still_clean {Q : Layout V} {s} (h : clean P Q f e)
    (o : outside (area e) s) : clean P (change Q s) f e := by
  intro p hp
  have no : ¬block s p.1 :=
    fun r => r.elim (fun a => o.1 (a ▸ hp)) (fun a => o.2 (a ▸ hp))
  exact (fixed_after _ _ p no).trans (h p hp)

theorem initial_read (far : Far f) (h : e ∈ independent f) : reads P (start P f e) f e := by
  apply reads_of _ _ far h (fun _ _ => rfl)
  intro z _ test free
  exact altered _ _ test (before P h (free _ (Or.inl rfl)))

namespace Spare
variable (D : Spare F P A) (R Q : Layout V)

def group :=
  mix P Q D.w.1 D.p.1 ∧ mix P Q D.y.1 D.p.1 ∧
  ∀ i, i ∉ A → i ≠ D.p.1 → ¬rests P Q i → mix P Q i D.p.1

private theorem joined {a b} {i} (s : ∃ q : Port, q.1 = i ∧ Q (some q) = P (some q))
    (r : a.1 = i) (m : Q (some a) = P (some b)) :
    mix P Q i b.1 := by
  obtain ⟨q,h,e⟩ := s
  refine ⟨q,b,h,rfl,?_⟩
  unfold relative together
  rw [← e,← m,Q.symm_apply_apply,Q.symm_apply_apply]
  exact congrArg some (h.trans r.symm)

theorem group_two (ok : ready P R A) : D.group (D.two R) := by
  have join (i) (hi : i ∉ A) (diff : i ≠ D.p.1) :
      ∃ q : Port, q.1 = i ∧ D.two R (some q) = P (some q) := by
    obtain ⟨q,h,s,_⟩ := D.survivors R ok i hi diff
    exact ⟨q,h,s⟩
  have w : mix P (D.two R) D.w.1 D.p.1 :=
    joined _ (join _ D.fw D.pw.symm) rfl (D.donor_w R ok).1
  have y : mix P (D.two R) D.y.1 D.p.1 :=
    joined _ (b := left D.p) (join _ D.fy D.py.symm) rfl (D.donor_y R ok).1
  refine ⟨w,y,fun i hi diff bad => ?_⟩
  by_cases a : i = D.w.1
  · exact a.symm ▸ w
  by_cases b : i = D.y.1
  · exact b.symm ▸ y
  exfalso
  apply bad
  intro p hp
  subst i
  have no : ¬block D.second p.1 := not_or.mpr ⟨b,diff⟩
  exact (fixed_after _ _ p no).trans (D.first_static R ok hi (not_or.mpr ⟨a,diff⟩) p rfl)

theorem group_three (ok : ready P R A) : D.group (D.three R) := by
  have join (i) (hi : i ∉ A) (diff : i ≠ D.p.1) :
      ∃ q : Port, q.1 = i ∧ D.three R (some q) = P (some q) := by
    obtain ⟨q,h,_,s⟩ := D.survivors R ok i hi diff
    exact ⟨q,h,s⟩
  have w : mix P (D.three R) D.w.1 D.p.1 :=
    joined _ (join _ D.fw D.pw.symm) rfl (D.donor_w R ok).2
  have y : mix P (D.three R) D.y.1 D.p.1 :=
    joined _ (b := left D.p) (join _ D.fy D.py.symm) rfl (D.donor_y R ok).2
  refine ⟨w,y,fun i hi diff bad => ?_⟩
  by_cases a : i = D.w.1
  · exact a.symm ▸ w
  by_cases b : i = D.y.1
  · exact b.symm ▸ y
  by_cases c : i = D.z.1
  · subst i
    exact joined _ (b := right D.p) (join _ D.fz diff) rfl (D.donor_z R ok)
  exfalso
  apply bad
  intro p hp
  subst i
  have no : ¬block D.second p.1 := not_or.mpr ⟨b,diff⟩
  have no' : ¬block D.last p.1 := not_or.mpr ⟨c,diff⟩
  exact (fixed_after _ _ p no').trans ((fixed_after _ _ p no).trans
    (D.first_static R ok hi (not_or.mpr ⟨a,diff⟩) p rfl))
theorem unpaired (grp : D.group Q) {s} (rel : Witness P Q s)
    (off : s.1.1 ∉ A) : False := by
  have p : block s D.p.1 := by
    by_cases h : s.1.1 = D.p.1
    · exact Or.inl h.symm
    exact closed P Q rel (grp.2.2 _ off h (altered _ _ rel)) (Or.inl rfl)
  have w := closed P Q rel (mix_reverse grp.1) p
  have y := closed P Q rel (mix_reverse grp.2.1) p
  have a := D.wy
  have b := D.pw
  have c := D.py
  unfold block at w y p
  grind

variable [Fintype C]

theorem read_first (D : Spare F P (area e)) (won : bad F P = ∅)
    (h : e ∈ independent (target F P)) :
    reads P (D.one (start P (target F P) e)) (target F P) e := by
  let S := start P (target F P) e
  have stay : clean P S (target F P) e := fun _ _ => rfl
  refine reads_of _ _ (away F P won) h (still_clean stay D.out1) ?_
  intro z hz rel off
  have ok : ready P S (area e) := fun _ free => before P h free
  by_cases first : block D.first (act (target F P) z).1.1
  · have eq := unique_key P (D.one S) rel (holds P _ (D.one_placed S ok))
      _ (Or.inl rfl) first
    apply D.safe
    change key D.first ∈ moves (target F P)
    rw [← eq,act_key hz]
    exact hz
  exact altered _ _ rel (D.first_static S ok (off _ (Or.inl rfl)) first)

theorem read_rest (D : Spare F P (area e)) (won : bad F P = ∅)
    (h : e ∈ independent (target F P)) :
    let S := start P (target F P) e
    reads P (D.two S) (target F P) e ∧ reads P (D.three S) (target F P) e := by
  intro S
  have ok : ready P S (area e) := fun _ free => before P h free
  have stay : clean P S (target F P) e := fun _ _ => rfl
  have step2 := still_clean (still_clean stay D.out1) D.out2
  constructor
  · exact reads_of _ _ (away F P won) h step2
      (fun _ _ rel off => D.unpaired _ (D.group_two S ok) rel (off _ (Or.inl rfl)))
  exact reads_of _ _ (away F P won) h (still_clean step2 D.out3)
    (fun _ _ rel off => D.unpaired _ (D.group_three S ok) rel (off _ (Or.inl rfl)))

end Spare

end WildExchange.Double

/-!
# At least one hundred distinct starts at distance exactly two

Given any win at a prescribed root, there are at least one hundred
different partitions with no winning single exchange. Each has two
exchanges on four different triples, winning in either order. The
final win can differ from the given one.
-/

namespace WildExchange.Double
attribute [local irreducible] independent
open WildFour Finset

variable {V C : Type*} [Fintype C] (F : Factorization V C) (P : Layout V)

private theorem get_start (won : bad F P = ∅) {e} (h : e ∈ independent (target F P)) :
    ∃ Q, distance_two F P Q ∧ guarded F Q (area e) ∧ reads P Q (target F P) e := by
  let R := start P (target F P) e
  have orig : guarded F R (area e) := start_guard F P won h
  by_cases now : immediate F R
  case neg =>
    exact ⟨R,already F P won h now,orig,initial_read (away F P won) h⟩
  obtain ⟨D⟩ := supply F P _ (size_area (away F P won) h) won
  have root : R none = P none := by simp [R,start,change_root]
  have root1 : D.one R none = P none := (change_root _ _).trans root
  have root2 : D.two R none = P none := (change_root _ _).trans root1
  have g1 := keep_guard F R _ orig D.out1
  have g2 := keep_guard F _ _ g1 D.out2
  have g3 := keep_guard F _ _ g2 D.out3
  have showRest := D.read_rest won h
  by_cases first : immediate F (D.one R)
  case neg =>
    exact ⟨D.one R,transition F P R _ root orig D.out1 D.pw.symm now first,
      g1,D.read_first won h⟩
  by_cases second : immediate F (D.two R)
  case neg =>
    exact ⟨D.two R,transition F P (D.one R) _ root1 g1 D.out2 D.py.symm first second,
      g2,showRest.1⟩
  have keep : Spare.ready P R (area e) := fun _ a => before P h a
  have no := blocked F (D.three R) _ g3 D.fp (D.third_closed R root keep)
  exact ⟨D.three R,transition F P (D.two R) _ root2 g2 D.out3 D.pz.symm second no,
    g3,showRest.2⟩

private theorem swapped_count {Z : Type*} [DecidableEq Z]
    (S : Finset (Token × Token)) (g : Token × Token → Z)
    (bound : ∀ x ∈ S, ∀ y ∈ S, g x = g y → x = y ∨ x = y.swap) :
    S.card ≤ (S.image g).card*2 := by
  have cover : S ⊆ (S.image g).biUnion (fun a => S.filter fun x => g x = a) := by
    intro x hx
    exact mem_biUnion.mpr ⟨g x,mem_image_of_mem _ hx,mem_filter.mpr ⟨hx,rfl⟩⟩
  have small (a) (ha : a ∈ S.image g) : (S.filter fun x => g x = a).card ≤ 2 := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ha
    have sub : (S.filter fun x => g x = g y) ⊆ {y,y.swap} := by
      intro x hx
      obtain ⟨h,e⟩ := mem_filter.mp hx
      exact mem_insert.mpr ((bound x h y hy e).imp_right mem_singleton.mpr)
    exact (card_le_card sub).trans ((card_insert_le _ _).trans (by simp))
  have upper := (card_le_card cover).trans (card_biUnion_le.trans (sum_le_sum small))
  rw [sum_const,Nat.nsmul_eq_mul] at upper
  exact upper
open scoped Classical in
theorem one_hundred (won : bad F P = ∅) :
    ∃ L : Finset (Layout V), 100 ≤ (L.image together).card ∧ ∀ Q ∈ L, square F P Q := by
  classical
  let S := independent (target F P)
  let R := start P (target F P)
  have far := away F P won
  refine ⟨S.image R,?_,?_⟩
  · have lim := swapped_count S (together ∘ R) fun x hx y hy eq =>
      read_recover P _ hx hy (initial_read far hx) (initial_read far hy) eq
    rw [image_image]
    have lo : 200 ≤ S.card := ordered_repairs far (target_limited won)
    omega
  intro Q h
  obtain ⟨e,he,rfl⟩ := mem_image.mp h
  exact repairs F P won he

open scoped Classical in
theorem at_distance_two (won : bad F P = ∅) :
    ∃ L : Finset (Layout V), 100 ≤ (L.image together).card ∧
      ∀ Q ∈ L, distance_two F P Q ∧ guarded F Q univ := by
  classical
  let S := independent (target F P)
  have selected (e : Token × Token) : ∃ Q, e ∈ S →
      distance_two F P Q ∧ guarded F Q (area e) ∧ reads P Q (target F P) e := by
    by_cases h : e ∈ S
    · obtain ⟨Q,a⟩ := get_start F P won h
      exact ⟨Q,fun _ => a⟩
    exact ⟨P,fun he => (h he).elim⟩
  choose L spec using selected
  refine ⟨S.image L,?_,?_⟩
  · have lim := swapped_count S (together ∘ L) fun x hx y hy eq =>
      read_recover P _ hx hy (spec x hx).2.2 (spec y hy).2.2 eq
    rw [image_image]
    have lo : 200 ≤ S.card := ordered_repairs (away F P won) (target_limited won)
    omega
  intro Q h
  obtain ⟨e,he,rfl⟩ := mem_image.mp h
  obtain ⟨atTwo,⟨p,q,c,d,_,_,rest⟩,_⟩ := spec e he
  exact ⟨atTwo,p,q,c,d,mem_univ _,mem_univ _,rest⟩

end WildExchange.Double
