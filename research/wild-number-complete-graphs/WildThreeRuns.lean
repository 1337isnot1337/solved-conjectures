import WildThreeBudget
import Mathlib.Data.Finset.Prod

/-!
# Clean seeds in the all-regular case

Fix the first point. For any second point each of the three closures
forbids at most one choice of the last point.
-/

namespace WildFour.Factorization
open Finset
variable {V C : Type*} [DecidableEq V] [Fintype C]
variable {F : Factorization V C} {z a b d : V} {A B D : Finset V}

private def blocked (F : Factorization V C) (z a b : V) : Finset V :=
  {F.mate (F.colour z a) b, F.mate (F.colour z b) a, F.mate (F.colour a b) z}

omit [Fintype C] in
private theorem outside_clean (t : ThreeTeams z A B D)
    (ha : a ∈ A) (hb : b ∈ B) (hd : d ∈ D) (ok : d ∉ blocked F z a b) :
    F.CleanThree z a b d := by
  have bd : b ≠ d := fun eq => disjoint_left.mp t.bd (eq ▸ hb) hd
  have ad : a ≠ d := fun eq => disjoint_left.mp t.ad (eq ▸ ha) hd
  have zd : z ≠ d := fun eq => t.rootD (eq.symm ▸ hd)
  simp only [blocked, mem_insert, mem_singleton] at ok
  exact ⟨fun h => ok (.inl ((F.edge _ _ _ bd).mp h.symm).symm),
    fun h => ok (.inr (.inl ((F.edge _ _ _ ad).mp h.symm).symm)),
    fun h => ok (.inr (.inr ((F.edge _ _ _ zd).mp h).symm))⟩

theorem all_regular_run (t : ThreeTeams z A B D)
    (reg : ∀ c, F.RegularThree z A B D c) : F.ThreeRun z A B D 228096 := by
  classical
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < A.card by rw [t.sizeA]; decide)
  let rows (b : V) := (D \ blocked F z a b).image (fun d => (a,b,d))
  refine ⟨B.biUnion rows, fun _ => 9504, ?_, ?_⟩
  · have sep : (B : Set V).PairwiseDisjoint rows := by
      intro b _ b' _ ne
      refine disjoint_left.mpr ?_
      intro p hp hp'
      obtain ⟨x, _, rfl⟩ := mem_image.mp hp
      obtain ⟨y, _, eq⟩ := mem_image.mp hp'
      exact ne (congrArg (fun p : V × V × V => p.2.1) eq).symm
    rw [sum_const_nat (fun _ _ => rfl : ∀ _ ∈ B.biUnion rows, (9504 : ℕ) = 9504),
      card_biUnion sep]
    suffices enough : 28 ≤ ∑ b ∈ B, (rows b).card by omega
    calc
      28 ≤ ∑ _b ∈ B, 4 := by simp [t.sizeB]
      _ ≤ _ := by
        refine sum_le_sum ?_
        intro b _
        dsimp only [rows]
        rw [card_image_of_injective _ (show Function.Injective (fun d : V => (a,b,d))
            by intro x y h; exact congrArg (fun p : V × V × V => p.2.2) h),
          card_sdiff, t.sizeD]
        have h : (blocked F z a b ∩ D).card ≤ 3 :=
          (card_le_card inter_subset_left).trans (show (blocked F z a b).card ≤ 3 from card_le_three)
        omega
  · intro p hp
    obtain ⟨b, hb, h⟩ := mem_biUnion.mp hp
    obtain ⟨d, hd, rfl⟩ := mem_image.mp h
    obtain ⟨hd, ok⟩ := mem_sdiff.mp hd
    exact ⟨ha, hb, hd, .inl (all_regular_budget t ha hb hd (outside_clean t ha hb hd ok) reg)⟩

end WildFour.Factorization

/-!
## The two directions when m is zero or two

In one direction each seed contains the point missed by the first
exceptional matching. The reverse direction exchanges that condition,
so the two sums count disjoint families.
-/

namespace WildFour.Factorization
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype C]
variable {F : Factorization V C} {z : V} {A B D : Finset V} {e f : C}

private theorem one_rate {m : ℕ} (h : F.TwoHomes z A B D e f)
    (hm : (F.ends A e).card = 2*m) (which : m = 0 ∨ m = 2) :
    ∃ S : Finset (V × V × V), (114048 ≤ ∑ p ∈ S, F.pickRate B e m p.2.1) ∧
      ∀ p ∈ S, p.1 = F.mate e z ∧ p.2.1 ≠ F.mate f z ∧
      p.1 ∈ A ∧ p.2.1 ∈ B ∧ p.2.2 ∈ D ∧ F.ThreePaid z
        (A.erase p.1) (B.erase p.2.1) (D.erase p.2.2) (F.pickRate B e m p.2.1) := by
  have low : m ≤ 2 := by omega
  have give : ∃ S : Finset (V × V × V), (114048 ≤ ∑ p ∈ S, F.pickRate B e m p.2.1) ∧
      ∀ p ∈ S, F.SpecialThree z A B D e f m p.1 p.2.1 p.2.2 := by
    rcases which with rfl|rfl
    · obtain ⟨S, size, good⟩ := h.choices hm low
      refine ⟨S, ?_, good⟩
      change 18 ≤ S.card at size
      rw [sum_const_nat (m := 9504) (fun _ _ => rfl : ∀ p ∈ S, F.pickRate B e 0 p.2.1 = 9504)]
      omega
    · obtain ⟨S, size, good⟩ := h.twice_seeds hm
      refine ⟨S, ?_, good⟩
      simp only [pickRate, ite_true, ← mul_sum]
      omega
  obtain ⟨S, size, good⟩ := give
  refine ⟨S, size, ?_⟩
  intro p hp
  have s := good p hp
  exact ⟨s.ea, s.fb, s.ha, s.hb, s.hd, s.paid h hm low⟩

theorem TwoHomes.directions {m : ℕ} (h : F.TwoHomes z A B D e f)
    (hm : (F.ends A e).card = 2*m) (which : m = 0 ∨ m = 2) :
    F.ThreeRun z A B D 228096 := by
  obtain ⟨S, hs, gs⟩ := one_rate h hm which
  obtain ⟨T, ht, gt⟩ := one_rate h.swap (h.home_symm.symm.trans hm) which
  let turn (p : V × V × V) := (p.2.1, p.1, p.2.2)
  have inj : Function.Injective turn := (show Function.Involutive turn from fun _ => rfl).injective
  let cost (p : V × V × V) := if p.1 = F.mate e z then F.pickRate B e m p.2.1
    else F.pickRate A f m p.1
  have dis : Disjoint S (T.image turn) := by
    refine disjoint_left.mpr ?_
    intro p hp hq
    obtain ⟨q, hmem, rfl⟩ := mem_image.mp hq
    exact (gt q hmem).2.1 (gs (turn q) hp).1
  refine ⟨S ∪ T.image turn, cost, ?_, ?_⟩
  · rw [sum_union dis, sum_image inj.injOn]
    have left : (∑ p ∈ S, cost p) = ∑ p ∈ S, F.pickRate B e m p.2.1 :=
      sum_congr rfl (fun p hp => ite_eq_left (gs p hp).1)
    have right : (∑ q ∈ T, cost (turn q)) = ∑ q ∈ T, F.pickRate A f m q.2.1 :=
      sum_congr rfl (fun q hq => ite_eq_right (gt q hq).2.1)
    rw [left, right]
    omega
  intro p hp
  rcases mem_union.mp hp with hs|ht
  · obtain ⟨ea, _, ha, hb, hd, pr⟩ := gs p hs
    rw [show cost p = F.pickRate B e m p.2.1 from ite_eq_left ea]
    exact ⟨ha, hb, hd, .inl pr⟩
  · obtain ⟨q, hq, rfl⟩ := mem_image.mp ht
    obtain ⟨_, ea, hb, ha, hd, pr⟩ := gt q hq
    rw [show cost (turn q) = F.pickRate A f m q.2.1 from ite_eq_right ea]
    exact ⟨ha, hb, hd, .inr pr⟩

end WildFour.Factorization

/-!
## Clean seeds in a four-by-four grid

Delete the corner at the two distinguished points. Each of the three
remaining full rows and three remaining full columns contains a clean
cell. A cell on the boundary contributes once to this count, and an
interior cell contributes twice.
-/

namespace WildFour.Factorization
open Finset

variable {V C : Type*} [DecidableEq V] (F : Factorization V C)

/-- For three fixed vertices, each of the three potential obstructions
excludes at most one choice of the fourth vertex. -/
private theorem clean_of_four {z a d : V} {P : Finset V} (four : P.card = 4)
    (valid : ∀ b ∈ P, b ≠ z ∧ b ≠ d ∧ b ≠ a) :
    ∃ b ∈ P, F.CleanThree z a b d := by
  let bad := ({F.mate (F.colour z a) d, F.mate (F.colour a d) z,
    F.mate (F.colour z d) a} : Finset V)
  have small : bad.card ≤ 3 := card_le_three
  obtain ⟨b,hb,ok⟩ := exists_mem_notMem_of_card_lt_card (show bad.card < P.card by omega)
  obtain ⟨bz,bd,ba⟩ := valid b hb
  simp only [bad,mem_insert,mem_singleton,not_or] at ok
  refine ⟨b,hb,?_,?_,?_⟩
  · intro eq
    rw [F.symm b d] at eq
    exact ok.1 ((F.edge _ _ _ bd.symm).mp eq.symm).symm
  · exact fun eq => ok.2.1 ((F.edge _ _ _ bz.symm).mp eq).symm
  · exact fun eq => ok.2.2 ((F.edge _ _ _ ba.symm).mp eq.symm).symm

theorem clean_grid {z a₀ b₀ d : V} {X Y : Finset V}
    (sx : X.card = 3) (sy : Y.card = 3) (ax : a₀ ∉ X) (by' : b₀ ∉ Y)
    (az : ∀ a ∈ insert a₀ X, a ≠ z ∧ a ≠ d)
    (bz : ∀ b ∈ insert b₀ Y, b ≠ z ∧ b ≠ d)
    (ab : Disjoint (insert a₀ X) (insert b₀ Y)) :
    ∃ S : Finset (V × V),
      6 ≤ ∑ p ∈ S, (if p.1 = a₀ ∨ p.2 = b₀ then (1 : ℕ) else 2) ∧
      ∀ p ∈ S, p.1 ∈ insert a₀ X ∧ p.2 ∈ insert b₀ Y ∧
        ¬(p.1 = a₀ ∧ p.2 = b₀) ∧ F.CleanThree z p.1 p.2 d := by
  classical
  let S := ((insert a₀ X) ×ˢ (insert b₀ Y)).filter
    (fun p => ¬(p.1 = a₀ ∧ p.2 = b₀) ∧ F.CleanThree z p.1 p.2 d)
  have rows : X ⊆ (S.filter fun p => p.1 ≠ a₀).image Prod.fst := by
    intro a ha
    have am : a ∈ insert a₀ X := mem_insert_of_mem ha
    have an : a ≠ a₀ := fun e => ax (e ▸ ha)
    obtain ⟨b,hb,ok⟩ := F.clean_of_four (z := z) (a := a) (d := d)
      (show (insert b₀ Y).card = 4 by rw [card_insert_of_notMem by',sy])
      (fun b hb => ⟨(bz b hb).1,(bz b hb).2,
        fun e => disjoint_left.mp ab am (e ▸ hb)⟩)
    have mem : (a,b) ∈ S := mem_filter.mpr
      ⟨mem_product.mpr ⟨am,hb⟩,fun eq => an eq.1,ok⟩
    exact mem_image.mpr ⟨(a,b),mem_filter.mpr ⟨mem,an⟩,rfl⟩
  have cols : Y ⊆ (S.filter fun p => p.2 ≠ b₀).image Prod.snd := by
    intro b hb
    have bm : b ∈ insert b₀ Y := mem_insert_of_mem hb
    have bn : b ≠ b₀ := fun e => by' (e ▸ hb)
    obtain ⟨a,ha,ok⟩ := F.clean_of_four (z := z) (a := b) (d := d)
      (show (insert a₀ X).card = 4 by rw [card_insert_of_notMem ax,sx])
      (fun a ha => ⟨(az a ha).1,(az a ha).2,
        fun e => disjoint_left.mp ab (e ▸ ha) bm⟩)
    have mem : (a,b) ∈ S := mem_filter.mpr
      ⟨mem_product.mpr ⟨ha,bm⟩,fun eq => bn eq.2,ok.2.1,ok.1,fun eq => ok.2.2 (eq.trans (F.symm a b))⟩
    exact mem_image.mpr ⟨(a,b),mem_filter.mpr ⟨mem,bn⟩,rfl⟩
  refine ⟨S,?_,?_⟩
  · have r := (card_le_card rows).trans card_image_le
    have c := (card_le_card cols).trans card_image_le
    calc
      6 ≤ (S.filter (fun p => p.1 ≠ a₀)).card + (S.filter (fun p => p.2 ≠ b₀)).card := by omega
      _ = _ := by
        rw [card_filter,card_filter,← sum_add_distrib]
        apply sum_congr rfl
        intro p hp
        have corner := (mem_filter.mp hp).2.1
        by_cases e : p.1 = a₀
        · have ne : p.2 ≠ b₀ := fun h => corner ⟨e,h⟩
          simp [e,ne]
        by_cases f : p.2 = b₀ <;> simp [e,f]
  intro p hp
  obtain ⟨mem,ok⟩ := mem_filter.mp hp
  exact ⟨(mem_product.mp mem).1,(mem_product.mp mem).2,ok⟩

end WildFour.Factorization

/-!
## The weighted seed count when each exceptional home has one pair

For each of the four eligible points d in the last team, the clean
pairs cover three ordinary points of the first team and three of the
second team. A pair covering two ordinary points has the higher rate.
-/

namespace WildFour.Factorization.TwoHomes

open Finset
variable {V C : Type*} [DecidableEq V] [Fintype C]
variable {F : Factorization V C} {z d : V} {A B D : Finset V} {e f : C}

private def gridRate (x y : V) (p : V × V × V) : ℕ :=
  9504 * (if p.1 = x ∨ p.2.1 = y then 1 else 2)

private theorem one_grid (h : F.TwoHomes z A B D e f) (hm : (F.ends A e).card = 2)
    (hd : d ∈ D) (ed : F.mate e d ∈ A) :
    let cost := gridRate (F.mate e z) (F.mate f z)
    ∃ S : Finset (V × V × V), (57024 ≤ ∑ p ∈ S, cost p) ∧ ∀ p ∈ S,
      p.2.2 = d ∧ p.1 ∈ A ∧ p.2.1 ∈ B ∧ p.2.2 ∈ D ∧
      (F.ThreePaid z (A.erase p.1) (B.erase p.2.1) (D.erase p.2.2) (cost p) ∨
        F.ThreePaid z (B.erase p.2.1) (A.erase p.1) (D.erase p.2.2) (cost p)) := by
  let X := (F.between A D e).erase (F.mate e d)
  let Y := (F.between B D f).erase (F.mate f d)
  have subA : insert (F.mate e z) X ⊆ A :=
    insert_subset h.ea ((erase_subset _ _).trans (filter_subset _ _))
  have subB : insert (F.mate f z) Y ⊆ B :=
    insert_subset h.fb ((erase_subset _ _).trans (filter_subset _ _))
  have az : ∀ x ∈ insert (F.mate e z) X, x ≠ z ∧ x ≠ d :=
    fun x hx => ⟨fun eq => h.teams.rootA (eq ▸ subA hx),
      fun eq => disjoint_left.mp h.teams.ad (eq ▸ subA hx) hd⟩
  have bz : ∀ x ∈ insert (F.mate f z) Y, x ≠ z ∧ x ≠ d :=
    fun x hx => ⟨fun eq => h.teams.rootB (eq ▸ subB hx),
      fun eq => disjoint_left.mp h.teams.bd (eq ▸ subB hx) hd⟩
  obtain ⟨sx, sy, ax, by'⟩ := h.ordinary_sizes hm hd ed
  obtain ⟨S, sz, good⟩ := F.clean_grid sx sy ax by' az bz (h.teams.ab.mono subA subB)
  let addD (p : V × V) := (p.1,p.2,d)
  have inj : Function.Injective addD := by
    intro x y eq
    exact congrArg (fun p : V × V × V => (p.1,p.2.1)) eq
  refine ⟨S.image addD, ?_, ?_⟩
  · rw [sum_image inj.injOn]
    simp only [gridRate, addD, ← mul_sum]
    omega
  intro p hp
  obtain ⟨⟨a,b⟩, hs, rfl⟩ := mem_image.mp hp
  obtain ⟨ha,hb,corner,clean⟩ := good (a,b) hs
  dsimp only at ha hb corner clean
  refine ⟨rfl, subA ha, subB hb, hd, ?_⟩
  dsimp only [gridRate, addD]
  by_cases ea : a = F.mate e z
  · have by' := (mem_insert.mp hb).resolve_left (fun he => corner ⟨ea,he⟩)
    rw [ite_eq_left (Or.inl ea)]
    subst a
    exact .inl ((h.ordinary_left hd ed by' clean).paid h hm (by decide))
  have ax' := (mem_insert.mp ha).resolve_left ea
  by_cases fb : b = F.mate f z
  · rw [ite_eq_left (Or.inr fb)]
    subst b
    exact .inr ((h.ordinary_right hd ed ax' clean).paid h.swap
      (h.home_symm.symm.trans hm) (by decide))
  have by' := (mem_insert.mp hb).resolve_left fb
  rw [ite_eq_right (not_or.mpr ⟨ea,fb⟩)]
  exact .inl (h.ordinary_paid hm hd ed ax' by' clean)

theorem middle (h : F.TwoHomes z A B D e f) (hm : (F.ends A e).card = 2) :
    F.ThreeRun z A B D 228096 := by
  let T := F.between D A e
  have size : T.card = 4 := (F.between_symm _ _ _).trans (h.sizes (m := 1) hm).2.2.1
  have give (d : V) (hd : d ∈ T) :=
    h.one_grid hm (mem_filter.mp hd).1 (mem_filter.mp hd).2
  choose! S bound good using give
  have sep : (T : Set V).PairwiseDisjoint S := by
    intro d hd d' hd' ne
    exact disjoint_left.mpr (fun p hp hp' =>
      ne ((good d hd p hp).1.symm.trans (good d' hd' p hp').1))
  refine ⟨T.biUnion S, gridRate (F.mate e z) (F.mate f z), ?_, ?_⟩
  · rw [sum_biUnion sep]
    calc
      228096 = ∑ _d ∈ T, 57024 := by simp [size]
      _ ≤ _ := sum_le_sum bound
  intro p hp
  obtain ⟨d, hd, hmem⟩ := mem_biUnion.mp hp
  exact (good d hd p hmem).2

end WildFour.Factorization.TwoHomes
