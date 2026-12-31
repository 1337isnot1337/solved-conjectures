import WildDensityShape
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Perm

/-!
# Rows isolated by a colour

A mark is an ordered pair of distinct isolated rows. Every move taking
a marked layout to a win must touch both rows. The pair must still be
touched by any two moves giving a win.
-/

noncomputable section
namespace WildExchange.Double.Density
open Finset WildFour
open scoped Classical

variable {V C : Type*} (F : Factorization V C) (Q : Layout V)

def locked := univ.filter fun i => ∃ p : Port, ∃ c, p.1 = i ∧ frozen F Q p c
def number := (locked F Q).card
def marks := (locked F Q).offDiag

theorem locked_iff (i) : i ∈ locked F Q ↔ ∃ p : Port, ∃ c, p.1 = i ∧ frozen F Q p c := by
  simp [locked]

theorem pins {p c} (h : frozen F Q p c) : p.1 ∈ locked F Q :=
  (locked_iff _ _ _).mpr ⟨p,c,rfl,h⟩

variable {F Q} {g : Guard}

theorem marked (m : g ∈ marks F Q) : (zone g).card = 2 ∧ zone g ⊆ locked F Q := by
  obtain ⟨h,k,n⟩ := mem_offDiag.mp m
  exact ⟨card_pair n,insert_subset h (singleton_subset_iff.mpr k)⟩

theorem guard (m : g ∈ marks F Q) : guarded F Q (zone g) := by
  obtain ⟨h,k,n⟩ := mem_offDiag.mp m
  obtain ⟨p,c,r,f⟩ := (locked_iff F Q _).mp h
  obtain ⟨q,d,s,u⟩ := (locked_iff F Q _).mp k
  have diff : p.1 ≠ q.1 := by rw [r,s]; exact n
  refine ⟨p,q,c,d,by simp [zone,r],by simp [zone,s],diff,?_,f,u⟩
  intro e
  subst d
  exact diff (congrArg Prod.fst (Option.some.inj (f.1.symm.trans u.1)))

theorem stay (m : g ∈ marks F Q) {s : Move} (o : outside (zone g) s) :
    g ∈ marks F (change Q s) := by
  have part (i) (h : i ∈ zone g) : i ∈ locked F (change Q s) := by
    obtain ⟨p,c,r,f⟩ := (locked_iff F Q _).mp ((marked m).2 h)
    rw [← r] at h ⊢
    exact pins F _ (preserves F _ f (fun e => o.1 (e ▸ h)) (fun e => o.2 (e ▸ h)))
  exact mem_offDiag.mpr ⟨part _ (by simp [zone]),part _ (by simp [zone]),(mem_offDiag.mp m).2.2⟩

theorem contain (Q : Layout V) (s : Move) :
    locked F Q ⊆ insert s.1.1 (insert s.2.1 (locked F (change Q s))) := by
  intro i h
  obtain ⟨p,c,r,f⟩ := (locked_iff _ _ _).mp h
  rw [← r,mem_insert,mem_insert]
  by_cases x : p.1 = s.1.1
  · exact .inl x
  by_cases y : p.1 = s.2.1
  · exact .inr (.inl y)
  exact .inr (.inr (pins F _ (preserves F _ f x y)))

abbrev Entry (V : Type*) := Layout V × Guard

theorem reverse_bridge (m : g ∈ marks F Q) (hi : number F Q ≤ 4) :
    (bridge (zone g) (locked F Q \ zone g)).card ≤ b (number F Q) := by
  obtain ⟨e,h⟩ := marked m
  exact geometry e (disjoint_left.mpr fun _ a v => (mem_sdiff.mp v).2 a)
    (by simpa [number,e] using (card_sdiff_add_card_eq_card h).symm) hi

variable [Fintype C]

theorem covers {s u : Move} (w : bad F (change (change Q s) u) = ∅) :
    locked F Q ⊆ {s.1.1,s.2.1,u.1.1,u.2.1} := by
  intro i h
  simp only [mem_insert,mem_singleton]
  rcases mem_insert.mp (contain Q s h) with x|x
  · exact .inl x
  rcases mem_insert.mp x with y|y
  · exact .inr (.inl y)
  obtain ⟨p,c,r,f⟩ := (locked_iff _ _ _).mp y
  rw [← r]
  exact .inr (.inr (unavoidable F _ f w))

theorem exactly (m : g ∈ marks F Q) (yes : immediate F Q) :
    locked F Q = zone g := by
  obtain ⟨s,w⟩ := yes
  obtain ⟨x,y,_⟩ := hits F Q _ (guard m) w
  apply Subset.antisymm _ (marked m).2
  intro i h
  obtain ⟨p,c,r,f⟩ := (locked_iff _ _ _).mp h
  rw [← r]
  rcases unavoidable F _ f w with k|k
  · exact k.symm ▸ x
  · exact k.symm ▸ y

theorem struck (m : g ∈ marks F Q) (yes : immediate F Q) (s : Move) :
    locked F (change Q s) \ zone g ⊆ {s.1.1,s.2.1} := by
  intro i h
  obtain ⟨a,b⟩ := mem_sdiff.mp h
  have v := contain _ s a
  rw [undo,exactly m yes,mem_insert,mem_insert] at v
  simp only [mem_insert,mem_singleton]
  exact v.imp_right (fun q => q.resolve_right b)

theorem four {P : Layout V} (atTwo : distance_two F P Q) : number F Q ≤ 4 := by
  obtain ⟨_,_,_,s,u,_,w,_⟩ := atTwo
  have h := card_le_card (covers w)
  exact h.trans ((card_insert_le _ _).trans (Nat.succ_le_succ
    ((card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp))))))

variable [Fintype V] (F) (P : Layout V)

def winning := univ.filter fun Q : Layout V => Q none = P none ∧ bad F Q = ∅
def near := univ.filter fun Q : Layout V => Q none = P none ∧ immediate F Q
def distant := univ.filter fun Q => distance_two F P Q ∧ guarded F Q univ

variable {F P}

theorem at_win (Q) : Q ∈ winning F P ↔ Q none = P none ∧ bad F Q = ∅ := by
  simp [winning]

theorem at_near (Q) : Q ∈ near F P ↔ Q none = P none ∧ immediate F Q := by
  simp [near]

theorem at_two (Q) : Q ∈ distant F P ↔ distance_two F P Q ∧ guarded F Q univ := by
  simp [distant]

theorem tag_two (h : distance_two F P Q) (m : g ∈ marks F Q) : Q ∈ distant F P := by
  obtain ⟨p,q,c,d,_,_,rest⟩ := guard m
  exact (at_two _).mpr ⟨h,p,q,c,d,mem_univ _,mem_univ _,rest⟩

end WildExchange.Double.Density
