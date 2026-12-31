import WildDensitySlots
import WildDensityPressure

/-!
# Sending at least 324 ordered records out of each win
-/

noncomputable section
namespace WildExchange.Double.Density
attribute [local irreducible] arrows
open Finset WildFour
open scoped Classical

variable {V C : Type*} [Fintype C] (F : Factorization V C)

def incoming (w : Entry V) :=
  ((slots F w.1 w.2.1 ×ˢ slots F w.1 w.2.2) ×ˢ bridge (zone w.2) (locked F w.1 \ zone w.2))

def previous (w : Entry V) (r : (Fin 3 × Fin 3) × Port × Port) :=
  let s : Move := ((w.2.1,r.1.1),r.2.1)
  let u : Move := ((w.2.2,r.1.2),r.2.2)
  (change (change w.1 u) s,s.1,u.1)

variable {F} {Q : Layout V} {g : Guard}

omit [Fintype C] in
theorem cost (m : g ∈ marks F Q) (hi : number F Q ≤ 4)
    {P : Layout V} {h : ℕ} (cap : limit F P h) (root : Q none = P none) :
    (incoming F (Q,g)).card ≤ h*h * b (number F Q) := by
  rw [incoming,card_product,card_product]
  exact Nat.mul_le_mul (Nat.mul_le_mul (cap _ root _) (cap _ root _)) (reverse_bridge m hi)

private theorem extra {s u : Move} (sep : separated s u)
    (won : bad F (change (change Q u) s) = ∅) :
    let H := zone (s.1.1,u.1.1)
    (s.2,u.2) ∈ bridge H (locked F Q \ H) := by
  intro H
  obtain ⟨a,c,d,e,f,h⟩ := sep
  rw [bridge_iff]
  refine ⟨by simp [H,zone,a.symm,f],by simp [H,zone,c.symm,e.symm],h,?_⟩
  intro i hi
  obtain ⟨m,n⟩ := mem_sdiff.mp hi
  have w := covers won m
  simp only [H,zone,mem_insert,mem_singleton] at n w ⊢
  tauto

private theorem pull_in (W : Layout V) (won : bad F W = ∅) (p : Port) :
    frozen F (change W (p,target F W p)) p (label F W p) := by
  let s : Move := (p,target F W p)
  let R := change W s
  have keep (q : Port) (eq : q.1 = p.1) (d : q ≠ p) :
      R (some q) = W (some q) := by
    have ne : q ≠ target F W p := fun e =>
      away F W won p ((congrArg Prod.fst e.symm).trans eq)
    simp [R,s,change,Equiv.swap_apply_def,d,ne]
  have at_p : R (some p) = W (some (target F W p)) := by simp [R,change,s]
  constructor
  · apply R.symm_apply_eq.mpr
    rw [change_root,at_p]
    exact W.symm_apply_eq.mp (target_eq F W p)
  apply R.symm_apply_eq.mpr
  rw [keep (left p) rfl ((by decide +kernel : ∀ i, left i ≠ i) p),
      keep (right p) rfl ((by decide +kernel : ∀ i, right i ≠ i) p)]
  exact W.symm_apply_eq.mp (edge F W p)

variable [Fintype V] {P : Layout V}

theorem send (W : Layout V) (h : W ∈ winning F P) (e : Port × Port)
    (he : e ∈ arrows (target F W)) :
    ∃ w ∈ band (near F P) (marks F) ∪ band (distant F P) (marks F),
      ∃ r ∈ incoming F w, previous w r = (W,e) := by
  obtain ⟨r,won⟩ := (at_win W).mp h
  obtain ⟨i,j⟩ := e
  let f := target F W
  let s : Move := (i,f i)
  let u : Move := (j,f j)
  let R := change (change W s) u
  let g := (s.1.1,u.1.1)
  have sep : separated s u := arrows_sep f (away F W won) he
  have mi : frozen F R s.1 (label F W i) :=
    preserves F _ (s := u) (pull_in W won i) sep.2.2.1 sep.2.2.2.1
  have mj : frozen F R u.1 (label F W j) := by
    have eq : R = change (change W u) s := commute W _ _ sep
    rw [eq]
    exact preserves F _ (s := s) (pull_in W won j)
      sep.2.2.1.symm sep.2.2.2.2.1.symm
  have m : g ∈ marks F R := mem_offDiag.mpr ⟨pins _ _ mi,pins _ _ mj,sep.2.2.1⟩
  have back : change (change R u) s = W :=
    (congrArg (fun L => change L s) (undo (change W s) u)).trans (undo W s)
  have root : R none = P none := (change_root _ u).trans ((change_root _ s).trans r)
  refine ⟨(R,g),?_,((s.1.2,u.1.2),s.2,u.2),mem_product.mpr
    ⟨mem_product.mpr ⟨slot _ _ mi,slot _ _ mj⟩,?_⟩,?_⟩
  · by_cases yes : immediate F R
    · exact mem_union_left _ (member.mpr ⟨(at_near _).mpr ⟨root,yes⟩,m⟩)
    have rev : separated u s := by
      obtain ⟨a,b,c,d,e,f⟩ := sep
      exact ⟨b,a,c.symm,e.symm,d.symm,f.symm⟩
    have z : distance_two F P R := ⟨root,guard_bad F R _ (guard m),yes,u,s,rev,
      by rw [back,won],commute R u s rev⟩
    exact mem_union_right _ (member.mpr ⟨tag_two z m,m⟩)
  · exact extra sep (by rw [back,won])
  · exact congrArg (fun L => (L,i,j)) back

theorem first_bound (F : Factorization V C) (P : Layout V) {h : ℕ}
    (cap : limit F P h) :
    324 * (winning F P).card ≤
      h*h*648 * (band (near F P) (marks F)).card +
        ∑ Q ∈ distant F P, (marks F Q).card * (h*h*b (number F Q)) := by
  let L := band (near F P) (marks F)
  let R := band (distant F P) (marks F)
  let out := fun W => arrows (target F W)
  let f := fun w => (incoming F w).card
  have start : 324 * (winning F P).card ≤ ∑ W ∈ winning F P, (out W).card := by
    rw [Nat.mul_comm,← Nat.nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun W hw => ?_
    have w := ((at_win _).mp hw).2
    exact many (away F W w) (target_limited w)
  have a : ∑ w ∈ L, f w ≤ h*h*648*L.card := by
    rw [Nat.mul_comm,← Nat.nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    rintro ⟨Q,g⟩ h
    obtain ⟨k,m⟩ := member.mp h
    have e : number F Q = 2 := by
      rw [number,exactly m ((at_near _).mp k).2,(marked m).1]
    have u := cost m (by omega) cap ((at_near _).mp k).1
    rw [e] at u
    exact u
  have d : ∑ w ∈ R, f w ≤ ∑ Q ∈ distant F P, (marks F Q).card * (h*h*b (number F Q)) := by
    rw [← band_sum (distant F P) (marks F) (fun Q => h*h*b (number F Q))]
    apply sum_le_sum
    rintro ⟨Q,g⟩ h
    obtain ⟨k,m⟩ := member.mp h
    exact cost m (four ((at_two _).mp k).1) cap ((at_two _).mp k).1.1
  refine start.trans ((flow (winning F P) (L ∪ R) out (incoming F) previous send).trans ?_)
  have eq := sum_union_inter (s₁ := L) (s₂ := R) (f := f)
  exact (Nat.le_add_right _ _).trans (eq.trans_le (Nat.add_le_add a d))

end WildExchange.Double.Density
