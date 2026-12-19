module

public import Conjectures.MajorityRegular.ProfileOrder

/-!
# The paired bound for a common set of 76 positions
-/

@[expose] public section

namespace RegularMajority.Paired.Counts
open Finset Equiv
open scoped Classical
noncomputable section

variable {X Ω : Type*} [Fintype X] [Fintype Ω] {H : Model X Ω}
  {f : Profile} {D : Finset X}

abbrev Mask (X : Type*) := Label → Finset X
def support (d : Draw X) (a : Label) := univ.filter (fun x => d x = a)
def fill (d : Draw X) (Q : Mask X) (a : Label) := support d a \ Q a
def lives (H : Model X Ω) (Q : Mask X) (d : Draw X) (u : Ω) := ∀ a, H u a (fill d Q a)
def count (H : Model X Ω) (Q : Mask X) := ∑ d : Draw X, mass (lives H Q d)
def score (H : Model X Ω) (a : Label) :=
  ∑ d : Draw X, if (support d a).card = 38 then mass (lives H (fun _ => ∅) d) else 0
def spin (σ : Perm X) (Q : Mask X) : Mask X := fun a => (Q a).map σ.toEmbedding
def times (X : Type*) [Fintype X] := (Fintype.card (Perm X) : ℝ)
def avg (H : Model X Ω) (Q : Mask X) := ∑ σ : Perm X, count H (spin σ Q)
def select (L : Finset Label) (D : Finset X) : Mask X := fun a => if a ∈ L then D else ∅
def atSites (J : Finset X) (a : Label) (d : Draw X) := hits J (fun _ => a) d

lemma dist (d : Draw X) (Q : Mask X) {a b : Label} (h : a ≠ b) :
    Disjoint (fill d Q a) (fill d Q b) := by
  rw [disjoint_left]
  intro x hx hy
  exact h (((mem_filter.mp (mem_sdiff.mp hx).1).2).symm.trans
    (mem_filter.mp (mem_sdiff.mp hy).1).2)

def tot (f : Profile) (d : Draw X) (Q : Mask X) :=
  f (fill d Q 0).card (fill d Q 1).card (fill d Q 2).card

lemma mark3 (P : Label → Prop) :
    mark (P 0) * mark (P 1) * mark (P 2) = mark (∀ a, P a) := by
  have e : (∀ a, P a) ↔ P 0 ∧ P 1 ∧ P 2 := by
    refine ⟨fun h => ⟨h _,h _,h _⟩,fun h a => ?_⟩
    rcases options a with rfl|rfl|rfl
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  simp only [e,mark]
  split_ifs <;> simp_all

def reorder (σ : Perm X) : Perm (Draw X) where
  toFun d x := d (σ.symm x)
  invFun d x := d (σ x)
  left_inv d := by ext; simp
  right_inv d := by ext; simp

lemma relabel (σ : Perm X) (d : Draw X) (Q : Mask X) (a : Label) :
    (fill d Q a).map σ.toEmbedding = fill (reorder σ d) (spin σ Q) a := by
  ext x
  obtain ⟨y,rfl⟩ := σ.surjective x
  simp [fill,support,spin]
  simp [reorder]

lemma total (fit : FitsProfile H f) (Q : Mask X) (w : Draw X → ℝ)
    (hw : ∀ (σ : Perm X) d, w (reorder σ d) = w d) :
    (∑ d, w d * tot f d Q) =
    ∑ σ : Perm X, ∑ d, w d * mass (lives H (spin σ Q) d) := by
  have e (d : Draw X) : tot f d Q =
      ∑ σ : Perm X, mass (lives H (spin σ Q) (reorder σ d)) := by
    rw [tot,fit _ _ _ ⟨dist _ _ (by decide),dist _ _ (by decide),dist _ _ (by decide)⟩]
    unfold triple mass
    apply sum_congr rfl
    intro σ _
    apply sum_congr rfl
    intro u _
    simp only [relabel]
    exact mark3 (fun a => H u a (fill (reorder σ d) (spin σ Q) a))
  simp_rw [e,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro σ _
  apply Fintype.sum_equiv (reorder σ)
  intro d
  rw [hw]

lemma sample (fit : FitsProfile H f) (Q : Mask X) :
    (∑ d, tot f d Q) = avg H Q := by
  simpa only [one_mul,avg,count] using total fit Q (fun _ => 1) (fun _ _ => rfl)

omit [Fintype X] in
lemma spin_zero (σ : Perm X) : spin σ (fun _ => ∅) = fun _ => ∅ := by funext a; simp [spin]

lemma sample_score (fit : FitsProfile H f) (a : Label) :
    (∑ d : Draw X, if (support d a).card = 38 then tot f d (fun _ => ∅) else 0) =
      times X * score H a := by
  have he (σ : Perm X) (d : Draw X) : (support (reorder σ d) a).card = (support d a).card := by
    have p := congrArg Finset.card (relabel σ d (fun _ => ∅) a)
    simpa [fill,spin] using p.symm
  have t := total fit (fun _ => ∅) (fun d => if (support d a).card = 38 then 1 else 0)
    (by intro σ d; rw [he])
  simpa [ite_mul,spin_zero,sum_const,nsmul_eq_mul,score,times] using t

lemma fill_card (Q : Mask X) (d : Draw X) (a : Label) :
    (fill d Q a).card = hits (univ \ Q a) (fun _ => a) d := by
  unfold hits fill support
  congr 1
  ext x
  simp [and_comm]

def m0 (H : Model X Ω) := count H (fun _ => ∅)
lemma avg_zero (H : Model X Ω) : avg H (fun _ => ∅) = times X * m0 H := by
  simp [avg,spin_zero,m0,times]

lemma draw_size (size : Fintype.card X = 76) : (Fintype.card (Draw X) : ℝ) = (3:ℝ)^76 := by
  simp [Draw,Label,size]; norm_num

lemma plain_eq (size : Fintype.card X = 76) (a b c : Label) (o : Order a b c) (f : Profile) :
    value (X := X) a b c univ univ f = dot (liftP (ordinary 76)) f := by
  have p := plain_draw (J := (univ : Finset X)) o (by rw [card_univ,size]) f
  rw [card_univ,size,draw_size size] at p
  exact mul_left_cancel₀ (by norm_num : (3:ℝ)^76 ≠ 0) p

lemma order0 : Order 0 1 2 := ⟨by decide,by decide,by decide⟩
lemma order1 : Order 1 0 2 := ⟨by decide,by decide,by decide⟩
lemma order2 : Order 2 0 1 := ⟨by decide,by decide,by decide⟩

lemma base_eq (size : Fintype.card X = 76) (fit : FitsProfile H f) :
    dot (bx 0) f = times X * m0 H := by
  rw [bx, Nat.sub_zero,(start 76).2, ← plain_eq size _ _ _ order0,← avg_zero,← sample fit]
  simp only [value,tot,fill_card,sdiff_empty]

lemma goal_eq (size : Fintype.card X = 76) (fit : FitsProfile H f) :
    times X * score H 0 = ((76 : ℕ).choose 38 : ℝ) * dot goal f ∧
    times X * score H 1 = ((76 : ℕ).choose 38 : ℝ) * dot (rot goal) f := by
  constructor
  · rw [← sample_score fit,← dot_exact,← plain_eq size _ _ _ order0]
    simp only [value,tot,fill_card,sdiff_empty,support,hits]
  · rw [← sample_score fit,dot_rot,← dot_exact,← plain_eq size _ _ _ order1]
    simp only [value,tot,fill_card,sdiff_empty,support,hits]

lemma marks_eq (size : Fintype.card X = 76) (o : Order a b c) (f : Profile) (D : Finset X) :
    value a b c (univ \ D) univ f = dot (ox D.card) f ∧
    value a b c univ (univ \ D) f = dot (bx D.card) f := by
  have e : Disjoint (univ \ D) D := sdiff_disjoint
  have p : (univ \ D).card = 76-D.card := by
    rw [card_sdiff_of_subset (subset_univ D),card_univ,size]
  have q : (univ \ D).card + D.card = 76 := by
    rw [p,Nat.sub_add_cancel ((card_le_univ D).trans size.le)]
  have t : univ \ D ∪ D = univ := sdiff_union_of_subset (subset_univ D)
  have l := one_draw o q.le e f
  have r := both_draw o q.le e f
  rw [q,p,t,draw_size size] at l r
  exact ⟨mul_left_cancel₀ (by norm_num : (3:ℝ)^76 ≠ 0) l,
    mul_left_cancel₀ (by norm_num : (3:ℝ)^76 ≠ 0) r⟩

set_option linter.unusedSimpArgs false in
lemma all_modes (size : Fintype.card X = 76) (fit : FitsProfile H f) (D : Finset X) :
    dot (ox D.card) f = avg H (select {0} D) ∧
    dot (oy D.card) f = avg H (select {1} D) ∧
    dot (oz D.card) f = avg H (select {2} D) ∧
    dot (bx D.card) f = avg H (select {1,2} D) ∧
    dot (by' D.card) f = avg H (select {0,2} D) := by
  change _ ∧ dot (rot (ox D.card)) f = _ ∧ _ ∧ _ ∧ dot (rot (bx D.card)) f = _
  rw [dot_rot,dot_turn,dot_rot,← (marks_eq size order0 f D).1,← (marks_eq size order1 _ D).1,
    ← (marks_eq size order2 _ D).1,← (marks_eq size order0 f D).2,← (marks_eq size order1 _ D).2]
  simp only [← sample fit,value,tot,fill_card,select,mem_singleton,mem_insert,
    show (0:Label) ≠ 1 by decide,show (0:Label) ≠ 2 by decide,show (1:Label) ≠ 2 by decide,
    show (1:Label) ≠ 0 by decide,show (2:Label) ≠ 0 by decide,show (2:Label) ≠ 1 by decide,
    ite_false,ite_true,false_or,true_or,sdiff_empty,and_self]

end
end RegularMajority.Paired.Counts

namespace RegularMajority.Paired.Counts
open Finset Equiv
open scoped Classical
noncomputable section

variable {X Ω : Type*} [Fintype X] [Fintype Ω] {H : Model X Ω}
  {f : Profile} {D : Finset X}

def up (l : ℕ) : ℝ := if l = 3 then 1075/1000 else fee l

def Charged (H : Model X Ω) : Prop :=
  ∀ (L : Finset Label) (D : Finset X) (v : X), v ∉ D →
    count H (select L (insert v D)) ≤ up L.card * count H (select L D)

lemma m0_nn (H : Model X Ω) : 0 ≤ m0 H := sum_nonneg fun _ _ => mass_nn _

lemma m0_low (h : closed H) (Q : Mask X) : m0 H ≤ count H Q := by
  apply sum_le_sum
  intro d _
  apply mass_mono
  intro u hu a
  exact h u a (by simp [fill]) (hu a)

lemma times_pos (X : Type*) [Fintype X] : 0 < times X := by
  unfold times
  exact_mod_cast Fintype.card_pos

omit [Fintype X] in
lemma spin_select (σ : Perm X) (L : Finset Label) (D : Finset X) :
    spin σ (select L D) = select L (D.map σ.toEmbedding) := by
  funext a
  by_cases hm : a ∈ L <;> simp [spin,select,hm]

lemma avg_step (h : closed H) (pay : Charged H) (size : Fintype.card X = 76)
    (L : Finset Label) (l : ℕ) (he : up L.card = fee l) (p : ℕ → Cube)
    (rep : ∀ D : Finset X, dot (p D.card) f = avg H (select L D)) :
    step f (times X * m0 H) l p := by
  intro d hd
  obtain ⟨D,hd',ed⟩ := exists_subset_card_eq (s := (univ : Finset X)) (n := d)
    (by rw [card_univ,size]; omega)
  obtain ⟨v,_,hv⟩ := exists_mem_notMem_of_card_lt_card
    (show D.card < (univ : Finset X).card by rw [card_univ,size]; omega)
  rw [← ed,← card_insert_of_notMem hv,rep,rep,← avg_zero,← he]
  constructor
  · apply sum_le_sum
    intro σ _
    rw [spin_zero]
    exact m0_low h _
  · unfold avg
    rw [mul_sum]
    apply sum_le_sum
    intro σ _
    rw [spin_select,spin_select,map_insert]
    apply pay
    simpa using hv

lemma vacant_le (pay : Charged H) (size : Fintype.card X = 76) :
    vacant H ≤ 400 * (times X * m0 H / vol) := by
  have aux (D : Finset X) : count H (select univ D) ≤ (1075/1000)^D.card * m0 H := by
    induction D using Finset.induction_on with
    | empty =>
      rw [show select univ (∅ : Finset X) = fun _ => ∅ by funext a; simp [select]]
      simp [m0]
    | @insert v D hv ih =>
      rw [card_insert_of_notMem hv,pow_succ',mul_assoc]
      refine (pay univ D v hv).trans ?_
      rw [show up (univ : Finset Label).card = 1075/1000 by simp [up,Label]]
      exact mul_le_mul_of_nonneg_left ih (by norm_num)
  have all := aux univ
  rw [card_univ,size] at all
  have lim : (1075/1000 : ℝ)^76 ≤ 400 := by norm_num
  have c := all.trans (mul_le_mul_of_nonneg_right lim (m0_nn H))
  have e (d : Draw X) : lives H (select univ univ) d = fun u => ∀ a, H u a ∅ := by
    funext u
    simp [lives,select,fill,sdiff_eq_empty_iff_subset.mpr (subset_univ _)]
  unfold count at c
  simp only [e,sum_const,card_univ,nsmul_eq_mul,draw_size size] at c
  have eq : vacant H = times X * mass (fun u => ∀ a, H u a ∅) := by
    unfold vacant triple
    simp only [map_empty,sum_const,card_univ,nsmul_eq_mul]
    exact congrArg (fun z => times X * z)
      (sum_congr rfl (fun u _ => mark3 (fun a => H u a ∅)))
  rw [eq,vol,Nat.cast_pow,Nat.cast_ofNat]
  have le := mul_le_mul_of_nonneg_left c (times_pos X).le
  field_simp
  linarith only [le]

theorem pair_bound
    (cert : tsum (fun i => slice (62+i)) 15 * 10^6 ≤ 4 * two * vol * den)
    (h : closed H) (pay : Charged H) (size : Fintype.card X = 76) :
    (vol : ℝ) * (score H 0 + score H 1) ≤
      2 * layer 76 38 * (2297/1000) * m0 H := by
  obtain ⟨f,hi,hf⟩ := model_exists H size
  have p : (0:ℝ) < vol := by norm_num [vol]
  have ht := times_pos X
  have hm := m0_nn H
  let z : ℝ := times X * m0 H / vol
  have nz : 0 ≤ z := by unfold z; positivity
  have ez : (vol : ℝ) * z = times X * m0 H := by unfold z; field_simp
  have fit : FitsProfile H f := hf
  have ready' := ready_of h size fit hi nz (vacant_le pay size)
  have m := all_modes size fit
  have a := avg_step h pay size {0} 1 (by simp [up]) ox (fun D => (m D).1)
  have b := avg_step h pay size {1} 1 (by simp [up]) oy (fun D => (m D).2.1)
  have c := avg_step h pay size {2} 1 (by simp [up]) oz (fun D => (m D).2.2.1)
  have d := avg_step h pay size {1,2} 2 (by simp [up,show (1:Label) ≠ 2 by decide]) bx
    (fun D => (m D).2.2.2.1)
  have e := avg_step h pay size {0,2} 2 (by simp [up,show (0:Label) ≠ 2 by decide]) by'
    (fun D => (m D).2.2.2.2)
  rw [← ez] at a b c d e
  have t := paired_dual cert ready' nz ((base_eq size fit).trans ez.symm) a b c d e
  obtain ⟨x,y⟩ := goal_eq size fit
  have q := mul_le_mul_of_nonneg_left t
    (mul_nonneg p.le (Nat.cast_nonneg ((76:ℕ).choose 38) (α := ℝ)))
  apply le_of_mul_le_mul_left _ ht
  rw [← mul_assoc, mul_comm (times X) (vol : ℝ),mul_assoc,mul_add,x,y,← mul_add]
  unfold layer
  rw [Nat.cast_mul,show (76:ℕ)-38 = 38 by decide]
  calc
    _ ≤ (vol : ℝ) * ((76:ℕ).choose 38 : ℝ) * (2 * (two : ℝ) * (2297/1000) * z) := by
      rw [← mul_assoc]; exact q
    _ = 2 * (((76:ℕ).choose 38 : ℝ) * (two:ℝ)) * (2297/1000) * ((vol:ℝ)*z) := by ring
    _ = _ := by rw [ez]; unfold two; ring

end
end RegularMajority.Paired.Counts
