import Conjectures.StrongSixRigidity
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Selecting the two affine bases

We choose the points of each affine basis in sequence. Before choosing
the next point we exclude the affine span of those already chosen.
Averaging over the remaining allowed choices retains enough matrices.
-/

namespace StrongSixShift
open Finset Matrix
open scoped Classical
noncomputable section

variable {Ω V : Type}

private theorem popular [DecidableEq V] [Fintype V] [Nonempty V] (S : Finset Ω) (allowed : Ω → Finset V)
    (b : ℕ) (h : ∀ x ∈ S, b ≤ (allowed x).card) :
    ∃ v : V, S.card*b ≤ (S.filter fun x => v ∈ allowed x).card * Fintype.card V := by
  let N (v : V) := (S.filter fun x => v ∈ allowed x).card
  have hm : S.card*b ≤ ∑ v, N v := by
    have ht : ∀ v, N v = ∑ x ∈ S, if v ∈ allowed x then 1 else 0 := by
      intro v
      simp [N,sum_boole]
    simp_rw [ht]
    rw [sum_comm]
    simpa [sum_boole] using sum_le_sum h
  by_contra! hb
  have ht : (∑ v, N v * Fintype.card V) < ∑ _v : V, S.card*b :=
    sum_lt_sum_of_nonempty univ_nonempty (fun v _ => hb v)
  rw [← sum_mul,sum_const,card_univ,smul_eq_mul,mul_comm (Fintype.card V)] at ht
  exact ht.not_ge (Nat.mul_le_mul_right _ hm)

variable {I F : Type} [Field F]

private def FreeRows (D : Matrix I I F) (A : Finset I) :=
  ∀ w : I → F, (∑ i ∈ A, w i • D i) = 0 → ∀ i ∈ A, w i = 0

variable [Fintype F] [DecidableEq I] [Fintype I]

private def spanned (D : Matrix I I F) (A : Finset I) :=
  univ.image (fun w : A → F => ∑ i : A, w i • D i)

private theorem free_insert {A : Finset I} {i : I} {D : Matrix I I F} {z : I → F}
    (hi : i ∉ A) (hd : FreeRows D A) (hz : z ∉ spanned D A) :
    FreeRows (Matrix.of (Function.update (fun j => D j) i z)) (insert i A) := by
  intro w hw
  have diff {j} (hj : j ∈ A) : j ≠ i := fun e => hi (e ▸ hj)
  rw [sum_insert hi] at hw
  have eq : w i • z + (∑ j ∈ A, w j • D j) = 0 := by
    refine Eq.trans ?_ hw
    congr 1
    · exact congrArg (fun x => w i • x) (Function.update_self i z (fun j => D j)).symm
    · exact sum_congr rfl fun j hj => congrArg (fun x => w j • x)
        (Function.update_of_ne (β := fun _ : I => I → F) (diff hj) z (fun j => D j)).symm
  have hwi : w i = 0 := by
    by_contra hn
    apply hz
    refine mem_image.mpr ⟨fun j => -(w i)⁻¹ * w j,mem_univ _,?_⟩
    have e := eq_neg_of_add_eq_zero_right eq
    rw [← sum_attach A (fun j => w j • D j)] at e
    change (∑ x : A, w x • D x) = -(w i • z) at e
    simp_rw [mul_smul]
    rw [← Finset.smul_sum,e,neg_smul,smul_neg,smul_smul,inv_mul_cancel₀ hn,one_smul,neg_neg]
  rw [hwi,zero_smul,zero_add] at eq
  intro j hj
  rcases mem_insert.mp hj with rfl|ha
  · exact hwi
  · exact hd w eq j ha

private theorem invertible_rows {D : Matrix I I F} (h : FreeRows D univ) :
    ∃ M : Matrix I I F, M * D = 1 ∧ D * M = 1 := by
  have inj : Function.Injective (fun w => w ᵥ* D) := by
    intro u v e
    have hz : (u-v) ᵥ* D = 0 := by rw [sub_vecMul,sub_eq_zero]; exact e
    rw [vecMul_eq_sum] at hz
    exact sub_eq_zero.mp (funext fun i => h _ hz i (mem_univ _))
  choose m hm using fun i : I => Finite.surjective_of_injective inj ((1 : Matrix I I F) i)
  let M := Matrix.of m
  have left : M * D = 1 := by
    ext i j
    exact congrFun (hm i) j
  refine ⟨M,left,?_⟩
  ext i j
  have hh : D * M * D = (1 : Matrix I I F) * D := by
    rw [Matrix.mul_assoc,left,Matrix.mul_one,Matrix.one_mul]
  exact congrFun (inj (congrArg (fun Z => Z i) hh)) j

private theorem select_dirs (S : Finset Ω) (hS : S.Nonempty) (allowed : Ω → Finset (I → F)) (b : ℕ)
    (h : ∀ x ∈ S, 2*b ≤ (allowed x).card)
    (hb : Fintype.card F ^ (Fintype.card I - 1) ≤ b) (v : I → F) (A : Finset I) :
    ∃ T ⊆ S, S.card * b^A.card ≤ T.card * Fintype.card (I → F)^A.card ∧
      ∃ D : Matrix I I F, FreeRows D A ∧ ∀ x ∈ T, ∀ j ∈ A, D j + v ∈ allowed x := by
  induction A using Finset.induction_on with
  | empty => exact ⟨S,Subset.rfl,by simp,0,by simp [FreeRows],by simp⟩
  | @insert i A hi ih =>
    obtain ⟨T,ht,hsize,D,hd,hgood⟩ := ih
    have hspan : (spanned D A).card ≤ b := by
      have hl := (insert i A).card_le_univ
      rw [card_insert_of_notMem hi] at hl
      refine card_image_le.trans ?_
      rw [card_univ,Fintype.card_fun,Fintype.card_coe]
      exact (Nat.pow_le_pow_right Fintype.card_pos (by omega : A.card ≤ Fintype.card I - 1)).trans hb
    let choices (x : Ω) := (allowed x).image (fun w => w-v) \ spanned D A
    have hc (x) (hx : x ∈ T) : b ≤ (choices x).card := by
      have hx' := h x (ht hx)
      apply le_trans _ (le_card_sdiff _ _)
      rw [card_image_of_injective _ (fun _ _ e => sub_left_inj.mp e)]
      omega
    obtain ⟨z,hz⟩ := popular T choices b hc
    let U := T.filter fun x => z ∈ choices x
    have hb' : 0 < b := lt_of_lt_of_le (pow_pos Fintype.card_pos _) hb
    have hT : 0 < T.card := Nat.pos_of_mul_pos_right ((Nat.mul_pos (card_pos.mpr hS)
      (pow_pos hb' _)).trans_le hsize)
    have hu : U.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_right ((Nat.mul_pos hT hb').trans_le hz))
    obtain ⟨u,hu⟩ := hu
    have hn := (mem_sdiff.mp (mem_filter.mp hu).2).2
    refine ⟨U,(filter_subset _ _).trans ht,?_,_,free_insert hi hd hn,?_⟩
    · rw [card_insert_of_notMem hi,pow_succ,pow_succ,← mul_assoc]
      apply le_trans (Nat.mul_le_mul_right b hsize)
      calc
        _ = T.card*b * Fintype.card (I → F)^A.card := by ac_rfl
        _ ≤ U.card * Fintype.card (I → F) * Fintype.card (I → F)^A.card :=
          Nat.mul_le_mul_right _ hz
        _ = _ := by ac_rfl
    intro x hx j hj
    obtain ⟨hx,hc⟩ := mem_filter.mp hx
    rcases mem_insert.mp hj with heq|haj
    · subst j
      obtain ⟨w,hw,rfl⟩ := mem_image.mp (mem_sdiff.mp hc).1
      rw [show (Matrix.of (Function.update (fun j => D j) i (w-v))) i = w-v from Function.update_self (β := fun _ : I => I → F) i (w-v) (fun j => D j),sub_add_cancel]
      exact hw
    · have he : j ≠ i := fun e => hi (e ▸ haj)
      rw [show (Matrix.of (Function.update (fun j => D j) i z)) j = D j from Function.update_of_ne (β := fun _ : I => I → F) he z (fun j => D j)]
      exact hgood x hx j haj
private theorem chain {m n k x y w z : ℕ} (h : m*x ≤ n*y) (h' : n*w ≤ k*z) :
    m*(x*w) ≤ k*(y*z) := by
  calc
    _ = m*x*w := by ac_rfl
    _ ≤ n*y*w := Nat.mul_le_mul_right w h
    _ = n*w*y := by ac_rfl
    _ ≤ k*z*y := Nat.mul_le_mul_right y h'
    _ = _ := by ac_rfl

/-- Choose the origin and then each difference vector, avoiding the
span of the previous differences. -/
theorem select_basis (S : Finset Ω) (hS : S.Nonempty) (allowed : Ω → Finset (I → F)) (b : ℕ)
    (h : ∀ x ∈ S, 2*b ≤ (allowed x).card)
    (hb : Fintype.card F ^ (Fintype.card I - 1) ≤ b) :
    ∃ T ⊆ S, S.card * b^(Fintype.card I+1) ≤ T.card * Fintype.card (I → F)^(Fintype.card I+1) ∧
      ∃ (v : I → F) (D M : Matrix I I F), M * D = 1 ∧ D * M = 1 ∧
      ∀ x ∈ T, v ∈ allowed x ∧ ∀ j, D j + v ∈ allowed x := by
  obtain ⟨v,hv⟩ := popular S allowed b (fun x hx => (by omega : b ≤ 2*b).trans (h x hx))
  let U := S.filter fun x => v ∈ allowed x
  have hu : U ⊆ S := filter_subset _ _
  have hU : U.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_right
    ((Nat.mul_pos (card_pos.mpr hS) ((pow_pos Fintype.card_pos _).trans_le hb)).trans_le hv))
  obtain ⟨T,ht,hsize,D,hd,hc⟩ := select_dirs U hU allowed b (fun x hx => h x (hu hx)) hb v univ
  obtain ⟨M,h1,h2⟩ := invertible_rows hd
  refine ⟨T,ht.trans hu,?_,v,D,M,h1,h2,fun x hx =>
    ⟨(mem_filter.mp (ht hx)).2,fun j => hc x hx j (mem_univ _)⟩⟩
  rw [card_univ] at hsize
  rw [pow_succ',pow_succ']
  exact chain hv hsize

variable {K : Type} [DecidableEq K] [Fintype K]

private def changeRow (X : Matrix K I F) (a : K) (v : I → F) : Matrix K I F :=
  Matrix.of fun k => if k = a then v else X k

private def options (A : Finset (Matrix K I F)) (a : K) (X : Matrix K I F) :=
  univ.filter fun v => changeRow X a v ∈ A


omit [Field F] in
private theorem sparse_rows (A : Finset (Matrix K I F)) (a : K) (b : ℕ) :
    (A.filter fun X => ¬ b ≤ (options A a X).card).card * Fintype.card (I → F) ≤
      Fintype.card (Matrix K I F)*b := by
  let B := A.filter fun X => ¬ b ≤ (options A a X).card
  let W := B ×ˢ (univ : Finset (I → F))
  let setRow (z : Matrix K I F × (I → F)) := changeRow z.1 a z.2
  have small (Y : Matrix K I F) : (W.filter fun z => setRow z = Y).card ≤ b := by
    let P := W.filter fun z => setRow z = Y
    by_cases hp : P.Nonempty
    · obtain ⟨⟨X,u⟩,hx⟩ := hp
      obtain ⟨hx,he⟩ := mem_filter.mp hx
      have hb := (mem_filter.mp (mem_product.mp hx).1).2
      refine le_trans ?_ (le_of_not_ge hb)
      apply card_le_card_of_injOn (fun z => z.1 a)
      · rintro ⟨Z,w⟩ hz
        obtain ⟨hz,hw⟩ := mem_filter.mp hz
        apply mem_filter.mpr
        refine ⟨mem_univ _,?_⟩
        have e : changeRow X a (Z a) = Z := by
          ext i j
          by_cases hi : i = a
          · simp [changeRow,hi]
          simpa [changeRow,setRow,hi] using congrArg (fun M => M i j) (he.trans hw.symm)
        change changeRow X a (Z a) ∈ A
        rw [e]
        exact (mem_filter.mp (mem_product.mp hz).1).1
      rintro ⟨U,x⟩ hu ⟨V,y⟩ hv eq
      have e := (mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm
      refine Prod.ext ?_ ?_
      · ext i j
        by_cases hi : i = a
        · subst i; exact congrFun eq j
        simpa [changeRow,setRow,hi] using congrArg (fun M => M i j) e
      · funext j
        simpa [changeRow,setRow] using congrArg (fun M => M a j) e
    rw [show W.filter (fun z => setRow z = Y) = ∅ from not_nonempty_iff_eq_empty.mp hp]
    simp
  have bound : W.card ≤ ∑ _y : Matrix K I F, b := by
    rw [card_eq_sum_card_fiberwise (s:=W) (t:=univ) (f:=setRow) (fun _ _ => mem_univ _)]
    exact sum_le_sum fun y _ => small y
  simpa only [W,B,card_product,card_univ,sum_const,nsmul_eq_mul,Nat.cast_id] using bound

omit [Field F] in
private theorem prune (A S : Finset (Matrix K I F)) (hs : S ⊆ A) (a : K) (b : ℕ) :
    S.card * Fintype.card (I → F) ≤
      (S.filter fun X => b ≤ (options A a X).card).card * Fintype.card (I → F) +
        Fintype.card (Matrix K I F)*b := by
  have hsub : (S.filter fun X => ¬ b ≤ (options A a X).card) ⊆
      (A.filter fun X => ¬ b ≤ (options A a X).card) := by
    intro X hX
    obtain ⟨hx,hn⟩ := mem_filter.mp hX
    exact mem_filter.mpr ⟨hs hx,hn⟩
  have h := (Nat.mul_le_mul_right (Fintype.card (I → F)) (card_le_card hsub)).trans
    (sparse_rows A a b)
  calc
    _ = ((S.filter fun X => b ≤ (options A a X).card).card +
        (S.filter fun X => ¬ b ≤ (options A a X).card).card) * Fintype.card (I → F) :=
      by rw [card_filter_add_card_filter_not]
    _ ≤ _ := by rw [add_mul];exact Nat.add_le_add_left h _

private theorem tests {A S : Finset (Matrix K I F)} {a i : K} (ha : a ≠ i)
    {v : I → F} {D : Matrix I I F}
    (h : ∀ X ∈ S, v ∈ options A a X ∧ ∀ j, D j + v ∈ options A a X) :
    Allows A S i D := by
  have hm (X : Matrix K I F) (u : I → F) (hu : u ∈ options A a X) :
      ∃ Z ∈ A, Z i = X i ∧ Z a = u := by
    refine ⟨changeRow X a u,(mem_filter.mp hu).2,?_,?_⟩
    · funext j
      simp [changeRow,ha.symm]
    · funext j
      simp [changeRow]
  exact ⟨a,ha,v,fun X hX => ⟨hm X _ (h X hX).1,fun j => hm X _ ((h X hX).2 j)⟩⟩

/-- Finite form of the basis selection step. The row and kernel counts
are integers, so no rounding of densities is needed. -/
theorem frames_count (A : Finset (Matrix K I F)) (a c : K) (hac : a ≠ c)
    {b n L : ℕ} (hb : Fintype.card F ^ (Fintype.card I - 1) ≤ b)
    (discard : n * Fintype.card (I → F) + 2 * (Fintype.card (Matrix K I F) * (2*b)) ≤
      A.card * Fintype.card (I → F))
    (keep : Fintype.card (K × I) * Fintype.card (K × I → F) * L *
        Fintype.card (I → F)^(2*(Fintype.card I+1)) <
      n * b^(2*(Fintype.card I+1)) * Fintype.card F) : Framed A L := by
  let R := A.filter fun X => 2*b ≤ (options A a X).card
  let S := R.filter fun X => 2*b ≤ (options A c X).card
  have hr : R ⊆ A := filter_subset _ _
  have hs : S ⊆ R := filter_subset _ _
  have hN : n ≤ S.card := by
    have h₁ := prune A A (Subset.rfl) a (2*b)
    have h₂ := prune A R hr c (2*b)
    apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α:=I → F))
    change _ ≤ R.card * _ + _ at h₁
    change _ ≤ S.card * _ + _ at h₂
    omega
  have hn : 0 < n := Nat.pos_of_mul_pos_right
    (Nat.pos_of_mul_pos_right ((Nat.zero_le _).trans_lt keep))
  have hS := card_pos.mp (hn.trans_le hN)
  obtain ⟨U,hu,h₁,v,D,M,hd,hm,hv⟩ :=
    select_basis S hS (options A a) b (fun _ h => (mem_filter.mp (hs h)).2) hb
  have hb' : 0 < b := (pow_pos Fintype.card_pos _).trans_le hb
  have hU := card_pos.mp (Nat.pos_of_mul_pos_right
    ((Nat.mul_pos (card_pos.mpr hS) (pow_pos hb' _)).trans_le h₁))
  obtain ⟨T,ht,h₂,w,D',M',hd',hm',hw⟩ :=
    select_basis U hU (options A c) b (fun _ h => (mem_filter.mp (hu h)).2) hb
  refine ⟨T,ht.trans (hu.trans (hs.trans hr)),?_,?_⟩
  · have bound := chain ((Nat.mul_le_mul_right _ hN).trans h₁) h₂
    rw [← pow_add,← pow_add,← two_mul] at bound
    refine Nat.lt_of_mul_lt_mul_right (keep.trans_le ?_)
    exact (Nat.mul_le_mul_right (Fintype.card F) bound).trans_eq (by ac_rfl)
  have get (i : K) : ∃ P Q : Matrix I I F, Q * P = 1 ∧ P * Q = 1 ∧ Allows A T i P := by
    by_cases hi : a = i
    · subst i; exact ⟨D',M',hd',hm',tests hac.symm hw⟩
    exact ⟨D,M,hd,hm,tests hi (fun X h => hv X (ht h))⟩
  choose P Q hg using get
  exact ⟨P,Q,hg⟩

/-- Lemma 1 with four explicit finite inequalities. Here b is the
number of usable choices per step, n counts matrices surviving the
initial pruning, and L is the branching factor for the line argument. -/
theorem rigidity_count {J : Type} (a c : K) (hac : a ≠ c)
    {m b n L : ℕ} (hb : Fintype.card F ^ (Fintype.card I - 1) ≤ b)
    (discard : n * Fintype.card (I → F) + 2 * (Fintype.card (Matrix K I F) * (2*b)) ≤
      m * Fintype.card (I → F))
    (keep : Fintype.card (K × I) * Fintype.card (K × I → F) * L *
        Fintype.card (I → F)^(2*(Fintype.card I+1)) <
      n * b^(2*(Fintype.card I+1)) * Fintype.card F)
    (large : Fintype.card (Matrix K I F) < L ^ Fintype.card (K × I) * Fintype.card F) :
    Rigidity K I J F m := by
  let : Nonempty K := ⟨a⟩
  apply rigidity_of_frames large
  intro A hA
  exact frames_count A a c hac hb (discard.trans (Nat.mul_le_mul_right _ hA)) keep

end
end StrongSixShift
