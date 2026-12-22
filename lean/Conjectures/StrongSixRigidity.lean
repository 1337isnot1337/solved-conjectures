import Conjectures.StrongSixShift
import Mathlib.Data.Fintype.Pi

/-!
# Rigidity after choosing the affine bases

A finite counting argument replaces the projection inequality. Delete
points on short coordinate lines once in each direction. Starting with
a surviving point and undoing the deletions branches at least L ways
per coordinate, and every resulting point has the same offset.
-/

namespace StrongSixShift
open Finset Matrix
open scoped Classical
noncomputable section

section Lines
variable {V U ι F : Type}

def sameLine (c : V → ι → F) (i : ι) (x y : V) : Prop :=
  ∀ j, j ≠ i → c x j = c y j

private def line (c : V → ι → F) (A : Finset V) (i : ι) (x : V) :=
  A.filter (sameLine c i x)

variable [Fintype ι] [DecidableEq ι] [Fintype F] {c : V → ι → F}

private theorem short_lines (A : Finset V) (i : ι) (L : ℕ) :
    (A.filter fun x => ¬ L ≤ (line c A i x).card).card * Fintype.card F ≤
      Fintype.card (ι → F) * L := by
  let B := A.filter fun x => ¬ L ≤ (line c A i x).card
  let W := B ×ˢ (univ : Finset F)
  let changeAt (z : V × F) := Function.update (c z.1) i z.2
  have small (y : ι → F) : (W.filter fun z => changeAt z = y).card ≤ L := by
    let P := W.filter fun z => changeAt z = y
    by_cases h : P.Nonempty
    · obtain ⟨⟨x,a⟩,hx⟩ := h
      obtain ⟨hx,he⟩ := mem_filter.mp hx
      have hb := (mem_filter.mp (mem_product.mp hx).1).2
      refine le_trans ?_ (le_of_not_ge hb)
      apply card_le_card_of_injOn Prod.fst
      · rintro ⟨z,b⟩ hz
        obtain ⟨hz,hb⟩ := mem_filter.mp hz
        apply mem_filter.mpr
        refine ⟨(mem_filter.mp (mem_product.mp hz).1).1,?_⟩
        intro j hj
        simpa [changeAt,hj] using congrFun (he.trans hb.symm) j
      rintro ⟨u,b⟩ hu ⟨v,d⟩ hv h'
      have eq := (mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm
      exact Prod.ext h' (by simpa [changeAt] using congrFun eq i)
    rw [show W.filter (fun z => changeAt z = y) = ∅ from not_nonempty_iff_eq_empty.mp h]
    simp
  have bound : W.card ≤ ∑ _y : ι → F, L := by
    rw [card_eq_sum_card_fiberwise (s:=W) (t:=univ) (f:=changeAt) (fun _ _ => mem_univ _)]
    exact sum_le_sum fun y _ => small y
  simpa only [W,B,card_product,card_univ,sum_const,nsmul_eq_mul,Nat.cast_id] using bound

/-- A function constant on the lines of its partial domain has a large
fiber when the number of points exceeds the total short-line loss. -/
theorem line_fiber (hc : Function.Injective c) {A : Finset V} {L : ℕ} {f : V → U}
    (I : Finset ι)
    (h : I.card * Fintype.card (ι → F) * L < A.card * Fintype.card F)
    (hcst : ∀ x ∈ A, ∀ y ∈ A, ∀ i, sameLine c i x y → f x = f y) :
    ∃ B ⊆ A, L^I.card ≤ B.card ∧
      ∀ x ∈ B, ∀ y ∈ B, f x = f y ∧ ∀ j ∉ I, c x j = c y j := by
  induction I using Finset.induction_on generalizing A with
  | empty =>
    obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_mul_pos_right (Nat.zero_le _ |>.trans_lt h))
    refine ⟨{x},singleton_subset_iff.mpr hx,by simp,?_⟩
    simp
  | @insert i I hi ih =>
    let P := A.filter fun x => L ≤ (line c A i x).card
    have hp : P ⊆ A := filter_subset _ _
    have hP : I.card * Fintype.card (ι → F) * L < P.card * Fintype.card F := by
      have hbad := short_lines (c:=c) A i L
      have heq := congrArg (· * Fintype.card F)
        (card_filter_add_card_filter_not (s:=A) (fun x => L ≤ (line c A i x).card))
      simp only [add_mul] at heq
      rw [card_insert_of_notMem hi,add_mul,one_mul,add_mul] at h
      dsimp only [P]
      omega
    obtain ⟨B,hB,hsize,hpair⟩ := ih hP (fun x hx y hy => hcst x (hp hx) y (hp hy))
    have disj : (B : Set V).PairwiseDisjoint (line c A i) := by
      intro x hx y hy hxy
      apply disjoint_left.mpr
      intro z hz hz'
      apply hxy
      apply hc
      funext j
      by_cases hj : j = i
      · subst j
        exact (hpair x hx y hy).2 i hi
      exact ((mem_filter.mp hz).2 j hj).trans ((mem_filter.mp hz').2 j hj).symm
    refine ⟨B.biUnion (line c A i),?_,?_,?_⟩
    · intro y hy
      obtain ⟨_,_,h'⟩ := mem_biUnion.mp hy
      exact (mem_filter.mp h').1
    · rw [card_biUnion disj,card_insert_of_notMem hi,pow_succ]
      refine (Nat.mul_le_mul_right L hsize).trans ?_
      simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using
        sum_le_sum (s:=B) (fun x hx => (mem_filter.mp (hB hx)).2)
    intro x hx y hy
    obtain ⟨u,hu,hux⟩ := mem_biUnion.mp hx
    obtain ⟨v,hv,hvy⟩ := mem_biUnion.mp hy
    obtain ⟨hx,hux⟩ := mem_filter.mp hux
    obtain ⟨hy,hvy⟩ := mem_filter.mp hvy
    refine ⟨(hcst u (hp (hB hu)) x hx i hux).symm.trans
      ((hpair u hu v hv).1.trans (hcst v (hp (hB hv)) y hy i hvy)),?_⟩
    intro j hj
    obtain ⟨hne,hj⟩ := not_or.mp (mt mem_insert.mpr hj)
    exact (hux j hne).symm.trans (((hpair u hu v hv).2 j hj).trans (hvy j hne))

end Lines

variable {K I J F : Type} [Field F] [Fintype K] [DecidableEq K]
  {A S : Finset (Matrix K I F)} {f : Matrix K I F → Matrix K J F}
  {X Y : Matrix K I F}

theorem Compatible.row (h : Compatible A f) (hx : X ∈ A) (hy : Y ∈ A)
    (i : K) (he : X i = Y i) : f X i = f Y i := by
  have e := h X hx Y hy (Pi.single i 1) (by rw [single_one_vecMul,single_one_vecMul]; exact he)
  rw [single_one_vecMul,single_one_vecMul] at e
  exact e

theorem Compatible.parallel (h : Compatible A f) (hx : X ∈ A) (hy : Y ∈ A)
    (i j : K) (a : F) (he : X i - Y i = a • (X j - Y j)) :
    f X i - f Y i = a • (f X j - f Y j) := by
  let w := Pi.single i (1:F) - a • Pi.single j (1:F)
  have eq : w ᵥ* X = w ᵥ* Y := by
    rw [← sub_eq_zero,← vecMul_sub]
    unfold w
    rw [sub_vecMul,smul_vecMul,single_one_vecMul,single_one_vecMul,sub_eq_zero]
    exact he
  have out := sub_eq_zero.mpr (h X hx Y hy w eq)
  rw [← vecMul_sub] at out
  unfold w at out
  rw [sub_vecMul,smul_vecMul,single_one_vecMul,single_one_vecMul,sub_eq_zero] at out
  exact out

variable [Fintype I] [DecidableEq I]

/-- Two points on a line with every row parallel to v force the
outputs of all row maps on v to be equal. -/
theorem common_linear [Fintype F] (h : Compatible A f) (hs : S ⊆ A)
    (hm : Fintype.card (Matrix K I F) < S.card * Fintype.card F)
    (M : K → Matrix I J F)
    (ha : ∀ X ∈ S, ∀ Y ∈ S, ∀ i, f X i - f Y i = (X i - Y i) ᵥ* M i)
    (i j : K) : M i = M j := by
  apply Matrix.ext_of_single_vecMul
  intro r
  let v : I → F := Pi.single r 1
  let D : Matrix K I F := Matrix.of fun _ => v
  by_contra hne
  apply hm.not_ge
  rw [← card_univ,← card_univ,← card_product]
  apply card_le_card_of_injOn (fun z => z.1 + z.2 • D) (fun _ _ => mem_univ _)
  rintro ⟨X,a⟩ hx ⟨Y,b⟩ hy eq
  have hx' := (mem_product.mp hx).1
  have hy' := (mem_product.mp hy).1
  change X + a • D = Y + b • D at eq
  by_cases hab : b = a
  · subst b
    exact Prod.ext (add_right_cancel eq) rfl
  have ht (k : K) : X k - Y k = (b-a) • v := by
    have e : X-Y = (b-a) • D := by
      rw [sub_smul,sub_eq_sub_iff_add_eq_add,add_comm (b • D)]
      exact eq
    exact congrArg (fun Z => Z k) e
  have hv := h.parallel (hs hx') (hs hy') i j 1 (by rw [ht,ht,one_smul])
  rw [one_smul,ha X hx' Y hy' i,ha X hx' Y hy' j,ht,ht,smul_vecMul,smul_vecMul] at hv
  have e := congrArg (fun z => (b-a)⁻¹ • z) hv
  exact (hne (by simpa [smul_smul,sub_ne_zero.mpr hab,v] using e)).elim

/-- All the replacements needed at row i use a common anchor row
and the same translated basis, independent of the point in S. -/
def Allows (A S : Finset (Matrix K I F)) (i : K) (D : Matrix I I F) :=
  ∃ a : K, a ≠ i ∧ ∃ v : I → F, ∀ X ∈ S,
    (∃ Z ∈ A, Z i = X i ∧ Z a = v) ∧
    ∀ j, ∃ Z ∈ A, Z i = X i ∧ Z a = D j + v

theorem interpolate (h : Compatible A f) (hs : S ⊆ A) (hn : S.Nonempty)
    (i : K) (D M : Matrix I I F) (hr : D * M = 1) (ha : Allows A S i D) :
    ∃ L : Matrix I J F, ∀ X ∈ S, ∀ Y ∈ S, ∀ j (t : F), X i - Y i = t • D j →
      f X i - f Y i = (X i - Y i) ᵥ* L := by
  obtain ⟨a,_,v,test⟩ := ha
  obtain ⟨Q,hQ⟩ := hn
  obtain ⟨Q₀,hQ₀,_,he₀⟩ := (test Q hQ).1
  choose q hq using (test Q hQ).2
  let B : Matrix I J F := Matrix.of fun j => f (q j) a - f Q₀ a
  let L := M * B
  have he : D * L = B := by rw [show L = M * B from rfl,← Matrix.mul_assoc,hr,Matrix.one_mul]
  refine ⟨L,?_⟩
  intro X hX Y hY j t diff
  obtain ⟨U,hu,hui,hua⟩ := (test X hX).2 j
  obtain ⟨V,hv,hvi,hva⟩ := (test Y hY).1
  have hp := h.parallel hu hv i a t (by rw [hui,hvi,hua,hva,add_sub_cancel_right,diff])
  rw [h.row hu (hs hX) i hui,h.row hv (hs hY) i hvi,
    h.row hu (hq j).1 a (hua.trans (hq j).2.2.symm),h.row hv hQ₀ a (hva.trans he₀.symm)] at hp
  rw [diff,smul_vecMul,hp]
  exact congrArg (fun Z : Matrix I J F => t • Z j) he.symm

def coords (M : K → Matrix I I F) (X : Matrix K I F) (ij : K × I) :=
  (X ij.1 ᵥ* M ij.1) ij.2

omit [Fintype K] [DecidableEq K] in
private theorem recover (D M : K → Matrix I I F) (hl : ∀ i, M i * D i = 1)
    (X : Matrix K I F) (i : K) : (fun j => coords M X (i,j)) ᵥ* D i = X i := by
  change (X i ᵥ* M i) ᵥ* D i = _
  rw [vecMul_vecMul,hl,vecMul_one]

omit [Fintype K] [DecidableEq K] in
private theorem offset_line (D M : K → Matrix I I F) (hl : ∀ i, M i * D i = 1)
    (ij : K × I) (hc : sameLine (coords M) ij X Y) (i : K) :
    ∃ t : F, X i - Y i = t • D i ij.2 := by
  let t := coords M X (i,ij.2) - coords M Y (i,ij.2)
  have eq : (fun j => coords M X (i,j)) - (fun j => coords M Y (i,j)) =
      t • (Pi.single ij.2 1 : I → F) := by
    funext j
    by_cases hj : j = ij.2
    · subst j; simp [t]
    have hne : (i,j) ≠ ij := fun he => hj (congrArg Prod.snd he)
    simp [hj,hc _ hne]
  refine ⟨t,?_⟩
  have e := congrArg (fun v => v ᵥ* D i) eq
  rw [sub_vecMul,recover D M hl,recover D M hl,smul_vecMul,single_one_vecMul] at e
  exact e

variable [Fintype F] [Nonempty K]

/-- The retained set and the affine bases used for testing the rows.
One basis may serve many rows. -/
def Framed (A : Finset (Matrix K I F)) (L : ℕ) :=
  ∃ S ⊆ A, Fintype.card (K × I) * Fintype.card (K × I → F) * L <
    S.card * Fintype.card F ∧ ∃ D M : K → Matrix I I F,
    ∀ i, M i * D i = 1 ∧ D i * M i = 1 ∧ Allows A S i (D i)

/-- Once the retained set passes the line-count threshold, the common
affine piece is larger than a hyperplane. -/
theorem affine_piece {L : ℕ} (h : Compatible A f) (hframe : Framed A L)
    (hL : Fintype.card (Matrix K I F) < L ^ Fintype.card (K × I) * Fintype.card F) :
    ∃ P : Matrix I J F, ∃ B : Matrix K J F,
      Fintype.card (Matrix K I F) < (A.filter fun X => f X = X*P + B).card * Fintype.card F := by
  obtain ⟨S,hs,hsize,D,M,hD⟩ := hframe
  have hn : S.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_right ((Nat.zero_le _).trans_lt hsize))
  have hl (i) := (hD i).1
  choose P hp using fun i => interpolate h hs hn i (D i) (M i) (hD i).2.1 (hD i).2.2
  let b (X : Matrix K I F) : Matrix K J F := Matrix.of fun i => f X i - X i ᵥ* P i
  have hc : Function.Injective (coords M) := by
    intro X Y e
    ext i j
    exact congrFun ((recover D M hl X i).symm.trans (by rw [e,recover D M hl])) j
  have hcst : ∀ X ∈ S, ∀ Y ∈ S, ∀ ij, sameLine (coords M) ij X Y → b X = b Y := by
    intro X hX Y hY ij he
    apply Matrix.ext
    intro i j
    obtain ⟨t,ht⟩ := offset_line D M hl ij he i
    have hi := hp i X hX Y hY ij.2 t ht
    rw [sub_vecMul] at hi
    have eq : f X i - X i ᵥ* P i = f Y i - Y i ᵥ* P i := sub_eq_sub_iff_sub_eq_sub.mp hi
    exact congrFun eq j
  obtain ⟨W,hw,ht,hb⟩ := line_fiber (A:=S) (L:=L) hc univ (by rwa [card_univ]) hcst
  rw [card_univ] at ht
  have hw' := hL.trans_le (Nat.mul_le_mul_right (Fintype.card F) ht)
  have ha (X) (hx : X ∈ W) (Y) (hy : Y ∈ W) (i : K) :
      f X i - f Y i = (X i - Y i) ᵥ* P i := by
    rw [sub_vecMul,sub_eq_sub_iff_sub_eq_sub]
    exact congrArg (fun Z : Matrix K J F => Z i) (hb X hx Y hy).1
  obtain ⟨Q,hQ⟩ := card_pos.mp (Nat.pos_of_mul_pos_right ((Nat.zero_le _).trans_lt hw'))
  let a := Classical.arbitrary K
  refine ⟨P a,b Q,hw'.trans_le (Nat.mul_le_mul_right _ (card_le_card ?_))⟩
  intro X hX
  refine mem_filter.mpr ⟨hs (hw hX),?_⟩
  rw [← (hb X hX Q hQ).1]
  ext i j
  have hi := common_linear h (hw.trans hs) hw' P ha i a
  have eq : f X i = X i ᵥ* P a + (f X i - X i ᵥ* P i) := by
    rw [hi,add_comm,sub_add_cancel]
  exact congrFun eq j

theorem rigidity_of_frames {m L : ℕ}
    (large : Fintype.card (Matrix K I F) < L ^ Fintype.card (K × I) * Fintype.card F)
    (frames : ∀ A : Finset (Matrix K I F), m ≤ A.card → Framed A L) :
    Rigidity K I J F m :=
  fun A _ hm h => affine_piece h (frames A hm) large

end
end StrongSixShift
