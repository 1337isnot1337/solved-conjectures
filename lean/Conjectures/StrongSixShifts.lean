import Conjectures.StrongSixShift
import Conjectures.StrongSixIncidence
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

/-!
# Selecting the additive shifts in the strong six-cycle construction

Each choice of labels specifies a set of potential edges and one
target value for the random shift at each such edge. Bound all the
resulting agreement counts at once by an exponential moment.
-/

namespace StrongSixShift
open Finset Matrix Real
open scoped Classical
noncomputable section

section Shifts
variable {Z T I : Type} [Fintype Z] [DecidableEq Z] [Fintype T] [Nonempty T]

private theorem shift_cost (v : T) :
    ∑ x : T, exp (if x = v then 1 else 0) ≤
      Fintype.card T * exp (2 / Fintype.card T) := by
  have h : exp (1/8) ≤ 1 / (1 - 1/8) :=
    exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
  have he : exp 1 ≤ 3 := by
    calc
      exp 1 = exp (1/8)^8 := by rw [← exp_nat_mul]; norm_num
      _ ≤ (1 / (1 - 1/8))^8 := pow_le_pow_left₀ (exp_pos _).le h _
      _ ≤ 3 := by norm_num
  have ht : (0:ℝ) < Fintype.card T := Nat.cast_pos.mpr Fintype.card_pos
  calc
    _ ≤ ∑ x : T, (1 + if x = v then (2 : ℝ) else 0) := sum_le_sum fun x _ => by
      split
      · linarith
      · simp
    _ = (Fintype.card T : ℝ) + 2 := by rw [sum_add_distrib]; simp
    _ = Fintype.card T * (2 / (Fintype.card T : ℝ) + 1) := by
      rw [mul_add,mul_div_cancel₀ _ ht.ne',mul_one,add_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_one_le_exp _) ht.le

private theorem shift_moment (W : Finset Z) (v : Z → T) {θ : ℝ}
    (small : 4*(W.card : ℝ) ≤ Fintype.card T * θ) :
    ∑ q : Z → T, exp ((W.filter fun z => q z = v z).card : ℝ) ≤
      Fintype.card (Z → T) * exp (θ/2) := by
  let g (z : Z) (x : T) := exp (if z ∈ W then (if x = v z then 1 else 0) else 0)
  have law (q : Z → T) : exp ((W.filter fun z => q z = v z).card : ℝ) =
      ∏ z, g z (q z) := by
    unfold g
    rw [← exp_sum,← sum_filter]
    simp [sum_boole]
  simp_rw [law]
  rw [← Fintype.prod_sum g]
  calc
    _ ≤ ∏ z, (Fintype.card T * exp (if z ∈ W then 2 / Fintype.card T else 0)) := by
      apply prod_le_prod₀
      · exact fun _ _ => sum_nonneg fun _ _ => (exp_pos _).le
      · intro z _
        by_cases hz : z ∈ W
        · simp only [g,hz,ite_true]
          exact shift_cost (v z)
        simp [g,hz]
    _ = Fintype.card (Z → T) * exp (W.card * (2 / Fintype.card T)) := by
      rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fun,Nat.cast_pow,
        ← exp_sum,← sum_filter]
      simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      rw [exp_le_exp,← mul_div_assoc,div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
      linarith

/-- Simultaneous agreement bound on arbitrary subsets of the coordinates.
The tests may overlap. -/
theorem sparse_shifts (S : Finset I) (W : I → Finset Z) (v : I → Z → T) {θ : ℝ}
    (small : ∀ i ∈ S, 4*((W i).card : ℝ) ≤ Fintype.card T * θ)
    (many : (S.card : ℝ) ≤ exp (θ/2)) :
    ∃ q : Z → T, ∀ i ∈ S, (((W i).filter fun z => q z = v i z).card : ℝ) ≤ θ := by
  by_contra! bad
  let cost (q : Z → T) (i : I) := exp (((W i).filter fun z => q z = v i z).card : ℝ)
  have over (q) : exp θ < ∑ i ∈ S, cost q i := by
    obtain ⟨i,hi,h⟩ := bad q
    refine lt_of_lt_of_le ?_ (single_le_sum (f := cost q) (fun j _ => (exp_pos _).le) hi)
    exact exp_lt_exp.mpr h
  have lower : (Fintype.card (Z → T) : ℝ) * exp θ < ∑ q, ∑ i ∈ S, cost q i := by
    simpa only [sum_const,card_univ,nsmul_eq_mul] using
      sum_lt_sum_of_nonempty univ_nonempty (fun q _ => over q)
  apply lower.not_ge
  rw [sum_comm]
  calc
    _ ≤ ∑ _i ∈ S, ((Fintype.card (Z → T) : ℝ) * exp (θ/2)) :=
      sum_le_sum fun i hi => shift_moment (W i) (v i) (small i hi)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right many (by positivity)).trans_eq ?_
      rw [mul_left_comm,← exp_add,add_halves]

end Shifts

section Pairs
variable {X S Y T : Type} [Fintype X] [Fintype Y] [Fintype T] [Fintype S]
    [AddCommGroup Y] [AddCommGroup T]

private abbrev Choices (X Y T : Type) (C : Finset S) :=
  (X → Option (Y × T)) × (↥C → Option (Y × T))

omit [AddCommGroup Y] [AddCommGroup T] [Fintype S] in
private theorem choice_count (C : Finset S) (hc : C.card ≤ Fintype.card X) :
    Fintype.card (Choices X Y T C) ≤
      (Fintype.card Y * Fintype.card T + 1)^(2*Fintype.card X) := by
  unfold Choices
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,Fintype.card_option,
    Fintype.card_prod,Fintype.card_coe,← pow_add]
  exact Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)

/-- Label the active left indices and the allowed right indices. Find
shifts which give at most θ edges for every choice with fewer than m
active left indices. -/
theorem selected_pairs [DecidableEq Y] (C : Finset S) (line : X → S → Y) (m : ℕ) {θ : ℝ}
    (hc : C.card ≤ Fintype.card X)
    (small : ∀ (A : Finset X) (f : X → Y) (g : S → Y), A.card < m →
      4*(((A ×ˢ C).filter fun z => f z.1 = line z.1 z.2 + g z.2).card : ℝ) ≤
        Fintype.card T * θ)
    (many : ((Fintype.card Y : ℝ) * Fintype.card T + 1)^(2*Fintype.card X) ≤ exp (θ/2)) :
    ∃ ξ : X → S → T, ∀ (A : Finset X) (f : X → Y × T) (g : S → Y × T), A.card < m →
      (((A ×ˢ C).filter fun z => (f z.1).1 = line z.1 z.2 + (g z.2).1 ∧
        (f z.1).2 = (g z.2).2 + ξ z.1 z.2).card : ℝ) ≤ θ := by
  let D := Choices X Y T C
  let active (i : D) := univ.filter fun x => (i.1 x).isSome
  let left (i : D) (x : X) := (i.1 x).getD (0,0)
  let right (i : D) (s : S) :=
    if h : s ∈ C then (i.2 ⟨s,h⟩).getD (0,0) else (0,0)
  let W (i : D) := ((active i) ×ˢ C).filter fun z =>
    (left i z.1).1 = line z.1 z.2 + (right i z.2).1
  let v (i : D) (z : X × S) := (left i z.1).2 - (right i z.2).2
  let tests := univ.filter fun i : D => (active i).card < m
  have ht : (tests.card : ℝ) ≤ exp (θ/2) := by
    refine le_trans ?_ many
    exact_mod_cast tests.card_le_univ.trans (choice_count (Y:=Y) (T:=T) C hc)
  have hs (i) (hi : i ∈ tests) : 4*((W i).card : ℝ) ≤ Fintype.card T * θ :=
    small (active i) (fun x => (left i x).1) (fun s => (right i s).1) (mem_filter.mp hi).2
  obtain ⟨q,hq⟩ := sparse_shifts tests W v hs ht
  refine ⟨fun x s => q (x,s),?_⟩
  intro A f g ha
  let i : D := (fun x => if x ∈ A then some (f x) else none,fun s => some (g s.1))
  have hi : active i = A := by
    ext x
    by_cases h : x ∈ A <;> simp [active,i,h]
  have hin : i ∈ tests := mem_filter.mpr ⟨mem_univ _,by rw [hi]; exact ha⟩
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (hq i hin)
  intro z hz
  obtain ⟨hmem,h₁,h₂⟩ := mem_filter.mp hz
  obtain ⟨hx,hs⟩ := mem_product.mp hmem
  have hl : left i z.1 = f z.1 := by simp [left,i,hx]
  have hr : right i z.2 = g z.2 := by simp [right,i,hs]
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨by rw [hi]; exact hmem,?_⟩,?_⟩
  · rw [hl,hr]
    exact h₁
  unfold v
  rw [hl,hr]
  exact (sub_eq_iff_eq_add'.mpr h₂).symm

end Pairs

section Lifts

/-- Edge count for a finite bipartite graph. -/
def edgeCount {X Y : Type} [Fintype X] [Fintype Y] (E : X → Y → Prop) :=
  (univ.filter fun z : X × Y => E z.1 z.2).card

private theorem labels {X Y : Type} [Zero Y] (P : X × Y → Prop)
    (single : ∀ x y, P x → P y → x.1 = y.1 → x = y) :
    ∃ f : X → Y, ∀ x, P x → f x.1 = x.2 := by
  have h (x : X) : ∃ y : Y, ∀ z : Y, P (x,z) → y = z := by
    by_cases hp : ∃ y : Y, P (x,y)
    · obtain ⟨y,hy⟩ := hp
      exact ⟨y,fun z hz => congrArg Prod.snd (single _ _ hy hz rfl)⟩
    exact ⟨0,fun z hz => (hp ⟨z,hz⟩).elim⟩
  choose f hf using h
  exact ⟨f,fun x hx => hf x.1 x.2 hx⟩

variable {K I J F T : Type} [Field F] [Fintype F] [Fintype K] [Fintype I] [Fintype J]
    [DecidableEq K] [DecidableEq I] [AddCommGroup T] [Fintype T]

set_option maxHeartbeats 500000 in
/-- One shift table bounds all strong subgraphs, including those
with isolated vertices. Only potential edges on small active sets
need to be estimated. -/
theorem choose_shifts (C : Finset (Matrix I J F)) {m : ℕ} {θ : ℝ}
    (hc : C.card ≤ Fintype.card (Matrix K I F))
    (sep : Separates K (C : Set (Matrix I J F))) (rig : Rigidity K I J F m)
    (small : ∀ (A : Finset (Matrix K I F)) (f : Matrix K I F → Matrix K J F)
      (g : Matrix I J F → Matrix K J F), A.card < m →
      4*(incidences f g A C : ℝ) ≤ Fintype.card T * θ)
    (many : ((Fintype.card (Matrix K J F) : ℝ) * Fintype.card T + 1)^
      (2*Fintype.card (Matrix K I F)) ≤ exp (θ/2)) :
    ∃ ξ : Matrix K I F → Matrix I J F → T,
      ∀ E : Left K I J F T → Right K I J F T → Prop,
        Strong E → Lifted E (C : Set _) ξ → (edgeCount E : ℝ) ≤ θ := by
  obtain ⟨ξ,hξ⟩ := selected_pairs (T:=T) (Y:=Matrix K J F) C (fun X : Matrix K I F => fun S => X*S) m hc small many
  refine ⟨ξ,?_⟩
  intro E h hl
  let V := univ.filter fun x => ∃ s, E x s
  let A := V.image Prod.fst
  have ha : A.card < m := card_image_le.trans_lt
    (active_bound h hl sep rig V (fun _ hx => (mem_filter.mp hx).2))
  obtain ⟨f,hf⟩ := labels (fun x => ∃ s, E x s) (by
    rintro x y ⟨s,hx⟩ ⟨t,hy⟩
    exact left_unique h hl hx hy)
  obtain ⟨g,hg⟩ := labels (fun s => ∃ x, E x s) (by
    rintro s t ⟨x,hx⟩ ⟨y,hy⟩
    exact right_unique h hl hx hy)
  refine le_trans (Nat.cast_le.mpr ?_) (hξ A f g ha)
  unfold edgeCount
  apply card_le_card_of_injOn (fun z => (z.1.1,z.2.1))
  · intro z hz
    have he := (mem_filter.mp hz).2
    obtain ⟨hs,h₁,h₂⟩ := hl he
    have hx : z.1.1 ∈ A := mem_image.mpr ⟨z.1,mem_filter.mpr ⟨mem_univ _,z.2,he⟩,rfl⟩
    refine mem_filter.mpr ⟨mem_product.mpr ⟨hx,hs⟩,?_⟩
    simp only [hf _ ⟨z.2,he⟩,hg _ ⟨z.1,he⟩]
    exact ⟨h₁,h₂⟩
  · intro z hz w hw he
    have hz' := (mem_filter.mp hz).2
    have hw' := (mem_filter.mp hw).2
    have he' : z.1.1 = w.1.1 ∧ z.2.1 = w.2.1 := Prod.mk.inj he
    exact Prod.ext (left_unique h hl hz' hw' he'.1)
      (right_unique h hl hz' hw' he'.2)

end Lifts

end
end StrongSixShift
