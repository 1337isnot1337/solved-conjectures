import Mathlib.Combinatorics.SimpleGraph.StronglyRegular
import Mathlib.Tactic

set_option autoImplicit false

namespace Conway99.Rigidity

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G H : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel H.Adj]

def edge (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) : ℤ := if G.Adj x y then 1 else 0

def hit (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x : V) : ℤ :=
  ∑ y ∈ S, edge G x y

def mark (S : Finset V) (x : V) : ℤ := if x ∈ S then 1 else 0

def mass (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) : ℤ :=
  ∑ x ∈ S, hit G T x

omit [Fintype V] [DecidableEq V] in
lemma symm (x y : V) : edge G x y = edge G y x := by
  simp only [edge, G.adj_comm (u := x) (v := y)]

omit [Fintype V] [DecidableEq V] in
lemma hit_nonneg (S : Finset V) (x : V) : 0 ≤ hit G S x := by
  unfold hit
  apply sum_nonneg
  intro i _
  simp only [edge]
  split <;> norm_num

omit [Fintype V] [DecidableEq V] in
lemma mass_nonneg (S T : Finset V) : 0 ≤ mass G S T :=
  sum_nonneg fun x _ => hit_nonneg _ x

omit [Fintype V] [DecidableEq V] in
lemma mass_symm (S T : Finset V) : mass G S T = mass G T S := by
  unfold mass hit
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => symm _ _

omit [DecidableEq V] in
lemma degree (h : G.IsSRGWith 99 14 1 2) (x : V) : ∑ y, edge G x y = 14 := by
  simp only [edge, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rw [show univ.filter (G.Adj x) = G.neighborFinset x by ext; simp,
    SimpleGraph.card_neighborFinset_eq_degree, h.regular x]
  norm_num

lemma pair (h : G.IsSRGWith 99 14 1 2) (x y : V) :
    ∑ z, edge G z x * edge G z y =
      (if x = y then 12 else 0) + 2 - edge G x y := by
  rw [sum_congr rfl fun z _ => by rw [symm (G := G) z x, symm (G := G) z y]]
  by_cases e : x = y
  · subst y
    have d := degree h x
    simp [edge, filter_filter, ← sum_filter] at d ⊢
    exact d
  have hc : ∑ z, edge G x z * edge G y z =
      (Fintype.card (G.commonNeighbors x y) : ℤ) := by
    rw [← Set.toFinset_card]
    simp only [edge, ite_mul, one_mul, zero_mul,
      ← ite_and, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    congr 2
    ext z
    simp [SimpleGraph.mem_commonNeighbors]
  rw [hc, ite_eq_right e, edge]
  by_cases a : G.Adj x y
  · rw [h.of_adj _ _ a, ite_eq_left a]; norm_num
  · rw [h.of_not_adj e a, ite_eq_right a]; norm_num

omit [DecidableEq V] in
lemma total (h : G.IsSRGWith 99 14 1 2) (S : Finset V) :
    ∑ x, hit G S x = 14 * S.card := by
  unfold hit
  rw [sum_comm]
  simp_rw [show ∀ y, ∑ x, edge G x y = 14 from fun y =>
    (sum_congr rfl fun x _ => symm x y).trans (degree h y)]
  simp [mul_comm]

lemma moment (h : G.IsSRGWith 99 14 1 2) (S T : Finset V) :
    ∑ x, hit G S x * hit G T x =
      12 * ((S ∩ T).card : ℤ) + 2 * S.card * T.card - mass G S T := by
  unfold mass hit
  simp only [sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  simp_rw [show ∀ y, (∑ x, ∑ z ∈ T, edge G x y * edge G x z) =
    ∑ z ∈ T, ((if y = z then (12 : ℤ) else 0) + 2 - edge G y z) from
    fun y => sum_comm.trans (sum_congr rfl fun z _ => pair h y z)]
  simp only [sum_sub_distrib, sum_add_distrib, sum_ite_eq, sum_const, nsmul_eq_mul]
  rw [← sum_filter, show S.filter (· ∈ T) = S ∩ T by ext; simp]
  simp only [sum_const, nsmul_eq_mul]
  ring

omit [Fintype V] in
lemma mark_zero (S : Finset V) {x : V} (hx : x ∉ S) : mark S x = 0 := by
  simp [mark, hx]

lemma mark_sum (S : Finset V) : ∑ x, mark S x = S.card := by
  simp [mark]

lemma hit_bound (z : ℤ) : 5 * z - 6 ≤ z * z := by
  rcases le_or_gt z 2 with l | l <;> nlinarith

end Conway99.Rigidity

namespace Conway99.Transport

open Finset Conway99.Rigidity

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem good_surplus {i o j k : ℤ} (hi : 0 ≤ i) (ho : 0 ≤ o) (hj : 0 ≤ j)
    (a : i + 2 * o + j = 5) (b : o + 2 * j + k = 5)
    (ci : i = 0 ∨ 3 ≤ i) (ck : k = 0 ∨ 3 ≤ k) :
    4 + 4 * j ≤ 2 * (i - o) := by
  omega

theorem bad_surplus {i o j k : ℤ} (hi : 0 ≤ i)
    (balance : i + o = j + k) (budget : o + k ≤ 5) :
    2 * (o - i) ≤ 5 + j := by
  omega

theorem internal_bound (h : G.IsSRGWith 99 14 1 2) (S : Finset V) :
    7 * mass G S S ≤ 2 * (S.card : ℤ) ^ 2 - 34 * S.card + 594 := by
  have ha : ∀ x : V, 5 * hit G S x - 6 +
      (if x ∈ S then 6 * hit G S x - 24 else 0) ≤ hit G S x * hit G S x := by
    intro x
    split
    · have hh := hit_bound (hit G S x - 3)
      linarith
    · simpa using hit_bound (hit G S x)
  have L := sum_le_sum (s := univ) (fun x _ => ha x)
  rw [moment h, inter_self, sum_add_distrib, ← sum_filter,
    show univ.filter (· ∈ S) = S by ext; simp, sum_sub_distrib, sum_sub_distrib,
    ← mul_sum, ← mul_sum, total h] at L
  simp only [sum_const, nsmul_eq_mul, card_univ, h.card] at L
  unfold mass
  unfold mass at L
  push_cast at L
  linarith

theorem defect_lower (h : G.IsSRGWith 99 14 1 2) (S : Finset V)
    (charge : 16632 ≤ 546 * (S.card : ℤ) + 15 * mass G S S) :
    27 ≤ S.card := by
  by_contra! a
  have b : (S.card : ℤ) ≤ 26 := by omega
  have d := internal_bound h S
  nlinarith [mul_le_mul_of_nonneg_right b (Int.natCast_nonneg S.card)]

theorem fan_bound (h : G.IsSRGWith 99 14 1 2) (y : V) (U R : Finset V)
    (hu : ∀ u ∈ U, G.Adj y u) (hy : y ∉ R) (hr : ∀ x ∈ R, hit G U x = 2) :
    2 * (R.card : ℤ) ≤ U.card * (U.card - 1 : ℤ) := by
  let f := fun x => hit G U x * hit G U x - hit G U x
  have pos : ∀ x, 0 ≤ f x := by
    intro x
    dsimp [f]
    have k := hit_nonneg (G := G) U x
    rcases eq_or_lt_of_le k with e | e
    · rw [← e]; simp
    · nlinarith
  have L : ∑ x ∈ insert y R, f x ≤ ∑ x, f x := sum_le_univ_sum_of_nonneg pos
  have hy' : hit G U y = U.card := by
    unfold hit
    rw [sum_congr rfl (g := fun _ => (1 : ℤ)) (fun u m => by simp [edge, hu u m])]
    simp
  have hR : ∑ x ∈ R, f x = 2 * R.card := by
    rw [sum_congr rfl (g := fun _ => (2 : ℤ)) (fun x m => by simp [f, hr x m])]
    simp [mul_comm]
  rw [sum_insert hy, hR] at L
  dsimp only [f] at L
  rw [hy', sum_sub_distrib, moment h, total h, inter_self] at L
  linarith [mass_nonneg (G := G) U U]

def flow (B : V → V → ℤ) (P : Finset V) (y : V) : ℤ := ∑ z ∈ P, B z y

def rev (B : V → V → ℤ) (y z : V) := B z y

def admissible (s : Prop) (i o j k : ℤ) : Prop :=
  0 ≤ i ∧ 0 ≤ o ∧ 0 ≤ j ∧ i + o = j + k ∧ o + k ≤ 5 ∧
  (¬s → i + 2 * o + j = 5 ∧ o + 2 * j + k = 5 ∧ (i = 0 ∨ 3 ≤ i) ∧ (k = 0 ∨ 3 ≤ k))

def side (S P Q : Finset V) (B : V → V → ℤ) :=
  ∀ y ∈ P, admissible (y ∈ S) (flow B P y) (flow (rev B) P y)
    (flow B Q y) (flow (rev B) Q y)

omit [Fintype V] in
lemma side_bound {S P Q : Finset V} {B : V → V → ℤ} (a : side S P Q B) :
    4 * (P.card : ℤ) ≤ 9 * ∑ y ∈ P, mark S y +
      ∑ y ∈ P, ∑ z ∈ Q, (2 * mark S y - 1) * B z y := by
  have L : ∀ y ∈ P, 4 ≤ 9 * mark S y +
      (∑ z ∈ Q, (2 * mark S y - 1) * B z y) +
      2 * (flow B P y - flow (rev B) P y) := by
    intro y m
    obtain ⟨i,o,j,bal,bud,w⟩ := a y m
    rw [← mul_sum]
    change 4 ≤ 9 * mark S y + (2 * mark S y - 1) * flow B Q y + _
    by_cases e : y ∈ S
    · have h := bad_surplus i bal bud
      simp only [mark, ite_eq_left e]
      linarith
    · obtain ⟨u,v,c,d⟩ := w e
      have h := good_surplus i o j u v c d
      simp only [mark, ite_eq_right e]
      linarith
  have M := sum_le_sum L
  have eq : ∑ y ∈ P, flow B P y = ∑ y ∈ P, flow (rev B) P y := by
    unfold flow rev
    rw [sum_comm]
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_sub_distrib, eq,
    sum_const, nsmul_eq_mul] at M
  linarith

omit [Fintype V] in
theorem root_charge {S P Q : Finset V} {B : V → V → ℤ} (hB : ∀ y z, 0 ≤ B y z)
    (a : side S P Q B) (b : side S Q P (rev B)) (size : P.card + Q.card = 42) :
    168 ≤ 9 * ((∑ y ∈ P, mark S y) + ∑ z ∈ Q, mark S z) +
    2 * ∑ z ∈ Q, ∑ y ∈ P, mark S y * mark S z * B z y := by
  have l := side_bound a
  have r := side_bound b
  rw [sum_comm (s := P) (t := Q)] at l
  have h : (∑ z ∈ Q, ∑ y ∈ P, (2 * mark S y - 1) * B z y) +
      (∑ z ∈ Q, ∑ y ∈ P, (2 * mark S z - 1) * B z y) ≤
      2 * ∑ z ∈ Q, ∑ y ∈ P, mark S y * mark S z * B z y := by
    rw [← sum_add_distrib, mul_sum]
    refine sum_le_sum fun z _ => ?_
    rw [← sum_add_distrib, mul_sum]
    refine sum_le_sum fun y _ => ?_
    have e : 0 ≤ (1 - mark S y) * (1 - mark S z) :=
      mul_nonneg (by unfold mark; split <;> norm_num) (by unfold mark; split <;> norm_num)
    linarith [mul_nonneg e (hB z y)]
  unfold rev at r
  have sz : (P.card : ℤ) + Q.card = 42 := by exact_mod_cast size
  linarith

omit [Fintype V] in
lemma exchange (T S : Finset V) (f : V → ℤ) :
    ∑ y ∈ T, mark S y * f y = ∑ y ∈ S, if y ∈ T then f y else 0 := by
  simp only [mark, ite_mul, one_mul, zero_mul, ← sum_filter]
  congr 1
  ext
  simp [and_comm]

def fan (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset V) (P : V → Finset V)
    (y : V) (n : ℕ) :=
  ∃ U : Finset V, U.card = n ∧ (∀ u ∈ U, G.Adj y u) ∧
    ∀ x ∈ R, y ∈ P x → x ≠ y ∧ hit G U x = 2

lemma single_charge (h : G.IsSRGWith 99 14 1 2) (R S : Finset V) (P : V → Finset V)
    (a : ∀ y ∈ S, fan G R P y 7) :
    (∑ x ∈ R, ∑ y ∈ P x, mark S y) ≤ 21 * (S.card : ℤ) := by
  have t : ∀ x, ∑ y ∈ P x, mark S y = ∑ y ∈ S, if y ∈ P x then (1 : ℤ) else 0 :=
    fun x => by simpa using exchange (P x) S (fun _ => 1)
  simp_rw [t]
  rw [sum_comm]
  calc
    _ ≤ ∑ _y ∈ S, (21 : ℤ) := by
      refine sum_le_sum fun y m => ?_
      obtain ⟨U, c, u, f⟩ := a y m
      have l := fan_bound h y U (R.filter (fun x => y ∈ P x)) u
        (by simp only [mem_filter]; exact fun e => (f _ e.1 e.2).1 rfl)
        (fun x hx => (f x (mem_filter.mp hx).1 (mem_filter.mp hx).2).2)
      rw [c] at l
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      omega
    _ = _ := by simp [mul_comm]

omit [Fintype V] in
lemma cross_exchange (P Q S : Finset V) (B : V → V → ℤ) :
    (∑ z ∈ Q, ∑ y ∈ P, mark S y * mark S z * B z y) =
      ∑ z ∈ S, ∑ y ∈ S, if z ∈ Q ∧ y ∈ P then B z y else 0 := by
  calc
    _ = ∑ z ∈ Q, mark S z * ∑ y ∈ S, if y ∈ P then B z y else 0 := by
      refine sum_congr rfl fun z _ => ?_
      rw [← exchange P S (B z), mul_sum]
      exact sum_congr rfl fun y _ => by ring
    _ = _ := by
      rw [exchange]
      refine sum_congr rfl fun z _ => ?_
      by_cases m : z ∈ Q <;> simp [m]

lemma cross_charge (h : G.IsSRGWith 99 14 1 2) (R S : Finset V) (P Q : V → Finset V)
    (B : V → V → ℤ) (hn : ∀ y z, 0 ≤ B y z)
    (orient : ∀ y z, B y z + B z y = edge G y z)
    (a : ∀ z ∈ S, ∀ y ∈ S, 0 < B z y →
      fan G (R.filter (fun x => y ∈ P x)) Q z 6) :
    2 * (∑ x ∈ R, ∑ z ∈ Q x, ∑ y ∈ P x, mark S y * mark S z * B z y) ≤
      15 * mass G S S := by
  have e : mass G S S = 2 * (∑ z ∈ S, ∑ y ∈ S, B z y) := by
    unfold mass hit
    simp_rw [← orient, sum_add_distrib]
    rw [sum_comm (f := fun z y => B y z)]
    ring
  simp_rw [cross_exchange]
  rw [sum_comm, e]
  suffices l : (∑ z ∈ S, ∑ x ∈ R, ∑ y ∈ S,
      if z ∈ Q x ∧ y ∈ P x then B z y else 0) ≤ 15 * ∑ z ∈ S, ∑ y ∈ S, B z y by
    linarith
  rw [mul_sum]
  refine sum_le_sum fun z mz => ?_
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun y my => ?_
  rcases eq_or_lt_of_le (hn z y) with q | q
  · simp [← q]
  obtain ⟨U,c,u,f⟩ := a z mz y my q
  let T := R.filter (fun x => z ∈ Q x ∧ y ∈ P x)
  have t : ∀ x ∈ T, x ≠ z ∧ hit G U x = 2 := by
    intro x hx
    obtain ⟨r,zq,yp⟩ := mem_filter.mp hx
    exact f x (mem_filter.mpr ⟨r,yp⟩) zq
  have l := fan_bound h z U T u (fun w => (t _ w).1 rfl) (fun x hx => (t x hx).2)
  rw [c] at l
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (show (T.card : ℤ) ≤ 15 by omega) q.le

theorem transport_bound (h : G.IsSRGWith 99 14 1 2) (S : Finset V) (P Q : V → Finset V)
    (B : V → V → ℤ) (hn : ∀ y z, 0 ≤ B y z)
    (orient : ∀ y z, B y z + B z y = edge G y z)
    (hp : ∀ x ∈ Sᶜ, side S (P x) (Q x) B)
    (hq : ∀ x ∈ Sᶜ, side S (Q x) (P x) (rev B))
    (size : ∀ x ∈ Sᶜ, (P x).card + (Q x).card = 42)
    (fp : ∀ y ∈ S, fan G Sᶜ P y 7)
    (fq : ∀ z ∈ S, fan G Sᶜ Q z 7)
    (fc : ∀ z ∈ S, ∀ y ∈ S, 0 < B z y →
      fan G (Sᶜ.filter (fun x => y ∈ P x)) Q z 6) :
    16632 ≤ 546 * (S.card : ℤ) + 15 * mass G S S := by
  have l := sum_le_sum (s := Sᶜ) (fun x m => root_charge hn (hp x m) (hq x m) (size x m))
  rw [sum_const, nsmul_eq_mul, sum_add_distrib, ← mul_sum, ← mul_sum,
    sum_add_distrib] at l
  have c : (Sᶜ.card : ℤ) + S.card = 99 := by
    exact_mod_cast (card_compl_add_card S).trans h.card
  linarith [single_charge h Sᶜ S P fp, single_charge h Sᶜ S Q fq,
    cross_charge h Sᶜ S P Q B hn orient fc]

end Conway99.Transport

namespace Conway99.Transport

open Finset Conway99.Rigidity Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {B : Matrix V V ℤ} {x y : V}

def reach (B : Matrix V V ℤ) (x : V) := univ.filter fun y => (B * B) x y = 2

structure Cyclic (G : SimpleGraph V) [DecidableRel G.Adj] (B : Matrix V V ℤ) : Prop where
  nn : ∀ x y, 0 ≤ B x y
  edges : ∀ x y, B x y + B y x = edge G x y
  out : ∀ x, ∑ y, B x y = 7
  tri : ∀ x y, B y x ≤ (B * B) x y

structure Flat (B : Matrix V V ℤ) (x : V) : Prop where
  pos : ∀ y, (B * B) x y = B y x + 2 * mark (reach B x) y
  neg : ∀ y, (Bᵀ * Bᵀ) x y = B x y + 2 * mark (reach Bᵀ x) y
  comm : ∀ y, (B * Bᵀ) x y = (Bᵀ * B) x y

omit [DecidableEq V] in
lemma back (b : Cyclic G B) (h : G.IsSRGWith 99 14 1 2) : Cyclic G Bᵀ where
  nn x y := b.nn y x
  edges x y := by simpa [add_comm] using b.edges x y
  out x := by
    have e := sum_congr (s₁ := univ) rfl (fun y _ => b.edges x y)
    rw [sum_add_distrib, b.out, degree h] at e
    simp only [transpose_apply]
    linarith
  tri x y := by
    rw [← transpose_mul]
    exact b.tri y x

lemma turn (a : Flat B x) : Flat Bᵀ x where
  pos := a.neg
  neg := by simpa using a.pos
  comm := by simpa using fun y => (a.comm y).symm

omit [DecidableEq V] in
lemma binary (b : Cyclic G B) (x y : V) : B x y = 0 ∨ B x y = 1 := by
  have e := b.edges x y
  unfold edge at e
  have := b.nn x y
  have := b.nn y x
  split at e <;> omega

omit [DecidableEq V] in
lemma arc (b : Cyclic G B) (p : 0 < B x y) : G.Adj x y := by
  by_contra n
  have e := b.edges x y
  simp [edge,n] at e
  linarith [b.nn y x]

lemma sq_sum (h : G.IsSRGWith 99 14 1 2) (b : Cyclic G B) (x y : V) :
    (B * B) x y + (B * Bᵀ) x y + (Bᵀ * B) x y + (Bᵀ * Bᵀ) x y =
      (if x = y then 12 else 0) + 2 - edge G x y := by
  rw [← pair h x y]
  simp only [Matrix.mul_apply, transpose_apply, ← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  rw [← b.edges z x, ← b.edges z y]
  ring

omit [DecidableEq V] in
lemma zero_diag (b : Cyclic G B) (x : V) : (B * B) x x = 0 := by
  rw [Matrix.mul_apply]
  refine sum_eq_zero fun y _ => ?_
  have e := b.edges x y
  rcases binary b x y with q|q
  · rw [q,zero_mul]
  · have a := arc b (show 0 < B x y by omega)
    simp [q,edge,a] at e
    rw [e,mul_zero]

omit [DecidableEq V] in
lemma prod_nn {D : Matrix V V ℤ} (b : Cyclic G B) (d : Cyclic G D) (x y : V) :
    0 ≤ (B * D) x y := by
  rw [Matrix.mul_apply]
  exact sum_nonneg fun z _ => mul_nonneg (b.nn x z) (d.nn z y)

lemma apart (h : G.IsSRGWith 99 14 1 2) (b : Cyclic G B) (p : y ∈ reach B x) :
    x ≠ y ∧ ¬G.Adj x y ∧ B x y = 0 ∧ B y x = 0 ∧ (Bᵀ * Bᵀ) x y = 0 ∧
    (B * Bᵀ) x y = 0 ∧ (Bᵀ * B) x y = 0 := by
  have r := (mem_filter.mp p).2
  have n : x ≠ y := by rintro rfl; rw [zero_diag b] at r; omega
  have s := sq_sum h b x y
  rw [ite_eq_right n] at s
  have d := back b h
  have := prod_nn b d x y
  have := prod_nn d b x y
  have := prod_nn d d x y
  have := b.nn x y
  have := b.nn y x
  have e := b.edges x y
  unfold edge at e s
  by_cases u : G.Adj x y
  · rw [ite_eq_left u] at s; exfalso; omega
  · rw [ite_eq_right u] at e s; refine ⟨n,u,?_⟩; omega

lemma reach_count (h : G.IsSRGWith 99 14 1 2) (b : Cyclic G B) (a : Flat B x) :
    (reach B x).card = 21 := by
  have e : (∑ y, ∑ z, B x z * B z y) = ∑ y, (Bᵀ x y + 2 * mark (reach B x) y) :=
    sum_congr rfl fun y _ => a.pos y
  rw [sum_add_distrib, ← mul_sum, mark_sum, (back b h).out x, sum_comm] at e
  simp_rw [← mul_sum, b.out] at e
  rw [← sum_mul, b.out] at e
  omega

def outs (B : Matrix V V ℤ) (x : V) := univ.filter fun y => B x y = 1

omit [DecidableEq V] in
lemma out_count (b : Cyclic G B) (x : V) : (outs B x).card = 7 := by
  have e := b.out x
  rw [sum_congr rfl (g := fun y => if B x y = 1 then 1 else 0)
    (fun y _ => by rcases binary b x y with q|q <;> simp [q]),
    ← sum_filter, sum_const, nsmul_eq_mul] at e
  unfold outs
  omega

omit [DecidableEq V] in
lemma out_arc (b : Cyclic G B) {u : V} (m : u ∈ outs B y) : G.Adj y u :=
  arc b (by rw [(mem_filter.mp m).2]; norm_num)

lemma target_hit (h : G.IsSRGWith 99 14 1 2) (b : Cyclic G B) (p : y ∈ reach B x) :
    hit G (outs Bᵀ y) x = 2 := by
  have e : hit G (outs Bᵀ y) x = (B * B) x y + (Bᵀ * B) x y := by
    unfold hit outs
    rw [sum_filter, Matrix.mul_apply, Matrix.mul_apply, ← sum_add_distrib]
    refine sum_congr rfl fun z _ => ?_
    simp only [transpose_apply]
    rcases binary b z y with q|q <;> simp [q,b.edges]
  rw [e,(mem_filter.mp p).2,(apart h b p).2.2.2.2.2.2]
  norm_num

lemma source_hit (h : G.IsSRGWith 99 14 1 2) (b : Cyclic G B) (p : y ∈ reach Bᵀ x) :
    hit G (outs B y) x = 2 := by
  simpa using target_hit h (back b h) p

lemma reach_fans (h : G.IsSRGWith 99 14 1 2) (b : Cyclic G B) (R : Finset V) (y : V) :
    fan G R (reach B) y 7 ∧ fan G R (reach Bᵀ) y 7 := by
  constructor
  · exact ⟨outs Bᵀ y, out_count (back b h) y, fun _ m => out_arc (back b h) m,
      fun _ _ p => ⟨(apart h b p).1,target_hit h b p⟩⟩
  · exact ⟨outs B y, out_count b y, fun _ m => out_arc b m,
      fun _ _ p => ⟨(apart h (back b h) p).1,source_hit h b p⟩⟩

lemma restricted_fan (h : G.IsSRGWith 99 14 1 2) (b : Cyclic G B) (R : Finset V)
    {z : V} (e : 0 < B z y) :
    fan G (R.filter (fun x => y ∈ reach B x)) (reach Bᵀ) z 6 := by
  have m : y ∈ outs B z := mem_filter.mpr ⟨mem_univ _,by rcases binary b z y with w|w <;> omega⟩
  refine ⟨(outs B z).erase y, by rw [card_erase_of_mem m,out_count b],
    fun _ n => out_arc b (mem_of_mem_erase n), ?_⟩
  intro x r p
  refine ⟨(apart h (back b h) p).1, ?_⟩
  have l := source_hit h b p
  have t := (apart h b (mem_filter.mp r).2).2.1
  unfold hit at l ⊢
  rw [← add_sum_erase _ _ m, show edge G x y = 0 by simp [edge,t],zero_add] at l
  exact l

lemma cubic (h : G.IsSRGWith 99 14 1 2) (b : Cyclic G B) (x y : V) :
    (B * B * B) x y + (B * B * Bᵀ) x y + (B * Bᵀ * B) x y + (B * Bᵀ * Bᵀ) x y =
      12 * B x y + 14 - (B * B) x y - (B * Bᵀ) x y := by
  have e : ∀ z, B x z * (B * B) z y + B x z * (B * Bᵀ) z y +
      B x z * (Bᵀ * B) z y + B x z * (Bᵀ * Bᵀ) z y =
      (if z = y then 12 * B x z else 0) + 2 * B x z -
      B x z * B z y - B x z * Bᵀ z y := by
    intro z
    have q := sq_sum h b z y
    rw [← b.edges z y] at q
    rw [transpose_apply]
    by_cases w : z = y
    · rw [ite_eq_left w] at q ⊢
      linarith [congrArg (fun t => B x z * t) q]
    · rw [ite_eq_right w] at q ⊢
      linarith [congrArg (fun t => B x z * t) q]
  have l := sum_congr (s₁ := univ) rfl (fun z _ => e z)
  simp only [sum_sub_distrib,sum_add_distrib,sum_ite_eq',mem_univ,ite_true,← mul_sum,b.out] at l
  simp only [Matrix.mul_assoc]
  exact l

lemma third (a : Flat B x) (D : Matrix V V ℤ) (y : V) :
    (B * B * D) x y = (Bᵀ * D) x y + 2 * flow D (reach B x) y := by
  rw [Matrix.mul_apply,Matrix.mul_apply]
  unfold flow
  simp_rw [a.pos,add_mul, mul_assoc]
  simp only [mark, ite_mul, one_mul, zero_mul, sum_add_distrib, ← mul_sum, ← sum_filter]
  rw [show univ.filter (· ∈ reach B x) = reach B x by ext; simp]
  rfl

lemma interchange (a : Flat B x) (D : Matrix V V ℤ) (y : V) :
    (B * Bᵀ * D) x y = (Bᵀ * B * D) x y := by
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp_rw [a.comm]

lemma swap_last (a : Flat B y) (D : Matrix V V ℤ) (x : V) :
    (D * B * Bᵀ) x y = (D * Bᵀ * B) x y := by
  change (D * B * Bᵀ)ᵀ y x = (D * Bᵀ * B)ᵀ y x
  simp only [transpose_mul, transpose_transpose, ← Matrix.mul_assoc]
  exact interchange a Dᵀ x

lemma local_laws (h : G.IsSRGWith 99 14 1 2) (b : Cyclic G B)
    (a : Flat B x) (p : y ∈ reach B x) :
    let i := flow B (reach B x) y
    let o := flow Bᵀ (reach B x) y
    let j := flow B (reach Bᵀ x) y
    let k := flow Bᵀ (reach Bᵀ x) y
    i + o = j + k ∧ o + k ≤ 5 ∧
    (Flat B y → i + 2 * o + j = 5 ∧ o + 2 * j + k = 5) := by
  obtain ⟨_,_,xy,yx,w,u,v⟩ := apart h b p
  have t := (mem_filter.mp p).2
  have l := cubic h b x y
  have r := cubic h (back b h) x y
  have d := cubic h b y x
  have tr : ∀ M : Matrix V V ℤ, M y x = Mᵀ x y := fun _ => rfl
  rw [tr (B * B * B),tr (B * B * Bᵀ),tr (B * Bᵀ * B),tr (B * Bᵀ * Bᵀ),
    tr (B * B),tr (B * Bᵀ)] at d
  simp only [transpose_mul,transpose_transpose,← Matrix.mul_assoc] at d
  simp only [transpose_transpose,transpose_apply] at r
  have e := third a B y
  have f := third a Bᵀ y
  have g := third (turn a) B y
  have j := third (turn a) Bᵀ y
  simp only [transpose_transpose] at g j
  have m := interchange a B y
  have n := interchange a Bᵀ y
  have q : (B * B) x y ≤ (B * Bᵀ * Bᵀ) x y := by
    rw [Matrix.mul_assoc,Matrix.mul_apply,Matrix.mul_apply]
    exact sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ((back b h).tri z y) (b.nn x z)
  dsimp only
  refine ⟨by linarith, by linarith, ?_⟩
  intro ay
  have s := swap_last ay B x
  have z := swap_last ay Bᵀ x
  constructor <;> linarith

def middle (B : Matrix V V ℤ) (x y : V) :=
  (reach B x).filter (fun v => B v y = 1)

omit [DecidableEq V] in
lemma mid_card (b : Cyclic G B) (x y : V) :
    ((middle B x y).card : ℤ) = flow B (reach B x) y := by
  unfold flow middle
  rw [sum_congr rfl (g := fun z => if B z y = 1 then 1 else 0)
    (fun z _ => by rcases binary b z y with w|w <;> simp [w]),
    ← sum_filter, sum_const, nsmul_eq_mul, mul_one]

omit [DecidableEq V] in
lemma step_bound {D : Matrix V V ℤ} (b : Cyclic G B) (d : Cyclic G D) (x u y : V) :
    B x u * D u y ≤ (B * D) x y := by
  rw [Matrix.mul_apply]
  exact single_le_sum (f := fun z => B x z * D z y)
    (fun z _ => mul_nonneg (b.nn x z) (d.nn z y)) (mem_univ u)

lemma middle_hit (h : G.IsSRGWith 99 14 1 2) (b : Cyclic G B)
    (a : Flat B x) (q : (Bᵀ * B) x y = 0)
    {u : V} (mu : u ∈ middle Bᵀ y x) : hit G (middle B x y) u = 2 := by
  obtain ⟨pu, xu⟩ := mem_filter.mp mu
  change B x u = 1 at xu
  have d := back b h
  have l : (B * B) u y = 2 := by
    have e := (mem_filter.mp pu).2
    rw [← transpose_mul] at e
    exact e
  have sub : middle B x y ⊆ outs Bᵀ y := by
    intro v m
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp m).2⟩
  have low : (B * B) u y ≤ hit G (middle B x y) u := by
    rw [Matrix.mul_apply, hit, ← sum_filter_of_ne (s := univ)
      (p := fun v => v ∈ middle B x y) (f := fun v => B u v * B v y) (by
        intro v _ nv
        have uv : B u v = 1 := (binary b u v).resolve_left (left_ne_zero_of_mul nv)
        have vy : B v y = 1 := (binary b v y).resolve_left (right_ne_zero_of_mul nv)
        have j := step_bound b b x u v
        have k := step_bound d b x v y
        change B v x * B v y ≤ _ at k
        rw [q,vy,mul_one] at k
        rw [xu,uv,a.pos] at j
        by_contra e
        have r : v ∉ reach B x := fun t => e (mem_filter.mpr ⟨t,vy⟩)
        rw [mark_zero _ r] at j
        omega), show univ.filter (· ∈ middle B x y) = middle B x y by ext; simp]
    refine sum_le_sum fun v m => ?_
    have e := b.edges u v
    rw [(mem_filter.mp m).2,mul_one]
    linarith [b.nn v u]
  have up : hit G (middle B x y) u ≤ hit G (outs Bᵀ y) u :=
    sum_le_sum_of_subset_of_nonneg sub (fun v _ _ => by unfold edge; split <;> norm_num)
  rw [l] at low
  have r : y ∈ reach B u := mem_filter.mpr ⟨mem_univ _,l⟩
  linarith [target_hit h b r]

lemma cycle_bound (h : G.IsSRGWith 99 14 1 2) (b : Cyclic G B)
    (a : Flat B x) (c : Flat B y) (q : (Bᵀ * B) x y = 0)
    (r : (B * Bᵀ) x y = 0) :
    flow B (reach B x) y = 0 ∨ 3 ≤ flow B (reach B x) y := by
  have d := back b h
  have n : y ∉ middle Bᵀ y x := by
    intro m
    have e := (mem_filter.mp (mem_filter.mp m).1).2
    rw [zero_diag d] at e
    omega
  have l := fan_bound h y (middle B x y) (middle Bᵀ y x)
    (fun z m => (out_arc d (y := y) (u := z)
      (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp m).2⟩)))
    n (fun u m => middle_hit h b a q m)
  have f := third a B y
  have g := third (turn c) Bᵀ x
  rw [transpose_transpose] at g
  have e : (Bᵀ * Bᵀ * Bᵀ) y x = (B * B * B) x y := by
    rw [← transpose_mul, ← transpose_mul, transpose_apply,Matrix.mul_assoc]
  have z : (B * Bᵀ) y x = (B * Bᵀ) x y := by
    conv => lhs; change (B * Bᵀ)ᵀ x y
    rw [transpose_mul,transpose_transpose]
  rw [e,z,r] at g
  rw [q] at f
  have eq : flow Bᵀ (reach Bᵀ y) x = flow B (reach B x) y := by linarith
  rw [mid_card b,mid_card d,eq] at l
  have non : 0 ≤ flow B (reach B x) y := sum_nonneg fun v _ => b.nn v y
  by_contra! p
  have pos : 0 < flow B (reach B x) y := by omega
  nlinarith [mul_neg_of_pos_of_neg pos (sub_neg.mpr p.2)]

lemma side_of_flat (h : G.IsSRGWith 99 14 1 2) (b : Cyclic G B)
    (S : Finset V) (a : Flat B x) (good : ∀ y ∈ Sᶜ, Flat B y) :
    side S (reach B x) (reach Bᵀ x) B := by
  intro y p
  have d := back b h
  obtain ⟨bal,bud,laws⟩ := local_laws h b a p
  refine ⟨sum_nonneg fun z _ => b.nn z y, sum_nonneg fun z _ => b.nn y z,
    sum_nonneg fun z _ => b.nn z y,bal,bud,?_⟩
  intro n
  have c := good y (mem_compl.mpr n)
  obtain ⟨_,_,_,_,_,u,v⟩ := apart h b p
  have w := cycle_bound h d (turn a) (turn c)
  rw [transpose_transpose] at w
  exact ⟨(laws c).1,(laws c).2,cycle_bound h b a c v u,w u v⟩

theorem defect_mass (h : G.IsSRGWith 99 14 1 2) (b : Cyclic G B)
    (S : Finset V) (good : ∀ x ∈ Sᶜ, Flat B x) :
    16632 ≤ 546 * (S.card : ℤ) + 15 * mass G S S := by
  refine transport_bound h S (reach B) (reach Bᵀ) B b.nn b.edges
    (fun x m => side_of_flat h b S (good x m) good) ?_ ?_
    (fun y _ => (reach_fans h b Sᶜ y).1)
    (fun y _ => (reach_fans h b Sᶜ y).2)
    (fun _ _ _ _ e => restricted_fan h b Sᶜ e)
  · intro x m
    have w := side_of_flat h (back b h) S (turn (good x m))
      (fun y n => turn (good y n))
    rw [transpose_transpose] at w
    exact w
  · intro x m
    rw [reach_count h b (good x m),reach_count h (back b h) (turn (good x m))]

theorem parallel_defects (h : G.IsSRGWith 99 14 1 2) (b : Cyclic G B)
    (S : Finset V) (good : ∀ x ∈ Sᶜ, Flat B x) : 27 ≤ S.card :=
  defect_lower h S (defect_mass h b S good)

omit [DecidableRel G.Adj] [DecidableEq V] in
lemma through {C D : Matrix V V ℤ} (s : Finset V)
    (xs : ∀ u, C x u ≠ 0 → G.Adj x u) (sy : ∀ u, D u y ≠ 0 → G.Adj y u)
    (support : ∀ u, G.Adj x u → G.Adj y u → u ∈ s) :
    (C * D) x y = ∑ u ∈ s, C x u * D u y := by
  rw [Matrix.mul_apply]
  symm
  apply sum_subset (subset_univ _)
  intro u _ n
  by_contra v
  exact n (support u (xs u (left_ne_zero_of_mul v)) (sy u (right_ne_zero_of_mul v)))

omit [DecidableEq V] in
lemma one_parent (h : G.IsSRGWith 99 14 1 2) (e : G.Adj x y) :
    ∃ z, G.Adj x z ∧ G.Adj y z ∧ ∀ u, G.Adj x u → G.Adj y u → u = z := by
  have c := h.of_adj _ _ e
  rw [← Set.toFinset_card,card_eq_one] at c
  obtain ⟨z,hz⟩ := c
  have t : ∀ u, G.Adj x u ∧ G.Adj y u ↔ u = z := by
    intro u
    simpa [SimpleGraph.mem_commonNeighbors] using
      (show u ∈ (G.commonNeighbors x y).toFinset ↔ u ∈ ({z} : Finset V) by rw [hz])
  exact ⟨z,((t z).mpr rfl).1,((t z).mpr rfl).2,fun u a b => (t u).mp ⟨a,b⟩⟩

lemma two_parents (h : G.IsSRGWith 99 14 1 2) (n : x ≠ y) (e : ¬G.Adj x y) :
    ∃ u v, u ≠ v ∧ G.Adj x u ∧ G.Adj y u ∧ G.Adj x v ∧ G.Adj y v ∧
      ∀ z, G.Adj x z → G.Adj y z → z ∈ ({u,v} : Finset V) := by
  have c := h.of_not_adj n e
  rw [← Set.toFinset_card,card_eq_two] at c
  obtain ⟨u,v,ne,hu⟩ := c
  have t : ∀ z, G.Adj x z ∧ G.Adj y z ↔ z ∈ ({u,v} : Finset V) := by
    intro z
    rw [← hu]
    simp [SimpleGraph.mem_commonNeighbors]
  exact ⟨u,v,ne,((t u).mpr (by simp)).1,((t u).mpr (by simp)).2,
    ((t v).mpr (by simp)).1,((t v).mpr (by simp)).2,fun z a b => (t z).mp ⟨a,b⟩⟩

def cyclicEdges (G : SimpleGraph V) [DecidableRel G.Adj] (B : Matrix V V ℤ) :=
  (∀ i j, B i j = 0 ∨ B i j = 1) ∧ (∀ i j, B i j + B j i = edge G i j) ∧
  ∀ i j k, G.Adj i j → G.Adj j k → G.Adj k i → B i j = B j k

def parallelAt (G : SimpleGraph V) (B : Matrix V V ℤ) (x : V) :=
  ∀ u y v, x ≠ y → u ≠ v → G.Adj x u → G.Adj u y → G.Adj y v → G.Adj v x →
    B x u = B v y

omit [Fintype V] [DecidableEq V] in
lemma edge_arc (b : cyclicEdges G B) (e : B x y ≠ 0) : G.Adj x y := by
  by_contra n
  have a := b.2.1 x y
  simp [edge,n] at a
  have := b.1 y x
  have := b.1 x y
  omega

omit [Fintype V] [DecidableEq V] in
lemma flip_edges (b : cyclicEdges G B) : cyclicEdges G Bᵀ :=
  ⟨fun i j => b.1 j i,fun i j => by simpa [add_comm] using b.2.1 i j,
   fun i j k a c d => (b.2.2 k j i c.symm a.symm d.symm).symm⟩

omit [DecidableEq V] in
lemma cycle_count (h : G.IsSRGWith 99 14 1 2) (b : cyclicEdges G B) (x y : V) :
    (∑ z, B x z * B z y * B y x) = B y x := by
  by_cases n : B y x = 0
  · simp [n]
  have e := (edge_arc b n).symm
  obtain ⟨z,u,v,t⟩ := one_parent h e
  have f : (B * B) x y = B x z * B z y := by
    rw [through (G := G) {z} (fun _ q => edge_arc b q) (fun _ q => (edge_arc b q).symm)
      (fun a l r => mem_singleton.mpr (t a l r)),sum_singleton]
  rw [← sum_mul,← Matrix.mul_apply,f,b.2.2 x z y u v.symm e.symm,b.2.2 z y x v.symm e.symm u]
  rw [(b.1 y x).resolve_left n]; norm_num

omit [DecidableEq V] in
lemma directed (h : G.IsSRGWith 99 14 1 2) (b : cyclicEdges G B) : Cyclic G B where
  nn i j := by rcases b.1 i j with q|q <;> omega
  edges := b.2.1
  out i := by
    have e : ∑ j, B j i = ∑ j, B i j := by
      calc
        _ = ∑ j, ∑ k, B i k * B k j * B j i := sum_congr rfl fun j _ => (cycle_count h b i j).symm
        _ = ∑ k, B i k := by
          rw [sum_comm]
          refine sum_congr rfl fun k _ => ?_
          have g := cycle_count h (flip_edges b) i k
          simp only [transpose_apply] at g
          refine Eq.trans ?_ g
          exact sum_congr rfl fun j _ => by ring
    have l := sum_congr (s₁ := univ) rfl (fun j _ => b.2.1 i j)
    rw [sum_add_distrib, degree h,e] at l
    omega
  tri i j := by
    have e := cycle_count h b i j
    rw [← sum_mul,← Matrix.mul_apply] at e
    rcases b.1 j i with a|a
    · rw [a,Matrix.mul_apply]
      exact sum_nonneg fun z _ => mul_nonneg (by have := b.1 i z; omega) (by have := b.1 z j; omega)
    · rw [a,mul_one] at e
      omega

omit [Fintype V] [DecidableEq V] in
lemma parallel_rev (b : cyclicEdges G B) (p : parallelAt G B x) : parallelAt G Bᵀ x := by
  intro u y v n m a c d e
  have l := b.2.1 x u
  have r := b.2.1 v y
  rw [edge,ite_eq_left a] at l
  rw [edge,ite_eq_left d.symm] at r
  simp only [transpose_apply]
  linarith [p u y v n m a c d e]

lemma edge_law (h : G.IsSRGWith 99 14 1 2) (b : Cyclic G B) (e : G.Adj x y) :
    (B * B) x y = B y x ∧ (B * Bᵀ) x y = 0 ∧ (Bᵀ * B) x y = 0 := by
  have d := back b h
  have l := sq_sum h b x y
  have r := b.edges x y
  rw [ite_eq_right e.ne,edge,ite_eq_left e] at l
  rw [edge,ite_eq_left e] at r
  have q : B x y ≤ (Bᵀ * Bᵀ) x y := d.tri x y
  have u := prod_nn b d x y
  have v := prod_nn d b x y
  have w := b.tri x y
  omega

lemma paired (h : G.IsSRGWith 99 14 1 2) (b : cyclicEdges G B)
    (p : parallelAt G B x) (y : V) :
    (B * B) x y = B y x + 2 * mark (reach B x) y ∧
    (B * Bᵀ) x y = (Bᵀ * B) x y := by
  have c := directed h b
  have d := back c h
  by_cases n : x = y
  · subst y
    have z := zero_diag c x
    have w : B x x = 0 := by
      have l := b.2.1 x x
      simp [edge] at l
      omega
    constructor
    · simp [mark,reach,z,w]
    · have eq : ∀ i j, B i j * B i j = B i j := by
        intro i j
        rcases b.1 i j with l|l <;> simp [l]
      simp only [Matrix.mul_apply,transpose_apply,eq]
      exact (c.out x).trans (d.out x).symm
  by_cases e : G.Adj x y
  · obtain ⟨z,u,v⟩ := edge_law h c e
    have r : y ∉ reach B x := fun m => (apart h c m).2.1 e
    rw [mark_zero _ r,z,u,v]
    simp
  obtain ⟨u,v,m,xu,yu,xv,yv,s⟩ := two_parents h n e
  have t := p u y v n m xu yu.symm yv xv.symm
  have t' := p v y u n m.symm xv yv.symm yu xu.symm
  have a : ∀ {C D : Matrix V V ℤ}, cyclicEdges G C → cyclicEdges G D →
      (C * D) x y = C x u * D u y + C x v * D v y := by
    intro C D f g
    rw [through (G := G) {u,v} (fun _ q => edge_arc f q) (fun _ q => (edge_arc g q).symm) s,
      sum_pair m]
  have z : B y x = 0 := by by_contra q; exact e (edge_arc b q).symm
  constructor
  · have f : (B * B) x y = 2 * (B x u * B x v) := by
      rw [a b b,← t,← t']; ring
    have g : B x u * B x v = 0 ∨ B x u * B x v = 1 := by
      rcases b.1 x u with l|l <;> simp [l,b.1 x v]
    rcases g with w|w <;> simp [mark,reach,f,w,z]
  · have r := parallel_rev b p u y v n m xu yu.symm yv xv.symm
    have r' := parallel_rev b p v y u n m.symm xv yv.symm yu xu.symm
    simp only [transpose_apply] at r r'
    rw [a b (flip_edges b),a (flip_edges b) b]
    simp only [transpose_apply]
    rw [t,t',r,r']
    ring

theorem square_mass (h : G.IsSRGWith 99 14 1 2) (b : cyclicEdges G B)
    (S : Finset V) (good : ∀ x ∈ Sᶜ, parallelAt G B x) :
    16632 ≤ 546 * (S.card : ℤ) + 15 * mass G S S := by
  apply defect_mass h (directed h b) S
  intro x m
  have d := paired h b (good x m)
  exact ⟨fun y => (d y).1,fun y => (paired h (flip_edges b) (parallel_rev b (good x m)) y).1,
    fun y => (d y).2⟩

theorem square_defects (h : G.IsSRGWith 99 14 1 2) (b : cyclicEdges G B)
    (S : Finset V) (good : ∀ x ∈ Sᶜ, parallelAt G B x) : 27 ≤ S.card :=
  defect_lower h S (square_mass h b S good)

inductive Step (G : SimpleGraph V) (S : Finset V) : V × V → V × V → Prop
  | triangle (x u y : V) : G.Adj x u → G.Adj u y → G.Adj y x → Step G S (x,u) (u,y)
  | square (x u y v : V) : x ∉ S → x ≠ y → u ≠ v → G.Adj x u → G.Adj u y →
      G.Adj y v → G.Adj v x → Step G S (x,u) (v,y)

def move (G : SimpleGraph V) (S : Finset V) (d e : V × V) :=
  Step G S d e ∨ Step G S d.swap e.swap

def orientedMove (T : V × V → V × V → Prop) (d e : V × V) :=
  T d e ∨ T d.swap e.swap

omit [DecidableEq V] in
lemma orient_classes (T : V × V → V × V → Prop)
    (no : ∀ i j, G.Adj i j → ¬ Relation.EqvGen (orientedMove T) (i,j) (j,i)) :
    ∃ D : Matrix V V ℤ, (∀ i j, D i j = 0 ∨ D i j = 1) ∧
      (∀ i j, D i j + D j i = edge G i j) ∧
      ∀ i j k l, G.Adj i j → G.Adj k l → T (i,j) (k,l) → D i j = D k l := by
  let f := Fintype.equivFin (V × V)
  let c := fun d : V × V => f (Quot.mk (orientedMove T) d).out
  have diff : ∀ i j, G.Adj i j → c (i,j) ≠ c (j,i) := by
    intro i j e eq
    have r := f.injective eq
    apply no i j e
    apply Quot.eqvGen_exact
    exact (Quot.out_eq _).symm.trans ((congrArg (Quot.mk (orientedMove T)) r).trans (Quot.out_eq _))
  let D : Matrix V V ℤ := Matrix.of fun i j =>
    if G.Adj i j ∧ c (i,j) < c (j,i) then 1 else 0
  have same : ∀ i j k l, G.Adj i j → G.Adj k l → T (i,j) (k,l) →
      D i j = D k l := by
    intro i j k l e a t
    have q : c (i,j) = c (k,l) :=
      congrArg (fun z : Quot (orientedMove T) => f z.out) (Quot.sound (Or.inl t))
    have r : c (j,i) = c (l,k) :=
      congrArg (fun z : Quot (orientedMove T) => f z.out)
        (Quot.sound (show orientedMove T (j,i) (l,k) from Or.inr t))
    simp [D,e,a,q,r]
  refine ⟨D,?_,?_,same⟩
  · intro i j
    simp only [D,Matrix.of_apply]
    split <;> simp
  · intro i j
    by_cases e : G.Adj i j
    · rcases lt_or_gt_of_ne (diff i j e) with l | l
      · simp [D,edge,e,e.symm,l,not_lt.mpr l.le]
      · simp [D,edge,e,e.symm,l,not_lt.mpr l.le]
    · simp [D,edge,e,show ¬ G.Adj j i from fun a => e a.symm]

theorem reversal_of_mass (h : G.IsSRGWith 99 14 1 2) (S : Finset V)
    (small : 546 * (S.card : ℤ) + 15 * mass G S S < 16632) :
    ∃ x u, G.Adj x u ∧ Relation.EqvGen (move G S) (x,u) (u,x) := by
  by_contra! no
  obtain ⟨D,bits,o,same⟩ := orient_classes (G := G) (Step G S) no
  have b : cyclicEdges G D :=
    ⟨bits,o,fun i j k e a d => same i j j k e a (.triangle i j k e a d)⟩
  have cnt := square_mass h b S (fun x hx u y v n m xu uy yv vx =>
    same x u v y xu yv.symm (.square x u y v (mem_compl.mp hx) n m xu uy yv vx))
  omega

theorem forced_reversal (h : G.IsSRGWith 99 14 1 2) (S : Finset V) (small : S.card ≤ 26) :
    ∃ x u, G.Adj x u ∧ Relation.EqvGen (move G S) (x,u) (u,x) := by
  apply reversal_of_mass h S
  by_contra! e
  have := defect_lower h S e
  omega

end Conway99.Transport
