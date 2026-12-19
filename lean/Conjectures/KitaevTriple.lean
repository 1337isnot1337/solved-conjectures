import Conjectures.KitaevTours
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Joining three good odd tours

Choose one step per tour, controlling all three exchange costs at once.
The extremal case follows from the impossibility of covering a product
by three disjoint, nonempty sets of bad pairs in the three projections.
-/

namespace KitaevTours
open Finset
open scoped Classical
noncomputable section

section Selection
variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    [Nonempty I] [Nonempty J] [Nonempty K]

private theorem high_pair (p : I → J → ℤ) {m : ℤ} (hm : 0 < m)
    (h : 4 * Fintype.card I * Fintype.card J * m ≤ 3 * m * ∑ i, ∑ j, p i j) :
    ∃ i j, 1 < p i j := by
  by_contra! low
  have he : (∑ i, ∑ j, p i j) ≤ (Fintype.card I : ℤ) * Fintype.card J := by
    simpa using sum_le_sum (s := univ) (fun i _ => sum_le_sum (s := univ)
      (fun j _ => low i j))
  have hpos : 0 < (Fintype.card I : ℤ) * Fintype.card J * m :=
    mul_pos (mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr Fintype.card_pos)) hm
  linarith only [hpos, h, mul_le_mul_of_nonneg_left he hm.le]

/-- If all exchange costs are at least one and each of the three mean
costs is at most 4/3, a single triple attains one in every pair. -/
theorem triple_selection (p : I → J → ℤ) (q : J → K → ℤ) (r : I → K → ℤ)
    (hp : ∀ i j, 1 ≤ p i j) (hq : ∀ j k, 1 ≤ q j k) (hr : ∀ i k, 1 ≤ r i k)
    (mp : 3 * (∑ i, ∑ j, p i j) ≤ 4 * (Fintype.card I : ℤ) * Fintype.card J)
    (mq : 3 * (∑ j, ∑ k, q j k) ≤ 4 * (Fintype.card J : ℤ) * Fintype.card K)
    (mr : 3 * (∑ i, ∑ k, r i k) ≤ 4 * (Fintype.card I : ℤ) * Fintype.card K) :
    ∃ i j k, p i j = 1 ∧ q j k = 1 ∧ r i k = 1 := by
  by_contra fail
  let c (x : I × J × K) := p x.1 x.2.1 + q x.2.1 x.2.2 + r x.1 x.2.2
  have hl (x : I × J × K) (_ : x ∈ univ) : 4 ≤ c x := by
    obtain ⟨i,j,k⟩ := x
    have hn : ¬(p i j = 1 ∧ q j k = 1 ∧ r i k = 1) := fun h => fail ⟨i,j,k,h⟩
    change 4 ≤ p i j + q j k + r i k
    specialize hp i j
    specialize hq j k
    specialize hr i k
    omega
  have pi : (0:ℤ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
  have pj : (0:ℤ) < Fintype.card J := Nat.cast_pos.mpr Fintype.card_pos
  have pk : (0:ℤ) < Fintype.card K := Nat.cast_pos.mpr Fintype.card_pos
  have up := mul_le_mul_of_nonneg_left mp pk.le
  have uq := mul_le_mul_of_nonneg_left mq pi.le
  have ur := mul_le_mul_of_nonneg_left mr pj.le
  have equality : (∑ _x : I × J × K, (4:ℤ)) = ∑ x, c x := by
    refine le_antisymm (sum_le_sum hl) ?_
    simp only [Fintype.sum_prod_type, c, sum_add_distrib, sum_const, card_univ,
      Fintype.card_prod, Nat.cast_mul, nsmul_eq_mul, ← mul_sum]
    linarith only [up,uq,ur]
  have total (i j k) : p i j + q j k + r i k = 4 :=
    ((sum_eq_sum_iff_of_le hl).mp equality (i,j,k) (mem_univ _)).symm
  simp only [Fintype.sum_prod_type, c, sum_add_distrib, sum_const, card_univ,
    Fintype.card_prod, Nat.cast_mul, nsmul_eq_mul, ← mul_sum] at equality
  obtain ⟨i,j,hij⟩ := high_pair p pk (by linarith only [equality,uq,ur])
  obtain ⟨j',k,hjk⟩ := high_pair q pi (by linarith only [equality,up,ur])
  obtain ⟨i',k',hik⟩ := high_pair r pj (by linarith only [equality,up,uq])
  -- Each witness excludes a bad pair sharing either of its two entries.
  have ht := total i' j k
  linarith only [ht, total i' j k', total i j k, total i' j' k,
    hij, hjk, hik, hq j k', hr i k, hp i' j']
end Selection

/-- A rooted nonempty list. Costs are evaluated by the existing tour walk. -/
structure Tour (V : Type*) where
  root : V
  tail : List V

namespace Tour
variable {V : Type*}

def nodes (T : Tour V) := T.root :: T.tail

def price (T : Tour V) (D : Costs V) := D.cost T.root T.root T.tail

/-- Oriented as in the list. The cost of (a,b) is D.c b a. -/
private def links (u z : V) : List V → List (V × V)
  | [] => [(u,z)]
  | v :: vs => (u,v) :: links v z vs

private theorem links_length (u z : V) (vs : List V) :
    (links u z vs).length = vs.length + 1 := by
  induction vs generalizing u with
  | nil => rfl
  | cons v vs ih => simp [links,ih]

private abbrev Steps (T : Tour V) := Fin (links T.root T.root T.tail).length

private instance (T : Tour V) : Nonempty T.Steps :=
  ⟨⟨0,by rw [links_length]; omega⟩⟩

private def step (T : Tour V) (i : T.Steps) :=
  (links T.root T.root T.tail).get i

private theorem size (T : Tour V) : Fintype.card T.Steps = T.nodes.length := by
  unfold Steps
  rw [Fintype.card_fin, links_length, nodes, List.length_cons]

private theorem sum_get {α : Type*} (l : List α) (f : α → ℤ) :
    (∑ i, f (l.get i)) = (l.map f).sum := by
  rw [← Fin.sum_ofFn]
  exact congrArg List.sum (List.ofFn_getElem_eq_map l f)

private theorem balance (u z : V) (vs : List V) (f : V → ℤ) :
    ((links u z vs).map (fun e => f e.1)).sum + f z =
      ((links u z vs).map (fun e => f e.2)).sum + f u := by
  induction vs generalizing u with
  | nil => simp [links, add_comm]
  | cons v vs ih =>
    simp only [links, List.map_cons, List.sum_cons]
    linarith [ih v]

private theorem step_sum (T : Tour V) (f : V → ℤ) :
    ∑ i, f (T.step i).1 = ∑ i, f (T.step i).2 := by
  unfold step
  rw [sum_get _ (fun e : V × V => f e.1), sum_get _ (fun e : V × V => f e.2)]
  exact add_right_cancel (balance _ _ _ _)

variable (D : Costs V)

private theorem cost_sum (u z : V) (vs : List V) :
    ((links u z vs).map (fun e => (D.c e.2 e.1 : ℤ))).sum = D.cost u z vs := by
  induction vs generalizing u with
  | nil => simp [links, Costs.cost]
  | cons v vs ih => simp [links, Costs.cost, ih]

private theorem prices (T : Tour V) :
    ∑ i, (D.c (T.step i).2 (T.step i).1 : ℤ) = T.price D := by
  unfold step
  rw [sum_get _ (fun e : V × V => (D.c e.2 e.1 : ℤ))]
  exact cost_sum D _ _ _

private def delta (S T : Tour V) (i : S.Steps) (j : T.Steps) : ℤ :=
  (D.c (T.step j).2 (S.step i).1 : ℤ) + D.c (S.step i).2 (T.step j).1 -
    D.c (S.step i).2 (S.step i).1 - D.c (T.step j).2 (T.step j).1

private theorem exchange_sum (S T : Tour V) :
    (∑ i, ∑ j, delta D S T i j) ≤
      2 * (S.nodes.length : ℤ) * T.nodes.length -
      (T.nodes.length : ℤ) * S.price D - (S.nodes.length : ℤ) * T.price D := by
  have he : (∑ i, ∑ j, (D.c (T.step j).2 (S.step i).1 : ℤ)) +
      (∑ i, ∑ j, (D.c (S.step i).2 (T.step j).1 : ℤ)) ≤
      2 * (S.nodes.length : ℤ) * T.nodes.length := by
    have h₁ (i : S.Steps) := T.step_sum (fun x => (D.c x (S.step i).1 : ℤ))
    have h₂ (j : T.Steps) := S.step_sum (fun x => (D.c x (T.step j).1 : ℤ))
    rw [sum_comm (f := fun i j => (D.c (S.step i).2 (T.step j).1 : ℤ))]
    simp_rw [← h₁, ← h₂]
    rw [sum_comm (f := fun j i => (D.c (S.step i).1 (T.step j).1 : ℤ)),
      ← sum_add_distrib]
    simp_rw [← sum_add_distrib]
    refine le_trans (b := ∑ _i : S.Steps, ∑ _j : T.Steps, (2:ℤ)) ?_ ?_
    · refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      by_cases h : (T.step j).1 = (S.step i).1
      · simp [h,D.diag]
      have hh := D.pair _ _ h
      omega
    simp only [sum_const, card_univ, size, nsmul_eq_mul]
    exact le_of_eq (by ring)
  simp only [delta, sum_sub_distrib, sum_add_distrib, prices, sum_const, card_univ, size,
    nsmul_eq_mul, ← mul_sum]
  linarith

private theorem price_append (x y z : V) (xs ys : List V) :
    D.cost x z (xs ++ y :: ys) = D.cost x y xs + D.cost y z ys := by
  induction xs generalizing x with
  | nil => rfl
  | cons v xs ih => simp only [List.cons_append, Costs.cost, ih, add_assoc]

private theorem cut_path (u z : V) (xs ys : List V) {a b : V}
    (h : (a,b) ∈ links u z xs) :
    ∃ w : List V, (a :: b :: w).Perm ((u :: xs) ++ (z :: ys)) ∧
      D.c b a + D.cost b a w = D.cost u z xs + D.cost z u ys := by
  induction xs generalizing u ys with
  | nil =>
    simp only [links, List.mem_singleton, Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨ys,List.Perm.refl _,rfl⟩
  | cons v xs ih =>
    rcases List.mem_cons.mp h with head|tail
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj head
      refine ⟨xs ++ z :: ys,List.Perm.refl _,?_⟩
      rw [price_append, Costs.cost, add_assoc]
    obtain ⟨w,hw,he⟩ := ih v (ys ++ [u]) tail
    refine ⟨w,hw.trans ?_,?_⟩
    · apply List.perm_iff_count.mpr
      intro x
      simp only [List.count_append, List.count_cons, List.count_nil]
      omega
    rw [price_append, Costs.cost] at he
    rw [Costs.cost]
    omega

private theorem cut (T : Tour V) (ht : 2 ≤ T.nodes.length) (i : T.Steps) :
    ∃ w : List V, ((T.step i).1 :: (T.step i).2 :: w).Perm T.nodes ∧
      D.c (T.step i).2 (T.step i).1 +
        D.cost (T.step i).2 (T.step i).1 w = T.price D := by
  have h : T.step i ∈ links T.root T.root T.tail := List.get_mem _ _
  generalize T.step i = e at h ⊢
  obtain ⟨a,b⟩ := e
  obtain ⟨u,vs⟩ := T
  cases vs with
  | nil => simp [nodes] at ht
  | cons v vs =>
    change (a,b) ∈ (u,v) :: links v u vs at h
    rcases List.mem_cons.mp h with head|tail
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj head
      exact ⟨vs,List.Perm.refl _,rfl⟩
    obtain ⟨w,hw,he⟩ := cut_path D v u vs [] tail
    refine ⟨w,hw.trans List.perm_append_comm,?_⟩
    simp only [price, Costs.cost] at he ⊢
    omega

private theorem splice_pair (S T : Tour V) (hs : 2 ≤ S.nodes.length)
    (ht : 2 ≤ T.nodes.length) (i : S.Steps) (j : T.Steps) :
    ∃ U : Tour V, U.nodes.Perm (S.nodes ++ T.nodes) ∧
      (U.price D : ℤ) = S.price D + (T.price D : ℤ) + delta D S T i j := by
  obtain ⟨xs,px,hx⟩ := cut D S hs i
  obtain ⟨ys,py,hy⟩ := cut D T ht j
  refine ⟨⟨(S.step i).1, (T.step j).2 :: (ys ++ (T.step j).1 :: (S.step i).2 :: xs)⟩,
    List.Perm.trans ?_ (px.append py),?_⟩
  · apply List.perm_iff_count.mpr
    intro x
    simp only [nodes, List.count_append, List.count_cons]
    omega
  simp only [price, Costs.cost, price_append, delta] at hx hy ⊢
  omega

private theorem splice_three (S T U : Tour V)
    (hs : 2 ≤ S.nodes.length) (ht : 2 ≤ T.nodes.length) (hu : 2 ≤ U.nodes.length)
    (i : S.Steps) (j : T.Steps) (k : U.Steps)
    (hst : delta D S T i j = 1) (htu : delta D T U j k = 1) (hsu : delta D S U i k = 1) :
    ∃ W : Tour V, W.nodes.Perm (S.nodes ++ T.nodes ++ U.nodes) ∧
      W.price D ≤ S.price D + T.price D + U.price D + 1 := by
  obtain ⟨xs,px,hx⟩ := cut D S hs i
  obtain ⟨ys,py,hy⟩ := cut D T ht j
  obtain ⟨zs,pz,hz⟩ := cut D U hu k
  let P : Tour V := ⟨(S.step i).1, (T.step j).2 :: (ys ++ (T.step j).1 ::
    (U.step k).2 :: (zs ++ (U.step k).1 :: (S.step i).2 :: xs))⟩
  let Q : Tour V := ⟨(S.step i).1, (U.step k).2 :: (zs ++ (U.step k).1 ::
    (T.step j).2 :: (ys ++ (T.step j).1 :: (S.step i).2 :: xs))⟩
  have he : P.price D + Q.price D = 2 * (S.price D + T.price D + U.price D) + 3 := by
    simp only [P, Q, price, Costs.cost, price_append, delta] at hx hy hz hst htu hsu ⊢
    omega
  have bound : P.price D ≤ S.price D + T.price D + U.price D + 1 ∨
      Q.price D ≤ S.price D + T.price D + U.price D + 1 := by omega
  rcases bound with hb|hb
  · refine ⟨P, List.Perm.trans ?_ ((px.append py).append pz), hb⟩
    apply List.perm_iff_count.mpr
    intro x
    simp only [P, nodes, List.count_append, List.count_cons]
    omega
  · refine ⟨Q, List.Perm.trans ?_ ((px.append py).append pz), hb⟩
    apply List.perm_iff_count.mpr
    intro x
    simp only [Q, nodes, List.count_append, List.count_cons]
    omega

private theorem direct (u z : V) (vs : List V) : D.c z u ≤ D.cost u z vs := by
  induction vs generalizing u with
  | nil => exact le_rfl
  | cons v vs ih =>
    rw [Costs.cost]
    have ht := D.tri z v u
    specialize ih v
    omega

theorem price_pos (T : Tour V) (ht : 2 ≤ T.nodes.length) (hn : T.nodes.Nodup) :
    0 < T.price D := by
  obtain ⟨u,vs⟩ := T
  cases vs with
  | nil => simp [nodes] at ht
  | cons v vs =>
    have hne : u ≠ v := fun h => (List.nodup_cons.mp hn).1 (by simp [h])
    have hp := D.pair u v hne
    change 0 < D.c v u + D.cost v u vs
    have hl := direct D v u vs
    omega

/-- Two tours can be joined with a cost increase of at most one. -/
theorem pair_rule (S T : Tour V) (hs : 2 ≤ S.nodes.length)
    (ht : 2 ≤ T.nodes.length) (hn : T.nodes.Nodup) :
    ∃ U : Tour V, U.nodes.Perm (S.nodes ++ T.nodes) ∧ U.price D ≤ S.price D + T.price D + 1 := by
  have h : ∃ i j, delta D S T i j ≤ 1 := by
    by_contra! bad
    have low : (∑ _i : S.Steps, ∑ _j : T.Steps, (2 : ℤ)) ≤
        ∑ i, ∑ j, delta D S T i j :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => by specialize bad i j; omega
    simp only [sum_const,card_univ,size,nsmul_eq_mul] at low
    have hp := price_pos D T ht hn
    have hp' : (0:ℤ) < S.nodes.length * (T.price D : ℤ) := by
      exact mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr hp)
    have hz : (0:ℤ) ≤ T.nodes.length * (S.price D : ℤ) := by positivity
    linarith only [hp',hz,low,exchange_sum D S T]
  obtain ⟨i,j,hij⟩ := h
  obtain ⟨U,perm,he⟩ := splice_pair D S T hs ht i j
  exact ⟨U,perm,by omega⟩

/-- A good odd tour of order 2a+1. -/
structure Good (T : Tour V) (a : ℕ) : Prop where
  unique : T.nodes.Nodup
  size : T.nodes.length = 2 * a + 1
  positive : 0 < a
  cheap : T.price D ≤ a

variable {D} {S T U : Tour V} {a b c : ℕ}

private theorem Good.large (h : Good D S a) : 2 ≤ S.nodes.length := by
  have := h.size
  have := h.positive
  omega

private def Affordable (D : Costs V) (S T : Tour V) (a b : ℕ) :=
  ∃ P : Tour V, P.nodes.Perm (S.nodes ++ T.nodes) ∧ P.price D ≤ a + b

private theorem expensive (hs : Good D S a) (ht : Good D T b)
    (bad : ¬ Affordable D S T a b) :
    S.price D = a ∧ T.price D = b ∧ ∀ i j, 1 ≤ delta D S T i j := by
  obtain ⟨P,perm,hp⟩ := pair_rule D S T hs.large ht.large ht.unique
  have hgt : a + b < P.price D := lt_of_not_ge fun h => bad ⟨P,perm,h⟩
  have hc := hs.cheap
  have hc' := ht.cheap
  refine ⟨by omega, by omega, ?_⟩
  intro i j
  obtain ⟨Q,pq,hq⟩ := splice_pair D S T hs.large ht.large i j
  have : a + b < Q.price D := lt_of_not_ge fun h => bad ⟨Q,pq,h⟩
  omega

private theorem mean_bound (hs : Good D S a) (ht : Good D T b)
    (ps : S.price D = a) (pt : T.price D = b) :
    3 * (∑ i, ∑ j, delta D S T i j) ≤
      4 * (Fintype.card S.Steps : ℤ) * Fintype.card T.Steps := by
  have he := exchange_sum D S T
  rw [ps,pt,hs.size,ht.size] at he
  rw [size,size,hs.size,ht.size]
  push_cast at he ⊢
  have h₁ : 1 ≤ (a:ℤ) := by exact_mod_cast hs.positive
  have h₂ : 1 ≤ (b:ℤ) := by exact_mod_cast ht.positive
  nlinarith only [he,h₁,h₂,mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]

private theorem finish (hs : Good D S a) (hu : Good D U c)
    (h : Affordable D S T a b) :
    ∃ W : Tour V, W.nodes.Perm (S.nodes ++ T.nodes ++ U.nodes) ∧ W.price D ≤ a+b+c+1 := by
  obtain ⟨P,perm,hp⟩ := h
  have hlen : 2 ≤ P.nodes.length := by
    rw [perm.length_eq, List.length_append]
    exact hs.large.trans (Nat.le_add_right _ _)
  obtain ⟨W,pw,hw⟩ := pair_rule D P U hlen hu.large hu.unique
  have hh := hu.cheap
  exact ⟨W,pw.trans (perm.append_right _),by omega⟩

/-- Joining three odd tours preserves the combined list up to permutation.
A strict saving in a pair pays for joining the third tour. Otherwise each
tour uses its whole allowance and the finite selection lemma applies. -/
theorem triple_rule (hs : Good D S a) (ht : Good D T b) (hu : Good D U c) :
    ∃ W : Tour V, W.nodes.Perm (S.nodes ++ T.nodes ++ U.nodes) ∧ W.price D ≤ a+b+c+1 := by
  by_cases hst : Affordable D S T a b
  · exact finish hs hu hst
  by_cases htu : Affordable D T U b c
  · obtain ⟨W,pw,hw⟩ := finish ht hs htu
    refine ⟨W,pw.trans ?_,by omega⟩
    apply List.perm_iff_count.mpr
    intro x
    simp only [List.count_append]
    omega
  by_cases hsu : Affordable D S U a c
  · obtain ⟨W,pw,hw⟩ := finish hs ht hsu
    refine ⟨W,pw.trans ?_,by omega⟩
    apply List.perm_iff_count.mpr
    intro x
    simp only [List.count_append]
    omega
  obtain ⟨ps,pt,h₁⟩ := expensive hs ht hst
  obtain ⟨_,pu,h₂⟩ := expensive ht hu htu
  obtain ⟨_,_,h₃⟩ := expensive hs hu hsu
  obtain ⟨i,j,k,hij,hjk,hik⟩ := triple_selection _ _ _ h₁ h₂ h₃
    (mean_bound hs ht ps pt) (mean_bound ht hu pt pu) (mean_bound hs hu ps pu)
  obtain ⟨W,pw,hw⟩ := splice_three D S T U hs.large ht.large hu.large i j k hij hjk hik
  exact ⟨W,pw,by omega⟩

/-- Three disjoint good odd tours combine into one good odd tour. -/
theorem triple_good (hs : Good D S a) (ht : Good D T b) (hu : Good D U c)
    (disjoint : (S.nodes ++ T.nodes ++ U.nodes).Nodup) :
    ∃ W : Tour V, W.nodes.Perm (S.nodes ++ T.nodes ++ U.nodes) ∧ Good D W (a+b+c+1) := by
  obtain ⟨W,pw,hw⟩ := triple_rule hs ht hu
  refine ⟨W,pw,pw.nodup_iff.mpr disjoint,?_,by omega,hw⟩
  rw [pw.length_eq,List.length_append,List.length_append,hs.size,ht.size,hu.size]
  omega

end Tour
end
end KitaevTours
