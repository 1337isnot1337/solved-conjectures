import Conjectures.FractionalChiBoundedness.Graded
import Conjectures.HomomorphismThresholdPositivity.Ramsey
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators

/-!
# A graded order from shift graphs

This replaces the digraph on the sphere and the partite construction of the written proof. The
vertices are the pairs `(A, s)` of an increasing `r`-tuple `A` below `N` and a level `s ≤ k`. An
arc goes from `(A, s)` to `(B, t)` if `s < t` and `B` is the tuple `A` with the first entry
removed and a new last entry added. All directed paths from `(A, s)` to `(B, t)` have the same
length, because this length is the position of the first entry of `B` in `A`.

* `exists_not_colorable`: the chromatic number exceeds `k` for large `N`, by Ramsey's theorem.
* `good_indep`, `card_good`: order the numbers below `N` at random and take the pairs `(A, s)` in
  which the position of the entry of `A` that is largest in this order is one of
  `k, k + p, …, k + (q - 1) p`. For
  `r = 2k + q p` these pairs are independent, and each pair is taken with probability `q / r`.
-/

namespace FractionalChiBoundedness

open Finset SimpleGraph HomomorphismThresholdPositivity

/-- An increasing `r`-tuple below `N` with a level `s ≤ k`. -/
abbrev Vert (r N k : ℕ) := {A : Fin r → Fin N // StrictMono A} × Fin (k + 1)

namespace Vert

variable {r N k : ℕ}

/-- `v` is obtained from `u` by `l` shifts and has a level that is larger by at least `l`. -/
def Step (l : ℕ) (u v : Vert r N k) : Prop :=
  1 ≤ l ∧ (u.2 : ℕ) + l ≤ v.2 ∧ ∀ i j : Fin r, (j : ℕ) = i + l → u.1.1 j = v.1.1 i

theorem Step.le {l : ℕ} {u v : Vert r N k} (h : Step l u v) : l ≤ k := by
  have := h.2.1
  have := v.2.2
  omega

theorem Step.unique (hr : k < r) {l m : ℕ} {u v : Vert r N k} (h : Step l u v) (h' : Step m u v) :
    l = m := by
  have h1 := h.2.2 ⟨0, by omega⟩ ⟨l, h.le.trans_lt hr⟩ (by simp)
  have h2 := h'.2.2 ⟨0, by omega⟩ ⟨m, h'.le.trans_lt hr⟩ (by simp)
  simpa using u.1.2.injective (h1.trans h2.symm)

theorem Step.add {l m : ℕ} {u v w : Vert r N k} (h : Step l u v) (h' : Step m v w) :
    Step (l + m) u w := by
  refine ⟨by have := h.1; omega, by have := h.2.1; have := h'.2.1; omega, fun i j hij => ?_⟩
  rw [h.2.2 ⟨i + m, by omega⟩ j (by simp only; omega), h'.2.2 i ⟨i + m, by omega⟩ rfl]

open Classical in
/-- The graded order of the shifts. -/
noncomputable def order (hr : k < r) : Graded (Vert r N k) where
  lt u v := ∃ l, Step l u v
  d u v := if h : ∃ l, Step l u v then h.choose else 0
  irrefl v := fun ⟨l, h⟩ => by have := h.1; have := h.2.1; omega
  trans := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, h.add h'⟩
  d_self v := dite_eq_right fun ⟨l, h⟩ => by have := h.1; have := h.2.1; omega
  d_add := fun {u v w} h h' => by
    have h'' : ∃ l, Step l u w := ⟨_, h.choose_spec.add h'.choose_spec⟩
    rw [dite_eq_left h, dite_eq_left h', dite_eq_left h'']
    exact h''.choose_spec.unique hr (h.choose_spec.add h'.choose_spec)

theorem Step.d_eq (hr : k < r) {l : ℕ} {u v : Vert r N k} (h : Step l u v) :
    (order hr).d u v = l := by
  have h' : ∃ l, Step l u v := ⟨l, h⟩
  exact (dite_eq_left h').trans (h'.choose_spec.unique hr h)

variable {p : ℕ} {S : Set (ZMod p)}

theorem Step.adj (hr : k < r) {l : ℕ} {u v : Vert r N k} (h : Step l u v) (hl : (l : ZMod p) ∈ S) :
    ((order hr).graph p S).Adj u v :=
  .inl ⟨⟨l, h⟩, by rwa [h.d_eq hr]⟩

/-- For large `N` every graph that joins the ends of the arcs has chromatic number more
than `k`. -/
theorem exists_not_colorable (hr : k < r) (h1 : (1 : ZMod p) ∈ S) :
    ∃ N₀, ∀ N ≥ N₀, ¬ ((order (N := N) hr).graph p S).Colorable k := by
  classical
  set K := Fintype.card (Fin (k + 1) → Option (Fin k))
  obtain ⟨N₀, hN₀⟩ := exists_equal_windows (V := Fin (K + 1)) (a := fun i => (i : ℕ)) (r := r)
    (R := K + r) Fin.val_injective (fun v => by have := v.2; omega) 1
  refine ⟨N₀, fun N hN ⟨c⟩ => ?_⟩
  let c' : (Fin r → ℕ) → Fin (k + 1) → Option (Fin k) := fun A s =>
    if h : StrictMono A ∧ ∀ i, A i < N then
      some (c (⟨fun i => ⟨A i, h.2 i⟩, fun _ _ hij => h.1 hij⟩, s)) else none
  obtain ⟨z, hz, hzN, he⟩ := hN₀ (Setoid.ker c') fun z _ _ => by
    obtain ⟨u, v, huv, h⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun v : Fin (K + 1) => c' (win z (v : ℕ) (by have := v.2; omega))) (by simp [K])
    exact ⟨u, v, huv, h⟩
  have hb : ∀ j ≤ r, z j < N := fun j hj =>
    ((hz.monotone (show j ≤ 1 + r by omega)).trans_lt hzN).trans_le hN
  have m0 : StrictMono fun q : Fin r => z q := fun _ _ hij => hz hij
  have m1 : StrictMono fun q : Fin r => z (1 + q) := fun _ _ hij => hz (Nat.add_lt_add_left hij 1)
  let u : Fin (k + 1) → Vert r N k := fun s =>
    (⟨fun i => ⟨z i, hb _ i.2.le⟩, fun _ _ hij => m0 hij⟩, s)
  let v : Fin (k + 1) → Vert r N k := fun s =>
    (⟨fun i => ⟨z (1 + i), hb _ (by have := i.2; omega)⟩, fun _ _ hij => m1 hij⟩, s)
  have huv : ∀ s, c (u s) = c (v s) := fun s => by
    have h := congrFun (Setoid.ker_def.1 he) s
    simp only [c'] at h
    rw [dite_eq_left ⟨m0, fun i => hb _ i.2.le⟩,
      dite_eq_left ⟨m1, fun i => hb _ (by have := i.2; omega)⟩] at h
    exact Option.some_injective _ h
  have hne : ∀ s t : Fin (k + 1), s < t → c (u s) ≠ c (u t) := fun s t hst h => by
    refine c.valid (v := u s) (w := v t) (Step.adj hr (l := 1) ⟨le_rfl, ?_, ?_⟩ (by simpa)) ?_
    · exact hst
    · intro i j hij
      ext
      simp only [u, v, hij, Nat.add_comm]
    · rw [h, huv]
  obtain ⟨s, t, hst, h⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun s => c (u s)) (by simp)
  rcases lt_or_gt_of_ne hst with h' | h'
  · exact hne s t h' h
  · exact hne t s h' h.symm

/-- For large `N` there is a chain of `k + 1` vertices with the lengths `j - i`. -/
theorem exists_chain (hN : r + k ≤ N) :
    ∃ x : Fin (k + 1) → Vert r N k, ∀ i j : Fin (k + 1), i < j →
      Step ((j : ℕ) - i) (x i) (x j) := by
  refine ⟨fun s => (⟨fun i => ⟨s + i, by omega⟩, fun i j hij => ?_⟩, s), fun i j hij => ?_⟩
  · exact Nat.add_lt_add_left hij _
  · have hij : (i : ℕ) < j := hij
    refine ⟨by omega, by simp only; omega, fun a b hab => ?_⟩
    ext
    simp only
    omega

theorem le_cliqueNum (hr : k < r) (hN : r + k ≤ N) {n : ℕ} (hn : n ≤ k + 1)
    (hS : ∀ l, 1 ≤ l → l < n → (l : ZMod p) ∈ S) :
    n ≤ ((order (N := N) hr).graph p S).cliqueNum := by
  classical
  obtain ⟨x, hx⟩ := exists_chain (r := r) (k := k) hN
  have hadj : ∀ i j : Fin n, i < j → ((order (N := N) hr).graph p S).Adj
      (x (Fin.castLE hn i)) (x (Fin.castLE hn j)) := fun i j hij => by
    have hij' : (i : ℕ) < j := hij
    exact (hx (Fin.castLE hn i) (Fin.castLE hn j) hij').adj hr
      (hS _ (by simp only [Fin.val_castLE]; omega) (by simp only [Fin.val_castLE]; omega))
  have hinj : Function.Injective fun i : Fin n => x (Fin.castLE hn i) := fun i j h => by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h' | h'
    · exact (hadj _ _ h').ne h
    · exact (hadj _ _ h').ne h.symm
  have hc : ((order (N := N) hr).graph p S).IsClique
      ((univ.image fun i : Fin n => x (Fin.castLE hn i) : Finset _) : Set (Vert r N k)) := by
    intro a ha b hb hab
    obtain ⟨i, -, rfl⟩ := mem_image.1 ha
    obtain ⟨j, -, rfl⟩ := mem_image.1 hb
    rcases lt_trichotomy i j with h | rfl | h
    · exact hadj _ _ h
    · exact absurd rfl hab
    · exact (hadj _ _ h).symm
  simpa [card_image_of_injective _ hinj] using hc.card_le_cliqueNum

/-! ### Random independent sets -/

/-- The entry of `A` at the position `i` is the largest one in the order given by `σ`. -/
def IsMax (σ : Equiv.Perm (Fin N)) (A : Fin r → Fin N) (i : Fin r) : Prop :=
  ∀ j, σ (A j) ≤ σ (A i)

theorem IsMax.unique {σ : Equiv.Perm (Fin N)} {A : Fin r → Fin N} (hA : StrictMono A) {i j : Fin r}
    (hi : IsMax σ A i) (hj : IsMax σ A j) : i = j :=
  hA.injective (σ.injective (le_antisymm (hj i) (hi j)))

open Classical in
/-- The pairs in which the position of the largest entry is one of `k, k + p, …, k + (q - 1) p`. -/
noncomputable def good (p q : ℕ) (σ : Equiv.Perm (Fin N)) : Finset (Vert r N k) :=
  univ.filter fun v => ∃ i, IsMax σ v.1.1 i ∧ ∃ t < q, (i : ℕ) = k + p * t

theorem good_indep (hr : k < r) {q : ℕ} (hp : 0 < p) (hq : r = 2 * k + q * p)
    (σ : Equiv.Perm (Fin N)) :
    ((order hr).graph p {x | x ≠ 0}).IsIndepSet
      ((good p q σ : Finset (Vert r N k)) : Set (Vert r N k)) := by
  have key : ∀ u ∈ good p q σ, ∀ v ∈ good (r := r) (k := k) p q σ, ∀ l, Step l u v →
      (l : ZMod p) = 0 := by
    intro u hu v hv l h
    simp only [good, mem_filter, mem_univ, true_and] at hu hv
    obtain ⟨i, hi, t, ht, hit⟩ := hu
    obtain ⟨j, hj, t', ht', hjt⟩ := hv
    have hl := h.le
    have hb : p * t' + p ≤ q * p := by
      rw [← Nat.mul_succ, Nat.mul_comm q p]
      exact Nat.mul_le_mul_left p ht'
    have e1 := h.2.2 ⟨i - l, by omega⟩ i (by simp only; omega)
    have e2 := h.2.2 j ⟨j + l, by omega⟩ rfl
    have e3 := hj ⟨i - l, by omega⟩
    have e4 := hi ⟨j + l, by omega⟩
    rw [← e1, ← e2] at e3
    have e5 := congrArg Fin.val (u.1.2.injective (σ.injective (le_antisymm e3 e4)))
    simp only at e5
    have e6 : k + p * t = k + p * t' + l := by omega
    have e7 := congrArg (Nat.cast : ℕ → ZMod p) e6
    push_cast at e7
    simpa using e7
  intro u hu v hv _ huv
  rcases huv with ⟨⟨l, hl⟩, h⟩ | ⟨⟨l, hl⟩, h⟩
  · rw [hl.d_eq hr] at h
    exact h (key u hu v hv l hl)
  · rw [hl.d_eq hr] at h
    exact h (key v hv u hu l hl)

open Classical in
theorem card_isMax_eq (A : Fin r → Fin N) (i j : Fin r) :
    (univ.filter fun σ : Equiv.Perm (Fin N) => IsMax σ A i).card =
      (univ.filter fun σ : Equiv.Perm (Fin N) => IsMax σ A j).card := by
  have key : ∀ i j, (univ.filter fun σ : Equiv.Perm (Fin N) => IsMax σ A i).card ≤
      (univ.filter fun σ : Equiv.Perm (Fin N) => IsMax σ A j).card := by
    intro i j
    refine card_le_card_of_injOn (· * Equiv.swap (A i) (A j)) (fun σ hσ => ?_)
      (mul_left_injective _).injOn
    have hσ := (mem_filter.1 hσ).2
    refine mem_filter.2 ⟨mem_univ _, fun l => ?_⟩
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_right]
    rcases eq_or_ne (A l) (A i) with h | h
    · rw [h, Equiv.swap_apply_left]
      exact hσ j
    rcases eq_or_ne (A l) (A j) with h' | h'
    · rw [h', Equiv.swap_apply_right]
    · rw [Equiv.swap_apply_of_ne_of_ne h h']
      exact hσ l
  exact le_antisymm (key i j) (key j i)

open Classical in
/-- Every position is the position of the largest entry with probability `1 / r`. -/
theorem card_isMax (hr : 0 < r) {A : Fin r → Fin N} (hA : StrictMono A) (i : Fin r) :
    r * (univ.filter fun σ : Equiv.Perm (Fin N) => IsMax σ A i).card = N.factorial := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have h : (univ : Finset (Equiv.Perm (Fin N))) =
      univ.biUnion fun j => univ.filter fun σ : Equiv.Perm (Fin N) => IsMax σ A j := by
    refine (eq_univ_of_forall fun σ => ?_).symm
    obtain ⟨j, -, hj⟩ := exists_max_image univ (fun j => σ (A j)) univ_nonempty
    simp only [mem_biUnion, mem_univ, true_and, mem_filter]
    exact ⟨j, fun l => hj l (mem_univ l)⟩
  have h' := congrArg card h
  rw [card_biUnion, sum_congr rfl fun j _ => card_isMax_eq A j i] at h'
  · simpa [Fintype.card_perm] using h'.symm
  · intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro σ h1 h2
    exact hab ((mem_filter.1 h1).2.unique hA (mem_filter.1 h2).2)

open Classical in
/-- Every vertex is in the random independent set with probability `q / r`. -/
theorem card_good (hr : k < r) {q : ℕ} (hp : 0 < p) (hq : r = 2 * k + q * p) (v : Vert r N k) :
    r * (univ.filter fun σ : Equiv.Perm (Fin N) => v ∈ good p q σ).card = q * N.factorial := by
  have hb : ∀ t < q, k + p * t < r := fun t ht => by
    have : p * t + p ≤ q * p := by
      rw [← Nat.mul_succ, Nat.mul_comm q p]
      exact Nat.mul_le_mul_left p ht
    omega
  have h : (univ.filter fun σ : Equiv.Perm (Fin N) => v ∈ good p q σ) =
      (univ : Finset (Fin q)).biUnion fun t =>
        univ.filter fun σ : Equiv.Perm (Fin N) => IsMax σ v.1.1 ⟨k + p * t, hb t t.2⟩ := by
    ext σ
    simp only [good, mem_filter, mem_univ, true_and, mem_biUnion]
    constructor
    · rintro ⟨i, hi, t, ht, hit⟩
      refine ⟨⟨t, ht⟩, ?_⟩
      convert hi using 1
      exact Fin.ext hit.symm
    · rintro ⟨t, ht⟩
      exact ⟨_, ht, t, t.2, rfl⟩
  rw [h, card_biUnion, mul_sum, sum_congr rfl fun t _ => card_isMax (by omega) v.1.2 _]
  · simp
  · intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro σ h1 h2
    have := (mem_filter.1 h1).2.unique v.1.2 (mem_filter.1 h2).2
    rw [Fin.mk.injEq, Nat.add_left_cancel_iff] at this
    exact hab (Fin.ext (Nat.eq_of_mul_eq_mul_left hp this))

end Vert

end FractionalChiBoundedness
