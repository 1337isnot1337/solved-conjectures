import GrekosShortCancel
import GrekosShortProject
import GrekosScalarReflect
import GrekosScalarPairs

/-!
# One step with a test on the number of absent positions

We adapt the insertion argument of GrekosScalarSeed to arrays with
coordinatewise injections. Distinct marks are only needed on the
retained rows, a condition preserved when passing to a subset.
-/

namespace GrekosScalar
open GrekosOrderGrowth.Uniform GrekosGroupOrders Finset
open Pointwise

variable {H : Type*} [AddCommGroup H] [DecidableEq H] {m n b k K : ℕ}
    {T A : Set H} {pool : Finset H} {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

omit [DecidableEq Λ] in
/-- Choose one representation per row. It omits at least one of the
row's own distinct marks, since the value lies outside m times the pool. -/
theorem row_table (x : Fin m → Fin n → H) (mem : ∀ i a, x i a ∈ pool)
    {v : Λ → H} (act : Filled A pool x v K) :
    ∃ (z : H) (U : Finset (Row Λ m n)) (r : Row Λ m n → Multiset H),
      Fintype.card (Row Λ m n) ≤ K * U.card ∧
      (∀ t ∈ U, Function.Injective (fun i => x i (t.2 i))) ∧
      (∀ t ∈ U, (r t).card = m ∧ (∀ y ∈ r t, y ∈ A) ∧
        (r t).sum = z + total x t.2 - v t.1) ∧
      (∀ t ∈ U, ∃ i, x i (t.2 i) ∉ (r t).toFinset) := by
  obtain ⟨z, U, size, valid⟩ := act
  have hf (t) (ht : t ∈ U) : z + total x t.2 - v t.1 ∈ Sums A m := (valid t ht).2.1
  choose! r hr using hf
  refine ⟨z, U, r, size, fun t ht => (valid t ht).1, hr, ?_⟩
  intro t ht
  by_contra! bad
  have sub : univ.image (fun i => x i (t.2 i)) ⊆ (r t).toFinset := by
    intro y hy
    obtain ⟨i, _, rfl⟩ := mem_image.mp hy
    exact bad i
  have eq := eq_of_subset_of_card_le sub (by
    rw [card_image_of_injective _ (valid t ht).1, card_univ, Fintype.card_fin]
    exact (Multiset.toFinset_card_le _).trans (hr t ht).1.le)
  refine (valid t ht).2.2 ⟨r t, (hr t ht).1, ?_, (hr t ht).2.2⟩
  intro y hy
  obtain ⟨i, _, rfl⟩ := mem_image.mp (eq.symm ▸ Multiset.mem_toFinset.mpr hy :
    y ∈ univ.image (fun i => x i (t.2 i)))
  exact mem i _

omit [DecidableEq H] in
/-- Compare tuple sums before and after changing a single option. -/
theorem replace_total (x : Fin m → Fin n → H) (t : Fin m → Fin n)
    (i : Fin m) (b : Fin n) :
    total x (Function.update t i b) + x i (t i) = total x t + x i b := by
  unfold total
  rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add _ (fun j => x j (t j)) (mem_univ i)]
  have same : (∑ j ∈ univ.erase i, x j (Function.update t i b j)) =
      ∑ j ∈ univ.erase i, x j (t j) := by
    apply sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (ne_of_mem_erase hj)]
  rw [same, Function.update_self, add_right_comm]


omit [Fintype Λ] [DecidableEq Λ] in
private theorem partner_good {x : Fin m → Fin n → H} {v : Λ → H} {z : H}
    (from_pool : ∀ i a, x i a ∈ A) {U : Finset (Row Λ m n)} {r : Row Λ m n → Multiset H}
    (rep : ∀ t ∈ U, (r t).card = m ∧ (∀ y ∈ r t, y ∈ A) ∧
      (r t).sum = z + total x t.2 - v t.1)
    {t : Row Λ m n} (ht : t ∈ U) {i : Fin m} {a : Fin n}
    (partner : x i a ≠ x i (t.2 i) ∧ x i a ∉ (r t).toFinset ∧
      swapIn t i a ∈ U ∧ x i a ∉ (r (swapIn t i a)).toFinset) :
    Good A m (z + total x t.2 - v t.1) (x i a) := by
  let f (w : Row Λ m n) := z + total x w.2 - v w.1
  have safe (w) (hw : w ∈ U) (avoid : x i a ∉ (r w).toFinset) :
      f w ∈ Sums (A \ {x i a}) m := by
    obtain ⟨hcard, hA, hsum⟩ := rep w hw
    refine ⟨r w, hcard, ?_, hsum⟩
    intro y hy
    refine ⟨hA y hy, ?_⟩
    rintro (rfl : y = x i a)
    exact avoid (Multiset.mem_toFinset.mpr hy)
  obtain ⟨ne, h₁, ht', h₂⟩ := partner
  refine ⟨safe t ht h₁, ?_⟩
  have eq : z + total x t.2 - v t.1 + x i a = f (swapIn t i a) + x i (t.2 i) := by
    simp only [f, swapIn, sub_add_eq_add_sub, add_assoc, replace_total]
  rw [eq, ← nsmul_eq_sums, succ_nsmul]
  exact Set.mem_add.mpr ⟨f (swapIn t i a), by rw [nsmul_eq_sums]; exact safe _ ht' h₂,
    x i (t.2 i), ⟨from_pool i _, ne.symm⟩, rfl⟩

omit [DecidableEq Λ] in
private theorem insert_step (hm : 2 ≤ m) (hyp : Hyp T A m pool)
    (large : 2*m ≤ pool.card) {x : Fin m → Fin n → H} (mem : ∀ i a, x i a ∈ pool)
    {v : Λ → H} (u : Λ → H) (hu : ∀ w, u w ∈ A)
    {z : H} {U : Finset (Row Λ m n)} {r : Row Λ m n → Multiset H}
    (distinct : ∀ t ∈ U, Function.Injective (fun i => x i (t.2 i)))
    (rep : ∀ t ∈ U, (r t).card = m ∧ (∀ y ∈ r t, y ∈ A) ∧
      (r t).sum = z + total x t.2 - v t.1)
    {i : Fin m} {a : Fin n} {V : Finset (Row Λ m n)} (sub : V ⊆ U)
    (den : Fintype.card (Row Λ m n) ≤ K*V.card)
    (partners : ∀ t ∈ V, x i a ≠ x i (t.2 i) ∧ x i a ∉ (r t).toFinset ∧
      swapIn t i a ∈ U ∧ x i a ∉ (r (swapIn t i a)).toFinset) :
    Filled A pool x (fun w => v w + u w) (2*K) := by
  let f (t : Row Λ m n) := z + total x t.2 - v t.1
  have good t (ht : t ∈ V) : Good A m (f t) (x i a) :=
    partner_good (fun j b => (hyp.bad _ (mem j b)).1) rep (sub ht) (partners t ht)
  obtain ⟨w,hw⟩ := shrink hm hyp (hyp.bad _ (mem i a)) V f good
  obtain ⟨z',Y,yv,bound,hy⟩ := reflect hm hyp large V (fun t => w-f t+u t.1)
    (fun t ht => hw t ht _ (hu t.1))
  refine ⟨z'-w+z,Y,den.trans ?_,?_⟩
  · exact (Nat.mul_le_mul_left _ bound).trans_eq (by ring)
  intro t ht
  refine ⟨distinct t (sub (yv ht)), ?_⟩
  dsimp only
  rw [show z'-w+z+total x t.2-(v t.1+u t.1)=z'-(w-f t+u t.1) by unfold f; abel]
  exact hy t ht


/-- A single replacement suffices after projection. All k positions of
every projected row are absent, so we may take the first, even if k=1. -/
private theorem short_rows (hyp : Hyp T A m pool)
    (hk : 0 < k) (bk : b*k ≤ m) (hK : 0 < K) (space : 2*(k+1)*K ≤ n)
    (x : Fin k → Fin n → H) (mem : ∀ i a, x i a ∈ pool) (inj : ∀ i, Function.Injective (x i))
    (s : H) (S : Finset (Fin k → Fin n)) (dense : Fintype.card (Fin k → Fin n) ≤ K*S.card)
    (rows : ∀ t ∈ S, ∃ q : Multiset H, q.card = k ∧ (∀ y ∈ q, y ∈ A) ∧
      q.sum = s + total x t ∧ ∀ i, x i (t i) ∉ q.toFinset) :
    Short A pool m n b (2*K^2) := by
  choose! q hq using rows
  let U : Finset (Row Unit k n) := univ ×ˢ S
  let i : Fin k := ⟨0,hk⟩
  let F (t : Row Unit k n) := (q t.2).toFinset
  have small t (ht : t ∈ U) : (F t).card ≤ k :=
    (Multiset.toFinset_card_le _).trans (hq t.2 (mem_product.mp ht).2).1.le
  have all : U.filter (fun t => x i (t.2 i) ∉ F t) = U :=
    filter_true_of_mem fun t ht => (hq t.2 (mem_product.mp ht).2).2.2.2 i
  have size : Fintype.card (Row Unit k n) ≤ K*(U.filter fun t => x i (t.2 i) ∉ F t).card := by
    rw [all]
    simpa [U, Row] using dense
  obtain ⟨a,V,sub,count,partners⟩ := pairs_at hK space x inj U F small i size
  refine ⟨k, x, s, x i a, V.image Prod.snd, hk, bk, mem, inj, mem i a, ?_, ?_⟩
  · rw [card_image_of_injective _ (fun t u h => Prod.ext (Subsingleton.elim ..) h)]
    simpa [Row] using count
  have rep (t : Row Unit k n) (ht : t ∈ U) :
      (q t.2).card = k ∧ (∀ y ∈ q t.2, y ∈ A) ∧ (q t.2).sum = s + total x t.2 - 0 := by
    obtain ⟨hc,ha,hs,_⟩ := hq t.2 (mem_product.mp ht).2
    exact ⟨hc,ha,by rwa [sub_zero]⟩
  intro a' ha'
  obtain ⟨t, ht, rfl⟩ := mem_image.mp ha'
  simpa only [sub_zero] using partner_good (x := x) (r := fun w => q w.2) (z := s)
    (v := fun _ => 0) (fun j a => (hyp.bad _ (mem j a)).1) rep (sub ht) (partners t ht)


/-- Many absent positions give an inexpensive insertion. Otherwise fix
a common label and pattern, cancel the matched marks, and obtain a
short family with a common mark for its two representations. -/
theorem early [Nonempty Λ] (hm : 2 ≤ m) (hb : 0 < b) (hk : 0 < K)
    (hn : 2*(m+1)*(2*b*K) ≤ n) (hn' : 2*(m+1)*compressed m K ≤ n)
    (hyp : Hyp T A m pool) (large : 2*m ≤ pool.card)
    (x : Fin m → Fin n → H) (mem : ∀ i a, x i a ∈ pool) (inj : ∀ i, Function.Injective (x i))
    {v : Λ → H} (act : Filled A pool x v K) (u : Λ → H) (hu : ∀ w, u w ∈ A) :
    Filled A pool x (fun w => v w + u w) (16*b^2*K^2) ∨ Short A pool m n b (shortCost m K) := by
  obtain ⟨z,U,r,size,distinct,rep,own⟩ := row_table x mem act
  let F (t : Row Λ m n) := (r t).toFinset
  have small t (ht : t ∈ U) : (F t).card ≤ m :=
    (Multiset.toFinset_card_le _).trans (rep t ht).1.le
  rcases broad_or_few hm hb x U F size with ⟨i,many⟩ | few
  · obtain ⟨a,V,sub,den,partners⟩ := pairs_at (by positivity) hn x inj U F small i many
    left
    rw [show 16*b^2*K^2 = 2*(2*(2*b*K)^2) by ring]
    exact insert_step hm hyp large mem u hu distinct rep sub den partners
  right
  let pattern (t : Row Λ m n) := absent x t.2 (F t)
  let W := U.filter fun t => b * (pattern t).card ≤ m
  have pos : 0 < n := lt_of_lt_of_le (by positivity) hn
  obtain ⟨w,I,e,S,ne,dense,lifted⟩ := project pos W pattern few
  have smallI : 0 < I.card ∧ b*I.card ≤ m := by
    obtain ⟨t,ht⟩ := ne
    obtain ⟨a,ha,eq,_⟩ := lifted t ht
    obtain ⟨hu,fit⟩ := mem_filter.mp ha
    obtain ⟨i,hi⟩ := own _ hu
    rw [← eq]
    exact ⟨card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ i,hi⟩⟩,fit⟩
  have space : 2*(I.card+1)*compressed m K ≤ n := by
    have le := card_le_univ I
    rw [Fintype.card_fin] at le
    exact le_trans (by gcongr) hn'
  refine short_rows hyp smallI.1 smallI.2 (by unfold compressed; positivity) space
    (fun i => x (e i)) (fun i => mem (e i)) (fun i => inj (e i)) (z - v w) S dense ?_
  intro a ha
  obtain ⟨t,ht,eq,rfl⟩ := lifted a ha
  have hu := (mem_filter.mp ht).1
  obtain ⟨rc,ra,rs⟩ := rep _ hu
  refine cancel_present x t (distinct _ hu) (z - v w) (r (w,t)) rc ra ?_ I eq e
  rw [rs]
  dsimp only
  abel

/-- The ordinary insertion step for the remaining stages. -/
theorem advance (hm : 2 ≤ m) (hk : 0 < K) (hn : 2*(m+1)*m*K ≤ n)
    (hyp : Hyp T A m pool) (large : 2*m ≤ pool.card)
    (x : Fin m → Fin n → H) (mem : ∀ i a, x i a ∈ pool) (inj : ∀ i, Function.Injective (x i))
    {v : Λ → H} (act : Filled A pool x v K) (u : Λ → H) (hu : ∀ w, u w ∈ A) :
    Filled A pool x (fun w => v w + u w) (4*m^2*K^2) := by
  obtain ⟨z,U,r,size,distinct,rep,own⟩ := row_table x mem act
  let F (t : Row Λ m n) := (r t).toFinset
  have small t (ht : t ∈ U) : (F t).card ≤ m :=
    (Multiset.toFinset_card_le _).trans (rep t ht).1.le
  obtain ⟨i,a,V,sub,den,partners⟩ := pairs hm hk hn x inj U F size small own
  rw [show 4*m^2*K^2 = 2*(2*m^2*K^2) by ring]
  exact insert_step hm hyp large mem u hu distinct rep sub den partners

end GrekosScalar
