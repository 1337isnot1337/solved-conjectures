import GrekosScalarParams
import GrekosScalarPairs
import GrekosScalarReflect

/-! Shift an arbitrary finite table by one common constant. The density
is measured on individual (label, tuple) pairs throughout. -/

namespace GrekosScalar
open GrekosOrderGrowth.Uniform GrekosGroupOrders Finset
open Pointwise

variable {H : Type*} [AddCommGroup H] [DecidableEq H] {m : ℕ}
    {T A : Set H} {pool : Finset H} {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

private def total (x : Fin m → Fin (N m) → H) (t : Fin m → Fin (N m)) :=
  ∑ i, x i (t i)

private def Filled (A : Set H) (pool : Finset H)
    (x : Fin m → Fin (N m) → H) (v : Λ → H) (j : ℕ) : Prop :=
  ∃ (z : H) (U : Finset (Row Λ m (N m))), Fintype.card (Row Λ m (N m)) ≤ D m j * U.card ∧
    ∀ t ∈ U, let y := z + total x t.2 - v t.1
      y ∈ Sums A m ∧ y ∉ Sums (↑pool : Set H) m

omit [DecidableEq H] in
private theorem replace_total (x : Fin m → Fin (N m) → H) (t : Fin m → Fin (N m))
    (i : Fin m) (b : Fin (N m)) :
    total x (Function.update t i b) + x i (t i) = total x t + x i b := by
  unfold total
  rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add _ (fun j => x j (t j)) (mem_univ i)]
  have same : (∑ j ∈ univ.erase i, x j (Function.update t i b j)) =
      ∑ j ∈ univ.erase i, x j (t j) := by
    apply sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (ne_of_mem_erase hj)]
  rw [same, Function.update_self, add_right_comm]

omit [DecidableEq Λ] in
private theorem start (hm : 2 ≤ m) (hyp : Hyp T A m pool)
    (large : 2*m ≤ pool.card) (x : Fin m → Fin (N m) → H)
    (mem : ∀ i b, x i b ∈ pool) : Filled A pool x (fun _ : Λ => 0) 0 := by
  let f (t : Row Λ m (N m)) := total x t.2
  have good (t : Row Λ m (N m)) (_ : t ∈ univ) : f t ∈ Sums A m := by
    refine ⟨(univ : Finset (Fin m)).val.map (fun i => x i (t.2 i)), by simp, ?_, rfl⟩
    intro a ha
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp ha
    exact (hyp.bad _ (mem i _)).1
  obtain ⟨w, U, _, hu, hy⟩ := reflect hm hyp large univ f good
  obtain ⟨z, V, _, hv, hz⟩ :=
    reflect hm hyp large U (fun t => w - f t) (fun t ht => (hy t ht).1)
  refine ⟨z-w, V, ?_, ?_⟩
  · rw [card_univ] at hu
    rw [D]
    omega
  intro t ht
  simp only [sub_zero, show z - w + total x t.2 = z - (w - f t) by unfold f; abel]
  exact hz t ht

private theorem advance (hm : 2 ≤ m) (hyp : Hyp T A m pool)
    (large : 2*m ≤ pool.card) (x : Fin m → Fin (N m) → H)
    (mem : ∀ i b, x i b ∈ pool) (inj : ∀ i b j c, x i b = x j c → i = j ∧ b = c)
    {j : ℕ} (hj : j < m+1) {v : Λ → H} (act : Filled A pool x v j)
    (u : Λ → H) (hu : ∀ w, u w ∈ A) :
    Filled A pool x (fun w => v w + u w) (j+1) := by
  obtain ⟨z, U, size, valid⟩ := act
  let f (t : Row Λ m (N m)) := z + total x t.2 - v t.1
  have hf (t) (ht : t ∈ U) : f t ∈ Sums A m := (valid _ ht).1
  choose! r hr using hf
  let F (t) := (r t).toFinset
  have small t (ht : t ∈ U) : (F t).card ≤ m :=
    (Multiset.toFinset_card_le _).trans (hr t ht).1.le
  have own t (ht : t ∈ U) : ∃ i, x i (t.2 i) ∉ F t := by
    by_contra! bad
    have sub : univ.image (fun i => x i (t.2 i)) ⊆ F t := by
      intro y hy
      obtain ⟨i, _, rfl⟩ := mem_image.mp hy
      exact bad i
    have eq := eq_of_subset_of_card_le sub (by
      rw [card_image_of_injective _ (fun i j h => (inj i _ j _ h).1), card_univ, Fintype.card_fin]
      exact small t ht)
    refine (valid t ht).2 ⟨r t, (hr t ht).1, ?_, (hr t ht).2.2⟩
    intro y hy
    obtain ⟨i, _, rfl⟩ := mem_image.mp (eq.symm ▸ (Multiset.mem_toFinset.mpr hy : y ∈ F t) :
      y ∈ univ.image (fun i => x i (t.2 i)))
    exact mem i _
  have hk := D_ge hm j
  obtain ⟨i,b,V,sub,den,neighbors⟩ := pairs hm (show 0 < D m j by omega) (D_ready hm hj)
    x (fun i _ _ h => (inj i _ i _ h).2) U F size small own
  let c := x i b
  have safe t (ht : t ∈ U) (avoid : c ∉ F t) : f t ∈ Sums (A \ {c}) m := by
    obtain ⟨hcard,hA,hsum⟩ := hr t ht
    refine ⟨r t,hcard,?_,hsum⟩
    intro a ha
    refine ⟨hA a ha, ?_⟩
    rintro (rfl : a = c)
    exact avoid (Multiset.mem_toFinset.mpr ha)
  have good t (ht : t ∈ V) : Good A m (f t) c := by
    obtain ⟨ne,h₁,ht',h₂⟩ := neighbors t ht
    refine ⟨safe t (sub ht) h₁, ?_⟩
    have eq : f t + c = f (swapIn t i b) + x i (t.2 i) := by
      simp only [f, c, swapIn, sub_add_eq_add_sub, add_assoc, replace_total]
    rw [eq, ← nsmul_eq_sums, succ_nsmul]
    exact Set.mem_add.mpr ⟨f (swapIn t i b),by rw [nsmul_eq_sums]; exact safe _ ht' h₂,
      x i (t.2 i),⟨(hyp.bad _ (mem i _)).1, ne.symm⟩,rfl⟩
  obtain ⟨w,hw⟩ := shrink hm hyp (hyp.bad _ (mem i b)) V f good
  obtain ⟨z',Y,_,bound,hy⟩ := reflect hm hyp large V (fun t => w-f t+u t.1)
    (fun t ht => hw t ht _ (hu t.1))
  refine ⟨z'-w+z,Y,den.trans ?_,?_⟩
  · exact (Nat.mul_le_mul_left _ bound).trans_eq (by rw [D]; ring)
  intro t ht
  dsimp only
  rw [show z'-w+z+total x t.2-(v t.1+u t.1)=z'-(w-f t+u t.1) by unfold f; abel]
  exact hy t ht

private theorem slice {β : Type*} [Fintype β] [DecidableEq β] [Nonempty β] {k : ℕ}
    (U : Finset (Λ × β)) (bound : Fintype.card (Λ × β) ≤ k*U.card) :
    ∃ b : β, Fintype.card Λ ≤ k*(univ.filter fun w => (w,b) ∈ U).card := by
  have cnt : (∑ b : β, (univ.filter fun w => (w,b) ∈ U).card) = U.card := by
    simp only [card_filter]
    rw [sum_comm, ← Fintype.sum_prod_type (fun t => if t ∈ U then 1 else (0 : ℕ))]
    simp
  obtain ⟨b, _, hb⟩ := exists_le_of_sum_le (f := fun _ : β => Fintype.card Λ)
    (g := fun b => k*(univ.filter fun w => (w,b) ∈ U).card) univ_nonempty (by
      rw [← mul_sum, cnt, sum_const, card_univ, smul_eq_mul, mul_comm, ← Fintype.card_prod]
      exact bound)
  exact ⟨b, hb⟩

/-- One translation works on at least a 1/N fraction of any finite table.
Repeated values are counted with their label multiplicities. -/
theorem seed (hm : 2 ≤ m) (hyp : Hyp T A m pool)
    (size : m*N m ≤ pool.card) (u : Λ → H) :
    ∃ (z : H) (W : Finset Λ), Fintype.card Λ ≤ N m*W.card ∧
      ∀ w ∈ W, z + u w ∈ Sums A m := by
  have hn := N_ge m hm
  let : NeZero (N m) := ⟨by omega⟩
  have large : 2*m ≤ pool.card := by
    rw [mul_comm]
    exact (Nat.mul_le_mul_left m (by omega : 2 ≤ N m)).trans size
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin m × Fin (N m)) ≤ Fintype.card pool by
      rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_coe]
      exact size)
  let x (i : Fin m) (b : Fin (N m)) := (e (i,b)).val
  have mem : ∀ i b, x i b ∈ pool := fun i b => (e (i,b)).property
  have inj : ∀ i b j c, x i b = x j c → i = j ∧ b = c :=
    fun _ _ _ _ eq => Prod.mk.inj (e.injective (Subtype.ext eq))
  have shifts (j : ℕ) (hj : j ≤ m+1) (v : Λ → H) (hv : ∀ w, v w ∈ j • A) :
      Filled A pool x v j := by
    induction j generalizing v with
    | zero =>
      have eq : v = fun _ => 0 := by funext w; simpa using hv w
      rw [eq]
      exact start hm hyp large x mem
    | succ j ih =>
      simp only [succ_nsmul] at hv
      choose y hy y' hy' h using fun w => Set.mem_add.mp (hv w)
      have act := advance hm hyp large x mem inj hj (ih (by omega) y hy) y' hy'
      simpa only [h] using act
  obtain ⟨X,hX,base⟩ := hyp.base_avoid univ u
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < pool.card by omega)
  obtain ⟨y,ht,out,_⟩ := (hyp.bad _ hc).omit hX
  have reps w : y-u w ∈ (m+1) • A := by
    rw [nsmul_eq_sums]
    exact base _ ht out _ (mem_univ w)
  obtain ⟨z,U,den,valid⟩ := shifts _ le_rfl _ reps
  obtain ⟨t, bound⟩ := slice U (k := N m) den
  refine ⟨z+total x t-y,_,bound,?_⟩
  intro w hw
  rw [show z+total x t-y+u w = z+total x t-(y-u w) by abel]
  exact (valid (w,t) (mem_filter.mp hw).2).1

end GrekosScalar
