import GrekosScalarParams
import GrekosShortParams
import GrekosShortStep

/-! One translation for a fraction of any finite table. -/

namespace GrekosScalar
open GrekosOrderGrowth.Uniform GrekosGroupOrders Finset
open Pointwise

variable {H : Type*} [AddCommGroup H] [DecidableEq H] {m n j K : ℕ}
    {T A : Set H} {pool : Finset H} {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

/-- Every j-term table can be incorporated, with the stated cost.
The variable sides can depend on the table after a restart. -/
def Prepared (A : Set H) (pool : Finset H) (Λ : Type*) [Fintype Λ] (m n j K : ℕ) : Prop :=
  ∀ v : Λ → H, (∀ w, v w ∈ j • A) →
    ∃ x : Fin m → Fin n → H, (∀ i a, x i a ∈ pool) ∧ (∀ i, Function.Injective (x i)) ∧
      Filled A pool x v K

omit [DecidableEq Λ] in
/-- Construct all option lists disjointly, then use two common reflections. -/
theorem start_grid (hm : 2 ≤ m) (hyp : Hyp T A m pool)
    (large : 2*m ≤ pool.card) (size : m*n ≤ pool.card) :
    ∃ x : Fin m → Fin n → H, (∀ i a, x i a ∈ pool) ∧
      (∀ i a j b, x i a = x j b → i = j ∧ a = b) ∧
      Filled A pool x (fun _ : Λ => 0) 4 := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin m × Fin n) ≤ Fintype.card pool by
      rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_coe]
      exact size)
  let x (i : Fin m) (b : Fin n) := (e (i,b)).val
  have mem : ∀ i b, x i b ∈ pool := fun i b => (e (i,b)).property
  have inj : ∀ i b j c, x i b = x j c → i = j ∧ b = c :=
    fun _ _ _ _ eq => Prod.mk.inj (e.injective (Subtype.ext eq))
  refine ⟨x, mem, inj, ?_⟩
  let f (t : Row Λ m n) := total x t.2
  have good (t : Row Λ m n) (_ : t ∈ univ) : f t ∈ Sums A m := by
    refine ⟨(univ : Finset (Fin m)).val.map (fun i => x i (t.2 i)), by simp, ?_, rfl⟩
    intro a ha
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp ha
    exact (hyp.bad _ (mem i _)).1
  obtain ⟨w, U, _, hu, hy⟩ := reflect hm hyp large univ f good
  obtain ⟨z, V, _, hv, hz⟩ :=
    reflect hm hyp large U (fun t => w - f t) (fun t ht => (hy t ht).1)
  refine ⟨z-w, V, ?_, ?_⟩
  · rw [card_univ] at hu
    omega
  intro t ht
  refine ⟨fun i j h => (inj i _ j _ h).1, ?_⟩
  simp only [sub_zero, show z - w + total x t.2 = z - (w - f t) by unfold f; abel]
  exact hz t ht

omit [DecidableEq Λ] in
/-- Two reflections give the initial denominator four. -/
theorem start_rows (hm : 2 ≤ m) (hyp : Hyp T A m pool)
    (large : 2*m ≤ pool.card) (size : m*n ≤ pool.card) :
    Prepared A pool Λ m n 0 4 := by
  intro v hv
  have eq : v = fun _ => 0 := by funext w; simpa using hv w
  rw [eq]
  obtain ⟨x,mem,inj,act⟩ := start_grid (Λ := Λ) hm hyp large size
  exact ⟨x, mem, fun i _ _ h => (inj i _ i _ h).2, act⟩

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

private theorem finish_rows {p : ℕ} (hm : 2 ≤ m) (hyp : Hyp T A m pool)
    (large : 2*m ≤ pool.card) (hK : 0 < K)
    (init : Prepared A pool Λ m n p K)
    (budget : finalCost m K j ≤ n) :
    Prepared A pool Λ m n (p+j) (finalCost m K j) := by
  induction j with
  | zero => exact init
  | succ j ih =>
    have pos (r : ℕ) : 0 < finalCost m K r := by
      induction r with
      | zero => exact hK
      | succ r h =>
        rw [finalCost]
        have : 0 < m := by omega
        positivity
    rw [finalCost] at budget ⊢
    have room : 2*(m+1)*m*finalCost m K j ≤ n :=
      (Nat.mul_le_mul (by nlinarith) (Nat.le_self_pow (by decide) _)).trans budget
    have prev := ih ((Nat.le_mul_of_pos_left _ (by
      have : 0 < m := by omega
      positivity)).trans room)
    intro v hv
    simp only [Nat.add_succ, succ_nsmul] at hv
    choose y hy u hu eq using fun w => Set.mem_add.mp (hv w)
    obtain ⟨x,mem,inj,act⟩ := prev y hy
    refine ⟨x,mem,inj,?_⟩
    simpa only [eq] using advance hm (pos j) room hyp large x mem inj act u hu

/-- After a prefix of length p, pay for the remaining ordinary steps.
Translate the target table into hA and average over the tuple variable. -/
theorem seed_of_rows {p : ℕ} (hm : 2 ≤ m) (hyp : Hyp T A m pool)
    (large : 2*m ≤ pool.card) (hn : 0 < n) (hK : 0 < K) (hp : p ≤ m+1)
    (init : Prepared A pool Λ m n p K)
    (budget : finalCost m K (m+1-p) ≤ n) (u : Λ → H) :
    ∃ (z : H) (W : Finset Λ), Fintype.card Λ ≤ n*W.card ∧
      ∀ w ∈ W, z + u w ∈ Sums A m := by
  let : NeZero n := ⟨hn.ne'⟩
  have steps := finish_rows hm hyp large hK init budget
  rw [Nat.add_sub_of_le hp] at steps
  obtain ⟨X,hX,base⟩ := hyp.base_avoid univ u
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < pool.card by omega)
  obtain ⟨y,ht,out,_⟩ := (hyp.bad _ hc).omit hX
  have reps w : y-u w ∈ (m+1) • A := by
    rw [nsmul_eq_sums]
    exact base _ ht out _ (mem_univ w)
  obtain ⟨x,_,_,z,U,den,valid⟩ := steps _ reps
  obtain ⟨t,bound⟩ := slice U (den.trans (Nat.mul_le_mul_right _ budget))
  refine ⟨z+total x t-y,_,bound,?_⟩
  intro w hw
  rw [show z+total x t-y+u w = z+total x t-(y-u w) by abel]
  exact (valid (w,t) (mem_filter.mp hw).2).2.1

/-- The ordinary iteration works for every order m+1 ≥ 3. -/
theorem seed (hm : 2 ≤ m) (hyp : Hyp T A m pool)
    (size : m*N m ≤ pool.card) (u : Λ → H) :
    ∃ (z : H) (W : Finset Λ), Fintype.card Λ ≤ N m*W.card ∧
      ∀ w ∈ W, z + u w ∈ Sums A m := by
  have hn := N_ge m hm
  have large : 2*m ≤ pool.card := by
    rw [mul_comm]
    exact (Nat.mul_le_mul_left m (by omega : 2 ≤ N m)).trans size
  have cost (i : ℕ) : finalCost m 4 i = D m i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [finalCost, D, ih]
  exact seed_of_rows hm hyp large (by omega) (by decide) (Nat.zero_le _)
    (start_rows hm hyp large size) (cost _).le u

end GrekosScalar
