import Conjectures.RuzsaUniformDensityRare

/-! Mixed differences isolate any one vertex of either of two independent cubes. -/

noncomputable section
namespace Conjectures.Ruzsa
open Finset Filter Polynomial
open scoped BigOperators Topology

/-- The directions in S single out v among the indices in T. Translation
in direction i adds the same q to the selected arguments and leaves all
other arguments unchanged. Each differencing removes one direction. -/
theorem isolate {ι Ω : Type*} {A : ℕ → Type*} [∀ n, Fintype (A n)] [∀ n, Nonempty (A n)]
    (V : ∀ n, A n → Ω → Cyclic n) (w : Ω → ℤ) (v : Ω) (hw : w v ≠ 0)
    (sel : ι → Ω → Bool) (hv : ∀ i, sel i v = true)
    (τ : ι → ∀ n, ℕ → Equiv.Perm (A n))
    (hτ : ∀ i n q x u, V n (τ i n q x) u = V n x u + if sel i u then q else 0)
    (S : Finset ι) (T : Finset Ω) (hT : v ∈ T)
    (hsep : ∀ u ∈ T, (∀ i ∈ S, sel i u = true) → u = v)
    (P : ℤ[X]) (hp : P.natDegree = S.card) (hp₀ : P ≠ 0) :
    Tendsto (fun n => 𝔼 x : A n, hit (∑ u ∈ T, (w u : Cyclic n) *
      (P.map (Int.castRingHom (Cyclic n))).eval (V n x u))) atTop (𝓝 0) := by
  classical
  induction S using Finset.induction_on generalizing T P with
  | empty =>
    have ht : T = {v} := eq_singleton_iff_unique_mem.mpr ⟨hT, fun u hu => hsep u hu (by simp)⟩
    have he := eq_C_of_natDegree_eq_zero (by simpa using hp : P.natDegree = 0)
    have hne : w v * P.coeff 0 ≠ 0 := mul_ne_zero hw fun h => hp₀ (he.trans (by simp [h]))
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (w v * P.coeff 0).natAbs] with n hn
    have hcast : ((w v * P.coeff 0 : ℤ) : Cyclic n) ≠ 0 := by
      intro hc
      have hd := Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hc)
      have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hne) hd
      simp only [Int.natAbs_natCast] at hle
      omega
    rw [Int.cast_mul] at hcast
    conv_rhs => rw [ht, he]
    simp [hit, hcast]
  | @insert i S hi ih =>
    rw [card_insert_of_notMem hi] at hp
    apply rare_of_differences _ (τ i)
    intro a b hab
    let T' := T.filter (fun u => sel i u)
    have hv' : v ∈ T' := mem_filter.mpr ⟨hT, hv i⟩
    have hs' : ∀ u ∈ T', (∀ j ∈ S, sel j u = true) → u = v := by
      intro u hu h
      obtain ⟨ht,hi'⟩ := mem_filter.mp hu
      exact hsep u ht (by simpa [hi'] using h)
    obtain ⟨hd,hne⟩ := degreeDifference hp (by exact_mod_cast hab : (a : ℤ) ≠ b)
    apply (ih T' hv' hs' _ hd hne).congr
    intro n
    apply expect_congr rfl
    intro x _
    congr 1
    unfold T'
    rw [← sum_sub_distrib, sum_filter]
    apply sum_congr rfl
    intro u _
    rw [hτ, hτ, Polynomial.map_sub, eval_sub, map_taylor, map_taylor, taylor_eval, taylor_eval]
    cases h : sel i u <;> simp [mul_sub]

abbrev Vertex (s : ℕ) := Fin s → Bool
abbrev Cube (s : ℕ) (G : Type*) := G × (Fin s → G)
abbrev PairVertex (s : ℕ) := Bool × Vertex s
abbrev CubePair (s : ℕ) (G : Type*) := Cube s G × Cube s G

variable {s : ℕ} {G : Type*} [AddCommGroup G]

def vertex (x : Cube s G) (ω : Vertex s) : G :=
  x.1 + ∑ i, if ω i then x.2 i else 0

def pairVertex (x : CubePair s G) (u : PairVertex s) : G :=
  vertex (if u.1 then x.1 else x.2) u.2

private def move (i : Fin s) (b : Bool) (q : G) : Cube s G :=
  (if b then 0 else q, fun j => if j = i then (if b then q else -q) else 0)

private theorem vertex_move (i : Fin s) (b : Bool) (q : G) (x : Cube s G) (ω : Vertex s) :
    vertex (x + move i b q) ω = vertex x ω + if ω i = b then q else 0 := by
  have h (j : Fin s) :
      (if ω j then (x + move i b q).2 j else 0) =
      (if ω j then x.2 j else 0) +
        (if j = i then (if ω i then (if b then q else -q) else 0) else 0) := by
    by_cases hj : j = i <;> simp [move, hj, ite_add_zero]
  simp only [vertex, h, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
  cases b <;> cases he : ω i <;> simp [move] <;> abel

private def select (v : PairVertex s) (i : Fin s) (u : PairVertex s) : Bool :=
  decide (u.1 = v.1 ∧ u.2 i = v.2 i)

private def translate (v : PairVertex s) (i : Fin s) (n q : ℕ) :
    Equiv.Perm (CubePair s (Cyclic n)) :=
  Equiv.addRight (if v.1 then (move i (v.2 i) q, 0) else (0, move i (v.2 i) q))

private theorem translate_apply (v : PairVertex s) (i : Fin s) (n q : ℕ)
    (x : CubePair s (Cyclic n)) (u : PairVertex s) :
    pairVertex (translate v i n q x) u = pairVertex x u + if select v i u then q else 0 := by
  cases hv : v.1 <;> cases hu : u.1 <;>
    simp [translate, pairVertex, select, hu, hv, vertex_move]

/-- For any nonzero integer frequency on two s-cubes, the fraction of
solutions of the power-sum congruence tends to zero along all moduli. -/
theorem rareCube (hs : 0 < s) (w : PairVertex s → ℤ) (hw : w ≠ 0) :
    Tendsto (fun n => 𝔼 x : CubePair s (Cyclic n),
      hit (∑ u, (w u : Cyclic n) * pairVertex x u ^ s)) atTop (𝓝 0) := by
  obtain ⟨v,hv⟩ := Function.ne_iff.mp hw
  have hsep : ∀ u ∈ (univ : Finset (PairVertex s)),
      (∀ i ∈ univ, select v i u = true) → u = v := by
    intro u _ hu
    simp only [select, decide_eq_true_eq, mem_univ, forall_const] at hu
    exact Prod.ext (hu ⟨0,hs⟩).1 (funext fun i => (hu i).2)
  have e := isolate (fun n => @pairVertex s (Cyclic n) _) w v hv (select v)
    (by simp [select]) (translate v) (translate_apply v) univ univ (mem_univ v) hsep
    (X ^ s) (by simp) (by simp)
  simpa using e

end Conjectures.Ruzsa
