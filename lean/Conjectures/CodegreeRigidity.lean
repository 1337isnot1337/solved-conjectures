import Conjectures.CodegreeRigidity.Contraction
import Conjectures.CodegreeRigidity.Limits

/-!
# Many common neighbours make a graph rigid

A finite graph is `d`-rigid (`IsRigid`) if every framework on points of `ℝ^d` with algebraically
independent coordinates is infinitesimally rigid, and globally `d`-rigid (`GloballyRigid`) if the
edge lengths of such a framework determine all distances.  `MinCodegree G k` says that every two
different vertices of `G` have at least `k` common neighbours.

* `rigid_of_large` (Theorem 1): codegrees at least `d` and `n ≥ d ^ 3` give `d`-rigidity.
* `rigid_div_sixteen` (Theorem 2): codegrees at least `k` give `⌊k / 16⌋`-rigidity.
* `exists_constant`: the positive answer to the question of Krivelevich, Lew and Michaeli.
* `globallyRigid_of_large` (Corollary 3): codegrees at least `d + 1` and `n ≥ (d + 1) ^ 3` give
  global `d`-rigidity.
* `exists_sharp`: the dimension in Theorem 1 and the bound in Corollary 3 are best possible.
* `k14_spec`, `const_le`, `density_optimal`, `exists_large_not_isRigid`: the limits of Section 5 of
  the written proof.

The published theorems that the written proof cites are not assumed.  `villanyi` (Theorem 4),
`isRigid_of_quotient` (T2) and Jordán's theorem `IsRigid.globallyRigid` are proved, and
`isRigid_of_dense` takes the place of the minimum degree theorem (T1).
-/

namespace CodegreeRigidity

/-- **Theorem 1.**  Let `d ≥ 1`.  A graph on `n ≥ d ^ 3` vertices in which every two vertices have at
least `d` common neighbours is `d`-rigid. -/
theorem rigid_of_large {V : Type*} [Fintype V] {d : ℕ} (hd : 1 ≤ d) (G : SimpleGraph V)
    (hn : d ^ 3 ≤ Fintype.card V) (hG : MinCodegree G d) : IsRigid d G := by
  classical
  exact isRigid_of_minCodegree hd G hn hG

/-- **Theorem 2.**  A graph in which every two vertices have at least `k` common neighbours is
`⌊k / 16⌋`-rigid. -/
theorem rigid_div_sixteen {V : Type*} [Fintype V] (k : ℕ) (G : SimpleGraph V)
    (hG : MinCodegree G k) : IsRigid (k / 16) G := by
  classical
  exact isRigid_div k G hG

/-- **The question of Krivelevich, Lew and Michaeli.**  There is an absolute constant `c > 0` such
that every graph with minimum codegree at least `k ≥ 1` is `⌊c k⌋`-rigid. -/
theorem exists_constant : ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 1 ≤ k → ∀ (V : Type*) [Fintype V]
    (G : SimpleGraph V), MinCodegree G k → IsRigid ⌊c * k⌋₊ G := by
  refine ⟨1 / 16, by norm_num, fun k _ V _ G hG => ?_⟩
  have h : ⌊(1 / 16 : ℝ) * k⌋₊ = k / 16 := by
    rw [Nat.floor_eq_iff (by positivity)]
    have h1 : 16 * (k / 16) ≤ k := Nat.mul_div_le k 16
    have h2 : k < 16 * (k / 16) + 16 := by omega
    have h1' : (16 : ℝ) * (k / 16 : ℕ) ≤ k := by exact_mod_cast h1
    have h2' : (k : ℝ) < 16 * (k / 16 : ℕ) + 16 := by exact_mod_cast h2
    constructor <;> linarith
  rw [h]
  exact rigid_div_sixteen k G hG

/-- **Corollary 3.**  A graph on `n ≥ (d + 1) ^ 3` vertices in which every two vertices have at
least `d + 1` common neighbours is globally `d`-rigid. -/
theorem globallyRigid_of_large {V : Type*} [Fintype V] (d : ℕ) (G : SimpleGraph V)
    (hn : (d + 1) ^ 3 ≤ Fintype.card V) (hG : MinCodegree G (d + 1)) : GloballyRigid d G := by
  classical
  exact globallyRigid_of_minCodegree d G hn hG

open Matrix

/-- Rigidity for all generic configurations is the same as rigidity for one of them, so the two
forms of the usual definition agree. -/
theorem isRigid_iff_exists {V : Type*} [Fintype V] {d : ℕ} (G : SimpleGraph V) :
    IsRigid d G ↔ ∃ p : Cfg d V, IsGen p ∧ InfRigid G p := by
  classical
  constructor
  · intro h
    obtain ⟨p, hp⟩ := exists_isGen d V
    exact ⟨p, hp, h p hp⟩
  · rintro ⟨p, hp, h⟩
    exact (isRigid_iff_rk G hp).2 ((infRigid_iff_rk G hp).1 h)

/-- A graph is `1`-rigid if and only if every two vertices are connected by a path. -/
theorem isRigid_one_iff {V : Type*} [Fintype V] (G : SimpleGraph V) :
    IsRigid 1 G ↔ G.Preconnected := by
  classical
  constructor
  · intro h u v
    by_contra huv
    obtain ⟨p, hp⟩ := exists_isGen 1 V
    have hne : u ≠ v := fun e => huv (e ▸ SimpleGraph.Reachable.refl u)
    have h1 := h p hp (fun w _ => if G.Reachable u w then 1 else 0) (by
      intro a b hab
      have : G.Reachable u a ↔ G.Reachable u b :=
        ⟨fun h => h.trans hab.reachable, fun h => h.trans hab.symm.reachable⟩
      simp [dotProduct, this]) u v
    simp only [dotProduct, Fin.sum_univ_one, Pi.sub_apply, SimpleGraph.Reachable.refl, ite_true,
      huv, ite_false, sub_zero, mul_one] at h1
    exact gen_ne hp hne 0 h1
  · intro h p hp m hm u v
    have key : ∀ a b, G.Adj a b → m a 0 = m b 0 := by
      intro a b hab
      have h1 := hm a b hab
      simp only [dotProduct, Fin.sum_univ_one, Pi.sub_apply] at h1
      exact sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left (gen_ne hp hab.ne 0))
    obtain ⟨w⟩ := h u v
    have h2 : m u 0 = m v 0 := by
      induction w with
      | nil => rfl
      | cons hab _ ih => exact (key _ _ hab).trans ih
    simp [dotProduct, h2]

end CodegreeRigidity
