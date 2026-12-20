import Conjectures.UlamPrepareAssign

/-! The tripartite systems used for the row alignment argument. -/

namespace Ulam.Moment
open Finset Function Filter Real Ulam.Many UnavoidablePartite UnavoidableBranching
open scoped Classical
noncomputable section

variable {n m k K : ℕ} {S T : Finset (Fin 3 → Fin n)} {Q : System (Fin n)}
    {z d : ℝ} {x y w : Fin n}

theorem prepare (hk : 4 ≤ k) :
    ∀ᶠ n : ℕ in atTop, ∀ {m : ℕ} {S₀ : Fin k → System (Fin n)}, 0 < m →
      ∀ (i : Fin k) (f : Fin K → Fin k), (∀ j, f j ≠ i) → (∀ l, l ≠ i → ∃ j, f j = l) →
      (∀ l, Triple (S₀ l)) → (∀ l, m ≤ 2*(S₀ l).card) → (S₀ i).card ≤ m →
      ((Duo.supp (S₀ i)).card:ℝ) ≤ 3*s m*log n →
      (∀ l, l ≠ i → ∀ x, (degree (S₀ l) x:ℝ) ≤ 4*(n:ℝ)^2*p n m*(n:ℝ)^b k) →
      (∃ l, l ≠ i ∧ ∀ q : Finset (Fin n), q.card = 2 →
        (codegree (S₀ l) q:ℝ) ≤ (n:ℝ)^(1-a k)) →
      (∃ l, l ≠ i ∧ 8*((S₀ l).filter (corner (S₀ l) (B n m*(n:ℝ)^(-a k)))).card < m) →
      ∃ S : Fin k → Finset (Fin 3 → Fin n), (∀ l, Partite (S l)) ∧
        (∀ l, ∀ e ∈ S l, edge e ∈ S₀ l) ∧ c*m ≤ (S i).card ∧
        ((rows (row (S i))).card:ℝ) ≤ 3*s m*log n ∧
        ∀ y ∈ rows (row (S i)), ((row (S i) y).card:ℝ) ≤ 12*(s m)^2 ∧
          Regime k m (row (S i) y) (fun j => row (S (f j))) := by
  filter_upwards [eventually_corners hk,eventually_gt_atTop 1] with n room hn
  rintro m S₀ hm i f away onto tr mass small size cap ⟨a',an,rare⟩ ⟨b',bn,few⟩
  have big : 1 < (n:ℝ) := by exact_mod_cast hn
  choose S part lo hi using assign big room hm i b' tr mass small size cap few
  have p := lo i rfl
  have q := fun j => hi (f j) (away j)
  refine ⟨S,fun l => (part l).part,fun l => (part l).edge_mem,p.mass,p.count,?_⟩
  intro y hy
  refine ⟨p.upper y hy,p.lower y hy,p.max y,?_,?_,?_,?_,?_⟩
  · intro j
    rw [row_sum]
    exact (q j).mass
  · exact fun j x hx => ⟨(q j).lower x hx,(q j).upper x⟩
  · exact fun j x _ => ((q j).max x).increase (req_le hk big m _ _)
  · obtain ⟨j,rfl⟩ := onto b' bn
    refine ⟨j,fun x _ => ?_⟩
    have l := (q j).max x
    rw [req,ite_eq_left rfl] at l
    exact l
  obtain ⟨j,rfl⟩ := onto a' an
  exact ⟨j,(part _).row_rare (by positivity) rare⟩

end
end Ulam.Moment
