import Conjectures.Erdos813LocalTriangle.LongRows

/-!
# Counting tips and weighted neighbors

All sums here run over ordered pairs and are not divided by the number of vertices. They correspond
to equations (1), (2), (8), (10), (11) and (12) of the written proof.
-/

open Finset Classical

noncomputable section

namespace Erdos813LocalTriangle

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {A : ℕ}

/-- The number of common selected neighbors. -/
def tt (X : V → Finset V) (u w : V) : ℕ := #(X u ∩ X w)

omit [Fintype V] in
lemma tt_comm (X : V → Finset V) (u w : V) : tt X u w = tt X w u := by
  unfold tt; rw [inter_comm]

/-- The square sum over ordered adjacent pairs. It is `2 n T` in the written proof. -/
def TT (G : SimpleGraph V) (X : V → Finset V) : ℕ := ∑ u, ∑ w ∈ nb G u, tt X u w ^ 2

/-- Twice the number of edges inside the selected sets. It is `2 n M` in the written proof. -/
def MM (G : SimpleGraph V) (X : V → Finset V) : ℕ := ∑ u, ∑ x ∈ X u, #(X u ∩ nb G x)

/-- The weight `L(u,z)` of a selected neighbor. -/
def LL (G : SimpleGraph V) (X : V → Finset V) (u z : V) : ℕ :=
  ∑ w ∈ (nb G u).filter (z ∈ X ·), tt X u w

/-- The number of isolated extenders of `v` selected at `u`. -/
def bb (G : SimpleGraph V) (X : V → Finset V) (v u : V) : ℕ := #(iso G v ∩ X u)

/-- The sum of the `bb` over the rows `R v`. -/
def P1 (G : SimpleGraph V) (X R : V → Finset V) : ℕ := ∑ v, ∑ u ∈ R v, bb G X v u

/-- The square sum of the `bb` over the rows `R v`. -/
def P2 (G : SimpleGraph V) (X R : V → Finset V) : ℕ := ∑ v, ∑ u ∈ R v, bb G X v u ^ 2

/-- Edges among the rows, weighted by the squared number of common tips. -/
def E2 (G : SimpleGraph V) (X R : V → Finset V) : ℕ :=
  ∑ v, ∑ u ∈ R v, ∑ w ∈ nb G u ∩ R v, #(iso G v ∩ (X u ∩ X w)) ^ 2

/-- The estimate for tips from the bound on sets by their edges, for arbitrary index sets. -/
theorem Good.tips (h : Good G A) {ι : Type*} (R : V → Finset V) (Θ : V → Finset ι)
    (r : V → ι → Prop) (N : ℕ) (hN : ∀ v, #(Θ v) ≤ N) (a : V → V → ℕ) (b : V → V → V → ℕ)
    (ha : ∀ v u, a v u = #((Θ v).filter (r u)))
    (hb : ∀ v u w, b v u w = #((Θ v).filter fun i => r u i ∧ r w i)) :
    (∑ v, ∑ u ∈ R v, a v u) ^ 2 ≤ Fintype.card V * N * A *
      (∑ v, ∑ u ∈ R v, a v u + ∑ v, ∑ u ∈ R v, ∑ w ∈ nb G u ∩ R v, b v u w) := by
  simp only [ha, hb]
  let B : V → ι → Finset V := fun v i => (R v).filter (r · i)
  have e1 : ∀ v, ∑ u ∈ R v, #((Θ v).filter (r u)) = ∑ i ∈ Θ v, #(B v i) := by
    intro v
    simp only [card_filter, B]
    exact sum_comm
  have e2 : ∀ v, ∑ u ∈ R v, ∑ w ∈ nb G u ∩ R v, #((Θ v).filter fun i => r u i ∧ r w i) =
      ∑ i ∈ Θ v, ∑ u ∈ B v i, #(nb G u ∩ B v i) := by
    intro v
    have : ∀ i, ∑ u ∈ B v i, #(nb G u ∩ B v i) =
        ∑ u ∈ R v, ∑ w ∈ nb G u ∩ R v, if r u i ∧ r w i then 1 else 0 := by
      intro i
      simp only [B, sum_filter]
      refine sum_congr rfl fun u _ => ?_
      by_cases hu : r u i
      · simp only [hu, ite_true, true_and]
        rw [← card_filter]
        congr 1
        ext w
        simp [and_assoc]
      · simp [hu]
    simp only [this, card_filter]
    symm
    rw [sum_comm]
    exact sum_congr rfl fun u _ => sum_comm
  simp only [e1, e2]
  rw [sum_sigma', sum_sigma', ← sum_add_distrib]
  set Sg := univ.sigma Θ with hS
  have hcard : #Sg ≤ Fintype.card V * N := by
    rw [hS, card_sigma, ← card_univ, ← smul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun v _ => hN v
  calc (∑ x ∈ Sg, #(B x.1 x.2)) ^ 2 ≤ #Sg * ∑ x ∈ Sg, #(B x.1 x.2) ^ 2 :=
        sq_sum_le_card_mul_sum_sq
    _ ≤ (Fintype.card V * N) * ∑ x ∈ Sg, A * (#(B x.1 x.2) +
          ∑ u ∈ B x.1 x.2, #(nb G u ∩ B x.1 x.2)) := by
        gcongr with x
        exact turan G _ _ fun T _ hT => h.ind T hT
    _ = _ := by rw [← mul_sum]; ring

theorem Good.card_iso (h : Good G A) (v : V) : #(iso G v) ≤ A := h.ind _ (iso_ind G v)

/-- Single tips. -/
theorem Good.tips_one (h : Good G A) (X R : V → Finset V) :
    P1 G X R ^ 2 ≤ Fintype.card V * A ^ 2 * (P1 G X R +
      ∑ v, ∑ u ∈ R v, ∑ w ∈ nb G u ∩ R v, #(iso G v ∩ (X u ∩ X w))) := by
  have := h.tips R (iso G) (fun u z => z ∈ X u) A h.card_iso (bb G X)
    (fun v u w => #(iso G v ∩ (X u ∩ X w))) (fun v u => congrArg card (by ext; simp))
    (fun v u w => congrArg card (by ext; simp))
  unfold P1
  calc _ ≤ _ := this
    _ = _ := by ring

/-- Ordered pairs of tips. -/
theorem Good.tips_two (h : Good G A) (X R : V → Finset V) :
    P2 G X R ^ 2 ≤ Fintype.card V * A ^ 3 * (P2 G X R + E2 G X R) := by
  have := h.tips R (fun v => iso G v ×ˢ iso G v) (fun u z => z.1 ∈ X u ∧ z.2 ∈ X u) (A ^ 2)
    (fun v => by rw [card_product, pow_two]; exact Nat.mul_le_mul (h.card_iso v) (h.card_iso v))
    (fun v u => bb G X v u ^ 2) (fun v u w => #(iso G v ∩ (X u ∩ X w)) ^ 2)
    (fun v u => by
      rw [bb, pow_two, ← card_product]
      exact congrArg card (by ext; simp only [mem_filter, mem_product, mem_inter]; tauto))
    (fun v u w => by
      rw [pow_two, ← card_product]
      exact congrArg card (by ext; simp only [mem_filter, mem_product, mem_inter]; tauto))
  unfold P2 E2
  calc _ ≤ _ := this
    _ = _ := by ring

theorem P1_sq_le (G : SimpleGraph V) (X R : V → Finset V) :
    P1 G X R ^ 2 ≤ (∑ v, #(R v)) * P2 G X R := by
  unfold P1 P2
  rw [sum_sigma', sum_sigma', ← card_sigma]
  exact sq_sum_le_card_mul_sum_sq

/-- Charging a pair of tips to the weight of its first tip. -/
theorem E2_le_weight (G : SimpleGraph V) (X R : V → Finset V) (L : ℕ)
    (hL : ∀ u, ∀ z ∈ X u, LL G X u z ≤ L) : E2 G X R ≤ L * P1 G X R := by
  unfold E2 P1
  rw [mul_sum]
  refine sum_le_sum fun v _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun u _ => ?_
  have e : ∀ w, #(iso G v ∩ (X u ∩ X w)) ^ 2 ≤
      ∑ z ∈ iso G v ∩ X u, if z ∈ X w then tt X u w else 0 := by
    intro w
    rw [← sum_filter, sum_const, smul_eq_mul, pow_two]
    refine Nat.mul_le_mul (le_of_eq ?_) (card_le_card inter_subset_right)
    congr 1; ext; simp [and_assoc]
  calc ∑ w ∈ nb G u ∩ R v, #(iso G v ∩ (X u ∩ X w)) ^ 2
      ≤ ∑ w ∈ nb G u, #(iso G v ∩ (X u ∩ X w)) ^ 2 := sum_le_sum_of_subset inter_subset_left
    _ ≤ ∑ w ∈ nb G u, ∑ z ∈ iso G v ∩ X u, if z ∈ X w then tt X u w else 0 :=
        sum_le_sum fun w _ => e w
    _ = ∑ z ∈ iso G v ∩ X u, LL G X u z := by
        rw [sum_comm]; exact sum_congr rfl fun z _ => by rw [LL, sum_filter]
    _ ≤ _ := by
        rw [bb, mul_comm, ← smul_eq_mul]
        exact sum_le_card_nsmul _ _ _ fun z hz => hL u z (mem_inter.1 hz).2

/-- The mixed count: every row used at `v` has selected `v` in `Y`. -/
theorem E2_le_mixed (G : SimpleGraph V) (X Y R : V → Finset V) (hR : ∀ v, ∀ u ∈ R v, v ∈ Y u) :
    E2 G X R ≤ ∑ u, ∑ w ∈ nb G u, tt X u w ^ 2 * #(Y u ∩ Y w) := by
  unfold E2
  calc ∑ v, ∑ u ∈ R v, ∑ w ∈ nb G u ∩ R v, #(iso G v ∩ (X u ∩ X w)) ^ 2
      ≤ ∑ v, ∑ u, ∑ w ∈ nb G u, if v ∈ Y u ∩ Y w then tt X u w ^ 2 else 0 := by
        refine sum_le_sum fun v _ => ?_
        refine le_trans ?_ (sum_le_sum_of_subset (subset_univ (R v)))
        refine sum_le_sum fun u hu => ?_
        rw [inter_comm, ← filter_mem_eq_inter, filter_mem_eq_inter, inter_comm,
          ← filter_mem_eq_inter, sum_filter]
        refine sum_le_sum fun w _ => ?_
        by_cases hw : w ∈ R v
        · rw [ite_eq_left hw, ite_eq_left (mem_inter.2 ⟨hR v u hu, hR v w hw⟩)]
          exact Nat.pow_le_pow_left (card_le_card inter_subset_right) 2
        · simp [hw]
    _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun u _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun w _ => ?_
        rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
        congr 2; ext; simp

/-- Equations (1) and (8), before taking a square root. -/
theorem Good.edge_count (h : Good G A) {X : V → Finset V} {p : ℕ} (hX : ∀ u, X u ⊆ nb G u)
    (hp : ∀ u, Expands G p (X u)) : ∃ P : ℕ, p * MM G X ≤ 10 * A ^ 2 * Fintype.card V + P ∧
      P ^ 2 ≤ Fintype.card V * A ^ 2 * (P + TT G X) := by
  let R : V → Finset V := fun v => univ.filter fun u => v ∈ X u
  have hR : ∀ v, R v ⊆ nb G v := fun v u hu =>
    mem_nb.2 (mem_nb.1 (hX u (mem_filter.1 hu).2)).symm
  refine ⟨P1 G X R, ?_, (h.tips_one X R).trans ?_⟩
  · have e : MM G X = ∑ v, ∑ u ∈ R v, #(X u ∩ nb G v) := by
      unfold MM
      rw [sum_comm' (t' := univ) (s' := R) (by simp [R])]
    rw [e, P1, mul_sum, mul_comm (10 * A ^ 2), ← card_univ, ← smul_eq_mul (#univ), ← sum_const,
      ← sum_add_distrib]
    refine sum_le_sum fun v _ => ?_
    obtain ⟨a, ha, hb⟩ := h.rows hX hp v (R v) (hR v) (fun u => X u ∩ nb G v) fun _ _ => Subset.rfl
    calc p * ∑ u ∈ R v, #(X u ∩ nb G v) ≤ ∑ u ∈ R v, (a u + bb G X v u) := by
          rw [mul_sum]; exact sum_le_sum fun u hu => (hb u hu).1
      _ ≤ _ := by rw [sum_add_distrib]; gcongr
  · gcongr
    calc ∑ v, ∑ u ∈ R v, ∑ w ∈ nb G u ∩ R v, #(iso G v ∩ (X u ∩ X w))
        ≤ ∑ v, ∑ u, ∑ w ∈ nb G u, if v ∈ X u ∩ X w then tt X u w else 0 := by
          refine sum_le_sum fun v _ => ?_
          refine le_trans ?_ (sum_le_sum_of_subset (subset_univ (R v)))
          refine sum_le_sum fun u hu => ?_
          rw [← filter_mem_eq_inter, sum_filter]
          refine sum_le_sum fun w _ => ?_
          by_cases hw : w ∈ R v
          · rw [ite_eq_left hw, ite_eq_left (mem_inter.2 ⟨(mem_filter.1 hu).2, (mem_filter.1 hw).2⟩)]
            exact card_le_card inter_subset_right
          · simp [hw]
      _ = TT G X := by
          unfold TT
          rw [sum_comm]
          refine sum_congr rfl fun u _ => ?_
          rw [sum_comm]
          refine sum_congr rfl fun w _ => ?_
          rw [← sum_filter, sum_const, smul_eq_mul, pow_two]
          congr 2; ext; simp

/-- Equations (2) and (11): the square sum over short rows. -/
theorem Good.short_rows (h : Good G A) {X : V → Finset V} {p : ℕ} (hX : ∀ u, X u ⊆ nb G u)
    (hp : ∀ u, Expands G p (X u)) (R : V → Finset V) (hR : ∀ v, R v ⊆ nb G v)
    (hs : ∀ v, ∀ u ∈ R v, p * tt X v u ≤ 4 * A) :
    p ^ 2 * ∑ v, ∑ u ∈ R v, tt X v u ^ 2 ≤ 80 * A ^ 3 * Fintype.card V + 2 * P2 G X R := by
  rw [P2, mul_sum, mul_comm (80 * A ^ 3), ← card_univ, ← smul_eq_mul (#univ), ← sum_const, mul_sum,
    ← sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  obtain ⟨a, ha, hb⟩ := h.rows hX hp v (R v) (hR v) (fun u => X v ∩ X u) fun u _ z hz => by
    obtain ⟨h1, h2⟩ := mem_inter.1 hz
    exact mem_inter.2 ⟨h2, hX v h1⟩
  calc p ^ 2 * ∑ u ∈ R v, tt X v u ^ 2 ≤ ∑ u ∈ R v, (2 * (4 * A) * a u + 2 * bb G X v u ^ 2) := by
        rw [mul_sum]
        refine sum_le_sum fun u hu => ?_
        have h1 := (hb u hu).1
        have h2 := (hb u hu).2.trans (hs v u hu)
        change p * tt X v u ≤ a u + bb G X v u at h1
        calc p ^ 2 * tt X v u ^ 2 = (p * tt X v u) ^ 2 := by ring
          _ ≤ (a u + bb G X v u) ^ 2 := Nat.pow_le_pow_left h1 2
          _ ≤ 2 * a u * a u + 2 * bb G X v u ^ 2 := by
              zify; nlinarith [sq_nonneg ((a u : ℤ) - bb G X v u)]
          _ ≤ 2 * (4 * A) * a u + 2 * bb G X v u ^ 2 := by gcongr
    _ = 2 * (4 * A) * ∑ u ∈ R v, a u + 2 * ∑ u ∈ R v, bb G X v u ^ 2 := by
        rw [sum_add_distrib, mul_sum, mul_sum]
    _ ≤ 2 * (4 * A) * (10 * A ^ 2) + 2 * ∑ u ∈ R v, bb G X v u ^ 2 := by gcongr
    _ = _ := by ring

end Erdos813LocalTriangle
