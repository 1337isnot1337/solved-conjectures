module

public import Conjectures.MajorityRegular.Words

/-!
# Moving mass between consecutive levels
-/

@[expose] public section

namespace RegularMajority
noncomputable section
open Finset
open scoped Classical

section Transfer

variable {V : Type*} [Fintype V] {A : Finset V} {v : V} {g : ℕ → ℝ} {H : ℝ}

/-- At j hits there are j ways to lose a hit (two alternatives each)
and n-j ways to gain one. The edge joining levels j-1 and j has weight g j. -/
def rate (n : ℕ) (g : ℕ → ℝ) (j : ℕ) : ℝ :=
  1 + (j * (2 * g j) + ((n-j : ℕ) : ℝ) * (-g (j+1)))

def flux (A : Finset V) (b : Draw V) (g : ℕ → ℝ) (v : V) (c : Draw V) : ℝ :=
  if c v = b v then 2 * g (hits A b c) else -g (hits A b c + 1)

omit [Fintype V] in
lemma rate_eq (A : Finset V) (b c : Draw V) (g : ℕ → ℝ) :
    rate A.card g (hits A b c) = 1 + ∑ v ∈ A, flux A b g v c := by
  have h := card_filter_add_card_filter_not (s := A) (fun v => c v = b v)
  have e : (A.filter fun v => ¬c v = b v).card = A.card - hits A b c := by
    unfold hits
    omega
  unfold flux
  rw [sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, e]
  rfl

/-- Weighted version of the one-coordinate symmetry used by mass_scoped. -/
lemma balanced (v : V) (a : Label) (F : Draw V → ℝ)
    (hF : ∀ c d, (∀ x, x ≠ v → c x = d x) → F c = F d) :
    (∑ c, if c v = a then 2 * F c else -F c) = 0 := by
  let f := fun b (c : Draw V) => if c v = b then 2 * F c else -F c
  have eq (b : Label) : ∑ c, f a c = ∑ c, f b c := by
    let e : Draw V ≃ Draw V :=
      Equiv.piCongrRight fun i => if i = v then Equiv.swap a b else Equiv.refl _
    apply Fintype.sum_equiv e
    intro c
    have at_v : c v = a ↔ e c v = b := by
      change _ ↔ (if v = v then Equiv.swap a b else Equiv.refl _) (c v) = b
      rw [ite_eq_left rfl]
      exact ⟨fun h => by rw [h, Equiv.swap_apply_left],
        fun h => (Equiv.swap a b).injective (h.trans (Equiv.swap_apply_left _ _).symm)⟩
    have away (x : V) (hx : x ≠ v) : c x = e c x := by
      change _ = (if x = v then Equiv.swap a b else Equiv.refl _) (c x)
      rw [ite_eq_right hx]
      rfl
    unfold f
    simp only [at_v, hF c (e c) away]
  have total : 3 * (∑ c, f a c) = 0 := by
    calc
      _ = ∑ _b : Label, ∑ c, f a c := by simp [Label]
      _ = ∑ b : Label, ∑ c, f b c := sum_congr rfl (fun b _ => eq b)
      _ = 0 := by
        rw [sum_comm]
        apply sum_eq_zero
        intro c _
        have e (b : Label) : f b c = (if c v = b then 3 * F c else 0) - F c := by
          unfold f
          split <;> ring
        simp [e, sum_sub_distrib, Label]
  exact (mul_eq_zero.mp total).resolve_left (by norm_num)

lemma neutral (hv : v ∈ A) (b : Draw V) (g : ℕ → ℝ) (E : Draw V → Prop)
    (he : ignores {v} E) :
    ∑ c, flux A b g v c * mark (E c) = 0 := by
  let F := fun c => g (hits (A.erase v) b c + 1) * mark (E c)
  have ind : ∀ c d : Draw V, (∀ x, x ≠ v → c x = d x) → F c = F d := by
    intro c d h
    have e : hits (A.erase v) b c = hits (A.erase v) b d := by
      unfold hits
      congr 1
      exact filter_congr fun x hx => by rw [h x (mem_erase.mp hx).1]
    unfold F
    rw [e, he c d (fun x hx => h x (by simpa using hx))]
  rw [← balanced v (b v) F ind]
  apply sum_congr rfl
  intro c _
  have e : hits A b c = if c v = b v then hits (A.erase v) b c + 1
      else hits (A.erase v) b c := by
    conv_lhs => rw [← insert_erase hv, hits, filter_insert]
    by_cases h : c v = b v <;> simp [hits,h]
  unfold flux F
  rw [e]
  split <;> ring

/-- If Q admits both the survivors of P and their changes away from
the target at v, the cost of the transfer is bounded by the gain Q \ P. -/
lemma transfer (hv : v ∈ A) (b : Draw V) (hg : ∀ j, 0 ≤ g j ∧ g j ≤ H)
    (P Q : Draw V → Prop) (hp : ∀ c, P c → Q c)
    (hq : ∀ c, P (splice {v} b c) → Q c) :
    ∑ c, flux A b g v c * mark (P c) ≤ H * (mass Q - mass P) := by
  let E := fun c => P (splice {v} b c)
  have he : ignores {v} E := by
    intro c d h
    have e : splice {v} b c = splice {v} b d := by
      funext x
      by_cases hx : x ∈ ({v} : Finset V)
      · simp [splice,hx]
      · simp [splice,hx,h x hx]
    simp only [E,e]
  have hH := (hg 0).1.trans (hg 0).2
  conv_rhs => rw [← zero_add (H * _), ← neutral hv b g E he]
  unfold mass
  rw [← sum_sub_distrib, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro c _
  by_cases hc : c v = b v
  · have e : E c ↔ P c := by
      have eq : splice {v} b c = c := by
        funext x
        by_cases hx : x = v <;> simp [splice,hx,hc]
      simp only [E,eq]
    rw [e]
    apply le_add_of_nonneg_right
    apply mul_nonneg hH
    by_cases h : P c
    · simp [mark,h,hp c h]
    · simpa [mark,h] using mark_nn (Q c)
  · have h := hg (hits A b c + 1)
    have heq : E c → Q c := hq c
    by_cases hP : P c
    · by_cases hE : E c <;> simp [flux,hc,mark,hP,hE,hp c hP,h.1]
    · by_cases hE : E c
      · simp [flux,hc,mark,hP,hE,heq hE]
        linarith only [h.2]
      · simpa [mark,hP,hE] using mul_nonneg hH (mark_nn (Q c))

lemma rate_total (A : Finset V) (b : Draw V) (g : ℕ → ℝ) :
    ∑ c, rate A.card g (hits A b c) = spaceSize V := by
  simp_rw [rate_eq]
  rw [sum_add_distrib, sum_comm (s := univ) (t := A)]
  have h (v : V) (hv : v ∈ A) : ∑ c, flux A b g v c = 0 := by
    simpa [mark] using neutral hv b g (fun _ => True) (by intros c d _; rfl)
  rw [sum_eq_zero h]
  simp [spaceSize]

lemma rate_cost (A : Finset V) (b : Draw V) (hg : ∀ j, 0 ≤ g j ∧ g j ≤ H)
    (P : Draw V → Prop) (L : ℝ)
    (h : ∀ v ∈ A, ∃ Q : Draw V → Prop, mass Q ≤ L * mass P ∧
      (∀ c, P c → Q c) ∧ ∀ c, P (splice {v} b c) → Q c) :
    ∑ c, rate A.card g (hits A b c) * mark (P c) ≤
      (1 + A.card * H * (L-1)) * mass P := by
  simp_rw [rate_eq, add_mul, one_mul, sum_mul]
  rw [sum_add_distrib, sum_comm (s := univ) (t := A)]
  have bound (v : V) (hv : v ∈ A) :
      ∑ c, flux A b g v c * mark (P c) ≤ H * (L * mass P - mass P) := by
    obtain ⟨Q,hQ,hp,hq⟩ := h v hv
    exact (transfer hv b hg P Q hp hq).trans
      (mul_le_mul_of_nonneg_left (sub_le_sub hQ le_rfl) ((hg 0).1.trans (hg 0).2))
  have le := sum_le_sum bound
  rw [sum_const, nsmul_eq_mul] at le
  refine (add_le_add le_rfl le).trans ?_
  unfold mass
  exact le_of_eq (by ring)

end Transfer

end
end RegularMajority
