import Conjectures.RandomGraphRigidity.Rounds

/-!
# Absorption in the sparse case (Step 4)

With high probability no small set `Z` of vertices contains `|Z| r n / 4` pairs of the random graph
(`Pr_dense_spot_le`).  Then an almost complete closure is complete (`full_of_no_spot`).
-/

open Finset

namespace RandomGraphRigidity

open CodegreeRigidity (Cfg IsGen row rk rs R clq)

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

/-- The pairs inside `Z`. -/
def inn (Z : Finset V) : Finset (Sym2 V) := (Z ×ˢ Z).image fun x => s(x.1, x.2)

theorem mem_inn {Z : Finset V} {u v : V} (hu : u ∈ Z) (hv : v ∈ Z) : s(u, v) ∈ inn Z :=
  mem_image.2 ⟨(u, v), mem_product.2 ⟨hu, hv⟩, rfl⟩

theorem card_inn_le (Z : Finset V) : #(inn Z) ≤ #Z * #Z :=
  card_image_le.trans_eq (card_product _ _)

theorem exp_two_le : Real.exp 2 ≤ 8 := by
  have h1 := Real.exp_one_lt_d9
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [h2]
  nlinarith [Real.exp_pos 1]

/-- No small set of vertices contains many pairs of the random graph. -/
theorem Pr_dense_spot_le {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    Pr r (fun Q : Finset (Sym2 V) => ∃ Z ∈ univ.filter (fun Z : Finset V => Z.Nonempty ∧
      32 * #Z ≤ Fintype.card V), #Z * (r * Fintype.card V / 4) ≤ (#(Q ∩ inn Z) : ℝ)) ≤
      Real.exp (Fintype.card V * Real.exp (-(r * Fintype.card V / 4))) - 1 := by
  set y := r * Fintype.card V / 4 with hy
  have h2 : ∀ Z ∈ univ.filter (fun Z : Finset V => Z.Nonempty ∧ 32 * #Z ≤ Fintype.card V),
      Pr r (fun Q : Finset (Sym2 V) => #Z * y ≤ (#(Q ∩ inn Z) : ℝ)) ≤ Real.exp (-y) ^ #Z := by
    intro Z hZ
    have hZn : (32 : ℝ) * #Z ≤ Fintype.card V := by exact_mod_cast (mem_filter.1 hZ).2.2
    refine (Pr_le_card h0 h1 (inn Z) (t := 2) (by norm_num)).trans ?_
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    have h3 : (#(inn Z) : ℝ) ≤ #Z * #Z := by exact_mod_cast card_inn_le Z
    have h4 : 0 ≤ Real.exp 2 - 1 := by linarith [Real.one_le_exp (show (0 : ℝ) ≤ 2 by norm_num)]
    have h5 : r * (Real.exp 2 - 1) * #(inn Z) ≤ r * 8 * (#Z * #Z) := by
      gcongr; linarith [exp_two_le]
    have h6 : r * 8 * (#Z * #Z) ≤ #Z * y := by
      calc r * 8 * (#Z * #Z) = r * #Z / 4 * (32 * #Z) := by ring
        _ ≤ r * #Z / 4 * Fintype.card V := by gcongr
        _ = _ := by rw [hy]; ring
    linarith
  refine (Pr_exists_le h0 h1 _ _).trans ((Finset.sum_le_sum h2).trans ?_)
  have h3 : ∑ Z ∈ univ.filter (fun Z : Finset V => Z.Nonempty ∧ 32 * #Z ≤ Fintype.card V),
      Real.exp (-y) ^ #Z ≤ ∑ Z ∈ (univ : Finset (Finset V)).erase ∅, Real.exp (-y) ^ #Z :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun Z hZ => mem_erase.2
      ⟨(mem_filter.1 hZ).2.1.ne_empty, mem_univ _⟩) fun _ _ _ => by positivity
  have h4 : ∑ Z : Finset V, Real.exp (-y) ^ #Z = (1 + Real.exp (-y)) ^ Fintype.card V := by
    have := Finset.prod_one_add (f := fun _ : V => Real.exp (-y)) univ
    rw [prod_const, card_univ, powerset_univ] at this
    rw [this]
    exact Finset.sum_congr rfl fun Z _ => by rw [prod_const]
  have h5 := Finset.add_sum_erase univ (fun Z : Finset V => Real.exp (-y) ^ #Z) (mem_univ ∅)
  rw [h4, card_empty, pow_zero] at h5
  have h6 : (1 + Real.exp (-y)) ^ Fintype.card V ≤
      Real.exp (Fintype.card V * Real.exp (-y)) := by
    rw [Real.exp_nat_mul]
    have := Real.add_one_le_exp (Real.exp (-y))
    gcongr
    linarith
  linarith

/-- **Step 4** of the sparse case, deterministic part. -/
theorem full_of_no_spot {r ε : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (hε : 0 ≤ ε)
    (hn : 8 ≤ Fintype.card V)
    (hd : (d : ℝ) ≤ (1 / 2 - ε) * (r * Fintype.card V)) {p : Cfg d V} (hp : IsGen p)
    (Q : Finset (Sym2 V))
    (hM : (#(missing p (Q : Set (Sym2 V))) : ℝ) < 1 / 4096 * (Fintype.card V : ℝ) ^ 2)
    (hdeg : ∀ v, (1 - ε) * r * Fintype.card V < #(Q ∩ inc v))
    (hZ : ∀ Z : Finset V, Z.Nonempty → 32 * #Z ≤ Fintype.card V →
      (#(Q ∩ inn Z) : ℝ) < #Z * (r * Fintype.card V / 4)) :
    ∀ e, row p e ∈ rs p (Q : Set (Sym2 V)) := by
  have hn' : (8 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  have hrn : r * Fintype.card V ≤ Fintype.card V := mul_le_of_le_one_left (by linarith) h1
  have hrn0 : 0 ≤ r * Fintype.card V := by positivity
  obtain ⟨T, hT, hTc⟩ := exists_clique (c := 1 / 2) (γ := 1 / 4096) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by linarith) (by nlinarith) hp _ _
    (fun e he => mem_missing.2 he) hM.le
  have hsq : √(1 / 4096 : ℝ) = 1 / 64 := by
    rw [show (1 / 4096 : ℝ) = (1 / 64) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsq] at hT
  refine absorb hp _ T hTc fun T' hTT' hT' => ?_
  by_contra hcon
  push Not at hcon
  have hlow : ∀ v ∉ T', #(nbr (Q : Set (Sym2 V)) T' v) < d := by
    intro v hv
    by_contra hc
    obtain ⟨u, hu, hu'⟩ := hcon v hv (nbr (Q : Set (Sym2 V)) T' v)
      (fun u hu => (mem_nbr.1 hu).1) (not_lt.1 hc)
    exact hu' (CodegreeRigidity.row_mem (mem_nbr.1 hu).2)
  have hne : T'ᶜ.Nonempty := by
    rw [nonempty_iff_ne_empty, Ne, compl_eq_empty_iff]; exact hT'
  have hcard : 32 * #T'ᶜ ≤ Fintype.card V := by
    have h2 : (#T : ℝ) ≤ #T' := by exact_mod_cast card_le_card hTT'
    have h3 : (#T'ᶜ : ℝ) = Fintype.card V - #T' := by
      rw [card_compl, Nat.cast_sub (card_le_univ _)]
    have : (32 : ℝ) * #T'ᶜ ≤ Fintype.card V := by rw [h3]; linarith
    exact_mod_cast this
  refine absurd (hZ _ hne hcard) (not_lt.2 ?_)
  have h2 : ∀ v ∈ T'ᶜ, r * Fintype.card V / 2 ≤ #((Q ∩ inn T'ᶜ).filter fun e => v ∈ e) := by
    intro v hv
    have h3 : Q ∩ inc v ⊆ (nbr (Q : Set (Sym2 V)) T' v).image (fun u => s(v, u)) ∪
        (Q ∩ inn T'ᶜ).filter fun e => v ∈ e := by
      intro e he
      obtain ⟨he1, he2⟩ := mem_inter.1 he
      obtain ⟨u, -, rfl⟩ := mem_image.1 he2
      by_cases hu : u ∈ T'
      · exact mem_union_left _ (mem_image.2 ⟨u, mem_nbr.2 ⟨hu, he1⟩, rfl⟩)
      · exact mem_union_right _ (mem_filter.2
          ⟨mem_inter.2 ⟨he1, mem_inn hv (mem_compl.2 hu)⟩, by simp⟩)
    have h4 : #(Q ∩ inc v) ≤ #(nbr (Q : Set (Sym2 V)) T' v) +
        #((Q ∩ inn T'ᶜ).filter fun e => v ∈ e) :=
      (card_le_card h3).trans ((card_union_le _ _).trans (Nat.add_le_add_right card_image_le _))
    have h5 : (#(Q ∩ inc v) : ℝ) ≤ #(nbr (Q : Set (Sym2 V)) T' v) +
        #((Q ∩ inn T'ᶜ).filter fun e => v ∈ e) := by exact_mod_cast h4
    have h6 : (#(nbr (Q : Set (Sym2 V)) T' v) : ℝ) ≤ d := by
      exact_mod_cast (hlow v (mem_compl.1 hv)).le
    have h7 := hdeg v
    linarith
  have h3 : ∑ v ∈ T'ᶜ, (#((Q ∩ inn T'ᶜ).filter fun e => v ∈ e) : ℝ) ≤ 2 * #(Q ∩ inn T'ᶜ) := by
    refine (Finset.sum_le_univ_sum_of_nonneg fun v => Nat.cast_nonneg _).trans ?_
    rw [← Nat.cast_sum, sum_incident]
    have : ∑ e ∈ Q ∩ inn T'ᶜ, #e.toFinset ≤ 2 * #(Q ∩ inn T'ᶜ) := by
      refine (Finset.sum_le_sum fun e _ => card_toFinset_le e).trans_eq ?_
      rw [sum_const, smul_eq_mul, mul_comm]
    exact_mod_cast this
  have h4 := (Finset.sum_le_sum h2).trans h3
  rw [sum_const, nsmul_eq_mul] at h4
  linarith

end RandomGraphRigidity
