import Conjectures.SudakovDegenerateRamsey.Cliques
import Conjectures.SudakovDegenerateRamsey.Avg
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Host sets from a random clique

The lemma of Chen and Lin: one of the colours has large sets `A 1, …, A q` such that most tuples from
the other sets have many common neighbours in each `A i`. We take a random ordered clique made of
blocks and let `A i` be the common neighbourhood of all blocks but the `i`-th.
-/

namespace SudakovDegenerateRamsey

open Finset SimpleGraph

open scoped Classical

noncomputable section

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V]

/-- The defect of a count `n` below the threshold `θ`. It is zero when `n ≥ θ`, and `θ / n`
otherwise. -/
def defect (θ : ℝ) (n : ℕ) : ℝ := if θ ≤ n then 0 else θ / n

lemma defect_nonneg {θ : ℝ} (hθ : 0 ≤ θ) (n : ℕ) : 0 ≤ defect θ n := by
  unfold defect; split_ifs <;> positivity

lemma defect_pow_mul_le {θ : ℝ} (hθ : 0 < θ) {s b : ℕ} (hs : 1 ≤ s) (hsb : s ≤ b) (n : ℕ) :
    defect θ n ^ s * (n : ℝ) ^ b ≤ θ ^ b := by
  unfold defect
  split_ifs with h
  · rw [zero_pow (by omega), zero_mul]; positivity
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [Nat.cast_zero, div_zero, zero_pow (by omega), zero_mul]; positivity
    · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hsb
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      calc (θ / n) ^ s * (n : ℝ) ^ (s + c) = θ ^ s * (n : ℝ) ^ c := by
            rw [div_pow, pow_add]; field_simp
        _ ≤ θ ^ s * θ ^ c := by gcongr; exact (not_le.mp h).le
        _ = _ := by rw [pow_add]

/-- The union of the sets `A j`, `j ≠ i`. -/
def others {q : ℕ} (A : Fin q → Finset V) (i : Fin q) : Finset V := (univ.erase i).biUnion A

lemma mem_others {q : ℕ} {A : Fin q → Finset V} {i : Fin q} {x : V} :
    x ∈ others A i ↔ ∃ j, j ≠ i ∧ x ∈ A j := by simp [others]

section Blocks

variable {h b : ℕ}

/-- The positions outside block `i`. -/
abbrev Rest (h b : ℕ) (i : Fin h) : Type := {p : Fin h × Fin b // p.1 ≠ i}

lemma card_rest (i : Fin h) : Fintype.card (Rest h b i) = (h - 1) * b := by
  have h1 : Fintype.card (Rest h b i) = #((univ.erase i) ×ˢ (univ : Finset (Fin b))) := by
    rw [Fintype.card_subtype]; congr 1; ext ⟨x, y⟩; simp
  rw [h1, card_product, card_erase_of_mem (mem_univ _)]; simp

/-- The common neighbourhood of a family of vertices. -/
def host {κ : Type*} [Fintype κ] (K : SimpleGraph V) (U : Finset V) (y : κ → V) : Finset V :=
  com K (univ.image y) U

lemma mem_host {κ : Type*} [Fintype κ] {K : SimpleGraph V} {U : Finset V} {y : κ → V} {x : V} :
    x ∈ host K U y ↔ x ∈ U ∧ ∀ i, K.Adj (y i) x := by simp [host]

/-- The vertices of a clique outside block `i`. -/
def rest (i : Fin h) (S : Fin h × Fin b → V) : Rest h b i → V := fun p => S p.1

lemma block_mem_host {K : SimpleGraph V} {U : Finset V} {S : Fin h × Fin b → V}
    (hS : S ∈ clq K U (Fin h × Fin b)) (i : Fin h) (j : Fin b) :
    S (i, j) ∈ host K U (rest i S) := by
  rw [mem_clq] at hS
  exact mem_host.mpr ⟨hS.1 _, fun p => hS.2 _ _ fun h => p.2 (by rw [h])⟩

/-- Summation over cliques by first choosing the vertices outside block `i`. -/
lemma sum_clq_block_le (K : SimpleGraph V) (U : Finset V) (i : Fin h)
    (g : (Rest h b i → V) → (Fin b → V) → ℝ) (hg : ∀ x y, 0 ≤ g x y) :
    ∑ S ∈ clq K U (Fin h × Fin b), g (rest i S) (fun j => S (i, j)) ≤
      ∑ S' ∈ clq K U (Rest h b i), ∑ X ∈ Fintype.piFinset fun _ : Fin b => host K U S', g S' X := by
  rw [← sum_sigma (clq K U (Rest h b i)) (fun S' => Fintype.piFinset fun _ : Fin b => host K U S')
    (fun p => g p.1 p.2)]
  let e : (Fin h × Fin b → V) → (Σ _ : Rest h b i → V, Fin b → V) :=
    fun S => ⟨rest i S, fun j => S (i, j)⟩
  have he : Function.Injective e := by
    intro S S' hSS
    simp only [e, Sigma.mk.injEq, heq_eq_eq] at hSS
    funext ⟨x, j⟩
    by_cases hx : x = i
    · subst hx; exact congrFun hSS.2 j
    · exact congrFun hSS.1 ⟨(x, j), hx⟩
  rw [← sum_image (s := clq K U (Fin h × Fin b)) (g := e) (f := fun p => g p.1 p.2)
    fun a _ b _ hab => he hab]
  refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => hg _ _
  intro p hp
  obtain ⟨S, hS, rfl⟩ := mem_image.mp hp
  rw [mem_sigma, Fintype.mem_piFinset]
  refine ⟨?_, fun j => block_mem_host hS i j⟩
  have hS' := mem_clq.mp hS
  exact mem_clq.mpr ⟨fun p => hS'.1 _, fun p p' hne => hS'.2 _ _ fun h => hne (Subtype.ext h)⟩

/-- Few cliques have a small host for block `i`. -/
lemma sum_small_host (K : SimpleGraph V) (U : Finset V) (i : Fin h) {x : ℝ} (hx : 0 ≤ x) :
    ∑ S ∈ clq K U (Fin h × Fin b), (if (#(host K U (rest i S)) : ℝ) < x then (1 : ℝ) else 0) ≤
      #(clq K U (Rest h b i)) * x ^ b := by
  refine (sum_clq_block_le K U i (fun S' _ => if (#(host K U S') : ℝ) < x then 1 else 0)
    fun _ _ => by split_ifs <;> norm_num).trans ?_
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun S' _ => ?_
  rw [sum_const, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  split_ifs with h1
  · rw [mul_one]; push_cast; gcongr
  · rw [mul_zero]; positivity

/-- The mean defect of a tuple `y` for which block `i` lies in the common neighbourhood. -/
lemma sum_defect_host (K : SimpleGraph V) (U : Finset V) (i : Fin h) {θ : ℝ} (hθ : 0 < θ)
    {s : ℕ} (hs : 1 ≤ s) (hsb : s ≤ b) (T : Finset V) :
    ∑ S ∈ clq K U (Fin h × Fin b), (if ∀ j, S (i, j) ∈ com K T (host K U (rest i S)) then
      defect θ #(com K T (host K U (rest i S))) ^ s else 0) ≤ #(clq K U (Rest h b i)) * θ ^ b := by
  refine (sum_clq_block_le K U i (fun S' X => if ∀ j, X j ∈ com K T (host K U S') then
    defect θ #(com K T (host K U S')) ^ s else 0) fun _ _ => by
      split_ifs
      · exact pow_nonneg (defect_nonneg hθ.le _) _
      · exact le_rfl).trans ?_
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun S' _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  refine le_trans ?_ (defect_pow_mul_le hθ hs hsb #(com K T (host K U S')))
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (defect_nonneg hθ.le _) _)
  have h1 : (Fintype.piFinset fun _ : Fin b => host K U S').filter
      (fun X => ∀ j, X j ∈ com K T (host K U S')) ⊆
      Fintype.piFinset fun _ : Fin b => com K T (host K U S') := fun X hX => by
    rw [Fintype.mem_piFinset]; exact (mem_filter.mp hX).2
  have h2 := card_le_card h1
  rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin] at h2
  exact_mod_cast h2

end Blocks

/-- **Host sets from a random clique** (Chen and Lin, Lemma 2.1). Let `q ≥ 2` and
`1 ≤ s, k ≤ b`. In every two-colouring of a set `U` with at least `4^(2qb)` vertices, and for
`0 < ξ ≤ 2^(-20qb)`, some colour has sets `A i ⊆ U`, `i < q`, with at least `ξ #U` vertices, such
that for all `r ≤ k` every `r`-tuple from the sets `A j`, `j ≠ i`, has a common neighbour in `A i`,
and the sum of the `s`-th powers of the defects of these tuples for the threshold `ξ² #U` is at most
`ξ^b #U^r`. -/
theorem exists_clique_hosts (G : SimpleGraph V) {q b s k : ℕ} (hq : 2 ≤ q) (hs : 1 ≤ s)
    (hsb : s ≤ b) (hkb : k ≤ b) {U : Finset V} (hU : 2 ^ (4 * q * b) ≤ #U) {ξ : ℝ} (hξ : 0 < ξ)
    (hξ' : ξ ≤ (1 / 2) ^ (20 * q * b)) :
    ∃ c, ∃ A : Fin q → Finset V, ∀ i, A i ⊆ U ∧ ξ * #U ≤ #(A i) ∧ ∀ r ≤ k,
      (∀ y : Fin r → V, (∀ l, y l ∈ others A i) →
        (com (hue G c) (univ.image y) (A i)).Nonempty) ∧
      ∑ y ∈ Fintype.piFinset fun _ : Fin r => others A i,
        defect (ξ ^ 2 * #U) #(com (hue G c) (univ.image y) (A i)) ^ s ≤ ξ ^ b * (#U : ℝ) ^ r := by
  have hb : 1 ≤ b := hs.trans hsb
  obtain ⟨c, h, hqh, hpos, hdens⟩ := exists_block G (by omega : 1 ≤ q) hU
  have hN : (0 : ℝ) < #U := by exact_mod_cast lt_of_lt_of_le (by positivity) hU
  set K := hue G c
  set N : ℝ := ((#U : ℕ) : ℝ)
  set Ω := clq K U (Fin h × Fin b)
  let e : Fin q → Fin h := Fin.castLE hqh.le
  have he : Function.Injective e := Fin.castLE_injective _
  set θ := ξ ^ 2 * N
  have hθ : 0 < θ := by positivity
  let A : (Fin h × Fin b → V) → Fin q → Finset V := fun S i => host K U (rest (e i) S)
  have hΩe : #Ω = #(clq K U (Fin (h * b))) := card_clq_equiv K U finProdFinEquiv
  have hrest : ∀ i : Fin h, (#(clq K U (Rest h b i)) : ℝ) * N ^ b ≤
      2 ^ (16 * q * b ^ 2) * #Ω := by
    intro i
    have h1 : #(clq K U (Rest h b i)) = #(clq K U (Fin ((h - 1) * b))) :=
      card_clq_equiv K U (Fintype.equivFinOfCardEq (card_rest i))
    rw [h1, hΩe]; exact hdens
  have hΩ : 0 < (#Ω : ℝ) := by rw [hΩe]; exact_mod_cast hpos
  -- the edges between a tuple and block `i`
  have hadj : ∀ S ∈ Ω, ∀ i, ∀ T : Finset V, (∀ x ∈ T, x ∈ others (A S) i) →
      ∀ j, S (e i, j) ∈ com K T (A S i) := by
    intro S hS i T hT j
    refine mem_com.mpr ⟨block_mem_host hS (e i) j, fun x hx => ?_⟩
    obtain ⟨i', hne, hx'⟩ := mem_others.mp (hT x hx)
    have h1 := (mem_host.mp hx').2 ⟨(e i, j), fun h => hne (he h).symm⟩
    exact h1.symm
  let Z : (Fin h × Fin b → V) → Fin q → ℕ → ℝ := fun S i r =>
    ∑ y ∈ Fintype.piFinset fun _ : Fin r => others (A S) i,
      defect θ #(com K (univ.image y) (A S i)) ^ s
  have hZ0 : ∀ S i r, 0 ≤ Z S i r := fun S i r =>
    sum_nonneg fun _ _ => pow_nonneg (defect_nonneg hθ.le _) _
  have hZ : ∀ i r, ∑ S ∈ Ω, Z S i r ≤ N ^ r * (#(clq K U (Rest h b (e i))) * θ ^ b) := by
    intro i r
    calc ∑ S ∈ Ω, Z S i r ≤ ∑ S ∈ Ω, ∑ y ∈ Fintype.piFinset fun _ : Fin r => U,
          (if ∀ j, S (e i, j) ∈ com K (univ.image y) (A S i) then
            defect θ #(com K (univ.image y) (A S i)) ^ s else 0) := by
          refine sum_le_sum fun S hS => ?_
          have hsub : Fintype.piFinset (fun _ : Fin r => others (A S) i) ⊆
              Fintype.piFinset fun _ : Fin r => U :=
            Fintype.piFinset_subset _ _ fun _ x hx => by
              obtain ⟨j, _, hx'⟩ := mem_others.mp hx
              exact (mem_host.mp hx').1
          refine le_trans (sum_le_sum fun y hy => ?_) (sum_le_sum_of_subset_of_nonneg hsub
            fun y _ _ => by
              split_ifs
              · exact pow_nonneg (defect_nonneg hθ.le _) _
              · exact le_rfl)
          rw [ite_eq_left (hadj S hS i _ fun x hx => by
            obtain ⟨l, _, rfl⟩ := mem_image.mp hx
            exact Fintype.mem_piFinset.mp hy l)]
      _ = ∑ y ∈ Fintype.piFinset fun _ : Fin r => U, ∑ S ∈ Ω,
          (if ∀ j, S (e i, j) ∈ com K (univ.image y) (A S i) then
            defect θ #(com K (univ.image y) (A S i)) ^ s else 0) := sum_comm
      _ ≤ ∑ y ∈ Fintype.piFinset fun _ : Fin r => U, (#(clq K U (Rest h b (e i))) * θ ^ b) :=
          sum_le_sum fun y _ => sum_defect_host K U (e i) hθ hs hsb _
      _ = _ := by rw [sum_const, Fintype.card_piFinset, nsmul_eq_mul]; simp [N]
  -- the total badness
  let bad : (Fin h × Fin b → V) → ℝ := fun S => ∑ i : Fin q,
    ((if (#(A S i) : ℝ) < ξ * N then (1 : ℝ) else 0) +
      ∑ r ∈ range (k + 1), Z S i r / (ξ ^ b * N ^ r))
  have hbad : ∑ S ∈ Ω, bad S < ∑ _S ∈ Ω, (1 : ℝ) := by
    have h1 : ∑ S ∈ Ω, bad S ≤ ∑ i : Fin q, ∑ _r ∈ range (k + 2),
        (2 ^ (16 * q * b ^ 2) * ξ ^ b * #Ω : ℝ) := by
      simp only [bad]
      rw [sum_comm]
      refine sum_le_sum fun i _ => ?_
      rw [sum_add_distrib, sum_comm (s := Ω) (t := range (k + 1)), add_comm, sum_range_succ _ (k + 1)]
      have e1 : ∀ r ∈ range (k + 1), ∑ S ∈ Ω, Z S i r / (ξ ^ b * N ^ r) ≤
          2 ^ (16 * q * b ^ 2) * ξ ^ b * #Ω := by
        intro r _
        rw [← sum_div, div_le_iff₀ (by positivity)]
        calc _ ≤ N ^ r * (#(clq K U (Rest h b (e i))) * θ ^ b) := hZ i r
          _ = ξ ^ (2 * b) * N ^ r * (#(clq K U (Rest h b (e i))) * N ^ b) := by
            simp only [θ]; rw [mul_pow, ← pow_mul]; ring
          _ ≤ ξ ^ (2 * b) * N ^ r * (2 ^ (16 * q * b ^ 2) * #Ω) :=
            mul_le_mul_of_nonneg_left (hrest _) (by positivity)
          _ = _ := by rw [two_mul, pow_add]; ring
      have e2 : ∑ S ∈ Ω, (if (#(A S i) : ℝ) < ξ * N then (1 : ℝ) else 0) ≤
          2 ^ (16 * q * b ^ 2) * ξ ^ b * #Ω := by
        calc _ ≤ (#(clq K U (Rest h b (e i))) : ℝ) * (ξ * N) ^ b :=
              sum_small_host K U (e i) (by positivity)
          _ = ξ ^ b * (#(clq K U (Rest h b (e i))) * N ^ b) := by rw [mul_pow]; ring
          _ ≤ ξ ^ b * (2 ^ (16 * q * b ^ 2) * #Ω) :=
            mul_le_mul_of_nonneg_left (hrest _) (by positivity)
          _ = _ := by ring
      exact add_le_add (sum_le_sum e1) e2
    refine h1.trans_lt ?_
    rw [sum_const, sum_const, sum_const, card_univ, Fintype.card_fin, card_range, nsmul_eq_mul,
      nsmul_eq_mul, nsmul_eq_mul, mul_one]
    have h2 : (q : ℝ) * ((k + 2 : ℕ) : ℝ) * (2 ^ (16 * q * b ^ 2) * ξ ^ b) < 1 := by
      have h3 : ξ ^ b ≤ (1 / 2) ^ (20 * q * b ^ 2) := by
        calc ξ ^ b ≤ ((1 / 2) ^ (20 * q * b)) ^ b := by gcongr
          _ = _ := by rw [← pow_mul]; congr 1; ring
      have h4 : q * (k + 2) < 2 ^ (4 * q * b ^ 2) := by
        have a1 : q < 2 ^ q := Nat.lt_two_pow_self
        have a2 : k + 2 ≤ 2 ^ (k + 1) := Nat.lt_two_pow_self
        have a3 : q + (k + 1) ≤ 4 * q * b ^ 2 := by nlinarith [Nat.mul_le_mul hq hb]
        calc q * (k + 2) < 2 ^ q * 2 ^ (k + 1) := Nat.mul_lt_mul_of_lt_of_le a1 a2 (by positivity)
          _ = 2 ^ (q + (k + 1)) := (pow_add 2 q (k + 1)).symm
          _ ≤ _ := Nat.pow_le_pow_right (by norm_num) a3
      have h5 : (q : ℝ) * ((k + 2 : ℕ) : ℝ) < 2 ^ (4 * q * b ^ 2) := by exact_mod_cast h4
      calc _ ≤ (q : ℝ) * ((k + 2 : ℕ) : ℝ) * (2 ^ (16 * q * b ^ 2) * (1 / 2) ^ (20 * q * b ^ 2)) := by
            gcongr
        _ < 2 ^ (4 * q * b ^ 2) * (2 ^ (16 * q * b ^ 2) * (1 / 2) ^ (20 * q * b ^ 2)) := by gcongr
        _ = (1 / 2) ^ (20 * q * b ^ 2) * 2 ^ (20 * q * b ^ 2) := by
            rw [← mul_assoc, ← pow_add, mul_comm]; congr 2; ring_nf
        _ = 1 := half_mul_two _
    calc _ = (q : ℝ) * ((k + 2 : ℕ) : ℝ) * (2 ^ (16 * q * b ^ 2) * ξ ^ b) * #Ω := by ring
      _ < 1 * #Ω := by gcongr
      _ = _ := one_mul _
  obtain ⟨S, hS, hlt⟩ := exists_lt_of_sum_lt hbad
  have hterm : ∀ i r, 0 ≤ Z S i r / (ξ ^ b * N ^ r) := fun i r => div_nonneg (hZ0 _ _ _) (by positivity)
  have hnn : ∀ i : Fin q, 0 ≤ (if (#(A S i) : ℝ) < ξ * N then (1 : ℝ) else 0) +
      ∑ r ∈ range (k + 1), Z S i r / (ξ ^ b * N ^ r) := fun i =>
    add_nonneg (by split_ifs <;> norm_num) (sum_nonneg fun r _ => hterm i r)
  refine ⟨c, A S, fun i => ?_⟩
  have hi := (single_le_sum (fun i _ => hnn i) (mem_univ i)).trans_lt hlt
  have hsum0 : 0 ≤ ∑ r ∈ range (k + 1), Z S i r / (ξ ^ b * N ^ r) :=
    sum_nonneg fun r _ => hterm i r
  refine ⟨com_subset _ _ _, ?_, fun r hr => ⟨fun y hy => ?_, ?_⟩⟩
  · by_contra hcon
    rw [ite_eq_left (not_le.mp hcon)] at hi; linarith
  · exact ⟨_, hadj S hS i _ (fun x hx => by
      obtain ⟨l, _, rfl⟩ := mem_image.mp hx; exact hy l) ⟨0, hb⟩⟩
  · have h1 := (single_le_sum (fun r _ => hterm i r) (mem_range.mpr (by omega : r < k + 1)))
    have h2 : Z S i r / (ξ ^ b * N ^ r) < 1 := by
      have : (0 : ℝ) ≤ if (#(A S i) : ℝ) < ξ * N then (1 : ℝ) else 0 := by split_ifs <;> norm_num
      linarith
    rw [div_lt_one (by positivity)] at h2
    exact h2.le

end

end SudakovDegenerateRamsey
