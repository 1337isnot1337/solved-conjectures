import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Log

/-!
# Local witnesses force large global homogeneous sets

If every `m` vertices contain an independent set of order `r+k`, then a large
set contains an independent set of order `r` with many common non-neighbours.
Repeating this gives the Alon–Sudakov lower bound for the independence number.
-/

namespace LocRam

open Finset

/-- Every `m` vertices contain a clique and an independent set of order `r`. -/
def LocallyRamsey {V : Type*} (G : SimpleGraph V) (m r : ℕ) : Prop :=
  ∀ S : Finset V, m ≤ #S → (∃ K ⊆ S, G.IsNClique r K) ∧ ∃ I ⊆ S, G.IsNIndepSet r I

theorem LocallyRamsey.compl {V : Type*} {G : SimpleGraph V} {m r : ℕ} (h : LocallyRamsey G m r) :
    LocallyRamsey Gᶜ m r := fun S hS => by
  obtain ⟨⟨K, hK, h1⟩, I, hI, h2⟩ := h S hS
  exact ⟨⟨I, hI, (SimpleGraph.isNClique_compl ..).mpr h2⟩, K, hK,
    (SimpleGraph.isNIndepSet_compl ..).mpr h1⟩

variable {V : Type*} [DecidableEq V]

/-- One step: `r` independent vertices with many common non-neighbours. -/
theorem greedy_step (G : SimpleGraph V) {m r k M b : ℕ} (M0 : 0 < M)
    (hG : ∀ S : Finset V, m ≤ #S → ∃ I ⊆ S, G.IsNIndepSet (r+k) I)
    (U : Finset V) (hU : m*M ≤ #U) (hb : m^(r+k)*b^k < M^k) :
    ∃ R ⊆ U, ∃ B ⊆ U, G.IsNIndepSet r R ∧ b < #B ∧ Disjoint R B ∧
      ∀ u ∈ R, ∀ v ∈ B, ¬G.Adj u v := by
  classical
  by_contra! hc
  -- place `m` disjoint blocks of `M` vertices in `U`
  obtain ⟨e, hei, heU⟩ : ∃ e : Fin m × Fin M → V, Function.Injective e ∧ ∀ i, e i ∈ U := by
    have h1 : Fintype.card (Fin m × Fin M) ≤ Fintype.card U := by simpa using hU
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le h1
    exact ⟨fun i => (f i).1, Subtype.val_injective.comp f.injective, fun i => (f i).2⟩
  let good (σ : Fin (r+k) ↪ Fin m) (φ : Fin m → Fin M) : Prop :=
    ∀ s t, s ≠ t → ¬G.Adj (e (σ s, φ (σ s))) (e (σ t, φ (σ t)))
  -- each choice of one vertex per block has a good set of blocks
  have h1 (φ : Fin m → Fin M) : ∃ σ, good σ φ := by
    let g (i : Fin m) := e (i, φ i)
    have gi : Function.Injective g := fun i j h => (Prod.mk.inj (hei h)).1
    obtain ⟨I, hI, hi⟩ := hG (univ.image g) (by rw [card_image_of_injective _ gi, card_univ,
      Fintype.card_fin])
    let f := (I.equivFinOfCardEq hi.card_eq).symm
    choose σ hσ using fun t => mem_image.mp (hI (f t).2)
    refine ⟨⟨σ, fun s t h => f.injective (Subtype.ext ?_)⟩, fun s t hst => ?_⟩
    · rw [← (hσ s).2, ← (hσ t).2, h]
    · have h2 : (f s).1 ≠ (f t).1 := fun h => hst (f.injective (Subtype.ext h))
      have h3 := hi.isIndepSet (f s).2 (f t).2 h2
      rwa [← (hσ s).2, ← (hσ t).2] at h3
  -- one set of blocks is good for many choices
  obtain ⟨σ, hσ⟩ : ∃ σ, M^m ≤ m^(r+k)*#{φ | good σ φ} := by
    by_contra! h
    have h2 : (univ : Finset (Fin m → Fin M)) ⊆ univ.biUnion fun σ => {φ | good σ φ} :=
      fun φ _ => by
        obtain ⟨σ, hσ⟩ := h1 φ
        exact mem_biUnion.mpr ⟨σ, mem_univ _, mem_filter.mpr ⟨mem_univ _, hσ⟩⟩
    have h3 := (card_le_card h2).trans card_biUnion_le
    rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h3
    obtain ⟨σ₀, -⟩ := h1 fun _ => ⟨0, M0⟩
    have h4 := sum_lt_sum_of_nonempty ⟨σ₀, mem_univ _⟩ fun σ _ => h σ
    have h5 : Fintype.card (Fin (r+k) ↪ Fin m) ≤ m^(r+k) := by
      rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
      exact Nat.descFactorial_le_pow _ _
    rw [← mul_sum, sum_const, smul_eq_mul, card_univ] at h4
    exact absurd (Nat.lt_of_mul_lt_mul_left (h4.trans_le (Nat.mul_le_mul_right _ h5)))
      (not_lt.mpr h3)
  -- fix the choices outside the last `k` of these blocks
  let Q : Finset (Fin m) := univ.image fun t : Fin k => σ (Fin.natAdd r t)
  have hQ : #Q = k := by
    rw [card_image_of_injective _ fun s t h => Fin.natAdd_injective _ _ (σ.injective h), card_univ,
      Fintype.card_fin]
  let π (φ : Fin m → Fin M) (i : {i // i ∉ Q}) : Fin M := φ i
  have fib : ∀ ψ ∈ ({φ | good σ φ} : Finset _).image π,
      #{φ ∈ ({φ | good σ φ} : Finset (Fin m → Fin M)) | π φ = ψ} ≤ b^k := by
    intro ψ hψ
    obtain ⟨φ₀, h0, rfl⟩ := mem_image.mp hψ
    have h0 := (mem_filter.mp h0).2
    have off (s : Fin r) : σ (Fin.castAdd k s) ∉ Q := fun h => by
      obtain ⟨t, -, ht⟩ := mem_image.mp h
      have := congrArg Fin.val (σ.injective ht)
      simp only [Fin.val_natAdd, Fin.val_castAdd] at this
      omega
    let g (s : Fin r) : V := e (σ (Fin.castAdd k s), φ₀ (σ (Fin.castAdd k s)))
    have gi : Function.Injective g := fun s t h =>
      Fin.castAdd_injective _ _ (σ.injective (Prod.mk.inj (hei h)).1)
    let R := univ.image g
    let B := {v ∈ U | v ∉ R ∧ ∀ u ∈ R, ¬G.Adj u v}
    have hB : #B ≤ b := by
      by_contra! hl
      obtain ⟨u, hu, v, hv, h⟩ := hc R (fun v hv => by
          obtain ⟨s, -, rfl⟩ := mem_image.mp hv; exact heU _) B (filter_subset _ _)
        ⟨fun u hu v hv huv => by
          obtain ⟨s, -, rfl⟩ := mem_image.mp hu
          obtain ⟨t, -, rfl⟩ := mem_image.mp hv
          exact h0 _ _ fun h => huv (by rw [show s = t from Fin.castAdd_injective _ _ h]),
          by rw [card_image_of_injective _ gi, card_univ, Fintype.card_fin]⟩ hl
        (disjoint_left.mpr fun v hv hv' => (mem_filter.mp hv').2.1 hv)
      exact (mem_filter.mp hv).2.2 u hu h
    refine le_trans ?_ (Nat.pow_le_pow_left hB k)
    rw [show #B^k = #(Fintype.piFinset fun _ : Fin k => B) by simp]
    refine card_le_card_of_injOn
      (fun φ t => e (σ (Fin.natAdd r t), φ (σ (Fin.natAdd r t)))) (fun φ hφ => ?_) ?_
    · obtain ⟨h2, h3⟩ := mem_filter.mp hφ
      have h2 := (mem_filter.mp h2).2
      refine Fintype.mem_piFinset.mpr fun t => mem_filter.mpr ⟨heU _, fun h => ?_, fun u hu => ?_⟩
      · obtain ⟨s, -, hs⟩ := mem_image.mp h
        have := congrArg Fin.val (σ.injective (Prod.mk.inj (hei hs)).1)
        simp only [Fin.val_natAdd, Fin.val_castAdd] at this
        omega
      · obtain ⟨s, -, rfl⟩ := mem_image.mp hu
        have h4 := congrFun h3 ⟨_, off s⟩
        change φ _ = φ₀ _ at h4
        have h5 := h2 (Fin.castAdd k s) (Fin.natAdd r t) fun h => by
          have := congrArg Fin.val h
          simp only [Fin.val_natAdd, Fin.val_castAdd] at this
          omega
        rwa [h4] at h5
    · intro φ hφ φ' hφ' h
      have h3 := (mem_filter.mp hφ).2.trans (mem_filter.mp hφ').2.symm
      funext i
      by_cases hi : i ∈ Q
      · obtain ⟨t, -, rfl⟩ := mem_image.mp hi
        exact (Prod.mk.inj (hei (congrFun h t))).2
      · exact congrFun h3 ⟨i, hi⟩
  have h2 := card_le_mul_card_image _ _ fib
  have hkm : k ≤ m := by rw [← hQ]; simpa using card_le_univ Q
  have h3 : #(({φ | good σ φ} : Finset (Fin m → Fin M)).image π) ≤ M^(m-k) := by
    refine (card_le_univ _).trans ?_
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin,
      Fintype.card_coe, hQ]
  have h4 : M^k*M^(m-k) ≤ m^(r+k)*b^k*M^(m-k) := by
    rw [← pow_add, Nat.add_sub_cancel' hkm, mul_assoc]
    exact hσ.trans (Nat.mul_le_mul_left _ (h2.trans (Nat.mul_le_mul_left _ h3)))
  exact absurd (Nat.le_of_mul_le_mul_right h4 (pow_pos M0 _)) (not_le.mpr hb)

/-- Repeating the step gives `j` blocks of `r` independent vertices. -/
theorem greedy (G : SimpleGraph V) {m r k : ℕ} (hm : 2 ≤ m) (hrk : r ≤ k) (k0 : 0 < k)
    (hG : ∀ S : Finset V, m ≤ #S → ∃ I ⊆ S, G.IsNIndepSet (r+k) I) (j : ℕ) (U : Finset V)
    (hU : m^(4*j) ≤ #U) : ∃ I ⊆ U, G.IsNIndepSet (j*r) I := by
  induction j generalizing U with
  | zero => exact ⟨∅, empty_subset _, by simp [SimpleGraph.isNIndepSet_iff]⟩
  | succ j ih =>
    let M := #U/m
    have m0 : 0 < m := by omega
    have hU' : m^(4*j)*m^4 ≤ #U := by rw [← pow_add]; exact hU
    have p1 : 1 ≤ m^(4*j) := Nat.one_le_pow _ _ m0
    have hM : m^(4*j)*m^3 ≤ M := by
      rw [Nat.le_div_iff_mul_le m0]; calc _ = m^(4*j)*m^4 := by ring
        _ ≤ _ := hU'
    have M0 : 0 < M := lt_of_lt_of_le (by positivity) hM
    have hb : m^(r+k)*((M-1)/m^2)^k < M^k := by
      calc m^(r+k)*((M-1)/m^2)^k ≤ m^(k+k)*((M-1)/m^2)^k :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right m0 (by omega))
        _ = ((M-1)/m^2*m^2)^k := by rw [mul_pow, ← pow_mul]; ring
        _ ≤ (M-1)^k := Nat.pow_le_pow_left (Nat.div_mul_le_self _ _) k
        _ < M^k := Nat.pow_lt_pow_left (by omega) k0.ne'
    obtain ⟨R, hR, B, hBU, hRi, hB, hd, hRB⟩ := greedy_step G M0 hG U (Nat.mul_div_le _ _) hb
    have hB' : m^(4*j) ≤ #B := by
      have h1 := (Nat.div_lt_iff_lt_mul (show 0 < m^2 by positivity)).mp hB
      have h2 : m^(4*j)*m*m^2 ≤ #B*m^2 := by
        calc _ = m^(4*j)*m^3 := by ring
          _ ≤ M := hM
          _ ≤ _ := by omega
      exact (Nat.le_mul_of_pos_right _ m0).trans (Nat.le_of_mul_le_mul_right h2 (by positivity))
    obtain ⟨I, hI, hIi⟩ := ih B hB'
    have hd' : Disjoint R I := hd.mono_right hI
    refine ⟨R ∪ I, union_subset hR (hI.trans hBU), ⟨fun u hu v hv huv => ?_, ?_⟩⟩
    · rcases mem_union.mp hu with hu | hu <;> rcases mem_union.mp hv with hv | hv
      · exact hRi.isIndepSet hu hv huv
      · exact hRB u hu v (hI hv)
      · exact fun h => hRB v hv u (hI hu) h.symm
      · exact hIi.isIndepSet hu hv huv
    · rw [card_union_of_disjoint hd', hRi.card_eq, hIi.card_eq]; ring

/-- The lower bound for the independence number. -/
theorem indep_lower {n : ℕ} (G : SimpleGraph (Fin n)) {m T : ℕ} (hG : LocallyRamsey G m T)
    (hT : 2 ≤ T) (hn : 2^(T-1) ≤ n) (hm : 2 ≤ m) (hmn : m ≤ n) :
    (T:ℝ)^2/(64*Real.logb 2 m) ≤ G.indepNum := by
  have hm' : (1:ℝ) < m := by exact_mod_cast hm
  have x0 : 0 < Real.logb 2 m := Real.logb_pos one_lt_two hm'
  have hT' : (2:ℝ) ≤ T := by exact_mod_cast hT
  let J := Nat.log m n
  have h1 : n < m^(J+1) := Nat.lt_pow_succ_log_self (by omega) n
  have h2 : (T:ℝ)-1 ≤ (J+1)*Real.logb 2 m := by
    have h3 : (2:ℝ)^(T-1) ≤ (m:ℝ)^(J+1) := by exact_mod_cast hn.trans h1.le
    have h4 := Real.logb_le_logb_of_le one_lt_two (by positivity) h3
    rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one one_lt_two] at h4
    push_cast [Nat.cast_sub (show 1 ≤ T by omega)] at h4
    linarith
  rw [div_le_iff₀ (by positivity)]
  by_cases hJ : J < 4
  · obtain ⟨-, I, -, hI⟩ := hG univ (by simpa using hmn)
    have h3 : (T:ℝ) ≤ G.indepNum := by
      have := hI.isIndepSet.card_le_indepNum
      rw [hI.card_eq] at this; exact_mod_cast this
    have h4 : (J:ℝ)+1 ≤ 4 := by exact_mod_cast hJ
    have h5 : (T:ℝ) ≤ 64*Real.logb 2 m := by nlinarith
    calc (T:ℝ)^2 = T*T := sq _
      _ ≤ _ := mul_le_mul h3 h5 (by linarith) (by linarith)
  · rw [not_lt] at hJ
    let j := J/4
    have hj : J < 4*j+4 := by omega
    have j1 : 1 ≤ j := by omega
    obtain ⟨I, -, hI⟩ := greedy G (r := T/2) (k := T-T/2) hm (by omega) (by omega)
      (fun S hS => by
        rw [Nat.add_sub_cancel' (Nat.div_le_self T 2)]; exact (hG S hS).2) j univ (by
        rw [card_univ, Fintype.card_fin]
        exact (Nat.pow_le_pow_right (by omega) (by omega)).trans (Nat.pow_log_le_self m (by omega)))
    have h3 : (j:ℝ)*(T/2 : ℕ) ≤ G.indepNum := by
      have := hI.isIndepSet.card_le_indepNum
      rw [hI.card_eq] at this; exact_mod_cast this
    have h4 : (T:ℝ)/4 ≤ (T/2 : ℕ) := by
      have : T ≤ 4*(T/2) := by omega
      have : (T:ℝ) ≤ 4*(T/2 : ℕ) := by exact_mod_cast this
      linarith
    have h5 : (J:ℝ)+1 ≤ 8*j := by
      have : J+1 ≤ 8*j := by omega
      exact_mod_cast this
    have h6 : (T:ℝ)/2 ≤ 8*j*Real.logb 2 m := by nlinarith
    have j0 : (0:ℝ) < j := by exact_mod_cast j1
    calc (T:ℝ)^2 = 4*(T/2)*(T/2) := by ring
      _ ≤ 4*(T/2)*(8*j*Real.logb 2 m) := mul_le_mul_of_nonneg_left h6 (by positivity)
      _ = j*(T/4)*(64*Real.logb 2 m) := by ring
      _ ≤ j*(T/2 : ℕ)*(64*Real.logb 2 m) := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right h3 (by positivity)

end LocRam
