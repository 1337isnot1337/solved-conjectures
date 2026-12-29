import Conjectures.RandomGraphRigidity.Clique
import Conjectures.RandomGraphRigidity.Closure
import Conjectures.RandomGraphRigidity.Density

/-!
# The rank of a dense random graph (Lemma 8)

By `duality` the defect of the rank of a graph is at most `|F| - s(F)` for its complement `F`.
The rank `s(F)` of the symmetric products is at least the sum of the ranks of bipartite patterns
(`sum_block_le`), and Proposition 7 gives `lemma_eight`.
-/

open Finset Filter Topology

namespace RandomGraphRigidity

open CodegreeRigidity (Cfg IsGen row rk rs R)

set_option linter.unusedSectionVars false

/-- The expectation at the complement. -/
theorem Ex_compl {α : Type*} [Fintype α] [DecidableEq α] (q : ℝ) (f : Finset α → ℝ) :
    Ex (1 - q) (fun F => f Fᶜ) = Ex q f := by
  unfold Ex
  refine Fintype.sum_equiv (Equiv.ofBijective compl compl_bijective) _ _ fun F => ?_
  simp only [Equiv.ofBijective_apply]
  congr 1
  refine Finset.prod_congr rfl fun e _ => ?_
  by_cases h : e ∈ F <;> simp [h]

variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}

theorem vr_sy_le {b : V → Fin k → ℝ} (hb : GenVec b) (b' : V → Fin k → ℝ) (E : Finset (Sym2 V)) :
    vr (sy b') (E : Set (Sym2 V)) ≤ vr (sy b) (E : Set (Sym2 V)) := by
  have h := vr_generic (fun (e : Sym2 V) => sy (fun (v : V) (i : Fin k) =>
    (MvPolynomial.X (v, i) : MvPolynomial (V × Fin k) ℚ)) e) (fun x => b' x.1 x.2) hb E
  have key : ∀ c : V → Fin k → ℝ, (fun (e : Sym2 V) (x : Fin k × Fin k) =>
      MvPolynomial.aeval (fun x : V × Fin k => c x.1 x.2) (sy (fun (v : V) (i : Fin k) =>
        (MvPolynomial.X (v, i) : MvPolynomial (V × Fin k) ℚ)) e x)) = sy c := by
    intro c
    funext e x
    induction e using Sym2.ind with
    | _ u v => simp only [sy_mk, map_add, map_mul, MvPolynomial.aeval_X]
  rwa [key, key] at h

/-- The pattern of `E` between the blocks `x.1` and `x.2`. -/
def pat {m M : ℕ} (φ : Fin m × Fin M → V) (x : Fin m × Fin m) (E : Finset (Sym2 V)) :
    Finset (Fin M × Fin M) := univ.filter fun e => s(φ (x.1, e.1), φ (x.2, e.2)) ∈ E

/-- The rank of the symmetric products is at least the sum over the pairs of blocks. -/
theorem sum_block_le {m M k' : ℕ} (h : m * k' ≤ k) {φ : Fin m × Fin M → V}
    (hφ : Function.Injective φ) {b : V → Fin k → ℝ} (hb : GenVec b) (E : Finset (Sym2 V)) :
    ∑ x : {x : Fin m × Fin m // x.1 < x.2}, s k' (pat φ x.1 E) ≤ vr (sy b) (E : Set (Sym2 V)) := by
  obtain ⟨g, hg⟩ := exists_genVec (Fin m × Fin M) k'
  let b' : V → Fin k → ℝ := Function.extend φ (fun r => place h r.1 (g r)) 0
  have hb' : ∀ r, b' (φ r) = place h r.1 (g r) := fun r => hφ.extend_apply _ _ r
  let j : {x : Fin m × Fin m // x.1 < x.2} → Fin M × Fin M → Sym2 V :=
    fun x e => s(φ (x.1.1, e.1), φ (x.1.2, e.2))
  let L : {x : Fin m × Fin m // x.1 < x.2} → (Fin k × Fin k → ℝ) →ₗ[ℝ] (Fin k' × Fin k' → ℝ) :=
    fun x => LinearMap.funLeft ℝ ℝ fun y : Fin k' × Fin k' =>
      (Fin.castLE h (finProdFinEquiv (x.1.1, y.1)), Fin.castLE h (finProdFinEquiv (x.1.2, y.2)))
  have h1 := sum_vr_le (sy b')
    (fun x : {x : Fin m × Fin m // x.1 < x.2} =>
      ten (fun i => g (x.1.1, i)) (fun i => g (x.1.2, i))) j L (by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ e
    funext z
    simp only [L, LinearMap.funLeft_apply, sy_mk, j, hb', place_apply, Subtype.mk.injEq]
    have h3 : ¬ (x.1 = y.2 ∧ x.2 = y.1) := by
      rintro ⟨h1, h2⟩
      rw [h1, h2] at hx
      exact lt_asymm hx hy
    have h4 : (if x.1 = y.2 then g (y.2, e.2) z.1 else 0) *
        (if x.2 = y.1 then g (y.1, e.1) z.2 else 0) = 0 := by
      by_cases h1 : x.1 = y.2
      · rw [ite_eq_right fun h2 => h3 ⟨h1, h2⟩, mul_zero]
      · rw [ite_eq_right h1, zero_mul]
    rw [h4, add_zero]
    by_cases h1 : x.1 = y.1 <;> by_cases h2 : x.2 = y.2 <;> simp [h1, h2, Prod.ext_iff, ten])
    (E : Set _)
  refine le_trans (Finset.sum_le_sum fun x _ => ?_) (h1.trans (vr_sy_le hb b' E))
  have hab : GenPair (fun i => g (x.1.1, i)) (fun i => g (x.1.2, i)) := by
    have h2 := hg.comp (fun y : (Fin M ⊕ Fin M) × Fin k' =>
      ((Sum.elim (fun i => (x.1.1, i)) (fun i => (x.1.2, i)) y.1 : Fin m × Fin M), y.2)) (by
        rintro ⟨y, i⟩ ⟨z, i'⟩ hyz
        have hne := x.2.ne
        rcases y with y | y <;> rcases z with z | z <;>
          simp_all [Prod.ext_iff, eq_comm])
    unfold GenPair
    convert h2 using 2 with y
    rcases y with ⟨y | y, i⟩ <;> rfl
  rw [s_eq hab]
  refine vr_mono _ fun e he => ?_
  simpa [pat] using he

theorem card_lt_pairs (m : ℕ) : 2 * Fintype.card {x : Fin m × Fin m // x.1 < x.2} + m = m * m := by
  have h1 : #(univ.filter fun x : Fin m × Fin m => x.2 < x.1) =
      #(univ.filter fun x : Fin m × Fin m => x.1 < x.2) :=
    card_bij (fun x _ => x.swap) (fun x hx => by simpa using hx)
      (fun x _ y _ h => Prod.swap_injective h) fun x hx => ⟨x.swap, by simpa using hx, by simp⟩
  have h2 : (offDiag (univ : Finset (Fin m))) = (univ.filter fun x : Fin m × Fin m => x.1 < x.2) ∪
      (univ.filter fun x : Fin m × Fin m => x.2 < x.1) := by
    ext x; simp [lt_or_lt_iff_ne]
  have h3 := offDiag_card (univ : Finset (Fin m))
  rw [h2, card_union_of_disjoint (Finset.disjoint_left.2 fun x hx hx' =>
    lt_asymm (mem_filter.1 hx).2 (mem_filter.1 hx').2), h1, card_univ, Fintype.card_fin] at h3
  rw [Fintype.card_subtype]
  have : m ≤ m * m := Nat.le_mul_self m
  omega

/-- The defect of the rank of the random graph, with the parameters `m` and `M` of the proof. -/
theorem deficit_le {d m M k' : ℕ} (hn : Fintype.card V = d + 1 + k) (h : m * k' ≤ k)
    {φ : Fin m × Fin M → V} (hφ : Function.Injective φ) {p : Cfg d V} (hp : IsGen p) {q : ℝ}
    (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    Ex (1 - q) (fun Q : Finset (Sym2 V) => (R d (Fintype.card V) : ℝ) - rk p (Q : Set (Sym2 V))) ≤
      q * (Fintype.card V).choose 2 -
        Fintype.card {x : Fin m × Fin m // x.1 < x.2} * mean (Fin M) (Fin M) k' q := by
  classical
  obtain ⟨b, hb⟩ := exists_genVec V k
  let N : Finset (Sym2 V) := univ.filter fun e => ¬ e.IsDiag
  have hN : #N = (Fintype.card V).choose 2 := by
    rw [← Sym2.card_subtype_not_diag, Fintype.card_subtype]
  have hdet : ∀ F : Finset (Sym2 V), (R d (Fintype.card V) : ℝ) - rk p ((Fᶜ : Finset _) : Set (Sym2 V)) ≤
      #(F ∩ N) - ∑ x : {x : Fin m × Fin m // x.1 < x.2}, (s k' (pat φ x.1 F) : ℝ) := by
    intro F
    have h2 := duality hn hp hb (Fᶜ ∩ N) (F ∩ N) (fun e he => (mem_filter.1 (mem_inter.1 he).2).2)
      (fun e he => (mem_filter.1 (mem_inter.1 he).2).2)
      (disjoint_compl_left.mono inter_subset_left inter_subset_left)
    have h3 : #(Fᶜ ∩ N) + #(F ∩ N) = (Fintype.card V).choose 2 := by
      rw [← hN, ← card_union_of_disjoint
        (disjoint_compl_left.mono inter_subset_left inter_subset_left), ← union_inter_distrib_right,
        union_comm, union_compl, univ_inter]
    have h4 := sum_block_le h hφ hb (F ∩ N)
    have h5 : ∀ x : {x : Fin m × Fin m // x.1 < x.2}, pat φ x.1 (F ∩ N) = pat φ x.1 F := by
      intro x
      ext e
      simp only [pat, mem_filter, mem_univ, true_and, mem_inter, N, and_iff_left_iff_imp]
      intro _ hdiag
      have h6 := hφ (show φ _ = φ _ from hdiag)
      exact x.2.ne (Prod.ext_iff.1 h6).1
    simp only [h5] at h4
    have h6 := CodegreeRigidity.rk_mono p
      (coe_subset.2 (inter_subset_left : Fᶜ ∩ N ⊆ Fᶜ))
    have h7 : R d (Fintype.card V) + (k + 1).choose 2 = (Fintype.card V).choose 2 := by
      have h8 := CodegreeRigidity.R_large (d := d) (n := Fintype.card V) (by omega)
      have h10 : (Fintype.card V).choose 2 * 2 = Fintype.card V * (Fintype.card V - 1) := by
        rw [Nat.choose_two_right, Nat.div_mul_cancel (Nat.even_mul_pred_self _).two_dvd]
      have h11 : (k + 1).choose 2 * 2 = (k + 1) * k := by
        rw [Nat.choose_two_right, Nat.add_sub_cancel,
          Nat.div_mul_cancel (by rw [mul_comm]; exact (Nat.even_mul_succ_self k).two_dvd)]
      have h12 : Fintype.card V - 1 = d + k := by omega
      rw [h12] at h10
      rw [hn] at h10 h8 ⊢
      nlinarith
    have h8 : (R d (Fintype.card V) : ℝ) + ∑ x : {x : Fin m × Fin m // x.1 < x.2},
        (s k' (pat φ x.1 F) : ℝ) ≤ #(F ∩ N) + rk p ((Fᶜ : Finset _) : Set (Sym2 V)) := by
      have : R d (Fintype.card V) + ∑ x : {x : Fin m × Fin m // x.1 < x.2}, s k' (pat φ x.1 F) ≤
          #(F ∩ N) + rk p ((Fᶜ : Finset _) : Set (Sym2 V)) := by omega
      exact_mod_cast this
    linarith
  rw [← Ex_compl (1 - q), sub_sub_cancel]
  refine (Ex_mono h0 h1 hdet).trans_eq ?_
  rw [Ex_sub, Ex_sum]
  congr 1
  · have h2 := Ex_preimage q (g := fun e : {e : Sym2 V // ¬ e.IsDiag} => e.1)
      Subtype.val_injective fun F => (#F : ℝ)
    rw [Ex_card, Sym2.card_subtype_not_diag] at h2
    rw [← h2]
    congr 1
    funext F
    congr 1
    refine (card_bij (fun e _ => e.1) (fun e he => ?_) (fun a _ b _ h => Subtype.ext h)
      fun e he => ?_).symm
    · exact mem_inter.2 ⟨(mem_filter.1 he).2, mem_filter.2 ⟨mem_univ _, e.2⟩⟩
    · obtain ⟨h1, h2⟩ := mem_inter.1 he
      exact ⟨⟨e, (mem_filter.1 h2).2⟩, mem_filter.2 ⟨mem_univ _, h1⟩, rfl⟩
  · rw [Finset.sum_congr rfl fun x _ => ?_, sum_const, card_univ, nsmul_eq_mul]
    refine Ex_preimage q (g := fun e : Fin M × Fin M => s(φ (x.1.1, e.1), φ (x.1.2, e.2)))
      (fun e e' hee => ?_) fun F => (s k' F : ℝ)
    rcases Sym2.eq_iff.1 hee with ⟨a1, a2⟩ | ⟨a1, a2⟩
    · exact Prod.ext (Prod.ext_iff.1 (hφ a1)).2 (Prod.ext_iff.1 (hφ a2)).2
    · exact absurd (Prod.ext_iff.1 (hφ a1)).1 x.2.ne

/-- **Lemma 8.** The random graph with density `1 - q` has almost full rank in dimension `d`, on
average, uniformly for `d ≤ (1 - κ') n`, if `q < κ ^ 2` and `κ < κ'`. -/
theorem lemma_eight {q κ κ' : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1)
    (hq : q ≤ κ ^ 2) (hκ' : κ < κ') {δ : ℝ} (hδ : 0 < δ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ d : ℕ, (d : ℝ) ≤ (1 - κ') * n → ∀ p : Cfg d (Fin n), IsGen p →
      Ex (1 - q) (fun Q : Finset (Sym2 (Fin n)) => (R d n : ℝ) - rk p (Q : Set (Sym2 (Fin n)))) ≤
        δ * (n : ℝ) ^ 2 := by
  have h2 := beta_tendsto h0 h1 hκ0 hκ1
  rw [min_eq_left hq] at h2
  obtain ⟨M, hM, hM1⟩ := ((h2.eventually (lt_mem_nhds (show q - δ < q by linarith))).and
    (eventually_ge_atTop 1)).exists
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM1
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge (max (1 / (κ' - κ)) (3 * M / δ))
  refine ⟨n₀ + 1, fun n hn d hd p hp => ?_⟩
  have hnR : (n₀ : ℝ) + 1 ≤ n := by exact_mod_cast hn
  have hn1 : 1 / (κ' - κ) ≤ n := by linarith [le_max_left (1 / (κ' - κ)) (3 * M / δ)]
  have hn2 : 3 * M / δ ≤ n := by linarith [le_max_right (1 / (κ' - κ)) (3 * M / δ)]
  rw [div_le_iff₀' (by linarith)] at hn1
  rw [div_le_iff₀' hδ] at hn2
  have hn0 : (0 : ℝ) < n := by linarith [Nat.cast_nonneg (α := ℝ) n₀]
  have hdn : κ * n + 1 + d ≤ n := by nlinarith
  obtain ⟨k, hk⟩ : ∃ k, n = d + 1 + k := by
    refine Nat.exists_eq_add_of_le ?_
    have : ((d + 1 : ℕ) : ℝ) ≤ n := by push_cast; nlinarith [mul_pos hκ0 hn0]
    exact_mod_cast this
  have hkκ : κ * n ≤ k := by
    have : (n : ℝ) = d + 1 + k := by rw [hk]; push_cast; ring
    linarith
  set m := n / M with hm
  have hmM : m * M ≤ n := Nat.div_mul_le_self n M
  have hmM' : (n : ℝ) ≤ m * M + M := by
    have := Nat.lt_div_mul_add (a := n) (b := M) (by omega)
    exact_mod_cast this.le
  have hmk : m * ⌊κ * M⌋₊ ≤ k := by
    have h3 : ((⌊κ * M⌋₊ : ℕ) : ℝ) ≤ κ * M := Nat.floor_le (by positivity)
    have h4 : ((m * M : ℕ) : ℝ) ≤ n := by exact_mod_cast hmM
    have : ((m * ⌊κ * M⌋₊ : ℕ) : ℝ) ≤ k := by
      push_cast at h4 ⊢
      calc (m : ℝ) * ⌊κ * M⌋₊ ≤ m * (κ * M) := by gcongr
        _ = κ * (m * M) := by ring
        _ ≤ κ * n := by gcongr
        _ ≤ k := hkκ
    exact_mod_cast this
  have h3 := deficit_le (V := Fin n) (k := k) (by rw [Fintype.card_fin, hk]) hmk
    (φ := fun x => Fin.castLE hmM (finProdFinEquiv x))
    ((Fin.castLE_injective hmM).comp finProdFinEquiv.injective) hp h0 h1
  rw [Fintype.card_fin] at h3
  refine h3.trans ?_
  have h4 : mean (Fin M) (Fin M) ⌊κ * M⌋₊ q = beta κ q M * (M : ℝ) ^ 2 := by
    rw [beta, div_mul_cancel₀ _ (by positivity)]
  have h5 : 2 * (Fintype.card {x : Fin m × Fin m // x.1 < x.2} : ℝ) + m = m * m := by
    exact_mod_cast card_lt_pairs m
  have h6 : ((n.choose 2 : ℕ) : ℝ) * 2 ≤ n * n := by
    have : n.choose 2 * 2 ≤ n * n := by
      rw [Nat.choose_two_right, Nat.div_mul_cancel (Nat.even_mul_pred_self _).two_dvd]
      exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    exact_mod_cast this
  have hβ : 0 ≤ beta κ q M := beta_nonneg h0 h1 M
  have hβ1 : beta κ q M ≤ 1 := (beta_le h0 h1 hκ0.le M).trans ((min_le_left _ _).trans h1)
  rw [h4]
  have h7 : (Fintype.card {x : Fin m × Fin m // x.1 < x.2} : ℝ) * (beta κ q M * (M : ℝ) ^ 2) * 2 =
      beta κ q M * ((m * M) * (m * M) - (m * M) * M) := by
    linear_combination (beta κ q M * (M : ℝ) ^ 2) * h5
  have h8 : (m * M : ℝ) ≤ n := by exact_mod_cast hmM
  have h9 : (n : ℝ) * n - 3 * M * n ≤ (m * M) * (m * M) - (m * M) * M := by
    have : (0 : ℝ) ≤ m * M := by positivity
    nlinarith
  have h10 : beta κ q M * (n * n - 3 * M * n) ≤
      beta κ q M * ((m * M) * (m * M) - (m * M) * M) := by gcongr
  have h11 : beta κ q M * (3 * M * n) ≤ δ * n * n := by
    calc beta κ q M * (3 * M * n) ≤ 1 * (3 * M * n) := by gcongr
      _ ≤ _ := by rw [one_mul]; gcongr
  have h12 : (q - δ) * (n * n) ≤ beta κ q M * (n * n) := by gcongr
  have h13 : q * (((n.choose 2 : ℕ) : ℝ) * 2) ≤ q * (n * n) := by gcongr
  linarith

end RandomGraphRigidity
