import Conjectures.ChromaticTuranSecondLayer.Stability
import Conjectures.ChromaticTuranSecondLayer.CellShape
import Conjectures.ChromaticTuranSecondLayer.SpecStructure

/-!
# The spectral theorem

For `2 ≤ k`, `4 * k ≤ 3 * r` and large `n` the graph with the largest adjacency eigenvalue is unique
up to isomorphism: it is the extremal graph.
-/

set_option linter.unusedSectionVars false

namespace ChromaticTuranSecondLayer

open Finset
open scoped Classical

lemma Sys.mono {C ι : Type*} [Fintype C] [Fintype ι] {M L M' L' p : ℕ} {H : SimpleGraph C} {o : ι → C}
    {w : C → ℕ} (S : Sys M L H o w p) (hM : M ≤ M') (hL : L ≤ L') : Sys M' L' H o w p :=
  ⟨S.ortho, S.card_le.trans hM, S.card_le_idx.trans hM,
    fun c => (S.corr_le c).trans (by exact_mod_cast hL), S.pos, S.ne⟩

lemma SpecMax.ge_of_card {V W : Type*} [Fintype V] [Fintype W] [Nonempty V] {r s : ℕ}
    {G : SimpleGraph V} (h : SpecMax r s G) {H : SimpleGraph W} (hH : Admissible r s H)
    (hc : Fintype.card W = Fintype.card V) : rho H ≤ rho G := by
  have e : W ≃ V := Fintype.equivOfCardEq hc
  have : Nonempty W := ⟨e.symm (Classical.arbitrary V)⟩
  have e1 := SimpleGraph.Iso.map e H
  rw [rho_eq_of_iso e1]
  exact h.2 _ (hH.of_iso e1)

/-- Two joins whose blocks agree up to a bijection are isomorphic. -/
lemma join_reindex {ι ι' : Type*} [Fintype ι] [Fintype ι'] {c : ι → ℕ} {c' : ι' → ℕ}
    (hc : ∀ b, c b ≤ 3) {n : ι → Fin 4 → ℕ} {n' : ι' → Fin 4 → ℕ} (σ : ι ≃ ι')
    (h1 : ∀ b, c' (σ b) = c b) (h2 : ∀ b, ∀ i ∈ parts (c b), n' (σ b) i = n b i) :
    Nonempty (blow (joinGraph c) (joinWeight c n) ≃g blow (joinGraph c') (joinWeight c' n')) := by
  let f : JoinCell c → JoinCell c' := fun x => ⟨σ x.1, x.2.1, by rw [h1]; exact x.2.2⟩
  have hf1 : ∀ x, (f x).1 = σ x.1 := fun _ => rfl
  have hf2 : ∀ x, (f x).2.1 = x.2.1 := fun _ => rfl
  have hf : Function.Injective f := by
    intro x y h
    refine joinCell_ext (σ.injective ?_) ?_
    · rw [← hf1, ← hf1, h]
    · rw [← hf2, ← hf2, h]
  refine nonempty_iso_blow _ (fun a => f a.1) (fun a a' => ?_) fun y => ?_
  · rw [blow_adj]
    change a.1.1 ≠ a'.1.1 ∨ _ ↔ σ a.1.1 ≠ σ a'.1.1 ∨ _
    rw [σ.injective.ne_iff]
  · obtain ⟨b', y, hy⟩ := y
    obtain ⟨b, rfl⟩ := σ.surjective b'
    have hy1 : y ∈ cells (c b) := by rw [← h1]; exact hy
    have h3 : (univ.filter fun a : Σ x, Fin (joinWeight c n x) => f a.1 = ⟨σ b, y, hy⟩)
        = (univ : Finset (Fin (joinWeight c n ⟨b, y, hy1⟩))).map
          ⟨fun j => ⟨⟨b, y, hy1⟩, j⟩, fun j j' h => by simpa using h⟩ := by
      ext ⟨x, j⟩
      simp only [mem_filter, mem_univ, true_and, mem_map]
      constructor
      · intro h
        have h4 : x = ⟨b, y, hy1⟩ := hf (h.trans rfl)
        subst h4; exact ⟨j, rfl⟩
      · rintro ⟨j', h⟩
        have h4 : x = ⟨b, y, hy1⟩ := (congrArg Sigma.fst h).symm
        subst h4; rfl
    refine (congrArg card (by congr)).trans ((congrArg card h3).trans ?_)
    rw [card_map, card_univ, Fintype.card_fin]
    rcases y with y | e
    · have h4 := h2 b y.1 (mem_parts.2 (mem_cells_inl (hc b) hy1))
      simp only [joinWeight, h4, h1]
    · rfl

/-- The eigenvalues of spectral maximizers tend to infinity. -/
lemma rho_large (r s : ℕ) (hr : 2 ≤ r) (A : ℝ) : ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V],
    n₀ ≤ Fintype.card V → ∀ G : SimpleGraph V, SpecMax r s G → A ≤ rho G := by
  obtain ⟨K, hK, n₀, h⟩ := spec_structure r s hr
  obtain ⟨n₁, hn₁⟩ := exists_nat_ge (2 * (|A| + K + minW r s / (r * (r - 1))) + 1)
  refine ⟨max n₀ n₁, fun V _ hV G hG => ?_⟩
  have h1 := (abs_le.1 ((h V ((le_max_left _ _).trans hV)).2.2 G hG)).1
  have h2 : (n₁ : ℝ) ≤ Fintype.card V := by exact_mod_cast (le_max_right _ _).trans hV
  have h3 := dens_half hr
  have h4 : (0 : ℝ) ≤ minW r s / (r * (r - 1)) := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    exact div_nonneg (Nat.cast_nonneg _) (mul_nonneg (by linarith) (by linarith))
  have h5 := abs_nonneg A
  have h6 : K / Fintype.card V ≤ K := div_le_self hK (by linarith)
  have h7 := mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg (α := ℝ) (Fintype.card V))
  have h8 := le_abs_self A
  linarith

section Main

variable {r k : ℕ}

lemma joinWeight_congr {ι : Type*} [Fintype ι] {c : ι → ℕ} (hc : ∀ b, c b ≤ 3) {n n' : ι → Fin 4 → ℕ}
    (h : ∀ b, ∀ i ∈ parts (c b), n b i = n' b i) : joinWeight c n = joinWeight c n' := by
  funext ⟨b, x, hx⟩
  rcases x with y | e
  · have h1 := h b y.1 (mem_parts.2 (mem_cells_inl (hc b) hx))
    simp only [joinWeight, h1]
  · rfl

lemma sum_card_parts (h : 4 * k ≤ 3 * r) (hr : 0 < r) : ∑ b, #(parts (len r k b)) = r := by
  rw [sum_congr rfl fun b _ => card_parts (len_le h b)]; exact len_sum_succ (by omega)

/-- The number of vertices of a join with base size `p` and excesses `e`. -/
lemma card_ordOf (h : 4 * k ≤ 3 * r) (hr : 0 < r) {p : ℕ} (hp : 4 ≤ p) (e : Fin (r - k) → Fin 4 → ℕ) :
    Fintype.card (Σ x, Fin (joinWeight (len r k) (ordOf (len r k) p e) x))
      = r * p + ∑ b, ∑ i ∈ parts (len r k b), e b i + k := by
  rw [card_blow_join (len_le h), len_sum (by omega)]
  simp only [(fullSize_ordOf (len_le h) hp e _ _).1, sum_add_distrib, sum_const, smul_eq_mul]
  rw [← sum_mul, sum_card_parts h hr]

lemma card_partIdx (h : 4 * k ≤ 3 * r) (hr : 0 < r) : Fintype.card (PartIdx (len r k)) = r := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_coe]
  exact sum_card_parts h hr

/-- The states of a normalized family of excesses. -/
lemma exists_states (h : 4 * k ≤ 3 * r) {e : Fin (r - k) → Fin 4 → ℕ} (he : ∀ b i, e b i ≤ 1)
    (h0 : ∀ b i, i ∉ parts (len r k b) → e b i = 0)
    (hn : ∀ b, Normal (len r k b) fun a => e b (Fin.ofNat 4 a)) {u : ℤ}
    (hu : ∀ b, ∀ i ∈ parts (len r k b), ((e b i + dg (len r k b) i : ℕ) : ℤ) = u ∨
      ((e b i + dg (len r k b) i : ℕ) : ℤ) = u + 1) :
    ∃ s : Fin (r - k) → Fin 15, (∀ b, len r k b = stC (s b)) ∧ (∀ b, e b = stE (s b)) ∧
      (∀ b, okAt u (s b)) ∧ ∑ b, stW (s b) = ∑ b, ∑ i ∈ parts (len r k b), e b i := by
  choose s h1 h2 using fun b => exists_state (len_le h b) (he b) (h0 b) (hn b) (hu b)
  refine ⟨s, h1, h2, fun b => ?_, sum_congr rfl fun b _ => ?_⟩
  · have := hu b
    rw [h1, h2] at this; exact this
  · rw [← stW_eq, h1, h2]

/-- The states of the extremal graph. -/
lemma extremal_states (h : 4 * k ≤ 3 * r) (hr : 0 < r) {a : ℕ} (ha : a < r) {u : ℤ}
    (hu : ∀ b : Fin (r - k), ∀ i ∈ parts (len r k b), ((extra (len r k) a b i + dg (len r k b) i : ℕ) : ℤ) = u ∨
      ((extra (len r k) a b i + dg (len r k b) i : ℕ) : ℤ) = u + 1) :
    ∃ s : Fin (r - k) → Fin 15, (∀ b, len r k b = stC (s b)) ∧
      (∀ b, ∀ i ∈ parts (len r k b), extra (len r k) a b i = stE (s b) i) ∧
      ∑ b, stW (s b) = a ∧ Stable (k / (r - k)) u s := by
  have hval : ∀ b i, i ∈ parts (len r k b) → (if i ∈ parts (len r k b) then extra (len r k) a b i else 0)
      = extra (len r k) a b i := fun b i hi => ite_eq_left hi
  obtain ⟨s, h1, h2, h3, h4⟩ := exists_states h
    (e := fun b i => if i ∈ parts (len r k b) then extra (len r k) a b i else 0) (u := u)
    (fun b i => by split_ifs; exacts [extra_le _ _ _, by omega])
    (fun b i hi => ite_eq_right hi)
    (fun b => by
      have hn := normal_extra (c := len r k) a b
      have hp : ∀ i : Fin 4, i.val ≤ len r k b → i ∈ parts (len r k b) := fun i hi => mem_parts.2 hi
      refine ⟨fun h5 => ?_, fun h5 => ?_⟩
      · have := hn.1 h5
        simp only at this ⊢
        rw [hval b _ (hp _ (by rw [h5]; decide)), hval b _ (hp _ (by rw [h5]; decide))]
        exact this
      · have := hn.2 h5
        simp only at this ⊢
        rw [hval b _ (hp _ (by rw [h5]; decide)), hval b _ (hp _ (by rw [h5]; decide)),
          hval b _ (hp _ (by rw [h5]; decide)), hval b _ (hp _ (by rw [h5]; decide))]
        exact this)
    fun b i hi => by rw [hval b i hi]; exact hu b i hi
  have h5 : ∀ b, ∀ i ∈ parts (len r k b), extra (len r k) a b i = stE (s b) i := fun b i hi =>
    (hval b i hi).symm.trans (congrFun (h2 b) i)
  refine ⟨s, h1, h5, ?_, stable_extra h1 h5 len_cases h3⟩
  rw [h4, sum_congr rfl fun b _ => sum_congr rfl fun i hi => hval b i hi]
  exact sum_extra (len_le h) (by rw [len_sum_succ (by omega)]; exact ha.le)

/-- A spectral maximizer that is a join with the extremal lengths is the extremal graph. -/
theorem join_unique (h : 4 * k ≤ 3 * r) (hr : 3 ≤ r) {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} (hG : SpecMax r (r + k) G) (hrho : swapBound (r - k) ≤ rho G)
    (hV : 4 * r + k ≤ Fintype.card V) {m : Fin (r - k) → Fin 4 → ℕ}
    (hm : ∀ b, ∀ i ∈ parts (len r k b), m b i = (Fintype.card V - k) / r ∨
      m b i = (Fintype.card V - k) / r + 1) (hn : ∀ b, Normal (len r k b) fun a => m b (Fin.ofNat 4 a))
    {u : ℤ} (hu : ∀ b, ∀ i ∈ parts (len r k b),
      (m b i : ℤ) - ((Fintype.card V - k) / r : ℕ) + dg (len r k b) i = u ∨
      (m b i : ℤ) - ((Fintype.card V - k) / r : ℕ) + dg (len r k b) i = u + 1)
    (hu' : ∀ b : Fin (r - k), ∀ i ∈ parts (len r k b),
      ((extra (len r k) ((Fintype.card V - k) % r) b i + dg (len r k b) i : ℕ) : ℤ) = u ∨
      ((extra (len r k) ((Fintype.card V - k) % r) b i + dg (len r k b) i : ℕ) : ℤ) = u + 1)
    (φ : G ≃g blow (joinGraph (len r k)) (joinWeight (len r k) fun b i => m b i - mk (len r k b) i)) :
    Nonempty (G ≃g Extremal r k (Fintype.card V)) := by
  have hr0 : 0 < r := by omega
  have : Nonempty (Fin (r - k)) := ⟨⟨0, by omega⟩⟩
  obtain ⟨p, hp⟩ : ∃ p, p = (Fintype.card V - k) / r := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = (Fintype.card V - k) % r := ⟨_, rfl⟩
  have hpa : r * p + a = Fintype.card V - k := by rw [hp, ha]; exact Nat.div_add_mod _ _
  have har : a < r := ha ▸ Nat.mod_lt _ hr0
  have hp4 : 4 ≤ p := hp ▸ (Nat.le_div_iff_mul_le hr0).2 (by omega)
  rw [← hp] at hm hu
  rw [← ha] at hu'
  obtain ⟨s₀, a1, a2, a3, a4⟩ := extremal_states h hr0 har hu'
  have hval : ∀ b i, i ∈ parts (len r k b) → (if i ∈ parts (len r k b) then m b i - p else 0)
      = m b i - p := fun b i hi => ite_eq_left hi
  obtain ⟨s, b1, b2, b3, b4⟩ := exists_states h
    (e := fun b i => if i ∈ parts (len r k b) then m b i - p else 0) (u := u)
    (fun b i => by
      split_ifs with hi
      · have := hm b i hi; omega
      · omega)
    (fun b i hi => ite_eq_right hi)
    (fun b => by
      have hq : ∀ i : Fin 4, i.val ≤ len r k b → i ∈ parts (len r k b) := fun i hi => mem_parts.2 hi
      refine ⟨fun h5 => ?_, fun h5 => ?_⟩
      · have := (hn b).1 h5
        have i0 := hq (Fin.ofNat 4 0) (by rw [h5]; decide)
        have i1 := hq (Fin.ofNat 4 1) (by rw [h5]; decide)
        have := hm b _ i0; have := hm b _ i1
        simp only at *
        rw [hval b _ i0, hval b _ i1]; omega
      · have := (hn b).2 h5
        have i0 := hq (Fin.ofNat 4 0) (by rw [h5]; decide)
        have i1 := hq (Fin.ofNat 4 1) (by rw [h5]; decide)
        have i2 := hq (Fin.ofNat 4 2) (by rw [h5]; decide)
        have i3 := hq (Fin.ofNat 4 3) (by rw [h5]; decide)
        have := hm b _ i0; have := hm b _ i1; have := hm b _ i2; have := hm b _ i3
        simp only at *
        rw [hval b _ i0, hval b _ i1, hval b _ i2, hval b _ i3]; omega)
    fun b i hi => by
      rw [hval b i hi]
      have := hu b i hi; have := hm b i hi; push_cast; omega
  have b2' : ∀ b, ∀ i ∈ parts (len r k b), m b i - p = stE (s b) i := fun b i hi =>
    (hval b i hi).symm.trans (congrFun (b2 b) i)
  have hw : joinWeight (len r k) (fun b i => m b i - mk (len r k b) i)
      = joinWeight (len r k) (ordOf (len r k) p fun b => stE (s b)) := by
    refine joinWeight_congr (len_le h) fun b i hi => ?_
    have := hm b i hi
    rw [ordOf, ← b2' b i hi]; congr 1; omega
  rw [hw] at φ
  have hsum : ∀ s' : Fin (r - k) → Fin 15, (∀ b, len r k b = stC (s' b)) →
      ∑ b, ∑ i ∈ parts (len r k b), stE (s' b) i = ∑ b, stW (s' b) := fun s' hs' =>
    sum_congr rfl fun b _ => by rw [hs', stW_eq]
  have hcardG := Fintype.card_congr φ.toEquiv
  rw [card_ordOf h hr0 hp4, hsum s b1] at hcardG
  have hWs : ∑ b, stW (s b) = a := by omega
  have hst : Stable (k / (r - k)) u s := by
    refine stable_of_max hp4 b1 (by rw [len_sum_succ (by omega)]; exact hr)
      (by rw [Fintype.card_fin]; exact hrho) (rho_eq_of_iso φ).symm (fun s' h1 h2 => ?_) len_cases b3
    refine hG.ge_of_card (join_admissible (len_le h) (len_sum_succ (by omega)) (len_sum (by omega))
      fun b i => (fullSize_ordOf (len_le h) hp4 _ b i).2) ?_
    rw [card_ordOf h hr0 hp4, hsum s' h1]; omega
  have hq3 : k / (r - k) ≤ 3 := Nat.div_le_of_le_mul (by omega)
  have hnum := num_unique hq3 hst a4 rfl (by
    rw [← sum_congr rfl fun b _ => b1 b, ← sum_congr rfl fun b _ => a1 b]) (hWs.trans a3.symm)
  obtain ⟨σ, hσ⟩ := exists_equiv_of_fibers s s₀ hnum
  have hlen : ∀ b, len r k (σ b) = len r k b := fun b => by rw [a1, hσ, b1]
  obtain ⟨ψ⟩ := join_reindex (c' := len r k) (n := ordOf (len r k) p fun b => stE (s b))
    (n' := ordSize r k (Fintype.card V)) (len_le h) σ hlen fun b i hi => by
      have h3 := a2 (σ b) i (by rw [hlen]; exact hi)
      rw [ordSize, ordOf, ← hp, ← ha, h3, hσ, hlen]
  exact ⟨φ.trans ψ⟩


/-- **The spectral theorem.** For `3 ≤ r` and `4 * k ≤ 3 * r` every spectral maximizer on
sufficiently many vertices is isomorphic to the extremal graph. -/
theorem spectral_unique (r k : ℕ) (hr : 3 ≤ r) (h : 4 * k ≤ 3 * r) :
    ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V], n₀ ≤ Fintype.card V → ∀ G : SimpleGraph V,
      SpecMax r (r + k) G → Nonempty (G ≃g Extremal r k (Fintype.card V)) := by
  have hr0 : 0 < r := by omega
  obtain ⟨K, hK, n₁, h1⟩ := spec_structure r (r + k) (by omega)
  obtain ⟨K', hKK⟩ := exists_nat_ge K
  obtain ⟨M, hM⟩ : ∃ M, M = 2 * K' + r + cellBound (r - k) := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = 2 * K' + k + 6 := ⟨_, rfl⟩
  obtain ⟨n₂, h2⟩ := rho_large r (r + k) (by omega) (max (cmpBound M L k r) (swapBound (r - k)))
  refine ⟨max (max n₁ n₂) (4 * r + k), fun V _ hV G hG => ?_⟩
  have hV1 : 4 * r + k ≤ Fintype.card V := (le_max_right _ _).trans hV
  have hVne : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  have hrho := h2 V ((le_max_right _ _).trans ((le_max_left _ _).trans hV)) G hG
  obtain ⟨hgood, F, hT, hw⟩ := (h1 V ((le_max_left _ _).trans ((le_max_left _ _).trans hV))).1 G hG
  rw [(minW_eq_iff (by omega)).2 (by omega)] at hw
  have hc := hgood.adm.1
  have hχ := hgood.adm.2
  have hF := F.sharp_of_costW (by omega) hc hχ hw.le
  have hrule := Frame.ruleSys hF hc hχ hgood.sat
  obtain ⟨φ, -⟩ := Frame.exists_iso hF hc hχ hgood.sat
  obtain ⟨J, hJ, hsh⟩ := Frame.cell_shape hF hc hχ hgood.sat
  obtain ⟨p, hp⟩ : ∃ p, p = (Fintype.card V - k) / r := ⟨_, rfl⟩
  have hp4 : 4 ≤ p := hp ▸ (Nat.le_div_iff_mul_le hr0).2 (by omega)
  have hcardR : Fintype.card F.Reg + k = Fintype.card V := by
    have := Fintype.card_congr φ.toEquiv
    rw [Fintype.card_sum, ← SimpleGraph.edgeFinset_card, Frame.card_pairs hF hc hχ] at this
    exact this.symm
  have hexc : #F.exc ≤ K' := by exact_mod_cast hT.exc_le.trans hKK
  have hsing : #F.sing ≤ K' := by exact_mod_cast hT.sing_le.trans hKK
  have hpart : ∀ i, |(#(F.part i) : ℝ) - p| ≤ K + k + 1 := by
    intro i
    have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr0
    have a1 : r * p ≤ Fintype.card V := by
      have := Nat.div_mul_le_self (Fintype.card V - k) r
      rw [hp, mul_comm]; omega
    have a2 : Fintype.card V ≤ r * p + r + k := by
      have := Nat.div_add_mod (Fintype.card V - k) r
      have := Nat.mod_lt (Fintype.card V - k) hr0
      rw [hp]; omega
    have a1' : (r : ℝ) * p ≤ Fintype.card V := by exact_mod_cast a1
    have a2' : (Fintype.card V : ℝ) ≤ r * p + r + k := by exact_mod_cast a2
    have a3 : (p : ℝ) ≤ Fintype.card V / r := by rw [le_div_iff₀ (by linarith)]; linarith
    have a4 : (Fintype.card V : ℝ) / r ≤ p + 1 + k := by
      rw [div_le_iff₀ (by linarith)]
      have := mul_le_mul_of_nonneg_left hr1 (Nat.cast_nonneg (α := ℝ) k)
      linarith
    have a5 := abs_le.1 (hT.part_le i)
    rw [abs_le]; constructor <;> linarith
  have hcne : Nonempty F.CellV := ⟨F.cellOrd ⟨0, hr0⟩⟩
  have S : Sys M L F.cellBase F.cellOrd F.cellMult p := by
    refine ⟨hsh.ortho, F.card_cellV.trans (by omega), by rw [Fintype.card_fin]; omega, fun a => ?_,
      F.cellMult_pos, hcne⟩
    refine (F.corr_cell p hpart hr0 a).trans ?_
    have : (#F.sing : ℝ) ≤ K' := by exact_mod_cast hsing
    rw [hL]; push_cast; linarith
  have hne : Nonempty (Fin (r - k)) := ⟨⟨0, by omega⟩⟩
  have S' : Sys M L (joinGraph (len r k)) (joinOrd (len r k))
      (joinWeight (len r k) (ordSize r k (Fintype.card V))) p := by
    have := (join_sys (len_le h) hp4 (extra_le (c := len r k) ((Fintype.card V - k) % r))).mono
      (M' := M) (L' := L) (by rw [Fintype.card_fin]; omega) (by omega)
    rw [hp] at this ⊢
    exact this
  have hsh' := join_shape (len_le h) (ordSize r k (Fintype.card V))
  rw [len_sum (by omega)] at hsh'
  have hP1 : ∑ i, F.psize i = Fintype.card F.Reg := sum_size _
  have hP2 : ∑ x : PartIdx (len r k), fullSize (len r k) (ordSize r k (Fintype.card V)) x.1 x.2.1
      = Fintype.card F.Reg := by
    have a1 := card_extremal h hr0 hV1
    rw [card_blow_join (len_le h), len_sum (by omega)] at a1
    rw [sum_partIdx fun b i => fullSize (len r k) (ordSize r k (Fintype.card V)) b i]
    omega
  have hle := sizeForm_le S hsh S' hsh' hr0 (Fintype.card_fin r) (card_partIdx h hr0)
    (hP1.trans hP2.symm) ((le_max_left _ _).trans hrho)
    (rho_eq_of_iso F.nonempty_iso_cells.some).symm
    (hG.ge_of_card (extremal_admissible h hr0 hV1) (card_extremal h hr0 hV1))
  obtain ⟨P⟩ := exists_picks hrule
  rw [hp] at hle
  obtain ⟨ht, hcomp, hsz, q, u, -, hu, hinc, hsum⟩ := optimal_rule hrule P hr h hV1 (Fintype.card_fin r)
    (Frame.card_pairs hF hc hχ) (by omega) hJ hle
  have hq1 : q ≤ 1 := by
    by_contra hcon
    have a1 : ∑ i : Fin r, (2 : ℤ) ≤ ∑ i, (#(inc F.pairs i) : ℤ) :=
      sum_le_sum fun i _ => by have := hinc i; omega
    rw [← Nat.cast_sum, sum_inc, Frame.card_pairs hF hc hχ, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul] at a1
    push_cast at a1; omega
  obtain ⟨v, hv1, hv2, ⟨ψ⟩⟩ := exists_arranged ht hrule h hr0 (Fintype.card_fin r)
    (Frame.card_pairs hF hc hχ) hcomp fun i => by have := hinc i; omega
  refine join_unique h hr hG ((le_max_right _ _).trans hrho) hV1
    (m := fun b i => F.psize (v b i)) (fun b i _ => hsz _) (fun b => ?_) (fun b i hi => ?_) hu (φ.trans ψ)
  · have := hv1 b
    refine ⟨fun h5 => this.1 h5, fun h5 => this.2 h5⟩
  · rw [← (hv2 b i hi).1]; exact hsum _

end Main

end ChromaticTuranSecondLayer
