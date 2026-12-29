import Conjectures.PathwidthFourBlowups.Host
import Conjectures.PathwidthFourBlowups.Subdivision

/-!
# Minor-closed classes in blowups of graphs of pathwidth four

For every proper minor-closed class `𝒢` there is a constant `c` such that every `n`-vertex graph in
`𝒢` is contained in `H ⊠ K_m` for some graph `H` of pathwidth at most four and some `m ≤ c √n`.  This
answers a question of Distel, Dujmović, Eppstein, Hickingbotham, Joret, Micek, Morin, Seweryn and Wood
(arXiv:2212.08739, Section 5).

* `lemma_one` (`Cuts`): disjoint small level sets of an interval representation.
* `lemma_two` (`Sweep`): many disjoint nested balanced separators.
* `lemma_three` (`Sweep`): the sweep through the graph.
* `pathwidth_four_blowups`: the theorem.
* `not_hasSeparators_subdividedComplete` (`Subdivision`): Remark 3.

No published theorem is assumed.  The spreading weights (`Spread`) and the padded partitions (`Padded`)
that the written proof cites are proved here for graphs without a `K_h` minor.  The last step differs
from the written proof.  It does not use the theorem on blowups of fans.  A version of Lemma 3 with
better exponents gives slabs of order `O(n^{7/8})`, and two rounds of ordinary separators cut each
slab into pieces of order `O(√n)`.
-/

namespace PathwidthFourBlowups

open Finset
open scoped Classical

universe u

/-- The size of the slabs: `(t + 1) n (3/5)^t ≤ 50 n^{7/8}` if `n < (400/9)^{t+1}`, where `s` is the
eighth root of `n`. -/
lemma slab_bound {s : ℝ} (hs : 1 ≤ s) {t : ℕ} (ht : s ^ 8 < (400 / 9) ^ (t + 1)) :
    (t + 1) * (s ^ 8 * (3 / 5) ^ t) ≤ 50 * s ^ 7 := by
  have h1 : s < (161 / 100) ^ (t + 1) := by
    refine lt_of_pow_lt_pow_left₀ 8 (by positivity) (ht.trans_le ?_)
    rw [← pow_mul, mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have h2 : (1 : ℝ) + t * (34 / 966) ≤ (1 + 34 / 966) ^ t :=
    one_add_mul_le_pow (by norm_num) t
  have h3 : ((t : ℝ) + 1) * (483 / 500) ^ t ≤ 29 := by
    have h4 : (1 + 34 / 966 : ℝ) ^ t * (483 / 500) ^ t = 1 := by
      rw [← mul_pow]; norm_num
    have h5 : (0 : ℝ) < (483 / 500) ^ t := by positivity
    have h6 : (t : ℝ) + 1 ≤ 29 * (1 + 34 / 966) ^ t := by
      have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
      linarith
    calc ((t : ℝ) + 1) * (483 / 500) ^ t ≤ 29 * (1 + 34 / 966) ^ t * (483 / 500) ^ t :=
          mul_le_mul_of_nonneg_right h6 h5.le
      _ = 29 := by rw [mul_assoc, h4, mul_one]
  have h7 : ((t : ℝ) + 1) * (s * (3 / 5) ^ t) ≤ 50 := by
    calc ((t : ℝ) + 1) * (s * (3 / 5) ^ t) ≤
          (t + 1) * ((161 / 100) ^ (t + 1) * (3 / 5) ^ t) := by gcongr
      _ = 161 / 100 * ((t + 1) * ((161 / 100) * (3 / 5)) ^ t) := by rw [mul_pow, pow_succ]; ring
      _ ≤ 50 := by norm_num at h3 ⊢; linarith
  calc (t + 1) * (s ^ 8 * (3 / 5) ^ t) = (t + 1) * (s * (3 / 5) ^ t) * s ^ 7 := by ring
    _ ≤ 50 * s ^ 7 := mul_le_mul_of_nonneg_right h7 (by positivity)

/-- The theorem for graphs without a `K_h` minor. -/
theorem exists_blowup (h : ℕ) : ∃ c : ℝ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V), NoMinor h G →
    ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W) (m : ℕ),
      TreePartitionsPathwidth.pathwidth H ≤ 4 ∧ (m : ℝ) ≤ c * √(Fintype.card V) ∧
        G.IsContained (NearestNeighbourProducts.strongProduct H (⊤ : SimpleGraph (Fin m))) := by
  obtain ⟨C₁, hC₁, H₁⟩ := exists_sweep.{u} h
  obtain ⟨C₂, hC₂, H₂⟩ := exists_fragments.{u} h
  refine ⟨C₁ + 50 * C₂, fun {V} _ G hG => ?_⟩
  rcases Nat.eq_zero_or_pos (Fintype.card V) with hn | hn
  · have := Fintype.card_eq_zero_iff.1 hn
    exact ⟨Fin 0, inferInstance, ⊥, 0, TreePartitionsPathwidth.pathwidth_le_iff.2
      ((TreePartitionsPathwidth.pathwidthLE_card _).mono (by simp)), by simp,
      SimpleGraph.IsContained.of_isEmpty⟩
  obtain ⟨n, hn'⟩ : ∃ n, n = Fintype.card V := ⟨_, rfl⟩
  rw [← hn'] at hn ⊢
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  -- the eighth root of `n`
  obtain ⟨s, hs1, hs⟩ : ∃ s : ℝ, 1 ≤ s ∧ s ^ 8 = n := by
    refine ⟨√√√n, ?_, ?_⟩
    · exact Real.one_le_sqrt.2 (Real.one_le_sqrt.2 (Real.one_le_sqrt.2 hn1))
    · rw [show 8 = 2 * 2 * 2 from rfl, pow_mul, pow_mul, Real.sq_sqrt (by positivity),
        Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  have hs0 : 0 < s := by linarith
  have hroot : √(n : ℝ) = s ^ 4 := by
    rw [← hs, show s ^ 8 = (s ^ 4) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hroot6 : √(s ^ 6) = s ^ 3 := by
    rw [show s ^ 6 = (s ^ 3) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hroot4 : √(s ^ 4) = s ^ 2 := by
    rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  obtain ⟨t, ht1, ht2⟩ := exists_nat_pow_near hn1 (by norm_num : (1 : ℝ) < 400 / 9)
  obtain ⟨X, g, hsw, hX⟩ := H₁ G hG t (n * (3 / 5) ^ t) (by positivity) univ (by
    rw [card_univ, ← hn', mul_left_comm, ← mul_pow]; norm_num)
  rw [card_univ, ← hn', hroot] at hsw
  have hslab : ∀ i, (((univ \ X).filter fun v => g v = i).card : ℝ) ≤ 50 * s ^ 7 := fun i => by
    refine (hsw.slab i).trans ?_
    rw [← hs]
    exact slab_bound hs1 (by rwa [hs])
  have hXs : (X.card : ℝ) ≤ C₁ * s ^ 4 := by
    refine hX.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
    refine le_of_sq_le_sq ?_ (by positivity)
    calc ((20 / 3 : ℝ) ^ t) ^ 2 = (400 / 9) ^ t := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      _ ≤ (s ^ 4) ^ 2 := by rw [← pow_mul, hs]; exact ht1
  have hbdry : ∀ i, ((bdry G (univ \ X) g i).card : ℝ) ≤ C₁ * s ^ 4 := fun i => by
    rcases (bdry G (univ \ X) g i).eq_empty_or_nonempty with h0 | ⟨v, hv⟩
    · rw [h0, card_empty, Nat.cast_zero]; positivity
    · obtain ⟨hv, h1, u, hu, -, h2⟩ := mem_bdry.1 hv
      have h3 := hsw.range v hv
      have h4 := hsw.range u hu
      exact hsw.bdry i (by omega) (by omega)
  have hs4 : (0 : ℝ) < s ^ 4 := by positivity
  choose Z hZ hZ1 hZ2 using fun i => H₂ G hG
    (((univ \ X).filter fun v => g v = i) \ bdry G (univ \ X) g i) (s ^ 6) (one_le_pow₀ hs1)
  have hZs : ∀ i, ((Z i).card : ℝ) ≤ 50 * C₂ * s ^ 4 := fun i => by
    refine (hZ1 i).trans ?_
    rw [hroot6, div_le_iff₀ (by positivity)]
    have h1 := (Nat.cast_le (α := ℝ).2 (card_le_card (sdiff_subset
      (s := (univ \ X).filter fun v => g v = i) (t := bdry G (univ \ X) g i)))).trans (hslab i)
    calc C₂ * _ ≤ C₂ * (50 * s ^ 7) := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = _ := by ring
  obtain ⟨a, ha⟩ : ∃ a, a = ⌊(C₁ + 50 * C₂) * s ^ 4⌋₊ := ⟨_, rfl⟩
  have hle : ∀ k : ℕ, (k : ℝ) ≤ (C₁ + 50 * C₂) * s ^ 4 → k ≤ a := fun k hk =>
    ha ▸ Nat.le_floor hk
  have hC₂s : C₂ * s ^ 4 ≤ (C₁ + 50 * C₂) * s ^ 4 := mul_le_mul_of_nonneg_right (by linarith) hs4.le
  obtain ⟨W, hW, H, h1, h2⟩ := exists_host (G := G) (X := X) (g := g) (N := 2 ^ t) (a := a)
    (q := s ^ 6) (hle _ (hXs.trans (mul_le_mul_of_nonneg_right (by linarith) hs4.le)))
    (fun v hv => (hsw.range v (mem_sdiff.2 ⟨mem_univ _, hv⟩)).2) hsw.step Z
    (fun i => hle _ (by
      have h1 : ((bdry G (univ \ X) g i ∪ Z i).card : ℝ) ≤ (bdry G (univ \ X) g i).card + (Z i).card := by
        exact_mod_cast card_union_le _ _
      linarith [hbdry i, hZs i]))
    hZ2 (fun K hK => by
      obtain ⟨Y, hY, hY1, hY2⟩ := H₂ G hG K (s ^ 4) (one_le_pow₀ hs1)
      refine ⟨Y, hY, hle _ (le_trans (hY1.trans ?_) hC₂s), fun L hL hLc => hle _ ?_⟩
      · rw [hroot4, div_le_iff₀ (by positivity)]
        calc C₂ * (K.card : ℝ) ≤ C₂ * s ^ 6 := mul_le_mul_of_nonneg_left hK (by linarith)
          _ = _ := by ring
      · refine (hY2 L hL hLc).trans (le_trans ?_ hC₂s)
        exact le_mul_of_one_le_left hs4.le hC₂)
  refine ⟨W, hW, H, a, h1, ?_, h2⟩
  rw [hroot, ha]
  exact Nat.floor_le (by positivity)

/-- **Theorem.**  For every proper minor-closed class `𝒢` there is a constant `c` such that every
`n`-vertex graph in `𝒢` is contained in `H ⊠ K_m` for some graph `H` of pathwidth at most four and some
integer `m ≤ c √n`. -/
theorem pathwidth_four_blowups {𝒢 : ∀ n : ℕ, SimpleGraph (Fin n) → Prop}
    (h𝒢 : IsProperMinorClosed 𝒢) :
    ∃ c : ℝ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 𝒢 n G →
      ∃ (q : ℕ) (H : SimpleGraph (Fin q)) (m : ℕ),
        TreePartitionsPathwidth.pathwidth H ≤ 4 ∧ (m : ℝ) ≤ c * √n ∧
          G.IsContained (NearestNeighbourProducts.strongProduct H (⊤ : SimpleGraph (Fin m))) := by
  obtain ⟨h, hh⟩ := h𝒢.exists_noMinor
  obtain ⟨c, hc⟩ := exists_blowup.{0} h
  refine ⟨c, fun n G hG => ?_⟩
  obtain ⟨W, _, H, m, h1, h2, ⟨f⟩⟩ := hc G (hh n G hG)
  let e := Fintype.equivFin W
  refine ⟨Fintype.card W, H.comap e.symm, m, ?_, by simpa using h2, ⟨⟨⟨fun v => (e (f v).1, (f v).2),
    fun {u v} huv => ?_⟩, fun u v huv => ?_⟩⟩⟩
  · exact TreePartitionsPathwidth.pathwidth_le_iff.2
      ((TreePartitionsPathwidth.pathwidth_le_iff.1 h1).of_injective e.symm e.symm.injective
        fun _ _ h => h)
  · obtain ⟨h3, h4, h5⟩ := f.toHom.map_adj huv
    refine ⟨fun h => h3 ?_, h4.imp (congrArg e) fun h => ?_, h5⟩
    · obtain ⟨h6, h7⟩ := Prod.mk.inj h
      exact Prod.ext (e.injective h6) h7
    · change H.Adj (e.symm (e _)) (e.symm (e _))
      rw [e.symm_apply_apply, e.symm_apply_apply]
      exact h
  · obtain ⟨h6, h7⟩ := Prod.mk.inj huv
    exact f.injective (Prod.ext (e.injective h6) h7)

open Finset
open scoped Classical

/-- A minor of a minor is a minor. -/
theorem isMinor_trans {V₁ V₂ V₃ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {G₃ : SimpleGraph V₃} (h : KrillMinorClass.IsMinor G₁ G₂) (h' : KrillMinorClass.IsMinor G₂ G₃) :
    KrillMinorClass.IsMinor G₁ G₃ := by
  obtain ⟨B, hB⟩ := h
  obtain ⟨C, hC⟩ := h'
  refine ⟨fun x => ⋃ a ∈ B x, C a, fun x => ?_, fun x y hxy => ?_, fun x y hxy => ?_⟩
  · obtain ⟨h1, h2⟩ := (KrillMinorClass.connected_iff_cut _ _).1 (hB.connected x)
    have h3 := fun a => (KrillMinorClass.connected_iff_cut _ _).1 (hC.connected a)
    refine (KrillMinorClass.connected_iff_cut _ _).2 ⟨?_, ?_⟩
    · obtain ⟨a, ha⟩ := h1
      obtain ⟨p, hp⟩ := (h3 a).1
      exact ⟨p, Set.mem_biUnion ha hp⟩
    rintro A ⟨p, hp, hpA⟩ ⟨q, hq, hqA⟩
    by_contra! H
    -- every branch set lies on one side of the cut
    have key : ∀ a ∈ B x, ∀ p ∈ C a, p ∈ A → C a ⊆ A := by
      intro a ha p hp hpA q hq
      by_contra hqA
      obtain ⟨r, hr, hrA, s, hs, hsA, hrs⟩ := (h3 a).2 A ⟨p, hp, hpA⟩ ⟨q, hq, hqA⟩
      exact H r (Set.mem_biUnion ha hr) hrA s (Set.mem_biUnion ha hs) hsA hrs
    obtain ⟨a, ha, hpa⟩ := Set.mem_iUnion₂.1 hp
    obtain ⟨b, hb, hqb⟩ := Set.mem_iUnion₂.1 hq
    obtain ⟨a', ha', h4, b', hb', h5, hab⟩ := h2 {a | C a ⊆ A} ⟨a, ha, key a ha p hpa hpA⟩
      ⟨b, hb, fun h => hqA (h hqb)⟩
    obtain ⟨r, hr, s, hs, hrs⟩ := hC.edge a' b' hab
    refine H r (Set.mem_biUnion ha' hr) (h4 hr) s (Set.mem_biUnion hb' hs) (fun hsA => ?_) hrs
    exact h5 (key b' hb' s hs hsA)
  · refine Set.disjoint_iUnion₂_left.2 fun a ha => Set.disjoint_iUnion₂_right.2 fun b hb => ?_
    exact hC.disjoint a b fun h => Set.disjoint_left.1 (hB.disjoint x y hxy) ha (h ▸ hb)
  · obtain ⟨a, ha, b, hb, hab⟩ := hB.edge x y hxy
    obtain ⟨p, hp, q, hq, hpq⟩ := hC.edge a b hab
    exact ⟨p, Set.mem_biUnion ha hp, q, Set.mem_biUnion hb hq, hpq⟩

/-- The graphs without a `K_h` minor form a proper minor-closed class. -/
theorem isProperMinorClosed_noMinor (h : ℕ) :
    IsProperMinorClosed fun n (G : SimpleGraph (Fin n)) => NoMinor h G where
  minor _ _ _ _ hG hH h' := hG (isMinor_trans h' hH)
  proper := ⟨h, ⊤, fun H => H (isMinor_of_injective id Function.injective_id fun _ _ h => h)⟩

/-- The theorem with a natural number `c`, as in the question. -/
theorem pathwidth_four_blowups_nat {𝒢 : ∀ n : ℕ, SimpleGraph (Fin n) → Prop}
    (h𝒢 : IsProperMinorClosed 𝒢) :
    ∃ k c : ℕ, k = 4 ∧ ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 𝒢 n G →
      ∃ (q : ℕ) (H : SimpleGraph (Fin q)) (m : ℕ),
        TreePartitionsPathwidth.pathwidth H ≤ k ∧ (m : ℝ) ≤ c * √n ∧
          G.IsContained (NearestNeighbourProducts.strongProduct H (⊤ : SimpleGraph (Fin m))) := by
  obtain ⟨c, hc⟩ := pathwidth_four_blowups h𝒢
  refine ⟨4, ⌈c⌉₊, rfl, fun n G hG => ?_⟩
  obtain ⟨q, H, m, h1, h2, h3⟩ := hc n G hG
  exact ⟨q, H, m, h1, h2.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil c) (Real.sqrt_nonneg _)), h3⟩

end PathwidthFourBlowups
