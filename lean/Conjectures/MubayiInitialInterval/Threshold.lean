import Conjectures.MubayiInitialInterval.Transfer
import Conjectures.GtzExpansionMatching.Extremal

/-!
# The first possible positive Turán density

By Erdős's theorem on complete partite hypergraphs, a positive Turán density of a family of
`r`-graphs is at least `α_r = r! / r^r`.
-/

open Finset Filter Topology

namespace MubayiInitialInterval

/-- The complete `r`-partite `r`-graph with classes of size `m`. -/
def partiteK (r m : ℕ) : Finset (Finset (Fin r × Fin m)) :=
  (univ : Finset (Fin r → Fin m)).image fun f => univ.image fun i => (i, f i)

theorem pair_inj {r m : ℕ} (f : Fin r → Fin m) : Function.Injective fun i => (i, f i) :=
  fun _ _ h => congrArg Prod.fst h

theorem partiteK_unif (r m : ℕ) : Unif r (partiteK r m) := by
  intro e he
  obtain ⟨f, -, rfl⟩ := mem_image.1 he
  rw [card_image_of_injective _ (pair_inj f), card_univ, Fintype.card_fin]

theorem partiteK_card (r m : ℕ) : (partiteK r m).card = m ^ r := by
  unfold partiteK
  rw [card_image_of_injective, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  intro f g h
  funext i
  have h1 : (i, f i) ∈ univ.image fun i => (i, g i) := by
    have h' : (univ.image fun i => (i, f i)) = univ.image fun i => (i, g i) := h
    rw [← h']; exact mem_image_of_mem _ (mem_univ i)
  obtain ⟨j, -, hj⟩ := mem_image.1 h1
  simp only [Prod.mk.injEq] at hj
  obtain ⟨rfl, h2⟩ := hj
  exact h2.symm

theorem Contains.trans {A B C : Type*} {H : Finset (Finset A)} {F : Finset (Finset B)}
    {G : Finset (Finset C)} (h1 : Contains H F) (h2 : Contains F G) : Contains H G := by
  obtain ⟨f, hf⟩ := h1
  obtain ⟨g, hg⟩ := h2
  exact ⟨f.trans g, fun e he => by rw [← Finset.map_map]; exact hg _ (hf e he)⟩

/-- A dense `r`-graph on many vertices contains the complete `r`-partite `r`-graph. -/
theorem contains_partite {r : ℕ} {x : ℝ} (hx : 0 < x) (m : ℕ) : ∀ᶠ n : ℕ in atTop,
    ∀ F : Finset (Finset (Fin n)), Unif r F → x * (n.choose r : ℝ) ≤ F.card →
      Contains (partiteK r (m + 1)) F := by
  have hf0 : (0:ℝ) < r.factorial := by exact_mod_cast r.factorial_pos
  obtain ⟨N0, hN0⟩ := GtzExpansionMatching.erdos_box (m + 1) r (x / (2 * r.factorial))
    (by positivity)
  filter_upwards [(choose_ratio r).eventually_lt_const
    (show (r.factorial : ℝ) < 2 * r.factorial by linarith), eventually_ge_atTop r,
    eventually_ge_atTop N0] with n h1 h2 h3 F hF hc
  classical
  have hC : (0:ℝ) < n.choose r := by exact_mod_cast Nat.choose_pos h2
  rw [div_lt_iff₀ hC] at h1
  let E : Finset (Fin r → Fin n) := univ.filter fun f => Function.Injective f ∧ univ.image f ∈ F
  have hE : F.card ≤ E.card := by
    refine card_le_card_of_surjOn (fun f => univ.image f) fun e he => ?_
    have hk : Fintype.card e = r := by rw [Fintype.card_coe]; exact hF e he
    let φ := Fintype.equivFinOfCardEq hk
    have hi : univ.image (fun i => (φ.symm i : Fin n)) = e := by
      ext v; constructor
      · intro hv; obtain ⟨i, -, rfl⟩ := mem_image.1 hv; exact (φ.symm i).2
      · intro hv; exact mem_image.2 ⟨φ ⟨v, hv⟩, mem_univ _, by simp⟩
    refine ⟨fun i => φ.symm i, ?_, hi⟩
    simp only [E, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    exact ⟨Subtype.val_injective.comp φ.symm.injective, by rw [hi]; exact he⟩
  obtain ⟨W, hW, hWE⟩ := hN0 (Fin n) (by simpa using h3) E (by
    rw [Fintype.card_fin]
    have h4 : x / (2 * r.factorial) * (n:ℝ) ^ r ≤ x * n.choose r := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left h1.le hx.le
      linarith
    exact h4.trans (hc.trans (by exact_mod_cast hE)))
  let ψ : ∀ i, Fin (m + 1) ≃ W i := fun i => (Fintype.equivFinOfCardEq (by simp [hW])).symm
  have hdis : ∀ i j (a b : Fin (m + 1)), (ψ i a : Fin n) = ψ j b → i = j := by
    intro i j a b hab
    by_contra hij
    have h4 := (mem_filter.1 (hWE (fun k => if k = i then ψ i a else if k = j then ψ j b else ψ k 0)
      fun k => by split_ifs with h5 h6
                  · subst h5; exact (ψ k a).2
                  · subst h6; exact (ψ k b).2
                  · exact (ψ k 0).2)).2.1
    refine hij (h4 ?_)
    simp [Ne.symm hij, hab]
  refine ⟨⟨fun p => ψ p.1 p.2, ?_⟩, fun e he => ?_⟩
  · rintro ⟨i, a⟩ ⟨j, b⟩ h
    obtain rfl := hdis i j a b h
    exact congrArg (Prod.mk i) ((ψ i).injective (Subtype.ext h))
  · obtain ⟨f, -, rfl⟩ := mem_image.1 he
    have h4 := (mem_filter.1 (hWE (fun i => ψ i (f i)) fun i => (ψ i (f i)).2)).2.2
    rw [map_eq_image, image_image]
    exact h4

/-- **The first possible positive Turán density** (Erdős): a positive Turán density of a family
of `r`-graphs is at least `α_r`. -/
theorem alpha_le_of_isTuranDensity {r : ℕ} (hr : 0 < r) {x : ℝ} (h : IsTuranDensity r x)
    (hx : 0 < x) : alpha r ≤ x := by
  classical
  obtain ⟨𝓕, -, hl⟩ := h
  -- no member of the family is contained in a complete partite graph
  have key : ∀ m, ∀ H ∈ 𝓕, ¬ Contains H.2 (partiteK r (m + 1)) := by
    intro m H hH hc
    obtain ⟨n, ⟨h1, h2⟩, h3⟩ := ((contains_partite (r := r) (half_pos hx) m).and
      (hl.eventually_const_lt (half_lt_self hx))).and (eventually_ge_atTop r) |>.exists
    have hC : (0:ℝ) < n.choose r := by exact_mod_cast Nat.choose_pos h3
    rw [lt_div_iff₀ hC] at h2
    have h0 : 0 < ex r 𝓕 n := by
      have : (0:ℝ) < ex r 𝓕 n := lt_trans (by positivity) h2
      exact_mod_cast this
    have hne : (univ.filter (fun F : Finset (Finset (Fin n)) => IsFree r 𝓕 F)).Nonempty := by
      by_contra hcon
      refine h0.ne' (Nat.eq_zero_of_le_zero ?_)
      unfold ex
      refine Finset.sup_le fun F hF => absurd ⟨F, ?_⟩ hcon
      convert hF
    obtain ⟨F, hF, hFe⟩ := exists_mem_eq_sup _ hne card
    have hF' := (mem_filter.1 hF).2
    have h4 : ex r 𝓕 n = F.card := by unfold ex; convert hFe
    exact hF'.2 H hH (hc.trans (h1 F hF'.1 (by rw [← h4]; exact h2.le)))
  -- the balanced complete partite graphs are therefore admissible
  have low : ∀ m : ℕ, (m + 1) ^ r ≤ ex r 𝓕 (r * (m + 1)) := by
    intro m
    let φ : Fin r × Fin (m + 1) ≃ Fin (r * (m + 1)) := finProdFinEquiv
    let G := (partiteK r (m + 1)).map (mapEmbedding φ.toEmbedding).toEmbedding
    have hG : IsFree r 𝓕 G := by
      refine ⟨fun e he => ?_, fun H hH hc => key m H hH (hc.trans ⟨φ.symm.toEmbedding, ?_⟩)⟩
      · obtain ⟨e', he', rfl⟩ := mem_map.1 he
        simpa using partiteK_unif r (m + 1) e' he'
      · intro e he
        obtain ⟨e', he', rfl⟩ := mem_map.1 he
        simpa [mapEmbedding_apply, Finset.map_map] using he'
    have : G.card = (m + 1) ^ r := by rw [card_map, partiteK_card]
    rw [← this]
    unfold ex
    exact le_sup (f := card) (mem_filter.2 ⟨mem_univ _, hG⟩)
  have hsub : Tendsto (fun m : ℕ => r * (m + 1)) atTop atTop :=
    (tendsto_add_atTop_nat 1).const_mul_atTop' hr
  have l1 := hl.comp hsub
  have l2 := ((choose_ratio r).comp hsub).div_const ((r:ℝ) ^ r)
  refine le_of_tendsto_of_tendsto l2 l1 (Eventually.of_forall fun m => ?_)
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  simp only [Function.comp_apply]
  have e : ((r * (m + 1) : ℕ) : ℝ) ^ r / ((r * (m + 1)).choose r : ℝ) / (r:ℝ) ^ r
      = ((m + 1 : ℕ) : ℝ) ^ r / ((r * (m + 1)).choose r : ℝ) := by
    push_cast; rw [mul_pow]; field_simp
  rw [e]
  gcongr
  exact_mod_cast low m

end MubayiInitialInterval
