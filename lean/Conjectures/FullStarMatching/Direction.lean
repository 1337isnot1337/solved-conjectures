import Conjectures.FullStarMatching.Template

/-!
# Removing a uniform family of copies

If the total multiplicity is large and the numbers of doubles and part sizes are close to the
optimum of the linear program, then the frequently used noncenters carry an exact optimal
distribution with a small denominator. A corresponding family of copies can be removed without
changing the error term.
-/

namespace FullStarMatching

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] {s q : ℕ}

namespace Frame

variable {S : Sys (Fin s) ι} {c : Fin s → ι → Fin q} {Mk : Finset ι}

/-- Unmarked noncenters forming a triple with two centers miss a part. -/
theorem exists_letter (F : Frame S q c Mk) (L : Finset ι) (hL : ∀ i ∈ L, i ∉ Mk) (a d : Fin s) :
    ∃ j, ∀ i ∈ L, (S.D i).Adj a d → c a i ≠ j := by
  by_contra! hno
  choose y hyL hyS hyc using hno
  have hinj : Function.Injective fun j => (Sum.inr (y j) : Fin s ⊕ ι) := by
    intro i j h
    have h' : y i = y j := Sum.inr_injective h
    rw [← hyc i, ← hyc j, h']
  refine F.free.1 a (insert (.inl d) (univ.image fun j => (Sum.inr (y j) : Fin s ⊕ ι))) ⟨?_, ?_⟩
  · intro u hu v hv huv
    simp only [coe_insert, coe_image, coe_univ, Set.image_univ, Set.mem_insert_iff,
      Set.mem_range] at hu hv
    rcases hu with rfl | ⟨i, rfl⟩ <;> rcases hv with rfl | ⟨j, rfl⟩
    · exact absurd rfl huv
    · exact hyS j
    · exact hyS i
    · refine F.full a _ _ (hL _ (hyL i)) ?_
      rw [hyc, hyc]; exact fun h => huv (by rw [h])
  · rw [card_insert_of_notMem (by simp), card_image_of_injective _ hinj]
    simp

/-- A noncenter with many copies carries a `K_q`-free graph on the centers. -/
theorem cliqueFree_of_large (F : Frame S q c Mk) (hq : 2 ≤ q) (x : ι → ℕ) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hdev : ∀ a j, |mg c x a j - mass x / q| ≤ Δ) {i : ι} (hi : i ∉ Mk) (hx : s * Δ < x i) :
    (S.D i).CliqueFree q := by
  intro K hK
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hKs : (K.card : ℝ) ≤ s := by
    have := card_le_univ K
    rw [Fintype.card_fin] at this; exact_mod_cast this
  obtain ⟨y, hy⟩ : ∃ y, ∀ b ∈ K, c b i ≠ c b y := by
    by_contra! hno
    have h1 : mass x + (q - 1) * x i ≤ ∑ b ∈ K, mg c x b (c b i) := by
      simp only [mg]
      rw [sum_comm, mass, ← sum_erase_add _ _ (mem_univ i), ← sum_erase_add univ
        (fun y => ∑ b ∈ K, if c b y = c b i then (x y : ℝ) else 0) (mem_univ i)]
      have h2 : ∑ b ∈ K, (if c b i = c b i then (x i : ℝ) else 0) = q * x i := by
        simp [hK.card_eq]
      have h3 : ∑ y ∈ univ.erase i, (x y : ℝ) ≤ ∑ y ∈ univ.erase i,
          ∑ b ∈ K, if c b y = c b i then (x y : ℝ) else 0 := by
        refine sum_le_sum fun y _ => ?_
        obtain ⟨b, hb, hbe⟩ := hno y
        refine le_trans (by simp [hbe]) (single_le_sum
          (f := fun b => if c b y = c b i then (x y : ℝ) else 0)
          (fun b _ => by split_ifs <;> positivity) hb)
      rw [h2]; linarith
    have h4 : ∑ b ∈ K, mg c x b (c b i) ≤ ∑ _b ∈ K, (mass x / q + Δ) :=
      sum_le_sum fun b _ => by have := (abs_le.1 (hdev b (c b i))).2; linarith
    rw [sum_const, nsmul_eq_mul, mul_add, hK.card_eq, mul_div_cancel₀ _ hq0.ne'] at h4
    rw [hK.card_eq] at hKs
    have h5 : (q : ℝ) * Δ ≤ s * Δ := mul_le_mul_of_nonneg_right hKs hΔ
    have h6 : (2 : ℝ) ≤ q := by exact_mod_cast hq
    have h7 : (0 : ℝ) ≤ x i := Nat.cast_nonneg _
    nlinarith
  refine F.free.2 i (insert (.inr y) (K.map ⟨Sum.inl, Sum.inl_injective⟩)) ⟨?_, ?_⟩
  · intro u hu v hv huv
    simp only [coe_insert, coe_map, Function.Embedding.coeFn_mk, Set.mem_insert_iff,
      Set.mem_image, mem_coe] at hu hv
    rcases hu with rfl | ⟨b, hb, rfl⟩ <;> rcases hv with rfl | ⟨e, he, rfl⟩
    · exact absurd rfl huv
    · exact F.full e i y hi (hy e he)
    · exact F.full b i y hi (hy b hb)
    · exact hK.isClique hb he (fun h => huv (by rw [h]))
  · rw [card_insert_of_notMem (by simp), card_map, hK.card_eq]

end Frame

/-- The bound for the denominators in (6). -/
def denBound (s q : ℕ) : ℕ := s ^ (1 + s * (q - 1))

theorem denBound_pos (hs : 1 ≤ s) : 1 ≤ denBound s q := Nat.one_le_pow _ _ hs

/-- Two values with small denominators that are close are ordered. -/
theorem le_of_close {ρ v : ℝ} {q g g' G G' : ℕ} (hq : 1 ≤ q) (hg : 1 ≤ g) (hg' : 1 ≤ g') (hG : g ≤ G)
    (hG' : g' ≤ G') (h1 : ∃ z : ℤ, (q * g : ℝ) * ρ = z) (h2 : ∃ z : ℤ, (q * g' : ℝ) * v = z)
    (h : ρ - v < 1 / (q * G * G')) : ρ ≤ v := by
  obtain ⟨z1, h1⟩ := h1
  obtain ⟨z2, h2⟩ := h2
  by_contra hlt
  rw [not_le] at hlt
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hg0 : (0 : ℝ) < g := by exact_mod_cast hg
  have hg0' : (0 : ℝ) < g' := by exact_mod_cast hg'
  have e : (q * g * g' : ℝ) * (ρ - v) = ((z1 * g' - z2 * g : ℤ) : ℝ) := by
    push_cast; rw [← h1, ← h2]; ring
  have h3 : (0 : ℝ) < ((z1 * g' - z2 * g : ℤ) : ℝ) := by
    rw [← e]; have := sub_pos.2 hlt; positivity
  have h4 : (1 : ℝ) ≤ ((z1 * g' - z2 * g : ℤ) : ℝ) := by
    have : (0 : ℤ) < z1 * g' - z2 * g := by exact_mod_cast h3
    exact_mod_cast this
  rw [← e] at h4
  have h5 : (q * g * g' : ℝ) ≤ q * G * G' := by
    have : q * g * g' ≤ q * G * G' := by gcongr
    exact_mod_cast this
  have h6 : (0 : ℝ) < q * G * G' := lt_of_lt_of_le (by positivity) h5
  rw [lt_div_iff₀ h6] at h
  have := mul_le_mul_of_nonneg_right h5 (sub_pos.2 hlt).le
  linarith

/-- Columns of words together with slack columns. -/
def slackCol (w : ι → Word s q) : ι ⊕ (Fin s × Fin q) → Fin s × Fin q → ℤ
  | .inl i, r => col (w i) r
  | .inr r', r => if r' = r then 1 else 0

theorem sum_slackCol (w : ι → Word s q) (u : ι ⊕ (Fin s × Fin q) → ℝ) (r : Fin s × Fin q) :
    ∑ k, u k * (slackCol w k r : ℝ) = ∑ i, u (.inl i) * (col (w i) r : ℝ) + u (.inr r) := by
  rw [Fintype.sum_sum_type]
  simp [slackCol]

/-- Linear programming on the noncenters in `L`, with slack. -/
theorem exists_exact (hs : 1 ≤ s) (hq : 2 ≤ q) (b : Fin s → Fin s → Fin q) (w : ι → Word s q)
    (T : ι → SimpleGraph (Fin s)) (z : ι → ℝ) (hz : ∀ i, 0 ≤ z i)
    (hT : ∀ i, z i ≠ 0 → Allowed b (w i) (T i))
    (hm : ∀ r, ∑ i, z i * (col (w i) r : ℝ) ≤ 1 / q)
    (hobj : rho s q - 1 / (q * denBound s q * (s ^ (s * q) : ℕ)) <
      ∑ i, z i * ne (T i) - ∑ r, (1 / q - ∑ i, z i * (col (w i) r : ℝ))) :
    ∃ (y : ι → ℕ) (g : ℕ), 1 ≤ g ∧ g ≤ denBound s q ∧ (∀ i, z i = 0 → y i = 0) ∧
      (∀ r, ∑ i, (y i : ℝ) * (col (w i) r : ℝ) = g) ∧
      ∑ i, (y i : ℝ) * ne (T i) = rho s q * (q * g) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  let x0 : ι ⊕ (Fin s × Fin q) → ℝ := Sum.elim z fun r => 1 / q - ∑ i, z i * (col (w i) r : ℝ)
  let ψ : ι ⊕ (Fin s × Fin q) → ℝ := Sum.elim (fun i => (ne (T i) : ℝ)) fun _ => -1
  have hx0 : ∀ k, 0 ≤ x0 k := by
    rintro (i | r)
    · exact hz i
    · exact sub_nonneg.2 (hm r)
  have hpos : ∀ y : ι ⊕ (Fin s × Fin q) → ℝ, (∀ k, 0 ≤ y k) →
      (∀ r, ∑ k, y k * (slackCol w k r : ℝ) = 0) → y = 0 := by
    intro y hy h
    simp only [sum_slackCol] at h
    have h1 : ∀ r, 0 ≤ ∑ i, y (.inl i) * (col (w i) r : ℝ) := fun r =>
      sum_nonneg fun i _ => mul_nonneg (hy _) (by unfold col; split_ifs <;> simp)
    have h2 := word_pos hs w (fun i => y (.inl i)) (fun i => hy _) fun r => by
      have := h r; have := h1 r; have := hy (.inr r); linarith
    funext k
    rcases k with i | r
    · exact congrFun h2 i
    · have := h r; have := h1 r; have := hy (.inr r)
      change y (.inr r) = 0; linarith
  obtain ⟨u, h1, h2, h3, h4, h5⟩ := exists_vertex (fun k r => (slackCol w k r : ℝ)) hpos ψ x0 hx0
  have hmarg : ∀ r, ∑ k, u k * (slackCol w k r : ℝ) = 1 / q := by
    intro r; rw [h2, sum_slackCol]; simp [x0]
  -- the vertex is optimal
  have hcard : (univ.filter fun k => u k ≠ 0).card ≤ s * q := by
    have := card_support_le h5 (fun k r => (slackCol w k r : ℝ)) fun y hy => hy
    simpa using this
  obtain ⟨g', hg1, hg2, hg3⟩ := denominator (slackCol w) (S := s) hs (by
    rintro (i | r')
    · exact (col_sq (w i)).le
    · simp only [slackCol, ite_pow, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, sum_ite_eq, mem_univ, ite_true]
      exact_mod_cast hs) h5 (by omega : 1 ≤ q) hmarg
  have hobj1 : ∑ k, x0 k * ψ k = ∑ i, z i * ne (T i) -
      ∑ r, (1 / q - ∑ i, z i * (col (w i) r : ℝ)) := by
    rw [Fintype.sum_sum_type]
    simp only [x0, ψ, Sum.elim_inl, Sum.elim_inr, mul_neg, mul_one, sum_neg_distrib]
    ring
  have hobj2 : ∑ k, u k * ψ k = ∑ i, u (.inl i) * ne (T i) - ∑ r, u (.inr r) := by
    rw [Fintype.sum_sum_type]
    simp only [ψ, Sum.elim_inl, Sum.elim_inr, mul_neg, mul_one, sum_neg_distrib]
    ring
  have hge : rho s q ≤ ∑ k, u k * ψ k := by
    obtain ⟨b', p, gr, -, hr, hr1, hr2, hr3, -⟩ := exists_rho hs hq
    refine le_of_close (q := q) (g := gr) (g' := g') (G := denBound s q) (G' := s ^ (s * q))
      (by omega) hr1 hg1 hr2 (hg2.trans (Nat.pow_le_pow_right hs hcard)) ?_ ?_ ?_
    · choose f hf using hr3
      refine ⟨((∑ v, f v * gVal b' v : ℕ) : ℤ), ?_⟩
      rw [hr, mul_sum]; push_cast
      exact sum_congr rfl fun v _ => by rw [← hf]; ring
    · choose f hf using hg3
      refine ⟨∑ k, f k * Sum.elim (fun i => (ne (T i) : ℤ)) (fun _ => -1) k, ?_⟩
      rw [mul_sum]; push_cast
      refine sum_congr rfl fun k _ => ?_
      rw [← hf, mul_assoc]
      rcases k with i | r <;> simp [ψ, mul_assoc]
    · rw [hobj1] at h4; linarith
  have huL : ∀ i, u (.inl i) ≠ 0 → Allowed b (w i) (T i) := fun i hi =>
    hT i fun h => hi (h3 _ h)
  simp only [sum_slackCol] at hmarg
  have hle := family_le_rho hs hq b (fun i => u (.inl i)) (fun i => h1 _) w T huL
    (κ := 1 / q) (by positivity) (by
      intro a j
      rw [← sum_col w (fun i => u (.inl i)) (a, j)]
      have := hmarg (a, j); have := h1 (.inr (a, j)); linarith)
  rw [mul_one_div_cancel hq0.ne', mul_one] at hle
  rw [hobj2] at hge
  have hslack : ∑ r, u (.inr r) = 0 :=
    le_antisymm (by linarith) (sum_nonneg fun r _ => h1 _)
  have hslack0 : ∀ r, u (.inr r) = 0 := fun r =>
    (sum_eq_zero_iff_of_nonneg fun r _ => h1 (.inr r)).1 hslack r (mem_univ r)
  have hval : ∑ i, u (.inl i) * ne (T i) = rho s q := le_antisymm hle (by linarith)
  have hmarg' : ∀ r, ∑ i, u (.inl i) * (col (w i) r : ℝ) = 1 / q := fun r => by
    have := hmarg r; rwa [hslack0, add_zero] at this
  -- a small denominator for the exact distribution
  have hI : Indep (fun i r => (col (w i) r : ℝ)) fun i => u (.inl i) := by
    intro y hy hy0
    have := h5 (Sum.elim y fun _ => 0) (by
      rintro (i | r) h
      · exact hy i h
      · rfl) (fun r => by rw [sum_slackCol]; simpa using hy0 r)
    funext i
    exact congrFun this (.inl i)
  obtain ⟨g, k1, k2, k3⟩ := denominator (fun i r => col (w i) r) (S := s) hs
    (fun i => (col_sq (w i)).le) hI (by omega : 1 ≤ q) hmarg'
  have k3' : ∀ i, ∃ f : ℕ, (f : ℝ) = q * g * u (.inl i) := by
    intro i
    obtain ⟨f, hf⟩ := k3 i
    have : 0 ≤ (f : ℝ) := by rw [← hf]; exact mul_nonneg (by positivity) (h1 _)
    have h0 : 0 ≤ f := by exact_mod_cast this
    refine ⟨f.toNat, ?_⟩
    rw [hf]; exact_mod_cast Int.toNat_of_nonneg h0
  choose y hy using k3'
  refine ⟨y, g, k1, k2.trans (Nat.pow_le_pow_right hs (card_word_support_le (by omega) w hI)),
    fun i hi => ?_, fun r => ?_, ?_⟩
  · have : u (.inl i) = 0 := h3 (.inl i) hi
    have h := hy i
    rw [this, mul_zero] at h; exact_mod_cast h
  · simp only [hy, mul_assoc]
    rw [← mul_sum, ← mul_sum, hmarg']; field_simp
  · simp only [hy, mul_assoc]
    rw [← mul_sum, ← mul_sum, hval]; ring

theorem mg_eq_sum_col (c : Fin s → ι → Fin q) (x : ι → ℕ) (r : Fin s × Fin q) :
    ∑ i, (x i : ℝ) * (col (fun a => c a i) r : ℝ) = mg c x r.1 r.2 := by
  rw [mg]
  exact sum_congr rfl fun i _ => by unfold col; split_ifs <;> simp

/-- The total loss allowed when passing to the frequently used noncenters. -/
noncomputable def lossBound (s q : ℕ) (Δ c₁ σ : ℝ) : ℝ :=
  rho s q * (q * Δ) + c₁ + σ * s ^ 2 + s * q * (2 * Δ + σ)

/-- A uniform optimal family of copies can be removed from any nearly optimal large blow-up. -/
theorem Frame.exists_direction (hs : 1 ≤ s) (hq : 2 ≤ q) {S : Sys (Fin s) ι}
    {c : Fin s → ι → Fin q} {Mk : Finset ι} (F : Frame S q c Mk) (x : ι → ℕ)
    (hMk : ∀ i ∈ Mk, x i = 1) {Δ c₁ σ : ℝ} (hΔ : 0 ≤ Δ) (hc₁ : 0 ≤ c₁)
    (hdev : ∀ a j, |mg c x a j - mass x / q| ≤ Δ) (hdbl : rho s q * mass x - c₁ ≤ S.wd x)
    {K : ℕ} (hKG : denBound s q ≤ K) (hKΔ : s * Δ < K)
    (hσ : (Mk.card : ℝ) + (used Mk x).card * K ≤ σ)
    (hmass : lossBound s q Δ c₁ σ * (q * denBound s q * (s ^ (s * q) : ℕ)) < mass x) :
    ∃ (y : ι → ℕ) (g : ℕ), 1 ≤ g ∧ g ≤ denBound s q ∧ (∀ i, y i ≤ x i) ∧ (∀ i ∈ Mk, y i = 0) ∧
      (∀ a j, mg c y a j = g) ∧ S.wd y = rho s q * (q * g) ∧
      ∀ i, y i ≠ 0 → (S.D i).CliqueFree q := by
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hρ := rho_nonneg hs hq
  have hσ0 : 0 ≤ σ := le_trans (by positivity) hσ
  have hA : 0 ≤ lossBound s q Δ c₁ σ := by unfold lossBound; positivity
  have hD : (0 : ℝ) < q * denBound s q * (s ^ (s * q) : ℕ) := by
    have := denBound_pos (q := q) hs
    have h2 : 0 < s ^ (s * q) := by positivity
    positivity
  have hmass0 : 0 < mass x := lt_of_le_of_lt (mul_nonneg hA hD.le) hmass
  let L : Finset ι := univ.filter fun i => i ∉ Mk ∧ K ≤ x i
  have hLM : ∀ i ∈ L, i ∉ Mk := fun i hi => (mem_filter.1 hi).2.1
  have hLK : ∀ i ∈ L, K ≤ x i := fun i hi => (mem_filter.1 hi).2.2
  choose b hb using F.exists_letter L hLM
  have hall : ∀ i ∈ L, Allowed b (fun a => c a i) (S.D i) := by
    intro i hi
    refine ⟨fun a d h => ⟨h.ne, hb a d i hi h, hb d a i hi h.symm⟩, ?_⟩
    refine F.cliqueFree_of_large hq x hΔ hdev (hLM i hi) (hKΔ.trans_le ?_)
    exact_mod_cast hLK i hi
  let z : ι → ℕ := fun i => if i ∈ L then x i else 0
  have hzx : ∀ i, z i ≤ x i := fun i => by simp only [z]; split_ifs <;> omega
  have hrest : ∑ i, ((x i : ℝ) - z i) ≤ σ := by
    refine le_trans ?_ hσ
    have e : (Mk.card : ℝ) + (used Mk x).card * K =
        ∑ i, ((if i ∈ Mk then (1 : ℝ) else 0) + (if i ∈ used Mk x then (K : ℝ) else 0)) := by
      rw [sum_add_distrib]; simp
    rw [e]
    refine sum_le_sum fun i _ => ?_
    by_cases h1 : i ∈ Mk
    · have h2 : i ∉ L := fun h => hLM i h h1
      have h3 : i ∉ used Mk x := fun h => (mem_filter.1 h).2.1 h1
      simp [z, h1, h2, h3, hMk i h1]
    · by_cases h2 : i ∈ L
      · simp only [z, h1, h2, ite_true, ite_false, sub_self, zero_add]
        split_ifs <;> positivity
      · have h3 : x i < K := by
          by_contra h; exact h2 (mem_filter.2 ⟨mem_univ _, h1, not_lt.1 h⟩)
        have h3' : (x i : ℝ) ≤ K := by exact_mod_cast h3.le
        by_cases h4 : x i = 0
        · simp only [z, h1, h2, h4, ite_false, Nat.cast_zero, sub_self, zero_add]
          split_ifs <;> positivity
        · have h5 : i ∈ used Mk x := mem_filter.2 ⟨mem_univ _, h1, h4⟩
          simpa [z, h1, h2, h5] using h3'
  have hsub : ∀ i, (0 : ℝ) ≤ (x i : ℝ) - z i := fun i => sub_nonneg.2 (by exact_mod_cast hzx i)
  have hmgz : ∀ a j, mg c z a j ≤ mg c x a j ∧ mg c x a j - σ ≤ mg c z a j := by
    intro a j
    have e : mg c x a j - mg c z a j = ∑ i, if c a i = j then ((x i : ℝ) - z i) else 0 := by
      rw [mg, mg, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by split_ifs <;> simp
    have h1 : 0 ≤ mg c x a j - mg c z a j := by
      rw [e]; exact sum_nonneg fun i _ => by split_ifs; exacts [hsub i, le_rfl]
    have h2 : mg c x a j - mg c z a j ≤ σ := by
      rw [e]; refine le_trans (sum_le_sum fun i _ => ?_) hrest
      split_ifs; exacts [le_rfl, hsub i]
    exact ⟨by linarith, by linarith⟩
  have hwdz : S.wd x - σ * s ^ 2 ≤ S.wd z := by
    have e : S.wd x - S.wd z = ∑ i, ((x i : ℝ) - z i) * ne (S.D i) := by
      rw [Sys.wd, Sys.wd, ← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
    have h1 : ∑ i, ((x i : ℝ) - z i) * ne (S.D i) ≤ ∑ i, ((x i : ℝ) - z i) * s ^ 2 := by
      refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hsub i)
      have := ne_le_half (S.D i); nlinarith
    rw [← sum_mul] at h1
    have h2 := mul_le_mul_of_nonneg_right hrest (by positivity : (0 : ℝ) ≤ s ^ 2)
    linarith
  set M : ℝ := mass x + q * Δ with hM
  have hM0 : 0 < M := by positivity
  have hMm : mass x ≤ M := by rw [hM]; linarith [mul_nonneg hq0.le hΔ]
  have hMq : M / q = mass x / q + Δ := by rw [hM]; field_simp
  have hzm : ∀ r : Fin s × Fin q, ∑ i, (z i : ℝ) / M * (col (fun a => c a i) r : ℝ) =
      mg c z r.1 r.2 / M := by
    intro r
    rw [← mg_eq_sum_col, sum_div]; exact sum_congr rfl fun i _ => by ring
  obtain ⟨y, g, h1, h2, h3, h4, h5⟩ := exists_exact hs hq b (fun i a => c a i) S.D
    (fun i => (z i : ℝ) / M) (fun i => by positivity) (fun i hi => hall i (by
      by_contra h; exact hi (by simp [z, h]))) (fun r => by
      rw [hzm, div_le_div_iff₀ hM0 hq0]
      have h1 := (hmgz r.1 r.2).1
      have h2 := (abs_le.1 (hdev r.1 r.2)).2
      have h3 : mg c z r.1 r.2 ≤ M / q := by rw [hMq]; linarith
      rw [le_div_iff₀ hq0] at h3; linarith) (by
      simp only [hzm]
      have e1 : ∑ i, (z i : ℝ) / M * ne (S.D i) = S.wd z / M := by
        rw [Sys.wd, sum_div]; exact sum_congr rfl fun i _ => by ring
      have e2 : ∑ r : Fin s × Fin q, (1 / (q : ℝ) - mg c z r.1 r.2 / M) ≤
          s * q * (2 * Δ + σ) / M := by
        have h1 : ∀ r : Fin s × Fin q, 1 / (q : ℝ) - mg c z r.1 r.2 / M ≤ (2 * Δ + σ) / M := by
          intro r
          have h2 := (hmgz r.1 r.2).2
          have h3 := (abs_le.1 (hdev r.1 r.2)).1
          have h4 : 1 / (q : ℝ) = M / q / M := by field_simp
          rw [h4, ← sub_div, hMq]
          exact div_le_div_of_nonneg_right (by linarith) hM0.le
        refine (sum_le_sum fun r _ => h1 r).trans (le_of_eq ?_)
        rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast; ring
      rw [e1]
      have h3 : rho s q - lossBound s q Δ c₁ σ / M ≤ S.wd z / M - s * q * (2 * Δ + σ) / M := by
        rw [← sub_div, le_div_iff₀ hM0, sub_mul, div_mul_cancel₀ _ hM0.ne', hM]
        unfold lossBound; linarith
      have h4 : lossBound s q Δ c₁ σ / M < 1 / (q * denBound s q * (s ^ (s * q) : ℕ)) := by
        rw [div_lt_div_iff₀ hM0 hD]; linarith
      linarith)
  have hy : ∀ i, y i ≠ 0 → i ∈ L := fun i hi => by
    by_contra h; exact hi (h3 i (by simp [z, h]))
  have hmgy : ∀ a j, mg c y a j = g := fun a j => by rw [← mg_eq_sum_col c y (a, j)]; exact h4 _
  refine ⟨y, g, h1, h2, fun i => ?_, fun i hi => ?_, hmgy, h5,
    fun i hi => (hall i (hy i hi)).2⟩
  · by_cases hi : y i = 0
    · omega
    · have k1 := le_mg c y ⟨0, hs⟩ i
      rw [hmgy] at k1
      have k2 : y i ≤ g := by exact_mod_cast k1
      exact k2.trans (h2.trans (hKG.trans (hLK i (hy i hi))))
  · by_contra h; exact hLM i (hy i h) hi

end FullStarMatching
