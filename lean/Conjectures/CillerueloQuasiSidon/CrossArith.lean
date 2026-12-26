import Conjectures.CillerueloQuasiSidon.CrossDecode
import Conjectures.CillerueloQuasiSidon.WordDecoding

/-!
# Arithmetic choices at a stage boundary: input enumeration, shifts and transition values (roles.md, joins.md)

* `halfWords`, `exists_input_enum`: the words of the second half of the levels of a stage of width
  `W` are listed injectively as `(wordE k, idxE k)`, `k < n`, with indices `< X`, every pair of a
  word and an index occurring, the words nondecreasing.
* `levelWords`, `levelWords_card_le`, `levelWords_subset`, `log_of_isLevel`: the words of one
  level.
* `exists_shifts_tau`: for the old labels, random shifts `shift i w < T` together with an
  enumeration of the new-level inputs and transition values `τ ∈ [1/4, 1/2]` with the pairwise
  separation required by `cross_inj` (`hτsep`), obtained from `exists_shifts` and
  `exists_tau_of_neighbors` under the probability condition
  `4 X |D_ℓ| 2^W ≤ 10 Q_ℓ`.
-/

open Finset
open scoped Classical

namespace CillerueloQuasiSidon

/-- The words of the second half of the levels of a stage of width `W`. -/
noncomputable def halfWords (W : ℕ) : Finset ℕ :=
  (range (4 ^ W)).filter fun w => ∃ m, (W + 1) / 2 ≤ m ∧ m < W ∧ IsLevel m w

lemma mem_halfWords {W w : ℕ} : w ∈ halfWords W ↔ ∃ m, (W + 1) / 2 ≤ m ∧ m < W ∧ IsLevel m w := by
  unfold halfWords
  simp only [mem_filter, mem_range]
  constructor
  · exact fun h => h.2
  · rintro ⟨m, h1, h2, h3⟩
    refine ⟨?_, m, h1, h2, h3⟩
    have : 4 ^ (m + 1) ≤ 4 ^ W := Nat.pow_le_pow_right (by norm_num) h2
    rw [pow_succ] at this
    have := h3.2
    omega

/-- **Enumeration of the inputs of a change of stage.** The pairs `(w, x)` with `w` of a level in
the second half `[⌈W/2⌉, W)` and `x < X` are listed as `(wordE k, idxE k)`, `k < n`, without
repetition and with nondecreasing words (hence nondecreasing levels). -/
lemma exists_input_enum (W X : ℕ) :
    ∃ (n : ℕ) (wordE idxE : ℕ → ℕ),
      (∀ k < n, wordE k ∈ halfWords W) ∧ (∀ k < n, idxE k < X) ∧
      (∀ k < n, ∀ k' < n, wordE k = wordE k' → idxE k = idxE k' → k = k') ∧
      (∀ w ∈ halfWords W, ∀ x < X, ∃ k < n, wordE k = w ∧ idxE k = x) ∧
      (∀ k k', k < k' → k' < n → wordE k ≤ wordE k') := by
  by_cases hX : X = 0
  · subst hX
    exact ⟨0, fun _ => 0, fun _ => 0, by simp, by simp, by simp, by simp, by simp⟩
  have hX0 : 0 < X := Nat.pos_of_ne_zero hX
  set keys : Finset ℕ := (halfWords W ×ˢ range X).image fun p => p.1 * X + p.2 with hkeys
  set n := keys.card with hn
  set emb := keys.orderEmbOfFin (rfl : keys.card = n) with hemb
  set key : ℕ → ℕ := fun k => if h : k < n then emb ⟨k, h⟩ else 0 with hkey
  have hkey_eq : ∀ k (hk : k < n), key k = emb ⟨k, hk⟩ := by
    intro k hk; simp [hkey, hk]
  have hkeyk : ∀ k < n, key k ∈ keys := by
    intro k hk
    rw [hkey_eq k hk]
    exact keys.orderEmbOfFin_mem rfl _
  have hdecomp : ∀ w x, x < X → (w * X + x) / X = w ∧ (w * X + x) % X = x := by
    intro w x hx
    constructor
    · rw [add_comm, Nat.add_mul_div_right _ _ hX0, Nat.div_eq_of_lt hx, zero_add]
    · rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx]
  have hmem : ∀ k < n, ∃ w ∈ halfWords W, ∃ x < X, key k = w * X + x := by
    intro k hk
    obtain ⟨p, hp, hpk⟩ := mem_image.1 (hkeyk k hk)
    obtain ⟨hp1, hp2⟩ := mem_product.1 hp
    exact ⟨p.1, hp1, p.2, mem_range.1 hp2, hpk.symm⟩
  refine ⟨n, fun k => key k / X, fun k => key k % X, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    obtain ⟨w, hw, x, hx, he⟩ := hmem k hk
    show key k / X ∈ halfWords W
    rw [he, (hdecomp w x hx).1]; exact hw
  · intro k hk
    exact Nat.mod_lt _ hX0
  · intro k hk k' hk' h1 h2
    have : key k = key k' := by
      rw [← Nat.div_add_mod (key k) X, ← Nat.div_add_mod (key k') X]
      simp only at h1 h2
      rw [h1, h2]
    rw [hkey_eq k hk, hkey_eq k' hk'] at this
    have := emb.injective this
    simpa using this
  · intro w hw x hx
    have hmk : w * X + x ∈ keys := mem_image.2 ⟨(w, x), mem_product.2 ⟨hw, mem_range.2 hx⟩, rfl⟩
    have hr : w * X + x ∈ Set.range emb := by
      rw [hemb, keys.range_orderEmbOfFin rfl]; exact hmk
    obtain ⟨⟨k, hk⟩, hkk⟩ := hr
    refine ⟨k, hk, ?_, ?_⟩
    · have : key k = w * X + x := by rw [hkey_eq k hk]; exact hkk
      show key k / X = w
      rw [this]; exact (hdecomp w x hx).1
    · have : key k = w * X + x := by rw [hkey_eq k hk]; exact hkk
      show key k % X = x
      rw [this]; exact (hdecomp w x hx).2
  · intro k k' hkk hk'
    have hk : k < n := by omega
    have : key k < key k' := by
      rw [hkey_eq k hk, hkey_eq k' hk']
      exact emb.strictMono (by simpa using hkk)
    exact Nat.div_le_div_right this.le


/-- Words of level `m` below `4^W`. -/
noncomputable def levelWords (W m : ℕ) : Finset ℕ := (range (4 ^ W)).filter fun w => IsLevel m w

lemma levelWords_card_le {W m : ℕ} : (levelWords W m).card ≤ 4 ^ m := by
  have hsub : levelWords W m ⊆ Ico (4 ^ m) (4 ^ m + 4 ^ m) := by
    intro w hw
    unfold levelWords at hw
    obtain ⟨-, hw1, hw2⟩ := mem_filter.1 hw
    simp only [mem_Ico]
    omega
  calc (levelWords W m).card ≤ (Ico (4 ^ m) (4 ^ m + 4 ^ m)).card := card_le_card hsub
    _ = 4 ^ m := by simp

lemma levelWords_subset {W m : ℕ} (_hm : m < W) : levelWords W m ⊆ range (4 ^ W) :=
  filter_subset _ _

lemma log_of_isLevel {m w : ℕ} (h : IsLevel m w) : Nat.log 4 w = m := by
  refine Nat.log_eq_of_pow_le_of_lt_pow h.1 ?_
  rw [pow_succ]; have := h.2; omega

/-- **The shifts and the numbers `τ` of a change of stage** (joins.md, "Choosing shifts and
separating the old inputs"). Let the old steps `step i` (`i < nOld`) be invertible and separated
modulo every `Q_j = F₂ stepN j` (`j < nNew`), with the line sets `S j`. Then there are shifts
`shift i w < T` of the old labels, an enumeration `(wordE k, idxE k)`, `k < n`, of the inputs of the
second half of the levels, and numbers `τ i j k ∈ [1/4, 1/2]` such that any two distinct inputs with
conflicting observations have `|τ i j k - τ i j k'| > 10^{-8} 2^{-min(lev k, lev k')}`. The shifts
of an old label do not depend on the new label. -/
theorem exists_shifts_tau (W nOld nNew X A T F₂ Aq : ℕ) (step stepN : ℕ → ℕ) (S : ℕ → Finset ℤ)
    (hT : 0 < T) (hXA : X ≤ A) (hnew : nNew ≤ 4 ^ W)
    (hunit : ∀ i < nOld, ∀ j < nNew, IsUnit ((step i : ℕ) : ZMod (F₂ * stepN j)))
    (hsep : ∀ i < nOld, ∀ j < nNew,
      Separated (F₂ * stepN j) (step i) A (diffSet (diffSet (S j))))
    (hQ : ∀ j < nNew, 0 < F₂ * stepN j ∧ F₂ * stepN j ≤ T)
    (hXQ : ∀ j < nNew, X ≤ F₂ * stepN j)
    (hS : ∀ j < nNew, ∀ r ∈ S j, 0 ≤ r ∧ r < F₂ * stepN j)
    (hprob : ∀ j < nNew, 4 * X * (diffSet (S j)).card * 2 ^ W ≤ 10 * (F₂ * stepN j)) :
    ∃ (shift : ℕ → ℕ → ℕ) (n : ℕ) (wordE idxE levE : ℕ → ℕ) (τ : ℕ → ℕ → ℕ → ℝ),
      (∀ i < nOld, ∀ w, shift i w < T) ∧
      (∀ k < n, (W + 1) / 2 ≤ levE k ∧ levE k < W ∧ IsLevel (levE k) (wordE k)) ∧
      (∀ k < n, idxE k < X) ∧
      (∀ k < n, ∀ k' < n, wordE k = wordE k' → idxE k = idxE k' → k = k') ∧
      (∀ m, (W + 1) / 2 ≤ m → m < W → ∀ w, IsLevel m w → ∀ x < X,
        ∃ k < n, wordE k = w ∧ idxE k = x) ∧
      (∀ i < nOld, ∀ j < nNew, ∀ k < n, 1 / 4 ≤ τ i j k ∧ τ i j k ≤ 1 / 2) ∧
      (∀ i < nOld, ∀ j < nNew, ∀ k < n, ∀ k' < n, k ≠ k' →
        (∃ t ∈ S j, ∃ t' ∈ S j,
          obs (F₂ * stepN j) (step i) (fun w => ((Aq * w : ℕ) : ℤ)) (shift i) (wordE k) (idxE k) t =
          obs (F₂ * stepN j) (step i) (fun w => ((Aq * w : ℕ) : ℤ)) (shift i) (wordE k') (idxE k')
            t') →
        1 / 10 ^ 8 * (1 / 2 : ℝ) ^ min (levE k) (levE k') < |τ i j k - τ i j k'|) := by
  obtain ⟨n, wordE, idxE, hmem, hidx, hdist, hcomp, hmono⟩ := exists_input_enum W X
  set levE : ℕ → ℕ := fun k => Nat.log 4 (wordE k) with hlevE
  have hlev : ∀ k < n, (W + 1) / 2 ≤ levE k ∧ levE k < W ∧ IsLevel (levE k) (wordE k) := by
    intro k hk
    obtain ⟨m, h1, h2, h3⟩ := mem_halfWords.1 (hmem k hk)
    have : levE k = m := log_of_isLevel h3
    rw [this]; exact ⟨h1, h2, h3⟩
  -- the shifts
  set I : ℕ → Finset ℕ := levelWords W with hI
  have hshift : ∀ i, ∃ c : ℕ → ℕ, i < nOld → ((∀ w, c w < T) ∧ ∀ ℓ ∈ range nNew, ∀ w < 4 ^ W,
      ∀ m < W, (((I m).filter fun v => v ≠ w ∧ Neighbor (F₂ * stepN ℓ) (step i) X
          (diffSet (S ℓ)) (fun w => ((Aq * w : ℕ) : ℤ)) c w v).card : ℝ) ≤
        100 * ((4 : ℝ) ^ m / 2 ^ W + W)) := by
    intro i
    by_cases hi : i < nOld
    · obtain ⟨c, hc1, hc2⟩ := exists_shifts W T X (step i) (4 ^ W) hT
        (fun w => ((Aq * w : ℕ) : ℤ)) I (fun m hm => levelWords_subset hm)
        (fun m _ => levelWords_card_le) le_rfl (range nNew) (by simpa using hnew)
        (fun j => F₂ * stepN j) (fun j => diffSet (S j))
        (fun ℓ hℓ => hQ ℓ (mem_range.1 hℓ)) (fun ℓ hℓ => hprob ℓ (mem_range.1 hℓ))
      exact ⟨c, fun _ => ⟨hc1, hc2⟩⟩
    · exact ⟨fun _ => 0, fun h => absurd h hi⟩
  choose shift hshift' using hshift
  -- the numbers `τ`
  have hτ : ∀ i j, ∃ τ : ℕ → ℝ, i < nOld → j < nNew →
      ((∀ k < n, 1 / 4 ≤ τ k ∧ τ k ≤ 1 / 2) ∧ ∀ k < n, ∀ k' < n, k ≠ k' →
        (∃ t ∈ S j, ∃ t' ∈ S j,
          obs (F₂ * stepN j) (step i) (fun w => ((Aq * w : ℕ) : ℤ)) (shift i) (wordE k) (idxE k) t =
          obs (F₂ * stepN j) (step i) (fun w => ((Aq * w : ℕ) : ℤ)) (shift i) (wordE k') (idxE k')
            t') →
        1 / 10 ^ 8 * (1 / 2 : ℝ) ^ min (levE k) (levE k') < |τ k - τ k'|) := by
    intro i j
    by_cases hij : i < nOld ∧ j < nNew
    · obtain ⟨hi, hj⟩ := hij
      obtain ⟨-, hnb⟩ := hshift' i hi
      obtain ⟨τ, hτ1, hτ2⟩ := exists_tau_of_neighbors W n (F₂ * stepN j) (step i) A X (S j)
        (fun w => ((Aq * w : ℕ) : ℤ)) (shift i) I wordE idxE levE (hunit i hi j hj) (hsep i hi j hj)
        hXA (hXQ j hj) (hS j hj) (fun k hk => ⟨(hlev k hk).1, (hlev k hk).2.1⟩)
        (fun k k' hkk' hk' => by
          show Nat.log 4 (wordE k) ≤ Nat.log 4 (wordE k')
          exact Nat.log_mono_right (hmono k k' hkk' hk'))
        (fun k hk => by
          have h := hlev k hk
          simp only [hI, levelWords, mem_filter, mem_range]
          refine ⟨?_, h.2.2⟩
          obtain ⟨m, _, h2, h3⟩ := mem_halfWords.1 (hmem k hk)
          have : 4 ^ (m + 1) ≤ 4 ^ W := Nat.pow_le_pow_right (by norm_num) h2
          rw [pow_succ] at this
          have := h3.2
          omega)
        hidx hdist
        (fun k hk m hm => hnb j (mem_range.2 hj) (wordE k) (by
          obtain ⟨m', _, h2, h3⟩ := mem_halfWords.1 (hmem k hk)
          have : 4 ^ (m' + 1) ≤ 4 ^ W := Nat.pow_le_pow_right (by norm_num) h2
          rw [pow_succ] at this
          have := h3.2
          omega) m hm)
      exact ⟨τ, fun _ _ => ⟨hτ1, fun k hk k' hk' hne h => hτ2 k hk k' hk' hne h⟩⟩
    · exact ⟨fun _ => 0, fun hi hj => absurd ⟨hi, hj⟩ hij⟩
  choose τ hτ' using hτ
  refine ⟨shift, n, wordE, idxE, levE, τ, fun i hi => (hshift' i hi).1, hlev, hidx,
    hdist, ?_, ?_, ?_⟩
  · intro m hm1 hm2 w hw x hx
    exact hcomp w (mem_halfWords.2 ⟨m, hm1, hm2, hw⟩) x hx
  · intro i hi j hj k hk
    exact (hτ' i j hi hj).1 k hk
  · intro i hi j hj k hk k' hk' hne h
    exact (hτ' i j hi hj).2 k hk k' hk' hne h

end CillerueloQuasiSidon
