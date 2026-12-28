import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Conjectures.HollebenSkeletonQuestions.Symbolic

/-!
# The strong Lefschetz property for quasi-forests

Multiplication by the sum of the variables is written as an operator on functions on finite sets.
-/

namespace HollebenSkeletonQuestions

open Finset

variable {V : Type*} [DecidableEq V] {K : Type*} [Field K]

/-! ### The raising operator -/

/-- The operator `(U f)(σ) = ∑_{v ∈ σ} f(σ \ v)`: multiplication by the sum of all variables,
written in the basis of squarefree monomials. -/
def raise (V K : Type*) [DecidableEq V] [Field K] : Module.End K (Finset V → K) where
  toFun f σ := ∑ v ∈ σ, f (σ.erase v)
  map_add' f g := by funext σ; simp [sum_add_distrib]
  map_smul' c f := by funext σ; simp [mul_sum]

theorem raise_apply (f : Finset V → K) (σ : Finset V) :
    raise V K f σ = ∑ v ∈ σ, f (σ.erase v) := rfl

theorem raise_pow_succ (j : ℕ) (f : Finset V → K) :
    (raise V K ^ (j + 1)) f = raise V K ((raise V K ^ j) f) := by
  rw [pow_succ']; rfl

theorem raise_congr {f g : Finset V → K} {σ : Finset V} (h : ∀ τ ⊆ σ, f τ = g τ) :
    raise V K f σ = raise V K g σ :=
  sum_congr rfl fun v _ => h _ (erase_subset v σ)

theorem raise_pow_congr (j : ℕ) {f g : Finset V → K} {σ : Finset V}
    (h : ∀ τ ⊆ σ, f τ = g τ) : (raise V K ^ j) f σ = (raise V K ^ j) g σ := by
  induction j generalizing σ with
  | zero => exact h σ subset_rfl
  | succ j ih =>
    rw [raise_pow_succ, raise_pow_succ]
    exact raise_congr fun τ hτ => ih fun ρ hρ => h ρ (hρ.trans hτ)

theorem raise_pow_eq_zero (j : ℕ) {f : Finset V → K} {σ : Finset V} (h : ∀ τ ⊆ σ, f τ = 0) :
    (raise V K ^ j) f σ = 0 := by
  rw [raise_pow_congr j (g := 0) h, map_zero]; rfl

/-- The function `f` lives in degree `i`. -/
def InDegree (f : Finset V → K) (i : ℕ) : Prop := ∀ σ, f σ ≠ 0 → #σ = i

theorem InDegree.raise_pow {f : Finset V → K} {i : ℕ} (h : InDegree f i) (j : ℕ) :
    InDegree ((raise V K ^ j) f) (i + j) := by
  induction j with
  | zero => exact h
  | succ j ih =>
    intro σ hσ
    rw [raise_pow_succ, raise_apply] at hσ
    obtain ⟨v, hv, hne⟩ := exists_ne_zero_of_sum_ne_zero hσ
    have := ih _ hne
    rw [card_erase_of_mem hv] at this
    have : 0 < #σ := card_pos.mpr ⟨v, hv⟩
    omega

/-- The coefficient of `x_v`: the function `σ ↦ f(σ ∪ v)` on sets without `v`. -/
def link (v : V) (f : Finset V → K) (σ : Finset V) : K := if v ∈ σ then 0 else f (insert v σ)

theorem link_apply {v : V} {f : Finset V → K} {σ : Finset V} (h : v ∉ σ) :
    link v f σ = f (insert v σ) := ite_eq_right h

theorem link_card {v : V} {f : Finset V → K} {i : ℕ} (h : InDegree f i) {σ : Finset V}
    (hσ : link v f σ ≠ 0) : #σ + 1 = i := by
  by_cases hv : v ∈ σ
  · exact absurd (ite_eq_left hv) hσ
  · rw [link_apply hv] at hσ
    rw [← h _ hσ, card_insert_of_notMem hv]

theorem raise_insert {v : V} (f : Finset V → K) {σ : Finset V} (h : v ∉ σ) :
    raise V K f (insert v σ) = f σ + ∑ w ∈ σ, f (insert v (σ.erase w)) := by
  rw [raise_apply, sum_insert h, erase_insert h]
  congr 1
  refine sum_congr rfl fun w hw => ?_
  rw [erase_insert_of_ne]
  rintro rfl
  exact h hw

/-- The rule `(a + x_v b) (L + x_v)^j = a L^j + x_v (b L^j + j a L^(j-1))`. -/
theorem raise_pow_insert {v : V} (f : Finset V → K) (j : ℕ) {σ : Finset V} (h : v ∉ σ) :
    (raise V K ^ j) f (insert v σ) =
      (raise V K ^ j) (link v f) σ + j * (raise V K ^ (j - 1)) f σ := by
  induction j generalizing σ with
  | zero => simp [link_apply h]
  | succ j ih =>
    rw [raise_pow_succ, raise_insert _ h, sum_congr rfl fun w _ =>
      ih (σ := σ.erase w) fun hv => h (mem_of_mem_erase hv), sum_add_distrib, ← mul_sum,
      ← raise_apply, ← raise_apply, ← raise_pow_succ]
    rcases j with _ | j
    · simp; ring
    · rw [Nat.add_sub_cancel, Nat.add_sub_cancel, ← raise_pow_succ]
      push_cast; ring

/-! ### Boolean algebras -/

/-- The numbers `1, …, n` are invertible in `K`. -/
def InvertibleUpTo (K : Type*) [Field K] (n : ℕ) : Prop := ∀ a : ℕ, 0 < a → a ≤ n → (a : K) ≠ 0

theorem InvertibleUpTo.mono {n m : ℕ} (h : InvertibleUpTo K n) (hm : m ≤ n) :
    InvertibleUpTo K m := fun a h0 ha => h a h0 (ha.trans hm)

theorem boolean_injective (E : Finset V) (hK : InvertibleUpTo K #E) : ∀ (i j : ℕ)
    (f : Finset V → K), InDegree f i → 2 * i + j ≤ #E → (∀ σ ⊆ E, (raise V K ^ j) f σ = 0) →
      ∀ σ ⊆ E, f σ = 0 := by
  induction E using Finset.induction_on with
  | empty =>
    intro i j f _ hij h
    rw [card_empty] at hij
    obtain rfl : j = 0 := by omega
    exact h
  | insert v E hv ih =>
    have ih := ih (hK.mono (card_le_card (subset_insert v E)))
    rw [card_insert_of_notMem hv] at hK
    intro i j f hf hij h
    rcases j with _ | j
    · exact h
    rw [card_insert_of_notMem hv] at hij
    have hvE : ∀ {σ}, σ ⊆ E → v ∉ σ := fun hσ hvσ => hv (hσ hvσ)
    have hA : ∀ σ ⊆ E, (raise V K ^ (j + 1)) f σ = 0 := fun σ hσ =>
      h σ (hσ.trans (subset_insert v E))
    have hB : ∀ σ ⊆ E, (raise V K ^ (j + 1)) (link v f) σ = -((j + 1 : ℕ) : K) *
        (raise V K ^ j) f σ := fun σ hσ => by
      have := h _ (insert_subset_insert v hσ)
      rw [raise_pow_insert f _ (hvE hσ), Nat.add_sub_cancel] at this
      linear_combination this
    have hC : ∀ σ ⊆ E, link v f σ = 0 := by
      rcases i with _ | i
      · intro σ _
        by_contra hne
        have := link_card hf hne
        omega
      · refine ih i (j + 2) (link v f) (fun σ hσ => by have := link_card hf hσ; omega) (by omega)
          fun σ hσ => ?_
        rw [raise_pow_succ, raise_congr (g := (-((j + 1 : ℕ) : K)) • (raise V K ^ j) f)
          fun τ hτ => hB τ (hτ.trans hσ), map_smul, ← raise_pow_succ, Pi.smul_apply, hA σ hσ,
          smul_zero]
    have hD : ∀ σ ⊆ E, f σ = 0 := by
      refine ih i j f hf (by omega) fun σ hσ => ?_
      have h1 := hB σ hσ
      rw [raise_pow_eq_zero _ fun τ hτ => hC τ (hτ.trans hσ)] at h1
      have h2 : ((j + 1 : ℕ) : K) ≠ 0 := hK _ (by omega) (by omega)
      exact (mul_eq_zero.mp h1.symm).resolve_left (neg_ne_zero.mpr h2)
    intro σ hσ
    by_cases hvσ : v ∈ σ
    · have h1 : σ.erase v ⊆ E := fun w hw =>
        (mem_insert.mp (hσ (mem_of_mem_erase hw))).resolve_left (ne_of_mem_erase hw)
      have := hC _ h1
      rwa [link_apply (notMem_erase v σ), insert_erase hvσ] at this
    · exact hD σ fun w hw =>
        (mem_insert.mp (hσ hw)).resolve_left fun e => hvσ (e ▸ hw)

theorem boolean_surjective (E : Finset V) (hK : InvertibleUpTo K #E) : ∀ (i j : ℕ)
    (g : Finset V → K), InDegree g (i + j) → #E ≤ 2 * i + j →
      ∃ f, InDegree f i ∧ ∀ σ ⊆ E, (raise V K ^ j) f σ = g σ := by
  have triv : ∀ (E : Finset V) (i j : ℕ) (g : Finset V → K), InDegree g (i + j) → #E < i + j →
      ∃ f, InDegree f i ∧ ∀ σ ⊆ E, (raise V K ^ j) f σ = g σ := by
    intro E i j g hg hij
    refine ⟨0, fun σ h => absurd rfl h, fun σ hσ => ?_⟩
    rw [map_zero]
    by_contra hne
    have h1 := hg σ (Ne.symm hne)
    have := card_le_card hσ
    omega
  induction E using Finset.induction_on with
  | empty =>
    intro i j g hg _
    by_cases h : i + j = 0
    · obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
      exact ⟨g, hg, fun _ _ => rfl⟩
    · exact triv _ i j g hg (by rw [card_empty]; omega)
  | insert v E hv ih =>
    have ih := ih (hK.mono (card_le_card (subset_insert v E)))
    rw [card_insert_of_notMem hv] at hK
    intro i j g hg hij
    rcases Nat.lt_or_ge #(insert v E) (i + j) with hlt | hge
    · exact triv _ i j g hg hlt
    rcases j with _ | j
    · exact ⟨g, hg, fun _ _ => rfl⟩
    rw [card_insert_of_notMem hv] at hij hge
    have hvE : ∀ {σ}, σ ⊆ E → v ∉ σ := fun hσ hvσ => hv (hσ hvσ)
    set c : K := ((j + 1 : ℕ) : K) with hc
    have hc0 : c ≠ 0 := hK _ (by omega) (by omega)
    obtain ⟨a, ha, ha'⟩ := ih i j (c⁻¹ • link v g) (fun σ hσ => by
      have := link_card hg (right_ne_zero_of_mul hσ)
      omega) (by omega)
    obtain ⟨b, hb, hb'⟩ : ∃ b : Finset V → K, (∀ σ, b σ ≠ 0 → #σ + 1 = i) ∧
        ∀ σ ⊆ E, (raise V K ^ (j + 2)) b σ = -c * (g σ - (raise V K ^ (j + 1)) a σ) := by
      have hdeg : InDegree (-c • (g - (raise V K ^ (j + 1)) a)) (i + (j + 1)) := fun σ hσ => by
        by_contra hne
        have h1 : g σ = 0 := by by_contra h; exact hne (hg σ h)
        have h2 : (raise V K ^ (j + 1)) a σ = 0 := by
          by_contra h; exact hne (ha.raise_pow (j + 1) σ h)
        exact hσ (by simp [h1, h2])
      rcases i with _ | i
      · refine ⟨0, fun σ h => absurd rfl h, fun σ hσ => ?_⟩
        rw [map_zero]
        by_contra hne
        have h1 := hdeg σ (Ne.symm hne)
        have := card_le_card hσ
        omega
      · obtain ⟨b, hb, hb'⟩ := ih i (j + 2) (-c • (g - (raise V K ^ (j + 1)) a))
          (by convert hdeg using 1; omega) (by omega)
        exact ⟨b, fun σ hσ => by rw [hb σ hσ], hb'⟩
    let f : Finset V → K := fun σ =>
      if v ∈ σ then b (σ.erase v) else a σ - c⁻¹ * raise V K b σ
    have hf0 : ∀ σ ⊆ E, f σ = (a - c⁻¹ • raise V K b) σ := fun σ hσ => ite_eq_right (hvE hσ)
    have hf1 : ∀ σ ⊆ E, link v f σ = b σ := fun σ hσ => by
      rw [link_apply (hvE hσ)]
      exact (ite_eq_left (mem_insert_self v σ)).trans (by rw [erase_insert (hvE hσ)])
    have hpow : ∀ (m : ℕ), ∀ σ ⊆ E, (raise V K ^ m) f σ =
        (raise V K ^ m) a σ - c⁻¹ * (raise V K ^ (m + 1)) b σ := fun m σ hσ => by
      rw [raise_pow_congr m fun τ hτ => hf0 τ (hτ.trans hσ), map_sub, map_smul, pow_succ]
      rfl
    refine ⟨f, fun σ hσ => ?_, fun σ hσ => ?_⟩
    · by_cases hvσ : v ∈ σ
      · have h1 : b (σ.erase v) ≠ 0 := by simpa [f, hvσ] using hσ
        have h2 := hb _ h1
        rwa [card_erase_add_one hvσ] at h2
      · by_contra hne
        have h1 : a σ = 0 := by by_contra h; exact hne (ha σ h)
        have h2 : raise V K b σ = 0 := by
          rw [raise_apply]
          refine sum_eq_zero fun w hw => ?_
          by_contra h
          have := hb _ h
          rw [card_erase_add_one hw] at this
          exact hne this
        exact hσ (by simp [f, hvσ, h1, h2])
    · by_cases hvσ : v ∈ σ
      · have h1 : σ.erase v ⊆ E := fun w hw =>
          (mem_insert.mp (hσ (mem_of_mem_erase hw))).resolve_left (ne_of_mem_erase hw)
        have h2 := raise_pow_insert f (j + 1) (notMem_erase v σ)
        rw [insert_erase hvσ, Nat.add_sub_cancel, hpow j _ h1, ha' _ h1,
          raise_pow_congr _ fun τ hτ => hf1 τ (hτ.trans h1), ← hc] at h2
        rw [h2, Pi.smul_apply, link_apply (notMem_erase v σ), insert_erase hvσ, smul_eq_mul]
        field_simp
        ring
      · have h1 : σ ⊆ E := fun w hw =>
          (mem_insert.mp (hσ hw)).resolve_left fun e => hvσ (e ▸ hw)
        rw [hpow (j + 1) _ h1, hb' _ h1]
        field_simp
        ring

/-! ### The part added by a new facet -/

/-- Surjectivity on the span of the sets that lie in `F` but not in `G`. -/
theorem relative_surjective (F : Finset V) (hK : InvertibleUpTo K #F) (i j : ℕ)
    (hij : #F + 1 ≤ 2 * i + j) (n : ℕ) : ∀ (G : Finset V), G ⊆ F → #(F \ G) = n →
      ∀ h : Finset V → K, InDegree h (i + j) → (∀ σ ⊆ G, h σ = 0) →
        ∃ w, InDegree w i ∧ (∀ σ, w σ ≠ 0 → ¬ σ ⊆ G) ∧ ∀ σ ⊆ F, (raise V K ^ j) w σ = h σ := by
  induction n with
  | zero =>
    intro G _ hn h _ h0
    have hFG : F ⊆ G := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hn)
    exact ⟨0, fun σ h => absurd rfl h, fun σ h => absurd rfl h, fun σ hσ => by
      rw [map_zero, h0 σ (hσ.trans hFG)]; rfl⟩
  | succ n ih =>
    intro G hGF hn h hh h0
    obtain ⟨v, hv⟩ : (F \ G).Nonempty := card_pos.mp (by omega)
    obtain ⟨hvF, hvG⟩ := mem_sdiff.mp hv
    have hG'F : insert v G ⊆ F := insert_subset hvF hGF
    have hlt : #G + 1 ≤ #F := by rw [← card_insert_of_notMem hvG]; exact card_le_card hG'F
    have hvσ : ∀ {σ}, σ ⊆ G → v ∉ σ := fun hσ h => hvG (hσ h)
    rcases i with _ | i
    · refine ⟨0, fun σ h => absurd rfl h, fun σ h => absurd rfl h, fun σ hσ => ?_⟩
      rw [map_zero]
      by_contra hne
      have h1 := hh σ (Ne.symm hne)
      have := card_le_card hσ
      omega
    obtain ⟨w₁, hw₁, hw₁'⟩ := boolean_surjective G (hK.mono (by omega)) i j (link v h)
      (fun σ hσ => by have := link_card hh hσ; omega) (by omega)
    let w : Finset V → K := fun σ => if v ∈ σ ∧ σ ⊆ insert v G then w₁ (σ.erase v) else 0
    have hwG : ∀ σ ⊆ G, w σ = 0 := fun σ hσ => ite_eq_right fun h => hvσ hσ h.1
    have hwdeg : InDegree w (i + 1) := fun σ hσ => by
      by_cases hc : v ∈ σ ∧ σ ⊆ insert v G
      · have h1 : w₁ (σ.erase v) ≠ 0 := by simpa [w, hc] using hσ
        rw [← hw₁ _ h1, card_erase_add_one hc.1]
      · exact absurd (ite_eq_right hc) hσ
    have hwlink : ∀ σ ⊆ G, link v w σ = w₁ σ := fun σ hσ => by
      rw [link_apply (hvσ hσ)]
      exact (ite_eq_left ⟨mem_insert_self v σ, insert_subset_insert v hσ⟩).trans
        (by rw [erase_insert (hvσ hσ)])
    have hwh : ∀ σ ⊆ insert v G, (raise V K ^ j) w σ = h σ := fun σ hσ => by
      by_cases hv' : v ∈ σ
      · have h1 : σ.erase v ⊆ G := fun x hx =>
          (mem_insert.mp (hσ (mem_of_mem_erase hx))).resolve_left (ne_of_mem_erase hx)
        have h2 := raise_pow_insert w j (notMem_erase v σ)
        rw [insert_erase hv', raise_pow_congr _ fun τ hτ => hwlink τ (hτ.trans h1), hw₁' _ h1,
          raise_pow_eq_zero _ fun τ hτ => hwG τ (hτ.trans h1), mul_zero, add_zero,
          link_apply (notMem_erase v σ), insert_erase hv'] at h2
        exact h2
      · have h1 : σ ⊆ G := fun x hx =>
          (mem_insert.mp (hσ hx)).resolve_left fun e => hv' (e ▸ hx)
        rw [raise_pow_eq_zero _ fun τ hτ => hwG τ (hτ.trans h1), h0 σ h1]
    obtain ⟨w₂, hw₂, hw₂G, hw₂'⟩ := ih (insert v G) hG'F (by
      rw [card_sdiff_of_subset hG'F, card_insert_of_notMem hvG]
      rw [card_sdiff_of_subset hGF] at hn
      omega) (h - (raise V K ^ j) w) (fun σ hσ => by
        by_contra hne
        have h1 : h σ = 0 := by by_contra h'; exact hne (hh σ h')
        have h2 : (raise V K ^ j) w σ = 0 := by
          by_contra h'; exact hne (hwdeg.raise_pow j σ h')
        exact hσ (by simp [h1, h2])) (fun σ hσ => by rw [Pi.sub_apply, hwh σ hσ, sub_self])
    refine ⟨w + w₂, fun σ hσ => ?_, fun σ hσ hσG => ?_, fun σ hσ => ?_⟩
    · by_contra hne
      have h1 : w σ = 0 := by by_contra h'; exact hne (hwdeg σ h')
      have h2 : w₂ σ = 0 := by by_contra h'; exact hne (hw₂ σ h')
      exact hσ (by simp [h1, h2])
    · have h2 : w₂ σ = 0 := by
        by_contra h'; exact hw₂G σ h' (hσG.trans (subset_insert v G))
      exact hσ (by simp [hwG σ hσG, h2])
    · rw [map_add, Pi.add_apply, hw₂' σ hσ, Pi.sub_apply]
      ring

/-! ### Quasi-forests -/

/-- Each set of the list is a leaf of the complex generated by it and the sets before it. -/
def LeafOrder (l : List (Finset V)) : Prop :=
  ∀ l₁ F l₂, l = l₁ ++ F :: l₂ → IsLeaf {F' | F' ∈ l₁ ++ [F]} F

theorem quasiForest_maps (N : ℕ) (hK : InvertibleUpTo K N) (l : List (Finset V)) (hne : l ≠ [])
    (hnd : l.Nodup) (hN : ∀ F ∈ l, #F = N) (hl : LeafOrder l) (i j : ℕ) :
    (2 * i + j ≤ N → ∀ f : Finset V → K, InDegree f i →
      (∀ σ, (∃ F ∈ l, σ ⊆ F) → (raise V K ^ j) f σ = 0) → ∀ σ, (∃ F ∈ l, σ ⊆ F) → f σ = 0) ∧
    (N + 1 ≤ 2 * i + j → ∀ g : Finset V → K, InDegree g (i + j) →
      ∃ f, InDegree f i ∧ ∀ σ, (∃ F ∈ l, σ ⊆ F) → (raise V K ^ j) f σ = g σ) := by
  induction l using List.reverseRecOn with
  | nil => exact absurd rfl hne
  | append_singleton l F ih =>
    have hF : #F = N := hN F (by simp)
    have hKF : InvertibleUpTo K #F := hF ▸ hK
    rcases eq_or_ne l [] with rfl | hl0
    · simp only [List.nil_append, List.mem_singleton, exists_eq_left]
      exact ⟨fun h f hf h0 => boolean_injective F hKF i j f hf (by omega) h0,
        fun h g hg => boolean_surjective F hKF i j g hg (by omega)⟩
    · have hnd' := List.nodup_append.mp hnd
      have ih := ih hl0 hnd'.1 (fun F' h => hN F' (by simp [h])) fun l₁ F' l₂ h =>
        hl l₁ F' (l₂ ++ [F]) (by rw [h]; simp)
      have hFl : F ∉ l := fun h => hnd'.2.2 F h F (by simp) rfl
      obtain ⟨H, hH, hHF, hleaf⟩ : ∃ H ∈ l, H ≠ F ∧ ∀ F' ∈ l, F ∩ F' ⊆ H := by
        obtain ⟨-, h | ⟨H, hH, hHF, h⟩⟩ := hl l F [] rfl
        · obtain ⟨F', hF'⟩ := List.exists_mem_of_ne_nil l hl0
          have : F' ∈ ({F} : Set (Finset V)) := h ▸ (by simp [hF'])
          exact absurd (Set.mem_singleton_iff.mp this ▸ hF') hFl
        · refine ⟨H, by simpa [hHF] using hH, hHF, fun F' hF' => h F' (by simp [hF']) ?_⟩
          rintro rfl; exact hFl hF'
      have hmem : ∀ σ, (∃ F' ∈ l ++ [F], σ ⊆ F') ↔ (∃ F' ∈ l, σ ⊆ F') ∨ σ ⊆ F := fun σ => by
        simp [or_and_right, exists_or]
      constructor
      · intro hij f hf h0 σ hσ
        rcases (hmem σ).mp hσ with h | h
        · exact ih.1 hij f hf (fun τ hτ => h0 τ ((hmem τ).mpr (.inl hτ))) σ h
        · exact boolean_injective F hKF i j f hf (by omega)
            (fun τ hτ => h0 τ ((hmem τ).mpr (.inr hτ))) σ h
      · intro hij g hg
        obtain ⟨f, hf, hf'⟩ := ih.2 hij g hg
        obtain ⟨w, hw, hwG, hw'⟩ := relative_surjective F hKF i j (by omega) _ (F ∩ H)
          inter_subset_left rfl (g - (raise V K ^ j) f) (fun σ hσ => by
            by_contra hne
            have h1 : g σ = 0 := by by_contra h'; exact hne (hg σ h')
            have h2 : (raise V K ^ j) f σ = 0 := by
              by_contra h'; exact hne (hf.raise_pow j σ h')
            exact hσ (by simp [h1, h2])) (fun σ hσ => by
              rw [Pi.sub_apply, hf' σ ⟨H, hH, hσ.trans inter_subset_right⟩, sub_self])
        -- outside of `F` the correction vanishes, so it is cut off there
        let w' : Finset V → K := fun σ => if σ ⊆ F then w σ else 0
        have hw'l : ∀ σ, (∃ F' ∈ l, σ ⊆ F') → w' σ = 0 := by
          rintro σ ⟨F', hF', hσ⟩
          by_cases h : σ ⊆ F
          · refine (ite_eq_left h).trans ?_
            by_contra hne
            exact hwG σ hne (subset_inter h
              ((subset_inter h hσ).trans (hleaf F' hF')))
          · exact ite_eq_right h
        refine ⟨f + w', fun σ hσ => ?_, fun σ hσ => ?_⟩
        · by_contra hne
          have h1 : f σ = 0 := by by_contra h'; exact hne (hf σ h')
          have h2 : w σ = 0 := by by_contra h'; exact hne (hw σ h')
          exact hσ (by simp [w', h1, h2])
        · rw [map_add, Pi.add_apply]
          by_cases h : σ ⊆ F
          · rw [raise_pow_congr j (f := w') (g := w) fun τ hτ => ite_eq_left (hτ.trans h),
              hw' σ h, Pi.sub_apply]
            ring
          · have h1 := ((hmem σ).mp hσ).resolve_right h
            obtain ⟨F', hF', hσF'⟩ := h1
            rw [raise_pow_eq_zero j fun τ hτ => hw'l τ ⟨F', hF', hτ.trans hσF'⟩, add_zero,
              hf' σ ⟨F', hF', hσF'⟩]

end HollebenSkeletonQuestions
