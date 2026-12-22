import Conjectures.PermExpandersSync
import Conjectures.PermExpandersAltFactor

/-!
# Alternating Factors of Arbitrary Sizes (`alternating.md` §§1–2)

Complete formalization of Kassabov lifting and alternating-product synchronization from
`results/permutation-group-expanders/alternating.md` (building on `PermExpandersAltFactor`):
1. **Kassabov Theorem 3.1 (`KassabovGridShiftKazhdan`) and abelian cover of `Alt(r)`:**
   Explicit 6 coordinate-line shift homomorphisms
   `gridShiftHom : CyclicProd (k^5) (fun _ => k) →* Alt((Fin 6) → Fin k)` for odd `k`,
   lifting via cell factorization + coset summation to a bounded family (`≤ D_alt`) of
   cyclic-product subgroups of `Alt(r)` of log order `O(r)` with an absolute uniform average
   squared-distance lower bound `c_alt > 0` (`alt_single_factor_abelian_cover`).
2. **Alternating product synchronization (`alt_product_good_list`):**
   Every direct product `∏ ν : Fin b, alternatingGroup (Fin (r ν))` (`r ν ≥ 5`) has a good list
   of length `≤ altConst * (1 + ∑ ν, r ν)`!
-/

namespace PermExpanders

open scoped BigOperators Classical

section KassabovAndAlternatingProducts

/-- Helper: cyclic shift by `1` on `Fin k` is an even permutation when `k` is odd. -/
lemma finRotate_mem_alternatingGroup_of_odd {k : ℕ} (hk : Odd k) :
    finRotate k ∈ alternatingGroup (Fin k) := by
  rcases hk with ⟨m, rfl⟩
  exact Equiv.Perm.finRotate_bit1_mem_alternatingGroup

/-- Explicit homomorphism from `CyclicProd (k^5) (fun _ => k)` into `alternatingGroup (Fin 6 → Fin k)`
independently shifting each parallel line along coordinate direction `d : Fin 6` (`alternating.md` §1). -/
noncomputable def gridShiftHom (k : ℕ) (hk : Odd k) (d : Fin 6) :
    CyclicProd (k ^ 5) (fun _ => k) →* alternatingGroup (Fin 6 → Fin k) := by
  classical
  have hk_pos : 0 < k := by rcases hk with ⟨m, rfl⟩; omega
  have : NeZero k := ⟨by omega⟩
  -- Identify `Fin (k^5)` with the `k^5` parallel lines `Fin 5 → Fin k`.
  have hcard : Fintype.card (Fin 5 → Fin k) = k ^ 5 := by simp
  let lineIdx : (Fin 5 → Fin k) ≃ Fin (k ^ 5) := Fintype.equivFinOfCardEq hcard
  let shiftPerm : (∀ _ : Fin (k ^ 5), ZMod k) → Equiv.Perm (Fin 6 → Fin k) := fun c =>
    { toFun := fun p j =>
        if hj : j = d then
          (finRotate k ^ (c (lineIdx (p ∘ d.succAbove))).val) (p j)
        else p j
      invFun := fun p j =>
        if hj : j = d then
          ((finRotate k ^ (c (lineIdx (p ∘ d.succAbove))).val)⁻¹) (p j)
        else p j
      left_inv := fun p => by
        have hline : (fun j : Fin 6 =>
            if hj : j = d then
              (finRotate k ^ (c (lineIdx (p ∘ d.succAbove))).val) (p j)
            else p j) ∘ d.succAbove = p ∘ d.succAbove := by
          funext i
          simp [Fin.succAbove_ne]
        funext j
        by_cases hj : j = d
        · subst j
          dsimp only
          simp only [↓reduceDIte]
          rw [hline]
          exact (finRotate k ^ _).symm_apply_apply (p d)
        · simp [hj]
      right_inv := fun p => by
        have hline : (fun j : Fin 6 =>
            if hj : j = d then
              ((finRotate k ^ (c (lineIdx (p ∘ d.succAbove))).val)⁻¹) (p j)
            else p j) ∘ d.succAbove = p ∘ d.succAbove := by
          funext i
          simp [Fin.succAbove_ne]
        funext j
        by_cases hj : j = d
        · subst j
          dsimp only
          simp only [↓reduceDIte]
          rw [hline]
          exact (finRotate k ^ _).apply_symm_apply (p d)
        · simp [hj] }
  -- Check `shiftPerm` is a homomorphism into `Equiv.Perm (Fin 6 → Fin k)`!
  have hrot_pow : finRotate k ^ k = 1 := by
    have hpow_val : ∀ (n : ℕ) (i : Fin k), ((finRotate k ^ n) i).1 = (i.1 + n) % k := by
      intro n
      induction n with
      | zero => intro i; simp [Nat.mod_eq_of_lt i.isLt]
      | succ n ih =>
        intro i
        rw [pow_succ', Equiv.Perm.mul_apply, finRotate_apply, Fin.val_add, ih, Fin.val_one']
        rw [Nat.mod_add_mod, Nat.add_mod_mod, ← Nat.add_assoc]
    ext i
    rw [hpow_val k i, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]; rfl
  have hshift_zero : shiftPerm 0 = 1 := by
    ext1 p; funext j
    by_cases hj : j = d <;> simp [shiftPerm, hj, ZMod.val_zero]
  have hshift_add : ∀ c₁ c₂, shiftPerm (c₁ + c₂) = shiftPerm c₁ * shiftPerm c₂ := by
    intro c₁ c₂
    ext1 p; funext j
    have hline : (shiftPerm c₂ p) ∘ d.succAbove = p ∘ d.succAbove := by
      funext i; simp [shiftPerm, Fin.succAbove_ne]
    by_cases hj : j = d
    · subst j
      have hL : shiftPerm (c₁ + c₂) p d =
          (finRotate k ^ ((c₁ + c₂) (lineIdx (p ∘ d.succAbove))).val) (p d) := by
        simp [shiftPerm]
      have hR : (shiftPerm c₁ * shiftPerm c₂) p d =
          (finRotate k ^ (c₁ (lineIdx ((shiftPerm c₂ p) ∘ d.succAbove))).val)
            ((finRotate k ^ (c₂ (lineIdx (p ∘ d.succAbove))).val) (p d)) := by
        simp [Equiv.Perm.mul_apply, shiftPerm]
      rw [hL, hR, hline, Pi.add_apply, ← Equiv.Perm.mul_apply, ← pow_add, ZMod.val_add]
      have hdiv := Nat.div_add_mod ((c₁ (lineIdx (p ∘ d.succAbove))).val +
        (c₂ (lineIdx (p ∘ d.succAbove))).val) k
      conv_rhs => rw [← hdiv, pow_add, pow_mul, hrot_pow, one_pow, one_mul]
    · simp [shiftPerm, hj]
  -- Check every `shiftPerm c` is EVEN: write it as a product over all lines `l : Fin (k^5)` of
  -- single-line shifts (each conjugate to a power of `finRotate k`, which is even since `k` is odd)!
  have hshift_even : ∀ c, shiftPerm c ∈ alternatingGroup (Fin 6 → Fin k) := by
    intro c
    -- Decompose `c = ∑ l : Fin (k^5), Pi.single l (c l)`.
    have hsum : c = ∑ l : Fin (k ^ 5), Pi.single l (c l) := by
      ext l; simp [Finset.sum_apply, Pi.single_apply]
    have hsingle_even : ∀ (l : Fin (k ^ 5)) (a : ZMod k),
        shiftPerm (Pi.single l a) ∈ alternatingGroup (Fin 6 → Fin k) := by
      intro l a
      let y : Fin 5 → Fin k := lineIdx.symm l
      -- Single-line shift equals `embedPerm emb' (finRotate k ^ a.val)` for the embedding of line `y`!
      let emb' : Fin k ↪ (Fin 6 → Fin k) :=
        ⟨fun t => d.insertNth (α := fun _ => Fin k) t y, fun t₁ t₂ h => by
          have := congrFun h d
          simpa [Fin.insertNth_apply_same] using this⟩
      have hvia : shiftPerm (Pi.single l a) = embedPerm emb' (finRotate k ^ a.val) := by
        ext1 p; funext j
        by_cases hp : p ∘ d.succAbove = y
        · have hidx : lineIdx (p ∘ d.succAbove) = l := by rw [hp]; simp [y]
          have hp_eq : p = emb' (p d) := by
            funext m
            change p m = d.insertNth (α := fun _ => Fin k) (p d) y m
            by_cases hm : m = d
            · subst m; simp
            · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hm
              rw [Fin.insertNth_apply_succAbove, ← hp]; rfl
          conv_rhs => rw [hp_eq, embedPerm_apply]
          by_cases hj : j = d
          · subst j
            have hL : shiftPerm (Pi.single l a) p d =
                (finRotate k ^ ((Pi.single (M := fun _ => ZMod k) l a) (lineIdx (p ∘ d.succAbove))).val) (p d) := by
              simp [shiftPerm]
            have hR : emb' ((finRotate k ^ a.val) (p d)) d = (finRotate k ^ a.val) (p d) :=
              Fin.insertNth_apply_same (α := fun _ => Fin k) d ((finRotate k ^ a.val) (p d)) y
            rw [hL, hR, hidx, Pi.single_eq_same]
          · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hj
            have hL : shiftPerm (Pi.single l a) p (d.succAbove i) = p (d.succAbove i) := by
              simp [shiftPerm, Fin.succAbove_ne]
            have hR : emb' ((finRotate k ^ a.val) (p d)) (d.succAbove i) = y i :=
              Fin.insertNth_apply_succAbove (α := fun _ => Fin k) d ((finRotate k ^ a.val) (p d)) y i
            rw [hL, hR, ← hp]; rfl
        · have hidx : lineIdx (p ∘ d.succAbove) ≠ l := fun heq =>
            hp (by simpa [y] using congrArg lineIdx.symm heq)
          have hnot : p ∉ Finset.univ.image emb' := by
            intro hmem
            rcases Finset.mem_image.mp hmem with ⟨t, _, rfl⟩
            apply hp
            funext i
            exact Fin.insertNth_apply_succAbove (α := fun _ => Fin k) d t y i
          rw [embedPerm_apply_of_notMem emb' _ hnot]
          by_cases hj : j = d
          · subst j
            simp [shiftPerm, Pi.single_eq_of_ne hidx, ZMod.val_zero]
          · simp [shiftPerm, hj]
      rw [hvia, Equiv.Perm.mem_alternatingGroup, sign_embedPerm, map_pow,
        Equiv.Perm.mem_alternatingGroup.mp (finRotate_mem_alternatingGroup_of_odd hk), one_pow]
    have hhom_sum : ∀ (S : Finset (Fin (k ^ 5))),
        shiftPerm (∑ l ∈ S, Pi.single l (c l)) ∈ alternatingGroup (Fin 6 → Fin k) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp [hshift_zero]
      | @insert a S ha ih =>
        rw [Finset.sum_insert ha, hshift_add]
        exact (alternatingGroup _).mul_mem (hsingle_even a (c a)) ih
    rw [hsum]
    exact hhom_sum Finset.univ
  exact
    { toFun := fun x => ⟨shiftPerm (Multiplicative.toAdd x), hshift_even _⟩
      map_one' := Subtype.ext hshift_zero
      map_mul' := fun x y => Subtype.ext (hshift_add _ _) }

/-- Published external input (`alternating.md` §1, Kassabov, *Symmetric Groups and Expander Graphs*,
Annals of Math. 2007, Theorem 3.1): for every odd `k > 10^6`, the union of the 6 grid-shift
subgroups `(gridShiftHom k hk d).range` has Kazhdan constant at least `1 / 70` in `Alt((Fin 6) → Fin k)`. -/
def KassabovGridShiftKazhdan : Prop :=
  ∀ (k : ℕ) (hk : Odd k), 10 ^ 6 < k →
    ∀ f : alternatingGroup (Fin 6 → Fin k) → ℝ, IsZeroMean f →
      ∃ (d : Fin 6) (g : (gridShiftHom k hk d).range),
        ((1 : ℝ) / 70) ^ 2 * normSq f ≤ normSq (fun x => regAction g.1 f x - f x)

/-- Lifting an `L²₀(H)` subgroup-distance lower bound to `projPerp H` inside any supergroup `G`. -/
lemma sum_projPerp_lift_subgroup {G : Type*} [Group G] [Fintype G]
    (A : Subgroup G) [Fintype A]
    {m : ℕ} (H : Fin m → Subgroup G) [∀ j, Fintype (H j)]
    (hHA : ∀ j, H j ≤ A) {c : ℝ}
    (hA_bound : ∀ ϕ : A → ℝ, IsZeroMean ϕ →
      c * normSq ϕ ≤ ∑ j : Fin m, normSq (projPerp ((H j).subgroupOf A) ϕ))
    (f : G → ℝ) :
    c * normSq (projPerp A f) ≤ ∑ j : Fin m, normSq (projPerp (H j) f) := by
  classical
  -- Step 1: On `v := projPerp A f`, for every coset `x : G`, `ϕ_x (a : A) := v (a * x)` has zero mean on `A`!
  let v := projPerp A f
  have hcoset : ∀ x : G,
      c * (∑ a : A, (v (a.1 * x)) ^ 2) ≤
        ∑ j : Fin m, ∑ a : A, (projPerp (H j) v (a.1 * x)) ^ 2 := by
    intro x
    let ϕ : A → ℝ := fun a => v (a.1 * x)
    have hϕ_zm : IsZeroMean ϕ := by
      unfold IsZeroMean ϕ v projPerp
      rw [Finset.sum_sub_distrib]
      have hconst : ∑ a : A, projInv A f (a.1 * x) = (Fintype.card A : ℝ) * projInv A f x := by
        simp [projInv_mul_left, Finset.sum_const, nsmul_eq_mul]
      rw [hconst, projInv]
      have hne : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      field_simp [hne]
      ring
    have hproj_eq : ∀ (j : Fin m) (a : A),
        projPerp ((H j).subgroupOf A) ϕ a = projPerp (H j) v (a.1 * x) := by
      intro j a
      unfold projPerp projInv
      congr 1
      let eH : (H j).subgroupOf A ≃ H j :=
        { toFun := fun h => ⟨h.1.1, h.2⟩
          invFun := fun h => ⟨⟨h.1, hHA j h.2⟩, h.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have hcard : Fintype.card ((H j).subgroupOf A) = Fintype.card (H j) := Fintype.card_congr eH
      rw [hcard]
      congr 1
      exact Fintype.sum_equiv eH (fun h => ϕ (h.1 * a)) (fun h => v (h.1 * (a.1 * x)))
        (fun h => by simp [ϕ, eH, mul_assoc])
    have hb := hA_bound ϕ hϕ_zm
    simpa only [normSq_eq_sum_sq, hproj_eq, ϕ] using hb
  -- Step 2: Sum `hcoset` over all `x : G` and cancel `|A|`!
  have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hcoset x
  rw [← Finset.mul_sum] at hsum
  conv_rhs at hsum => rw [Finset.sum_comm]
  have hdouble : ∀ F : G → ℝ, ∑ x : G, ∑ a : A, F (a.1 * x) = (Fintype.card A : ℝ) * ∑ x : G, F x := by
    intro F
    rw [Finset.sum_comm]
    have hinner : ∀ a : A, ∑ x : G, F (a.1 * x) = ∑ x : G, F x := fun a =>
      Fintype.sum_equiv (Equiv.mulLeft a.1) _ _ (fun _ => rfl)
    simp [hinner, Finset.sum_const, nsmul_eq_mul]
  rw [hdouble (fun y => v y ^ 2)] at hsum
  have hR_eq : ∑ j : Fin m, ∑ x : G, ∑ a : A, (projPerp (H j) v (a.1 * x)) ^ 2 =
      (Fintype.card A : ℝ) * ∑ j : Fin m, normSq (projPerp (H j) v) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hdouble (fun y => projPerp (H j) v y ^ 2), ← normSq_eq_sum_sq]
  rw [hR_eq] at hsum
  -- Step 3: Since `H j ≤ A`, `projPerp (H j) v = projPerp (H j) f` (because `projInv A f` is `H j`-invariant!).
  have hperp_v : ∀ j : Fin m, projPerp (H j) v = projPerp (H j) f := by
    intro j
    ext x
    have hlin : projInv (H j) v x = projInv (H j) f x - projInv (H j) (projInv A f) x := by
      unfold v projPerp projInv
      simp [Finset.sum_sub_distrib, sub_div]
    have habs : projInv (H j) (projInv A f) = projInv A f := projInv_of_le (hHA j) f
    unfold projPerp
    rw [hlin, habs]
    dsimp only [v, projPerp]
    ring
  simp_rw [hperp_v] at hsum
  rw [← normSq_eq_sum_sq] at hsum
  have hA_pos : (0 : ℝ) < (Fintype.card A : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  nlinarith

/-- Pushing `normSq (projPerp H _)` across a group isomorphism `e : A ≃* B`. -/
private lemma normSq_projPerp_mulEquiv {A B : Type*} [Group A] [Fintype A] [Group B] [Fintype B]
    (e : A ≃* B) (H : Subgroup A) [Fintype H] (K : Subgroup B) [Fintype K]
    (hHK : ∀ g : A, g ∈ H ↔ e g ∈ K) (ϕ : B → ℝ) :
    normSq (projPerp H (fun x => ϕ (e x))) = normSq (projPerp K ϕ) := by
  let eH : H ≃ K :=
    { toFun := fun g => ⟨e g.1, (hHK g.1).mp g.2⟩
      invFun := fun g => ⟨e.symm g.1, (hHK (e.symm g.1)).mpr (by rw [e.apply_symm_apply]; exact g.2)⟩
      left_inv := fun g => Subtype.ext (e.symm_apply_apply g.1)
      right_inv := fun g => Subtype.ext (e.apply_symm_apply g.1) }
  have hcard : Fintype.card H = Fintype.card K := Fintype.card_congr eH
  have hpt : ∀ x : A, projPerp H (fun y => ϕ (e y)) x = projPerp K ϕ (e x) := by
    intro x
    unfold projPerp projInv
    rw [hcard]
    congr 2
    exact Fintype.sum_equiv eH _ _ (fun g => congrArg ϕ (map_mul e g.1 x))
  simp only [normSq_eq_sum_sq, hpt]
  exact Fintype.sum_equiv e.toEquiv _ _ (fun _ => rfl)

/-- Lift Kassabov's grid-shift Kazhdan bound through ANY injective homomorphism
`emb : Alt(Fin 6 → Fin k) →* Alt(Fin r)`. -/
private lemma alt_large_lift_block (hKass : KassabovGridShiftKazhdan)
    {k r : ℕ} (hk_odd : Odd k) (hk_big : 10 ^ 6 < k)
    (emb : alternatingGroup (Fin 6 → Fin k) →* alternatingGroup (Fin r))
    [Fintype emb.range] [∀ d : Fin 6, Fintype (emb.comp (gridShiftHom k hk_odd d)).range]
    (hemb : Function.Injective emb)
    (f : alternatingGroup (Fin r) → ℝ) :
    (1 / (4 * 70 ^ 2 : ℝ)) * normSq (projPerp emb.range f) ≤
      ∑ d : Fin 6, normSq (projPerp (emb.comp (gridShiftHom k hk_odd d)).range f) := by
  let A_q := emb.range
  let H_d : Fin 6 → Subgroup (alternatingGroup (Fin r)) := fun d =>
    (emb.comp (gridShiftHom k hk_odd d)).range
  have hHA : ∀ d : Fin 6, H_d d ≤ A_q := by
    rintro d _ ⟨x, rfl⟩; exact ⟨gridShiftHom k hk_odd d x, rfl⟩
  let eA : alternatingGroup (Fin 6 → Fin k) ≃* A_q :=
    MulEquiv.ofBijective emb.rangeRestrict
      ⟨fun a b h => hemb (congrArg Subtype.val h), emb.rangeRestrict_surjective⟩
  refine sum_projPerp_lift_subgroup A_q H_d hHA (fun ϕ hϕ => ?_) f
  let ϕ₀ : alternatingGroup (Fin 6 → Fin k) → ℝ := fun x => ϕ (eA x)
  have hϕ₀_zm : IsZeroMean ϕ₀ :=
    (Fintype.sum_equiv eA.toEquiv (fun x => ϕ (eA x)) ϕ (fun _ => rfl)).trans hϕ
  have hϕ₀_norm : normSq ϕ₀ = normSq ϕ :=
    Fintype.sum_equiv eA.toEquiv _ _ (fun _ => rfl)
  obtain ⟨d₀, g₀, hg₀⟩ := hKass k hk_odd hk_big ϕ₀ hϕ₀_zm
  have h4 := normSq_regAction_sub_le_four_projPerp (gridShiftHom k hk_odd d₀).range g₀.2 ϕ₀
  have hd₀_le : (1 / (4 * 70 ^ 2 : ℝ)) * normSq ϕ₀ ≤
      normSq (projPerp (gridShiftHom k hk_odd d₀).range ϕ₀) := by linarith
  have hperp_eq : normSq (projPerp (gridShiftHom k hk_odd d₀).range ϕ₀) =
      normSq (projPerp ((H_d d₀).subgroupOf A_q) ϕ) := by
    refine normSq_projPerp_mulEquiv eA (gridShiftHom k hk_odd d₀).range ((H_d d₀).subgroupOf A_q)
      (fun g => ?_) ϕ
    constructor
    · rintro ⟨u, rfl⟩; exact ⟨u, rfl⟩
    · rintro ⟨u, hu⟩; exact ⟨u, hemb hu⟩
  rw [hϕ₀_norm, hperp_eq] at hd₀_le
  exact hd₀_le.trans (Finset.single_le_sum
    (f := fun d : Fin 6 => normSq (projPerp ((H_d d).subgroupOf A_q) ϕ))
    (fun _ _ => normSq_nonneg _) (Finset.mem_univ d₀))

/-- Telescoping squared distance from a bounded-length factorization into subgroups `A_1, ..., A_M`:
if every `g : G` is a product of `≤ P` elements from `⋃_j A_j`, then
`normSq f ≤ 2 * P^2 * ∑ j, normSq (projPerp (A_j) f)` for every `f ∈ L²₀(G)` (`alternating.md` §1). -/
lemma sum_projPerp_of_bounded_factorization {G : Type*} [Group G] [Fintype G]
    {M P : ℕ} (_hP : 1 ≤ P)
    (A : Fin M → Subgroup G) [∀ j, Fintype (A j)]
    (hfac : ∀ g : G, ∃ (l : List (Σ j : Fin M, A j)),
      l.length ≤ P ∧ (l.map fun p => (p.2 : G)).prod = g)
    {f : G → ℝ} (hf : IsZeroMean f) :
    normSq f ≤ 2 * (P : ℝ) ^ 2 * ∑ j : Fin M, normSq (projPerp (A j) f) := by
  classical
  -- For every `g : G`, write `g = a_1 * ... * a_L` (`L ≤ P`), telescope `‖L_g f - f‖`,
  -- and bound each step by `2 * ‖projPerp (A j) f‖`.
  have hterm_g : ∀ g : G,
      normSq (fun x => regAction g f x - f x) ≤
        4 * (P : ℝ) ^ 2 * ∑ j : Fin M, normSq (projPerp (A j) f) := by
    intro g
    obtain ⟨l, hlen, hprod⟩ := hfac g
    -- First bound `√(normSq (L_g f - f)) ≤ ∑ p ∈ l, 2 * √(normSq (projPerp (A p.1) f))`.
    have htele : ∀ w : List (Σ j : Fin M, A j),
        Real.sqrt (normSq (fun x => regAction (w.map fun p => (p.2 : G)).prod f x - f x)) ≤
          (w.map fun p => 2 * Real.sqrt (normSq (projPerp (A p.1) f))).sum := by
      intro w
      induction w with
      | nil => simp [regAction_one, normSq, innerProd]
      | cons a tl ihw =>
        simp only [List.map_cons, List.prod_cons, List.sum_cons]
        let q := (tl.map fun p => (p.2 : G)).prod
        let v₁ : G → ℝ := fun x => regAction (a.2 : G) (fun y => regAction q f y - f y) x
        let v₂ : G → ℝ := fun x => regAction (a.2 : G) f x - f x
        have hsum_v : (fun x => regAction ((a.2 : G) * q) f x - f x) = fun x => v₁ x + v₂ x := by
          ext x; simp [v₁, v₂, regAction, mul_assoc]
        have hv₁_norm : normSq v₁ = normSq (fun y => regAction q f y - f y) :=
          regAction_normSq (a.2 : G) _
        have hv₂_le : Real.sqrt (normSq v₂) ≤ 2 * Real.sqrt (normSq (projPerp (A a.1) f)) := by
          have h1 := normSq_regAction_sub_le_four_projPerp (A a.1) a.2.2 f
          have h2 : Real.sqrt (normSq v₂) ≤ Real.sqrt (4 * normSq (projPerp (A a.1) f)) :=
            Real.sqrt_le_sqrt h1
          rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h2
          exact h2
        have htri : Real.sqrt (normSq (fun x => v₁ x + v₂ x)) ≤
            Real.sqrt (normSq v₁) + Real.sqrt (normSq v₂) := by
          have hnn : 0 ≤ Real.sqrt (normSq v₁) + Real.sqrt (normSq v₂) := by positivity
          have hsq : normSq (fun x => v₁ x + v₂ x) ≤
              (Real.sqrt (normSq v₁) + Real.sqrt (normSq v₂)) ^ 2 := by
            rw [normSq_add, add_sq, Real.sq_sqrt (normSq_nonneg _), Real.sq_sqrt (normSq_nonneg _)]
            have hcs := innerProd_sq_le v₁ v₂
            have hprod2 : (Real.sqrt (normSq v₁) * Real.sqrt (normSq v₂)) ^ 2 =
                normSq v₁ * normSq v₂ := by
              rw [mul_pow, Real.sq_sqrt (normSq_nonneg _), Real.sq_sqrt (normSq_nonneg _)]
            rw [← hprod2] at hcs
            have hnn2 : 0 ≤ Real.sqrt (normSq v₁) * Real.sqrt (normSq v₂) := by positivity
            nlinarith
          exact Real.sqrt_le_iff.mpr ⟨hnn, hsq⟩
        rw [hsum_v]
        rw [hv₁_norm] at htri
        linarith
    let S_all : ℝ := ∑ j : Fin M, normSq (projPerp (A j) f)
    have hS_nn : 0 ≤ S_all := Finset.sum_nonneg fun _ _ => normSq_nonneg _
    have hstep_le : ∀ w : List (Σ j : Fin M, A j),
        (w.map fun p => 2 * Real.sqrt (normSq (projPerp (A p.1) f))).sum ≤
          (w.length : ℝ) * (2 * Real.sqrt S_all) := by
      intro w
      induction w with
      | nil => simp
      | cons a tl ihw =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        have h1 : normSq (projPerp (A a.1) f) ≤ S_all :=
          Finset.single_le_sum (f := fun j : Fin M => normSq (projPerp (A j) f))
            (fun _ _ => normSq_nonneg _) (Finset.mem_univ a.1)
        have h2 : Real.sqrt (normSq (projPerp (A a.1) f)) ≤ Real.sqrt S_all := Real.sqrt_le_sqrt h1
        linarith
    have hsqrt_le : Real.sqrt (normSq (fun x => regAction g f x - f x)) ≤
        (P : ℝ) * (2 * Real.sqrt S_all) := by
      rw [← hprod]
      calc
        Real.sqrt (normSq (fun x => regAction (l.map fun p => (p.2 : G)).prod f x - f x))
            ≤ (l.map fun p => 2 * Real.sqrt (normSq (projPerp (A p.1) f))).sum := htele l
        _ ≤ (l.length : ℝ) * (2 * Real.sqrt S_all) := hstep_le l
        _ ≤ (P : ℝ) * (2 * Real.sqrt S_all) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hlen) (by positivity)
    have hsq : (Real.sqrt (normSq (fun x => regAction g f x - f x))) ^ 2 ≤
        ((P : ℝ) * (2 * Real.sqrt S_all)) ^ 2 := by
      nlinarith [Real.sqrt_nonneg (normSq (fun x => regAction g f x - f x))]
    rw [Real.sq_sqrt (normSq_nonneg _), mul_pow, mul_pow, Real.sq_sqrt hS_nn] at hsq
    linarith
  have hsum := Finset.sum_le_sum fun g (_ : g ∈ Finset.univ) => hterm_g g
  rw [sum_sq_norm_regAction_sub_eq hf, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hcard_pos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  nlinarith

private def altR0 : ℕ := (10 ^ 6 + 1) ^ 6
private def altD_large : ℕ := 400 ^ 4 * 6
private def altD_small : ℕ := altR0 ^ 3
private def altD : ℕ := max altD_large altD_small
private def altP_large : ℕ := 3 * (400 * 401 / 2)
private noncomputable def altC : ℝ :=
  1 / (8 * 70 ^ 2 * (max altP_large altR0 : ℝ) ^ 2 * (altD : ℝ))

private lemma one_le_altR0 : 1 ≤ altR0 := by
  dsimp only [altR0]; exact Nat.one_le_pow 6 _ (by omega)

private lemma one_le_altP_large : 1 ≤ altP_large := by norm_num [altP_large]

private lemma one_le_altD : 1 ≤ altD := by
  have : 1 ≤ altD_large := by norm_num [altD_large]
  exact this.trans (le_max_left _ _)

/-- Finite range `5 ≤ r < altR0` of `alt_single_factor_abelian_cover`. -/
private lemma alt_single_factor_small {r : ℕ} (hr5 : 5 ≤ r) (hsmall : r < altR0) :
    ∃ (len : Fin altD → ℕ)
      (ord : ∀ j : Fin altD, Fin (len j) → ℕ)
      (_ : ∀ j i, NeZero (ord j i))
      (ψ : ∀ j : Fin altD, CyclicProd (len j) (ord j) →* alternatingGroup (Fin r)),
      (∀ j : Fin altD, Nat.log 2 (∏ i : Fin (len j), ord j i) ≤ 10 * r) ∧
      ∀ f : alternatingGroup (Fin r) → ℝ, IsZeroMean f →
        altC * normSq f ≤
          (∑ j : Fin altD, normSq (projPerp (ψ j).range f)) / (altD : ℝ) := by
  classical
  let eTriple : Fin (r ^ 3) ≃ Fin r × Fin r × Fin r :=
    (finCongr (by ring : r ^ 3 = r * (r * r))).trans
      (finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv.symm))
  let idxTriples : Fin (r ^ 3) → Fin r × Fin r × Fin r := fun t => eTriple t
  let gen3 : Fin r × Fin r × Fin r → alternatingGroup (Fin r) := fun t =>
    if h : t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 then
      ⟨Equiv.swap t.1 t.2.1 * Equiv.swap t.2.1 t.2.2,
        Equiv.Perm.mul_mem_alternatingGroup_of_isSwap
          ⟨t.1, t.2.1, h.1, rfl⟩ ⟨t.2.1, t.2.2, h.2, rfl⟩⟩
    else 1
  have hgen3_cube : ∀ t, gen3 t ^ 3 = 1 := by
    intro t
    unfold gen3
    split_ifs with h
    · apply Subtype.ext
      exact swap_mul_swap_cube h.1 h.2
    · simp
  have hfac3 : ∀ σ : alternatingGroup (Fin r),
      ∃ l : List (Fin (r ^ 3)), l.length ≤ r ∧ (l.map fun i => gen3 (idxTriples i)).prod = σ := by
    intro σ
    obtain ⟨swaps, hlen, hsw, hprod⟩ := perm_eq_prod_swaps_le σ.1
    have hlen_r : swaps.length ≤ r := hlen.trans (by simpa using Finset.card_le_univ σ.1.support)
    have hev : Even swaps.length :=
      (Equiv.Perm.prod_list_swap_mem_alternatingGroup_iff_even_length hsw).mp (hprod.symm ▸ σ.2)
    have hinv_idx : ∀ t : Fin r × Fin r × Fin r, ∃ i : Fin (r ^ 3), idxTriples i = t := fun t =>
      ⟨eTriple.symm t, eTriple.apply_symm_apply t⟩
    have hgen3_val : ∀ x y z : Fin r, x ≠ y → y ≠ z →
        (gen3 (x, y, z) : Equiv.Perm (Fin r)) = Equiv.swap x y * Equiv.swap y z := fun x y z h1 h2 => by
      dsimp only [gen3]
      split_ifs with h
      · rfl
      · exact absurd ⟨h1, h2⟩ h
    have hpair : ∀ s₁ s₂ : Equiv.Perm (Fin r), s₁.IsSwap → s₂.IsSwap →
        ∃ l : List (Fin (r ^ 3)), l.length ≤ 2 ∧
          (l.map fun i => (gen3 (idxTriples i) : Equiv.Perm (Fin r))).prod = s₁ * s₂ := by
      intro s₁ s₂ hs₁ hs₂
      rcases hs₁ with ⟨a, b, hab, rfl⟩
      rcases hs₂ with ⟨c, d, hcd, rfl⟩
      by_cases hac : a = c
      · subst hac
        by_cases hbd : b = d
        · subst hbd; exact ⟨[], by simp, by simp⟩
        · obtain ⟨i, hi⟩ := hinv_idx (b, a, d)
          refine ⟨[i], by simp, ?_⟩
          simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
            hi, hgen3_val _ _ _ hab.symm hcd]
          rw [Equiv.swap_comm b a]
      · by_cases had : a = d
        · subst had
          obtain ⟨i, hi⟩ := hinv_idx (b, a, c)
          refine ⟨[i], by simp, ?_⟩
          simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
            hi, hgen3_val _ _ _ hab.symm hcd.symm]
          rw [Equiv.swap_comm b a, Equiv.swap_comm a c]
        · by_cases hbc : b = c
          · subst hbc
            obtain ⟨i, hi⟩ := hinv_idx (a, b, d)
            refine ⟨[i], by simp, ?_⟩
            simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
              hi, hgen3_val _ _ _ hab hcd]
          · by_cases hbd : b = d
            · subst hbd
              obtain ⟨i, hi⟩ := hinv_idx (a, b, c)
              refine ⟨[i], by simp, ?_⟩
              simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
                hi, hgen3_val _ _ _ hab hcd.symm]
              rw [Equiv.swap_comm b c]
            · obtain ⟨i₁, hi₁⟩ := hinv_idx (a, b, c)
              obtain ⟨i₂, hi₂⟩ := hinv_idx (b, c, d)
              refine ⟨[i₁, i₂], by simp, ?_⟩
              simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
                hi₁, hi₂, hgen3_val _ _ _ hab hbc, hgen3_val _ _ _ hbc hcd]
              calc
                Equiv.swap a b * Equiv.swap b c * (Equiv.swap b c * Equiv.swap c d)
                    = Equiv.swap a b * (Equiv.swap b c * Equiv.swap b c) * Equiv.swap c d := by group
                _ = Equiv.swap a b * Equiv.swap c d := by rw [Equiv.swap_mul_self, mul_one]
    suffices h : ∀ (n : ℕ) (M : List (Equiv.Perm (Fin r))),
        M.length ≤ n → Even M.length → (∀ s ∈ M, s.IsSwap) →
        ∃ l : List (Fin (r ^ 3)), l.length ≤ M.length ∧
          (l.map fun i => (gen3 (idxTriples i) : Equiv.Perm (Fin r))).prod = M.prod by
      obtain ⟨l, hllen, hlprod⟩ := h swaps.length swaps le_rfl hev hsw
      refine ⟨l, hllen.trans hlen_r, Subtype.ext ?_⟩
      have hval : ∀ w : List (Fin (r ^ 3)),
          ((w.map fun i => gen3 (idxTriples i)).prod : Equiv.Perm (Fin r)) =
          (w.map fun i => (gen3 (idxTriples i) : Equiv.Perm (Fin r))).prod := fun w => by
        induction w with
        | nil => rfl
        | cons i tl ih => simp only [List.map_cons, List.prod_cons, Subgroup.coe_mul, ih]
      rw [hval l, hlprod, hprod]
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro M hMlen hMev hMsw
      cases M with
      | nil => exact ⟨[], by simp, rfl⟩
      | cons s₁ tl =>
        cases tl with
        | nil => simp at hMev
        | cons s₂ rest =>
          obtain ⟨l₁, hl₁, hp₁⟩ := hpair s₁ s₂ (hMsw s₁ List.mem_cons_self)
            (hMsw s₂ (List.mem_cons_of_mem _ List.mem_cons_self))
          have hrest_ev : Even rest.length := by
            rcases hMev with ⟨k, hk⟩; simp at hk; exact ⟨k - 1, by omega⟩
          obtain ⟨l₂, hl₂, hp₂⟩ := ih rest.length (by simp at hMlen; omega) rest le_rfl hrest_ev
            (fun s hs => hMsw s (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hs)))
          exact ⟨l₁ ++ l₂, by simp; omega, by rw [List.map_append, List.prod_append, hp₁, hp₂,
            List.prod_cons, List.prod_cons, mul_assoc]⟩
  have hr3_le : r ^ 3 ≤ altD :=
    (Nat.pow_le_pow_left hsmall.le 3).trans (le_max_right altD_large altD_small)
  let elemD : Fin altD → alternatingGroup (Fin r) := fun j =>
    if hj : j.1 < r ^ 3 then gen3 (idxTriples ⟨j.1, hj⟩) else 1
  have helemD_cube : ∀ j : Fin altD, elemD j ^ 3 = 1 := fun j => by
    dsimp only [elemD]; split_ifs
    · exact hgen3_cube _
    · simp
  let ψ : ∀ j : Fin altD, CyclicProd 1 (fun _ => 3) →* alternatingGroup (Fin r) := fun j =>
    { toFun := fun a => elemD j ^ (Multiplicative.toAdd a 0).val
      map_one' := by simp [ZMod.val_zero]
      map_mul' := fun a c => by
        simp only [toAdd_mul, Pi.add_apply, ← pow_add, ZMod.val_add]
        have hdiv := Nat.div_add_mod ((Multiplicative.toAdd a 0).val + (Multiplicative.toAdd c 0).val) 3
        conv_rhs => rw [← hdiv, pow_add, pow_mul, helemD_cube j, one_pow, one_mul] }
  have helemD_mem : ∀ j : Fin altD, elemD j ∈ (ψ j).range := fun j => by
    refine ⟨Multiplicative.ofAdd (fun _ => (1 : ZMod 3)), ?_⟩
    have : Fact (1 < 3) := ⟨by norm_num⟩
    simp only [ψ, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, ZMod.val_one, pow_one]
  refine ⟨fun _ => 1, fun _ _ => 3, fun _ _ => ⟨by norm_num⟩, ψ, ?_, ?_⟩
  · intro j
    have hlog3 : Nat.log 2 3 = 1 :=
      (Nat.log_eq_iff (Or.inr ⟨by norm_num, by norm_num⟩)).mpr ⟨by norm_num, by norm_num⟩
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one, hlog3]
    omega
  · intro f hf
    have hfacD : ∀ g : alternatingGroup (Fin r),
        ∃ l : List (Σ j : Fin altD, (ψ j).range),
          l.length ≤ r ∧ (l.map fun p => (p.2 : alternatingGroup (Fin r))).prod = g := by
      intro g
      obtain ⟨l, hllen, hlprod⟩ := hfac3 g
      refine ⟨l.map fun i => ⟨⟨i.1, lt_of_lt_of_le i.isLt hr3_le⟩,
          ⟨elemD ⟨i.1, lt_of_lt_of_le i.isLt hr3_le⟩, helemD_mem _⟩⟩,
        by simpa using hllen, ?_⟩
      rw [List.map_map]
      simpa [elemD, Function.comp_def] using hlprod
    have hbound := sum_projPerp_of_bounded_factorization (P := r) (by omega)
      (fun j => (ψ j).range) hfacD hf
    have hD_posR : (0 : ℝ) < (altD : ℝ) := Nat.cast_pos.mpr one_le_altD
    have hmax_posR : (0 : ℝ) < (max altP_large altR0 : ℝ) :=
      lt_of_lt_of_le (Nat.cast_pos.mpr one_le_altP_large) (le_max_left _ _)
    have hr_posR : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
    have hr_le : (r : ℝ) ≤ (max altP_large altR0 : ℝ) :=
      (Nat.cast_le (α := ℝ).mpr hsmall.le).trans (le_max_right _ _)
    have hsq : (r : ℝ) ^ 2 ≤ (max altP_large altR0 : ℝ) ^ 2 := by nlinarith
    have h1 : 2 * (r : ℝ) ^ 2 ≤ 8 * 70 ^ 2 * (max altP_large altR0 : ℝ) ^ 2 := by nlinarith
    have hdenom : 2 * (r : ℝ) ^ 2 * (altD : ℝ) ≤
        8 * 70 ^ 2 * (max altP_large altR0 : ℝ) ^ 2 * (altD : ℝ) :=
      mul_le_mul_of_nonneg_right h1 hD_posR.le
    rw [le_div_iff₀ hD_posR]
    dsimp only [altC]
    have hbig_pos : (0 : ℝ) < 8 * 70 ^ 2 * (max altP_large altR0 : ℝ) ^ 2 * (altD : ℝ) :=
      mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hmax_posR)) hD_posR
    have h2r_pos : (0 : ℝ) < 2 * (r : ℝ) ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos hr_posR)
    have hmul : 1 / (8 * 70 ^ 2 * (max altP_large altR0 : ℝ) ^ 2 * (altD : ℝ)) * normSq f * (altD : ℝ) ≤
        1 / (2 * (r : ℝ) ^ 2) * normSq f := by
      have hinv : (altD : ℝ) / (8 * 70 ^ 2 * (max altP_large altR0 : ℝ) ^ 2 * (altD : ℝ)) ≤
          1 / (2 * (r : ℝ) ^ 2) := by
        rw [div_le_div_iff₀ hbig_pos h2r_pos]
        nlinarith
      have hrew : 1 / (8 * 70 ^ 2 * (max altP_large altR0 : ℝ) ^ 2 * (altD : ℝ)) * normSq f * (altD : ℝ) =
          ((altD : ℝ) / (8 * 70 ^ 2 * (max altP_large altR0 : ℝ) ^ 2 * (altD : ℝ))) * normSq f := by ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_right hinv (normSq_nonneg f)
    have hbound' : 1 / (2 * (r : ℝ) ^ 2) * normSq f ≤
        ∑ j : Fin altD, normSq (projPerp (ψ j).range f) := by
      rw [one_div_mul_eq_div, div_le_iff₀ h2r_pos]
      linarith
    exact hmul.trans hbound'

/-- Large range `altR0 ≤ r` of `alt_single_factor_abelian_cover`. -/
private lemma alt_single_factor_large (hKass : KassabovGridShiftKazhdan)
    {r : ℕ} (hlarge : altR0 ≤ r) :
    ∃ (len : Fin altD → ℕ)
      (ord : ∀ j : Fin altD, Fin (len j) → ℕ)
      (_ : ∀ j i, NeZero (ord j i))
      (ψ : ∀ j : Fin altD, CyclicProd (len j) (ord j) →* alternatingGroup (Fin r)),
      (∀ j : Fin altD, Nat.log 2 (∏ i : Fin (len j), ord j i) ≤ 10 * r) ∧
      ∀ f : alternatingGroup (Fin r) → ℝ, IsZeroMean f →
        altC * normSq f ≤
          (∑ j : Fin altD, normSq (projPerp (ψ j).range f)) / (altD : ℝ) := by
  have hex_m : ∃ m : ℕ, (2 * m + 1) ^ 6 ≤ r ∧ r < (2 * (m + 1) + 1) ^ 6 := by
    let S : Set ℕ := {m | r < (2 * m + 1) ^ 6}
    have hSne : S.Nonempty := ⟨r, by
      show r < (2 * r + 1) ^ 6
      have h1 : (2 * r + 1) ^ 1 ≤ (2 * r + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
      rw [pow_one] at h1
      omega⟩
    let m₀ := Nat.find hSne
    have hm₀_gt : r < (2 * m₀ + 1) ^ 6 := Nat.find_spec hSne
    have hm₀_pos : 0 < m₀ := by
      by_contra h0
      have hm0 : m₀ = 0 := by omega
      rw [hm0] at hm₀_gt
      have h1 := one_le_altR0
      omega
    have hprev : (2 * (m₀ - 1) + 1) ^ 6 ≤ r := not_lt.mp (Nat.find_min hSne (by omega))
    exact ⟨m₀ - 1, hprev, by simpa [Nat.sub_add_cancel hm₀_pos] using hm₀_gt⟩
  obtain ⟨m, hm_le, hm_gt⟩ := hex_m
  let k : ℕ := 2 * m + 1
  have hk_odd : Odd k := ⟨m, rfl⟩
  have hk_big : 10 ^ 6 < k := by
    by_contra hle
    push Not at hle
    have hle2 : 2 * (m + 1) + 1 ≤ 10 ^ 6 + 1 := by
      dsimp only [k] at hle
      omega
    have hpow : (2 * (m + 1) + 1) ^ 6 ≤ altR0 := Nat.pow_le_pow_left hle2 6
    omega
  let h : ℕ := k ^ 6
  have hh_le_r : h ≤ r := hm_le
  have hr_le_64h : r ≤ 64 * h := by
    have hk2 : 2 * (m + 1) + 1 ≤ 2 * k := by dsimp only [k]; omega
    have hpow : (2 * (m + 1) + 1) ^ 6 ≤ (2 * k) ^ 6 := Nat.pow_le_pow_left hk2 6
    have h64 : (2 * k) ^ 6 = 64 * h := by dsimp only [h]; ring
    omega
  have hh4_pos : 1 ≤ h / 4 := by
    have hk10 : 10 ≤ k := by omega
    have : 10 ^ 6 ≤ h := Nat.pow_le_pow_left hk10 6
    omega
  have hr_lt_400 : r < 400 * (h / 4) := by
    have : 4 * (h / 4) + 3 ≥ h := by omega
    have hk10 : 10 ≤ k := by omega
    have : 10 ^ 6 ≤ h := Nat.pow_le_pow_left hk10 6
    omega
  let cell : Fin r → Fin 400 := fun x =>
    ⟨x.1 / (h / 4), Nat.div_lt_of_lt_mul (lt_of_lt_of_le x.isLt (by linarith : r ≤ (h / 4) * 400))⟩
  have hcell_card : ∀ c : Fin 400, (Finset.univ.filter fun x : Fin r => cell x = c).card ≤ h / 4 := by
    intro c
    have hsub : Finset.univ.filter (fun x : Fin r => cell x = c) ⊆
        (Finset.range (h / 4)).attach.image (fun j =>
          if hlt : c.1 * (h / 4) + j.1 < r then ⟨c.1 * (h / 4) + j.1, hlt⟩ else ⟨0, by omega⟩) := by
      intro x hx
      have hxc : x.1 / (h / 4) = c.1 := congrArg Fin.val (Finset.mem_filter.mp hx).2
      have hmod : x.1 % (h / 4) < h / 4 := Nat.mod_lt x.1 (by omega)
      refine Finset.mem_image.mpr ⟨⟨x.1 % (h / 4), Finset.mem_range.mpr hmod⟩,
        Finset.mem_attach _ _, ?_⟩
      have heq : c.1 * (h / 4) + x.1 % (h / 4) = x.1 := by
        rw [← hxc, mul_comm]; exact Nat.div_add_mod x.1 (h / 4)
      have hlt : c.1 * (h / 4) + x.1 % (h / 4) < r := heq.symm ▸ x.isLt
      simp only [hlt, ↓reduceDIte]
      exact Fin.ext heq
    calc
      (Finset.univ.filter fun x : Fin r => cell x = c).card
          ≤ ((Finset.range (h / 4)).attach.image _).card := Finset.card_le_card hsub
      _ ≤ (Finset.range (h / 4)).attach.card := Finset.card_image_le
      _ = h / 4 := by simp
  have hex_Hset : ∀ q : Fin 4 → Fin 400, ∃ S : Finset (Fin r),
      S.card = h ∧ ∀ x : Fin r, (∃ i : Fin 4, cell x = q i) → x ∈ S := by
    intro q
    let U : Finset (Fin r) := Finset.univ.filter fun x => ∃ i : Fin 4, cell x = q i
    have hU_card : U.card ≤ h := by
      have hsub : U ⊆ Finset.univ.biUnion (fun i : Fin 4 =>
          Finset.univ.filter fun x : Fin r => cell x = q i) := by
        intro x hx
        rcases (Finset.mem_filter.mp hx).2 with ⟨i, hi⟩
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hi⟩⟩
      calc
        U.card ≤ (Finset.univ.biUnion fun i : Fin 4 =>
            Finset.univ.filter fun x : Fin r => cell x = q i).card := Finset.card_le_card hsub
        _ ≤ ∑ i : Fin 4, (Finset.univ.filter fun x : Fin r => cell x = q i).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _i : Fin 4, (h / 4) := Finset.sum_le_sum fun i _ => hcell_card (q i)
        _ = 4 * (h / 4) := by simp
        _ ≤ h := Nat.mul_div_le h 4
    have hcompl_card : h - U.card ≤ (Finset.univ \ U).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨extra, hextra_sub, hextra_card⟩ := Finset.exists_subset_card_eq hcompl_card
    refine ⟨U ∪ extra, ?_, fun x hx => Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)⟩
    have hdisj : Disjoint U extra :=
      Finset.disjoint_left.mpr fun x hxU hxe => (Finset.mem_sdiff.mp (hextra_sub hxe)).2 hxU
    rw [Finset.card_union_of_disjoint hdisj, hextra_card]
    omega
  choose Hset hHset_card hHset_cov using hex_Hset
  let eGrid (q : Fin 4 → Fin 400) : (Fin 6 → Fin k) ≃ Hset q :=
    (Fintype.equivFinOfCardEq (n := h) (by simp [h])).trans
      (Fintype.equivFinOfCardEq (n := h) (by rw [Fintype.card_coe, hHset_card q])).symm
  let altCongr (q : Fin 4 → Fin 400) :
      alternatingGroup (Fin 6 → Fin k) ≃* alternatingGroup (Hset q) :=
    { toFun := fun g => ⟨Equiv.permCongr (eGrid q) g.1, by
        rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_permCongr]
        exact Equiv.Perm.mem_alternatingGroup.mp g.2⟩
      invFun := fun g => ⟨Equiv.permCongr (eGrid q).symm g.1, by
        rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_permCongr]
        exact Equiv.Perm.mem_alternatingGroup.mp g.2⟩
      left_inv := fun g => by apply Subtype.ext; ext x; simp
      right_inv := fun g => by apply Subtype.ext; ext x; simp
      map_mul' := fun g₁ g₂ => by apply Subtype.ext; ext x; simp [Equiv.Perm.mul_apply] }
  let embedAlt (q : Fin 4 → Fin 400) : alternatingGroup (Fin 6 → Fin k) →* alternatingGroup (Fin r) :=
    (alternatingGroup.ofSubtype (Hset q)).comp (altCongr q).toMonoidHom
  have hcard_q : Fintype.card (Fin 4 → Fin 400) = 400 ^ 4 := by simp
  let eQ : Fin (400 ^ 4) ≃ (Fin 4 → Fin 400) := (Fintype.equivFinOfCardEq hcard_q).symm
  have hD_large_le : altD_large ≤ altD := le_max_left _ _
  let ψ : ∀ j : Fin altD, CyclicProd (k ^ 5) (fun _ => k) →* alternatingGroup (Fin r) := fun j =>
    if hj : j.1 < altD_large then
      let p := finProdFinEquiv.symm (⟨j.1, hj⟩ : Fin (400 ^ 4 * 6))
      (embedAlt (eQ p.1)).comp (gridShiftHom k hk_odd p.2)
    else 1
  have : NeZero k := ⟨by omega⟩
  refine ⟨fun _ => k ^ 5, fun _ _ => k, fun _ _ => inferInstance, ψ, ?_, ?_⟩
  · intro j
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hlog_k_le : Nat.log 2 k + 1 ≤ k := by
      have hlt := Nat.lt_two_pow_self (n := k)
      have hle : Nat.log 2 k < k := (Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mpr hlt
      omega
    have hk_pow2 : k ≤ 2 ^ k := by
      have h1 := (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) k).le
      exact h1.trans (Nat.pow_le_pow_right (by norm_num) hlog_k_le)
    have hpow_le : k ^ (k ^ 5) ≤ 2 ^ h := by
      calc
        k ^ (k ^ 5) ≤ (2 ^ k) ^ (k ^ 5) := Nat.pow_le_pow_left hk_pow2 _
        _ = 2 ^ (k * k ^ 5) := by rw [← pow_mul]
        _ = 2 ^ h := by dsimp only [h]; ring_nf
    have hlog_le : Nat.log 2 (k ^ (k ^ 5)) ≤ h := by
      have := Nat.log_mono_right (b := 2) hpow_le
      rwa [Nat.log_pow (by norm_num : 1 < 2)] at this
    omega
  · intro f hf
    have hfacA : ∀ σ : alternatingGroup (Fin r),
        ∃ l : List (Σ q : Fin (400 ^ 4), (embedAlt (eQ q)).range),
          l.length ≤ altP_large ∧ (l.map fun p => (p.2 : alternatingGroup (Fin r))).prod = σ := by
      intro σ
      obtain ⟨factors, hflen, hfprod, hfsp⟩ := even_perm_cell_factorization cell σ
      have hmem_range : ∀ g ∈ factors, ∃ q : Fin (400 ^ 4), g ∈ (embedAlt (eQ q)).range := by
        intro g hg
        rcases hfsp g hg with ⟨c₁, c₂, c₃, c₄, hc⟩
        let qTuple : Fin 4 → Fin 400 := ![c₁, c₂, c₃, c₄]
        let qIdx := eQ.symm qTuple
        refine ⟨qIdx, ?_⟩
        have hsupp : g.1.support ⊆ Hset (eQ qIdx) := by
          intro x hx
          rw [eQ.apply_symm_apply]
          refine hHset_cov qTuple x ?_
          rcases hc x hx with h1 | h2 | h3 | h4
          · exact ⟨0, h1⟩
          · exact ⟨1, h2⟩
          · exact ⟨2, h3⟩
          · exact ⟨3, h4⟩
        have hg_sub : g ∈ (alternatingGroup.ofSubtype (Hset (eQ qIdx))).range :=
          (alternatingGroup.mem_range_ofSubtype_iff (Hset (eQ qIdx)) g).mpr hsupp
        rcases hg_sub with ⟨g₀, hg₀⟩
        refine ⟨(altCongr (eQ qIdx)).symm g₀, ?_⟩
        change alternatingGroup.ofSubtype (Hset (eQ qIdx))
          (altCongr (eQ qIdx) ((altCongr (eQ qIdx)).symm g₀)) = g
        rw [(altCongr (eQ qIdx)).apply_symm_apply, hg₀]
      let liftList : ∀ F : List (alternatingGroup (Fin r)),
          (∀ g ∈ F, ∃ q : Fin (400 ^ 4), g ∈ (embedAlt (eQ q)).range) →
          List (Σ q : Fin (400 ^ 4), (embedAlt (eQ q)).range) := fun F hF =>
        F.pmap (fun g hg => ⟨Classical.choose hg, ⟨g, Classical.choose_spec hg⟩⟩) hF
      refine ⟨liftList factors hmem_range, ?_, ?_⟩
      · have : (liftList factors hmem_range).length = factors.length := List.length_pmap
        rw [this]; exact hflen
      · have hmap : ∀ (F : List (alternatingGroup (Fin r)))
            (hF : ∀ g ∈ F, ∃ q : Fin (400 ^ 4), g ∈ (embedAlt (eQ q)).range),
            (liftList F hF).map (fun p => (p.2 : alternatingGroup (Fin r))) = F := by
          intro F
          induction F with
          | nil => intro _; rfl
          | cons g tl ih =>
            intro hF
            simp only [liftList, List.pmap, List.map_cons, ih]
        rw [hmap factors hmem_range, hfprod]
    have hA_sum := sum_projPerp_of_bounded_factorization (P := altP_large) one_le_altP_large
      (fun q : Fin (400 ^ 4) => (embedAlt (eQ q)).range) hfacA hf
    have hlift_q : ∀ q : Fin (400 ^ 4),
        (1 / (4 * 70 ^ 2 : ℝ)) * normSq (projPerp (embedAlt (eQ q)).range f) ≤
          ∑ d : Fin 6, normSq (projPerp
            (((embedAlt (eQ q)).comp (gridShiftHom k hk_odd d)).range) f) := fun q =>
      alt_large_lift_block hKass hk_odd hk_big (embedAlt (eQ q))
        (alternatingGroup.ofSubtype_injective.comp (altCongr (eQ q)).injective) f
    have hsum_qd :
        ∑ q : Fin (400 ^ 4), ∑ d : Fin 6,
          normSq (projPerp (((embedAlt (eQ q)).comp (gridShiftHom k hk_odd d)).range) f) ≤
        ∑ j : Fin altD, normSq (projPerp (ψ j).range f) := by
      let gProd : Fin (400 ^ 4) × Fin 6 → ℝ := fun p =>
        normSq (projPerp (((embedAlt (eQ p.1)).comp (gridShiftHom k hk_odd p.2)).range) f)
      change ∑ q : Fin (400 ^ 4), ∑ d : Fin 6, gProd (q, d) ≤ _
      rw [← Fintype.sum_prod_type gProd]
      let embD : Fin (400 ^ 4) × Fin 6 ↪ Fin altD :=
        ⟨fun p => ⟨(finProdFinEquiv p).1, lt_of_lt_of_le (finProdFinEquiv p).isLt hD_large_le⟩,
          fun p₁ p₂ h => finProdFinEquiv.injective (Fin.ext (congrArg (Fin.val : Fin altD → ℕ) h))⟩
      have hperp_congr : ∀ {H₁ H₂ : Subgroup (alternatingGroup (Fin r))} [Fintype H₁] [Fintype H₂],
          H₁ = H₂ → projPerp H₁ f = projPerp H₂ f := by
        rintro H₁ _ inst1 inst2 rfl
        cases Subsingleton.elim inst1 inst2
        rfl
      have hmatch : ∀ p : Fin (400 ^ 4) × Fin 6,
          gProd p = normSq (projPerp (ψ (embD p)).range f) := by
        intro p
        have hlt : (embD p).1 < altD_large := (finProdFinEquiv p).isLt
        have hsymm : finProdFinEquiv.symm (⟨(embD p).1, hlt⟩ : Fin (400 ^ 4 * 6)) = p :=
          finProdFinEquiv.symm_apply_apply p
        have hψ_eq : ψ (embD p) = (embedAlt (eQ p.1)).comp (gridShiftHom k hk_odd p.2) := by
          simp only [ψ, hlt, ↓reduceDIte, hsymm]
        exact congrArg normSq (hperp_congr (congrArg MonoidHom.range hψ_eq.symm))
      simp_rw [hmatch]
      rw [← Finset.sum_image (f := fun j : Fin altD => normSq (projPerp (ψ j).range f))
        (fun _ _ _ _ h => embD.injective h)]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ => normSq_nonneg _
    have hcomb : (1 / (4 * 70 ^ 2 : ℝ)) * (∑ q : Fin (400 ^ 4),
        normSq (projPerp (embedAlt (eQ q)).range f)) ≤
        ∑ j : Fin altD, normSq (projPerp (ψ j).range f) := by
      rw [Finset.mul_sum]
      exact (Finset.sum_le_sum fun q _ => hlift_q q).trans hsum_qd
    have hD_posR : (0 : ℝ) < (altD : ℝ) := Nat.cast_pos.mpr one_le_altD
    have hmax_posR : (0 : ℝ) < (max altP_large altR0 : ℝ) :=
      lt_of_lt_of_le (Nat.cast_pos.mpr one_le_altP_large) (le_max_left _ _)
    have hP_posR : (0 : ℝ) < (altP_large : ℝ) := Nat.cast_pos.mpr one_le_altP_large
    rw [le_div_iff₀ hD_posR]
    dsimp only [altC]
    have hP_le : (altP_large : ℝ) ≤ (max altP_large altR0 : ℝ) := le_max_left _ _
    have hP_sq : (altP_large : ℝ) ^ 2 ≤ (max altP_large altR0 : ℝ) ^ 2 :=
      pow_le_pow_left₀ hP_posR.le hP_le 2
    have hbig_pos : (0 : ℝ) < 8 * 70 ^ 2 * (max altP_large altR0 : ℝ) ^ 2 * (altD : ℝ) :=
      mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hmax_posR)) hD_posR
    have hP2_pos : (0 : ℝ) < 2 * (altP_large : ℝ) ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos hP_posR)
    have h8P2_pos : (0 : ℝ) < 8 * 70 ^ 2 * (altP_large : ℝ) ^ 2 :=
      mul_pos (by norm_num) (sq_pos_of_pos hP_posR)
    have hstep : 1 / (8 * 70 ^ 2 * (max altP_large altR0 : ℝ) ^ 2 * (altD : ℝ)) * normSq f * (altD : ℝ) ≤
        (1 / (4 * 70 ^ 2 : ℝ)) * (1 / (2 * (altP_large : ℝ) ^ 2) * normSq f) := by
      have h1 : (altD : ℝ) / (8 * 70 ^ 2 * (max altP_large altR0 : ℝ) ^ 2 * (altD : ℝ)) ≤
          1 / (8 * 70 ^ 2 * (altP_large : ℝ) ^ 2) := by
        rw [div_le_div_iff₀ hbig_pos h8P2_pos, one_mul,
          mul_comm (8 * 70 ^ 2 * (max altP_large altR0 : ℝ) ^ 2)]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hP_sq (by norm_num)) hD_posR.le
      have hLrew : 1 / (8 * 70 ^ 2 * (max altP_large altR0 : ℝ) ^ 2 * (altD : ℝ)) * normSq f * (altD : ℝ) =
          ((altD : ℝ) / (8 * 70 ^ 2 * (max altP_large altR0 : ℝ) ^ 2 * (altD : ℝ))) * normSq f := by ring
      have hRrew : (1 / (4 * 70 ^ 2 : ℝ)) * (1 / (2 * (altP_large : ℝ) ^ 2) * normSq f) =
          (1 / (8 * 70 ^ 2 * (altP_large : ℝ) ^ 2)) * normSq f := by ring
      rw [hLrew, hRrew]
      exact mul_le_mul_of_nonneg_right h1 (normSq_nonneg f)
    have hA_sum' : 1 / (2 * (altP_large : ℝ) ^ 2) * normSq f ≤
        ∑ q : Fin (400 ^ 4), normSq (projPerp (embedAlt (eQ q)).range f) := by
      rw [one_div_mul_eq_div, div_le_iff₀ hP2_pos]
      linarith
    exact hstep.trans ((mul_le_mul_of_nonneg_left hA_sum' (by norm_num)).trans hcomb)

/-- **Single Alternating Factor Abelian Cover (`alternating.md` §1):**
Assuming `KassabovGridShiftKazhdan`, there exist absolute constants `D_alt ≥ 1` and
`c_alt : ℝ` (`0 < c_alt ≤ 1`) such that for EVERY `r ≥ 5`, there exist `D_alt` cyclic-product
homomorphisms `ψ_j : CyclicProd (k_j) (ord_j) →* alternatingGroup (Fin r)` with
`∏ i, ord_j i ≤ 2 ^ (10 * r)` and uniform average squared-distance bound
`c_alt * normSq f ≤ (∑ j : Fin D_alt, normSq (projPerp (ψ_j).range f)) / D_alt`! -/
theorem alt_single_factor_abelian_cover (hKass : KassabovGridShiftKazhdan) :
    ∃ (D_alt : ℕ) (c_alt : ℝ),
      1 ≤ D_alt ∧ 0 < c_alt ∧ c_alt ≤ 1 ∧
      ∀ (r : ℕ), 5 ≤ r →
        ∃ (len : Fin D_alt → ℕ)
          (ord : ∀ j : Fin D_alt, Fin (len j) → ℕ)
          (_ : ∀ j i, NeZero (ord j i))
          (ψ : ∀ j : Fin D_alt, CyclicProd (len j) (ord j) →* alternatingGroup (Fin r)),
          (∀ j : Fin D_alt, Nat.log 2 (∏ i : Fin (len j), ord j i) ≤ 10 * r) ∧
          ∀ f : alternatingGroup (Fin r) → ℝ, IsZeroMean f →
            c_alt * normSq f ≤
              (∑ j : Fin D_alt, normSq (projPerp (ψ j).range f)) / (D_alt : ℝ) := by
  have hc_pos : 0 < altC := by
    dsimp only [altC]
    have h1 : (0 : ℝ) < (max altP_large altR0 : ℝ) :=
      lt_of_lt_of_le (Nat.cast_pos.mpr one_le_altP_large) (le_max_left _ _)
    have h2 : (0 : ℝ) < (altD : ℝ) := Nat.cast_pos.mpr one_le_altD
    exact div_pos one_pos (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos h1)) h2)
  have hc_le1 : altC ≤ 1 := by
    dsimp only [altC]
    have h1 : (1 : ℝ) ≤ (max altP_large altR0 : ℝ) :=
      (Nat.one_le_cast.mpr one_le_altP_large).trans (le_max_left _ _)
    have h2 : (1 : ℝ) ≤ (altD : ℝ) := Nat.one_le_cast.mpr one_le_altD
    have hden : (1 : ℝ) ≤ 8 * 70 ^ 2 * (max altP_large altR0 : ℝ) ^ 2 * (altD : ℝ) := by nlinarith
    exact div_le_one_of_le₀ hden (by linarith)
  refine ⟨altD, altC, one_le_altD, hc_pos, hc_le1, fun r hr5 => ?_⟩
  by_cases hsmall : r < altR0
  · exact alt_single_factor_small hr5 hsmall
  · exact alt_single_factor_large hKass (not_lt.mp hsmall)

private lemma zmod_cast_zero {m n : ℕ} (h : m = n) :
    cast (congrArg ZMod h) (0 : ZMod m) = 0 := by
  subst h; rfl

private lemma zmod_cast_add {m n : ℕ} (h : m = n) (x y : ZMod m) :
    cast (congrArg ZMod h) (x + y) = cast (congrArg ZMod h) x + cast (congrArg ZMod h) y := by
  subst h; rfl

private lemma zmod_cast_cast {m n : ℕ} (h₁ : m = n) (h₂ : n = m) (x : ZMod m) :
    cast (congrArg ZMod h₂) (cast (congrArg ZMod h₁) x) = x := by
  subst h₁; rfl

/-- **Alternating Product Theorem (`alternating.md` §2):**
Assuming `GabberGalilBound` and `KassabovGridShiftKazhdan`, there is an absolute constant
`altConst ≥ 1` such that for EVERY `b : ℕ` and `r : Fin b → ℕ` with `∀ ν, 5 ≤ r ν`,
the direct product `∏ ν : Fin b, alternatingGroup (Fin (r ν))` has a good list of length
`≤ altConst * (1 + ∑ ν : Fin b, r ν)`! -/
theorem alt_product_good_list (hGG : GabberGalilBound) (hKass : KassabovGridShiftKazhdan) :
    ∃ altConst : ℕ, 1 ≤ altConst ∧
      ∀ (b : ℕ) (r : Fin b → ℕ), (∀ ν : Fin b, 5 ≤ r ν) →
        ∃ (m : ℕ) (S : Fin m → (∀ ν : Fin b, alternatingGroup (Fin (r ν)))),
          m ≤ altConst * (1 + ∑ ν : Fin b, r ν) ∧ IsGoodList S := by
  classical
  obtain ⟨D_alt, c_alt, hD1, hc_pos, hc_le1, hcover⟩ := alt_single_factor_abelian_cover hKass
  -- Pick natural `M_alt ≥ 1` with `1 / M_alt ≤ (7 / 32) * c_alt`.
  obtain ⟨M_alt, hM_gt⟩ := exists_nat_gt (32 / (7 * c_alt))
  have hM1 : 1 ≤ M_alt := by
    have : (1 : ℝ) < 32 / (7 * c_alt) := by
      rw [one_lt_div (by positivity)]; linarith
    have : (1 : ℝ) < (M_alt : ℝ) := this.trans hM_gt
    exact_mod_cast this.le
  have hM_bound : (1 : ℝ) / (M_alt : ℝ) ≤ (7 / 32 : ℝ) * c_alt := by
    have hM_pos : (0 : ℝ) < (M_alt : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_le_iff₀ hM_pos]
    have h1 : 32 < (M_alt : ℝ) * (7 * c_alt) := by
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 7 * c_alt)).mp hM_gt
      linarith
    linarith
  -- Absolute constant `altConst := ampConst * (D_alt * 64 * 14) * M_alt ^ ampExp`.
  let altConst : ℕ := ampConst * (D_alt * 64 * 14) * M_alt ^ ampExp
  have halt1 : 1 ≤ altConst := by
    have h2 : 1 ≤ M_alt ^ ampExp := Nat.one_le_pow ampExp M_alt hM1
    exact Nat.mul_pos (Nat.mul_pos one_le_ampConst (by nlinarith)) h2
  refine ⟨altConst, halt1, fun b r hr5 => ?_⟩
  let Q : Fin b → Type := fun ν => alternatingGroup (Fin (r ν))
  -- Apply `hcover` to each factor `ν : Fin b`.
  choose len ord instNZ ψ hlog_ord hdist_ν using fun ν => hcover (r ν) (hr5 ν)
  let : ∀ ν j i, NeZero (ord ν j i) := instNZ
  -- For each column `j : Fin D_alt`, combine the `b` cyclic-product homs `ψ ν j` into one
  -- homomorphism `Ψ j : CyclicProd (∑ ν, len ν j) ord_all →* (∀ ν, Q ν)`!
  let totLen (j : Fin D_alt) : ℕ := ∑ ν : Fin b, len ν j
  let eIdx (j : Fin D_alt) : (Σ ν : Fin b, Fin (len ν j)) ≃ Fin (totLen j) :=
    Fintype.equivFinOfCardEq (by simp [totLen])
  let ordAll (j : Fin D_alt) : Fin (totLen j) → ℕ := fun idx =>
    let p := (eIdx j).symm idx
    ord p.1 j p.2
  have : ∀ j idx, NeZero (ordAll j idx) := fun j idx => instNZ _ j _
  have hord_eq : ∀ (j : Fin D_alt) (ν : Fin b) (i : Fin (len ν j)),
      ordAll j (eIdx j ⟨ν, i⟩) = ord ν j i := fun j ν i => by
    dsimp only [ordAll]
    rw [(eIdx j).symm_apply_apply ⟨ν, i⟩]
  let Ψ : ∀ j : Fin D_alt, CyclicProd (totLen j) (ordAll j) →* (∀ ν : Fin b, Q ν) := fun j =>
    { toFun := fun a ν =>
        ψ ν j (Multiplicative.ofAdd fun i =>
          cast (congrArg ZMod (hord_eq j ν i)) (Multiplicative.toAdd a (eIdx j ⟨ν, i⟩)))
      map_one' := by
        funext ν
        have hzero : (fun i : Fin (len ν j) =>
            cast (congrArg ZMod (hord_eq j ν i))
              (Multiplicative.toAdd (1 : CyclicProd (totLen j) (ordAll j)) (eIdx j ⟨ν, i⟩))) = 0 :=
          funext fun i => zmod_cast_zero (hord_eq j ν i)
        rw [hzero, ofAdd_zero, map_one]; rfl
      map_mul' := fun a c => by
        funext ν
        have hadd : (fun i : Fin (len ν j) =>
            cast (congrArg ZMod (hord_eq j ν i))
              (Multiplicative.toAdd (a * c) (eIdx j ⟨ν, i⟩))) =
            (fun i => cast (congrArg ZMod (hord_eq j ν i))
              (Multiplicative.toAdd a (eIdx j ⟨ν, i⟩))) +
            (fun i => cast (congrArg ZMod (hord_eq j ν i))
              (Multiplicative.toAdd c (eIdx j ⟨ν, i⟩))) :=
          funext fun i => zmod_cast_add (hord_eq j ν i) _ _
        rw [hadd, ofAdd_add, map_mul]; rfl }
  -- Bound `Nat.log 2 (∏ idx, ordAll j idx) + 3 ≤ 14 * (1 + ∑ ν, r ν)`!
  let W : ℕ := 14 * (1 + ∑ ν : Fin b, r ν)
  have hW_bound : ∀ j : Fin D_alt, Nat.log 2 (∏ idx : Fin (totLen j), ordAll j idx) + 3 ≤ W := by
    intro j
    have hprod_eq : ∏ idx : Fin (totLen j), ordAll j idx =
        ∏ ν : Fin b, ∏ i : Fin (len ν j), ord ν j i := by
      rw [← Fintype.prod_equiv (eIdx j)
        (fun p : Σ ν : Fin b, Fin (len ν j) => ord p.1 j p.2)
        (fun idx : Fin (totLen j) => ordAll j idx)
        (fun p => by dsimp only [ordAll]; rw [(eIdx j).symm_apply_apply p])]
      exact Fintype.prod_sigma _
    have hprod_le : ∏ idx : Fin (totLen j), ordAll j idx ≤ 2 ^ (∑ ν : Fin b, (10 * r ν + 1)) := by
      rw [hprod_eq, ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_le_prod fun ν _ => ?_
      have h1 := (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (∏ i : Fin (len ν j), ord ν j i)).le
      exact h1.trans (Nat.pow_le_pow_right (by norm_num) (by have := hlog_ord ν j; omega))
    have hlog_le : Nat.log 2 (∏ idx : Fin (totLen j), ordAll j idx) ≤ ∑ ν : Fin b, (10 * r ν + 1) := by
      have := Nat.log_mono_right (b := 2) hprod_le
      rwa [Nat.log_pow (by norm_num : 1 < 2)] at this
    have hsum_le : ∑ ν : Fin b, (10 * r ν + 1) ≤ 11 * ∑ ν : Fin b, r ν := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun ν _ => ?_
      have := hr5 ν
      omega
    dsimp only [W]
    omega
  -- Build column lists of common length `L_col := 64 * W` with bias `≤ 3/4` on `H j := (Ψ j).range`!
  let L_col : ℕ := 64 * W
  have hL_pos : 0 < L_col := by dsimp only [L_col, W]; omega
  let H : Fin D_alt → Subgroup (∀ ν : Fin b, Q ν) := fun j => (Ψ j).range
  have hcol_ex : ∀ j : Fin D_alt, ∃ col : Fin L_col → H j, HasBias col (3 / 4) := by
    intro j
    obtain ⟨S_ab, hS_ab⟩ := exists_good_list_cyclicProd (totLen j) (ordAll j)
    have hlen_le : 64 * (Nat.log 2 (∏ idx : Fin (totLen j), ordAll j idx) + 3) ≤ L_col :=
      Nat.mul_le_mul_left 64 (hW_bound j)
    have hpad := hasBias_repeatEven_good (by omega) hlen_le hS_ab
    exact ⟨fun k => (Ψ j).rangeRestrict (repeatEven (by omega) S_ab L_col k),
      hasBias_map_surjective (Ψ j).rangeRestrict (Ψ j).rangeRestrict_surjective hpad⟩
  choose col hcol using hcol_ex
  -- Prove average squared distance bound via `coordSlice_props`!
  have hdist : ∀ f : (∀ ν : Fin b, Q ν) → ℝ, IsZeroMean f →
      c_alt * normSq f ≤ (∑ j : Fin D_alt, normSq (projPerp (H j) f)) / (D_alt : ℝ) := by
    intro f hf
    obtain ⟨hsum_sl, horth_sl, hperp_sl, hcomm_sl⟩ := coordSlice_props Q f hf
    have hf_eq : f = fun x => ∑ ν : Fin b, coordSlice Q ν f x := funext hsum_sl
    have hnorm_f : normSq f = ∑ ν : Fin b, normSq (coordSlice Q ν f) := by
      conv_lhs => rw [hf_eq]; exact normSq_finset_sum_orth _ horth_sl
    -- For each `ν : Fin b`, coordinate subgroup `(coordEquiv Q ν) ((ψ ν j).range) ≤ H j`!
    have hsub_H : ∀ (ν : Fin b) (j : Fin D_alt),
        ((ψ ν j).range).map (coordEquiv Q ν).toMonoidHom ≤ (H j).subgroupOf (coordSubgroup Q ν) := by
      rintro ν j _ ⟨_, ⟨a, rfl⟩, rfl⟩
      -- Construct `a_all : CyclicProd (totLen j) (ordAll j)` supported only on slice `ν`!
      have hord_dep : ∀ (p : Σ μ : Fin b, Fin (len μ j)) (hp : p.1 = ν),
          ord ν j (hp ▸ p.2) = ord p.1 j p.2 := by
        rintro ⟨_, i⟩ rfl; rfl
      let a_all : ∀ idx : Fin (totLen j), ZMod (ordAll j idx) := fun idx =>
        let p := (eIdx j).symm idx
        if hp : p.1 = ν then
          cast (congrArg ZMod (hord_dep p hp)) (Multiplicative.toAdd a (hp ▸ p.2))
        else 0
      refine ⟨Multiplicative.ofAdd a_all, ?_⟩
      funext μ
      by_cases hμ : μ = ν
      · subst hμ
        change ψ μ j (Multiplicative.ofAdd fun i =>
            cast (congrArg ZMod (hord_eq j μ i)) (a_all (eIdx j ⟨μ, i⟩))) =
          Pi.mulSingle (M := Q) μ (ψ μ j a) μ
        rw [Pi.mulSingle_eq_same]
        congr 2
        funext i
        have hcast_id : ∀ (p : Σ τ : Fin b, Fin (len τ j)) (_ : p = ⟨μ, i⟩)
            (h1 : ord p.1 j p.2 = ord μ j i),
            cast (congrArg ZMod h1)
              (if h : p.1 = μ then cast (congrArg ZMod (hord_dep p h)) (Multiplicative.toAdd a (h ▸ p.2)) else 0) =
            Multiplicative.toAdd a i := by
          rintro _ rfl h1
          simp only [↓reduceDIte]
          exact zmod_cast_cast (hord_dep ⟨μ, i⟩ rfl) h1 _
        exact hcast_id ((eIdx j).symm (eIdx j ⟨μ, i⟩)) ((eIdx j).symm_apply_apply ⟨μ, i⟩) (hord_eq j μ i)
      · change ψ μ j (Multiplicative.ofAdd fun i =>
            cast (congrArg ZMod (hord_eq j μ i)) (a_all (eIdx j ⟨μ, i⟩))) =
          Pi.mulSingle (M := Q) ν (ψ ν j a) μ
        rw [Pi.mulSingle_eq_of_ne hμ]
        have hzero : (fun i : Fin (len μ j) =>
            cast (congrArg ZMod (hord_eq j μ i))
              (a_all (eIdx j ⟨μ, i⟩))) = 0 := by
          funext i
          have hcast_zero : ∀ (p : Σ τ : Fin b, Fin (len τ j)) (_ : p = ⟨μ, i⟩)
              (h1 : ord p.1 j p.2 = ord μ j i),
              cast (congrArg ZMod h1)
                (if h : p.1 = ν then cast (congrArg ZMod (hord_dep p h)) (Multiplicative.toAdd a (h ▸ p.2)) else 0) = 0 := by
            rintro _ rfl h1
            simp only [hμ, ↓reduceDIte]
            exact zmod_cast_zero h1
          exact hcast_zero ((eIdx j).symm (eIdx j ⟨μ, i⟩)) ((eIdx j).symm_apply_apply ⟨μ, i⟩) (hord_eq j μ i)
        rw [hzero, ofAdd_zero, map_one]
    -- Lift `hdist_ν ν` onto `coordSlice Q ν f` via `sum_projPerp_lift_subgroup`!
    have hslice_bound : ∀ ν : Fin b,
        c_alt * normSq (coordSlice Q ν f) ≤
          (∑ j : Fin D_alt, normSq (projPerp (H j) (coordSlice Q ν f))) / (D_alt : ℝ) := by
      intro ν
      let u := coordSlice Q ν f
      let eν := coordEquiv Q ν
      let K_j : Fin D_alt → Subgroup (∀ μ : Fin b, Q μ) := fun j =>
        (((ψ ν j).range).map eν.toMonoidHom).map (coordSubgroup Q ν).subtype
      have hK_le_coord : ∀ j, K_j j ≤ coordSubgroup Q ν := by
        rintro j _ ⟨x, _, rfl⟩; exact x.2
      have hK_le_H : ∀ j, K_j j ≤ H j := by
        rintro j _ ⟨x, hx, rfl⟩; exact hsub_H ν j hx
      have hcoord_bound : ∀ ϕ : coordSubgroup Q ν → ℝ, IsZeroMean ϕ →
          (c_alt * (D_alt : ℝ)) * normSq ϕ ≤
            ∑ j : Fin D_alt, normSq (projPerp ((K_j j).subgroupOf (coordSubgroup Q ν)) ϕ) := by
        intro ϕ hϕ
        let ϕ₀ : Q ν → ℝ := fun q => ϕ (eν q)
        have hϕ₀_zm : IsZeroMean ϕ₀ :=
          (Fintype.sum_equiv eν.toEquiv (fun q => ϕ (eν q)) ϕ (fun _ => rfl)).trans hϕ
        have hϕ₀_norm : normSq ϕ₀ = normSq ϕ :=
          Fintype.sum_equiv eν.toEquiv _ _ (fun _ => rfl)
        have hD_posR : (0 : ℝ) < (D_alt : ℝ) := Nat.cast_pos.mpr (by omega)
        have hd := (le_div_iff₀ hD_posR).mp (hdist_ν ν ϕ₀ hϕ₀_zm)
        rw [hϕ₀_norm] at hd
        have hterm_eq : ∀ j : Fin D_alt,
            normSq (projPerp (ψ ν j).range ϕ₀) =
              normSq (projPerp ((K_j j).subgroupOf (coordSubgroup Q ν)) ϕ) := by
          intro j
          let eSub : (ψ ν j).range ≃ (K_j j).subgroupOf (coordSubgroup Q ν) :=
            { toFun := fun g => ⟨eν g.1, ⟨eν g.1, ⟨g.1, g.2, rfl⟩, rfl⟩⟩
              invFun := fun g => ⟨eν.symm g.1, by
                rcases g.2 with ⟨x, ⟨y, hy, hyx⟩, hxg⟩
                have hx1 : x = g.1 := Subtype.ext hxg
                subst hx1
                have hy1 : y = eν.symm g.1 := by rw [← hyx]; exact (eν.symm_apply_apply y).symm
                exact hy1 ▸ hy⟩
              left_inv := fun g => Subtype.ext (eν.symm_apply_apply g.1)
              right_inv := fun g => Subtype.ext (eν.apply_symm_apply g.1) }
          have hcardS : Fintype.card ((ψ ν j).range) =
              Fintype.card ((K_j j).subgroupOf (coordSubgroup Q ν)) := Fintype.card_congr eSub
          have hpt : ∀ q : Q ν, projPerp (ψ ν j).range ϕ₀ q =
              projPerp ((K_j j).subgroupOf (coordSubgroup Q ν)) ϕ (eν q) := by
            intro q
            unfold projPerp projInv ϕ₀
            rw [hcardS]
            congr 2
            exact Fintype.sum_equiv eSub _ _ (fun g => by simp [eSub, map_mul])
          simp only [normSq_eq_sum_sq, hpt]
          exact Fintype.sum_equiv eν.toEquiv _ _ (fun _ => rfl)
        simp_rw [← hterm_eq]
        linarith
      have hlift := sum_projPerp_lift_subgroup (coordSubgroup Q ν) K_j hK_le_coord hcoord_bound u
      rw [hperp_sl ν] at hlift
      have hmono : ∑ j : Fin D_alt, normSq (projPerp (K_j j) u) ≤
          ∑ j : Fin D_alt, normSq (projPerp (H j) u) :=
        Finset.sum_le_sum fun j _ => normSq_projPerp_mono (hK_le_H j) u
      have hD_posR : (0 : ℝ) < (D_alt : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [le_div_iff₀ hD_posR]
      linarith
    -- Orthogonality across slices `ν : Fin b` for `projPerp (H j) f`:
    have hperp_orth : ∀ j : Fin D_alt,
        normSq (projPerp (H j) f) = ∑ ν : Fin b, normSq (projPerp (H j) (coordSlice Q ν f)) := by
      intro j
      let eH : Fin (Fintype.card (H j)) ≃ H j := (Fintype.equivFin (H j)).symm
      let SH : Fin (Fintype.card (H j)) → (∀ μ : Fin b, Q μ) := fun t => (eH t).1⁻¹
      have hproj_eq : ∀ g : (∀ μ : Fin b, Q μ) → ℝ, projInv (H j) g = cayleyAvg SH g := by
        intro g; ext x; unfold projInv cayleyAvg SH regAction; congr 1; symm
        exact Fintype.sum_equiv eH (fun t => g (((eH t).1⁻¹)⁻¹ * x)) (fun h : H j => g (h.1 * x))
          (fun _ => by rw [inv_inv])
      have hcomm_perp : ∀ ν : Fin b,
          projPerp (H j) (coordSlice Q ν f) = coordSlice Q ν (projPerp (H j) f) := by
        intro ν
        have hc := hcomm_sl SH ν
        rw [← hproj_eq, ← hproj_eq] at hc
        ext x
        have hlin : ∀ (K : Subgroup (∀ μ : Fin b, Q μ)) [Fintype K],
            projInv K (projPerp (H j) f) x =
              projInv K f x - projInv K (projInv (H j) f) x := fun K _ => by
          conv_lhs => unfold projInv projPerp
          rw [Finset.sum_sub_distrib, sub_div]
          rfl
        have h1 := hlin (tailSubgroup Q ⟨ν.1 + 1, by omega⟩)
        have h2 := hlin (tailSubgroup Q ⟨ν.1, by omega⟩)
        have hc' := congrFun hc x
        simp only [projPerp, coordSlice] at hc' ⊢
        linarith
      have hzm_perp : IsZeroMean (projPerp (H j) f) := by
        unfold IsZeroMean projPerp
        rw [Finset.sum_sub_distrib, hf, zero_sub, neg_eq_zero]
        unfold projInv
        rw [← Finset.sum_div, Finset.sum_comm]
        have h0 : ∀ h : H j, ∑ x : ∀ μ : Fin b, Q μ, f (h.1 * x) = 0 := fun h =>
          (Fintype.sum_equiv (Equiv.mulLeft h.1) (fun x => f (h.1 * x)) f (fun _ => rfl)).trans hf
        simp [h0]
      obtain ⟨hsum_p, horth_p, _, _⟩ := coordSlice_props Q (projPerp (H j) f) hzm_perp
      have hp_eq : projPerp (H j) f = fun x => ∑ ν : Fin b, coordSlice Q ν (projPerp (H j) f) x :=
        funext hsum_p
      conv_lhs => rw [hp_eq]
      rw [normSq_finset_sum_orth _ horth_p]
      exact Finset.sum_congr rfl fun ν _ => congrArg normSq (hcomm_perp ν).symm
    rw [hnorm_f, Finset.mul_sum]
    calc
      ∑ ν : Fin b, c_alt * normSq (coordSlice Q ν f)
          ≤ ∑ ν : Fin b, (∑ j : Fin D_alt, normSq (projPerp (H j) (coordSlice Q ν f))) / (D_alt : ℝ) :=
            Finset.sum_le_sum fun ν _ => hslice_bound ν
      _ = (∑ j : Fin D_alt, ∑ ν : Fin b, normSq (projPerp (H j) (coordSlice Q ν f))) / (D_alt : ℝ) := by
            rw [← Finset.sum_div, Finset.sum_comm]
      _ = (∑ j : Fin D_alt, normSq (projPerp (H j) f)) / (D_alt : ℝ) := by
            congr 1; exact Finset.sum_congr rfl fun j _ => (hperp_orth j).symm
  -- Concatenate all `D_alt` column lists and amplify!
  have hconcat := column_subgroups_concat_bias (by omega) hL_pos H col hcol hc_pos.le hc_le1 hdist
  have hmono : HasBias _ (1 - 1 / (M_alt : ℝ)) := hasBias_mono hconcat (by linarith)
  obtain ⟨m', S', hm', hgood⟩ := amplify_gap hGG hM1 hmono
  refine ⟨m', S', ?_, hgood⟩
  calc
    m' ≤ ampConst * (D_alt * L_col) * M_alt ^ ampExp := hm'
    _ = altConst * (1 + ∑ ν : Fin b, r ν) := by
        dsimp only [altConst, L_col, W]
        generalize (M_alt ^ ampExp : ℕ) = cM
        ring

end KassabovAndAlternatingProducts

end PermExpanders

