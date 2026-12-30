import Conjectures.NonElementaryGroupWithoutSimpleSections.LocalAction

/-!
# Proposition 8

Steps 2 and 3 of the proof of Proposition 8 and the proposition itself.  In Steps 2 and 3 the group `J` stands
for the group `B` of the written proof, the stabiliser of the component of `i`.
-/

namespace NonElementaryGroupWithoutSimpleSections

open Equiv X Topology Filter
open AmenableNonElementaryGroup hiding map_mul

/-! ### Truncation -/

/-- Let `R` be a set of vertices in the component of `i` that contains with a vertex all higher vertices of the
component.  Let `D` act through `ρ` with labels in `W` at the vertices of `R`, and let every `ρ(x)` fix a spine
vertex of the component.  Then there is a continuous homomorphism `ψ : D → W` such that `ψ(x)` agrees with `ρ(x)` at all vertices `z` for which `R` contains the
vertices higher than `z`. -/
theorem exists_truncation {D : Type*} [Group D] [TopologicalSpace D] {ρ : D →* GG} (hρ : Continuous ρ) {i : Ix}
    {R : Set X} (hR : ∀ y ∈ R, comp y = i) (hR' : ∀ y ∈ R, ∀ y', comp y' = i → ht y ≤ ht y' → y' ∈ R)
    (hW : ∀ x, ∀ y ∈ R, lab (vl (ρ x)) y ∈ W) (hm : ∀ x, ∃ m, vl (ρ x) (sp i m) = sp i m) :
    ∃ ψ : D →* W, Continuous ψ ∧ ∀ x z, comp z = i → (∀ y, comp y = i → ht z < ht y → y ∈ R) →
      (ψ x : Perm X) z = vl (ρ x) z := by
  classical
  let l : D → X → W := fun x y => if h : y ∈ R then ⟨lab (vl (ρ x)) y, hW x y h⟩ else 1
  have hl1 : ∀ x y, y ∈ R → lab (wl (l x) : Perm X) y = lab (vl (ρ x)) y := fun x y hy => by
    rw [lab_wl]; simp only [l]; rw [dite_eq_left hy]
  have hl2 : ∀ x y, y ∉ R → lab (wl (l x) : Perm X) y = 1 := fun x y hy => by
    rw [lab_wl]; simp only [l]; rw [dite_eq_right hy]; rfl
  have key : ∀ x z, comp z = i → (∀ y, comp y = i → ht z < ht y → y ∈ R) →
      (wl (l x) : Perm X) z = vl (ρ x) z := by
    intro x z hz h
    obtain ⟨m, hm⟩ := hm x
    refine eq_of_labels (W_le_PP (wl (l x)).2) (vl_PP _) ⟨m, ?_⟩ fun y hy hzy =>
      hl1 x y (h y (hy.trans hz) hzy)
    rw [hz, hm, W_sp (wl (l x)).2]
  have hstab : ∀ x y, (wl (l x) : Perm X) y ∈ R ↔ y ∈ R := fun x y => by
    have h1 := W_comp (wl (l x)).2 y
    have h2 := W_ht (wl (l x)).2 y
    exact ⟨fun h => hR' _ h _ (h1.symm.trans (hR _ h)) h2.le, fun h => hR' _ h _ (h1.trans (hR _ h)) h2.ge⟩
  refine ⟨MonoidHom.mk' (fun x => wl (l x)) fun x x' => Subtype.ext ?_, ?_, key⟩
  · refine W_ext (wl _).2 (W.mul_mem (wl _).2 (wl _).2) fun y => ?_
    rw [Subgroup.coe_mul, lab_mul (W_le_PP (wl _).2) (W_le_PP (wl _).2)]
    by_cases hy : y ∈ R
    · rw [hl1 _ _ hy, hl1 _ _ hy, hl1 _ _ ((hstab _ _).2 hy), map_mul, map_mul, lab_mul (vl_PP _) (vl_PP _),
        key x' y (hR y hy) fun y' hy' h => hR' y hy y' hy' h.le]
    · rw [hl2 _ _ hy, hl2 _ _ hy, hl2 _ _ fun h => hy ((hstab _ _).1 h), one_mul]
  · refine continuous_wl.comp (continuous_pi fun y => ?_)
    by_cases hy : y ∈ R
    · refine isOpenEmbedding_kap.isEmbedding.continuous_iff.2 ?_
      convert (continuous_labG y).comp hρ using 1
      funext x
      refine vl_injective ?_
      change ((l x y : W) : Perm X) = lab (vl (ρ x)) y
      simp only [l]; rw [dite_eq_left hy]
    · convert (continuous_const : Continuous fun _ : D => (1 : W)) using 1
      funext x
      exact dite_eq_right hy

/-! ### Subgroups that belong to a component -/

/-- The elements that preserve the component of `i` and the heights of its vertices. -/
def HH (i : Ix) : Subgroup GG where
  carrier := {g | ∀ z, comp z = i → comp (vl g z) = i ∧ ht (vl g z) = ht z}
  one_mem' z hz := by simpa using hz
  mul_mem' {a b} ha hb z hz := by
    rw [map_mul, Perm.mul_apply]
    exact ⟨(ha _ (hb z hz).1).1, (ha _ (hb z hz).1).2.trans (hb z hz).2⟩
  inv_mem' {a} ha z hz := by
    have h0 := comp_eq_of (vl_PP a) (x := sp i 0) (y := z) (by rw [hz]; rfl)
    have h1 := comp_eq_of (PP.inv_mem (vl_PP a)) (x := z) (y := vl a z) (by rw [(ha z hz).1, hz])
    rw [inv_app] at h1
    rw [map_inv]
    have h2 := (ha z hz).2
    exact ⟨h1.1.trans hz, by omega⟩

/-- An element that maps the component of `i` to itself and preserves the height of one of its vertices
preserves all heights in the component. -/
theorem mem_HH {i : Ix} {g : GG} {x : X} (hx : comp x = i) (h1 : comp (vl g x) = i) (h2 : ht (vl g x) = ht x) :
    g ∈ HH i := fun z hz => by
  have h := comp_eq_of (vl_PP g) (x := z) (y := x) (hz.trans hx.symm)
  exact ⟨h.1.trans h1, by omega⟩

theorem mem_HH_of_fix {i : Ix} {g : GG} {x : X} (hx : comp x = i) (h : vl g x = x) : g ∈ HH i :=
  mem_HH hx (by rw [h, hx]) (by rw [h])

theorem isOpen_HH (i : Ix) : IsOpen (HH i : Set GG) := by
  have : (HH i : Set GG) = (fun g => vl g (sp i 0)) ⁻¹' {z | comp z = i ∧ ht z = 0} := by
    ext g
    exact ⟨fun h => h (sp i 0) rfl, fun h => mem_HH (x := sp i 0) rfl h.1 h.2⟩
  rw [this]
  exact (isOpen_discrete _).preimage (continuous_evalG _)

/-- The elements that fix all vertices of height at least `c` in the component of `i`. -/
def CC (i : Ix) (c : ℤ) : Subgroup GG where
  carrier := {g | ∀ z, comp z = i → c ≤ ht z → vl g z = z}
  one_mem' z _ _ := by simp
  mul_mem' ha hb z hz h := by rw [map_mul, Perm.mul_apply, hb z hz h, ha z hz h]
  inv_mem' ha z hz h := by rw [map_inv]; exact inv_fix (ha z hz h)

theorem CC_mono (i : Ix) {c d : ℤ} (h : c ≤ d) : CC i c ≤ CC i d := fun _ hg z hz hd => hg z hz (h.trans hd)

theorem CC_le_HH (i : Ix) (c : ℤ) : CC i c ≤ HH i := fun _ hg => mem_HH_of_fix (x := sp i c) rfl (hg _ rfl le_rfl)

theorem isClosed_CC (i : Ix) (c : ℤ) : IsClosed (CC i c : Set GG) := by
  have : (CC i c : Set GG) = ⋂ (x : X) (_ : comp x = i) (_ : c ≤ ht x), {g : GG | vl g x = x} := by
    ext g; simp only [Set.mem_iInter]; exact Iff.rfl
  rw [this]
  exact isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    (isClosed_discrete {x}).preimage (continuous_evalG x)

/-- One inclusion of (8.1). -/
theorem conj_CC {i : Ix} {g h : GG} {k c : ℤ} (hg : ∀ z, comp z = i → comp (vl g z) = i ∧ ht (vl g z) = ht z + k)
    (hh : h ∈ CC i (c + k)) : g⁻¹ * h * g ∈ CC i c := fun z hz hc => by
  have h1 := hh (vl g z) (hg z hz).1 (by have := (hg z hz).2; omega)
  rw [map_mul, map_mul, Perm.mul_apply, Perm.mul_apply, h1, map_inv, inv_app]

/-- The group `B_n`. -/
def BB (i : Ix) (n : ℕ) : Subgroup GG where
  carrier := {g | (∀ m, (n : ℤ) ≤ m → vl g (sp i m) = sp i m) ∧
    ∀ y, comp y = i → (n : ℤ) ≤ |ht y| → lab (vl g) y ∈ W}
  one_mem' := ⟨fun _ _ => by simp, fun _ _ _ => by simp [W.one_mem]⟩
  mul_mem' {a b} ha hb := by
    refine ⟨fun m hm => by rw [map_mul, Perm.mul_apply, hb.1 m hm, ha.1 m hm], fun y hy hn => ?_⟩
    have h1 := mem_HH_of_fix (x := sp i n) rfl (hb.1 n le_rfl) y hy
    rw [map_mul, lab_mul (vl_PP a) (vl_PP b)]
    exact W.mul_mem (ha.2 _ h1.1 (by rw [h1.2]; exact hn)) (hb.2 y hy hn)
  inv_mem' {a} ha := by
    refine ⟨fun m hm => by rw [map_inv]; exact inv_fix (ha.1 m hm), fun y hy hn => ?_⟩
    have h1 := (HH i).inv_mem (mem_HH_of_fix (x := sp i n) rfl (ha.1 n le_rfl)) y hy
    rw [map_inv] at h1 ⊢
    rw [lab_inv (vl_PP a)]
    exact W.inv_mem (ha.2 _ h1.1 (by rw [h1.2]; exact hn))

theorem BB_mono (i : Ix) : Monotone (BB i) := fun _ _ h _ hg =>
  ⟨fun m hm => hg.1 m ((Int.ofNat_le.2 h).trans hm), fun y hy hn => hg.2 y hy ((Int.ofNat_le.2 h).trans hn)⟩

theorem WG_le_BB (i : Ix) (n : ℕ) : WG ≤ BB i n := fun _ hg =>
  ⟨fun m _ => W_sp hg i m, fun y _ _ => lab_mem_W hg y⟩

/-- The groups `B_n` exhaust the group of the elements that preserve the component of `i` and its heights. -/
theorem exists_mem_BB {i : Ix} {g : GG} (hg : g ∈ HH i) : ∃ n, g ∈ BB i n := by
  obtain ⟨j, k, M, hM⟩ := exists_spine (vl_mem g) i
  have h1 := hg (sp i M) rfl
  rw [hM M le_rfl] at h1
  obtain ⟨h1, h2⟩ := h1
  rw [comp_sp] at h1
  rw [ht_sp, ht_sp] at h2
  obtain rfl : k = 0 := by omega
  subst h1
  obtain ⟨N, hN⟩ := ((finite_labels (vl_mem g) j).image fun y => |ht y|).bddAbove
  refine ⟨(max M (N + 1)).toNat, fun m hm => ?_, fun y hy hn => ?_⟩
  · have := hM m (by omega)
    simpa using this
  · by_contra h
    have := hN ⟨y, ⟨hy, h⟩, rfl⟩
    simp only at this
    omega

section Steps

variable {S : Type} [Group S] [TopologicalSpace S] [TDLCSC S] {J : Type} [Group J] [TopologicalSpace J]
  [TDLCSC J] {φ : J →* S} {ρ : J →* GG}

/-- **Step 2**: `J` preserves the heights in the component of `i`, and there is a height `c` such that `φ` is
trivial on the elements that fix all vertices of height at least `c`, but not on the elements that fix all
vertices of height at least `c + 1`. -/
theorem heights_preserved (hS : ClassS S) (hφ : IsOpenQuotientMap φ) (hρ : Continuous ρ) {i : Ix}
    (hi : ∀ x, iact (ρ x) i = i) (hR : ∀ x, (∀ z, comp z = i → vl (ρ x) z = z) → φ x = 1) :
    (∀ x, ρ x ∈ HH i) ∧ ∃ c, (∀ x, ρ x ∈ CC i c → φ x = 1) ∧ ∃ x, ρ x ∈ CC i (c + 1) ∧ φ x ≠ 1 := by
  -- the shift `σ`
  let σ : J → ℤ := fun x => ht (vl (ρ x) (sp i 0))
  have hσ : ∀ x z, comp z = i → comp (vl (ρ x) z) = i ∧ ht (vl (ρ x) z) = ht z + σ x := by
    intro x z hz
    have h := comp_eq_of (vl_PP (ρ x)) (x := z) (y := sp i 0) hz
    refine ⟨by rw [comp_vl, hz, hi], ?_⟩
    have := h.2
    rw [ht_sp] at this
    simp only [σ]; omega
  have hconj : ∀ g x c, ρ x ∈ CC i (c + σ g) → ρ (g⁻¹ * x * g) ∈ CC i c := by
    intro g x c hx
    rw [map_mul, map_mul, map_inv]
    exact conj_CC (hσ g) hx
  have hsub : ∀ c, IsClosed ((CC i c).comap ρ : Set J) := fun c => (isClosed_CC i c).preimage hρ
  -- the group `B⁰`
  let B0 : Subgroup J := (HH i).comap ρ
  have hB0σ : ∀ x, x ∈ B0 ↔ σ x = 0 := fun x =>
    ⟨fun h => (h (sp i 0) rfl).2, fun h => mem_HH (x := sp i 0) rfl (hσ x _ rfl).1 h⟩
  have hB0n : B0.Normal := by
    refine ⟨fun x hx g => ?_⟩
    have h1 : comp (vl (ρ g)⁻¹ (sp i 0)) = i := by rw [← map_inv]; exact (hσ g⁻¹ (sp i 0) rfl).1
    have h2 := hx _ h1
    refine mem_HH (x := sp i 0) rfl (hσ _ _ rfl).1 ?_
    have h3 := (hσ g _ h2.1).2
    have h4 := (hσ g _ h1).2
    rw [map_inv, app_inv] at h4
    simp only [map_mul, map_inv, Perm.mul_apply]
    simp only [map_inv] at h2 h3
    omega
  have hB0 : B0.map φ = ⊤ := simple_eq_top_of_open hS (hB0n.map φ hφ.surjective)
    (isOpen_map hφ.isOpenMap ((isOpen_HH i).preimage hρ))
  -- a number `n` with `φ(B_n) = S`
  obtain ⟨n, hn⟩ : ∃ n, ((BB i n).comap ρ).map φ = ⊤ := by
    let O : ℕ → Subgroup S := fun n => ((BB i n).comap ρ).map φ
    have hO : ∀ n, IsOpen (O n : Set S) := fun n => isOpen_map hφ.isOpenMap
      ((Subgroup.isOpen_mono (WG_le_BB i n) isOpen_WG).preimage hρ)
    have hmono : Monotone O := fun a b h => Subgroup.map_mono (Subgroup.comap_mono (BB_mono i h))
    let T : S →* (⊤ : Subgroup S) := Subgroup.topEquiv.symm.toMonoidHom
    have hT : CG (⊤ : Subgroup S) :=
      hS.cg.of_surjective T (continuous_id.subtype_mk _) Subgroup.topEquiv.symm.surjective
    obtain ⟨n, hn⟩ := CG.exists_le_of_directed hO hmono.directed_le (fun s => by
      have : s ∈ B0.map φ := by rw [hB0]; trivial
      obtain ⟨x, hx, rfl⟩ := this
      obtain ⟨n, hn⟩ := exists_mem_BB hx
      exact ⟨n, x, hn, rfl⟩) hT
    exact ⟨n, top_le_iff.1 hn⟩
  have hBc : IsClosed ((BB i n).comap ρ : Set J) :=
    ((BB i n).isClosed_of_isOpen (Subgroup.isOpen_mono (WG_le_BB i n) isOpen_WG)).preimage hρ
  have hBH : ∀ x, ρ x ∈ BB i n → ρ x ∈ HH i := fun x hx => mem_HH_of_fix (x := sp i n) rfl (hx.1 n le_rfl)
  have hBC : ∀ c, ∀ g, ρ g ∈ HH i → ∀ x, ρ x ∈ CC i c → ρ (g * x * g⁻¹) ∈ CC i c := by
    intro c g hg x hx
    have h1 : σ g⁻¹ = 0 := (hB0σ _).1 (B0.inv_mem hg)
    have := hconj g⁻¹ x c (by rw [h1, add_zero]; exact hx)
    rwa [inv_inv] at this
  -- the height `-n`
  have hlow : ∀ x, ρ x ∈ CC i (-n) → φ x = 1 := by
    have h1 : ∀ x ∈ ((CC i (-n)).comap ρ) ⊓ (BB i n).comap ρ, φ x = 1 := by
      have hcl : IsClosed (((CC i (-n)).comap ρ ⊓ (BB i n).comap ρ : Subgroup J) : Set J) :=
        (hsub _).inter hBc
      obtain ⟨ψ, hψ, hψ'⟩ := exists_truncation (i := i) (R := {y | comp y = i})
        (ρ := ρ.comp ((CC i (-n)).comap ρ ⊓ (BB i n).comap ρ).subtype)
        (hρ.comp continuous_subtype_val) (fun _ h => h) (fun _ _ _ h _ => h) (fun x y hy => by
          by_cases h : (n : ℤ) ≤ |ht y|
          · exact x.2.2.2 y hy h
          · have h2 : lab (vl (ρ x)) y = 1 := Equiv.ext fun w =>
              lab_eq (vl_PP _) (h := id) (fun w => by
                have h3 : -(n : ℤ) < ht y := by have := abs_lt.1 (not_le.1 h); omega
                rw [x.2.1 y hy h3.le, id, x.2.1 (ch y w) (by simpa using hy) (by simp; omega)]) w
            change lab (vl (ρ x)) y ∈ W
            rw [h2]; exact W.one_mem) (fun x => ⟨n, x.2.2.1 n le_rfl⟩)
      refine trivial_a hS hφ.continuous hcl (map_normal (P := (BB i n).comap ρ) (fun g hg x hx => ?_) hn)
        (.profinite W) ψ hψ fun x hx => hR _ fun z hz => ?_
      · exact ⟨hBC _ g (hBH g hg) x hx.1, Subgroup.mul_mem _ (Subgroup.mul_mem _ hg hx.2) (Subgroup.inv_mem _ hg)⟩
      · have := hψ' x z hz fun y hy _ => hy
        rw [hx] at this
        exact this.symm
    exact trivial_b hS hφ.continuous (hsub _) (map_normal (P := B0) (hBC _) hB0)
      ((Subgroup.isOpen_mono (WG_le_BB i n) isOpen_WG).preimage hρ) fun x hx hx' => h1 x ⟨hx, hx'⟩
  -- the height `n`
  have hhigh : ∃ x, ρ x ∈ CC i n ∧ φ x ≠ 1 := by
    by_contra hc
    push Not at hc
    obtain ⟨ψ, hψ, hψ'⟩ := exists_truncation (i := i) (R := {y | comp y = i ∧ (n : ℤ) < ht y})
      (ρ := ρ.comp ((BB i n).comap ρ).subtype) (hρ.comp continuous_subtype_val) (fun _ h => h.1)
      (fun y hy y' hy' h => ⟨hy', hy.2.trans_le h⟩)
      (fun x y hy => x.2.2 y hy.1 (hy.2.le.trans (le_abs_self _))) (fun x => ⟨n, x.2.1 n le_rfl⟩)
    have h1 := trivial_a hS hφ.continuous hBc (by rw [hn]; infer_instance) (.profinite W) ψ hψ
      fun x hx => hc _ fun z hz hz' => by
        have := hψ' x z hz fun y hy h => ⟨hy, hz'.trans_lt h⟩
        rw [hx] at this
        exact this.symm
    have := hS.simple.1
    obtain ⟨s, hs⟩ := exists_ne (1 : S)
    have hs' : s ∈ ((BB i n).comap ρ).map φ := by rw [hn]; trivial
    obtain ⟨x, hx, rfl⟩ := hs'
    exact hs (h1 x hx)
  -- the height `c`
  obtain ⟨c, hc1, hc2⟩ : ∃ c, (∀ x, ρ x ∈ CC i c → φ x = 1) ∧ ∃ x, ρ x ∈ CC i (c + 1) ∧ φ x ≠ 1 := by
    by_contra hc
    push Not at hc
    obtain ⟨x, hx, hx1⟩ := hhigh
    have h1 : ∀ k : ℕ, ∀ x, ρ x ∈ CC i (-n + k) → φ x = 1 := by
      intro k
      induction k with
      | zero => simpa using hlow
      | succ k ih => rw [Nat.cast_succ, ← add_assoc]; exact hc _ ih
    exact hx1 (h1 (n + n) x (by rw [Nat.cast_add, neg_add_cancel_left]; exact hx))
  refine ⟨?_, c, hc1, hc2⟩
  have key : ∀ g, σ g ≤ 0 := by
    intro g
    by_contra h
    obtain ⟨x, hx, hx1⟩ := hc2
    have h1 := hc1 _ (hconj g x c (CC_mono i (by omega) hx))
    refine hx1 ?_
    simp only [map_mul, map_inv] at h1
    have h2 : φ x = φ g * ((φ g)⁻¹ * φ x * φ g) * (φ g)⁻¹ := by group
    rw [h2, h1]; simp
  intro g
  refine (hB0σ g).2 (le_antisymm (key g) ?_)
  have h1 := (hσ g _ (hσ g⁻¹ (sp i 0) rfl).1).2
  have h2 := key g⁻¹
  rw [map_inv, map_inv, app_inv, ht_sp] at h1
  simp only [σ, map_inv] at h2 h1 ⊢
  omega

/-- The stabiliser of the vertex `y` in `J`. -/
def St (ρ : J →* GG) (y : X) : Subgroup J where
  carrier := {x | vl (ρ x) y = y}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change vl (ρ (a * b)) y = y
    rw [map_mul, map_mul, Perm.mul_apply, show vl (ρ b) y = y from hb, show vl (ρ a) y = y from ha]
  inv_mem' {a} ha := by
    change vl (ρ a⁻¹) y = y
    rw [map_inv, map_inv]; exact inv_fix ha

omit [TopologicalSpace J] [TDLCSC J] in
theorem mem_St {y : X} {x : J} : x ∈ St ρ y ↔ vl (ρ x) y = y := Iff.rfl

omit [TDLCSC J] in
theorem isOpen_St (hρ : Continuous ρ) (y : X) : IsOpen (St ρ y : Set J) :=
  (isOpen_discrete {y}).preimage ((continuous_evalG y).comp hρ)

/-- The local action `x ↦ ρ(x)_y` on the stabiliser of `y`. -/
noncomputable def loc (ρ : J →* GG) (y : X) : St ρ y →* GG where
  toFun x := labG (ρ x) y
  map_one' := by simp
  map_mul' a b := by
    rw [Subgroup.coe_mul, map_mul, labG_mul, mem_St.1 b.2]

omit [TopologicalSpace J] [TDLCSC J] in
@[simp] theorem loc_apply (y : X) (x : St ρ y) : loc ρ y x = labG (ρ x) y := rfl

omit [TDLCSC J] in
theorem continuous_loc (hρ : Continuous ρ) (y : X) : Continuous (loc ρ y) :=
  (continuous_labG y).comp (hρ.comp continuous_subtype_val)

/-- **Step 3**: a vertex in the component of `i`. -/
theorem exists_vertex (hS : ClassS S) (hφ : IsOpenQuotientMap φ) (hρ : Continuous ρ) {i : Ix}
    (hi : ∀ x, iact (ρ x) i = i) (hR : ∀ x, (∀ z, comp z = i → vl (ρ x) z = z) → φ x = 1) :
    ∃ y, comp y = i ∧ (St ρ y).FiniteIndex ∧ ∀ x, vl (ρ x) y = y → labG (ρ x) y = 1 → φ x = 1 := by
  obtain ⟨hH, c, hc, hc'⟩ := heights_preserved hS hφ hρ hi hR
  let Z : Type := {y : X // comp y = i ∧ ht y = c + 1}
  have hZ : ∀ x (y : Z), comp (vl (ρ x) y) = i ∧ ht (vl (ρ x) y) = c + 1 := fun x y =>
    ⟨(hH x y y.2.1).1, (hH x y y.2.1).2.trans y.2.2⟩
  let α : J →* Perm Z :=
    { toFun := fun x =>
        { toFun := fun y => ⟨vl (ρ x) y, hZ x y⟩
          invFun := fun y => ⟨vl (ρ x⁻¹) y, hZ x⁻¹ y⟩
          left_inv := fun y => Subtype.ext (by simp only [map_inv]; exact inv_app _ _)
          right_inv := fun y => Subtype.ext (by simp only [map_inv]; exact app_inv _ _) }
      map_one' := Equiv.ext fun y => Subtype.ext (by simp)
      map_mul' := fun a b => Equiv.ext fun y => Subtype.ext (by simp) }
  have hα : ∀ x (y : Z), ((α x y : Z) : X) = vl (ρ x) y := fun _ _ => rfl
  let C : Subgroup J := (CC i (c + 1)).comap ρ
  have hC : C.Normal := by
    refine ⟨fun x hx g => ?_⟩
    intro z hz hz'
    have h1 := (HH i).inv_mem (hH g) z hz
    have h2 := hx _ h1.1 (hz'.trans h1.2.ge)
    rw [map_mul, map_mul, map_mul, map_mul, Perm.mul_apply, Perm.mul_apply, map_inv ρ, h2, map_inv, app_inv]
  have hCc : IsClosed (C : Set J) := (isClosed_CC i _).preimage hρ
  have hCy : ∀ (x : C) (y : Z), vl (ρ x) y = y := fun x y => x.2 y y.2.1 y.2.2.ge
  let lam : Z → C →* GG := fun y => (loc ρ y).comp (Subgroup.inclusion fun x hx => hCy ⟨x, hx⟩ y)
  have hlam : ∀ y x, lam y x = labG (ρ x) y := fun _ _ => rfl
  have hlamc : ∀ y, Continuous (lam y) := fun y =>
    (continuous_loc hρ y).comp (continuous_subtype_val.subtype_mk _)
  have hconj : ∀ (g : J) (y : Z) (x : C),
      lam (α g y) (cj hC g x) = labG (ρ g) y * lam y x * (labG (ρ g) y)⁻¹ := by
    intro g y x
    refine vl_injective ?_
    simp only [hlam, hα, cj, map_mul, map_inv, vl_labG]
    rw [lab_mul (PP.mul_mem (vl_PP _) (vl_PP _)) (PP.inv_mem (vl_PP _)), lab_inv (vl_PP _), inv_app,
      lab_mul (vl_PP _) (vl_PP _), hCy]
  have hZc : Countable Z := inferInstance
  obtain ⟨U, hUo, hUc, hUW⟩ := exists_compactOpen
    ((isOpen_WG.preimage hρ).mem_nhds (show (1 : J) ∈ ρ ⁻¹' (WG : Set GG) by simp [WG.one_mem]))
  obtain ⟨-, ⟨y, hy⟩, -, hK⟩ := lemma_7 hS hφ hC hCc hc' α
    (fun y => by
      convert isOpen_St hρ (y : X) using 1
      ext g
      exact Subtype.ext_iff) lam hlamc (fun _ => WG) (fun _ => isOpen_WG) (fun _ => isCompact_WG)
    (fun E _ => Subgroup.isOpen_mono (H₁ := (WG.comap ρ).subgroupOf C) (fun x hx =>
      ⟨fun y _ => lab_mem_W hx y, fun _ h => h.elim⟩)
      ((isOpen_WG.preimage hρ).preimage continuous_subtype_val))
    (fun x => ⟨{y | lam y x ∉ WG}, by
      refine Set.Finite.of_finite_image (f := Subtype.val) ?_ Subtype.val_injective.injOn
      refine (finite_labels (vl_mem (ρ x)) i).subset ?_
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨y.2.1, hy⟩, fun y hy => not_not.1 hy, fun _ h => h.elim⟩)
    (fun g y x => by rw [hconj, conj_eq_one_iff])
    hUo hUc (fun g hg E x => by
      have h1 : ∀ y, lam y x ∈ WG ↔ lam (α g y) (cj hC g x) ∈ WG := fun y =>
        iff_of_conj hC α (p := fun y x => lam y x ∈ WG) U (fun g hg y x h => by
          have h2 : labG (ρ g) y ∈ WG := lab_mem_W (hUW hg) _
          rw [hconj]
          exact WG.mul_mem (WG.mul_mem h2 h) (WG.inv_mem h2)) hg y x
      constructor
      · refine fun h => ⟨fun y hy => ?_, fun _ h => h.elim⟩
        obtain ⟨y, rfl⟩ := (α g).surjective y
        exact (h1 y).1 (h.1 y fun h' => hy ⟨y, h', rfl⟩)
      · refine fun h => ⟨fun y hy => (h1 y).2 (h.1 _ ?_), fun _ h => h.elim⟩
        rintro ⟨y', hy', h'⟩
        exact hy ((α g).injective h' ▸ hy'))
    (fun x hx => hc _ fun z hz hz' => by
      -- labels at the height `c + 1` and above are trivial
      have h1 : vl (ρ x) z = (1 : Perm X) z := by
        refine eq_of_labels (vl_PP _) PP.one_mem ⟨c + 1, ?_⟩ fun y hy hzy => ?_
        · exact x.2 _ (by rw [comp_sp, hz]) (by rw [ht_sp])
        · rw [lab_one]
          have hyi := hy.trans hz
          rcases (show c + 1 = ht y ∨ c + 1 < ht y by omega) with h | h
          · have := congrArg vl (hx ⟨y, hyi, h.symm⟩)
            rwa [map_one] at this
          · refine Equiv.ext fun w => lab_eq (vl_PP _) (h := id) (fun w => ?_) w
            rw [x.2 y hyi h.le, id, x.2 (ch y w) (by simpa using hyi) (by simp; omega)]
      exact h1)
  refine ⟨y, y.2.1, ?_, fun x hx hx1 => ?_⟩
  · have : St ρ y = (MulAction.stabilizer (Perm Z) y).comap α := by
      ext g; exact (Subtype.ext_iff (a1 := α g y) (a2 := y)).symm
    rw [this]; exact hK y hy
  · obtain ⟨w₀, hw₀, hw₀1⟩ := hc'
    have hd := simple_dense_of_normal hS (hC.map φ hφ.surjective) ⟨_, ⟨w₀, hw₀, rfl⟩, hw₀1⟩
    refine simple_eq_one_of_commute hS hd ?_
    rintro _ ⟨w, hw, rfl⟩
    have h1 : x * w * x⁻¹ * w⁻¹ ∈ C := C.mul_mem (hC.conj_mem w hw x) (C.inv_mem hw)
    have hwy := hCy ⟨w, hw⟩ y
    have h2 := hy ⟨_, h1⟩ (by
      let x' : St ρ y := ⟨x, hx⟩
      let w' : St ρ y := ⟨w, hwy⟩
      have h3 : loc ρ y x' = 1 := hx1
      change loc ρ y (x' * w' * x'⁻¹ * w'⁻¹) = 1
      rw [map_mul, map_mul, map_mul, map_inv, map_inv, h3]; simp)
    simp only [map_mul, map_inv] at h2
    exact mul_inv_eq_iff_eq_mul.1 (mul_inv_eq_one.1 h2)

/-- Proposition 8 in the case `J' = J`. -/
theorem proposition_8_self (hS : ClassS S) (hφ : IsOpenQuotientMap φ) (hρ : Continuous ρ)
    (hker : ∀ x, ρ x = 1 → φ x = 1) :
    ∃ y, (∀ x, (∀ z, comp z = comp y → vl (ρ x) z = z) → φ x = 1) ∧ (St ρ y).FiniteIndex ∧
      ∀ x : St ρ y, loc ρ y x = 1 → φ x = 1 := by
  obtain ⟨i, hfin, hR⟩ := exists_component hS hφ hρ hker
  let B : Subgroup J := (MulAction.stabilizer (Perm Ix) i).comap (iact.comp ρ)
  have hBo : IsOpen (B : Set J) := (isOpen_iact i i).preimage hρ
  have : B.FiniteIndex := hfin
  have : TDLCSC B := .of_isOpen hBo
  obtain ⟨y, hy, hy1, hy2⟩ := exists_vertex (ρ := ρ.comp B.subtype) hS (restrict_quotientMap hS hφ hBo)
    (hρ.comp continuous_subtype_val) (i := i) (fun x => x.2) (fun x hx => hR x hx)
  have hle : St ρ y ≤ B := fun x hx => by
    change iact (ρ x) i = i
    rw [← hy, ← comp_vl, mem_St.1 hx]
  refine ⟨y, fun x hx => hR x fun z hz => hx z (hz.trans hy.symm), ⟨?_⟩, fun x hx => hy2 ⟨x, hle x.2⟩ x.2 hx⟩
  rw [← Subgroup.relIndex_mul_index hle]
  exact mul_ne_zero hy1.index_ne_zero hfin.index_ne_zero

/-- **Proposition 8.**  Here `J'` is an open subgroup of finite index in `J`.  The index `i` of the written proof is
`comp y`, the group `J''` is `(St ρ y).map J'.subtype` and `ρ''` is `loc ρ y`. -/
theorem proposition_8 (hS : ClassS S) (hφ : IsOpenQuotientMap φ) {J' : Subgroup J} (hJ' : IsOpen (J' : Set J))
    (hfin : J'.FiniteIndex) {ρ : J' →* GG} (hρ : Continuous ρ) (hker : ∀ x, ρ x = 1 → φ x = 1) :
    ∃ y, (∀ x, (∀ z, comp z = comp y → vl (ρ x) z = z) → φ x = 1) ∧
      IsOpen ((St ρ y).map J'.subtype : Set J) ∧ ((St ρ y).map J'.subtype).FiniteIndex ∧
        Continuous (loc ρ y) ∧ ∀ x : St ρ y, loc ρ y x = 1 → φ x = 1 := by
  have : TDLCSC J' := .of_isOpen hJ'
  obtain ⟨y, h1, h2, h3⟩ := proposition_8_self hS (restrict_quotientMap hS hφ hJ') hρ hker
  refine ⟨y, h1, ?_, ⟨?_⟩, continuous_loc hρ y, h3⟩
  · rw [Subgroup.coe_map]
    exact hJ'.isOpenMap_subtype_val _ (isOpen_St hρ y)
  · rw [Subgroup.index_map_subtype]
    exact mul_ne_zero h2.index_ne_zero hfin.index_ne_zero

end Steps

end NonElementaryGroupWithoutSimpleSections
