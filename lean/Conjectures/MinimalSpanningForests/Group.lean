import Conjectures.MinimalSpanningForests.Cut
import Conjectures.MinimalSpanningForests.FreeWords
import Mathlib.Combinatorics.SimpleGraph.Cayley
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# The group and its Cayley graph

Let `A = F₂ × ⟨z⟩ × B` and `Λ = PSL₂(ℤ)`. The amalgam of `A` and `Λ` over `z = γ` is the semidirect
product of the free product of copies of `F₂ × B`, one for each cusp of the Farey tessellation, with
`Λ`. This is the group `Gam B` here. The theorem `ofAmalgam_bijective`, in the file `Amalgam`, shows
that it is isomorphic to the amalgam.

For `x : Gam B` the sheet `x Λ` is determined by `x.left`. The elements `av g n b` form the subgroup
`A`, and `brg` is `σ`. For a sheet with first coordinate `w`, `lab w x` is the cusp (the face
meeting the sheet) whose bush contains the vertex `x`.
-/

namespace MinimalSpanningForests

/-- The cusps of the Farey tessellation. -/
abbrev Cusp := Lam ⧸ Subgroup.zpowers gm

/-- The cusp `x ∞`. -/
def cu (x : Lam) : Cusp := QuotientGroup.mk x

lemma cu_eq {x y : Lam} : cu x = cu y ↔ ∃ k : ℤ, y = x * gm ^ k := by
  rw [cu, cu, QuotientGroup.eq, Subgroup.mem_zpowers_iff]
  exact exists_congr fun k ↦ ⟨fun h ↦ by rw [h, mul_inv_cancel_left], fun h ↦ by
    rw [h, inv_mul_cancel_left]⟩

lemma cu_surj (y : Cusp) : ∃ x, cu x = y := QuotientGroup.mk_surjective y

lemma smul_cu (x y : Lam) : x • cu y = cu (x * y) := rfl

lemma cu_mul_zpow (x : Lam) (k : ℤ) : cu (x * gm ^ k) = cu x := (cu_eq.2 ⟨k, rfl⟩).symm

/-- The free group on two generators. -/
abbrev F2 := FreeGroup (Fin 2)

section

variable (B : Type) [Group B]

/-- The normal factor: the free product of copies of `F₂ × B`, one for each cusp. -/
abbrev Nor := FP Cusp (F2 × B)

/-- The action of the modular group on the free product by permutation of the factors. -/
noncomputable def act : Lam →* MulAut (Nor B) where
  toFun x :=
    { relabel (M := F2 × B) (fun y : Cusp ↦ x • y) with
      invFun := relabel fun y : Cusp ↦ x⁻¹ • y
      left_inv := fun w ↦ by
        change relabel _ (relabel _ w) = w
        rw [relabel_comp]
        convert relabel_id w
        ext y; simp
      right_inv := fun w ↦ by
        change relabel _ (relabel _ w) = w
        rw [relabel_comp]
        convert relabel_id w
        ext y; simp }
  map_one' := MulEquiv.ext fun w ↦ by
    change relabel _ w = w
    convert relabel_id w
    ext y; simp
  map_mul' x y := MulEquiv.ext fun w ↦ by
    change relabel _ w = relabel _ (relabel _ w)
    rw [relabel_comp]
    congr 2
    ext z; simp [mul_smul]

/-- The group `Γ`. -/
abbrev Gam := Nor B ⋊[act B] Lam

end

variable {B : Type} [Group B]

lemma act_ltr (x : Lam) (y : Cusp) (d : F2 × B) : act B x (ltr y d) = ltr (x • y) d :=
  relabel_ltr _ _ _

/-- The element `(g, zⁿ, b)` of `A`. -/
noncomputable def av (g : F2) (n : ℤ) (b : B) : Gam B := ⟨ltr (cu 1) (g, b), gm ^ n⟩

/-- The element `σ`. -/
noncomputable def brg : Gam B := ⟨1, sg⟩

lemma mul_av_left (x : Gam B) (g : F2) (n : ℤ) (b : B) :
    (x * av g n b).left = x.left * ltr (cu x.right) (g, b) := by
  rw [SemidirectProduct.mul_left, av, act_ltr, smul_cu, mul_one]

lemma mul_av_right (x : Gam B) (g : F2) (n : ℤ) (b : B) :
    (x * av g n b).right = x.right * gm ^ n := rfl

lemma cu_mul_av (x : Gam B) (g : F2) (n : ℤ) (b : B) :
    cu (x * av g n b).right = cu x.right := cu_mul_zpow _ _

lemma mul_brg_left (x : Gam B) : (x * brg).left = x.left := by
  rw [SemidirectProduct.mul_left, brg, map_one, mul_one]

lemma mul_brg_right (x : Gam B) : (x * brg).right = x.right * sg := rfl

lemma brg_mul_brg : (brg : Gam B) * brg = 1 :=
  SemidirectProduct.ext (by rw [mul_brg_left]; rfl) sg_mul_sg

@[simp] lemma mul_brg_brg (x : Gam B) : x * brg * brg = x := by
  rw [mul_assoc, brg_mul_brg, mul_one]

lemma av_mul (g g' : F2) (n n' : ℤ) (b b' : B) :
    av g n b * av g' n' b' = av (g * g') (n + n') (b * b') := by
  refine SemidirectProduct.ext ?_ (zpow_add _ _ _).symm
  rw [mul_av_left]
  change ltr (cu 1) (g, b) * ltr (cu (gm ^ n)) (g', b') = ltr (cu 1) (g * g', b * b')
  have : cu (gm ^ n) = cu 1 := by have := cu_mul_zpow 1 n; rwa [one_mul] at this
  rw [this, ← map_mul]; rfl

/-- The inclusion of `A = F₂ × ⟨z⟩ × B`. -/
noncomputable def aHom (B : Type) [Group B] : F2 × Multiplicative ℤ × B →* Gam B :=
  MonoidHom.mk' (fun a ↦ av a.1 (Multiplicative.toAdd a.2.1) a.2.2) fun _ _ ↦
    (av_mul _ _ _ _ _ _).symm

@[simp] lemma av_one : av 1 0 1 = (1 : Gam B) := map_one (aHom B)

lemma av_inv (g : F2) (n : ℤ) (b : B) : (av g n b)⁻¹ = av g⁻¹ (-n) b⁻¹ :=
  (map_inv (aHom B) (g, Multiplicative.ofAdd n, b)).symm

lemma av_inj {g g' : F2} {n n' : ℤ} {b b' : B} :
    av g n b = av g' n' b' ↔ g = g' ∧ n = n' ∧ b = b' := by
  constructor
  · intro h
    have h1 : ltr (cu 1) (g, b) = ltr (cu 1) (g', b') := congrArg SemidirectProduct.left h
    have h2 : gm ^ n = gm ^ n' := congrArg SemidirectProduct.right h
    have h3 := Monoid.CoprodI.of_injective (M := fun _ : Cusp ↦ F2 × B) _ h1
    exact ⟨congrArg Prod.fst h3, gm_zpow_injective h2, congrArg Prod.snd h3⟩
  · rintro ⟨rfl, rfl, rfl⟩; rfl

/-- The subgroup `A`. Its left cosets are the faces. -/
noncomputable def Asub (B : Type) [Group B] : Subgroup (Gam B) := (aHom B).range

lemma mem_Asub {x : Gam B} : x ∈ Asub B ↔ ∃ g n b, x = av g n b := by
  constructor
  · rintro ⟨⟨g, n, b⟩, rfl⟩; exact ⟨g, Multiplicative.toAdd n, b, rfl⟩
  · rintro ⟨g, n, b, rfl⟩; exact ⟨(g, Multiplicative.ofAdd n, b), rfl⟩

/-- The set `S₀ ∪ {1}` in `F₂ × ℤ`. -/
def Small (g : F2) (n : ℤ) : Prop :=
  (g = 1 ∧ (n = 0 ∨ n = 1 ∨ n = -1)) ∨ (n = 0 ∧ ∃ i, g = FreeGroup.of i ∨ g = (FreeGroup.of i)⁻¹)

lemma Small.inv {g : F2} {n : ℤ} (h : Small g n) : Small g⁻¹ (-n) := by
  rcases h with ⟨rfl, h⟩ | ⟨rfl, i, h | h⟩
  · exact Or.inl ⟨inv_one, by omega⟩
  · exact Or.inr ⟨neg_zero, i, Or.inr (by rw [h])⟩
  · exact Or.inr ⟨neg_zero, i, Or.inl (by rw [h, inv_inv])⟩

/-- The generators `S_A` of `A`. -/
noncomputable def SA (B : Type) [Group B] : Set (Gam B) := {x | x ≠ 1 ∧ ∃ g n b, Small g n ∧ x = av g n b}

/-- The generating set `S_A ∪ {σ}` of `Γ`. -/
noncomputable def gens (B : Type) [Group B] : Set (Gam B) := SA B ∪ {brg}

/-- The Cayley graph of `Γ`. -/
noncomputable def Gr (B : Type) [Group B] : SimpleGraph (Gam B) := SimpleGraph.mulCayley (gens B)

lemma SA_inv {x : Gam B} (h : x ∈ SA B) : x⁻¹ ∈ SA B := by
  obtain ⟨h1, g, n, b, h2, rfl⟩ := h
  exact ⟨inv_ne_one.2 h1, _, _, _, h2.inv, av_inv _ _ _⟩

lemma SA_sub {x : Gam B} (h : x ∈ SA B) : x ∈ Asub B := by
  obtain ⟨-, g, n, b, -, h⟩ := h
  exact mem_Asub.2 ⟨g, n, b, h⟩

lemma brg_ne_one : (brg : Gam B) ≠ 1 := fun h ↦ by
  have : sg = 1 := congrArg SemidirectProduct.right h
  have := (zpow_ne_sg 0); rw [zpow_zero] at this; exact this.symm ‹_›

lemma brg_notMem : (brg : Gam B) ∉ Asub B := fun h ↦ by
  obtain ⟨g, n, b, h⟩ := mem_Asub.1 h
  exact zpow_ne_sg n (congrArg SemidirectProduct.right h).symm

/-- Every edge is an `A`-edge or a bridge. -/
lemma gr_adj {x y : Gam B} : (Gr B).Adj x y ↔ x⁻¹ * y ∈ SA B ∨ y = x * brg := by
  rw [Gr, SimpleGraph.mulCayley_adj']
  constructor
  · rintro ⟨hne, g, hg | hg, rfl | rfl⟩
    · left; rwa [inv_mul_cancel_left]
    · left
      have := SA_inv hg
      rwa [mul_inv_rev, inv_mul_cancel_right]
    · right; rw [Set.mem_singleton_iff.1 hg]
    · right; rw [Set.mem_singleton_iff.1 hg, mul_brg_brg]
  · rintro (h | rfl)
    · refine ⟨?_, _, Or.inl h, Or.inl (mul_inv_cancel_left _ _)⟩
      rintro rfl
      exact h.1 (inv_mul_cancel _)
    · exact ⟨fun h ↦ brg_ne_one (left_eq_mul.1 h), _, Or.inr rfl, Or.inl rfl⟩

lemma gr_adj_mul (g : Gam B) {x y : Gam B} : (Gr B).Adj (g * x) (g * y) ↔ (Gr B).Adj x y :=
  SimpleGraph.mulCayley_adj_mul_iff_right

/-! ## Bushes -/

/-- The cusp of the sheet with first coordinate `w` whose bush contains `x`. -/
noncomputable def lab (w : Nor B) (x : Gam B) : Cusp := (idx (w⁻¹ * x.left)).getD (cu x.right)

lemma lab_self (x : Gam B) : lab x.left x = cu x.right := by
  rw [lab, inv_mul_cancel, idx_one]; rfl

lemma lab_of_left_eq {w : Nor B} {x : Gam B} (h : x.left = w) : lab w x = cu x.right := by
  rw [← h, lab_self]

lemma lab_mul_av (w : Nor B) (x : Gam B) (g : F2) (n : ℤ) (b : B) :
    lab w (x * av g n b) = lab w x := by
  rw [lab, lab, mul_av_left, cu_mul_av, ← mul_assoc]
  set u := w⁻¹ * x.left
  by_cases h1 : u = 1
  · rw [h1, one_mul, idx_one]
    by_cases hd : ((g, b) : F2 × B) = 1
    · rw [hd, map_one, idx_one]
    · rw [idx_ltr hd]; rfl
  by_cases h2 : u * ltr (cu x.right) (g, b) = 1
  · rw [h2, idx_one]
    have h3 : u = ltr (cu x.right) (g, b)⁻¹ := by
      rw [map_inv]; exact eq_inv_of_mul_eq_one_left h2
    rw [h3, idx_ltr]
    · rfl
    · intro e
      rw [e, map_one] at h3
      exact h1 h3
  · rw [idx_mul_ltr h1 h2]

lemma lab_mul_mem (w : Nor B) (x : Gam B) {a : Gam B} (ha : a ∈ Asub B) :
    lab w (x * a) = lab w x := by
  obtain ⟨g, n, b, rfl⟩ := mem_Asub.1 ha
  exact lab_mul_av _ _ _ _ _

lemma lab_mul_brg {w : Nor B} {x : Gam B} (h : x.left ≠ w) : lab w (x * brg) = lab w x := by
  rw [lab, lab, mul_brg_left]
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (mt idx_eq_none.1 (show w⁻¹ * x.left ≠ 1 from
    fun e ↦ h (inv_mul_eq_one.1 e).symm))
  rw [hy]; rfl

/-- The position of one sheet relative to another one. A vertex that is not in the bush of `w` that
contains the sheet `w'` lies, for the sheet `w'`, in the bush that contains the sheet `w`. -/
lemma lab_other {w w' : Nor B} (hne : w ≠ w') {x y z : Gam B} (hy : y.left = w') (hz : z.left = w)
    (hx : lab w x ≠ lab w y) : lab w' x = lab w' z := by
  have hp : w⁻¹ * w' ≠ 1 := fun e ↦ hne (inv_mul_eq_one.1 e)
  have hp' : (w⁻¹ * w')⁻¹ ≠ 1 := inv_ne_one.2 hp
  have e1 : w'⁻¹ * x.left = (w⁻¹ * w')⁻¹ * (w⁻¹ * x.left) := by group
  have e2 : w'⁻¹ * z.left = (w⁻¹ * w')⁻¹ := by rw [hz]; group
  have h3 : idx (w'⁻¹ * x.left) = idx (w⁻¹ * w')⁻¹ := by
    rw [e1]
    refine idx_mul hp' ?_
    rw [inv_inv]
    intro e
    apply hx
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 (mt idx_eq_none.1 hp)
    rw [lab, lab, hy, ← e, hc]; rfl
  rw [lab, lab, h3, e2]
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 (mt idx_eq_none.1 hp')
  rw [hc]; rfl

/-- A vertex of the same face and the same sheet lies on the same line. -/
lemma exists_zpow_of_same {x y : Gam B} (h1 : x⁻¹ * y ∈ Asub B) (h2 : x.left = y.left) :
    ∃ k : ℤ, y = x * av 1 k 1 := by
  obtain ⟨g, n, b, h⟩ := mem_Asub.1 h1
  have e : y = x * av g n b := by rw [← h, mul_inv_cancel_left]
  have e1 := congrArg SemidirectProduct.left e
  rw [mul_av_left, ← h2, left_eq_mul, ltr_eq_one] at e1
  have hg : g = 1 := congrArg Prod.fst e1
  have hb : b = 1 := congrArg Prod.snd e1
  exact ⟨n, by rw [e, hg, hb]⟩

end MinimalSpanningForests
