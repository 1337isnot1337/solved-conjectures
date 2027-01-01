import Conjectures.MinimalSpanningForests.Modular
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel

/-!
# The presentation of the modular group, and cuts of the Farey tessellation

`facEquiv` is the isomorphism of the free product `ℤ/2 * ℤ/3` with `PSL₂(ℤ)`. It is used to show
that a set of Farey edges that contains zero or two sides of every triangle separates the cusps into
two sides (`exists_potential`). `exists_cut` is the case of a two-sided infinite path in the dual
tree.
-/

namespace MinimalSpanningForests

open scoped Pointwise

/-- The factors `ℤ/2` (for `false`) and `ℤ/3` (for `true`). -/
abbrev Fac (b : Bool) := Multiplicative (ZMod (cond b 3 2))

/-- The generators `σ` and `τ`. -/
def facGen (b : Bool) : Lam := cond b ta sg

lemma facGen_pow (b : Bool) : facGen b ^ (cond b 3 2 : ℕ) = 1 := by
  cases b
  · exact (pow_two _).trans sg_mul_sg
  · change ta ^ 3 = 1
    rw [pow_succ, pow_two, ta_cube]

/-- The homomorphism from a cyclic group of order `n` that is given by an element `g` with
`g ^ n = 1`. -/
def cyc {K : Type*} [Group K] (n : ℕ) (g : K) (h : g ^ n = 1) : Multiplicative (ZMod n) →* K :=
  AddMonoidHom.toMultiplicativeLeft (ZMod.lift n ⟨zmultiplesHom (Additive K) (Additive.ofMul g), by
    change ((n : ℤ) • Additive.ofMul g) = 0
    rw [natCast_zsmul, ← ofMul_pow, h, ofMul_one]⟩)

lemma cyc_apply {K : Type*} [Group K] (n : ℕ) (g : K) (h : g ^ n = 1) (k : ℕ) :
    cyc n g h (Multiplicative.ofAdd (k : ZMod n)) = g ^ k := by
  change Additive.toMul (ZMod.lift n _ (k : ZMod n)) = _
  have := ZMod.lift_coe n ⟨zmultiplesHom (Additive K) (Additive.ofMul g), by
    change ((n : ℤ) • Additive.ofMul g) = 0
    rw [natCast_zsmul, ← ofMul_pow, h, ofMul_one]⟩ (k : ℤ)
  rw [Int.cast_natCast] at this
  refine (congrArg Additive.toMul this).trans ?_
  change Additive.toMul ((k : ℤ) • Additive.ofMul g) = _
  rw [natCast_zsmul, ← ofMul_pow, toMul_ofMul]

/-- The homomorphism `ℤ/2 * ℤ/3 → PSL₂(ℤ)` that maps the generators to `σ` and `τ`. -/
def facHom : Monoid.CoprodI Fac →* Lam :=
  Monoid.CoprodI.lift fun b ↦ cyc _ (facGen b) (facGen_pow b)

lemma facHom_gen (b : Bool) :
    facHom (Monoid.CoprodI.of (i := b) (Multiplicative.ofAdd 1)) = facGen b := by
  rw [facHom, Monoid.CoprodI.lift_of]
  have := cyc_apply (cond b 3 2) (facGen b) (facGen_pow b) 1
  rwa [Nat.cast_one, pow_one] at this

lemma facHom_surjective : Function.Surjective facHom := by
  rw [← MonoidHom.range_eq_top, eq_top_iff]
  have h1 : (⊤ : Subgroup Lam) =
      (Subgroup.closure {ModularGroup.S, ModularGroup.T}).map (QuotientGroup.mk' _) := by
    rw [SpecialLinearGroup.SL2Z_generators, ← MonoidHom.range_eq_map]
    exact (MonoidHom.range_eq_top.2 (QuotientGroup.mk'_surjective _)).symm
  rw [h1, MonoidHom.map_closure, Subgroup.closure_le]
  have hS : sg ∈ facHom.range := ⟨_, facHom_gen false⟩
  have hT : ta ∈ facHom.range := ⟨_, facHom_gen true⟩
  rintro _ ⟨x, rfl | rfl, rfl⟩
  · exact hS
  · have : gm ∈ facHom.range := by rw [gm_eq]; exact mul_mem hS hT
    exact this

/-- The elements whose reduced word starts with `σ` or with a power of `τ`. -/
private def pp (b : Bool) : Set Lam := cond b Bd {x | x = sg ∨ sg * x ∈ Bd}

lemma facHom_injective : Function.Injective facHom := by
  have hinv : ∀ (y : Lam), c₂ = ta * sg ∧ c₁ = ta * ta * sg := fun _ ↦ ⟨rfl, ta_sq_mul_sg.symm⟩
  refine Monoid.CoprodI.lift_injective_of_ping_pong _ (Or.inr ⟨true, ?_⟩) pp ?_ ?_ ?_
  · change (3 : Cardinal) ≤ Cardinal.mk (ZMod 3)
    rw [Cardinal.mk_fintype, ZMod.card]
    norm_num
  · rintro (_ | _)
    · exact ⟨sg, Or.inl rfl⟩
    · exact ⟨_, mul_sg_mem_Bd (c₁_mul_mem (Or.inl rfl))⟩
  · have : Disjoint (pp false) (pp true) := by
      refine Set.disjoint_left.2 ?_
      rintro x (rfl | h) h'
      · exact sg_notMem_Bd h'
      · exact sg_mul_notMem h' h
    rintro (_ | _) (_ | _) h
    · exact (h rfl).elim
    · exact this
    · exact this.symm
    · exact (h rfl).elim
  · have hcl : ∀ x ∈ pp false, Cl (sg * x) := by
      rintro x (rfl | h)
      · exact Or.inl sg_mul_sg
      · exact Or.inr (Or.inr h)
    have hsx : ∀ x : Lam, sg * (sg * x) = x := fun x ↦ by rw [← mul_assoc, sg_mul_sg, one_mul]
    rintro (_ | _) (_ | _) h g hg
    · exact (h rfl).elim
    · have : g = Multiplicative.ofAdd ((1 : ℕ) : ZMod 2) := by
        revert hg; revert g
        change ∀ g : ZMod 2, g ≠ 0 → g = ((1 : ℕ) : ZMod 2)
        decide
      subst this
      rintro _ ⟨x, hx, rfl⟩
      have e := cyc_apply 2 (facGen false) (facGen_pow false) 1
      change cyc 2 (facGen false) _ _ * x ∈ _
      rw [e, pow_one]
      refine Or.inr ?_
      change sg * (sg * x) ∈ Bd
      rw [hsx]
      exact hx
    · have : g = Multiplicative.ofAdd ((1 : ℕ) : ZMod 3) ∨
          g = Multiplicative.ofAdd ((2 : ℕ) : ZMod 3) := by
        revert hg; revert g
        change ∀ g : ZMod 3, g ≠ 0 → g = ((1 : ℕ) : ZMod 3) ∨ g = ((2 : ℕ) : ZMod 3)
        decide
      rintro _ ⟨x, hx, rfl⟩
      change cyc 3 (facGen true) _ _ * x ∈ Bd
      rcases this with rfl | rfl
      · have e := cyc_apply 3 (facGen true) (facGen_pow true) 1
        rw [e, pow_one]
        change ta * x ∈ Bd
        rw [← hsx x, ← mul_assoc, ta_mul_sg]
        exact c₂_mul_mem (hcl x hx)
      · have e := cyc_apply 3 (facGen true) (facGen_pow true) 2
        rw [e, pow_two]
        change ta * ta * x ∈ Bd
        rw [← hsx x, ← mul_assoc, ta_sq_mul_sg]
        exact c₁_mul_mem (hcl x hx)
    · exact (h rfl).elim

/-- `PSL₂(ℤ) = ⟨σ, τ | σ², τ³⟩`. -/
noncomputable def facEquiv : Monoid.CoprodI Fac ≃* Lam :=
  MulEquiv.ofBijective facHom ⟨facHom_injective, facHom_surjective⟩

/-- A function `c` on the Farey edges whose sum over the sides of each triangle is even is the
difference of a function `φ` on the cusps. -/
theorem exists_potential (c : Lam → ZMod 2) (hs : ∀ x, c (x * sg) = c x)
    (ht : ∀ x, c x + c (x * ta) + c (x * (ta * ta)) = 0) :
    ∃ φ : Lam → ZMod 2, (∀ x, φ (x * gm) = φ x) ∧ ∀ x, φ (x * sg) = φ x + c x := by
  have h2 : ∀ i : ZMod 2, i + i = 0 := by decide
  let E : Type := Lam × ZMod 2
  let S : Equiv.Perm E := ⟨fun p ↦ (p.1 * sg, p.2 + c p.1), fun p ↦ (p.1 * sg, p.2 + c p.1),
    fun p ↦ by
      refine Prod.ext ?_ ?_
      · change p.1 * sg * sg = p.1; rw [mul_assoc, sg_mul_sg, mul_one]
      · change p.2 + c p.1 + c (p.1 * sg) = p.2; rw [hs, add_assoc, h2, add_zero],
    fun p ↦ by
      refine Prod.ext ?_ ?_
      · change p.1 * sg * sg = p.1; rw [mul_assoc, sg_mul_sg, mul_one]
      · change p.2 + c p.1 + c (p.1 * sg) = p.2; rw [hs, add_assoc, h2, add_zero]⟩
  let f : E → E := fun p ↦ (p.1 * ta, p.2 + c p.1)
  have hf : ∀ p, f (f (f p)) = p := fun p ↦ by
    refine Prod.ext ?_ ?_
    · change p.1 * ta * ta * ta = p.1
      rw [mul_assoc, mul_assoc, ← mul_assoc ta, ta_cube, mul_one]
    · change p.2 + c p.1 + c (p.1 * ta) + c (p.1 * ta * ta) = p.2
      rw [mul_assoc, add_assoc, add_assoc, ← add_assoc (c p.1), ht, add_zero]
  let T : Equiv.Perm E := ⟨f, fun p ↦ f (f p), hf, hf⟩
  have hS : S * S = 1 := Equiv.ext S.left_inv
  have hT : T * T * T = 1 := Equiv.ext hf
  let g : Bool → (Equiv.Perm E)ᵐᵒᵖ := fun b ↦ cond b (MulOpposite.op T) (MulOpposite.op S)
  have hg : ∀ b, g b ^ (cond b 3 2 : ℕ) = 1 := by
    rintro (_ | _)
    · change MulOpposite.op S ^ 2 = 1
      rw [pow_two, ← MulOpposite.op_mul, hS, MulOpposite.op_one]
    · change MulOpposite.op T ^ 3 = 1
      rw [pow_succ, pow_two, ← MulOpposite.op_mul, ← MulOpposite.op_mul, ← mul_assoc, hT,
        MulOpposite.op_one]
  let Ψ : Monoid.CoprodI Fac →* (Equiv.Perm E)ᵐᵒᵖ :=
    Monoid.CoprodI.lift fun b ↦ cyc _ (g b) (hg b)
  have hΨ : ∀ b, Ψ (Monoid.CoprodI.of (i := b) (Multiplicative.ofAdd 1)) = g b := fun b ↦ by
    change Monoid.CoprodI.lift (fun b ↦ cyc _ (g b) (hg b)) _ = _
    rw [Monoid.CoprodI.lift_of]
    have := cyc_apply (cond b 3 2) (g b) (hg b) 1
    rwa [Nat.cast_one, pow_one] at this
  let R : Lam →* (Equiv.Perm E)ᵐᵒᵖ := Ψ.comp facEquiv.symm.toMonoidHom
  have hR : ∀ b, R (facGen b) = g b := fun b ↦ by
    change Ψ (facEquiv.symm (facGen b)) = _
    rw [← hΨ b]
    congr 1
    rw [MulEquiv.symm_apply_eq]
    exact (facHom_gen b).symm
  have hRmul : ∀ x y p, (R (x * y)).unop p = (R y).unop ((R x).unop p) := fun x y p ↦ by
    rw [map_mul, MulOpposite.unop_mul]; rfl
  have hRS : ∀ p, (R sg).unop p = S p := fun p ↦ by
    have := hR false; change R sg = MulOpposite.op S at this; rw [this]; rfl
  have hRT : ∀ p, (R ta).unop p = T p := fun p ↦ by
    have := hR true; change R ta = MulOpposite.op T at this; rw [this]; rfl
  have hfst : ∀ x p, ((R x).unop p).1 = p.1 * x := by
    intro x
    obtain ⟨w, rfl⟩ := facEquiv.surjective x
    induction w using Monoid.CoprodI.induction_on with
    | one => intro p; simp
    | of b m =>
      obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = (Multiplicative.ofAdd 1) ^ k :=
        ⟨(Multiplicative.toAdd m).val, by
          rw [← ofAdd_nsmul, nsmul_one]
          have : NeZero (cond b 3 2) := ⟨by cases b <;> decide⟩
          rw [ZMod.natCast_zmod_val]; rfl⟩
      have hk : ∀ k : ℕ, facEquiv (Monoid.CoprodI.of (i := b) (Multiplicative.ofAdd 1 ^ k)) =
          facGen b ^ k := fun k ↦ by
        rw [map_pow, map_pow]; congr 1; exact facHom_gen b
      rw [hk]
      clear hk
      induction k with
      | zero => intro p; simp
      | succ k ih =>
        intro p
        rw [pow_succ, hRmul, ← mul_assoc, ← ih]
        cases b
        · exact congrArg Prod.fst (hRS _)
        · exact congrArg Prod.fst (hRT _)
    | mul a b ha hb =>
      intro p
      rw [map_mul, hRmul, hb, ha, mul_assoc]
  have h1 : ∀ x, ((R x).unop (1, 0)).1 = x := fun x ↦ by rw [hfst, one_mul]
  refine ⟨fun x ↦ ((R x).unop (1, 0)).2, fun x ↦ ?_, fun x ↦ ?_⟩
  · dsimp only
    rw [gm_eq, hRmul, hRmul, hRT, hRS]
    change ((R x).unop (1, 0)).2 + c ((R x).unop (1, 0)).1 + c (((R x).unop (1, 0)).1 * sg) = _
    rw [hs, add_assoc, h2, add_zero]
  · dsimp only
    rw [hRmul, hRS]
    change ((R x).unop (1, 0)).2 + c ((R x).unop (1, 0)).1 = _
    rw [h1]

/-- A two-sided infinite path in the dual tree of the Farey tessellation, as a sequence of directed
edges. -/
def IsPathZ (π : ℤ → Lam) : Prop := ∀ n, π (n + 1) = π n * c₁ ∨ π (n + 1) = π n * c₂

/-- The edges of the path, with both directions. -/
def pathEdges (π : ℤ → Lam) : Set Lam := {x | ∃ n, x = π n ∨ x = π n * sg}

lemma mem_pathEdges_mul_sg {π : ℤ → Lam} {x : Lam} : x * sg ∈ pathEdges π ↔ x ∈ pathEdges π := by
  have h : ∀ y : Lam, y * sg * sg = y := fun y ↦ by rw [mul_assoc, sg_mul_sg, mul_one]
  constructor
  · rintro ⟨n, e | e⟩
    · exact ⟨n, Or.inr (by rw [← e, h])⟩
    · exact ⟨n, Or.inl (mul_right_cancel e)⟩
  · rintro ⟨n, rfl | rfl⟩
    · exact ⟨n, Or.inr rfl⟩
    · exact ⟨n, Or.inl (h _)⟩

/-- Later edges of a path lie beyond the earlier ones. -/
lemma IsPathZ.beyond {π : ℤ → Lam} (h : IsPathZ π) (m : ℤ) (k : ℕ) :
    ∃ μ, π (m + k) = π m * μ ∧ (k = 0 → μ = 1) ∧ (0 < k → μ ∈ Bd) ∧ ∀ x ∈ Bd, μ * x ∈ Bd := by
  induction k generalizing m with
  | zero => exact ⟨1, by simp, fun _ ↦ rfl, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨μ, h1, h2, h3, h4⟩ := ih (m + 1)
    have hcl : Cl μ := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · exact Or.inl (h2 h0)
      · exact Or.inr (Or.inr (h3 h0))
    have e : m + ((k + 1 : ℕ) : ℤ) = m + 1 + k := by push_cast; ring
    rcases h m with hm | hm
    · refine ⟨c₁ * μ, by rw [e, h1, hm, mul_assoc], by simp, fun _ ↦ c₁_mul_mem hcl, fun x hx ↦ ?_⟩
      rw [mul_assoc]; exact c₁_mul_mem (Or.inr (Or.inr (h4 x hx)))
    · refine ⟨c₂ * μ, by rw [e, h1, hm, mul_assoc], by simp, fun _ ↦ c₂_mul_mem hcl, fun x hx ↦ ?_⟩
      rw [mul_assoc]; exact c₂_mul_mem (Or.inr (Or.inr (h4 x hx)))

lemma cl_sg : Cl sg := Or.inr (Or.inl rfl)

lemma cl_one : Cl 1 := Or.inl rfl

/-- The third side of a triangle on the path is not on the path. -/
lemma IsPathZ.third_notMem {π : ℤ → Lam} (h : IsPathZ π) (n : ℤ) {c c' : Lam}
    (hn : π (n + 1) = π n * c') (hcc : ∀ x y, Cl x → Cl y → c * x ≠ c' * y)
    (hc : ∀ x, Cl x → c * x ∈ Bd) : π n * c ∉ pathEdges π := by
  have key : ∀ m s, Cl s → π m ≠ π n * (c * s) := by
    intro m s hs e
    rcases lt_or_ge n m with hm | hm
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = n + 1 + k := ⟨(m - (n + 1)).toNat, by omega⟩
      obtain ⟨μ, h1, h2, h3, -⟩ := h.beyond (n + 1) k
      have hcl : Cl μ := by
        rcases Nat.eq_zero_or_pos k with h0 | h0
        · exact Or.inl (h2 h0)
        · exact Or.inr (Or.inr (h3 h0))
      rw [h1, hn, mul_assoc] at e
      exact hcc s μ hs hcl (mul_left_cancel e).symm
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = m + k := ⟨(n - m).toNat, by omega⟩
      obtain ⟨μ, h1, -, -, h4⟩ := h.beyond m k
      rw [h1, mul_assoc, left_eq_mul] at e
      have := h4 _ (hc s hs)
      rw [e] at this
      exact one_notMem_Bd this
  rintro ⟨m, e | e⟩
  · exact key m 1 cl_one (by rw [mul_one]; exact e.symm)
  · refine key m sg cl_sg ?_
    rw [← mul_assoc, e, mul_assoc, sg_mul_sg, mul_one]

/-- **The remark on cuts in Section 2.** A two-sided infinite path in the dual tree divides the
cusps into two sides: two cusps that are joined by an edge are on different sides exactly if the
edge belongs to the path. -/
theorem IsPathZ.exists_cut {π : ℤ → Lam} (h : IsPathZ π) :
    ∃ side : Lam → Prop, (∀ x, side (x * gm) ↔ side x) ∧
      ∀ x, (side (x * sg) ↔ side x) ↔ x ∉ pathEdges π := by
  classical
  let c : Lam → ZMod 2 := fun x ↦ if x ∈ pathEdges π then 1 else 0
  have hc1 : ∀ {x}, x ∈ pathEdges π → c x = 1 := fun hx ↦ ite_eq_left hx
  have hc0 : ∀ {x}, x ∉ pathEdges π → c x = 0 := fun hx ↦ ite_eq_right hx
  have hs : ∀ x, c (x * sg) = c x := fun x ↦ by
    change ite _ _ _ = ite _ _ _
    rw [mem_pathEdges_mul_sg]
  have hta : ∀ x, c (x * ta) = c (x * c₂) := fun x ↦ by rw [← ta_mul_sg, ← mul_assoc, hs]
  have hta2 : ∀ x, c (x * (ta * ta)) = c (x * c₁) := fun x ↦ by
    have := hs (x * (ta * ta))
    rw [mul_assoc x, ta_sq_mul_sg] at this
    exact this.symm
  have key : ∀ n, c (π n) + c (π n * ta) + c (π n * (ta * ta)) = 0 := fun n ↦ by
    rw [hta, hta2, hc1 ⟨n, Or.inl rfl⟩]
    rcases h n with hn | hn
    · rw [hc0 (h.third_notMem n hn (fun x y hx hy e ↦ c₁_ne_c₂ hy hx e.symm) fun _ ↦ c₂_mul_mem),
        hc1 ⟨n + 1, Or.inl hn.symm⟩]
      decide
    · rw [hc0 (h.third_notMem n hn (fun x y hx hy ↦ c₁_ne_c₂ hx hy) fun _ ↦ c₁_mul_mem),
        hc1 ⟨n + 1, Or.inl hn.symm⟩]
      decide
  have hrot : ∀ x, c (x * ta) + c (x * ta * ta) + c (x * ta * (ta * ta)) =
      c x + c (x * ta) + c (x * (ta * ta)) := fun x ↦ by
    have : x * ta * (ta * ta) = x := by
      rw [mul_assoc, ← mul_assoc ta, ta_cube, mul_one]
    rw [this, mul_assoc]; abel
  have hmem : ∀ x, x ∈ pathEdges π → c x + c (x * ta) + c (x * (ta * ta)) = 0 := by
    rintro x ⟨n, rfl | rfl⟩
    · exact key n
    · have hn := h (n - 1)
      rw [sub_add_cancel] at hn
      have k := key (n - 1)
      rcases hn with hn | hn
      · rw [hn, ← ta_sq_mul_sg, mul_assoc, mul_assoc, sg_mul_sg, mul_one, ← mul_assoc, hrot, hrot]
        exact k
      · rw [hn, ← ta_mul_sg, mul_assoc, mul_assoc, sg_mul_sg, mul_one, hrot]
        exact k
  have ht : ∀ x, c x + c (x * ta) + c (x * (ta * ta)) = 0 := by
    intro x
    by_cases h1 : x ∈ pathEdges π
    · exact hmem x h1
    by_cases h2 : x * ta ∈ pathEdges π
    · rw [← hrot]; exact hmem _ h2
    by_cases h3 : x * (ta * ta) ∈ pathEdges π
    · rw [← hrot, ← hrot, mul_assoc x]; exact hmem _ h3
    rw [hc0 h1, hc0 h2, hc0 h3]; decide
  obtain ⟨φ, h1, h2⟩ := exists_potential c hs ht
  refine ⟨fun x ↦ φ x = 0, fun x ↦ by change φ _ = 0 ↔ φ _ = 0; rw [h1], fun x ↦ ?_⟩
  change (φ _ = 0 ↔ φ _ = 0) ↔ _
  rw [h2]
  have hz : ∀ i : ZMod 2, (i + 1 = 0 ↔ i = 0) → False := by decide
  by_cases hx : x ∈ pathEdges π
  · rw [hc1 hx]
    exact ⟨fun e ↦ (hz _ e).elim, fun e ↦ (e hx).elim⟩
  · rw [hc0 hx, add_zero]
    exact ⟨fun _ ↦ hx, fun _ ↦ Iff.rfl⟩

end MinimalSpanningForests
