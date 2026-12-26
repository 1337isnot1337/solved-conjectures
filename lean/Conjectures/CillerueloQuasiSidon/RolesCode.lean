import Conjectures.CillerueloQuasiSidon.RolesPlane
import Conjectures.CillerueloQuasiSidon.RolesTags

/-!
# The role-separating code in its group (roles.md)

The code group is `CGrp W q l = (Fin W → PComp q) × TagGrp l`: one plane with its three binary
codes for every possible largest scale `k < W` (from `RolesPlane`), and the tag group (from
`RolesTags`). The first role with scale `a` and tag `i` uses the set `CX W q g a i`, the second
role with scale `b` and tag `j` the set `CY W q g b j`. A pair is *retained* (`good`) unless

* `x + y = 0` for the parameters in a plane `k` with `a < k`, `b ≠ k` (the pair `P_1, P_{-1}`),
* `2y + (1+q)u = 0` in the plane `k = a` when `b < a` (the character test), or
* `h + r = 0` in the tag group.

Proved here, for retained pairs:

* `code_order`: given `max a b` and `a ≠ b`, the sum tells which scale is larger;
* `code_swap`: the sum cannot come from the swapped assignment of two distinct tags;
* `code_recover`: with scales and tags known, the sum determines both summands;
* `card_CX_CY`: `128 l |CX| |CY| = (l - 1) |CGrp|`, so the two roles together lose only a
  bounded factor;
* `card_bad`: the pairs that are not retained number at most
  `((W+1)/|F| + 1/(l-1)) |CX| |CY|`.
-/

namespace CillerueloQuasiSidon

open Finset

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] (W : ℕ) (q : F)
variable {l : ℕ} [Fact l.Prime] [NeZero (l - 1)] (g : (ZMod l)ˣ)

/-- The code group. -/
abbrev CGrp (W : ℕ) (q : F) (l : ℕ) := (Fin W → PComp q) × TagGrp l

noncomputable instance instFintypeCGrp : Fintype (CGrp W q l) :=
  inferInstanceAs (Fintype ((Fin W → PComp q) × TagGrp l))

noncomputable instance instDecidableEqCGrp : DecidableEq (CGrp W q l) :=
  inferInstanceAs (DecidableEq ((Fin W → PComp q) × TagGrp l))

/-- The codewords of the first role with scale `a` and tag `i`. -/
noncomputable def CX (a i : ℕ) : Finset (CGrp W q l) :=
  Fintype.piFinset (fun k : Fin W => XSet q a k) ×ˢ XTag g i

/-- The codewords of the second role with scale `b` and tag `j`. -/
noncomputable def CY (b j : ℕ) : Finset (CGrp W q l) :=
  Fintype.piFinset (fun k : Fin W => YSet q b k) ×ˢ YTag g j

/-- The retained pairs. -/
def good (a b : ℕ) (X Y : CGrp W q l) : Prop :=
  (∀ k : Fin W, a < k.val → b ≠ k.val → (X.1 k).1.1 + (Y.1 k).1.1 ≠ 0) ∧
  (∀ k : Fin W, b < a → a = k.val → 2 * (Y.1 k).1.1 + (1 + q) * (X.1 k).1.1 ≠ 0) ∧
  X.2.1 + Y.2.1 ≠ 0

variable {W q g}

lemma mem_CX {a i : ℕ} {X : CGrp W q l} (h : X ∈ CX W q g a i) :
    (∀ k : Fin W, X.1 k ∈ XSet q a k) ∧ X.2 ∈ XTag g i := by
  rw [CX, mem_product, Fintype.mem_piFinset] at h; exact h

lemma mem_CY {b j : ℕ} {Y : CGrp W q l} (h : Y ∈ CY W q g b j) :
    (∀ k : Fin W, Y.1 k ∈ YSet q b k) ∧ Y.2 ∈ YTag g j := by
  rw [CY, mem_product, Fintype.mem_piFinset] at h; exact h

section Decode

variable (hq : GoodQ q)
include hq

/-- **Order of the scales.** Given `max a b` and that the scales differ, the sum of a
retained pair tells which role has the larger scale. -/
theorem code_order {a b a' b' i j i' j' : ℕ} (ha : a < W) (hb : b < W)
    {X Y X' Y' : CGrp W q l}
    (hX : X ∈ CX W q g a i) (hY : Y ∈ CY W q g b j) (hX' : X' ∈ CX W q g a' i')
    (hY' : Y' ∈ CY W q g b' j') (h : X + Y = X' + Y') (hmax : max a b = max a' b')
    (hab : a ≠ b) (hab' : a' ≠ b') (hg : good W q a b X Y) (hg' : good W q a' b' X' Y') :
    (a < b ↔ a' < b') := by
  have hpt : ∀ k, (X.1 k).1 + (Y.1 k).1 = (X'.1 k).1 + (Y'.1 k).1 := fun k => by
    have := congrArg (fun Z : CGrp W q l => (Z.1 k).1) h
    simpa using this
  rcases lt_or_gt_of_ne hab with hlt | hlt <;> rcases lt_or_gt_of_ne hab' with hlt' | hlt'
  · exact iff_of_true hlt hlt'
  · -- `a < b` and `b' < a'`: the second configuration has the larger first scale
    exfalso
    have hk : b = a' := by
      rw [max_eq_right hlt.le, max_eq_left hlt'.le] at hmax; exact hmax
    have ha'W : a' < W := hk ▸ hb
    set k : Fin W := ⟨a', ha'W⟩
    have hX'k : X'.1 k ∈ XSet q a' a' := (mem_CX hX').1 k
    have hY'k : Y'.1 k ∈ YSet q b' a' := (mem_CY hY').1 k
    have hXk : X.1 k ∈ XSet q a a' := (mem_CX hX).1 k
    have hYk : Y.1 k ∈ YSet q a' a' := by
      have := (mem_CY hY).1 k; rw [hk] at this; exact this
    have := plane_order hq (ne_of_lt hlt') (hk ▸ hlt) hX'k hY'k hXk hYk (hpt k).symm
    exact hg'.2.1 k hlt' rfl this
  · -- `b < a` and `a' < b'`
    exfalso
    have hk : a = b' := by
      rw [max_eq_left hlt.le, max_eq_right hlt'.le] at hmax; exact hmax
    set k : Fin W := ⟨a, ha⟩
    have hXk : X.1 k ∈ XSet q a a := (mem_CX hX).1 k
    have hYk : Y.1 k ∈ YSet q b a := (mem_CY hY).1 k
    have hX'k : X'.1 k ∈ XSet q a' a := (mem_CX hX').1 k
    have hY'k : Y'.1 k ∈ YSet q a a := by
      have := (mem_CY hY').1 k; rwa [← hk] at this
    have := plane_order hq (ne_of_lt hlt) (hk ▸ hlt') hXk hYk hX'k hY'k (hpt k)
    exact hg.2.1 k hlt rfl this
  · exact iff_of_false (not_lt.2 hlt.le) (not_lt.2 hlt'.le)

omit hq in
/-- **Assignment of tags.** For distinct tags, a retained sum cannot come from the swapped
assignment. -/
theorem code_swap (hg1 : orderOf g = l - 1) (hl4 : l % 4 = 3) {a b a' b' i j : ℕ}
    (hij : (i : ZMod l) ≠ j) {X Y X' Y' : CGrp W q l}
    (hX : X ∈ CX W q g a i) (hY : Y ∈ CY W q g b j) (hX' : X' ∈ CX W q g a' j)
    (hY' : Y' ∈ CY W q g b' i) (h : X + Y = X' + Y') (hg : good W q a b X Y) : False :=
  tag_swap hg1 hl4 hij (mem_CX hX).2 (mem_CY hY).2 (mem_CX hX').2 (mem_CY hY').2
    (by have := congrArg Prod.snd h; simpa using this) hg.2.2

/-- **Recovery.** With the scales and the (distinct) tags known, the sum of a retained pair
determines both summands. -/
theorem code_recover (hg1 : orderOf g = l - 1) {a b i j : ℕ} (hij : (i : ZMod l) ≠ j)
    {X Y X' Y' : CGrp W q l}
    (hX : X ∈ CX W q g a i) (hY : Y ∈ CY W q g b j) (hX' : X' ∈ CX W q g a i)
    (hY' : Y' ∈ CY W q g b j) (h : X + Y = X' + Y') (hg : good W q a b X Y) :
    X = X' ∧ Y = Y' := by
  have hk : ∀ k, X.1 k = X'.1 k ∧ Y.1 k = Y'.1 k := fun k =>
    plane_recover hq ((mem_CX hX).1 k) ((mem_CX hX').1 k) ((mem_CY hY).1 k)
      ((mem_CY hY').1 k) (by have := congrArg (fun Z : CGrp W q l => Z.1 k) h; simpa using this)
      (hg.1 k)
  obtain ⟨ht1, ht2⟩ := tag_recover hg1 hij (mem_CX hX).2 (mem_CY hY).2 (mem_CX hX').2
    (mem_CY hY').2 (by have := congrArg Prod.snd h; simpa using this) hg.2.2
  exact ⟨Prod.ext (funext fun k => (hk k).1) ht1, Prod.ext (funext fun k => (hk k).2) ht2⟩

end Decode

/-! ### Counting -/

/-- The count of one role in one plane, without the factor at its own scale. -/
noncomputable def nX (q : F) : ℕ := Fintype.card F * (2 ^ Fintype.card (Orb (cc q) (-1)) *
  (2 ^ msgLen F * 2 ^ Fintype.card (Orb (cc q) (dd q))))

/-- The count of the second role in one plane, without the factor at its own scale. -/
noncomputable def nY (q : F) : ℕ :=
  Fintype.card F * (2 ^ msgLen F * (2 ^ Fintype.card (Orb (dd q) 1) * 2 ^ msgLen F))

lemma card_BCode (α β : F) : Fintype.card (BCode α β) = 2 ^ Fintype.card (Orb α β) *
    2 ^ msgLen F := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin]

lemma card_PComp : Fintype.card (PComp q) = nX q * nY q := by
  rw [show Fintype.card (PComp q) = Fintype.card (F × F) * (Fintype.card (BCode (cc q) (-1)) *
      (Fintype.card (BCode (dd q) 1) * Fintype.card (BCode (cc q) (dd q)))) from by
    simp only [Fintype.card_prod]]
  rw [card_BCode, card_BCode, card_BCode, Fintype.card_prod, nX, nY]
  ring

lemma prod_ite_fin {a : ℕ} (ha : a < W) (c : ℕ) :
    ∏ k : Fin W, (if a = k.val then c else 1) = c := by
  rw [Finset.prod_eq_single (⟨a, ha⟩ : Fin W)]
  · simp
  · intro k _ hk
    rw [ite_eq_right_iff.2 (fun h => absurd (Fin.ext h.symm) hk)]
  · simp

section Count

variable (hq : GoodQ q) (h3 : 3 ≤ Fintype.card F)
include hq h3

lemma card_CX {a : ℕ} (ha : a < W) (i : ℕ) :
    16 * (CX W q g a i).card = nX q ^ W * ((l - 1) * l) := by
  rw [CX, card_product, Fintype.card_piFinset, card_XTag]
  have key : ∏ k : Fin W, ((if a = k.val then 16 else 1) * (XSet q a k).card) = nX q ^ W := by
    rw [Finset.prod_congr rfl (fun (k : Fin W) _ => card_XSet hq h3 a k), prod_const, card_univ,
      Fintype.card_fin]; rfl
  rw [prod_mul_distrib, prod_ite_fin ha] at key
  rw [← key]; ring

lemma card_CY {b : ℕ} (hb : b < W) (j : ℕ) :
    4 * (CY W q g b j).card = nY q ^ W * ((l - 1) * l) := by
  rw [CY, card_product, Fintype.card_piFinset, card_YTag]
  have key : ∏ k : Fin W, ((if b = k.val then 4 else 1) * (YSet q b k).card) = nY q ^ W := by
    rw [Finset.prod_congr rfl (fun (k : Fin W) _ => card_YSet hq h3 b k), prod_const, card_univ,
      Fintype.card_fin]; rfl
  rw [prod_mul_distrib, prod_ite_fin hb] at key
  rw [← key]; ring

/-- The two roles together lose only a bounded factor. -/
theorem card_CX_CY {a b : ℕ} (ha : a < W) (hb : b < W) (i j : ℕ) :
    128 * l * ((CX W q g a i).card * (CY W q g b j).card) =
      (l - 1) * Fintype.card (CGrp W q l) := by
  have e1 := card_CX (g := g) hq h3 ha i
  have e2 := card_CY (g := g) hq h3 hb j
  have : 128 * l * ((CX W q g a i).card * (CY W q g b j).card) =
      2 * l * ((16 * (CX W q g a i).card) * (4 * (CY W q g b j).card)) := by ring
  rw [this, e1, e2, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, card_PComp,
    card_TagGrp, mul_pow]
  ring

end Count

/-- Counting pairs in a product with a fiber condition on the second entry. -/
lemma card_filter_pairs {α β γ : Type*} [DecidableEq γ] (S : Finset α) (T : Finset β)
    (φ : α → γ) (ψ : β → γ) (m : ℕ) (hT : ∀ v, m * (T.filter fun y => ψ y = v).card = T.card) :
    m * ((S ×ˢ T).filter fun p => ψ p.2 = φ p.1).card = S.card * T.card := by
  classical
  rw [card_filter, sum_product, mul_sum]
  have : ∀ x ∈ S, m * ∑ y ∈ T, (if ψ y = φ x then 1 else 0) = T.card := by
    intro x _
    rw [← card_filter]; exact hT (φ x)
  rw [sum_congr rfl this, sum_const, smul_eq_mul]

/-- Counting the functions in a product set by a condition on one coordinate. -/
lemma card_filter_piFinset_mem {ι β : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq β]
    (s : ι → Finset β) (k : ι) (P : β → Prop) [DecidablePred P] :
    ((Fintype.piFinset s).filter fun f => P (f k)).card * (s k).card =
      ((s k).filter P).card * (Fintype.piFinset s).card := by
  have hfib : ((Fintype.piFinset s).filter fun f => P (f k)).card =
      ∑ a ∈ (s k).filter P, ((Fintype.piFinset s).filter fun f => f k = a).card := by
    rw [card_eq_sum_card_fiberwise (f := fun f => f k) (t := (s k).filter P)]
    · apply sum_congr rfl
      intro a ha
      rw [filter_filter]
      congr 1
      apply filter_congr
      intro f _
      constructor
      · exact fun h => h.2
      · intro h; rw [h]; exact ⟨(mem_filter.1 ha).2, rfl⟩
    · intro f hf
      rw [Finset.mem_coe, mem_filter, Fintype.mem_piFinset] at hf
      exact Finset.mem_coe.2 (mem_filter.2 ⟨hf.1 k, hf.2⟩)
  rw [hfib, sum_congr rfl (fun a ha => Fintype.card_filter_piFinset_eq_of_mem s k
    (mem_filter.1 ha).1), sum_const, smul_eq_mul, Fintype.card_piFinset,
    ← Finset.mul_prod_erase univ (fun j => (s j).card) (mem_univ k)]
  ring

section Bad

variable (hq : GoodQ q) (h3 : 3 ≤ Fintype.card F) (hg1 : orderOf g = l - 1)
include hq h3

open scoped Classical in
/-- The pairs that are not retained. -/
noncomputable def bad (W : ℕ) (q : F) (g : (ZMod l)ˣ) (a b i j : ℕ) :
    Finset (CGrp W q l × CGrp W q l) :=
  (CX W q g a i ×ˢ CY W q g b j).filter fun p => ¬ good W q a b p.1 p.2

omit hq h3 in
lemma card_CY_filter_plane (hq : GoodQ q) (h3 : 3 ≤ Fintype.card F) (b j : ℕ) (k : Fin W)
    (v : F) : Fintype.card F * ((CY W q g b j).filter fun Y => (Y.1 k).1.1 = v).card =
      (CY W q g b j).card := by
  classical
  rw [CY, filter_product_left (fun Yp : Fin W → PComp q => (Yp k).1.1 = v), card_product,
    card_product]
  have h1 := card_filter_piFinset_mem (fun k : Fin W => YSet q b k) k (fun c => c.1.1 = v)
  have h2 := card_YSet_filter hq h3 b k v
  have hpos : 0 < (YSet q b k).card := by
    have hc := card_YSet hq h3 b k
    have hF : 0 < Fintype.card F := by omega
    have : 0 < (if b = k then 4 else 1) * (YSet q b k).card := by
      rw [hc]; exact Nat.mul_pos hF (by positivity)
    rcases Nat.eq_zero_or_pos (YSet q b k).card with h0 | h0
    · rw [h0, mul_zero] at this; exact absurd this (lt_irrefl 0)
    · exact h0
  have : Fintype.card F * ((Fintype.piFinset fun k : Fin W => YSet q b k).filter
      fun Yp => (Yp k).1.1 = v).card = (Fintype.piFinset fun k : Fin W => YSet q b k).card := by
    apply Nat.eq_of_mul_eq_mul_right hpos
    rw [mul_assoc, h1, ← mul_assoc, h2, mul_comm]
  rw [← mul_assoc, this]

omit hq h3 in
lemma card_CY_filter_tag (b j : ℕ) (r₀ : ZMod (l - 1)) :
    (l - 1) * ((CY W q g b j).filter fun Y => Y.2.1 = r₀).card = (CY W q g b j).card := by
  classical
  rw [CY, filter_product_right (fun Yt : TagGrp l => Yt.1 = r₀), card_product, card_product,
    card_YTag_filter, card_YTag]
  ring

/-- **The discarded pairs are few.** -/
theorem card_bad {a b : ℕ} (ha : a < W) (i j : ℕ) :
    ((bad W q g a b i j).card : ℝ) ≤
      ((W + 1 : ℝ) / Fintype.card F + 1 / (l - 1 : ℕ)) *
        ((CX W q g a i).card * (CY W q g b j).card) := by
  classical
  set S := CX W q g a i
  set T := CY W q g b j
  set A : Fin W → Finset (CGrp W q l × CGrp W q l) := fun k =>
    (S ×ˢ T).filter fun p => (p.2.1 k).1.1 = -(p.1.1 k).1.1
  set k₀ : Fin W := ⟨a, ha⟩
  set A' := (S ×ˢ T).filter fun p => (p.2.1 k₀).1.1 = -(1 + q) / 2 * (p.1.1 k₀).1.1
  set At := (S ×ˢ T).filter fun p => p.2.2.1 = -p.1.2.1
  have hsub : bad W q g a b i j ⊆ (univ.biUnion A ∪ A') ∪ At := by
    intro p hp
    rw [bad, mem_filter] at hp
    obtain ⟨hST, hng⟩ := hp
    simp only [good, not_and_or, not_forall, not_not] at hng
    rcases hng with ⟨k, -, -, hk⟩ | ⟨k, hba, hak, hk⟩ | ht
    · refine mem_union_left _ (mem_union_left _ (mem_biUnion.2 ⟨k, mem_univ _, ?_⟩))
      exact mem_filter.2 ⟨hST, by linear_combination hk⟩
    · have hkk : k = k₀ := Fin.ext hak.symm
      subst hkk
      refine mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hST, ?_⟩))
      have h2 := hq.two
      field_simp
      linear_combination hk
    · exact mem_union_right _ (mem_filter.2 ⟨hST, by linear_combination ht⟩)
  have hA : ∀ k, Fintype.card F * (A k).card = S.card * T.card := fun k =>
    card_filter_pairs S T (fun X => -(X.1 k).1.1) (fun Y => (Y.1 k).1.1) _
      (fun v => card_CY_filter_plane hq h3 b j k v)
  have hA' : Fintype.card F * A'.card = S.card * T.card :=
    card_filter_pairs S T (fun X => -(1 + q) / 2 * (X.1 k₀).1.1) (fun Y => (Y.1 k₀).1.1) _
      (fun v => card_CY_filter_plane hq h3 b j k₀ v)
  have hAt : (l - 1) * At.card = S.card * T.card :=
    card_filter_pairs S T (fun X => -X.2.1) (fun Y => Y.2.1) _
      (fun v => card_CY_filter_tag b j v)
  have hcard := card_le_card hsub
  have hcard2 : (bad W q g a b i j).card ≤ ∑ k, (A k).card + A'.card + At.card := by
    calc (bad W q g a b i j).card ≤ ((univ.biUnion A ∪ A') ∪ At).card := hcard
      _ ≤ (univ.biUnion A ∪ A').card + At.card := card_union_le _ _
      _ ≤ ((univ.biUnion A).card + A'.card) + At.card := by
        gcongr; exact card_union_le _ _
      _ ≤ (∑ k, (A k).card + A'.card) + At.card := by
        gcongr; exact card_biUnion_le
  have hF : (0 : ℝ) < Fintype.card F := by exact_mod_cast (show 0 < Fintype.card F by omega)
  have hl : (0 : ℝ) < ((l - 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (l - 1))
  have eA : ∀ k, ((A k).card : ℝ) = (S.card * T.card : ℝ) / Fintype.card F := fun k => by
    rw [eq_div_iff hF.ne', mul_comm]; exact_mod_cast hA k
  have eA' : (A'.card : ℝ) = (S.card * T.card : ℝ) / Fintype.card F := by
    rw [eq_div_iff hF.ne', mul_comm]; exact_mod_cast hA'
  have eAt : (At.card : ℝ) = (S.card * T.card : ℝ) / ((l - 1 : ℕ) : ℝ) := by
    rw [eq_div_iff hl.ne', mul_comm]; exact_mod_cast hAt
  have : ((bad W q g a b i j).card : ℝ) ≤ ∑ k, ((A k).card : ℝ) + A'.card + At.card := by
    exact_mod_cast hcard2
  rw [Finset.sum_congr rfl (fun k _ => eA k), sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, eA', eAt] at this
  calc ((bad W q g a b i j).card : ℝ) ≤ _ := this
    _ = _ := by field_simp

end Bad

end CillerueloQuasiSidon
