import Conjectures.CillerueloQuasiSidon.RolesOrbits
import Conjectures.CillerueloQuasiSidon.RolesRank
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# The binary vectors resolving the quadratic ambiguity (roles.md)

For a pair of parabolas `P_α, P_β` over a finite field `F` with `2 ≠ 0` and
`α β (α + β) (α - β) ≠ 0`, the sum `P_α(x) + P_β(y)` has at most one other preimage, the
second preimage `σ(x, y)`. roles.md resolves this ambiguity with binary vectors in
`𝔽₂^E × 𝔽₂^μ`, where `E` is the set of two-element orbits of `σ` and `μ = |F| - 3` is the
number of message positions.

* The *first role* either uses the designated curve with parameter `x` (`firstOn x`: its bits
  on `S_x` are prescribed, opposite for the two first entries of each orbit, and all other bits
  are free) or does not (`firstOff`: message positions zero, all bits of `E` free).
* The *second role* has `μ` free bits, written unchanged at the message positions; on `E` it
  writes linear functions of them (`secondVec T`), zero on a forbidden set `T`, namely `T = T_y`
  when it uses the designated curve with parameter `y` (`secondOn y`) and `T = ∅` otherwise
  (`secondOff`). The linear functions have full rank on every `S_x \ T`.

Proved here:
* `binary_resolve`: the two preimages `(x, y)` and `σ(x, y) ≠ (x, y)` give different sums of
  the binary vectors (when both roles use their designated curves);
* `binary_recover_on`, `binary_recover_off`: once the curves and parameters are known, the sum
  determines both vectors;
* `card_firstOn`, `card_firstOff`, `card_secondVec_image`: `4 |firstOn x| = 2^|E|`,
  `|firstOff| = 2^|E|` and `|secondOn y| = |secondOff| = 2^μ`.
-/

namespace CillerueloQuasiSidon

open Module

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The number of message positions, `|F| - 3`. -/
def msgLen (F : Type*) [Fintype F] : ℕ := Fintype.card F - 3

/-- The orbit coordinates as a type. -/
abbrev Orb (α β : F) := ↥(orbits α β)

/-- The group of binary vectors `𝔽₂^E × 𝔽₂^μ`. -/
abbrev BCode (α β : F) := (Orb α β → ZMod 2) × (Fin (msgLen F) → ZMod 2)

noncomputable instance instDecidableEqBCode (α β : F) : DecidableEq (BCode α β) :=
  inferInstance

noncomputable instance instFintypeBCode (α β : F) : Fintype (BCode α β) :=
  inferInstance

/-- The prescribed bit of the first role at orbit `e` for first entry `x`: `0` at one chosen
first entry of the orbit and `1` elsewhere. -/
noncomputable def piBit (e : Sym2 (F × F)) (x : F) : ZMod 2 :=
  if x = (Quot.out e).1.1 then 0 else 1

omit [Field F] [Fintype F] in
lemma piBit_ne {p q : F × F} (h : p.1 ≠ q.1) : piBit s(p, q) p.1 ≠ piBit s(p, q) q.1 := by
  have hout : s((Quot.out s(p, q)).1, (Quot.out s(p, q)).2) = s(p, q) := Quot.out_eq _
  unfold piBit
  rcases Sym2.eq_iff.1 hout with ⟨h1, -⟩ | ⟨h1, -⟩
  · rw [h1]; simp [Ne.symm h]
  · rw [h1]; simp [h]

variable (α β : F)

/-- First role using the designated curve with parameter `x`. -/
noncomputable def firstOn (x : F) : Finset (BCode α β) :=
  Finset.univ.image fun h : ({e : Orb α β // (e : Sym2 (F × F)) ∉ orbitsFst α β x} → ZMod 2) ×
      (Fin (msgLen F) → ZMod 2) =>
    ((fun e => if he : (e : Sym2 (F × F)) ∈ orbitsFst α β x then piBit (e : Sym2 (F × F)) x
      else h.1 ⟨e, he⟩), h.2)

/-- First role not using the designated curve. -/
noncomputable def firstOff : Finset (BCode α β) :=
  Finset.univ.image fun f : Orb α β → ZMod 2 => (f, 0)

/-- The coordinates of `S_x` outside the forbidden set `T`. -/
noncomputable def sSet (T : Finset (Sym2 (F × F))) (x : F) : Finset (Orb α β) :=
  Finset.univ.filter fun e => (e : Sym2 (F × F)) ∈ orbitsFst α β x ∧ (e : Sym2 (F × F)) ∉ T

/-- The rows of the second role for the forbidden set `T`, of full rank on every `S_x \ T`
when possible. -/
noncomputable def rows (T : Finset (Sym2 (F × F))) : Orb α β → Fin (msgLen F) → ZMod 2 := by
  classical
  exact if h : ∀ x, finrank (ZMod 2) (Fin (msgLen F) → ZMod 2) ≤ (sSet α β T x).card then
    Classical.choose (exists_rows_spanning (K := ZMod 2) (sSet α β T) (fun e x y z hx hy hz =>
      orbitsFst_deg (e : Sym2 (F × F)) x y z (Finset.mem_filter.1 hx).2.1
        (Finset.mem_filter.1 hy).2.1 (Finset.mem_filter.1 hz).2.1) h)
  else 0

lemma rows_spec (T : Finset (Sym2 (F × F)))
    (h : ∀ x, msgLen F ≤ (sSet α β T x).card) (x : F) :
    Submodule.span (ZMod 2) (rows α β T '' ↑(sSet α β T x)) = ⊤ := by
  classical
  have h' : ∀ x, finrank (ZMod 2) (Fin (msgLen F) → ZMod 2) ≤ (sSet α β T x).card := by
    intro x; rw [finrank_fin_fun]; exact h x
  unfold rows
  split_ifs
  exact Classical.choose_spec (exists_rows_spanning (K := ZMod 2) (sSet α β T)
    (fun e x y z hx hy hz => orbitsFst_deg (e : Sym2 (F × F)) x y z
      (Finset.mem_filter.1 hx).2.1 (Finset.mem_filter.1 hy).2.1
      (Finset.mem_filter.1 hz).2.1) h') x

/-- The vector of the second role with message `u` and forbidden set `T`. -/
noncomputable def secondVec (T : Finset (Sym2 (F × F))) (u : Fin (msgLen F) → ZMod 2) :
    BCode α β :=
  (fun e => if (e : Sym2 (F × F)) ∈ T then 0 else rows α β T e ⬝ᵥ u, u)

/-- Second role using the designated curve with parameter `y`. -/
noncomputable def secondOn (y : F) : Finset (BCode α β) :=
  Finset.univ.image (secondVec α β (orbitsSnd α β y))

/-- Second role not using the designated curve. -/
noncomputable def secondOff : Finset (BCode α β) :=
  Finset.univ.image (secondVec α β ∅)

/-! ### Membership -/

variable {α β}

lemma mem_firstOn {x : F} {c : BCode α β} (hc : c ∈ firstOn α β x) {e : Orb α β}
    (he : (e : Sym2 (F × F)) ∈ orbitsFst α β x) : c.1 e = piBit (e : Sym2 (F × F)) x := by
  obtain ⟨h, -, rfl⟩ := Finset.mem_image.1 hc
  simp [he]

lemma mem_firstOff {c : BCode α β} (hc : c ∈ firstOff α β) : c.2 = 0 := by
  obtain ⟨f, -, rfl⟩ := Finset.mem_image.1 hc
  rfl

/-! ### Full rank -/

/-- A vector orthogonal to a spanning set vanishes. -/
lemma eq_zero_of_span_dot {n : ℕ} {S : Set (Fin n → ZMod 2)}
    (hS : Submodule.span (ZMod 2) S = ⊤) {w : Fin n → ZMod 2} (hw : ∀ v ∈ S, v ⬝ᵥ w = 0) :
    w = 0 := by
  let φ : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun v => v ⬝ᵥ w
      map_add' := fun a b => add_dotProduct a b w
      map_smul' := fun c v => by simp [smul_dotProduct] }
  have hle : Submodule.span (ZMod 2) S ≤ LinearMap.ker φ :=
    Submodule.span_le.2 fun v hv => by simpa [φ] using hw v hv
  rw [hS] at hle
  funext t
  have : Pi.single t 1 ∈ LinearMap.ker φ := hle Submodule.mem_top
  simpa [φ, single_dotProduct] using this

section Field

variable (h2 : (2 : F) ≠ 0) (hα : α ≠ 0) (hβ : β ≠ 0) (hab : α + β ≠ 0) (hamb : α ≠ β)

lemma card_sSet (T : Finset (Sym2 (F × F))) (x : F) :
    (sSet α β T x).card = (orbitsFst α β x \ T).card := by
  classical
  rw [← Finset.card_map (Function.Embedding.subtype _)]
  congr 1
  ext e
  simp only [sSet, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.coe_subtype, Finset.mem_sdiff]
  constructor
  · rintro ⟨e', ⟨h1, h2⟩, rfl⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨e, (Finset.mem_filter.1 h1).1⟩, ⟨h1, h2⟩, rfl⟩

include h2 hβ hab hamb in
/-- Every `S_x \ T_y` has at least `μ` coordinates. -/
lemma msgLen_le_sSet_snd (y x : F) : msgLen F ≤ (sSet α β (orbitsSnd α β y) x).card := by
  rw [card_sSet]
  have h1 := card_orbitsFst h2 hβ hab (α := α) x
  have h3 := card_orbitsFst_inter_orbitsSnd hab hamb x y
  have h4 : (orbitsFst α β x \ orbitsSnd α β y).card + (orbitsFst α β x ∩ orbitsSnd α β y).card
      = (orbitsFst α β x).card := Finset.card_sdiff_add_card_inter _ _
  unfold msgLen
  omega

include h2 hβ hab in
/-- Every `S_x` has at least `μ` coordinates. -/
lemma msgLen_le_sSet_empty (x : F) : msgLen F ≤ (sSet α β ∅ x).card := by
  rw [card_sSet, Finset.sdiff_empty, card_orbitsFst h2 hβ hab x]
  unfold msgLen; omega

/-! ### Decoding -/

include h2 hab in
/-- **Resolving the two preimages.** If both roles use their designated curves, the two
preimages `(x, y)` and `σ(x, y) ≠ (x, y)` of a sum give different sums of binary vectors. -/
theorem binary_resolve {x y : F} (hne : sig α β (x, y) ≠ (x, y))
    {f f' : BCode α β} (hf : f ∈ firstOn α β x)
    (hf' : f' ∈ firstOn α β (sig α β (x, y)).1) (u u' : Fin (msgLen F) → ZMod 2) :
    f + secondVec α β (orbitsSnd α β y) u ≠
      f' + secondVec α β (orbitsSnd α β (sig α β (x, y)).2) u' := by
  intro h
  set p : F × F := (x, y)
  have hmem : orbit α β p ∈ orbits α β := by
    simp only [orbits, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨p, hne, rfl⟩
  let e : Orb α β := ⟨orbit α β p, hmem⟩
  have hx : (e : Sym2 (F × F)) ∈ orbitsFst α β x :=
    Finset.mem_filter.2 ⟨hmem, p, Sym2.mem_mk_left _ _, rfl⟩
  have hx' : (e : Sym2 (F × F)) ∈ orbitsFst α β (sig α β p).1 :=
    Finset.mem_filter.2 ⟨hmem, sig α β p, Sym2.mem_mk_right _ _, rfl⟩
  have hy : (e : Sym2 (F × F)) ∈ orbitsSnd α β y :=
    Finset.mem_filter.2 ⟨hmem, p, Sym2.mem_mk_left _ _, rfl⟩
  have hy' : (e : Sym2 (F × F)) ∈ orbitsSnd α β (sig α β p).2 :=
    Finset.mem_filter.2 ⟨hmem, sig α β p, Sym2.mem_mk_right _ _, rfl⟩
  have he := congrArg (fun c : BCode α β => c.1 e) h
  simp only [Prod.fst_add, Pi.add_apply, secondVec, hy, hy', ite_true, add_zero] at he
  rw [mem_firstOn hf hx, mem_firstOn hf' hx'] at he
  have hfst : p.1 ≠ (sig α β p).1 := fun h' => sig_fst_ne h2 hab hne h'.symm
  exact piBit_ne hfst he

/-- **Recovery, first role on its curve.** With the parameter `x` known and the rows of full
rank on `S_x \ T`, the sum determines both vectors. -/
theorem binary_recover_on {x : F} {T : Finset (Sym2 (F × F))}
    (hT : ∀ x, msgLen F ≤ (sSet α β T x).card)
    {f f' : BCode α β} (hf : f ∈ firstOn α β x) (hf' : f' ∈ firstOn α β x)
    {u u' : Fin (msgLen F) → ZMod 2}
    (h : f + secondVec α β T u = f' + secondVec α β T u') : f = f' ∧ u = u' := by
  have hu : u = u' := by
    have hw : u - u' = 0 := by
      refine eq_zero_of_span_dot (rows_spec α β T hT x) ?_
      rintro v ⟨e, he, rfl⟩
      have he' := Finset.mem_filter.1 he
      have hc := congrArg (fun c : BCode α β => c.1 e) h
      simp only [Prod.fst_add, Pi.add_apply, secondVec, he'.2.2, ite_false] at hc
      rw [mem_firstOn hf he'.2.1, mem_firstOn hf' he'.2.1] at hc
      rw [dotProduct_sub, add_left_cancel hc, sub_self]
    exact sub_eq_zero.1 hw
  subst hu
  exact ⟨add_right_cancel h, rfl⟩

/-- **Recovery, first role off its curve.** The message is read at the message positions. -/
theorem binary_recover_off {T T' : Finset (Sym2 (F × F))}
    {f f' : BCode α β} (hf : f ∈ firstOff α β) (hf' : f' ∈ firstOff α β)
    {u u' : Fin (msgLen F) → ZMod 2}
    (h : f + secondVec α β T u = f' + secondVec α β T' u') (hTT : T = T') :
    f = f' ∧ u = u' := by
  subst hTT
  have hu : u = u' := by
    have := congrArg Prod.snd h
    simpa [secondVec, mem_firstOff hf, mem_firstOff hf'] using this
  subst hu
  exact ⟨add_right_cancel h, rfl⟩

end Field

/-! ### Cardinalities -/

variable (α β)

lemma card_secondVec_image (T : Finset (Sym2 (F × F))) :
    (Finset.univ.image (secondVec α β T)).card = 2 ^ msgLen F := by
  rw [Finset.card_image_of_injective _ (fun u u' h => congrArg Prod.snd h), Finset.card_univ,
    Fintype.card_fun, ZMod.card, Fintype.card_fin]

lemma card_firstOff : (firstOff α β).card = 2 ^ Fintype.card (Orb α β) := by
  rw [firstOff, Finset.card_image_of_injective _ (fun f f' h => congrArg Prod.fst h),
    Finset.card_univ, Fintype.card_fun, ZMod.card]

variable {α β}

lemma card_firstOn (h2 : (2 : F) ≠ 0) (hβ : β ≠ 0) (hab : α + β ≠ 0) (h3 : 3 ≤ Fintype.card F)
    (x : F) : 4 * (firstOn α β x).card = 2 ^ Fintype.card (Orb α β) := by
  classical
  have hinj : Function.Injective fun h : ({e : Orb α β // (e : Sym2 (F × F)) ∉
      orbitsFst α β x} → ZMod 2) × (Fin (msgLen F) → ZMod 2) =>
      (((fun e => if he : (e : Sym2 (F × F)) ∈ orbitsFst α β x then
        piBit (e : Sym2 (F × F)) x else h.1 ⟨e, he⟩), h.2) : BCode α β) := by
    rintro ⟨h, u⟩ ⟨h', u'⟩ hh
    simp only [Prod.mk.injEq] at hh
    obtain ⟨hh1, rfl⟩ := hh
    congr 1
    funext ⟨e, he⟩
    have := congrFun hh1 e
    simpa [he] using this
  rw [firstOn, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hsub : Fintype.card {e : Orb α β // (e : Sym2 (F × F)) ∈ orbitsFst α β x} =
      Fintype.card F - 1 := by
    rw [← card_orbitsFst h2 hβ hab x, Fintype.card_subtype]
    have := card_sSet (α := α) (β := β) ∅ x
    rw [Finset.sdiff_empty] at this
    rw [← this]
    congr 1
    ext e; simp [sSet]
  have hcompl := Fintype.card_subtype_compl
    (fun e : Orb α β => (e : Sym2 (F × F)) ∈ orbitsFst α β x)
  rw [hsub] at hcompl
  rw [hcompl]
  have hle : Fintype.card F - 1 ≤ Fintype.card (Orb α β) := by
    rw [← hsub]; exact Fintype.card_subtype_le _
  have hexp : Fintype.card (Orb α β) - (Fintype.card F - 1) + msgLen F + 2 =
      Fintype.card (Orb α β) := by
    unfold msgLen; omega
  calc 4 * (2 ^ (Fintype.card (Orb α β) - (Fintype.card F - 1)) * 2 ^ msgLen F)
      = 2 ^ (Fintype.card (Orb α β) - (Fintype.card F - 1) + msgLen F + 2) := by ring
    _ = _ := by rw [hexp]

end CillerueloQuasiSidon
