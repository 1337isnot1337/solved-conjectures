import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-!
# A cyclic `EA(2⁹)`-additive `(511, 7, 1)`-design

Formalization of `results/cyclic-additive-steiner-511/PROOF.md` (construction by NHLOCAL),
answering the question of Buratti, Galici, Montinaro, Nakić and Wassermann
(arXiv:2511.01073, §1 and §5).

* `E` is `𝔽₂[X]/(X⁹+X⁴+1)` encoded as `Fin 512` with bitwise xor as addition; `mulA` is
  multiplication by `α = X` (shift, then reduce `X⁹ = X⁴ + 1`).
* `pwZ e = αᵉ` for `e ∈ ℤ/511`; a kernel computation shows `α` has order exactly `511`, so `pwZ`
  is a bijection from `ℤ/511` onto `E ∖ {0}`.
* The blocks are `{α^(b+t) : b ∈ 2ʲA}` (`j < 9`), `{α^(b+t) : b ∈ 2ʲB}` (`j < 3`) and the cosets
  of `H = {0, 73, …, 438}`.
* Zero sums: the thirteen base sums are computed in the kernel; translation by `t` is the
  additive map `mulA^[t]`.
* Pairs: the difference-family lemma — the `504` ordered differences of the twelve base blocks
  are exactly the residues outside `H` (surjectivity by kernel computation, injectivity by
  counting) — so all `130305` pairs are never enumerated.
* The main theorem is transported to every elementary abelian group of order `2⁹`, in particular
  to `Fin 9 → ZMod 2`.
-/

namespace CyclicAdditiveSteiner511

/-! ### Classification of elementary abelian 2-groups of equal order -/

theorem nonempty_addEquiv_of_elementary {G G' : Type*} [AddCommGroup G] [AddCommGroup G']
    [Fintype G] [Fintype G'] (hG : ∀ x : G, x + x = 0) (hG' : ∀ x : G', x + x = 0)
    (hcard : Fintype.card G = Fintype.card G') : Nonempty (G ≃+ G') := by
  let _ : Module (ZMod 2) G := AddCommGroup.zmodModule (n := 2) (fun x => by rw [two_nsmul]; exact hG x)
  let _ : Module (ZMod 2) G' := AddCommGroup.zmodModule (n := 2) (fun x => by rw [two_nsmul]; exact hG' x)
  have h1 := Module.card_eq_pow_finrank (K := ZMod 2) (V := G)
  have h2 := Module.card_eq_pow_finrank (K := ZMod 2) (V := G')
  rw [ZMod.card] at h1 h2
  have : Module.finrank (ZMod 2) G = Module.finrank (ZMod 2) G' :=
    Nat.pow_right_injective (le_refl 2) (by simp only; rw [← h1, ← h2, hcard])
  exact ⟨(LinearEquiv.ofFinrankEq G G' this).toAddEquiv⟩


/-! ### A concrete model of `𝔽₅₁₂ = 𝔽₂[X]/(X⁹+X⁴+1)`

An element `∑ cᵢ Xⁱ` (`i < 9`) is encoded by the natural number `∑ cᵢ 2ⁱ < 512`.
Addition of polynomials is bitwise exclusive or. -/

/-- The additive group of `𝔽₅₁₂`, encoded as `Fin 512` with bitwise xor. -/
def E : Type := Fin 512

instance : DecidableEq E := inferInstanceAs (DecidableEq (Fin 512))
instance : Fintype E := inferInstanceAs (Fintype (Fin 512))

/-- The underlying natural number of an element of `E`. -/
def E.val (x : E) : ℕ := Fin.val (n := 512) x

theorem E.val_lt (x : E) : x.val < 2 ^ 9 := Fin.isLt (n := 512) x

/-- Constructor. -/
def E.mk (n : ℕ) (h : n < 2 ^ 9) : E := (⟨n, h⟩ : Fin 512)

@[simp] theorem E.val_mk (n : ℕ) (h : n < 2 ^ 9) : (E.mk n h).val = n := rfl

theorem E.ext {x y : E} (h : x.val = y.val) : x = y := Fin.ext (n := 512) h

instance : Zero E := ⟨E.mk 0 (by norm_num)⟩
instance : Add E := ⟨fun x y => E.mk (x.val ^^^ y.val) (Nat.xor_lt_two_pow x.val_lt y.val_lt)⟩
instance : Neg E := ⟨id⟩

@[simp] theorem E.val_zero : (0 : E).val = 0 := rfl
@[simp] theorem E.val_add (x y : E) : (x + y).val = x.val ^^^ y.val := rfl
@[simp] theorem E.neg_eq (x : E) : -x = x := rfl

instance : AddCommGroup E where
  add_assoc a b c := E.ext (by simp [Nat.xor_assoc])
  zero_add a := E.ext (by simp)
  add_zero a := E.ext (by simp)
  add_comm a b := E.ext (by simp [Nat.xor_comm])
  neg_add_cancel a := E.ext (by simp)
  nsmul := nsmulRec
  zsmul := zsmulRec

theorem E.add_self (x : E) : x + x = 0 := E.ext (by simp)

theorem E.card : Fintype.card E = 2 ^ 9 := Fintype.card_fin 512

/-- Multiplication by the class `α` of `X` in `𝔽₂[X]/(X⁹+X⁴+1)`: shift, and if the
coefficient of `X⁸` was `1`, replace `X⁹` by `X⁴ + 1` (the number `17`). -/
def mulN (n : ℕ) : ℕ := ((n <<< 1) &&& 511) ^^^ (if n.testBit 8 then 17 else 0)

theorem mulN_lt (n : ℕ) : mulN n < 2 ^ 9 := by
  unfold mulN
  apply Nat.xor_lt_two_pow
  · exact lt_of_le_of_lt Nat.and_le_right (by norm_num)
  · split <;> norm_num

theorem mulN_xor (a b : ℕ) : mulN (a ^^^ b) = mulN a ^^^ mulN b := by
  apply Nat.eq_of_testBit_eq
  intro i
  unfold mulN
  have key : ∀ p q : Bool, (if (p ^^ q) = true then 17 else 0) =
      (if p = true then 17 else 0) ^^^ (if q = true then 17 else 0) := by
    intro p q; cases p <;> cases q <;> rfl
  rw [Nat.testBit_xor a b 8, key]
  simp only [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftLeft]
  generalize a.testBit (i - 1) = x
  generalize b.testBit (i - 1) = y
  generalize decide (1 ≤ i) = z
  generalize Nat.testBit 511 i = w
  generalize (if a.testBit 8 = true then 17 else 0).testBit i = u
  generalize (if b.testBit 8 = true then 17 else 0).testBit i = v
  cases x <;> cases y <;> cases z <;> cases w <;> cases u <;> cases v <;> rfl

/-- Multiplication by `α` on `E`, as an additive endomorphism. -/
def mulA : E →+ E where
  toFun x := E.mk (mulN x.val) (mulN_lt _)
  map_zero' := E.ext rfl
  map_add' x y := E.ext (by simp [mulN_xor])

@[simp] theorem mulA_val (x : E) : (mulA x).val = mulN x.val := rfl


/-- The element `1 = X⁰`. -/
def one : E := E.mk 1 (by norm_num)

/-- `pw n = αⁿ`. -/
def pw (n : ℕ) : E := (⇑mulA)^[n] one

theorem pw_val (n : ℕ) : (pw n).val = mulN^[n] 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pw, Function.iterate_succ_apply', ← pw, mulA_val, ih, Function.iterate_succ_apply']

/-- Checker for the orbit of `α`: `orbitGo k x` says that `x, mulN x, …` avoid `1` for
`k` steps and then reach `1`. -/
def orbitGo : ℕ → ℕ → Bool
  | 0, x => x == 1
  | k + 1, x => (x != 1) && orbitGo k (mulN x)

theorem orbitGo_spec (k x : ℕ) (h : orbitGo k x = true) :
    (∀ j < k, mulN^[j] x ≠ 1) ∧ mulN^[k] x = 1 := by
  induction k generalizing x with
  | zero => simpa [orbitGo] using h
  | succ k ih =>
    simp only [orbitGo, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    obtain ⟨h1, h2⟩ := ih _ h.2
    refine ⟨fun j hj => ?_, by rw [Function.iterate_succ_apply]; exact h2⟩
    rcases j with _ | j
    · exact h.1
    · rw [Function.iterate_succ_apply]; exact h1 j (by omega)

theorem orbitGo_check : orbitGo 510 (mulN 1) = true := by decide +kernel

theorem pw_511 : pw 511 = pw 0 := by
  apply E.ext
  rw [pw_val, pw_val, Function.iterate_succ_apply]
  exact (orbitGo_spec _ _ orbitGo_check).2

theorem pw_ne_pw_zero {e : ℕ} (h0 : 0 < e) (h1 : e < 511) : pw e ≠ pw 0 := by
  intro h
  have := congrArg E.val h
  rw [pw_val, pw_val] at this
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  rw [Function.iterate_succ_apply] at this
  exact (orbitGo_spec _ _ orbitGo_check).1 e' (by omega) this

theorem pw_add (m n : ℕ) : pw (m + n) = (⇑mulA)^[n] (pw m) := by
  rw [pw, pw, add_comm, Function.iterate_add_apply]

theorem pw_add_511 (n : ℕ) : pw (n + 511) = pw n := by
  rw [add_comm, pw_add, pw_511, pw, pw, ← Function.iterate_add_apply, add_zero]

theorem pw_mod (n : ℕ) : pw (n % 511) = pw n := by
  conv_rhs => rw [← Nat.mod_add_div n 511]
  generalize n / 511 = q
  induction q with
  | zero => rfl
  | succ q ih => rw [Nat.mul_succ, ← add_assoc, pw_add_511, ih]

theorem pw_inj {i j : ℕ} (hi : i < 511) (hj : j < 511) (h : pw i = pw j) : i = j := by
  wlog hij : i < j generalizing i j
  · rcases Nat.lt_or_ge j i with h' | h'
    · exact (this hj hi h.symm h').symm
    · omega
  exfalso
  have h2 : pw (i + (511 - j)) = pw (j + (511 - j)) := by rw [pw_add, pw_add, h]
  rw [show j + (511 - j) = 511 by omega, pw_511] at h2
  exact pw_ne_pw_zero (by omega) (by omega) h2

theorem mulA_eq_zero {x : E} (h : mulA x = 0) : x = 0 := by
  -- `mulA` is injective on values below `512`: decide on 512 values
  have key : ∀ y : Fin 512, mulN y.val = 0 → y.val = 0 := by decide +kernel
  exact E.ext (key x (congrArg E.val h))

theorem pw_ne_zero (n : ℕ) : pw n ≠ 0 := by
  intro h
  have h2 : pw (n % 511 + (511 - n % 511)) = 0 := by
    rw [pw_add, pw_mod, h]; exact iterate_map_zero mulA _
  rw [show n % 511 + (511 - n % 511) = 511 by have := Nat.mod_lt n (by norm_num : 511 > 0); omega,
    pw_511] at h2
  exact absurd (congrArg E.val h2) (by decide)

/-- `pwZ e = αᵉ` for an exponent `e ∈ ℤ/511`. -/
def pwZ (e : ZMod 511) : E := pw e.val

theorem pwZ_injective : Function.Injective pwZ := fun a b h =>
  ZMod.val_injective _ (pw_inj (ZMod.val_lt a) (ZMod.val_lt b) h)

theorem pwZ_ne_zero (e : ZMod 511) : pwZ e ≠ 0 := pw_ne_zero _

theorem pwZ_add (u t : ZMod 511) : pwZ (u + t) = (⇑mulA)^[t.val] (pwZ u) := by
  rw [pwZ, ZMod.val_add, pw_mod, pw_add, pwZ]

theorem pwZ_add_one (u : ZMod 511) : pwZ (u + 1) = mulA (pwZ u) := by
  rw [pwZ_add, show (1 : ZMod 511).val = 1 from rfl]; rfl

theorem pwZ_surj (x : E) (hx : x ≠ 0) : ∃ e, pwZ e = x := by
  have hsub : Finset.univ.image pwZ ⊆ Finset.univ.erase (0 : E) := by
    intro y hy
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 hy
    exact Finset.mem_erase.2 ⟨pwZ_ne_zero e, Finset.mem_univ _⟩
  have hcard : (Finset.univ.erase (0 : E)).card ≤ (Finset.univ.image pwZ).card := by
    rw [Finset.card_image_of_injective _ pwZ_injective, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Finset.card_univ, E.card, ZMod.card]
    norm_num
  have := Finset.eq_of_subset_of_card_le hsub hcard
  have hx' : x ∈ Finset.univ.image pwZ := by rw [this]; exact Finset.mem_erase.2 ⟨hx, Finset.mem_univ _⟩
  obtain ⟨e, -, he⟩ := Finset.mem_image.1 hx'
  exact ⟨e, he⟩


/-! ### The base blocks, as sets of exponents in `ℤ/511` -/

/-- The base block `A` of `PROOF.md`. -/
def A : Fin 7 → ZMod 511 := ![0, 8, 439, 187, 462, 230, 60]
/-- The base block `B` of `PROOF.md`. -/
def B : Fin 7 → ZMod 511 := ![0, 76, 97, 265, 318, 500, 423]
/-- The subgroup `H` of order `7` of `ℤ/511`. -/
def H : Fin 7 → ZMod 511 := ![0, 73, 146, 219, 292, 365, 438]

/-- The thirteen block shapes: `2ʲA` (`j < 9`), `2ʲB` (`j < 3`) and `H`. -/
def blk (i : Fin 13) (a : Fin 7) : ZMod 511 :=
  if i.val < 9 then 2 ^ i.val * A a else if i.val < 12 then 2 ^ (i.val - 9) * B a else H a

/-- Reduction `ℤ/511 → ℤ/73`; its kernel is `H`. -/
def phi : ZMod 511 →+* ZMod 73 := ZMod.castHom (by norm_num) (ZMod 73)

/-- Membership in the subgroup `H = 73ℤ/511ℤ`. -/
def inH (d : ZMod 511) : Prop := phi d = 0

instance : DecidablePred inH := fun d => inferInstanceAs (Decidable (phi d = 0))

theorem inH_sub {a b : ZMod 511} (ha : inH a) (hb : inH b) : inH (a - b) := by
  unfold inH at *; rw [map_sub, ha, hb, sub_zero]

theorem blk_injective : ∀ i : Fin 13, ∀ a b : Fin 7, blk i a = blk i b → a = b := by
  decide +kernel

theorem blk_diff_not_inH :
    ∀ i : Fin 13, i.val < 12 → ∀ a b : Fin 7, a ≠ b → ¬ inH (blk i b - blk i a) := by
  decide +kernel

/-- Witness table: entry `d` is a block shape and ordered pair realizing the difference `d`
(entries for `d ∈ H` are unused). Generated from the base blocks; checked below by `decide`. -/
def witL : List (ℕ × ℕ × ℕ) :=
  [(12, 0, 0), (6, 0, 1), (7, 0, 1), (2, 3, 6), (8, 0, 1), (5, 2, 1), (3, 3, 6), (1, 2, 3), (0, 0,
  1), (6, 2, 0), (6, 2, 1), (9, 5, 0), (4, 3, 6), (7, 1, 6), (2, 2, 3), (7, 0, 6), (1, 0, 1), (2,
  2, 6), (7, 2, 0), (10, 0, 3), (7, 2, 1), (9, 1, 2), (10, 5, 0), (0, 2, 4), (5, 3, 6), (4, 5, 1),
  (8, 1, 6), (10, 4, 1), (3, 2, 3), (6, 5, 4), (8, 0, 6), (3, 6, 0), (2, 0, 1), (7, 2, 6), (3, 2,
  6), (5, 4, 0), (8, 2, 0), (3, 3, 0), (11, 0, 3), (1, 3, 4), (8, 2, 1), (10, 5, 3), (10, 1, 2),
  (0, 3, 5), (11, 5, 0), (5, 5, 2), (1, 2, 4), (1, 4, 5), (6, 3, 6), (0, 4, 0), (5, 5, 1), (1, 5,
  0), (0, 1, 6), (9, 3, 4), (11, 4, 1), (3, 1, 4), (4, 2, 3), (0, 4, 1), (7, 5, 4), (7, 4, 3), (0,
  0, 6), (6, 4, 2), (4, 6, 0), (7, 3, 2), (3, 0, 1), (3, 2, 0), (8, 2, 6), (1, 5, 1), (4, 2, 6),
  (10, 4, 2), (6, 4, 0), (6, 4, 1), (0, 2, 0), (12, 0, 0), (4, 3, 0), (2, 6, 4), (9, 0, 1), (9, 6,
  5), (2, 3, 4), (11, 2, 5), (0, 2, 1), (7, 3, 0), (11, 5, 3), (7, 3, 1), (11, 1, 2), (8, 6, 5),
  (1, 3, 5), (9, 5, 1), (9, 6, 0), (5, 6, 4), (6, 5, 2), (11, 6, 4), (2, 2, 4), (1, 2, 5), (2, 4,
  5), (3, 6, 1), (7, 3, 6), (9, 0, 2), (1, 4, 0), (6, 5, 0), (6, 5, 1), (3, 3, 1), (2, 5, 0), (4,
  0, 5), (1, 1, 6), (9, 4, 6), (10, 3, 4), (5, 1, 3), (9, 5, 2), (0, 4, 6), (4, 1, 4), (8, 1, 5),
  (5, 2, 3), (5, 3, 4), (1, 4, 1), (8, 0, 5), (8, 5, 4), (7, 5, 3), (8, 4, 3), (3, 0, 4), (1, 0,
  6), (11, 3, 6), (7, 4, 2), (11, 2, 0), (5, 6, 0), (10, 0, 4), (8, 3, 2), (0, 6, 3), (4, 0, 1),
  (3, 2, 1), (4, 2, 0), (5, 1, 6), (0, 2, 6), (10, 3, 1), (2, 5, 1), (4, 5, 4), (5, 2, 6), (1, 3,
  0), (11, 4, 2), (3, 5, 2), (7, 4, 0), (10, 2, 6), (7, 4, 1), (4, 4, 2), (1, 2, 0), (11, 6, 1),
  (12, 0, 0), (10, 5, 4), (5, 3, 0), (6, 6, 5), (3, 6, 4), (8, 2, 5), (10, 0, 1), (1, 3, 1), (10,
  6, 5), (7, 4, 6), (3, 3, 4), (5, 5, 3), (9, 3, 6), (11, 0, 6), (1, 2, 1), (11, 2, 3), (8, 3, 0),
  (11, 1, 5), (9, 6, 1), (4, 6, 5), (8, 3, 1), (3, 5, 3), (9, 2, 3), (2, 6, 5), (0, 6, 5), (1, 5,
  6), (2, 3, 5), (3, 5, 6), (10, 5, 1), (10, 3, 2), (10, 6, 0), (4, 3, 5), (6, 6, 4), (0, 1, 3),
  (7, 5, 2), (5, 5, 6), (9, 4, 5), (10, 1, 6), (3, 2, 4), (9, 6, 2), (2, 2, 5), (0, 0, 3), (3, 4,
  5), (9, 1, 3), (4, 6, 1), (2, 1, 2), (8, 3, 6), (9, 4, 0), (10, 0, 2), (10, 6, 3), (2, 4, 0),
  (6, 3, 5), (7, 5, 0), (4, 4, 3), (7, 5, 1), (8, 6, 4), (4, 3, 1), (11, 5, 6), (3, 5, 0), (2, 1,
  3), (5, 0, 5), (11, 1, 0), (2, 1, 6), (0, 5, 2), (10, 4, 6), (4, 4, 6), (11, 3, 4), (7, 5, 6),
  (6, 1, 3), (6, 0, 3), (10, 5, 2), (11, 4, 5), (1, 4, 6), (12, 0, 0), (5, 1, 4), (9, 2, 4), (0,
  1, 5), (2, 0, 2), (6, 2, 3), (5, 2, 4), (6, 3, 4), (8, 1, 4), (2, 4, 1), (11, 6, 2), (0, 0, 5),
  (8, 0, 4), (0, 5, 4), (4, 2, 5), (8, 5, 3), (9, 3, 5), (0, 4, 3), (2, 0, 3), (4, 0, 4), (6, 6,
  2), (2, 0, 6), (5, 4, 5), (9, 1, 4), (3, 1, 5), (8, 4, 2), (11, 1, 3), (9, 3, 0), (1, 6, 2), (6,
  6, 0), (6, 6, 1), (11, 0, 4), (5, 0, 2), (0, 3, 2), (4, 1, 2), (1, 6, 3), (5, 1, 0), (5, 0, 1),
  (1, 3, 6), (4, 2, 1), (0, 2, 3), (5, 2, 0), (11, 4, 0), (6, 1, 6), (6, 0, 6), (1, 2, 6), (9, 0,
  3), (11, 3, 1), (8, 2, 4), (3, 5, 1), (9, 4, 1), (5, 5, 4), (2, 6, 0), (6, 2, 6), (4, 4, 0), (2,
  3, 0), (0, 3, 4), (9, 5, 3), (8, 3, 5), (4, 5, 2), (0, 4, 5), (8, 4, 0), (0, 5, 0), (11, 2, 6),
  (2, 1, 4), (8, 4, 1), (6, 4, 3), (5, 4, 2), (6, 3, 2), (2, 2, 0), (0, 5, 1), (9, 4, 2), (5, 4,
  1), (12, 0, 0), (1, 6, 4), (11, 5, 4), (10, 2, 5), (6, 3, 0), (6, 3, 1), (7, 6, 5), (11, 4, 3),
  (4, 6, 4), (10, 6, 4), (0, 2, 5), (2, 6, 1), (11, 0, 1), (5, 5, 0), (2, 3, 1), (3, 0, 5), (11,
  6, 5), (4, 1, 3), (8, 4, 6), (7, 1, 5), (4, 3, 4), (7, 0, 5), (6, 5, 3), (2, 0, 4), (10, 3, 6),
  (10, 2, 0), (9, 0, 4), (8, 6, 3), (2, 2, 1), (4, 1, 6), (9, 3, 1), (3, 5, 4), (0, 3, 0), (2, 5,
  2), (9, 2, 6), (3, 4, 2), (10, 6, 1), (9, 5, 4), (5, 6, 5), (7, 2, 5), (0, 3, 1), (6, 4, 6), (4,
  5, 3), (10, 0, 6), (10, 2, 3), (10, 1, 5), (3, 6, 5), (2, 5, 3), (1, 6, 5), (0, 5, 6), (2, 5,
  6), (9, 3, 2), (3, 3, 5), (8, 1, 3), (4, 5, 6), (9, 1, 6), (11, 5, 1), (8, 0, 3), (11, 3, 2),
  (1, 1, 2), (11, 6, 0), (9, 6, 3), (5, 3, 5), (3, 4, 3), (7, 6, 4), (10, 5, 6), (1, 1, 3), (10,
  1, 0), (8, 5, 2), (3, 4, 6), (6, 5, 6), (5, 0, 3), (10, 4, 5), (12, 0, 0), (11, 1, 6), (1, 0,
  2), (4, 2, 4), (7, 1, 4), (10, 6, 2), (7, 0, 4), (3, 2, 5), (11, 2, 4), (1, 0, 3), (5, 6, 2),
  (4, 4, 5), (2, 1, 5), (10, 1, 3), (0, 6, 2), (5, 6, 1), (4, 0, 2), (3, 1, 2), (4, 1, 0), (0, 3,
  6), (8, 2, 3), (10, 4, 0), (5, 0, 6), (11, 0, 2), (7, 2, 4), (11, 6, 3), (1, 6, 0), (3, 4, 0),
  (8, 3, 4), (7, 3, 5), (8, 4, 5), (8, 5, 0), (1, 1, 4), (5, 4, 3), (5, 3, 2), (8, 5, 1), (4, 4,
  1), (0, 6, 4), (9, 2, 5), (5, 3, 1), (10, 4, 3), (9, 6, 4), (1, 6, 1), (4, 5, 0), (2, 0, 5), (3,
  1, 3), (6, 1, 5), (6, 0, 5), (1, 0, 4), (9, 2, 0), (7, 6, 3), (3, 1, 6), (2, 5, 4), (1, 5, 2),
  (2, 4, 2), (11, 4, 6), (6, 2, 5), (5, 4, 6), (9, 0, 6), (9, 1, 5), (1, 5, 3), (8, 5, 6), (11, 2,
  1), (7, 1, 3), (11, 3, 5), (7, 0, 3), (0, 1, 2), (11, 5, 2), (2, 4, 3), (9, 5, 6), (9, 1, 0),
  (2, 4, 6), (4, 0, 3), (12, 0, 0), (0, 0, 2), (6, 1, 4), (6, 0, 4), (10, 2, 4), (4, 6, 2), (1, 1,
  5), (8, 6, 2), (3, 0, 2), (3, 1, 0), (7, 2, 3), (4, 0, 6), (6, 2, 4), (0, 6, 0), (7, 3, 4), (7,
  4, 5), (0, 1, 4), (4, 3, 2), (3, 4, 1), (11, 1, 4), (9, 4, 3), (0, 6, 1), (1, 0, 5), (5, 1, 5),
  (0, 0, 4), (6, 6, 3), (1, 5, 4), (1, 4, 2), (5, 2, 5), (11, 0, 5), (0, 5, 3), (10, 2, 1), (10,
  3, 5), (8, 1, 2), (1, 4, 3), (11, 3, 0), (3, 0, 3), (8, 0, 2), (5, 0, 4), (3, 6, 2), (7, 6, 2),
  (2, 1, 0), (3, 0, 6), (8, 6, 0), (6, 4, 5), (3, 3, 2), (10, 1, 4), (8, 6, 1), (4, 1, 5), (5, 6,
  3), (0, 4, 2), (10, 0, 5), (9, 2, 1), (7, 1, 2), (10, 3, 0), (7, 0, 2), (2, 6, 2), (1, 1, 0),
  (7, 6, 0), (2, 3, 2), (7, 6, 1), (4, 6, 3), (9, 0, 5), (6, 1, 2), (6, 0, 2), (0, 1, 0), (1, 3,
  2), (3, 6, 3), (5, 1, 2), (8, 1, 0), (2, 6, 3), (7, 1, 0), (6, 1, 0)]

/-- The witness for the difference `d`. -/
def wit (d : ZMod 511) : Fin 13 × Fin 7 × Fin 7 :=
  let t := witL.getD d.val (12, 0, 0)
  (Fin.ofNat 13 t.1, Fin.ofNat 7 t.2.1, Fin.ofNat 7 t.2.2)

theorem wit_spec : ∀ d : ZMod 511, ¬ inH d →
    (wit d).1.val < 12 ∧ (wit d).2.1 ≠ (wit d).2.2 ∧
      blk (wit d).1 (wit d).2.2 - blk (wit d).1 (wit d).2.1 = d := by
  decide +kernel

theorem blk_diff_surj : ∀ d : ZMod 511, ¬ inH d →
    ∃ i : Fin 13, i.val < 12 ∧ ∃ a b : Fin 7, a ≠ b ∧ blk i b - blk i a = d := fun d hd =>
  let h := wit_spec d hd
  ⟨(wit d).1, h.1, (wit d).2.1, (wit d).2.2, h.2.1, h.2.2⟩

theorem blk12_inH : ∀ a : Fin 7, inH (blk 12 a) := by decide +kernel

theorem blk12_surj : ∀ d : ZMod 511, inH d → ∃ a : Fin 7, blk 12 a = d := by decide +kernel

theorem blk12_zero : blk 12 0 = 0 := by decide +kernel

/-- The differences of the twelve base blocks are pairwise distinct (a counting consequence
of `blk_diff_surj`: `504` ordered pairs cover the `504` residues outside `H`). -/
theorem blk_diff_injective {i i' : Fin 13} (hi : i.val < 12) (hi' : i'.val < 12) {a b a' b' : Fin 7}
    (hab : a ≠ b) (hab' : a' ≠ b') (h : blk i b - blk i a = blk i' b' - blk i' a') :
    i = i' ∧ a = a' ∧ b = b' := by
  let S := {p : Fin 13 × Fin 7 × Fin 7 // p.1.val < 12 ∧ p.2.1 ≠ p.2.2}
  let T := {d : ZMod 511 // ¬ inH d}
  let f : S → T := fun p => ⟨blk p.1.1 p.1.2.2 - blk p.1.1 p.1.2.1,
    blk_diff_not_inH _ p.2.1 _ _ p.2.2⟩
  have hsurj : Function.Surjective f := by
    rintro ⟨d, hd⟩
    obtain ⟨i, hi, a, b, hab, h⟩ := blk_diff_surj d hd
    exact ⟨⟨(i, a, b), hi, hab⟩, Subtype.ext h⟩
  have hS : Fintype.card S = 504 := by
    rw [Fintype.card_subtype]; decide +kernel
  have hT : Fintype.card T = 504 := by
    rw [Fintype.card_subtype]; decide +kernel
  have hinj := ((Fintype.bijective_iff_surjective_and_card f).2 ⟨hsurj, by rw [hS, hT]⟩).1
  have := @hinj ⟨(i, a, b), hi, hab⟩ ⟨(i', a', b'), hi', hab'⟩ (Subtype.ext h)
  have h2 := congrArg Subtype.val this
  simp only [Prod.mk.injEq] at h2
  exact h2

/-! ### The exponent design on `ℤ/511` -/

/-- The block `blk i + t`. -/
def expBlock (i : Fin 13) (t : ZMod 511) : Finset (ZMod 511) :=
  Finset.univ.image (fun a => blk i a + t)

theorem mem_expBlock {i : Fin 13} {t z : ZMod 511} : z ∈ expBlock i t ↔ ∃ a, blk i a + t = z := by
  simp [expBlock]

theorem expBlock12_eq {t t' : ZMod 511} (h : inH (t - t')) : expBlock 12 t ⊆ expBlock 12 t' := by
  intro z hz
  obtain ⟨c, rfl⟩ := mem_expBlock.1 hz
  have : inH (blk 12 c + t - t') := by
    have := inH_sub (blk12_inH c) (inH_sub (blk12_inH 0) h)
    rw [blk12_zero] at this
    convert this using 1; ring
  obtain ⟨c', hc'⟩ := blk12_surj _ this
  exact mem_expBlock.2 ⟨c', by rw [hc']; ring⟩

theorem exp_exists (x y : ZMod 511) :
    ∃ i t, x ∈ expBlock i t ∧ y ∈ expBlock i t := by
  by_cases hd : inH (y - x)
  · obtain ⟨b, hb⟩ := blk12_surj _ hd
    exact ⟨12, x, mem_expBlock.2 ⟨0, by rw [blk12_zero, zero_add]⟩,
      mem_expBlock.2 ⟨b, by rw [hb]; ring⟩⟩
  · obtain ⟨i, -, a, b, -, h⟩ := blk_diff_surj _ hd
    refine ⟨i, x - blk i a, mem_expBlock.2 ⟨a, by ring⟩, mem_expBlock.2 ⟨b, ?_⟩⟩
    linear_combination h

theorem exp_unique (x y : ZMod 511) (hxy : x ≠ y) {i i' : Fin 13} {t t' : ZMod 511}
    (hx : x ∈ expBlock i t) (hy : y ∈ expBlock i t)
    (hx' : x ∈ expBlock i' t') (hy' : y ∈ expBlock i' t') : expBlock i t = expBlock i' t' := by
  obtain ⟨a, rfl⟩ := mem_expBlock.1 hx
  obtain ⟨b, rfl⟩ := mem_expBlock.1 hy
  obtain ⟨a', ha'⟩ := mem_expBlock.1 hx'
  obtain ⟨b', hb'⟩ := mem_expBlock.1 hy'
  have hab : a ≠ b := by rintro rfl; exact hxy rfl
  have hab' : a' ≠ b' := by rintro rfl; exact hxy (ha'.symm.trans hb')
  have hdiff : blk i b - blk i a = blk i' b' - blk i' a' := by
    linear_combination ha' - hb'
  have h12 : ∀ j : Fin 13, ¬ j.val < 12 → j = 12 := fun j hj => Fin.ext (by omega)
  by_cases hi : i.val < 12 <;> by_cases hi' : i'.val < 12
  · obtain ⟨rfl, rfl, rfl⟩ := blk_diff_injective hi hi' hab hab' hdiff
    have : t = t' := by linear_combination -ha'
    rw [this]
  · obtain rfl := h12 i' hi'
    exact absurd (hdiff ▸ inH_sub (blk12_inH b') (blk12_inH a')) (blk_diff_not_inH i hi a b hab)
  · obtain rfl := h12 i hi
    exact absurd (hdiff.symm ▸ inH_sub (blk12_inH b) (blk12_inH a))
      (blk_diff_not_inH i' hi' a' b' hab')
  · obtain rfl := h12 i hi
    obtain rfl := h12 i' hi'
    have h1 : t - t' = blk 12 a' - blk 12 a := by linear_combination -ha'
    have h2 : t' - t = blk 12 a - blk 12 a' := by linear_combination ha'
    exact Finset.Subset.antisymm (expBlock12_eq (h1 ▸ inH_sub (blk12_inH _) (blk12_inH _)))
      (expBlock12_eq (h2 ▸ inH_sub (blk12_inH _) (blk12_inH _)))


/-! ### The design on the nonzero elements of `E` -/

/-- The block `{α^(e+t) : e ∈ blk i}`. -/
def blockE (i : Fin 13) (t : ZMod 511) : Finset E := (expBlock i t).image pwZ

/-- The `6205` blocks: translates of the twelve base blocks and the cosets of `H`
(as exponents of `α`). -/
def blocksE : Finset (Finset E) :=
  Finset.univ.image (fun p : Fin 13 × ZMod 511 => blockE p.1 p.2)

theorem mem_blocksE {C : Finset E} : C ∈ blocksE ↔ ∃ i t, blockE i t = C := by
  simp [blocksE]

/-- The thirteen base blocks sum to zero in `𝔽₅₁₂` (direct computation). -/
theorem base_sum : ∀ i : Fin 13, ∑ a : Fin 7, pwZ (blk i a) = 0 := by decide +kernel

theorem iterate_sum (n : ℕ) {ι : Type*} (s : Finset ι) (f : ι → E) :
    (⇑mulA)^[n] (∑ i ∈ s, f i) = ∑ i ∈ s, (⇑mulA)^[n] (f i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    simp only [Function.iterate_succ_apply']

theorem blockE_eq (i : Fin 13) (t : ZMod 511) :
    blockE i t = Finset.univ.image (fun a => pwZ (blk i a + t)) := by
  rw [blockE, expBlock, Finset.image_image]; rfl

theorem blockFun_injective (i : Fin 13) (t : ZMod 511) :
    Function.Injective (fun a => pwZ (blk i a + t)) := fun a b h =>
  blk_injective i a b (add_right_cancel (pwZ_injective h))

theorem sum_blockE (i : Fin 13) (t : ZMod 511) : ∑ x ∈ blockE i t, x = 0 := by
  rw [blockE_eq, Finset.sum_image (fun a _ b _ h => blockFun_injective i t h)]
  simp_rw [pwZ_add]
  rw [← iterate_sum, base_sum, iterate_map_zero]

theorem card_blockE (i : Fin 13) (t : ZMod 511) : (blockE i t).card = 7 := by
  rw [blockE_eq, Finset.card_image_of_injective _ (blockFun_injective i t), Finset.card_univ,
    Fintype.card_fin]

theorem blockE_subset (i : Fin 13) (t : ZMod 511) : blockE i t ⊆ Finset.univ.erase 0 := by
  intro x hx
  obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 hx
  exact Finset.mem_erase.2 ⟨pwZ_ne_zero e, Finset.mem_univ _⟩

theorem pwZ_mem_blockE {e : ZMod 511} {i : Fin 13} {t : ZMod 511} :
    pwZ e ∈ blockE i t ↔ e ∈ expBlock i t := by
  constructor
  · intro h
    obtain ⟨z, hz, hze⟩ := Finset.mem_image.1 h
    rwa [← pwZ_injective hze]
  · intro h; exact Finset.mem_image_of_mem _ h

theorem unique_blockE (x y : E) (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) :
    ∃! C, C ∈ blocksE ∧ x ∈ C ∧ y ∈ C := by
  obtain ⟨ex, rfl⟩ := pwZ_surj x hx
  obtain ⟨ey, rfl⟩ := pwZ_surj y hy
  have hne : ex ≠ ey := fun h => hxy (h ▸ rfl)
  obtain ⟨i, t, h1, h2⟩ := exp_exists ex ey
  refine ⟨blockE i t, ⟨mem_blocksE.2 ⟨i, t, rfl⟩, pwZ_mem_blockE.2 h1, pwZ_mem_blockE.2 h2⟩, ?_⟩
  rintro C ⟨hC, hxC, hyC⟩
  obtain ⟨i', t', rfl⟩ := mem_blocksE.1 hC
  rw [blockE, blockE, exp_unique ex ey hne (pwZ_mem_blockE.1 hxC) (pwZ_mem_blockE.1 hyC) h1 h2]

theorem mulA_injective : Function.Injective mulA := fun x y h => by
  have h0 : mulA (x + y) = 0 := by rw [map_add, h, E.add_self]
  have h1 := mulA_eq_zero h0
  calc x = x + (y + y) := by rw [E.add_self, add_zero]
    _ = (x + y) + y := by rw [add_assoc]
    _ = y := by rw [h1, zero_add]

/-- The Singer cycle `x ↦ α x` as an additive automorphism of `𝔽₅₁₂`. -/
noncomputable def sigmaE : E ≃+ E :=
  AddEquiv.ofBijective mulA ⟨mulA_injective, Finite.surjective_of_injective mulA_injective⟩

theorem coe_sigmaE : ⇑sigmaE = ⇑mulA := rfl

theorem image_blockE (i : Fin 13) (t : ZMod 511) :
    (blockE i t).image sigmaE = blockE i (t + 1) := by
  rw [blockE_eq, blockE_eq, Finset.image_image]
  congr 1
  funext a
  simp only [Function.comp, coe_sigmaE, ← pwZ_add_one, add_assoc]

theorem blocksE_invariant (C : Finset E) : C ∈ blocksE ↔ C.image sigmaE ∈ blocksE := by
  constructor
  · intro hC
    obtain ⟨i, t, rfl⟩ := mem_blocksE.1 hC
    exact mem_blocksE.2 ⟨i, t + 1, (image_blockE i t).symm⟩
  · intro hC
    obtain ⟨i, t, ht⟩ := mem_blocksE.1 hC
    have : C.image sigmaE = (blockE i (t - 1)).image sigmaE := by
      rw [← ht, image_blockE, sub_add_cancel]
    rw [Finset.image_injective sigmaE.injective this]
    exact mem_blocksE.2 ⟨i, t - 1, rfl⟩

theorem sigmaE_orbit (y : E) (hy : y ≠ 0) : ∃ n : ℕ, (⇑sigmaE)^[n] (pwZ 0) = y := by
  obtain ⟨e, rfl⟩ := pwZ_surj y hy
  exact ⟨e.val, by rw [coe_sigmaE, ← pwZ_add, zero_add]⟩

theorem sigmaE_fixed (x : E) : sigmaE x = x ↔ x = 0 := by
  constructor
  · intro h
    by_contra hx
    obtain ⟨e, rfl⟩ := pwZ_surj x hx
    rw [show sigmaE (pwZ e) = mulA (pwZ e) from rfl, ← pwZ_add_one] at h
    have := pwZ_injective h
    exact absurd (add_eq_left.1 this) (by decide)
  · rintro rfl; exact map_zero sigmaE

/-! ### Design predicates -/

/-- A cyclic `G`-additive `(|G| - 1, k, 1)`-design whose points are the nonzero elements of the
abelian group `G`: every block is a `k`-subset of `G ∖ {0}` summing to `0`, any two distinct
points lie in exactly one block, and some automorphism of `G` permutes the blocks and is a single
cycle on the points (its support is exactly `G ∖ {0}`). -/
structure IsCyclicAdditiveSteinerDesign (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (k : ℕ) (blocks : Finset (Finset G)) : Prop where
  subset_points : ∀ C ∈ blocks, C ⊆ Finset.univ.erase 0
  card_block : ∀ C ∈ blocks, C.card = k
  unique_block : ∀ x y : G, x ≠ 0 → y ≠ 0 → x ≠ y → ∃! C, C ∈ blocks ∧ x ∈ C ∧ y ∈ C
  zero_sum : ∀ C ∈ blocks, ∑ x ∈ C, x = 0
  cyclic : ∃ σ : G ≃+ G, Equiv.Perm.IsCycle σ.toEquiv ∧
    Equiv.Perm.support σ.toEquiv = Finset.univ.erase 0 ∧
    ∀ C : Finset G, C ∈ blocks ↔ C.image σ ∈ blocks

/-- Auxiliary form of the same notion, with cyclicity expressed by iterates (easy to transport). -/
structure PreDesign (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (k : ℕ) (blocks : Finset (Finset G)) : Prop where
  subset_points : ∀ C ∈ blocks, C ⊆ Finset.univ.erase 0
  card_block : ∀ C ∈ blocks, C.card = k
  unique_block : ∀ x y : G, x ≠ 0 → y ≠ 0 → x ≠ y → ∃! C, C ∈ blocks ∧ x ∈ C ∧ y ∈ C
  zero_sum : ∀ C ∈ blocks, ∑ x ∈ C, x = 0
  cyclic : ∃ σ : G ≃+ G, (∃ x₀, x₀ ≠ 0 ∧ ∀ y, y ≠ 0 → ∃ n : ℕ, (⇑σ)^[n] x₀ = y) ∧
    (∀ x, σ x = x ↔ x = 0) ∧ ∀ C : Finset G, C ∈ blocks ↔ C.image σ ∈ blocks

theorem PreDesign.toDesign {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {k : ℕ}
    {blocks : Finset (Finset G)} (h : PreDesign G k blocks) :
    IsCyclicAdditiveSteinerDesign G k blocks := by
  obtain ⟨h1, h2, h3, h4, σ, ⟨x₀, hx₀, horb⟩, hfix, hinv⟩ := h
  refine ⟨h1, h2, h3, h4, σ, ?_, ?_, hinv⟩
  · refine ⟨x₀, fun h => hx₀ ((hfix x₀).1 h), fun y hy => ?_⟩
    have hy0 : y ≠ 0 := fun h0 => hy (by rw [h0]; exact map_zero σ)
    obtain ⟨n, hn⟩ := horb y hy0
    refine ⟨n, ?_⟩
    rw [zpow_natCast, Equiv.Perm.coe_pow]
    exact hn
  · ext x
    rw [Equiv.Perm.mem_support, Finset.mem_erase]
    simp only [AddEquiv.toEquiv_eq_coe, AddEquiv.coe_toEquiv, ne_eq, Finset.mem_univ, and_true]
    exact not_congr (hfix x)

theorem PreDesign.map {G G' : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [AddCommGroup G'] [Fintype G'] [DecidableEq G'] {k : ℕ}
    {blocks : Finset (Finset G)} (h : PreDesign G k blocks) (φ : G ≃+ G') :
    PreDesign G' k (blocks.image (Finset.image φ)) := by
  obtain ⟨h1, h2, h3, h4, σ, ⟨x₀, hx₀, horb⟩, hfix, hinv⟩ := h
  have himg : ∀ C : Finset G, ∀ x : G, φ x ∈ C.image φ ↔ x ∈ C := fun C x =>
    ⟨fun h => by obtain ⟨y, hy, hxy⟩ := Finset.mem_image.1 h; rwa [← φ.injective hxy],
      Finset.mem_image_of_mem _⟩
  have hid1 : (⇑φ.symm ∘ ⇑φ) = id := funext φ.symm_apply_apply
  have hid2 : (⇑φ ∘ ⇑φ.symm) = id := funext φ.apply_symm_apply
  have hpre : ∀ (C' : Finset G'), C' ∈ blocks.image (Finset.image φ) ↔
      C'.image φ.symm ∈ blocks := by
    intro C'
    constructor
    · intro hC
      obtain ⟨C, hC0, rfl⟩ := Finset.mem_image.1 hC
      rwa [Finset.image_image, hid1, Finset.image_id]
    · intro hC
      exact Finset.mem_image.2 ⟨_, hC, by rw [Finset.image_image, hid2, Finset.image_id]⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro C' hC x hx
    obtain ⟨C, hC0, rfl⟩ := Finset.mem_image.1 hC
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    have := Finset.mem_erase.1 (h1 C hC0 hy)
    exact Finset.mem_erase.2 ⟨fun h0 => this.1 (φ.injective (h0.trans (map_zero φ).symm)),
      Finset.mem_univ _⟩
  · intro C' hC
    obtain ⟨C, hC0, rfl⟩ := Finset.mem_image.1 hC
    rw [Finset.card_image_of_injective _ φ.injective, h2 C hC0]
  · intro x y hx hy hxy
    have hx' : φ.symm x ≠ 0 := fun h0 => hx (by rw [← φ.apply_symm_apply x, h0, map_zero])
    have hy' : φ.symm y ≠ 0 := fun h0 => hy (by rw [← φ.apply_symm_apply y, h0, map_zero])
    have hxy' : φ.symm x ≠ φ.symm y := fun h0 => hxy (φ.symm.injective h0)
    obtain ⟨C, ⟨hC, hxC, hyC⟩, huniq⟩ := h3 _ _ hx' hy' hxy'
    refine ⟨C.image φ, ⟨Finset.mem_image_of_mem _ hC, ?_, ?_⟩, ?_⟩
    · rw [← φ.apply_symm_apply x]; exact (himg C _).2 hxC
    · rw [← φ.apply_symm_apply y]; exact (himg C _).2 hyC
    · rintro C' ⟨hC', hxC', hyC'⟩
      obtain ⟨D, hD, rfl⟩ := Finset.mem_image.1 hC'
      rw [← φ.apply_symm_apply x, himg] at hxC'
      rw [← φ.apply_symm_apply y, himg] at hyC'
      rw [huniq D ⟨hD, hxC', hyC'⟩]
  · intro C' hC
    obtain ⟨C, hC0, rfl⟩ := Finset.mem_image.1 hC
    rw [Finset.sum_image (fun a _ b _ hab => φ.injective hab), ← map_sum, h4 C hC0, map_zero]
  · let σ' : G' ≃+ G' := (φ.symm.trans σ).trans φ
    have hσ' : ∀ x, σ' x = φ (σ (φ.symm x)) := fun x => rfl
    have hiter : ∀ n : ℕ, ∀ x, (⇑σ')^[n] (φ x) = φ ((⇑σ)^[n] x) := by
      intro n
      induction n with
      | zero => intro x; rfl
      | succ n ih =>
        intro x
        rw [Function.iterate_succ_apply', ih, hσ', φ.symm_apply_apply,
          Function.iterate_succ_apply']
    refine ⟨σ', ⟨φ x₀, fun h0 => hx₀ (φ.injective (h0.trans (map_zero φ).symm)), ?_⟩, ?_, ?_⟩
    · intro y hy
      have hy' : φ.symm y ≠ 0 := fun h0 => hy (by rw [← φ.apply_symm_apply y, h0, map_zero])
      obtain ⟨n, hn⟩ := horb _ hy'
      exact ⟨n, by rw [hiter, hn, φ.apply_symm_apply]⟩
    · intro x
      rw [hσ']
      constructor
      · intro h
        have : σ (φ.symm x) = φ.symm x := by
          apply φ.injective; rw [h, φ.apply_symm_apply]
        rw [hfix] at this
        rw [← φ.apply_symm_apply x, this, map_zero]
      · rintro rfl; simp
    · intro C'
      have : ⇑σ ∘ ⇑φ.symm = ⇑φ.symm ∘ ⇑σ' := by
        funext x; simp [hσ']
      rw [hpre, hpre, hinv, Finset.image_image, Finset.image_image, this]

/-! ### Main results -/

/-- The design of `PROOF.md` in the concrete model of `𝔽₅₁₂`. -/
theorem blocksE_preDesign : PreDesign E 7 blocksE where
  subset_points C hC := by obtain ⟨i, t, rfl⟩ := mem_blocksE.1 hC; exact blockE_subset i t
  card_block C hC := by obtain ⟨i, t, rfl⟩ := mem_blocksE.1 hC; exact card_blockE i t
  unique_block := unique_blockE
  zero_sum C hC := by obtain ⟨i, t, rfl⟩ := mem_blocksE.1 hC; exact sum_blockE i t
  cyclic := ⟨sigmaE, ⟨pwZ 0, pwZ_ne_zero 0, sigmaE_orbit⟩, sigmaE_fixed, blocksE_invariant⟩

/-- The explicit design of `PROOF.md` (points: the nonzero elements of
`𝔽₂[X]/(X⁹+X⁴+1)`, blocks: the translates of the twelve base blocks `2ʲA`, `2ʲB` and the cosets
of `H`, as exponents of `α = X`) is a cyclic `EA(2⁹)`-additive `(511, 7, 1)`-design, with the
Singer cycle `x ↦ αx` as the cyclic automorphism. -/
theorem blocksE_isCyclicAdditiveSteinerDesign : IsCyclicAdditiveSteinerDesign E 7 blocksE :=
  blocksE_preDesign.toDesign

theorem card_points_E : (Finset.univ.erase (0 : E)).card = 511 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, E.card]
  norm_num

/-- **Main theorem.** In every elementary abelian group `G` of order `2⁹` (that is, `EA(2⁹)`)
there is a cyclic `G`-additive `(511, 7, 1)`-design on the `511` nonzero elements of `G`. -/
theorem exists_cyclic_additive_steiner_511_of_elementary (G : Type*) [AddCommGroup G] [Fintype G]
    [DecidableEq G] (hcard : Fintype.card G = 2 ^ 9) (helem : ∀ x : G, x + x = 0) :
    (Finset.univ.erase (0 : G)).card = 511 ∧
      ∃ blocks : Finset (Finset G), IsCyclicAdditiveSteinerDesign G 7 blocks := by
  refine ⟨by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]; norm_num,
    ?_⟩
  obtain ⟨φ⟩ := nonempty_addEquiv_of_elementary E.add_self helem (by rw [E.card, hcard])
  exact ⟨_, (blocksE_preDesign.map φ).toDesign⟩

/-- **Main theorem, for `EA(2⁹) = (ZMod 2)⁹`.** There is a cyclic `EA(2⁹)`-additive
`(511, 7, 1)`-design. -/
theorem exists_cyclic_additive_steiner_511 :
    (Finset.univ.erase (0 : Fin 9 → ZMod 2)).card = 511 ∧
      ∃ blocks : Finset (Finset (Fin 9 → ZMod 2)),
        IsCyclicAdditiveSteinerDesign (Fin 9 → ZMod 2) 7 blocks :=
  exists_cyclic_additive_steiner_511_of_elementary _ (by simp)
    (fun x => by funext i; simp only [Pi.add_apply, Pi.zero_apply]; exact CharTwo.add_self_eq_zero (x i))

end CyclicAdditiveSteiner511
