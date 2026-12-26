import Conjectures.CillerueloQuasiSidon.RolesCode
import Conjectures.CillerueloQuasiSidon.RolesPack
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# The finite coding lemma of roles.md

This file assembles the role-separating code:

* `exists_goodQ`: over `𝔽_p` with `p ≥ 11` there is a nonsquare `q ∉ {-1, -3, -1/3}`;
* `exists_tag_prime`: there are arbitrarily large primes `l ≡ 3 (mod 4)` with a generator of
  `𝔽_l^×` (Dirichlet's theorem for the modulus 4, from Mathlib);
* `exists_codePack`: the guard-digit packing of the code group `CGrp W q l` into one cyclic group;
* `balance`: the arithmetic of the second cyclic coordinate, which pads the two roles to
  comparable counts;
* `assemble`: from a code with the three decoding properties and a packing to maps into
  `(ℤ/M)^2`;
* `roles_coding_lemma`: the lemma of roles.md.

The second coordinate is the device of roles.md ("for a second cyclic coordinate modulo `M`
give `X` the digits `0 ≤ h < M/U` and `Y` the multiples `(M/U) r`"), with `⌈M/U⌉` in place of
`M/U`, so that no divisibility is needed. The constants differ from roles.md: here
`M ≤ 3072 Z` and `Z ≤ M` (roles.md has `M/512 ≤ Z ≤ M/256`); only `Z ≍ M` is used.
-/

namespace CillerueloQuasiSidon

open Finset

/-! ### The parameters -/

/-- A nonsquare of `𝔽_p` outside `{-1, -3, -1/3}`. -/
theorem exists_goodQ {p : ℕ} [hp : Fact p.Prime] (h11 : 11 ≤ p) : ∃ q : ZMod p, GoodQ q := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by norm_num) this; omega
  have h3 : (3 : ZMod p) ≠ 0 := by
    intro h
    have : ((3 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by norm_num) this; omega
  obtain ⟨q₀, hq₀⟩ := FiniteField.exists_nonsquare (F := ZMod p)
    (by rw [ZMod.ringChar_zmod_n]; omega)
  set S := (univ.erase (0 : ZMod p)).image fun t => q₀ * t ^ 2
  have hS : ∀ s ∈ S, ¬ IsSquare s := by
    intro s hs ⟨r, hr⟩
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hs
    have ht0 : t ≠ 0 := (mem_erase.1 ht).1
    exact hq₀ ⟨r / t, by field_simp; linear_combination hr⟩
  have hcard : (univ.erase (0 : ZMod p)).card ≤ 2 * S.card := by
    apply card_le_mul_card_image
    intro v hv
    obtain ⟨t₀, ht₀, rfl⟩ := mem_image.1 hv
    have hsub : ((univ.erase (0 : ZMod p)).filter fun t => q₀ * t ^ 2 = q₀ * t₀ ^ 2) ⊆
        {t₀, -t₀} := by
      intro t ht
      rw [mem_filter] at ht
      have hq0 : q₀ ≠ 0 := fun h => hq₀ (h ▸ ⟨0, by ring⟩)
      have : (t - t₀) * (t + t₀) = 0 := by
        have := mul_left_cancel₀ hq0 ht.2
        linear_combination this
      rcases mul_eq_zero.1 this with h | h
      · rw [mem_insert]; left; linear_combination h
      · rw [mem_insert, mem_singleton]; right; linear_combination h
    exact (card_le_card hsub).trans (card_le_two)
  rw [card_erase_of_mem (mem_univ _), card_univ, ZMod.card] at hcard
  set B : Finset (ZMod p) := {-1, -3, -(3 : ZMod p)⁻¹}
  have hB : B.card ≤ 3 := card_le_three
  obtain ⟨q, hq⟩ : (S \ B).Nonempty := by
    rw [← card_pos]
    have := le_card_sdiff B S
    omega
  rw [mem_sdiff] at hq
  obtain ⟨hqS, hqB⟩ := hq
  simp only [B, mem_insert, mem_singleton, not_or] at hqB
  refine ⟨q, h2, hS q hqS, ?_, ?_, ?_⟩
  · intro h; exact hqB.1 (by linear_combination h)
  · intro h; exact hqB.2.1 (by linear_combination h)
  · intro h; apply hqB.2.2; field_simp; linear_combination h

/-- Arbitrarily large primes `l ≡ 3 (mod 4)`, with a generator of `𝔽_l^×`. -/
theorem exists_tag_prime (n : ℕ) : ∃ l, n < l ∧ l.Prime ∧ l % 4 = 3 ∧
    ∃ g : (ZMod l)ˣ, orderOf g = l - 1 := by
  have hu : IsUnit (3 : ZMod 4) := ⟨⟨3, 3, by decide, by decide⟩, rfl⟩
  obtain ⟨l, hl, hprime, hmod⟩ := Nat.forall_exists_prime_gt_and_eq_mod hu n
  refine ⟨l, hl, hprime, ?_, ?_⟩
  · have : ((l : ℕ) : ZMod 4) = ((3 : ℕ) : ZMod 4) := by rw [hmod]; rfl
    rw [ZMod.natCast_eq_natCast_iff'] at this
    simpa using this
  · have := Fact.mk hprime
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod l)ˣ)
    refine ⟨g, ?_⟩
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]

/-! ### The arithmetic of the second coordinate -/

/-- The choice `T = ⌈M/U⌉`, `R = ⌊M/T⌋`, `Z = ⌊M/1536⌋` balances the two roles. -/
theorem balance {M U V : ℕ} (hU : 4 ≤ U) (hUM : U ≤ M) (hUV : M ≤ 384 * (U * V))
    (hUV' : U * V ≤ M) (hM : 1536 ≤ M) :
    0 < (M + U - 1) / U ∧ (M + U - 1) / U ≤ M ∧ (M + U - 1) / U * (M / ((M + U - 1) / U)) ≤ M ∧
      M / 1536 ≤ U * ((M + U - 1) / U) ∧ M / 1536 ≤ V * (M / ((M + U - 1) / U)) ∧
      U * ((M + U - 1) / U) ≤ 2 * M ∧ V * (M / ((M + U - 1) / U)) ≤ M ∧
      M ≤ 3072 * (M / 1536) ∧ 0 < M / 1536 := by
  set T := (M + U - 1) / U with hT
  set R := M / T with hR
  have hTU1 : T * U ≤ M + U - 1 := Nat.div_mul_le_self _ _
  have hTU2 : M ≤ T * U := by
    have h1 := Nat.div_add_mod (M + U - 1) U
    have h2 := Nat.mod_lt (M + U - 1) (show 0 < U by omega)
    rw [← hT] at h1
    have : U * T = T * U := Nat.mul_comm _ _
    omega
  have hTpos : 0 < T := by
    rcases Nat.eq_zero_or_pos T with h | h
    · rw [h, zero_mul] at hTU2; omega
    · exact h
  have hTM : T ≤ M := by
    have : T * 4 ≤ T * U := Nat.mul_le_mul_left _ hU
    omega
  have hTR : T * R ≤ M := by rw [hR, mul_comm]; exact Nat.div_mul_le_self _ _
  have hRU : R ≤ U := Nat.div_le_of_le_mul hTU2
  have hlt : M < T * (R + 1) := by
    have h1 := Nat.div_add_mod M T
    have h2 := Nat.mod_lt M hTpos
    rw [← hR] at h1
    rw [mul_add, mul_one]; omega
  -- `U ≤ 2 R + 1`
  have hU2R : U ≤ 2 * R + 1 := by
    by_contra hcon
    push Not at hcon
    have h1 : M * U < T * (R + 1) * U := Nat.mul_lt_mul_of_pos_right hlt (by omega)
    have h2 : T * (R + 1) * U = (T * U) * (R + 1) := by ring
    have h3 : (T * U) * (R + 1) ≤ (2 * M) * (R + 1) := Nat.mul_le_mul_right _ (by omega)
    have h4 : (2 * M) * (R + 1) ≤ M * U := by
      have : 2 * (R + 1) ≤ U := by omega
      calc (2 * M) * (R + 1) = M * (2 * (R + 1)) := by ring
        _ ≤ M * U := Nat.mul_le_mul_left _ this
    omega
  have hR2 : 2 ≤ R := by omega
  have hZpos : 0 < M / 1536 := Nat.div_pos hM (by norm_num)
  have hUT : U * T = T * U := Nat.mul_comm _ _
  refine ⟨hTpos, hTM, hTR, ?_, ?_, by omega, ?_, ?_, hZpos⟩
  · exact (Nat.div_le_self _ _).trans (by rw [mul_comm]; exact hTU2)
  · have h1 : U * V ≤ 3 * R * V := Nat.mul_le_mul_right _ (by omega)
    have h2 : M ≤ 1152 * (R * V) := by
      calc M ≤ 384 * (U * V) := hUV
        _ ≤ 384 * (3 * R * V) := Nat.mul_le_mul_left _ h1
        _ = 1152 * (R * V) := by ring
    rw [Nat.div_le_iff_le_mul_add_pred (by norm_num)]
    have : V * R = R * V := Nat.mul_comm _ _
    omega
  · calc V * R ≤ V * U := Nat.mul_le_mul_left _ hRU
      _ = U * V := Nat.mul_comm _ _
      _ ≤ M := hUV'
  · have h1 := Nat.div_add_mod M 1536
    have h2 := Nat.mod_lt M (show 0 < 1536 by norm_num)
    omega


/-! ### From the code group to two cyclic coordinates -/

section Assemble

variable {C : Type*} [AddCommGroup C] [Fintype C] {G D : ℕ} (P : Pack C G D) (T : ℕ)

/-- The two cyclic coordinates of the first role: the packed codeword and the digit `h`. -/
def encX (x : C) (γ : P.Γ) (h : ℕ) : ZMod P.M × ZMod P.M :=
  ((P.eX x γ : ZMod P.M), (h : ZMod P.M))

/-- The two cyclic coordinates of the second role: the packed codeword and the multiple `T r`. -/
def encY (y : C) (r : ℕ) : ZMod P.M × ZMod P.M :=
  ((P.eY y : ZMod P.M), ((T * r : ℕ) : ZMod P.M))

variable {P T}

lemma natCast_eq_of_lt {M a b : ℕ} (ha : a < M) (hb : b < M) (h : (a : ZMod M) = b) : a = b := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h
  exact h

/-- Reading a sum of encodings. -/
lemma enc_sum {R : ℕ} (hTR : T * R ≤ P.M) {x x' y y' : C} {γ γ' : P.Γ} {h h' r r' : ℕ}
    (hh : h < T) (hh' : h' < T) (hr : r < R) (hr' : r' < R)
    (heq : encX P x γ h + encY P T y r = encX P x' γ' h' + encY P T y' r') :
    x + y = x' + y' ∧ h = h' ∧ r = r' ∧
      ((P.eX x γ : ZMod P.M) + P.eY y = P.eX x' γ' + P.eY y') := by
  simp only [encX, encY, Prod.mk_add_mk, Prod.mk.injEq] at heq
  obtain ⟨h1, h2⟩ := heq
  refine ⟨?_, ?_⟩
  · have h1' : ((P.eX x γ + P.eY y + 0 : ℕ) : ZMod P.M) =
        ((P.eX x' γ' + P.eY y' + 0 : ℕ) : ZMod P.M) := by simpa using h1
    rw [ZMod.natCast_eq_natCast_iff'] at h1'
    rw [← P.hdec x γ y 0 (by norm_num), ← P.hdec x' γ' y' 0 (by norm_num), h1']
  have hT : 0 < T := by omega
  have hlt : ∀ {h r : ℕ}, h < T → r < R → h + T * r < P.M := fun {h r} hh hr => by
    have : T * (r + 1) ≤ T * R := Nat.mul_le_mul_left _ hr
    rw [mul_add, mul_one] at this; omega
  have h2' : h + T * r = h' + T * r' :=
    natCast_eq_of_lt (hlt hh hr) (hlt hh' hr') (by push_cast at h2 ⊢; exact h2)
  have e1 : h = h' := by
    have := congrArg (· % T) h2'
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hh, Nat.mod_eq_of_lt hh'] using this
  have e2 : r = r' := by
    have := congrArg (· / T) h2'
    simpa [Nat.add_mul_div_left _ _ hT, Nat.div_eq_of_lt hh, Nat.div_eq_of_lt hh'] using this
  exact ⟨e1, e2, h1⟩

/-- Once the codewords are known, the guard digits follow. -/
lemma guard_eq {x y : C} {γ γ' : P.Γ}
    (h : (P.eX x γ : ZMod P.M) + P.eY y = P.eX x γ' + P.eY y) : γ = γ' :=
  (P.injX _ _ _ _ (natCast_eq_of_lt (P.hX _ _) (P.hX _ _) (add_right_cancel h))).2

end Assemble

open scoped Classical in
/-- **Assembly.** A code in the group `C` with the three decoding properties on the retained
pairs, a packing of `C`, and the balance inequalities give the maps into `(ℤ/M)^2` of the
coding lemma. -/
theorem assemble {C : Type*} [AddCommGroup C] [Fintype C] {G D : ℕ} (P : Pack C G D)
    {W H : ℕ} (SX SY : Fin W → Fin H → Finset C) (ok : Fin W → Fin W → C → C → Prop)
    (cx cy : ℕ) (hcx : ∀ a i, (SX a i).card = cx) (hcy : ∀ b j, (SY b j).card = cy)
    (hU4 : 4 ≤ cx * Fintype.card P.Γ) (hUM : cx * Fintype.card P.Γ ≤ P.M)
    (hUV : P.M ≤ 384 * (cx * Fintype.card P.Γ * cy))
    (hUV' : cx * Fintype.card P.Γ * cy ≤ P.M) (hM : 1536 ≤ P.M) (η : ℝ) (hη : 0 ≤ η)
    (hbad : ∀ a b i j,
      (((SX a i ×ˢ SY b j).filter fun pr => ¬ ok a b pr.1 pr.2).card : ℝ) ≤ η * (cx * cy))
    (P1 : ∀ a b a' b' i j i' j' x y x' y', x ∈ SX a i → y ∈ SY b j → x' ∈ SX a' i' →
      y' ∈ SY b' j' → x + y = x' + y' → max a b = max a' b' → a ≠ b → a' ≠ b' →
      ok a b x y → ok a' b' x' y' → (a < b ↔ a' < b'))
    (P2 : ∀ a b a' b' i j x y x' y', i ≠ j → x ∈ SX a i → y ∈ SY b j → x' ∈ SX a' j →
      y' ∈ SY b' i → x + y = x' + y' → ok a b x y → False)
    (P3 : ∀ a b i j x y x' y', i ≠ j → x ∈ SX a i → y ∈ SY b j → x' ∈ SX a i →
      y' ∈ SY b j → x + y = x' + y' → ok a b x y → x = x' ∧ y = y') :
    ∃ (X Y : Fin W → Fin H → Fin (P.M / 1536) → ZMod P.M × ZMod P.M)
      (Bad : Fin W → Fin W → Fin H → Fin H → Finset (Fin (P.M / 1536) × Fin (P.M / 1536))),
      (∀ a i, Function.Injective (X a i)) ∧ (∀ b j, Function.Injective (Y b j)) ∧
      (∀ a b i j, ((Bad a b i j).card : ℝ) ≤ η * (2 * 3072 ^ 2) * ((P.M / 1536 : ℕ) : ℝ) ^ 2) ∧
      (∀ a b a' b' i j i' j' z z' w w', (z, z') ∉ Bad a b i j → (w, w') ∉ Bad a' b' i' j' →
        X a i z + Y b j z' = X a' i' w + Y b' j' w' →
        max a b = max a' b' → a ≠ b → a' ≠ b' → (a < b ↔ a' < b')) ∧
      (∀ a b a' b' i j z z' w w', i ≠ j → (z, z') ∉ Bad a b i j →
        X a i z + Y b j z' ≠ X a' j w + Y b' i w') ∧
      (∀ a b i j z z' w w', i ≠ j → (z, z') ∉ Bad a b i j →
        X a i z + Y b j z' = X a i w + Y b j w' → z = w ∧ z' = w') := by
  set M := P.M
  set U := cx * Fintype.card P.Γ
  obtain ⟨hTpos, hTM, hTR, hZU, hZV, hUT2, hVR, hMZ, hZpos⟩ := balance hU4 hUM hUV hUV' hM
  set T := (M + U - 1) / U
  set R := M / T
  set Z := M / 1536
  -- the domains
  set Xdom : Fin W → Fin H → Finset (ZMod M × ZMod M) := fun a i =>
    ((SX a i ×ˢ (univ : Finset P.Γ)) ×ˢ range T).image fun t => encX P t.1.1 t.1.2 t.2
  set Ydom : Fin W → Fin H → Finset (ZMod M × ZMod M) := fun b j =>
    (SY b j ×ˢ range R).image fun t => encY P T t.1 t.2
  have hXcard : ∀ a i, (Xdom a i).card = U * T := by
    intro a i
    rw [card_image_of_injOn, card_product, card_product, hcx, card_univ, card_range]
    rintro ⟨⟨x, γ⟩, h⟩ hm ⟨⟨x', γ'⟩, h'⟩ hm' he
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio, mem_coe] at hm hm'
    simp only [encX, Prod.mk.injEq] at he
    obtain ⟨he1, he2⟩ := he
    obtain ⟨rfl, rfl⟩ := P.injX _ _ _ _ (natCast_eq_of_lt (P.hX _ _) (P.hX _ _) he1)
    rw [natCast_eq_of_lt (by omega) (by omega) he2]
  have hYcard : ∀ b j, (Ydom b j).card = cy * R := by
    intro b j
    rw [card_image_of_injOn, card_product, hcy, card_range]
    rintro ⟨y, r⟩ hm ⟨y', r'⟩ hm' he
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio, mem_coe] at hm hm'
    simp only [encY, Prod.mk.injEq] at he
    obtain ⟨he1, he2⟩ := he
    have hlt : ∀ s, s < R → T * s < M := fun s hs => by
      have : T * (s + 1) ≤ T * R := Nat.mul_le_mul_left _ hs
      rw [mul_add, mul_one] at this; omega
    have := natCast_eq_of_lt (hlt _ hm.2) (hlt _ hm'.2) he2
    rw [P.injY _ _ (natCast_eq_of_lt (P.hY _) (P.hY _) he1),
      Nat.eq_of_mul_eq_mul_left hTpos this]
  have hZX : ∀ a i, Z ≤ (Xdom a i).card := fun a i => by rw [hXcard]; exact hZU
  have hZY : ∀ b j, Z ≤ (Ydom b j).card := fun b j => by rw [hYcard]; exact hZV
  set X : Fin W → Fin H → Fin Z → ZMod M × ZMod M := fun a i z =>
    ((Xdom a i).equivFin.symm (Fin.castLE (hZX a i) z)).1
  set Y : Fin W → Fin H → Fin Z → ZMod M × ZMod M := fun b j z =>
    ((Ydom b j).equivFin.symm (Fin.castLE (hZY b j) z)).1
  have hXinj : ∀ a i, Function.Injective (X a i) := fun a i z z' h =>
    Fin.castLE_injective _ ((Xdom a i).equivFin.symm.injective (Subtype.val_injective h))
  have hYinj : ∀ b j, Function.Injective (Y b j) := fun b j z z' h =>
    Fin.castLE_injective _ ((Ydom b j).equivFin.symm.injective (Subtype.val_injective h))
  have hXmem : ∀ a i z, ∃ x γ h, x ∈ SX a i ∧ h < T ∧ X a i z = encX P x γ h := by
    intro a i z
    have := ((Xdom a i).equivFin.symm (Fin.castLE (hZX a i) z)).2
    obtain ⟨⟨⟨x, γ⟩, h⟩, hm, he⟩ := mem_image.1 this
    simp only [mem_product, mem_range] at hm
    exact ⟨x, γ, h, hm.1.1, hm.2, he.symm⟩
  have hYmem : ∀ b j z, ∃ y r, y ∈ SY b j ∧ r < R ∧ Y b j z = encY P T y r := by
    intro b j z
    have := ((Ydom b j).equivFin.symm (Fin.castLE (hZY b j) z)).2
    obtain ⟨⟨y, r⟩, hm, he⟩ := mem_image.1 this
    simp only [mem_product, mem_range] at hm
    exact ⟨y, r, hm.1, hm.2, he.symm⟩
  set Bad : Fin W → Fin W → Fin H → Fin H → Finset (Fin Z × Fin Z) := fun a b i j =>
    univ.filter fun zz => ¬ ∃ x γ h y r, x ∈ SX a i ∧ y ∈ SY b j ∧ h < T ∧ r < R ∧
      X a i zz.1 = encX P x γ h ∧ Y b j zz.2 = encY P T y r ∧ ok a b x y
  have hret : ∀ a b i j z z', (z, z') ∉ Bad a b i j → ∃ x γ h y r, x ∈ SX a i ∧ y ∈ SY b j ∧
      h < T ∧ r < R ∧ X a i z = encX P x γ h ∧ Y b j z' = encY P T y r ∧ ok a b x y := by
    intro a b i j z z' hz
    simpa [Bad] using hz
  refine ⟨X, Y, Bad, hXinj, hYinj, ?_, ?_, ?_, ?_⟩
  · -- counting the discarded pairs
    intro a b i j
    set BC := (SX a i ×ˢ SY b j).filter fun pr => ¬ ok a b pr.1 pr.2
    set ψ : (C × C) × (P.Γ × (ℕ × ℕ)) → (ZMod M × ZMod M) × (ZMod M × ZMod M) :=
      fun t => (encX P t.1.1 t.2.1 t.2.2.1, encY P T t.1.2 t.2.2.2)
    have hsub : (Bad a b i j).image (fun zz => (X a i zz.1, Y b j zz.2)) ⊆
        (BC ×ˢ ((univ : Finset P.Γ) ×ˢ (range T ×ˢ range R))).image ψ := by
      intro u hu
      obtain ⟨zz, hzz, rfl⟩ := mem_image.1 hu
      obtain ⟨x, γ, h, hx, hh, hX⟩ := hXmem a i zz.1
      obtain ⟨y, r, hy, hr, hY⟩ := hYmem b j zz.2
      have hnot : ¬ ok a b x y := by
        intro hok
        simp only [Bad, mem_filter, mem_univ, true_and] at hzz
        exact hzz ⟨x, γ, h, y, r, hx, hy, hh, hr, hX, hY, hok⟩
      refine mem_image.2 ⟨((x, y), (γ, (h, r))), ?_, ?_⟩
      · simp only [BC, mem_product, mem_filter, mem_univ, mem_range, true_and]
        exact ⟨⟨⟨hx, hy⟩, hnot⟩, hh, hr⟩
      · simp only [ψ, hX, hY]
    have hinj : Set.InjOn (fun zz : Fin Z × Fin Z => (X a i zz.1, Y b j zz.2)) ↑(Bad a b i j) := by
      intro zz _ zz' _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (hXinj a i h.1) (hYinj b j h.2)
    have hc : (Bad a b i j).card ≤ BC.card * (Fintype.card P.Γ * (T * R)) := by
      rw [← card_image_of_injOn hinj]
      refine (card_le_card hsub).trans (card_image_le.trans ?_)
      rw [card_product, card_product, card_product, card_univ, card_range, card_range]
    have hcR : ((Bad a b i j).card : ℝ) ≤ BC.card * (Fintype.card P.Γ * (T * R)) := by
      exact_mod_cast hc
    have hBC := hbad a b i j
    have hUT : ((U * T : ℕ) : ℝ) ≤ 2 * M := by exact_mod_cast hUT2
    have hVR' : ((cy * R : ℕ) : ℝ) ≤ M := by exact_mod_cast hVR
    have hMZ' : (M : ℝ) ≤ 3072 * Z := by exact_mod_cast hMZ
    have hM0 : (0 : ℝ) ≤ M := by positivity
    calc ((Bad a b i j).card : ℝ) ≤ BC.card * (Fintype.card P.Γ * (T * R)) := hcR
      _ ≤ η * (cx * cy) * (Fintype.card P.Γ * (T * R)) := by gcongr
      _ = η * (((U * T : ℕ) : ℝ) * ((cy * R : ℕ) : ℝ)) := by push_cast [U]; ring
      _ ≤ η * ((2 * M) * M) := by gcongr
      _ ≤ η * ((2 * (3072 * Z)) * (3072 * Z)) := by gcongr
      _ = η * (2 * 3072 ^ 2) * (Z : ℝ) ^ 2 := by ring
  · -- order of the scales
    intro a b a' b' i j i' j' z z' w w' hz hw hsum hmax hab hab'
    obtain ⟨x, γ, h, y, r, hx, hy, hh, hr, hX, hY, hok⟩ := hret a b i j z z' hz
    obtain ⟨x', γ', h', y', r', hx', hy', hh', hr', hX', hY', hok'⟩ := hret a' b' i' j' w w' hw
    rw [hX, hY, hX', hY'] at hsum
    obtain ⟨hs, -⟩ := enc_sum hTR hh hh' hr hr' hsum
    exact P1 a b a' b' i j i' j' x y x' y' hx hy hx' hy' hs hmax hab hab' hok hok'
  · -- assignment of tags
    intro a b a' b' i j z z' w w' hij hz hsum
    obtain ⟨x, γ, h, y, r, hx, hy, hh, hr, hX, hY, hok⟩ := hret a b i j z z' hz
    obtain ⟨x', γ', h', hx', hh', hX'⟩ := hXmem a' j w
    obtain ⟨y', r', hy', hr', hY'⟩ := hYmem b' i w'
    rw [hX, hY, hX', hY'] at hsum
    obtain ⟨hs, -⟩ := enc_sum hTR hh hh' hr hr' hsum
    exact P2 a b a' b' i j x y x' y' hij hx hy hx' hy' hs hok
  · -- recovery
    intro a b i j z z' w w' hij hz hsum
    obtain ⟨x, γ, h, y, r, hx, hy, hh, hr, hX, hY, hok⟩ := hret a b i j z z' hz
    obtain ⟨x', γ', h', hx', hh', hX'⟩ := hXmem a i w
    obtain ⟨y', r', hy', hr', hY'⟩ := hYmem b j w'
    rw [hX, hY, hX', hY'] at hsum
    obtain ⟨hs, rfl, rfl, hcoord⟩ := enc_sum hTR hh hh' hr hr' hsum
    obtain ⟨rfl, rfl⟩ := P3 a b i j x y x' y' hij hx hy hx' hy' hs hok
    have := guard_eq hcoord
    subst this
    refine ⟨hXinj a i ?_, hYinj b j ?_⟩
    · rw [hX, hX']
    · rw [hY, hY']

/-! ### The packing of the code group -/

/-- The code group packs into one cyclic group with a number of guard digits that does not
depend on the radix `G`. -/
theorem exists_codePack {p : ℕ} [Fact p.Prime] (W : ℕ) (q : ZMod p) (l : ℕ) [Fact l.Prime]
    [NeZero (l - 1)] : ∃ D, ∀ G, 2 ≤ G → Nonempty (Pack (CGrp W q l) G D) := by
  exact ⟨_, fun G hG => ⟨(Pack.fintypePi (((Pack.cyclic p hG).prod (Pack.cyclic p hG)).prod
    (((Pack.fintypePi (Pack.cyclic 2 hG)).prod (Pack.pi (Pack.cyclic 2 hG) _)).prod
    (((Pack.fintypePi (Pack.cyclic 2 hG)).prod (Pack.pi (Pack.cyclic 2 hG) _)).prod
    ((Pack.fintypePi (Pack.cyclic 2 hG)).prod (Pack.pi (Pack.cyclic 2 hG) _)))))).prod
    ((Pack.cyclic (l - 1) hG).prod ((Pack.cyclic l hG).prod
      (((Pack.cyclic l hG).prod (Pack.cyclic l hG)).prod (Pack.cyclic 2 hG))))⟩⟩


/-! ### The coding lemma -/

/-- **The coding lemma of roles.md.** For every number `W` of scales, every number `H` of tags,
every `ε > 0` and every lower bound `M₁` there are a modulus `M ≥ M₁` and a size `Z ≍ M`, and
for every scale and tag two injective maps `X a i`, `Y b j : Fin Z → (ℤ/M)²` with sets
`Bad a b i j` of discarded pairs, of size at most `ε Z²`, such that for retained pairs:

1. if two sums agree, the maxima of the scales agree and the scales of each pair differ, then
   the pairs agree on which role has the larger scale;
2. for `i ≠ j`, a retained sum `X a i z + Y b j z'` is never a sum `X a' j w + Y b' i w'`
   with the tags swapped;
3. for `i ≠ j`, a retained sum `X a i z + Y b j z'` determines `z` and `z'`. -/
theorem roles_coding_lemma (W H : ℕ) (ε : ℝ) (hε : 0 < ε) (M₁ : ℕ) :
    ∃ M Z : ℕ, M₁ ≤ M ∧ 0 < Z ∧ Z ≤ M ∧ M ≤ 3072 * Z ∧
    ∃ (X Y : Fin W → Fin H → Fin Z → ZMod M × ZMod M)
      (Bad : Fin W → Fin W → Fin H → Fin H → Finset (Fin Z × Fin Z)),
      (∀ a i, Function.Injective (X a i)) ∧ (∀ b j, Function.Injective (Y b j)) ∧
      (∀ a b i j, ((Bad a b i j).card : ℝ) ≤ ε * (Z : ℝ) ^ 2) ∧
      (∀ a b a' b' i j i' j' z z' w w', (z, z') ∉ Bad a b i j → (w, w') ∉ Bad a' b' i' j' →
        X a i z + Y b j z' = X a' i' w + Y b' j' w' →
        max a b = max a' b' → a ≠ b → a' ≠ b' → (a < b ↔ a' < b')) ∧
      (∀ a b a' b' i j z z' w w', i ≠ j → (z, z') ∉ Bad a b i j →
        X a i z + Y b j z' ≠ X a' j w + Y b' i w') ∧
      (∀ a b i j z z' w w', i ≠ j → (z, z') ∉ Bad a b i j →
        X a i z + Y b j z' = X a i w + Y b j w' → z = w ∧ z' = w') := by
  rcases Nat.eq_zero_or_pos W with hW | hW
  · subst hW
    refine ⟨1536 * (M₁ + 1), M₁ + 1, by omega, by omega, by omega, by omega,
      fun a => a.elim0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0,
      fun a => a.elim0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0⟩
  set K : ℝ := 4 * 3072 ^ 2 with hK
  have hK0 : 0 < K := by positivity
  -- the field `𝔽_p`
  obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (max 11 ⌈K * (W + 1) / ε⌉₊)
  have := Fact.mk hpp
  obtain ⟨q, hq⟩ := exists_goodQ (p := p) (by omega)
  -- the tag prime
  obtain ⟨l, hl, hlp, hl4, g, hg⟩ :=
    exists_tag_prime (max H (max (M₁ + 1536) (⌈K / ε⌉₊ + 2)))
  have := Fact.mk hlp
  have : NeZero (l - 1) := ⟨by omega⟩
  -- the packing
  obtain ⟨D, hD⟩ := exists_codePack W q l
  obtain ⟨P⟩ := hD (2 * D + 2) (by omega)
  have h3 : 3 ≤ Fintype.card (ZMod p) := by rw [ZMod.card]; omega
  have hW0 : 0 < W := hW
  set cx := (CX W q g 0 0).card
  set cy := (CY W q g 0 0).card
  have hcx : ∀ a : Fin W, ∀ i : Fin H, (CX W q g a.val i.val).card = cx := fun a i => by
    have e1 := card_CX (g := g) hq h3 a.2 i.val
    have e2 := card_CX (g := g) hq h3 hW0 0
    omega
  have hcy : ∀ b : Fin W, ∀ j : Fin H, (CY W q g b.val j.val).card = cy := fun b j => by
    have e1 := card_CY (g := g) hq h3 b.2 j.val
    have e2 := card_CY (g := g) hq h3 hW0 0
    omega
  have eC := card_CX_CY (g := g) hq h3 hW0 hW0 0 0
  have ex := card_CX (g := g) hq h3 hW0 0
  have ey := card_CY (g := g) hq h3 hW0 0
  have hnX : p ≤ nX q := by
    rw [nX, ZMod.card]; exact Nat.le_mul_of_pos_right _ (by positivity)
  have hnY : 0 < nY q := by rw [nY]; positivity
  have hcx4 : 4 ≤ cx := by
    have h1 : p ≤ nX q ^ W := hnX.trans (Nat.le_self_pow (by omega) _)
    have h2 : 2 * 3 ≤ (l - 1) * l := Nat.mul_le_mul (by omega) (by omega)
    have : 11 * 6 ≤ nX q ^ W * ((l - 1) * l) := Nat.mul_le_mul (by omega) h2
    omega
  have hcy1 : 1 ≤ cy := by
    have : 0 < nY q ^ W * ((l - 1) * l) :=
      Nat.mul_pos (by positivity) (Nat.mul_pos (by omega) (by omega))
    omega
  have hΓ := P.hΓ
  have hMle := P.M_le (by omega) (by omega)
  have hleM := P.card_le_M (by omega)
  set cC := Fintype.card (CGrp W q l) with hcC
  set cΓ := Fintype.card P.Γ with hcΓ
  have hCl : l ≤ cC := by
    have h1 : cC = Fintype.card (Fin W → PComp q) * Fintype.card (TagGrp l) := Fintype.card_prod _ _
    have h2 : 0 < Fintype.card (Fin W → PComp q) := Fintype.card_pos
    rw [h1, card_TagGrp]
    have : l ≤ (l - 1) * (l * ((l * l) * 2)) := by
      have : 1 * (l * 1) ≤ (l - 1) * (l * ((l * l) * 2)) :=
        Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _
          (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by norm_num)))
      simpa using this
    exact this.trans (Nat.le_mul_of_pos_left _ h2)
  have hcxcy : cx * cy ≤ cC := by
    have : (l - 1) * (cx * cy) ≤ (l - 1) * cC := by
      calc (l - 1) * (cx * cy) ≤ 128 * l * (cx * cy) :=
            Nat.mul_le_mul_right _ (by omega)
        _ = (l - 1) * cC := eC
    exact Nat.le_of_mul_le_mul_left this (by omega)
  have hC192 : cC ≤ 192 * (cx * cy) := by
    have : (l - 1) * cC ≤ (l - 1) * (192 * (cx * cy)) := by
      rw [← eC]
      have : 128 * l ≤ (l - 1) * 192 := by omega
      calc 128 * l * (cx * cy) ≤ (l - 1) * 192 * (cx * cy) := Nat.mul_le_mul_right _ this
        _ = (l - 1) * (192 * (cx * cy)) := by ring
    exact Nat.le_of_mul_le_mul_left this (by omega)
  have hM1536 : M₁ + 1536 ≤ P.M := by
    have : cC ≤ cC * cΓ := Nat.le_mul_of_pos_right _ hΓ
    omega
  -- the error parameter
  set η : ℝ := ((W + 1 : ℝ) / Fintype.card (ZMod p) + 1 / (l - 1 : ℕ)) with hη
  have hη0 : 0 ≤ η := by positivity
  have hηε : η * (2 * 3072 ^ 2) ≤ ε := by
    have hp' : K * (W + 1) / ε ≤ p := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hp)
    have hl' : K / ε ≤ ((l - 1 : ℕ) : ℝ) := by
      have : ⌈K / ε⌉₊ ≤ l - 1 := by omega
      exact (Nat.le_ceil _).trans (by exact_mod_cast this)
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have hl0 : (0 : ℝ) < ((l - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < l - 1 by omega)
    have e1 : (W + 1 : ℝ) / p ≤ ε / K := by
      rw [div_le_div_iff₀ hp0 hK0]
      rw [div_le_iff₀ hε] at hp'
      linarith
    have e2 : 1 / ((l - 1 : ℕ) : ℝ) ≤ ε / K := by
      rw [div_le_div_iff₀ hl0 hK0]
      rw [div_le_iff₀ hε] at hl'
      linarith
    rw [hη, ZMod.card]
    have : ((W + 1 : ℝ) / p + 1 / ((l - 1 : ℕ) : ℝ)) * (2 * 3072 ^ 2) ≤
        (ε / K + ε / K) * (2 * 3072 ^ 2) := by gcongr
    refine this.trans (le_of_eq ?_)
    rw [hK]; field_simp; ring
  -- assembly
  obtain ⟨X, Y, Bad, hXi, hYi, hB, h1, h2, h3'⟩ := assemble P
    (fun (a : Fin W) (i : Fin H) => CX W q g a.val i.val)
    (fun (b : Fin W) (j : Fin H) => CY W q g b.val j.val)
    (fun a b x y => good W q a.val b.val x y) cx cy hcx hcy
    (by rw [← hcΓ]; have := Nat.mul_le_mul hcx4 hΓ; omega)
    (by
      rw [← hcΓ]
      have : cx * cΓ * 1 ≤ cx * cΓ * cy := Nat.mul_le_mul_left _ hcy1
      have : cx * cy * cΓ ≤ cC * cΓ := Nat.mul_le_mul_right _ hcxcy
      have : cx * cΓ * cy = cx * cy * cΓ := by ring
      omega)
    (by
      rw [← hcΓ]
      have : 2 * (cC * cΓ) ≤ 2 * (192 * (cx * cy) * cΓ) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hC192)
      have : 2 * (192 * (cx * cy) * cΓ) = 384 * (cx * cΓ * cy) := by ring
      omega)
    (by
      rw [← hcΓ]
      have : cx * cy * cΓ ≤ cC * cΓ := Nat.mul_le_mul_right _ hcxcy
      have : cx * cΓ * cy = cx * cy * cΓ := by ring
      omega)
    (by omega) η hη0
    (by
      intro a b i j
      have hb := card_bad (g := g) hq h3 a.2 i.val j.val (b := b.val)
      rw [hcx a i, hcy b j] at hb
      calc _ = ((bad W q g a.val b.val i.val j.val).card : ℝ) := by
            simp only [bad]
        _ ≤ _ := hb
        _ = _ := by rw [hη])
    (by
      intro a b a' b' i j i' j' x y x' y' hx hy hx' hy' hs hmax hab hab' hok hok'
      have hmax' : max a.val b.val = max a'.val b'.val := by
        rw [← Fin.val_max, ← Fin.val_max, hmax]
      have := code_order hq a.2 b.2 hx hy hx' hy' hs hmax' (Fin.val_ne_of_ne hab)
        (Fin.val_ne_of_ne hab') hok hok'
      rw [Fin.lt_def, Fin.lt_def]; exact this)
    (by
      intro a b a' b' i j x y x' y' hij hx hy hx' hy' hs hok
      have hij' : ((i.val : ℕ) : ZMod l) ≠ (j.val : ℕ) := by
        intro h
        have := natCast_eq_of_lt (by omega) (by omega) h
        exact hij (Fin.ext this)
      exact code_swap hg hl4 hij' hx hy hx' hy' hs hok)
    (by
      intro a b i j x y x' y' hij hx hy hx' hy' hs hok
      have hij' : ((i.val : ℕ) : ZMod l) ≠ (j.val : ℕ) := by
        intro h
        have := natCast_eq_of_lt (by omega) (by omega) h
        exact hij (Fin.ext this)
      exact code_recover hq hg hij' hx hy hx' hy' hs hok)
  have hZM : P.M / 1536 ≤ P.M := Nat.div_le_self _ _
  have hMZ : P.M ≤ 3072 * (P.M / 1536) := by
    have h1 := Nat.div_add_mod P.M 1536
    have h2 := Nat.mod_lt P.M (show 0 < 1536 by norm_num)
    omega
  refine ⟨P.M, P.M / 1536, by omega, Nat.div_pos (by omega) (by norm_num), hZM, hMZ,
    X, Y, Bad, hXi, hYi, fun a b i j => (hB a b i j).trans ?_, h1, h2, h3'⟩
  have hZ0 : (0 : ℝ) ≤ ((P.M / 1536 : ℕ) : ℝ) ^ 2 := by positivity
  exact mul_le_mul_of_nonneg_right hηε hZ0

end CillerueloQuasiSidon
