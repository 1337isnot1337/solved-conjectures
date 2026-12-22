import Conjectures.JalanMoshkovitzCore
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Jalan–Moshkovitz: Invariant Factors, Characters on Cyclic Products, and Lower Bound

Formalizes:
1. The explicit `gcd`/`lcm` comparator isomorphism `ZMod g × ZMod (lcm a b) ≃+ ZMod a × ZMod b`
   and invariant-factor sorting from `construction.md` §"Splitting the group".
2. Structure theorem transfer from any finite abelian group `H` to an invariant-factor product
   `Π i : Fin k, ZMod (m i)` with `2 ≤ m i` and `m i ∣ m j` for `i ≤ j`.
3. Centered integer phase representation of complex additive characters on `Π i, ZMod (m i)`.
4. Generating-set corollary and matching circle-arc pigeonhole logarithmic lower bound (`README.md`).
-/

namespace JalanMoshkovitz

open scoped BigOperators DirectSum

/-! ## 1. Explicit gcd/lcm comparator isomorphism (`construction.md`) -/

/-- Explicit comparator isomorphism `ZMod (gcd a b) × ZMod (lcm a b) ≃+ ZMod a × ZMod b`
    given by `(x, y) ↦ (r * u * x + y, -s * v * x + y)` where `a = g u`, `b = g v`,
    and `r u + s v = 1` (`construction.md` §"Splitting the group"). -/
noncomputable def gcdLcmEquiv {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ZMod (Nat.gcd a b) × ZMod (Nat.lcm a b) ≃+ ZMod a × ZMod b := by
  set g := Nat.gcd a b
  set u := a / g
  set v := b / g
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left b ha
  have hu_mul : g * u = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have hv_mul : g * v = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  have hcop : Nat.Coprime u v := Nat.coprime_div_gcd_div_gcd hg_pos
  have hbez : (1 : ℤ) = (u : ℤ) * Nat.gcdA u v + (v : ℤ) * Nat.gcdB u v := by
    have h := Nat.gcd_eq_gcd_ab u v
    rwa [hcop.gcd_eq_one, Nat.cast_one] at h
  set r : ℤ := Nat.gcdA u v
  set s : ℤ := Nat.gcdB u v
  haveI : NeZero g := ⟨by omega⟩
  haveI : NeZero (Nat.lcm a b) := ⟨Nat.ne_of_gt (Nat.lcm_pos ha hb)⟩
  haveI : NeZero a := ⟨by omega⟩
  haveI : NeZero b := ⟨by omega⟩
  -- Well-defined homomorphisms `ZMod g →+ ZMod a` (via `x ↦ r * u * x`) and `ZMod g →+ ZMod b` (via `x ↦ -s * v * x`)
  let liftA : ZMod g →+ ZMod a :=
    ZMod.lift g ⟨{
      toFun := fun z => ((r * (u : ℤ) * z : ℤ) : ZMod a)
      map_zero' := by simp
      map_add' := fun z₁ z₂ => by push_cast; ring }, by
        have hmul : (g : ℤ) * (u : ℤ) = (a : ℤ) := by exact_mod_cast hu_mul
        have hrew : r * (u : ℤ) * (g : ℤ) = (a : ℤ) * r := by
          calc
            r * (u : ℤ) * (g : ℤ) = ((g : ℤ) * (u : ℤ)) * r := by ring
            _ = (a : ℤ) * r := by rw [hmul]
        change ((r * (u : ℤ) * (g : ℤ) : ℤ) : ZMod a) = 0
        rw [hrew]
        simp⟩
  let liftB : ZMod g →+ ZMod b :=
    ZMod.lift g ⟨{
      toFun := fun z => ((-s * (v : ℤ) * z : ℤ) : ZMod b)
      map_zero' := by simp
      map_add' := fun z₁ z₂ => by push_cast; ring }, by
        have hmul : (g : ℤ) * (v : ℤ) = (b : ℤ) := by exact_mod_cast hv_mul
        have hrew : -s * (v : ℤ) * (g : ℤ) = (b : ℤ) * (-s) := by
          calc
            -s * (v : ℤ) * (g : ℤ) = ((g : ℤ) * (v : ℤ)) * (-s) := by ring
            _ = (b : ℤ) * (-s) := by rw [hmul]
        change ((-s * (v : ℤ) * (g : ℤ) : ℤ) : ZMod b) = 0
        rw [hrew]
        simp⟩
  let castA : ZMod (Nat.lcm a b) →+ ZMod a := (ZMod.castHom (Nat.dvd_lcm_left a b) (ZMod a)).toAddMonoidHom
  let castB : ZMod (Nat.lcm a b) →+ ZMod b := (ZMod.castHom (Nat.dvd_lcm_right a b) (ZMod b)).toAddMonoidHom
  let φ : ZMod g × ZMod (Nat.lcm a b) →+ ZMod a × ZMod b :=
    { toFun := fun p => (liftA p.1 + castA p.2, liftB p.1 + castB p.2)
      map_zero' := by simp
      map_add' := fun p q => by ext <;> simp [map_add] <;> ring }
  have hbij : Function.Bijective φ := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rw [injective_iff_map_eq_zero]
      rintro ⟨x, y⟩ hxy
      have h1 : liftA x + castA y = 0 := congrArg Prod.fst hxy
      have h2 : liftB x + castB y = 0 := congrArg Prod.snd hxy
      -- Reduce both equations modulo `g`
      let redA : ZMod a →+ ZMod g := (ZMod.castHom (Nat.gcd_dvd_left a b) (ZMod g)).toAddMonoidHom
      let redB : ZMod b →+ ZMod g := (ZMod.castHom (Nat.gcd_dvd_right a b) (ZMod g)).toAddMonoidHom
      have hredA_cast : redA (castA y) = (ZMod.castHom (dvd_trans (Nat.gcd_dvd_left a b) (Nat.dvd_lcm_left a b)) (ZMod g)) y := by
        obtain ⟨k, rfl⟩ := ZMod.intCast_surjective y
        simp [redA, castA]
      have hredB_cast : redB (castB y) = (ZMod.castHom (dvd_trans (Nat.gcd_dvd_left a b) (Nat.dvd_lcm_left a b)) (ZMod g)) y := by
        obtain ⟨k, rfl⟩ := ZMod.intCast_surjective y
        simp [redB, castB]
      have hx0 : x = 0 := by
        obtain ⟨kx, rfl⟩ := ZMod.intCast_surjective x
        have he1 := congrArg redA h1
        have he2 := congrArg redB h2
        simp only [map_add, map_zero, hredA_cast, hredB_cast] at he1 he2
        have hsub : redA (liftA (kx : ZMod g)) - redB (liftB (kx : ZMod g)) = 0 := by
          have := congrArg₂ (· - ·) he1 he2
          simpa using this
        have hvalA : redA (liftA (kx : ZMod g)) = ((r * (u : ℤ) * kx : ℤ) : ZMod g) := by
          have hl : liftA (kx : ZMod g) = ((r * (u : ℤ) * kx : ℤ) : ZMod a) := by
            dsimp [liftA]
            rw [ZMod.lift_coe]
            rfl
          rw [hl]
          exact map_intCast (ZMod.castHom (Nat.gcd_dvd_left a b) (ZMod g)) (r * (u : ℤ) * kx)
        have hvalB : redB (liftB (kx : ZMod g)) = ((-s * (v : ℤ) * kx : ℤ) : ZMod g) := by
          have hl : liftB (kx : ZMod g) = ((-s * (v : ℤ) * kx : ℤ) : ZMod b) := by
            dsimp [liftB]
            rw [ZMod.lift_coe]
            rfl
          rw [hl]
          exact map_intCast (ZMod.castHom (Nat.gcd_dvd_right a b) (ZMod g)) (-s * (v : ℤ) * kx)
        rw [hvalA, hvalB] at hsub
        have hcombine : ((r * (u : ℤ) * kx : ℤ) : ZMod g) - ((-s * (v : ℤ) * kx : ℤ) : ZMod g) =
            (kx : ZMod g) := by
          rw [← Int.cast_sub]
          have h1z : r * (u : ℤ) * kx - -s * (v : ℤ) * kx = kx := by
            calc
              r * (u : ℤ) * kx - -s * (v : ℤ) * kx = ((u : ℤ) * r + (v : ℤ) * s) * kx := by ring
              _ = 1 * kx := by rw [← hbez]
              _ = kx := one_mul kx
          rw [h1z]
        rwa [hcombine] at hsub
      subst hx0
      simp only [map_zero, zero_add] at h1 h2
      have hy0 : y = 0 := by
        obtain ⟨ky, rfl⟩ := ZMod.intCast_surjective y
        simp only [castA, castB, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass,
          map_intCast] at h1 h2
        have ha_dvd : (a : ℤ) ∣ ky := (ZMod.intCast_zmod_eq_zero_iff_dvd ky a).mp h1
        have hb_dvd : (b : ℤ) ∣ ky := (ZMod.intCast_zmod_eq_zero_iff_dvd ky b).mp h2
        have hlcm_dvd : ((Nat.lcm a b : ℕ) : ℤ) ∣ ky := by
          rw [← Int.natAbs_dvd_natAbs] at ha_dvd hb_dvd ⊢
          exact Nat.lcm_dvd ha_dvd hb_dvd
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd ky (Nat.lcm a b)).mpr hlcm_dvd
      subst hy0
      rfl
    · simp only [Fintype.card_prod, ZMod.card, g]
      exact Nat.gcd_mul_lcm a b
  exact AddEquiv.ofBijective φ hbij

/-! ## 2. Invariant-factor sorting and finite abelian structure theorem -/

/-- Transport along a modulus equality `a = b` as an additive equivalence `ZMod a ≃+ ZMod b`. -/
private def zmodCastEquiv {a b : ℕ} (h : a = b) : ZMod a ≃+ ZMod b :=
  h ▸ AddEquiv.refl (ZMod a)

private theorem zmodCastEquiv_trans {a b c : ℕ} (h1 : a = b) (h2 : b = c) (x : ZMod a) :
    zmodCastEquiv h2 (zmodCastEquiv h1 x) = zmodCastEquiv (h1.trans h2) x := by
  subst h1; subst h2; rfl

private theorem zmodCastEquiv_refl {a : ℕ} (x : ZMod a) : zmodCastEquiv rfl x = x := rfl

private theorem zmodCastEquiv_eq_of_eq {ι : Type*} {n : ι → ℕ} {i j : ι}
    (hij : i = j) (h : n i = n j) (f : ∀ k, ZMod (n k)) :
    zmodCastEquiv h (f i) = f j := by
  subst hij; rfl

/-- Swap coordinates `i` and `j` via `gcdLcmEquiv` in a finite product of cyclic groups. -/
private theorem pi_zmod_comparator_step {n : ℕ} (d : Fin n → ℕ) (hd : ∀ k, 0 < d k)
    (i j : Fin n) (hij : i ≠ j) :
    let d' : Fin n → ℕ := fun k =>
      if k = i then Nat.gcd (d i) (d j) else if k = j then Nat.lcm (d i) (d j) else d k
    (∀ k, 0 < d' k) ∧
    Nonempty (((k : Fin n) → ZMod (d k)) ≃+ ((k : Fin n) → ZMod (d' k))) := by
  dsimp only
  set d' : Fin n → ℕ := fun k =>
    if k = i then Nat.gcd (d i) (d j) else if k = j then Nat.lcm (d i) (d j) else d k
  have hd' : ∀ k, 0 < d' k := by
    intro k
    dsimp [d']
    split_ifs
    · exact Nat.gcd_pos_of_pos_left _ (hd i)
    · exact Nat.lcm_pos (hd i) (hd j)
    · exact hd k
  refine ⟨hd', ?_⟩
  let eqIJ := (gcdLcmEquiv (hd i) (hd j)).symm
  have hdi : Nat.gcd (d i) (d j) = d' i := by simp [d']
  have hdj : Nat.lcm (d i) (d j) = d' j := by simp [d', hij.symm]
  have hdk : ∀ k, k ≠ i → k ≠ j → d k = d' k := fun k h1 h2 => by simp [d', h1, h2]
  refine ⟨{
    toFun := fun x k =>
      if hki : k = i then
        zmodCastEquiv (hdi.trans (congrArg d' hki.symm)) (eqIJ (x i, x j)).1
      else if hkj : k = j then
        zmodCastEquiv (hdj.trans (congrArg d' hkj.symm)) (eqIJ (x i, x j)).2
      else
        zmodCastEquiv (hdk k hki hkj) (x k)
    invFun := fun y k =>
      if hki : k = i then
        zmodCastEquiv (congrArg d hki.symm)
          (eqIJ.symm (zmodCastEquiv hdi.symm (y i), zmodCastEquiv hdj.symm (y j))).1
      else if hkj : k = j then
        zmodCastEquiv (congrArg d hkj.symm)
          (eqIJ.symm (zmodCastEquiv hdi.symm (y i), zmodCastEquiv hdj.symm (y j))).2
      else
        zmodCastEquiv (hdk k hki hkj).symm (y k)
    left_inv := fun x => by
      funext k
      have hfst : zmodCastEquiv hdi.symm (zmodCastEquiv hdi (eqIJ (x i, x j)).1) =
          (eqIJ (x i, x j)).1 := by
        rw [zmodCastEquiv_trans, zmodCastEquiv_refl]
      have hsnd : zmodCastEquiv hdj.symm (zmodCastEquiv hdj (eqIJ (x i, x j)).2) =
          (eqIJ (x i, x j)).2 := by
        rw [zmodCastEquiv_trans, zmodCastEquiv_refl]
      by_cases hki : k = i
      · subst hki
        simp only [↓reduceDIte, hij.symm, hfst, hsnd, Prod.mk.eta, eqIJ.symm_apply_apply,
          zmodCastEquiv_refl]
      · by_cases hkj : k = j
        · subst hkj
          simp only [hki, ↓reduceDIte, hfst, hsnd, Prod.mk.eta, eqIJ.symm_apply_apply,
            zmodCastEquiv_refl]
        · simp only [hki, hkj, ↓reduceDIte, zmodCastEquiv_trans, zmodCastEquiv_refl]
    right_inv := fun y => by
      funext k
      have hpair :
          eqIJ ((eqIJ.symm (zmodCastEquiv hdi.symm (y i), zmodCastEquiv hdj.symm (y j))).1,
            (eqIJ.symm (zmodCastEquiv hdi.symm (y i), zmodCastEquiv hdj.symm (y j))).2) =
          (zmodCastEquiv hdi.symm (y i), zmodCastEquiv hdj.symm (y j)) := by
        rw [Prod.mk.eta, eqIJ.apply_symm_apply]
      by_cases hki : k = i
      · subst hki
        simp only [↓reduceDIte, hij.symm, zmodCastEquiv_refl, hpair, zmodCastEquiv_trans]
      · by_cases hkj : k = j
        · subst hkj
          simp only [hki, ↓reduceDIte, zmodCastEquiv_refl, hpair, zmodCastEquiv_trans]
        · simp only [hki, hkj, ↓reduceDIte, zmodCastEquiv_trans, zmodCastEquiv_refl]
    map_add' := fun x y => by
      funext k
      have hadd := map_add eqIJ (x i, x j) (y i, y j)
      by_cases hki : k = i
      · subst hki
        simp only [Pi.add_apply, ↓reduceDIte]
        rw [show (x k + y k, x j + y j) = (x k, x j) + (y k, y j) from rfl, hadd]
        exact map_add (zmodCastEquiv _) _ _
      · by_cases hkj : k = j
        · subst hkj
          simp only [Pi.add_apply, hki, ↓reduceDIte]
          rw [show (x i + y i, x k + y k) = (x i, x k) + (y i, y k) from rfl, hadd]
          exact map_add (zmodCastEquiv _) _ _
        · simp only [Pi.add_apply, hki, hkj, ↓reduceDIte]
          exact map_add (zmodCastEquiv _) _ _ }⟩

/-- Sort any finite cyclic-modulus tuple into a divisibility chain `m 0 ∣ m 1 ∣ ...` with `1 ≤ m i`. -/
private theorem sort_cyclic_chain :
    ∀ (n : ℕ) (d : Fin n → ℕ), (∀ k, 0 < d k) →
      ∃ m : Fin n → ℕ,
        (∀ k, 0 < m k) ∧
        (∀ i j : Fin n, i ≤ j → m i ∣ m j) ∧
        (∀ M : ℕ, (∀ k, d k ∣ M) → ∀ k, m k ∣ M) ∧
        Nonempty (((k : Fin n) → ZMod (d k)) ≃+ ((k : Fin n) → ZMod (m k))) := by
  intro n
  induction n with
  | zero =>
    intro d hd
    exact ⟨d, hd, fun i => Fin.elim0 i, fun _ _ i => Fin.elim0 i, ⟨AddEquiv.refl _⟩⟩
  | succ r ih =>
    intro d hd
    have hpull_with_ub :
        ∃ d' : Fin (r + 1) → ℕ,
          (∀ k, 0 < d' k) ∧
          (∀ k : Fin (r + 1), d' k ∣ d' (Fin.last r)) ∧
          (∀ M : ℕ, (∀ k, d k ∣ M) → ∀ k, d' k ∣ M) ∧
          Nonempty (((k : Fin (r + 1)) → ZMod (d k)) ≃+ ((k : Fin (r + 1)) → ZMod (d' k))) := by
      have hiter : ∀ (t : ℕ), t ≤ r →
          ∃ d' : Fin (r + 1) → ℕ,
            (∀ k, 0 < d' k) ∧
            (∀ k : Fin (r + 1), k.val < t → d' k ∣ d' (Fin.last r)) ∧
            (∀ M : ℕ, (∀ k, d k ∣ M) → ∀ k, d' k ∣ M) ∧
            Nonempty (((k : Fin (r + 1)) → ZMod (d k)) ≃+ ((k : Fin (r + 1)) → ZMod (d' k))) := by
        intro t ht
        induction t with
        | zero => exact ⟨d, hd, fun _ h => by omega, fun _ hM => hM, ⟨AddEquiv.refl _⟩⟩
        | succ t iht =>
          obtain ⟨d₁, hd₁, hdvd₁, hub₁, ⟨e₁⟩⟩ := iht (by omega)
          let i : Fin (r + 1) := ⟨t, by omega⟩
          have hij : i ≠ Fin.last r := by
            intro h; have := congrArg Fin.val h; dsimp [i] at this; omega
          obtain ⟨hd₂, ⟨e₂⟩⟩ := pi_zmod_comparator_step d₁ hd₁ i (Fin.last r) hij
          refine ⟨_, hd₂, ?_, ?_, ⟨e₁.trans e₂⟩⟩
          · intro k hk
            by_cases hki : k = i
            · subst hki
              simp only [↓reduceIte, hij.symm]
              exact dvd_trans (Nat.gcd_dvd_left _ _) (Nat.dvd_lcm_left _ _)
            · have hklt : k.val < t := by
                have : k.val ≠ t := fun h => hki (Fin.ext h)
                omega
              have hklast : k ≠ Fin.last r := by
                intro h; rw [h] at hk; simp at hk; omega
              simp only [hki, hklast, hij.symm, ↓reduceIte]
              exact dvd_trans (hdvd₁ k hklt) (Nat.dvd_lcm_right _ _)
          · intro M hM k
            have hM₁ := hub₁ M hM
            split_ifs
            · exact dvd_trans (Nat.gcd_dvd_left _ _) (hM₁ i)
            · exact Nat.lcm_dvd (hM₁ i) (hM₁ (Fin.last r))
            · exact hM₁ k
      obtain ⟨d', hd', hdvd, hub, he⟩ := hiter r le_rfl
      refine ⟨d', hd', ?_, hub, he⟩
      intro k
      by_cases hk : k = Fin.last r
      · subst hk; exact dvd_rfl
      · exact hdvd k (by have := k.isLt; have : k.val ≠ r := fun h => hk (Fin.ext h); omega)
    obtain ⟨d₁, hd₁, hdvd_last, hub₁, ⟨e₁⟩⟩ := hpull_with_ub
    let dInit : Fin r → ℕ := fun i => d₁ i.castSucc
    obtain ⟨mInit, hmInit_pos, hmInit_chain, hmInit_ub, ⟨eInit⟩⟩ :=
      ih dInit (fun i => hd₁ i.castSucc)
    let m : Fin (r + 1) → ℕ := Fin.snoc mInit (d₁ (Fin.last r))
    have hm_pos : ∀ k, 0 < m k := by
      refine Fin.lastCases ?_ (fun i => ?_)
      · simpa [m] using hd₁ (Fin.last r)
      · simpa [m] using hmInit_pos i
    have hm_dvd_last : ∀ i : Fin r, mInit i ∣ d₁ (Fin.last r) :=
      hmInit_ub (d₁ (Fin.last r)) (fun i => hdvd_last i.castSucc)
    have hm_chain : ∀ i j : Fin (r + 1), i ≤ j → m i ∣ m j := by
      intro i
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · intro j
        refine Fin.lastCases (fun _ => dvd_rfl) (fun j' h => ?_) j
        exfalso; have := j'.isLt; simp [Fin.le_def] at h; omega
      · intro j
        refine Fin.lastCases ?_ (fun j' h => ?_) j
        · intro _; simpa [m] using hm_dvd_last i'
        · simp only [m, Fin.snoc_castSucc]
          exact hmInit_chain i' j' (Fin.castSucc_le_castSucc_iff.mp h)
    have hm_ub : ∀ M : ℕ, (∀ k, d k ∣ M) → ∀ k, m k ∣ M := by
      intro M hM
      have hM₁ := hub₁ M hM
      refine Fin.lastCases ?_ (fun i => ?_)
      · simpa [m] using hM₁ (Fin.last r)
      · simpa [m] using hmInit_ub M (fun j => hM₁ j.castSucc) i
    let eSplit1 : ((k : Fin (r + 1)) → ZMod (d₁ k)) ≃+
        ((i : Fin r) → ZMod (dInit i)) × ZMod (d₁ (Fin.last r)) :=
      { toFun := fun x => (fun i => x i.castSucc, x (Fin.last r))
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := fun x => by
          funext k; refine Fin.lastCases ?_ (fun i => ?_) k <;> simp
        right_inv := fun ⟨a, b⟩ => by ext i <;> simp
        map_add' := fun _ _ => rfl }
    have hm_last : d₁ (Fin.last r) = m (Fin.last r) := by simp [m]
    have hm_cast : ∀ i : Fin r, mInit i = m i.castSucc := fun i => by simp [m]
    let eSplit2 : ((i : Fin r) → ZMod (mInit i)) × ZMod (d₁ (Fin.last r)) ≃+
        ((k : Fin (r + 1)) → ZMod (m k)) :=
      { toFun := fun p k => Fin.lastCases (zmodCastEquiv hm_last p.2)
          (fun i => zmodCastEquiv (hm_cast i) (p.1 i)) k
        invFun := fun x => (fun i => zmodCastEquiv (hm_cast i).symm (x i.castSucc),
          zmodCastEquiv hm_last.symm (x (Fin.last r)))
        left_inv := fun ⟨a, b⟩ => by
          refine Prod.ext ?_ ?_
          · funext i
            simp only [Fin.lastCases_castSucc, zmodCastEquiv_trans, zmodCastEquiv_refl]
          · simp only [Fin.lastCases_last, zmodCastEquiv_trans, zmodCastEquiv_refl]
        right_inv := fun x => by
          funext k
          refine Fin.lastCases ?_ (fun i => ?_) k
          · simp only [Fin.lastCases_last, zmodCastEquiv_trans, zmodCastEquiv_refl]
          · simp only [Fin.lastCases_castSucc, zmodCastEquiv_trans, zmodCastEquiv_refl]
        map_add' := fun p q => by
          funext k
          refine Fin.lastCases ?_ (fun i => ?_) k
          · simp only [Fin.lastCases_last, Pi.add_apply, Prod.snd_add, map_add]
          · simp only [Fin.lastCases_castSucc, Pi.add_apply, Prod.fst_add, map_add] }
    exact ⟨m, hm_pos, hm_chain, hm_ub, ⟨e₁.trans (eSplit1.trans ((eInit.prodCongr (AddEquiv.refl _)).trans eSplit2))⟩⟩

/-- **Invariant-Factor Structure Theorem**: every finite abelian group `H` is isomorphic to
    `Π i : Fin k, ZMod (m i)` with `2 ≤ m i` and `m i ∣ m j` for `i ≤ j`. -/
theorem exists_invariant_factor_equiv (H : Type*) [AddCommGroup H] [Fintype H] :
    ∃ (k : ℕ) (m : Fin k → ℕ),
      (∀ i, 2 ≤ m i) ∧
      (∀ i j : Fin k, i ≤ j → m i ∣ m j) ∧
      Nonempty (H ≃+ ((i : Fin k) → ZMod (m i))) := by
  classical
  obtain ⟨ι, hι, n, hn, ⟨eDS⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' H
  let _ : Fintype ι := hι
  set r := Fintype.card ι
  let eFin : ι ≃ Fin r := Fintype.equivFin ι
  let d : Fin r → ℕ := fun i => n (eFin.symm i)
  have hd : ∀ i, 0 < d i := fun i => by dsimp [d]; have := hn (eFin.symm i); omega
  have hd_eq : ∀ i : ι, d (eFin i) = n i := fun i => by simp [d]
  let φPi : (⨁ i : ι, ZMod (n i)) →+ ((j : Fin r) → ZMod (d j)) :=
    { toFun := fun f j => f (eFin.symm j)
      map_zero' := by funext j; simp
      map_add' := fun x y => by funext j; simp }
  have hφPi_bij : Function.Bijective φPi := by
    refine ⟨?_, ?_⟩
    · intro f g h
      ext i
      have hi : f (eFin.symm (eFin i)) = g (eFin.symm (eFin i)) := congrFun h (eFin i)
      rwa [eFin.symm_apply_apply] at hi
    · intro g
      refine ⟨∑ i : ι, DirectSum.of (fun t => ZMod (n t)) i (zmodCastEquiv (hd_eq i) (g (eFin i))), ?_⟩
      funext j
      change (∑ i : ι, DirectSum.of (fun t => ZMod (n t)) i
          (zmodCastEquiv (hd_eq i) (g (eFin i)))) (eFin.symm j) = g j
      rw [DFinsupp.finsetSum_apply, Finset.sum_eq_single (eFin.symm j)]
      · rw [DirectSum.of_eq_same]
        exact zmodCastEquiv_eq_of_eq (n := d) (eFin.apply_symm_apply j) (hd_eq (eFin.symm j)) g
      · intro i _ hne
        change (DFinsupp.single i (zmodCastEquiv (hd_eq i) (g (eFin i))) : ⨁ t : ι, ZMod (n t))
          (eFin.symm j) = 0
        simp [DFinsupp.single_apply, hne]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
  let ePi : (⨁ i : ι, ZMod (n i)) ≃+ ((j : Fin r) → ZMod (d j)) := AddEquiv.ofBijective φPi hφPi_bij
  obtain ⟨m₀, hm₀_pos, hm₀_chain, _, ⟨eChain⟩⟩ := sort_cyclic_chain r d hd
  let bigIdx := (Finset.univ : Finset (Fin r)).filter (fun i => 2 ≤ m₀ i)
  let eOrd : Fin bigIdx.card ≃o {i : Fin r // i ∈ bigIdx} := bigIdx.orderIsoOfFin rfl
  let m : Fin bigIdx.card → ℕ := fun j => m₀ (eOrd j).1
  have hm2 : ∀ j, 2 ≤ m j := fun j => (Finset.mem_filter.mp (eOrd j).2).2
  have hm_chain : ∀ j₁ j₂ : Fin bigIdx.card, j₁ ≤ j₂ → m j₁ ∣ m j₂ := by
    intro j₁ j₂ hle
    exact hm₀_chain (eOrd j₁).1 (eOrd j₂).1 (eOrd.monotone hle)
  have hm_inv : ∀ (i : Fin r) (hi : i ∈ bigIdx), m (eOrd.symm ⟨i, hi⟩) = m₀ i := fun i hi => by
    dsimp [m]; simp
  let eDrop : ((i : Fin r) → ZMod (m₀ i)) ≃+ ((j : Fin bigIdx.card) → ZMod (m j)) :=
    { toFun := fun x j => x (eOrd j).1
      invFun := fun y i =>
        if hi : i ∈ bigIdx then zmodCastEquiv (hm_inv i hi) (y (eOrd.symm ⟨i, hi⟩))
        else 0
      left_inv := fun x => by
        funext i
        by_cases hi : i ∈ bigIdx
        · simp only [hi, ↓reduceDIte]
          have heq : (eOrd (eOrd.symm ⟨i, hi⟩)).1 = i := by simp
          exact zmodCastEquiv_eq_of_eq (n := m₀) heq (hm_inv i hi) x
        · simp only [hi, ↓reduceDIte]
          have hlt : m₀ i = 1 := by
            have h1 := hm₀_pos i
            simp only [bigIdx, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi
            omega
          have hsub : Subsingleton (ZMod (m₀ i)) := by rw [hlt]; infer_instance
          exact Subsingleton.elim _ _
      right_inv := fun y => by
        funext j
        have hi : (eOrd j).1 ∈ bigIdx := (eOrd j).2
        simp only [hi, ↓reduceDIte]
        exact zmodCastEquiv_eq_of_eq (n := m) (eOrd.symm_apply_apply j) (hm_inv (eOrd j).1 hi) y
      map_add' := fun _ _ => rfl }
  exact ⟨bigIdx.card, m, hm2, hm_chain, ⟨eDS.trans (ePi.trans (eChain.trans eDrop))⟩⟩

/-! ## 3. Centered integer representation of characters on cyclic products -/

/-- Centered integer representative of `u : ZMod m` in `(-m/2, m/2]`. -/
def centeredInt {m : ℕ} (u : ZMod m) : ℤ :=
  if 2 * u.val ≤ m then (u.val : ℤ) else (u.val : ℤ) - (m : ℤ)

theorem centeredInt_bounds {m : ℕ} [NeZero m] (u : ZMod m) :
    -(m : ℤ) < 2 * centeredInt u ∧ 2 * centeredInt u ≤ (m : ℤ) := by
  have hlt : u.val < m := ZMod.val_lt u
  unfold centeredInt
  split_ifs with h <;> omega

theorem centeredInt_abs_div_le_half {m : ℕ} [NeZero m] (u : ZMod m) :
    |(centeredInt u : ℝ) / (m : ℝ)| ≤ 1 / 2 := by
  have hm : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  have ⟨h1, h2⟩ := centeredInt_bounds u
  have h1R : -(m : ℝ) < 2 * (centeredInt u : ℝ) := by exact_mod_cast h1
  have h2R : 2 * (centeredInt u : ℝ) ≤ (m : ℝ) := by exact_mod_cast h2
  rw [abs_div, abs_of_pos hm, div_le_iff₀ hm, abs_le]
  constructor <;> linarith

theorem centeredInt_eq_zero_iff {m : ℕ} [NeZero m] (u : ZMod m) :
    centeredInt u = 0 ↔ u = 0 := by
  have hlt : u.val < m := ZMod.val_lt u
  unfold centeredInt
  split_ifs with h
  · constructor
    · intro h0
      have hv : u.val = 0 := by omega
      exact (ZMod.val_eq_zero u).mp hv
    · rintro rfl; simp
  · constructor
    · intro h0; omega
    · rintro rfl; simp at h

/-- If `exp(2πi x) = 1` for `x : ℝ`, then `x = ⌊x + 1/2⌋`. -/
private theorem eq_nearest_int_of_exp_two_pi_mul_I_eq_one {x : ℝ}
    (h : Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) = 1) :
    x = ((⌊x + 1 / 2⌋ : ℤ) : ℝ) := by
  have hnorm : ‖(1 : ℂ) + Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))‖ = 2 := by
    rw [h]; norm_num
  have hcos : Real.cos (Real.pi * phaseDist x) = 1 := by
    have hn := norm_one_add_exp_two_pi_mul_I x
    rw [hnorm] at hn
    linarith
  have hpd0 : phaseDist x = 0 := by
    by_contra hne
    have hpos : 0 < phaseDist x := lt_of_le_of_ne (phaseDist_nonneg x) (Ne.symm hne)
    have hlt : Real.cos (Real.pi * phaseDist x) < Real.cos 0 :=
      Real.strictAntiOn_cos
        ⟨le_refl 0, le_of_lt Real.pi_pos⟩
        ⟨mul_nonneg (le_of_lt Real.pi_pos) (phaseDist_nonneg x),
          by nlinarith [phaseDist_le_half x, Real.pi_pos]⟩
        (mul_pos Real.pi_pos hpos)
    rw [Real.cos_zero, hcos] at hlt
    exact lt_irrefl 1 hlt
  unfold phaseDist at hpd0
  exact sub_eq_zero.mp (abs_eq_zero.mp hpd0)

/-- Every complex character `χ` of `Π i : Fin k, ZMod (m i)` (`m i ≥ 2`) is given by a tuple
    of centered integers `c i ∈ (-m i / 2, m i / 2]` such that
    `χ g = exp(2πi ∑ i, (c i / m i) * g i)`, with `χ ≠ 1 ↔ ∃ i, c i ≠ 0`. -/
theorem exists_centered_char_coords {k : ℕ} {m : Fin k → ℕ} (hm : ∀ i, 2 ≤ m i)
    (χ : AddChar ((i : Fin k) → ZMod (m i)) ℂ) :
    ∃ c : Fin k → ℤ,
      (∀ i, -(m i : ℤ) < 2 * c i ∧ 2 * c i ≤ (m i : ℤ)) ∧
      (χ ≠ 1 ↔ ∃ i, c i ≠ 0) ∧
      ∀ g : (i : Fin k) → ZMod (m i),
        χ g = Complex.exp (2 * Real.pi * Complex.I *
          ∑ i : Fin k, ((c i : ℝ) / (m i : ℝ)) * ((g i).val : ℝ)) := by
  have : ∀ i, NeZero (m i) := fun i => ⟨by have := hm i; omega⟩
  let χ_i (i : Fin k) : AddChar (ZMod (m i)) ℂ :=
    χ.compAddMonoidHom (AddMonoidHom.single (fun j => ZMod (m j)) i)
  let θ (i : Fin k) : ℝ := Complex.arg (χ_i i 1) / (2 * Real.pi)
  let c (i : Fin k) : ℤ := ⌊(m i : ℝ) * θ i + 1 / 2⌋
  have hθ_eq : ∀ i : Fin k, θ i = (c i : ℝ) / (m i : ℝ) := by
    intro i
    have hmi_pos : (0 : ℝ) < (m i : ℝ) := by have := hm i; positivity
    have hpol : χ_i i 1 = Complex.exp (2 * Real.pi * Complex.I * (θ i : ℂ)) := by
      have h := Complex.norm_mul_exp_arg_mul_I (χ_i i 1)
      rw [addChar_norm_eq_one (χ_i i) 1, Complex.ofReal_one, one_mul] at h
      rw [← h]
      congr 1
      dsimp [θ]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      push_cast; field_simp [hpi]
    have hpow1 : (χ_i i 1) ^ (m i) = 1 := by
      rw [← AddChar.map_nsmul_eq_pow]
      have h0 : m i • (1 : ZMod (m i)) = 0 := by simp
      rw [h0, AddChar.map_zero_eq_one]
    have hexp1 : Complex.exp (2 * Real.pi * Complex.I * (((m i : ℝ) * θ i : ℝ) : ℂ)) = 1 := by
      rw [← hpow1, hpol, ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    have hround := eq_nearest_int_of_exp_two_pi_mul_I_eq_one hexp1
    change (m i : ℝ) * θ i = (c i : ℝ) at hround
    rw [eq_div_iff (ne_of_gt hmi_pos), mul_comm]
    exact hround
  have hc_bounds : ∀ i : Fin k, -(m i : ℤ) < 2 * c i ∧ 2 * c i ≤ (m i : ℤ) := by
    intro i
    have hmi_pos : (0 : ℝ) < (m i : ℝ) := by have := hm i; positivity
    have harg_lo : -Real.pi < Complex.arg (χ_i i 1) := Complex.neg_pi_lt_arg _
    have harg_hi : Complex.arg (χ_i i 1) ≤ Real.pi := Complex.arg_le_pi _
    have hθ_lo : -(1 / 2 : ℝ) < θ i := by
      dsimp [θ]; rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)]; linarith
    have hθ_hi : θ i ≤ 1 / 2 := by
      dsimp [θ]; rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)]; linarith
    have hc_eq : (c i : ℝ) = (m i : ℝ) * θ i := by
      rw [hθ_eq i]; field_simp [ne_of_gt hmi_pos]
    have hloR : -(m i : ℝ) < 2 * (c i : ℝ) := by nlinarith
    have hhiR : 2 * (c i : ℝ) ≤ (m i : ℝ) := by nlinarith
    exact ⟨by exact_mod_cast hloR, by exact_mod_cast hhiR⟩
  have hchar_i : ∀ (i : Fin k) (z : ZMod (m i)),
      χ_i i z = Complex.exp (2 * Real.pi * Complex.I * (((c i : ℝ) / (m i : ℝ)) * (z.val : ℝ))) := by
    intro i z
    have hpol : χ_i i 1 = Complex.exp (2 * Real.pi * Complex.I * (((c i : ℝ) / (m i : ℝ) : ℝ) : ℂ)) := by
      rw [← hθ_eq i]
      have h := Complex.norm_mul_exp_arg_mul_I (χ_i i 1)
      rw [addChar_norm_eq_one (χ_i i) 1, Complex.ofReal_one, one_mul] at h
      rw [← h]
      congr 1; dsimp [θ]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      push_cast; field_simp [hpi]
    have hz : z = z.val • (1 : ZMod (m i)) := by simp
    conv_lhs => rw [hz]
    rw [AddChar.map_nsmul_eq_pow, hpol, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have hmap_sum : ∀ (s : Finset (Fin k)) (f : Fin k → ((j : Fin k) → ZMod (m j))),
      χ (∑ i ∈ s, f i) = ∏ i ∈ s, χ (f i) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]
  have hprod : ∀ g : (i : Fin k) → ZMod (m i),
      χ g = Complex.exp (2 * Real.pi * Complex.I *
        ∑ i : Fin k, ((c i : ℝ) / (m i : ℝ)) * ((g i).val : ℝ)) := by
    intro g
    have hg_sum : g = ∑ i : Fin k, Pi.single i (g i) := by
      funext j; simp
    conv_lhs => rw [hg_sum]
    rw [hmap_sum]
    have hterm : ∀ i : Fin k, χ (Pi.single i (g i)) =
        Complex.exp (2 * Real.pi * Complex.I * (((c i : ℝ) / (m i : ℝ)) * ((g i).val : ℝ))) :=
      fun i => hchar_i i (g i)
    simp_rw [hterm, ← Complex.exp_sum, ← Finset.mul_sum]
    push_cast; rfl
  refine ⟨c, hc_bounds, ?_, hprod⟩
  constructor
  · intro hne
    by_contra hall
    push Not at hall
    apply hne
    ext g
    rw [hprod g]
    simp [hall]
  · rintro ⟨i, hci⟩ h1
    have hχi1 : χ_i i 1 = 1 := by
      dsimp [χ_i]
      have hval := congrArg (fun f : AddChar ((j : Fin k) → ZMod (m j)) ℂ => f (Pi.single i 1)) h1
      simpa using hval
    have h1val : (1 : ZMod (m i)).val = 1 :=
      (ZMod.val_one_eq_one_mod (m i)).trans (Nat.mod_eq_of_lt (by have := hm i; omega))
    have hexp1 : Complex.exp (2 * Real.pi * Complex.I * (((c i : ℝ) / (m i : ℝ) : ℝ) : ℂ)) = 1 := by
      have h := hchar_i i 1
      rw [hχi1, h1val] at h
      simpa using h.symm
    have hround := eq_nearest_int_of_exp_two_pi_mul_I_eq_one hexp1
    set q : ℤ := ⌊(c i : ℝ) / (m i : ℝ) + 1 / 2⌋
    have hmi_pos : (0 : ℝ) < (m i : ℝ) := by have := hm i; positivity
    have hcm : (c i : ℝ) = (q : ℝ) * (m i : ℝ) := by
      rw [div_eq_iff (ne_of_gt hmi_pos)] at hround; exact hround
    have hcmZ : c i = q * (m i : ℤ) := by exact_mod_cast hcm
    have ⟨hlo, hhi⟩ := hc_bounds i
    rw [hcmZ] at hlo hhi
    have hq0 : q = 0 := by nlinarith [hm i]
    rw [hq0, zero_mul] at hcmZ
    exact hci hcmZ

/-! ## 4. Generating-set corollary and logarithmic lower bound (`README.md`) -/

/-- Every proper subgroup of a finite abelian group is annihilated by a nontrivial character. -/
theorem exists_nontrivial_char_of_proper_subgroup {H : Type*} [AddCommGroup H] [Fintype H]
    (K : AddSubgroup H) (hK : K ≠ ⊤) :
    ∃ χ : AddChar H ℂ, χ ≠ 1 ∧ ∀ x ∈ K, χ x = 1 := by
  classical
  have hcard_gt : 1 < Fintype.card (H ⧸ K) := by
    have hex : ∃ x : H, x ∉ K := by
      by_contra hall
      push Not at hall
      apply hK
      ext x; simp [hall x]
    rcases hex with ⟨x, hx⟩
    have hne : (QuotientAddGroup.mk x : H ⧸ K) ≠ 0 := by
      intro h0
      exact hx ((QuotientAddGroup.eq_zero_iff x).mp h0)
    exact Fintype.one_lt_card_iff.mpr ⟨QuotientAddGroup.mk x, 0, hne⟩
  have hchar_gt : 1 < Fintype.card (AddChar (H ⧸ K) ℂ) := by
    rwa [AddChar.card_eq]
  obtain ⟨ψ, hψ⟩ : ∃ ψ : AddChar (H ⧸ K) ℂ, ψ ≠ 1 := by
    obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp hchar_gt
    by_cases ha : a = 1
    · exact ⟨b, fun hb => hab (ha.trans hb.symm)⟩
    · exact ⟨a, ha⟩
  let χ : AddChar H ℂ := ψ.compAddMonoidHom (QuotientAddGroup.mk' K)
  refine ⟨χ, ?_, ?_⟩
  · intro hχ1
    apply hψ
    ext q
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective K q
    have := congrArg (fun f : AddChar H ℂ => f x) hχ1
    simpa [χ] using this
  · intro x hx
    have hmk : QuotientAddGroup.mk' K x = 0 := (QuotientAddGroup.eq_zero_iff x).mpr hx
    simp [χ, hmk]

/-- **Generating corollary** (`README.md`): any nonempty subset of a finite abelian group with
    bias strictly less than `1` on all nontrivial characters generates the whole group. -/
theorem generates_of_bias_lt_one {H : Type*} [AddCommGroup H] [Fintype H]
    {S : Finset H} (hS : S.Nonempty) {ρ : ℝ} (hρ : ρ < 1)
    (hbias : ∀ χ : AddChar H ℂ, χ ≠ 1 → charBias χ S ≤ ρ) :
    AddSubgroup.closure (S : Set H) = ⊤ := by
  by_contra hne
  obtain ⟨χ, hχ, hχK⟩ := exists_nontrivial_char_of_proper_subgroup (AddSubgroup.closure (S : Set H)) hne
  have hsum : ∑ s ∈ S, χ s = (S.card : ℂ) := by
    have h1 : ∀ s ∈ S, χ s = 1 := fun s hs => hχK s (AddSubgroup.subset_closure hs)
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hb : charBias χ S = 1 := by
    unfold charBias
    rw [hsum, Complex.norm_natCast]
    have hpos : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hS.card_pos)
    exact div_self hpos
  linarith [hbias χ hχ]

/-- **Matching logarithmic lower bound** (`README.md`): partition the circle into `b ≥ 4` equal
    arcs with `cos(2π/b) > ρ`. If `|H| > b^|S|` for a nonempty subset `S ⊆ H`, then some
    nontrivial character has mean real part (and hence absolute bias) strictly greater than `ρ`. -/
theorem log_lower_bound {H : Type*} [AddCommGroup H] [Fintype H]
    {S : Finset H} (hS : S.Nonempty) {ρ : ℝ} {b : ℕ} (hb : 4 ≤ b)
    (hcos : ρ < Real.cos (2 * Real.pi / (b : ℝ)))
    (hcard : b ^ S.card < Fintype.card H) :
    ∃ χ : AddChar H ℂ, χ ≠ 1 ∧
      ρ < (∑ s ∈ S, χ s).re / (S.card : ℝ) ∧
      ρ < charBias χ S := by
  classical
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  have hpi : 0 < Real.pi := Real.pi_pos
  -- Map each character `χ` to its arc index `⌊(arg(χ s) + π) / (2π / b)⌋` clamped to `Fin b`.
  let arcIdx (z : ℂ) : Fin b :=
    let t := Nat.floor ((Complex.arg z + Real.pi) * (b : ℝ) / (2 * Real.pi))
    ⟨min t (b - 1), by omega⟩
  let arcMap (χ : AddChar H ℂ) : S → Fin b := fun s => arcIdx (χ s.1)
  have hlt_card : Fintype.card (S → Fin b) < Fintype.card (AddChar H ℂ) := by
    rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, AddChar.card_eq]
    exact hcard
  obtain ⟨χ₁, χ₂, hne12, harc_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt arcMap hlt_card
  let χ : AddChar H ℂ := χ₁ * χ₂⁻¹
  have hχ_ne : χ ≠ 1 := by
    intro h1
    apply hne12
    have hmul := congrArg (· * χ₂) h1
    simpa [χ, mul_assoc] using hmul
  have hre_pt : ∀ s ∈ S, Real.cos (2 * Real.pi / (b : ℝ)) ≤ (χ s).re := by
    intro s hs
    have heq_arc : arcIdx (χ₁ s) = arcIdx (χ₂ s) := congrFun harc_eq ⟨s, hs⟩
    set θ₁ := Complex.arg (χ₁ s)
    set θ₂ := Complex.arg (χ₂ s)
    have hθ₁_lo : -Real.pi < θ₁ := Complex.neg_pi_lt_arg _
    have hθ₁_hi : θ₁ ≤ Real.pi := Complex.arg_le_pi _
    have hθ₂_lo : -Real.pi < θ₂ := Complex.neg_pi_lt_arg _
    have hθ₂_hi : θ₂ ≤ Real.pi := Complex.arg_le_pi _
    set u₁ := (θ₁ + Real.pi) * (b : ℝ) / (2 * Real.pi)
    set u₂ := (θ₂ + Real.pi) * (b : ℝ) / (2 * Real.pi)
    have hu₁_nn : 0 ≤ u₁ := div_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg b)) (by positivity)
    have hu₂_nn : 0 ≤ u₂ := div_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg b)) (by positivity)
    have hu₁_le : u₁ ≤ (b : ℝ) := by
      dsimp [u₁]; rw [div_le_iff₀ (by positivity)]; nlinarith
    have hu₂_le : u₂ ≤ (b : ℝ) := by
      dsimp [u₂]; rw [div_le_iff₀ (by positivity)]; nlinarith
    have hmin_eq : min (Nat.floor u₁) (b - 1) = min (Nat.floor u₂) (b - 1) :=
      congrArg Fin.val heq_arc
    have hdiff_u : |u₁ - u₂| ≤ 1 := by
      have hf₁ := Nat.floor_le hu₁_nn
      have hf₁' := Nat.lt_floor_add_one u₁
      have hf₂ := Nat.floor_le hu₂_nn
      have hf₂' := Nat.lt_floor_add_one u₂
      have hfl_le_b : ∀ u : ℝ, u ≤ (b : ℝ) → Nat.floor u ≤ b :=
        fun u hu => Nat.floor_le_of_le hu
      have h1b := hfl_le_b u₁ hu₁_le
      have h2b := hfl_le_b u₂ hu₂_le
      set n₁ := Nat.floor u₁
      set n₂ := Nat.floor u₂
      by_cases hn1 : n₁ ≤ b - 1 <;> by_cases hn2 : n₂ ≤ b - 1
      · have heq : n₁ = n₂ := by
          rw [min_eq_left hn1, min_eq_left hn2] at hmin_eq; exact hmin_eq
        rw [abs_le]; constructor <;> linarith [show (n₁ : ℝ) = (n₂ : ℝ) by exact_mod_cast heq]
      · have hn2_eq : n₂ = b := by omega
        have hu2_eq : u₂ = (b : ℝ) := le_antisymm hu₂_le (by rw [← hn2_eq]; exact hf₂)
        have hn1_eq : n₁ = b - 1 := by
          rw [min_eq_left hn1, min_eq_right (by omega)] at hmin_eq; exact hmin_eq
        have hn1R : (n₁ : ℝ) = (b : ℝ) - 1 := by
          rw [hn1_eq, Nat.cast_sub (show 1 ≤ b by omega), Nat.cast_one]
        rw [abs_le]; constructor <;> linarith
      · have hn1_eq : n₁ = b := by omega
        have hu1_eq : u₁ = (b : ℝ) := le_antisymm hu₁_le (by rw [← hn1_eq]; exact hf₁)
        have hn2_eq : n₂ = b - 1 := by
          rw [min_eq_right (by omega), min_eq_left hn2] at hmin_eq; exact hmin_eq.symm
        have hn2R : (n₂ : ℝ) = (b : ℝ) - 1 := by
          rw [hn2_eq, Nat.cast_sub (show 1 ≤ b by omega), Nat.cast_one]
        rw [abs_le]; constructor <;> linarith
      · have hn1_eq : n₁ = b := by omega
        have hn2_eq : n₂ = b := by omega
        have hu1_eq : u₁ = (b : ℝ) := le_antisymm hu₁_le (by rw [← hn1_eq]; exact hf₁)
        have hu2_eq : u₂ = (b : ℝ) := le_antisymm hu₂_le (by rw [← hn2_eq]; exact hf₂)
        rw [hu1_eq, hu2_eq, sub_self, abs_zero]; norm_num
    have hdiff_θ : |θ₁ - θ₂| ≤ 2 * Real.pi / (b : ℝ) := by
      have hrel : u₁ - u₂ = (θ₁ - θ₂) * (b : ℝ) / (2 * Real.pi) := by dsimp [u₁, u₂]; ring
      rw [hrel, abs_div, abs_mul, abs_of_pos hb_pos, abs_of_pos (by positivity : 0 < 2 * Real.pi),
        div_le_iff₀ (by positivity)] at hdiff_u
      rw [le_div_iff₀ hb_pos]
      linarith
    -- Write `χ₁ s = exp(i θ₁)` and `χ₂ s = exp(i θ₂)` since both have norm 1
    have hpol₁ : χ₁ s = Complex.exp (θ₁ * Complex.I) := by
      have h := Complex.norm_mul_exp_arg_mul_I (χ₁ s)
      rw [addChar_norm_eq_one χ₁ s, Complex.ofReal_one, one_mul] at h
      exact h.symm
    have hpol₂ : χ₂ s = Complex.exp (θ₂ * Complex.I) := by
      have h := Complex.norm_mul_exp_arg_mul_I (χ₂ s)
      rw [addChar_norm_eq_one χ₂ s, Complex.ofReal_one, one_mul] at h
      exact h.symm
    have hχ_eq : χ s = Complex.exp (((θ₁ - θ₂ : ℝ) : ℂ) * Complex.I) := by
      have hinv : χ₂⁻¹ s = (χ₂ s)⁻¹ := by
        have hmul : χ₂ s * χ₂⁻¹ s = 1 := by
          change χ₂ s * χ₂ (-s) = 1
          rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
        exact eq_inv_of_mul_eq_one_right hmul
      change χ₁ s * χ₂⁻¹ s = _
      rw [hinv, hpol₁, hpol₂, ← Complex.exp_neg, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [hχ_eq, Complex.exp_ofReal_mul_I_re, ← Real.cos_abs (θ₁ - θ₂)]
    have hle_pi : 2 * Real.pi / (b : ℝ) ≤ Real.pi := by
      rw [div_le_iff₀ hb_pos]
      have : (4 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
      nlinarith
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨abs_nonneg _, hdiff_θ.trans hle_pi⟩ ⟨by positivity, hle_pi⟩ hdiff_θ
  have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hre_avg : ρ < (∑ s ∈ S, χ s).re / (S.card : ℝ) := by
    rw [lt_div_iff₀ hSpos, Complex.re_sum]
    have hge : (S.card : ℝ) * Real.cos (2 * Real.pi / (b : ℝ)) ≤ ∑ s ∈ S, (χ s).re := by
      calc
        (S.card : ℝ) * Real.cos (2 * Real.pi / (b : ℝ))
            = ∑ _s ∈ S, Real.cos (2 * Real.pi / (b : ℝ)) := by simp
        _ ≤ ∑ s ∈ S, (χ s).re := Finset.sum_le_sum hre_pt
    nlinarith
  refine ⟨χ, hχ_ne, hre_avg, ?_⟩
  unfold charBias
  have hle : (∑ s ∈ S, χ s).re / (S.card : ℝ) ≤ ‖∑ s ∈ S, χ s‖ / (S.card : ℝ) :=
    div_le_div_of_nonneg_right (Complex.re_le_norm _) (le_of_lt hSpos)
  linarith

end JalanMoshkovitz
