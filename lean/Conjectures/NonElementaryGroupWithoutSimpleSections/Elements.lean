import Conjectures.NonElementaryGroupWithoutSimpleSections.Forest
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases

/-!
# Particular elements of `P`

* `tr π k` has trivial labels, acts on `I` as `π` and raises heights by `k`; `pb`, `pc`, `pt` are the elements
  `b`, `c`, `t` of the written proof.
* `iota y h` has the label `h` at `y` and trivial labels elsewhere, and it fixes all vertices that are not
  strictly below `y`.  `iota_conj` is (3.4).
* `FF e` is the action on `X` of a permutation `e` of `Ξ = {o, 1, 2}`; its only non-trivial label is `FF e`
  itself at `*`.
* `pf` is the permutation `f`, whose label at `(l, q; a_0)` is `b`, `c`, `t`, `f` for `l = 0, 1, 2, 3` and `q ≥ 0`.
-/

namespace NonElementaryGroupWithoutSimpleSections

open Equiv X

/-! ### Elements with trivial labels -/

theorem exists_tr (π : Perm Ix) (k : ℤ) : ∃ g ∈ PP, (∀ y, lab g y = 1) ∧
    ∀ i m, 0 ≤ m → g (sp i m) = sp (π i) (m + k) :=
  exists_perm (fun _ => 1) (fun _ => 0) π k fun _ _ _ => rfl

/-- The element of `P` with trivial labels that maps `(i; a_m)` to `(π i; a_{m+k})`. -/
noncomputable def tr (π : Perm Ix) (k : ℤ) : Perm X := (exists_tr π k).choose

theorem tr_mem (π : Perm Ix) (k : ℤ) : tr π k ∈ PP := (exists_tr π k).choose_spec.1
@[simp] theorem lab_tr (π : Perm Ix) (k : ℤ) (y : X) : lab (tr π k) y = 1 :=
  (exists_tr π k).choose_spec.2.1 y

theorem tr_ch (π : Perm Ix) (k : ℤ) (y x : X) : tr π k (ch y x) = ch (tr π k y) x := by
  rw [map_ch (tr_mem π k), lab_tr]; rfl

@[simp] theorem tr_sp (π : Perm Ix) (k : ℤ) (i : Ix) (m : ℤ) : tr π k (sp i m) = sp (π i) (m + k) := by
  have key : ∀ n : ℕ, tr π k (sp i (-n)) = sp (π i) (-n + k) := by
    intro n
    induction n with
    | zero =>
      have h0 : tr π k (sp i 0) = sp (π i) (0 + k) := (exists_tr π k).choose_spec.2.2 i 0 le_rfl
      simpa using h0
    | succ n ih =>
      have : (-(n + 1 : ℕ) : ℤ) = -n - 1 := by push_cast; ring
      rw [this, ← ch_spine, tr_ch, ih, ch_spine]; congr 1; ring
  rcases le_total 0 m with h | h
  · exact (exists_tr π k).choose_spec.2.2 i m h
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 h)
    rw [show m = -n by omega]; exact key n

theorem tr_mul (π π' : Perm Ix) (k k' : ℤ) : tr π k * tr π' k' = tr (π * π') (k + k') := by
  refine ext_labels (PP.mul_mem (tr_mem _ _) (tr_mem _ _)) (tr_mem _ _) (fun i => ⟨0, ?_⟩) fun y => ?_
  · rw [Perm.mul_apply, tr_sp, tr_sp, tr_sp, Perm.mul_apply]; congr 1; ring
  · rw [lab_mul (tr_mem _ _) (tr_mem _ _)]; simp

@[simp] theorem tr_one : tr 1 0 = 1 :=
  ext_labels (tr_mem _ _) PP.one_mem (fun i => ⟨0, by simp⟩) fun y => by simp

theorem tr_inv (π : Perm Ix) (k : ℤ) : (tr π k)⁻¹ = tr π⁻¹ (-k) := by
  rw [inv_eq_iff_mul_eq_one, tr_mul]; simp

/-- The permutation of `I` induced by `b`. -/
def shiftB : Perm Ix where
  toFun i := (i.1 + 1, i.2)
  invFun i := (i.1 - 1, i.2)
  left_inv i := by simp
  right_inv i := by simp

/-- The permutation of `I` that maps `(l, q)` to `(l, q + 1)` and fixes the other pairs. -/
def shiftC (l : ℤ) : Perm Ix where
  toFun i := if i.1 = l then (i.1, i.2 + 1) else i
  invFun i := if i.1 = l then (i.1, i.2 - 1) else i
  left_inv := fun ⟨a, q⟩ => by by_cases h : a = l <;> simp [h]
  right_inv := fun ⟨a, q⟩ => by by_cases h : a = l <;> simp [h]

/-- The permutation `b`: `b(l, q; v) = (l + 1, q; v)`. -/
noncomputable def pb : Perm X := tr shiftB 0
/-- The permutation `c`: `c(0, q; v) = (0, q + 1; v)`, and `c` fixes the other components. -/
noncomputable def pc : Perm X := tr (shiftC 0) 0
/-- The permutation `t`: it acts trivially on `I` and raises heights by 1. -/
noncomputable def pt : Perm X := tr 1 1

/-! ### Elements with one non-trivial label -/

open Classical in
theorem exists_iota (y : X) (h : Perm X) : ∃ g ∈ PP, (∀ z, lab g z = if z = y then h else 1) ∧
    ∀ i m, ht y ≤ m → g (sp i m) = sp i m := by
  obtain ⟨g, h1, h2, h3⟩ := exists_perm (fun z => if z = y then h else 1) (fun _ => ht y) 1 0
    fun i m hm => by
      rw [ite_eq_right]
      · rfl
      · rintro rfl; exact absurd hm (by simp)
  exact ⟨g, h1, h2, fun i m hm => by simpa using h3 i m hm⟩

/-- The element `ι_y(h)` of `P`. -/
noncomputable def iota (y : X) (h : Perm X) : Perm X := (exists_iota y h).choose

theorem iota_mem (y : X) (h : Perm X) : iota y h ∈ PP := (exists_iota y h).choose_spec.1

theorem iota_sp {y : X} (h : Perm X) {i : Ix} {m : ℤ} (hm : ht y ≤ m) : iota y h (sp i m) = sp i m :=
  (exists_iota y h).choose_spec.2.2 i m hm

@[simp] theorem lab_iota_self (y : X) (h : Perm X) : lab (iota y h) y = h := by
  have := (exists_iota y h).choose_spec.2.1 y
  rwa [ite_eq_left rfl] at this

theorem lab_iota_ne {y z : X} (hz : z ≠ y) (h : Perm X) : lab (iota y h) z = 1 := by
  have := (exists_iota y h).choose_spec.2.1 z
  rwa [ite_eq_right hz] at this

/-- `ι_y(h)` fixes the vertices that are not strictly below `y`. -/
theorem iota_fix {y x : X} (h : Perm X) (hx : ∀ n : ℕ, par^[n + 1] x ≠ y) : iota y h x = x := by
  obtain ⟨n, m, hm, hn⟩ := exists_common x (ht y)
  refine eq_of_iter (g' := 1) (iota_mem y h) PP.one_mem (n := n) (by rw [hn, iota_sp h hm]; rfl) fun k _ => ?_
  rw [lab_iota_ne (hx k), lab_one]

theorem iota_fix_of_le {y x : X} (h : Perm X) (hx : ht y ≤ ht x) : iota y h x = x :=
  iota_fix h fun n hn => by have := congrArg ht hn; rw [ht_iter] at this; push_cast at this; omega

theorem iota_fix_of_comp {y x : X} (h : Perm X) (hx : comp x ≠ comp y) : iota y h x = x :=
  iota_fix h fun n hn => hx (by rw [← hn, comp_iter])

@[simp] theorem iota_self (y : X) (h : Perm X) : iota y h y = y := iota_fix_of_le h le_rfl

/-- The defining formula of `ι_y(h)` on the children of `y`. -/
theorem iota_ch (y : X) (h : Perm X) (x : X) : iota y h (ch y x) = ch y (h x) := by
  rw [map_ch (iota_mem y h), iota_self, lab_iota_self]

/-- The defining formula of `ι_y(h)` strictly below the children of `y` and away from `y`. -/
theorem iota_ch_ne {y z : X} (hz : z ≠ y) (h : Perm X) (x : X) : iota y h (ch z x) = ch (iota y h z) x := by
  rw [map_ch (iota_mem y h), lab_iota_ne hz]; rfl

theorem iota_ext {y : X} {h g : Perm X} (hg : g ∈ PP) (h1 : lab g y = h) (h2 : ∀ z, z ≠ y → lab g z = 1)
    (h3 : ∀ i, ∃ m, ht y ≤ m ∧ g (sp i m) = sp i m) : g = iota y h := by
  refine ext_labels hg (iota_mem y h) (fun i => ?_) fun z => ?_
  · obtain ⟨m, hm, h⟩ := h3 i
    exact ⟨m, by rw [h, iota_sp _ hm]⟩
  · by_cases hz : z = y
    · rw [hz, h1, lab_iota_self]
    · rw [h2 z hz, lab_iota_ne hz]

theorem iota_mul (y : X) (h h' : Perm X) : iota y (h * h') = iota y h * iota y h' := by
  refine (iota_ext (PP.mul_mem (iota_mem _ _) (iota_mem _ _)) ?_ (fun z hz => ?_) fun i => ?_).symm
  · rw [lab_mul (iota_mem _ _) (iota_mem _ _), iota_self, lab_iota_self, lab_iota_self]
  · rw [lab_mul (iota_mem _ _) (iota_mem _ _), lab_iota_ne hz, lab_iota_ne, one_mul]
    intro h1
    exact hz ((iota y h').injective (h1.trans (iota_self y h').symm))
  · exact ⟨ht y, le_rfl, by rw [Perm.mul_apply, iota_sp _ le_rfl, iota_sp _ le_rfl]⟩

/-- The homomorphism `ι_y`. -/
noncomputable def iotaHom (y : X) : Perm X →* Perm X := MonoidHom.mk' (iota y) (iota_mul y)

@[simp] theorem iotaHom_apply (y : X) (h : Perm X) : iotaHom y h = iota y h := rfl

@[simp] theorem iota_one (y : X) : iota y 1 = 1 := map_one (iotaHom y)

theorem iota_inv (y : X) (h : Perm X) : iota y h⁻¹ = (iota y h)⁻¹ := map_inv (iotaHom y) h

theorem iota_injective (y : X) : Function.Injective (iota y) := fun h h' H => by
  rw [← lab_iota_self y h, H, lab_iota_self]

/-- Formula (3.4): if `g ∈ P` has trivial labels at `y` and at all vertices below `y`, then
`g ι_y(h) g⁻¹ = ι_{g(y)}(h)`. -/
theorem iota_conj {g : Perm X} (hg : g ∈ PP) {y : X} (hy : ∀ z, (∃ n : ℕ, par^[n] z = y) → lab g z = 1)
    (h : Perm X) : g * iota y h * g⁻¹ = iota (g y) h := by
  have hg' := PP.inv_mem hg
  have hm := PP.mul_mem hg (iota_mem y h)
  have hl : ∀ w, lab (g * iota y h * g⁻¹) (g w) = lab g (iota y h w) * lab (iota y h) w * (lab g w)⁻¹ := by
    intro w
    rw [lab_mul hm hg', lab_inv hg, inv_app, lab_mul hg (iota_mem _ _)]
  refine iota_ext (PP.mul_mem hm hg') ?_ (fun z hz => ?_) fun i => ?_
  · rw [hl, iota_self, lab_iota_self, hy y ⟨0, rfl⟩]; simp
  · obtain ⟨w, rfl⟩ := g.surjective z
    have hw : w ≠ y := fun h => hz (by rw [h])
    rw [hl, lab_iota_ne hw]
    by_cases hb : ∃ n : ℕ, par^[n] w = y
    · obtain ⟨n, hn⟩ := hb
      rw [hy w ⟨n, hn⟩, hy _ ⟨n, by rw [← map_iter (iota_mem _ _), hn, iota_self]⟩]; simp
    · rw [iota_fix h fun n hn => hb ⟨n + 1, hn⟩]; simp
  · let d := ht (g⁻¹ (sp i 0))
    let m := max (ht (g y)) (ht y - d)
    refine ⟨m, le_max_left _ _, ?_⟩
    have h1 := (comp_eq_of hg' (x := sp i m) (y := sp i 0) rfl).2
    simp only [ht_sp] at h1
    have h2 : ht y ≤ ht (g⁻¹ (sp i m)) := by
      have : ht y - d ≤ m := le_max_right _ _
      simp only [d] at this
      omega
    rw [Perm.mul_apply, Perm.mul_apply, iota_fix_of_le h h2, app_inv]

theorem iota_conj_of_trivial {g : Perm X} (hg : g ∈ PP) (hl : ∀ z, lab g z = 1) (y : X) (h : Perm X) :
    g * iota y h * g⁻¹ = iota (g y) h := iota_conj hg (fun z _ => hl z) h

/-! ### Permutations that occur among their own labels -/

/-- The elements `o`, `1`, `2` of `Ξ`. -/
def xi : Fin 3 → X := ![o, one, two]

@[simp] theorem xi_zero : xi 0 = o := rfl
@[simp] theorem xi_one : xi 1 = one := rfl
@[simp] theorem xi_two : xi 2 = two := rfl

/-- (3.2) -/
theorem ch_star_xi (a : Fin 3) : ch star (xi a) = xi a := by
  fin_cases a
  · exact ch_star_o
  · exact ch_star_one
  · exact ch_star_two

theorem xi_injective : Function.Injective xi := by
  have h1 : o ≠ one := one_ne_sp.symm
  have h2 : o ≠ two := two_ne_sp.symm
  have h3 := one_ne_two
  intro a b h
  fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by assumption) | exact absurd h.symm (by assumption)

@[simp] theorem comp_xi (a : Fin 3) : comp (xi a) = ist := by fin_cases a <;> rfl
@[simp] theorem ht_xi (a : Fin 3) : ht (xi a) = -1 := by fin_cases a <;> rfl

open Classical in
/-- The label rule: at `(i; a_0)` the label is the permutation itself for `i ∈ A` and `p i` for `i ∉ A`.  The
other labels are trivial.  Here `r` is the value at `x`. -/
noncomputable def rule (A : Set Ix) (p : Ix → Perm X) (y x r : X) : X :=
  if y = sp (comp y) 0 then (if comp y ∈ A then r else p (comp y) x) else x

theorem rule_mem {A : Set Ix} {i : Ix} (hi : i ∈ A) (p : Ix → Perm X) (x r : X) :
    rule A p (sp i 0) x r = r := by simp [rule, hi]
theorem rule_notMem {A : Set Ix} {i : Ix} (hi : i ∉ A) (p : Ix → Perm X) (x r : X) :
    rule A p (sp i 0) x r = p i x := by simp [rule, hi]
theorem rule_ne {A : Set Ix} {y : X} (hy : ∀ i, y ≠ sp i 0) (p : Ix → Perm X) (x r : X) :
    rule A p y x r = x := by simp [rule, hy]

/-- The parameters of a permutation with the label rule `rule A p` that acts on `Ξ` as `e`. -/
def Ok (A : Set Ix) (p : Ix → Perm X) (e : Perm (Fin 3)) : Prop := ist ∈ A ∨ (p ist = 1 ∧ e = 1)

theorem Ok.star {A : Set Ix} {p : Ix → Perm X} {e : Perm (Fin 3)} (h : Ok A p e) (a : Fin 3) :
    ch star (rule A p star (xi a) (xi (e a))) = xi (e a) := by
  by_cases hA : ist ∈ A
  · rw [X.star, rule_mem hA]; exact ch_star_xi _
  · obtain ⟨h1, h2⟩ := h.resolve_left hA
    rw [X.star, rule_notMem hA, h1, h2]; exact ch_star_xi _

theorem exists_zmap {A : Set Ix} {p : Ix → Perm X} {e : Perm (Fin 3)} (h : Ok A p e) : ∃ g : X → X,
    (∀ y x, g (ch y x) = ch (g y) (rule A p y x (g x))) ∧ (∀ a, g (xi a) = xi (e a)) ∧
      ∀ i m, 0 ≤ m → g (sp i m) = sp i m := by
  obtain ⟨g₀, h1, h2⟩ := exists_map (fun y x => rule A p y x (xi (e 0))) (fun _ => 0) id 0
    fun i m hm => rule_ne (fun j hj => by have := (sp_inj.1 hj).2; omega) _ _ _
  replace h2 : ∀ i m, 0 ≤ m → g₀ (sp i m) = sp i m := fun i m hm => by simpa using h2 i m hm
  have h3 : g₀ star = star := h2 _ _ le_rfl
  have h4 : g₀ o = xi (e 0) := by
    conv_lhs => rw [← ch_star_o]
    rw [h1, h3]; exact h.star 0
  refine ⟨build (fun i m => g₀ (sp i m)) (xi (e 1)) (xi (e 2)) (rule A p), build_ch ?_ ?_ ?_, ?_, h2⟩
  · intro i m
    change _ = ch _ (rule A p _ _ (g₀ o))
    rw [h4, ← ch_spine, h1]
  · change _ = ch (g₀ star) _
    rw [h3]; exact (h.star 1).symm
  · change _ = ch (g₀ star) _
    rw [h3]; exact (h.star 2).symm
  · intro a
    fin_cases a
    · exact h4
    · rfl
    · rfl

/-- The map with the label rule `rule A p` that acts on `Ξ` as `e`. -/
noncomputable def zmap (A : Set Ix) (p : Ix → Perm X) (e : Perm (Fin 3)) (h : Ok A p e) : X → X :=
  (exists_zmap h).choose

section Zmap

variable {A : Set Ix} {p p' : Ix → Perm X} {e e' : Perm (Fin 3)}

theorem zmap_ch (h : Ok A p e) (y x : X) :
    zmap A p e h (ch y x) = ch (zmap A p e h y) (rule A p y x (zmap A p e h x)) :=
  (exists_zmap h).choose_spec.1 y x
theorem zmap_xi (h : Ok A p e) (a : Fin 3) : zmap A p e h (xi a) = xi (e a) :=
  (exists_zmap h).choose_spec.2.1 a
theorem zmap_sp (h : Ok A p e) (i : Ix) {m : ℤ} (hm : 0 ≤ m) : zmap A p e h (sp i m) = sp i m :=
  (exists_zmap h).choose_spec.2.2 i m hm

theorem zmap_par (h : Ok A p e) (x : X) : zmap A p e h (par x) = par (zmap A p e h x) := by
  conv_rhs => rw [← ch_par_last x, zmap_ch, par_ch]

theorem zmap_iter (h : Ok A p e) (n : ℕ) (x : X) : zmap A p e h (par^[n] x) = par^[n] (zmap A p e h x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', zmap_par, ih]

theorem ht_zmap (h : Ok A p e) (x : X) : ht (zmap A p e h x) = ht x := by
  obtain ⟨n, m, hm, hn⟩ := exists_common x 0
  have h1 := congrArg ht (zmap_iter h n x)
  rw [hn, zmap_sp h _ hm, ht_iter] at h1
  have h2 := congrArg ht hn
  rw [ht_iter] at h2; omega

theorem zmap_fix (h : Ok A p e) {x : X} (hx : 0 ≤ ht x) : zmap A p e h x = x := by
  obtain ⟨n, m, hm, hn⟩ := exists_common x 0
  have key : ∀ (n : ℕ) (x : X), 0 ≤ ht x → zmap A p e h (par^[n] x) = par^[n] x → zmap A p e h x = x := by
    intro n
    induction n with
    | zero => exact fun x _ h => h
    | succ n ih =>
      intro x hx h1
      have h2 := ih (par x) (by rw [ht_par]; omega) h1
      rw [← ch_par_last x, zmap_ch, h2, rule_ne]
      intro i hi
      have := congrArg ht hi
      rw [ht_par, ht_sp] at this; omega
  exact key n x hx (by rw [hn, zmap_sp h _ hm])

theorem zmap_eq_iff (h : Ok A p e) {x : X} (i : Ix) : zmap A p e h x = sp i 0 ↔ x = sp i 0 := by
  constructor
  · intro h1
    have := ht_zmap h x
    rw [h1, ht_sp] at this
    rw [← h1, zmap_fix h this.le]
  · rintro rfl; exact zmap_sp h _ le_rfl

/-- Two maps agree if they agree on `Ξ` and on the high spine vertices and if agreement passes to children. -/
theorem fun_eq {g g' : X → X} (h1 : ∀ a, g (xi a) = g' (xi a)) (h2 : ∀ i m, 0 ≤ m → g (sp i m) = g' (sp i m))
    (h3 : ∀ y x, g y = g' y → g x = g' x → g (ch y x) = g' (ch y x)) (x : X) : g x = g' x := by
  refine ind (p := fun x => g x = g' x) (fun i m => ?_) (h1 1) (h1 2) (fun y x _ => h3 y x) x
  have key : ∀ n : ℕ, g (sp i (-n)) = g' (sp i (-n)) := by
    intro n
    induction n with
    | zero => exact h2 _ _ (by simp)
    | succ n ih =>
      rw [show (-(n + 1 : ℕ) : ℤ) = -n - 1 by push_cast; ring, ← ch_spine]
      exact h3 _ _ ih (h1 0)
  rcases le_total 0 m with h | h
  · exact h2 _ _ h
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 h)
    rw [show m = -n by omega]; exact key n

theorem zmap_mul (h : Ok A p e) (h' : Ok A p' e') (h'' : Ok A (p * p') (e * e')) (x : X) :
    zmap A p e h (zmap A p' e' h' x) = zmap A (p * p') (e * e') h'' x := by
  refine fun_eq (g := fun x => zmap A p e h (zmap A p' e' h' x)) (fun a => ?_) (fun i m hm => ?_) ?_ x
  · simp only [zmap_xi, Perm.mul_apply]
  · simp only [zmap_sp _ _ hm]
  · intro y x hy hx
    simp only [zmap_ch] at hy hx ⊢
    rw [hy]
    congr 1
    by_cases h1 : ∃ i, y = sp i 0
    · obtain ⟨i, rfl⟩ := h1
      rw [zmap_sp _ _ le_rfl]
      by_cases hi : i ∈ A
      · rw [rule_mem hi, rule_mem hi, rule_mem hi, hx]
      · rw [rule_notMem hi, rule_notMem hi, rule_notMem hi]; rfl
    · push Not at h1
      rw [rule_ne h1, rule_ne h1, rule_ne fun i hi => h1 i ((zmap_eq_iff h' i).1 hi)]

theorem zmap_one (h : Ok A 1 1) (x : X) : zmap A 1 1 h x = x := by
  refine fun_eq (g' := id) (fun a => ?_) (fun i m hm => ?_) ?_ x
  · rw [zmap_xi]; rfl
  · rw [zmap_sp _ _ hm]; rfl
  · intro y x hy hx
    rw [zmap_ch, hy, hx]
    by_cases h1 : ∃ i, y = sp i 0
    · obtain ⟨i, rfl⟩ := h1
      by_cases hi : i ∈ A
      · rw [rule_mem hi]; rfl
      · rw [rule_notMem hi]; rfl
    · push Not at h1
      rw [rule_ne h1]; rfl

theorem Ok.inv (h : Ok A p e) : Ok A p⁻¹ e⁻¹ :=
  h.imp_right fun ⟨h1, h2⟩ => ⟨by rw [Pi.inv_apply, h1, inv_one], by rw [h2, inv_one]⟩

theorem Ok.mul (h : Ok A p e) (h' : Ok A p' e') : Ok A (p * p') (e * e') := by
  rcases h with h | ⟨h1, h2⟩
  · exact .inl h
  · exact h'.imp_right fun ⟨h3, h4⟩ => ⟨by rw [Pi.mul_apply, h1, h3, one_mul], by rw [h2, h4, one_mul]⟩

/-- `zmap` as a permutation. -/
noncomputable def zperm (A : Set Ix) (p : Ix → Perm X) (e : Perm (Fin 3)) (h : Ok A p e) : Perm X where
  toFun := zmap A p e h
  invFun := zmap A p⁻¹ e⁻¹ h.inv
  left_inv x := by
    rw [zmap_mul h.inv h (h.inv.mul h)]; simp only [inv_mul_cancel]; exact zmap_one _ x
  right_inv x := by
    rw [zmap_mul h h.inv (h.mul h.inv)]; simp only [mul_inv_cancel]; exact zmap_one _ x

theorem zperm_mem (h : Ok A p e) : zperm A p e h ∈ PP := mem_PP_of (zmap_ch h)

theorem lab_zperm_mem (h : Ok A p e) {i : Ix} (hi : i ∈ A) : lab (zperm A p e h) (sp i 0) = zperm A p e h :=
  Equiv.ext <| lab_eq (zperm_mem h) fun x => (zmap_ch h _ x).trans (by rw [rule_mem hi]; rfl)

theorem lab_zperm_notMem (h : Ok A p e) {i : Ix} (hi : i ∉ A) : lab (zperm A p e h) (sp i 0) = p i :=
  Equiv.ext <| lab_eq (zperm_mem h) fun x => (zmap_ch h _ x).trans (by rw [rule_notMem hi]; rfl)

theorem lab_zperm_ne (h : Ok A p e) {y : X} (hy : ∀ i, y ≠ sp i 0) : lab (zperm A p e h) y = 1 :=
  Equiv.ext <| lab_eq (zperm_mem h) fun x => (zmap_ch h _ x).trans (by rw [rule_ne hy]; rfl)

end Zmap

/-! ### The group `F` -/

/-- The action of `F = Sym(Ξ)` on `X`. -/
noncomputable def FF : Perm (Fin 3) →* Perm X :=
  MonoidHom.mk' (fun e => zperm {ist} 1 e (.inl rfl)) fun e e' => Equiv.ext fun x => by
    have := zmap_mul (A := {ist}) (p := 1) (p' := 1) (e := e) (e' := e') (.inl rfl) (.inl rfl) (.inl rfl) x
    simp only [mul_one] at this
    exact this.symm

theorem FF_mem (e : Perm (Fin 3)) : FF e ∈ PP := zperm_mem _

@[simp] theorem FF_xi (e : Perm (Fin 3)) (a : Fin 3) : FF e (xi a) = xi (e a) := zmap_xi (A := {ist}) (p := 1) (.inl rfl) a

theorem FF_injective : Function.Injective FF := fun e e' h => Equiv.ext fun a =>
  xi_injective (by rw [← FF_xi, h, FF_xi])

@[simp] theorem lab_FF_star (e : Perm (Fin 3)) : lab (FF e) star = FF e := lab_zperm_mem _ rfl

theorem lab_FF_ne (e : Perm (Fin 3)) {y : X} (hy : y ≠ star) : lab (FF e) y = 1 := by
  by_cases h : ∃ i, y = sp i 0
  · obtain ⟨i, rfl⟩ := h
    refine lab_zperm_notMem _ fun hi => hy ?_
    rw [show i = ist from hi]; rfl
  · push Not at h
    exact lab_zperm_ne _ h

theorem FF_fix (e : Perm (Fin 3)) {x : X} (hx : 0 ≤ ht x) : FF e x = x := zmap_fix (A := {ist}) (p := 1) (.inl rfl) hx

/-- (4.1) -/
theorem FF_eq_iota (e : Perm (Fin 3)) : FF e = iota star (FF e) :=
  iota_ext (FF_mem e) (lab_FF_star e) (fun _ => lab_FF_ne e) fun _ => ⟨0, le_rfl, FF_fix e le_rfl⟩

/-! ### The permutation `f` -/

open Classical in
/-- The labels `b`, `c`, `t` of `f`. -/
noncomputable def fp (i : Ix) : Perm X :=
  if 0 ≤ i.2 then if i.1 = 0 then pb else if i.1 = 1 then pc else if i.1 = 2 then pt else 1 else 1

/-- The set of all `(3, q)` with `q ≥ 0`. -/
def fA : Set Ix := {i | i.1 = 3 ∧ 0 ≤ i.2}

theorem ok_f : Ok fA fp 1 := .inr ⟨ite_eq_right (by simp [ist]), rfl⟩

/-- The permutation `f`. -/
noncomputable def pf : Perm X := zperm fA fp 1 ok_f

theorem pf_mem : pf ∈ PP := zperm_mem _

/-- The labels of `f`: `s_0 = b`, `s_1 = c`, `s_2 = t`, `s_3 = f`. -/
noncomputable def ps : Fin 4 → Perm X := ![pb, pc, pt, pf]

theorem lab_pf (l : Fin 4) {q : ℤ} (hq : 0 ≤ q) : lab pf (sp (((l : ℕ) : ℤ), q) 0) = ps l := by
  fin_cases l
  · exact (lab_zperm_notMem _ (by simp [fA])).trans (by simp [fp, hq, ps])
  · exact (lab_zperm_notMem _ (by simp [fA])).trans (by simp [fp, hq, ps])
  · exact (lab_zperm_notMem _ (by simp [fA])).trans (by simp [fp, hq, ps])
  · exact lab_zperm_mem _ ⟨rfl, hq⟩

theorem lab_pf_other {y : X} (hy : ∀ (l : Fin 4) (q : ℤ), 0 ≤ q → y ≠ sp (((l : ℕ) : ℤ), q) 0) : lab pf y = 1 := by
  by_cases h : ∃ i, y = sp i 0
  · obtain ⟨⟨l, q⟩, rfl⟩ := h
    by_cases hq : 0 ≤ q
    · have h0 : l ≠ 0 := fun h => hy 0 q hq (by rw [h]; rfl)
      have h1 : l ≠ 1 := fun h => hy 1 q hq (by rw [h]; rfl)
      have h2 : l ≠ 2 := fun h => hy 2 q hq (by rw [h]; rfl)
      have h3 : l ≠ 3 := fun h => hy 3 q hq (by rw [h]; rfl)
      exact (lab_zperm_notMem _ fun h => h3 h.1).trans (by simp [fp, h0, h1, h2])
    · exact (lab_zperm_notMem _ fun h => hq h.2).trans (by simp [fp, hq])
  · push Not at h
    exact lab_zperm_ne _ h

theorem pf_fix {x : X} (hx : 0 ≤ ht x) : pf x = x := zmap_fix ok_f hx

/-- Every element of `P` that fixes the high spine vertices of a component maps this component to itself. -/
theorem comp_of_fix {g : Perm X} (hg : g ∈ PP) {i : Ix} {m : ℤ} (h : g (sp i m) = sp i m) {x : X}
    (hx : comp x = i) : comp (g x) = i ∧ ht (g x) = ht x := by
  have := comp_eq_of hg (x := x) (y := sp i m) hx
  rw [h] at this
  exact ⟨this.1, by omega⟩

theorem comp_pf (x : X) : comp (pf x) = comp x := (comp_of_fix pf_mem (pf_fix (ht_sp _ 0).ge) rfl).1
theorem comp_FF (e : Perm (Fin 3)) (x : X) : comp (FF e x) = comp x :=
  (comp_of_fix (FF_mem e) (FF_fix e (ht_sp _ 0).ge) rfl).1

/-- `f` fixes the component of `i_*` pointwise. -/
theorem pf_ist {x : X} (hx : comp x = ist) : pf x = x := by
  refine eq_of_labels (g' := 1) pf_mem PP.one_mem ⟨0, pf_fix le_rfl⟩ fun y hy _ => ?_
  rw [lab_one]
  refine lab_pf_other fun l q hq h => ?_
  rw [h, comp_sp, hx] at hy
  have := congrArg Prod.snd hy
  simp only [ist] at this; omega

/-- `F` fixes the other components pointwise. -/
theorem FF_ne_ist (e : Perm (Fin 3)) {x : X} (hx : comp x ≠ ist) : FF e x = x := by
  rw [FF_eq_iota]; exact iota_fix_of_comp _ hx

end NonElementaryGroupWithoutSimpleSections
