import Conjectures.KrillTreeErdosPosa.Gadgets
import Conjectures.KrillTreeErdosPosa.Stationary

/-!
# Rigid rooted trees

Lemma 7.1 of the written proof (`RT.rigid_mk`) and the inductive construction of families of rigid
rooted trees below the first cardinal with the property `RV` (`family_of_lt`).
-/

universe u

namespace KrillTreeErdosPosa

open Set Cardinal Order

namespace RT

/-- Every rooted embedding of `S` into itself is surjective. -/
def Rigid (S : RT.{u}) : Prop := ¬ ple S S

/-- There is no sequence of distinct indices along which the trees increase. -/
def NoChain {ι : Type*} (S : ι → RT.{u}) : Prop :=
  ¬ ∃ x : ℕ → ι, Function.Injective x ∧ ∀ n, le (S (x n)) (S (x (n + 1)))

/-- No tree of the family has a rooted embedding into another one. -/
def Inc {ι : Type*} (S : ι → RT.{u}) : Prop := ∀ i j, le (S i) (S j) → i = j

theorem Inc.noChain {ι : Type*} {S : ι → RT.{u}} (h : Inc S) : NoChain S := fun ⟨_, hx, hx'⟩ =>
  absurd (hx (h _ _ (hx' 0))) (by simp)

/-- **Lemma 7.1.** -/
theorem rigid_mk {ι : Type u} {S : ι → RT.{u}} (hS : ∀ i, Rigid (S i)) (h : NoChain S) :
    Rigid (mk ι S) := by
  rintro ⟨σ, hσ, hσ'⟩
  have hinj : ∀ n, Function.Injective (σ^[n]) := fun n => σ.injective.iterate n
  have hle : ∀ i n, le (S (σ^[n] i)) (S (σ^[n + 1] i)) := fun i n => by
    rw [Function.iterate_succ_apply']; exact hσ _
  -- an index with distinct iterates contradicts the hypothesis
  have hcyc : ∀ i, ∃ n, σ^[n + 1] i = i := by
    intro i
    by_contra hcon
    push Not at hcon
    refine h ⟨fun n => σ^[n] i, ?_, hle i⟩
    have key : ∀ m k, σ^[m] i ≠ σ^[m + (k + 1)] i := fun m k e => by
      rw [Function.iterate_add_apply] at e
      exact hcon k (hinj m e).symm
    intro m n hmn
    rcases Nat.lt_trichotomy m n with hlt | heq | hlt
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
      exact absurd hmn (key m k)
    · exact heq
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
      exact absurd hmn.symm (key n k)
  rcases hσ' with hσ' | ⟨i, hi⟩
  · refine hσ' fun i => ?_
    obtain ⟨n, hn⟩ := hcyc i
    exact ⟨σ^[n] i, by rw [← Function.iterate_succ_apply' σ]; exact hn⟩
  · obtain ⟨n, hn⟩ := hcyc i
    have h1 : ∀ m, le (S (σ i)) (S (σ^[m + 1] i)) := fun m => by
      induction m with
      | zero => exact le_refl _
      | succ m ih => exact le_trans ih (hle i (m + 1))
    have h2 := h1 n
    rw [hn] at h2
    exact hS i (ple_of_ple_of_le hi h2)

theorem rigid_mk_finite {ι : Type u} [Finite ι] {S : ι → RT.{u}} (hS : ∀ i, Rigid (S i)) :
    Rigid (mk ι S) :=
  rigid_mk hS fun ⟨_, hx, _⟩ => not_injective_infinite_finite _ hx

theorem rigid_leaf : Rigid leaf.{u} := rigid_mk_finite fun i => i.elim

theorem rigid_up {X : RT.{u}} (hX : Rigid X) : Rigid (up X) := rigid_mk_finite fun _ => hX

theorem rigid_two {X Y : RT.{u}} (hX : Rigid X) (hY : Rigid Y) : Rigid (two X Y) :=
  rigid_mk_finite fun b => by
    rcases b with ⟨_ | _⟩
    · simpa using hY
    · simpa using hX

theorem rigid_pair {X Y : RT.{u}} (hX : Rigid X) (hY : Rigid Y) : Rigid (pair X Y) :=
  rigid_two (rigid_two (rigid_up hX) (rigid_up rigid_leaf)) (rigid_up (rigid_two hY rigid_leaf))

theorem rigid_fork : ∀ n, Rigid (fork.{u} n)
  | 0 => rigid_two rigid_leaf rigid_leaf
  | n + 1 => rigid_up (rigid_fork n)

end RT

open RT

/-- There are `κ` pairwise incomparable rigid trees of size at most `κ`. This is the statement
`P(κ)` of the written proof, for index types of size at most `κ`. -/
def FamP (κ : Cardinal.{u}) : Prop :=
  ∀ ι : Type u, #ι ≤ κ → ∃ S : ι → RT.{u}, (∀ i, Rigid (S i)) ∧ (∀ i, #(V (S i)) ≤ κ) ∧ Inc S

/-- There are `κ` rigid trees of size less than `κ` without increasing sequences of distinct members.
This is the statement `Q(κ)` of the written proof. -/
def FamQ (κ : Cardinal.{u}) : Prop :=
  ∃ S : κ.ord.ToType → RT.{u}, (∀ i, Rigid (S i)) ∧ (∀ i, #(V (S i)) < κ) ∧ NoChain S

/-- Among any `κ` rayless rooted trees of size less than `κ` there are two, `α < β`, such that the
first has a rooted embedding into the second. -/
def RV' (κ : Cardinal.{u}) : Prop :=
  ∀ G : κ.ord.ToType → RT.{u}, (∀ a, #(V (G a)) < κ) → ∃ a b, a < b ∧ le (G a) (G b)

theorem famP_aleph0 : FamP (ℵ₀ : Cardinal.{u}) := by
  intro ι hι
  obtain ⟨e, he⟩ := (Cardinal.le_aleph0_iff_set_countable (s := (Set.univ : Set ι))).1
    (by rwa [mk_univ]) |>.to_subtype.exists_injective_nat
  have he' : Function.Injective fun i => e ⟨i, trivial⟩ := fun a b h =>
    congrArg Subtype.val (he h)
  exact ⟨fun i => fork (e ⟨i, trivial⟩), fun i => rigid_fork _, fun i => card_fork_le le_rfl _,
    fun i j h => he' (fork_le h)⟩

/-- Step (b): `P(κ)` gives `2 ^ κ` pairwise incomparable rigid trees of size at most `κ`. -/
theorem FamP.power {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (h : FamP κ) {ι : Type u} (hι : #ι ≤ 2 ^ κ) :
    ∃ S : ι → RT.{u}, (∀ i, Rigid (S i)) ∧ (∀ i, #(V (S i)) ≤ κ) ∧ Inc S := by
  let K := κ.out
  have hK : #(K ⊕ K) ≤ κ := by rw [mk_sum, lift_id, mk_out, add_eq_self hκ]
  obtain ⟨S, hS, hS', hSi⟩ := h (K ⊕ K) hK
  have hι' : #ι ≤ #(Set K) := by rwa [mk_set, mk_out]
  obtain ⟨e⟩ := hι'
  let D : Set K → Set (K ⊕ K) := fun X => Sum.inl '' X ∪ Sum.inr '' Xᶜ
  refine ⟨fun i => mk (D (e i)) fun x => S x.1, fun i => rigid_mk (fun x => hS _) ?_,
    fun i => card_mk_le hκ ((mk_set_le _).trans hK) fun x => hS' _, fun i j hij => ?_⟩
  · exact Inc.noChain fun a b hab => Subtype.ext (hSi _ _ hab)
  · obtain ⟨σ, hσ⟩ := hij
    have hsub : D (e i) ⊆ D (e j) := fun x hx => by
      have := hSi _ _ (hσ ⟨x, hx⟩)
      change x = (σ ⟨x, hx⟩).1 at this
      rw [this]; exact (σ ⟨x, hx⟩).2
    refine e.injective (Set.Subset.antisymm (fun x hx => ?_) fun x hx => ?_)
    · simpa [D] using hsub (Or.inl ⟨x, hx, rfl⟩)
    · by_contra hx'
      have := hsub (Or.inr ⟨x, hx', rfl⟩)
      simp [D] at this
      exact this hx

/-- Step (c): the case of a cardinal that is not strongly inaccessible. -/
theorem family_of_not_isInaccessible {κ : Cardinal.{u}} (hκ : ℵ₀ < κ)
    (h : ∀ μ < κ, ℵ₀ ≤ μ → FamP μ) (hin : ¬ κ.IsInaccessible) {ι : Type u} (hι : #ι ≤ κ) :
    ∃ S : ι → RT.{u}, (∀ i, Rigid (S i)) ∧ (∀ i, #(V (S i)) < κ) ∧ Inc S := by
  classical
  by_cases hr : κ ≤ κ.ord.cof
  · obtain ⟨μ, hμ, hμκ⟩ : ∃ μ < κ, κ ≤ 2 ^ μ := by
      by_contra hcon
      push Not at hcon
      exact hin ⟨hκ, hr, fun μ hμ => hcon μ hμ⟩
    have hm : max ℵ₀ μ < κ := max_lt hκ hμ
    obtain ⟨S, h1, h2, h3⟩ := (h _ hm (le_max_left _ _)).power (le_max_left _ _) (hι.trans
      (hμκ.trans (power_le_power_left two_ne_zero (le_max_right ℵ₀ μ))))
    exact ⟨S, h1, fun i => (h2 i).trans_lt hm, h3⟩
  · rw [not_le] at hr
    rw [← mk_ord_toType κ] at hι
    obtain ⟨e⟩ := hι
    obtain ⟨I, hI, hIc⟩ := Order.exists_cof_eq (α := κ.ord.ToType)
    rw [Ordinal.cof_toType] at hIc
    have hm : max ℵ₀ #I < κ := max_lt hκ (hIc ▸ hr)
    obtain ⟨E, hE, hE', hEi⟩ := h _ hm (le_max_left _ _) I (le_max_right _ _)
    have hmi : ∀ i : κ.ord.ToType, max ℵ₀ #(Iic i) < κ := fun i => by
      refine max_lt hκ ?_
      rw [← Iio_insert]
      refine mk_insert_le.trans_lt (add_lt_of_lt hκ.le ?_ (one_lt_aleph0.trans hκ))
      have := mk_Iio_lt i (by simp)
      rwa [mk_ord_toType] at this
    choose F hF hF' hFi using fun i : κ.ord.ToType =>
      h _ (hmi i) (le_max_left _ _) (Iic i) (le_max_right _ _)
    choose i hi hij using hI
    have hsize : ∀ j, max (max ℵ₀ #I) (max ℵ₀ #(Iic (i j))) < κ := fun j => max_lt hm (hmi _)
    refine ⟨fun x => pair (E ⟨i (e x), hi _⟩) (F (i (e x)) ⟨e x, hij _⟩),
      fun x => rigid_pair (hE _) (hF _ _), fun x => ?_, fun x y hxy => ?_⟩
    · refine (card_pair_le ((le_max_left _ _).trans (le_max_left _ _))
        ((hE' _).trans (le_max_left _ _)) ((hF' _ _).trans (le_max_right _ _))).trans_lt (hsize (e x))
    · obtain ⟨h1, h2⟩ := le_pair hxy
      have h3 : i (e x) = i (e y) := congrArg Subtype.val (hEi _ _ h1)
      have h4 : ∀ k (hk : e x ≤ k) k' (hk' : e y ≤ k'), k = k' →
          le (F k ⟨e x, hk⟩) (F k' ⟨e y, hk'⟩) → e x = e y := by
        rintro k hk _ hk' rfl h5
        exact congrArg Subtype.val (hFi _ _ _ h5)
      exact e.injective (h4 _ _ _ _ h3 h2)

/-- Step (d): replace rooted trees by rigid ones. -/
theorem exists_rigidification {κ : Cardinal.{u}} (hκ : κ.IsInaccessible)
    (h : ∀ μ < κ, ℵ₀ ≤ μ → FamP μ) : ∃ Φ : RT.{u} → RT.{u},
      (∀ G, #(V G) < κ → Rigid (Φ G) ∧ #(V (Φ G)) < κ) ∧
        ∀ G G', le (Φ G) (Φ G') → le G G' := by
  have hκr : κ.IsRegular := hκ.isRegular
  have hκ0 : ℵ₀ < κ := hκ.aleph0_lt
  have hL : ∀ C : Type u, ∃ L : C → RT.{u}, #C < κ →
      (∀ c, Rigid (L c)) ∧ (∀ c, #(V (L c)) < κ) ∧ Inc L := fun C => by
    by_cases hC : #C < κ
    · have hm : max ℵ₀ #C < κ := max_lt hκ0 hC
      obtain ⟨L, h1, h2, h3⟩ := h _ hm (le_max_left _ _) C (le_max_right _ _)
      exact ⟨L, fun _ => ⟨h1, fun c => (h2 c).trans_lt hm, h3⟩⟩
    · exact ⟨fun _ => leaf, fun h => absurd h hC⟩
  choose L hL using hL
  let Φ : RT.{u} → RT.{u} := fun G => RT.rec (motive := fun _ => RT.{u})
    (fun C _ Φf => mk C fun c => pair (Φf c) (L C c)) G
  have hΦ : ∀ C f, Φ (mk C f) = mk C fun c => pair (Φ (f c)) (L C c) := fun _ _ => rfl
  refine ⟨Φ, fun G => ?_, fun G => ?_⟩
  · induction G with
    | mk C f ih =>
      intro hG
      obtain ⟨h1, h2, h3⟩ := hL C (index_le_mk.trans_lt hG)
      have h4 := fun c => ih c ((card_le_mk c).trans_lt hG)
      rw [hΦ]
      refine ⟨rigid_mk (fun c => rigid_pair (h4 c).1 (h1 c)) (Inc.noChain fun c c' hc =>
        h3 _ _ (le_pair hc).2), card_mk_lt hκr (index_le_mk.trans_lt hG) fun c =>
          card_pair_lt (h4 c).2 (h2 c) hκ0⟩
  · induction G with
    | mk C f ih =>
      rintro ⟨C', f'⟩ hle
      rw [hΦ, hΦ] at hle
      obtain ⟨σ, hσ⟩ := hle
      exact ⟨σ, fun c => ih c _ (le_pair (hσ c)).1⟩

/-- Step (d): the case of a strongly inaccessible cardinal. -/
theorem family_of_isInaccessible {κ : Cardinal.{u}} (hκ : κ.IsInaccessible)
    (h : ∀ μ < κ, ℵ₀ ≤ μ → FamP μ) (hRV : ¬ RV' κ) : FamP κ ∧ FamQ κ := by
  obtain ⟨Φ, hΦ, hΦ'⟩ := exists_rigidification hκ h
  unfold RV' at hRV
  push Not at hRV
  obtain ⟨G, hG, hG'⟩ := hRV
  have hno : NoChain fun a => Φ (G a) := by
    rintro ⟨x, hx, hx'⟩
    have h1 : ∀ m k, le (Φ (G (x m))) (Φ (G (x (m + k)))) := fun m k => by
      induction k with
      | zero => exact RT.le_refl _
      | succ k ih => exact RT.le_trans ih (hx' _)
    have h2 : ∃ n, x n < x (n + 1) := by
      by_contra hcon
      push Not at hcon
      have h3 : StrictAnti x := strictAnti_nat_of_succ_lt fun n =>
        lt_of_le_of_ne (hcon n) fun e => absurd (hx e) (by simp)
      have hw := wellFounded_iff_isEmpty_descending_chain.1
        (wellFounded_lt (α := κ.ord.ToType))
      exact hw.false ⟨x, fun n => h3 n.lt_succ_self⟩
    obtain ⟨n, hn⟩ := h2
    exact hG' _ _ hn (hΦ' _ _ (h1 n 1))
  have hQ : FamQ κ := ⟨fun a => Φ (G a), fun a => (hΦ _ (hG a)).1, fun a => (hΦ _ (hG a)).2, hno⟩
  refine ⟨fun ι hι => ?_, hQ⟩
  have hreg := isRegularCardinalOrder_ord hκ.isRegular
  have hM : ℵ₀ < #κ.ord.ToType := by rw [mk_ord_toType]; exact hκ.aleph0_lt
  obtain ⟨S, hS, -, hS'⟩ := exists_disjoint_stationary hM
  rw [← mk_ord_toType κ] at hι
  obtain ⟨e⟩ := hι
  refine ⟨fun i => mk (S (e i)) fun a => Φ (G a), fun i => rigid_mk (fun a => (hΦ _ (hG a)).1) ?_,
    fun i => card_mk_le hκ.aleph0_lt.le ((mk_set_le _).trans_eq (mk_ord_toType κ)) fun a =>
      (hΦ _ (hG a)).2.le, fun i j hij => ?_⟩
  · rintro ⟨x, hx, hx'⟩
    exact hno ⟨fun n => x n, Subtype.val_injective.comp hx, hx'⟩
  · by_contra hne
    have hdis := Set.disjoint_left.1 (hS' _ _ (e.injective.ne hne))
    obtain ⟨σ, hσ⟩ := hij
    have hlt : ∀ a : S (e i), (σ a).1 < a.1 := fun a => by
      rcases lt_trichotomy (σ a).1 a.1 with h1 | h1 | h1
      · exact h1
      · exact absurd (h1 ▸ (σ a).2) (hdis a.2)
      · exact absurd (hΦ' _ _ (hσ a)) (hG' _ _ h1)
    classical
    refine KrillMinorClass.not_injOn_regressive hM (hS (e i))
      (fun a => if ha : a ∈ S (e i) then [(σ ⟨a, ha⟩).1] else []) ?_ ?_
    · intro a ha b hb
      simp only [ha, ↓reduceDIte, List.mem_singleton] at hb
      rw [hb]; exact hlt ⟨a, ha⟩
    · intro a ha b hb hab
      simp only [ha, hb, ↓reduceDIte, List.cons.injEq, and_true] at hab
      exact congrArg Subtype.val (σ.injective (Subtype.ext hab))

/-- Below the first regular uncountable cardinal with `RV` all families exist. -/
theorem family_of_lt (κ : Cardinal.{u}) (hκ : ℵ₀ ≤ κ)
    (h : ∀ ρ ≤ κ, ℵ₀ < ρ → ρ.IsRegular → ¬ RV' ρ) : FamP κ ∧ (ℵ₀ < κ → FamQ κ) := by
  induction κ using WellFoundedLT.induction with
  | _ κ ih =>
    have ih' : ∀ μ < κ, ℵ₀ ≤ μ → FamP μ := fun μ hμ hμ' =>
      (ih μ hμ hμ' fun ρ hρ => h ρ (hρ.trans hμ.le)).1
    rcases hκ.eq_or_lt with rfl | hκ
    · exact ⟨famP_aleph0, fun h => absurd h (lt_irrefl _)⟩
    · by_cases hin : κ.IsInaccessible
      · obtain ⟨h1, h2⟩ := family_of_isInaccessible hin ih' (h κ le_rfl hκ hin.isRegular)
        exact ⟨h1, fun _ => h2⟩
      · refine ⟨fun ι hι => ?_, fun _ => ?_⟩
        · obtain ⟨S, h1, h2, h3⟩ := family_of_not_isInaccessible hκ ih' hin hι
          exact ⟨S, h1, fun i => (h2 i).le, h3⟩
        · obtain ⟨S, h1, h2, h3⟩ := family_of_not_isInaccessible hκ ih' hin (mk_ord_toType κ).le
          exact ⟨S, h1, h2, h3.noChain⟩

/-- The first regular uncountable cardinal with `RV` is strongly inaccessible. -/
theorem isInaccessible_of_RV {ρ : Cardinal.{u}} (hρ : ℵ₀ < ρ) (hRV : RV' ρ)
    (h : ∀ μ < ρ, ℵ₀ < μ → μ.IsRegular → ¬ RV' μ) : ρ.IsInaccessible := by
  by_contra hin
  obtain ⟨S, -, h2, h3⟩ := family_of_not_isInaccessible hρ (fun μ hμ hμ' =>
    (family_of_lt μ hμ' fun ρ' hρ' => h ρ' (hρ'.trans_lt hμ)).1) hin (mk_ord_toType ρ).le
  obtain ⟨a, b, hab, hle⟩ := hRV S h2
  exact hab.ne (h3 a b hle)

end KrillTreeErdosPosa
