import Conjectures.Erdos596EdgeRamsey.Basic
import Mathlib.Data.Finset.Sort

/-!
# Finite homogeneous sets for infinite palettes

The Erdős–Rado partition relation in the form that the constructions use. `exists_endHomogeneous`
is the step with least representatives, `erdosRado_pairs` gives finite homogeneous sets of every
size in a well-ordered set of cardinality `(2 ^ λ)⁺`, and `exists_homogeneous` treats tuples of any
fixed length (with no bound on the cardinality).
-/

namespace Erdos596EdgeRamsey

open Cardinal Set

universe u

/-- Let `f` color pairs of an `n`-tuple and a later point. If `J` is larger than the number of
partial color patterns on proper initial segments of `W`, then `J` contains a copy of `W` on which
the color does not depend on the last point. -/
lemma exists_endHomogeneous {W J L : Type u} [LinearOrder W] [WellFoundedLT W] [LinearOrder J]
    [WellFoundedLT J] (n : ℕ) (f : (Fin n → J) → J → L)
    (hJ : #(Σ ξ : W, (Fin n → Iio ξ) → L) < #J) :
    ∃ (g : W → J) (u : J), StrictMono g ∧
      ∀ (x : Fin n → W) (ξ : W), (∀ i, x i < ξ) → f (g ∘ x) (g ξ) = f (g ∘ x) u := by
  classical
  have : Nonempty J := by
    by_contra h
    rw [not_nonempty_iff] at h
    rw [mk_eq_zero J] at hJ
    exact absurd hJ not_lt_zero
  let S : J → W → (W → J) → Set J := fun u ξ g =>
    {y | (∀ η < ξ, g η < y) ∧ ∀ x : Fin n → W, (∀ i, x i < ξ) → f (g ∘ x) y = f (g ∘ x) u}
  have hS : ∀ u u' ξ g g', (∀ η < ξ, g η = g' η) →
      (∀ x : Fin n → W, (∀ i, x i < ξ) → f (g ∘ x) u = f (g ∘ x) u') → S u ξ g = S u' ξ g' := by
    intro u u' ξ g g' h1 h2
    have h3 : ∀ x : Fin n → W, (∀ i, x i < ξ) → g ∘ x = g' ∘ x := fun x hx =>
      funext fun i => h1 _ (hx i)
    ext y
    constructor
    · rintro ⟨h4, h5⟩
      refine ⟨fun η hη => h1 η hη ▸ h4 η hη, fun x hx => ?_⟩
      rw [← h3 x hx, h5 x hx, h2 x hx]
    · rintro ⟨h4, h5⟩
      refine ⟨fun η hη => (h1 η hη).symm ▸ h4 η hη, fun x hx => ?_⟩
      rw [h2 x hx, h3 x hx, h5 x hx]
  have hg : ∀ u : J, ∃ g : W → J, ∀ ξ, (S u ξ g).Nonempty → IsLeast (S u ξ g) (g ξ) := by
    intro u
    obtain ⟨g, hg⟩ := exists_stages (wellFounded_lt (α := W)) (Classical.arbitrary J)
      (fun ξ s x => (S u ξ s).Nonempty → IsLeast (S u ξ s) x) (fun ξ s => by
        by_cases h : (S u ξ s).Nonempty
        · exact ⟨wellFounded_lt.min _ h, fun _ =>
            ⟨wellFounded_lt.min_mem _ h, fun y hy => not_lt.1 (wellFounded_lt.not_lt_min _ hy)⟩⟩
        · exact ⟨u, fun h' => absurd h' h⟩)
    refine ⟨g, fun ξ => ?_⟩
    have := hg ξ
    rwa [hS u u ξ _ g (fun η hη => before_of hη) fun _ _ => rfl] at this
  choose g hg using hg
  by_cases hc : ∃ u, ∀ ξ, g u ξ < u
  · obtain ⟨u, hu⟩ := hc
    have h1 : ∀ ξ, IsLeast (S u ξ (g u)) (g u ξ) := fun ξ =>
      hg u ξ ⟨u, fun η _ => hu η, fun _ _ => rfl⟩
    exact ⟨g u, u, fun η ξ h => (h1 ξ).1.1 η h, fun x ξ hx => (h1 ξ).1.2 x hx⟩
  · exfalso
    push Not at hc
    have hm : ∀ u, ∃ ξ, u ≤ g u ξ ∧ ∀ η < ξ, g u η < u := by
      intro u
      have h : {ξ | u ≤ g u ξ}.Nonempty := hc u
      exact ⟨wellFounded_lt.min _ h, wellFounded_lt.min_mem _ h, fun η hη =>
        not_le.1 fun h' => wellFounded_lt.not_lt_min {ξ | u ≤ g u ξ} h' hη⟩
    choose ξ hξ1 hξ2 using hm
    have hmem : ∀ u, ∀ η ≤ ξ u, IsLeast (S u η (g u)) (g u η) := fun u η hη =>
      hg u η ⟨u, fun ζ hζ => hξ2 u ζ (hζ.trans_le hη), fun _ _ => rfl⟩
    have heq : ∀ u, g u (ξ u) = u := fun u =>
      le_antisymm ((hmem u _ le_rfl).2 ⟨hξ2 u, fun _ _ => rfl⟩) (hξ1 u)
    let code : J → Σ ξ : W, (Fin n → Iio ξ) → L := fun u => ⟨ξ u, fun x => f (fun i => g u (x i)) u⟩
    have hcode : Function.Injective code := by
      intro u u' h
      have key : ∀ (a b : Σ ξ : W, (Fin n → Iio ξ) → L), a = b → a.1 = b.1 ∧
          ∀ (x : Fin n → W) (h1 : ∀ i, x i < a.1) (h2 : ∀ i, x i < b.1),
            a.2 (fun i => ⟨x i, h1 i⟩) = b.2 (fun i => ⟨x i, h2 i⟩) := by
        rintro a b rfl
        exact ⟨rfl, fun _ _ _ => rfl⟩
      obtain ⟨h1, h2⟩ := key _ _ h
      change ξ u = ξ u' at h1
      have h3 : ∀ η, η ≤ ξ u → g u η = g u' η := by
        intro η
        induction η using WellFoundedLT.induction with
        | ind η ih =>
          intro hη
          have h4 : S u η (g u) = S u' η (g u') := by
            refine hS _ _ _ _ _ (fun ζ hζ => ih ζ hζ (hζ.le.trans hη)) fun x hx => ?_
            have h5 := h2 x (fun i => (hx i).trans_le hη) fun i => (hx i).trans_le (hη.trans h1.le)
            have h6 : (fun i => g u (x i)) = fun i => g u' (x i) := funext fun i =>
              ih _ (hx i) ((hx i).le.trans hη)
            change f (fun i => g u (x i)) u = f (fun i => g u' (x i)) u' at h5
            rw [← h6] at h5
            exact h5
          have h7 := hmem u η hη
          rw [h4] at h7
          exact h7.unique (hmem u' η (hη.trans h1.le))
      rw [← heq u, h3 _ le_rfl, h1, heq u']
    exact absurd (mk_le_of_injective hcode) (not_le.2 hJ)

/-- A set of size at least `h` in an infinite fiber. -/
lemma exists_fin_strictMono {J : Type*} [LinearOrder J] {s : Set J} (hs : s.Infinite) (h : ℕ) :
    ∃ g : Fin h → J, StrictMono g ∧ ∀ i, g i ∈ s := by
  obtain ⟨t, ht, htc⟩ := hs.exists_subset_card_eq h
  exact ⟨t.orderEmbOfFin htc, (t.orderEmbOfFin htc).strictMono, fun i =>
    ht (t.orderEmbOfFin_mem htc i)⟩

/-- **Erdős–Rado for pairs, finite homogeneous sets.** If `J` is a well-ordered set of cardinality
`(2 ^ λ)⁺`, then every coloring of its pairs with `λ` colors has homogeneous sets of every finite
size. -/
theorem erdosRado_pairs {J L : Type u} [LinearOrder J] [WellFoundedLT J] (hL : ℵ₀ ≤ #L)
    (hJ : #J = Order.succ ((2 : Cardinal.{u}) ^ #L)) (f : J → J → L) (h : ℕ) :
    ∃ (g : Fin h → J) (d : L), StrictMono g ∧ ∀ i j, i < j → f (g i) (g j) = d := by
  have h1 : #(Σ ξ : Ini (Order.succ #L), (Fin 1 → Iio ξ) → L) < #J := by
    rw [hJ, Order.lt_succ_iff, mk_sigma]
    have h2 : ∀ ξ : Ini (Order.succ #L), #((Fin 1 → Iio ξ) → L) ≤ 2 ^ #L := by
      intro ξ
      have h3 : #(Fin 1 → Iio ξ) ≤ #L := by
        rw [mk_congr (Equiv.funUnique (Fin 1) (Iio ξ))]
        exact Order.lt_succ_iff.1 (mk_Iio_ini ξ)
      have : Nonempty L := by
        rw [← mk_ne_zero_iff]
        exact (aleph0_pos.trans_le hL).ne'
      calc #((Fin 1 → Iio ξ) → L) = #L ^ #(Fin 1 → Iio ξ) := by simp
        _ ≤ #L ^ #L := power_le_power_left (mk_ne_zero L) h3
        _ = 2 ^ #L := power_self_eq hL
    refine (sum_le_sum _ _ h2).trans ?_
    rw [sum_const', mk_ini]
    have h3 : Order.succ #L ≤ 2 ^ #L := Order.succ_le_of_lt (cantor _)
    exact mul_le_of_le (hL.trans (cantor _).le) h3 le_rfl
  obtain ⟨g, u, hg, hu⟩ := exists_endHomogeneous 1 (fun x y => f (x 0) y) h1
  have h2 : #L < #(Ini (Order.succ #L)) := by rw [mk_ini]; exact Order.lt_succ _
  have : Infinite (Ini (Order.succ #L)) := infinite_iff.2 (hL.trans h2.le)
  obtain ⟨d, hd⟩ := exists_infinite_fiber (fun ξ : Ini (Order.succ #L) => f (g ξ) u) h2
  obtain ⟨e, he, hed⟩ := exists_fin_strictMono (Set.infinite_coe_iff.1 hd) h
  refine ⟨g ∘ e, d, hg.comp he, fun i j hij => ?_⟩
  exact (hu (fun _ => e i) (e j) fun _ => he hij).trans (hed i)

/-- **Erdős–Rado for tuples, finite homogeneous sets.** For every length `n` and every palette
there is a well-ordered set for which every coloring of the increasing `n`-tuples has homogeneous
sets of every finite size. -/
theorem exists_homogeneous (n : ℕ) (L : Type u) :
    ∃ (J : Type u) (_ : LinearOrder J) (_ : WellFoundedLT J), ∀ (f : (Fin n → J) → L) (h : ℕ),
      ∃ (g : Fin h → J) (d : L), StrictMono g ∧
        ∀ x : Fin n → Fin h, StrictMono x → f (g ∘ x) = d := by
  induction n with
  | zero =>
    refine ⟨Ini ℵ₀, inferInstance, inferInstance, fun f h => ?_⟩
    have : Infinite (Ini ℵ₀) := infinite_iff.2 (by rw [mk_ini])
    obtain ⟨g, hg, -⟩ := exists_fin_strictMono (Set.infinite_univ (α := Ini ℵ₀)) h
    exact ⟨g, f Fin.elim0, hg, fun x _ => congrArg f (Subsingleton.elim _ _)⟩
  | succ n ih =>
    obtain ⟨W, _, _, hW⟩ := ih
    refine ⟨Ini (Order.succ #(Σ ξ : W, (Fin n → Iio ξ) → L)), inferInstance, inferInstance,
      fun f h => ?_⟩
    obtain ⟨g, u, hg, hu⟩ := exists_endHomogeneous (W := W) n (fun x y => f (Fin.snoc x y))
      (by rw [mk_ini]; exact Order.lt_succ _)
    obtain ⟨e, d, he, hd⟩ := hW (fun x => f (Fin.snoc (g ∘ x) u)) h
    refine ⟨g ∘ e, d, hg.comp he, fun x hx => ?_⟩
    have h1 : (g ∘ e) ∘ x = Fin.snoc (g ∘ (e ∘ Fin.init x)) (g (e (x (Fin.last n)))) := by
      funext i
      refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [Fin.init]
    rw [h1]
    refine (hu (e ∘ Fin.init x) (e (x (Fin.last n))) fun i => he (hx i.castSucc_lt_last)).trans ?_
    exact hd (Fin.init x) fun i j hij => hx (Fin.castSucc_lt_castSucc_iff.2 hij)

end Erdos596EdgeRamsey
