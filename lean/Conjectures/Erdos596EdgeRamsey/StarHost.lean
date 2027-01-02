import Conjectures.Erdos596EdgeRamsey.Selection
import Mathlib.Order.Prod.Lex.Basic

/-!
# The first-difference graph of a family of stars

Sections 1–4 of `results/erdos-596-edge-ramsey/star-reduction.md`: the graph `starGraph` and the
first part of the theorem there.

A star on `P` is given by a center `z e` and a set of spokes `S e` that does not contain the center.
The vertices of the graph are pairs of a point of `P` and a binary function. The coordinates of the
functions are pairs of an element of a well-ordered set and a star, in lexicographic order, and the
second entry is the label of the coordinate.

* `exists_splits`: for a prescribed well-ordered sequence of stars, points whose first differences
  are labeled with the prescribed stars and whose edges have colors that depend only on the earlier
  position and the spoke.
* `exists_spoke_colors`: one choice of spoke colors for all well-ordered lists of bounded size.
-/

namespace Erdos596EdgeRamsey

open SimpleGraph Cardinal

universe u

/-! ## Upper bounds -/

/-- In a set of `τ⁺` elements of the initial ordinal `τ⁺` there is an element above any `τ` given
elements. -/
lemma exists_above {τ : Cardinal.{u}} (hτ : ℵ₀ ≤ τ) (M : Set (Ini (Order.succ τ)))
    (hM : #M = Order.succ τ) {ι : Type u} (hι : #ι ≤ τ) (a : ι → Ini (Order.succ τ)) :
    ∃ b ∈ M, ∀ i, a i < b := by
  by_contra! h
  have h1 : M ⊆ ⋃ i, Set.Iic (a i) := fun b hb => by
    obtain ⟨i, hi⟩ := h b hb
    exact Set.mem_iUnion.2 ⟨i, hi⟩
  have h2 : ∀ i, #(Set.Iic (a i)) ≤ τ := fun i => by
    have h3 : Set.Iic (a i) ⊆ Set.Iio (a i) ∪ {a i} := fun x hx =>
      (Set.mem_Iic.1 hx).lt_or_eq.imp Set.mem_Iio.2 id
    exact (mk_le_mk_of_subset h3).trans (mk_union_le_of hτ (Order.lt_succ_iff.1 (mk_Iio_ini _))
      ((mk_singleton _).le.trans (one_le_aleph0.trans hτ)))
  have h3 := (mk_le_mk_of_subset h1).trans (mk_iUnion_le_of hτ hι _ h2)
  rw [hM] at h3
  exact absurd h3 (not_le.2 (Order.lt_succ τ))

/-- A well-ordered set of size at most `τ` has a strictly monotone map into any set of `τ⁺` elements
of the initial ordinal `τ⁺`. -/
lemma exists_strictMono_into {τ : Cardinal.{u}} (hτ : ℵ₀ ≤ τ) (M : Set (Ini (Order.succ τ)))
    (hM : #M = Order.succ τ) {I : Type u} [LinearOrder I] [WellFoundedLT I] (hI : #I ≤ τ) :
    ∃ g : I → Ini (Order.succ τ), StrictMono g ∧ ∀ i, g i ∈ M := by
  obtain ⟨m, hm⟩ : M.Nonempty := by
    rw [← Set.nonempty_coe_sort, ← mk_ne_zero_iff, hM]
    exact (aleph0_pos.trans_le (hτ.trans (Order.le_succ τ))).ne'
  obtain ⟨g, hg⟩ := exists_stages (I := I) (r := (· < ·)) wellFounded_lt m
    (fun _ s b => b ∈ M ∧ ∀ j, s j < b) fun _ s => exists_above hτ M hM hI s
  refine ⟨g, fun i j hij => ?_, fun i => (hg i).1⟩
  have h1 := (hg j).2 i
  rwa [before_of hij] at h1

/-! ## First differences and the graph -/

section Graph

variable {P E : Type u} [LinearOrder E]

/-- The coordinates of the binary functions. The second entry is the label. -/
abbrev Coord (κ : Cardinal.{u}) (E : Type u) : Type u := Ini κ ×ₗ E

/-- At the first difference of `q` and `p`, which has the label `e`, the function `q` has the value
one and `p` the value zero. -/
def FirstDiff {κ : Cardinal.{u}} (e : E) (q p : Coord κ E → Bool) : Prop :=
  ∃ ξ : Coord κ E, (ofLex ξ).2 = e ∧ (∀ η < ξ, q η = p η) ∧ q ξ = true ∧ p ξ = false

lemma FirstDiff.unique {κ : Cardinal.{u}} {e e' : E} {q p : Coord κ E → Bool}
    (h : FirstDiff e q p) (h' : FirstDiff e' q p) : e = e' := by
  obtain ⟨ξ, rfl, h1, h2, h3⟩ := h
  obtain ⟨η, rfl, h4, h5, h6⟩ := h'
  rcases lt_trichotomy ξ η with h | h | h
  · have := h4 _ h
    simp_all
  · rw [h]
  · have := h1 _ h
    simp_all

lemma FirstDiff.asymm {κ : Cardinal.{u}} {e e' : E} {q p : Coord κ E → Bool}
    (h : FirstDiff e q p) : ¬ FirstDiff e' p q := by
  intro h'
  obtain ⟨ξ, rfl, h1, h2, h3⟩ := h
  obtain ⟨η, rfl, h4, h5, h6⟩ := h'
  rcases lt_trichotomy ξ η with h | h | h
  · have := h4 _ h
    simp_all
  · simp_all
  · have := h1 _ h
    simp_all

/-- The first vertex has the value one at the first difference and is at the center of the star there,
and the second one is at a spoke. -/
def StarArc {κ : Cardinal.{u}} (z : E → P) (S : E → Set P) (x y : P × (Coord κ E → Bool)) : Prop :=
  ∃ e, FirstDiff e x.2 y.2 ∧ x.1 = z e ∧ y.1 ∈ S e

lemma StarArc.asymm {κ : Cardinal.{u}} {z : E → P} {S : E → Set P}
    {x y : P × (Coord κ E → Bool)} (h : StarArc z S x y) : ¬ StarArc z S y x :=
  fun ⟨_, h', _⟩ => h.elim fun _ h => h.1.asymm h'

/-- The graph of Section 2. -/
def starGraph (κ : Cardinal.{u}) (z : E → P) (S : E → Set P) :
    SimpleGraph (P × (Coord κ E → Bool)) where
  Adj x y := StarArc z S x y ∨ StarArc z S y x
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h.elim (fun h => h.asymm h) fun h => h.asymm h⟩

end Graph

/-! ## Cylinders -/

section Splits

variable {P E Λ : Type u} [LinearOrder E]

/-- All functions that agree with the given one at the coordinates below a level. -/
def cyl {κ : Cardinal.{u}} (y : Ini κ × (Coord κ E → Bool)) : Set (Coord κ E → Bool) :=
  {q | ∀ ξ : Coord κ E, (ofLex ξ).1 < y.1 → q ξ = y.2 ξ}

omit [LinearOrder E] in
lemma self_mem_cyl {κ : Cardinal.{u}} (y : Ini κ × (Coord κ E → Bool)) : y.2 ∈ cyl y :=
  fun _ _ => rfl

omit [LinearOrder E] in
/-- At most `τ` nested cylinders contain a common cylinder. -/
lemma exists_common_cyl {τ : Cardinal.{u}} (hτ : ℵ₀ ≤ τ) {ι : Type u} [LinearOrder ι] (hι : #ι ≤ τ)
    (y : ι → Ini (Order.succ τ) × (Coord (Order.succ τ) E → Bool))
    (hy : ∀ i j, i < j → cyl (y j) ⊆ cyl (y i)) : ∃ y', ∀ i, cyl y' ⊆ cyl (y i) := by
  classical
  obtain ⟨b, -, hb⟩ := exists_above hτ Set.univ (by rw [mk_univ, mk_ini]) hι fun i => (y i).1
  have hcomp : ∀ i j (ξ : Coord (Order.succ τ) E), (ofLex ξ).1 < (y i).1 → (ofLex ξ).1 < (y j).1 →
      (y i).2 ξ = (y j).2 ξ := by
    intro i j ξ hi hj
    rcases lt_trichotomy i j with h | h | h
    · exact (hy i j h (self_mem_cyl _) ξ hi).symm
    · rw [h]
    · exact hy j i h (self_mem_cyl _) ξ hj
  refine ⟨(b, fun ξ => if h : ∃ i, (ofLex ξ).1 < (y i).1 then (y h.choose).2 ξ else false),
    fun i q hq ξ hξ => ?_⟩
  have h1 : ∃ i, (ofLex ξ).1 < (y i).1 := ⟨i, hξ⟩
  have h2 := hq ξ (hξ.trans (hb i))
  rw [h2]
  simp only [dite_eq_left h1]
  exact hcomp _ _ _ h1.choose_spec hξ

/-! ## A prescribed sequence of splits -/

/-- The entries of a history before `α`. -/
noncomputable def trunc {Ω A : Type*} [LinearOrder Ω] [Inhabited A] (α : Ω) (h : Ω → A) : Ω → A :=
  fun γ => open scoped Classical in if γ < α then h γ else default

lemma trunc_of_lt {Ω A : Type*} [LinearOrder Ω] [Inhabited A] {α γ : Ω} (h : Ω → A) (hγ : γ < α) :
    trunc α h γ = h γ := ite_eq_left hγ

lemma trunc_trunc {Ω A : Type*} [LinearOrder Ω] [Inhabited A] {α γ : Ω} (h : Ω → A) (hγ : γ ≤ α) :
    trunc γ (trunc α h) = trunc γ h := by
  funext β
  by_cases hβ : β < γ
  · rw [trunc_of_lt _ hβ, trunc_of_lt _ hβ, trunc_of_lt _ (hβ.trans_le hγ)]
  · unfold trunc
    rw [ite_eq_right hβ, ite_eq_right hβ]

variable {κ : Cardinal.{u}} {Ω : Type u} [LinearOrder Ω]

/-- `h` is the list of the color maps recorded at the point `p` in the rounds before `α`. In round
`γ` the map is the one of the edges to the point chosen at the visit of the history of `p` at that
time. -/
def IsHistory [Inhabited Λ] (z : E → P) (a : Ω → E)
    (c : P × (Coord κ E → Bool) → P × (Coord κ E → Bool) → Λ)
    (q : Ω → (Ω → P → Λ) → Coord κ E → Bool) (α : Ω) (h : Ω → P → Λ) (p : Coord κ E → Bool) : Prop :=
  h = trunc α h ∧ ∀ γ < α, ∀ i, h γ i = c (z (a γ), q γ (trunc γ h)) (i, p)

/-- **The sequence of splits.** For every well-ordered sequence of stars and every coloring there are
points of the host as in Section 3. -/
theorem exists_splits [Inhabited Λ] [WellFoundedLT Ω] {τ : Cardinal.{u}} (hτ : ℵ₀ ≤ τ)
    (hΩ : #(Ω × (Ω → P → Λ)) ≤ τ) (z : E → P) (a : Ω → E)
    (c : P × (Coord (Order.succ τ) E → Bool) → P × (Coord (Order.succ τ) E → Bool) → Λ) :
    ∃ (q : Ω → Coord (Order.succ τ) E → Bool) (F : Ω → P → Λ), ∀ α β, α < β →
      FirstDiff (a α) (q α) (q β) ∧ ∀ i, c (z (a α), q α) (i, q β) = F α i := by
  classical
  let X := Coord (Order.succ τ) E → Bool
  obtain ⟨_, _⟩ := exists_wellFoundedLT (Ω → P → Λ)
  let N := Ω ×ₗ (Ω → P → Λ)
  have hN : #N ≤ τ := hΩ
  have hNlt : ∀ α β h h', α < β → (toLex (α, h) : N) < toLex (β, h') := fun α β h h' hαβ =>
    Prod.Lex.toLex_lt_toLex.2 (Or.inl hαβ)
  let St := X × (Ini (Order.succ τ) × X)
  let C : (N → St) → N → Set X := fun s n => {p | ∀ m < n, p ∈ cyl (s m).2}
  let Hist : (N → St) → N → X → Prop := fun s n p =>
    IsHistory z a c (fun γ h => (s (toLex (γ, h))).1) (ofLex n).1 (ofLex n).2 p
  let Good : N → (N → St) → St → Prop := fun n s x => (∃ y, cyl y ⊆ C s n) → cyl x.2 ⊆ C s n ∧
    ∀ p ∈ cyl x.2, Hist s n p → x.1 ∈ C s n ∧ Hist s n x.1 ∧ FirstDiff (a (ofLex n).1) x.1 p
  have hgood : ∀ n s, ∃ x, Good n s x := by
    intro n s
    by_cases hy : ∃ y, cyl y ⊆ C s n
    swap
    · exact ⟨⟨fun _ => false, ⟨((mk_ne_zero_iff.1 (by
        rw [mk_ini]; exact (aleph0_pos.trans_le (hτ.trans (Order.le_succ τ))).ne')) : Nonempty (Ini (Order.succ τ))).some,
          fun _ => false⟩⟩, fun h => absurd h hy⟩
    obtain ⟨⟨ℓ, p₀⟩, hy⟩ := hy
    obtain ⟨ℓ', -, hℓ⟩ := exists_above hτ Set.univ (by rw [mk_univ, mk_ini]) (ι := PUnit)
      (by rw [mk_punit]; exact one_le_aleph0.trans hτ) fun _ => ℓ
    have hℓ := hℓ PUnit.unit
    let ξ : Coord (Order.succ τ) E := toLex (ℓ, a (ofLex n).1)
    have hsub : ∀ b, cyl (ℓ', Function.update p₀ ξ b) ⊆ cyl (ℓ, p₀) := by
      intro b q hq η hη
      have h1 : η ≠ ξ := by
        rintro rfl
        exact lt_irrefl _ hη
      rw [hq η (hη.trans hℓ)]
      exact Function.update_of_ne h1 _ _
    by_cases hp : ∃ q ∈ cyl (ℓ', Function.update p₀ ξ true), Hist s n q
    · obtain ⟨q, hq1, hq2⟩ := hp
      refine ⟨⟨q, ℓ', Function.update p₀ ξ false⟩, fun _ => ⟨(hsub false).trans hy,
        fun p hp _ => ⟨hy (hsub true hq1), hq2, ξ, rfl, fun η hη => ?_, ?_, ?_⟩⟩⟩
      · have h1 : (ofLex η).1 < ℓ' := by
          rcases Prod.Lex.lt_iff.1 hη with h | h
          · exact h.trans hℓ
          · exact h.1 ▸ hℓ
        change q η = p η
        rw [hq1 η h1, hp η h1]
        change Function.update p₀ ξ true η = Function.update p₀ ξ false η
        rw [Function.update_of_ne hη.ne, Function.update_of_ne hη.ne]
      · change q ξ = true
        rw [hq1 ξ hℓ]
        exact Function.update_self _ _ _
      · rw [hp ξ hℓ]
        exact Function.update_self _ _ _
    · exact ⟨⟨p₀, ℓ', Function.update p₀ ξ true⟩, fun _ => ⟨(hsub true).trans hy,
        fun p hp' h => absurd ⟨p, hp', h⟩ hp⟩⟩
  obtain ⟨x₀, -⟩ : ∃ _ : St, True := by
    obtain ⟨b, -⟩ := exists_above hτ Set.univ (by rw [mk_univ, mk_ini]) (ι := PEmpty)
      (by simp) PEmpty.elim
    exact ⟨⟨fun _ => false, b, fun _ => false⟩, trivial⟩
  obtain ⟨s, hs⟩ := exists_stages (I := N) (r := (· < ·)) wellFounded_lt x₀ Good hgood
  have hCb : ∀ n, C (before (· < ·) x₀ s n) n = C s n := by
    intro n
    ext p
    refine forall₂_congr fun m hm => ?_
    rw [before_of hm]
  have hHb : ∀ n p, Hist (before (· < ·) x₀ s n) n p ↔ Hist s n p := by
    intro n p
    refine and_congr Iff.rfl (forall₂_congr fun γ hγ => forall_congr' fun i => ?_)
    have h1 : before (· < ·) x₀ s n (toLex (γ, trunc γ (ofLex n).2)) = _ :=
      before_of (hNlt γ (ofLex n).1 _ (ofLex n).2 hγ)
    dsimp only
    rw [h1]
  have hs1 : ∀ n, (∃ y, cyl y ⊆ C s n) → cyl (s n).2 ⊆ C s n ∧ ∀ p ∈ cyl (s n).2, Hist s n p →
      (s n).1 ∈ C s n ∧ Hist s n (s n).1 ∧ FirstDiff (a (ofLex n).1) (s n).1 p := by
    intro n hy
    have h1 := hs n
    simp only [Good, hCb, hHb] at h1
    exact h1 hy
  have hnest : ∀ n, cyl (s n).2 ⊆ C s n := by
    intro n
    induction n using WellFoundedLT.induction with
    | _ n ih =>
      refine (hs1 n ?_).1
      obtain ⟨y, hy⟩ := exists_common_cyl hτ (ι := {m // m < n})
        ((mk_subtype_le _).trans hN) (fun m => (s m.1).2) fun i j hij q hq =>
          ih j.1 j.2 hq i.1 hij
      exact ⟨y, fun p hp m hm => hy ⟨m, hm⟩ hp⟩
  have hs2 : ∀ n, ∀ p ∈ cyl (s n).2, Hist s n p →
      (s n).1 ∈ C s n ∧ Hist s n (s n).1 ∧ FirstDiff (a (ofLex n).1) (s n).1 p := fun n =>
    (hs1 n ⟨_, hnest n⟩).2
  -- a point that survives
  obtain ⟨y, hy⟩ := exists_common_cyl hτ hN (fun n => (s n).2) fun i j hij q hq => hnest j hq i hij
  let p := y.2
  have hp : ∀ n, p ∈ cyl (s n).2 := fun n => hy n (self_mem_cyl y)
  -- its history
  let rec' : ∀ γ : Ω, (∀ β, β < γ → P → Λ) → P → Λ := fun γ f i =>
    c (z (a γ), (s (toLex (γ, trunc γ fun β => if h : β < γ then f β h else default))).1) (i, p)
  let F : Ω → P → Λ := (wellFounded_lt (α := Ω)).fix rec'
  have hF : ∀ γ i, F γ i = c (z (a γ), (s (toLex (γ, trunc γ F))).1) (i, p) := by
    intro γ i
    have h1 : F γ = rec' γ fun β _ => F β := (wellFounded_lt (α := Ω)).fix_eq rec' γ
    have h2 : trunc γ (fun β => if _ : β < γ then F β else default) = trunc γ F := by
      funext β
      by_cases hβ : β < γ
      · rw [trunc_of_lt _ hβ, trunc_of_lt _ hβ, dite_eq_left hβ]
      · unfold trunc
        rw [ite_eq_right hβ, ite_eq_right hβ]
    rw [h1]
    simp only [rec', h2]
  have hpH : ∀ α, Hist s (toLex (α, trunc α F)) p := by
    intro α
    refine ⟨(trunc_trunc F le_rfl).symm, fun γ hγ i => ?_⟩
    change trunc α F γ i = c (z (a γ), (s (toLex (γ, trunc γ (trunc α F)))).1) (i, p)
    have hγ' : γ < α := hγ
    rw [trunc_of_lt F hγ', trunc_trunc F hγ'.le]
    exact hF γ i
  let q : Ω → X := fun α => (s (toLex (α, trunc α F))).1
  have hq : ∀ α, q α ∈ C s (toLex (α, trunc α F)) ∧ Hist s (toLex (α, trunc α F)) (q α) := fun α =>
    have h1 := hs2 _ p (hp _) (hpH α)
    ⟨h1.1, h1.2.1⟩
  refine ⟨q, F, fun α β hαβ => ?_⟩
  obtain ⟨hqC, -, hqH⟩ := hq β
  -- the later point has the same history in round `α`
  have hH : Hist s (toLex (α, trunc α F)) (q β) := by
    refine ⟨(trunc_trunc F le_rfl).symm, fun γ hγ i => ?_⟩
    have h1 := hqH γ (lt_trans hγ hαβ) i
    change trunc β F γ i = c (z (a γ), (s (toLex (γ, trunc γ (trunc β F)))).1) (i, q β) at h1
    change trunc α F γ i = c (z (a γ), (s (toLex (γ, trunc γ (trunc α F)))).1) (i, q β)
    have hγ' : γ < α := hγ
    rw [trunc_of_lt F (hγ'.trans hαβ), trunc_trunc F (hγ'.trans hαβ).le] at h1
    rw [trunc_of_lt F hγ', trunc_trunc F hγ'.le]
    exact h1
  refine ⟨(hs2 _ _ (hqC _ (hNlt _ _ _ _ hαβ)) hH).2.2, fun i => ?_⟩
  have h1 := hqH α hαβ i
  change trunc β F α i = c (z (a α), (s (toLex (α, trunc α (trunc β F)))).1) (i, q β) at h1
  rw [trunc_of_lt F hαβ, trunc_trunc F hαβ.le] at h1
  exact h1.symm

end Splits

/-! ## Repetition -/

/-- The graph of a list of stars. Two positions are adjacent if the center of the later star is a
spoke of the earlier one. -/
def listGraph {P E I : Type*} [LinearOrder I] (z : E → P) (S : E → Set P) (e : I → E) :
    SimpleGraph I where
  Adj α β := (α < β ∧ z (e β) ∈ S (e α)) ∨ (β < α ∧ z (e α) ∈ S (e β))
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h.elim (fun h => lt_irrefl _ h.1) fun h => lt_irrefl _ h.1⟩

/-- **One choice of spoke colors for all lists.** If the host is large enough, then every coloring
gives a choice of spoke colors for which the graph of every well-ordered list of at most `θ` stars
occurs as an induced subgraph with the colors of the list. -/
theorem exists_spoke_colors {P E Λ : Type u} [LinearOrder E] [WellFoundedLT E] [Nonempty Λ]
    (θ : Cardinal.{u}) : ∃ τ₀ : Cardinal.{u}, ℵ₀ ≤ τ₀ ∧ ∀ τ, τ₀ ≤ τ →
      ∀ (z : E → P) (S : E → Set P)
        (c : (starGraph (Order.succ τ) z S).edgeSet → Λ), ∃ d : ∀ e, S e → Λ,
        ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I], #I ≤ θ → ∀ e : I → E,
          ∃ f : listGraph z S e ↪g starGraph (Order.succ τ) z S,
            ∀ α β (_ : α < β) (h : z (e β) ∈ S (e α)) (h' : s(f α, f β) ∈
              (starGraph (Order.succ τ) z S).edgeSet), c ⟨s(f α, f β), h'⟩ = d (e α) ⟨_, h⟩ := by
  classical
  have : Inhabited Λ := ⟨Classical.arbitrary Λ⟩
  let μ : Cardinal.{u} := max (max ℵ₀ θ) (max #E #(E → P → Λ))
  have hμ : ℵ₀ ≤ μ := (le_max_left _ _).trans (le_max_left _ _)
  let J := Ini (Order.succ μ)
  let Ω := J ×ₗ E
  let τ₀ : Cardinal.{u} := max ℵ₀ #(Ω × (Ω → P → Λ))
  refine ⟨τ₀, le_max_left _ _, fun τ hτ z S c => ?_⟩
  let G := starGraph (Order.succ τ) z S
  let c' : P × (Coord (Order.succ τ) E → Bool) → P × (Coord (Order.succ τ) E → Bool) → Λ :=
    fun x y => if h : s(x, y) ∈ G.edgeSet then c ⟨s(x, y), h⟩ else default
  obtain ⟨q, F, hqF⟩ := exists_splits (Ω := Ω) ((le_max_left _ _).trans hτ)
    ((le_max_right _ _).trans hτ) z (fun ω => (ofLex ω).2) c'
  obtain ⟨v, hv⟩ := exists_big_fiber (isRegular_succ hμ) (mk_ini _)
    (Order.lt_succ_of_le ((le_max_right _ _).trans (le_max_right _ _)))
    fun (j : J) (e : E) => F (toLex (j, e))
  refine ⟨fun e i => v e i.1, fun I _ _ hI e => ?_⟩
  obtain ⟨g, hg1, hg2⟩ := exists_strictMono_into hμ _ hv
    (hI.trans ((le_max_right _ _).trans (le_max_left _ _)))
  let w : I → Ω := fun α => toLex (g α, e α)
  have hw : ∀ α β, α < β → w α < w β := fun α β h => Prod.Lex.toLex_lt_toLex.2 (Or.inl (hg1 h))
  have hdiff : ∀ α β, α < β → FirstDiff (e α) (q (w α)) (q (w β)) := fun α β h =>
    (hqF _ _ (hw α β h)).1
  let f : I → P × (Coord (Order.succ τ) E → Bool) := fun α => (z (e α), q (w α))
  have hadj : ∀ α β, α < β → (G.Adj (f α) (f β) ↔ z (e β) ∈ S (e α)) := by
    intro α β h
    constructor
    · rintro (⟨e', h1, -, h3⟩ | ⟨e', h1, -⟩)
      · rw [(hdiff α β h).unique h1]
        exact h3
      · exact absurd h1 (hdiff α β h).asymm
    · exact fun h1 => Or.inl ⟨e α, hdiff α β h, rfl, h1⟩
  have hinj : Function.Injective f := by
    intro α β h
    have h1 : q (w α) = q (w β) := congrArg Prod.snd h
    rcases lt_trichotomy α β with h2 | h2 | h2
    · have h3 := hdiff α β h2
      rw [h1] at h3
      exact absurd h3 h3.asymm
    · exact h2
    · have h3 := hdiff β α h2
      rw [h1] at h3
      exact absurd h3 h3.asymm
  refine ⟨⟨⟨f, hinj⟩, fun {α β} => ?_⟩, fun α β h h1 h' => ?_⟩
  · change G.Adj (f α) (f β) ↔ _
    rcases lt_trichotomy α β with h | h | h
    · rw [hadj α β h]
      exact ⟨fun h1 => Or.inl ⟨h, h1⟩, fun h1 => h1.elim (fun h1 => h1.2)
        fun h1 => absurd h1.1 h.not_gt⟩
    · subst h
      exact ⟨fun h => absurd rfl h.ne, fun h => absurd rfl h.ne⟩
    · rw [G.adj_comm, hadj β α h]
      exact ⟨fun h1 => Or.inr ⟨h, h1⟩, fun h1 => h1.elim (fun h1 => absurd h1.1 h.not_gt)
        fun h1 => h1.2⟩
  · have h2 := (hqF _ _ (hw α β h)).2 (z (e β))
    have h3 : F (w α) = v (e α) := congrFun (hg2 α : _ = v) (e α)
    have h4 : c' (f α) (f β) = c ⟨s(f α, f β), h'⟩ := dite_eq_left h'
    change c' (f α) (f β) = F (w α) (z (e β)) at h2
    rw [h3, h4] at h2
    exact h2

end Erdos596EdgeRamsey
