import Conjectures.KrillTreeErdosPosa.Forest
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal

/-!
# Extending good maps

The transfinite induction in the proof of Theorem 5.2 of the written proof, which adapts Krill's
proof of his Theorem 1.9. Let `T` be a tame rooted tree with root `o`. A good map embeds a part of
`T - o` in a graph `Γ` such that every branch at a vertex of this part has an embedding that
starts with the chosen image. The theorem `Good.extend_le` extends a good map from a small closed
set by at most `μ` further vertices, for regular `μ`. Larger sets are treated in
`Conjectures.KrillTreeErdosPosa.Tame`.
-/

universe u

namespace KrillTreeErdosPosa

open Set Cardinal Order Forest

theorem card_Iio_ord {c : Cardinal.{u}} (i : c.ord.ToType) : #(Iio i) < c := by
  have := mk_Iio_lt i (by simp)
  rwa [mk_ord_toType] at this

/-! ### Closures -/

section Closure

variable {V : Type u}

/-- The least set that contains `A` and, with each of its elements `x`, the set `N x`. -/
def Cl (N : V → Set V) (A : Set V) : Set V :=
  {x | ∃ a ∈ A, Relation.ReflTransGen (fun x y => y ∈ N x) a x}

theorem subset_Cl (N : V → Set V) (A : Set V) : A ⊆ Cl N A := fun a ha => ⟨a, ha, .refl⟩

theorem Cl_closed (N : V → Set V) (A : Set V) : ∀ x ∈ Cl N A, N x ⊆ Cl N A := by
  rintro x ⟨a, ha, h⟩ y hy
  exact ⟨a, ha, h.tail hy⟩

theorem Cl_subset {N : V → Set V} {A U : Set V} (hA : A ⊆ U) (hU : ∀ x ∈ U, N x ⊆ U) :
    Cl N A ⊆ U := by
  rintro x ⟨a, ha, h⟩
  induction h with
  | refl => exact hA ha
  | tail _ h ih => exact hU _ ih h

theorem Cl_mono {N N' : V → Set V} {A A' : Set V} (hN : ∀ x, N x ⊆ N' x) (hA : A ⊆ A') :
    Cl N A ⊆ Cl N' A' :=
  Cl_subset (hA.trans (subset_Cl _ _)) fun x hx => (hN x).trans (Cl_closed _ _ x hx)

theorem card_Cl_lt {μ : Cardinal.{u}} (hμ : μ.IsRegular) (hμ' : ℵ₀ < μ) {N : V → Set V}
    (hN : ∀ x, #(N x) < μ) {A : Set V} (hA : #A < μ) : #(Cl N A) < μ := by
  let S : ℕ → Set V := Nat.rec (motive := fun _ => Set V) A fun _ S => S ∪ ⋃ x ∈ S, N x
  have hS : ∀ n : ℕ, #(S n : Set V) < μ := by
    intro n
    induction n with
    | zero => exact hA
    | succ n ih =>
      refine (mk_union_le _ _).trans_lt (add_lt_of_lt hμ.aleph0_le ih ?_)
      exact (card_biUnion_lt_iff_forall_of_isRegular hμ ih).2 fun a _ => hN a
  have hsub : Cl N A ⊆ ⋃ n : ULift.{u} ℕ, S n.down := by
    refine Cl_subset (fun a ha => mem_iUnion.2 ⟨⟨0⟩, ha⟩) fun x hx y hy => ?_
    obtain ⟨⟨n⟩, hn⟩ := mem_iUnion.1 hx
    exact mem_iUnion.2 ⟨⟨n + 1⟩, Or.inr (mem_biUnion hn hy)⟩
  exact (mk_le_mk_of_subset hsub).trans_lt
    ((card_iUnion_lt_iff_forall_of_isRegular hμ (by simpa using hμ')).2 fun n => hS n.down)

end Closure

/-! ### Tame trees and good maps -/

section Good

variable {V W : Type u} (T : Forest V) (Γ : SimpleGraph W) (o : V)

/-- A child `c` of a vertex `v` is `μ`-poor if its branch embeds in the branches at fewer than `μ`
children of `v`. -/
def Poor (μ : Cardinal.{u}) (c : V) : Prop :=
  #{c' | T.Child (T.par c) c' ∧ BLe T c T c'} < μ

/-- `T` is `lam`-tame if for every regular `μ ≥ lam` every vertex has fewer than `μ` children that
are `μ`-poor. -/
def Tame (lam : Cardinal.{u}) : Prop :=
  ∀ μ, lam ≤ μ → μ.IsRegular → ∀ v, #{c | T.Child v c ∧ Poor T μ c} < μ

/-- `g` embeds the branch at `u` in `Γ`. -/
def EmbOn (u : V) (g : V → W) : Prop :=
  InjOn g {x | T.Desc u x} ∧ ∀ x, T.Desc u x → x ≠ u → Γ.Adj (g (T.par x)) (g x)

/-- A good map on `S`. The value at the root `o` plays no role. -/
structure Good (S : Set V) (f : V → W) : Prop where
  inj : ∀ x ∈ S, ∀ y ∈ S, x ≠ o → y ≠ o → f x = f y → x = y
  adj : ∀ x ∈ S, T.par x ∈ S → x ≠ o → T.par x ≠ o → Γ.Adj (f (T.par x)) (f x)
  ext : ∀ u ∈ S, u ≠ o → ∃ g : V → W, g u = f u ∧ EmbOn T Γ u g

variable {T Γ o}

theorem Good.mono {S S' : Set V} {f : V → W} (h : Good T Γ o S f) (hS : S' ⊆ S) :
    Good T Γ o S' f :=
  ⟨fun x hx y hy => h.inj x (hS hx) y (hS hy), fun x hx hx' => h.adj x (hS hx) (hS hx'),
    fun u hu => h.ext u (hS hu)⟩

theorem Good.congr {S : Set V} {f f' : V → W} (h : Good T Γ o S f) (hf : EqOn f f' S) :
    Good T Γ o S f' := by
  refine ⟨fun x hx y hy => ?_, fun x hx hx' => ?_, fun u hu => ?_⟩
  · rw [← hf hx, ← hf hy]; exact h.inj x hx y hy
  · rw [← hf hx, ← hf hx']; exact h.adj x hx hx'
  · rw [← hf hu]; exact h.ext u hu

theorem Good.of_local {S : Set V} {f : V → W}
    (h : ∀ x ∈ S, ∀ y ∈ S, ∃ S', x ∈ S' ∧ y ∈ S' ∧ Good T Γ o S' f) : Good T Γ o S f := by
  refine ⟨fun x hx y hy => ?_, fun x hx hx' => ?_, fun u hu => ?_⟩
  · obtain ⟨S', h1, h2, h3⟩ := h x hx y hy
    exact h3.inj x h1 y h2
  · obtain ⟨S', h1, h2, h3⟩ := h x hx _ hx'
    exact h3.adj x h1 h2
  · obtain ⟨S', h1, _, h3⟩ := h u hu u hu
    exact h3.ext u h1

/-- Extension along a well-ordered increasing chain of sets. -/
theorem Good.chain {ι : Type u} [LinearOrder ι] [WellFoundedLT ι] {K₀ : Set V} {K : ι → Set V}
    (hK₀ : ∀ i, K₀ ⊆ K i) (hK : Monotone K)
    (H : ∀ i, ∀ f : V → W, Good T Γ o (K₀ ∪ ⋃ j : Iio i, K j) f →
      ∃ f' : V → W, Good T Γ o (K i) f' ∧ EqOn f f' (K₀ ∪ ⋃ j : Iio i, K j))
    {f : V → W} (hf : Good T Γ o K₀ f) :
    ∃ f' : V → W, Good T Γ o (K₀ ∪ ⋃ i, K i) f' ∧ EqOn f f' K₀ := by
  classical
  have H' : ∀ i, ∀ f : V → W, ∃ f' : V → W, Good T Γ o (K₀ ∪ ⋃ j : Iio i, K j) f →
      Good T Γ o (K i) f' ∧ EqOn f f' (K₀ ∪ ⋃ j : Iio i, K j) := fun i f => by
    by_cases h : Good T Γ o (K₀ ∪ ⋃ j : Iio i, K j) f
    · obtain ⟨f', h'⟩ := H i f h
      exact ⟨f', fun _ => h'⟩
    · exact ⟨f, fun h' => absurd h' h⟩
  choose E hE using H'
  let wf := wellFounded_lt (α := ι)
  -- the map before stage `i`, from the maps at earlier stages
  let G : ∀ i, (∀ j, j < i → V → W) → V → W := fun i ih x =>
    if x ∈ K₀ then f x else if h : ∃ j, j < i ∧ x ∈ K j then ih (wf.min {j | j < i ∧ x ∈ K j} h)
      (wf.min_mem {j | j < i ∧ x ∈ K j} h).1 x else f x
  let F : ι → V → W := wf.fix fun i ih => E i (G i ih)
  have hF : ∀ i, F i = E i (G i fun j _ => F j) := fun i => WellFounded.fix_eq _ _ _
  let fin : V → W := fun x =>
    if x ∈ K₀ then f x else if h : ∃ j, x ∈ K j then F (wf.min {j | x ∈ K j} h) x else f x
  have hfin : ∀ x ∈ K₀, fin x = f x := fun x hx => by simp [fin, hx]
  have hG : ∀ i, EqOn (G i fun j _ => F j) fin (K₀ ∪ ⋃ j : Iio i, K j) := by
    intro i x hx
    by_cases h0 : x ∈ K₀
    · simp [G, fin, h0]
    obtain ⟨⟨j, hj⟩, hxj⟩ := mem_iUnion.1 (hx.resolve_left h0)
    have h1 : ∃ j, j < i ∧ x ∈ K j := ⟨j, hj, hxj⟩
    have h2 : ∃ j, x ∈ K j := ⟨j, hxj⟩
    have h3 : wf.min {j | j < i ∧ x ∈ K j} h1 = wf.min {j | x ∈ K j} h2 := by
      have a1 := wf.min_mem {j | j < i ∧ x ∈ K j} h1
      have a2 := wf.min_mem {j | x ∈ K j} h2
      have b1 := wf.not_lt_min {j | x ∈ K j} a1.2
      have b2 := wf.not_lt_min {j | j < i ∧ x ∈ K j} ⟨(not_lt.1 b1).trans_lt a1.1, a2⟩
      exact le_antisymm (not_lt.1 b2) (not_lt.1 b1)
    simp only [G, fin, h0, h1, h2, ↓reduceIte, ↓reduceDIte, h3]
  have main : ∀ i, Good T Γ o (K i) fin := by
    intro i
    induction i using WellFoundedLT.induction with
    | _ i ih =>
      have h1 : Good T Γ o (K₀ ∪ ⋃ j : Iio i, K j) fin := by
        by_cases hi : ∃ j, j < i
        · obtain ⟨j₀, hj₀⟩ := hi
          have hx : ∀ x ∈ K₀ ∪ ⋃ j : Iio i, K j, ∃ j, j < i ∧ x ∈ K j := by
            rintro x (hx | hx)
            · exact ⟨j₀, hj₀, hK₀ _ hx⟩
            · obtain ⟨j, hj⟩ := mem_iUnion.1 hx
              exact ⟨j, j.2, hj⟩
          refine Good.of_local fun x hx' y hy' => ?_
          obtain ⟨j, hj, hxj⟩ := hx x hx'
          obtain ⟨k, hk, hyk⟩ := hx y hy'
          exact ⟨K (max j k), hK (le_max_left _ _) hxj, hK (le_max_right _ _) hyk,
            ih _ (max_lt hj hk)⟩
        · have he : K₀ ∪ ⋃ j : Iio i, K j = K₀ := by
            rw [union_eq_left]
            exact iUnion_subset fun j => absurd ⟨j.1, j.2⟩ hi
          rw [he]
          exact hf.congr fun x hx => (hfin x hx).symm
      have h2 := hE i _ (h1.congr (hG i).symm)
      rw [← hF] at h2
      refine h2.1.congr fun x hx => ?_
      by_cases hx' : x ∈ K₀ ∪ ⋃ j : Iio i, K j
      · rw [← h2.2 hx', hG i hx']
      · have h0 : x ∉ K₀ := fun h => hx' (Or.inl h)
        have h3 : ∃ j, x ∈ K j := ⟨i, hx⟩
        have h4 : wf.min {j | x ∈ K j} h3 = i := by
          refine le_antisymm (not_lt.1 (wf.not_lt_min {j | x ∈ K j} hx)) (not_lt.1 fun h => hx' ?_)
          exact Or.inr (mem_iUnion.2 ⟨⟨_, h⟩, wf.min_mem {j | x ∈ K j} h3⟩)
        simp only [fin, h0, h3, ↓reduceIte, ↓reduceDIte, h4]
  refine ⟨fin, ?_, fun x hx => (hfin x hx).symm⟩
  by_cases hι : Nonempty ι
  · obtain ⟨i₀⟩ := hι
    have hx : ∀ x ∈ K₀ ∪ ⋃ j, K j, ∃ j, x ∈ K j := by
      rintro x (hx | hx)
      · exact ⟨i₀, hK₀ _ hx⟩
      · exact mem_iUnion.1 hx
    refine Good.of_local fun x hx' y hy' => ?_
    obtain ⟨j, hxj⟩ := hx x hx'
    obtain ⟨k, hyk⟩ := hx y hy'
    exact ⟨K (max j k), hK (le_max_left _ _) hxj, hK (le_max_right _ _) hyk, main _⟩
  · have he : K₀ ∪ ⋃ j, K j = K₀ := by
      rw [union_eq_left]
      exact iUnion_subset fun j => absurd ⟨j⟩ hι
    rw [he]
    exact hf.congr fun x hx => (hfin x hx).symm

/-- The neighbourhood used for the `μ`-closure: the parent and the `μ`-poor children. -/
def nbh (T : Forest V) (μ : Cardinal.{u}) (x : V) : Set V :=
  insert (T.par x) {c | T.Child x c ∧ Poor T μ c}

theorem card_nbh_lt {lam μ : Cardinal.{u}} (hT : Tame T lam) (h : lam ≤ μ) (hμ : μ.IsRegular) (x : V) :
    #(nbh T μ x) < μ := by
  refine (mk_insert_le).trans_lt (add_lt_of_lt hμ.aleph0_le (hT μ h hμ x) ?_)
  exact one_lt_aleph0.trans_le hμ.aleph0_le

/-- The hypothesis on the root: a branch at a rich child of the root embeds outside every small
set. -/
def RootRich (T : Forest V) (Γ : SimpleGraph W) (o : V) : Prop :=
  ∀ μ : Cardinal.{u}, ∀ c, T.Child o c → ¬ Poor T μ c → ∀ Z : Set W, #Z < μ →
    ∃ g : V → W, EmbOn T Γ c g ∧ ∀ x, T.Desc c x → g x ∉ Z

/-- Adding the branch at a rich child. -/
theorem Good.add_branch (hroot : RootRich T Γ o) {μ : Cardinal.{u}} {U : Set V}
    (hU : ∀ x ∈ U, T.par x ∈ U) (hUc : #U < μ) {f : V → W}
    (hf : Good T Γ o U f) {v : V} (hv : v ∉ U) (hp : T.par v ∈ U) (hl : T.lev v ≠ 0)
    (hrich : ¬ Poor T μ v) :
    ∃ f' : V → W, Good T Γ o (U ∪ {x | T.Desc v x}) f' ∧ EqOn f f' U := by
  classical
  have hZ : #(f '' U) < μ := mk_image_le.trans_lt hUc
  have hdisj : ∀ x, T.Desc v x → x ∉ U := by
    rintro x ⟨n, hn⟩ hx
    apply hv
    rw [← hn]
    clear hn
    induction n with
    | zero => exact hx
    | succ n ih => rw [Function.iterate_succ_apply']; exact hU _ ih
  have hg : ∃ g : V → W, EmbOn T Γ v g ∧ (∀ x, T.Desc v x → g x ∉ f '' U) ∧
      (T.par v ≠ o → Γ.Adj (f (T.par v)) (g v)) := by
    by_cases hpo : T.par v = o
    · obtain ⟨g, hg, hg'⟩ := hroot μ v ⟨hl, hpo⟩ hrich _ hZ
      exact ⟨g, hg, hg', fun h => absurd hpo h⟩
    · obtain ⟨g₀, hg₀, hinj, hadj⟩ := hf.ext _ hp hpo
      have : ∃ c', T.Child (T.par v) c' ∧ BLe T v T c' ∧ ∀ x, T.Desc c' x → g₀ x ∉ f '' U := by
        by_contra hcon
        push Not at hcon
        have hsel : ∀ c : {c' | T.Child (T.par v) c' ∧ BLe T v T c'}, ∃ x, T.Desc c x ∧
            g₀ x ∈ f '' U := fun c => hcon c.1 c.2.1 c.2.2
        choose x hx hxU using hsel
        have hle : #{c' | T.Child (T.par v) c' ∧ BLe T v T c'} ≤ #(f '' U) := by
          refine mk_le_of_injective (f := fun c => ⟨g₀ (x c), hxU c⟩) fun c c' h => ?_
          have h1 : x c = x c' := hinj (c.2.1.desc.trans (hx c)) (c'.2.1.desc.trans (hx c'))
            (congrArg Subtype.val h)
          exact Subtype.ext (disjoint_children c.2.1 c'.2.1 (hx c) (h1 ▸ hx c'))
        exact hrich (hle.trans_lt hZ)
      obtain ⟨c', hc', ⟨h, hh⟩, hc'U⟩ := this
      have hd : ∀ x, T.Desc v x → T.Desc (T.par v) (h x) := fun x hx =>
        hc'.desc.trans (hh.desc x hx)
      refine ⟨g₀ ∘ h, ⟨fun x hx y hy hxy => hh.inj hx hy (hinj (hd x hx) (hd y hy) hxy),
        fun x hx hne => ?_⟩, fun x hx => hc'U _ (hh.desc x hx), fun _ => ?_⟩
      · have h1 := hh.child x hx hne
        have h2 := hadj (h x) (hd x hx) fun e => by
          have h3 := (hh.desc x hx).lev_le
          have h4 := hc'.lev
          rw [e] at h3
          omega
        rwa [h1.2] at h2
      · have h2 := hadj c' hc'.desc hc'.ne.symm
        rw [hc'.2, hg₀] at h2
        simpa [hh.root] using h2
  obtain ⟨g, hg, hgU, hgv⟩ := hg
  let f' : V → W := fun x => if x ∈ U then f x else g x
  have h1 : ∀ x ∈ U, f' x = f x := fun x hx => by simp [f', hx]
  have h2 : ∀ x, T.Desc v x → f' x = g x := fun x hx => by simp [f', hdisj x hx]
  refine ⟨f', ⟨?_, ?_, ?_⟩, fun x hx => (h1 x hx).symm⟩
  · rintro x (hx | hx) y (hy | hy) hxo hyo hxy
    · rw [h1 x hx, h1 y hy] at hxy
      exact hf.inj x hx y hy hxo hyo hxy
    · rw [h1 x hx, h2 y hy] at hxy
      exact absurd ⟨x, hx, hxy⟩ (hgU y hy)
    · rw [h2 x hx, h1 y hy] at hxy
      exact absurd ⟨y, hy, hxy.symm⟩ (hgU x hx)
    · rw [h2 x hx, h2 y hy] at hxy
      exact hg.1 hx hy hxy
  · rintro x (hx | hx) _ hxo hpo
    · rw [h1 x hx, h1 _ (hU x hx)]
      exact hf.adj x hx (hU x hx) hxo hpo
    · rw [h2 x hx]
      by_cases hxv : x = v
      · subst hxv
        rw [h1 _ hp]
        exact hgv hpo
      · rw [h2 _ (hx.of_ne hxv).2]
        exact hg.2 x hx hxv
  · rintro u (hu | hu) huo
    · rw [h1 u hu]; exact hf.ext u hu huo
    · rw [h2 u hu]
      refine ⟨g, rfl, hg.1.mono fun x hx => hu.trans hx, fun x hx hne => hg.2 x (hu.trans hx) ?_⟩
      rintro rfl
      exact hdisj x (T.desc_refl x) (by
        exfalso
        have e1 := hu.lev_le
        have e2 := (hx.child hne).lev
        have e3 := (hx.of_ne hne).2.lev_le
        omega)

variable {lam : Cardinal.{u}}

/-- Adding one vertex to a closed set. -/
theorem Good.add_vertex (hroot : RootRich T Γ o) (ho : ∀ v, T.lev v = 0 ↔ v = o) (hT : Tame T lam)
    (hlam : ℵ₀ < lam) {μ : Cardinal.{u}} (hμ : μ.IsRegular) (hlμ : lam ≤ μ) {U : Set V} (hoU : o ∈ U)
    (hU : ∀ x ∈ U, nbh T μ x ⊆ U) (hUc : #U < μ) {f : V → W} (hf : Good T Γ o U f) (v : V) :
    ∃ f' : V → W, Good T Γ o (Cl (nbh T μ) (insert v U)) f' ∧ EqOn f f' U := by
  induction h : T.lev v using Nat.strong_induction_on generalizing v with
  | _ n ih =>
    by_cases hvU : v ∈ U
    · exact ⟨f, hf.mono (Cl_subset (insert_subset hvU le_rfl) hU), fun _ _ => rfl⟩
    have hl : T.lev v ≠ 0 := fun h0 => hvU (((ho v).1 h0).symm ▸ hoU)
    obtain ⟨f₁, hf₁, hff₁⟩ := ih (T.lev (T.par v)) (by have := T.lev_par v hl; omega) (T.par v) rfl
    let U₁ := Cl (nbh T μ) (insert (T.par v) U)
    have hUU₁ : U ⊆ U₁ := (subset_insert _ _).trans (subset_Cl _ _)
    have hU₁ : ∀ x ∈ U₁, nbh T μ x ⊆ U₁ := Cl_closed _ _
    have hU₁c : #U₁ < μ := by
      refine card_Cl_lt hμ (hlam.trans_le hlμ) (card_nbh_lt hT hlμ hμ) ?_
      exact mk_insert_le.trans_lt (add_lt_of_lt hμ.aleph0_le hUc
        (one_lt_aleph0.trans_le hμ.aleph0_le))
    have hpU₁ : T.par v ∈ U₁ := subset_Cl _ _ (mem_insert _ _)
    by_cases hv₁ : v ∈ U₁
    · exact ⟨f₁, hf₁.mono (Cl_subset (insert_subset hv₁ hUU₁) hU₁), hff₁⟩
    have hrich : ¬ Poor T μ v := fun hp => hv₁ (hU₁ _ hpU₁ (Or.inr ⟨⟨hl, rfl⟩, hp⟩))
    obtain ⟨f₂, hf₂, hff₂⟩ := Good.add_branch hroot (fun x hx => hU₁ x hx (Or.inl rfl)) hU₁c hf₁ hv₁
      hpU₁ hl hrich
    refine ⟨f₂, hf₂.mono (Cl_subset (insert_subset (Or.inr (T.desc_refl v))
      (hUU₁.trans subset_union_left)) ?_), fun x hx => (hff₁ hx).trans (hff₂ (hUU₁ hx))⟩
    rintro x (hx | hx) y hy
    · exact Or.inl (hU₁ x hx hy)
    · rcases hy with rfl | hy
      · by_cases hxv : x = v
        · exact Or.inl (hxv ▸ hpU₁)
        · exact Or.inr (hx.of_ne hxv).2
      · exact Or.inr (hx.trans hy.1.desc)

/-- The case of at most `μ` new vertices. -/
theorem Good.extend_le (hroot : RootRich T Γ o) (ho : ∀ v, T.lev v = 0 ↔ v = o) (hT : Tame T lam)
    (hlam : ℵ₀ < lam) {μ : Cardinal.{u}} (hμ : μ.IsRegular) (hlμ : lam ≤ μ) {U : Set V} (hoU : o ∈ U)
    (hU : ∀ x ∈ U, nbh T μ x ⊆ U) (hUc : #U < μ) {f : V → W} (hf : Good T Γ o U f) (A : Set V)
    (hA : #A ≤ μ) : ∃ f' : V → W, Good T Γ o (U ∪ A) f' ∧ EqOn f f' U := by
  classical
  let ι := μ.ord.ToType
  obtain ⟨e, he⟩ : ∃ e : ι → V, A ⊆ range e := by
    rw [← mk_ord_toType μ] at hA
    obtain ⟨j⟩ := hA
    refine ⟨fun i => if h : ∃ a : A, j a = i then h.choose else o, fun a ha => ⟨j ⟨a, ha⟩, ?_⟩⟩
    have h : ∃ b : A, j b = j ⟨a, ha⟩ := ⟨_, rfl⟩
    simp only [h, ↓reduceDIte]
    exact congrArg Subtype.val (j.injective h.choose_spec)
  let K : ι → Set V := fun i => Cl (nbh T μ) (U ∪ e '' Iic i)
  have hK₀ : ∀ i, U ⊆ K i := fun i => subset_union_left.trans (subset_Cl _ _)
  have hKm : Monotone K := fun i j hij => Cl_mono (fun _ => le_rfl)
    (union_subset_union_right _ (image_mono (Iic_subset_Iic.2 hij)))
  have H : ∀ i, ∀ f : V → W, Good T Γ o (U ∪ ⋃ j : Iio i, K j) f →
      ∃ f' : V → W, Good T Γ o (K i) f' ∧ EqOn f f' (U ∪ ⋃ j : Iio i, K j) := by
    intro i f hf
    set L := U ∪ ⋃ j : Iio i, K j with hL
    have hLc : ∀ x ∈ L, nbh T μ x ⊆ L := by
      rintro x (hx | hx)
      · exact (hU x hx).trans subset_union_left
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hx
        exact ((Cl_closed _ _ x hj).trans (subset_iUnion (fun j : Iio i => K j) j)).trans
          subset_union_right
    have hLcard : #L < μ := by
      have hsub : L ⊆ Cl (nbh T μ) (U ∪ e '' Iio i) := by
        refine union_subset (subset_union_left.trans (subset_Cl _ _)) (iUnion_subset fun j => ?_)
        exact Cl_mono (fun _ => le_rfl)
          (union_subset_union_right _ (image_mono fun k hk => lt_of_le_of_lt (mem_Iic.1 hk) (mem_Iio.1 j.2)))
      refine (mk_le_mk_of_subset hsub).trans_lt (card_Cl_lt hμ (hlam.trans_le hlμ)
        (card_nbh_lt hT hlμ hμ) ((mk_union_le _ _).trans_lt (add_lt_of_lt hμ.aleph0_le hUc ?_)))
      exact mk_image_le.trans_lt (card_Iio_ord i)
    obtain ⟨f', hf', hff'⟩ := Good.add_vertex hroot ho hT hlam hμ hlμ (Or.inl hoU) hLc hLcard hf (e i)
    refine ⟨f', hf'.mono (Cl_mono (fun _ => le_rfl) ?_), hff'⟩
    refine union_subset (subset_union_left.trans (subset_insert _ _)) ?_
    rintro _ ⟨j, hj, rfl⟩
    rcases eq_or_lt_of_le (mem_Iic.1 hj) with rfl | hj
    · exact mem_insert _ _
    · exact Or.inr (Or.inr (mem_iUnion.2 ⟨⟨j, hj⟩, subset_Cl _ _
        (Or.inr (mem_image_of_mem _ self_mem_Iic))⟩))
  obtain ⟨f', hf', hff'⟩ := Good.chain hK₀ hKm H hf
  refine ⟨f', hf'.mono (union_subset_union_right _ fun a ha => ?_), hff'⟩
  obtain ⟨i, rfl⟩ := he ha
  exact mem_iUnion.2 ⟨i, subset_Cl _ _ (Or.inr (mem_image_of_mem _ self_mem_Iic))⟩

end Good

end KrillTreeErdosPosa
