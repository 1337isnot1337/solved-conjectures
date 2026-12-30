import Conjectures.MinimalUpmd.Basic
import Mathlib.Data.Set.Card
import Mathlib.Order.Zorn

/-!
# Adding a marker set

The first half of Section 3 of the written proof: the set `Y'` of `addMarkers`, its nonemptiness and
the properties (W) and (M). The property (N) and Proposition 4 are in `MarkerLink`.
-/

namespace MinimalUpmd

open Set Topology
open scoped Pointwise unitInterval

variable {Γ : Type*} [Group Γ]

/-! ### Legal marker sets -/

/-- `c` is legal: the translates `gD`, `g ∈ c`, are pairwise disjoint, and every `gE` meets `c`. -/
def Legal (D E c : Set Γ) : Prop :=
  (∀ g ∈ c, ∀ h ∈ c, g ≠ h → Disjoint (g • D) (h • D)) ∧ ∀ g : Γ, (g • E ∩ c).Nonempty

/-- The translates `gD`, `g ∈ c`, are pairwise disjoint, in terms of elements. -/
def Packed (D c : Set Γ) : Prop :=
  ∀ g ∈ c, ∀ h ∈ c, ∀ d ∈ D, ∀ d' ∈ D, g * d = h * d' → g = h

lemma packed_iff {D c : Set Γ} :
    Packed D c ↔ ∀ g ∈ c, ∀ h ∈ c, g ≠ h → Disjoint (g • D) (h • D) := by
  constructor
  · intro H g hg h hh hne
    rw [disjoint_left]
    rintro _ ⟨d, hd, rfl⟩ ⟨d', hd', h'⟩
    exact hne (H g hg h hh d hd d' hd' h'.symm)
  · intro H g hg h hh d hd d' hd' he
    by_contra hne
    exact disjoint_left.1 (H g hg h hh hne) ⟨d, hd, rfl⟩ ⟨d', hd', he.symm⟩

lemma legal_iff {D E c : Set Γ} : Legal D E c ↔ Packed D c ∧ ∀ g, ∃ e ∈ E, g * e ∈ c := by
  rw [Legal, packed_iff]
  refine and_congr_right fun _ => forall_congr' fun g => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨e, he, rfl⟩, h⟩; exact ⟨e, he, h⟩
  · rintro ⟨e, he, h⟩; exact ⟨_, ⟨e, he, rfl⟩, h⟩

lemma Packed.mono {D D' c : Set Γ} (h : Packed D c) (hD : D' ⊆ D) : Packed D' c :=
  fun g hg k hk d hd d' hd' => h g hg k hk d (hD hd) d' (hD hd')

/-- Maximal subsets of `Z` with disjoint translates of `D`. -/
lemma exists_maximal_packed (Z : Set Γ) {D : Set Γ} (h1 : (1 : Γ) ∈ D) :
    ∃ H ⊆ Z, Packed D H ∧ ∀ g ∈ Z, ∃ h ∈ H, ∃ d ∈ D, ∃ d' ∈ D, g * d = h * d' := by
  obtain ⟨H, hH⟩ := zorn_subset {H : Set Γ | H ⊆ Z ∧ Packed D H} (by
    intro C hC hchain
    refine ⟨⋃₀ C, ⟨sUnion_subset fun H hH => (hC hH).1, ?_⟩, fun H hH => subset_sUnion_of_mem hH⟩
    rintro g ⟨A, hA, hg⟩ h ⟨B, hB, hh⟩
    rcases hchain.total hA hB with hAB | hAB
    · exact (hC hB).2 g (hAB hg) h hh
    · exact (hC hA).2 g hg h (hAB hh))
  refine ⟨H, hH.prop.1, hH.prop.2, fun g hg => ?_⟩
  by_contra! hno
  have hgH : g ∈ H := by
    refine hH.le_of_ge (y := insert g H) ⟨insert_subset hg hH.prop.1, ?_⟩ (subset_insert g H)
      (mem_insert g H)
    rintro a (rfl | ha) b (rfl | hb) d hd d' hd' he
    · rfl
    · exact absurd he (hno b hb d hd d' hd')
    · exact absurd he.symm (hno a ha d' hd' d hd)
    · exact hH.prop.2 a ha b hb d hd d' hd' he
  exact hno g hgH 1 h1 1 h1 rfl

/-- A maximal set for `D₁ ⊇ D` is legal if `E ⊇ D₁D₁⁻¹`. -/
lemma legal_of_maximal {D D₁ E c : Set Γ} (hD : D ⊆ D₁) (hE : D₁ * D₁⁻¹ ⊆ E) (hc : Packed D₁ c)
    (hmax : ∀ g, ∃ h ∈ c, ∃ d ∈ D₁, ∃ d' ∈ D₁, g * d = h * d') : Legal D E c := by
  refine legal_iff.2 ⟨hc.mono hD, fun g => ?_⟩
  obtain ⟨h, hh, d, hd, d', hd', he⟩ := hmax g
  refine ⟨d * d'⁻¹, hE (mul_mem_mul hd (inv_mem_inv.2 hd')), ?_⟩
  rwa [← mul_assoc, he, mul_inv_cancel_right]

/-! ### Writing a marker set into a coordinate -/

open scoped Classical in
/-- The point `(y, c)`: the set `c` is written into the marker coordinate `n`. -/
noncomputable def put (n : ℕ) (y : Config Γ) (c : Set Γ) : Config Γ :=
  fun g => ((y g).1, Function.update (y g).2 n (decide (g ∈ c)))

/-- The marker coordinates `n, n + 1, …` are blank. -/
def Blank (n : ℕ) (y : Config Γ) : Prop := ∀ g, ∀ i, n ≤ i → (y g).2 i = false

omit [Group Γ] in
@[simp] lemma proj_put (n : ℕ) (y : Config Γ) (c : Set Γ) : proj (put n y c) = proj y := rfl

omit [Group Γ] in
lemma put_congr {n : ℕ} {y y' : Config Γ} {c c' : Set Γ} {g : Γ} (h : y g = y' g)
    (hc : g ∈ c ↔ g ∈ c') : put n y c g = put n y' c' g := by
  rw [put, put, h, decide_eq_decide.2 hc]

omit [Group Γ] in
lemma put_mark {n : ℕ} {y : Config Γ} {c : Set Γ} {g : Γ} : (put n y c g).2 n = true ↔ g ∈ c := by
  simp [put]

/-- Blank the marker coordinate `n` of a symbol. -/
def erase (n : ℕ) (a : Symbol) : Symbol := (a.1, Function.update a.2 n false)

lemma continuous_erase (n : ℕ) : Continuous (erase n) :=
  continuous_fst.prodMk (continuous_snd.update n continuous_const)

omit [Group Γ] in
lemma erase_put {n : ℕ} {y : Config Γ} (hy : Blank n y) (c : Set Γ) (g : Γ) :
    erase n (put n y c g) = y g := by
  refine Prod.ext rfl ?_
  simp only [erase, put, Function.update_idem]
  rw [← hy g n le_rfl, Function.update_eq_self]

omit [Group Γ] in
lemma put_inj {n : ℕ} {y y' : Config Γ} (hy : Blank n y) (hy' : Blank n y') {c c' : Set Γ} {g : Γ}
    (h : put n y c g = put n y' c' g) : y g = y' g ∧ (g ∈ c ↔ g ∈ c') :=
  ⟨by rw [← erase_put hy c g, h, erase_put hy'], by rw [← put_mark (n := n) (y := y), h, put_mark]⟩

omit [Group Γ] in
lemma Blank.put {n : ℕ} {y : Config Γ} (hy : Blank n y) (c : Set Γ) : Blank (n + 1) (put n y c) := by
  intro g i hi
  simp only [MinimalUpmd.put]
  rw [Function.update_of_ne (by omega)]
  exact hy g i (by omega)

omit [Group Γ] in
lemma continuous_put (n : ℕ) (c : Set Γ) : Continuous fun y : Config Γ => put n y c :=
  continuous_pi fun g => (continuous_apply g).fst.prodMk
    ((continuous_apply g).snd.update n continuous_const)

/-- The set `Y'(Y, z*, S, D, E)` of all `(y, c)` with `y ∈ Y`, `c` legal, and the pattern of `z*` on
`S` at every place of `c`. The set `c` is written into the coordinate `n`. -/
def addMarkers (n : ℕ) (Y : Set (Config Γ)) (z : Config Γ) (S D E : Set Γ) : Set (Config Γ) :=
  {v | ∃ y ∈ Y, ∃ c, Legal D E c ∧ (∀ g ∈ c, ∀ s ∈ S, y (g * s) = z s) ∧ v = put n y c}

/-- A set of level `n` with the three properties for the finite sets `W`, `M`, `N`. -/
structure Level (n : ℕ) (Y : Set (Config Γ)) (W M N : Set Γ) : Prop where
  nonempty : Y.Nonempty
  blank : ∀ y ∈ Y, Blank n y
  finW : W.Finite
  finM : M.Finite
  finN : N.Finite
  oneW : (1 : Γ) ∈ W
  oneM : (1 : Γ) ∈ M
  oneN : (1 : Γ) ∈ N
  symM : M⁻¹ = M
  propW : PropW Y W
  propM : PropM Y M
  propN : PropN Y N

/-- The conditions (2) and (3) on the finite sets `S`, `B₁`, `D`, `E`, with `S⁺ = SN⁻¹`,
`Q = S(S⁺MN)⁻¹` and `D₁ = B₁D`. -/
structure Params (M N S B₁ D E : Set Γ) : Prop where
  finS : S.Finite
  finB : B₁.Finite
  finD : D.Finite
  finE : E.Finite
  oneS : (1 : Γ) ∈ S
  oneB : (1 : Γ) ∈ B₁
  card : 2 * (S * (S * N⁻¹ * M * N)⁻¹).ncard < B₁.ncard
  subD : S * N⁻¹ * M ∪ S * (S * N⁻¹ * M * N)⁻¹ * B₁⁻¹ ⊆ D
  subE : B₁ * D * (B₁ * D)⁻¹ * B₁ ⊆ E

section

variable {n : ℕ} {Y : Set (Config Γ)} {W M N S B₁ D E : Set Γ} {z : Config Γ}

namespace Params

lemma subSM (hN : (1 : Γ) ∈ N) (p : Params M N S B₁ D E) : S * M ⊆ D := by
  rintro _ ⟨s, hs, m, hm, rfl⟩
  refine p.subD (.inl (mul_mem_mul ?_ hm))
  simpa using mul_mem_mul hs (inv_mem_inv.2 hN)

lemma oneD (hM : (1 : Γ) ∈ M) (hN : (1 : Γ) ∈ N) (p : Params M N S B₁ D E) : (1 : Γ) ∈ D :=
  p.subSM hN (by simpa using mul_mem_mul p.oneS hM)

lemma subD₁ (p : Params M N S B₁ D E) : D ⊆ B₁ * D := fun d hd => by
  simpa using mul_mem_mul p.oneB hd

lemma subE' (p : Params M N S B₁ D E) : B₁ * D * (B₁ * D)⁻¹ ⊆ E := fun d hd => p.subE (by
  simpa using mul_mem_mul hd p.oneB)

lemma subDE (p : Params M N S B₁ D E) : D * D⁻¹ ⊆ E :=
  (mul_subset_mul p.subD₁ (inv_subset_inv.2 p.subD₁)).trans p.subE'

lemma oneE (hM : (1 : Γ) ∈ M) (hN : (1 : Γ) ∈ N) (p : Params M N S B₁ D E) : (1 : Γ) ∈ E :=
  p.subDE (by simpa using mul_mem_mul (p.oneD hM hN) (inv_mem_inv.2 (p.oneD hM hN)))

end Params

/-- Copies of `z` can be written at the places of a set with disjoint translates of `SM`. -/
lemma Level.exists_write (l : Level n Y W M N) (hz : z ∈ Y) {T c : Set Γ} (hT : (T * M) ⊆ D)
    (hc : Packed D c) {y : Config Γ} (hy : y ∈ Y) :
    ∃ v ∈ Y, (∀ g ∈ c, ∀ s ∈ T, v (g * s) = z s) ∧ ∀ g ∉ c * (T * M), v g = y g := by
  obtain ⟨v, hv, h1, h2⟩ := exists_glue l.propW.isClosed l.propM (fun g : c => (g : Γ) • T)
    (fun g => shift (g : Γ) z) (fun g => l.propW.shift_mem _ hz) hy (by
      intro g h hne
      rw [disjoint_left]
      rintro _ ⟨_, ⟨s, hs, rfl⟩, m, hm, rfl⟩ ⟨s', hs', he⟩
      refine hne (Subtype.ext (hc g g.2 h h.2 (s * m) (hT (mul_mem_mul hs hm)) s'
        (hT (by simpa using mul_mem_mul hs' l.oneM)) ?_))
      simpa [mul_assoc] using he.symm)
  refine ⟨v, hv, fun g hg s hs => ?_, fun g hg => h2 g fun i hi => hg ?_⟩
  · rw [h1 ⟨g, hg⟩ (g * s) ⟨s, hs, rfl⟩]
    simp [shift]
  · obtain ⟨_, ⟨s, hs, rfl⟩, m, hm, rfl⟩ := hi
    exact ⟨i, i.2, s * m, mul_mem_mul hs hm, by simp [mul_assoc]⟩

lemma addMarkers_nonempty (l : Level n Y W M N) (hz : z ∈ Y) (p : Params M N S B₁ D E) :
    (addMarkers n Y z S D E).Nonempty := by
  obtain ⟨c, -, h1, h2⟩ := exists_maximal_packed univ (p.subD₁ (p.oneD l.oneM l.oneN))
  have hc := legal_of_maximal p.subD₁ p.subE' h1 fun g => h2 g (mem_univ g)
  obtain ⟨y, hy⟩ := l.nonempty
  obtain ⟨v, hv, h3, -⟩ := l.exists_write hz (p.subSM l.oneN) (legal_iff.1 hc).1 hy
  exact ⟨_, v, hv, c, hc, h3, rfl⟩

/-! ### Property (W) -/

lemma PropW.mono {W' : Set Γ} (h : PropW Y W) (hW : W ⊆ W') : PropW Y W' := by
  obtain ⟨P, hc, hP⟩ := h
  exact ⟨(fun p : W' → Symbol => fun s : W => p ⟨s, hW s.2⟩) ⁻¹' P, hc.preimage (by fun_prop), hP⟩

lemma PropW.inter {Y' : Set (Config Γ)} (h : PropW Y W) (h' : PropW Y' W) : PropW (Y ∩ Y') W := by
  obtain ⟨P, hc, hP⟩ := h
  obtain ⟨P', hc', hP'⟩ := h'
  exact ⟨P ∩ P', hc.inter hc', fun y => by simp [hP, hP', forall_and]⟩

lemma isClosed_mark {X : Type*} [TopologicalSpace X] {f : X → Symbol} (hf : Continuous f) (n : ℕ)
    (b : Bool) : IsClosed {x | (f x).2 n = b} :=
  isClosed_eq ((continuous_apply n).comp hf.snd) continuous_const

lemma addMarkers_eq (hY : ∀ y ∈ Y, Blank n y) : addMarkers n Y z S D E =
    {v | (fun g => erase n (v g)) ∈ Y} ∩
    ({v | ∀ g, ∀ u ∈ D * D⁻¹, u ≠ 1 → (v (g * 1)).2 n = false ∨ (v (g * u)).2 n = false} ∩
    ({v | ∀ g, ∃ e ∈ E, (v (g * e)).2 n = true} ∩
    {v | ∀ g, ∀ s ∈ S, (v (g * 1)).2 n = false ∨ erase n (v (g * s)) = z s})) := by
  ext v
  constructor
  · rintro ⟨y, hy, c, hc, h, rfl⟩
    rw [legal_iff] at hc
    have he : (fun g => erase n (put n y c g)) = y := funext (erase_put (hY y hy) c)
    refine ⟨by simpa only [mem_ofPred_eq, he] using hy, fun g u hu hu1 => ?_, fun g => ?_,
      fun g s hs => ?_⟩
    · by_contra! hcon
      simp only [ne_eq, Bool.not_eq_false, put_mark, mul_one] at hcon
      obtain ⟨d, hd, d', hd', rfl⟩ := hu
      rw [mem_inv] at hd'
      have := hc.1 g hcon.1 _ hcon.2 d hd d'⁻¹ hd' (by simp [mul_assoc])
      exact hu1 (by simpa using this)
    · obtain ⟨e, he, h⟩ := hc.2 g
      exact ⟨e, he, put_mark.2 h⟩
    · rw [erase_put (hY y hy), or_iff_not_imp_left, Bool.not_eq_false, put_mark, mul_one]
      exact fun hg => h g hg s hs
  · rintro ⟨h1, h2, h3, h4⟩
    simp only [mem_ofPred_eq, mul_one] at h1 h2 h3 h4
    refine ⟨_, h1, {g | (v g).2 n = true}, legal_iff.2 ⟨fun g hg h hh d hd d' hd' he => ?_, h3⟩,
      fun g hg s hs => ((h4 g s hs).resolve_left (by simpa using hg)), funext fun g => ?_⟩
    · by_contra hne
      have hh' : g * (d * d'⁻¹) = h := by rw [← mul_assoc, he, mul_inv_cancel_right]
      rcases h2 g (d * d'⁻¹) (mul_mem_mul hd (inv_mem_inv.2 hd'))
        (fun h1 => hne (by rw [← hh', h1, mul_one])) with h | h
      · simp_all
      · rw [hh'] at h; simp_all
    · refine Prod.ext rfl ?_
      simp only [put, erase, mem_ofPred_eq, Bool.decide_eq_true, Function.update_idem,
        Function.update_eq_self]

lemma addMarkers_propW (l : Level n Y W M N) (p : Params M N S B₁ D E) :
    PropW (addMarkers n Y z S D E) (W ∪ D * D⁻¹ ∪ E ∪ S) := by
  have h1 : (1 : Γ) ∈ W ∪ D * D⁻¹ ∪ E ∪ S := .inr p.oneS
  rw [addMarkers_eq l.blank]
  refine .inter ?_ (.inter ?_ (.inter ?_ ?_))
  · obtain ⟨P, hc, hP⟩ := l.propW
    refine PropW.mono (W := W) ⟨(fun p : W → Symbol => fun s => erase n (p s)) ⁻¹' P,
      hc.preimage (continuous_pi fun s => (continuous_erase n).comp (continuous_apply s)),
      fun v => hP _⟩ fun w hw => .inl (.inl (.inl hw))
  · refine ⟨{q | ∀ u, ∀ hu : u ∈ D * D⁻¹, u ≠ 1 →
      (q ⟨1, h1⟩).2 n = false ∨ (q ⟨u, .inl (.inl (.inr hu))⟩).2 n = false}, ?_, fun v => Iff.rfl⟩
    simp only [ofPred_forall]
    exact isClosed_iInter fun u => isClosed_iInter fun hu => isClosed_iInter fun _ =>
      (isClosed_mark (continuous_apply _) n _).union (isClosed_mark (continuous_apply _) n _)
  · refine ⟨⋃ e : E, {q | (q ⟨e, .inl (.inr e.2)⟩).2 n = true}, ?_, fun v => ?_⟩
    · have := p.finE.to_subtype
      exact isClosed_iUnion_of_finite fun e => isClosed_mark (continuous_apply _) n _
    · simp
  · refine ⟨{q | ∀ s, ∀ hs : s ∈ S, (q ⟨1, h1⟩).2 n = false ∨ erase n (q ⟨s, .inr hs⟩) = z s}, ?_,
      fun v => Iff.rfl⟩
    simp only [ofPred_forall]
    exact isClosed_iInter fun s => isClosed_iInter fun hs =>
      (isClosed_mark (continuous_apply _) n _).union
        (isClosed_eq ((continuous_erase n).comp (continuous_apply _)) continuous_const)

/-! ### Property (M) -/

lemma addMarkers_propM (l : Level n Y W M N) (hz : z ∈ Y) (p : Params M N S B₁ D E) :
    PropM (addMarkers n Y z S D E) (M ∪ M * S⁻¹ * E * S * M ∪
      M * S⁻¹ * E * (D * D⁻¹) * E⁻¹ * S * M) := by
  rintro _ ⟨y, hy, c, hc, hyc, rfl⟩ _ ⟨y', hy', c', hc', hyc', rfl⟩ R
  rw [legal_iff] at hc hc'
  have h1M := l.oneM
  have h1S := p.oneS
  have h1D := p.oneD l.oneM l.oneN
  have h1E := p.oneE l.oneM l.oneN
  have hinvM : ∀ m ∈ M, m⁻¹ ∈ M := fun m hm => by rw [← l.symM]; simpa using hm
  have hSM := p.subSM l.oneN
  have hSD : S ⊆ D := fun s hs => hSM (by simpa using mul_mem_mul hs h1M)
  set B₀ := M * S⁻¹ with hB₀
  set B := B₀ * E with hB
  set B' := B * (D * D⁻¹) with hB'
  set B'' := M ∪ B * S * M ∪ B' * E⁻¹ * S * M with hB''
  have h1B₀ : (1 : Γ) ∈ B₀ := by simpa using mul_mem_mul h1M (inv_mem_inv.2 h1S)
  have hBB' : B ⊆ B' := fun b hb => by
    simpa using mul_mem_mul hb (mul_mem_mul h1D (inv_mem_inv.2 h1D))
  have hB₀B : B₀ ⊆ B := fun b hb => by simpa using mul_mem_mul hb h1E
  have hB'' : B' * E⁻¹ ⊆ B'' := fun b hb => .inr (by
    simpa using mul_mem_mul (mul_mem_mul hb h1S) h1M)
  have hB'B'' : B' ⊆ B'' := fun b hb => hB'' (by simpa using mul_mem_mul hb (inv_mem_inv.2 h1E))
  set P : Set Γ := (c ∩ (R * B)) ∪ (c' \ (R * B')) with hP
  obtain ⟨H, hHZ, hHp, hHm⟩ := exists_maximal_packed {g | ∀ e ∈ E, g * e ∉ P} h1D
  -- the new marker set is legal
  have hHP : ∀ h ∈ H, ∀ g ∈ P, ∀ d ∈ D, ∀ d' ∈ D, h * d ≠ g * d' := by
    intro h hh g hg d hd d' hd' he
    refine hHZ hh (d * d'⁻¹) (p.subDE (mul_mem_mul hd (inv_mem_inv.2 hd'))) ?_
    rwa [← mul_assoc, he, mul_inv_cancel_right]
  have h12 : ∀ g ∈ c ∩ (R * B), ∀ h ∈ c' \ (R * B'), ∀ d ∈ D, ∀ d' ∈ D, g * d ≠ h * d' := by
    rintro g ⟨-, r, hr, b, hb, rfl⟩ h ⟨-, hh⟩ d hd d' hd' he
    refine hh ⟨r, hr, b * (d * d'⁻¹), mul_mem_mul hb (mul_mem_mul hd (inv_mem_inv.2 hd')), ?_⟩
    simp only [← mul_assoc]
    simp only at he
    rw [he, mul_inv_cancel_right]
  have hpack : Packed D (P ∪ H) := by
    rintro g ((hg | hg) | hg) h ((hh | hh) | hh) d hd d' hd' he
    · exact hc.1 g hg.1 h hh.1 d hd d' hd' he
    · exact absurd he (h12 g hg h hh d hd d' hd')
    · exact absurd he.symm (hHP h hh g (.inl hg) d' hd' d hd)
    · exact absurd he.symm (h12 h hh g hg d' hd' d hd)
    · exact hc'.1 g hg.1 h hh.1 d hd d' hd' he
    · exact absurd he.symm (hHP h hh g (.inr hg) d' hd' d hd)
    · exact absurd he (hHP g hg h (.inl hh) d hd d' hd')
    · exact absurd he (hHP g hg h (.inr hh) d hd d' hd')
    · exact hHp g hg h hh d hd d' hd' he
  have hlegal : Legal D E (P ∪ H) := by
    refine legal_iff.2 ⟨hpack, fun g => ?_⟩
    by_cases hg : ∀ e ∈ E, g * e ∉ P
    · obtain ⟨h, hh, d, hd, d', hd', he⟩ := hHm g hg
      refine ⟨d * d'⁻¹, p.subDE (mul_mem_mul hd (inv_mem_inv.2 hd')), .inr ?_⟩
      rwa [← mul_assoc, he, mul_inv_cancel_right]
    · push Not at hg
      obtain ⟨e, he, h⟩ := hg
      exact ⟨e, he, .inl h⟩
  -- the position of `H`
  have hH₀ : ∀ h ∈ H, h ∉ R * B₀ := by
    rintro h hh ⟨r, hr, b, hb, rfl⟩
    obtain ⟨e, he, hce⟩ := hc.2 (r * b)
    exact hHZ hh e he (.inl ⟨hce, r, hr, b * e, mul_mem_mul hb he, by simp [mul_assoc]⟩)
  have hH₁ : ∀ h ∈ H, h ∈ R * (B' * E⁻¹) := by
    intro h hh
    obtain ⟨e, he, hce⟩ := hc'.2 h
    have : h * e ∈ R * B' := by
      by_contra hcon
      exact hHZ hh e he (.inr ⟨hce, hcon⟩)
    obtain ⟨r, hr, b, hb, hrb⟩ := this
    refine ⟨r, hr, b * e⁻¹, mul_mem_mul hb (inv_mem_inv.2 he), ?_⟩
    simp only at hrb ⊢
    rw [← mul_assoc, hrb, mul_inv_cancel_right]
  have hHnP : ∀ h ∈ H, h ∉ P := fun h hh hP => hHP h hh h hP 1 h1D 1 h1D rfl
  have hM0 : ∀ r ∈ R, ∀ m ∈ M, ∀ s ∈ S, ∀ h, r * m = h * s → h ∈ R * B₀ := by
    intro r hr m hm s hs h he
    refine ⟨r, hr, m * s⁻¹, mul_mem_mul hm (inv_mem_inv.2 hs), ?_⟩
    simp only
    rw [← mul_assoc, he, mul_inv_cancel_right]
  -- gluing
  let A : Bool ⊕ H → Set Γ := Sum.elim
    (fun b => if b then R ∪ (c ∩ (R * B)) * S else (R * B'')ᶜ ∪ (c' \ (R * B')) * S)
    fun h => (h : Γ) • S
  have hsymm : ∀ i j, Disjoint (A i * M) (A j) → Disjoint (A j * M) (A i) := by
    intro i j h
    rw [disjoint_left] at h ⊢
    rintro _ ⟨a, ha, m, hm, rfl⟩ hb
    exact h ⟨_, hb, m⁻¹, hinvM m hm, rfl⟩ (by simpa using ha)
  have hd12 : Disjoint (A (.inl true) * M) (A (.inl false)) := by
    rw [disjoint_left]
    rintro _ ⟨a, ha, m, hm, rfl⟩ hb
    simp only [A, Sum.elim_inl, ite_true, Bool.false_eq_true, ite_false] at ha hb
    rcases ha with ha | ⟨g, hg, s, hs, rfl⟩ <;> rcases hb with hb | ⟨k, hk, s', hs', he⟩
    · exact hb ⟨a, ha, m, .inl (.inl hm), rfl⟩
    · obtain ⟨r, hr, b, hb, hrb⟩ := hM0 a ha m hm s' hs' k he.symm
      exact hk.2 ⟨r, hr, b, hBB' (hB₀B hb), hrb⟩
    · obtain ⟨-, r, hr, b, hb', rfl⟩ := hg
      exact hb ⟨r, hr, b * s * m, .inl (.inr (mul_mem_mul (mul_mem_mul hb' hs) hm)),
        by simp [mul_assoc]⟩
    · exact h12 g hg k hk (s * m) (hSM (mul_mem_mul hs hm)) s' (hSD hs')
        (by simpa [mul_assoc] using he.symm)
  have hd1H : ∀ h : H, Disjoint (A (.inl true) * M) (A (.inr h)) := by
    intro h
    rw [disjoint_left]
    rintro _ ⟨a, ha, m, hm, rfl⟩ ⟨s', hs', he⟩
    simp only [A, Sum.elim_inl, ite_true] at ha
    rcases ha with ha | ⟨g, hg, s, hs, rfl⟩
    · exact hH₀ h h.2 (hM0 a ha m hm s' hs' h he.symm)
    · exact hHP h h.2 g (.inl hg) s' (hSD hs') (s * m) (hSM (mul_mem_mul hs hm))
        (by simpa [mul_assoc] using he)
  have hdH2 : ∀ h : H, Disjoint (A (.inr h) * M) (A (.inl false)) := by
    intro h
    rw [disjoint_left]
    rintro _ ⟨_, ⟨s, hs, rfl⟩, m, hm, rfl⟩ hb
    simp only [A, Sum.elim_inl, Bool.false_eq_true, ite_false] at hb
    rcases hb with hb | ⟨k, hk, s', hs', he⟩
    · obtain ⟨r, hr, b, hb', hrb⟩ := hH₁ h h.2
      refine hb ⟨r, hr, b * s * m, .inr (mul_mem_mul (mul_mem_mul hb' hs) hm), ?_⟩
      simp only at hrb
      simp [← hrb, mul_assoc]
    · exact hHP h h.2 k (.inr hk) (s * m) (hSM (mul_mem_mul hs hm)) s' (hSD hs')
        (by simpa [mul_assoc] using he.symm)
  have hdHH : ∀ h k : H, h ≠ k → Disjoint (A (.inr h) * M) (A (.inr k)) := by
    intro h k hne
    rw [disjoint_left]
    rintro _ ⟨_, ⟨s, hs, rfl⟩, m, hm, rfl⟩ ⟨s', hs', he⟩
    exact hne (Subtype.ext (hHp h h.2 k k.2 (s * m) (hSM (mul_mem_mul hs hm)) s' (hSD hs')
        (by simpa [mul_assoc] using he.symm)))
  obtain ⟨v, hv, hv1, -⟩ := exists_glue l.propW.isClosed l.propM A
    (Sum.elim (fun b => if b then y else y') fun h => shift (h : Γ) z)
    (by rintro ((_ | _) | h)
        · simpa using hy'
        · simpa using hy
        · exact l.propW.shift_mem _ hz) hy (by
      rintro ((_ | _) | h) ((_ | _) | k) hne
      · exact absurd rfl hne
      · exact hsymm _ _ hd12
      · exact hsymm _ _ (hdH2 k)
      · exact hd12
      · exact absurd rfl hne
      · exact hd1H k
      · exact hdH2 h
      · exact hsymm _ _ (hd1H h)
      · exact hdHH h k fun h => hne (by rw [h]))
  have hvt : ∀ g ∈ R ∪ (c ∩ (R * B)) * S, v g = y g := fun g hg => by
    simpa using hv1 (.inl true) g (by simpa [A] using hg)
  have hvf : ∀ g ∈ (R * B'')ᶜ ∪ (c' \ (R * B')) * S, v g = y' g := fun g hg => by
    simpa using hv1 (.inl false) g (by simpa only [A, Sum.elim_inl, Bool.false_eq_true, ite_false] using hg)
  refine ⟨_, ⟨v, hv, P ∪ H, hlegal, ?_, rfl⟩, fun g hg => ?_, fun g hg => ?_⟩
  · rintro g ((hg | hg) | hg) s hs
    · rw [hvt _ (.inr (mul_mem_mul hg hs)), hyc g hg.1 s hs]
    · rw [hvf _ (.inr (mul_mem_mul hg hs)), hyc' g hg.1 s hs]
    · rw [hv1 (.inr ⟨g, hg⟩) (g * s) ⟨s, hs, rfl⟩]
      simp [shift]
  · refine put_congr (hvt g (.inl hg)) ⟨?_, fun h => .inl (.inl ⟨h, g, hg, 1, hB₀B h1B₀, by simp⟩)⟩
    rintro ((h | h) | h)
    · exact h.1
    · exact absurd ⟨g, hg, 1, hBB' (hB₀B h1B₀), by simp⟩ h.2
    · exact absurd ⟨g, hg, 1, h1B₀, by simp⟩ (hH₀ g h)
  · refine put_congr (hvf g (.inl hg)) ⟨?_, fun h => .inl (.inr ⟨h, fun h' => hg ?_⟩)⟩
    · rintro ((h | h) | h)
      · exact absurd (mul_subset_mul_left (hBB'.trans hB'B'') h.2) hg
      · exact h.1
      · exact absurd (mul_subset_mul_left hB'' (hH₁ g h)) hg
    · exact mul_subset_mul_left hB'B'' h'

end

end MinimalUpmd
