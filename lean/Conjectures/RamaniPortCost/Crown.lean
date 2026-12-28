import Conjectures.RamaniPortCost.Large
import Mathlib.Data.Finset.Sum

/-!
# The second term in the crown construction

Section 6.  A template is a finite hypergraph `E` on a point set `P` with a private set `B`.  Rows
of a port array for its port graph are used to amalgamate copies of the template.
-/

namespace RamaniPortCost

open Finset

variable {P : Type*} [Fintype P] [DecidableEq P]

/-- The port graph of the template: two points outside `B` are adjacent when some edge contains
both. -/
def portGraph (E : Finset (Finset P)) (B : Finset P) : SimpleGraph {p // p ∉ B} where
  Adj u v := u ≠ v ∧ ∃ e ∈ E, u.1 ∈ e ∧ v.1 ∈ e
  symm := ⟨fun _ _ h => ⟨h.1.symm, let ⟨e, he, hu, hv⟩ := h.2; ⟨e, he, hv, hu⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Possible vertices of the construction: a private vertex for each point of `B` and each row, and
tagged symbols for the ports. -/
abbrev Vtx (B : Finset P) (N : ℕ) (a : {p // p ∉ B} → ℕ) : Type _ :=
  ({p // p ∈ B} × Fin N) ⊕ Σ u, Fin (a u)

section Construction

variable {E : Finset (Finset P)} {B : Finset P} {N : ℕ} {a : {p // p ∉ B} → ℕ}

/-- The map placing the template in row `r`. -/
def copyMap (ψ : ∀ u, Fin N → Fin (a u)) (r : Fin N) (p : P) : Vtx B N a :=
  if h : p ∈ B then .inl (⟨p, h⟩, r) else .inr ⟨⟨p, h⟩, ψ ⟨p, h⟩ r⟩

/-- The edges of the construction: one copy of each template edge for each row. -/
def crownEdges (E : Finset (Finset P)) (ψ : ∀ u, Fin N → Fin (a u)) : Finset (Finset (Vtx B N a)) :=
  ((univ : Finset (Fin N)) ×ˢ E).image fun x => x.2.image (copyMap ψ x.1)

/-- The vertices of the construction, those lying on some edge. -/
def crownVertices (E : Finset (Finset P)) (ψ : ∀ u, Fin N → Fin (a u)) : Finset (Vtx B N a) :=
  (crownEdges E ψ).biUnion id

/-- The template point from which a vertex comes. -/
def tag : Vtx B N a → P := Sum.elim (fun x => x.1.1) fun x => x.1.1

omit [Fintype P] in
theorem tag_copyMap (ψ : ∀ u, Fin N → Fin (a u)) (r : Fin N) (p : P) :
    tag (copyMap ψ r p) = p := by
  unfold copyMap; split_ifs <;> rfl

omit [Fintype P] in
theorem copyMap_eq_iff (ψ : ∀ u, Fin N → Fin (a u)) {r s : Fin N} (hrs : r ≠ s) {p q : P} :
    copyMap ψ r p = copyMap ψ s q ↔ p = q ∧ ∃ h : p ∉ B, ψ ⟨p, h⟩ r = ψ ⟨p, h⟩ s := by
  constructor
  · intro h
    have h1 : p = q := by rw [← tag_copyMap ψ r p, h, tag_copyMap]
    subst h1
    refine ⟨rfl, ?_⟩
    by_cases hp : p ∈ B
    · simp [copyMap, hp, hrs] at h
    · exact ⟨hp, by simpa [copyMap, hp] using h⟩
  · rintro ⟨rfl, hp, h⟩
    simp [copyMap, hp, h]

omit [Fintype P] in
/-- The columns form a port array exactly when, for every template edge, its copies in different
rows share at most one vertex. -/
theorem isPortArray_iff (ψ : ∀ u, Fin N → Fin (a u)) :
    IsPortArray (portGraph E B) N a ψ ↔ ∀ e ∈ E, ∀ r s, r ≠ s →
      (e.image (copyMap ψ r) ∩ e.image (copyMap ψ s)).card ≤ 1 := by
  constructor
  · intro h e he r s hrs
    rw [card_le_one]
    intro x hx y hy
    obtain ⟨⟨p, hp, rfl⟩, ⟨p', hp', e1⟩⟩ := (mem_inter.1 hx).imp mem_image.1 mem_image.1
    obtain ⟨⟨q, hq, rfl⟩, ⟨q', hq', e2⟩⟩ := (mem_inter.1 hy).imp mem_image.1 mem_image.1
    obtain ⟨-, hpB, e1⟩ := (copyMap_eq_iff ψ hrs).1 e1.symm
    obtain ⟨-, hqB, e2⟩ := (copyMap_eq_iff ψ hrs).1 e2.symm
    by_contra hne
    have hpq : p ≠ q := fun h => hne (by rw [h])
    exact hrs (h ⟨p, hpB⟩ ⟨q, hqB⟩ ⟨fun h => hpq (congrArg Subtype.val h), e, he, hp, hq⟩
      (Prod.ext e1 e2))
  · rintro h u v ⟨huv, e, he, hu, hv⟩ r s hrs
    by_contra hne
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hrs
    have key : ∀ w : {p // p ∉ B}, w.1 ∈ e → ψ w r = ψ w s →
        copyMap ψ r w.1 ∈ e.image (copyMap ψ r) ∩ e.image (copyMap ψ s) := fun w hw hψ =>
      mem_inter.2 ⟨mem_image_of_mem _ hw, mem_image.2 ⟨w.1, hw,
        ((copyMap_eq_iff ψ hne).2 ⟨rfl, w.2, hψ⟩).symm⟩⟩
    have := card_le_one.1 (h e he r s hne) _ (key u hu h1) _ (key v hv h2)
    have h3 := congrArg tag this
    rw [tag_copyMap, tag_copyMap] at h3
    exact huv (Subtype.ext h3)

omit [Fintype P] in
/-- Each row contributes `|E|` edges. -/
theorem card_crownEdges {ψ : ∀ u, Fin N → Fin (a u)} (h : IsPortArray (portGraph E B) N a ψ)
    (hE : ∀ e ∈ E, 2 ≤ e.card) : (crownEdges E ψ).card = N * E.card := by
  rw [crownEdges, card_image_of_injOn, card_product, card_univ, Fintype.card_fin]
  rintro ⟨r, e⟩ hr ⟨s, f⟩ hs hrs
  have he : e ∈ E := (mem_product.1 hr).2
  have key : ∀ (r : Fin N) (e : Finset P), (e.image (copyMap ψ r)).image tag = e := fun r e => by
    rw [image_image, show tag ∘ copyMap ψ r = id from funext fun p => tag_copyMap ψ r p, image_id]
  have hrs : e.image (copyMap ψ r) = f.image (copyMap ψ s) := hrs
  have hef : e = f := by rw [← key r e, hrs, key]
  subst hef
  refine Prod.ext ?_ rfl
  by_contra hne
  have h1 := (isPortArray_iff ψ).1 h e he r s hne
  rw [← hrs, inter_self, card_image_of_injective _ fun p q hpq => by
    rw [← tag_copyMap ψ r p, hpq, tag_copyMap]] at h1
  have := hE e he
  omega

/-- There are `|B| N` private vertices, and one vertex for every used symbol. -/
theorem card_crownVertices (hE : ∀ p, ∃ e ∈ E, p ∈ e) (ψ : ∀ u, Fin N → Fin (a u)) :
    (crownVertices E ψ).card = B.card * N + ∑ u, (univ.image (ψ u)).card := by
  have : crownVertices E ψ = (univ : Finset ({p // p ∈ B} × Fin N)).disjSum
      (univ.sigma fun u => univ.image (ψ u)) := by
    ext x
    have h1 : x ∈ crownVertices E ψ ↔ ∃ r p, copyMap ψ r p = x := by
      simp only [crownVertices, crownEdges, mem_biUnion, mem_image, mem_product, mem_univ,
        true_and, Prod.exists, id]
      constructor
      · rintro ⟨_, ⟨r, e, he, rfl⟩, hx⟩
        obtain ⟨p, -, hp⟩ := mem_image.1 hx
        exact ⟨r, p, hp⟩
      · rintro ⟨r, p, rfl⟩
        obtain ⟨e, he, hp⟩ := hE p
        exact ⟨_, ⟨r, e, he, rfl⟩, mem_image_of_mem _ hp⟩
    rw [h1]
    rcases x with ⟨⟨p, hp⟩, r⟩ | ⟨u, y⟩
    · simp only [inl_mem_disjSum, mem_univ, iff_true]
      exact ⟨r, p, by simp [copyMap, hp]⟩
    · simp only [inr_mem_disjSum, mem_sigma, mem_univ, true_and, mem_image]
      constructor
      · rintro ⟨r, p, h⟩
        have h2 : p = u.1 := by rw [← tag_copyMap ψ r p, h]; rfl
        subst h2
        exact ⟨r, by simpa [copyMap, u.2] using h⟩
      · rintro ⟨r, rfl⟩
        exact ⟨r, u.1, by simp [copyMap, u.2]⟩
  rw [this, card_disjSum, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe,
    card_sigma]

end Construction

/-- Restricting every column to its used symbols. -/
theorem realizable_image {V : Type*} {J : SimpleGraph V} {N : ℕ} {a : V → ℕ}
    {ψ : ∀ i, Fin N → Fin (a i)} (h : IsPortArray J N a ψ) :
    Realizable J N fun i => (univ.image (ψ i)).card :=
  ⟨fun i r => (univ.image (ψ i)).equivFin ⟨ψ i r, mem_image_of_mem _ (mem_univ r)⟩,
    fun i j hij r s hrs => h i j hij (by
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hrs
      exact Prod.ext (congrArg Subtype.val ((Equiv.injective _) h1))
        (congrArg Subtype.val ((Equiv.injective _) h2)))⟩

section Optimum

variable (E : Finset (Finset P)) (B : Finset P)

/-- `n` is the number of vertices of a construction with `N` rows. -/
def IsCrownOrder (N n : ℕ) : Prop :=
  ∃ (a : {p // p ∉ B} → ℕ) (ψ : ∀ u, Fin N → Fin (a u)),
    IsPortArray (portGraph E B) N a ψ ∧ (crownVertices E ψ).card = n

/-- The largest number of edges of a construction, with any number of rows, on at most `n`
vertices. -/
noncomputable def maxCrownEdges (n : ℕ) : ℕ :=
  sSup {k | ∃ (N : ℕ) (a : {p // p ∉ B} → ℕ) (ψ : ∀ u, Fin N → Fin (a u)),
    IsPortArray (portGraph E B) N a ψ ∧ (crownVertices E ψ).card ≤ n ∧ (crownEdges E ψ).card = k}

variable {E B}

/-- The least number of vertices for `N` rows is exactly `|B| N + P_N`. -/
theorem crownOrder_isLeast (hE : ∀ p, ∃ e ∈ E, p ∈ e) (N : ℕ) :
    ∃ n : ℕ, IsLeast {n | IsCrownOrder E B N n} n ∧
      (n : ℝ) = B.card * N + portCost (portGraph E B) (fun _ => 1) N := by
  have hw : ∀ _ : {p // p ∉ B}, (0 : ℝ) < 1 := fun _ => one_pos
  have low : ∀ a (ψ : ∀ u, Fin N → Fin (a u)), IsPortArray (portGraph E B) N a ψ →
      (B.card * N + portCost (portGraph E B) (fun _ => 1) N : ℝ) ≤ (crownVertices E ψ).card := by
    intro a ψ hψ
    rw [card_crownVertices hE]
    push_cast
    have := (portCost_isLeast (portGraph E B) hw N).2 ⟨_, realizable_image hψ, rfl⟩
    simp only [cost, one_mul] at this
    linarith
  obtain ⟨a, ⟨ψ, hψ⟩, hc⟩ := (portCost_isLeast (portGraph E B) hw N).1
  have heq : ((crownVertices E ψ).card : ℝ) =
      B.card * N + portCost (portGraph E B) (fun _ => 1) N := by
    refine le_antisymm ?_ (low a ψ hψ)
    rw [card_crownVertices hE, ← hc]
    push_cast
    simp only [cost, one_mul]
    gcongr with u
    exact_mod_cast (card_le_univ _).trans_eq (Fintype.card_fin _)
  refine ⟨_, ⟨⟨a, ψ, hψ, rfl⟩, ?_⟩, heq⟩
  rintro _ ⟨a', ψ', hψ', rfl⟩
  have := low a' ψ' hψ'
  rw [← heq] at this
  exact_mod_cast this

/-- The construction is governed by the last feasible number of rows. -/
theorem maxCrownEdges_eq (hE : ∀ p, ∃ e ∈ E, p ∈ e) (hE2 : ∀ e ∈ E, 2 ≤ e.card)
    (hB : 0 < B.card) (n : ℕ) :
    ∃ N : ℕ, maxCrownEdges E B n = N * E.card ∧
      (B.card * N + portCost (portGraph E B) (fun _ => 1) N : ℝ) ≤ n ∧
      (n : ℝ) < B.card * (N + 1 : ℕ) + portCost (portGraph E B) (fun _ => 1) (N + 1) := by
  classical
  let F : ℕ → Prop := fun N => ∃ (a : {p // p ∉ B} → ℕ) (ψ : ∀ u, Fin N → Fin (a u)),
    IsPortArray (portGraph E B) N a ψ ∧ (crownVertices E ψ).card ≤ n
  have hF : ∀ N, F N ↔
      (B.card * N + portCost (portGraph E B) (fun _ => 1) N : ℝ) ≤ n := by
    intro N
    obtain ⟨k, ⟨⟨a, ψ, hψ, hk⟩, hmin⟩, hk'⟩ := crownOrder_isLeast (B := B) hE N
    rw [← hk', Nat.cast_le]
    exact ⟨fun ⟨a, ψ, h, h'⟩ => (hmin ⟨a, ψ, h, rfl⟩).trans h', fun h => ⟨a, ψ, hψ, hk ▸ h⟩⟩
  have hFn : ∀ N, F N → N ≤ n := fun N ⟨a, ψ, _, h⟩ => by
    rw [card_crownVertices hE] at h
    have := Nat.le_mul_of_pos_left N hB
    omega
  have hF0 : F 0 := ⟨fun _ => 0, fun _ r => r.elim0, fun _ _ _ r => r.elim0, by
    rw [card_crownVertices hE]; simp⟩
  set N := Nat.findGreatest F n with hN
  have h1 : F N := Nat.findGreatest_spec (Nat.zero_le n) hF0
  have h2 : ¬F (N + 1) := fun h => by
    have := Nat.le_findGreatest (hFn _ h) h
    omega
  refine ⟨N, ?_, (hF N).1 h1, not_le.1 fun h => h2 ((hF _).2 h)⟩
  obtain ⟨a, ψ, hψ, hv⟩ := h1
  refine IsGreatest.csSup_eq ⟨⟨N, a, ψ, hψ, hv, card_crownEdges hψ hE2⟩, ?_⟩
  rintro _ ⟨M, a', ψ', hψ', hv', rfl⟩
  rw [card_crownEdges hψ' hE2]
  exact Nat.mul_le_mul_right _ (Nat.le_findGreatest (hFn M ⟨a', ψ', hψ', hv'⟩) ⟨a', ψ', hψ', hv'⟩)

/-- Inverting `n = b N + C √N + O(1)`. -/
theorem invert_bound {b C K : ℝ} (hb : 0 < b) (hC : 0 ≤ C) (hK : 0 ≤ K) :
    ∃ K', ∀ n N : ℕ, |(n : ℝ) - (b * N + C * √N)| ≤ K →
      |(N : ℝ) - (n / b - C / (b * √b) * √n)| ≤ K' := by
  have hsb : 0 < √b := Real.sqrt_pos.2 hb
  set D := (C + K) / √b + √K with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨(K + C / √b * D) / b, fun n N h => ?_⟩
  have hNs : √(N : ℝ) * √N = N := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hns : √(n : ℝ) * √n = n := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hbs : √b * √b = b := Real.mul_self_sqrt hb.le
  have key : |√(n : ℝ) - √b * √N| ≤ D := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp only [Nat.cast_zero, mul_zero, Real.sqrt_zero, add_zero, sub_zero,
        abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n), abs_of_nonneg (Real.sqrt_nonneg _)] at h ⊢
      exact (Real.sqrt_le_sqrt h).trans (le_add_of_nonneg_left (by positivity))
    · have h1 : 1 ≤ √(N : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast hN)
      have h2 : |√(n : ℝ) - √b * √N| * (√n + √b * √N) ≤ (C + K) * √N := by
        rw [← abs_of_nonneg (show 0 ≤ √(n : ℝ) + √b * √N by positivity), ← abs_mul]
        have : (√(n : ℝ) - √b * √N) * (√n + √b * √N) =
            (n - (b * N + C * √N)) + C * √N := by
          linear_combination hns - (√b * √b) * hNs - (N : ℝ) * hbs
        rw [this]
        refine (abs_add_le _ _).trans ?_
        rw [abs_of_nonneg (by positivity : 0 ≤ C * √(N : ℝ))]
        have := mul_le_mul_of_nonneg_left h1 hK
        linarith
      have h3 : |√(n : ℝ) - √b * √N| * (√b * √N) ≤ (C + K) * √N :=
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.sqrt_nonneg _))
          (abs_nonneg _)).trans h2
      have h4 : |√(n : ℝ) - √b * √N| * √b ≤ C + K := by
        refine le_of_mul_le_mul_right ?_ (by linarith : 0 < √(N : ℝ))
        linarith
      exact ((le_div_iff₀ hsb).2 h4).trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  rw [le_div_iff₀ hb]
  have e : ((N : ℝ) - (n / b - C / (b * √b) * √n)) * b =
      -(n - (b * N + C * √N)) + C / √b * (√n - √b * √N) := by
    field_simp
    ring
  calc _ = |((N : ℝ) - (n / b - C / (b * √b) * √n)) * b| := by rw [abs_mul, abs_of_pos hb]
    _ ≤ _ := by
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg, abs_mul, abs_of_nonneg (by positivity : 0 ≤ C / √b)]
      exact add_le_add h (mul_le_mul_of_nonneg_left key (by positivity))

/-- Equation (8) follows from equation (3) for the port graph. -/
theorem maxCrownEdges_asymptotic_of_portCost (hE : ∀ p, ∃ e ∈ E, p ∈ e)
    (hE2 : ∀ e ∈ E, 2 ≤ e.card) (hB : 0 < B.card) {L : List (ℝ × ℝ)} {R : Finset {p // p ∉ B}}
    (hP : ∃ K, ∀ N, 1 ≤ N → |portCost (portGraph E B) (fun _ => 1) N -
      (wt (fun _ => 1) (isolates (portGraph E B)) + leadCoeff (fun _ => 1) L R * √N)| ≤ K) :
    ∃ K, ∀ n : ℕ, |(maxCrownEdges E B n : ℝ) - (E.card / B.card * n -
      E.card * leadCoeff (fun _ => 1) L R / (B.card * √B.card) * √n)| ≤ K := by
  set J := portGraph E B
  set C := leadCoeff (fun _ => (1 : ℝ)) L R with hCdef
  have hC : 0 ≤ C := by
    have h1 : 0 ≤ wt (fun _ => (1 : ℝ)) R := by simp [wt]
    have h2 : 0 ≤ (L.map fun p => √(p.1 * p.2)).sum := List.sum_nonneg fun x hx => by
      obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx; exact Real.sqrt_nonneg _
    rw [hCdef, leadCoeff]; linarith
  obtain ⟨K, hK⟩ := hP
  set z := wt (fun _ => (1 : ℝ)) (isolates J)
  have hK' : ∀ N : ℕ, |portCost J (fun _ => 1) N - (z + C * √N)| ≤
      max K |portCost J (fun _ => 1) 0 - z| := fun N => by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · exact (hK N hN).trans (le_max_left _ _)
  set K₁ := max K |portCost J (fun _ => 1) 0 - z| with hK₁
  have hK₁0 : 0 ≤ K₁ := (abs_nonneg _).trans (hK' 0)
  have hb : (0 : ℝ) < B.card := by exact_mod_cast hB
  obtain ⟨K₂, hK₂⟩ := invert_bound hb hC (K := K₁ + |z| + B.card + C) (by positivity)
  refine ⟨E.card * K₂, fun n => ?_⟩
  obtain ⟨N, hmax, h1, h2⟩ := maxCrownEdges_eq hE hE2 hB n
  have h3 := abs_le.1 (hK' N)
  have h4 := abs_le.1 (hK' (N + 1))
  have h5 : √((N + 1 : ℕ) : ℝ) ≤ √N + 1 := by
    rw [Real.sqrt_le_left (by positivity)]
    push_cast
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg N : (0 : ℝ) ≤ N), Real.sqrt_nonneg (N : ℝ)]
  have h6 : C * √((N + 1 : ℕ) : ℝ) ≤ C * √N + C := by
    have := mul_le_mul_of_nonneg_left h5 hC; linarith
  have h7 := hK₂ n N (by
    have hz := abs_le.1 (le_refl |z|)
    push_cast at h2
    push_cast at h4 h6
    rw [abs_le]
    constructor <;> linarith)
  rw [hmax]
  have e : ((N * E.card : ℕ) : ℝ) - (E.card / B.card * n - E.card * C / (B.card * √B.card) * √n) =
      E.card * (N - (n / B.card - C / (B.card * √B.card) * √n)) := by
    push_cast; ring
  rw [e, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left h7 (Nat.cast_nonneg _)

/-- **Equation (8)**, conditional on the published decomposition theorem for the port graph.  With
`b = |B|` and `m = |E|`, the largest number of edges obtainable from the construction on at most
`n` vertices is `(m / b) n - (m C / b ^ (3/2)) √n + O(1)`, where `C` is the leading coefficient of
the port graph with unit costs. -/
theorem maxCrownEdges_asymptotic (hE : ∀ p, ∃ e ∈ E, p ∈ e) (hE2 : ∀ e ∈ E, 2 ≤ e.card)
    (hB : 0 < B.card) (hdec : PartiteDecompositionTheorem (portGraph E B))
    {L : List (ℝ × ℝ)} {R : Finset {p // p ∉ B}}
    (h : Reduction (portGraph E B) (fun _ => 1) (nonisolates (portGraph E B)) L R) :
    ∃ K, ∀ n : ℕ, |(maxCrownEdges E B n : ℝ) - (E.card / B.card * n -
      E.card * leadCoeff (fun _ => 1) L R / (B.card * √B.card) * √n)| ≤ K :=
  maxCrownEdges_asymptotic_of_portCost hE hE2 hB (portCost_asymptotic _ (fun _ => one_pos) hdec h)

end Optimum

end RamaniPortCost
