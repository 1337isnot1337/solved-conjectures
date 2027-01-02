import Conjectures.ChromaticTuranSecondLayer.Branch
import Conjectures.ChromaticTuranSecondLayer.SpecStructure

/-!
# Finite lists describing all spectral maximizers

A description is a fixed graph with an ordered clique of `r` vertices and an integer offset for each
clique vertex. At scale `a` clique vertex `i` becomes an independent set of size `a + offset i`. For
each residue of the order modulo `r` one finite list of descriptions gives all spectral maximizers
of large order. In the same way one description gives an edge maximizer.
-/

set_option linter.unusedSectionVars false

namespace ChromaticTuranSecondLayer

open Finset Filter
open scoped Classical Topology

/-- A fixed graph with an ordered `r`-tuple of vertices and an integer for each of them. -/
structure Desc (r : ℕ) where
  order : ℕ
  base : SimpleGraph (Fin order)
  clique : Fin r → Fin order
  offset : Fin r → ℤ

namespace Desc

variable {r s : ℕ} (d : Desc r)

/-- The size of the class replacing `v` at scale `a`: clique vertex `i` gets size `a + offset i`
and every other vertex is kept. -/
noncomputable def size (a : ℕ) (v : Fin d.order) : ℕ :=
  if h : ∃ i, d.clique i = v then ((a : ℤ) + d.offset h.choose).toNat else 1

/-- The graph described by `d` at scale `a`. -/
noncomputable def graph (a : ℕ) : SimpleGraph (Σ v, Fin (d.size a v)) := blow d.base (d.size a)

/-- The distinguished tuple is a clique and the fixed graph is admissible. -/
def Valid (s : ℕ) : Prop := IsFrame d.base d.clique ∧ Admissible r s d.base

/-- The number of vertices of the described graph in excess of `r * a`. -/
def rest : ℤ := d.order - r + ∑ i, d.offset i

/-- The correction of the multiplicities. -/
noncomputable def extraSize (v : Fin d.order) : ℝ :=
  1 + ∑ i, if d.clique i = v then ((d.offset i : ℝ) - 1) else 0

variable {d} {a : ℕ}

lemma size_eq (hd : IsFrame d.base d.clique) (ha : ∀ i, 0 ≤ (a : ℤ) + d.offset i) (v : Fin d.order) :
    (d.size a v : ℤ) = 1 + ∑ i, if d.clique i = v then ((a : ℤ) + d.offset i - 1) else 0 := by
  unfold size
  split_ifs with h
  · obtain ⟨i, hi⟩ : ∃ i, i = h.choose := ⟨_, rfl⟩
    have h1 : d.clique i = v := hi ▸ h.choose_spec
    have h2 : ∀ j, d.clique j = v ↔ j = i := fun j =>
      ⟨fun hj => hd.injective (hj.trans h1.symm), fun hj => hj ▸ h1⟩
    rw [← hi, Int.toNat_of_nonneg (ha i)]
    simp [h2]
  · rw [sum_eq_zero fun i _ => ite_eq_right fun hi => h ⟨i, hi⟩]; simp

lemma size_clique (hd : IsFrame d.base d.clique) (i : Fin r) :
    d.size a (d.clique i) = ((a : ℤ) + d.offset i).toNat := by
  have h : ∃ j, d.clique j = d.clique i := ⟨i, rfl⟩
  rw [size, dite_eq_left h, hd.injective h.choose_spec]

lemma size_other {v : Fin d.order} (h : ∀ i, d.clique i ≠ v) : d.size a v = 1 :=
  dite_eq_right fun ⟨i, hi⟩ => h i hi

lemma size_pos (ha : ∀ i, 0 < (a : ℤ) + d.offset i) (v : Fin d.order) : 0 < d.size a v := by
  unfold size
  split_ifs with h
  · have := ha h.choose; omega
  · exact one_pos

lemma card_graph (hd : IsFrame d.base d.clique) (ha : ∀ i, 0 ≤ (a : ℤ) + d.offset i) :
    (Fintype.card (Σ v, Fin (d.size a v)) : ℤ) = r * a + d.rest := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  push_cast
  rw [sum_congr rfl fun v _ => size_eq hd ha v, sum_add_distrib, sum_comm]
  simp only [sum_ite_eq, mem_univ, ite_true, sum_add_distrib, sum_sub_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, rest]
  ring

lemma ortho (hd : IsFrame d.base d.clique) (i j : Fin r) :
    nb d.base (d.clique i) (d.clique j) = if i = j then 1 else 0 := by
  by_cases h : i = j
  · rw [ite_eq_left h, h, nb_self]
  · rw [ite_eq_right h, nb, ite_eq_left (hd i j h)]

lemma corr_eq (hd : IsFrame d.base d.clique) (ha : ∀ i, 0 ≤ (a : ℤ) + d.offset i) :
    corr d.clique (d.size a) a = d.extraSize := by
  funext v
  have h1 : (d.size a v : ℝ) = 1 + ∑ i, if d.clique i = v then ((a : ℝ) + d.offset i - 1) else 0 := by
    have := size_eq hd ha v
    have h2 : ((d.size a v : ℤ) : ℝ) = ((1 + ∑ i, if d.clique i = v then ((a : ℤ) + d.offset i - 1) else 0 : ℤ) : ℝ) := by
      rw [this]
    push_cast at h2; exact h2
  rw [corr, h1, extraSize, mul_sum, add_sub_assoc, ← sum_sub_distrib]
  congr 1
  exact sum_congr rfl fun i _ => by split_ifs <;> ring

lemma extraSize_le {B : ℕ} (hB : ∀ i, |d.offset i| ≤ B) (v : Fin d.order) :
    |d.extraSize v| ≤ (1 + r * (B + 1) : ℕ) := by
  unfold extraSize
  have h1 : ∀ i, |if d.clique i = v then ((d.offset i : ℝ) - 1) else 0| ≤ B + 1 := by
    intro i
    have h2 : |(d.offset i : ℝ)| ≤ B := by exact_mod_cast hB i
    split_ifs
    · refine (abs_sub _ _).trans ?_
      rw [abs_one]; linarith
    · rw [abs_zero]; positivity
  refine (abs_add_le _ _).trans ?_
  rw [abs_one]; push_cast
  refine add_le_add_right ((abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => h1 i).trans ?_)) _
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma sys (hr : 0 < r) (hd : IsFrame d.base d.clique) {B : ℕ} (hB : ∀ i, |d.offset i| ≤ B) (ha : B < a) :
    Sys (d.order + r) (1 + r * (B + 1)) d.base d.clique (d.size a) a := by
  have h1 : ∀ i, 0 < (a : ℤ) + d.offset i := fun i => by
    have := (abs_le.1 (hB i)).1; omega
  refine ⟨fun i j => by convert ortho hd i j, by simp, by simp, fun v => ?_, size_pos h1, ⟨d.clique ⟨0, hr⟩⟩⟩
  rw [corr_eq hd fun i => (h1 i).le]
  exact extraSize_le hB v

/-- The eigenvalue of a described graph is analytic after scaling. -/
lemma rho_branch (hr : 2 ≤ r) (hd : IsFrame d.base d.clique) {B : ℕ} (hB : ∀ i, |d.offset i| ≤ B) :
    ∃ φ : ℝ → ℝ, AnalyticAt ℝ φ 0 ∧ ∀ᶠ a : ℕ in atTop, rho (d.graph a) = a * φ (a : ℝ)⁻¹ :=
  exists_branch (p₀ := B + 1) (fun a ha => sys (by omega) hd hB ha)
    (fun a ha => corr_eq hd fun i => by have := (abs_le.1 (hB i)).1; omega) (by simpa using hr)

/-- The number of edges of a described graph is analytic after scaling. -/
lemma edges_branch (hd : IsFrame d.base d.clique) {B : ℕ} (hB : ∀ i, |d.offset i| ≤ B) :
    ∃ φ : ℝ → ℝ, AnalyticAt ℝ φ 0 ∧
      ∀ᶠ a : ℕ in atTop, (edges (d.graph a) : ℝ) = (a : ℝ) ^ 2 * φ (a : ℝ)⁻¹ := by
  let g : ℝ → Fin d.order → ℝ := fun x v => (∑ i, if d.clique i = v then (1 : ℝ) else 0) + x * d.extraSize v
  refine ⟨fun x => 1 / 2 * ∑ v, g x v * ∑ u, g x u * if d.base.Adj v u then 1 else 0, ?_, ?_⟩
  · refine ContDiffAt.analyticAt (𝕜 := ℝ) ?_
    fun_prop
  · filter_upwards [eventually_gt_atTop B] with a ha
    have h0 : (a : ℝ) ≠ 0 := by have : 0 < a := by omega
                                positivity
    have h1 : ∀ v, (d.size a v : ℝ) = a * g (a : ℝ)⁻¹ v := fun v => by
      have h2 := congrFun (corr_eq (a := a) hd fun i => by have := (abs_le.1 (hB i)).1; omega) v
      rw [corr, sub_eq_iff_eq_add] at h2
      rw [h2]; simp only [g]
      rw [mul_add, ← mul_assoc, mul_inv_cancel₀ h0, one_mul, add_comm]
      congr!
    have h3 : 2 * (edges (d.graph a) : ℝ) = ∑ v, (d.size a v : ℝ) *
        ∑ u, (d.size a u : ℝ) * if d.base.Adj v u then 1 else 0 := by
      rw [← quad_one, quad]
      rw [← sum_blow fun v => ∑ u, (d.size a u : ℝ) * if d.base.Adj v u then 1 else 0]
      refine sum_congr rfl fun x _ => ?_
      rw [one_mul, nsum, ← sum_blow fun u => if d.base.Adj x.1 u then 1 else 0]
      rfl
    have h4 : ∑ v, (d.size a v : ℝ) * ∑ u, (d.size a u : ℝ) * (if d.base.Adj v u then 1 else 0)
        = (a : ℝ) ^ 2 * ∑ v, g (a : ℝ)⁻¹ v * ∑ u, g (a : ℝ)⁻¹ u * if d.base.Adj v u then 1 else 0 := by
      rw [mul_sum]
      refine sum_congr rfl fun v _ => ?_
      rw [h1, sum_congr rfl fun u _ => by rw [h1 u, mul_assoc], ← mul_sum]; ring
    rw [h4] at h3; linarith

end Desc

section Compare

variable {α : Type*}

/-- Scaled analytic functions have an eventual order. -/
lemma eventually_le_or {m : ℕ} {f g : ℕ → ℝ}
    (hf : ∃ φ : ℝ → ℝ, AnalyticAt ℝ φ 0 ∧ ∀ᶠ a : ℕ in atTop, f a = (a : ℝ) ^ m * φ (a : ℝ)⁻¹)
    (hg : ∃ φ : ℝ → ℝ, AnalyticAt ℝ φ 0 ∧ ∀ᶠ a : ℕ in atTop, g a = (a : ℝ) ^ m * φ (a : ℝ)⁻¹) :
    (∀ᶠ a in atTop, f a ≤ g a) ∨ ∀ᶠ a in atTop, ¬ f a ≤ g a := by
  obtain ⟨φ, h1, h2⟩ := hf
  obtain ⟨ψ, h3, h4⟩ := hg
  have h5 : ∀ᶠ a : ℕ in atTop, (0 : ℝ) < (a : ℝ) ^ m := by
    filter_upwards [eventually_gt_atTop 0] with a ha; positivity
  rcases analytic_sign (h3.sub h1) with h | h | h
  · left; filter_upwards [h, h2, h4] with a a1 a2 a3
    rw [a2, a3, sub_eq_zero.1 a1]
  · left; filter_upwards [h, h2, h4, h5] with a a1 a2 a3 a4
    rw [a2, a3]; exact mul_le_mul_of_nonneg_left (sub_pos.1 a1).le a4.le
  · right; filter_upwards [h, h2, h4, h5] with a a1 a2 a3 a4
    rw [a2, a3, not_le]; exact mul_lt_mul_of_pos_left (sub_neg.1 a1) a4

/-- The order of finitely many functions is eventually constant. -/
lemma eventual_order (D : Finset α) (f : α → ℕ → ℝ)
    (h : ∀ x ∈ D, ∀ y ∈ D, (∀ᶠ a in atTop, f x a ≤ f y a) ∨ ∀ᶠ a in atTop, ¬ f x a ≤ f y a) :
    ∀ᶠ a in atTop, ∀ x ∈ D, ∀ y ∈ D, (f x a ≤ f y a ↔ ∀ᶠ b in atTop, f x b ≤ f y b) := by
  refine (D.eventually_all).2 fun x hx => (D.eventually_all).2 fun y hy => ?_
  rcases h x hx y hy with h1 | h1
  · filter_upwards [h1] with a ha; exact iff_of_true ha h1
  · filter_upwards [h1] with a ha
    refine iff_of_false ha fun h2 => ?_
    obtain ⟨b, h3, h4⟩ := (h1.and h2).exists
    exact h3 h4

end Compare

section Exists

variable {V : Type} [Fintype V] {r s : ℕ} {G : SimpleGraph V}

/-- A graph with bounded structure has a description with bounded parameters. -/
theorem exists_desc (hr : 0 < r) (hG : Admissible r s G) {F : Frame r G} {K : ℝ} (hT : Tight G F K)
    {K' : ℕ} (hK : K ≤ K') : ∃ d : Desc r, d.order ≤ r + 2 * K' ∧ (∀ i, |d.offset i| ≤ 2 * K' + 1) ∧
      d.Valid s ∧ (∀ i, 0 < ((Fintype.card V / r : ℕ) : ℤ) + d.offset i) ∧
      d.rest = (Fintype.card V % r : ℕ) ∧ Nonempty (G ≃g d.graph (Fintype.card V / r)) := by
  have hexc : #F.exc ≤ K' := by exact_mod_cast hT.exc_le.trans hK
  have hsing : #F.sing ≤ K' := by exact_mod_cast hT.sing_le.trans hK
  have hc1 : ∀ i, F.c i ∉ F.sing ∪ F.exc := fun i h => by
    rcases mem_union.1 h with h | h
    · exact (F.mem_sing.1 h).2 (by rw [F.root_c]; exact Twin.refl _ _)
    · exact F.c_notMem i h
  let S : Finset V := univ.image F.c ∪ (F.sing ∪ F.exc)
  have hcS : ∀ i, F.c i ∈ S := fun i => mem_union_left _ (mem_image_of_mem _ (mem_univ _))
  let ret : V → S := fun u => if h : u ∈ F.sing ∪ F.exc then ⟨u, mem_union_right _ h⟩
    else ⟨F.c (F.root u), hcS _⟩
  have hret1 : ∀ u, u ∈ F.sing ∪ F.exc → (ret u : V) = u := fun u h => by simp only [ret, dite_eq_left h]
  have hret2 : ∀ u, u ∉ F.sing ∪ F.exc → (ret u : V) = F.c (F.root u) := fun u h => by
    simp only [ret, dite_eq_right h]
  have htw : ∀ u, Twin G u (ret u) := by
    intro u
    by_cases h : u ∈ F.sing ∪ F.exc
    · rw [hret1 u h]; exact Twin.refl _ _
    · rw [hret2 u h]
      by_contra h2
      exact h (mem_union_left _ (F.mem_sing.2 ⟨fun h3 => h (mem_union_right _ h3), h2⟩))
  have hadj : ∀ u v, G.Adj u v ↔ G.Adj (ret u) (ret v) := fun u v => by
    rw [htw u v, G.adj_comm, htw v, G.adj_comm]
  let e : S ≃ Fin #S := S.equivFin
  let B : SimpleGraph (Fin #S) := G.comap fun x => (e.symm x : V)
  let cl : Fin r → Fin #S := fun i => e ⟨F.c i, hcS i⟩
  have hcl : IsFrame B cl := fun i j hij => by
    change G.Adj (e.symm (e _) : V) (e.symm (e _) : V)
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact F.frame i j hij
  have hg : ∀ u v, G.Adj u v ↔ B.Adj (e (ret u)) (e (ret v)) := fun u v => by
    change _ ↔ G.Adj (e.symm (e _) : V) (e.symm (e _) : V)
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact hadj u v
  let m : Fin r → ℕ := fun i => #(univ.filter fun u => e (ret u) = cl i)
  let d : Desc r := ⟨#S, B, cl, fun i => (m i : ℤ) - (Fintype.card V / r : ℕ)⟩
  have hmem : ∀ i u, e (ret u) = cl i ↔ u ∉ F.sing ∪ F.exc ∧ F.root u = i := by
    intro i u
    rw [e.injective.eq_iff, ← Subtype.coe_inj]
    by_cases h : u ∈ F.sing ∪ F.exc
    · rw [hret1 u h]
      exact iff_of_false (fun h2 => hc1 i (by rw [← show u = F.c i from h2]; exact h)) fun h2 => h2.1 h
    · rw [hret2 u h]
      exact ⟨fun h2 => ⟨h, F.frame.injective h2⟩, fun h2 => by rw [h2.2]⟩
  have hm0 : ∀ i, 0 < m i := fun i =>
    card_pos.2 ⟨F.c i, mem_filter.2 ⟨mem_univ _, (hmem i _).2 ⟨hc1 i, F.root_c i⟩⟩⟩
  have hm1 : ∀ i, m i ≤ #(F.part i) := fun i => card_le_card fun u hu => by
    have h1 := (hmem i u).1 (mem_filter.1 hu).2
    exact F.mem_part.2 ⟨fun h => h1.1 (mem_union_right _ h), h1.2⟩
  have hm2 : ∀ i, #(F.part i) ≤ m i + K' := fun i => by
    have h1 : F.part i ⊆ (univ.filter fun u => e (ret u) = cl i) ∪ F.sing := fun u hu => by
      have h2 := F.mem_part.1 hu
      by_cases h3 : u ∈ F.sing
      · exact mem_union_right _ h3
      · refine mem_union_left _ (mem_filter.2 ⟨mem_univ _, (hmem i u).2 ⟨fun h => ?_, h2.2⟩⟩)
        exact (mem_union.1 h).elim h3 h2.1
    exact (card_le_card h1).trans ((card_union_le _ _).trans (add_le_add le_rfl hsing))
  have hpos : ∀ i, 0 < ((Fintype.card V / r : ℕ) : ℤ) + d.offset i := fun i => by
    have := hm0 i
    change 0 < ((Fintype.card V / r : ℕ) : ℤ) + ((m i : ℤ) - (Fintype.card V / r : ℕ))
    omega
  have hiso : Nonempty (G ≃g d.graph (Fintype.card V / r)) := by
    refine nonempty_iso_blow G (fun u => e (ret u)) hg fun x => ?_
    by_cases hx : ∃ i, cl i = x
    · obtain ⟨i, rfl⟩ := hx
      rw [Desc.size_clique (d := d) hcl i]
      change _ = (((Fintype.card V / r : ℕ) : ℤ) + ((m i : ℤ) - (Fintype.card V / r : ℕ))).toNat
      rw [add_sub_cancel, Int.toNat_natCast]
      simp only [m]
      congr!
    · push Not at hx
      rw [Desc.size_other (d := d) hx]
      obtain ⟨⟨v, hv⟩, rfl⟩ := e.surjective x
      have hv1 : v ∈ F.sing ∪ F.exc := by
        rcases mem_union.1 hv with h | h
        · obtain ⟨i, -, hi⟩ := mem_image.1 h
          exact absurd (congrArg e (Subtype.ext hi)) (hx i)
        · exact h
      rw [card_eq_one]
      refine ⟨v, ?_⟩
      ext u
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      rw [e.injective.eq_iff, ← Subtype.coe_inj]
      refine ⟨fun h => ?_, fun h => h ▸ hret1 v hv1⟩
      by_cases h2 : u ∈ F.sing ∪ F.exc
      · rw [← hret1 u h2]; exact h
      · rw [hret2 u h2] at h
        exact absurd hv1 (by rw [← show F.c (F.root u) = v from h]; exact hc1 _)
  refine ⟨d, ?_, fun i => ?_, ⟨hcl, ?_, ?_⟩, hpos, ?_, hiso⟩
  · refine (card_union_le _ _).trans (add_le_add (card_image_le.trans (by simp)) ?_)
    exact (card_union_le _ _).trans (by omega)
  · change |(m i : ℤ) - (Fintype.card V / r : ℕ)| ≤ _
    have h1 := abs_le.1 (hT.part_le i)
    have h2 : ((Fintype.card V / r : ℕ) : ℝ) ≤ Fintype.card V / r := Nat.cast_div_le
    have h3 : (Fintype.card V : ℝ) / r < (Fintype.card V / r : ℕ) + 1 := by
      rw [div_lt_iff₀ (by positivity)]
      have := Nat.lt_div_mul_add (a := Fintype.card V) hr
      have h4 : (Fintype.card V : ℝ) < (Fintype.card V / r : ℕ) * r + r := by exact_mod_cast this
      linarith
    have h4 : (m i : ℝ) ≤ #(F.part i) := by exact_mod_cast hm1 i
    have h5 : (#(F.part i) : ℝ) ≤ m i + K' := by exact_mod_cast hm2 i
    have h6 : |(m i : ℝ) - (Fintype.card V / r : ℕ)| ≤ 2 * K' + 1 := by
      rw [abs_le]; constructor <;> linarith
    exact_mod_cast h6
  · exact cliqueFree_of_hom (SimpleGraph.Hom.comap _ G) hG.1
  · exact hG.2.trans (SimpleGraph.chromaticNumber_mono_of_hom
      (⟨fun u => e (ret u), fun h => (hg _ _).1 h⟩ : G →g B))
  · have h1 := Desc.card_graph (d := d) hcl fun i => (hpos i).le
    rw [← Fintype.card_congr hiso.some.toEquiv] at h1
    have h2 : (r : ℤ) * (Fintype.card V / r : ℕ) + (Fintype.card V % r : ℕ) = Fintype.card V := by
      exact_mod_cast Nat.div_add_mod _ _
    linarith

end Exists

section List

/-- The descriptions with bounded parameters form a finite set. -/
lemma finite_desc (r M B : ℕ) : {d : Desc r | d.order ≤ M ∧ ∀ i, |d.offset i| ≤ B}.Finite := by
  have h1 : ({n : ℕ | n ≤ M} : Set ℕ).Finite := Set.finite_le_nat M
  have h2 : (Set.pi Set.univ fun _ => Set.Icc (-(B : ℤ)) B : Set (Fin r → ℤ)).Finite :=
    Set.Finite.pi fun _ => Set.finite_Icc _ _
  refine (h1.biUnion fun n _ => (((Set.finite_univ (α := SimpleGraph (Fin n) × (Fin r → Fin n))).prod h2).image
    fun x => (⟨n, x.1.1, x.1.2, x.2⟩ : Desc r))).subset ?_
  rintro ⟨n, H, c, b⟩ ⟨h3, h4⟩
  refine Set.mem_biUnion h3 ⟨((H, c), b), ⟨Set.mem_univ _, ?_⟩, rfl⟩
  exact fun i _ => abs_le.1 (h4 i)

/-- A finite set of descriptions, for each residue, contains a description of every graph with
bounded structure, and comparisons between described graphs are eventually constant. -/
lemma exists_list (r s : ℕ) (hr : 2 ≤ r) (K : ℝ) : ∃ (D : Finset (Desc r)) (a₀ : ℕ),
    (∀ d ∈ D, d.Valid s) ∧
    (∀ d ∈ D, ∀ a ≥ a₀, (∀ i, 0 < (a : ℤ) + d.offset i) ∧ Admissible r s (d.graph a)) ∧
    (∀ a ≥ a₀, ∀ d ∈ D, ∀ d' ∈ D, (rho (d.graph a) ≤ rho (d'.graph a) ↔
      ∀ᶠ b in atTop, rho (d.graph b) ≤ rho (d'.graph b))) ∧
    (∀ a ≥ a₀, ∀ d ∈ D, ∀ d' ∈ D, ((edges (d.graph a) : ℝ) ≤ edges (d'.graph a) ↔
      ∀ᶠ b in atTop, (edges (d.graph b) : ℝ) ≤ edges (d'.graph b))) ∧
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (F : Frame r G), Admissible r s G → Tight G F K →
      ∃ d ∈ D, d.rest = (Fintype.card V % r : ℕ) ∧ Nonempty (G ≃g d.graph (Fintype.card V / r)) := by
  obtain ⟨K', hK⟩ := exists_nat_ge K
  have hfin : {d : Desc r | (d.order ≤ r + 2 * K' ∧ ∀ i, |d.offset i| ≤ (2 * K' + 1 : ℕ)) ∧ d.Valid s}.Finite :=
    (finite_desc r (r + 2 * K') (2 * K' + 1)).subset fun d hd => hd.1
  have hmem : ∀ d, d ∈ hfin.toFinset ↔
      (d.order ≤ r + 2 * K' ∧ ∀ i, |d.offset i| ≤ (2 * K' + 1 : ℕ)) ∧ d.Valid s := fun d => hfin.mem_toFinset
  have h1 := eventual_order hfin.toFinset (fun d a => rho (d.graph a)) fun d hd d' hd' =>
    eventually_le_or (m := 1)
      (by simpa using Desc.rho_branch hr ((hmem d).1 hd).2.1 ((hmem d).1 hd).1.2)
      (by simpa using Desc.rho_branch hr ((hmem d').1 hd').2.1 ((hmem d').1 hd').1.2)
  have h2 := eventual_order hfin.toFinset (fun d a => (edges (d.graph a) : ℝ)) fun d hd d' hd' =>
    eventually_le_or (Desc.edges_branch ((hmem d).1 hd).2.1 ((hmem d).1 hd).1.2)
      (Desc.edges_branch ((hmem d').1 hd').2.1 ((hmem d').1 hd').1.2)
  obtain ⟨a₀, h3⟩ := eventually_atTop.1 (h1.and h2)
  refine ⟨hfin.toFinset, max a₀ (2 * K' + 2), fun d hd => ((hmem d).1 hd).2, fun d hd a ha => ?_,
    fun a ha => (h3 a ((le_max_left _ _).trans ha)).1, fun a ha => (h3 a ((le_max_left _ _).trans ha)).2,
    fun V _ G F hG hT => ?_⟩
  · have h4 : ∀ i, 0 < (a : ℤ) + d.offset i := fun i => by
      have := (abs_le.1 (((hmem d).1 hd).1.2 i)).1
      have := (le_max_right _ _).trans ha
      push_cast at *; omega
    exact ⟨h4, blow_admissible ((hmem d).1 hd).2.2 (Desc.size_pos h4)⟩
  · obtain ⟨d, a1, a2, a3, -, a4, a5⟩ := exists_desc (by omega) hG hT hK
    exact ⟨d, (hmem d).2 ⟨⟨a1, fun i => by push_cast; exact a2 i⟩, a3⟩, a4, a5⟩

variable {r s : ℕ}

lemma SpecMax.of_iso_ge {V W : Type} [Fintype V] [Fintype W] [Nonempty V] {G : SimpleGraph V}
    {H : SimpleGraph W} (hG : SpecMax r s G) (hH : Admissible r s H) (hc : Fintype.card W = Fintype.card V)
    (h : rho G ≤ rho H) : SpecMax r s H := by
  have : Nonempty W := Fintype.card_pos_iff.1 (hc ▸ Fintype.card_pos)
  refine ⟨hH, fun H' hH' => le_trans ?_ h⟩
  let e : W ≃ V := Fintype.equivOfCardEq hc
  have e1 := SimpleGraph.Iso.map e H'
  rw [rho_eq_of_iso e1]
  exact hG.2 _ (hH'.of_iso e1)

lemma SpecMax.of_iso {V W : Type} [Fintype V] [Fintype W] [Nonempty V] {G : SimpleGraph V}
    {H : SimpleGraph W} (hG : SpecMax r s G) (e : G ≃g H) : SpecMax r s H :=
  hG.of_iso_ge (hG.1.of_iso e) (Fintype.card_congr e.toEquiv).symm (rho_eq_of_iso e).le

lemma EdgeMax.of_iso_ge {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (hG : EdgeMax r s G) (hH : Admissible r s H) (hc : Fintype.card W = Fintype.card V)
    (h : edges G ≤ edges H) : EdgeMax r s H := by
  refine ⟨hH, fun H' hH' => le_trans ?_ h⟩
  let e : W ≃ V := Fintype.equivOfCardEq hc
  have e1 := SimpleGraph.Iso.map e H'
  rw [edges_eq_of_iso e1]
  exact hG.2 _ (hH'.of_iso e1)

/-- **Finite lists of all spectral maximizers.** For fixed `s` and `2 ≤ r` there are a threshold and,
for each residue modulo `r`, a finite nonempty list of descriptions, such that above the threshold
the spectral maximizers are exactly the graphs described by the list of the residue of the order. -/
theorem spectral_list (r s : ℕ) (hr : 2 ≤ r) : ∃ (n₀ : ℕ) (L : ℕ → Finset (Desc r)),
    (∀ b < r, (L b).Nonempty ∧ ∀ d ∈ L b, d.Valid s ∧ d.rest = b) ∧
    ∀ (V : Type) [Fintype V], n₀ ≤ Fintype.card V →
      (∀ d ∈ L (Fintype.card V % r), ∀ i, 0 < ((Fintype.card V / r : ℕ) : ℤ) + d.offset i) ∧
      ∀ G : SimpleGraph V, SpecMax r s G ↔
        ∃ d ∈ L (Fintype.card V % r), Nonempty (G ≃g d.graph (Fintype.card V / r)) := by
  have hr0 : 0 < r := by omega
  obtain ⟨K, -, n₁, hst⟩ := spec_structure r s hr
  obtain ⟨D, a₀, h1, h2, h3, -, h4⟩ := exists_list r s hr K
  let L : ℕ → Finset (Desc r) := fun b => D.filter fun d => d.rest = b ∧
    ∀ d' ∈ D, d'.rest = b → ∀ᶠ a in atTop, rho (d'.graph a) ≤ rho (d.graph a)
  have hL : ∀ b d, d ∈ L b ↔ d ∈ D ∧ d.rest = b ∧
      ∀ d' ∈ D, d'.rest = b → ∀ᶠ a in atTop, rho (d'.graph a) ≤ rho (d.graph a) := fun b d => mem_filter
  have hdiv : ∀ n ≥ max n₁ (r * (a₀ + 1)), n₁ ≤ n ∧ a₀ ≤ n / r ∧ 0 < n := fun n hn => by
    have h5 := (le_max_right _ _).trans hn
    refine ⟨(le_max_left _ _).trans hn, (Nat.le_div_iff_mul_le hr0).2 ?_, ?_⟩
    · have : a₀ * r = r * a₀ := mul_comm _ _
      rw [mul_add] at h5; omega
    · have : 0 < r * (a₀ + 1) := by positivity
      omega
  -- a described graph has the right order
  have hcard : ∀ (V : Type) [Fintype V], max n₁ (r * (a₀ + 1)) ≤ Fintype.card V → ∀ d ∈ D,
      d.rest = (Fintype.card V % r : ℕ) →
      Fintype.card (Σ v, Fin (d.size (Fintype.card V / r) v)) = Fintype.card V := by
    intro V _ hV d hd hrest
    have h5 := Desc.card_graph (h1 d hd).1 fun i => ((h2 d hd _ (hdiv _ hV).2.1).1 i).le
    have h6 : (r : ℤ) * (Fintype.card V / r : ℕ) + (Fintype.card V % r : ℕ) = Fintype.card V := by
      exact_mod_cast Nat.div_add_mod _ _
    rw [hrest, h6] at h5; exact_mod_cast h5
  have hforward : ∀ (V : Type) [Fintype V], max n₁ (r * (a₀ + 1)) ≤ Fintype.card V →
      ∀ G : SimpleGraph V, SpecMax r s G →
        ∃ d ∈ L (Fintype.card V % r), Nonempty (G ≃g d.graph (Fintype.card V / r)) := by
    intro V _ hV G hG
    obtain ⟨b1, b2, b3⟩ := hdiv _ hV
    have : Nonempty V := Fintype.card_pos_iff.1 b3
    obtain ⟨-, F, hT, -⟩ := (hst V b1).1 G hG
    obtain ⟨d, hd, c1, ⟨e⟩⟩ := h4 V G F hG.1 hT
    refine ⟨d, (hL _ _).2 ⟨hd, c1, fun d' hd' c2 => ?_⟩, ⟨e⟩⟩
    rw [← h3 _ b2 d' hd' d hd]
    have hmax := hG.of_iso e
    have hc := (hcard V hV d' hd' c2).trans (hcard V hV d hd c1).symm
    have : Nonempty (Σ v, Fin (d.size (Fintype.card V / r) v)) := ⟨e (Classical.arbitrary V)⟩
    have : Nonempty (Σ v, Fin (d'.size (Fintype.card V / r) v)) :=
      Fintype.card_pos_iff.1 (hc ▸ Fintype.card_pos)
    have e1 := SimpleGraph.Iso.map (Fintype.equivOfCardEq hc) (d'.graph (Fintype.card V / r))
    rw [rho_eq_of_iso e1]
    exact hmax.2 _ ((h2 d' hd' _ b2).2.of_iso e1)
  refine ⟨max n₁ (r * (a₀ + 1)), L, fun b hb => ⟨?_, fun d hd => ?_⟩, fun V _ hV => ⟨fun d hd => ?_,
    fun G => ⟨hforward V hV G, ?_⟩⟩⟩
  · obtain ⟨n, hn, hnb⟩ : ∃ n, max n₁ (r * (a₀ + 1)) ≤ n ∧ n % r = b := by
      refine ⟨b + r * max n₁ (r * (a₀ + 1)), ?_, ?_⟩
      · have := Nat.le_mul_of_pos_left (max n₁ (r * (a₀ + 1))) hr0; omega
      · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
    have hn' : max n₁ (r * (a₀ + 1)) ≤ Fintype.card (Fin n) := by rwa [Fintype.card_fin]
    obtain ⟨G, hG⟩ := (hst (Fin n) (hdiv _ hn').1).2.1
    obtain ⟨d, hd, -⟩ := hforward _ hn' G hG
    rw [Fintype.card_fin, hnb] at hd
    exact ⟨d, hd⟩
  · have := (hL b d).1 hd
    exact ⟨h1 d this.1, this.2.1⟩
  · exact (h2 d ((hL _ _).1 hd).1 _ (hdiv _ hV).2.1).1
  · rintro ⟨d, hd, ⟨e⟩⟩
    obtain ⟨b1, b2, b3⟩ := hdiv _ hV
    have : Nonempty V := Fintype.card_pos_iff.1 b3
    obtain ⟨hd1, hd2, hd3⟩ := (hL _ _).1 hd
    obtain ⟨G', hG'⟩ := (hst V b1).2.1
    obtain ⟨d', hd', ⟨e'⟩⟩ := hforward V hV G' hG'
    have h5 := (h3 _ b2 d' ((hL _ _).1 hd').1 d hd1).2 (hd3 d' ((hL _ _).1 hd').1 ((hL _ _).1 hd').2.1)
    refine hG'.of_iso_ge ((h2 d hd1 _ b2).2.of_iso e.symm) rfl ?_
    rw [rho_eq_of_iso e, rho_eq_of_iso e']; exact h5

/-- **A description of an edge maximizer.** For fixed `s` and `2 ≤ r` there are a threshold and, for
each residue modulo `r`, one description that gives an edge maximizer at every order above the
threshold. -/
theorem edge_list (r s : ℕ) (hr : 2 ≤ r) : ∃ (n₀ : ℕ) (d : ℕ → Desc r),
    (∀ b < r, (d b).Valid s ∧ (d b).rest = b) ∧
    ∀ (V : Type) [Fintype V], n₀ ≤ Fintype.card V →
      (∀ i, 0 < ((Fintype.card V / r : ℕ) : ℤ) + (d (Fintype.card V % r)).offset i) ∧
      ∃ G : SimpleGraph V, EdgeMax r s G ∧
        Nonempty (G ≃g (d (Fintype.card V % r)).graph (Fintype.card V / r)) := by
  have hr0 : 0 < r := by omega
  obtain ⟨K, -, n₁, hst⟩ := edge_structure r s hr
  obtain ⟨D, a₀, h1, h2, -, h3, h4⟩ := exists_list r s hr K
  have hdiv : ∀ n ≥ max n₁ (r * (a₀ + 1)), n₁ ≤ n ∧ a₀ ≤ n / r := fun n hn => by
    have h5 := (le_max_right _ _).trans hn
    refine ⟨(le_max_left _ _).trans hn, (Nat.le_div_iff_mul_le hr0).2 ?_⟩
    have : a₀ * r = r * a₀ := mul_comm _ _
    rw [mul_add] at h5; omega
  have hcard : ∀ (V : Type) [Fintype V], max n₁ (r * (a₀ + 1)) ≤ Fintype.card V → ∀ d ∈ D,
      d.rest = (Fintype.card V % r : ℕ) →
      Fintype.card (Σ v, Fin (d.size (Fintype.card V / r) v)) = Fintype.card V := by
    intro V _ hV d hd hrest
    have h5 := Desc.card_graph (h1 d hd).1 fun i => ((h2 d hd _ (hdiv _ hV).2).1 i).le
    have h6 : (r : ℤ) * (Fintype.card V / r : ℕ) + (Fintype.card V % r : ℕ) = Fintype.card V := by
      exact_mod_cast Nat.div_add_mod _ _
    rw [hrest, h6] at h5; exact_mod_cast h5
  -- an edge maximizer with a description
  have hforward : ∀ (V : Type) [Fintype V], max n₁ (r * (a₀ + 1)) ≤ Fintype.card V →
      ∃ G : SimpleGraph V, EdgeMax r s G ∧ ∃ d ∈ D, d.rest = (Fintype.card V % r : ℕ) ∧
        Nonempty (G ≃g d.graph (Fintype.card V / r)) := by
    intro V _ hV
    obtain ⟨G, hG, hgood⟩ := (hst V (hdiv _ hV).1).2.1
    obtain ⟨F, hT, -⟩ := (hst V (hdiv _ hV).1).1 G hG hgood
    exact ⟨G, hG, h4 V G F hG.1 hT⟩
  have hex : ∀ b, ∃ d : Desc r, b < r → d ∈ D ∧ d.rest = b ∧
      ∀ d' ∈ D, d'.rest = b → ∀ᶠ a in atTop, (edges (d'.graph a) : ℝ) ≤ edges (d.graph a) := by
    intro b
    by_cases hb : b < r
    · obtain ⟨n, hn, hnb⟩ : ∃ n, max n₁ (r * (a₀ + 1)) ≤ n ∧ n % r = b := by
        refine ⟨b + r * max n₁ (r * (a₀ + 1)), ?_, ?_⟩
        · have := Nat.le_mul_of_pos_left (max n₁ (r * (a₀ + 1))) hr0; omega
        · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
      have hn' : max n₁ (r * (a₀ + 1)) ≤ Fintype.card (Fin n) := by rwa [Fintype.card_fin]
      obtain ⟨G, hG, d, hd, c1, ⟨e⟩⟩ := hforward (Fin n) hn'
      refine ⟨d, fun _ => ⟨hd, ?_, fun d' hd' c2 => ?_⟩⟩
      · rw [c1, Fintype.card_fin, hnb]
      · rw [← h3 _ (hdiv _ hn').2 d' hd' d hd, ← edges_eq_of_iso e]
        have hc := hcard (Fin n) hn' d' hd' (by rw [c2, Fintype.card_fin, hnb])
        have e1 := SimpleGraph.Iso.map (Fintype.equivOfCardEq hc) (d'.graph (Fintype.card (Fin n) / r))
        rw [edges_eq_of_iso e1]
        exact_mod_cast hG.2 _ ((h2 d' hd' _ (hdiv _ hn').2).2.of_iso e1)
    · exact ⟨⟨r, ⊥, id, 0⟩, fun h => absurd h hb⟩
  choose d hd using hex
  refine ⟨max n₁ (r * (a₀ + 1)), d, fun b hb => ⟨h1 _ (hd b hb).1, (hd b hb).2.1⟩, fun V _ hV => ?_⟩
  obtain ⟨b1, b2⟩ := hdiv _ hV
  obtain ⟨hd1, hd2, hd3⟩ := hd _ (Nat.mod_lt (Fintype.card V) hr0)
  refine ⟨(h2 _ hd1 _ b2).1, ?_⟩
  have e1 := SimpleGraph.Iso.map (Fintype.equivOfCardEq (hcard V hV _ hd1 hd2))
    ((d (Fintype.card V % r)).graph (Fintype.card V / r))
  refine ⟨_, ?_, ⟨e1.symm⟩⟩
  obtain ⟨G', hG', d', hd', c1, ⟨e'⟩⟩ := hforward V hV
  refine hG'.of_iso_ge ((h2 _ hd1 _ b2).2.of_iso e1) rfl ?_
  rw [edges_eq_of_iso e', ← edges_eq_of_iso e1]
  exact_mod_cast (h3 _ b2 d' hd' _ hd1).2 (hd3 d' hd' c1)

end List

end ChromaticTuranSecondLayer
