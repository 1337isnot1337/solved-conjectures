import Conjectures.LiuMubayiNonjump.Certificate
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination

/-!
# A non-jump for 3-graphs strictly between `0.33025` and `0.331`

Formalization of `results/liu-mubayi-nonjump/CHAIN.md`. The chain of finite 3-graphs `G_n` is
built explicitly; its Lagrangians `M_n` are shown to lie in `[Lp, U)` and to decrease strictly,
and the blow-up criterion turning such a sequence into a non-jump is proved (no hypotheses).
The finite polynomial inequalities are checked by the kernel-evaluated Bernstein certificate in
`Conjectures.LiuMubayiNonjump.Certificate`.

Main results: `LiuMubayiNonjump.liu_mubayi_nonjump_below_one_third` and
`LiuMubayiNonjump.liu_mubayi_conjecture_lower_false`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace LiuMubayiNonjump

noncomputable section

open Finset
/-! ## Edge polynomials -/

/-- The edge polynomial `P_E(w) = ∑_{e ∈ E} ∏_{v ∈ e} w v` (the Lagrangian polynomial). -/
def Pol {V : Type*} (E : Finset (Finset V)) (w : V → ℝ) : ℝ := ∑ e ∈ E, ∏ v ∈ e, w v

/-- Nonnegative weightings of total mass one. -/
def Simp (V : Type*) [Fintype V] : Set (V → ℝ) := {w | (∀ v, 0 ≤ w v) ∧ ∑ v, w v = 1}

/-- Every edge has exactly three vertices. -/
def Unif3 {V : Type*} (E : Finset (Finset V)) : Prop := ∀ e ∈ E, e.card = 3

theorem Pol_union {V : Type*} [DecidableEq V] {E F : Finset (Finset V)} (h : Disjoint E F)
    (w : V → ℝ) : Pol (E ∪ F) w = Pol E w + Pol F w := Finset.sum_union h

/-- Lifting vertex sets along an embedding. -/
def liftE {α γ : Type*} (f : α ↪ γ) : Finset α ↪ Finset γ := ⟨Finset.map f, Finset.map_injective f⟩

theorem Pol_map {α γ : Type*} (f : α ↪ γ) (E : Finset (Finset α)) (w : γ → ℝ) :
    Pol (E.map (liftE f)) w = Pol E (fun v => w (f v)) := by
  simp [Pol, liftE, Finset.sum_map, Finset.prod_map]

theorem Unif3_map {α γ : Type*} (f : α ↪ γ) {E : Finset (Finset α)} (h : Unif3 E) :
    Unif3 (E.map (liftE f)) := by
  intro e he
  simp only [Finset.mem_map, liftE, Function.Embedding.coeFn_mk] at he
  obtain ⟨e0, he0, rfl⟩ := he
  rw [Finset.card_map]; exact h e0 he0

theorem Unif3_union {V : Type*} [DecidableEq V] {E F : Finset (Finset V)} (h1 : Unif3 E)
    (h2 : Unif3 F) : Unif3 (E ∪ F) := by
  intro e he
  rcases Finset.mem_union.1 he with h | h
  · exact h1 e h
  · exact h2 e h

theorem card_triple {V : Type*} [DecidableEq V] {a b c : V} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : ({a, b, c} : Finset V).card = 3 :=
  Finset.card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩

theorem Unif3_image_triple {ι V : Type*} [DecidableEq V] (s : Finset ι) (a b c : ι → V)
    (hab : ∀ i ∈ s, a i ≠ b i) (hac : ∀ i ∈ s, a i ≠ c i) (hbc : ∀ i ∈ s, b i ≠ c i) :
    Unif3 (s.image fun i => ({a i, b i, c i} : Finset V)) := by
  intro e he
  simp only [Finset.mem_image] at he
  obtain ⟨i, hi, rfl⟩ := he
  exact card_triple (hab i hi) (hac i hi) (hbc i hi)

theorem Pol_image_triple {ι V : Type*} [DecidableEq V] (s : Finset ι) (a b c : ι → V)
    (w : V → ℝ) (hab : ∀ i ∈ s, a i ≠ b i) (hac : ∀ i ∈ s, a i ≠ c i)
    (hbc : ∀ i ∈ s, b i ≠ c i)
    (hinj : ∀ i ∈ s, ∀ j ∈ s, ({a i, b i, c i} : Finset V) = {a j, b j, c j} → i = j) :
    Pol (s.image fun i => ({a i, b i, c i} : Finset V)) w
      = ∑ i ∈ s, w (a i) * w (b i) * w (c i) := by
  unfold Pol
  rw [Finset.sum_image hinj]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.prod_insert (by simp [hab i hi, hac i hi]), Finset.prod_insert (by simp [hbc i hi]),
    Finset.prod_singleton]
  ring

theorem Pol_nonneg {V : Type*} (E : Finset (Finset V)) (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) :
    0 ≤ Pol E w :=
  Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun v _ => hw v

theorem Pol_smul {V : Type*} {E : Finset (Finset V)} (hE : Unif3 E) (a : ℝ) (w : V → ℝ) :
    Pol E (fun v => a * w v) = a^3 * Pol E w := by
  unfold Pol
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, hE e he]

theorem Pol_zero {V : Type*} {E : Finset (Finset V)} (hE : Unif3 E) (w : V → ℝ)
    (hw : ∀ v, w v = 0) : Pol E w = 0 := by
  have : w = fun v => (0:ℝ) * w v := by funext v; simp [hw v]
  rw [this, Pol_smul hE]; ring

theorem Pol_continuous {V : Type*} (E : Finset (Finset V)) : Continuous (Pol E) := by
  unfold Pol
  exact continuous_finsetSum _ fun e _ => continuous_finsetProd _ fun v _ => continuous_apply v

/-- If every weighting of mass zero vanishes. -/
theorem eq_zero_of_sum_zero {V : Type*} [Fintype V] (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    (hs : ∑ v, w v = 0) (v : V) : w v = 0 :=
  (Finset.sum_eq_zero_iff_of_nonneg (fun v _ => hw v)).1 hs v (Finset.mem_univ v)

/-! ## The terminal graph `B` and its clone lift

`bstep E` takes three disjoint copies of `E` and adds all triples meeting all three copies.
Starting from two vertices and no edges (the two clones of the single vertex) and applying
`bstep` three times gives the lift of the 27-vertex graph `B` to `54` clone vertices. -/

section BStep
variable {β : Type} [Fintype β] [DecidableEq β]

def embI (i : Fin 3) : β ↪ Fin 3 × β := ⟨fun v => (i, v), fun _ _ h => (Prod.ext_iff.1 h).2⟩

def bstep (E : Finset (Finset β)) : Finset (Finset (Fin 3 × β)) :=
  ((E.map (liftE (embI 0)) ∪ E.map (liftE (embI 1))) ∪ E.map (liftE (embI 2))) ∪
    (Finset.univ : Finset (β × β × β)).image
      (fun p => ({((0 : Fin 3), p.1), ((1 : Fin 3), p.2.1), ((2 : Fin 3), p.2.2)} : Finset _))

theorem fst_of_mem_map (i : Fin 3) {E : Finset (Finset β)} {e : Finset (Fin 3 × β)}
    (he : e ∈ E.map (liftE (embI i))) : ∀ x ∈ e, x.1 = i := by
  simp only [Finset.mem_map, liftE, Function.Embedding.coeFn_mk] at he
  obtain ⟨e0, -, rfl⟩ := he
  intro x hx
  simp only [Finset.mem_map, embI, Function.Embedding.coeFn_mk] at hx
  obtain ⟨v, _, rfl⟩ := hx
  rfl

theorem exists_fst_of_mem_map (i : Fin 3) {E : Finset (Finset β)} (hE : Unif3 E)
    {e : Finset (Fin 3 × β)} (he : e ∈ E.map (liftE (embI i))) : ∃ x ∈ e, x.1 = i := by
  simp only [Finset.mem_map, liftE, Function.Embedding.coeFn_mk] at he
  obtain ⟨e0, he0, rfl⟩ := he
  have : e0.Nonempty := by
    rw [← Finset.card_pos, hE e0 he0]; norm_num
  obtain ⟨v, hv⟩ := this
  exact ⟨(i, v), Finset.mem_map.2 ⟨v, hv, rfl⟩, rfl⟩

theorem disj_maps {E : Finset (Finset β)} (hE : Unif3 E) {i j : Fin 3} (hij : i ≠ j) :
    Disjoint (E.map (liftE (embI i))) (E.map (liftE (embI j))) := by
  rw [Finset.disjoint_left]
  intro e h1 h2
  obtain ⟨x, hx, hxi⟩ := exists_fst_of_mem_map i hE h1
  exact hij (hxi.symm.trans (fst_of_mem_map j h2 x hx))

theorem disj_map_cross {E : Finset (Finset β)} (i : Fin 3) :
    Disjoint (E.map (liftE (embI i))) ((Finset.univ : Finset (β × β × β)).image
      (fun p => ({((0 : Fin 3), p.1), ((1 : Fin 3), p.2.1), ((2 : Fin 3), p.2.2)} : Finset _))) := by
  rw [Finset.disjoint_left]
  intro e h1 h2
  have hf := fst_of_mem_map i h1
  simp only [Finset.mem_image, Finset.mem_univ, true_and] at h2
  obtain ⟨p, rfl⟩ := h2
  have a := hf _ (by simp : ((0 : Fin 3), p.1) ∈ ({((0 : Fin 3), p.1), ((1 : Fin 3), p.2.1),
    ((2 : Fin 3), p.2.2)} : Finset _))
  have b := hf _ (by simp : ((1 : Fin 3), p.2.1) ∈ ({((0 : Fin 3), p.1), ((1 : Fin 3), p.2.1),
    ((2 : Fin 3), p.2.2)} : Finset _))
  simp only at a b
  rw [← a] at b
  exact absurd b (by decide)

theorem Unif3_bstep {E : Finset (Finset β)} (hE : Unif3 E) : Unif3 (bstep E) := by
  unfold bstep
  refine Unif3_union (Unif3_union (Unif3_union (Unif3_map _ hE) (Unif3_map _ hE))
    (Unif3_map _ hE)) ?_
  exact Unif3_image_triple _ (fun p : β × β × β => ((0 : Fin 3), p.1))
    (fun p => ((1 : Fin 3), p.2.1)) (fun p => ((2 : Fin 3), p.2.2))
    (fun _ _ => by simp [Prod.ext_iff]) (fun _ _ => by simp [Prod.ext_iff])
    (fun _ _ => by simp [Prod.ext_iff])

theorem Pol_bstep {E : Finset (Finset β)} (hE : Unif3 E) (z : Fin 3 × β → ℝ) :
    Pol (bstep E) z = Pol E (fun v => z (0, v)) + Pol E (fun v => z (1, v)) +
      Pol E (fun v => z (2, v)) +
      (∑ v, z (0, v)) * (∑ v, z (1, v)) * (∑ v, z (2, v)) := by
  unfold bstep
  rw [Pol_union, Pol_union, Pol_union, Pol_map, Pol_map, Pol_map]
  · congr 1
    rw [Pol_image_triple]
    · rw [Fintype.sum_prod_type, Finset.sum_mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
    · intro p _ h; simp [Prod.ext_iff] at h
    · intro p _ h; simp [Prod.ext_iff] at h
    · intro p _ h; simp [Prod.ext_iff] at h
    · intro p _ q _ h
      have h0 : ((0 : Fin 3), p.1) ∈ ({((0 : Fin 3), q.1), ((1 : Fin 3), q.2.1),
          ((2 : Fin 3), q.2.2)} : Finset _) := by rw [← h]; simp
      have h1 : ((1 : Fin 3), p.2.1) ∈ ({((0 : Fin 3), q.1), ((1 : Fin 3), q.2.1),
          ((2 : Fin 3), q.2.2)} : Finset _) := by rw [← h]; simp
      have h2 : ((2 : Fin 3), p.2.2) ∈ ({((0 : Fin 3), q.1), ((1 : Fin 3), q.2.1),
          ((2 : Fin 3), q.2.2)} : Finset _) := by rw [← h]; simp
      simp [Prod.ext_iff] at h0 h1 h2
      exact Prod.ext h0 (Prod.ext h1 h2)
  · exact disj_maps hE (by decide)
  · rw [Finset.disjoint_union_left]; exact ⟨disj_maps hE (by decide), disj_maps hE (by decide)⟩
  · rw [Finset.disjoint_union_left, Finset.disjoint_union_left]
    exact ⟨⟨disj_map_cross 0, disj_map_cross 1⟩, disj_map_cross 2⟩

end BStep
/-! ### The bound `λ(B) = 91/2187` -/

theorem amgm_mix (b i j k : ℝ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1/24) (hi : 0 ≤ i) (hj : 0 ≤ j)
    (hk : 0 ≤ k) : b*(i^3+j^3+k^3) + i*j*k ≤ (1/27 + b/9)*(i+j+k)^3 := by
  have hs : 0 ≤ i + j + k := by linarith
  have h1 : 27*(i*j*k) ≤ (i+j+k)^3 := by
    nlinarith [mul_nonneg hs (sq_nonneg (i-j)), mul_nonneg hs (sq_nonneg (j-k)),
      mul_nonneg hs (sq_nonneg (k-i)), mul_nonneg hi (sq_nonneg (j-k)),
      mul_nonneg hj (sq_nonneg (k-i)), mul_nonneg hk (sq_nonneg (i-j))]
  have h2 : (i^3+j^3+k^3) + 24*(i*j*k) ≤ (i+j+k)^3 := by
    nlinarith [mul_nonneg hi (sq_nonneg (j-k)), mul_nonneg hj (sq_nonneg (k-i)),
      mul_nonneg hk (sq_nonneg (i-j))]
  have e1 : 0 ≤ 1 - 24*b := by linarith
  nlinarith [mul_le_mul_of_nonneg_left h1 e1, mul_le_mul_of_nonneg_left h2 hb0]

section BBound
variable {β : Type} [Fintype β] [DecidableEq β]

theorem sum_fin3_prod (z : Fin 3 × β → ℝ) :
    ∑ v, z v = (∑ v, z (0, v)) + (∑ v, z (1, v)) + (∑ v, z (2, v)) := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_three]

theorem bstep_upper {E : Finset (Finset β)} (hE : Unif3 E) {b : ℝ} (hb0 : 0 ≤ b)
    (hb1 : b ≤ 1/24) (hb : ∀ z : β → ℝ, (∀ v, 0 ≤ z v) → Pol E z ≤ b * (∑ v, z v)^3)
    (z : Fin 3 × β → ℝ) (hz : ∀ v, 0 ≤ z v) :
    Pol (bstep E) z ≤ (1/27 + b/9) * (∑ v, z v)^3 := by
  rw [Pol_bstep hE, sum_fin3_prod]
  have a0 := hb _ (fun v => hz (0, v))
  have a1 := hb _ (fun v => hz (1, v))
  have a2 := hb _ (fun v => hz (2, v))
  have m0 : 0 ≤ ∑ v, z (0, v) := Finset.sum_nonneg fun v _ => hz _
  have m1 : 0 ≤ ∑ v, z (1, v) := Finset.sum_nonneg fun v _ => hz _
  have m2 : 0 ≤ ∑ v, z (2, v) := Finset.sum_nonneg fun v _ => hz _
  have := amgm_mix b _ _ _ hb0 hb1 m0 m1 m2
  nlinarith

theorem bstep_const {E : Finset (Finset β)} (hE : Unif3 E) {b : ℝ}
    (hb : ∀ κ : ℝ, Pol E (fun _ => κ) = b * ((Fintype.card β : ℝ) * κ)^3) (κ : ℝ) :
    Pol (bstep E) (fun _ => κ) =
      (1/27 + b/9) * ((Fintype.card (Fin 3 × β) : ℝ) * κ)^3 := by
  rw [Pol_bstep hE, hb, Fintype.card_prod, Fintype.card_fin]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  push_cast; ring

end BBound

def embS {α : Type*} : α ↪ Option α := ⟨some, Option.some_injective α⟩

@[simp] theorem embS_apply {α : Type*} (v : α) : embS v = some v := rfl

abbrev B3v : Type := Fin 3 × (Fin 3 × (Fin 3 × Bool))

/-- The edges of the lift of `B` to its `54` clone vertices. -/
def BE3 : Finset (Finset B3v) := bstep (bstep (bstep (∅ : Finset (Finset Bool))))

theorem Unif3_empty {V : Type*} : Unif3 (∅ : Finset (Finset V)) := by
  intro e he; simp at he

theorem Unif3_BE3 : Unif3 BE3 := Unif3_bstep (Unif3_bstep (Unif3_bstep Unif3_empty))

theorem BE3_upper (z : B3v → ℝ) (hz : ∀ v, 0 ≤ z v) : Pol BE3 z ≤ cc * (∑ v, z v)^3 := by
  have h0 : ∀ z : Bool → ℝ, (∀ v, 0 ≤ z v) → Pol (∅ : Finset (Finset Bool)) z ≤
      0 * (∑ v, z v)^3 := by intro z _; simp [Pol]
  have h1 := bstep_upper Unif3_empty (le_refl 0) (by norm_num) h0
  have h2 := bstep_upper (Unif3_bstep Unif3_empty) (by norm_num) (by norm_num) h1
  have h3 := bstep_upper (Unif3_bstep (Unif3_bstep Unif3_empty)) (by norm_num) (by norm_num) h2
  have := h3 z hz
  unfold cc; unfold BE3
  convert this using 2; norm_num

theorem BE3_const (κ : ℝ) : Pol BE3 (fun _ => κ) = cc * (54 * κ)^3 := by
  have h0 : ∀ κ : ℝ, Pol (∅ : Finset (Finset Bool)) (fun _ => κ) =
      0 * ((Fintype.card Bool : ℝ) * κ)^3 := by intro κ; simp [Pol]
  have h1 := bstep_const Unif3_empty h0
  have h2 := bstep_const (Unif3_bstep Unif3_empty) h1
  have h3 := bstep_const (Unif3_bstep (Unif3_bstep Unif3_empty)) h2
  rw [BE3, h3]
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, cc]
  norm_num

/-! ### The graphs `T_0` -/

def sideF : Finset B3v := Finset.univ.filter (fun v : B3v => v.2.2.2 = false)
def sideT : Finset B3v := Finset.univ.filter (fun v : B3v => v.2.2.2 = true)

/-- `T_0`: the clone lift of `B` plus a distinguished vertex `none` with all edges through it
and a pair of clones on opposite sides. -/
def T0E : Finset (Finset (Option B3v)) :=
  BE3.map (liftE embS) ∪
    (sideF ×ˢ sideT).image (fun p => ({none, some p.1, some p.2} : Finset (Option B3v)))

theorem none_not_mem_map_some {α : Type*} {E : Finset (Finset α)} {e : Finset (Option α)}
    (he : e ∈ E.map (liftE embS)) : (none : Option α) ∉ e := by
  simp only [Finset.mem_map, liftE, Function.Embedding.coeFn_mk] at he
  obtain ⟨e0, -, rfl⟩ := he
  simp [embS]

theorem disj_of_sig {V : Type*} {E F : Finset (Finset V)} (f : Finset V → Prop)
    (h1 : ∀ e ∈ E, f e) (h2 : ∀ e ∈ F, ¬ f e) : Disjoint E F :=
  Finset.disjoint_left.2 fun e he hf => h2 e hf (h1 e he)

theorem side_ne {p : B3v × B3v} (hp : p ∈ sideF ×ˢ sideT) : p.1 ≠ p.2 := by
  simp only [sideF, sideT, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
    true_and] at hp
  intro h; rw [h] at hp; rw [hp.1] at hp; exact absurd hp.2 (by decide)

theorem Unif3_T0E : Unif3 T0E := by
  unfold T0E
  refine Unif3_union (Unif3_map _ Unif3_BE3) ?_
  exact Unif3_image_triple (sideF ×ˢ sideT) (fun _ => (none : Option B3v)) (fun p => some p.1) (fun p => some p.2)
    (fun _ _ => by simp) (fun _ _ => by simp) (fun p hp h => side_ne hp (Option.some.inj h))

theorem Pol_T0E (w : Option B3v → ℝ) :
    Pol T0E w = Pol BE3 (fun v => w (some v)) +
      w none * (∑ v ∈ sideF, w (some v)) * (∑ v ∈ sideT, w (some v)) := by
  unfold T0E
  rw [Pol_union, Pol_map]
  · rw [Pol_image_triple (s := sideF ×ˢ sideT) (fun _ => none) (fun p => some p.1)
      (fun p => some p.2) w (fun _ _ => by simp) (fun _ _ => by simp)
      (fun p hp h => side_ne hp (Option.some.inj h))]
    · have : ∑ p ∈ sideF ×ˢ sideT, w none * w (some p.1) * w (some p.2) =
          w none * ((∑ v ∈ sideF, w (some v)) * (∑ v ∈ sideT, w (some v))) := by
        rw [Finset.sum_mul_sum, Finset.mul_sum, Finset.sum_product]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        ring
      rw [this]; simp only [embS_apply]; ring
    · intro p hp q hq h
      have h1 : some p.1 ∈ ({none, some q.1, some q.2} : Finset (Option B3v)) := by
        rw [← h]; simp
      have h2 : some p.2 ∈ ({none, some q.1, some q.2} : Finset (Option B3v)) := by
        rw [← h]; simp
      simp only [sideF, sideT, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
        true_and] at hp hq
      simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, false_or,
        Option.some.injEq] at h1 h2
      rcases h1 with h1 | h1
      · rcases h2 with h2 | h2
        · rw [h2] at hp; exact absurd (hp.2.symm.trans hq.1) (by decide)
        · exact Prod.ext h1 h2
      · rw [h1] at hp; exact absurd (hp.1.symm.trans hq.2) (by decide)
  · exact disj_of_sig (fun e => (none : Option B3v) ∉ e) (fun e he => none_not_mem_map_some he)
      (fun e he => by
        simp only [Finset.mem_image] at he
        obtain ⟨p, -, rfl⟩ := he
        simp)
/-! ### One step of the chain -/

def embS2 {α : Type*} : α ↪ Option (Option α) :=
  ⟨fun v => some (some v), fun _ _ h => Option.some.inj (Option.some.inj h)⟩

@[simp] theorem embS2_apply {α : Type*} (v : α) : embS2 v = some (some v) := rfl

section Step
variable {α : Type} [Fintype α] [DecidableEq α]

/-- One step: keep the edges, add `x = some none`, `y = none`, all triples on `x, y` and one old
vertex, and all triples on `x`, the old distinguished vertex `a` and one other old vertex. -/
def stepE (E : Finset (Finset α)) (a : α) : Finset (Finset (Option (Option α))) :=
  (E.map (liftE embS2) ∪
    (Finset.univ : Finset α).image (fun v => ({none, some none, some (some v)} : Finset _))) ∪
    (Finset.univ.filter (· ≠ a)).image
      (fun v => ({some none, some (some a), some (some v)} : Finset (Option (Option α))))

theorem mem_map_embS2 {E : Finset (Finset α)} {e : Finset (Option (Option α))}
    (he : e ∈ E.map (liftE embS2)) : none ∉ e ∧ some none ∉ e := by
  simp only [Finset.mem_map, liftE, Function.Embedding.coeFn_mk] at he
  obtain ⟨e0, -, rfl⟩ := he
  simp

theorem Unif3_stepE {E : Finset (Finset α)} (hE : Unif3 E) (a : α) : Unif3 (stepE E a) := by
  unfold stepE
  refine Unif3_union (Unif3_union (Unif3_map _ hE) ?_) ?_
  · exact Unif3_image_triple _ (fun _ => none) (fun _ => some none) (fun v => some (some v))
      (fun _ _ => by simp) (fun _ _ => by simp) (fun _ _ => by simp)
  · refine Unif3_image_triple _ (fun _ => some none) (fun _ => some (some a))
      (fun v => some (some v)) (fun _ _ => by simp) (fun _ _ => by simp) ?_
    intro v hv h
    simp only [Finset.mem_filter] at hv
    exact hv.2 (Option.some.inj (Option.some.inj h)).symm

theorem sum_ne (f : α → ℝ) (a : α) :
    ∑ v ∈ Finset.univ.filter (· ≠ a), f v = (∑ v, f v) - f a := by
  rw [Finset.filter_ne', Finset.sum_erase_eq_sub (Finset.mem_univ a)]

theorem Pol_stepE {E : Finset (Finset α)} (a : α) (w : Option (Option α) → ℝ) :
    Pol (stepE E a) w = Pol E (fun v => w (some (some v))) +
      w none * w (some none) * (∑ v, w (some (some v))) +
      w (some none) * w (some (some a)) * ((∑ v, w (some (some v))) - w (some (some a))) := by
  unfold stepE
  rw [Pol_union, Pol_union, Pol_map]
  · rw [Pol_image_triple (s := Finset.univ) (fun _ => none) (fun _ => some none)
      (fun v => some (some v)) w (fun _ _ => by simp) (fun _ _ => by simp) (fun _ _ => by simp)
      (fun v _ v' _ h => by
        have : some (some v) ∈ ({none, some none, some (some v')} : Finset (Option (Option α))) := by
          rw [← h]; simp
        simpa using this)]
    rw [Pol_image_triple (s := Finset.univ.filter (· ≠ a)) (fun _ => some none)
      (fun _ => some (some a)) (fun v => some (some v)) w (fun _ _ => by simp)
      (fun _ _ => by simp)
      (fun v hv h => by
        simp only [Finset.mem_filter] at hv
        exact hv.2 (Option.some.inj (Option.some.inj h)).symm)
      (fun v hv v' _ h => by
        simp only [Finset.mem_filter] at hv
        have : some (some v) ∈
            ({some none, some (some a), some (some v')} : Finset (Option (Option α))) := by
          rw [← h]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, false_or,
          Option.some.injEq] at this
        rcases this with h' | h'
        · exact absurd h' hv.2
        · exact h')]
    rw [sum_ne (fun v => w (some none) * w (some (some a)) * w (some (some v))) a,
      ← Finset.mul_sum, ← Finset.mul_sum]
    simp only [embS2_apply]
    ring
  · exact disj_of_sig (fun e => none ∉ e) (fun e he => (mem_map_embS2 he).1)
      (fun e he => by
        simp only [Finset.mem_image] at he
        obtain ⟨v, -, rfl⟩ := he
        simp)
  · refine disj_of_sig (fun e => none ∈ e ∨ some none ∉ e) ?_ ?_
    · intro e he
      rcases Finset.mem_union.1 he with h | h
      · exact Or.inr (mem_map_embS2 h).2
      · simp only [Finset.mem_image] at h
        obtain ⟨v, -, rfl⟩ := h
        exact Or.inl (by simp)
    · intro e he
      simp only [Finset.mem_image] at he
      obtain ⟨v, -, rfl⟩ := he
      simp
end Step
/-! ### The chain `T_j` -/

/-- Vertex type of `T_j`. In `T_{j+1}`, `none` is the new distinguished vertex `y` and
`some none` is the new vertex `x`. -/
def Tv : ℕ → Type
  | 0 => Option B3v
  | j+1 => Option (Option (Tv j))

instance instFintypeTv : (j : ℕ) → Fintype (Tv j)
  | 0 => inferInstanceAs (Fintype (Option B3v))
  | j+1 => by haveI := instFintypeTv j; exact inferInstanceAs (Fintype (Option (Option (Tv j))))

instance instDecEqTv : (j : ℕ) → DecidableEq (Tv j)
  | 0 => inferInstanceAs (DecidableEq (Option B3v))
  | j+1 => by
    haveI := instDecEqTv j; exact inferInstanceAs (DecidableEq (Option (Option (Tv j))))

/-- The distinguished vertex of `T_j`. -/
def dist : (j : ℕ) → Tv j
  | 0 => (none : Option B3v)
  | j+1 => (none : Option (Option (Tv j)))

/-- The edges of `T_j`. -/
def TE : (j : ℕ) → Finset (Finset (Tv j))
  | 0 => T0E
  | j+1 => stepE (TE j) (dist j)

theorem Unif3_TE : ∀ j, Unif3 (TE j)
  | 0 => Unif3_T0E
  | j+1 => Unif3_stepE (Unif3_TE j) (dist j)

/-- The edge polynomial of `T_j`. -/
def Pt (j : ℕ) (w : Tv j → ℝ) : ℝ := Pol (TE j) w

/-- Total mass of a weighting. -/
def mass {V : Type*} [Fintype V] (w : V → ℝ) : ℝ := ∑ v, w v

/-- Build a weighting of `T_{j+1}` from one of `T_j` and the weights `x`, `y`. -/
def mkW (j : ℕ) (wo : Tv j → ℝ) (x y : ℝ) : Tv (j+1) → ℝ :=
  fun v => Option.elim (v : Option (Option (Tv j))) y (fun v' => Option.elim v' x wo)

/-- The old part of a weighting of `T_{j+1}`. -/
def oldW (j : ℕ) (w : Tv (j+1) → ℝ) : Tv j → ℝ := fun v => w (some (some v))

theorem mass_succ (j : ℕ) (w : Tv (j+1) → ℝ) :
    mass w = w none + w (some none) + mass (oldW j w) := by
  unfold mass oldW
  have h := Fintype.sum_option (fun v : Option (Option (Tv j)) => w v)
  have h2 := Fintype.sum_option (fun v : Option (Tv j) => w (some v))
  rw [add_assoc, ← h2]
  exact h

theorem Pt_succ (j : ℕ) (w : Tv (j+1) → ℝ) :
    Pt (j+1) w = Pt j (oldW j w) + w none * w (some none) * mass (oldW j w) +
      w (some none) * oldW j w (dist j) * (mass (oldW j w) - oldW j w (dist j)) := by
  unfold Pt
  exact Pol_stepE (E := TE j) (dist j) w

theorem mkW_none (j : ℕ) (wo : Tv j → ℝ) (x y : ℝ) : mkW j wo x y none = y := rfl
theorem mkW_x (j : ℕ) (wo : Tv j → ℝ) (x y : ℝ) : mkW j wo x y (some none) = x := rfl
theorem oldW_mkW (j : ℕ) (wo : Tv j → ℝ) (x y : ℝ) : oldW j (mkW j wo x y) = wo := rfl

theorem mkW_nonneg (j : ℕ) (wo : Tv j → ℝ) (x y : ℝ) (h : ∀ v, 0 ≤ wo v) (hx : 0 ≤ x)
    (hy : 0 ≤ y) : ∀ v, 0 ≤ mkW j wo x y v := by
  intro v
  change 0 ≤ Option.elim (v : Option (Option (Tv j))) y (fun v' => Option.elim v' x wo)
  rcases (v : Option (Option (Tv j))) with _ | _ | v
  · exact hy
  · exact hx
  · exact h v

theorem oldW_nonneg (j : ℕ) (w : Tv (j+1) → ℝ) (h : ∀ v, 0 ≤ w v) : ∀ v, 0 ≤ oldW j w v :=
  fun _ => h _

theorem dist_succ (j : ℕ) (w : Tv (j+1) → ℝ) : w (dist (j+1)) = w none := rfl

theorem mass_nonneg {V : Type*} [Fintype V] (w : V → ℝ) (h : ∀ v, 0 ≤ w v) : 0 ≤ mass w :=
  Finset.sum_nonneg fun v _ => h v

theorem le_mass {V : Type*} [Fintype V] (w : V → ℝ) (h : ∀ v, 0 ≤ w v) (v : V) :
    w v ≤ mass w :=
  Finset.single_le_sum (fun v _ => h v) (Finset.mem_univ v)

theorem mass_smul {V : Type*} [Fintype V] (a : ℝ) (w : V → ℝ) :
    mass (fun v => a * w v) = a * mass w := by
  unfold mass; rw [Finset.mul_sum]

/-! ### The top: the graph `G_n` -/

/-- Vertex type of `G_n`: `X = none`, `Y = some none`, `Z = some (some none)` and the vertices
of `T_{n+1}`. -/
abbrev Gv (n : ℕ) : Type := Option (Option (Option (Tv (n+1))))

def embS3 {α : Type*} : α ↪ Option (Option (Option α)) :=
  ⟨fun v => some (some (some v)), fun _ _ h => Option.some.inj (Option.some.inj (Option.some.inj h))⟩

@[simp] theorem embS3_apply {α : Type*} (v : α) : embS3 v = some (some (some v)) := rfl

section Top
variable {τ : Type} [Fintype τ] [DecidableEq τ]

def topE (E : Finset (Finset τ)) (y1 x1 : τ) : Finset (Finset (Option (Option (Option τ)))) :=
  (((E.map (liftE embS3) ∪
    (Finset.univ : Finset τ).image (fun v => ({none, some none, some (some (some v))} : Finset _))) ∪
    (Finset.univ : Finset τ).image
      (fun v => ({none, some (some none), some (some (some v))} : Finset _))) ∪
    (Finset.univ.filter (· ≠ y1)).image
      (fun v => ({none, some (some (some y1)), some (some (some v))} : Finset _))) ∪
    {({some none, some (some none), some (some (some x1))} : Finset _)}

theorem mem_map_embS3 {E : Finset (Finset τ)} {e : Finset (Option (Option (Option τ)))}
    (he : e ∈ E.map (liftE embS3)) : none ∉ e ∧ some none ∉ e ∧ some (some none) ∉ e := by
  simp only [Finset.mem_map, liftE, Function.Embedding.coeFn_mk] at he
  obtain ⟨e0, -, rfl⟩ := he
  simp

theorem Unif3_topE {E : Finset (Finset τ)} (hE : Unif3 E) (y1 x1 : τ) :
    Unif3 (topE E y1 x1) := by
  unfold topE
  refine Unif3_union (Unif3_union (Unif3_union (Unif3_union (Unif3_map _ hE) ?_) ?_) ?_) ?_
  · exact Unif3_image_triple _ (fun _ => none) (fun _ => some none)
      (fun v => some (some (some v))) (fun _ _ => by simp) (fun _ _ => by simp)
      (fun _ _ => by simp)
  · exact Unif3_image_triple _ (fun _ => none) (fun _ => some (some none))
      (fun v => some (some (some v))) (fun _ _ => by simp) (fun _ _ => by simp)
      (fun _ _ => by simp)
  · refine Unif3_image_triple _ (fun _ => none) (fun _ => some (some (some y1)))
      (fun v => some (some (some v))) (fun _ _ => by simp) (fun _ _ => by simp) ?_
    intro v hv h
    simp only [Finset.mem_filter] at hv
    exact hv.2 (Option.some.inj (Option.some.inj (Option.some.inj h))).symm
  · intro e he
    rw [Finset.mem_singleton] at he
    rw [he]; exact card_triple (by simp) (by simp) (by simp)

theorem Pol_topE (E : Finset (Finset τ)) (y1 x1 : τ) (w : Option (Option (Option τ)) → ℝ) :
    Pol (topE E y1 x1) w = Pol E (fun v => w (some (some (some v)))) +
      w none * w (some none) * (∑ v, w (some (some (some v)))) +
      w none * w (some (some none)) * (∑ v, w (some (some (some v)))) +
      w none * w (some (some (some y1))) *
        ((∑ v, w (some (some (some v)))) - w (some (some (some y1)))) +
      w (some none) * w (some (some none)) * w (some (some (some x1))) := by
  unfold topE
  rw [Pol_union, Pol_union, Pol_union, Pol_union, Pol_map]
  · rw [Pol_image_triple (s := Finset.univ) (fun _ => none) (fun _ => some none)
      (fun v => some (some (some v))) w (fun _ _ => by simp) (fun _ _ => by simp)
      (fun _ _ => by simp)
      (fun v _ v' _ h => by
        have : some (some (some v)) ∈
            ({none, some none, some (some (some v'))} : Finset (Option (Option (Option τ)))) := by
          rw [← h]; simp
        simpa using this)]
    rw [Pol_image_triple (s := Finset.univ) (fun _ => none) (fun _ => some (some none))
      (fun v => some (some (some v))) w (fun _ _ => by simp) (fun _ _ => by simp)
      (fun _ _ => by simp)
      (fun v _ v' _ h => by
        have : some (some (some v)) ∈
            ({none, some (some none), some (some (some v'))} :
              Finset (Option (Option (Option τ)))) := by
          rw [← h]; simp
        simpa using this)]
    rw [Pol_image_triple (s := Finset.univ.filter (· ≠ y1)) (fun _ => none)
      (fun _ => some (some (some y1))) (fun v => some (some (some v))) w (fun _ _ => by simp)
      (fun _ _ => by simp)
      (fun v hv h => by
        simp only [Finset.mem_filter] at hv
        exact hv.2 (Option.some.inj (Option.some.inj (Option.some.inj h))).symm)
      (fun v hv v' _ h => by
        simp only [Finset.mem_filter] at hv
        have : some (some (some v)) ∈
            ({none, some (some (some y1)), some (some (some v'))} :
              Finset (Option (Option (Option τ)))) := by
          rw [← h]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, false_or,
          Option.some.injEq] at this
        rcases this with h' | h'
        · exact absurd h' hv.2
        · exact h')]
    have hs : Pol ({({some none, some (some none), some (some (some x1))} :
        Finset (Option (Option (Option τ))))}) w =
        w (some none) * w (some (some none)) * w (some (some (some x1))) := by
      unfold Pol
      rw [Finset.sum_singleton, Finset.prod_insert (by simp), Finset.prod_insert (by simp),
        Finset.prod_singleton]
      ring
    rw [hs, sum_ne (fun v => w none * w (some (some (some y1))) * w (some (some (some v)))) y1,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    simp only [embS3_apply]
    ring
  · exact disj_of_sig (fun e => none ∉ e) (fun e he => (mem_map_embS3 he).1)
      (fun e he => by
        simp only [Finset.mem_image] at he
        obtain ⟨v, -, rfl⟩ := he
        simp)
  · refine disj_of_sig (fun e => some (some none) ∉ e) ?_ ?_
    · intro e he
      rcases Finset.mem_union.1 he with h | h
      · exact (mem_map_embS3 h).2.2
      · simp only [Finset.mem_image] at h
        obtain ⟨v, -, rfl⟩ := h
        simp
    · intro e he
      simp only [Finset.mem_image] at he
      obtain ⟨v, -, rfl⟩ := he
      simp
  · refine disj_of_sig (fun e => some none ∈ e ∨ some (some none) ∈ e ∨ none ∉ e) ?_ ?_
    · intro e he
      rcases Finset.mem_union.1 he with h | h
      · rcases Finset.mem_union.1 h with h | h
        · exact Or.inr (Or.inr (mem_map_embS3 h).1)
        · simp only [Finset.mem_image] at h
          obtain ⟨v, -, rfl⟩ := h
          exact Or.inl (by simp)
      · simp only [Finset.mem_image] at h
        obtain ⟨v, -, rfl⟩ := h
        exact Or.inr (Or.inl (by simp))
    · intro e he
      simp only [Finset.mem_image] at he
      obtain ⟨v, -, rfl⟩ := he
      simp
  · refine disj_of_sig (fun e => none ∈ e ∨ some none ∉ e) ?_ ?_
    · intro e he
      rcases Finset.mem_union.1 he with h | h
      · rcases Finset.mem_union.1 h with h | h
        · rcases Finset.mem_union.1 h with h | h
          · exact Or.inr (mem_map_embS3 h).2.1
          · simp only [Finset.mem_image] at h
            obtain ⟨v, -, rfl⟩ := h
            exact Or.inl (by simp)
        · simp only [Finset.mem_image] at h
          obtain ⟨v, -, rfl⟩ := h
          exact Or.inl (by simp)
      · simp only [Finset.mem_image] at h
        obtain ⟨v, -, rfl⟩ := h
        exact Or.inl (by simp)
    · intro e he
      rw [Finset.mem_singleton] at he
      rw [he]; simp
end Top

/-- The edges of `G_n`. -/
def GE (n : ℕ) : Finset (Finset (Gv n)) :=
  topE (TE (n+1)) (dist (n+1)) ((some none : Option (Option (Tv n))) : Tv (n+1))

theorem Unif3_GE (n : ℕ) : Unif3 (GE n) := Unif3_topE (Unif3_TE (n+1)) _ _

/-- The edge polynomial of `G_n`. -/
def PG (n : ℕ) (w : Gv n → ℝ) : ℝ := Pol (GE n) w
/-! ## The upper envelope (CHAIN.md, Section 2) -/

theorem AA_of_le15 {t : ℝ} (h : t ≤ 1/5) : AA t = gg := by simp only [AA, h, ↓reduceIte]

theorem AA_of_mid {t : ℝ} (h1 : 1/5 < t) (h2 : t ≤ 1/4) :
    AA t = gg + (5*t-1)*4*(HH (1/4) - gg) := by
  simp only [AA, not_le.2 h1, h2, ↓reduceIte]

theorem AA_eq_HH {t : ℝ} (h : 1/4 ≤ t) : AA t = HH t := by
  rcases eq_or_lt_of_le h with h | h
  · subst h; unfold AA; norm_num
  · have h' : ¬ t ≤ 1/5 := by intro h'; linarith
    simp only [AA, h', not_le.2 h, ↓reduceIte]

theorem HH14_lt_gg : HH (1/4) < gg := by unfold HH cc gg; norm_num

theorem HH_le_gg {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : HH t ≤ gg := by
  rcases le_or_gt t (1/5) with h | h
  · have := box_base0 t (by linarith) (by linarith); linarith
  rcases le_or_gt t (1/4) with h' | h'
  · have := box_base1 t (by linarith) (by linarith)
    have e : 0 ≤ 5*t - 1 := by linarith
    nlinarith [mul_nonneg e (sub_nonneg.2 HH14_lt_gg.le)]
  · have := box_gH t (by linarith) (by linarith); linarith

theorem AA_le_gg {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : AA t ≤ gg := by
  unfold AA
  split_ifs with ha hb
  · exact le_refl _
  · have e : 0 ≤ 5*t - 1 := by linarith [not_le.1 ha]
    nlinarith [mul_nonneg e (sub_nonneg.2 HH14_lt_gg.le)]
  · exact HH_le_gg h0 h1

theorem HH_le_AA {t : ℝ} (h0 : 0 ≤ t) (_h1 : t ≤ 1) : HH t ≤ AA t := by
  rcases le_or_gt t (1/5) with h | h
  · rw [AA_of_le15 h]; have := box_base0 t (by linarith) (by linarith); linarith
  rcases le_or_gt t (1/4) with h' | h'
  · rw [AA_of_mid h h']; have := box_base1 t (by linarith) (by linarith); linarith
  · rw [AA_eq_HH h'.le]

theorem hh_le (r : ℝ) : hh r ≤ 1/4 := by unfold hh; nlinarith [sq_nonneg (r - 1/2)]

theorem hh_nonneg {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : 0 ≤ hh r := by
  unfold hh; exact mul_nonneg h0 (by linarith)

theorem HH_nonneg {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : 0 ≤ HH t := by
  unfold HH cc
  have : 0 ≤ 1 - t := by linarith
  positivity

theorem DD_quarter_pos {r u : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 < DD (1/4) r u := by
  unfold DD
  rcases le_or_gt u (1/5) with h | h
  · rw [AA_of_le15 h]; have := box_endp0 r u (by linarith) (by linarith) (by linarith)
      (by linarith); linarith
  rcases le_or_gt u (1/4) with h' | h'
  · rw [AA_of_mid h h']; have := box_endp1 r u (by linarith) (by linarith) (by linarith)
      (by linarith); linarith
  · rw [AA_eq_HH h'.le]; have := box_endp2 r u (by linarith) (by linarith) (by linarith)
      (by linarith); linarith

theorem DD_pos {t r u : ℝ} (h14 : 1/4 ≤ t) (ht1 : t ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : 0 ≤ DD t r u ∧ (t < 1 → 0 < DD t r u) := by
  have hD : DD t r u = (1 - (4*t-1)/3) * DD (1/4) r u + ((4*t-1)/3) * (1/4 - hh r) := by
    unfold DD; ring
  have h0 := DD_quarter_pos hr0 hr1 hu0 hu1
  have h1 : 0 ≤ 1/4 - hh r := by linarith [hh_le r]
  have hs0 : 0 ≤ (4*t-1)/3 := by linarith
  have hs1 : 0 ≤ 1 - (4*t-1)/3 := by linarith
  refine ⟨?_, fun ht => ?_⟩
  · rw [hD]; nlinarith [mul_nonneg hs1 h0.le, mul_nonneg hs0 h1]
  · have hs1' : 0 < 1 - (4*t-1)/3 := by linarith
    rw [hD]; nlinarith [mul_pos hs1' h0, mul_nonneg hs0 h1]

theorem HH_sub_II (t r u : ℝ) : HH t - II t r (hh u) (AA u) = (1-t)^2 * DD t r u := by
  unfold HH II DD; ring

theorem II_le_AA {t r u : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : II t r (hh u) (AA u) ≤ AA t := by
  rcases le_or_gt (1/4) t with h | h
  · rw [AA_eq_HH h]
    have := HH_sub_II t r u
    have := (DD_pos h ht1 hr0 hr1 hu0 hu1).1
    nlinarith [mul_nonneg (sq_nonneg (1-t)) this]
  rcases le_or_gt t (1/5) with ht | ht
  · rw [AA_of_le15 ht]
    rcases le_or_gt u (1/5) with hu | hu
    · rw [AA_of_le15 hu]
      have := box_chain0 t r u (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith); linarith
    rcases le_or_gt u (1/4) with hu' | hu'
    · rw [AA_of_mid hu hu']
      have := box_chain1 t r u (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith); linarith
    · rw [AA_eq_HH hu'.le]
      have := box_chain2 t r u (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith); linarith
  · rw [AA_of_mid ht h.le]
    rcases le_or_gt u (1/5) with hu | hu
    · rw [AA_of_le15 hu]
      have := box_chain3 t r u (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith); linarith
    rcases le_or_gt u (1/4) with hu' | hu'
    · rw [AA_of_mid hu hu']
      have := box_chain4 t r u (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith); linarith
    · rw [AA_eq_HH hu'.le]
      have := box_chain5 t r u (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith); linarith

theorem II_lt_HH {t r u : ℝ} (h14 : 1/4 ≤ t) (ht1 : t < 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : II t r (hh u) (AA u) < HH t := by
  have e := HH_sub_II t r u
  have hD := (DD_pos h14 ht1.le hr0 hr1 hu0 hu1).2 ht1
  have : 0 < (1-t)^2 := by have : 0 < 1 - t := by linarith
                           positivity
  nlinarith [mul_pos this hD]

theorem split_param (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ a = θ * (a + b) ∧ b = (1 - θ) * (a + b) ∧ (a + b = 0 → θ = 0) := by
  by_cases h : a + b = 0
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    exact ⟨0, le_refl _, by norm_num, by rw [ha0, hb0]; ring, by rw [ha0, hb0]; ring,
      fun _ => rfl⟩
  · have hpos : 0 < a + b := lt_of_le_of_ne (by linarith) (Ne.symm h)
    refine ⟨a / (a + b), div_nonneg ha hpos.le, (div_le_one hpos).2 (by linarith), ?_, ?_,
      fun h' => absurd h' h⟩
    · field_simp
    · field_simp; ring

theorem step_alg (M y x S d u r uo a : ℝ) (hM : M = y + x + S) (hy : y = u * M)
    (hx : x = r * (x + S)) (hS : S = (1 - r) * (x + S)) (hd : d = uo * S) :
    S^3 * a + y * x * S + x * d * (S - d) = M^3 * II u r (hh uo) a := by
  have hxS : x + S = (1 - u) * M := by linear_combination -hM - hy
  rw [hxS] at hx hS
  subst hd hx hS hy
  unfold II hh; ring

theorem sum_sides (f : B3v → ℝ) : ∑ v ∈ sideF, f v + ∑ v ∈ sideT, f v = ∑ v, f v := by
  have : sideT = Finset.univ.filter (fun v : B3v => ¬ (v.2.2.2 = false)) := by
    ext v; simp [sideT]
  rw [this, sideF]; exact Finset.sum_filter_add_sum_filter_not _ _ _

theorem mass_zero (w : Tv 0 → ℝ) : mass w = w none + ∑ v : B3v, w (some v) := by
  unfold mass; exact Fintype.sum_option (fun v : Option B3v => w v)

theorem Pt_zero (w : Tv 0 → ℝ) : Pt 0 w = Pol BE3 (fun v => w (some v)) +
    w none * (∑ v ∈ sideF, w (some v)) * (∑ v ∈ sideT, w (some v)) := Pol_T0E w

theorem Pt_nonneg (j : ℕ) (w : Tv j → ℝ) (hw : ∀ v, 0 ≤ w v) : 0 ≤ Pt j w :=
  Pol_nonneg _ _ hw

/-- Section 2: the polynomial of `T_j` at distinguished fraction `u` is at most `A(u)`. -/
theorem T_upper : ∀ (j : ℕ) (w : Tv j → ℝ), (∀ v, 0 ≤ w v) → ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
    w (dist j) = u * mass w → Pt j w ≤ mass w ^ 3 * AA u
  | 0, w, hw, u, hu0, hu1, hd => by
    have hd' : w none = u * mass w := hd
    rw [Pt_zero]
    have hm := mass_zero w
    have hS := sum_sides (fun v => w (some v))
    have hB := BE3_upper (fun v => w (some v)) (fun v => hw _)
    set S := ∑ v : B3v, w (some v)
    set Lf := ∑ v ∈ sideF, w (some v)
    set Lt := ∑ v ∈ sideT, w (some v)
    have hLL : Lf * Lt ≤ S^2/4 := by rw [← hS]; nlinarith [sq_nonneg (Lf - Lt)]
    have hy : 0 ≤ w none := hw _
    have h1 : Pol BE3 (fun v => w (some v)) + w none * Lf * Lt ≤ cc * S^3 + w none * (S^2/4) := by
      nlinarith [mul_le_mul_of_nonneg_left hLL hy]
    have hS' : S = (1 - u) * mass w := by linear_combination -hm - hd'
    have h2 : cc * S^3 + w none * (S^2/4) = mass w ^ 3 * HH u := by
      rw [hS', hd']; unfold HH; ring
    have h3 := mul_le_mul_of_nonneg_left (HH_le_AA hu0 hu1)
      (pow_nonneg (mass_nonneg w hw) 3)
    linarith
  | j+1, w, hw, u, hu0, hu1, hd => by
    have hd' : w none = u * mass w := hd
    have hm := mass_succ j w
    have hwo := oldW_nonneg j w hw
    obtain ⟨r, hr0, hr1, hx, hS, -⟩ :=
      split_param (w (some none)) (mass (oldW j w)) (hw _) (mass_nonneg _ hwo)
    obtain ⟨uo, huo0, huo1, hdo, -, -⟩ := split_param (oldW j w (dist j))
      (mass (oldW j w) - oldW j w (dist j)) (hwo _) (by linarith [le_mass _ hwo (dist j)])
    have e : oldW j w (dist j) + (mass (oldW j w) - oldW j w (dist j)) = mass (oldW j w) := by ring
    rw [e] at hdo
    have ih := T_upper j (oldW j w) hwo uo huo0 huo1 hdo
    rw [Pt_succ]
    have hx0 : 0 ≤ w (some none) := hw _
    have key := step_alg (mass w) (w none) (w (some none)) (mass (oldW j w)) (oldW j w (dist j))
      u r uo (AA uo) hm hd' hx hS hdo
    have h3 := mul_le_mul_of_nonneg_left (II_le_AA hu0 hu1 hr0 hr1 huo0 huo1)
      (pow_nonneg (mass_nonneg w hw) 3)
    nlinarith

/-- Section 2, strict comparison: for `j ≥ 1` and `1/4 ≤ u < 1` the value is below `H(u)`. -/
theorem T_strict (j : ℕ) (w : Tv (j+1) → ℝ) (hw : ∀ v, 0 ≤ w v) (hpos : 0 < mass w) (u : ℝ)
    (hu0 : 1/4 ≤ u) (hu1 : u < 1) (hd : w none = u * mass w) :
    Pt (j+1) w < mass w ^ 3 * HH u := by
  have hm := mass_succ j w
  have hwo := oldW_nonneg j w hw
  obtain ⟨r, hr0, hr1, hx, hS, -⟩ :=
    split_param (w (some none)) (mass (oldW j w)) (hw _) (mass_nonneg _ hwo)
  obtain ⟨uo, huo0, huo1, hdo, -, -⟩ := split_param (oldW j w (dist j))
    (mass (oldW j w) - oldW j w (dist j)) (hwo _) (by linarith [le_mass _ hwo (dist j)])
  have e : oldW j w (dist j) + (mass (oldW j w) - oldW j w (dist j)) = mass (oldW j w) := by ring
  rw [e] at hdo
  have ih := T_upper j (oldW j w) hwo uo huo0 huo1 hdo
  rw [Pt_succ]
  have hx0 : 0 ≤ w (some none) := hw _
  have key := step_alg (mass w) (w none) (w (some none)) (mass (oldW j w)) (oldW j w (dist j))
    u r uo (AA uo) hm hd hx hS hdo
  have h3 := mul_lt_mul_of_pos_left (II_lt_HH hu0 hu1 hr0 hr1 huo0 huo1) (pow_pos hpos 3)
  nlinarith
/-! ## Test weightings -/

theorem card_B3v : Fintype.card B3v = 54 := by rfl
theorem card_sideF : sideF.card = 27 := by decide
theorem card_sideT : sideT.card = 27 := by decide

/-- The weighting of `T_0` attaining `H(u)`: weight `u` on the distinguished vertex and equal
weights on the `54` clones. -/
def T0unif (u : ℝ) : Tv 0 → ℝ := fun v => Option.elim (v : Option B3v) u (fun _ => (1 - u)/54)

theorem T0unif_spec (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (∀ v, 0 ≤ T0unif u v) ∧ mass (T0unif u) = 1 ∧ T0unif u (dist 0) = u ∧
      Pt 0 (T0unif u) = HH u := by
  refine ⟨?_, ?_, rfl, ?_⟩
  · intro v
    change 0 ≤ Option.elim (v : Option B3v) u (fun _ => (1 - u)/54)
    rcases (v : Option B3v) with _ | v
    · exact hu0
    · simp only [Option.elim]; linarith
  · rw [mass_zero]
    change u + ∑ v : B3v, (1 - u)/54 = 1
    rw [Finset.sum_const, Finset.card_univ, card_B3v]; simp only [nsmul_eq_mul]; push_cast; ring
  · rw [Pt_zero]
    change Pol BE3 (fun _ => (1 - u)/54) + u * (∑ v ∈ sideF, (1 - u)/54) *
      (∑ v ∈ sideT, (1 - u)/54) = HH u
    rw [BE3_const, Finset.sum_const, Finset.sum_const, card_sideF, card_sideT]
    simp only [nsmul_eq_mul]; unfold HH; push_cast; ring

theorem mass_mkW (j : ℕ) (wo : Tv j → ℝ) (x y : ℝ) : mass (mkW j wo x y) = y + x + mass wo := by
  rw [mass_succ]; rfl

theorem Pt_mkW (j : ℕ) (wo : Tv j → ℝ) (x y : ℝ) :
    Pt (j+1) (mkW j wo x y) = Pt j wo + y * x * mass wo + x * wo (dist j) * (mass wo - wo (dist j)) := by
  rw [Pt_succ]; rfl

theorem Pt_smul (j : ℕ) (a : ℝ) (w : Tv j → ℝ) : Pt j (fun v => a * w v) = a^3 * Pt j w :=
  Pol_smul (Unif3_TE j) a w

/-- A weighting of `T_j` with any distinguished fraction `u` and value at least
`u(1-u)^2/4` (CHAIN.md, Section 3). -/
theorem exists_test : ∀ (j : ℕ) (u : ℝ), 0 ≤ u → u ≤ 1 → ∃ w : Tv j → ℝ, (∀ v, 0 ≤ w v) ∧
    mass w = 1 ∧ w (dist j) = u ∧ u * (1-u)^2 / 4 ≤ Pt j w
  | 0, u, hu0, hu1 => by
    obtain ⟨h1, h2, h3, h4⟩ := T0unif_spec u hu0 hu1
    refine ⟨T0unif u, h1, h2, h3, ?_⟩
    rw [h4]; unfold HH cc
    have : 0 ≤ 1 - u := by linarith
    have : 0 ≤ 91/2187 * (1-u)^3 := by positivity
    linarith
  | j+1, u, hu0, hu1 => by
    obtain ⟨w0, h1, h2, -, -⟩ := exists_test j 0 (le_refl 0) (by norm_num)
    have hc : 0 ≤ (1 - u)/2 := by linarith
    refine ⟨mkW j (fun v => (1-u)/2 * w0 v) ((1-u)/2) u, ?_, ?_, rfl, ?_⟩
    · exact mkW_nonneg j _ _ _ (fun v => mul_nonneg hc (h1 v)) hc hu0
    · rw [mass_mkW, mass_smul, h2]; ring
    · rw [Pt_mkW, mass_smul, h2]
      have := Pt_nonneg j (fun v => (1-u)/2 * w0 v) (fun v => mul_nonneg hc (h1 v))
      have hd0 : 0 ≤ (1-u)/2 * w0 (dist j) := mul_nonneg hc (h1 _)
      have hd1 : w0 (dist j) ≤ 1 := by rw [← h2]; exact le_mass w0 h1 _
      have hd2 : 0 ≤ (1-u)/2 * 1 - (1-u)/2 * w0 (dist j) := by nlinarith
      have := mul_nonneg (mul_nonneg hc hd0) hd2
      nlinarith

/-- A weighting of `T_{i+1}` of the shape used in the tests of Section 4. -/
theorem step_test (i : ℕ) (t x S : ℝ) (ht : 0 ≤ t) (hx : 0 ≤ x) (hS : 0 ≤ S) (wh : Tv i → ℝ)
    (h1 : ∀ v, 0 ≤ wh v) (h2 : mass wh = 1) (h3 : wh (dist i) = 1/2) (h4 : 1/32 ≤ Pt i wh) :
    (∀ v, 0 ≤ mkW i (fun v => S * wh v) x t v) ∧
      mass (mkW i (fun v => S * wh v) x t) = t + x + S ∧
      mkW i (fun v => S * wh v) x t none = t ∧
      S^3/32 + t*x*S + x*(S/2)*(S/2) ≤ Pt (i+1) (mkW i (fun v => S * wh v) x t) := by
  refine ⟨mkW_nonneg i _ _ _ (fun v => mul_nonneg hS (h1 v)) hx ht, ?_, rfl, ?_⟩
  · rw [mass_mkW, mass_smul, h2]; ring
  · rw [Pt_mkW, mass_smul, h2, Pt_smul, h3]
    have := mul_le_mul_of_nonneg_left h4 (pow_nonneg hS 3)
    nlinarith

/-! ## Maxima on the simplex -/

theorem simp_compact (V : Type*) [Fintype V] : IsCompact (Simp V) := by
  apply IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : V → ℝ)) (b := 1))
  · have : Simp V = (⋂ v, {w : V → ℝ | 0 ≤ w v}) ∩ {w | ∑ v, w v = 1} := by
      ext w; simp [Simp]
    rw [this]
    apply IsClosed.inter
    · exact isClosed_iInter fun v => isClosed_le continuous_const (continuous_apply v)
    · exact isClosed_eq (continuous_finsetSum _ fun v _ => continuous_apply v) continuous_const
  · intro w hw
    refine ⟨fun v => hw.1 v, fun v => ?_⟩
    have := Finset.single_le_sum (fun v _ => hw.1 v) (Finset.mem_univ v)
    rw [hw.2] at this; exact this

theorem simp_nonempty (V : Type*) [Fintype V] [DecidableEq V] (v0 : V) : (Simp V).Nonempty :=
  ⟨fun v => if v = v0 then 1 else 0, fun v => by dsimp only; split_ifs <;> norm_num, by
    rw [Finset.sum_ite_eq']; simp⟩

theorem exists_max (V : Type*) [Fintype V] [DecidableEq V] (v0 : V) (f : (V → ℝ) → ℝ)
    (hf : Continuous f) : ∃ w ∈ Simp V, ∀ w' ∈ Simp V, f w' ≤ f w := by
  obtain ⟨w, hw, hmax⟩ :=
    (simp_compact V).exists_isMaxOn (simp_nonempty V v0) hf.continuousOn
  exact ⟨w, hw, fun w' hw' => hmax hw'⟩

/-! ## Propagation and the local replacement (CHAIN.md, Sections 4 and 5) -/

/-- The conditional objective of a copy of `T_j` with external coefficient `κ`. -/
def Phi (j : ℕ) (κ : ℝ) (w : Tv j → ℝ) : ℝ := Pt j w + κ * w (dist j) * (1 - w (dist j))

theorem Phi_continuous (j : ℕ) (κ : ℝ) : Continuous (Phi j κ) := by
  unfold Phi
  have h1 : Continuous (Pt j) := Pol_continuous _
  have h2 : Continuous fun w : Tv j → ℝ => w (dist j) := continuous_apply _
  fun_prop

theorem mass_of_simp {V : Type*} [Fintype V] {w : V → ℝ} (hw : w ∈ Simp V) : mass w = 1 := hw.2

theorem Q_bound {t r : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hr : r ≤ 1/5 ∨ 1 ≤ r) :
    t * hh r + (1-t) * (r*(1-r)^2/4 + (1-r)^3*gg) ≤ 4*t/25 + (1-t)/16 := by
  rcases hr with hr | hr
  · have h1 : hh r ≤ 4/25 := by unfold hh; nlinarith
    have h2 := box_aux r (by linarith) (by linarith)
    have e : 0 ≤ 1 - t := by linarith
    nlinarith [mul_le_mul_of_nonneg_left h1 ht0, mul_le_mul_of_nonneg_left h2 e]
  · have : r = 1 := le_antisymm hr1 hr
    subst this; unfold hh; norm_num; nlinarith

/-- Section 4: at a maximum of the conditional objective with `κ ≥ 1/4`, the distinguished
fraction lies in `[1/4, 1)` and the old graph has positive mass, at most four times the weight of
the parent's `x`. -/
theorem prop_step (i : ℕ) (κ : ℝ) (hκ : 1/4 ≤ κ) (w : Tv (i+1) → ℝ) (hw : w ∈ Simp (Tv (i+1)))
    (hmax : ∀ w' ∈ Simp (Tv (i+1)), Phi (i+1) κ w' ≤ Phi (i+1) κ w) :
    1/4 ≤ w none ∧ w none < 1 ∧ 0 < mass (oldW i w) ∧ mass (oldW i w) ≤ 4 * w (some none) := by
  obtain ⟨wh, hwh1, hwh2, hwh3, hwh4⟩ := exists_test i (1/2) (by norm_num) (by norm_num)
  have hwh4' : 1/32 ≤ Pt i wh := by norm_num at hwh4; linarith
  have hw0 := hw.1
  have hm1 : mass w = 1 := mass_of_simp hw
  set t := w none with ht_def
  have ht0 : 0 ≤ t := hw0 _
  have ht1 : t ≤ 1 := by rw [← hm1]; exact le_mass w hw0 _
  have hPhi : Phi (i+1) κ w = Pt (i+1) w + κ * t * (1 - t) := rfl
  -- (a) the distinguished fraction
  have hup : Pt (i+1) w ≤ AA t := by
    have := T_upper (i+1) w hw0 t ht0 ht1 (by rw [hm1, mul_one]; rfl)
    rw [hm1] at this; linarith
  have hg := AA_le_gg ht0 ht1
  obtain ⟨a1, a2, a3, a4⟩ := step_test i (2/5) (3/10) (3/10) (by norm_num) (by norm_num)
    (by norm_num) wh hwh1 hwh2 hwh3 hwh4'
  have hτ1 := hmax _ ⟨a1, by rw [← mass, a2]; norm_num⟩
  have hPhiτ1 : Phi (i+1) κ (mkW i (fun v => 3/10 * wh v) (3/10) (2/5)) =
      Pt (i+1) (mkW i (fun v => 3/10 * wh v) (3/10) (2/5)) + κ * (2/5) * (1 - 2/5) := rfl
  have L1 : (3/10:ℝ)^3/32 + 2/5*(3/10)*(3/10) + 3/10*(3/10/2)*(3/10/2) + κ*(6/25) ≤
      Phi (i+1) κ (mkW i (fun v => 3/10 * wh v) (3/10) (2/5)) := by
    rw [hPhiτ1]
    have : κ * (2/5) * (1 - 2/5) = κ * (6/25) := by ring
    linarith
  have hta : 1/4 ≤ t ∧ t < 3/4 := by
    by_contra hc
    have hh3 : t * (1 - t) ≤ 3/16 := by
      rcases not_and_or.1 hc with h | h
      · push Not at h; nlinarith
      · push Not at h; nlinarith
    have h5 : κ * t * (1 - t) ≤ κ * (3/16) := by
      have := mul_le_mul_of_nonneg_left hh3 (by linarith : (0:ℝ) ≤ κ)
      linarith [mul_assoc κ t (1 - t)]
    have h6 : Phi (i+1) κ w ≤ gg + κ * (3/16) := by rw [hPhi]; linarith
    unfold gg at h6
    norm_num at L1
    linarith
  -- (b) the split ratio
  have hm := mass_succ i w
  rw [hm1] at hm
  have hwo := oldW_nonneg i w hw0
  obtain ⟨r, hr0, hr1, hx, hS, -⟩ :=
    split_param (w (some none)) (mass (oldW i w)) (hw0 _) (mass_nonneg _ hwo)
  obtain ⟨uo, huo0, huo1, hdo, -, -⟩ := split_param (oldW i w (dist i))
    (mass (oldW i w) - oldW i w (dist i)) (hwo _) (by linarith [le_mass _ hwo (dist i)])
  have e : oldW i w (dist i) + (mass (oldW i w) - oldW i w (dist i)) = mass (oldW i w) := by ring
  rw [e] at hdo
  have ih := T_upper i (oldW i w) hwo uo huo0 huo1 hdo
  have hgo := AA_le_gg huo0 huo1
  have hxS : w (some none) + mass (oldW i w) = 1 - t := by linarith
  rw [hxS] at hx hS
  have hPw : Pt (i+1) w ≤ (1-t)^2 * (t * hh r + (1-t) * (r*(1-r)^2/4 + (1-r)^3*gg)) := by
    rw [Pt_succ]
    set So := mass (oldW i w)
    set x' := w (some none)
    set d := oldW i w (dist i)
    have hSo0 : 0 ≤ So := mass_nonneg _ hwo
    have h1 : Pt i (oldW i w) ≤ So^3 * gg := by
      nlinarith [mul_le_mul_of_nonneg_left hgo (pow_nonneg hSo0 3)]
    have h2 : d * (So - d) ≤ So^2/4 := by rw [hdo]; nlinarith [sq_nonneg (uo - 1/2)]
    have hx0 : 0 ≤ x' := hw0 _
    have h3 := mul_le_mul_of_nonneg_left h2 hx0
    have : So^3 * gg + t * x' * So + x' * (So^2/4) =
        (1-t)^2 * (t * hh r + (1-t) * (r*(1-r)^2/4 + (1-r)^3*gg)) := by
      rw [hx, hS]; unfold hh; ring
    have e4 : x' * d * (So - d) = x' * (d * (So - d)) := by ring
    linarith
  obtain ⟨b1, b2, b3, b4⟩ := step_test i t ((1-t)/2) ((1-t)/2) ht0 (by linarith) (by linarith)
    wh hwh1 hwh2 hwh3 hwh4'
  have hτ2 := hmax _ ⟨b1, by rw [← mass, b2]; ring⟩
  have hPhiτ2 : Phi (i+1) κ (mkW i (fun v => (1-t)/2 * wh v) ((1-t)/2) t) =
      Pt (i+1) (mkW i (fun v => (1-t)/2 * wh v) ((1-t)/2) t) + κ * t * (1 - t) := rfl
  have hr : 1/5 < r ∧ r < 1 := by
    by_contra hc
    have hr' : r ≤ 1/5 ∨ 1 ≤ r := by
      rcases not_and_or.1 hc with h | h
      · exact Or.inl (not_lt.1 h)
      · exact Or.inr (not_lt.1 h)
    have hQ := Q_bound ht0 ht1 hr0 hr1 hr'
    have hpos : 0 < (1-t)^2 := by have : 0 < 1 - t := by linarith
                                  positivity
    have hlin : 4*t/25 + (1-t)/16 < t/4 + (1-t)*(9/256) := by linarith [hta.1]
    have := mul_lt_mul_of_pos_left (lt_of_le_of_lt hQ hlin) hpos
    have e2 : ((1-t)/2)^3/32 + t*((1-t)/2)*((1-t)/2) + (1-t)/2*((1-t)/2/2)*((1-t)/2/2) =
        (1-t)^2 * (t/4 + (1-t)*(9/256)) := by ring
    linarith
  refine ⟨hta.1, by linarith [hta.2], ?_, ?_⟩
  · rw [hS]; have : 0 < 1 - r := by linarith
    have : 0 < 1 - t := by linarith
    positivity
  · rw [hS, hx]
    have h7 : 0 ≤ (1 - t) * (5*r - 1) := mul_nonneg (by linarith) (by linarith)
    have h8 : 4 * (r * (1 - t)) - (1 - r) * (1 - t) = (1 - t) * (5*r - 1) := by ring
    linarith
/-- The replacement statement for `T_{i+1}`, normalized to total mass one: a copy of `T_{i+1}`
with external coefficient `κ ≥ 1/4` is strictly beaten by a copy of `T_i`. -/
def Repl (i : ℕ) : Prop :=
  ∀ κ : ℝ, 1/4 ≤ κ → ∀ w ∈ Simp (Tv (i+1)), ∃ w' ∈ Simp (Tv i), Phi (i+1) κ w < Phi i κ w'

/-- The unnormalized form of `Repl i`: a copy of mass `m > 0` inside the parent, whose parent
`x` satisfies `m ≤ 4x`. -/
theorem repl_un (i : ℕ) (hR : Repl i) (w : Tv (i+1) → ℝ) (x : ℝ) (hw : ∀ v, 0 ≤ w v)
    (hm : 0 < mass w) (hx : mass w ≤ 4 * x) :
    ∃ w' : Tv i → ℝ, (∀ v, 0 ≤ w' v) ∧ mass w' = mass w ∧
      Pt (i+1) w + x * w (dist (i+1)) * (mass w - w (dist (i+1))) <
        Pt i w' + x * w' (dist i) * (mass w' - w' (dist i)) := by
  set m := mass w with hm_def
  have hmi : 0 < m⁻¹ := inv_pos.2 hm
  have hsimp : (fun v => m⁻¹ * w v) ∈ Simp (Tv (i+1)) := by
    refine ⟨fun v => mul_nonneg hmi.le (hw v), ?_⟩
    change mass (fun v => m⁻¹ * w v) = 1
    rw [mass_smul, ← hm_def]; field_simp
  have hκ : 1/4 ≤ x / m := by rw [le_div_iff₀ hm]; linarith
  obtain ⟨w'', hw'', hlt⟩ := hR (x / m) hκ _ hsimp
  refine ⟨fun v => m * w'' v, fun v => mul_nonneg hm.le (hw''.1 v), ?_, ?_⟩
  · rw [mass_smul, mass_of_simp hw'']; ring
  · unfold Phi at hlt
    rw [Pt_smul] at hlt
    have e1 : Pt i (fun v => m * w'' v) = m^3 * Pt i w'' := Pt_smul i m w''
    rw [e1, mass_smul, mass_of_simp hw'']
    have hm3 : 0 < m^3 := pow_pos hm 3
    have := mul_lt_mul_of_pos_left hlt hm3
    have l : m^3 * ((m⁻¹)^3 * Pt (i+1) w + x / m * (m⁻¹ * w (dist (i+1))) *
        (1 - m⁻¹ * w (dist (i+1)))) =
        Pt (i+1) w + x * w (dist (i+1)) * (m - w (dist (i+1))) := by
      field_simp
    have r : m^3 * (Pt i w'' + x / m * w'' (dist i) * (1 - w'' (dist i))) =
        m^3 * Pt i w'' + x * (m * w'' (dist i)) * (m * 1 - m * w'' (dist i)) := by
      field_simp
    linarith

theorem max_facts (i : ℕ) (κ : ℝ) (hκ : 1/4 ≤ κ) : ∃ ws ∈ Simp (Tv (i+1)),
    (∀ w ∈ Simp (Tv (i+1)), Phi (i+1) κ w ≤ Phi (i+1) κ ws) ∧ 1/4 ≤ ws none ∧ ws none < 1 ∧
      0 < mass (oldW i ws) ∧ mass (oldW i ws) ≤ 4 * ws (some none) := by
  obtain ⟨ws, hws, hmax⟩ := exists_max (Tv (i+1)) none (Phi (i+1) κ) (Phi_continuous _ _)
  exact ⟨ws, hws, hmax, prop_step i κ hκ ws hws hmax⟩

/-- Sections 4 and 5: the replacement holds at every level. -/
theorem repl_all : ∀ i, Repl i
  | 0 => by
    intro κ hκ w hw
    obtain ⟨ws, hws, hmax, ht0, ht1, -, -⟩ := max_facts 0 κ hκ
    have hle := hmax w hw
    have hws0 := hws.1
    have hm1 : mass ws = 1 := mass_of_simp hws
    obtain ⟨u1, u2, u3, u4⟩ := T0unif_spec (ws none) (by linarith) (by linarith)
    refine ⟨T0unif (ws none), ⟨u1, u2⟩, ?_⟩
    have hs := T_strict 0 ws hws0 (by rw [hm1]; norm_num) (ws none) ht0 ht1 (by rw [hm1, mul_one])
    rw [hm1, one_pow, one_mul] at hs
    have e1 : Phi 1 κ ws = Pt 1 ws + κ * ws none * (1 - ws none) := rfl
    have e2 : Phi 0 κ (T0unif (ws none)) = Pt 0 (T0unif (ws none)) +
        κ * ws none * (1 - ws none) := by
      unfold Phi; rw [u3]
    rw [e2, u4]; linarith
  | k+1 => by
    intro κ hκ w hw
    obtain ⟨ws, hws, hmax, ht0, ht1, hSo, hSx⟩ := max_facts (k+1) κ hκ
    have hle := hmax w hw
    have hws0 := hws.1
    have hm1 : mass ws = 1 := mass_of_simp hws
    obtain ⟨wo', hwo'0, hwo'm, hlt⟩ := repl_un k (repl_all k) (oldW (k+1) ws) (ws (some none))
      (oldW_nonneg _ ws hws0) hSo hSx
    have hm := mass_succ (k+1) ws
    refine ⟨mkW k wo' (ws (some none)) (ws none),
      ⟨mkW_nonneg k _ _ _ hwo'0 (hws0 _) (hws0 _), ?_⟩, ?_⟩
    · change mass (mkW k wo' (ws (some none)) (ws none)) = 1
      rw [mass_mkW, hwo'm]; linarith
    · have e1 : Phi (k+2) κ ws = Pt (k+2) ws + κ * ws none * (1 - ws none) := rfl
      have e2 : Phi (k+1) κ (mkW k wo' (ws (some none)) (ws none)) =
          Pt (k+1) (mkW k wo' (ws (some none)) (ws none)) + κ * ws none * (1 - ws none) := rfl
      rw [e2, Pt_mkW, hwo'm]
      rw [Pt_succ (k+1) ws] at e1
      rw [hwo'm] at hlt
      have e3 : oldW (k+1) ws (dist (k+1)) = ws (some (some none)) := rfl
      linarith
/-! ## The top (CHAIN.md, Section 3) -/

/-- The weighting of `T_{n+1}` inside a weighting of `G_n`. -/
def topW (n : ℕ) (w : Gv n → ℝ) : Tv (n+1) → ℝ := fun v => w (some (some (some v)))

/-- Assemble a weighting of `G_n`. -/
def gW (n : ℕ) (X Y Z : ℝ) (wT : Tv (n+1) → ℝ) : Gv n → ℝ :=
  fun v => Option.elim v X (fun v => Option.elim v Y (fun v => Option.elim v Z wT))

@[simp] theorem gW_none (n : ℕ) (X Y Z : ℝ) (wT : Tv (n+1) → ℝ) : gW n X Y Z wT none = X := rfl
@[simp] theorem gW_some_none (n : ℕ) (X Y Z : ℝ) (wT : Tv (n+1) → ℝ) :
    gW n X Y Z wT (some none) = Y := rfl
@[simp] theorem gW_some_some_none (n : ℕ) (X Y Z : ℝ) (wT : Tv (n+1) → ℝ) :
    gW n X Y Z wT (some (some none)) = Z := rfl

theorem topW_gW (n : ℕ) (X Y Z : ℝ) (wT : Tv (n+1) → ℝ) : topW n (gW n X Y Z wT) = wT := rfl

theorem mass_G (n : ℕ) (w : Gv n → ℝ) :
    mass w = w none + w (some none) + w (some (some none)) + mass (topW n w) := by
  unfold mass topW
  rw [Fintype.sum_option, Fintype.sum_option, Fintype.sum_option]
  ring

theorem PG_formula (n : ℕ) (w : Gv n → ℝ) :
    PG n w = Pt (n+1) (topW n w) + w none * w (some none) * mass (topW n w) +
      w none * w (some (some none)) * mass (topW n w) +
      w none * topW n w none * (mass (topW n w) - topW n w none) +
      w (some none) * w (some (some none)) * topW n w (some none) := by
  exact Pol_topE (TE (n+1)) (dist (n+1)) _ w

theorem gW_nonneg (n : ℕ) (X Y Z : ℝ) (wT : Tv (n+1) → ℝ) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hZ : 0 ≤ Z)
    (hT : ∀ v, 0 ≤ wT v) : ∀ v, 0 ≤ gW n X Y Z wT v := by
  intro v
  rcases v with _ | _ | _ | v
  · exact hX
  · exact hY
  · exact hZ
  · exact hT v

theorem II_mono {t r p a p' a' : ℝ} (ht : t ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hp : p ≤ p')
    (ha : a ≤ a') : II t r p a ≤ II t r p' a' := by
  unfold II
  have e1 : 0 ≤ 1 - t := by linarith
  have e2 : 0 ≤ 1 - r := by linarith
  have h1 : 0 ≤ (1-t)^3 * (r*(1-r)^2) := by positivity
  have h2 : 0 ≤ (1-t)^3 * (1-r)^3 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hp h1, mul_le_mul_of_nonneg_left ha h2]

set_option maxHeartbeats 1000000 in
/-- Section 3: parametrization of a weighting of `G_n` and the two upper bounds. -/
theorem top_bound (n : ℕ) (w : Gv n → ℝ) (hw : w ∈ Simp (Gv n)) :
    ∃ s q t r : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ q ∧ q ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 ∧ 0 ≤ r ∧ r ≤ 1 ∧
      mass (oldW n (topW n w)) = (1 - r) * ((1 - t) * s) ∧
      topW n w (some none) = r * ((1 - t) * s) ∧ ((1 - t) * s = 0 → r = 0) ∧
      PG n w ≤ WW s q t r ∧ PG n w ≤ OO s q t 1 (AA t) := by
  have hw0 := hw.1
  have hm1 : mass w = 1 := mass_of_simp hw
  have hmG := mass_G n w
  set wT := topW n w with hwT
  have hT0 : ∀ v, 0 ≤ wT v := fun v => hw0 _
  set X := w none
  set Y := w (some none)
  set Z := w (some (some none))
  set s := mass wT with hs_def
  have hX : 0 ≤ X := hw0 _
  have hY : 0 ≤ Y := hw0 _
  have hZ : 0 ≤ Z := hw0 _
  have hs0 : 0 ≤ s := mass_nonneg _ hT0
  obtain ⟨q, hq0, hq1, hXq, hYZq, -⟩ := split_param X (Y + Z) hX (by linarith)
  have hmT := mass_succ n wT
  have hwo := oldW_nonneg n wT hT0
  set y1 := wT none
  set x1 := wT (some none)
  set So := mass (oldW n wT)
  have hy1 : 0 ≤ y1 := hT0 _
  have hx1 : 0 ≤ x1 := hT0 _
  have hSo0 : 0 ≤ So := mass_nonneg _ hwo
  obtain ⟨t, ht0, ht1, hyt, hxSt, -⟩ := split_param y1 (x1 + So) hy1 (by linarith)
  obtain ⟨r, hr0, hr1, hxr, hSr, hr00⟩ := split_param x1 So hx1 hSo0
  obtain ⟨uo, huo0, huo1, hdo, -, -⟩ := split_param (oldW n wT (dist n))
    (So - oldW n wT (dist n)) (hwo _) (by linarith [le_mass _ hwo (dist n)])
  have e : oldW n wT (dist n) + (So - oldW n wT (dist n)) = So := by ring
  rw [e] at hdo
  have hs1 : s ≤ 1 := by linarith
  have hXYZ : X + (Y + Z) = 1 - s := by linarith
  rw [hXYZ] at hXq hYZq
  have hyx : y1 + (x1 + So) = s := by linarith
  rw [hyx] at hyt hxSt
  have hxSo : x1 + So = (1 - t) * s := by linarith
  rw [hxSo] at hxr hSr hr00
  refine ⟨s, q, t, r, hs0, hs1, hq0, hq1, ht0, ht1, hr0, hr1, hSr, hxr, hr00, ?_, ?_⟩
  · -- the bound by `W`
    have ih := T_upper n (oldW n wT) hwo uo huo0 huo1 hdo
    have hgo := AA_le_gg huo0 huo1
    set d := oldW n wT (dist n)
    have hPG : PG n w = Pt n (oldW n wT) + y1 * x1 * So + x1 * d * (So - d) + X * Y * s +
        X * Z * s + X * y1 * (s - y1) + Y * Z * x1 := by
      rw [PG_formula, Pt_succ]
    have h1 : Pt n (oldW n wT) ≤ So^3 * gg := by
      nlinarith [mul_le_mul_of_nonneg_left hgo (pow_nonneg hSo0 3)]
    have h2 : d * (So - d) ≤ So^2/4 := by rw [hdo]; nlinarith [sq_nonneg (uo - 1/2)]
    have h3 := mul_le_mul_of_nonneg_left h2 hx1
    have h4 : Y * Z ≤ (Y + Z)^2/4 := by nlinarith [sq_nonneg (Y - Z)]
    have h5 := mul_le_mul_of_nonneg_left h4 hx1
    have key : So^3 * gg + y1 * x1 * So + x1 * (So^2/4) + X * (Y + Z) * s +
        X * y1 * (s - y1) + x1 * ((Y + Z)^2/4) = WW s q t r := by
      rw [hXq, hYZq, hyt, hxr, hSr]; unfold WW OO II hh; ring
    have e1 : x1 * d * (So - d) = x1 * (d * (So - d)) := by ring
    have e2 : X * Y * s + X * Z * s = X * (Y + Z) * s := by ring
    have e3 : Y * Z * x1 = x1 * (Y * Z) := by ring
    linarith
  · -- the bound by `O(s,q,t,1,A(t))`
    have hPG : PG n w = Pt (n+1) wT + X * Y * s + X * Z * s + X * y1 * (s - y1) + Y * Z * x1 := by
      rw [PG_formula]
    have ih := T_upper (n+1) wT hT0 t ht0 ht1 hyt
    have h4 : Y * Z ≤ (Y + Z)^2/4 := by nlinarith [sq_nonneg (Y - Z)]
    have h5 := mul_le_mul_of_nonneg_left h4 hx1
    have key : s^3 * AA t + X * (Y + Z) * s + X * y1 * (s - y1) + x1 * ((Y + Z)^2/4) =
        OO s q t r (AA t) := by
      rw [hXq, hYZq, hyt, hxr]; unfold OO hh; ring
    have hmono : OO s q t r (AA t) ≤ OO s q t 1 (AA t) := by
      have e1 : 0 ≤ 1 - s := by linarith
      have e2 : 0 ≤ 1 - t := by linarith
      have : 0 ≤ s*(1-s)^2*((1-q)^2*(1-t))/4 := by positivity
      have e3 : 0 ≤ 1 - r := by linarith
      have e4 : OO s q t 1 (AA t) - OO s q t r (AA t) = s*(1-s)^2*((1-q)^2*(1-t))/4 * (1 - r) := by
        unfold OO; ring
      have := mul_nonneg this e3
      linarith
    have e2 : X * Y * s + X * Z * s = X * (Y + Z) * s := by ring
    have e3 : Y * Z * x1 = x1 * (Y * Z) := by ring
    linarith

theorem OO_high_lt {s q t : ℝ} (hs0 : 3/4 ≤ s) (hs1 : s ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : OO s q t 1 (AA t) < LL := by
  rcases le_or_gt t (1/5) with h | h
  · rw [AA_of_le15 h]; have := box_high0 s q t (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith); linarith
  rcases le_or_gt t (1/4) with h' | h'
  · rw [AA_of_mid h h']; have := box_high1 s q t (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith); linarith
  · rw [AA_eq_HH h'.le]; have := box_high2 s q t (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith); linarith

/-- Every weighting of `G_n` has value below `U`. -/
theorem PG_lt_U (n : ℕ) (w : Gv n → ℝ) (hw : w ∈ Simp (Gv n)) : PG n w < UU := by
  obtain ⟨s, q, t, r, hs0, hs1, hq0, hq1, ht0, ht1, hr0, hr1, -, -, -, hW, hO⟩ := top_bound n w hw
  rcases le_or_gt s (3/4) with h | h
  · have := box_glob s q t r (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith)
    linarith
  · have := OO_high_lt h.le hs1 hq0 hq1 ht0 ht1
    unfold LL UU at *; linarith

/-- The explicit lower bound of Section 3. -/
def Lp : ℝ := 27523557628697 / 500000000000000

theorem LL_lt_Lp : LL < Lp := by unfold LL Lp; norm_num

theorem PG_test (n : ℕ) (s q t r u : ℝ) (wt : Tv n → ℝ) (h2 : mass wt = 1)
    (h3 : wt (dist n) = u) :
    PG n (gW n ((1-s)*q) ((1-s)*(1-q)/2) ((1-s)*(1-q)/2)
      (mkW n (fun v => ((1-r)*((1-t)*s)) * wt v) (r*((1-t)*s)) (t*s))) =
      ((1-r)*((1-t)*s))^3 * Pt n wt + OO s q t r (II t r (hh u) 0) := by
  rw [PG_formula, topW_gW, gW_none, gW_some_none, gW_some_some_none, mass_mkW, Pt_mkW,
    mass_smul, h2, Pt_smul]
  change _ + _ * _ * (_ + _ + _) + _ * _ * (_ + _ + _) + _ * (t*s) * (_ + _ + _ - t*s) +
    _ * _ * (r*((1-t)*s)) = _
  rw [h3]; unfold OO II hh; ring

theorem exists_PG_ge (n : ℕ) : ∃ w ∈ Simp (Gv n), Lp ≤ PG n w := by
  obtain ⟨wt, h1, h2, h3, h4⟩ := exists_test n (9/20) (by norm_num) (by norm_num)
  have hSo : (0:ℝ) ≤ (1-1/2)*((1-21/50)*(13/25)) := by norm_num
  have hT0 : ∀ v, 0 ≤ mkW n (fun v => ((1-1/2)*((1-21/50)*(13/25))) * wt v)
      ((1/2)*((1-21/50)*(13/25))) ((21/50)*(13/25)) v :=
    mkW_nonneg n _ _ _ (fun v => mul_nonneg hSo (h1 v)) (by norm_num) (by norm_num)
  refine ⟨_, ⟨gW_nonneg n ((1-13/25)*(29/48)) ((1-13/25)*(1-29/48)/2) ((1-13/25)*(1-29/48)/2)
    _ (by norm_num) (by norm_num) (by norm_num) hT0, ?_⟩, ?_⟩
  · change mass (gW n _ _ _ _) = 1
    rw [mass_G, topW_gW, mass_mkW, mass_smul, h2]
    change (1-13/25)*(29/48) + (1-13/25)*(1-29/48)/2 + (1-13/25)*(1-29/48)/2 + _ = (1:ℝ)
    norm_num
  · rw [PG_test n (13/25) (29/48) (21/50) (1/2) (9/20) wt h2 h3]
    have := mul_le_mul_of_nonneg_left h4 (pow_nonneg hSo 3)
    have e : OO (13/25) (29/48) (21/50) (1/2) (II (21/50) (1/2) (hh (9/20)) 0) =
        (343315076767/6250000000000 : ℝ) := by
      unfold OO II hh; norm_num
    rw [e]; unfold Lp; norm_num at this ⊢; linarith

/-! ## The maxima `M_n` and their limit (CHAIN.md, Section 5) -/

/-- The Lagrangian `M_n` of `G_n`. -/
def Mn (n : ℕ) : ℝ := sSup (PG n '' Simp (Gv n))

theorem Mn_spec (n : ℕ) :
    ∃ w ∈ Simp (Gv n), Mn n = PG n w ∧ ∀ w' ∈ Simp (Gv n), PG n w' ≤ Mn n := by
  obtain ⟨w, hw, hmax⟩ := exists_max (Gv n) none (PG n) (Pol_continuous _)
  have hg : IsGreatest (PG n '' Simp (Gv n)) (PG n w) :=
    ⟨⟨w, hw, rfl⟩, by rintro _ ⟨w', hw', rfl⟩; exact hmax w' hw'⟩
  have he : Mn n = PG n w := hg.csSup_eq
  exact ⟨w, hw, he, fun w' hw' => he ▸ hmax w' hw'⟩

theorem Mn_lower (n : ℕ) : Lp ≤ Mn n := by
  obtain ⟨w, hw, h⟩ := exists_PG_ge n
  obtain ⟨_, _, _, hmax⟩ := Mn_spec n
  exact h.trans (hmax w hw)

theorem Mn_upper (n : ℕ) : Mn n < UU := by
  obtain ⟨w, hw, he, -⟩ := Mn_spec n
  rw [he]; exact PG_lt_U n w hw

/-- The key step: the maximum decreases strictly along the chain. -/
theorem Mn_strict (n : ℕ) : Mn (n+1) < Mn n := by
  obtain ⟨w, hw, he, -⟩ := Mn_spec (n+1)
  obtain ⟨-, -, -, hmax⟩ := Mn_spec n
  have hlow := Mn_lower (n+1)
  rw [he] at hlow
  have hLp := LL_lt_Lp
  obtain ⟨s, q, t, r, hs0, hs1, hq0, hq1, ht0, ht1, hr0, hr1, hSo, hx, hr00, hW, hO⟩ :=
    top_bound (n+1) w hw
  have hs : s < 3/4 := by
    by_contra h; push Not at h
    have := OO_high_lt h hs1 hq0 hq1 ht0 ht1; linarith
  have hr : 1/5 < r := by
    by_contra h; push Not at h
    have := box_small s q t r (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith)
    linarith
  have hr' : r < 1 := by
    by_contra h; push Not at h
    have hr1' : r = 1 := le_antisymm hr1 h
    rw [hr1'] at hW
    have := box_last s q t (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith)
    linarith
  have hts : (1-t)*s ≠ 0 := fun h0 => by have := hr00 h0; linarith
  have hts0 : 0 < (1-t)*s := lt_of_le_of_ne (mul_nonneg (by linarith) hs0) (Ne.symm hts)
  obtain ⟨wT, hwT⟩ : ∃ f, f = topW (n+1) w := ⟨_, rfl⟩
  rw [← hwT] at hSo hx
  have hw0 := hw.1
  have hT0 : ∀ v, 0 ≤ wT v := fun v => by rw [hwT]; exact hw0 _
  have hwo := oldW_nonneg (n+1) wT hT0
  have hSo0 : 0 < mass (oldW (n+1) wT) := by rw [hSo]; exact mul_pos (by linarith) hts0
  have hSo4 : mass (oldW (n+1) wT) ≤ 4 * wT (some none) := by
    rw [hSo, hx]; nlinarith
  obtain ⟨w', hw'0, hm', hlt⟩ :=
    repl_un n (repl_all n) (oldW (n+1) wT) (wT (some none)) hwo hSo0 hSo4
  have hN : gW n (w none) (w (some none)) (w (some (some none)))
      (mkW n w' (wT (some none)) (wT none)) ∈ Simp (Gv n) := by
    refine ⟨gW_nonneg n _ _ _ _ (hw0 _) (hw0 _) (hw0 _)
      (mkW_nonneg n _ _ _ hw'0 (hT0 _) (hT0 _)), ?_⟩
    change mass _ = 1
    have h1 := mass_of_simp hw
    rw [mass_G, ← hwT, mass_succ (n+1) wT] at h1
    rw [mass_G, topW_gW, gW_none, gW_some_none, gW_some_some_none, mass_mkW, hm']
    linarith
  have h1 := hmax _ hN
  have eA : PG (n+1) w = Pt (n+1) (oldW (n+1) wT) +
      wT none * wT (some none) * mass (oldW (n+1) wT) +
      wT (some none) * oldW (n+1) wT (dist (n+1)) *
        (mass (oldW (n+1) wT) - oldW (n+1) wT (dist (n+1))) +
      w none * w (some none) * (wT none + wT (some none) + mass (oldW (n+1) wT)) +
      w none * w (some (some none)) * (wT none + wT (some none) + mass (oldW (n+1) wT)) +
      w none * wT none * ((wT none + wT (some none) + mass (oldW (n+1) wT)) - wT none) +
      w (some none) * w (some (some none)) * wT (some none) := by
    rw [PG_formula, ← hwT, Pt_succ, mass_succ (n+1) wT]
  have eB : PG n (gW n (w none) (w (some none)) (w (some (some none)))
      (mkW n w' (wT (some none)) (wT none))) = Pt n w' +
      wT none * wT (some none) * mass (oldW (n+1) wT) +
      wT (some none) * w' (dist n) * (mass (oldW (n+1) wT) - w' (dist n)) +
      w none * w (some none) * (wT none + wT (some none) + mass (oldW (n+1) wT)) +
      w none * w (some (some none)) * (wT none + wT (some none) + mass (oldW (n+1) wT)) +
      w none * wT none * ((wT none + wT (some none) + mass (oldW (n+1) wT)) - wT none) +
      w (some none) * w (some (some none)) * wT (some none) := by
    rw [PG_formula, topW_gW, gW_none, gW_some_none, gW_some_some_none, Pt_mkW, mass_mkW,
      mkW_none, mkW_x, hm']
  rw [hm'] at hlt
  rw [he]
  linarith

/-- The limit `μ = lim M_n` (an infimum, since `M_n` decreases). -/
def mu : ℝ := ⨅ n, Mn n

theorem Mn_bdd : BddBelow (Set.range Mn) := ⟨Lp, by rintro _ ⟨n, rfl⟩; exact Mn_lower n⟩

theorem Lp_le_mu : Lp ≤ mu := le_ciInf Mn_lower

theorem mu_lt_Mn (n : ℕ) : mu < Mn n :=
  lt_of_le_of_lt (ciInf_le Mn_bdd (n+1)) (Mn_strict n)

theorem mu_lt_UU : mu < UU := (mu_lt_Mn 0).trans (Mn_upper 0)

theorem exists_Mn_lt {δ : ℝ} (hδ : 0 < δ) : ∃ n, Mn n < mu + δ :=
  exists_lt_of_ciInf_lt (by linarith : mu < mu + δ)

/-! ## Hypergraphs, jumps, and the blow-up criterion -/

/-- A simple `r`-uniform hypergraph on the vertex set `Fin n`: a set of `r`-element subsets. -/
structure UniformHypergraph (r n : ℕ) where
  /-- The edges. -/
  edges : Finset (Finset (Fin n))
  /-- Every edge has exactly `r` vertices. -/
  uniform : ∀ e ∈ edges, e.card = r

/-- Erdős' notion of a jump for `r`-uniform hypergraphs, with densities measured by edge
counts: `α` is a jump if there is `c > 0` such that for every `ε > 0` and every `m ≥ r`, every
sufficiently large `r`-graph with at least `(α + ε) * C(n, r)` edges has an `m`-vertex set
spanning at least `(α + c) * C(m, r)` edges. A number in `[0, 1)` that is not a jump is a
non-jump. -/
def IsJump (r : ℕ) (α : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∀ m : ℕ, r ≤ m → ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ G : UniformHypergraph r n, (α + ε) * (n.choose r : ℝ) ≤ (G.edges.card : ℝ) →
      ∃ S : Finset (Fin n), S.card = m ∧
        (α + c) * (m.choose r : ℝ) ≤ ((G.edges.filter (· ⊆ S)).card : ℝ)

section Blow
variable {W U : Type*} [Fintype W] [DecidableEq W] [DecidableEq U]

/-- The blow-up of `E` along `π`: the triples of `W` mapped by `π` onto an edge of `E`. -/
def blowE (π : W → U) (E : Finset (Finset U)) : Finset (Finset W) :=
  ((Finset.univ : Finset W).powersetCard 3).filter (fun T => T.image π ∈ E)

/-- The class of `u` inside `S`. -/
def cls (π : W → U) (S : Finset W) (u : U) : Finset W := S.filter (fun x => π x = u)

theorem fiber_eq (π : W → U) (E : Finset (Finset U)) (S : Finset W) {a b c : U}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (he : ({a, b, c} : Finset U) ∈ E) :
    ((blowE π E).filter (· ⊆ S)).filter (fun T => T.image π = {a, b, c}) =
      (cls π S a ×ˢ cls π S b ×ˢ cls π S c).image
        (fun p => ({p.1, p.2.1, p.2.2} : Finset W)) := by
  ext T
  simp only [blowE, cls, Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_image,
    Finset.mem_product, Finset.subset_univ, true_and]
  constructor
  · rintro ⟨⟨⟨hT3, -⟩, hTS⟩, hTe⟩
    have ha : a ∈ T.image π := by rw [hTe]; simp
    have hb : b ∈ T.image π := by rw [hTe]; simp
    have hc : c ∈ T.image π := by rw [hTe]; simp
    simp only [Finset.mem_image] at ha hb hc
    obtain ⟨x, hx, rfl⟩ := ha
    obtain ⟨y, hy, rfl⟩ := hb
    obtain ⟨z, hz, rfl⟩ := hc
    refine ⟨(x, y, z), ⟨⟨hTS hx, rfl⟩, ⟨hTS hy, rfl⟩, ⟨hTS hz, rfl⟩⟩, ?_⟩
    have hxy : x ≠ y := fun h => hab (by rw [h])
    have hxz : x ≠ z := fun h => hac (by rw [h])
    have hyz : y ≠ z := fun h => hbc (by rw [h])
    apply Finset.eq_of_subset_of_card_le
    · intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> assumption
    · rw [hT3, card_triple hxy hxz hyz]
  · rintro ⟨⟨x, y, z⟩, ⟨⟨hxS, hxa⟩, ⟨hyS, hyb⟩, ⟨hzS, hzc⟩⟩, rfl⟩
    have hxy : x ≠ y := fun h => hab (by rw [← hxa, ← hyb, h])
    have hxz : x ≠ z := fun h => hac (by rw [← hxa, ← hzc, h])
    have hyz : y ≠ z := fun h => hbc (by rw [← hyb, ← hzc, h])
    have himg : ({x, y, z} : Finset W).image π = {a, b, c} := by
      simp only [Finset.image_insert, Finset.image_singleton, hxa, hyb, hzc]
    refine ⟨⟨⟨card_triple hxy hxz hyz, by rw [himg]; exact he⟩, ?_⟩, himg⟩
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> assumption

theorem triple_injOn (π : W → U) (S : Finset W) {a b c : U} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) :
    Set.InjOn (fun p : W × W × W => ({p.1, p.2.1, p.2.2} : Finset W))
      ↑(cls π S a ×ˢ cls π S b ×ˢ cls π S c) := by
  rintro ⟨x, y, z⟩ hp ⟨x', y', z'⟩ hp' h
  simp only [cls, Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_filter] at hp hp'
  obtain ⟨⟨-, hx⟩, ⟨-, hy⟩, ⟨-, hz⟩⟩ := hp
  obtain ⟨⟨-, hx'⟩, ⟨-, hy'⟩, ⟨-, hz'⟩⟩ := hp'
  replace h : ({x, y, z} : Finset W) = {x', y', z'} := h
  have h1 : x ∈ ({x', y', z'} : Finset W) := h ▸ by simp
  have h2 : y ∈ ({x', y', z'} : Finset W) := h ▸ by simp
  have h3 : z ∈ ({x', y', z'} : Finset W) := h ▸ by simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2 h3
  have e1 : x = x' := by
    rcases h1 with h1 | h1 | h1
    · exact h1
    · exact absurd (by rw [← hx, ← hy', h1]) hab
    · exact absurd (by rw [← hx, ← hz', h1]) hac
  have e2 : y = y' := by
    rcases h2 with h2 | h2 | h2
    · exact absurd (by rw [← hy, ← hx', h2]) (Ne.symm hab)
    · exact h2
    · exact absurd (by rw [← hy, ← hz', h2]) hbc
  have e3 : z = z' := by
    rcases h3 with h3 | h3 | h3
    · exact absurd (by rw [← hz, ← hx', h3]) (Ne.symm hac)
    · exact absurd (by rw [← hz, ← hy', h3]) (Ne.symm hbc)
    · exact h3
  rw [e1, e2, e3]

/-- Counting lemma: the edges of a blow-up inside `S` are counted by the edge polynomial at
the class sizes. -/
theorem blow_count (π : W → U) (E : Finset (Finset U)) (hE : Unif3 E) (S : Finset W) :
    (((blowE π E).filter (· ⊆ S)).card : ℝ) = Pol E (fun u => ((cls π S u).card : ℝ)) := by
  rw [Finset.card_eq_sum_card_fiberwise (s := (blowE π E).filter (· ⊆ S))
    (f := fun T => T.image π) (t := E) ?_]
  swap
  · intro T hT
    exact (Finset.mem_filter.1 (Finset.mem_filter.1 hT).1).2
  push_cast
  unfold Pol
  refine Finset.sum_congr rfl fun e he => ?_
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 (hE e he)
  rw [fiber_eq π E S hab hac hbc he, Finset.card_image_of_injOn (triple_injOn π S hab hac hbc),
    Finset.card_product, Finset.card_product]
  rw [Finset.prod_insert (by simp [hab, hac]), Finset.prod_insert (by simp [hbc]),
    Finset.prod_singleton]
  push_cast; ring

end Blow

theorem choose_two_real (m : ℕ) : 2 * (m.choose 2 : ℝ) = m * (m - 1) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ' k 1, Nat.choose_one_right]; push_cast
    linear_combination ih

theorem choose_three_real (m : ℕ) : 6 * (m.choose 3 : ℝ) = m * (m - 1) * (m - 2) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ' k 2]; push_cast
    linear_combination 3 * choose_two_real k + ih

theorem choose_three_le (N : ℕ) : 6 * (N.choose 3 : ℝ) ≤ (N:ℝ)^3 := by
  rw [choose_three_real]
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h; simp
  · have : (1:ℝ) ≤ N := by exact_mod_cast h
    nlinarith

theorem prod3_bound {x1 x2 x3 a1 a2 a3 N : ℝ} (hx2 : 0 ≤ x2) (hx3 : 0 ≤ x3)
    (hx2' : x2 ≤ N) (hx3' : x3 ≤ N) (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (ha1' : a1 ≤ N)
    (ha2' : a2 ≤ N) (h1 : x1 - a1 ≤ 1) (h2 : x2 - a2 ≤ 1) (h3 : x3 - a3 ≤ 1) :
    x1 * x2 * x3 - 3 * N^2 ≤ a1 * a2 * a3 := by
  have hN : 0 ≤ N := hx2.trans hx2'
  have e : x1 * x2 * x3 - a1 * a2 * a3 =
      (x1 - a1) * (x2 * x3) + (x2 - a2) * (a1 * x3) + (x3 - a3) * (a1 * a2) := by ring
  have p1 : x2 * x3 ≤ N * N := mul_le_mul hx2' hx3' hx3 hN
  have p2 : a1 * x3 ≤ N * N := mul_le_mul ha1' hx3' hx3 hN
  have p3 : a1 * a2 ≤ N * N := mul_le_mul ha1' ha2' ha2 hN
  have q1 : (x1 - a1) * (x2 * x3) ≤ 1 * (x2 * x3) :=
    mul_le_mul_of_nonneg_right h1 (mul_nonneg hx2 hx3)
  have q2 : (x2 - a2) * (a1 * x3) ≤ 1 * (a1 * x3) :=
    mul_le_mul_of_nonneg_right h2 (mul_nonneg ha1 hx3)
  have q3 : (x3 - a3) * (a1 * a2) ≤ 1 * (a1 * a2) :=
    mul_le_mul_of_nonneg_right h3 (mul_nonneg ha1 ha2)
  nlinarith

/-- Homogeneity: a nonnegative weighting of total mass at most `m` has value at most
`m^3` times the maximum over the simplex. -/
theorem Pol_le_of_mass {V : Type*} [Fintype V] {E : Finset (Finset V)} (hE : Unif3 E) {β : ℝ}
    (hβ : 0 ≤ β) (hup : ∀ a ∈ Simp V, 6 * Pol E a ≤ β) (a : V → ℝ) (ha : ∀ v, 0 ≤ a v)
    (m : ℝ) (hm : ∑ v, a v ≤ m) : 6 * Pol E a ≤ β * m^3 := by
  set s := ∑ v, a v with hs
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun v _ => ha v
  rcases hs0.lt_or_eq with hpos | hzero
  · have hsimp : (fun v => s⁻¹ * a v) ∈ Simp V :=
      ⟨fun v => mul_nonneg (inv_nonneg.2 hs0) (ha v), by
        rw [← Finset.mul_sum, ← hs, inv_mul_cancel₀ hpos.ne']⟩
    have h1 := hup _ hsimp
    have e : a = fun v => s * (s⁻¹ * a v) := by
      funext v; rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
    have h2 : 6 * Pol E a = s^3 * (6 * Pol E (fun v => s⁻¹ * a v)) := by
      conv_lhs => rw [e]
      rw [Pol_smul hE]; ring
    have h3 : s^3 ≤ m^3 := pow_le_pow_left₀ hs0 hm 3
    rw [h2]
    calc s^3 * (6 * Pol E (fun v => s⁻¹ * a v)) ≤ s^3 * β :=
          mul_le_mul_of_nonneg_left h1 (pow_nonneg hs0 3)
      _ ≤ m^3 * β := mul_le_mul_of_nonneg_right h3 hβ
      _ = β * m^3 := by ring
  · have hz : ∀ v, a v = 0 := eq_zero_of_sum_zero a ha hzero.symm
    rw [Pol_zero hE a hz]
    have : 0 ≤ m := hs0.trans hm
    rw [mul_zero]; exact mul_nonneg hβ (pow_nonneg this 3)

/-- The embedding `some`. -/
def someEmb {α : Type*} : α ↪ Option α := ⟨some, Option.some_injective _⟩

@[simp] theorem someEmb_apply {α : Type*} (v : α) : someEmb v = some v := rfl

/-- The blow-up of a finite 3-graph in the proportions of a weighting `w`, padded to exactly
`N` vertices: its edge count is at least `N^3 P(w) - 3 N^2 |E|`, and the edges inside any
vertex set `S` are counted by `P` at a nonnegative weighting of total mass at most `|S|`. -/
theorem host_graph {V : Type} [Fintype V] [DecidableEq V] (E : Finset (Finset V))
    (hE : Unif3 E) (w : V → ℝ) (hw : w ∈ Simp V) (N : ℕ) :
    ∃ G : UniformHypergraph 3 N,
      (N:ℝ)^3 * Pol E w - 3 * (N:ℝ)^2 * E.card ≤ (G.edges.card : ℝ) ∧
      ∀ S : Finset (Fin N), ∃ a : V → ℝ, (∀ v, 0 ≤ a v) ∧ ∑ v, a v ≤ S.card ∧
        ((G.edges.filter (· ⊆ S)).card : ℝ) = Pol E a := by
  classical
  have hw0 := hw.1
  have hw1 : ∑ v, w v = 1 := hw.2
  let nv : V → ℕ := fun v => ⌊(N:ℝ) * w v⌋₊
  have hsum : ∑ v, nv v ≤ N := by
    have : ((∑ v, nv v : ℕ) : ℝ) ≤ N := by
      push_cast
      calc ∑ v, (nv v : ℝ) ≤ ∑ v, (N:ℝ) * w v :=
            Finset.sum_le_sum fun v _ => Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (hw0 v))
        _ = N := by rw [← Finset.mul_sum, hw1, mul_one]
    exact_mod_cast this
  let W := (Σ v : V, Fin (nv v)) ⊕ Fin (N - ∑ v, nv v)
  have hcard : Fintype.card W = N := by
    simp only [W, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]; omega
  let eqv : W ≃ Fin N := Fintype.equivFinOfCardEq hcard
  let π : W → Option V := Sum.elim (fun p => some p.1) (fun _ => none)
  let E' : Finset (Finset (Option V)) := E.map (liftE someEmb)
  have hE' : Unif3 E' := Unif3_map _ hE
  let G : UniformHypergraph 3 N :=
    ⟨(blowE π E').map (liftE eqv.toEmbedding), by
      intro e he
      simp only [Finset.mem_map, liftE, Function.Embedding.coeFn_mk] at he
      obtain ⟨T, hT, rfl⟩ := he
      rw [Finset.card_map]
      exact (Finset.mem_powersetCard.1 (Finset.mem_filter.1 hT).1).2⟩
  have hsub : ∀ S : Finset (Fin N), ((G.edges.filter (· ⊆ S)).card : ℝ) =
      Pol E (fun v => ((cls π (Finset.univ.filter (fun x => eqv x ∈ S)) (some v)).card : ℝ)) := by
    intro S
    have h1 : (G.edges.filter (· ⊆ S)).card =
        ((blowE π E').filter (· ⊆ Finset.univ.filter (fun x => eqv x ∈ S))).card := by
      change ((Finset.map (liftE eqv.toEmbedding) (blowE π E')).filter (· ⊆ S)).card = _
      rw [Finset.filter_map, Finset.card_map]
      congr 1
      apply Finset.filter_congr
      intro T _
      simp only [Function.comp, liftE, Function.Embedding.coeFn_mk]
      constructor
      · intro h x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact h (Finset.mem_map_of_mem _ hx)
      · intro h y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hy
        have := h hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
        exact this
    rw [h1, blow_count π E' hE', Pol_map]
    rfl
  refine ⟨G, ?_, fun S => ?_⟩
  · -- the edge count of the whole blow-up
    have hall : G.edges.filter (· ⊆ (Finset.univ : Finset (Fin N))) = G.edges :=
      Finset.filter_true_of_mem fun e _ => Finset.subset_univ e
    have h := hsub Finset.univ
    rw [hall] at h
    obtain ⟨a, ha⟩ : ∃ a : V → ℝ, a = fun v =>
        ((cls π (Finset.univ.filter (fun x => eqv x ∈ (Finset.univ : Finset (Fin N))))
          (some v)).card : ℝ) := ⟨_, rfl⟩
    rw [← ha] at h
    rw [h]
    have ha0 : ∀ v, 0 ≤ a v := fun v => by rw [ha]; exact Nat.cast_nonneg _
    have haN : ∀ v, a v ≤ N := by
      intro v
      have : (cls π (Finset.univ.filter (fun x => eqv x ∈ (Finset.univ : Finset (Fin N))))
          (some v)).card ≤ N := (Finset.card_le_univ _).trans hcard.le
      simp only [ha]; exact_mod_cast this
    have hanv : ∀ v, (nv v : ℝ) ≤ a v := by
      intro v
      have : nv v ≤ (cls π (Finset.univ.filter (fun x => eqv x ∈ (Finset.univ : Finset (Fin N))))
          (some v)).card := by
        have := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin (nv v))))
          (t := cls π (Finset.univ.filter (fun x => eqv x ∈ (Finset.univ : Finset (Fin N))))
            (some v))
          (fun i => (Sum.inl ⟨v, i⟩ : W))
          (fun i _ => by simp [cls, π])
          (fun i _ j _ hij => eq_of_heq (Sigma.mk.inj_iff.1 (Sum.inl_injective hij)).2)
        simpa using this
      simp only [ha]; exact_mod_cast this
    have hxa : ∀ v, (N:ℝ) * w v - a v ≤ 1 := by
      intro v
      have := Nat.lt_floor_add_one ((N:ℝ) * w v)
      have := hanv v
      change (N:ℝ) * w v < (nv v : ℝ) + 1 at *
      linarith
    have hx0 : ∀ v, 0 ≤ (N:ℝ) * w v := fun v => mul_nonneg (Nat.cast_nonneg _) (hw0 v)
    have hxN : ∀ v, (N:ℝ) * w v ≤ N := by
      intro v
      have : w v ≤ 1 := by
        have := le_mass w hw0 v
        unfold mass at this; rw [hw1] at this; exact this
      nlinarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)]
    have hPx : Pol E (fun v => (N:ℝ) * w v) = (N:ℝ)^3 * Pol E w := Pol_smul hE _ _
    rw [← hPx]
    unfold Pol
    have : ∑ e ∈ E, (∏ v ∈ e, (N:ℝ) * w v - 3 * (N:ℝ)^2) ≤ ∑ e ∈ E, ∏ v ∈ e, a v := by
      refine Finset.sum_le_sum fun e he => ?_
      obtain ⟨p, q, r, hpq, hpr, hqr, rfl⟩ := Finset.card_eq_three.1 (hE e he)
      rw [Finset.prod_insert (by simp [hpq, hpr]), Finset.prod_insert (by simp [hqr]),
        Finset.prod_singleton, Finset.prod_insert (by simp [hpq, hpr]),
        Finset.prod_insert (by simp [hqr]), Finset.prod_singleton]
      have := prod3_bound (hx0 q) (hx0 r) (hxN q) (hxN r) (ha0 p) (ha0 q) (haN p) (haN q)
        (hxa p) (hxa q) (hxa r)
      ring_nf at this ⊢; linarith
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at this
    linarith
  · -- subsets
    refine ⟨_, fun v => Nat.cast_nonneg _, ?_, hsub S⟩
    set S' := Finset.univ.filter (fun x => eqv x ∈ S)
    have h1 : S'.card = ∑ u, (cls π S' u).card :=
      Finset.card_eq_sum_card_fiberwise (f := π) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
    rw [Fintype.sum_option] at h1
    have h2 : S'.card ≤ S.card :=
      Finset.card_le_card_of_injOn eqv
        (fun x hx => by simpa [S'] using hx) (fun x _ y _ h => eqv.injective h)
    have h3 : ∑ v, (cls π S' (some v)).card ≤ S.card := by omega
    exact_mod_cast h3

/-- The non-jump criterion (Frankl–Rödl type), proved here: if for every `δ > 0` there is a
finite 3-graph whose maximum Lagrangian `β/6` satisfies `β < α + δ` and whose Lagrangian
exceeds `α/6`, then `α` is not a jump. -/
theorem not_jump_of_seq (α : ℝ) (hα : 0 ≤ α)
    (h : ∀ δ > 0, ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (E : Finset (Finset V))
      (β : ℝ), Unif3 E ∧ β < α + δ ∧ (∀ a ∈ Simp V, 6 * Pol E a ≤ β) ∧
        ∃ w ∈ Simp V, α < 6 * Pol E w) :
    ¬ IsJump 3 α := by
  rintro ⟨c, hc, H⟩
  obtain ⟨V, _, _, E, β, hE, hβ, hup, w, hw, hαw⟩ := h c hc
  have hβγ : 6 * Pol E w ≤ β := hup w hw
  have hβ0 : 0 ≤ β := by linarith
  have hD : 0 < α + c - β := by linarith
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌈3 * (α + c) / (α + c - β)⌉₊ + 3 := ⟨_, rfl⟩
  have hm3 : 3 ≤ m := by omega
  have hmA : 3 * (α + c) / (α + c - β) ≤ m := by
    have := Nat.le_ceil (3 * (α + c) / (α + c - β))
    have h' : ((⌈3 * (α + c) / (α + c - β)⌉₊ : ℕ) : ℝ) ≤ m := by
      rw [hm]; push_cast; linarith
    linarith
  set γ := 6 * Pol E w
  have hε : 0 < (γ - α) / 2 := by linarith
  obtain ⟨n₀, hn₀⟩ := H ((γ - α) / 2) hε m hm3
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = max n₀ (⌈36 * E.card / (γ - α)⌉₊ + 1) := ⟨_, rfl⟩
  have hNn : n₀ ≤ N := by rw [hN]; exact le_max_left _ _
  have hNK : 36 * (E.card : ℝ) / (γ - α) ≤ N := by
    have := Nat.le_ceil (36 * (E.card : ℝ) / (γ - α))
    have h' : ((⌈36 * (E.card : ℝ) / (γ - α)⌉₊ : ℕ) : ℝ) ≤ N := by
      have : ⌈36 * (E.card : ℝ) / (γ - α)⌉₊ ≤ N := by rw [hN]; omega
      exact_mod_cast this
    linarith
  obtain ⟨G, hG, hS⟩ := host_graph E hE w hw N
  -- the host graph is dense enough
  have hdense : (α + (γ - α) / 2) * (N.choose 3 : ℝ) ≤ (G.edges.card : ℝ) := by
    have hC := choose_three_le N
    have hN0 : (0:ℝ) ≤ N := Nat.cast_nonneg N
    have hK : 36 * (E.card : ℝ) ≤ N * (γ - α) := by
      rw [div_le_iff₀ (by linarith)] at hNK; linarith
    have h1 : (α + (γ - α) / 2) * (N.choose 3 : ℝ) ≤ (α + (γ - α) / 2) * ((N:ℝ)^3 / 6) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h2 : (α + (γ - α) / 2) * ((N:ℝ)^3 / 6) ≤ (N:ℝ)^3 * Pol E w - 3 * (N:ℝ)^2 * E.card := by
      have e : (N:ℝ)^3 * Pol E w - 3 * (N:ℝ)^2 * E.card - (α + (γ - α) / 2) * ((N:ℝ)^3 / 6) =
          (N:ℝ)^2 / 12 * (N * (γ - α) - 36 * E.card) := by
        simp only [γ]; ring
      have : 0 ≤ (N:ℝ)^2 / 12 * (N * (γ - α) - 36 * E.card) :=
        mul_nonneg (by positivity) (by linarith)
      linarith
    linarith
  obtain ⟨S, hSm, hSc⟩ := hn₀ N hNn G hdense
  obtain ⟨a, ha0, ham, hcount⟩ := hS S
  rw [hSm] at ham
  have hP := Pol_le_of_mass hE hβ0 hup a ha0 m ham
  rw [hcount] at hSc
  -- `m` is too large for the improved density
  have hC := choose_three_real m
  have hm0 : (3:ℝ) ≤ m := by exact_mod_cast hm3
  have hkey : β * (m:ℝ)^3 < (α + c) * ((m:ℝ) * (m - 1) * (m - 2)) := by
    have h1 : 3 * (α + c) ≤ m * (α + c - β) := by
      rw [div_le_iff₀ hD] at hmA; linarith
    have e : (α + c) * ((m:ℝ) * (m - 1) * (m - 2)) - β * (m:ℝ)^3 =
        m * (m * (m * (α + c - β) - 3 * (α + c)) + 2 * (α + c)) := by ring
    have : 0 < m * (m * (m * (α + c - β) - 3 * (α + c)) + 2 * (α + c)) := by
      apply mul_pos (by linarith)
      have : 0 ≤ (m:ℝ) * (m * (α + c - β) - 3 * (α + c)) := mul_nonneg (by linarith) (by linarith)
      linarith
    linarith
  have : (α + c) * ((m:ℝ) * (m - 1) * (m - 2)) ≤ β * (m:ℝ)^3 := by
    rw [← hC]; linarith
  linarith

/-- The chain `G_n` satisfies the non-jump criterion at `α = 6μ`. -/
theorem chain_not_jump : ¬ IsJump 3 (6 * mu) := by
  have hLp : (0:ℝ) < Lp := by unfold Lp; norm_num
  apply not_jump_of_seq (6 * mu) (by linarith [Lp_le_mu])
  intro δ hδ
  obtain ⟨n, hn⟩ := exists_Mn_lt (by linarith : (0:ℝ) < δ / 6)
  obtain ⟨w, hw, he, hmax⟩ := Mn_spec n
  refine ⟨Gv n, inferInstance, inferInstance, GE n, 6 * Mn n, Unif3_GE n, by linarith,
    fun a ha => ?_, w, hw, ?_⟩
  · have := hmax a ha; change 6 * PG n a ≤ 6 * Mn n; linarith
  · have := mu_lt_Mn n; change 6 * mu < 6 * PG n w; linarith

/-- **Main theorem** (CHAIN.md): some number strictly between `0.33025` and `0.331` is a
non-jump for simple 3-uniform hypergraphs. -/
theorem liu_mubayi_nonjump_below_one_third :
    ∃ α : ℝ, 0.33025 < α ∧ α < 0.331 ∧ ¬ IsJump 3 α := by
  refine ⟨6 * mu, ?_, ?_, chain_not_jump⟩
  · have := Lp_le_mu; unfold Lp at this; norm_num at this ⊢; linarith
  · have := mu_lt_UU; unfold UU at this; norm_num at this ⊢; linarith

/-- Consequence: the lower assertion of Liu and Mubayi's Conjecture 1.2 (every density below
`4/9` is a jump for 3-graphs) is false. -/
theorem liu_mubayi_conjecture_lower_false :
    ¬ ∀ α : ℝ, 0 ≤ α → α < 4/9 → IsJump 3 α := by
  intro h
  obtain ⟨α, h1, h2, h3⟩ := liu_mubayi_nonjump_below_one_third
  exact h3 (h α (by linarith) (by linarith))

end

end LiuMubayiNonjump

