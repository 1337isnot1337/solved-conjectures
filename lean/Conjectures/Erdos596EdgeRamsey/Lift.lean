import Conjectures.Erdos596EdgeRamsey.Directions
import Conjectures.Erdos596EdgeRamsey.Engine
import Conjectures.Erdos596EdgeRamsey.ErdosRado

/-!
# The lift with a direction at each index edge

Sections 3 and 4 of `results/erdos-596-edge-ramsey/ordered-lifts.md`. All graphs are given by
well-founded relations `E`, the edges directed from earlier to later vertices.

* `exists_labels`: labels with `h a t = ℓ u` as the relation `t ⇝_a u`.
* `exists_lift`: the lift of a triangle Ramsey graph with prescribed directions on its edges.
* `exists_two_labels`: the two applications. The edges of the host get labels `p` and `q`.
-/

namespace Erdos596EdgeRamsey

open Cardinal Set

universe u

/-- Every coloring with values in `Λ` has a monochromatic triangle `x → y → z`, `x → z`. -/
def TriArrow {V : Type*} (E : V → V → Prop) (Λ : Type*) : Prop :=
  ∀ c : V → V → Λ, ∃ x y z d, E x y ∧ E x z ∧ E y z ∧ c x y = d ∧ c x z = d ∧ c y z = d

/-- One step between labels: forwards `h a t = ℓ u` and backwards `h a u = ℓ t`. -/
def LabelStep {A T X : Type*} (ℓ : T → X) (h : A → T → X) (s : A × Bool) (t u : T) : Prop :=
  if s.2 then h s.1 t = ℓ u else h s.1 u = ℓ t

/-- Labels for the directions in `A`. Every coloring has a label with a successor of the same color
in each direction, and short closed walks have a trivial word. -/
theorem exists_labels (A C : Type u) (r : ℕ) :
    ∃ (T X : Type u) (ℓ : T → X) (h : A → T → X),
      (∀ c : T → C, ∃ t, ∀ a, ∃ u, h a t = ℓ u ∧ c u = c t) ∧
      ∀ (l : List (A × Bool)) (t : T), l.length ≤ r → Path (LabelStep ℓ h) t l t →
        FreeGroup.mk l = 1 := by
  obtain ⟨X, arc, hcol, hclosed⟩ := exists_directions A (Set C) r
  refine ⟨{t : X × (A → X) // ∀ a, arc a t.1 (t.2 a)}, X, fun t => t.1.1, fun a t => t.1.2 a,
    fun c => ?_, fun l t hl hp => hclosed l t.1.1 hl (hp.map (fun t => t.1.1) ?_)⟩
  · obtain ⟨x, hx⟩ := hcol fun x => {d | ∃ t : {t : X × (A → X) // ∀ a, arc a t.1 (t.2 a)},
      t.1.1 = x ∧ c t = d}
    choose y hy1 hy2 using hx
    refine ⟨⟨(x, y), hy1⟩, fun a => ?_⟩
    have h1 : c ⟨(x, y), hy1⟩ ∈ {d | ∃ t : {t : X × (A → X) // ∀ a, arc a t.1 (t.2 a)},
      t.1.1 = y a ∧ c t = d} := by
      rw [hy2 a]
      exact ⟨_, rfl, rfl⟩
    obtain ⟨u, hu1, hu2⟩ := h1
    exact ⟨u, hu1.symm, hu2⟩
  · rintro ⟨a, _ | _⟩ t u h
    · have h1 : u.1.2 a = t.1.1 := by simpa [LabelStep] using h
      simpa [h1] using u.2 a
    · have h1 : t.1.2 a = u.1.1 := by simpa [LabelStep] using h
      simpa [h1] using t.2 a

/-- **The lift.** Let `R` be a well-founded triangle Ramsey digraph with a direction `d i j` at each
pair. There is a triangle Ramsey digraph over it with labels such that for each triangle
`x → y → z` the edges `xy` and `xz` have the same label, and the label of `yz` is a successor of it
in the direction of `xy`. -/
theorem exists_lift {I A Λ : Type u} [Nonempty Λ] {R : I → I → Prop} (hR : WellFounded R)
    (hΛ : TriArrow R Λ) (d : I → I → A) (r : ℕ) :
    ∃ (T X : Type u) (ℓ : T → X) (h : A → T → X) (V : Type u) (E : V → V → Prop) (π : V → I)
      (p : V → V → T),
      (∀ (l : List (A × Bool)) (t : T), l.length ≤ r → Path (LabelStep ℓ h) t l t →
        FreeGroup.mk l = 1) ∧
      (∀ x y, E x y → R (π x) (π y)) ∧
      (∀ x y z, E x y → E x z → E y z →
        p x y = p x z ∧ h (d (π x) (π y)) (p x z) = ℓ (p y z)) ∧ TriArrow E Λ := by
  classical
  obtain ⟨T, X, ℓ, h, hcol, hclosed⟩ := exists_labels A (I → I → Λ) r
  obtain ⟨t₀, -⟩ := hcol fun _ _ _ => Classical.arbitrary Λ
  have : Nonempty T := ⟨t₀⟩
  obtain ⟨V, E, π, p, hE, htri, hc⟩ := exists_layered_host (Λ := Λ) hR ℓ
    fun i j t => {h (d i j) t}
  refine ⟨T, X, ℓ, h, V, E, π, p, hclosed, hE, fun x y z h1 h2 h3 => ?_, fun c => ?_⟩
  · obtain ⟨h4, h5⟩ := htri x y z h1 h2 h3
    exact ⟨h4, (mem_singleton_iff.1 h5).symm⟩
  · obtain ⟨blk, ent, m, hne, -, hent, hm, hjoin, htrans⟩ := hc c
    have h1 : ∀ t i k, ∃ δ, R i k → ∀ y ∈ blk k (h (d i k) t), E (m i t) y ∧ c (m i t) y = δ := by
      intro t i k
      by_cases hik : R i k
      · obtain ⟨δ, hδ⟩ := hjoin i k t _ hik rfl
        exact ⟨δ, fun _ => hδ⟩
      · exact ⟨Classical.arbitrary Λ, fun h' => absurd h' hik⟩
    choose f hf using h1
    obtain ⟨t, ht⟩ := hcol f
    obtain ⟨i, j, k, δ, hij, hik, hjk, c1, c2, c3⟩ := hΛ (f t)
    obtain ⟨u, hu, hfu⟩ := ht (d i j)
    have h2 := hf u j k hjk
    rw [hfu, c3] at h2
    obtain ⟨v, hv, hv2, -⟩ := htrans j k u (m j u) δ _ (h (d i k) t) (hm j u) h2
    have hv3 := hf t i j hij v (by rw [hu]; exact hent j u hv)
    obtain ⟨y, hy⟩ := hne k (h (d i k) t)
    have hy2 := hf t i k hik y hy
    exact ⟨m i t, v, y, δ, hv3.1, hy2.1, (hv2 y hy).1, hv3.2.trans c1, hy2.2.trans c2, (hv2 y hy).2⟩

/-- A complete graph on a well-ordered set that is triangle Ramsey. -/
lemma exists_complete_triArrow {Λ : Type u} (hΛ : ℵ₀ ≤ #Λ) :
    ∃ (I : Type u) (R : I → I → Prop), WellFounded R ∧ TriArrow R Λ := by
  refine ⟨Ini (Order.succ ((2 : Cardinal.{u}) ^ #Λ)), (· < ·), wellFounded_lt, fun c => ?_⟩
  obtain ⟨g, d, hg, hd⟩ := erdosRado_pairs hΛ (mk_ini _) c 3
  exact ⟨g 0, g 1, g 2, d, hg (by decide), hg (by decide), hg (by decide), hd _ _ (by decide),
    hd _ _ (by decide), hd _ _ (by decide)⟩

/-- The graph on `J × V` that projects decreasingly to `E`. -/
lemma exists_reverse {V Λ : Type u} [Nonempty Λ] {E : V → V → Prop} (hE : TriArrow E Λ) :
    ∃ (I : Type u) (R : I → I → Prop) (ψ : I → V), WellFounded R ∧ (∀ i j, R i j → E (ψ j) (ψ i)) ∧
      TriArrow R Λ := by
  obtain ⟨J, _, _, hJ⟩ := exists_homogeneous 2 (V → V → Λ)
  refine ⟨J × V, fun a b => a.1 < b.1 ∧ E b.2 a.2, Prod.snd,
    Subrelation.wf (fun h => h.1) (InvImage.wf Prod.fst wellFounded_lt), fun _ _ h => h.2,
    fun c => ?_⟩
  obtain ⟨g, F, hg, hF⟩ := hJ (fun s v w => c (s 0, v) (s 1, w)) 3
  have h1 : ∀ i j : Fin 3, i < j → ∀ v w, c (g i, v) (g j, w) = F v w := by
    intro i j hij v w
    have h2 := hF (fun a => if a = 0 then i else j) (by
      intro a b hab
      obtain rfl : a = 0 := by omega
      obtain rfl : b = 1 := by omega
      simpa using hij)
    exact congrFun (congrFun h2 v) w
  obtain ⟨x, y, z, δ, hxy, hxz, hyz, c1, c2, c3⟩ := hE fun v w => F w v
  exact ⟨(g 0, z), (g 1, y), (g 2, x), δ, ⟨hg (by decide), hyz⟩, ⟨hg (by decide), hxz⟩,
    ⟨hg (by decide), hxy⟩, (h1 _ _ (by decide) _ _).trans c3, (h1 _ _ (by decide) _ _).trans c2,
    (h1 _ _ (by decide) _ _).trans c1⟩

/-- **Two labels.** A triangle Ramsey digraph whose edges have labels `q` in a shift with one
direction and labels `p` in a shift whose directions are the labels `q`. For a triangle
`x → y → z`, going from `xz` to `xy` keeps `p` and moves `q` one step, and going from `xz` to `yz`
keeps `q` and moves `p` in the direction `q (xy)`. -/
theorem exists_two_labels {Λ : Type u} (hΛ : ℵ₀ ≤ #Λ) (r : ℕ) :
    ∃ (V : Type u) (E : V → V → Prop) (T₁ X₁ T₂ X₂ : Type u) (ℓ₁ : T₁ → X₁)
      (h₁ : PUnit.{u + 1} → T₁ → X₁) (ℓ₂ : T₂ → X₂) (h₂ : T₁ → T₂ → X₂) (q : V → V → T₁)
      (p : V → V → T₂),
      WellFounded E ∧ TriArrow E Λ ∧
      (∀ l t, l.length ≤ r → Path (LabelStep ℓ₁ h₁) t l t → FreeGroup.mk l = 1) ∧
      (∀ l t, l.length ≤ r → Path (LabelStep ℓ₂ h₂) t l t → FreeGroup.mk l = 1) ∧
      ∀ x y z, E x y → E x z → E y z →
        (p x y = p x z ∧ h₁ PUnit.unit (q x z) = ℓ₁ (q x y)) ∧
        (q y z = q x z ∧ h₂ (q x y) (p x z) = ℓ₂ (p y z)) := by
  have : Nonempty Λ := mk_ne_zero_iff.1 (aleph0_pos.trans_le hΛ).ne'
  obtain ⟨I, R, hR, hRΛ⟩ := exists_complete_triArrow hΛ
  obtain ⟨T₁, X₁, ℓ₁, h₁, V₁, E₁, π₁, q₁, hclosed₁, -, htri₁, hE₁⟩ :=
    exists_lift hR hRΛ (fun _ _ => PUnit.unit.{u + 1}) r
  obtain ⟨I', R', ψ, hR', hψ, hRΛ'⟩ := exists_reverse hE₁
  obtain ⟨T₂, X₂, ℓ₂, h₂, V, E, π, p, hclosed₂, hE, htri, hEΛ⟩ :=
    exists_lift hR' hRΛ' (fun i j => q₁ (ψ j) (ψ i)) r
  refine ⟨V, E, T₁, X₁, T₂, X₂, ℓ₁, h₁, ℓ₂, h₂, fun x y => q₁ (ψ (π y)) (ψ (π x)), p,
    Subrelation.wf (fun h => hE _ _ h) (InvImage.wf π hR'), hEΛ, hclosed₁, hclosed₂,
    fun x y z h1 h2 h3 => ?_⟩
  obtain ⟨a1, a2⟩ := htri x y z h1 h2 h3
  obtain ⟨b1, b2⟩ := htri₁ _ _ _ (hψ _ _ (hE _ _ h3)) (hψ _ _ (hE _ _ h2)) (hψ _ _ (hE _ _ h1))
  exact ⟨⟨a1, b2⟩, b1, a2⟩

end Erdos596EdgeRamsey
