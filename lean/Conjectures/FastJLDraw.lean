import Conjectures.FastJLPadding

/-! A data-independent draw of one linear map for a whole finite family. -/
namespace FastJL
open Finset Real
open scoped Classical
noncomputable section

structure Draw (d k : ℕ) where
  Ω : Type
  finite : Fintype Ω
  inhabited : Nonempty Ω
  map : Ω → Lin (Fin d) (Fin k)

attribute [instance] Draw.finite Draw.inhabited

namespace Draw
variable {d k m n : ℕ} {ε u L : ℝ}

def cost (F : Draw d k) (c : ℝ) : Prop := ∀ a, Ops (⇑(F.map a)) c

def pointwise (F : Draw d k) (ε u : ℝ) : Prop :=
  ∀ x : V (Fin d), avg (fun a => hit (¬ Preserves ε x (F.map a x))) ≤ u

def ident (d : ℕ) : Draw d d :=
  ⟨Unit,inferInstance,inferInstance,fun _ => (Ops.id _).linear⟩

theorem identity (d : ℕ) (he : 0 ≤ ε) (hu : 0 ≤ u) (hc : 0 ≤ L) :
    (ident d).cost L ∧ (ident d).pointwise ε u := by
  refine ⟨fun _ => (Ops.id _).mono hc,fun x => avg_le ?_⟩
  intro _
  have h : Preserves ε x x := by
    have := mul_nonneg he (en_nn x)
    constructor <;> linarith
  change hit (¬ Preserves ε x x) ≤ u
  rw [hit_false (not_not.mpr h)]
  exact hu

theorem many {F : Draw d k} (h : F.pointwise ε u) {I : Type} [Fintype I]
    (bank : I → V (Fin d)) (hu : (Fintype.card I:ℝ)*u ≤ 1/6) :
    5/6 ≤ avg (fun a => hit (∀ i, Preserves ε (bank i) (F.map a (bank i)))) := by
  let P (i : I) (a : F.Ω) := ¬ Preserves ε (bank i) (F.map a (bank i))
  have h₁ : avg (fun a => hit (∃ i ∈ univ, P i a)) ≤ 1/6 := by
    refine (event_union univ P).trans ?_
    refine (sum_le_sum (s:=univ) (g:=fun _ => u) (fun i _ => h (bank i))).trans ?_
    simpa using hu
  have hh : (fun a => hit (∃ i ∈ univ, P i a)) =
      fun a => 1 - hit (∀ i, Preserves ε (bank i) (F.map a (bank i))) := by
    funext a
    rw [← hit_not]
    simp [P]
  rw [hh,avg_sub,avg_const] at h₁
  linarith

theorem pairs {F : Draw d k} (h : F.pointwise ε u) (he : 0 < ε) (he₁ : ε < 1)
    (x : Fin n → V (Fin d)) (hu : (n:ℝ)^2*u ≤ 1/6) :
    5/6 ≤ avg (fun a => hit (∀ i j,
      let z := x i - x j
      let y := F.map a (x i) - F.map a (x j)
      Preserves ε z y ∧ (1-ε)*len z ≤ len y ∧ len y ≤ (1+ε)*len z)) := by
  let bank (q : Fin n × Fin n) := x q.1 - x q.2
  apply (many h bank (by simpa [Fintype.card_prod,pow_two] using hu)).trans
  refine avg_mono fun a => hit_mono fun ha i j => ?_
  have t := ha (i,j)
  simp only [bank,map_sub] at t
  exact ⟨t,t.distance he.le he₁.le⟩

variable {A : Type} [Fintype A] [Nonempty A] {Z : A → Rotation (Fin k)}
theorem fromProxy {v D : ℝ} (h : Proxy Z v) (hv : 0 < v) (he : 0 < ε)
    (he₁ : ε ≤ 1) (hk : 0 < k) (hd : k ≤ d) (hD : 0 ≤ D)
    (hc : ∀ a, (Z a).cost ≤ D*k*log (2*k)) :
    ∃ F : Draw d k, F.cost ((2*D+4)*d*log (2*k)) ∧
      F.pointwise ε (2 * exp (-(ε^2/(32*v)))) := by
  obtain ⟨m,hm,hm'⟩ := padding_size hk hd
  obtain ⟨e⟩ := can_embed (I:=Fin d) (J:=Fin m × Fin k) (by simpa using hm)
  have ho (w : Fin m → A) := (blocks_ops w hc).before (pad_ops e)
  let F : Draw d k := ⟨Fin m → A,inferInstance,inferInstance,fun w => (ho w).linear⟩
  refine ⟨F,fun w => (ho w).mono ?_,fun x => ?_⟩
  · simpa using padding_cost hD hk hm'
  refine le_trans (le_of_eq (avg_congr ?_)) (h.tail hv he he₁ (pad e x))
  intro w
  change hit (¬ Preserves ε x (blocks Z w (pad e x))) = _
  rw [preserves_iff,pad_en,not_not]

end Draw
end
end FastJL
