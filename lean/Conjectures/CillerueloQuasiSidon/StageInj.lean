import Conjectures.CillerueloQuasiSidon.StageCrs
import Conjectures.CillerueloQuasiSidon.StageCross
import Conjectures.CillerueloQuasiSidon.CrossBelow
import Mathlib.Tactic

/-!
# Injectivity of the sum at an ordinary boundary, for `Stage` records

The younger stage may be wider than the older one (`s.W ≤ t.W`), as at a change of the width.

`Stage.crs_inj_of` instantiates `cross_inj_layout` for the marks of two consecutive stages, on the
sum type of the two sets of marks: the older one of the layout of `exists_stage`, the younger one
described by `YoungerStage` (factor `F₂`, inserted digit). `Stage.crs_inj` is the ordinary boundary
(`F₂ = 1`), where both are of the layout of `exists_stage`. The stages share the plane prime, the
code modulus, the number of labels and the lower modulus; their labels lie in disjoint
classes `[c, c + n)` and `[c', c' + n)`, and `t.h = s.h + s.W`. The plane points of the younger
stage are transported along `t.P = s.P` by `castPt`.
-/

open Finset

namespace CillerueloQuasiSidon

/-- Transport of a plane point along an equality of the primes. -/
def castPt {a b : ℕ} (h : a = b) (x : ZMod a × ZMod a) : ZMod b × ZMod b := h ▸ x

lemma castPt_add_smul_dirZ {a b : ℕ} [Fact a.Prime] [Fact b.Prime] (h : a = b) (x : ZMod a × ZMod a) (r : ℕ) (d : ℕ → ℤ × ℤ)
    (l : ℕ) : castPt h (x + smul2 (r : ZMod a) (dirZ a d l)) =
      castPt h x + smul2 (r : ZMod b) (dirZ b d l) := by
  subst h; rfl

lemma lowerOf_castPt {a b : ℕ} (h : a = b) (rad : ℕ → ℕ) (T p : ℕ) (l : ZMod p)
    (x : ZMod a × ZMod a) (f : ℕ → ℕ) :
    lowerOf rad T p a l x f = lowerOf rad T p b l (castPt h x) f := by
  subst h; rfl

/-- The facts about the lower positions, directions and offsets-accuracy of a stage of the layout of
`exists_stage`, with plane prime `P`, code modulus `M`, directions `d` and label class starting at
`c`; nothing about its steps and shifts. -/
structure LayoutCore (p P M : ℕ) (d : ℕ → ℤ × ℤ) (c : ℕ) (s : Stage) : Prop where
  hP : s.P = P
  hM : s.M = M
  hS : s.S = 1
  hT : s.T = 3
  hU : s.U₂ = 16 * p ^ 2 * P ^ 2
  hrad : s.rad = simpleRad p P
  hdir : ∀ i, s.dir i = dirZ s.P d (c + i)
  hlab : ∀ i, s.labDig i = ptPack p (labelPt (((c + i : ℕ)) : ZMod p))
  hjL : s.jL = 0
  hjA : s.jA = 1
  hjS : s.jS = 2
  hsec : ∀ i, s.secDig i = 0
  hb : ∀ k, s.b k = 1
  hρ : s.ρ = stageDelta / (2 * M * 2 ^ s.W)

/-- A stage of the layout of `exists_stage` with its canonical steps: `LayoutCore` together with
`X0 = ⌊2^h / (32 p P)⌋`, the steps `stepFun` and the bound `X0²` on the shifts. -/
structure LayoutStage (p P M : ℕ) (d : ℕ → ℤ × ℤ) (c : ℕ) (s : Stage) : Prop
    extends LayoutCore p P M d c s where
  hX : s.X0 = 2 ^ s.h / (32 * p * P)
  hstep : s.step = stepFun s.n s.X0
  hstepP : ∀ i < s.n, (s.step i).Prime ∧ s.X0 < s.step i ∧ s.step i ≤ 4 * s.X0
  hshift : ∀ i < s.n, ∀ w, s.shift i w ≤ s.X0 ^ 2

/-- The facts used about the older stage of a change of stage: the common plane prime, code modulus
and directions, and its lower part as `lowerOf` with radices `rad`, `T` positions and further digits
`oth` (those of the positions `2 ≤ k < T`). -/
structure OlderStage (p P M : ℕ) (d : ℕ → ℤ × ℤ) (c : ℕ) (rad : ℕ → ℕ) (T : ℕ) (s : Stage)
    (oth : s.Mk → ℕ → ℕ) : Prop where
  hP : s.P = P
  hM : s.M = M
  hS : s.S = 1
  hdir : ∀ i, s.dir i = dirZ s.P d (c + i)
  hρ : s.ρ = stageDelta / (2 * M * 2 ^ s.W)
  hrad0 : rad 0 = 4 * p ^ 2
  hrad1 : rad 1 = 4 * P ^ 2
  hT : 2 ≤ T
  hoth : ∀ μ k, 2 ≤ k → k < T → 2 * oth μ k < rad k
  hlower : ∀ μ : s.Mk, s.Valid μ → s.lower μ =
    lowerOf rad T p s.P (((c + μ.1.1 : ℕ)) : ZMod p) (s.pt μ) (oth μ)
  hmk : ∀ (a a' : ℕ) (μ μ' : s.Mk), a < s.W → a' < s.W → μ ∈ s.marks a → μ' ∈ s.marks a' → μ.1.1 = μ'.1.1 →
    μ.1.2.2.val = μ'.1.2.2.val → μ.2.1 = μ'.2.1 → μ.2.2.1 = μ'.2.2.1 → μ.2.2.2.1 = μ'.2.2.2.1 →
    (∀ k, 2 ≤ k → k < T → oth μ k = oth μ' k) → μ = μ'

/-- The facts used about the younger stage of a change of stage: the common plane prime, code
modulus and directions, and its values in the form `newVal` with factor `F₂`, inserted digit `r`
and a lower part `lowerOf` with radices `rad`, `T` positions and further digits `oth`, below the
modulus `U`. -/
structure YoungerStage (p P M : ℕ) (d : ℕ → ℤ × ℤ) (c F₂ U : ℕ) (rad : ℕ → ℕ) (T : ℕ) (t : Stage)
    (r : t.Mk → ℕ) (oth : t.Mk → ℕ → ℕ) : Prop where
  hP : t.P = P
  hM : t.M = M
  hsec : ∀ ν ν' : t.Mk, t.Valid ν → t.Valid ν' → ν.1.1 = ν'.1.1 →
    (∀ k, 2 ≤ k → k < T → oth ν k = oth ν' k) → ν.1.2.1 = ν'.1.2.1
  hdir : ∀ i, t.dir i = dirZ t.P d (c + i)
  hρ : t.ρ = stageDelta / (2 * M * 2 ^ t.W)
  hU : U = ∏ k ∈ range T, rad k
  hoth : ∀ ν k, 2 ≤ k → k < T → 2 * oth ν k < rad k
  hval : ∀ ν : t.Mk, t.Valid ν → t.val ν = newVal U F₂ t.Aq (fun g => t.step (g - c))
    (fun g w => t.shift (g - c) w) (c + ν.1.1) ν.2.1 ν.2.2.1 (r ν)
    (lowerOf rad T p t.P (((c + ν.1.1 : ℕ)) : ZMod p) (t.pt ν) (oth ν))
  hmk : ∀ (a a' : ℕ) (ν ν' : t.Mk), a < t.W → a' < t.W → ν ∈ t.marks a → ν' ∈ t.marks a' → ν.1.1 = ν'.1.1 →
    ν.1.2.2.val = ν'.1.2.2.val → ν.2.1 = ν'.2.1 → ν.2.2.1 = ν'.2.2.1 → ν.2.2.2.1 = ν'.2.2.2.1 →
    r ν = r ν' → (∀ k, 2 ≤ k → k < T → oth ν k = oth ν' k) → ν = ν'

namespace Stage

/-- A mark of a stage with `S = 1` and `b = 1` is determined by its label, code input, word, index
and travel parameter. -/
lemma mk_ext {s : Stage} (hS : s.S = 1) (hb : ∀ k, s.b k = 1) {a a' : ℕ} {μ μ' : s.Mk}
    (hμ : μ ∈ s.marks a) (hμ' : μ' ∈ s.marks a') (h1 : μ.1.1 = μ'.1.1)
    (hz : μ.1.2.2.val = μ'.1.2.2.val) (hw : μ.2.1 = μ'.2.1) (hx : μ.2.2.1 = μ'.2.2.1)
    (hr : μ.2.2.2.1 = μ'.2.2.2.1) : μ = μ' := by
  rw [s.mem_marks] at hμ hμ'
  have hσ : μ.1.2.1 = μ'.1.2.1 := by have := hμ.2.1; have := hμ'.2.1; omega
  have hch : μ.2.2.2.2 = μ'.2.2.2.2 := by
    funext k
    have h1 := hμ.2.2.2.2.2 k
    have h2 := hμ'.2.2.2.2.2 k
    rw [hb] at h1 h2
    omega
  exact Prod.ext (Prod.ext h1 (Prod.ext hσ (Fin.ext hz))) (Prod.ext hw (Prod.ext hx
    (Prod.ext hr hch)))

/-- In a stage with `S = 1` all marks have the same secondary label. -/
lemma sec_eq_of_one {s : Stage} (hS : s.S = 1) {m m' : s.Mk} (hm : s.Valid m) (hm' : s.Valid m') :
    m.1.2.1 = m'.1.2.1 := by
  obtain ⟨a, -, h⟩ := hm
  obtain ⟨a', -, h'⟩ := hm'
  have := (s.mem_marks.1 h).2.1
  have := (s.mem_marks.1 h').2.1
  omega

/-- A stage of the layout of `exists_stage` as the older stage of a change of stage. -/
lemma _root_.CillerueloQuasiSidon.LayoutCore.older {p P M c : ℕ} {d : ℕ → ℤ × ℤ} {s : Stage}
    (h : LayoutCore p P M d c s) :
    OlderStage p P M d c (simpleRad p P) 2 s (fun _ _ => 0) where
  hP := h.hP
  hM := h.hM
  hS := h.hS
  hdir := h.hdir
  hρ := h.hρ
  hrad0 := by simp [simpleRad]
  hrad1 := by simp [simpleRad]
  hT := le_rfl
  hoth _ k h1 h2 := by omega
  hlower μ _ := by
    rw [lower_eq s p c h.hT h.hjL h.hjA h.hjS h.hsec h.hlab μ, h.hrad]
  hmk _ _ μ μ' _ _ hμ hμ' h1 h2 h3 h4 h5 _ := mk_ext h.hS h.hb hμ hμ' h1 h2 h3 h4 h5

/-- A stage of the layout of `exists_stage` as the younger stage of an ordinary boundary. -/
lemma _root_.CillerueloQuasiSidon.LayoutCore.younger {p P M c U : ℕ} {d : ℕ → ℤ × ℤ} {t : Stage}
    (h : LayoutCore p P M d c t) (hU : t.U₂ = U) :
    YoungerStage p P M d c 1 U (simpleRad p P) 2 t (fun _ => 0) (fun _ _ => 0) where
  hP := h.hP
  hM := h.hM
  hsec _ _ hν hν' _ _ := sec_eq_of_one h.hS hν hν'
  hdir := h.hdir
  hρ := h.hρ
  hU := by
    rw [← hU, h.hU]
    simp [simpleRad, Finset.prod_range_succ]; ring
  hoth _ k h1 h2 := by omega
  hval ν _ := by
    rw [val_eq_newVal t c ν, lower_eq t p c h.hT h.hjL h.hjA h.hjS h.hsec h.hlab ν, h.hrad, hU]
  hmk _ _ ν ν' _ _ hν hν' h1 h2 h3 h4 h5 _ _ := mk_ext h.hS h.hb hν hν' h1 h2 h3 h4 h5

/-- **Injectivity on the retained pairs of a change of stage for stages with the given
lower layouts.** The stages are described by `OlderStage` and `YoungerStage`, with common radices
`rad`, `T` lower positions and further digits `os`, `ot`, decoded by `hdec` once the labels are
known; the younger values are `newVal` with factor `F₂` and inserted digit `r`, and `S j` is the set
of inserted digits of its label `j`. The
boundary data `m, wordE, idxE, levE, τ` are those of `exists_shifts_tau`; `hoffs` and `hofft` are
the offset conjuncts of `exists_stage` towards the younger and the older class. -/
theorem crs_inj_of (s t : Stage) (p c c' : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) (d : ℕ → ℤ × ℤ)
    (F₂ : ℕ) (r : t.Mk → ℕ) (S : ℕ → Finset ℤ)
    (rad : ℕ → ℕ) (T : ℕ) (os : s.Mk → ℕ → ℕ) (ot : t.Mk → ℕ → ℕ)
    (hs : OlderStage p s.P s.M d c rad T s os) (ht : YoungerStage p s.P s.M d c' F₂ s.U₂ rad T t r ot)
    (hdec : ∀ (μ μ' : s.Mk) (ν ν' : t.Mk), s.Valid μ → s.Valid μ' → t.Valid ν → t.Valid ν' →
      μ.1.1 = μ'.1.1 → ν.1.1 = ν'.1.1 →
      (∀ k, 2 ≤ k → k < T → os μ k + ot ν k = os μ' k + ot ν' k) →
      ∀ k, 2 ≤ k → k < T → os μ k = os μ' k ∧ ot ν k = ot ν' k)
    (hW : s.W ≤ t.W) (hn : t.n = s.n)
    (hcp : c + s.n ≤ p) (hcp' : c' + s.n ≤ p)
    (hdisj : Disjoint (Set.Ico c (c + s.n)) (Set.Ico c' (c' + s.n)))
    (hdet : ∀ i < p, ∀ j < p, i ≠ j → det2 (dirZ s.P d i) (dirZ s.P d j) ≠ 0)
    (hQ : ∀ j < s.n, 0 < F₂ * t.step j)
    (hunit : ∀ i < s.n, ∀ j < s.n, IsUnit ((s.step i : ℕ) : ZMod (F₂ * t.step j)))
    (hsep : ∀ i < s.n, ∀ j < s.n,
      Separated (F₂ * t.step j) (s.step i) s.X0 (diffSet (diffSet (S j))))
    (hXQ : ∀ j < s.n, s.X0 ≤ F₂ * t.step j)
    (hS : ∀ j < s.n, ∀ u ∈ S j, 0 ≤ u ∧ u < F₂ * t.step j)
    (hr : ∀ ν : t.Mk, t.Valid ν → ((r ν : ℕ) : ℤ) ∈ S ν.1.1)
    (hbelow : ∀ (μ : s.Mk) (ν : t.Mk) (a b : ℕ), a < s.W → μ ∈ s.marks a → b < t.W →
      ν ∈ t.marks b →
      s.Aq * μ.2.1 + s.step μ.1.1 * μ.2.2.1 + s.shift μ.1.1 μ.2.1 + r ν +
        F₂ * (t.step ν.1.1 * ν.2.2.1 + t.shift ν.1.1 ν.2.1) < F₂ * t.Aq)
    (m : ℕ) (wordE idxE levE : ℕ → ℕ) (τ : ℕ → ℕ → ℕ → ℝ)
    (hlev : ∀ k < m, (s.W + 1) / 2 ≤ levE k ∧ levE k < s.W ∧ IsLevel (levE k) (wordE k))
    (hidx : ∀ k < m, idxE k < s.X0)
    (hdist : ∀ k < m, ∀ k' < m, wordE k = wordE k' → idxE k = idxE k' → k = k')
    (hcomp : ∀ l, (s.W + 1) / 2 ≤ l → l < s.W → ∀ w, IsLevel l w → ∀ x < s.X0,
      ∃ k < m, wordE k = w ∧ idxE k = x)
    (hτr : ∀ i < s.n, ∀ j < s.n, ∀ k < m, 1 / 4 ≤ τ i j k ∧ τ i j k ≤ 1 / 2)
    (hτsep : ∀ i < s.n, ∀ j < s.n, ∀ k < m, ∀ k' < m, k ≠ k' →
        (∃ u ∈ S j, ∃ u' ∈ S j,
          obs (F₂ * t.step j) (s.step i) (fun w => ((s.Aq * w : ℕ) : ℤ)) (s.shift i) (wordE k)
            (idxE k) u =
          obs (F₂ * t.step j) (s.step i) (fun w => ((s.Aq * w : ℕ) : ℤ)) (s.shift i) (wordE k')
            (idxE k') u') →
        1 / 10 ^ 8 * (1 / 2 : ℝ) ^ min (levE k) (levE k') < |τ i j k - τ i j k'|)
    (hoffs : ∀ i < s.n, ∀ j < s.n, ∀ k < m, ∀ (z : Fin s.Z),
      Near (((crd (s.dir i) (dirZ s.P d (c' + j)) (s.off i 0 (wordE k) (idxE k) z)).1.val : ℝ) / s.P -
        (((z.val : ℕ) : ℝ) + τ i j k) / s.M) s.ρ ∧
      Near (((crd (s.dir i) (dirZ s.P d (c' + j)) (s.off i 0 (wordE k) (idxE k) z)).2.val : ℝ) /
        s.P) s.ρ)
    (hofft : ∀ j < t.n, ∀ σ < t.S, ∀ i < s.n, ∀ w x (z : Fin t.Z),
      Near (((crd (dirZ t.P d (c + i)) (t.dir j) (t.off j σ w x z)).1.val : ℝ) / t.P) t.ρ ∧
      Near (((crd (dirZ t.P d (c + i)) (t.dir j) (t.off j σ w x z)).2.val : ℝ) / t.P -
        ((z.val : ℕ) : ℝ) / t.M) t.ρ)
    {μ μ' : s.Mk} {ν ν' : t.Mk} (hc : Crs s t μ ν) (hc' : Crs s t μ' ν')
    (hsum : s.val μ + t.val ν = s.val μ' + t.val ν') : μ = μ' ∧ ν = ν' := by
  classical
  have : NeZero s.M := ⟨s.hM.ne'⟩
  -- the enumeration of the old inputs
  set ordOf : ℕ → ℕ → ℕ := fun w x =>
    if h : ∃ k, k < m ∧ wordE k = w ∧ idxE k = x then h.choose else 0 with hordOf
  have hord_spec : ∀ a (μ : s.Mk), (s.W + 1) / 2 ≤ a → a < s.W → μ ∈ s.marks a →
      ordOf μ.2.1 μ.2.2.1 < m ∧ wordE (ordOf μ.2.1 μ.2.2.1) = μ.2.1 ∧
        idxE (ordOf μ.2.1 μ.2.2.1) = μ.2.2.1 ∧ levE (ordOf μ.2.1 μ.2.2.1) = a := by
    intro a μ ha1 ha2 hμ
    rw [s.mem_marks] at hμ
    obtain ⟨k, hk, e1, e2⟩ := hcomp a ha1 ha2 _ hμ.2.2.1 _ hμ.2.2.2.1
    have hex : ∃ k, k < m ∧ wordE k = μ.2.1 ∧ idxE k = μ.2.2.1 := ⟨k, hk, e1, e2⟩
    have e : ordOf μ.2.1 μ.2.2.1 = hex.choose := by simp only [hordOf, hex, dite_true]
    obtain ⟨q1, q2, q3⟩ := hex.choose_spec
    rw [e]
    refine ⟨q1, q2, q3, ?_⟩
    have := (hlev _ q1).2.2
    rw [q2] at this
    exact isLevel_unique this hμ.2.2.1
  have htP : t.P = s.P := ht.hP
  set oth : s.Mk ⊕ t.Mk → ℕ → ℕ := Sum.elim os ot with hothd
  set rr : s.Mk ⊕ t.Mk → ℕ := Sum.elim (fun _ => 0) r with hrr
  -- the data of `cross_inj_layout` on the sum type
  set lab : s.Mk ⊕ t.Mk → ℕ := Sum.elim (fun μ => c + μ.1.1) (fun ν => c' + ν.1.1) with hlab
  set ord : s.Mk ⊕ t.Mk → ℕ := Sum.elim (fun μ => ordOf μ.2.1 μ.2.2.1) (fun _ => 0) with hord
  set word : s.Mk ⊕ t.Mk → ℕ := Sum.elim (fun _ => 0) (fun ν => ν.2.1) with hword
  set idx : s.Mk ⊕ t.Mk → ℕ := Sum.elim (fun _ => 0) (fun ν => ν.2.2.1) with hidxd
  set trav : s.Mk ⊕ t.Mk → ℕ := Sum.elim (fun μ => μ.2.2.2.1) (fun ν => ν.2.2.2.1) with htrav
  set zc : s.Mk ⊕ t.Mk → ZMod s.M := Sum.elim (fun μ => ((μ.1.2.2.val : ℕ) : ZMod s.M))
    (fun ν => ((ν.1.2.2.val : ℕ) : ZMod s.M)) with hzc
  set off : s.Mk ⊕ t.Mk → ZMod s.P × ZMod s.P := Sum.elim
    (fun μ => s.off μ.1.1 μ.1.2.1 μ.2.1 μ.2.2.1 μ.1.2.2)
    (fun ν => castPt htP (t.off ν.1.1 ν.1.2.1 ν.2.1 ν.2.2.1 ν.1.2.2)) with hoff
  set R : s.Mk ⊕ t.Mk → s.Mk ⊕ t.Mk → Prop := fun x y =>
    ∃ μ ν, x = Sum.inl μ ∧ y = Sum.inr ν ∧ Crs s t μ ν with hR
  -- basic facts on a retained pair
  have facts : ∀ (μ : s.Mk) (ν : t.Mk), Crs s t μ ν →
      ∃ a b, (s.W + 1) / 2 ≤ a ∧ a < s.W ∧ μ ∈ s.marks a ∧ b < t.W ∧ ν ∈ t.marks b ∧
        μ.1.1 < s.n ∧ ν.1.1 < s.n ∧ μ.1.2.1 = 0 ∧ ν.1.2.1 < t.S := by
    rintro μ ν ⟨⟨a, h1, h2, h3⟩, b, hb, h4⟩
    have q1 := (s.mem_marks.1 h3)
    have q2 := (t.mem_marks.1 h4)
    refine ⟨a, b, h1, h2, h3, hb, h4, q1.1, hn ▸ q2.1, ?_, ?_⟩
    · have := q1.2.1; rw [hs.hS] at this; omega
    · exact q2.2.1
  have hzval : ∀ z : ℕ, z < s.Z → ((z : ℕ) : ZMod s.M).val = z := fun z hz =>
    ZMod.val_natCast_of_lt (lt_of_lt_of_le hz s.hZM)
  have hzinj : ∀ z z' : ℕ, z < s.M → z' < s.M → (z : ZMod s.M) = z' → z = z' := by
    intro z z' h1 h2 h
    have := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at this
  have hzt : ∀ z : Fin t.Z, z.val < s.M := fun z => by
    have := lt_of_lt_of_le z.isLt t.hZM
    rwa [ht.hM] at this
  have hzs : ∀ z : Fin s.Z, z.val < s.M := fun z => lt_of_lt_of_le z.isLt s.hZM
  have hD : 0 < 32 * p * s.P := by
    have h1 : 0 < p := by omega
    have h2 := s.hP.pos
    positivity
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have hδ0 : (0 : ℝ) ≤ stageDelta := Stage.delta_bounds.1
  have hρ0 : 0 ≤ s.ρ := by
    rw [hs.hρ]; exact div_nonneg hδ0 (by positivity)
  have hρW : 4 * (s.M : ℝ) * s.ρ ≤ 2 * stageDelta / 2 ^ s.W := by
    have hM : (0 : ℝ) < s.M := by exact_mod_cast s.hM
    rw [hs.hρ]
    apply le_of_eq
    field_simp
    ring
  have key := cross_inj_layout (κ := s.Mk ⊕ t.Mk) (P := s.P) (M := s.M) (W := s.W) (p := p)
    s.ρ (2 * stageDelta) hρ0 (by linarith) (by unfold stageDelta; norm_num) hρW
    s.U₂ s.Aq t.Aq F₂ s.X0 s.X0 m T oth (fun g => s.step (g - c)) (fun g => t.step (g - c'))
    (fun g w => s.shift (g - c) w) (fun g w => t.shift (g - c') w) (fun g => S (g - c'))
    wordE idxE levE (fun g g' k => τ (g - c) (g' - c') k) le_rfl hidx
    (fun k hk => (hlev k hk).2.1) hdist lab ord word idx rr trav zc off R
  have key2 := key ?hord ?hτr ?hQ ?hunit ?hsep ?hXQ ?hS ?hτsep ?hr ?hbelow d rad hs.hrad0 hs.hrad1
    hs.hT ?hoth ?hdec ht.hU h2ne (Set.Ico c (c + s.n)) (Set.Ico c' (c' + s.n)) hdisj ?hlt ?hcl ?hdet ?htrav ?hoffC
    ?hoffO ?hoffN ?hmkO ?hmkN
    (μ := Sum.inl μ) (ν := Sum.inr ν) (μ' := Sum.inl μ') (ν' := Sum.inr ν')
    ⟨μ, ν, rfl, rfl, hc⟩ ⟨μ', ν', rfl, rfl, hc'⟩ ?hsum
  · exact ⟨Sum.inl_injective key2.1, Sum.inr_injective key2.2⟩
  case hord =>
    rintro _ _ ⟨μ, ν, rfl, rfl, h⟩
    obtain ⟨a, b, h1, h2, h3, -⟩ := facts μ ν h
    exact (hord_spec a μ h1 h2 h3).1
  case hτr =>
    rintro _ _ ⟨μ, ν, rfl, rfl, h⟩
    obtain ⟨a, b, h1, h2, h3, -, -, hi, hj, -⟩ := facts μ ν h
    simp only [hlab, hord, Sum.elim_inl, Sum.elim_inr, Nat.add_sub_cancel_left]
    exact hτr _ hi _ hj _ (hord_spec a μ h1 h2 h3).1
  case hQ =>
    rintro _ _ ⟨μ, ν, rfl, rfl, h⟩
    obtain ⟨a, b, -, -, -, -, -, hi, hj, -⟩ := facts μ ν h
    have e1 : lab (Sum.inl μ) - c = μ.1.1 := Nat.add_sub_cancel_left _ _
    have e2 : lab (Sum.inr ν) - c' = ν.1.1 := Nat.add_sub_cancel_left _ _
    rw [e2]
    exact hQ _ hj
  case hunit =>
    rintro _ _ ⟨μ, ν, rfl, rfl, h⟩
    obtain ⟨a, b, -, -, -, -, -, hi, hj, -⟩ := facts μ ν h
    have e1 : lab (Sum.inl μ) - c = μ.1.1 := Nat.add_sub_cancel_left _ _
    have e2 : lab (Sum.inr ν) - c' = ν.1.1 := Nat.add_sub_cancel_left _ _
    rw [e1, e2]
    exact hunit _ hi _ hj
  case hsep =>
    rintro _ _ ⟨μ, ν, rfl, rfl, h⟩
    obtain ⟨a, b, -, -, -, -, -, hi, hj, -⟩ := facts μ ν h
    have e1 : lab (Sum.inl μ) - c = μ.1.1 := Nat.add_sub_cancel_left _ _
    have e2 : lab (Sum.inr ν) - c' = ν.1.1 := Nat.add_sub_cancel_left _ _
    rw [e1, e2]
    exact hsep _ hi _ hj
  case hXQ =>
    rintro _ _ ⟨μ, ν, rfl, rfl, h⟩
    obtain ⟨a, b, -, -, -, -, -, hi, hj, -⟩ := facts μ ν h
    have e1 : lab (Sum.inl μ) - c = μ.1.1 := Nat.add_sub_cancel_left _ _
    have e2 : lab (Sum.inr ν) - c' = ν.1.1 := Nat.add_sub_cancel_left _ _
    rw [e2]
    exact hXQ _ hj
  case hS =>
    rintro _ _ ⟨μ, ν, rfl, rfl, h⟩ u hu
    obtain ⟨a, b, -, -, -, -, -, -, hj, -⟩ := facts μ ν h
    have e2 : lab (Sum.inr ν) - c' = ν.1.1 := Nat.add_sub_cancel_left _ _
    rw [e2] at hu ⊢
    exact hS _ hj u hu
  case hτsep =>
    rintro _ _ ⟨μ, ν, rfl, rfl, h⟩ k hk k' hk' hne hobs
    obtain ⟨a, b, -, -, -, -, -, hi, hj, -⟩ := facts μ ν h
    have e1 : lab (Sum.inl μ) - c = μ.1.1 := Nat.add_sub_cancel_left _ _
    have e2 : lab (Sum.inr ν) - c' = ν.1.1 := Nat.add_sub_cancel_left _ _
    rw [e1, e2] at hobs ⊢
    exact hτsep _ hi _ hj k hk k' hk' hne hobs
  case hr =>
    rintro _ _ ⟨μ, ν, rfl, rfl, h⟩
    have e2 : lab (Sum.inr ν) - c' = ν.1.1 := Nat.add_sub_cancel_left _ _
    rw [e2]
    exact hr ν h.2
  case hbelow =>
    rintro _ _ ⟨μ, ν, rfl, rfl, h⟩
    obtain ⟨a, b, h1, h2, h3, hb, h4, -⟩ := facts μ ν h
    obtain ⟨-, k2, k3, -⟩ := hord_spec a μ h1 h2 h3
    have e1 : lab (Sum.inl μ) - c = μ.1.1 := Nat.add_sub_cancel_left _ _
    have e2 : lab (Sum.inr ν) - c' = ν.1.1 := Nat.add_sub_cancel_left _ _
    have o1 : ord (Sum.inl μ) = ordOf μ.2.1 μ.2.2.1 := rfl
    rw [e1, e2, o1, k2, k3]
    exact hbelow μ ν a b h2 h3 hb h4
  case hoth =>
    rintro (μ | ν) k h1 h2
    · exact hs.hoth μ k h1 h2
    · exact ht.hoth ν k h1 h2
  case hdec =>
    rintro _ _ _ _ ⟨μ, ν, rfl, rfl, h⟩ ⟨μ', ν', rfl, rfl, h'⟩ e1 e2 hsums k h1 h2
    obtain ⟨a, b, -, ha, hμ, hb, hν, -⟩ := facts μ ν h
    obtain ⟨a', b', -, ha', hμ', hb', hν', -⟩ := facts μ' ν' h'
    simp only [hlab, Sum.elim_inl, Sum.elim_inr] at e1 e2
    exact hdec μ μ' ν ν' ⟨a, ha, hμ⟩ ⟨a', ha', hμ'⟩ ⟨b, hb, hν⟩ ⟨b', hb', hν'⟩ (by omega)
      (by omega) hsums k h1 h2
  case hlt =>
    rintro l (hl | hl) <;> simp only [Set.mem_Ico] at hl <;> omega
  case hcl =>
    rintro _ _ ⟨μ, ν, rfl, rfl, h⟩
    obtain ⟨a, b, -, -, -, -, -, hi, hj, -⟩ := facts μ ν h
    simp only [hlab, Sum.elim_inl, Sum.elim_inr, Set.mem_Ico]
    omega
  case hdet =>
    rintro _ _ ⟨μ, ν, rfl, rfl, h⟩
    obtain ⟨a, b, -, -, -, -, -, hi, hj, -⟩ := facts μ ν h
    simp only [hlab, Sum.elim_inl, Sum.elim_inr]
    refine hdet _ (by omega) _ (by omega) fun e => ?_
    exact Set.disjoint_left.1 hdisj (show c + μ.1.1 ∈ Set.Ico c (c + s.n) from ⟨by omega, by omega⟩)
      (show c + μ.1.1 ∈ Set.Ico c' (c' + s.n) from ⟨by omega, by omega⟩)
  case htrav =>
    rintro _ _ ⟨μ, ν, rfl, rfl, h⟩
    obtain ⟨a, b, h1, h2, h3, hb, h4, -⟩ := facts μ ν h
    obtain ⟨-, -, -, k4⟩ := hord_spec a μ h1 h2 h3
    simp only [htrav, hord, Sum.elim_inl, Sum.elim_inr]
    have hP : (0 : ℝ) ≤ s.P := Nat.cast_nonneg _
    constructor
    · rw [k4]
      have := s.trav_bound h2 (s.mem_marks.1 h3).2.2.2.2.1
      nlinarith
    · have := t.trav_bound hb (t.mem_marks.1 h4).2.2.2.2.1
      rw [ht.hM, ht.hP] at this
      have h1 : (ν.2.2.2.1 : ℝ) * s.M ≤ (ν.2.2.2.1 : ℝ) * s.M * 2 ^ b :=
        le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
      nlinarith
  case hoffC =>
    rintro _ _ ⟨μ, ν, rfl, rfl, h⟩
    obtain ⟨a, b, h1, h2, h3, hb, h4, hi, hj, hσ, hσ'⟩ := facts μ ν h
    obtain ⟨k1, k2, k3, -⟩ := hord_spec a μ h1 h2 h3
    simp only [hlab, hord, hoff, hzc, Sum.elim_inl, Sum.elim_inr, Nat.add_sub_cancel_left]
    have A := hoffs _ hi _ hj _ k1 μ.1.2.2
    rw [k2, k3, hs.hdir] at A
    have B := hofft ν.1.1 (hn.symm ▸ hj) ν.1.2.1 hσ' μ.1.1 hi ν.2.1 ν.2.2.1 ν.1.2.2
    have hρt : t.ρ ≤ s.ρ := by
      rw [ht.hρ, hs.hρ]
      have : (0 : ℝ) < s.M := by exact_mod_cast s.hM
      exact div_le_div_of_nonneg_left Stage.delta_bounds.1 (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hW) (by positivity))
    rw [ht.hdir, ht.hM] at B
    have cast : ∀ {q : ℕ} [Fact q.Prime] (e : q = s.P) (x : ZMod q × ZMod q) (l l' : ℕ),
        ((crd (dirZ s.P d l) (dirZ s.P d l') (castPt e x)).1.val : ℝ) =
          ((crd (dirZ q d l) (dirZ q d l') x).1.val : ℝ) ∧
        ((crd (dirZ s.P d l) (dirZ s.P d l') (castPt e x)).2.val : ℝ) =
          ((crd (dirZ q d l) (dirZ q d l') x).2.val : ℝ) := by
      intro q _ e x l l'
      subst e
      exact ⟨rfl, rfl⟩
    have C := cast htP (t.off ν.1.1 ν.1.2.1 ν.2.1 ν.2.2.1 ν.1.2.2) (c + μ.1.1) (c' + ν.1.1)
    rw [hσ, hzval _ μ.1.2.2.isLt,
      ZMod.val_natCast_of_lt (hzt ν.1.2.2), C.1, C.2]
    rw [show (s.P : ℝ) = (t.P : ℝ) by rw [htP]] at A ⊢
    exact ⟨A.1, A.2, B.1.mono hρt, B.2.mono hρt⟩
  case hoffO =>
    rintro _ _ _ _ ⟨μ, ν, rfl, rfl, h⟩ ⟨μ', ν', rfl, rfl, h'⟩ e1 e2 e3 -
    obtain ⟨a, b, h1, h2, h3, -, -, -, -, hσ, -⟩ := facts μ ν h
    obtain ⟨a', b', h1', h2', h3', -, -, -, -, hσ', -⟩ := facts μ' ν' h'
    obtain ⟨-, k2, k3, -⟩ := hord_spec a μ h1 h2 h3
    obtain ⟨-, k2', k3', -⟩ := hord_spec a' μ' h1' h2' h3'
    simp only [hlab, hord, hzc, Sum.elim_inl] at e1 e2 e3
    have hi : μ.1.1 = μ'.1.1 := by omega
    have hw : μ.2.1 = μ'.2.1 := by rw [← k2, ← k2', e2]
    have hx : μ.2.2.1 = μ'.2.2.1 := by rw [← k3, ← k3', e2]
    have hz : μ.1.2.2 = μ'.1.2.2 := Fin.ext (hzinj _ _ (hzs _) (hzs _) e3)
    simp only [hoff, Sum.elim_inl]
    rw [hi, hσ, hσ', hw, hx, hz]
  case hoffN =>
    rintro _ _ _ _ ⟨μ, ν, rfl, rfl, h⟩ ⟨μ', ν', rfl, rfl, h'⟩ e1 e2 e3 - e5 eo
    simp only [hlab, hword, hidxd, hzc, Sum.elim_inr] at e1 e2 e3 e5
    have hi : ν.1.1 = ν'.1.1 := by omega
    have hz : ν.1.2.2 = ν'.1.2.2 := Fin.ext (hzinj _ _ (hzt _) (hzt _) e5)
    have hσ : ν.1.2.1 = ν'.1.2.1 := ht.hsec ν ν' h.2 h'.2 hi eo
    simp only [hoff, Sum.elim_inr]
    rw [hi, hσ, e2, e3, hz]
  case hmkO =>
    rintro _ _ _ _ ⟨μ, ν, rfl, rfl, h⟩ ⟨μ', ν', rfl, rfl, h'⟩ e1 e2 e3 e4 eo
    obtain ⟨a, b, h1, h2, h3, -⟩ := facts μ ν h
    obtain ⟨a', b', h1', h2', h3', -⟩ := facts μ' ν' h'
    obtain ⟨-, k2, k3, -⟩ := hord_spec a μ h1 h2 h3
    obtain ⟨-, k2', k3', -⟩ := hord_spec a' μ' h1' h2' h3'
    simp only [hlab, hord, hzc, htrav, Sum.elim_inl] at e1 e2 e3 e4
    exact congrArg Sum.inl (hs.hmk a a' μ μ' h2 h2' h3 h3' (by omega) (hzinj _ _ (hzs _) (hzs _) e3)
      (by rw [← k2, ← k2', e2]) (by rw [← k3, ← k3', e2]) e4 eo)
  case hmkN =>
    rintro _ _ _ _ ⟨μ, ν, rfl, rfl, h⟩ ⟨μ', ν', rfl, rfl, h'⟩ e1 e2 e3 e4 e5 e6 eo
    obtain ⟨a, b, -, -, -, hb, h4, -⟩ := facts μ ν h
    obtain ⟨a', b', -, -, -, hb', h4', -⟩ := facts μ' ν' h'
    simp only [hlab, hword, hidxd, hrr, hzc, htrav, Sum.elim_inr] at e1 e2 e3 e4 e5 e6
    exact congrArg Sum.inr (ht.hmk b b' ν ν' hb hb' h4 h4' (by omega)
      (hzinj _ _ (hzt _) (hzt _) e5) e2 e3 e6 e4 eo)
  case hsum =>
    obtain ⟨a, b, h1, h2, h3, hbb, h4, -⟩ := facts μ ν hc
    obtain ⟨a', b', h1', h2', h3', hbb', h4', -⟩ := facts μ' ν' hc'
    have old : ∀ (μ : s.Mk) a, (s.W + 1) / 2 ≤ a → a < s.W → μ ∈ s.marks a →
        oldVal s.U₂ s.Aq (fun g => s.step (g - c)) (fun g w => s.shift (g - c) w)
          (c + μ.1.1) (wordE (ordOf μ.2.1 μ.2.2.1)) (idxE (ordOf μ.2.1 μ.2.2.1))
          (lowerOf rad T p s.P (((c + μ.1.1 : ℕ)) : ZMod p)
            (s.off μ.1.1 μ.1.2.1 μ.2.1 μ.2.2.1 μ.1.2.2 +
              smul2 (μ.2.2.2.1 : ZMod s.P) (dirZ s.P d (c + μ.1.1))) (os μ)) = s.val μ := by
      intro μ a h1 h2 h3
      obtain ⟨-, k2, k3, -⟩ := hord_spec a μ h1 h2 h3
      rw [k2, k3, val_eq_oldVal s c μ, hs.hlower μ ⟨a, h2, h3⟩]
      unfold pt
      rw [hs.hdir]
    have new : ∀ ν : t.Mk, t.Valid ν →
        newVal s.U₂ F₂ t.Aq (fun g => t.step (g - c')) (fun g w => t.shift (g - c') w)
          (c' + ν.1.1) ν.2.1 ν.2.2.1 (r ν)
          (lowerOf rad T p s.P (((c' + ν.1.1 : ℕ)) : ZMod p)
            (castPt htP (t.off ν.1.1 ν.1.2.1 ν.2.1 ν.2.2.1 ν.1.2.2) +
              smul2 (ν.2.2.2.1 : ZMod s.P) (dirZ s.P d (c' + ν.1.1))) (ot ν)) = t.val ν := by
      intro ν hν
      rw [ht.hval ν hν, lowerOf_castPt htP]
      unfold pt
      rw [ht.hdir, castPt_add_smul_dirZ htP]
    simp only [hlab, hord, hword, hidxd, hrr, htrav, hoff, hothd, Sum.elim_inl, Sum.elim_inr]
    rw [old μ a h1 h2 h3, old μ' a' h1' h2' h3', new ν ⟨b, hbb, h4⟩, new ν' ⟨b', hbb', h4'⟩]
    exact hsum

/-- **Injectivity on the retained pairs of an ordinary boundary with prime steps** (`F₂ = 1`, no
inserted digit), for any common lower layout. `X1` bounds the younger indices and shifts: the
younger steps are primes in `(X1, 4 X1]`, and `D` is such that `64 U₂ ≤ D²` and `X1 D ≤ 2^{h+W}`. -/
theorem crs_inj_prime (s t : Stage) (p c c' : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) (d : ℕ → ℤ × ℤ)
    (rad : ℕ → ℕ) (T : ℕ) (os : s.Mk → ℕ → ℕ) (ot : t.Mk → ℕ → ℕ)
    (hs : OlderStage p s.P s.M d c rad T s os)
    (ht : YoungerStage p s.P s.M d c' 1 s.U₂ rad T t (fun _ => 0) ot)
    (hdec : ∀ (μ μ' : s.Mk) (ν ν' : t.Mk), s.Valid μ → s.Valid μ' → t.Valid ν → t.Valid ν' →
      μ.1.1 = μ'.1.1 → ν.1.1 = ν'.1.1 →
      (∀ k, 2 ≤ k → k < T → os μ k + ot ν k = os μ' k + ot ν' k) →
      ∀ k, 2 ≤ k → k < T → os μ k = os μ' k ∧ ot ν k = ot ν' k)
    (hW : t.W = s.W) (hn : t.n = s.n)
    (hcp : c + s.n ≤ p) (hcp' : c' + s.n ≤ p)
    (hdisj : Disjoint (Set.Ico c (c + s.n)) (Set.Ico c' (c' + s.n)))
    (hdet : ∀ i < p, ∀ j < p, i ≠ j → det2 (dirZ s.P d i) (dirZ s.P d j) ≠ 0)
    (Xs : ℕ) (hXs : s.X0 ≤ Xs)
    (D X1 : ℕ) (hDD : 64 * s.U₂ ≤ D * D) (hBq : 4 ^ (s.h + s.W) ≤ s.U₂ * t.Aq)
    (hX1 : X1 * D ≤ 2 ^ (s.h + s.W)) (hgap : 4 * Xs < X1)
    (hst : ∀ i < s.n, 0 < s.step i ∧ s.step i ≤ 4 * Xs)
    (hst' : ∀ j < s.n, (t.step j).Prime ∧ X1 < t.step j ∧ t.step j ≤ 4 * X1)
    (hsh : ∀ i < s.n, ∀ w, s.shift i w ≤ s.X0 ^ 2)
    (hsh' : ∀ j < s.n, ∀ w, t.shift j w ≤ X1 ^ 2) (hXt : t.X0 ≤ X1)
    (m : ℕ) (wordE idxE levE : ℕ → ℕ) (τ : ℕ → ℕ → ℕ → ℝ)
    (hlev : ∀ k < m, (s.W + 1) / 2 ≤ levE k ∧ levE k < s.W ∧ IsLevel (levE k) (wordE k))
    (hidx : ∀ k < m, idxE k < s.X0)
    (hdist : ∀ k < m, ∀ k' < m, wordE k = wordE k' → idxE k = idxE k' → k = k')
    (hcomp : ∀ l, (s.W + 1) / 2 ≤ l → l < s.W → ∀ w, IsLevel l w → ∀ x < s.X0,
      ∃ k < m, wordE k = w ∧ idxE k = x)
    (hτr : ∀ i < s.n, ∀ j < s.n, ∀ k < m, 1 / 4 ≤ τ i j k ∧ τ i j k ≤ 1 / 2)
    (hτsep : ∀ i < s.n, ∀ j < s.n, ∀ k < m, ∀ k' < m, k ≠ k' →
        (∃ u ∈ ({0} : Finset ℤ), ∃ u' ∈ ({0} : Finset ℤ),
          obs (1 * t.step j) (s.step i) (fun w => ((s.Aq * w : ℕ) : ℤ)) (s.shift i) (wordE k)
            (idxE k) u =
          obs (1 * t.step j) (s.step i) (fun w => ((s.Aq * w : ℕ) : ℤ)) (s.shift i) (wordE k')
            (idxE k') u') →
        1 / 10 ^ 8 * (1 / 2 : ℝ) ^ min (levE k) (levE k') < |τ i j k - τ i j k'|)
    (hoffs : ∀ i < s.n, ∀ j < s.n, ∀ k < m, ∀ (z : Fin s.Z),
      Near (((crd (s.dir i) (dirZ s.P d (c' + j)) (s.off i 0 (wordE k) (idxE k) z)).1.val : ℝ) / s.P -
        (((z.val : ℕ) : ℝ) + τ i j k) / s.M) s.ρ ∧
      Near (((crd (s.dir i) (dirZ s.P d (c' + j)) (s.off i 0 (wordE k) (idxE k) z)).2.val : ℝ) /
        s.P) s.ρ)
    (hofft : ∀ j < t.n, ∀ σ < t.S, ∀ i < s.n, ∀ w x (z : Fin t.Z),
      Near (((crd (dirZ t.P d (c + i)) (t.dir j) (t.off j σ w x z)).1.val : ℝ) / t.P) t.ρ ∧
      Near (((crd (dirZ t.P d (c + i)) (t.dir j) (t.off j σ w x z)).2.val : ℝ) / t.P -
        ((z.val : ℕ) : ℝ) / t.M) t.ρ)
    {μ μ' : s.Mk} {ν ν' : t.Mk} (hc : Crs s t μ ν) (hc' : Crs s t μ' ν')
    (hsum : s.val μ + t.val ν = s.val μ' + t.val ν') : μ = μ' ∧ ν = ν' := by
  have hX : s.X0 ≤ X1 := by omega
  refine crs_inj_of s t p c c' hp3 d 1 (fun _ => 0) (fun _ => {0}) rad T os ot hs ht hdec
    hW.ge hn hcp hcp' hdisj hdet ?_ ?_ ?_ ?_ ?_ ?_ ?_
    m wordE idxE levE τ hlev hidx hdist hcomp hτr hτsep hoffs hofft hc hc' hsum
  · intro j hj
    rw [one_mul]
    exact (hst' j hj).1.pos
  · intro i hi j hj
    have q1 := hst i hi
    have q2 := hst' j hj
    rw [one_mul, ZMod.isUnit_iff_coprime]
    refine Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd q2.1).2 fun hdvd => ?_)
    have := Nat.le_of_dvd q1.1 hdvd
    omega
  · intro i _ j _ e he hne
    rw [diffSet_singleton_zero, diffSet_singleton_zero, Finset.mem_singleton] at he
    subst he
    exact absurd Int.cast_zero hne
  · intro j hj
    have := hst' j hj
    rw [one_mul]
    omega
  · intro j hj u hu
    rw [Finset.mem_singleton] at hu
    subst hu
    have := (hst' j hj).1.pos
    exact ⟨le_rfl, by omega⟩
  · intro ν _
    simp
  · intro μ ν a b ha hμ _ hν
    have q := s.mem_marks.1 hμ
    have q' := t.mem_marks.1 hν
    have hi : μ.1.1 < s.n := q.1
    have hj : ν.1.1 < s.n := hn ▸ q'.1
    have hy : ν.2.2.1 < t.X0 := q'.2.2.2.1
    have hy' : ν.2.2.1 < X1 := lt_of_lt_of_le hy hXt
    exact below_arith_gen s.U₂ s.Aq t.Aq D s.h s.W s.X0 Xs X1 a _ _ _ _ _ _ _ hDD
      s.hAq_le hBq hX1 hXs (by omega) ha q.2.2.1.2 (hst _ hi).2 q.2.2.2.1
      (by rw [← sq]; exact hsh _ hi _) (hst' _ hj).2.2 hy'
      (by rw [← sq]; exact hsh' _ hj _)

/-- **Injectivity on the retained pairs of an ordinary boundary** (`F₂ = 1`, no inserted digit).
The boundary data `m, wordE, idxE, levE, τ` are those of `exists_boundary_data`; `hoffs` and `hofft`
are the offset conjuncts of `exists_stage` towards the younger and the older class. -/
theorem crs_inj (s t : Stage) (p c c' : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) (d : ℕ → ℤ × ℤ)
    (hs : LayoutStage p s.P s.M d c s) (ht : LayoutStage p s.P s.M d c' t)
    (hW : t.W = s.W) (hn : t.n = s.n) (hh : t.h = s.h + s.W)
    (hcp : c + s.n ≤ p) (hcp' : c' + s.n ≤ p)
    (hdisj : Disjoint (Set.Ico c (c + s.n)) (Set.Ico c' (c' + s.n)))
    (hdet : ∀ i < p, ∀ j < p, i ≠ j → det2 (dirZ s.P d i) (dirZ s.P d j) ≠ 0)
    (hgap : 4 * s.X0 < t.X0)
    (m : ℕ) (wordE idxE levE : ℕ → ℕ) (τ : ℕ → ℕ → ℕ → ℝ)
    (hlev : ∀ k < m, (s.W + 1) / 2 ≤ levE k ∧ levE k < s.W ∧ IsLevel (levE k) (wordE k))
    (hidx : ∀ k < m, idxE k < s.X0)
    (hdist : ∀ k < m, ∀ k' < m, wordE k = wordE k' → idxE k = idxE k' → k = k')
    (hcomp : ∀ l, (s.W + 1) / 2 ≤ l → l < s.W → ∀ w, IsLevel l w → ∀ x < s.X0,
      ∃ k < m, wordE k = w ∧ idxE k = x)
    (hτr : ∀ i < s.n, ∀ j < s.n, ∀ k < m, 1 / 4 ≤ τ i j k ∧ τ i j k ≤ 1 / 2)
    (hτsep : ∀ i < s.n, ∀ j < s.n, ∀ k < m, ∀ k' < m, k ≠ k' →
        (∃ u ∈ ({0} : Finset ℤ), ∃ u' ∈ ({0} : Finset ℤ),
          obs (1 * t.step j) (s.step i) (fun w => ((s.Aq * w : ℕ) : ℤ)) (s.shift i) (wordE k)
            (idxE k) u =
          obs (1 * t.step j) (s.step i) (fun w => ((s.Aq * w : ℕ) : ℤ)) (s.shift i) (wordE k')
            (idxE k') u') →
        1 / 10 ^ 8 * (1 / 2 : ℝ) ^ min (levE k) (levE k') < |τ i j k - τ i j k'|)
    (hoffs : ∀ i < s.n, ∀ j < s.n, ∀ k < m, ∀ (z : Fin s.Z),
      Near (((crd (s.dir i) (dirZ s.P d (c' + j)) (s.off i 0 (wordE k) (idxE k) z)).1.val : ℝ) / s.P -
        (((z.val : ℕ) : ℝ) + τ i j k) / s.M) s.ρ ∧
      Near (((crd (s.dir i) (dirZ s.P d (c' + j)) (s.off i 0 (wordE k) (idxE k) z)).2.val : ℝ) /
        s.P) s.ρ)
    (hofft : ∀ j < t.n, ∀ i < s.n, ∀ w x (z : Fin t.Z),
      Near (((crd (dirZ t.P d (c + i)) (t.dir j) (t.off j 0 w x z)).1.val : ℝ) / t.P) t.ρ ∧
      Near (((crd (dirZ t.P d (c + i)) (t.dir j) (t.off j 0 w x z)).2.val : ℝ) / t.P -
        ((z.val : ℕ) : ℝ) / t.M) t.ρ)
    {μ μ' : s.Mk} {ν ν' : t.Mk} (hc : Crs s t μ ν) (hc' : Crs s t μ' ν')
    (hsum : s.val μ + t.val ν = s.val μ' + t.val ν') : μ = μ' ∧ ν = ν' := by
  have hstep : ∀ j < s.n, (t.step j).Prime ∧ t.X0 < t.step j ∧ t.step j ≤ 4 * t.X0 :=
    fun j hj => ht.hstepP j (hn.symm ▸ hj)
  refine crs_inj_prime s t p c c' hp3 d (simpleRad p s.P) 2 (fun _ _ => 0) (fun _ _ => 0)
    hs.toLayoutCore.older (ht.younger (by rw [ht.hU, hs.hU])) (fun _ _ _ _ _ _ _ _ _ _ _ k h1 h2 => by omega)
    hW hn hcp hcp' hdisj hdet s.X0 le_rfl (32 * p * s.P) t.X0 (le_of_eq (by rw [hs.hU]; ring)) ?_ ?_ hgap
    (fun i hi => ⟨(hs.hstepP i hi).1.pos, (hs.hstepP i hi).2.2⟩) hstep hs.hshift
    (fun j hj => ht.hshift j (hn.symm ▸ hj)) le_rfl
    m wordE idxE levE τ hlev hidx hdist hcomp hτr hτsep hoffs (fun j hj σ hσ => by
      obtain rfl : σ = 0 := by
        have := ht.hS
        omega
      exact hofft j hj) hc hc' hsum
  · have := t.hAq_ge
    rwa [hh, ht.hU, ← hs.hU] at this
  · rw [ht.hX, hh]; exact Nat.div_mul_le_self _ _

end Stage

end CillerueloQuasiSidon
