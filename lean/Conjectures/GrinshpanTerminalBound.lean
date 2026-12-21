import Conjectures.GrinshpanJoining
import Conjectures.GrinshpanExhaustionLimit
import Conjectures.GrinshpanAnalyticDensity

/-!
# Limits of completed slit compositions

Appending a constant-control tail to a finite slit composition f produces
K(f)/f′(0). These terminal functions approximate K(g)/g′(0) for any disk
self-map g fixing the origin with positive real derivative and univalent
holomorphic extension to a larger disk. Closure under locally uniform
limits will allow both the Koebe tail and the extension hypothesis to be
removed.
-/

namespace Grinshpan.Flow.Radial.Loewner
open Metric Set PowerSeries Filter
open scoped Topology
noncomputable section

variable {g : ℂ → ℂ} {F : ℕ → ℂ → ℂ} {b R : ℝ}

def Approximable (g : ℂ → ℂ) : Prop := ∃ G d, Approximates G d (taylor g)

theorem Approximable.limit (hg : DifferentiableOn ℂ g (ball 0 1))
    (hF : ∀ i, DifferentiableOn ℂ (F i) (ball 0 1))
    (ht : TendstoLocallyUniformlyOn F g atTop (ball 0 1)) (ha : ∀ i, Approximable (F i)) :
    Approximable g := by
  let S : Set (ℕ → ℂ) := {v | ∃ G d, Direct G d ∧ ∀ n, coeff n (reflect (G 1)) = v n}
  have hs (i : ℕ) : (fun n => coeff n (taylor (F i))) ∈ closure S := by
    obtain ⟨G,d,h⟩ := ha i
    refine mem_closure_iff_seq_limit.mpr ⟨fun j n => coeff n (reflect (G j 1)),
      fun j => ⟨G j,d j,h.direct j,fun _ => rfl⟩,?_⟩
    exact tendsto_pi_nhds.mpr h.terminal
  have hu : Tendsto (fun i n => coeff n (taylor (F i))) atTop
      (𝓝 (fun n => coeff n (taylor g))) := tendsto_pi_nhds.mpr (taylor_limit hg hF ht)
  obtain ⟨v,hv,hlim⟩ := mem_closure_iff_seq_limit.mp (isClosed_closure.mem_of_tendsto hu
    (Eventually.of_forall hs))
  change ∀ i, ∃ G d, Direct G d ∧ ∀ n, coeff n (reflect (G 1)) = v i n at hv
  choose G d hd he using hv
  refine ⟨G,d,hd,fun n => ?_⟩
  simp only [he]
  exact tendsto_pi_nhds.mp hlim n

private theorem finish_limit (hg : DifferentiableOn ℂ g (ball 0 1))
    (hm : MapsTo g (ball 0 1) (ball 0 1)) (h₁ : deriv g 0 = (b:ℂ)) (hb : 0 < b)
    {a : ℕ → ℝ} (hF : ∀ i, SlitWord (F i) (a i))
    (ht : TendstoLocallyUniformlyOn F g atTop (ball 0 1)) :
    TendstoLocallyUniformlyOn (fun i => terminal (F i) (a i) 1) (terminal g b 1)
      atTop (ball 0 1) := by
  have ha : Tendsto (fun i => (a i:ℂ)) atTop (𝓝 (b:ℂ)) := by
    have hu := taylor_limit hg (fun i => (hF i).disk.hol) ht 1
    simpa [taylor_coeff,h₁,fun i => (hF i).linear] using hu
  apply isOpen_ball.tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr
  intro z hz
  let l := (atTop : Filter ℕ) ×ˢ 𝓝 z
  have hu : Tendsto (fun p : ℕ × ℂ => g p.2) l (𝓝 (g z)) :=
    (hg.differentiableAt (isOpen_ball.mem_nhds hz)).continuousAt.tendsto.comp tendsto_snd
  have hv : Tendsto (fun p : ℕ × ℂ => F p.1 p.2) l (𝓝 (g z)) :=
    hu.congr_uniformity (isOpen_ball.tendstoLocallyUniformlyOn_iff_forall_tendsto.mp ht _ hz)
  have hk := (koebeMap_holomorphic.differentiableAt
    (isOpen_ball.mem_nhds (hm hz))).continuousAt.tendsto
  have hn : (b:ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have hs := (hk.comp hu).div_const (b:ℂ)
  have hw := (hk.comp hv).div (ha.comp (tendsto_fst (g:=𝓝 z))) hn
  simpa only [terminal,mul_one,one_mul,Function.comp_apply,Pi.div_apply] using!
    (hs.prodMk_nhds hw).mono_right (nhds_le_uniformity _)

theorem DiskMap.terminal_approximation (h : DiskMap g R) (hR : 1 < R)
    (hg : MapsTo g (ball 0 1) (ball 0 1)) (h₀ : g 0 = 0)
    (h₁ : deriv g 0 = (b:ℂ)) (hb : 0 < b) : Approximable (terminal g b 1) := by
  obtain ⟨F,a,hF,ht⟩ := SlitWord.exhaustion_limit h hR hg h₀ h₁ hb
  have hh := h.hol.mono (ball_subset_ball hR.le)
  have hu : DifferentiableOn ℂ (terminal g b 1) (ball 0 1) := by
    unfold terminal
    simpa only [one_mul,mul_one,Function.comp_def] using!
      (koebeMap_holomorphic.comp hh hg).div_const (b:ℂ)
  choose G d hd he using fun i => (hF i).direct (l:=1) norm_one
  refine ⟨fun i t => reflect (G i t),fun i t => -d i t,fun i => (hd i).reflected,?_⟩
  intro n
  have ht' := taylor_limit hu (fun i => (hF i).terminal_hol norm_one)
    (finish_limit hh hg h₁ hb hF ht) n
  have hi (p : PowerSeries ℂ) : reflect (reflect p) = p := by simp [reflect,rescale_rescale]
  simpa only [hi,he] using ht'

theorem DiskMap.terminal_bound (h : DiskMap g R) (hR : 1 < R)
    (hg : MapsTo g (ball 0 1) (ball 0 1)) (h₀ : g 0 = 0)
    (h₁ : deriv g 0 = (b:ℂ)) (hb : 0 < b)
    {n P : ℕ} (q : Polynomial ℂ) (hq : q.natDegree ≤ P) (hn : P < n) :
    ‖coeff n (q.eval₂ C (taylor (terminal g b 1)))‖ ≤
      ∑ k ∈ Finset.Icc 1 P, weight n P k * ‖coeff k (q.eval₂ C (taylor (terminal g b 1)))‖ := by
  obtain ⟨_,_,ha⟩ := h.terminal_approximation hR hg h₀ h₁ hb
  exact ha.bound q hq hn

end
end Grinshpan.Flow.Radial.Loewner
