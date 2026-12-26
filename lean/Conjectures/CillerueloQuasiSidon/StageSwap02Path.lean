import Conjectures.CillerueloQuasiSidon.StageSwap02Transport
import Conjectures.CillerueloQuasiSidon.StageSchedule
import Mathlib.Tactic

/-!
# `Stage.swap02` transports boundaries, links and paths

* `Stage.crs_inj_swap02`: the retained pairs `Crs` of `s.swap02`, `t.swap02` are those of `s`, `t`
  pulled back along the correspondence of marks, and injectivity transports.
* `Stage.Step.swap02`, `Stage.Link.swap02`, `Stage.Path.swap02`: the exchange of the positions `0`
  and `2` of every stage of a path is again a path (same quality, same volume constant).
-/

open Finset
open scoped Classical

namespace CillerueloQuasiSidon

namespace Stage

lemma crs_swap02_iff (s t : Stage) (μ : s.swap02.Mk) (ν : t.swap02.Mk) :
    Crs s.swap02 t.swap02 μ ν ↔ Crs s t (s.unswap02 μ) (t.unswap02 ν) := by
  unfold Crs
  rw [← valid_unswap02_iff]
  refine and_congr ?_ Iff.rfl
  constructor
  · rintro ⟨a, h1, h2, h3⟩
    exact ⟨a, h1, h2, (s.mem_marks_unswap02 μ).1 h3⟩
  · rintro ⟨a, h1, h2, h3⟩
    exact ⟨a, h1, h2, (s.mem_marks_unswap02 μ).2 h3⟩

/-- **Injectivity on the retained pairs is unchanged by exchanging the positions `0` and `2`**, for
two stages whose first three radices agree. -/
theorem crs_inj_swap02 (s t : Stage) (hrad : ∀ k < 3, t.rad k = s.rad k)
    (h : ∀ (μ μ' : s.Mk) (ν ν' : t.Mk), Crs s t μ ν → Crs s t μ' ν' →
      s.val μ + t.val ν = s.val μ' + t.val ν' → μ = μ' ∧ ν = ν')
    (μ μ' : s.swap02.Mk) (ν ν' : t.swap02.Mk) (hc : Crs s.swap02 t.swap02 μ ν)
    (hc' : Crs s.swap02 t.swap02 μ' ν')
    (hsum : s.swap02.val μ + t.swap02.val ν = s.swap02.val μ' + t.swap02.val ν') :
    μ = μ' ∧ ν = ν' :=
  inj_swap02 s t hrad (Crs s t) (fun _ _ h => crs_valid h) (fun a a' b b' => h a a' b b') μ μ' ν ν'
    ((crs_swap02_iff s t μ ν).1 hc) ((crs_swap02_iff s t μ' ν').1 hc') hsum

/-- A boundary transports to the exchanged stages. -/
theorem Step.swap02 {e : ℕ} {s t : Stage} (hst : Step e s t) : Step e s.swap02 t.swap02 := by
  obtain ⟨hh, hrad, R, hv, hi, hb⟩ := hst
  refine ⟨hh, fun k hk => hrad _ (sw_lt le_rfl hk), fun μ ν => R (s.unswap02 μ) (t.unswap02 ν),
    fun μ ν hr => ?_, fun μ ν μ' ν' hr hr' hsum => ?_, fun a b ha hb' h2 => ?_⟩
  · exact ⟨(s.valid_unswap02_iff μ).2 (hv _ _ hr).1, (t.valid_unswap02_iff ν).2 (hv _ _ hr).2⟩
  · exact inj_swap02 s t (fun k hk => (hrad k hk).symm) R hv (fun a a' b b' => hi a b a' b') μ μ' ν ν' hr hr' hsum
  · have hle : ((((s.swap02.marks a ×ˢ t.swap02.marks b).filter
        fun p => ¬ R (s.unswap02 p.1) (t.unswap02 p.2)).card : ℕ) : ℝ) ≤
        (((s.marks a ×ˢ t.marks b).filter fun p => ¬ R p.1 p.2).card : ℕ) := by
      refine Nat.cast_le.2 (Finset.card_le_card_of_injOn (fun p => (s.unswap02 p.1, t.unswap02 p.2))
        (fun p hp => ?_) (fun p _ p' _ hpp => ?_))
      · rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨(s.mem_marks_unswap02 _).1 hp.1.1, (t.mem_marks_unswap02 _).1 hp.1.2⟩, hp.2⟩
      · exact Prod.ext (s.unswap02_injective (congrArg Prod.fst hpp))
          (t.unswap02_injective (congrArg Prod.snd hpp))
    refine hle.trans ((hb a b ha hb' h2).trans (le_of_eq ?_))
    rw [card_marks_swap02 s a, card_marks_swap02 t b]

/-- The exchange of the positions `0` and `2` keeps the quality of a stage. -/
theorem Fine.swap02 {C : ℝ} {e : ℕ} {t : Stage} (h : Fine C e t) : Fine C e t.swap02 := h

theorem Link.swap02 {C : ℝ} {e : ℕ} {s t : Stage} (h : Link C e s t) : Link C e s.swap02 t.swap02 :=
  ⟨h.1.swap02, h.2.swap02⟩

/-- **The exchange of the positions `0` and `2` of every stage of a path is a path.** -/
theorem Path.swap02 {C : ℝ} {e : ℕ} {s t : Stage} (h : Path C e s t) :
    Path C e s.swap02 t.swap02 :=
  by
  induction h with
  | single h => exact Relation.TransGen.single h.swap02
  | tail _ h ih => exact Relation.TransGen.tail ih h.swap02

end Stage

end CillerueloQuasiSidon
