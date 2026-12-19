import Conjectures.PostageBoth
import Conjectures.PostageLogs
import Conjectures.PostageAlone

namespace Postage.Signed
open Finset
noncomputable section

variable {T : Type} [Fintype T] [DecidableEq T] {h : ℕ}
  {a : Fin h ↪ T} {o : Fin h} {v w : T} {A B : Finset T}

variable {P : Pair T} {t : Slot T} {r : Cell h T}

variable {i j : Cell h T}

variable {f : Data h T} {σ : Equiv.Perm (Cell h T)}

variable {n p H D : ℕ} {ℓ : Fin n → ℤ}

variable {x y : Word h T n}

variable {M : Moduli (Cell h T)}

def Good (x : Word h T n) := Function.Injective (fun i => x i none)

omit [Fintype T] in
theorem read_tag (hi : kind P a i = .tag) (x : Word h T n) :
    signal P o f ℓ a x r i = dot (low o) r * orient P (a i.1) (ℓ (digit x i)) +
      dot (prime o) r * orient P (a i.1) (digit x i).val := by
  change duty P h (a i.1) i.2 = .tag at hi
  simp [signal,read,hi]

theorem Tags.recovered (hg : Tags P a i j) (he : Match P o f ℓ M a x y)
    (ht : ∀ i, ¬gone P a i → digit x i = digit y i)
    (hf : Frame o M p D) (hd : Distinguish p ℓ) (hx : Good x) :
    digit x i = digit y i ∧ digit x j = digit y j := by
  have hn : digit x i ≠ digit x j := by
    simp only [digit,(tag_iff.mp hg.l).1,(tag_iff.mp hg.r).1]
    exact hx.ne hg.diff
  have hl := hg.reduced he ht (low o)
  have hp := hg.reduced he ht (prime o)
  rw [hf.lo] at hl
  rw [hf.hi] at hp
  apply hd _ _ _ _ hn
  · simpa [read_tag hg.l,read_tag hg.r,orient,hg.hl,hg.hr,dot,low,prime,P.ne.symm,sub_eq_add_neg]
      using hl
  simpa [read_tag hg.l,read_tag hg.r,orient,hg.hl,hg.hr,dot,low,prime,P.ne.symm,sub_eq_add_neg]
    using hp

theorem decode (hs : Safe (fun a => screen P o a f) D H)
    (hf : Frame o M p D) (hn : n+H ≤ p) (hn' : n < p)
    (hd : Distinguish p ℓ) (he : Match P o f ℓ M a x y) (hx : Good x) : x = y := by
  have hv := visible hs hf hn he
  suffices ht : ∀ i, digit x i = digit y i from funext (fun i => funext (fun t => ht (i,t)))
  intro i
  by_cases hi : gone P a i
  · by_cases hb : P.both (labels a)
    · obtain ⟨j,k,hg⟩ := tags hb
      have hu := hg.recovered he hv hf hd hx
      rcases (hg.hidden i).mp hi with rfl|rfl
      · exact hu.1
      exact hu.2
    exact he.alone hf hn' hv hb i hi
  exact hv i hi

end
end Postage.Signed
