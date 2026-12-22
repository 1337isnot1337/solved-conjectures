import Conjectures.Asides.Xkcd2529Thin

/-! # The middle of a block is sparse on every fixed line -/

namespace MarbleWalk

theorem site_inj {w : Path} (hw : w.Nodup) {i j : ℕ}
    (hi : i < w.length) (hj : j < w.length) (e : site w i = site w j) : i = j := by
  rw [site_eq hi,site_eq hj] at e
  exact congrArg Fin.val (List.nodup_iff_injective_get.mp hw (a₁ := ⟨i,hi⟩) (a₂ := ⟨j,hj⟩) e)

namespace Blocks
open Finset Slots
open scoped Classical
noncomputable section

def margin (N : ℕ) := N / 10
def far (N : ℕ) := N - margin N - 18
def center (N p : ℕ) := p + N/2

structure Scale (N h : ℕ) (D : ℝ) : Prop where
  large : 20 ≤ margin N
  pos : 0 < h
  small : 2*h ≤ margin N
  Dpos : 0 < D
  Dle : D ≤ h
  sq : (D*h)^2 ≤ margin N

def tight (D : ℝ) (h : ℕ) (w : Path) (c : ℕ) :=
  D * diameter (piece w (c-2*h) (4*h+1)) ≤ h

def seen (D : ℝ) (h : ℕ) (l : Line) (w : Path) (c : ℕ) :=
  tight D h w c ∧ l.On (site w c)

def Good (N h : ℕ) (D α : ℝ) (p : ℕ) (w : Path) :=
  α * margin N ≤ scan w false p (margin N) ∧
  α * margin N ≤ scan w true (p + far N) (margin N) ∧
  tight D h w (center N p)

variable {N h n p : ℕ} {D α η : ℝ} {w v : Path}

private theorem sparse (hs : Scale N h D) {c : ℕ} (hc : 2*h ≤ c)
    (hw : SAW n w) (he : c + 2*h ≤ n) (l : Line) :
    D * (∑ t ∈ range h, bit (seen D h l w (c+2*t))) ≤ 2 * h := by
  let T := (range h).filter fun t => seen D h l w (c+2*t)
  rw [bit_sum]
  change D * (T.card:ℝ) ≤ _
  by_cases hn : T.Nonempty
  · obtain ⟨s,hs'⟩ := hn
    obtain ⟨ht,hd,_⟩ := mem_filter.mp hs'
    have ht' := mem_range.mp ht
    let u := piece w (c+2*s-2*h) (4*h+1)
    have bound : (l.trace u.toFinset).card ≤ diameter u + 1 :=
      l.trace_bound fun _ hp _ hq => le_diameter (List.mem_toFinset.mp hp) (List.mem_toFinset.mp hq)
    have inside (t : ℕ) (h₁ : t ∈ T) : t < h ∧ c+2*t < w.length := by
      have := mem_range.mp (mem_filter.mp h₁).1
      have := hw.1
      omega
    have e : T.card ≤ diameter u + 1 := by
      apply le_trans _ bound
      apply card_le_card_of_injOn (fun t => site w (c+2*t))
      · intro t h₁
        obtain ⟨hx,hy⟩ := inside t h₁
        exact Line.mem_trace.mpr ⟨List.mem_toFinset.mpr
          (site_mem (by omega) (by omega) hy),(mem_filter.mp h₁).2.2⟩
      · intro i hi j hj eq
        have := site_inj hw.2.2 (inside i hi).2 (inside j hj).2 eq
        omega
    have f : (T.card : ℝ) ≤ (diameter u : ℝ) + 1 := by exact_mod_cast e
    apply (mul_le_mul_of_nonneg_left f hs.Dpos.le).trans
    have hd' : D * (diameter u : ℝ) ≤ h := hd
    linarith [hs.Dle]
  · simp [not_nonempty_iff_eq_empty.mp hn]

theorem move_seen (hs : Scale N h D) (mv : Move p (p+far N) (margin N) w v)
    {t : ℕ} (ht : t < h) (l : Line) :
    seen D h l w (center N p + 2*t) ↔ seen D h l v (center N p + 2*(t+1)) := by
  obtain ⟨a,ha,b,_,e⟩ := mv
  have ha' := mem_range.mp ha
  have sm := hs.small
  have lg := hs.large
  let c := center N p + 2*t
  have hb : p+a+16 ≤ c - 2*h ∧ c + 2*h + 1 ≤ p+far N+b ∧ 2*h ≤ c := by
    unfold c center far
    unfold margin at *
    omega
  have he := e.middle (j := c-2*h) (l := 4*h+1) hb.1 (by omega)
  have he' := piece_site (e.middle (j := c) (by omega) (by omega))
  rw [show center N p + 2*(t+1) = c+2 by unfold c; omega]
  change seen _ _ _ _ c ↔ _
  unfold seen tight
  rw [he,he',show c+2-2*h = c-2*h+2 by omega]

theorem block_line (hs : Scale N h D) (ha : 0 < α) (he : 1003 ≤ D * α^2 * η)
    (hend : p+N ≤ n) {F : Finset Path} (stable : Stable n p (p+far N) (margin N) F)
    (l : Path → Line)
    (fixes : ∀ w ∈ F, ∀ v ∈ F, Move p (p+far N) (margin N) w v → l w = l v) :
    ((F.filter fun w => Good N h D α p w ∧ (l w).On (site w (center N p))).card : ℝ)
      ≤ η * F.card := by
  have lg := hs.large
  have sm := hs.small
  have sep : p + margin N + 16 ≤ p + far N := by unfold far; unfold margin at *; omega
  refine thin (u := fun t w => seen D h (l w) w (center N p + 2*t)) stable sep
    (by omega) hs.pos hs.Dpos hs.sq (pow_pos ha 2) he ?_ ?_ ?_
  · rintro w _ ⟨⟨h₁,h₂,h₃⟩,h₄⟩
    refine ⟨⟨h₃,h₄⟩,?_⟩
    rw [← mul_pow, sq]
    exact mul_le_mul h₁ h₂ (by positivity) (scan_nonneg _ _ _ _)
  · intro t ht w hw v hv mv
    rw [fixes w hw v hv mv]
    exact move_seen hs mv ht _
  · intro w hw
    exact sparse hs (by unfold center; unfold margin at *; omega) (stable.1 w hw)
      (by unfold center; unfold margin at *; omega) _

end
end Blocks
end MarbleWalk
