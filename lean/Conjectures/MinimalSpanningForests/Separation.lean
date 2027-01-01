import Conjectures.MinimalSpanningForests.Cluster

/-!
# The barrier separates at a larger parameter

Step 2 in the proof of Proposition 5: a two-sided infinite path of bridges in `Σ'` separates two
infinite clusters of `G[p']`.
-/

open Set
open WiredMinimalSpanningForestEnds (Labels law openGraph)

namespace MinimalSpanningForests

variable {B : Type} [Group B]

/-- The edge `e` is closed at `p` and open at `p'`. -/
def Nw (ω : Om B) (p p' : ℝ) (e : (Gr B).edgeSet) : Prop := p < (ω e : ℝ) ∧ (ω e : ℝ) ≤ p'

/-- The blob of `x` touches an edge that is closed at `p` and open at `p'`. -/
def Flip (p p' : ℝ) (x : Gam B) : Set (Om B) :=
  {ω | ∃ W ∈ an (Gr B) x, UB ω p W ∧ ∃ e : (Gr B).edgeSet, (∃ v ∈ W, v ∈ e.1) ∧ Nw ω p p' e}

/-- The bridge at `x` belongs to the set `Σ'` of the proof of Proposition 5. -/
def Sgp (ω : Om B) (p p' : ℝ) (x : Gam B) : Prop :=
  Sig ω p x ∧ ¬ Nw ω p p' (bE x) ∧ (ω ∉ InDang p x ∧ ω ∉ InDang p (x * brg)) ∧
    ω ∉ Flip p p' x ∧ ω ∉ Flip p p' (x * brg)

lemma bE_mul_brg (x : Gam B) : bE (x * brg) = (bE x : (Gr B).edgeSet) := by
  refine Subtype.ext ?_
  change s(x * brg, x * brg * brg) = s(x, x * brg)
  rw [mul_brg_brg, Sym2.eq_swap]

lemma sgp_mul_brg {ω : Om B} {p p' : ℝ} {x : Gam B} : Sgp ω p p' (x * brg) ↔ Sgp ω p p' x := by
  unfold Sgp
  rw [sig_mul_brg, bE_mul_brg, mul_brg_brg, and_comm (a := ω ∉ InDang p (x * brg)),
    and_comm (a := ω ∉ Flip p p' (x * brg))]

/-- The open edges at `p'` that touch `W`. -/
def Tch (ω : Om B) (p' : ℝ) (W : Finset (Gam B)) : SimpleGraph (Gam B) where
  Adj a b := (openGraph ω p').Adj a b ∧ (a ∈ W ∨ b ∈ W)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1.ne rfl⟩

/-- **Step 2.** If a two-sided infinite path of the dual tree of a sheet is contained in `Σ'`, then
`G[p']` does not have exactly one infinite cluster. -/
theorem not_oneInfinite_of_path {ω : Om B} {p p' : ℝ} (hpp : p ≤ p') (hU : Un ω p) (hE : Ex ω p)
    (hB : Bl ω p) {x : Gam B} {π : ℤ → Lam} (h : IsPathZ π)
    (hS : ∀ n, Sgp ω p p' (mv x (π n))) : ¬ OneInfinite (openGraph ω p') := by
  obtain ⟨side, hs, hc⟩ := h.exists_cut
  have hS' : ∀ μ ∈ pathEdges π, Sgp ω p p' (mv x μ) := by
    rintro μ ⟨n, rfl | rfl⟩
    · exact hS n
    · rw [← mv_mv x _ sg]; exact sgp_mul_brg.2 (hS n)
  -- two good vertices that are connected by open edges that touch a blob are on the same side
  have hblob : ∀ W : Finset (Gam B), ((Gr B).induce (W : Set (Gam B))).Connected → UB ω p W →
      ∀ y w, good ω p y → good ω p w → (∃ a ∈ W, (Gr B).Adj a y) → (∃ a ∈ W, (Gr B).Adj a w) →
      (Tch ω p' W).Reachable y w → (sd x side y ↔ sd x side w) := by
    intro W hW hUB y w gy gw ⟨a, ha, hay⟩ ⟨b, hb, hbw⟩ hr
    by_contra hcon
    -- some edge crosses the path
    obtain ⟨μ, hμ, hμW⟩ : ∃ μ ∈ pathEdges π, mv x μ ∈ W := by
      by_contra hno
      push Not at hno
      refine hcon (reach_induction (P := fun w ↦ sd x side y ↔ sd x side w)
        (fun c d hcd hyc ↦ ?_) hr .rfl)
      rcases sd_adj x hs hcd.1.1 with h' | ⟨μ, rfl, rfl, h'⟩
      · exact hyc.trans h'
      · have hμ : μ ∈ pathEdges π := by
          by_contra hμ; exact h' ((hc μ).2 hμ)
        rcases hcd.2 with h1 | h1
        · exact (hno μ hμ h1).elim
        · rw [mul_brg_eq, mv_mv] at h1
          exact (hno _ (mem_pathEdges_mul_sg.2 hμ) h1).elim
    obtain ⟨h1, -, ⟨h2, -⟩, h3, -⟩ := hS' μ hμ
    have hD : ¬ Dang ω p W := fun hD ↦ h2 ⟨W, ⟨hμW, hW⟩, hUB, hD⟩
    have hle : Tch ω p' W ≤ openGraph ω p := by
      rintro c d ⟨hcd, hW'⟩
      refine ⟨hcd.1, not_lt.1 fun hlt ↦ h3 ⟨W, ⟨hμW, hW⟩, hUB, ⟨s(c, d), hcd.1⟩, ?_, hlt, hcd.2⟩⟩
      rcases hW' with h | h
      exacts [⟨c, h, Sym2.mem_mk_left _ _⟩, ⟨d, h, Sym2.mem_mk_right _ _⟩]
    have hyw : ¬ sep univ ω p y w := fun h' ↦
      h' y w rfl rfl gy gw (by rw [hg_univ]; exact hr.mono hle)
    have hall := fun {v v'} ↦ Same_all (v := v) (v' := v') hU hE h hs hc hW (fun n ↦ (hS n).1) hD
      hμ hμW
    obtain ⟨z, hz, hz1, hz2⟩ := hall ha (Or.inr hay)
    obtain ⟨z', hz', hz1', hz2'⟩ := hall hb (Or.inr hbw)
    have hne : z ≠ z' := fun e ↦ hcon (hz1.symm.trans ((by rw [e] : _ ↔ _).trans hz1'))
    have hsep : sep univ ω p z z' := by
      rcases hz with rfl | rfl <;> rcases hz' with rfl | rfl
      exacts [(hne rfl).elim, h1, sep_symm h1, (hne rfl).elim]
    rcases sep_trans (y := y) hU hE hsep with h' | h'
    · exact hz2 (sep_symm h')
    · rcases sep_trans (y := w) hU hE h' with h' | h'
      exacts [hyw h', hz2' h']
  obtain ⟨u, hu, gu⟩ := hE (mv x (π 0))
  obtain ⟨v, hv, gv⟩ := hE (mv x (π 0 * sg))
  have hsu : sd x side u ↔ side (π 0) := by
    rw [← sd_mv x hs]; unfold sd; rw [lab_fc _ hu]
  have hsv : sd x side v ↔ side (π 0 * sg) := by
    rw [← sd_mv x hs (π 0 * sg)]; unfold sd; rw [lab_fc _ hv]
  have hne : ¬ (side (π 0 * sg) ↔ side (π 0)) := fun h' ↦ (hc _).1 h' ⟨0, Or.inl rfl⟩
  intro hone
  have hinf : ∀ {y}, good ω p y → {z | (openGraph ω p').Reachable y z}.Infinite := fun hy ↦
    (good_infinite hy).mono fun z hz ↦ hz.mono
      (show openGraph ω p ≤ openGraph ω p' from fun _ _ h ↦ ⟨h.1, le_trans h.2 hpp⟩)
  have hr := (oneInfinite_iff.1 hone).2 u v (hinf gu) (hinf gv)
  have main : (good ω p v ∧ (sd x side v ↔ sd x side u)) ∨ (¬ good ω p v ∧
      ∃ W : Finset (Gam B), ∃ y, ((Gr B).induce (W : Set (Gam B))).Connected ∧ UB ω p W ∧ v ∈ W ∧
        good ω p y ∧ (sd x side y ↔ sd x side u) ∧ (∃ a ∈ W, (Gr B).Adj a y) ∧
        (Tch ω p' W).Reachable y v) := by
    refine reach_induction (P := fun v ↦ (good ω p v ∧ (sd x side v ↔ sd x side u)) ∨
      (¬ good ω p v ∧ ∃ W : Finset (Gam B), ∃ y, ((Gr B).induce (W : Set (Gam B))).Connected ∧
        UB ω p W ∧ v ∈ W ∧ good ω p y ∧ (sd x side y ↔ sd x side u) ∧ (∃ a ∈ W, (Gr B).Adj a y) ∧
        (Tch ω p' W).Reachable y v)) ?_ hr (Or.inl ⟨gu, .rfl⟩)
    rintro a b hab (⟨ga, ha⟩ | ⟨ga, W, y, hW, hUB, haW, gy, hy, hyW, hya⟩)
    · by_cases gb : good ω p b
      · refine Or.inl ⟨gb, ?_⟩
        rcases sd_adj x hs hab.1 with h' | ⟨μ, rfl, rfl, h'⟩
        · exact h'.symm.trans ha
        · have hμ : μ ∈ pathEdges π := by
            by_contra hμ; exact h' ((hc μ).2 hμ)
          obtain ⟨h1, h2, -⟩ := hS' μ hμ
          rcases h1.closed_or_bad with h3 | h3 | h3
          · exact (h2 ⟨not_le.1 fun hle ↦ h3 ⟨hab.1, hle⟩, hab.2⟩).elim
          · exact (h3 ga).elim
          · exact (h3 gb).elim
      · obtain ⟨W, ⟨hbW, hW⟩, hUB⟩ := hB b gb
        exact Or.inr ⟨gb, W, a, hW, hUB, hbW, ga, ha, ⟨b, hbW, hab.1.symm⟩,
          SimpleGraph.Adj.reachable ⟨hab, Or.inr hbW⟩⟩
    · have hyb := hya.trans (SimpleGraph.Adj.reachable
        (⟨hab, Or.inl haW⟩ : (Tch ω p' W).Adj a b))
      by_cases gb : good ω p b
      · exact Or.inl ⟨gb, (hblob W hW hUB y b gy gb hyW ⟨a, haW, hab.1⟩ hyb).symm.trans hy⟩
      · refine Or.inr ⟨gb, W, y, hW, hUB, ?_, gy, hy, hyW, hyb⟩
        by_contra hbW; exact gb (hUB.2 a haW b hbW hab.1)
  rcases main with ⟨-, h'⟩ | ⟨h', -⟩
  · rw [hsu, hsv] at h'; exact hne h'
  · exact h' gv

end MinimalSpanningForests
