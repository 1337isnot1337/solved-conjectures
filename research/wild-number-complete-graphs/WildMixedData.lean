import WildMixedRow

/-!
# Extracting a valid local row

Count mixed endpoints and use the uniqueness of partners to verify
all exclusions on the red choices, blue labels and marked points.
-/

namespace WildFour.Factorization
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype C] {F : Factorization V C}
  {R : Finset V} {i : C} {z x y : V}

/-- The remaining pattern with four mixed colours. -/
structure MiddleTeams (F : Factorization V C) (R : Finset V) : Prop where
  size : R.card = 8
  mixed : (F.mixedTeam R).card = 4
  inside : (F.insideTeam R).card = 5
  across : (F.acrossTeam R).card = 6

theorem MiddleTeams.flip [Fintype V] (h : F.MiddleTeams R) (nv : Fintype.card V = 16) :
    F.MiddleTeams Rᶜ := by
  obtain ⟨a, b, m⟩ := F.team_swap nv h.size
  exact ⟨by rw [card_compl, nv, h.size], by rw [m, h.mixed],
    by rw [b, h.inside], by rw [a, h.across]⟩

private theorem MiddleTeams.edge_total (h : F.MiddleTeams R) :
    ∑ i ∈ F.mixedTeam R, (F.ends R i).card / 2 = 8 := by
  have inside : ∑ i ∈ F.insideTeam R, (F.ends R i).card = 40 := by
    rw [sum_const_nat (m := 8) (fun _ hi => F.mem_insideTeam.mp hi), h.inside]
  have across : ∑ i ∈ F.acrossTeam R, (F.ends R i).card = 0 :=
    sum_eq_zero fun _ hi => F.mem_acrossTeam.mp hi
  have even (i : C) (_ : i ∈ F.mixedTeam R) :
      (F.ends R i).card = 2 * ((F.ends R i).card / 2) := by
    have := F.endpoints_even R i
    omega
  have total := F.team_sum R (fun i => (F.ends R i).card)
  rw [F.mass, h.size, inside, across, sum_congr rfl even, ← mul_sum] at total
  omega

variable [DecidableEq C]

private theorem MiddleTeams.degree (h : F.MiddleTeams R) (hx : x ∈ R) :
    ((F.mixedTeam R).filter (fun i => F.mate i x ∉ R)).card = 2 := by
  have sub : F.insideTeam R ⊆ Eleven.hit F R x :=
    fun _ hi => Eleven.mem_hit.mpr (inside_mate h.size hi hx)
  have eq : (F.mixedTeam R).filter (fun i => F.mate i x ∈ R) =
      Eleven.hit F R x \ F.insideTeam R := by
    ext i
    rw [mem_filter, mem_sdiff, Eleven.mem_hit, F.mem_mixedTeam, F.mem_insideTeam]
    exact ⟨fun hh => ⟨hh.2, hh.1.2⟩, fun hh =>
      ⟨⟨fun e => across_mate (F.mem_acrossTeam.mpr e) hx hh.1, hh.2⟩, hh.1⟩⟩
  have total := card_filter_add_card_filter_not (s := F.mixedTeam R) (fun i => F.mate i x ∈ R)
  rw [eq, card_sdiff_of_subset sub, Eleven.hit_card F hx, h.size, h.inside, h.mixed] at total
  omega

omit [DecidableEq C] [Fintype C] in
private theorem forced_pair (two : (F.ends R i).card = 2) (ne : x ≠ y)
    (hx : x ∈ F.ends R i) (hy : y ∈ F.ends R i) : F.colour x y = i := by
  have eq : ({x,y} : Finset V) = F.ends R i := eq_of_subset_of_card_le
    (insert_subset hx (singleton_subset_iff.mpr hy)) (by rw [two, card_pair ne])
  have m : F.mate i x ∈ F.ends R i :=
    mem_filter.mpr ⟨(mem_filter.mp hx).2, by rw [F.invol]; exact (mem_filter.mp hx).1⟩
  rw [← eq] at m
  exact (F.edge i x y ne).mpr (mem_singleton.mp ((mem_insert.mp m).resolve_left (F.ne _ _)))

variable [Fintype V]

omit [DecidableEq C] in
def mixedRow (F : Factorization V C) (R : Finset V) (z : V) : MixedRow V C where
  blue := Rᶜ
  mixed := F.mixedTeam R
  root := z
  edges i := (F.ends R i).card / 2
  label x := (F.mixedTeam R).filter fun i => if x ∈ R then F.mate i x ∉ R else F.mate i x ∈ R
  mate := F.mate

omit [DecidableEq C] in
theorem row_red (hx : x ∈ R) :
    i ∈ (F.mixedRow R z).label x ↔ i ∈ F.mixedTeam R ∧ F.mate i x ∉ R := by
  simp only [mixedRow, mem_filter, ite_eq_left hx]

omit [DecidableEq C] in
theorem row_blue (hx : x ∉ R) :
    i ∈ (F.mixedRow R z).label x ↔ i ∈ F.mixedTeam R ∧ F.mate i x ∈ R := by
  simp only [mixedRow, mem_filter, ite_eq_right hx]

theorem row_choice (hz : z ∈ R) :
    i ∈ (F.mixedRow R z).redChoices ↔ i ∈ F.mixedTeam R ∧ F.mate i z ∈ R := by
  rw [MixedRow.redChoices, mem_sdiff]
  change (i ∈ F.mixedTeam R ∧ i ∉ (F.mixedRow R z).label z) ↔ _
  rw [row_red hz]
  exact ⟨fun h => ⟨h.1, by_contra fun e => h.2 ⟨h.1, e⟩⟩, fun h => ⟨h.1, fun e => e.2 h.2⟩⟩

/-- In particular the two red choices can be tested on a common blue
row, since a matching cannot take them to the same blue point. -/
theorem MiddleTeams.valid (h : F.MiddleTeams R) (nv : Fintype.card V = 16) (hz : z ∈ R) :
    (F.mixedRow R z).Valid := by
  have flip := h.flip nv
  have swap := (F.team_swap nv h.size).2.2
  have double (i : C) : (F.ends R i).card = 2 * (F.mixedRow R z).edges i := by
    change _ = 2 * ((F.ends R i).card / 2)
    have := F.endpoints_even R i
    omega
  refine ⟨flip.size, h.mixed, fun e => mem_compl.mp e hz, ?_, h.edge_total, ?_, ?_,
    ?_, ?_, ?_, ?_, F.colour_mate_inj, F.mate_inj⟩
  · intro i hi
    obtain ⟨A, B⟩ := F.mem_mixedTeam.mp hi
    have le : (F.ends R i).card ≤ 8 := (card_le_card (filter_subset _ _)).trans h.size.le
    have := double i
    omega
  · intro x
    refine ⟨filter_subset _ _, ?_⟩
    by_cases red : x ∈ R
    · simpa only [mixedRow, ite_eq_left red] using h.degree red
    have deg := flip.degree (mem_compl.mpr red)
    simpa only [mixedRow, ite_eq_right red, swap, mem_compl, not_not] using deg
  · intro i hi
    have eq : (F.mixedRow R z).blue.filter (fun b => i ∈ (F.mixedRow R z).label b) =
        Rᶜ.filter (fun b => F.mate i b ∈ R) := by
      apply filter_congr
      intro b hb
      exact (row_blue (mem_compl.mp hb)).trans (and_iff_right hi)
    rw [eq]
    have total := card_filter_add_card_filter_not (s := Rᶜ) (fun b => F.mate i b ∈ R)
    have size := (F.team_ends_compl nv h.size i).trans (double i)
    rw [flip.size] at total
    simp only [ends, mem_compl] at size
    omega
  · intro b hb c hc ne
    have forced (i : C) (hi : i ∈ F.mixedTeam R) (one : (F.mixedRow R z).edges i = 1)
        (p : i ∉ (F.mixedRow R z).label b) (q : i ∉ (F.mixedRow R z).label c) :
        F.colour b c = i := by
      apply forced_pair (R := Rᶜ) (by rw [F.team_ends_compl nv h.size, double, one]) ne
      · exact mem_filter.mpr ⟨hb, mem_compl.mpr fun e => p ((row_blue (mem_compl.mp hb)).mpr ⟨hi, e⟩)⟩
      · exact mem_filter.mpr ⟨hc, mem_compl.mpr fun e => q ((row_blue (mem_compl.mp hc)).mpr ⟨hi, e⟩)⟩
    intro i hi one p q j hj two r s
    exact (forced i hi one p q).symm.trans (forced j hj two r s)
  · intro f hf
    obtain ⟨_, ha⟩ := (row_choice hz).mp hf
    refine ⟨fun e => mem_compl.mp e ha, F.ne f z, ?_⟩
    exact fun e => ((row_red ha).mp e).2 (by rw [F.invol]; exact hz)
  · intro f hf i hi ne one
    obtain ⟨_, ha⟩ := (row_choice hz).mp hf
    obtain ⟨m, red⟩ := (row_choice hz).mp hi
    refine (row_red ha).mpr ⟨m, fun both => ?_⟩
    have eq := forced_pair (F := F) (R := R) (i := i) (by rw [double, one])
      (F.ne f z).symm (mem_filter.mpr ⟨hz, red⟩) (mem_filter.mpr ⟨ha, both⟩)
    exact ne (eq.symm.trans (F.mate_colour f z))
  · intro x red i hi
    have hx : x ∈ R := by_contra fun e => red (mem_compl.mpr e)
    obtain ⟨m, blue⟩ := (row_red hx).mp hi
    exact ⟨mem_compl.mpr blue, (row_blue blue).mpr ⟨m, by rw [F.invol]; exact hx⟩⟩

end WildFour.Factorization
