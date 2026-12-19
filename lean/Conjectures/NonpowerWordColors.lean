import Conjectures.NonpowerWordPacking

/-! A finite color alphabet for an arbitrary permutation. The same alphabet
and the same bound on the number of exceptional vertices work in every
sufficiently large degree. Keep the geometry of each fiber explicit. -/

namespace FerayNonpower

open Finset Equiv Equiv.Perm
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {W : Perm V} {k m : ℕ}

/-- Every nonempty fiber is either an arc or a union of whole cycles.
An unused color gives the empty closed block. -/
def BlockColors (W : Perm V) (c : V → Fin m) (k : ℕ) : Prop :=
  ∀ i, SmallBlock W k (univ.filter (fun z => c z = i))

theorem block_colors (W : Perm V) (hk : 0 < k) (hm : Fintype.card V + k ≤ m * k) :
    ∃ c : V → Fin m, BlockColors W c k := by
  have hu : ClosedBlock W univ := fun _ _ => mem_univ _
  obtain ⟨L,hL,hcost⟩ := partition_closed hk hu
  rw [card_univ] at hcost
  have hbound : Fintype.card L ≤ m := by
    rw [Fintype.card_coe]
    exact Nat.le_of_mul_le_mul_right (hcost.trans hm) hk
  let code : L ↪ Fin m := (Fintype.equivFin L).toEmbedding.trans (Fin.castLEEmb hbound)
  have inside (x : V) : ∃ s : L, x ∈ s.val := by
    obtain ⟨s,hs,hx⟩ := (hL.cover x).mp (mem_univ _)
    exact ⟨⟨s,hs⟩,hx⟩
  choose cell hcell using inside
  let c := fun x => code (cell x)
  refine ⟨c,?_⟩
  intro i
  by_cases hi : ∃ x, c x = i
  · obtain ⟨x,rfl⟩ := hi
    have e : univ.filter (fun z => c z = c x) = (cell x).val := by
      ext z
      simp only [mem_filter,mem_univ,true_and,c,code.injective.eq_iff]
      constructor
      · intro h
        rw [← h]
        exact hcell z
      · exact fun h => Subtype.ext
          (hL.unique _ (cell z).property _ (cell x).property z (hcell z) h)
    rw [e]
    exact hL.small _ (cell x).property
  · have hnone : univ.filter (fun z => c z = i) = ∅ := by
      ext z
      simp [not_exists.mp hi z]
    rw [hnone]
    exact ⟨by simp, Or.inl (by simp [ClosedBlock])⟩

variable {c : V → Fin m}

theorem regions_of_blocks (h : BlockColors W c k) : Regions W c := by
  intro i
  let s := univ.filter (fun z => c z = i)
  have mem (z : V) : z ∈ s ↔ c z = i := by simp [s]
  rcases (h i).2 with hc|⟨x,hx⟩
  · exact Or.inl fun z hz => (mem _).mp (hc z ((mem z).mpr hz))
  · change s = arc W x s.card at hx
    right
    intro P hp y z hy hz
    have e (v : V) : v ∈ arc W x s.card ↔ c v = i := by rw [← hx]; exact mem v
    exact arc_connected W P x s.card (fun v hv => hp v ((e v).mp hv))
      y z ((e y).mpr hy) ((e z).mpr hz)

theorem boundary_of_blocks (h : BlockColors W c k) :
    ∃ E : Finset V, E.card ≤ m ∧ ∀ z ∉ E, c (W z) = c z := by
  let out := fun i => exits W (univ.filter fun z => c z = i)
  refine ⟨univ.biUnion out,?_,?_⟩
  · refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ 1
      (fun i _ => block_exits (h i))).trans ?_)
    simp
  · intro z hz
    by_contra hne
    apply hz
    exact mem_biUnion.mpr ⟨c z,mem_univ _,mem_filter.mpr
      ⟨by simp, fun he => hne (mem_filter.mp he).2⟩⟩

theorem thin_of_blocks (h : BlockColors W c k) :
    Thin c ((2 : ℝ) * k / Fintype.card V) := by
  intro i
  unfold fraction
  rw [Fintype.card_subtype]
  exact div_le_div_of_nonneg_right (by exact_mod_cast (h i).1) (by positivity)

open Filter Topology

/-- Use floor(N/d) as block size. Once N is at least d, a fixed alphabet
with 2d+1 colors suffices and each color has frequency at most 2/d. -/
theorem fixed_alphabet {d N : ℕ} (hd : 0 < d) (hN : d ≤ N) (W : Perm (Fin N)) :
    ∃ c : Fin N → Fin (2*d+1), BlockColors W c (N/d) ∧ Thin c (2 / (d : ℝ)) := by
  let k := N / d
  have hk : 0 < k := Nat.div_pos hN hd
  have hle : d * k ≤ N := Nat.mul_div_le _ _
  have hm : Fintype.card (Fin N) + k ≤ (2*d+1)*k := by
    rw [Fintype.card_fin]
    have hm' : N < d * k + d := by
      have hmod := Nat.mod_lt N hd
      have e : N % d + d * k = N := Nat.mod_add_div N d
      omega
    have hdk : d ≤ d * k := Nat.le_mul_of_pos_right _ hk
    rw [Nat.add_mul, Nat.mul_assoc, Nat.one_mul]
    omega
  obtain ⟨c,hc⟩ := block_colors W hk hm
  refine ⟨c,hc,?_⟩
  intro i
  refine (thin_of_blocks hc i).trans ?_
  rw [Fintype.card_fin]
  have hp : 0 < N := hd.trans_le hN
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hcast : (d : ℝ) * k ≤ (N : ℝ) := by exact_mod_cast hle
  linarith

theorem cycle_covers {n : ℕ} [NeZero n] (w : Fin n → Bool) (b : Bool) :
    FineCovers w b (fun N (P : Perm (Fin N)) => (FerayConjugatePowerWord.Cycles.cycleCount P : ℝ)) := by
  intro ρ hp
  have sm : Tendsto (fun d : ℕ => (2 : ℝ) / d) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨d,hd,hsmall⟩ := ((eventually_gt_atTop (0 : ℕ)).and (sm.eventually (gt_mem_nhds hp))).exists
  refine ⟨2*d+1,2*d+1,Nat.succ_pos _,?_⟩
  filter_upwards [eventually_ge_atTop d] with N hN
  intro W
  obtain ⟨c,hc,ht⟩ := fixed_alphabet hd hN W
  obtain ⟨E,hE,he⟩ := boundary_of_blocks hc
  refine ⟨c,E,hE,he,fun z => (ht z).trans hsmall.le,?_⟩
  convert cycle_color_stable (regions_of_blocks hc) w b hp.le using 1
  congr!

/-- Under the word law, the expected cycle-count change from one independent
right switch per occurrence of b tends to zero. All endpoints are sampled with
replacement, and the number of cycles includes fixed points. -/
theorem cycle_drift_tendsto_zero {n : ℕ} [NeZero n] {w : Fin n → Bool}
    (hw : NonPower w) (b : Bool) :
    Tendsto (fun N => drift w b (fun P : Perm (Fin N) =>
      (FerayConjugatePowerWord.Cycles.cycleCount P : ℝ))) atTop (𝓝 0) :=
  drift_tendsto_zero hw (Nat.cast_nonneg n)
    (Eventually.of_forall (cycles_bounded w b)) (cycle_covers w b)

end
end FerayNonpower
