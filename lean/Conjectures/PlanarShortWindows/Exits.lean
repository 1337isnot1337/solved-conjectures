import Conjectures.PlanarShortWindows.Miss

/-! # Restarting at an exit, and leaving a large disk

Events decided by the walk up to its `E`-th exit are separated from what follows. In particular the
number of exits made before the walk leaves the disk of radius `G` is compared with a geometric
variable on every event known at the `E`-th exit. -/

open MeasureTheory Set Filter
open scoped Topology Real

namespace PlanarShortWindows

lemma Pr_mono_ae {A B : Set Steps} (h : ∀ᵐ ω ∂W, ω ∈ A → ω ∈ B) : Pr A ≤ Pr B :=
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h)

lemma ae_of_Pr_one {A : Set Steps} (hm : MeasurableSet A) (h : 1 ≤ Pr A) : ∀ᵐ ω ∂W, ω ∈ A := by
  have h1 := Pr_compl hm
  exact (measureReal_eq_zero_iff).1 (le_antisymm (show Pr Aᶜ ≤ 0 by linarith) (Pr_nonneg Aᶜ))

@[simp] lemma pos_zero (ω : Steps) : pos ω 0 = 0 := by simp [pos]

lemma pos_succ (ω : Steps) (i : ℕ) : pos ω (i + 1) = pos ω i + vec (ω i) := Finset.sum_range_succ _ _

lemma dep_pos (i : ℕ) : Dep i (fun ω => pos ω i) := fun ω ω' h =>
  Finset.sum_congr rfl fun j hj => by rw [h j (Finset.mem_range.1 hj)]

lemma pos_shift (ω : Steps) (i j : ℕ) : pos ω (i + j) = pos ω i + pos (shift i ω) j := by
  simp [pos, Finset.sum_range_add, shift]

lemma run_x (r : ℝ) (i : ℕ) (s : St) (ω : Steps) : (run (nx r) i s ω).x = s.x + pos ω i := by
  induction i with
  | zero => simp
  | succ i ih => rw [run_succ, pos_succ, ← add_assoc, ← ih]; rfl

@[simp] lemma run_x₀ (r : ℝ) (i : ℕ) (ω : Steps) : (run (nx r) i st₀ ω).x = pos ω i := by
  rw [run_x]; simp [st₀]

lemma c_succ (r : ℝ) (i : ℕ) (s : St) (ω : Steps) :
    (run (nx r) i s ω).c ≤ (run (nx r) (i + 1) s ω).c ∧
    (run (nx r) (i + 1) s ω).c ≤ (run (nx r) i s ω).c + 1 := by
  rw [run_succ]; simp only [nx]; split_ifs <;> constructor <;> omega

lemma c_mono (r : ℝ) (s : St) (ω : Steps) : Monotone fun i => (run (nx r) i s ω).c :=
  monotone_nat_of_le_succ fun i => (c_succ r i s ω).1

/-- The `E`-th exit takes place at time `k`. -/
def First (r : ℝ) (E k : ℕ) (ω : Steps) : Prop :=
  E ≤ (run (nx r) k st₀ ω).c ∧ ∀ l < k, ¬ E ≤ (run (nx r) l st₀ ω).c

lemma dep_runle (r : ℝ) {l k : ℕ} (h : l ≤ k) (s : St) : Dep k (run (nx r) l s) := (dep_run _ l s).mono h

lemma dep_first (r : ℝ) (E k : ℕ) : Dep k (First r E k) := by
  intro ω ω' h
  have e : ∀ l ≤ k, run (nx r) l st₀ ω = run (nx r) l st₀ ω' := fun l hl => dep_runle r hl st₀ ω ω' h
  refine propext (and_congr (by rw [e k le_rfl]) (forall₂_congr fun l hl => by rw [e l hl.le]))

lemma First.exit {r : ℝ} (hr : 0 ≤ r) {E k : ℕ} (hE : 1 ≤ E) {ω : Steps} (h : First r E k ω) :
    Exit r (run (nx r) k st₀ ω) ∧ (run (nx r) k st₀ ω).c = E := by
  cases k with
  | zero => have := h.1; simp [st₀] at this; omega
  | succ k =>
    have h1 := h.1
    have h2 := h.2 k (by omega)
    have hg := run_inv (I := Good r) (nx r) (fun s e => good_nx hr s e) (good_st₀ hr) ω k
    rw [run_succ] at h1 ⊢
    set s := run (nx r) k st₀ ω
    simp only [nx] at h1 ⊢
    split_ifs at h1 with h3
    · refine ⟨⟨by simp [h3.1, h3.2], h3.2, ?_⟩, by simp only [h3, and_self, ite_true]; omega⟩
      exact (nm_step_le _ _).trans (by linarith [hg.2 h3.1])
    · exact absurd h1 h2

lemma First.unique {r : ℝ} {E k l : ℕ} {ω : Steps} (h : First r E k ω) (h' : First r E l ω) : k = l := by
  rcases lt_trichotomy k l with h1 | h1 | h1
  · exact absurd h.1 (h'.2 k h1)
  · exact h1
  · exact absurd h'.1 (h.2 l h1)

lemma exists_first {r : ℝ} {E : ℕ} {ω : Steps} {j : ℕ} (h : E ≤ (run (nx r) j st₀ ω).c) :
    ∃ k ≤ j, First r E k ω := by
  classical
  have h' : ∃ j, E ≤ (run (nx r) j st₀ ω).c := ⟨j, h⟩
  exact ⟨Nat.find h', Nat.find_min' h' h, Nat.find_spec h', fun l hl => Nat.find_min h' hl⟩

lemma first_as {r : ℝ} (hr : 2 ≤ r) (E : ℕ) : ∀ᵐ ω ∂W, ∃ k, First r E k ω := by
  filter_upwards [ae_of_Pr_one (meas_Ev _ _) (exits_as hr E (Or.inl rfl)).ge] with ω ⟨j, hj, hl⟩
  exact ⟨j, hj.1, hl⟩

/-- The sites of `V` not visited up to time `k`. -/
def unv (V : Finset Site) (k : ℕ) (ω : Steps) : Finset Site := V.filter fun y => ∀ j ≤ k, pos ω j ≠ y

lemma dep_unv (V : Finset Site) (k : ℕ) : Dep k (unv V k) := by
  intro ω ω' h
  refine Finset.filter_congr fun y _ => forall₂_congr fun j hj => ?_
  have e : pos ω j = pos ω' j := (dep_pos j).mono hj ω ω' h
  rw [e]

lemma unv_anti (V : Finset Site) {k l : ℕ} (h : k ≤ l) (ω : Steps) : unv V l ω ⊆ unv V k ω :=
  Finset.monotone_filter_right _ fun _ _ h1 j hj => h1 j (hj.trans h)

/-- The sites of `V` missed until the `E`-th exit. -/
noncomputable def mis (r : ℝ) (V : Finset Site) (E : ℕ) (ω : Steps) : Finset Site :=
  open Classical in V.filter fun y => ω ∈ Miss r {y} E st₀

lemma mem_miss_iff {r : ℝ} {E k : ℕ} {ω : Steps} (h : First r E k ω) (A : Finset Site) :
    ω ∈ Miss r A E st₀ ↔ ∀ j ≤ k, pos ω j ∉ A := by
  constructor
  · rintro ⟨j, ⟨hp, hq⟩, hl⟩ i hi
    rw [run_x₀] at hq
    have hj : E ≤ (run (nx r) j st₀ ω).c := by
      rcases hp with hp | hp
      · rw [run_x₀] at hp; exact absurd hp hq
      · exact hp
    have hkj : k ≤ j := by by_contra h1; exact h.2 j (not_le.1 h1) hj
    rcases (hi.trans hkj).lt_or_eq with h1 | h1
    · intro h2; exact hl i h1 (Or.inl (by rw [run_x₀]; exact h2))
    · rw [h1]; exact hq
  · intro H
    refine ⟨k, ⟨Or.inr h.1, by simpa using H k le_rfl⟩, fun l hl hp => ?_⟩
    rcases hp with hp | hp
    · rw [run_x₀] at hp; exact H l hl.le hp
    · exact h.2 l hl hp

lemma mis_eq {r : ℝ} {E k : ℕ} {ω : Steps} (h : First r E k ω) (V : Finset Site) :
    mis r V E ω = unv V k ω := by
  classical
  refine Finset.filter_congr fun y _ => ?_
  rw [mem_miss_iff h]; simp

lemma meas_miss (r : ℝ) (A : Finset Site) (E : ℕ) (s : St) : MeasurableSet (Miss r A E s) := meas_Ev _ _

lemma meas_mis (r : ℝ) (V : Finset Site) (E : ℕ) (Q : Finset Site → Prop) :
    MeasurableSet {ω | Q (mis r V E ω)} := by
  classical
  have : {ω | Q (mis r V E ω)} = ⋃ T ∈ V.powerset.filter Q, ⋂ y ∈ V,
      (if y ∈ T then Miss r {y} E st₀ else (Miss r {y} E st₀)ᶜ) := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, mem_iInter, Finset.mem_filter, Finset.mem_powerset, exists_prop]
    constructor
    · intro h
      refine ⟨mis r V E ω, ⟨Finset.filter_subset _ _, h⟩, fun y hy => ?_⟩
      by_cases h1 : ω ∈ Miss r {y} E st₀ <;> simp [mis, hy, h1]
    · rintro ⟨T, ⟨hT, hQ⟩, h⟩
      have : mis r V E ω = T := by
        ext y
        by_cases hy : y ∈ V
        · have := h y hy
          by_cases h1 : y ∈ T <;> simp_all [mis]
        · exact ⟨fun h1 => absurd (Finset.filter_subset _ _ h1) hy, fun h1 => absurd (hT h1) hy⟩
      rw [this]; exact hQ
  rw [this]
  refine MeasurableSet.biUnion (Finset.countable_toSet _) fun T _ =>
    MeasurableSet.biInter (Finset.countable_toSet _) fun y _ => ?_
  split_ifs
  · exact meas_miss ..
  · exact (meas_miss ..).compl

/-- **Restart at the `E`-th exit**, upper bound. -/
lemma exit_le {r : ℝ} (hr : 2 ≤ r) {E : ℕ} (hE : 1 ≤ E) (V : Finset Site)
    {P : Finset Site → Prop} {Q : Finset Site → St → Set Steps} {ε : ℝ}
    (hm : ∀ T s, MeasurableSet (Q T s))
    (h : ∀ T, T ⊆ V → P T → ∀ s, Exit r s → s.c = E → Pr (Q T s) ≤ ε) {U : Set Steps}
    (hU : ∀ k ω, First r E k ω → ω ∈ U → P (unv V k ω) ∧
      shift k ω ∈ Q (unv V k ω) (run (nx r) k st₀ ω)) :
    Pr U ≤ ε * Pr {ω | P (mis r V E ω)} := by
  classical
  have hr0 : 0 ≤ r := by linarith
  have h1 := restart_le (ε := ε) (D := fun k => {ω | First r E k ω ∧ P (unv V k ω)})
    (Q := fun k ω => if First r E k ω ∧ P (unv V k ω) then Q (unv V k ω) (run (nx r) k st₀ ω) else ∅)
    (fun k ω ω' hω => by
      change (First r E k ω ∧ P (unv V k ω)) = (First r E k ω' ∧ P (unv V k ω'))
      rw [dep_first r E k ω ω' hω, dep_unv V k ω ω' hω])
    (fun k ω ω' hω => by
      simp only
      rw [dep_first r E k ω ω' hω, dep_unv V k ω ω' hω, dep_run (nx r) k st₀ ω ω' hω])
    (fun k ω => by split_ifs; exacts [hm _ _, MeasurableSet.empty])
    (fun i j hij => Set.disjoint_left.2 fun ω h1 h2 => hij (h1.1.unique h2.1))
    (fun k ω hω => by
      have hω' : First r E k ω ∧ P (unv V k ω) := hω
      rw [ite_eq_left hω']
      have := hω'.1.exit hr0 hE
      exact h _ (Finset.filter_subset _ _) hω'.2 _ this.1 this.2)
  have h2 : Pr (⋃ k, {ω | First r E k ω ∧ P (unv V k ω)}) = Pr {ω | P (mis r V E ω)} := by
    refine measureReal_congr ?_
    filter_upwards [first_as hr E] with ω ⟨k, hk⟩
    refine propext ?_
    simp only [mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨l, hl, hP⟩; rw [mis_eq hl]; exact hP
    · intro hP; exact ⟨k, hk, by rw [← mis_eq hk]; exact hP⟩
  rw [h2] at h1
  refine le_trans ?_ h1
  refine Pr_mono_ae ?_
  filter_upwards [first_as hr E] with ω ⟨k, hk⟩ hω
  have := hU k ω hk hω
  exact ⟨k, ⟨hk, this.1⟩, by simp only [hk, this.1, and_self, ite_true]; exact this.2⟩

/-- **Restart at the `E`-th exit**, lower bound, for an event `P` known at that exit. -/
lemma exit_ge {r : ℝ} (hr : 2 ≤ r) {E : ℕ} (hE : 1 ≤ E)
    {P : ℕ → Steps → Prop} (hP : ∀ k, Dep k (P k)) {Q : St → Set Steps} {ε : ℝ}
    (hm : ∀ s, MeasurableSet (Q s)) (h : ∀ s, Exit r s → s.c = E → ε ≤ Pr (Q s)) {U : Set Steps}
    (hU : ∀ k ω, First r E k ω → P k ω → shift k ω ∈ Q (run (nx r) k st₀ ω) → ω ∈ U) :
    ε * Pr {ω | ∃ k, First r E k ω ∧ P k ω} ≤ Pr U := by
  have h1 := restart_ge (ε := ε) (D := fun k => {ω | First r E k ω ∧ P k ω})
    (Q := fun k ω => Q (run (nx r) k st₀ ω))
    (fun k ω ω' hω => by
      change (First r E k ω ∧ P k ω) = (First r E k ω' ∧ P k ω')
      rw [dep_first r E k ω ω' hω, hP k ω ω' hω])
    (fun k => (dep_run (nx r) k st₀).comp Q)
    (fun k ω => hm _)
    (fun i j hij => Set.disjoint_left.2 fun ω h1 h2 => hij (h1.1.unique h2.1))
    (fun k ω hω => by
      have := (hω : First r E k ω ∧ P k ω).1.exit (by linarith) hE
      exact h _ this.1 this.2)
  have h2 : {ω | ∃ k, First r E k ω ∧ P k ω} = ⋃ k, {ω | First r E k ω ∧ P k ω} := by
    ext ω; simp
  rw [h2]
  refine h1.trans (Pr_mono ?_)
  rintro ω ⟨k, hk, hq⟩; exact hU k ω hk.1 hk.2 hq

/-! ### Leaving the disk of radius `G` -/

/-- The first time outside the disk of radius `G` (zero if there is none). -/
noncomputable def tau (G : ℝ) (ω : Steps) : ℕ := sInf {i | G < nm (pos ω i)}

/-- The number of exits before leaving the disk of radius `G`. -/
noncomputable def Cnt (r G : ℝ) (ω : Steps) : ℕ := (run (nx r) (tau G ω) st₀ ω).c

lemma tau_spec {G : ℝ} {ω : Steps} (h : ∃ i, G < nm (pos ω i)) :
    G < nm (pos ω (tau G ω)) ∧ ∀ j < tau G ω, nm (pos ω j) ≤ G :=
  ⟨Nat.sInf_mem (s := {i | G < nm (pos ω i)}) h, fun _ hj => not_lt.1 (Nat.notMem_of_lt_sInf hj)⟩

lemma tau_unique {G : ℝ} {ω : Steps} {i : ℕ} (h : G < nm (pos ω i)) (h' : ∀ j < i, nm (pos ω j) ≤ G) :
    tau G ω = i := by
  have h1 := tau_spec ⟨i, h⟩
  rcases lt_trichotomy (tau G ω) i with h2 | h2 | h2
  · linarith [h' _ h2, h1.1]
  · exact h2
  · linarith [h1.2 _ h2]

lemma leave_as {G : ℝ} (hG : 0 ≤ G) : ∀ᵐ ω ∂W, ∃ i, G < nm (pos ω i) := by
  have h := live_ball_tendsto (nx := nx 1) (p := fun s => G < nm s.x) St.x (fun _ _ => rfl) hG
    (fun s h => not_lt.1 h) (s := st₀) (by simp [st₀]; linarith)
  have hm : MeasurableSet {ω : Steps | ∃ i, G < nm (pos ω i)} := by
    rw [show {ω : Steps | ∃ i, G < nm (pos ω i)} = ⋃ i, {ω | G < nm (pos ω i)} by ext; simp]
    exact MeasurableSet.iUnion fun i => ((dep_pos i).comp fun x => G < nm x).measurableSet
  have h0 : Pr {ω : Steps | ∃ i, G < nm (pos ω i)}ᶜ ≤ 0 := by
    refine ge_of_tendsto' h fun i => Pr_mono fun ω hω => ?_
    rcases frz_cases (nx := nx 1) (p := fun s => G < nm s.x) i st₀ ω with ⟨j, _, _, h1, _⟩ | ⟨e, h1⟩
    · rw [run_x₀] at h1; exact absurd ⟨j, h1⟩ hω
    · change ¬ _; rw [e]; exact h1 i le_rfl
  exact (measureReal_eq_zero_iff).1 (le_antisymm h0 (Pr_nonneg _))

/-- Reaching the `E`-th exit before leaving the disk of radius `G` means `E ≤ Cnt`. -/
lemma le_Cnt_iff {r G : ℝ} (hr : 0 ≤ r) {E : ℕ} (hE : 1 ≤ E) {ω : Steps}
    (h : ∃ i, G < nm (pos ω i)) :
    E ≤ Cnt r G ω ↔ ω ∈ Ev (nx r) (stopG G E) (fun s => E ≤ s.c) st₀ := by
  have ht := tau_spec h
  constructor
  · intro hc
    obtain ⟨k, hk, hf⟩ := exists_first hc
    refine ⟨k, ⟨Or.inr hf.1, hf.1⟩, fun l hl hp => ?_⟩
    rcases hp with hp | hp
    · rw [run_x₀] at hp; linarith [ht.2 l (by omega)]
    · exact hf.2 l hl hp
  · rintro ⟨j, ⟨_, hq⟩, hl⟩
    have hf : First r E j ω := ⟨hq, fun l h1 h2 => hl l h1 (Or.inr h2)⟩
    have hx := (hf.exit hr hE).1.2.2
    rw [run_x₀] at hx
    have : j ≤ tau G ω := by
      by_contra h1
      exact hl _ (not_le.1 h1) (Or.inl (by rw [run_x₀]; exact ht.1))
    exact hq.trans (c_mono r st₀ ω this)

lemma Pr_Cnt_eq {r G : ℝ} (hr : 0 ≤ r) (hrG : 2 * r + 1 ≤ G) {E : ℕ} (hE : 1 ≤ E) :
    Pr {ω | E ≤ Cnt r G ω} = Pr (Ev (nx r) (stopG G E) (fun s => E ≤ s.c) st₀) := by
  refine measureReal_congr ?_
  filter_upwards [leave_as (G := G) (by linarith)] with ω hω
  exact propext (le_Cnt_iff hr hE hω)

lemma Pr_Cnt_le {r G : ℝ} (hr : 2 ≤ r) (hrG : 2 * r + 1 ≤ G) (hd : 2 * eps r ≤ al G - al (2 * r))
    {E : ℕ} (hE : 1 ≤ E) : Pr {ω | E ≤ Cnt r G ω} ≤ lamU r G ^ (E - 1) := by
  rw [Pr_Cnt_eq (by linarith) hrG hE]
  exact (count_le hr hrG (by linarith [eps_nonneg (r := r) (by linarith)]) E).1

lemma Pr_Cnt_ge {r G : ℝ} (hr : 2 ≤ r) (hrG : 2 * r + 1 ≤ G) (hd : 2 * eps r ≤ al G - al (2 * r))
    {E : ℕ} (hE : 1 ≤ E) : lamL r G ^ (E - 1) ≤ Pr {ω | E ≤ Cnt r G ω} := by
  rw [Pr_Cnt_eq (by linarith) hrG hE]
  exact (count_ge hr hrG hd E).1

/-- **The escape estimate.** On an event `P` known at the `E`-th exit, the probability that this is
the last exit before leaving the disk of radius `G` is at most `1 - lamL r G` times that of `P`. -/
lemma escape_le {r G : ℝ} (hr : 2 ≤ r) (hrG : 2 * r + 1 ≤ G) (hd : 2 * eps r ≤ al G - al (2 * r))
    {E : ℕ} (hE : 1 ≤ E) (V : Finset Site) (P : Finset Site → Prop) :
    Pr {ω | Cnt r G ω = E ∧ P (mis r V E ω)} ≤ (1 - lamL r G) * Pr {ω | P (mis r V E ω)} := by
  have hr0 : 0 ≤ r := by linarith
  have h1 : Pr {ω | Cnt r G ω = E ∧ P (mis r V E ω)} ≤
      Pr {ω | (∃ i, G < nm (pos ω i)) ∧ Cnt r G ω = E ∧ P (mis r V E ω)} := by
    refine Pr_mono_ae ?_
    filter_upwards [leave_as (G := G) (by linarith)] with ω hω h using ⟨hω, h⟩
  refine h1.trans (exit_le hr hE V (P := P)
    (Q := fun _ s => (Ev (nx r) (stopG G (E + 1)) (fun s => E + 1 ≤ s.c) s)ᶜ)
    (fun _ s => (meas_Ev _ _).compl) ?_ ?_)
  · intro T _ _ s hs hc
    rw [Pr_compl (meas_Ev _ _)]
    have := (count_ge hr hrG hd (E + 1)).2 s hs
    rw [hc, Nat.add_sub_cancel_left, pow_one] at this
    linarith
  · rintro k ω hf ⟨hi, hc, hP⟩
    rw [mis_eq hf] at hP
    refine ⟨hP, fun hev => ?_⟩
    have h2 : E + 1 ≤ Cnt r G ω := by
      rw [le_Cnt_iff hr0 (by omega) hi]
      have ht := tau_spec hi
      have hk : k ≤ tau G ω := by
        by_contra h3
        exact hf.2 _ (not_le.1 h3) (by rw [← hc]; exact le_rfl)
      obtain ⟨j, ⟨_, hq⟩, hl⟩ := hev
      rw [← run_add] at hq
      refine ⟨k + j, ⟨Or.inr hq, hq⟩, fun l hl' hp => ?_⟩
      by_cases h4 : l < k
      · rcases hp with hp | hp
        · rw [run_x₀] at hp; linarith [ht.2 l (by omega)]
        · exact hf.2 l h4 (by omega)
      · obtain ⟨i, rfl⟩ : ∃ i, l = k + i := ⟨l - k, by omega⟩
        rw [run_add] at hp
        exact hl i (by omega) hp
    omega

/-- The sites of `V` not visited before leaving the disk of radius `G`. -/
noncomputable def unvG (G : ℝ) (V : Finset Site) (ω : Steps) : Finset Site := unv V (tau G ω) ω

/-- The sites not visited before leaving are those missed until the last exit before leaving. -/
lemma unvG_eq {r G : ℝ} (hr : 0 ≤ r) (hrG : 2 * r + 1 ≤ G) {V : Finset Site}
    (hV : ∀ y ∈ V, nm y ≤ r / 2) {ω : Steps} (h : ∃ i, G < nm (pos ω i)) :
    1 ≤ Cnt r G ω ∧ unvG G V ω = mis r V (Cnt r G ω) ω := by
  have ht := tau_spec h
  have hgood := fun i => run_inv (I := Good r) (nx r) (fun s e => good_nx hr s e) (good_st₀ hr) ω i
  -- the phase at the time of leaving is `out`
  have hout : (run (nx r) (tau G ω) st₀ ω).out = true := by
    by_contra h1
    have := (hgood (tau G ω)).2 (by simpa using h1)
    rw [run_x₀] at this; linarith
  have hc : ∀ i, (run (nx r) i st₀ ω).out = true → 1 ≤ (run (nx r) i st₀ ω).c := by
    intro i
    induction i with
    | zero => intro h; simp [st₀] at h
    | succ i ih =>
      rw [run_succ]
      set s := run (nx r) i st₀ ω
      intro ho
      simp only [nx] at ho ⊢
      cases hs : s.out
      · simp [hs] at ho; simp [ho]
      · simp; exact ih hs
  have h1 : 1 ≤ Cnt r G ω := hc _ hout
  refine ⟨h1, ?_⟩
  obtain ⟨k, hk, hf⟩ := exists_first (E := Cnt r G ω) (j := tau G ω) le_rfl
  rw [mis_eq hf, unvG]
  refine Finset.Subset.antisymm (unv_anti V hk ω) ?_
  -- between the last exit and leaving, the walk stays outside the smaller disk
  have key : ∀ j, k ≤ j → j ≤ tau G ω → (run (nx r) j st₀ ω).out = true := by
    intro j hj
    have hcon : ∀ i, k ≤ i → i ≤ tau G ω → (run (nx r) i st₀ ω).c = Cnt r G ω := fun i h1 h2 =>
      le_antisymm (c_mono r st₀ ω h2) (hf.1.trans (c_mono r st₀ ω h1))
    -- once inside, the walk would need another exit
    intro hj2
    by_contra hin
    have hstay : ∀ i, j ≤ i → i ≤ tau G ω → (run (nx r) i st₀ ω).out = false := by
      intro i hi
      induction i, hi using Nat.le_induction with
      | base => intro _; simpa using hin
      | succ i hi ih =>
        intro hi2
        have h3 := ih (by omega)
        have h4 := hcon (i + 1) (by omega) hi2
        have h5 := hcon i (by omega) (by omega)
        rw [run_succ] at h4 ⊢
        set s := run (nx r) i st₀ ω
        simp only [nx, h3, true_and, Bool.false_eq_true, ite_false] at h4 ⊢
        split_ifs at h4 with h6
        · omega
        · simpa using h6
    have := hstay (tau G ω) hj2 le_rfl
    rw [hout] at this; cases this
  intro y hy
  rw [unv, Finset.mem_filter] at hy ⊢
  refine ⟨hy.1, fun j hj hxy => ?_⟩
  by_cases h3 : j ≤ k
  · exact hy.2 j h3 hxy
  · have h4 := (hgood j).1 (key j (by omega) hj)
    rw [run_x₀, hxy] at h4
    linarith [hV y hy.1]

lemma mis_anti {r : ℝ} (hr : 2 ≤ r) (V : Finset Site) {E E' : ℕ} (h : E ≤ E') :
    ∀ᵐ ω ∂W, mis r V E' ω ⊆ mis r V E ω := by
  filter_upwards [first_as hr E, first_as hr E'] with ω ⟨k, hk⟩ ⟨l, hl⟩
  rw [mis_eq hk, mis_eq hl]
  refine unv_anti V ?_ ω
  by_contra h1
  exact hk.2 l (not_le.1 h1) (h.trans hl.1)

end PlanarShortWindows
