import Conjectures.SmallClassUniversal.Labels

/-!
# Balls without short closed walks

If the balls of radius `r` around `u` and `u'` contain no closed walk of length at most `2r+1`
without immediate reversals, and the vertices carry labels such that the label of a vertex determines
how many neighbours of each label it has, then the two rooted balls are isomorphic as soon as `u`
and `u'` have the same label (`rootedBallIso_of_labels`).  The file also contains the simpler
criterion `rootedBallIso_of_equiv` for a bijection that respects adjacency at all vertices of the
ball.
-/

namespace SmallClassUniversal

open Set

variable {V W Λ : Type} {G : SimpleGraph V} {G' : SimpleGraph W}

/-- A bijection that respects adjacency at the vertices of a ball gives a rooted isomorphism. -/
theorem rootedBallIso_of_equiv (e : V ≃ W) (u : V) (r : ℕ)
    (he : ∀ a ∈ ball G u r, ∀ b, (G'.Adj (e a) (e b) ↔ G.Adj a b)) :
    RootedBallIso G u G' (e u) r := by
  have h1 : ∀ k ≤ r, ∀ a, (e a ∈ ball G' (e u) k ↔ a ∈ ball G u k) := by
    intro k
    induction k with
    | zero => intro _ a; rw [mem_ball_zero, mem_ball_zero, e.injective.eq_iff]
    | succ k ih =>
      intro hk a
      rw [mem_ball_succ, mem_ball_succ, ih (by omega)]
      refine or_congr Iff.rfl ⟨?_, ?_⟩
      · rintro ⟨b, hb, h⟩
        obtain ⟨b, rfl⟩ := e.surjective b
        rw [ih (by omega)] at hb
        exact ⟨b, hb, (he b (ball_mono (by omega) hb) a).1 h⟩
      · rintro ⟨b, hb, h⟩
        exact ⟨e b, (ih (by omega) b).2 hb, (he b (ball_mono (by omega) hb) a).2 h⟩
  refine rootedBallIso_iff.2 ⟨e, rfl, fun a ha => (h1 r le_rfl a).2 ha,
    fun a _ b _ h => e.injective h, fun b hb => ?_, fun a ha b _ => he a ha b⟩
  obtain ⟨a, rfl⟩ := e.surjective b
  exact ⟨a, (h1 r le_rfl a).1 hb, rfl⟩

/-- The ball of radius `r` around `u` contains no closed walk at `u` of positive length at most
`2 r + 1` without immediate reversals. -/
def TreeLike (G : SimpleGraph V) (u : V) (r : ℕ) : Prop :=
  ∀ (p : ℕ → V) (L : ℕ), 1 ≤ L → L ≤ 2 * r + 1 → p 0 = u → (∀ i ≤ L, p i ∈ ball G u r) →
    (∀ i < L, G.Adj (p i) (p (i + 1))) → (∀ i, i + 2 ≤ L → p i ≠ p (i + 2)) → p L ≠ p 0

theorem sphere_unique {u a : V} {k l : ℕ} (hk : a ∈ sphere G u k) (hl : a ∈ sphere G u l) :
    k = l := by
  rcases lt_trichotomy k l with h | h | h
  · exact absurd hk.1 (hl.2 k h)
  · exact h
  · exact absurd hl.1 (hk.2 l h)

theorem mem_sphere_succ {u w : V} {k : ℕ} (h : w ∈ ball G u (k + 1)) (h' : w ∉ ball G u k) :
    w ∈ sphere G u (k + 1) :=
  ⟨h, fun _ hj hm => h' (ball_mono (by omega) hm)⟩

theorem mem_sphere_of_adj {u a w : V} {k : ℕ} (ha : a ∈ ball G u k) (hw : w ∉ ball G u k)
    (h : G.Adj a w) : a ∈ sphere G u k :=
  ⟨ha, fun _ hj hm => hw (ball_mono (by omega) (mem_ball_succ_of_adj hm h))⟩

/-- A shortest walk from `u`. -/
theorem exists_geodesic {u : V} : ∀ {k : ℕ} {w : V}, w ∈ sphere G u k →
    ∃ p : ℕ → V, p k = w ∧ (∀ i ≤ k, p i ∈ sphere G u i) ∧ ∀ i < k, G.Adj (p i) (p (i + 1)) := by
  classical
  intro k
  induction k with
  | zero =>
    intro w hw
    refine ⟨fun _ => w, rfl, fun i hi => ?_, fun i hi => by omega⟩
    obtain rfl : i = 0 := by omega
    exact hw
  | succ k ih =>
    intro w hw
    have hw' := hw.2 k (by omega)
    rcases mem_ball_succ.1 hw.1 with h | ⟨a, ha, h⟩
    · exact absurd h hw'
    obtain ⟨p, h1, h2, h3⟩ := ih (mem_sphere_of_adj ha hw' h)
    refine ⟨fun i => if i ≤ k then p i else w, by simp, fun i hi => ?_, fun i hi => ?_⟩
    · rcases Nat.lt_or_ge k i with h | h
      · obtain rfl : i = k + 1 := by omega
        simpa using hw
      · simpa [h] using h2 i h
    · rcases Nat.lt_or_ge i k with h' | h'
      · simpa [h'.le, Nat.succ_le_of_lt h'] using h3 i h'
      · obtain rfl : i = k := by omega
        simpa [h1] using h

theorem TreeLike.join {u : V} {r m n : ℕ} (hT : TreeLike G u r) {p p' : ℕ → V}
    (hp : ∀ i ≤ m, p i ∈ sphere G u i) (hpa : ∀ i < m, G.Adj (p i) (p (i + 1)))
    (hp' : ∀ i ≤ n, p' i ∈ sphere G u i) (hpa' : ∀ i < n, G.Adj (p' i) (p' (i + 1)))
    (hmr : m ≤ r) (hnr : n ≤ r) (hadj : G.Adj (p m) (p' n)) (hmn : n ≤ m) (hnm : m ≤ n + 1)
    (hne : m = n + 1 → p n ≠ p' n) : False := by
  have h0 : p 0 = u := mem_ball_zero.1 (hp 0 (by omega)).1
  have h0' : p' 0 = u := mem_ball_zero.1 (hp' 0 (by omega)).1
  have hdiff : ∀ {a b : V} {i j : ℕ}, a ∈ sphere G u i → b ∈ sphere G u j → i ≠ j → a ≠ b := by
    rintro a b i j ha hb hij rfl
    exact hij (sphere_unique ha hb)
  let q : ℕ → V := fun i => if i ≤ m then p i else p' (m + n + 1 - i)
  have hq1 : ∀ i ≤ m, q i = p i := fun i hi => by simp [q, hi]
  have hq2 : ∀ i, m < i → q i = p' (m + n + 1 - i) := fun i hi => by simp [q, Nat.not_le.2 hi]
  refine hT q (m + n + 1) (by omega) (by omega) ?_ ?_ ?_ ?_ ?_
  · rw [hq1 0 (by omega), h0]
  · intro i hi
    rcases Nat.lt_or_ge m i with h | h
    · rw [hq2 i h]; exact ball_mono (by omega) (hp' (m + n + 1 - i) (by omega)).1
    · rw [hq1 i h]; exact ball_mono (by omega) (hp i h).1
  · intro i hi
    rcases lt_trichotomy i m with h | h | h
    · rw [hq1 i h.le, hq1 (i + 1) h]; exact hpa i h
    · subst h
      rw [hq1 i le_rfl, hq2 (i + 1) (by omega), show i + n + 1 - (i + 1) = n by omega]
      exact hadj
    · rw [hq2 i h, hq2 (i + 1) (by omega)]
      have := (hpa' (m + n + 1 - (i + 1)) (by omega)).symm
      rwa [show m + n + 1 - (i + 1) + 1 = m + n + 1 - i by omega] at this
  · intro i hi
    rcases Nat.lt_or_ge m i with h | h
    · rw [hq2 i h, hq2 (i + 2) (by omega)]
      exact hdiff (hp' _ (by omega)) (hp' _ (by omega)) (by omega)
    · rw [hq1 i h]
      rcases Nat.lt_or_ge m (i + 2) with h' | h'
      · rw [hq2 _ h']
        rcases Nat.eq_or_lt_of_le h with rfl | h''
        · exact hdiff (hp _ le_rfl) (hp' _ (by omega)) (by omega)
        · obtain rfl : m = i + 1 := by omega
          rw [show i + 1 + n + 1 - (i + 2) = n by omega]
          by_cases hin : i = n
          · subst hin; exact hne rfl
          · exact hdiff (hp i h) (hp' n le_rfl) hin
      · rw [hq1 _ h']
        exact hdiff (hp i h) (hp _ h') (by omega)
  · rw [hq1 0 (by omega), h0]
    by_cases hn : m + n + 1 ≤ m
    · omega
    · rw [hq2 _ (by omega), Nat.sub_self, h0']

theorem TreeLike.parent_unique {u : V} {r k : ℕ} (hT : TreeLike G u r) (hk : k + 1 ≤ r) {w a a' : V}
    (hw : w ∉ ball G u k) (ha : a ∈ ball G u k) (ha' : a' ∈ ball G u k) (h : G.Adj a w)
    (h' : G.Adj a' w) : a = a' := by
  by_contra hne
  have hws := mem_sphere_succ (mem_ball_succ_of_adj ha h) hw
  obtain ⟨p, h1, h2, h3⟩ := exists_geodesic (mem_sphere_of_adj ha hw h)
  obtain ⟨p', h1', h2', h3'⟩ := exists_geodesic (mem_sphere_of_adj ha' hw h')
  let q : ℕ → V := fun i => if i ≤ k then p i else w
  refine hT.join (m := k + 1) (n := k) (p := q) (p' := p') ?_ ?_ h2' h3' hk (by omega) ?_ (by omega)
    le_rfl ?_
  · intro i hi
    rcases Nat.lt_or_ge k i with h | h
    · obtain rfl : i = k + 1 := by omega
      simpa [q] using hws
    · simpa [q, h] using h2 i h
  · intro i hi
    rcases Nat.lt_or_ge i k with h4 | h4
    · simpa [q, h4.le, Nat.succ_le_of_lt h4] using h3 i h4
    · obtain rfl : i = k := by omega
      simpa [q, h1] using h
  · simpa [q, h1'] using h'.symm
  · intro _; simpa [q, h1, h1'] using hne

theorem TreeLike.not_adj {u : V} {r k : ℕ} (hT : TreeLike G u r) (hk : k ≤ r) {w w' : V}
    (hw : w ∈ sphere G u k) (hw' : w' ∈ sphere G u k) : ¬ G.Adj w w' := by
  intro h
  obtain ⟨p, h1, h2, h3⟩ := exists_geodesic hw
  obtain ⟨p', h1', h2', h3'⟩ := exists_geodesic hw'
  exact hT.join h2 h3 h2' h3' hk hk (by rw [h1, h1']; exact h) le_rfl (by omega) (by omega)

/-- Finite sets with the same number of elements of every label are in label-preserving
bijection. -/
theorem exists_bijOn_labels [Nonempty W] {A : Set V} {B : Set W} (hA : A.Finite) (hB : B.Finite)
    (lab : V → Λ) (lab' : W → Λ)
    (h : ∀ l, (A ∩ lab ⁻¹' {l}).ncard = (B ∩ lab' ⁻¹' {l}).ncard) :
    ∃ ψ : V → W, BijOn ψ A B ∧ ∀ a ∈ A, lab' (ψ a) = lab a := by
  have h1 : ∀ l, ∃ ψ : V → W, BijOn ψ (A ∩ lab ⁻¹' {l}) (B ∩ lab' ⁻¹' {l}) := by
    intro l
    refine (hA.inter_of_left _).exists_bijOn_of_encard_eq ?_
    rw [← (hA.inter_of_left _).cast_ncard_eq, ← (hB.inter_of_left _).cast_ncard_eq, h]
  choose ψ hψ using h1
  have h2 : ∀ a ∈ A, ψ (lab a) a ∈ B ∧ lab' (ψ (lab a) a) = lab a := fun a ha =>
    (hψ (lab a)).mapsTo ⟨ha, rfl⟩
  refine ⟨fun a => ψ (lab a) a, ⟨fun a ha => (h2 a ha).1, fun a ha b hb hab => ?_, fun b hb => ?_⟩,
    fun a ha => (h2 a ha).2⟩
  · simp only at hab
    have h3 : lab a = lab b := by rw [← (h2 a ha).2, ← (h2 b hb).2, hab]
    rw [h3] at hab
    exact (hψ (lab b)).injOn ⟨ha, h3⟩ ⟨hb, rfl⟩ hab
  · obtain ⟨a, ⟨ha, hal⟩, hab⟩ := (hψ (lab' b)).surjOn ⟨hb, rfl⟩
    refine ⟨a, ha, ?_⟩
    have hal' : lab a = lab' b := hal
    simp only [hal', hab]

/-- In tree-like balls with a local rule for labels, the label of the root determines the ball. -/
theorem rootedBallIso_of_labels {u : V} {u' : W} {r : ℕ} (hT : TreeLike G u r)
    (hT' : TreeLike G' u' r) (hf : ∀ v, (G.neighborSet v).Finite)
    (hf' : ∀ v, (G'.neighborSet v).Finite) (lab : V → Λ) (lab' : W → Λ) (h0 : lab u = lab' u')
    (hrule : ∀ k < r, ∀ w ∈ ball G u k, ∀ w' ∈ ball G' u' k, lab w = lab' w' → ∀ l,
      (G.neighborSet w ∩ lab ⁻¹' {l}).ncard = (G'.neighborSet w' ∩ lab' ⁻¹' {l}).ncard) :
    RootedBallIso G u G' u' r := by
  classical
  have : Nonempty W := ⟨u'⟩
  suffices h : ∀ k ≤ r, ∃ φ, BallMap G u G' u' k φ ∧ ∀ a ∈ ball G u k, lab' (φ a) = lab a by
    obtain ⟨φ, hφ, -⟩ := h r le_rfl
    exact rootedBallIso_iff.2 ⟨φ, hφ⟩
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨fun _ => u', ⟨rfl, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro a _; exact mem_ball_self _ _ _
    · intro a ha b hb _; rw [mem_ball_zero.1 ha, mem_ball_zero.1 hb]
    · intro b hb; exact ⟨u, mem_ball_self _ _ _, (mem_ball_zero.1 hb).symm⟩
    · intro a ha b hb; rw [mem_ball_zero.1 ha, mem_ball_zero.1 hb]; simp
    · intro a ha; rw [mem_ball_zero.1 ha, h0]
  | succ k ih =>
    intro hk
    obtain ⟨φ, hφ, hlab⟩ := ih (by omega)
    -- the new neighbours of a vertex correspond to the new neighbours of its image
    have hext : ∀ w ∈ ball G u k, ∃ ψ : V → W,
        BijOn ψ (G.neighborSet w \ ball G u k) (G'.neighborSet (φ w) \ ball G' u' k) ∧
        ∀ a ∈ G.neighborSet w \ ball G u k, lab' (ψ a) = lab a := by
      intro w hw
      refine exists_bijOn_labels ((hf w).sdiff) ((hf' _).sdiff) lab lab' fun l => ?_
      have h1 := hrule k (by omega) w hw (φ w) (hφ.maps w hw) (hlab w hw).symm l
      have h2 : (G.neighborSet w ∩ lab ⁻¹' {l} ∩ ball G u k).ncard =
          (G'.neighborSet (φ w) ∩ lab' ⁻¹' {l} ∩ ball G' u' k).ncard := by
        have him : φ '' (G.neighborSet w ∩ lab ⁻¹' {l} ∩ ball G u k) =
            G'.neighborSet (φ w) ∩ lab' ⁻¹' {l} ∩ ball G' u' k := by
          ext y
          constructor
          · rintro ⟨x, ⟨⟨hx1, hx2⟩, hx3⟩, rfl⟩
            exact ⟨⟨(hφ.adj w hw x hx3).2 hx1, (hlab x hx3).trans hx2⟩, hφ.maps x hx3⟩
          · rintro ⟨⟨hy1, hy2⟩, hy3⟩
            obtain ⟨x, hx, rfl⟩ := hφ.surj y hy3
            exact ⟨x, ⟨⟨(hφ.adj w hw x hx).1 hy1, (hlab x hx).symm.trans hy2⟩, hx⟩, rfl⟩
        rw [← him]
        exact (InjOn.ncard_image fun a ha b hb hab => hφ.inj a ha.2 b hb.2 hab).symm
      have h3 := ncard_inter_add_ncard_sdiff_eq_ncard (G.neighborSet w ∩ lab ⁻¹' {l}) (ball G u k)
        ((hf w).inter_of_left _)
      have h4 := ncard_inter_add_ncard_sdiff_eq_ncard (G'.neighborSet (φ w) ∩ lab' ⁻¹' {l}) (ball G' u' k)
        ((hf' _).inter_of_left _)
      have h5 : (G.neighborSet w \ ball G u k) ∩ lab ⁻¹' {l} =
          (G.neighborSet w ∩ lab ⁻¹' {l}) \ ball G u k := by ext; simp; tauto
      have h6 : (G'.neighborSet (φ w) \ ball G' u' k) ∩ lab' ⁻¹' {l} =
          (G'.neighborSet (φ w) ∩ lab' ⁻¹' {l}) \ ball G' u' k := by ext; simp; tauto
      rw [h5, h6]; omega
    choose! ψ hψ hψl using hext
    have hpar : ∀ x, ∃ w, x ∈ ball G u (k + 1) → x ∉ ball G u k → w ∈ ball G u k ∧ G.Adj w x := by
      intro x
      by_cases hx : x ∈ ball G u (k + 1)
      · rcases mem_ball_succ.1 hx with h | ⟨w, hw, h⟩
        · exact ⟨u, fun _ h' => absurd h h'⟩
        · exact ⟨w, fun _ _ => ⟨hw, h⟩⟩
      · exact ⟨u, fun h => absurd h hx⟩
    choose P hP using hpar
    let φ' : V → W := fun x => if x ∈ ball G u k then φ x else ψ (P x) x
    have hin : ∀ x ∈ ball G u k, φ' x = φ x := fun x hx => by simp [φ', hx]
    have hout : ∀ x ∉ ball G u k, φ' x = ψ (P x) x := fun x hx => by simp [φ', hx]
    have hnew : ∀ x ∈ ball G u (k + 1), x ∉ ball G u k →
        G'.Adj (φ (P x)) (φ' x) ∧ φ' x ∉ ball G' u' k ∧ lab' (φ' x) = lab x := by
      intro x hx hx'
      obtain ⟨h1, h2⟩ := hP x hx hx'
      rw [hout x hx']
      have h3 := (hψ _ h1).mapsTo ⟨h2, hx'⟩
      exact ⟨h3.1, h3.2, hψl _ h1 x ⟨h2, hx'⟩⟩
    refine ⟨φ', ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [hin u (mem_ball_self _ _ _), hφ.root]
    · intro x hx
      by_cases hx' : x ∈ ball G u k
      · rw [hin x hx']; exact ball_mono k.le_succ (hφ.maps x hx')
      · exact mem_ball_succ_of_adj (hφ.maps _ (hP x hx hx').1) (hnew x hx hx').1
    · intro x hx y hy hxy
      by_cases hx' : x ∈ ball G u k <;> by_cases hy' : y ∈ ball G u k
      · rw [hin x hx', hin y hy'] at hxy; exact hφ.inj x hx' y hy' hxy
      · exact absurd (hxy ▸ hin x hx' ▸ hφ.maps x hx') (hnew y hy hy').2.1
      · exact absurd (hxy.symm ▸ hin y hy' ▸ hφ.maps y hy') (hnew x hx hx').2.1
      · obtain ⟨h1, h2⟩ := hP x hx hx'
        obtain ⟨h3, h4⟩ := hP y hy hy'
        have h5 : φ (P x) = φ (P y) := hT'.parent_unique hk (hnew x hx hx').2.1 (hφ.maps _ h1)
          (hφ.maps _ h3) (hnew x hx hx').1 (hxy ▸ (hnew y hy hy').1)
        have h6 := hφ.inj _ h1 _ h3 h5
        rw [hout x hx', hout y hy', ← h6] at hxy
        exact (hψ _ h1).injOn ⟨h2, hx'⟩ ⟨h6 ▸ h4, hy'⟩ hxy
    · intro y hy
      by_cases hy' : y ∈ ball G' u' k
      · obtain ⟨x, hx, rfl⟩ := hφ.surj y hy'
        exact ⟨x, ball_mono k.le_succ hx, hin x hx⟩
      · rcases mem_ball_succ.1 hy with h | ⟨b, hb, h⟩
        · exact absurd h hy'
        obtain ⟨w, hw, rfl⟩ := hφ.surj b hb
        obtain ⟨x, ⟨hx1, hx2⟩, rfl⟩ := (hψ w hw).surjOn ⟨h, hy'⟩
        have hx3 : x ∈ ball G u (k + 1) := mem_ball_succ_of_adj hw hx1
        obtain ⟨h1, h2⟩ := hP x hx3 hx2
        refine ⟨x, hx3, ?_⟩
        rw [hout x hx2, hT.parent_unique hk hx2 h1 hw h2 hx1]
    · have hmix : ∀ x ∈ ball G u k, ∀ y ∈ ball G u (k + 1), y ∉ ball G u k →
          (G'.Adj (φ' x) (φ' y) ↔ G.Adj x y) := by
        intro x hx y hy hy'
        obtain ⟨h1, h2⟩ := hP y hy hy'
        rw [hin x hx]
        constructor
        · intro h
          have := hT'.parent_unique hk (hnew y hy hy').2.1 (hφ.maps x hx) (hφ.maps _ h1) h
            (hnew y hy hy').1
          rw [hφ.inj x hx _ h1 this]; exact h2
        · intro h
          rw [hT.parent_unique hk hy' hx h1 h h2]; exact (hnew y hy hy').1
      intro x hx y hy
      by_cases hx' : x ∈ ball G u k <;> by_cases hy' : y ∈ ball G u k
      · rw [hin x hx', hin y hy']; exact hφ.adj x hx' y hy'
      · exact hmix x hx' y hy hy'
      · rw [G'.adj_comm, G.adj_comm]; exact hmix y hy' x hx hx'
      · refine iff_of_false ?_ ?_
        · refine hT'.not_adj hk ?_ ?_
          · exact mem_sphere_succ (mem_ball_succ_of_adj (hφ.maps _ (hP x hx hx').1)
              (hnew x hx hx').1) (hnew x hx hx').2.1
          · exact mem_sphere_succ (mem_ball_succ_of_adj (hφ.maps _ (hP y hy hy').1)
              (hnew y hy hy').1) (hnew y hy hy').2.1
        · exact hT.not_adj hk (mem_sphere_succ hx hx') (mem_sphere_succ hy hy')
    · intro x hx
      by_cases hx' : x ∈ ball G u k
      · rw [hin x hx', hlab x hx']
      · exact (hnew x hx hx').2.2

end SmallClassUniversal
