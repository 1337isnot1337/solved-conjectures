import Conjectures.PlanarFanBlowups.Planar
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Sqrt

/-!
# Fan blowups and the counting argument

The definitions of fans, blowups and bandwidth, and the combinatorial form `FanCover` of being
contained in a blowup of a fan.  `exists_hard_grid` shows that some grids with pendant vertices
have no fan cover of order `c * √n`.
-/

namespace PlanarFanBlowups

/-- The fan with `p` path vertices: the path on `Fin p` and a centre `none` joined to all of it. -/
def fan (p : ℕ) : SimpleGraph (Option (Fin p)) where
  Adj := fun
    | none, none => False
    | none, some _ => True
    | some _, none => True
    | some i, some j => (SimpleGraph.pathGraph p).Adj i j
  symm := ⟨by
    rintro (_ | i) (_ | j) h
    · exact h
    · trivial
    · trivial
    · exact SimpleGraph.Adj.symm h⟩
  loopless := ⟨by
    rintro (_ | i) h
    · exact h
    · exact SimpleGraph.irrefl _ h⟩

/-- The `b`-blowup of `H`: every vertex becomes a clique with `b` vertices, every edge a complete
bipartite graph. -/
def blowup {W : Type*} (H : SimpleGraph W) (b : ℕ) : SimpleGraph (W × Fin b) where
  Adj u v := (u.1 = v.1 ∧ u.2 ≠ v.2) ∨ H.Adj u.1 v.1
  symm := ⟨fun _ _ h => h.imp (fun h => ⟨h.1.symm, h.2.symm⟩) fun h => h.symm⟩
  loopless := ⟨fun _ h => h.elim (fun h => h.2 rfl) fun h => H.irrefl h⟩

/-- The bandwidth of a finite graph: the least `k` such that the vertices can be numbered
bijectively so that the numbers of adjacent vertices differ by at most `k`. -/
noncomputable def bandwidth {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ e : V ≃ Fin (Fintype.card V), ∀ u v, G.Adj u v → |((e u : ℕ) : ℤ) - (e v : ℕ)| ≤ k}

/-- Combinatorial form of being contained in a `b`-blowup of a fan: after the deletion of at most
`b` vertices there is an integer function that takes each value at most `b` times and changes by at
most one along edges. -/
def FanCover {V : Type*} (G : SimpleGraph V) (b : ℕ) : Prop :=
  ∃ (X : Finset V) (φ : V → ℤ), X.card ≤ b ∧
    (∀ T : Finset V, Disjoint T X → ∀ i, (∀ v ∈ T, φ v = i) → T.card ≤ b) ∧
    ∀ u v, u ∉ X → v ∉ X → G.Adj u v → |φ u - φ v| ≤ 1

lemma FanCover.of_copy {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'} {b : ℕ}
    (h : FanCover G' b) (f : SimpleGraph.Copy G G') : FanCover G b := by
  classical
  obtain ⟨X, φ, hX, hφ, he⟩ := h
  have hf : Function.Injective f := f.injective
  have hmem : ∀ v, v ∈ X.preimage f hf.injOn ↔ f v ∈ X := fun v => Finset.mem_preimage
  refine ⟨X.preimage f hf.injOn, φ ∘ f, ?_, ?_, ?_⟩
  · refine le_trans ?_ hX
    exact Finset.card_le_card_of_injOn f (fun v hv => (hmem v).1 hv) hf.injOn
  · intro T hT i hi
    rw [← Finset.card_image_of_injective T hf]
    refine hφ _ ?_ i ?_
    · rw [Finset.disjoint_left] at hT ⊢
      intro x hx hxX
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hx
      exact hT hv ((hmem v).2 hxX)
    · intro x hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hx
      exact hi v hv
  · intro u v hu hv huv
    exact he _ _ (fun h => hu ((hmem u).2 h)) (fun h => hv ((hmem v).2 h)) (f.toHom.map_adj huv)

/-- A blowup of a graph that is a union of disjoint paths after the deletion of the vertices in `T`
(that is, the rest is contained in a path) gives a fan cover. -/
lemma fanCover_blowup {W : Type*} (H : SimpleGraph W) (T : Finset W) {p : ℕ}
    (hH : (H.induce {w | w ∉ T}).IsContained (SimpleGraph.pathGraph p)) (b : ℕ) :
    FanCover (blowup H b) (max 1 T.card * b) := by
  classical
  obtain ⟨f⟩ := hH
  have hf : Function.Injective f := f.injective
  let φ : W × Fin b → ℤ := fun x => if h : x.1 ∉ T then ((f ⟨x.1, h⟩ : Fin p) : ℕ) else 0
  have hφ : ∀ x : W × Fin b, ∀ h : x.1 ∉ T, φ x = ((f ⟨x.1, h⟩ : Fin p) : ℕ) :=
    fun x h => dite_eq_left h
  refine ⟨T ×ˢ Finset.univ, φ, ?_, ?_, ?_⟩
  · rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    exact Nat.mul_le_mul_right _ (le_max_right _ _)
  · intro S hS i hi
    have hST : ∀ x ∈ S, x.1 ∉ T := fun x hx h =>
      Finset.disjoint_left.1 hS hx (Finset.mem_product.2 ⟨h, Finset.mem_univ _⟩)
    have : S.card ≤ (Finset.univ : Finset (Fin b)).card := by
      refine Finset.card_le_card_of_injOn Prod.snd (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_
      intro x hx y hy hxy
      have h1 := hφ x (hST x hx)
      have h2 := hφ y (hST y hy)
      rw [hi x hx] at h1
      rw [hi y hy] at h2
      have h3 : f ⟨x.1, hST x hx⟩ = f ⟨y.1, hST y hy⟩ := Fin.ext (by omega)
      exact Prod.ext (congrArg Subtype.val (hf h3)) hxy
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact this.trans (Nat.le_mul_of_pos_left _ (by omega))
  · intro u v hu hv huv
    have hu' : u.1 ∉ T := fun h => hu (Finset.mem_product.2 ⟨h, Finset.mem_univ _⟩)
    have hv' : v.1 ∉ T := fun h => hv (Finset.mem_product.2 ⟨h, Finset.mem_univ _⟩)
    rcases huv with huv | huv
    · have : φ u = φ v := by simp only [φ, huv.1]
      simp [this]
    · rw [hφ u hu', hφ v hv']
      have h : (SimpleGraph.pathGraph p).Adj (f ⟨u.1, hu'⟩) (f ⟨v.1, hv'⟩) :=
        f.toHom.map_adj (SimpleGraph.comap_adj.2 huv)
      rw [SimpleGraph.pathGraph_adj] at h
      exact abs_le.2 ⟨by omega, by omega⟩

lemma fanCover_fan (p b : ℕ) : FanCover (blowup (fan p) b) b := by
  have h : ((fan p).induce {w | w ∉ ({none} : Finset (Option (Fin p)))}).IsContained
      (SimpleGraph.pathGraph p) := by
    refine ⟨⟨⟨fun w => w.1.get (Option.isSome_iff_ne_none.2 fun h => w.2 (by simp [h])), ?_⟩, ?_⟩⟩
    · rintro ⟨_ | i, hi⟩ ⟨_ | j, hj⟩ h
      · simp at hi
      · simp at hi
      · simp at hj
      · exact h
    · rintro ⟨_ | i, hi⟩ ⟨_ | j, hj⟩ h
      · simp at hi
      · simp at hi
      · simp at hj
      · exact Subtype.ext (congrArg some h)
  simpa using fanCover_blowup (fan p) {none} h b

/-- A graph of small bandwidth after a deletion has a fan cover. -/
lemma fanCover_bandwidth {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (X : Finset V)
    {b : ℕ} (hb : 0 < b) (hX : X.card ≤ b) (hG : bandwidth (G.induce {v | v ∉ X}) ≤ b) :
    FanCover G b := by
  have hne : {k | ∃ e : {v | v ∉ X} ≃ Fin (Fintype.card {v | v ∉ X}), ∀ u v,
      (G.induce {v | v ∉ X}).Adj u v → |((e u : ℕ) : ℤ) - (e v : ℕ)| ≤ (k : ℕ)}.Nonempty := by
    refine ⟨Fintype.card {v | v ∉ X}, Fintype.equivFin _, fun u v _ => ?_⟩
    have h1 := (Fintype.equivFin {v | v ∉ X} u).2
    have h2 := (Fintype.equivFin {v | v ∉ X} v).2
    exact abs_le.2 ⟨by omega, by omega⟩
  obtain ⟨e, he⟩ := Nat.sInf_mem hne
  replace he : ∀ u v, (G.induce {v | v ∉ X}).Adj u v → |((e u : ℕ) : ℤ) - (e v : ℕ)| ≤ b :=
    fun u v h => (he u v h).trans (Int.ofNat_le.2 hG)
  let φ : V → ℤ := fun v => if h : v ∉ X then (((e ⟨v, h⟩ : ℕ) / b : ℕ) : ℤ) else 0
  have hφ : ∀ v, ∀ h : v ∉ X, φ v = (((e ⟨v, h⟩ : ℕ) / b : ℕ) : ℤ) := fun v h => dite_eq_left h
  refine ⟨X, φ, hX, ?_, ?_⟩
  · intro T hT i hi
    have hTX : ∀ v ∈ T, v ∉ X := fun v hv h => Finset.disjoint_left.1 hT hv h
    let ψ : V → ℕ := fun v => if h : v ∉ X then (e ⟨v, h⟩ : ℕ) else 0
    have hψ : ∀ v, ∀ h : v ∉ X, ψ v = (e ⟨v, h⟩ : ℕ) := fun v h => dite_eq_left h
    have : T.card ≤ (Finset.Ico (i.toNat * b) (i.toNat * b + b)).card := by
      refine Finset.card_le_card_of_injOn ψ ?_ ?_
      · intro v hv
        have h1 := hφ v (hTX v hv)
        rw [hi v hv] at h1
        rw [Finset.mem_coe, Finset.mem_Ico, hψ v (hTX v hv), h1, Int.toNat_natCast]
        exact ⟨Nat.div_mul_le_self _ _, Nat.lt_div_mul_add hb⟩
      · intro v hv w hw hvw
        rw [hψ v (hTX v hv), hψ w (hTX w hw)] at hvw
        exact congrArg Subtype.val (e.injective (Fin.ext hvw))
    simpa using this
  · intro u v hu hv huv
    have h1 := abs_le.1 (he ⟨u, hu⟩ ⟨v, hv⟩ huv)
    rw [hφ u hu, hφ v hv]
    set x : ℕ := (e ⟨u, hu⟩).val
    set y : ℕ := (e ⟨v, hv⟩).val
    have h2 : x / b ≤ y / b + 1 := by
      rw [← Nat.add_div_right _ hb]; exact Nat.div_le_div_right (by omega)
    have h3 : y / b ≤ x / b + 1 := by
      rw [← Nat.add_div_right _ hb]; exact Nat.div_le_div_right (by omega)
    exact abs_le.2 ⟨by omega, by omega⟩

/-- The square of the grid used in one copy, with `S` the side of the central square. -/
def frame (S : ℕ) : Finset (ℤ × ℤ) := sq (-(4 * S : ℤ), -(4 * S : ℤ)) (9 * S)

/-- One copy of the grid: many points of `E` are good and carry few values. -/
lemma copy_values {κ : ℝ} {S m : ℕ} {E Y : Finset (ℤ × ℤ)}
    (hES : E ⊆ sq (0, 0) S) (hcard : E.card = S * m)
    (hbox : ∀ a ρ, ((sq a ρ).filter fun p => p ∈ E).card ≤ 240 * ρ * m)
    (hsmall : ∀ g, GridLip (100 : ℕ) g → ((E.image g).card : ℝ) ≤ κ * S)
    (hY : 38400 * Y.card ≤ S) {φ : ℤ × ℤ → ℤ}
    (hφ : EdgeLip {p | p ∈ (frame S : Set (ℤ × ℤ)) ∧ p ∉ Y} φ) :
    ∃ A ⊆ E, Disjoint A Y ∧ 3 * (S * m) ≤ 4 * A.card ∧ ((A.image φ).card : ℝ) ≤ κ * S := by
  classical
  refine ⟨E.filter (Good Y), Finset.filter_subset _ _, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro z hz
    exact (Finset.mem_filter.1 hz).2.notMem (mem_box.2 ⟨⟨by omega, by omega⟩, by omega, by omega⟩)
  · have h1 := card_bad_le Y E m hbox
    have h2 := Finset.card_filter_add_card_filter_not (s := E) (Good Y)
    have h3 : 4 * (9600 * m * Y.card) ≤ S * m := by
      calc 4 * (9600 * m * Y.card) = 38400 * Y.card * m := by ring
        _ ≤ S * m := Nat.mul_le_mul_right _ hY
    rw [hcard] at h2
    omega
  · rcases (E.filter (Good Y)).eq_empty_or_nonempty with h | h
    · rw [h]
      have := hsmall (fun _ => 0) (by
        intro p q r h1 _
        have : 0 ≤ r := (abs_nonneg _).trans h1
        simpa using this)
      simpa using (Nat.cast_nonneg _).trans this
    · obtain ⟨g, hg, hgφ⟩ := exists_extension h (c := 100) (φ := φ) (by
        intro z hz w hw d h1 h2
        rw [Finset.mem_filter] at hz hw
        refine good_lipschitz (S := S) (U := (frame S : Set (ℤ × ℤ))) ?_ hφ hz.2 hw.2
          (hES hz.1) (hES hw.1) h1 h2
        intro p h1 h2 h3 h4
        rw [Finset.mem_coe, frame, mem_sq]
        push_cast
        refine ⟨h1, by omega, h3, by omega⟩)
      refine le_trans ?_ (hsmall g hg)
      rw [← Finset.image_congr (s := E.filter (Good Y)) (f := g) (g := φ) hgφ]
      exact_mod_cast Finset.card_le_card (Finset.image_subset_image (Finset.filter_subset _ _))

/-- The shift of the `j`-th copy. -/
def shift (S : ℕ) (j : ℕ) : ℤ × ℤ := (9 * S * j, 0)

lemma shift_unique {S : ℕ} {p q : ℤ × ℤ} (hp : p ∈ frame S) (hq : q ∈ frame S) {i j : ℕ}
    (h : p + shift S i = q + shift S j) : p = q ∧ i = j := by
  rw [frame, mem_sq] at hp hq
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [shift, Prod.fst_add, Prod.snd_add] at h1 h2
  push_cast at hp hq
  have hij : (i : ℤ) = j := cell_unique (s := 9 * S) (x := p.1 + 4 * S + 9 * S * i)
    (by omega) (by omega) (by omega) (by omega)
  have hij : i = j := by exact_mod_cast hij
  subst hij
  exact ⟨Prod.ext (by omega) (by omega), rfl⟩

/-- **The counting argument.** For every `c > 0` and all large `n` some grid with pendant vertices
has `n` vertices and no fan cover with `b ≤ c * √n`. -/
theorem exists_hard_grid (c : ℝ) (hc : 0 < c) : ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∃ (Λ : Type) (_ : Fintype Λ) (B : Finset (ℤ × ℤ)) (par : Λ → ℤ × ℤ) (idx : Λ → ℕ),
      Function.Injective (fun l => (par l, idx l)) ∧ Fintype.card (B ⊕ Λ) = n ∧
      ∀ b : ℕ, (b : ℝ) ≤ c * √n → ¬ FanCover (pendantGrid B par) b := by
  classical
  obtain ⟨q, hq⟩ := exists_nat_gt (328 * c ^ 2 * 38400 ^ 2)
  have hqR : (0 : ℝ) < q := lt_trans (by positivity) hq
  have hq0 : 0 < q := by exact_mod_cast hqR
  set M : ℝ := c * √(328 * q) with hM
  have hMpos : 0 < M := by positivity
  obtain ⟨L, hL, hE⟩ := exists_small_image 100 (by norm_num) (1 / (12 * M)) (by positivity)
  refine ⟨82 * q * L ^ 2, fun n hn => ?_⟩
  -- the side `S = L * m` of the central squares
  set m := Nat.sqrt (n / (82 * q * L ^ 2)) with hmdef
  have hden : 0 < 82 * q * L ^ 2 := by positivity
  have hm : 0 < m := Nat.sqrt_pos.2 (Nat.div_pos hn hden)
  have hm1 : 82 * q * (L * m) ^ 2 ≤ n := by
    calc 82 * q * (L * m) ^ 2 = m ^ 2 * (82 * q * L ^ 2) := by ring
      _ ≤ n := (Nat.le_div_iff_mul_le hden).1 (Nat.sqrt_le' _)
  have hm2 : n ≤ 328 * q * (L * m) ^ 2 := by
    have h1 : n < (m + 1) ^ 2 * (82 * q * L ^ 2) :=
      (Nat.div_lt_iff_lt_mul hden).1 (Nat.lt_succ_sqrt' _)
    have h2 : (m + 1) ^ 2 ≤ (2 * m) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    calc n ≤ (m + 1) ^ 2 * (82 * q * L ^ 2) := h1.le
      _ ≤ (2 * m) ^ 2 * (82 * q * L ^ 2) := Nat.mul_le_mul_right _ h2
      _ = 328 * q * (L * m) ^ 2 := by ring
  obtain ⟨E, hEb, hEc, hEbox, hEsmall⟩ := hE m hm
  set S := L * m with hSdef
  have hS : 0 < S := Nat.mul_pos hL hm
  have hES : E ⊆ sq (0, 0) S := fun p hp => mem_sq.2 (by simpa using hEb p hp)
  have hsqF : sq (0, 0) S ⊆ frame S := by
    intro p hp
    rw [mem_sq] at hp
    rw [frame, mem_sq]
    push_cast
    simp only [zero_add] at hp
    refine ⟨by omega, by omega, by omega, by omega⟩
  -- the graph
  let Λ := Fin q × E × Fin L
  let par : Λ → ℤ × ℤ := fun l => l.2.1.1 + shift S l.1
  let idx : Λ → ℕ := fun l => l.2.2
  let B₀ : Finset (ℤ × ℤ) :=
    (Finset.range q).biUnion fun j => (frame S).image (· + shift S j)
  have hΛ : Fintype.card Λ = q * S ^ 2 := by
    simp only [Λ, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, hEc]
    rw [hSdef]; ring
  have hB₀ : B₀.card ≤ 81 * q * S ^ 2 := by
    refine (Finset.card_biUnion_le_card_mul _ _ (81 * S ^ 2) fun j _ => ?_).trans ?_
    · refine Finset.card_image_le.trans ?_
      rw [frame, card_sq]
      exact le_of_eq (by ring)
    · rw [Finset.card_range]; exact le_of_eq (by ring)
  have hsum : 81 * q * S ^ 2 + q * S ^ 2 ≤ n := by
    calc 81 * q * S ^ 2 + q * S ^ 2 = 82 * q * S ^ 2 := by ring
      _ ≤ n := hm1
  obtain ⟨B, hBB, hBc⟩ := Infinite.exists_superset_card_eq B₀ (n - q * S ^ 2) (by omega)
  have hmemB : ∀ j < q, ∀ p ∈ frame S, p + shift S j ∈ B := fun j hj p hp =>
    hBB (Finset.mem_biUnion.2 ⟨j, Finset.mem_range.2 hj, Finset.mem_image.2 ⟨p, hp, rfl⟩⟩)
  refine ⟨Λ, inferInstance, B, par, idx, ?_, ?_, ?_⟩
  · rintro ⟨i, e, a⟩ ⟨j, f, a'⟩ h
    simp only [par, idx, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := shift_unique (hsqF (hES e.2)) (hsqF (hES f.2)) h.1
    exact Prod.ext (Fin.ext h2) (Prod.ext (Subtype.ext h1) (Fin.ext h.2))
  · rw [Fintype.card_sum, Fintype.card_coe, hBc, hΛ]; omega
  rintro b hb ⟨X, φ, hX, hfib, hedge⟩
  -- the bound on `b`
  have hbM : (b : ℝ) ≤ M * S := by
    refine hb.trans ?_
    rw [hM, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hc.le
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact_mod_cast hm2
  -- the vertices of `X` in the `j`-th copy
  let XB : ℕ → Finset (B ⊕ Λ) := fun j =>
    X.filter fun v => ∃ p ∈ frame S, ∃ h : p + shift S j ∈ B, v = .inl ⟨_, h⟩
  let XL : ℕ → Finset (B ⊕ Λ) := fun j =>
    X.filter fun v => ∃ l : Λ, l.1.val = j ∧ v = .inr l
  have hdisj : ∀ i ∈ Finset.range q, ∀ j ∈ Finset.range q, i ≠ j →
      Disjoint (XB i ∪ XL i) (XB j ∪ XL j) := by
    intro i _ j _ hij
    rw [Finset.disjoint_left]
    intro v hv hv'
    apply hij
    simp only [XB, XL, Finset.mem_union, Finset.mem_filter] at hv hv'
    rcases hv with ⟨-, p, hp, h, rfl⟩ | ⟨-, l, hl, rfl⟩
    · rcases hv' with ⟨-, p', hp', h', he⟩ | ⟨-, l, hl, he⟩
      · rw [Sum.inl.injEq, Subtype.mk.injEq] at he
        exact (shift_unique hp hp' he).2
      · cases he
    · rcases hv' with ⟨-, p', hp', h', he⟩ | ⟨-, l', hl', he⟩
      · cases he
      · rw [Sum.inr.injEq] at he
        rw [← hl, ← hl', he]
  have hXsum : ∑ j ∈ Finset.range q, (XB j ∪ XL j).card ≤ b := by
    rw [← Finset.card_biUnion hdisj]
    refine (Finset.card_le_card (Finset.biUnion_subset.2 fun j _ => ?_)).trans hX
    exact Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  obtain ⟨j, hj, hjb⟩ : ∃ j ∈ Finset.range q, q * (XB j ∪ XL j).card ≤ b := by
    by_contra hne
    push Not at hne
    have h1 : ∑ j ∈ Finset.range q, b < ∑ j ∈ Finset.range q, q * (XB j ∪ XL j).card :=
      Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.2 hq0⟩ hne
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul, ← Finset.mul_sum] at h1
    exact absurd (Nat.mul_le_mul_left q hXsum) (by omega)
  have hjq : j < q := Finset.mem_range.1 hj
  -- few vertices of `X` in this copy
  have hsmallX : 38400 * (XB j ∪ XL j).card ≤ S := by
    set x := (XB j ∪ XL j).card
    have h1 : (q : ℝ) * x ≤ M * S := le_trans (by exact_mod_cast hjb) hbM
    have h2 : ((q : ℝ) * x) ^ 2 ≤ (M * S) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    have h3 : (M * S) ^ 2 = 328 * c ^ 2 * q * S ^ 2 := by
      rw [hM, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
    have h4 : (q : ℝ) * (38400 * x) ^ 2 ≤ q * S ^ 2 := by
      have h5 : (q : ℝ) * (q * x ^ 2) ≤ q * (328 * c ^ 2 * S ^ 2) := by nlinarith
      have h6 := le_of_mul_le_mul_left h5 hqR
      calc (q : ℝ) * (38400 * x) ^ 2 = 38400 ^ 2 * (q * x ^ 2) := by ring
        _ ≤ 38400 ^ 2 * (328 * c ^ 2 * S ^ 2) := by gcongr
        _ = (328 * c ^ 2 * 38400 ^ 2) * S ^ 2 := by ring
        _ ≤ q * S ^ 2 := by gcongr
    have h5 := le_of_mul_le_mul_left h4 hqR
    have h6 := le_of_sq_le_sq h5 (by positivity)
    exact_mod_cast h6
  -- the function on the grid of this copy
  let φ' : ℤ × ℤ → ℤ := fun p => if h : p + shift S j ∈ B then φ (.inl ⟨_, h⟩) else 0
  have hφ' : ∀ p (h : p + shift S j ∈ B), φ' p = φ (.inl ⟨_, h⟩) := fun p h => dite_eq_left h
  let Y : Finset (ℤ × ℤ) :=
    (frame S).filter fun p => ∃ h : p + shift S j ∈ B, (.inl ⟨_, h⟩ : B ⊕ Λ) ∈ X
  have hYc : Y.card ≤ (XB j).card := by
    let f : ℤ × ℤ → B ⊕ Λ := fun p => if h : p + shift S j ∈ B then .inl ⟨_, h⟩ else
      .inl ⟨shift S j, by
        simpa [Prod.mk_zero_zero] using
          hmemB j hjq (0, 0) (hsqF (mem_sq.2 (by simpa using hS)))⟩
    have hf : ∀ p (h : p + shift S j ∈ B), f p = .inl ⟨_, h⟩ := fun p h => dite_eq_left h
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro p hp
      obtain ⟨hpF, h, hpX⟩ := Finset.mem_filter.1 hp
      rw [hf p h]
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hpX, p, hpF, h, rfl⟩)
    · intro p hp p' hp' hpp
      obtain ⟨-, h, -⟩ := Finset.mem_filter.1 hp
      obtain ⟨-, h', -⟩ := Finset.mem_filter.1 hp'
      rw [hf p h, hf p' h', Sum.inl.injEq, Subtype.mk.injEq] at hpp
      exact add_right_cancel hpp
  have hEdge : EdgeLip {p | p ∈ (frame S : Set (ℤ × ℤ)) ∧ p ∉ Y} φ' := by
    rintro p ⟨hp, hpY⟩ p' ⟨hp', hpY'⟩ hpp
    have h := hmemB j hjq p hp
    have h' := hmemB j hjq p' hp'
    rw [hφ' p h, hφ' p' h']
    refine hedge _ _ (fun hX => hpY (Finset.mem_filter.2 ⟨hp, h, hX⟩))
      (fun hX => hpY' (Finset.mem_filter.2 ⟨hp', h', hX⟩)) ?_
    change GridAdj _ _
    simpa [GridAdj] using hpp
  have hYS : 38400 * Y.card ≤ S :=
    (Nat.mul_le_mul_left _ (hYc.trans (Finset.card_le_card Finset.subset_union_left))).trans hsmallX
  obtain ⟨A, hAE, hAY, hAc, hAv⟩ := copy_values hES hEc hEbox hEsmall hYS hEdge
  -- the pendant vertices at the points of `A`
  let P : Finset (B ⊕ Λ) := ((Finset.univ : Finset Λ).filter fun l => l.1.val = j ∧ l.2.1.1 ∈ A).map
    ⟨Sum.inr, Sum.inr_injective⟩
  have hPc : P.card = A.card * L := by
    rw [Finset.card_map, ← Finset.card_attach (s := A)]
    have e : (A.attach.card * L) = (A.attach ×ˢ (Finset.univ : Finset (Fin L))).card := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    rw [e]
    refine (Finset.card_bij (fun x _ => ((⟨j, hjq⟩, ⟨x.1.1, hAE x.1.2⟩, x.2) : Λ)) ?_ ?_ ?_).symm
    · intro x _
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl, x.1.2⟩
    · intro x _ y _ h
      simp only [Prod.mk.injEq, Subtype.mk.injEq, true_and] at h
      exact Prod.ext (Subtype.ext h.1) h.2
    · rintro ⟨i, e, a⟩ h
      obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 h
      exact ⟨(⟨e.1, h2⟩, a), Finset.mem_product.2 ⟨Finset.mem_attach _ _, Finset.mem_univ _⟩,
        Prod.ext (Fin.ext h1.symm) rfl⟩
  have hPX : (P.filter fun v => v ∈ X).card ≤ (XL j).card := by
    refine Finset.card_le_card fun v hv => ?_
    obtain ⟨hvP, hvX⟩ := Finset.mem_filter.1 hv
    obtain ⟨l, hl, rfl⟩ := Finset.mem_map.1 hvP
    exact Finset.mem_filter.2 ⟨hvX, l, (Finset.mem_filter.1 hl).2.1, rfl⟩
  -- their values are close to the values on `A`
  let Z : Finset ℤ := (A.image φ').biUnion fun i => Finset.Icc (i - 1) (i + 1)
  have hZ : Z.card ≤ (A.image φ').card * 3 :=
    Finset.card_biUnion_le_card_mul _ _ _ fun i _ => by rw [Int.card_Icc]; omega
  have hmaps : ∀ v ∈ P.filter fun v => v ∉ X, φ v ∈ Z := by
    intro v hv
    obtain ⟨hvP, hvX⟩ := Finset.mem_filter.1 hv
    obtain ⟨l, hl, rfl⟩ := Finset.mem_map.1 hvP
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hl
    have hB := hmemB j hjq _ (hsqF (hES (hAE h2)))
    have hYn : l.2.1.1 ∉ Y := Finset.disjoint_left.1 hAY h2
    have h3 := abs_le.1 (hedge (.inl ⟨_, hB⟩) (.inr l)
      (fun hX => hYn (Finset.mem_filter.2 ⟨hsqF (hES (hAE h2)), hB, hX⟩)) hvX (by
        change l.2.1.1 + shift S j = l.2.1.1 + shift S l.1
        rw [h1]))
    rw [← hφ' _ hB] at h3
    refine Finset.mem_biUnion.2 ⟨φ' l.2.1.1, Finset.mem_image_of_mem _ h2, ?_⟩
    rw [Finset.mem_Icc]
    change _ ≤ φ (.inr l) ∧ φ (.inr l) ≤ _
    omega
  have hcount : (P.filter fun v => v ∉ X).card ≤ b * Z.card := by
    refine Finset.card_le_mul_card_image_of_maps_to hmaps b fun i _ => ?_
    refine hfib _ ?_ i fun v hv => (Finset.mem_filter.1 hv).2
    rw [Finset.disjoint_left]
    intro v hv
    exact (Finset.mem_filter.1 (Finset.mem_filter.1 hv).1).2
  have hsplit := Finset.card_filter_add_card_filter_not (s := P) fun v => v ∈ X
  have hXLS : 38400 * (XL j).card ≤ S :=
    (Nat.mul_le_mul_left _ (Finset.card_le_card Finset.subset_union_right)).trans hsmallX
  -- final comparison
  have f1 : 3 * S ^ 2 ≤ 4 * (A.card * L) := by
    calc 3 * S ^ 2 = 3 * (S * m) * L := by rw [hSdef]; ring
      _ ≤ 4 * A.card * L := Nat.mul_le_mul_right _ hAc
      _ = 4 * (A.card * L) := by ring
  have f2 : S ≤ S ^ 2 := Nat.le_self_pow (by norm_num) _
  have f3 : S ^ 2 ≤ 2 * (P.filter fun v => v ∉ X).card := by omega
  have f4 : S ^ 2 ≤ 2 * (b * ((A.image φ').card * 3)) :=
    f3.trans (Nat.mul_le_mul_left _ (hcount.trans (Nat.mul_le_mul_left _ hZ)))
  have f5 : (S : ℝ) ^ 2 ≤ 2 * (b * ((A.image φ').card * 3)) := by exact_mod_cast f4
  have hSR : (0 : ℝ) < S := by exact_mod_cast hS
  have f6 : (b : ℝ) * (A.image φ').card ≤ (M * S) * (1 / (12 * M) * S) :=
    mul_le_mul hbM hAv (Nat.cast_nonneg _) (by positivity)
  have f7 : (M * S) * (1 / (12 * M) * S) = (S : ℝ) ^ 2 / 12 := by field_simp
  have f8 : (0 : ℝ) < (S : ℝ) ^ 2 := by positivity
  linarith

end PlanarFanBlowups
