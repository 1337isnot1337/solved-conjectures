import Conjectures.BksSkewNormality.Greene

/-!
# The straight-shape mixture

For a standard tableau of a skew diagram the insertion tableau of its row word has a straight
shape.  Given the shape, the descent pattern is that of a uniform standard tableau of the shape.
-/

open scoped Classical
open Finset
open SaganWilsonPlacticStability (KEq Knuth)

namespace BksSkewNormality

/-! ## Reversing words -/

theorem antitone_iff_succ {f : ℕ → ℕ} : Antitone f ↔ ∀ i, f (i + 1) ≤ f i :=
  ⟨fun h i => h (Nat.le_succ i), antitone_nat_of_succ_le⟩

theorem pth_append {m : ℕ → ℕ} (w : List ℕ) (a : ℕ) : Pth m (w ++ [a]) ↔
    Pth m w ∧ Antitone fun i => m i + (w ++ [a]).count i := by
  induction w generalizing m with
  | nil =>
    have : up m a = fun i => m i + [a].count i := by
      funext i; rw [← up_count]; simp
    simp [Pth, this]
  | cons b w ih =>
    simp only [List.cons_append, Pth, ih, up_count, and_assoc]

theorem pth_iff {m : ℕ → ℕ} (w : List ℕ) : Pth m w ↔ PthR m w.reverse := by
  induction w using List.reverseRecOn with
  | nil => simp [Pth, PthR]
  | append_singleton w a ih =>
    rw [pth_append, ih, List.reverse_append]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, PthR]
    rw [and_comm]
    have : ∀ i, (w ++ [a]).count i = (a :: w.reverse).count i := fun i => by
      rw [List.count_append, List.count_cons, List.count_cons, List.count_reverse]; simp
    simp only [this]

theorem pthR_congr {m : ℕ → ℕ} {t t' : List ℕ} (hc : ∀ i, t.count i = t'.count i)
    (h : PthR m t → PthR m t') (a : List ℕ) : PthR m (a ++ t) → PthR m (a ++ t') := by
  induction a with
  | nil => exact h
  | cons x a ih =>
    rintro ⟨h1, h2⟩
    refine ⟨?_, ih h2⟩
    have e : ∀ i, (x :: (a ++ t)).count i = (x :: (a ++ t')).count i := fun i => by
      simp only [List.count_cons, List.count_append, hc]
    have h1 : Antitone fun i => m i + (x :: (a ++ t)).count i := h1
    simp only [e] at h1
    exact h1

theorem PthR.base {m : ℕ → ℕ} (hm : Antitone m) {b : List ℕ} (h : PthR m b) :
    Antitone fun i => m i + b.count i := by
  cases b with
  | nil => simpa using hm
  | cons x b => exact h.1

theorem ind_cases (u i : ℕ) :
    (u = i ∧ (if u = i then 1 else 0) = 1 ∧ (if u = i + 1 then 1 else 0) = 0) ∨
    (u = i + 1 ∧ (if u = i then 1 else 0) = 0 ∧ (if u = i + 1 then 1 else 0) = 1) ∨
    (u ≠ i ∧ u ≠ i + 1 ∧ (if u = i then 1 else 0) = 0 ∧ (if u = i + 1 then 1 else 0) = 0) := by
  split_ifs <;> omega

theorem PthR.knuth {m : ℕ → ℕ} (hm : Antitone m) {v w : List ℕ} (hk : Knuth v w) :
    PthR m v ↔ PthR m w := by
  cases hk with
  | first a b x y z hxy hyz =>
    constructor
    all_goals
      rw [List.append_assoc, List.append_assoc]
      refine pthR_congr (fun i => by simp [List.count_cons]; omega) ?_ a
      simp only [List.cons_append, List.nil_append, PthR]
      rintro ⟨h1, h2, h3, h4⟩
      have h5 := h4.base hm
      rw [antitone_iff_succ] at h1 h2 h3 h5
      refine ⟨antitone_iff_succ.2 fun i => ?_, antitone_iff_succ.2 fun i => ?_,
        antitone_iff_succ.2 h3, h4⟩ <;>
      · have h1 := h1 i; have h2 := h2 i; have h3 := h3 i; have h5 := h5 i
        simp only [List.count_cons, beq_iff_eq] at h1 h2 h3 h5 ⊢
        have hx := ind_cases x i; have hy := ind_cases y i; have hz := ind_cases z i
        omega
  | second a b x y z hxy hyz =>
    constructor
    all_goals
      rw [List.append_assoc, List.append_assoc]
      refine pthR_congr (fun i => by simp [List.count_cons]; omega) ?_ a
      simp only [List.cons_append, List.nil_append, PthR]
      rintro ⟨h1, h2, h3, h4⟩
      have h5 := h4.base hm
      rw [antitone_iff_succ] at h1 h2 h3 h5
      refine ⟨antitone_iff_succ.2 fun i => ?_, antitone_iff_succ.2 fun i => ?_,
        antitone_iff_succ.2 fun i => ?_, h4⟩ <;>
      · have h1 := h1 i; have h2 := h2 i; have h3 := h3 i; have h5 := h5 i
        simp only [List.count_cons, beq_iff_eq] at h1 h2 h3 h5 ⊢
        have hx := ind_cases x i; have hy := ind_cases y i; have hz := ind_cases z i
        omega

theorem PthR.keq {m : ℕ → ℕ} (hm : Antitone m) {v w : List ℕ} (hk : KEq v w) :
    PthR m v ↔ PthR m w := by
  induction hk with
  | rel _ _ h => exact PthR.knuth hm h
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ h1 h2 => exact h1.trans h2

/-! ## Transposition -/

/-- The transposed diagram. -/
def tr (s : Diagram) : Diagram := s.image Prod.swap

theorem mem_tr {s : Diagram} {i j : ℕ} : (i, j) ∈ tr s ↔ (j, i) ∈ s := by
  simp only [tr, mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
  exact ⟨by rintro ⟨a, b, h, rfl, rfl⟩; exact h, fun h => ⟨j, i, h, rfl, rfl⟩⟩

theorem mem_tr' {s : Diagram} {p : ℕ × ℕ} : p ∈ tr s ↔ p.swap ∈ s := mem_tr

theorem tr_tr (s : Diagram) : tr (tr s) = s := by ext ⟨i, j⟩; rw [mem_tr, mem_tr]

theorem card_tr (s : Diagram) : (tr s).card = s.card :=
  card_image_of_injective _ Prod.swap_injective

theorem skew.tr {s : Diagram} (h : skew s) : BksSkewNormality.skew (tr s) := by
  intro p hp r hr q h1 h2
  rw [mem_tr'] at *
  exact h _ hp _ hr _ (Prod.swap_le_swap.2 h1) (Prod.swap_le_swap.2 h2)

theorem straight.tr {s : Diagram} (h : straight s) : BksSkewNormality.straight (tr s) := by
  intro p hp r hr
  rw [mem_tr'] at *
  exact h _ hp _ (Prod.swap_le_swap.2 hr)

theorem rowSize_tr (s : Diagram) (i : ℕ) : rowSize (tr s) i = colSize s i := by
  unfold rowSize colSize
  rw [← card_tr]
  congr 1
  ext ⟨a, b⟩; simp only [mem_tr, mem_filter]

theorem isExt_tr {s : Diagram} {L : List (ℕ × ℕ)} :
    IsExt (tr s) (L.map Prod.swap) ↔ IsExt s L := by
  unfold IsExt
  rw [List.pairwise_map]
  refine and_congr ?_ ?_
  · rw [show (L.map Prod.swap).toFinset = L.toFinset.image Prod.swap by ext; simp, tr]
    exact (image_injective Prod.swap_injective).eq_iff
  · simp only [Prod.swap_le_swap]

theorem swap_swap_list (L : List (ℕ × ℕ)) : (L.map Prod.swap).map Prod.swap = L := by
  simp [Function.comp_def]

theorem LX_tr (s : Diagram) : LX (tr s) = (LX s).image (List.map Prod.swap) := by
  ext L
  rw [mem_LX, mem_image]
  constructor
  · intro h
    refine ⟨L.map Prod.swap, ?_, swap_swap_list L⟩
    rw [mem_LX, ← isExt_tr, swap_swap_list]; exact h
  · rintro ⟨L, h, rfl⟩
    exact isExt_tr.2 (mem_LX.1 h)

theorem sum_LX_tr {M : Type*} [AddCommMonoid M] (s : Diagram) (g : List (ℕ × ℕ) → M) :
    ∑ L ∈ LX (tr s), g L = ∑ L ∈ LX s, g (L.map Prod.swap) := by
  rw [LX_tr, sum_image]
  exact fun L _ L' _ h => by
    have := congrArg (List.map Prod.swap) h
    simpa only [swap_swap_list] using this

theorem card_tabs_tr (s : Diagram) : (tabs (tr s)).card = (tabs s).card := by
  rw [← card_LX, ← card_LX, card_eq_sum_ones, sum_LX_tr, card_eq_sum_ones]

/-- In a standard tableau of a skew diagram the next label is lower exactly when it is weakly to the
left. -/
theorem dsc_cols {s : Diagram} (hs : skew s) {L : List (ℕ × ℕ)} (h : IsExt s L) :
    dsc (cols L) = (dsc (rows L)).map (! ·) := by
  have key : ∀ (A B : List (ℕ × ℕ)), L = A ++ B → dsc (cols B) = (dsc (rows B)).map (! ·) := by
    intro A B
    induction B generalizing A with
    | nil => intro _; rfl
    | cons a B ih =>
      intro hL
      cases B with
      | nil => rfl
      | cons b B =>
        have h1 := ih (A ++ [a]) (by simp [hL])
        simp only [cols, rows, List.map_cons, dsc] at h1 ⊢
        rw [h1]
        congr 1
        have hp := h.2
        rw [hL] at hp
        obtain ⟨p1, p2, p3⟩ := List.pairwise_append.1 hp
        have p4 := List.pairwise_cons.1 p2
        have p5 := List.pairwise_cons.1 p4.2
        have hab : ¬ (b.1 ≤ a.1 ∧ b.2 ≤ a.2) := p4.1 b (by simp)
        have hnot : ¬ (a.1 < b.1 ∧ a.2 < b.2) := by
          rintro ⟨h1, h2⟩
          have ha : a ∈ s := by rw [← h.1, hL]; simp
          have hb : b ∈ s := by rw [← h.1, hL]; simp
          have hx := hs a ha b hb (a.1, b.2) ⟨le_rfl, h2.le⟩ ⟨h1.le, le_rfl⟩
          rw [← h.1, hL, List.mem_toFinset, List.mem_append, List.mem_cons, List.mem_cons] at hx
          rcases hx with hx | hx | hx | hx
          · exact p3 _ hx a (by simp) ⟨le_rfl, h2.le⟩
          · have := congrArg Prod.snd hx; dsimp only at this; omega
          · have := congrArg Prod.fst hx; dsimp only at this; omega
          · exact p5.1 _ hx ⟨h1.le, le_rfl⟩
        by_cases h1 : a.1 < b.1
        · simp [h1]; omega
        · simp [h1]; omega
  exact key [] L rfl

/-! ## The insertion shape -/

/-- The insertion tableau of a row word (oldest letter first). -/
noncomputable def insP (w : List ℕ) : List (List ℕ) := (RS.exists w.reverse).choose

/-- The recording word (newest letter first). -/
noncomputable def insQ (w : List ℕ) : List ℕ := (RS.exists w.reverse).choose_spec.choose

theorem insRS (w : List ℕ) : RS w.reverse (insP w) (insQ w) :=
  (RS.exists w.reverse).choose_spec.choose_spec

/-- The diagram whose column sizes are the multiplicities of the letters. -/
def shapeOf (q : List ℕ) : Diagram :=
  q.toFinset.biUnion fun j => (range (q.count j)).image fun i => (i, j)

theorem mem_shapeOf {q : List ℕ} {i j : ℕ} : (i, j) ∈ shapeOf q ↔ i < q.count j := by
  simp only [shapeOf, mem_biUnion, List.mem_toFinset, mem_image, mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨_, _, _, h, rfl, rfl⟩; exact h
  · intro h; exact ⟨j, List.count_pos_iff.1 (by omega), i, h, rfl, rfl⟩

theorem shapeOf_prof {q : List ℕ} (h : Antitone fun j => q.count j) :
    Prof (tr (shapeOf q)) 0 fun j => q.count j :=
  ⟨fun _ _ _ => le_rfl, h, fun _ => Nat.zero_le _, fun i j => by
    rw [mem_tr, mem_shapeOf]; simp⟩

/-- The straight shape attached to a row word. -/
noncomputable def shp (w : List ℕ) : Diagram := shapeOf (insQ w)

theorem insQ_antitone (w : List ℕ) : Antitone fun j => (insQ w).count j := by
  simpa using (insRS w).pthR.base (m := 0) fun _ _ _ => le_rfl

theorem shp_prof (w : List ℕ) : Prof (tr (shp w)) 0 fun j => (insQ w).count j :=
  shapeOf_prof (insQ_antitone w)

theorem shp_straight (w : List ℕ) : straight (shp w) := by
  rintro ⟨i, j⟩ hp ⟨a, b⟩ hq
  obtain ⟨h1, h2⟩ := Prod.mk_le_mk.1 hq
  rw [shp, mem_shapeOf] at *
  have := insQ_antitone w h2
  dsimp only at this; omega

theorem mem_shp (w : List ℕ) (i j : ℕ) : (i, j) ∈ shp w ↔ i < len (insP w) j := by
  rw [shp, mem_shapeOf, (insRS w).len]

theorem shp_card (w : List ℕ) : (shp w).card = w.length := by
  have h1 : ∀ q : List ℕ, (shapeOf q).card = q.length := by
    intro q
    rw [shapeOf, card_biUnion]
    · rw [← List.sum_toFinset_count_eq_length q]
      exact sum_congr rfl fun j _ => by
        rw [card_image_of_injective _ fun a b h => (Prod.mk.inj h).1, card_range]
    · intro a _ b _ hab
      refine disjoint_left.2 fun p hp hq => hab ?_
      simp only [mem_image] at hp hq
      obtain ⟨_, _, rfl⟩ := hp; obtain ⟨_, _, h⟩ := hq
      exact (Prod.mk.inj h).2.symm
  rw [shp, h1, (insRS w).length, List.length_reverse]

/-- The recording tableaux of the words with a given insertion tableau are all the standard tableaux
of its shape, each once, with the same descents. -/
theorem sum_class {s : Diagram} (hs : skew s) {w₀ : List ℕ} (h₀ : w₀ ∈ RW s) {M : Type*}
    [AddCommMonoid M] (g : List Bool → M) :
    ∑ w ∈ (RW s).filter (fun w => insP w = insP w₀), g (dsc w) =
      ∑ L ∈ LX (shp w₀), g (dsc (rows L)) := by
  obtain ⟨m, l, hp⟩ := hs.exists_prof
  have hν := shp_prof w₀
  rw [← tr_tr (shp w₀), sum_LX_tr]
  have e1 : ∀ L ∈ LX (tr (shp w₀)), g (dsc (rows (L.map Prod.swap))) =
      g ((dsc (rows L)).map (! ·)) := by
    intro L hL
    have := dsc_cols hν.skew (mem_LX.1 hL)
    rw [← this]; simp [rows, cols, Function.comp_def]
  rw [sum_congr rfl e1]
  rw [← sum_image (f := fun q => g ((dsc q).map (! ·))) hν.rows_injOn]
  refine sum_bij (fun w _ => (insQ w).reverse) ?_ ?_ ?_ ?_
  · intro w hw
    obtain ⟨hw, e⟩ := mem_filter.1 hw
    change _ ∈ RW _
    rw [hν.mem_RW, pth_iff, List.reverse_reverse]
    refine ⟨(insRS w).pthR, fun j => ?_⟩
    rw [List.count_reverse, ← (insRS w).len, ← (insRS w₀).len, e]; simp
  · intro w hw w' hw' h
    have h1 := insRS w
    have h2 := insRS w'
    rw [(mem_filter.1 hw).2, List.reverse_injective h] at h1
    rw [(mem_filter.1 hw').2] at h2
    exact List.reverse_injective (h1.inj h2)
  · intro q hq
    change q ∈ RW _ at hq
    rw [hν.mem_RW, pth_iff] at hq
    obtain ⟨u, hu⟩ := RS.surj (insRS w₀).tab hq.1 fun j => by
      rw [(insRS w₀).len, List.count_reverse, ← hq.2 j]; simp
    have hu' : RS u.reverse.reverse (insP w₀) q.reverse := by rwa [List.reverse_reverse]
    obtain ⟨e1, e2⟩ := (insRS u.reverse).unique hu'
    refine ⟨u.reverse, mem_filter.2 ⟨?_, e1⟩, by rw [e2, List.reverse_reverse]⟩
    rw [hp.mem_RW, pth_iff] at h₀ ⊢
    have hk : KEq w₀.reverse u.reverse.reverse := .trans _ _ _ (insRS w₀).keq (.symm _ _ hu'.keq)
    refine ⟨(PthR.keq hp.am hk).1 h₀.1, fun i => ?_⟩
    have := hk.perm.count_eq i
    rw [List.count_reverse, List.count_reverse] at this
    rw [← this]; exact h₀.2 i
  · intro w hw
    have := (insRS w).dsc_eq
    rw [List.reverse_reverse] at this
    rw [this]

/-- The multiplicity of the straight shape `ν` in the skew shape `s`: the number of insertion
tableaux of shape `ν`. -/
noncomputable def mult (s ν : Diagram) : ℕ :=
  (((RW s).filter fun w => shp w = ν).image insP).card

theorem shp_congr {w w' : List ℕ} (h : insP w = insP w') : shp w = shp w' := by
  ext ⟨i, j⟩; rw [mem_shp, mem_shp, h]

theorem sum_shape {s : Diagram} (hs : skew s) (ν : Diagram) {M : Type*}
    [AddCommMonoid M] (g : List Bool → M) :
    ∑ w ∈ (RW s).filter (fun w => shp w = ν), g (dsc w) =
      mult s ν • ∑ L ∈ LX ν, g (dsc (rows L)) := by
  rw [← sum_fiberwise_of_maps_to (t := ((RW s).filter fun w => shp w = ν).image insP)
    fun w hw => mem_image_of_mem insP hw]
  rw [mult, ← sum_const]
  refine sum_congr rfl fun P hP => ?_
  obtain ⟨w₀, hw₀, rfl⟩ := mem_image.1 hP
  obtain ⟨h1, rfl⟩ := mem_filter.1 hw₀
  rw [← sum_class hs h1 g]
  refine sum_congr ?_ fun _ _ => rfl
  ext w
  simp only [mem_filter, and_assoc]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, shp_congr h.2, h.2⟩⟩

/-! ## The coupling in terms of fillings -/

/-- The row word of a filling, in the order of the labels. -/
abbrev word {s : Diagram} (f : Filling s) : List ℕ := rows (cells f)

/-- The descent pattern of a filling: entry `i` tells whether `i + 2` is in a lower row than
`i + 1`. -/
abbrev des {s : Diagram} (f : Filling s) : List Bool := dsc (word f)

/-- The random straight shape of a filling. -/
noncomputable abbrev V {s : Diagram} (f : Filling s) : Diagram := shp (word f)

theorem V_straight {s : Diagram} (f : Filling s) : straight (V f) := shp_straight _

theorem V_card {s : Diagram} (f : Filling s) : (V f).card = s.card := by
  rw [V, shp_card]; simp [word, rows, cells]

theorem mem_RW_word {s : Diagram} {f : Filling s} (hf : f ∈ tabs s) : word f ∈ RW s :=
  mem_image_of_mem _ (mem_image_of_mem _ hf)

/-- Given the shape, the descent pattern is that of a uniform standard tableau of the shape; the
number of tableaux with shape `ν` is a multiple `mult s ν` of the number of tableaux of `ν`. -/
theorem coupling {s : Diagram} (hs : skew s) (ν : Diagram) {M : Type*}
    [AddCommMonoid M] (g : List Bool → M) :
    ∑ f ∈ (tabs s).filter (fun f => V f = ν), g (des f) =
      mult s ν • ∑ f ∈ tabs ν, g (des f) := by
  obtain ⟨m, l, hp⟩ := hs.exists_prof
  rw [← sum_LX ν fun L => g (dsc (rows L)), ← sum_shape hs, sum_filter, sum_filter,
    hp.sum_RW fun w => if shp w = ν then g (dsc w) else 0]

theorem card_shape {s : Diagram} (hs : skew s) (ν : Diagram) :
    ((tabs s).filter fun f => V f = ν).card = mult s ν * (tabs ν).card := by
  have := coupling hs ν fun _ => 1
  simpa only [sum_const, smul_eq_mul, mul_one] using this

/-- Averages over a skew shape are averages over the random straight shape. -/
theorem sum_V {s : Diagram} (hs : skew s) (G : Diagram → List Bool → ℝ) :
    ∑ f ∈ tabs s, G (V f) (des f) =
      ∑ f ∈ tabs s, (∑ q ∈ tabs (V f), G (V f) (des q)) / (tabs (V f)).card := by
  rw [← sum_fiberwise_of_maps_to (t := (tabs s).image V) fun f hf => mem_image_of_mem V hf,
    ← sum_fiberwise_of_maps_to (s := tabs s) (t := (tabs s).image V)
      fun f hf => mem_image_of_mem V hf]
  refine sum_congr rfl fun ν hν => ?_
  have e1 : ∑ f ∈ (tabs s).filter (fun f => V f = ν), G (V f) (des f) =
      ∑ f ∈ (tabs s).filter (fun f => V f = ν), G ν (des f) :=
    sum_congr rfl fun f hf => by rw [(mem_filter.1 hf).2]
  have e2 : ∑ f ∈ (tabs s).filter (fun f => V f = ν),
      (∑ q ∈ tabs (V f), G (V f) (des q)) / (tabs (V f)).card =
      ∑ f ∈ (tabs s).filter (fun f => V f = ν), (∑ q ∈ tabs ν, G ν (des q)) / (tabs ν).card :=
    sum_congr rfl fun f hf => by
      have := (mem_filter.1 hf).2
      rw [this]
  rw [e1, e2, coupling hs ν fun d => G ν d, sum_const, card_shape hs ν]
  obtain ⟨f, hf, hfν⟩ := mem_image.1 hν
  have hpos : 0 < ((tabs s).filter fun f => V f = ν).card :=
    card_pos.2 ⟨f, mem_filter.2 ⟨hf, hfν⟩⟩
  rw [card_shape hs ν] at hpos
  have h2 : ((tabs ν).card : ℝ) ≠ 0 := by
    have := Nat.pos_of_mul_pos_left hpos; positivity
  rw [nsmul_eq_mul, nsmul_eq_mul]; push_cast; field_simp

end BksSkewNormality
