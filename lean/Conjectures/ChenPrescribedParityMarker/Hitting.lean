import Conjectures.ChenPrescribedParityMarker.OddPaths

/-!
# The case in which few vertices fix the parity

Suppose that a small set `Z` meets all paths of odd label between two robust vertices.  A robust
vertex stays in the value of the haven when one more vertex is deleted.  Then all paths between two
robust vertices have one parity outside `Z`, and the parity-free theorem gives a half-integral
packing or a small cover.
-/

namespace ChenPrescribedParityMarker

variable {V ι : Type}

/-- `l` is a simple path for the demand `i` whose number of edges has the prescribed parity: it is
even exactly when `ev i = true`. -/
def PEl (G : SimpleGraph V) (e : ι × Bool ↪ V) (ev : ι → Bool) (i : ι) (l : List V) : Prop :=
  LP G l (e (i, false)) (e (i, true)) ∧ (l.length % 2 = 1 ↔ ev i = true)

/-- Paths of the prescribed parities for the demands in `I`, at most two through each vertex. -/
def HP (G : SimpleGraph V) (e : ι × Bool ↪ V) (ev : ι → Bool) (I : Finset ι) : Prop :=
  ∃ p : ι → List V, (∀ i ∈ I, PEl G e ev i (p i)) ∧
    ∀ v, ∀ a ∈ I, ∀ b ∈ I, ∀ c ∈ I, v ∈ p a → v ∈ p b → v ∈ p c → a = b ∨ a = c ∨ b = c

/-- `S` meets every path of the prescribed parity of every demand. -/
def PHit (G : SimpleGraph V) (e : ι × Bool ↪ V) (ev : ι → Bool) (S : Finset V) : Prop :=
  ∀ i l, PEl G e ev i l → ∃ v ∈ S, v ∈ l

/-- Disjoint paths of the prescribed parities form a packing. -/
lemma hp_of_disjoint [DecidableEq ι] {κ : Type} {G : SimpleGraph V} {e : ι × Bool ↪ V}
    {ev : ι → Bool} (T : Finset κ) (g : κ → ι) (l : κ → List V)
    (h : ∀ k ∈ T, PEl G e ev (g k) (l k))
    (hd : ∀ k ∈ T, ∀ k' ∈ T, k ≠ k' → ∀ v ∈ l k, v ∉ l k') :
    ∃ I : Finset ι, I.card = T.card ∧ HP G e ev I := by
  classical
  have ginj : ∀ k ∈ T, ∀ k' ∈ T, g k = g k' → k = k' := by
    intro k hk k' hk' e'
    by_contra hne
    exact hd k hk k' hk' hne _ (h k hk).1.start_mem (e' ▸ (h k' hk').1.start_mem)
  refine ⟨T.image g, Finset.card_image_of_injOn (fun k hk k' hk' => ginj k hk k' hk'),
    fun i => if h : ∃ k ∈ T, g k = i then l h.choose else [], ?_, ?_⟩
  · intro i hi
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
    have hex : ∃ k' ∈ T, g k' = g k := ⟨k, hk, rfl⟩
    simp only [dite_eq_left hex]
    have := ginj _ hex.choose_spec.1 k hk hex.choose_spec.2
    rw [this]; exact h k hk
  · intro v a ha b hb _ _ hva hvb _
    left
    have hxa : ∃ k' ∈ T, g k' = a := by simpa using ha
    have hxb : ∃ k' ∈ T, g k' = b := by simpa using hb
    simp only [dite_eq_left hxa] at hva
    simp only [dite_eq_left hxb] at hvb
    have : hxa.choose = hxb.choose := by
      by_contra hne
      exact hd _ hxa.choose_spec.1 _ hxb.choose_spec.1 hne v hva hvb
    rw [← hxa.choose_spec.2, ← hxb.choose_spec.2, this]

/-- `w` stays in the haven value at `Z` after the deletion of any other vertex. -/
def Robust [DecidableEq V] {G : SimpleGraph V} {θ : ℕ} (h : Haven G θ) (Z : Finset V) (w : V) :
    Prop := w ∉ Z ∧ ∀ v, v ≠ w → w ∈ h.β (insert v Z)

section

variable [DecidableEq V] {G : SimpleGraph V} {θ : ℕ} {h : Haven G θ} {Z : Finset V}

omit [DecidableEq V] in
lemma haven_list (S : Finset V) (hS : S.card ≤ θ) {l : List V} (hl : l.IsChain G.Adj)
    (hlS : ∀ v ∈ l, v ∉ S) {a : V} (ha : a ∈ l) (haβ : a ∈ h.β S) : ∀ v ∈ l, v ∈ h.β S :=
  conn_sub (list_conn l hl) _ ha haβ
    (fun x _ hxβ y hy hxy => h.closed S hS x hxβ y (hlS y hy) hxy)

/-- A path outside `Z` between robust vertices has only robust vertices. -/
lemma robust_path (hZ : Z.card + 2 ≤ θ) {l : List V} {p q : V} (hl : LP G l p q)
    (hlZ : ∀ v ∈ l, v ∉ Z) (hp : Robust h Z p) (hq : Robust h Z q) : ∀ w ∈ l, Robust h Z w := by
  intro w hw
  refine ⟨hlZ w hw, fun v hvw => ?_⟩
  obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hw
  have hc : (insert v Z).card ≤ θ := (Finset.card_insert_le _ _).trans (by omega)
  have hn := List.nodup_append.mp hl.1
  have key : ∀ m : List V, m.IsChain G.Adj → (∀ x ∈ m, x ∈ l1 ++ w :: l2) → v ∉ m → w ∈ m →
      ∀ r ∈ m, Robust h Z r → w ∈ h.β (insert v Z) := by
    intro m hm hsub hvm hwm r hr hrR
    have hrv : v ≠ r := fun e => hvm (e ▸ hr)
    refine haven_list (insert v Z) hc hm ?_ hr (hrR.2 v hrv) w hwm
    intro x hx hxS
    rcases Finset.mem_insert.mp hxS with rfl | hxZ
    · exact hvm hx
    · exact hlZ x (hsub x hx) hxZ
  by_cases hv2 : v ∈ l2
  · refine key (l1 ++ [w]) hl.left.2.1 (by intro x; simp; tauto) ?_ (by simp) p hl.left.start_mem hp
    intro hvm
    rcases List.mem_append.mp hvm with h1 | h1
    · exact hn.2.2 v h1 v (by simp [hv2]) rfl
    · exact hvw (by simpa using h1)
  · refine key (w :: l2) hl.right.2.1 (by intro x; simp; tauto) ?_ (by simp) q hl.right.end_mem hq
    intro hvm
    rcases List.mem_cons.mp hvm with h1 | h1
    · exact hvw h1
    · exact hv2 h1

/-- Two paths that each have only their last vertex robust end together when they meet. -/
lemma gate_unique (hZ : Z.card + 2 ≤ θ) {l l' : List V} {a a' g g' w : V} (hl : LP G l a g)
    (hl' : LP G l' a' g') (hlZ : ∀ v ∈ l, v ∉ Z) (hlZ' : ∀ v ∈ l', v ∉ Z)
    (hg : Robust h Z g) (hg' : Robust h Z g') (h1 : ∀ v ∈ l, Robust h Z v → v = g)
    (h1' : ∀ v ∈ l', Robust h Z v → v = g') (hw : w ∈ l) (hw' : w ∈ l') : g = g' := by
  obtain ⟨s1, x, s2, e1, hx, hs1⟩ := first_hit {v | v ∈ l'} l.reverse ⟨w, by simpa using hw, hw'⟩
  obtain ⟨u1, u2, e2⟩ := List.append_of_mem (show x ∈ l' from hx)
  have r1 := hl.rev
  rw [e1] at r1
  have r2 := hl'
  rw [e2] at r2
  have hm1 : ∀ v ∈ s1 ++ [x], v ∈ l := by
    intro v hv
    have : v ∈ l.reverse := by rw [e1]; simp at hv ⊢; tauto
    simpa using this
  have hm2 : ∀ v ∈ x :: u2, v ∈ l' := by
    intro v hv; rw [e2]; simp at hv ⊢; tauto
  obtain ⟨n, n1, _, n3⟩ := r1.left.trans r2.right (by
    intro v hv hv'
    rcases List.mem_append.mp hv with h | h
    · exact absurd (hm2 v hv') (hs1 v h)
    · simpa using h)
  have hxR : Robust h Z x := robust_path hZ n1 (by
    intro v hv
    rcases (n3 v).mp hv with h | h
    · exact hlZ v (hm1 v h)
    · exact hlZ' v (hm2 v h)) hg hg' x ((n3 x).mpr (Or.inl (by simp)))
  exact (h1 x (hm1 x (by simp)) hxR).symm.trans (h1' x hx hxR)

/-- The segment of a path between two of its members. -/
lemma seg {l : List V} {a b g w : V} (hl : LP G l a b) (hg : g ∈ l) (hw : w ∈ l) :
    ∃ l' a', LP G l' a' g ∧ w ∈ l' ∧ ∀ v ∈ l', v ∈ l := by
  obtain ⟨s, r, rfl⟩ := List.append_of_mem hg
  by_cases h : w ∈ s ++ [g]
  · exact ⟨_, _, hl.left, h, by intro v; simp; tauto⟩
  · refine ⟨_, _, hl.right.rev, ?_, by intro v; simp; tauto⟩
    simp at h hw ⊢; tauto

/-- A path that always lies in the haven has a robust vertex. -/
lemma exists_robust (hZ : Z.card + 2 ≤ θ) {l : List V} {a b : V} (hl : LP G l a b)
    (hlZ : ∀ v ∈ l, v ∉ Z)
    (hH : ∀ S : Finset V, S.card ≤ θ → (∀ v ∈ l, v ∉ S) → ∀ v ∈ l, v ∈ h.β S) :
    ∃ w ∈ l, Robust h Z w := by
  by_contra hcon
  push Not at hcon
  have cut : ∀ w ∈ l, ∃ v ∈ l, v ≠ w ∧ w ∉ h.β (insert v Z) := by
    intro w hw
    have h1 := hcon w hw
    unfold Robust at h1
    push Not at h1
    obtain ⟨v, hv, hvβ⟩ := h1 (hlZ w hw)
    refine ⟨v, ?_, hv, hvβ⟩
    by_contra hvl
    refine hvβ (hH (insert v Z) ((Finset.card_insert_le _ _).trans (by omega)) ?_ w hw)
    intro x hx hxS
    rcases Finset.mem_insert.mp hxS with rfl | hxZ
    · exact hvl hx
    · exact hlZ x hx hxZ
  have hc1 : ∀ v, (insert v Z).card ≤ θ := fun v => (Finset.card_insert_le _ _).trans (by omega)
  have hpre : ∀ s v t, l = s ++ v :: t → ∀ x ∈ s, x ∉ h.β (insert v Z) →
      ∀ y ∈ s, y ∉ h.β (insert v Z) := by
    intro s v t e x hx hxβ y hy hyβ
    have hn := hl.1
    rw [e] at hn
    have hch := hl.2.1
    rw [e] at hch
    refine hxβ (haven_list (insert v Z) (hc1 v) hch.left_of_append ?_ hy hyβ x hx)
    intro z hz hzS
    rcases Finset.mem_insert.mp hzS with rfl | hzZ
    · exact (List.nodup_append.mp hn).2.2 z hz z (by simp) rfl
    · exact hlZ z (by rw [e]; simp [hz]) hzZ
  have sub2 : ∀ u v, h.β (insert u (insert v Z)) ⊆ h.β (insert v Z) := fun u v =>
    h.anti _ _ (Finset.subset_insert _ _) ((Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right (Finset.card_insert_le _ _) 1 |>.trans (by omega)))
  have hc2 : ∀ u v, (insert u (insert v Z)).card ≤ θ := fun u v =>
    (Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right (Finset.card_insert_le _ _) 1 |>.trans (by omega))
  have cross : ∀ u ∈ l, ∀ v, u ≠ v → v ∉ h.β (insert u Z) → u ∉ h.β (insert v Z) → False := by
    intro u hu v huv hv1 hu1
    have eqq : ∀ x y, x ∉ h.β (insert y Z) → h.β (insert y Z) ⊆ h.β (insert x (insert y Z)) := by
      intro x y hx
      obtain ⟨z, hz⟩ := h.ne _ (hc2 x y)
      refine conn_sub (h.conn _ (hc1 y)) _ (sub2 x y hz) hz ?_
      intro a _ ha b hb hab
      refine h.closed _ (hc2 x y) a ha b ?_ hab
      intro hbS
      rcases Finset.mem_insert.mp hbS with rfl | hbS
      · exact hx hb
      · exact h.disj _ (hc1 y) b hbS hb
    have e12 : h.β (insert u Z) ⊆ h.β (insert v Z) := by
      refine (eqq v u hv1).trans ?_
      rw [Finset.insert_comm]
      exact sub2 u v
    obtain ⟨z, hz⟩ := h.ne _ (hc1 u)
    have hsub : h.β Z ⊆ h.β (insert u Z) := by
      refine conn_sub (h.conn Z (by omega)) _
        (h.anti _ _ (Finset.subset_insert _ _) (hc1 u) hz) hz ?_
      intro a _ ha b hb hab
      have hbZ : b ∉ Z := fun hbZ => h.disj Z (by omega) b hbZ hb
      by_cases hbu : b = u
      · subst hbu
        refine absurd (h.closed _ (hc1 v) a (e12 ha) b ?_ hab) hu1
        intro hbS
        rcases Finset.mem_insert.mp hbS with h' | h'
        · exact huv h'
        · exact hbZ h'
      · refine h.closed _ (hc1 u) a ha b ?_ hab
        intro hbS
        rcases Finset.mem_insert.mp hbS with h' | h'
        · exact hbu h'
        · exact hbZ h'
    exact h.disj _ (hc1 u) u (Finset.mem_insert_self _ _)
      (hsub (hH Z (by omega) hlZ u hu))
  have main : ∀ n s v t, t.length < n → l = s ++ v :: t → (∀ x ∈ s, x ∉ h.β (insert v Z)) →
      False := by
    intro n
    induction n with
    | zero => intro s v t ht; omega
    | succ n ih =>
      intro s v t ht e hs
      obtain ⟨u, hu, huv, hvβ⟩ := cut v (by rw [e]; simp)
      have hu' := hu
      rw [e] at hu'
      rcases List.mem_append.mp hu' with hus | hut
      · exact cross u hu v huv hvβ (hs u hus)
      · obtain ⟨t1, t2, rfl⟩ := List.append_of_mem ((List.mem_cons.mp hut).resolve_left huv)
        have e' : l = (s ++ v :: t1) ++ u :: t2 := by rw [e]; simp
        exact ih (s ++ v :: t1) u t2 (by simp at ht; omega) e'
          (hpre _ _ _ e' v (by simp) hvβ)
  obtain ⟨v, hv, hva, haβ⟩ := cut a hl.start_mem
  obtain ⟨s, t, e⟩ := List.append_of_mem hv
  have has : a ∈ s := by
    have h1 := hl.2.2.1
    rw [e] at h1
    cases s with
    | nil => simp at h1; exact absurd h1 hva
    | cons d s => simp at h1; simp [h1]
  exact main _ s v t (Nat.lt_succ_self _) e (hpre s v t e a has haβ)

/-- Outside `Z` all paths between two robust vertices have the same parity. -/
lemma robust_parity [Fintype V] (hZ : Z.card + 2 ≤ θ) (c : V → Bool) {x y p q : V} (hxy : x ≠ y)
    (hx : Robust h Z x) (hy : Robust h Z y)
    (hlab : ∀ l, LP G l x y → lab c l x y = 1 → ∃ v ∈ l, v ∈ Z)
    (hp : Robust h Z p) (hq : Robust h Z q) {l m : List V} (hl : LP G l p q) (hm : LP G m p q)
    (hlZ : ∀ v ∈ l, v ∉ Z) (hmZ : ∀ v ∈ m, v ∉ Z) : l.length % 2 = m.length % 2 := by
  by_contra hne
  obtain ⟨O, A, B, hO, hA, hB, hpA, hqB, hAB, hOA, hOB, hsub⟩ := odd_core _ l m p q le_rfl hl hm hne
  have hsubZ : ∀ v, v ∈ O ∨ v ∈ A ∨ v ∈ B → v ∈ {v | v ∉ Z} := by
    intro v hv
    rcases hsub v hv with h1 | h1
    · exact hlZ v h1
    · exact hmZ v h1
  have hβ : ∀ v, ∀ z ∈ h.β (insert v Z), z ∈ {v | v ∉ Z} ∧ z ≠ v := by
    intro v z hz
    have h1 := h.disj (insert v Z) ((Finset.card_insert_le _ _).trans (by omega))
    exact ⟨fun hzZ => h1 z (Finset.mem_insert_of_mem hzZ) hz,
      fun e => h1 z (by rw [e]; exact Finset.mem_insert_self _ _) hz⟩
  have hcβ : ∀ v, Conn G (h.β (insert v Z)) := fun v =>
    h.conn _ ((Finset.card_insert_le _ _).trans (by omega))
  obtain ⟨l1, l2, a1, a2, a3, a4, a5⟩ := flex hxy (U := {v | v ∉ Z}) hx.1 hy.1 hO
    (fun v hv => hsubZ v (Or.inl hv)) (by
      intro v
      have hxyv : x ∈ h.β (insert v Z) ∨ y ∈ h.β (insert v Z) := by
        by_cases hvx : v = x
        · exact Or.inr (hy.2 v (fun e => hxy (hvx.symm.trans e)))
        · exact Or.inl (hx.2 v hvx)
      have go : ∀ K : Set V, Conn G K → v ∉ K → (∀ z ∈ K, z ∈ {v | v ∉ Z}) →
          (∃ r ∈ K, Robust h Z r) → (∃ z ∈ O, z ∈ K) →
          ∃ K, Conn G K ∧ K ⊆ {v | v ∉ Z} ∧ v ∉ K ∧ (x ∈ K ∨ y ∈ K) ∧ ∃ z ∈ O, z ∈ K := by
        rintro K hK hvK hKZ ⟨r, hrK, hr⟩ ⟨z, hz, hzK⟩
        have hvr : v ≠ r := fun e => hvK (e ▸ hrK)
        refine ⟨h.β (insert v Z) ∪ K, conn_union (hcβ v) hK (hr.2 v hvr) hrK, ?_, ?_, ?_,
          z, hz, Or.inr hzK⟩
        · rintro w (hw | hw)
          · exact (hβ v w hw).1
          · exact hKZ w hw
        · rintro (hw | hw)
          · exact (hβ v v hw).2 rfl
          · exact hvK hw
        · exact hxyv.imp Or.inl Or.inl
      by_cases hvA : v ∈ A
      · exact go B hB (Set.disjoint_left.mp hAB hvA) (fun z hz => hsubZ z (Or.inr (Or.inr hz)))
          ⟨q, hqB, hq⟩ hOB
      · exact go A hA hvA (fun z hz => hsubZ z (Or.inr (Or.inl hz))) ⟨p, hpA, hp⟩ hOA)
  have hone : lab c l1 x y = 1 ∨ lab c l2 x y = 1 := by simp only [lab]; omega
  rcases hone with h1 | h1
  · obtain ⟨v, hv, hvZ⟩ := hlab l1 a1 h1
    exact a3 v hv hvZ
  · obtain ⟨v, hv, hvZ⟩ := hlab l2 a2 h1
    exact a4 v hv hvZ

omit [DecidableEq V] in
/-- The first and the last member of a list in `B`. -/
lemma two_gates (B : Set V) {l : List V} (hn : l.Nodup) (h2 : ∃ u ∈ l, ∃ v ∈ l, u ≠ v ∧ u ∈ B ∧ v ∈ B) :
    ∃ l1 x m y l3, l = l1 ++ x :: (m ++ y :: l3) ∧ x ∈ B ∧ y ∈ B ∧ (∀ v ∈ l1, v ∉ B) ∧
      ∀ v ∈ l3, v ∉ B := by
  obtain ⟨u, hu, v, hv, huv, huB, hvB⟩ := h2
  obtain ⟨l1, x, r, rfl, hx, h1⟩ := first_hit B l ⟨u, hu, huB⟩
  have hr : ∃ w ∈ r, w ∈ B := by
    have aux : ∀ w ∈ l1 ++ x :: r, w ∈ B → w = x ∨ w ∈ r := by
      intro w hw hwB
      simp only [List.mem_append, List.mem_cons] at hw
      rcases hw with hw | hw | hw
      · exact absurd hwB (h1 w hw)
      · exact Or.inl hw
      · exact Or.inr hw
    rcases aux u hu huB with h | h
    · rcases aux v hv hvB with h' | h'
      · exact absurd (h.trans h'.symm) huv
      · exact ⟨v, h', hvB⟩
    · exact ⟨u, h, huB⟩
  obtain ⟨w, hw, hwB⟩ := hr
  obtain ⟨s1, y, s2, e, hy, h3⟩ := first_hit B r.reverse ⟨w, by simpa using hw, hwB⟩
  have e' : r = s2.reverse ++ y :: s1.reverse := by
    have := congrArg List.reverse e
    simpa using this
  exact ⟨l1, x, s2.reverse, y, s1.reverse, by rw [e'], hx, hy, h1, fun v hv => h3 v (by simpa using hv)⟩

end

/-- The graph on the vertices in `B` with two new leaves for each `k`, attached at `g k`. -/
def Leaf {κ : Type} (G : SimpleGraph V) (B : Set V) (g : κ → V) : SimpleGraph (V ⊕ κ) where
  Adj x y := match x, y with
    | .inl u, .inl v => G.Adj u v ∧ u ∈ B ∧ v ∈ B
    | .inl u, .inr k => u = g k
    | .inr k, .inl u => u = g k
    | .inr _, .inr _ => False
  symm := ⟨by
    rintro (u | k) (v | k') h
    · exact ⟨h.1.symm, h.2.2, h.2.1⟩
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨by
    rintro (u | k) h
    · exact G.loopless.irrefl _ h.1
    · exact h⟩

lemma leaf_conn {κ : Type} {G : SimpleGraph V} {B : Set V} {g : κ → V} (hg : ∀ k, g k ∈ B)
    {C : Set (V ⊕ κ)} (hC : Conn (Leaf G B g) C) {k k' : κ} (hk : Sum.inr k ∈ C)
    (hk' : Sum.inr k' ∈ C) (hkk : k ≠ k') :
    Conn G {v | Sum.inl v ∈ C} ∧ (∀ v, Sum.inl v ∈ C → v ∈ B) ∧ ∀ j, Sum.inr j ∈ C → Sum.inl (g j) ∈ C := by
  have nbr : ∀ x ∈ C, ∃ y ∈ C, (Leaf G B g).Adj x y := by
    intro x hx
    obtain ⟨z, hz, hxz⟩ : ∃ z ∈ C, x ≠ z := by
      by_cases h : x = Sum.inr k
      · exact ⟨_, hk', by rw [h]; simpa using hkk⟩
      · exact ⟨_, hk, h⟩
    rcases (Relation.ReflTransGen.cases_head (hC x hx z hz)) with h | ⟨y, hy, _⟩
    · exact absurd h hxz
    · exact ⟨y, hy.2.2, hy.1⟩
  have hgate : ∀ j, Sum.inr j ∈ C → Sum.inl (g j) ∈ C := by
    intro j hj
    obtain ⟨y, hy, hjy⟩ := nbr _ hj
    rcases y with v | j'
    · have : v = g j := hjy
      rw [← this]; exact hy
    · exact absurd hjy id
  have hB : ∀ v, Sum.inl v ∈ C → v ∈ B := by
    intro v hv
    obtain ⟨y, hy, hjy⟩ := nbr _ hv
    rcases y with u | j
    · exact hjy.2.1
    · have : v = g j := hjy
      rw [this]; exact hg j
  refine ⟨?_, hB, hgate⟩
  let φ : V ⊕ κ → V := fun x => match x with
    | .inl v => v
    | .inr j => g j
  intro u hu v hv
  have key : ∀ y, Relation.ReflTransGen (fun a b => (Leaf G B g).Adj a b ∧ a ∈ C ∧ b ∈ C)
      (Sum.inl u) y → Relation.ReflTransGen (fun a b => G.Adj a b ∧ a ∈ {v | Sum.inl v ∈ C} ∧
        b ∈ {v | Sum.inl v ∈ C}) u (φ y) := by
    intro y hy
    induction hy with
    | refl => exact Relation.ReflTransGen.refl
    | @tail y z _ hyz ih =>
      rcases y with a | j <;> rcases z with b | j'
      · exact ih.tail ⟨hyz.1.1, hyz.2.1, hyz.2.2⟩
      · have : a = g j' := hyz.1
        rw [this] at ih; exact ih
      · have : b = g j := hyz.1
        simp only [φ] at ih ⊢
        rw [this]; exact ih
      · exact absurd hyz.1 id
  exact key _ (hC _ hu _ hv)

/-- The case in which a bounded set `Z` meets all paths between two robust vertices `x` and `y` that
do not fit the colouring `c`. -/
theorem hitting_case (t : ℕ) : ∃ f : ℕ, ∀ (V ι : Type) [Fintype V] [Fintype ι] [DecidableEq V]
    (G : SimpleGraph V) (e : ι × Bool ↪ V) (ev : ι → Bool) (θ : ℕ) (h : Haven G θ) (c : V → Bool)
    (Z : Finset V) (x y : V), Z.card + 2 ≤ θ → x ≠ y → Robust h Z x → Robust h Z y →
    (∀ l, LP G l x y → lab c l x y = 1 → ∃ v ∈ l, v ∈ Z) →
    (∀ i l, PEl G e ev i l → ∀ S : Finset V, S.card ≤ θ → (∀ v ∈ l, v ∉ S) → ∀ v ∈ l, v ∈ h.β S) →
    (∃ I : Finset ι, I.card = t ∧ HP G e ev I) ∨
      ∃ S : Finset V, S.card ≤ Z.card + f ∧ PHit G e ev S := by
  classical
  obtain ⟨f0, hf0⟩ := main_sets t
  refine ⟨t + f0, fun V ι _ _ _ G e ev θ h c Z x y hZ hxy hx hy hlab hH => ?_⟩
  -- paths with one robust vertex
  let P1 : V → ι × List V → Prop := fun g q => PEl G e ev q.1 q.2 ∧ (∀ v ∈ q.2, v ∉ Z) ∧ g ∈ q.2 ∧
    Robust h Z g ∧ ∀ v ∈ q.2, Robust h Z v → v = g
  let D1 : Finset V := Finset.univ.filter (fun g => ∃ q, P1 g q)
  by_cases hD1 : t ≤ D1.card
  · left
    obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq hD1
    have hT' : ∀ g ∈ T, ∃ q, P1 g q := fun g hg => (Finset.mem_filter.mp (hT hg)).2
    by_cases hT0 : T = ∅
    · subst hT0
      exact ⟨∅, by simpa using hTc, fun _ => [], by simp, by simp⟩
    obtain ⟨g0, hg0⟩ := Finset.nonempty_iff_ne_empty.mpr hT0
    obtain ⟨q0, _⟩ := hT' g0 hg0
    have : Nonempty (ι × List V) := ⟨q0⟩
    choose! q hq using hT'
    obtain ⟨I, hI, hP⟩ := hp_of_disjoint T (fun g => (q g).1) (fun g => (q g).2)
      (fun g hg => (hq g hg).1) (by
        intro g hg g' hg' hne v hv hv'
        obtain ⟨a1, a2, a3, a4, a5⟩ := hq g hg
        obtain ⟨b1, b2, b3, b4, b5⟩ := hq g' hg'
        obtain ⟨l, a, l1, l2, l3⟩ := seg a1.1 a3 hv
        obtain ⟨l', a', l1', l2', l3'⟩ := seg b1.1 b3 hv'
        exact hne (gate_unique hZ l1 l1' (fun v hv => a2 v (l3 v hv)) (fun v hv => b2 v (l3' v hv))
          a4 b4 (fun v hv => a5 v (l3 v hv)) (fun v hv => b5 v (l3' v hv)) l2 l2'))
    exact ⟨I, hI.trans hTc, hP⟩
  push Not at hD1
  -- paths with at least two robust vertices
  let T2 : ι → Prop := fun i => ∃ l, PEl G e ev i l ∧ (∀ v ∈ l, v ∉ Z) ∧
    ∃ u ∈ l, ∃ v ∈ l, u ≠ v ∧ Robust h Z u ∧ Robust h Z v
  let κ := {i // T2 i}
  have hT2 : ∀ k : κ, ∃ (l1 : List V) (α : V) (m : List V) (β : V) (l3 : List V),
      PEl G e ev k.1 (l1 ++ α :: (m ++ β :: l3)) ∧ (∀ v ∈ l1 ++ α :: (m ++ β :: l3), v ∉ Z) ∧
      Robust h Z α ∧ Robust h Z β ∧ (∀ v ∈ l1, ¬ Robust h Z v) ∧ ∀ v ∈ l3, ¬ Robust h Z v := by
    rintro ⟨i, l, hl, hlZ, h2⟩
    obtain ⟨l1, α, m, β, l3, rfl, h3⟩ := two_gates {v | Robust h Z v} hl.1.1 h2
    exact ⟨l1, α, m, β, l3, hl, hlZ, h3⟩
  choose l1 α m β l3 g1 g2 g3 g4 g5 g6 using hT2
  have hnd := fun k => (g1 k).1.1
  have hαβ : ∀ k, α k ≠ β k := by
    intro k hk
    have := (List.nodup_append.mp (hnd k)).2.1
    exact (List.nodup_cons.mp this).1 (by rw [hk]; simp)
  let g : κ × Bool → V := fun p => if p.2 then β p.1 else α p.1
  have hgR : ∀ p, g p ∈ {v | Robust h Z v} := by
    rintro ⟨k, b⟩; cases b
    · exact g3 k
    · exact g4 k
  have pre : ∀ k, LP G (l1 k ++ [α k]) (e (k.1, false)) (α k) := fun k => (g1 k).1.left
  have post : ∀ k, LP G (β k :: l3 k) (β k) (e (k.1, true)) := by
    intro k
    have := (g1 k).1
    rw [show l1 k ++ α k :: (m k ++ β k :: l3 k) = (l1 k ++ α k :: m k) ++ β k :: l3 k by simp] at this
    exact this.right
  have midp : ∀ k, LP G (α k :: (m k ++ [β k])) (α k) (β k) := by
    intro k
    have := (g1 k).1.right
    exact LP.left (l1 := α k :: m k) this
  rcases hf0 (V ⊕ (κ × Bool)) κ (Leaf G {v | Robust h Z v} g) Function.Embedding.inr with
    ⟨I, hI, C, hC, hC3⟩ | ⟨S, hS, hSh⟩
  · left
    have hLC := fun k (hk : k ∈ I) => leaf_conn hgR (hC k hk).1 (hC k hk).2.1 (hC k hk).2.2
      (by simp)
    have hαC : ∀ k ∈ I, Sum.inl (α k) ∈ C k := fun k hk => (hLC k hk).2.2 _ (hC k hk).2.1
    have hβC : ∀ k ∈ I, Sum.inl (β k) ∈ C k := fun k hk => (hLC k hk).2.2 _ (hC k hk).2.2
    have hnew : ∀ k, ∃ n : List V, k ∈ I → PEl G e ev k.1 n ∧ ∀ v ∈ n,
        (v ∈ l1 k ++ [α k] ∨ v ∈ β k :: l3 k ∨ (Robust h Z v ∧ Sum.inl v ∈ C k)) := by
      intro k
      by_cases hk : k ∈ I
      swap
      · exact ⟨[], fun h => absurd h hk⟩
      obtain ⟨n, hn, hnC⟩ := conn_lp (hLC k hk).1 (hαC k hk) (hβC k hk)
      have hnR : ∀ v ∈ n, Robust h Z v := fun v hv => (hLC k hk).2.1 v (hnC v hv)
      have hpar := robust_parity hZ c hxy hx hy hlab (g3 k) (g4 k) hn (midp k)
        (fun v hv => (hnR v hv).1) (by
          intro v hv; refine g2 k v ?_
          simp at hv ⊢; tauto)
      obtain ⟨n1, a1, a2, a3⟩ := (pre k).trans hn (by
        intro v hv hv'
        rcases List.mem_append.mp hv with h1 | h1
        · exact absurd (hnR v hv') (g5 k v h1)
        · simpa using h1)
      obtain ⟨n2, b1, b2, b3⟩ := a1.trans (post k) (by
        intro v hv hv'
        rcases List.mem_cons.mp hv' with h1 | h1
        · exact h1
        · exfalso
          rcases (a3 v).mp hv with h2 | h2
          · have h3 := (List.nodup_append.mp (hnd k))
            rcases List.mem_append.mp h2 with h2 | h2
            · exact h3.2.2 v h2 v (by simp [h1]) rfl
            · have h2 : v = α k := by simpa using h2
              exact (List.nodup_cons.mp h3.2.1).1 (by rw [← h2]; simp [h1])
          · exact g6 k v h1 (hnR v h2))
      refine ⟨n2, fun _ => ⟨⟨b1, ?_⟩, ?_⟩⟩
      · rw [← (g1 k).2]
        have : n2.length % 2 = (l1 k ++ α k :: (m k ++ β k :: l3 k)).length % 2 := by
          simp at a2 b2 hpar ⊢; omega
        rw [this]
      · intro v hv
        rcases (b3 v).mp hv with h1 | h1
        · rcases (a3 v).mp h1 with h1 | h1
          · exact Or.inl h1
          · exact Or.inr (Or.inr ⟨hnR v h1, hnC v h1⟩)
        · exact Or.inr (Or.inl h1)
    choose n hn using hnew
    -- every vertex of a new path is charged to a robust vertex of its connected set
    have charge : ∀ v, ∃ w, ∀ k ∈ I, v ∈ n k → Sum.inl w ∈ C k := by
      intro v
      by_cases hvR : Robust h Z v
      · refine ⟨v, fun k hk hv => ?_⟩
        rcases (hn k hk).2 v hv with h1 | h1 | h1
        · rcases List.mem_append.mp h1 with h1 | h1
          · exact absurd hvR (g5 k v h1)
          · have h1 : v = α k := by simpa using h1
            rw [h1]; exact hαC k hk
        · rcases List.mem_cons.mp h1 with h1 | h1
          · rw [h1]; exact hβC k hk
          · exact absurd hvR (g6 k v h1)
        · exact h1.2
      · have half : ∀ k ∈ I, v ∈ n k → ∃ l a w, LP G l a w ∧ v ∈ l ∧ (∀ u ∈ l, u ∉ Z) ∧
            Robust h Z w ∧ (∀ u ∈ l, Robust h Z u → u = w) ∧ Sum.inl w ∈ C k := by
          intro k hk hv
          rcases (hn k hk).2 v hv with h1 | h1 | h1
          · refine ⟨_, _, _, pre k, h1, ?_, g3 k, ?_, hαC k hk⟩
            · intro u hu; refine g2 k u ?_
              simp at hu ⊢; tauto
            · intro u hu huR
              rcases List.mem_append.mp hu with h2 | h2
              · exact absurd huR (g5 k u h2)
              · simpa using h2
          · refine ⟨_, _, _, (post k).rev, List.mem_reverse.mpr h1, ?_, g4 k, ?_, hβC k hk⟩
            · intro u hu; refine g2 k u ?_
              simp at hu ⊢; tauto
            · intro u hu huR
              rcases List.mem_cons.mp (List.mem_reverse.mp hu) with h2 | h2
              · exact h2
              · exact absurd huR (g6 k u h2)
          · exact absurd h1.1 hvR
        by_cases hex : ∃ k ∈ I, v ∈ n k
        · obtain ⟨k0, hk0, hv0⟩ := hex
          obtain ⟨l, a, w, q1, q2, q3, q4, q5, _⟩ := half k0 hk0 hv0
          refine ⟨w, fun k hk hv => ?_⟩
          obtain ⟨l', a', w', r1, r2, r3, r4, r5, r6⟩ := half k hk hv
          rw [gate_unique hZ q1 r1 q3 r3 q4 r4 q5 r5 q2 r2]; exact r6
        · push Not at hex
          exact ⟨v, fun k hk hv => absurd hv (hex k hk)⟩
    let N : ι → List V := fun i => if hi : T2 i then n ⟨i, hi⟩ else []
    have hN : ∀ k : κ, N k.1 = n k := fun k => dite_eq_left k.2
    refine ⟨I.map (Function.Embedding.subtype _), by rw [Finset.card_map, hI], N, ?_, ?_⟩
    · intro i hi
      obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hi
      change PEl G e ev k.1 (N k.1)
      rw [hN]; exact (hn k hk).1
    · intro v a ha b hb d hd hva hvb hvd
      obtain ⟨a, ha', rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨b, hb', rfl⟩ := Finset.mem_map.mp hb
      obtain ⟨d, hd', rfl⟩ := Finset.mem_map.mp hd
      change v ∈ N a.1 at hva
      change v ∈ N b.1 at hvb
      change v ∈ N d.1 at hvd
      rw [hN] at hva hvb hvd
      obtain ⟨w, hw⟩ := charge v
      rcases hC3 _ a ha' b hb' d hd' (hw a ha' hva) (hw b hb' hvb) (hw d hd' hvd) with h1 | h1 | h1
      · exact Or.inl (congrArg _ h1)
      · exact Or.inr (Or.inl (congrArg _ h1))
      · exact Or.inr (Or.inr (congrArg _ h1))
  · right
    let φ : V ⊕ (κ × Bool) → V := fun x => match x with
      | .inl v => v
      | .inr j => g j
    refine ⟨Z ∪ (D1 ∪ S.image φ), ?_, ?_⟩
    · have c1 := Finset.card_union_le Z (D1 ∪ S.image φ)
      have c2 := Finset.card_union_le D1 (S.image φ)
      have c3 : (S.image φ).card ≤ S.card := Finset.card_image_le
      omega
    · intro i l hl
      by_contra hcon
      push Not at hcon
      have hlZ : ∀ v ∈ l, v ∉ Z := fun v hv hvZ => hcon v (Finset.mem_union_left _ hvZ) hv
      obtain ⟨w, hw, hwR⟩ := exists_robust hZ hl.1 hlZ (hH i l hl)
      by_cases h2 : ∃ u ∈ l, ∃ v ∈ l, u ≠ v ∧ Robust h Z u ∧ Robust h Z v
      swap
      · push Not at h2
        refine hcon w (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (i, l), hl, hlZ, hw, hwR, ?_⟩))) hw
        intro v hv hvR
        by_contra hne
        exact h2 v hv w hw hne hvR hwR
      let k : κ := ⟨i, l, hl, hlZ, h2⟩
      obtain ⟨s1, a, s2, b, s3, rfl, ha, hb, h3, h4⟩ := two_gates {v | Robust h Z v} hl.1.1 h2
      have hl1 := hl.1.left
      have hl2 : LP G (b :: s3) b (e (i, true)) := by
        have := hl.1
        rw [show s1 ++ a :: (s2 ++ b :: s3) = (s1 ++ a :: s2) ++ b :: s3 by simp] at this
        exact this.right
      have ea : a = α k := gate_unique hZ hl1 (pre k)
        (fun v hv => hlZ v (by simp at hv ⊢; tauto)) (fun v hv => g2 k v (by simp at hv ⊢; tauto))
        ha (g3 k) (by
          intro v hv hvR
          rcases List.mem_append.mp hv with h5 | h5
          · exact absurd hvR (h3 v h5)
          · simpa using h5) (by
          intro v hv hvR
          rcases List.mem_append.mp hv with h5 | h5
          · exact absurd hvR (g5 k v h5)
          · simpa using h5) hl1.start_mem (pre k).start_mem
      have eb : b = β k := gate_unique hZ hl2.rev (post k).rev
        (fun v hv => hlZ v (by simp at hv ⊢; tauto)) (fun v hv => g2 k v (by simp at hv ⊢; tauto))
        hb (g4 k) (by
          intro v hv hvR
          rcases List.mem_cons.mp (List.mem_reverse.mp hv) with h5 | h5
          · exact h5
          · exact absurd hvR (h4 v h5)) (by
          intro v hv hvR
          rcases List.mem_cons.mp (List.mem_reverse.mp hv) with h5 | h5
          · exact h5
          · exact absurd hvR (g6 k v h5)) hl2.rev.start_mem (post k).rev.start_mem
      have hmid : LP G (a :: (s2 ++ [b])) a b := LP.left (l1 := a :: s2) hl.1.right
      have hmidl : ∀ v ∈ a :: (s2 ++ [b]), v ∈ s1 ++ a :: (s2 ++ b :: s3) := by
        intro v hv; simp at hv ⊢; tauto
      have hmidR := robust_path hZ hmid (fun v hv => hlZ v (hmidl v hv)) ha hb
      let K0 : Set (V ⊕ (κ × Bool)) := Sum.inl '' {v | v ∈ a :: (s2 ++ [b])}
      have hK0 : Conn (Leaf G {v | Robust h Z v} g) K0 := by
        rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
        have := hmid.conn u hu v hv
        refine this.lift Sum.inl ?_
        intro p q hpq
        exact ⟨⟨hpq.1, hmidR p hpq.2.1, hmidR q hpq.2.2⟩, ⟨p, hpq.2.1, rfl⟩, ⟨q, hpq.2.2, rfl⟩⟩
      have hK1 := conn_union_adj hK0 (conn_singleton (Sum.inr (k, false)))
        (a := Sum.inl a) (b := Sum.inr (k, false)) ⟨a, by simp, rfl⟩ rfl ea
      have hK2 := conn_union_adj hK1 (conn_singleton (Sum.inr (k, true)))
        (a := Sum.inl b) (b := Sum.inr (k, true)) (Or.inl ⟨b, by simp, rfl⟩) rfl eb
      obtain ⟨z, hz, hzK⟩ := hSh k _ hK2 (Or.inl (Or.inr rfl)) (Or.inr rfl)
      have hφ : φ z ∈ s1 ++ a :: (s2 ++ b :: s3) := by
        rcases hzK with (⟨u, hu, rfl⟩ | hz1) | hz1
        · exact hmidl u hu
        · rw [Set.mem_singleton_iff] at hz1
          rw [hz1]
          change α k ∈ _
          rw [← ea]; simp
        · rw [Set.mem_singleton_iff] at hz1
          rw [hz1]
          change β k ∈ _
          rw [← eb]; simp
      exact hcon (φ z) (Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ hz))) hφ

end ChenPrescribedParityMarker
