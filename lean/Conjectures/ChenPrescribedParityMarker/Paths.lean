import Conjectures.ChenPrescribedParityMarker.Free

/-!
# Paths as lists, odd cycles and flexible pairs

`LP G l a b` says that `l` is the vertex list of a simple path from `a` to `b`.  An odd cycle joins
any two of its vertices by paths of both parities.  If no single vertex separates a pair `x, y`
from an odd cycle then `x` and `y` are joined by paths of both parities as well.
-/

namespace ChenPrescribedParityMarker

variable {V : Type} {G : SimpleGraph V}

/-- `l` lists the vertices of a simple path of `G` from `a` to `b`. -/
def LP (G : SimpleGraph V) (l : List V) (a b : V) : Prop :=
  l.Nodup ∧ l.IsChain G.Adj ∧ l.head? = some a ∧ l.getLast? = some b

lemma LP.start_mem {l : List V} {a b : V} (h : LP G l a b) : a ∈ l :=
  List.mem_of_mem_head? (by rw [h.2.2.1]; rfl)

lemma LP.end_mem {l : List V} {a b : V} (h : LP G l a b) : b ∈ l :=
  List.mem_of_getLast? h.2.2.2

lemma LP.single (a : V) : LP G [a] a a := by simp [LP]

lemma LP.rev {l : List V} {a b : V} (h : LP G l a b) : LP G l.reverse b a := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨by simpa using h1, ?_, by simpa using h4, by simpa using h3⟩
  rw [List.isChain_reverse]
  exact h2.imp (fun _ _ h => h.symm)

lemma LP.left {l1 l2 : List V} {a b w : V} (h : LP G (l1 ++ w :: l2) a b) :
    LP G (l1 ++ [w]) a w := by
  obtain ⟨h1, h2, h3, _⟩ := h
  refine ⟨h1.sublist (by simp), ?_, ?_, by simp⟩
  · rw [show l1 ++ w :: l2 = (l1 ++ [w]) ++ l2 by simp] at h2
    exact h2.left_of_append
  · cases l1 <;> simpa using h3

lemma LP.right {l1 l2 : List V} {a b w : V} (h : LP G (l1 ++ w :: l2) a b) :
    LP G (w :: l2) w b := by
  obtain ⟨h1, h2, _, h4⟩ := h
  refine ⟨h1.sublist (by simp), h2.right_of_append, by simp, ?_⟩
  simpa using h4

lemma LP.join {l1 l2 : List V} {a b w : V} (h1 : LP G (l1 ++ [w]) a w) (h2 : LP G (w :: l2) w b)
    (hd : ∀ v ∈ l1, v ∉ l2) : LP G (l1 ++ w :: l2) a b := by
  obtain ⟨a1, a2, a3, _⟩ := h1
  obtain ⟨b1, b2, _, b4⟩ := h2
  refine ⟨?_, ?_, ?_, by simpa using b4⟩
  · rw [List.nodup_append] at a1 ⊢
    refine ⟨a1.1, b1, ?_⟩
    intro u hu v hv huv
    subst huv
    rcases List.mem_cons.mp hv with h | h
    · exact a1.2.2 u hu w (by simp) h
    · exact hd u hu h
  · cases l2 with
    | nil => exact a2
    | cons c l2 =>
      have h := List.isChain_cons_cons.mp b2
      rw [show l1 ++ w :: c :: l2 = (l1 ++ [w]) ++ c :: l2 by simp]
      refine List.IsChain.append a2 h.2 ?_
      intro x hx y hy
      simp only [List.getLast?_append, List.getLast?_singleton, Option.mem_def] at hx hy
      simp at hx hy
      subst hx; subst hy; exact h.1
  · cases l1 <;> simpa using a3

/-- The general form of `LP.join`, with the shared vertex as the end and the start. -/
lemma LP.trans {l m : List V} {a b w : V} (h1 : LP G l a w) (h2 : LP G m w b)
    (hd : ∀ v ∈ l, v ∈ m → v = w) :
    ∃ n, LP G n a b ∧ n.length + 1 = l.length + m.length ∧ ∀ v, v ∈ n ↔ v ∈ l ∨ v ∈ m := by
  obtain ⟨l1, rfl⟩ : ∃ l1, l = l1 ++ [w] := by
    have := h1.2.2.2
    obtain ⟨h, e⟩ := List.getLast?_eq_some_iff.mp this
    exact ⟨h, e⟩
  obtain ⟨m2, rfl⟩ : ∃ m2, m = w :: m2 := by
    have := h2.2.2.1
    cases m with
    | nil => simp at this
    | cons c m => simp at this; exact ⟨m, by rw [this]⟩
  refine ⟨l1 ++ w :: m2, LP.join h1 h2 ?_, by simp; omega, by intro v; simp; tauto⟩
  intro v hv hv'
  have h := hd v (by simp [hv]) (by simp [hv'])
  subst h
  exact (List.nodup_cons.mp h2.1).1 hv'

lemma LP.conn {l : List V} {a b : V} (h : LP G l a b) : Conn G {v | v ∈ l} := list_conn l h.2.1

/-- The first member of `l` in `S`. -/
lemma first_hit (S : Set V) : ∀ l : List V, (∃ v ∈ l, v ∈ S) →
    ∃ l1 w l2, l = l1 ++ w :: l2 ∧ w ∈ S ∧ ∀ v ∈ l1, v ∉ S := by
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    intro h
    by_cases ha : a ∈ S
    · exact ⟨[], a, l, rfl, ha, by simp⟩
    · obtain ⟨v, hv, hvS⟩ := h
      rcases List.mem_cons.mp hv with rfl | hv
      · exact absurd hvS ha
      obtain ⟨l1, w, l2, h1, h2, h3⟩ := ih ⟨v, hv, hvS⟩
      refine ⟨a :: l1, w, l2, by simp [h1], h2, ?_⟩
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact ha
      · exact h3 u hu

lemma walk_lp {a b : V} (p : G.Walk a b) (hp : p.IsPath) : LP G p.support a b := by
  refine ⟨hp.support_nodup, p.isChain_adj_support, ?_, ?_⟩
  · cases p <;> simp
  · rw [List.getLast?_eq_getLast_of_ne_nil p.support_ne_nil, p.getLast_support]

lemma lp_walk : ∀ (l : List V) {a b : V}, LP G l a b → ∃ p : G.Walk a b, p.IsPath ∧ p.support = l := by
  intro l
  induction l with
  | nil => intro a b h; simp [LP] at h
  | cons c l ih =>
    intro a b h
    have hc : c = a := by simpa using h.2.2.1
    subst hc
    cases l with
    | nil =>
      have : c = b := by simpa using h.2.2.2
      subst this
      exact ⟨.nil, by simp, by simp⟩
    | cons d l =>
      have hcd := List.isChain_cons_cons.mp h.2.1
      obtain ⟨p, hp, hs⟩ := ih (a := d) (b := b) (LP.right (l1 := [c]) h)
      refine ⟨.cons hcd.1 p, ?_, by simp [hs]⟩
      rw [SimpleGraph.Walk.cons_isPath_iff]
      exact ⟨hp, by rw [hs]; exact (List.nodup_cons.mp h.1).1⟩

lemma conn_lp {K : Set V} (hK : Conn G K) {u v : V} (hu : u ∈ K) (hv : v ∈ K) :
    ∃ l, LP G l u v ∧ ∀ x ∈ l, x ∈ K := by
  classical
  obtain ⟨p, hp, hs⟩ := conn_path hK hu hv
  exact ⟨_, walk_lp p hp, hs⟩

/-- A path inside a connected set from a given vertex to its first vertex in `S`. -/
lemma conn_first {K S : Set V} (hK : Conn G K) {u : V} (hu : u ∈ K) (h : ∃ v ∈ K, v ∈ S) :
    ∃ l w, LP G l u w ∧ w ∈ S ∧ (∀ x ∈ l, x ∈ K) ∧ ∀ x ∈ l, x ∈ S → x = w := by
  obtain ⟨v, hv, hvS⟩ := h
  obtain ⟨l, hl, hlK⟩ := conn_lp hK hu hv
  obtain ⟨l1, w, l2, rfl, hw, h1⟩ := first_hit S l ⟨v, hl.end_mem, hvS⟩
  refine ⟨l1 ++ [w], w, hl.left, hw, fun x hx => hlK x (by simp at hx ⊢; tauto), ?_⟩
  intro x hx hxS
  rcases List.mem_append.mp hx with hx | hx
  · exact absurd hxS (h1 x hx)
  · simpa using hx

/-- Any two distinct vertices of `O` are joined inside `O` by paths of both parities. -/
def OddCyc (G : SimpleGraph V) (O : Set V) : Prop :=
  ∀ z ∈ O, ∀ z' ∈ O, z ≠ z' → ∃ l m, LP G l z z' ∧ LP G m z z' ∧ (∀ v ∈ l, v ∈ O) ∧
    (∀ v ∈ m, v ∈ O) ∧ l.length % 2 ≠ m.length % 2

lemma oddCyc_of_cycle (C : List V) (hn : C.Nodup) (hc : C.IsChain G.Adj)
    (hcl : ∀ a b, C.head? = some a → C.getLast? = some b → G.Adj b a) (ho : C.length % 2 = 1) :
    OddCyc G {v | v ∈ C} := by
  intro z hz z' hz' hne
  obtain ⟨s, t, rfl⟩ := List.append_of_mem (show z ∈ C from hz)
  have hR : (z :: t ++ s).Nodup := by
    have : (s ++ z :: t).Perm (z :: t ++ s) := List.perm_append_comm
    exact this.nodup_iff.mp hn
  have hRc : (z :: t ++ s).IsChain G.Adj := by
    refine List.IsChain.append hc.right_of_append hc.left_of_append ?_
    intro x hx y hy
    refine hcl y x ?_ ?_
    · cases s with
      | nil => simp at hy
      | cons d s => simpa using hy
    · simpa using hx
  have hclose : ∀ b, (z :: t ++ s).getLast? = some b → (t ++ s) ≠ [] → G.Adj b z := by
    intro b hb hne
    rcases List.eq_nil_or_concat s with rfl | ⟨s', d, rfl⟩
    · refine hcl z b (by simp) ?_
      simpa using hb
    · have hd : d = b := by
        rw [List.concat_eq_append, ← List.append_assoc, List.getLast?_concat] at hb
        exact Option.some.inj hb
      subst hd
      simp only [List.concat_eq_append, List.append_assoc, List.singleton_append] at hc
      exact (List.isChain_cons_cons.mp hc.right_of_append).1
  have hz'R : z' ∈ t ++ s := by
    have : z' ∈ s ++ z :: t := hz'
    simp only [List.mem_append, List.mem_cons] at this ⊢
    rcases this with h | h | h
    · exact Or.inr h
    · exact absurd h.symm hne
    · exact Or.inl h
  obtain ⟨r1, r2, hr⟩ := List.append_of_mem hz'R
  have hlen : r1.length + r2.length + 1 = t.length + s.length := by
    have := congrArg List.length hr; simp at this; omega
  simp only [List.cons_append, hr] at hR hRc hclose
  have hsub : ∀ v, v ∈ z :: (r1 ++ z' :: r2) → v ∈ s ++ z :: t := by
    intro v hv
    rw [← hr] at hv
    simp only [List.mem_append, List.mem_cons] at hv ⊢; tauto
  have h1 : LP G (z :: r1 ++ [z']) z z' := by
    have : LP G (z :: r1 ++ z' :: r2) z ((z' :: r2).getLast (by simp)) :=
      ⟨by simpa using hR, by simpa using hRc, by simp, by
        rw [List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_eq_getLast_of_ne_nil]⟩
    exact this.left
  have h2 : LP G (z' :: r2) z' ((z' :: r2).getLast (by simp)) :=
    ⟨hR.sublist ((List.sublist_append_right _ _).trans (List.sublist_cons_self _ _)),
      (List.IsChain.right_of_append (l₁ := z :: r1) (by simpa using hRc)), by simp, by
        rw [List.getLast?_eq_getLast_of_ne_nil]⟩
  have hadj : G.Adj ((z' :: r2).getLast (by simp)) z := by
    refine hclose _ ?_ (by simp)
    rw [← List.cons_append, List.getLast?_append_of_ne_nil _ (by simp),
      List.getLast?_eq_getLast_of_ne_nil]
  have hzr : z ∉ z' :: r2 := by
    intro h
    exact (List.nodup_cons.mp hR).1 (List.mem_append_right _ h)
  have h3 : LP G (z :: (z' :: r2).reverse) z z' := by
    have hr2 := h2.rev
    refine ⟨List.nodup_cons.mpr ⟨by rwa [List.mem_reverse], hr2.1⟩, ?_, by simp, ?_⟩
    · have hne' : (z' :: r2).reverse ≠ [] := by simp
      obtain ⟨d, w, hdw⟩ := List.exists_cons_of_ne_nil hne'
      have hh := hr2.2.2.1
      have hcc := hr2.2.1
      rw [hdw] at hh hcc ⊢
      have : d = (z' :: r2).getLast (by simp) := by simpa using hh
      exact List.isChain_cons_cons.mpr ⟨by rw [this]; exact hadj.symm, hcc⟩
    · rw [List.getLast?_cons, hr2.2.2.2]; rfl
  refine ⟨_, _, h1, h3, ?_, ?_, ?_⟩
  · intro v hv
    exact hsub v (by simp only [List.cons_append, List.mem_cons, List.mem_append] at hv ⊢; simp at hv; tauto)
  · intro v hv
    exact hsub v (by simp only [List.mem_cons, List.mem_append, List.mem_reverse] at hv ⊢; tauto)
  · simp at ho ⊢; omega

/-- Two paths of different parity with the same ends contain an odd cycle that is joined to the two
ends by disjoint connected sets. -/
lemma odd_core : ∀ (n : ℕ) (P Q : List V) (a b : V), P.length + Q.length ≤ n → LP G P a b →
    LP G Q a b → P.length % 2 ≠ Q.length % 2 →
    ∃ O A B : Set V, OddCyc G O ∧ Conn G A ∧ Conn G B ∧ a ∈ A ∧ b ∈ B ∧ Disjoint A B ∧
      (∃ z ∈ O, z ∈ A) ∧ (∃ z ∈ O, z ∈ B) ∧ ∀ v, v ∈ O ∨ v ∈ A ∨ v ∈ B → v ∈ P ∨ v ∈ Q := by
  intro n
  induction n with
  | zero =>
    intro P Q a b hn hP _ _
    have := List.length_pos_of_mem hP.start_mem
    omega
  | succ n ih =>
    intro P Q a b hn hP hQ hne
    obtain ⟨p, rfl⟩ : ∃ p, P = a :: p := by
      cases P with
      | nil => simp [LP] at hP
      | cons c p => have := hP.2.2.1; simp at this; exact ⟨p, by rw [this]⟩
    obtain ⟨q, rfl⟩ : ∃ q, Q = a :: q := by
      cases Q with
      | nil => simp [LP] at hQ
      | cons c p => have := hQ.2.2.1; simp at this; exact ⟨p, by rw [this]⟩
    have hab : a ≠ b := by
      rintro rfl
      have h1 : ∀ r, LP G (a :: r) a a → r = [] := by
        intro r hr
        by_contra hr0
        have h := hr.2.2.2
        rw [List.getLast?_cons, List.getLast?_eq_getLast_of_ne_nil hr0] at h
        have h : r.getLast hr0 = a := by simpa using h
        exact (List.nodup_cons.mp hr.1).1 (h ▸ List.getLast_mem hr0)
      rw [h1 p hP, h1 q hQ] at hne
      exact hne rfl
    have hbq : b ∈ q := (List.mem_cons.mp hQ.end_mem).resolve_left hab.symm
    have hbp : b ∈ p := (List.mem_cons.mp hP.end_mem).resolve_left hab.symm
    obtain ⟨q1, w, q2, rfl, hw, hq1⟩ := first_hit {v | v ∈ a :: p} q ⟨b, hbq, by simp [hbp]⟩
    have nQ := List.nodup_cons.mp hQ.1
    have nP := List.nodup_cons.mp hP.1
    have hwa : w ≠ a := by rintro rfl; exact nQ.1 (by simp)
    have hwp : w ∈ p := (List.mem_cons.mp hw).resolve_left hwa
    obtain ⟨p1, p2, rfl⟩ := List.append_of_mem hwp
    have P1 : LP G ((a :: p1) ++ [w]) a w := LP.left (l1 := a :: p1) (by simpa using hP)
    have P2 : LP G (w :: p2) w b := LP.right (l1 := a :: p1) (by simpa using hP)
    have Q1 : LP G ((a :: q1) ++ [w]) a w := LP.left (l1 := a :: q1) (by simpa using hQ)
    have Q2 : LP G (w :: q2) w b := LP.right (l1 := a :: q1) (by simpa using hQ)
    have hq1' : ∀ v ∈ q1, v ≠ a ∧ v ∉ p1 ∧ v ≠ w ∧ v ∉ p2 := by
      intro v hv
      have := hq1 v hv
      simp only [Set.mem_ofPred_eq, List.mem_cons, List.mem_append, not_or] at this
      tauto
    have hq2' : ∀ v ∈ q1, v ∉ q2 := by
      intro v hv hv'
      exact (List.nodup_append.mp nQ.2).2.2 v hv v (by simp [hv']) rfl
    by_cases hpar : p1.length % 2 = q1.length % 2
    · obtain ⟨O, A, B, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
        ih (w :: p2) (w :: q2) w b (by simp at hn ⊢; omega) P2 Q2 (by simp at hne ⊢; omega)
      refine ⟨O, {v | v ∈ (a :: q1) ++ [w]} ∪ A, B, h1, conn_union Q1.conn h2 (c := w) (by simp) h4,
        h3, Or.inl (by simp), h5, ?_, ?_, h8, ?_⟩
      · rw [Set.disjoint_left]
        rintro v (hv | hv) hvB
        · have hvv := h9 v (Or.inr (Or.inr hvB))
          simp only [Set.mem_ofPred_eq, List.cons_append, List.mem_cons, List.mem_append,
            List.not_mem_nil, or_false] at hv
          rcases hv with rfl | hv | rfl
          · rcases hvv with h | h
            · exact nP.1 (List.mem_append_right _ h)
            · exact nQ.1 (List.mem_append_right _ h)
          · have := hq1' v hv
            have := hq2' v hv
            simp at hvv; tauto
          · exact Set.disjoint_left.mp h6 h4 hvB
        · exact Set.disjoint_left.mp h6 hv hvB
      · obtain ⟨z, hz, hz'⟩ := h7
        exact ⟨z, hz, Or.inr hz'⟩
      · intro v hv
        have key : v ∈ w :: p2 ∨ v ∈ w :: q2 → v ∈ a :: (p1 ++ w :: p2) ∨ v ∈ a :: (q1 ++ w :: q2) := by
          simp only [List.mem_cons, List.mem_append]; tauto
        rcases hv with hv | (hv | hv) | hv
        · exact key (h9 v (Or.inl hv))
        · right; simp at hv ⊢; tauto
        · exact key (h9 v (Or.inr (Or.inl hv)))
        · exact key (h9 v (Or.inr (Or.inr hv)))
    · have hcyc : OddCyc G {v | v ∈ (a :: p1) ++ w :: q1.reverse} := by
        have hQr : LP G (w :: q1.reverse ++ [a]) w a := by
          have := Q1.rev
          simpa using this
        apply oddCyc_of_cycle
        · rw [List.nodup_append]
          refine ⟨P1.1.sublist (by simp), hQr.1.sublist (by simp), ?_⟩
          intro u hu v hv huv
          subst huv
          simp only [List.mem_cons, List.mem_reverse] at hu hv
          rcases hv with rfl | hv
          · have := (List.nodup_append.mp P1.1).2.2 u (by simpa using hu) u (by simp)
            exact this rfl
          · have := hq1' u hv; tauto
        · refine (LP.join P1 (b := ((w :: q1.reverse).getLast (by simp))) ?_ ?_).2.1
          · refine ⟨hQr.1.sublist (by simp), List.IsChain.left_of_append hQr.2.1, by simp, ?_⟩
            rw [List.getLast?_eq_getLast_of_ne_nil]
          · intro v hv hv'
            simp only [List.mem_cons, List.mem_reverse] at hv hv'
            have := hq1' v hv'; tauto
        · intro x y hx hy
          have hx : a = x := by simpa using hx
          subst hx
          have hlast := List.isChain_append.mp hQr.2.1
          refine hlast.2.2 y ?_ a (by simp)
          rw [List.getLast?_append_of_ne_nil _ (by simp)] at hy
          exact hy
        · simp; omega
      refine ⟨_, {a}, {v | v ∈ w :: p2}, hcyc, conn_singleton a, P2.conn, rfl, P2.end_mem, ?_,
        ⟨a, by simp, rfl⟩, ⟨w, by simp, by simp⟩, ?_⟩
      · rw [Set.disjoint_left]
        rintro v rfl hv
        exact nP.1 (List.mem_append_right _ hv)
      · intro v hv
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, List.mem_cons, List.mem_append,
          List.mem_reverse] at hv ⊢
        tauto

/-- If no vertex separates `x, y` from an odd cycle inside `U`, both parities occur in `U`. -/
lemma flex [Fintype V] {U O : Set V} {x y : V} (hxy : x ≠ y) (hx : x ∈ U) (hy : y ∈ U)
    (hO : OddCyc G O) (hOU : O ⊆ U)
    (h : ∀ v, ∃ K, Conn G K ∧ K ⊆ U ∧ v ∉ K ∧ (x ∈ K ∨ y ∈ K) ∧ ∃ z ∈ O, z ∈ K) :
    ∃ l m, LP G l x y ∧ LP G m x y ∧ (∀ v ∈ l, v ∈ U) ∧ (∀ v ∈ m, v ∈ U) ∧
      l.length % 2 ≠ m.length % 2 := by
  classical
  let R := Restr G U
  have hRG : ∀ K, Conn R K → Conn G K := fun K hK => restr_conn hK
  have hGR : ∀ K, Conn G K → K ⊆ U → Conn R K := fun K hK hKU => conn_restr hK hKU
  obtain ⟨C, hC, hCd⟩ := menger R O {x, y} (by
    intro A hA
    rw [Finset.card_pair hxy]
    by_contra hlt
    have hle : (bd R O Finset.univ A).card ≤ 1 := by omega
    obtain ⟨v, hv⟩ : ∃ v, ∀ u ∈ bd R O Finset.univ A, u = v := by
      by_cases h0 : (bd R O Finset.univ A).Nonempty
      · obtain ⟨v, hv⟩ := h0
        exact ⟨v, fun u hu => Finset.card_le_one.mp hle u hu v hv⟩
      · exact ⟨x, fun u hu => absurd ⟨u, hu⟩ h0⟩
    obtain ⟨K, k1, k2, k3, k4, z, hz, hzK⟩ := h v
    have hKA : K ⊆ (A : Set V) := by
      have key : ∀ a ∈ K, a ∈ (A : Set V) → ∀ b ∈ K, R.Adj a b → b ∈ (A : Set V) := by
        intro a ha haA b hb hab
        by_contra hbA
        have := hv a (mem_bd.mpr ⟨haA, Or.inr ⟨b, Finset.mem_univ _, hbA, hab⟩⟩)
        exact k3 (this ▸ ha)
      rcases k4 with k4 | k4
      · exact conn_sub (hGR K k1 k2) _ k4 (hA (by simp)) key
      · exact conn_sub (hGR K k1 k2) _ k4 (hA (by simp)) key
    have := hv z (mem_bd.mpr ⟨hKA hzK, Or.inl hz⟩)
    exact k3 (this ▸ hzK))
  have hsub : ∀ u ∈ U, ∀ K, Conn R K → u ∈ K → K ⊆ U := by
    intro u hu K hK huK
    exact conn_sub hK U huK hu (fun _ _ _ _ _ hab => hab.2.2)
  obtain ⟨x1, x2, x3, hx3, hx3'⟩ := hC x (by simp)
  obtain ⟨y1, y2, y3, hy3, hy3'⟩ := hC y (by simp)
  have hdis := hCd x (by simp) y (by simp) hxy
  obtain ⟨lx, p, lx1, lx2, lx3, lx4⟩ := conn_first (S := O) (hRG _ x2) x1 ⟨x3, hx3', hx3⟩
  obtain ⟨ly, q, ly1, ly2, ly3, ly4⟩ := conn_first (S := O) (hRG _ y2) y1 ⟨y3, hy3', hy3⟩
  have hpq : p ≠ q := by
    rintro rfl
    exact Set.disjoint_left.mp hdis (lx3 _ lx1.end_mem) (ly3 _ ly1.end_mem)
  have hxU := hsub x hx _ x2 x1
  have hyU := hsub y hy _ y2 y1
  have key : ∀ m, LP G m p q → (∀ v ∈ m, v ∈ O) → ∃ n, LP G n x y ∧ (∀ v ∈ n, v ∈ U) ∧
      n.length + 2 = lx.length + m.length + ly.length := by
    intro m hm hmO
    obtain ⟨n1, a1, a2, a3⟩ := lx1.trans hm (fun v hv hv' => lx4 v hv (hmO v hv'))
    obtain ⟨n2, b1, b2, b3⟩ := a1.trans ly1.rev (by
      intro v hv hv'
      rw [List.mem_reverse] at hv'
      rcases (a3 v).mp hv with h | h
      · exact absurd (ly3 v hv') (Set.disjoint_left.mp hdis (lx3 v h))
      · exact ly4 v hv' (hmO v h))
    refine ⟨n2, b1, ?_, by rw [List.length_reverse] at b2; omega⟩
    intro v hv
    rcases (b3 v).mp hv with h | h
    · rcases (a3 v).mp h with h | h
      · exact hxU (lx3 v h)
      · exact hOU (hmO v h)
    · exact hyU (ly3 v (by simpa using h))
  obtain ⟨m1, m2, c1, c2, c3, c4, c5⟩ := hO p lx2 q ly2 hpq
  obtain ⟨n1, d1, d2, d3⟩ := key m1 c1 c3
  obtain ⟨n2, e1, e2, e3⟩ := key m2 c2 c4
  exact ⟨n1, n2, d1, e1, d2, e2, by omega⟩

end ChenPrescribedParityMarker
