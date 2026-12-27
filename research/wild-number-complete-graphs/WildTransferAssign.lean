import WildTransferBits

/-!
# Assigning the six spokes of a new point

A new spoke uses either a colour absent on the six old vertices or the
colour of a unique old single edge. We record that edge by its two
vertex bits, with zero for an absent colour. Different doubled colours
can have the same four endpoints, so we count supports with multiplicity.
-/

namespace WildFour.Factorization.Rooted.Transfer
open Finset WildExtensions

variable {V C : Type*} [DecidableEq V] (F : Factorization V C)
    {U : Finset V} {x u v : V} {c : C}

omit [DecidableEq V] in
private theorem spoke_mate (out : x ∉ U) (hu : u ∈ U) :
    F.mate (F.colour x u) x = u :=
  (F.edge (F.colour x u) x u (fun eq => out (eq.symm ▸ hu))).mp rfl

private theorem spoke_cases (out : x ∉ U) (nt : F.NoTriple (insert x U)) (hu : u ∈ U) :
    (F.ends U (F.colour x u)).card = 0 ∨ (F.ends U (F.colour x u)).card = 2 := by
  have h := nt (F.colour x u)
  rw [F.insert_count out, spoke_mate F out hu, ite_eq_left hu] at h
  omega

private theorem spoke_ends (out : x ∉ U) (hu : u ∈ U) :
    F.ends (insert x U) (F.colour x u) = insert x (insert u (F.ends U (F.colour x u))) := by
  have h := spoke_mate F out hu
  ext y
  have iff : F.mate (F.colour x u) y = x ↔ y = u := by
    constructor
    · intro hy
      exact (F.invol _ y).symm.trans ((congrArg (F.mate _) hy).trans h)
    · rintro rfl
      exact (congrArg (F.mate _) h.symm).trans (F.invol _ _)
  by_cases eq : y = x
  · subst y
    simp [Factorization.ends, h, hu]
  by_cases eu : y = u
  · subst y
    simp [Factorization.ends, iff, hu]
  simp [Factorization.ends, iff, eq, eu]

private theorem old_edge (two : (F.ends U c).card = 2) :
    ∃ a ∈ U, ∃ b ∈ U, a ≠ b ∧ F.colour a b = c ∧ F.ends U c = {a,b} := by
  obtain ⟨a,b,ne,eq⟩ := card_eq_two.mp two
  have ha : a ∈ F.ends U c := eq.symm ▸ mem_insert_self ..
  have hb : b ∈ F.ends U c := by rw [eq]; simp
  have hm : F.mate c a ∈ F.ends U c :=
    mem_filter.mpr ⟨(mem_filter.mp ha).2, by rw [F.invol]; exact (mem_filter.mp ha).1⟩
  rw [eq, mem_insert, mem_singleton] at hm
  exact ⟨a, (mem_filter.mp ha).1, b, (mem_filter.mp hb).1, ne,
    (F.edge _ _ _ ne).mpr (hm.resolve_left (F.ne _ _)), eq⟩

private theorem old_colour {d : C} (two : (F.ends U c).card = 2)
    (same : F.ends U c = F.ends U d) : c = d := by
  obtain ⟨a,ha,b,_,ne,eq,ends⟩ := old_edge F two
  have h : a ∈ F.ends U d := by rw [← same, ends]; simp
  have hm : F.mate d a ∈ F.ends U d :=
    mem_filter.mpr ⟨(mem_filter.mp h).2, by rw [F.invol]; exact ha⟩
  rw [← same, ends, mem_insert, mem_singleton] at hm
  exact eq.symm.trans ((F.edge _ _ _ ne).mpr (hm.resolve_left (F.ne _ _)))

variable [Fintype C]

private theorem old_kept (nt : F.NoTriple (insert x U))
    (hc : c ∈ F.doubles U) : F.ends (insert x U) c = F.ends U c := by
  have four := (mem_filter.mp hc).2
  have le := nt c
  symm
  refine eq_of_subset_of_card_le (fun y hy => ?_) (by omega)
  exact mem_filter.mpr ⟨mem_insert_of_mem (mem_filter.mp hy).1,
    mem_insert_of_mem (mem_filter.mp hy).2⟩

private theorem label_old {f : ℕ → V} {e : ℕ} (old : 64 ∉ bits e) :
    decode (lab f x) e = decode f e := by
  apply image_congr
  intro i hi
  exact ite_eq_right (show i ≠ 64 from fun eq => old (eq ▸ hi))

private theorem old_bits {d : ℕ} {r : Row} (st : Standard d r) :
    64 ∉ bits (r.first.1 ||| r.first.2) ∧ 64 ∉ bits (r.second.1 ||| r.second.2) := by
  rcases st with ⟨_, rfl⟩ | ⟨_, rfl | rfl⟩ | ⟨_, h⟩
  · decide
  · decide
  · decide
  exact (show ∀ r ∈ rows, 64 ∉ bits (r.first.1 ||| r.first.2) ∧
    64 ∉ bits (r.second.1 ||| r.second.2) by decide +kernel) r h

private theorem label_list {α : Type*} [DecidableEq α] (l : List α) (p : α → Bool)
    (nd : l.Nodup) :
    (l.filter p).length = (l.toFinset.filter fun i => p i).card := by
  rw [← List.toFinset_card_of_nodup (nd.filter _)]
  exact congrArg card (by ext i; simp)

private theorem filtered {g : ℕ → ℕ} (p : ℕ → Bool) :
    ((vertices.map g).filter p).length =
    (vertices.toFinset.filter fun i => p (g i)).card := by
  rw [List.filter_map, List.length_map, label_list _ _ (by decide : vertices.Nodup)]
  rfl

variable {F} {z : V} {d : ℕ} {r : Row} {f : ℕ → V} {a b : C}
    (m : Model F z U d r f a b) {i e : ℕ}

include m

private theorem old_vertex (hi : i ∈ vertices) : f i ∈ U :=
  m.image ▸ mem_image.mpr ⟨i, List.mem_toFinset.mpr hi, rfl⟩

private theorem old_index (hu : u ∈ U) : ∃ i ∈ vertices, f i = u := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp (show u ∈ vertices.toFinset.image f from m.image.symm ▸ hu)
  exact ⟨i,List.mem_toFinset.mp hi,rfl⟩

private theorem old_mask (two : (F.ends U c).card = 2) :
    ∃ e ∈ edges, F.ends U c = decode f e := by
  obtain ⟨u,hu,v,hv,ne,_,eq⟩ := old_edge F two
  obtain ⟨i,hi,rfl⟩ := old_index m hu
  obtain ⟨j,hj,rfl⟩ := old_index m hv
  refine ⟨i ||| j, or_mem_edges hi hj (fun h => ne (congrArg f h)), ?_⟩
  rw [eq, decode, bits_edge_or hi hj, image_insert, image_singleton]

private noncomputable def slot (F : Factorization V C) (U : Finset V)
    (f : ℕ → V) (x : V) (i : ℕ) : ℕ := by
  classical
  let c := F.colour x (f i)
  exact if h : (F.ends U c).card = 2 ∧ ∃ e ∈ edges, F.ends U c = decode f e
    then h.2.choose else 0

private theorem slot_hit (two : (F.ends U (F.colour x (f i))).card = 2) :
    slot F U f x i ∈ edges ∧ F.ends U (F.colour x (f i)) = decode f (slot F U f x i) := by
  have h := And.intro two (old_mask m two)
  unfold slot
  dsimp only
  rw [dite_eq_left h]
  exact h.2.choose_spec

private theorem slot_blank (out : x ∉ U) (nt : F.NoTriple (insert x U)) (hi : i ∈ vertices) :
    slot F U f x i = 0 ↔ (F.ends U (F.colour x (f i))).card = 0 := by
  rcases spoke_cases F out nt (old_vertex m hi) with zero | two
  · simp [slot, zero]
  · have nz : slot F U f x i ≠ 0 := fun eq =>
      (show 0 ∉ edges by decide) (eq ▸ (slot_hit m two).1)
    simp [nz,two]

private theorem same_spoke {y j} (out : x ∉ U) (nt : F.NoTriple (insert x U))
    (out' : y ∉ U) (nt' : F.NoTriple (insert y U)) (hi : i ∈ vertices)
    (hj : j ∈ vertices) (ne : e ≠ 0) (ei : slot F U f x i = e) (ej : slot F U f y j = e) :
    F.colour x (f i) = F.colour y (f j) := by
  have a := (spoke_cases F out nt (old_vertex m hi)).resolve_left
    (fun h => ne (ei.symm.trans ((slot_blank m out nt hi).mpr h)))
  have b := (spoke_cases F out' nt' (old_vertex m hj)).resolve_left
    (fun h => ne (ej.symm.trans ((slot_blank m out' nt' hj).mpr h)))
  apply old_colour F a
  rw [(slot_hit m a).2, (slot_hit m b).2, ei, ej]

private theorem spoke_ne (out : x ∉ U) (hi : i ∈ vertices) : x ≠ f i :=
  fun eq => out (eq.symm ▸ old_vertex m hi)

private theorem slot_ok (out : x ∉ U) (nt : F.NoTriple (insert x U)) (hi : i ∈ vertices) :
    slot F U f x i ∈ choices r i := by
  rcases spoke_cases F out nt (old_vertex m hi) with zero | two
  · exact List.mem_cons.mpr (Or.inl ((slot_blank m out nt hi).mpr zero))
  obtain ⟨edge,eq⟩ := slot_hit m two
  obtain ⟨n₁,n₂,n₃,n₄⟩ := m.avoid _ _ edge eq
  have avoid : slot F U f x i &&& i = 0 := by
    by_contra hit
    have mem : i ∈ bits (slot F U f x i) :=
      mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_cons.mpr (Or.inr hi)),hit⟩
    have h : f i ∈ F.ends U (F.colour x (f i)) :=
      eq.symm ▸ mem_image.mpr ⟨i,mem,rfl⟩
    have mate := (F.edge _ _ _ (spoke_ne m out hi).symm).mp (F.symm (f i) x)
    exact out (mate ▸ (mem_filter.mp h).2)
  exact List.mem_cons.mpr (Or.inr (List.mem_filter.mpr
    ⟨edge, by simp [avoid,n₁,n₂,n₃,n₄]⟩))

private theorem admissible (out : x ∉ U) (nt : F.NoTriple (insert x U)) :
    Admissible r (vertices.map (slot F U f x)) := by
  constructor
  · rw [List.forall₂_map_right_iff, List.forall₂_same]
    exact fun _ hi => slot_ok m out nt hi
  intro e he
  have ne : e ≠ 0 := fun eq => (show 0 ∉ edges by decide) (eq ▸ he)
  rw [filtered]
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨iv,ie⟩ := mem_filter.mp hi
  obtain ⟨jv,je⟩ := mem_filter.mp hj
  have same := same_spoke m out nt out nt (List.mem_toFinset.mp iv)
    (List.mem_toFinset.mp jv) ne (eq_of_beq ie) (eq_of_beq je)
  exact m.inj iv jv (F.colour_inj (spoke_ne m out (List.mem_toFinset.mp iv))
    (spoke_ne m out (List.mem_toFinset.mp jv)) same)

private theorem blank_card (out : x ∉ U) (nt : F.NoTriple (insert x U)) :
    blanks (vertices.map (slot F U f x)) =
      ((F.missing U).filter fun c => F.mate c x ∈ U).card := by
  rw [blanks, filtered]
  refine card_bij (fun i _ => F.colour x (f i)) ?_ ?_ ?_
  · intro i hi
    obtain ⟨iv,zero⟩ := mem_filter.mp hi
    have hv := List.mem_toFinset.mp iv
    have hu := old_vertex m hv
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(slot_blank m out nt hv).mp
      (eq_of_beq zero)⟩, by rw [spoke_mate F out hu]; exact hu⟩
  · intro i hi j hj same
    have iv := (mem_filter.mp hi).1
    have jv := (mem_filter.mp hj).1
    exact m.inj iv jv (F.colour_inj (spoke_ne m out (List.mem_toFinset.mp iv))
      (spoke_ne m out (List.mem_toFinset.mp jv)) same)
  intro c hc
  obtain ⟨miss,hit⟩ := mem_filter.mp hc
  obtain ⟨i,hi,eq⟩ := old_index m hit
  have col : F.colour x (f i) = c := by rw [eq, F.mate_colour]
  refine ⟨i, mem_filter.mpr ⟨List.mem_toFinset.mpr hi, ?_⟩, col⟩
  apply beq_iff_eq.mpr
  rw [slot_blank m out nt hi, col]
  exact (mem_filter.mp miss).2

/-- The first two entries of the support list cover the old doubles,
even if both entries describe the same vertex set. -/
private theorem old_accounts (x : V) (p : Finset V → Bool) :
    ((F.doubles U).filter fun c => p (F.ends U c)).card ≤
      ([r.first.1 ||| r.first.2, r.second.1 ||| r.second.2].filter
        fun e => p (decode (lab f x) e)).length := by
  classical
  let A := p (decode (lab f x) (r.first.1 ||| r.first.2))
  let B := p (decode (lab f x) (r.second.1 ||| r.second.2))
  let S : Finset C := if A then {a} else ∅
  let T : Finset C := if B then {b} else ∅
  have sub : ((F.doubles U).filter fun c => p (F.ends U c)) ⊆ S ∪ T := by
    intro c hc
    obtain ⟨old,hit⟩ := mem_filter.mp hc
    rcases (m.old c).mp old with ⟨one,rfl⟩ | ⟨two,rfl⟩
    · have h : A = true := by
        unfold A
        rw [label_old (old_bits m.standard).1, ← m.fst one]
        exact hit
      exact mem_union_left _ (by simp [S, h])
    · have h : B = true := by
        unfold B
        rw [label_old (old_bits m.standard).2, ← m.snd two]
        exact hit
      exact mem_union_right _ (by simp [T, h])
  refine le_trans ((card_le_card sub).trans (card_union_le _ _)) ?_
  dsimp only [S,T,A,B]
  by_cases ha : p (decode (lab f x) (r.first.1 ||| r.first.2)) <;>
    by_cases hb : p (decode (lab f x) (r.second.1 ||| r.second.2)) <;> simp [ha,hb]

private theorem fresh_decode (out : x ∉ U) (hi : i ∈ vertices)
    (two : (F.ends U (F.colour x (f i))).card = 2) :
    decode (lab f x) (fresh i (slot F U f x i)) = F.ends (insert x U) (F.colour x (f i)) := by
  obtain ⟨edge,eq⟩ := slot_hit m two
  have nz : slot F U f x i ≠ 0 := fun h => (by decide : 0 ∉ edges) (h ▸ edge)
  have old : 64 ∉ bits (slot F U f x i) :=
    (show ∀ e ∈ edges, 64 ∉ bits e by decide +kernel) _ edge
  have iv : i ≠ 64 := fun h => (by decide : 64 ∉ vertices) (h ▸ hi)
  rw [spoke_ends F out (old_vertex m hi), eq, fresh, ite_eq_right (by simpa using nz)]
  rw [← label_old (x := x) old]
  simp only [decode, bits_or, bits_64, bits_vertex hi, singleton_union, insert_union,
    image_insert]
  simp [lab,iv]

private theorem accounts (out : x ∉ U) (nt : F.NoTriple (insert x U)) :
    Accounts F (insert x U) (lab f x) r (vertices.map (slot F U f x)) := by
  classical
  intro p _
  let g := fun i => fresh i (slot F U f x i)
  let old := (F.doubles U).filter fun c => p (F.ends U c)
  let new := vertices.toFinset.filter fun i => p (decode (lab f x) (g i))
  have sub : ((F.doubles (insert x U)).filter fun c => p (F.ends (insert x U) c)) ⊆
      old ∪ new.image (fun i => F.colour x (f i)) := by
    intro c hc
    obtain ⟨double,hit⟩ := mem_filter.mp hc
    by_cases d : c ∈ F.doubles U
    · rw [old_kept F nt d] at hit
      exact mem_union_left _ (mem_filter.mpr ⟨d,hit⟩)
    have four := (mem_filter.mp double).2
    rw [F.insert_count out] at four
    have inner : F.mate c x ∈ U := by
      by_contra miss
      rw [ite_eq_right miss, Nat.add_zero] at four
      exact d (mem_filter.mpr ⟨mem_univ _,four⟩)
    rw [ite_eq_left inner] at four
    obtain ⟨i,hi,eq⟩ := old_index m inner
    have col : F.colour x (f i) = c := by rw [eq, F.mate_colour]
    have two : (F.ends U (F.colour x (f i))).card = 2 := by rw [col]; omega
    refine mem_union_right _ (mem_image.mpr ⟨i, mem_filter.mpr
      ⟨List.mem_toFinset.mpr hi, ?_⟩, col⟩)
    unfold g
    rw [fresh_decode m out hi two, col]
    exact hit
  have zip : vertices.zip (vertices.map (slot F U f x)) =
      vertices.map (fun i => (i,slot F U f x i)) := by
    simpa only [List.map_id, id_eq] using
      (List.zip_map' (l := vertices) (f := id) (g := slot F U f x))
  rw [supports, List.filter_append, List.length_append, zip, List.map_map, filtered]
  refine le_trans ((card_le_card sub).trans (card_union_le _ _)) ?_
  exact Nat.add_le_add (old_accounts m x p) card_image_le

private theorem fixed_slot {y : V} (ox : x ∉ U) (nx : F.NoTriple (insert x U))
    (oy : y ∉ U) (ny : F.NoTriple (insert y U)) (ne : e ≠ 0)
    (sx : (vertices.map (slot F U f x))[i]?.getD 0 = e)
    (sy : (vertices.map (slot F U f y))[i]?.getD 0 = e) : x = y := by
  by_cases hi : i < vertices.length
  · rw [List.getElem?_map, List.getElem?_eq_getElem hi] at sx sy
    have hv := List.getElem_mem hi
    have eq := same_spoke m ox nx oy ny hv hv ne sx sy
    rw [F.symm x, F.symm y] at eq
    exact F.colour_inj (spoke_ne m ox hv).symm (spoke_ne m oy hv).symm eq
  rw [List.getElem?_map, List.getElem?_eq_none (by omega)] at sx
  exact (ne sx.symm).elim

variable [Fintype V]

/-- Each valid extension gives an admissible assignment. The support list
accounts for all its doubles and the blanks count the missing colours
used. A nonzero choice at a fixed position determines the extension. -/
theorem assign (_size : U.card = 6) (_nt : F.NoTriple U) :
    ∃ es : V → List ℕ,
      (∀ x ∈ valid F U, Admissible r (es x) ∧
        Accounts F (insert x U) (lab f x) r (es x) ∧
        blanks (es x) = ((F.missing U).filter fun c => F.mate c x ∈ U).card) ∧
      ∀ x ∈ valid F U, ∀ y ∈ valid F U, ∀ i e : ℕ, e ≠ 0 →
        (es x)[i]?.getD 0 = e → (es y)[i]?.getD 0 = e → x = y := by
  classical
  have properties (y : V) (hy : y ∈ valid F U) : y ∉ U ∧ F.NoTriple (insert y U) :=
    ⟨(mem_sdiff.mp (mem_filter.mp hy).1).2, (mem_filter.mp hy).2⟩
  refine ⟨fun y => vertices.map (slot F U f y), ?_, ?_⟩
  · intro y hy
    obtain ⟨out,nt⟩ := properties y hy
    exact ⟨admissible m out nt,accounts m out nt,blank_card m out nt⟩
  intro x hx y hy i e
  obtain ⟨ox,nx⟩ := properties x hx
  obtain ⟨oy,ny⟩ := properties y hy
  exact fixed_slot m ox nx oy ny

end WildFour.Factorization.Rooted.Transfer
