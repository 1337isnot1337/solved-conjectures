import Conjectures.Asides.Xkcd2529Join

/-! # Two guarded, interchangeable paths

The extra vertices in the longer path are enclosed by the short one.
In particular no condition on the walk outside a slot is needed.
-/

namespace MarbleWalk.Slots

def shape (long : Bool) : Path :=
  if long then
    [(4,1),(3,1),(3,0),(2,0),(2,1),(1,1),(1,0),(0,0),(0,1),(0,2),(0,3),(1,3),(1,2),(2,2),
      (2,3),(3,3),(3,2),(4,2)]
  else
    [(4,1),(3,1),(3,0),(2,0),(1,0),(0,0),(0,1),(1,1),(1,2),(0,2),(0,3),(1,3),(2,3),(3,3),
      (3,2),(4,2)]

def size (long : Bool) := if long then 18 else 16

def slot (long : Bool) (x : Point) : Path := shift x (shape long)

@[simp] theorem slot_length (f : Bool) (x : Point) : (slot f x).length = size f := by
  rw [slot, shift_length]
  cases f <;> rfl

theorem slot_head (f : Bool) (x : Point) : (slot f x).head? = some (x + (4,1)) := by
  cases f <;> rfl

theorem slot_last (f : Bool) (x : Point) : (slot f x).getLast? = some (x + (4,2)) := by
  cases f <;> rfl

private def holes : Path := [(2,1),(2,2)]

private instance adjDec : DecidableRel Adj := fun p q => by unfold Adj; infer_instance

private theorem valid (f : Bool) (x : Point) : (slot f x).IsChain Adj ∧ (slot f x).Nodup := by
  refine ⟨shift_chain _ ?_, (shift_nodup _ _).mpr ?_⟩ <;> cases f <;> decide +kernel

private theorem shield {p q x : Point} {f : Bool} (hp : p ∈ shift x holes) (ha : Adj p q) :
    q ∈ shift x holes ∨ (q ∈ slot f x ∧ q ≠ x + (4,1) ∧ q ≠ x + (4,2)) := by
  have h : ∀ u ∈ holes, ∀ v ∈ neighbors u,
      v ∈ holes ∨ (v ∈ shape f ∧ v ≠ (4,1) ∧ v ≠ (4,2)) := by
    cases f <;> decide +kernel
  obtain ⟨u,hu,rfl⟩ := shift_mem.mp hp
  have he : x + (-x + q) = q := add_neg_cancel_left x q
  have hac : Adj u (-x + q) := by simpa only [neg_add_cancel_left] using ha.shift (-x)
  rcases h u hu _ (mem_neighbors.mpr hac) with hv | ⟨hv,h₁,h₂⟩
  · exact Or.inl (shift_mem.mpr ⟨_,hv,he⟩)
  · exact Or.inr ⟨shift_mem.mpr ⟨_,hv,he⟩,
      fun e => h₁ (add_left_cancel (he.trans e)),fun e => h₂ (add_left_cancel (he.trans e))⟩

private theorem avoids {a u bad : Path} {r : Point}
    (h : (a ++ u).IsChain Adj) (hd : (a ++ u).Nodup) (he : u.head? = some r)
    (safe : r ∉ bad) (guard : ∀ {p q}, p ∈ bad → Adj p q → q ∈ bad ∨ (q ∈ u ∧ q ≠ r)) :
    ∀ z ∈ a, z ∉ bad := by
  induction a with
  | nil => simp
  | cons x a ih =>
    rw [List.cons_append,List.isChain_cons] at h
    rw [List.cons_append,List.nodup_cons] at hd
    have hi := ih h.2 hd.2
    intro z hz hb
    rcases List.mem_cons.mp hz with rfl|hz
    · cases a with
      | nil =>
        rw [List.nil_append,he] at h
        rcases guard hb (h.1 r rfl) with hr|hr
        · exact safe hr
        · exact hr.2 rfl
      | cons y a =>
        rcases guard hb (h.1 y rfl) with hy|hy
        · exact hi y List.mem_cons_self hy
        · exact (List.nodup_cons.mp hd.2).1 (List.mem_append_right _ hy.1)
    · exact hi z hz hb

private theorem safe_first (x : Point) : x + (4,1) ∉ shift x holes := by
  intro hp
  obtain ⟨p,hp,e⟩ := shift_mem.mp hp
  exact (show (4,1) ∉ holes by decide) (add_left_cancel e ▸ hp)

private theorem safe_last (x : Point) : x + (4,2) ∉ shift x holes := by
  intro hp
  obtain ⟨p,hp,e⟩ := shift_mem.mp hp
  exact (show (4,2) ∉ holes by decide) (add_left_cancel e ▸ hp)

private theorem contains {p x : Point} {f g : Bool} (hp : p ∈ slot g x) :
    p ∈ slot f x ∨ p ∈ shift x holes := by
  obtain ⟨q,hq,rfl⟩ := shift_mem.mp hp
  have h : ∀ z ∈ shape g, z ∈ shape f ∨ z ∈ holes := by cases f <;> cases g <;> decide +kernel
  exact (h q hq).imp (fun e => shift_mem.mpr ⟨_,e,rfl⟩) (fun e => shift_mem.mpr ⟨_,e,rfl⟩)

theorem reroute {a b u : Path} {n m : ℕ} {f : Bool} {x : Point}
    (h : SAW n (a ++ slot f x ++ b)) (hc : u.IsChain Adj) (hs : u.Nodup)
    (hu : u.head? = some (x + (4,1))) (hv : u.getLast? = some (x + (4,2)))
    (inside : ∀ p ∈ u, p ∈ slot true x)
    (len : (a ++ u ++ b).length = m+1) : SAW m (a ++ u ++ b) := by
  obtain ⟨ha,hb,hab⟩ := List.isChain_append.mp h.chain
  obtain ⟨hl,_,hle⟩ := List.isChain_append.mp ha
  obtain ⟨hd,hdb,hsep⟩ := List.nodup_append.mp h.2.2
  obtain ⟨hdl,_,hdis⟩ := List.nodup_append.mp hd
  have el := avoids ha hd (slot_head f x) (safe_first x) fun hp eq =>
    (shield (f := f) hp eq).imp_right fun y => ⟨y.1,y.2.1⟩
  have er : ∀ p ∈ b, p ∉ shift x holes := by
    have hc := (List.isChain_append.mp (List.append_assoc _ _ _ ▸ h.chain)).2.1
    have hn := (List.nodup_append.mp (List.append_assoc _ _ _ ▸ h.2.2)).2.1
    have hc' : (b.reverse ++ (slot f x).reverse).IsChain Adj := by
      rw [← List.reverse_append]
      exact List.isChain_reverse.mpr (hc.imp fun _ _ e => e.symm)
    have hn' : (b.reverse ++ (slot f x).reverse).Nodup := by
      rwa [← List.reverse_append,List.nodup_reverse]
    have hr := avoids hc' hn' ((List.head?_reverse).trans (slot_last f x)) (safe_last x)
      fun hp eq => (shield (f := f) hp eq).imp_right fun y => ⟨List.mem_reverse.mpr y.1,y.2.2⟩
    exact fun p hp => hr p (List.mem_reverse.mpr hp)
  refine saw_iff.mpr ⟨len,?_,?_,?_⟩
  · exact (hl.append hc (by rwa [hu, ← slot_head f])).append hb
      (by rwa [List.getLast?_append,hv,← slot_last f,← List.getLast?_append])
  · have := h.last
    simp only [List.getLast?_append,slot_last,hv] at this ⊢
    exact this
  · refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hdl,hs,?_⟩,hdb,?_⟩
    · rintro p hp q hq rfl
      exact (contains (f := f) (inside _ hq)).elim (fun e => hdis _ hp _ e rfl) (el _ hp)
    · rintro p hp q hq rfl
      apply hsep _ _ _ hq rfl
      rcases List.mem_append.mp hp with hp|hp
      · exact List.mem_append_left _ hp
      · exact List.mem_append_right _ ((contains (f := f) (inside _ hp)).resolve_right (er _ hq))

theorem substitute {a b : Path} {n m : ℕ} {f : Bool} {x : Point}
    (h : SAW n (a ++ slot f x ++ b)) (g : Bool)
    (len : (a ++ slot g x ++ b).length = m+1) : SAW m (a ++ slot g x ++ b) := by
  obtain ⟨hc,hs⟩ := valid g x
  refine reroute h hc hs (slot_head g x) (slot_last g x) ?_ len
  intro p hp
  obtain ⟨q,hq,rfl⟩ := shift_mem.mp hp
  have e : ∀ q ∈ shape g, q ∈ shape true := by cases g <;> decide +kernel
  exact shift_mem.mpr ⟨q,e _ hq,rfl⟩

end MarbleWalk.Slots
