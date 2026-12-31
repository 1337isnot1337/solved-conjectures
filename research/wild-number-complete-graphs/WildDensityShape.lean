import WildDensityCount

/-!
# The possible locations of a last exchange

Protect two of the eleven rows. A last exchange has its two ends on
different unprotected rows. In the second step the first row must
be one of the extra isolated rows.
-/

noncomputable section
namespace WildExchange.Double.Density
open Finset

abbrev Guard := Block × Block

def zone (g : Guard) : Finset Block := {g.1,g.2}

def ports (A : Finset Block) : Finset Port := A ×ˢ univ

@[simp]
theorem at_port (p : Port) (A : Finset Block) : p ∈ ports A ↔ p.1 ∈ A := by
  simp [ports]

@[simp]
theorem positions (A : Finset Block) : (ports A).card = A.card*3 := by
  simp [ports]

def available (H : Finset Block) (y : Port) := ports ((insert y.1 H)ᶜ)

theorem free_count {H : Finset Block} (h : H.card = 2) :
    (ports Hᶜ).card = 27 := by
  rw [positions,card_compl,h]
  decide

theorem room_count {H : Finset Block} (h : H.card = 2) {p : Port} (a : p.1 ∉ H) :
    (available H p).card = 24 := by
  rw [available,positions,card_compl,card_insert_of_notMem a,h]
  decide

theorem available_iff {H : Finset Block} {y u : Port} :
    u ∈ available H y ↔ u.1 ∉ H ∧ y.1 ≠ u.1 := by
  simp [available,ne_comm,and_comm]

def bridge (H E : Finset Block) : Finset (Port × Port) :=
  (band (ports Hᶜ) (available H)).filter fun w => E ⊆ {w.1.1,w.2.1}

def turn (H E : Finset Block) := (bridge H E).filter fun w => w.1.1 ∈ E

theorem bridge_iff {H E : Finset Block} {y u : Port} :
    (y,u) ∈ bridge H E ↔ y.1 ∉ H ∧ u.1 ∉ H ∧ y.1 ≠ u.1 ∧ E ⊆ {y.1,u.1} := by
  simp only [bridge,mem_filter,member,at_port,mem_compl,available_iff,and_assoc]

def b (k : ℕ) := if k = 2 then 648 else if k = 3 then 144 else 18

private theorem one (H : Finset Block) (a : Block) (free : a ∉ H) (sz : H.card = 2) :
    (bridge H {a}).card ≤ 144 := by
  let A := depart a
  let B := available H (a,0)
  have first : bridge H {a} ⊆ (A ×ˢ B) ∪ (B ×ˢ A) := by
    rintro ⟨y,u⟩ h
    obtain ⟨f,g,n,v⟩ := bridge_iff.mp h
    have e := v (mem_singleton_self a)
    simp only [mem_insert,mem_singleton] at e
    rcases e with l|l
    · exact mem_union_left _ (mem_product.mpr
        ⟨(mem_depart _ _).mpr l.symm,available_iff.mpr ⟨g,l.symm ▸ n⟩⟩)
    · exact mem_union_right _ (mem_product.mpr
        ⟨available_iff.mpr ⟨f,l.symm ▸ n.symm⟩,(mem_depart _ _).mpr l.symm⟩)
  have ca : A.card = 3 := card_depart _
  have cb : B.card = 24 := room_count sz free
  have z := (card_le_card first).trans (card_union_le _ _)
  rw [card_product,card_product,ca,cb] at z
  exact z

private theorem two (H : Finset Block) (a c : Block) (n : a ≠ c) :
    (bridge H {a,c}).card ≤ 18 := by
  have sub : bridge H {a,c} ⊆ (depart a ×ˢ depart c) ∪ (depart c ×ˢ depart a) := by
    rintro ⟨y,u⟩ h
    have v := (bridge_iff.mp h).2.2.2
    have x := v (mem_insert_self a {c})
    have z := v (mem_insert_of_mem (mem_singleton_self c))
    simp only [mem_insert,mem_singleton] at x z
    simp only [mem_union,mem_product,mem_depart]
    grind
  have z := (card_le_card sub).trans (card_union_le _ _)
  rw [card_product,card_product,card_depart,card_depart] at z
  exact z

theorem geometry {H E : Finset Block} (sz : H.card = 2) (off : Disjoint H E)
    {k : ℕ} (n : k = E.card + 2) (h : k ≤ 4) :
    (bridge H E).card ≤ b k := by
  by_cases z : E.card = 0
  · subst k
    rw [card_eq_zero.mp z]
    have m : (band (ports Hᶜ) (available H)).card = 648 := by
      rw [size,sum_congr rfl (fun i hi => room_count (p := i) sz
        (mem_compl.mp ((at_port _ _).mp hi))),sum_const,Nat.nsmul_eq_mul,free_count sz]
    exact (card_filter_le _ _).trans m.le
  by_cases y : E.card = 1
  · obtain ⟨a,rfl⟩ := card_eq_one.mp y
    have e : k = 3 := by omega
    rw [e]
    exact one H a (disjoint_left.mp off · (mem_singleton_self a)) sz
  have k4 : k = 4 := by omega
  obtain ⟨a,c,ne,rfl⟩ := card_eq_two.mp (show E.card = 2 by omega)
  rw [k4]
  exact two H a c ne

end WildExchange.Double.Density
