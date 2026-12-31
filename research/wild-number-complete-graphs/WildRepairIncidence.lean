import WildRepairLabels

/-!
# Counting distinct forcing exchanges

Forget direction by mapping each position to its unordered pair
with the target. Each block is incident to three exchanges from
its own positions, plus the incoming exchanges that do not have
their reversals in the list.
-/

namespace WildExchange.Double
open Finset WildFour

abbrev Token := Finset Port

def pair (f : Port → Port) (p : Port) : Token := {p,f p}
def moves (f : Port → Port) := univ.image (pair f)
def rows (e : Token) := e.image Prod.fst
def onRow (f : Port → Port) (b : Block) := (moves f).filter fun e => b ∈ rows e
def free (f : Port → Port) := univ.filter fun p => f (f p) ≠ p
def land (f : Port → Port) (b : Block) := (free f).filter fun p => (f p).1 = b
def depart (b : Block) := ({b} : Finset Block) ×ˢ (univ : Finset (Fin 3))
def degree (f : Port → Port) (b : Block) := (land f b).card

def Far (f : Port → Port) := ∀ p, (f p).1 ≠ p.1
def Limited (f : Port → Port) := ∀ b, (univ.filter fun p => (f p).1 = b).card ≤ 18

theorem rows_pair (f : Port → Port) (p : Port) :
    rows (pair f p) = {p.1,(f p).1} := by simp [rows,pair]

theorem mem_depart (b : Block) (p : Port) : p ∈ depart b ↔ p.1 = b := by
  simp only [depart,mem_product,mem_singleton,mem_univ,and_true]

theorem card_depart (b : Block) : (depart b).card = 3 := by simp [depart]

theorem off {f : Port → Port} (far : Far f) {e} (h : e ∈ moves f) : (rows e).card = 2 := by
  obtain ⟨p,_,rfl⟩ := mem_image.mp h
  rw [rows_pair,card_pair (far p).symm]

theorem same_pair {f : Port → Port} {p q : Port} (h : pair f p = pair f q)
    (ne : p ≠ q) : p = f q ∧ q = f p := by
  have a : p ∈ pair f q := h ▸ (show p ∈ pair f p by simp [pair])
  have b : q ∈ pair f p := h.symm ▸ (show q ∈ pair f q by simp [pair])
  simpa [pair,ne,Ne.symm ne] using And.intro a b

theorem incident {f : Port → Port} (far : Far f) (b : Block) :
    (onRow f b).card = 3 + degree f b := by
  let R := depart b ∪ land f b
  have split : Disjoint (depart b) (land f b) := by
    refine disjoint_left.mpr fun p hp hq => far p ?_
    exact (mem_filter.mp hq).2.trans ((mem_depart _ _).mp hp).symm
  have eq : onRow f b = R.image (pair f) := by
    ext e
    constructor
    · intro he
      obtain ⟨hle,hr⟩ := mem_filter.mp he
      obtain ⟨p,_,rfl⟩ := mem_image.mp hle
      rw [rows_pair,mem_insert,mem_singleton] at hr
      rcases hr with rfl|rfl
      · exact mem_image.mpr ⟨p,mem_union_left _ ((mem_depart _ _).mpr rfl),rfl⟩
      by_cases h : f (f p) = p
      · exact mem_image.mpr ⟨f p,mem_union_left _ ((mem_depart _ _).mpr rfl),
          by simp [pair,h,pair_comm]⟩
      exact mem_image.mpr ⟨p,mem_union_right _ (mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩),rfl⟩
    intro he
    obtain ⟨p,hp,rfl⟩ := mem_image.mp he
    refine mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ p),?_⟩
    rw [rows_pair,mem_insert,mem_singleton]
    exact (mem_union.mp hp).imp (fun h => ((mem_depart _ _).mp h).symm)
      (fun h => (mem_filter.mp h).2.symm)
  have inj : Set.InjOn (pair f) R := by
    intro p hp q hq h
    by_contra ne
    obtain ⟨a,z⟩ := same_pair h ne
    have p0 : p ∉ land f b := fun hv =>
      (mem_filter.mp (mem_filter.mp hv).1).2 ((congrArg f z.symm).trans a.symm)
    have q0 : q ∉ land f b := fun hv =>
      (mem_filter.mp (mem_filter.mp hv).1).2 ((congrArg f a.symm).trans z.symm)
    have p1 := (mem_depart _ _).mp ((mem_union.mp hp).resolve_right p0)
    have q1 := (mem_depart _ _).mp ((mem_union.mp hq).resolve_right q0)
    exact far p (by rw [← z,q1,p1])
  rw [eq,card_image_of_injOn inj,card_union_of_disjoint split,card_depart]
  rfl
private theorem distribute {A : Type*} (S : Finset A) (g : A → Finset Block) :
    (∑ b, (S.filter fun p => b ∈ g p).card) = ∑ p ∈ S, (g p).card := by
  classical
  calc
    _ = ∑ b : Block, ∑ p ∈ S, if b ∈ g p then 1 else 0 := by simp
    _ = _ := by rw [sum_comm]; simp

theorem degree_sum {f : Port → Port} (far : Far f) :
    (∑ b, degree f b) = (free f).card ∧
    33 + (free f).card = 2*(moves f).card := by
  have a := distribute (free f) (fun p => {(f p).1})
  have first : (∑ b, degree f b) = (free f).card := by
    simpa [degree,land,eq_comm] using a
  have b := distribute (moves f) rows
  have c : (∑ e ∈ moves f, (rows e).card) = 2*(moves f).card := by
    rw [sum_congr rfl (fun e he => off far he),sum_const,Nat.nsmul_eq_mul,mul_comm]
  change (∑ b, (onRow f b).card) = _ at b
  simp_rw [incident far] at b
  rw [sum_add_distrib,first,sum_const,Nat.nsmul_eq_mul,c] at b
  exact ⟨first,b⟩

theorem target_limited {V C : Type*} [Fintype C] {F : Factorization V C}
    {P : Layout V} (won : bad F P = ∅) : Limited (target F P) := by
  intro b
  have cover : (univ.filter fun p => (target F P p).1 = b) ⊆
      (depart b).biUnion (incoming F P) := by
    intro p hp
    exact mem_biUnion.mpr ⟨target F P p,(mem_depart _ _).mpr (mem_filter.mp hp).2,
      mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  refine (card_le_card cover).trans (card_biUnion_le.trans ?_)
  apply (sum_le_sum (s := depart b) (fun p _ => at_most_six F P won p)).trans
  rw [sum_const,Nat.nsmul_eq_mul,card_depart]

end WildExchange.Double

/-!
# The number of exchanges entering one triple

For the largest one-way indegree K, in addition to K ≤ 18, we
have 2 K ≤ 15 + n where n counts all one-way exchanges. Each
of the three outgoing labels either contributes to n outside
this indegree or has a reverse among the other arrivals.
-/

namespace WildExchange.Double
open Finset

variable {f : Port → Port}

private theorem two_way (far : Far f) (cap : Limited f) (b : Block) :
    degree f b ≤ 18 ∧ 2*degree f b ≤ 15+(free f).card := by
  let U := univ.filter fun p => (f p).1 = b
  let A := (depart b) \ free f
  let B := (depart b) ∩ free f
  have inj : Set.InjOn f A := by
    have back (p) (h : p ∈ A) : f (f p) = p := by
      by_contra no
      exact (mem_sdiff.mp h).2 (mem_filter.mpr ⟨mem_univ _,no⟩)
    intro p hp q hq e
    exact (back p hp).symm.trans ((congrArg f e).trans (back q hq))
  have incl : land f b ∪ A.image f ⊆ U := by
    intro p h
    rcases mem_union.mp h with h|h
    · exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
    obtain ⟨q,hq,rfl⟩ := mem_image.mp h
    obtain ⟨mem,no⟩ := mem_sdiff.mp hq
    have back : f (f q) = q := by
      by_contra h
      exact no (mem_filter.mpr ⟨mem_univ _,h⟩)
    exact mem_filter.mpr ⟨mem_univ _,by rw [back]; exact (mem_depart _ _).mp mem⟩
  have sep : Disjoint (land f b) (A.image f) := by
    apply disjoint_left.mpr
    intro p hp ha
    obtain ⟨q,hq,rfl⟩ := mem_image.mp ha
    have back : f (f q) = q := by
      by_contra h
      exact (mem_sdiff.mp hq).2 (mem_filter.mpr ⟨mem_univ _,h⟩)
    exact (mem_filter.mp (mem_filter.mp hp).1).2 (congrArg f back)
  have d : Disjoint (land f b) B := by
    apply disjoint_left.mpr
    intro p hp hb
    exact far p ((mem_filter.mp hp).2.trans
      ((mem_depart _ _).mp (mem_inter.mp hb).1).symm)
  have cover : land f b ∪ B ⊆ free f :=
    union_subset (filter_subset _ _) inter_subset_right
  have u := (card_le_card incl).trans (cap b)
  have v := card_le_card cover
  have eq : A.card+B.card = 3 := by
    exact (card_sdiff_add_card_inter (depart b) (free f)).trans (card_depart b)
  rw [card_union_of_disjoint sep,card_image_of_injOn inj] at u
  rw [card_union_of_disjoint d] at v
  unfold degree
  omega

theorem maxima (far : Far f) (cap : Limited f) :
    ∃ b, degree f b ≤ 18 ∧ 2*degree f b ≤ 15+(free f).card ∧
      (∑ i, degree f i * degree f i) ≤
        min (degree f b * (free f).card)
          (degree f b * degree f b + ((free f).card-degree f b)^2) := by
  obtain ⟨b,hb,large⟩ := exists_max_image univ (degree f) univ_nonempty
  obtain ⟨h,g⟩ := two_way far cap b
  have total := (degree_sum far).1
  refine ⟨b,h,g,le_min ?_ ?_⟩
  · rw [← total,mul_sum]
    exact sum_le_sum fun i hi => Nat.mul_le_mul_right _ (large i hi)
  have t := total
  rw [← sum_erase_add _ _ hb] at t
  rw [← sum_erase_add _ _ hb,add_comm]
  apply Nat.add_le_add_left
  let S := (univ : Finset Block).erase b
  have n : (free f).card-degree f b = ∑ i ∈ S, degree f i := by
    unfold S
    omega
  rw [n,sq,mul_sum]
  exact sum_le_sum fun i hi => Nat.mul_le_mul_right _ (single_le_sum (f := degree f)
    (fun _ _ => Nat.zero_le _) hi)
/-- After discarding collisions of two distinct exchanges, the
remaining ordered pairs number at least 200. Here d is the sum
of the one-way arrivals, k their maximum and m the number of
distinct exchanges. -/
private theorem arithmetic : ∀ m : Fin 34, ∀ k : Fin 19,
    33 ≤ 2*m.val → k.val ≤ 2*m.val-33 → 2*k.val ≤ 15+(2*m.val-33) →
    200+66+5*(2*m.val-33)+min (k.val*(2*m.val-33))
      (k.val*k.val+(2*m.val-33-k.val)^2) ≤
      m.val*(m.val-1)+2*(k.val-7) := by decide +kernel

theorem threshold (far : Far f) (cap : Limited f) :
    ∃ b : Block, 200+(∑ i, (onRow f i).card*((onRow f i).card-1)) ≤
      (moves f).card*((moves f).card-1)+2*((onRow f b).card-10) := by
  obtain ⟨b,h,g,bound⟩ := maxima far cap
  have hm : (moves f).card ≤ 33 := card_image_le.trans (by decide +kernel)
  obtain ⟨t,e⟩ := degree_sum far
  have h0 : 2*(moves f).card-33 = (free f).card := by omega
  have ar := arithmetic ⟨_,Nat.lt_succ_of_le hm⟩ ⟨_,Nat.lt_succ_of_le h⟩
  dsimp only at ar
  rw [h0] at ar
  have kd : degree f b ≤ (free f).card := card_le_card (filter_subset _ _)
  have a := ar (by omega) kd g
  refine ⟨b,?_⟩
  have calcRow (i : Block) :
      (onRow f i).card*((onRow f i).card-1) =
        6+5*degree f i+degree f i*degree f i := by
    rw [incident far,show 3+degree f i-1 = 2+degree f i by omega]
    ring
  simp_rw [calcRow]
  rw [sum_add_distrib,sum_add_distrib,sum_const,Nat.nsmul_eq_mul,← mul_sum,t,incident far]
  have nb : (univ : Finset Block).card = 11 := by decide +kernel
  omega

end WildExchange.Double
