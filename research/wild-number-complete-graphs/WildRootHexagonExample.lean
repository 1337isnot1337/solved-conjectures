import WildRootHexagons

/-!
# Four common neighbours on a rooted edge

The 33 rows come from the six prescribed matchings in order-33/root_hexagons.py and a
completion to all 33 matchings. The construction of a one-factorization
from packed partner rows follows WildExchangeExample and WildNearPalette.
The six-bit entry at offset 6*x is the mate of vertex x.
-/

namespace WildFour.RootHexagonExample
open Finset WildFour
open WildFour.Factorization.Rooted.Design
open WildFour.Factorization.Rooted.Design.Tight.Near

private def row (c : Fin 33) : ℕ :=
  match c.val with
  |  0 => 0x82179f71d69b61959751549341138f30d28b209187105083001
  |  1 => 0x7de8606da75c5d66584d25543ce4502ca34c1c6248003101085
  |  2 => 0x34c2ca4503ce5544d26585d675c6da8607de1050c12091c0182
  |  3 => 0x5544d26585d675c6da8607de2481c60830454503ce28030d2c4
  |  4 => 0x75c6da8607de2481c634c2ca0c21005544d26585d604f45014e
  |  5 => 0x2481c634c2ca4503ce4935156585d675c6da8607de081005103
  |  6 => 0x6123d01cd14c0a118b44806055e7c471a5830147576ce2994c9
  |  7 => 0x6cf40e3148412cd00325c4454df81e61d64654408a488587697
  |  8 => 0x4c61552911d420030d79a8497042c25973dd4996e07d004e0d8
  |  9 => 0x21835b68f79d4e01010ca64e1c57127c901432144241754658b
  | 10 => 0x28b59c25e5041cf15f31b3822036130558217516405da412346
  | 11 => 0x14e18f5c201104b7474090cd6957a048460850a59f84c4dc65b
  | 12 => 0x0956473844937c644080569b5cd29d40124f2c379851c221316
  | 13 => 0x1025c94c358834c7db05174b50018a65848e79a14f1e1720550
  | 14 => 0x6990911893a180534f28310878b59b5c041571205d61351f1cc
  | 15 => 0x1d60c260064b6dd06020d3c61494cc50e68441585244a7de5dc
  | 16 => 0x79d6a181509f0c448a7003570461494c721638b3103d865b454
  | 17 => 0x40138010724f50221559914c2a169f0d21916d770b4dd35881e
  | 18 => 0x51b28c0468196870c80212503923513de15f4d661c2c25c4755
  | 19 => 0x18a5130c534740109111f78059924b6c83a03cc6a1715757612
  | 20 => 0x4535542c10d03976027de80485a01928674d14720c2526d670f
  | 21 => 0x5c500851340d18a84c39d70709b0556961180de49980b2513df
  | 22 => 0x2c421d7920583da5545d601c18764324584235f41132038a6d3
  | 23 => 0x38311708b4404957856063196ca2211d371004f35459f81d25a
  | 24 => 0x59060d3db70331f2a114b0914a0741799517180109547693388
  | 25 => 0x71a31856112059e39974140301309721f1c928d2c519b48f511
  | 26 => 0x30070141f29711268918f21835d50746109b5933950d914b7a0
  | 27 => 0x64d7567c818584325e2ce1cf1014948025405dc4db69160c40a
  | 28 => 0x04944321661215b41c3c229a7d754d38b31381d004646794847
  | 29 => 0x3d724b48e2020138041d061d31485c1517817db54335619a299
  | 30 => 0x49104415954970e5106d71a181631800f0c768229375e2c87cd
  | 31 => 0x00749958a4d57912dd6846df60c0c51905dc08180d3943c9221
  | 32 => 0x0df8050173062897130875812cf40811b45960e51a78d85549d
  | _ => 0

private def partner (c : Fin 33) (x : Fin 34) : Fin 34 :=
  ⟨((row c >>> (6 * x.val)) % 64) % 34, Nat.mod_lt _ (by decide)⟩

section
variable (mate : Fin 33 → Fin 34 → Fin 34)
  (hm : ∀ c x, mate c x ≠ x ∧ mate c (mate c x) = x)
  (hu : ∀ x c d, mate c x = mate d x → c = d)

include hm hu in
private theorem covered (x y : Fin 34) (h : x ≠ y) : ∃ c, mate c x = y := by
  let f : Fin 33 → {z : Fin 34 // z ≠ x} := fun c => ⟨mate c x, (hm c x).1⟩
  have inj : Function.Injective f := fun c d hd => hu x c d (congrArg Subtype.val hd)
  have surj := ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj, by simp [Ne, Fintype.card_subtype_compl]⟩).2
  obtain ⟨c, hc⟩ := surj ⟨y, h.symm⟩
  exact ⟨c, congrArg Subtype.val hc⟩

private noncomputable def fromMates : Factorization (Fin 34) (Fin 33) where
  colour x y := if h : x ≠ y then (covered mate hm hu x y h).choose else 0
  symm := by
    intro x y
    by_cases h : x = y
    · subst y
      rfl
    have hr : y ≠ x := Ne.symm h
    rw [dite_eq_left h, dite_eq_left hr]
    exact hu x _ _ ((covered mate hm hu x y h).choose_spec.trans
      ((congrArg (mate _) (covered mate hm hu y x hr).choose_spec.symm).trans
        (hm _ y).2).symm)
  mate := mate
  ne c x := (hm c x).1
  edge c x y h := by
    rw [dite_eq_left h]
    exact ⟨fun e => e ▸ (covered mate hm hu x y h).choose_spec,
      fun e => hu x _ _ ((covered mate hm hu x y h).choose_spec.trans e.symm)⟩

end

private theorem matching : ∀ c x, partner c x ≠ x ∧ partner c (partner c x) = x := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem distinct : ∀ x c d, partner c x = partner d x → c = d := by
  decide +kernel

noncomputable def palette := fromMates partner matching distinct

private def good (a b : Fin 33) : Prop :=
  a ≠ b ∧ (univ.filter fun z => partner a (partner b z) = partner b (partner a z)).card = 28 ∧
    partner a (partner b 0) ≠ partner b (partner a 0)

private instance (a b : Fin 33) : Decidable (good a b) := by unfold good; infer_instance

private def extra : Finset (Fin 33) := {2,3,4,5}

set_option maxHeartbeats 1000000 in
private theorem data : good 0 1 ∧ extra.card = 4 ∧ ∀ c ∈ extra, good 0 c ∧ good 1 c := by
  decide +kernel

private theorem edge {a b : Fin 33} (g : good a b) :
    b ∈ nbr (exceptional palette 0) univ a :=
  (mem_nbr _).mpr ⟨mem_univ _,g.1,(special_edge _ _ g.1).mpr g.2⟩

/-- The universal upper bound of four on common neighbours is exact.
This does not assert sharpness of the edge bound of 272. -/
theorem sharp :
    ∃ F : Factorization (Fin 34) (Fin 33), 1 ∈ nbr (exceptional F 0) univ 0 ∧
      (nbr (exceptional F 0) univ 0 ∩ nbr (exceptional F 0) univ 1).card = 4 := by
  obtain ⟨a,t,m⟩ := data
  refine ⟨palette,edge a,le_antisymm (common_bound palette (by simp) 0 0 1 (edge a)) ?_⟩
  rw [← t]
  exact card_le_card fun c hc => mem_inter.mpr ⟨edge (m c hc).1,edge (m c hc).2⟩

/-- Switch the cycles through 0 of pairs (0,3) and (1,22) in the cyclic
factorization. Point 33 denotes infinity. -/
private def switched (c : Fin 33) (x : Fin 34) : Fin 34 :=
  let a := if x.val % 3 = 0 ∧ (c.val = 0 ∨ c.val = 3) then 3 - c.val
    else if x.val < 33 ∧ x.val % 3 ≠ 1 ∧ (c.val = 1 ∨ c.val = 22) then 23 - c.val
    else c.val
  let y := if x.val = 33 then a else if x.val = a then 33 else (2*a + 33 - x.val) % 33
  ⟨y % 34, Nat.mod_lt _ (by decide)⟩

private theorem switch_matches : ∀ c x, switched c x ≠ x ∧ switched c (switched c x) = x := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem switch_unique : ∀ x c d, switched c x = switched d x → c = d := by
  decide +kernel

private theorem no_square : ∀ a b, a ≠ b →
    switched a (switched b 11) ≠ switched b (switched a 11) := by
  decide +kernel

/-- The full-support case of the tradeoff is nonempty. -/
theorem full_support :
    ∃ F : Factorization (Fin 34) (Fin 33), (blocks F 11).card = 528 := by
  let F := fromMates switched switch_matches switch_unique
  refine ⟨F,?_⟩
  have zero : squares F 11 = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro P hp
    simp only [squares,mem_filter] at hp
    obtain ⟨_,a,_,b,_,ne,eq⟩ := hp
    exact no_square a b ne eq
  have nv : Fintype.card (Fin 34) = 34 := by simp
  have h := (histogram F 11 nv).2.2.2.1
  rw [zero,card_empty] at h
  have d := distribution F 11 (show blocks F 11 ⊆ blocks F 11 from Subset.rfl)
  dsimp only at d
  rw [labels F 11 nv] at d
  omega

end WildFour.RootHexagonExample
