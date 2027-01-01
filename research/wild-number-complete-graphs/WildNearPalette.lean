import WildFourDefs

/-!
# A one-factorization at the 310-triple boundary

The rows encode the three Latin squares and cyclic triple systems in
order-33/near_pairs.py, with the partner of point 0 in the low six bits.
We use the construction of a factorization from a table of partners
from WildExchangeExample. The checks here use the Lean kernel.
-/

namespace WildExchange.Boundary
open Finset WildFour

private def row (c : Fin 33) : ℕ :=
  match c.val with
  |  0 => 0x0060844503d348e34c2ca69975c6d85d65542091601de05f0e1
  |  1 => 0x04414940f4d244d30b28e6da65d7146175957860887e0007843
  |  2 => 0x0850083d349140c2ca38d71b6997555185d611e0438091a11df
  |  3 => 0x0c82454d24503cb28e34c75c6da6565546177e0102787846001
  |  4 => 0x10118049140f4ca38d30b65d71b6975955180850df2211c981e
  |  5 => 0x14204338d30b2914d240f5d661551d71b6991840098487a07c7
  |  6 => 0x1801072ca38d3134113d261459755b69975c1417a125f083220
  |  7 => 0x1c920628e34c2cf49045351755661c6da65d81f85e003101085
  |  8 => 0x2031c234c2ca39244f4d05585d459975c6da0217c110581e189
  |  9 => 0x2470c130b28e3503d34915955185da65d71b8408051827c4788
  | 10 => 0x29030e2071891440c20404933e045e2df36169d71b6585d6554
  | 11 => 0x2ce3d31c62452030810047903127e029184d6d975c694617595
  | 12 => 0x30f2921891481c204010339e2cd81342145f71a65d6d55185d6
  | 13 => 0x3524cf2452071810040c27e038c79185028b75b699716554617
  | 14 => 0x38b40a1481c624010308130f35f4a145381e65c6da757595518
  | 15 => 0x3cc2cd0c20401081c918540e2938527a07d15985d551975c6da
  | 16 => 0x40a3910810040c62481473cb7a14df30d4a05d651855a65d71b
  | 17 => 0x45349004010308914720681f85e28d38b30f6155945db69975c
  | 18 => 0x48d44c0040c20452061c92a17cb38f81e41351755661c6da65d
  | 19 => 0x4d134b10308100718524884a80f40c7ce79255461759d71b699
  | 20 => 0x51a59871d6606de55f5e11872091410831004114933cb30d38a
  | 21 => 0x55865d79a59c7e051b8571c82451820c40014524cf40c34e28b
  | 22 => 0x59951c61e55781d6a16df2091461c31000424933d044d38a2cc
  | 23 => 0x5dc7597e061679b85a5152451872040010834cf41148e28b30d
  | 24 => 0x6156945995df7216dd81e1461c82400420c43d04524ca2cc34e
  | 25 => 0x65655769851d85c7a07db0420c40061c82452cc34e2904524cf
  | 26 => 0x69461b6557a175f59772008310004720914630d38a2d14933d0
  | 27 => 0x6dd71a81f85e5176155990c400108824518734e28b3124cf411
  | 28 => 0x7176d65217d561981e69d1000420c91461c838a2cc3533d0452
  | 29 => 0x75b5d58548196967d879c00108310518720928b30d38f411493
  | 30 => 0x79f82155669b5d465c7582cc41134a3d24ce0421870c0148244
  | 31 => 0x7de8605db71855a75465635148e2d04ca3cc0c7204046240142
  | 32 => 0x82179f6d775459571961a44d4ca30b48f3901c3240081205106
  | _ => 0

private def partner (c : Fin 33) (x : Fin 34) : Fin 34 :=
  ⟨((row c >>> (6 * x.val)) % 64) % 34, Nat.mod_lt _ (by decide)⟩

private theorem matching : ∀ c x, partner c x ≠ x ∧ partner c (partner c x) = x := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem distinct : ∀ x c d, partner c x = partner d x → c = d := by
  decide +kernel

private theorem covered (x y : Fin 34) (h : x ≠ y) : ∃ c, partner c x = y := by
  let f : Fin 33 → {z : Fin 34 // z ≠ x} := fun c => ⟨partner c x, (matching c x).1⟩
  have inj : Function.Injective f := fun c d hd => distinct x c d (congrArg Subtype.val hd)
  have surj := ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj, by simp [Ne, Fintype.card_subtype_compl]⟩).2
  obtain ⟨c, hc⟩ := surj ⟨y, h.symm⟩
  exact ⟨c, congrArg Subtype.val hc⟩

/-- The palette of the example. -/
noncomputable def palette : Factorization (Fin 34) (Fin 33) where
  colour x y := if h : x ≠ y then (covered x y h).choose else 0
  symm := by
    intro x y
    by_cases h : x = y
    · subst y
      rfl
    have hr : y ≠ x := Ne.symm h
    rw [dite_eq_left h, dite_eq_left hr]
    exact distinct x _ _ ((covered x y h).choose_spec.trans
      ((congrArg (partner _) (covered y x hr).choose_spec.symm).trans
        (matching _ y).2).symm)
  mate := partner
  ne c x := (matching c x).1
  edge c x y h := by
    rw [dite_eq_left h]
    exact ⟨fun e => e ▸ (covered x y h).choose_spec,
      fun e => distinct x _ _ ((covered x y h).choose_spec.trans e.symm)⟩

theorem root_mate : ∀ c, palette.mate c 33 = c.castSucc := by decide +kernel

end WildExchange.Boundary
