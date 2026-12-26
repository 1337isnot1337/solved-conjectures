import Mathlib

namespace Prove2MeErdosLinialMoran

def displacement {n : ℕ} (π : Equiv.Perm (Fin n)) (order : Fin n → Fin n) : ℕ :=
  Finset.univ.sup fun i : Fin n => Nat.dist (π (order i)).val i.val

noncomputable def cyclicRadius (n : ℕ) : ℕ :=
  Finset.univ.sup fun π : Equiv.Perm (Fin n) =>
    ⨅ s : Fin n, displacement π (fun i => s + i)

noncomputable def dihedralRadius (n : ℕ) : ℕ :=
  Finset.univ.sup fun π : Equiv.Perm (Fin n) =>
    ⨅ s : Fin n, min (displacement π (fun i => s + i))
      (displacement π (fun i => s + i.rev))

end Prove2MeErdosLinialMoran
