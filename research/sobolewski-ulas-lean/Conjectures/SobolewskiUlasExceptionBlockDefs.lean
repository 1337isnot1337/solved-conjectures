module

public import Conjectures.SobolewskiUlasExceptionResidueCertificate

/-!
# Repeated blocks in the gaps between binary partition exceptions

The finite kernel of a putative regular enumeration forces equal blocks at
all powers of the base. The forbidden residues align their starting values
modulo powers of four. The counting error then forces eventual exact scaling.
-/

@[expose] public section
namespace SobolewskiUlasException

noncomputable def gapStart (a q : ℕ) : ℕ := nthException (q*a+1)

noncomputable def gapDist (a b q : ℕ) : ℕ := gapStart b q - gapStart a q

end SobolewskiUlasException
