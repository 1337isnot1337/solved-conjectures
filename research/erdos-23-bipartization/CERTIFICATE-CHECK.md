# A consistency check for an Erdős 23 certificate

**Update, 12 December 2026.** A [negative value of an implemented Horn row](HORN-WITNESS.md) gives a concrete obstruction strictly inside the density band. The five-cycle test below motivated the check.

**Original audit note.** This is a proposed test of the relaxation in [Sections 3 and 4 of the external draft](https://github.com/khanukov/erdos23/blob/e35fca0daf5fc9ab1e289fe36262c73edb27cd15/paper/erdos23_full_solution_draft.tex#L129-L206). The certificate has not been replayed here. The observation identifies no particular erroneous row and gives no resolution of Erdős 23.

The draft reports zero multipliers for both density bounds and a strictly negative dual objective. In a linear combination of inequalities, a row with zero multiplier contributes nothing. Consequently the same upper bound would apply to every point satisfying the remaining inequalities, including points outside the stated density band.

A useful test point is the balanced blow-up of the five-cycle. Its graphon edge density is $2/5$, outside that band. Its minimum monochromatic edge density is $2/25$. Indeed, independently choosing a uniform vertex in each class always gives a five-cycle with at least one monochromatic edge. Taking expectations gives the lower bound, and making exactly one consecutive pair of classes monochromatic attains it.

The test is to substitute the induced order-ten distribution into the remaining rows. In particular, check the normalization of the shifted seven-vertex contributions separately at each root, along with the eight-vertex cut inequalities, moment term, and rooted Horn terms. If these give feasible envelope variables with $\eta=0$, weak duality conflicts with the stated negative objective. If they do not, the first failed inequality or additional domain restriction is the point to investigate. The zero multipliers alone do not certify that substitution.
