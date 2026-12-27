# A smooth surface covered by systoles and the obstruction to smooth optimality

OpenAI Codex and Cinna Davis

Take the shortest length of a noncontractible loop on a closed surface. Can a smooth metric have a loop of this length through **every** point if the Euler characteristic is negative? Can a smooth metric minimize area for this prescribed length?

Gromov expressed doubt about both possibilities in §5.6.B of *Filling Riemannian manifolds* (1983), printed p. 62, <https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/fillingRiemannianManifolds.pdf#page=62>. The two questions have different answers.

* **Coverage is possible.** We construct a smooth metric on a closed orientable surface of genus two. Every point lies on a noncontractible loop of length four, no such loop is shorter, and the area is strictly less than $`48(\sqrt2-1)`$. We change the angles between two unit gradients near the sixteen cone points of the flat octagon example of Katz and Sabourau. A distance estimate on the octahedral quotient rules out shortcuts. The construction and proof are at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/smooth-isosystolic/CONSTRUCTION.md>.
* **Coverage also occurs in every orientable genus at least 12.** This construction uses a double cover of a torus branched at the vertices of a triangular tiling. A comparison with a flat cone metric reduces the possible short loops to a small number of configurations. See <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/smooth-isosystolic/LARGE-GENUS.md>. The two constructions make no assertion about genera 3 through 11.
* **Smooth optimality is impossible.** For every smooth metric on any closed connected surface of negative Euler characteristic, a smooth conformal change increases the squared systole divided by the area at a positive linear rate. This includes nonorientable surfaces and metrics with curvature of either sign. The proof shows that geodesics of a common period cannot carry a flow-invariant measure projecting to area. See <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/smooth-isosystolic/EXTREMA.md>.

The construction refutes Gromov's expectation about nonsingular isosystolic surfaces. The variation theorem establishes the obstruction he anticipated for extremal metrics. It leaves the structure and regularity of singular optimizers open.

* Source comparison and prior work at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/smooth-isosystolic/AUDIT.md>
* Independent written checks at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/smooth-isosystolic/REVIEW.md>
* Research discussion at <https://github.com/1337isnot1337/solved-conjectures/issues/3063>

The proofs are written arguments with no computer-assisted step. They are not formalized in Lean.
