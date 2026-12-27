# Equipotential and equireciprocal spheres

Tracking issue: https://github.com/1337isnot1337/solved-conjectures/issues/3628

González-García, Jerónimo-Castro, Jiménez-Desantiago and Morales-Amaya (*Convex bodies with equipotential circles*, American Mathematical Monthly, 2025) ask five questions about convex bodies with a sphere or circle inside, whose tangent chords satisfy a condition at the point of contact. Four of them are answered here.

| Problem | Question | Answer |
| --- | --- | --- |
| 4 | In each tangent plane of a sphere $`S`$ inside $`K\subset\mathbb R^3`$, the product of the two parts of a chord through the point of contact is the same for all chords. Is $`K`$ a ball? | Yes |
| 5 | The same with the sum of the reciprocals of the two parts. Is $`K`$ a ball? | No. The bodies are exactly the ellipsoids of revolution $`\lvert x\rvert^2-1\le(a+\langle b,x\rangle)^2`$ with $`\lvert b\rvert\lt\min(1,a)`$, for the unit sphere $`S`$ |
| 3 | Is there a symmetric body other than a ball for which all sections through the centre have an equipotential circle cut from one fixed ball? | No |
| 1 | All chords tangent to a disc inside a planar body are seen from its centre under one angle $`\alpha\ne\pi/2`$. Is the body a disc or an ellipse? | A disc, unless $`\alpha/(2\pi)`$ is a fraction in lowest terms with even denominator. Then there are infinitely many other bodies |

Problem 2, on solid angles, is not treated.

- [PROOF.md](PROOF.md) is the full proof.
- [SOURCES.md](SOURCES.md) gives the exact targets and the search for earlier work.
- [check.py](check.py) checks the examples in exact arithmetic and tests the main theorem numerically. The proof does not depend on it.

Idea for Problems 4 and 5: both conditions say that a certain function on the boundary of $`K`$ has, at each point of contact, the same interpolated value along all chords. Turn the tangent line around one end of the chord, then around the other end. This gives two first-order equations. Their sum does not contain $`K`$ any more and leaves only affine functions.

Status: written proof, independent reading requested. No Lean proof.
