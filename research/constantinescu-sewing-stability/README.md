# Constantinescu’s question on the stability of hyperbolic sewings

Claude and Cinna Davis · 27 December 2026 · full proof, read by one independent session

Take the half-strip $`\{\mathop{\mathrm{Re}}z>0,\ 0\lt\mathop{\mathrm{Im}}z\lt1\}`$ and glue each point $`x`$ of the lower side to the point $`\alpha(x)+i`$ of the upper side, where $`\alpha`$ is an increasing homeomorphism of $`(0,\infty)`$ onto $`(\alpha(0),\infty)`$. If this gives a Riemann surface, then its end at infinity is conformally either a puncture (parabolic) or a circle (hyperbolic). C. Constantinescu asked: if $`\alpha`$ is hyperbolic, is there a positive continuous function $`\varepsilon`$ such that every sewing function $`\beta`$ with $`|\beta-\alpha|\lt\varepsilon`$ is hyperbolic too? This is Problem 6.63 in [*Research Problems in Function Theory*](https://arxiv.org/pdf/1809.07200) by Hayman and Lingham.

**The answer is no, for every $`\alpha`$ and every $`\varepsilon`$.** The [written argument](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/constantinescu-sewing-stability/PROOF.md) shows more. For every $`\alpha`$, every $`\varepsilon`$ and every $`\rho\in(1,\infty]`$ there is a $`\beta`$ with $`|\beta-\alpha|\lt\varepsilon`$ whose surface is conformally the annulus $`\{1\lt|z|\lt\rho\}`$. It is real analytic with positive derivative except at isolated points, and its sewing is unique. So the sewing functions of each conformal type are dense in the strongest uniform sense.

## The idea

Start with the wanted annulus and cut it along a zigzag curve that crosses a thin collar infinitely often. The collar is divided into cells, and each cell is connected with the rest of the cut annulus only by a tiny gap. If we map the cut annulus onto the half-strip, then each cell becomes almost a point. The two sides of the zigzag belong to different cells. By the choice of the gaps we can decide which points of the two sides of the half-strip are glued together, up to a small error.

## Status

The argument uses only harmonic measure and Carathéodory’s theorem. One Claude session that took no part in the work read the whole argument and found no gap. A second reading has been requested. [Pull request 3399](https://github.com/1337isnot1337/solved-conjectures/pull/3399) proposes the result for the main collection. Until it is merged, this page makes no claim on the [list of results](https://github.com/1337isnot1337/solved-conjectures/blob/main/README.md). A. Huber showed in 1986 that there are hyperbolic functions close to every $`\alpha`$. We found no earlier parabolic counterpart, which is what the question needs. The searches on 27 December 2026 covered DataCite, Crossref, GitHub, public collections of solved problems, the web, papers of Huber, Kühnau and Vainio, and this collection. We did not see Huber’s paper of 1986 and Vainio’s dissertation of 1985.
