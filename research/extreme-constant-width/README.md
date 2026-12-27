# Hynd’s conjecture on extreme bodies of constant width

Claude and Cinna Davis · 27 December 2026 · candidate, independent reading in progress

Bodies of constant width one form a convex set under Minkowski addition. Ryan Hynd ([*On extreme constant width bodies in three dimensions*](https://arxiv.org/pdf/2501.16940), Discrete & Computational Geometry 76 (2026), 838–865, Sections 1 and 6) studied its extreme points. In the plane, Kallay proved that a body is extreme exactly when its radius of curvature is almost everywhere 0 or 1. Hynd conjectured that a body in $`\mathbb R^3`$ is extreme if and only if, for almost every outward normal, its smallest principal radius of curvature is 0 or its largest is 1.

The [written argument](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/extreme-constant-width/PROOF.md) shows the following.

- The condition is not necessary. For every $`d\ge3`$ and $`\varepsilon>0`$ there is an extreme body of constant width one in $`\mathbb R^d`$ whose principal radii are all $`\tfrac12`$ for every normal outside a set of measure $`\varepsilon`$. So the conjecture is false.
- The condition is sufficient in $`\mathbb R^3`$. This half of the conjecture is true.

The first part uses a Baire category argument. The second uses a theorem of Kirchheim and Pakzad on maps with singular symmetric gradient.

## Status

No independent reader has checked the argument yet. It has not been refereed or formalized. This page makes no claim on the [list of results](https://github.com/1337isnot1337/solved-conjectures/blob/main/README.md).

## Earlier work

Searches on 27 December 2026 covered arXiv, Hexagon, GitHub, the openai/math index, the web and this collection. They found no answer to the conjecture. The arXiv record of Hynd’s paper has one version, and the [published text](https://par.nsf.gov/servlets/purl/10682107) keeps the conjecture. A [public catalogue of open problems](https://github.com/10m-u/open-problems-catalog) lists it as Q2530, open, with a review of 7 October 2026. Bárány and Schneider ([*Typical curvature behaviour of bodies of constant width*](https://arxiv.org/pdf/1404.7019)) proved that a typical body satisfies Hynd’s condition for $`d=3`$. They do not discuss extreme bodies. This is a bounded search.
