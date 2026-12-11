# Unit circles through three points

[Erdős problem 104](https://www.erdosproblems.com/104) · [issue 1355](https://github.com/1337isnot1337/solved-conjectures/issues/1355) · [source and comparison](SOURCES.md)

Let $`U(P)`$ count the **distinct** unit circles that contain at least three members of a finite planar point set $`P`$. Erdős asked whether $`U(P)=o(n^2)`$ uniformly over all $`n`$-point sets. There is no restriction on collinear or concyclic points. The question remains open in this work.

## A power saving for algebraic supports

**Research draft, 11 December 2026.** The [argument](ALGEBRAIC.md) gives

```math
 U(P) \ll_D n^{12/7}, \qquad U(P) \ll D^{39/2} n^{11/6}
```

if $`P`$ lies in the zero set of a nonzero real polynomial of degree $`D\ge 1`$. The polynomial can vary with $`P`$, can be reducible, and need not define a smooth curve. The degree dependence here is deliberately coarse. There is also a [covering consequence](ALGEBRAIC.md#covering-by-many-curves) when points lie on many curves of bounded individual degree.

The key step is to find one branch of a possible point on the unit circle that coalesces with an unused branch while the other two chosen points vary regularly. An additive description of the three parameters cannot survive this degeneration. For a nonlinear component other than a circle, permutation of the branches lets us choose which sheets coalesce.

The proof combines the [Raz–Sharir–de Zeeuw theorem](https://arxiv.org/pdf/1504.05012#page=2) with the [real estimate of Solymosi and Zahl](https://arxiv.org/pdf/2211.13294#page=2). It is a written candidate awaiting independent mathematical review. No computer search, formal proof, external refereeing or priority certification is claimed.

## What remains

This excludes a class of possible counterexamples. An arbitrary set of $`n`$ points need not concentrate on curves of low enough degree for this bound to help. A proof of the unrestricted conjecture still needs to deal with that case. In particular, the existence of a polynomial of degree $`O(\sqrt n)`$ vanishing on all the sites is insufficient.
