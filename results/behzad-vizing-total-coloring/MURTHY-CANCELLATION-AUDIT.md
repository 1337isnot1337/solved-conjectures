# Audit of a finite-field cancellation step in a claimed total-colouring proof

**Status.** A checked objection to one inference in T. Srinivasa Murthy's [arXiv:2003.09658v3](https://arxiv.org/html/2003.09658v3), not a counterexample to the Behzad–Vizing Total Colouring Conjecture. Direct written self-audit only; no independent review or priority claim. This note does not rule out a repair or show that an instance produced by the paper's graph construction realizes the example below.

## The step

The paper reduces polynomials using Fermat's theorem, so the unreduced G and the reduced G′ are equal as polynomial **functions** on the finite-field grid. In the proof of Lemma 3.3, equations (4.8)–(4.10) and the conclusion immediately after equation (4.10) divide these representatives by factors of the form e_j−β_i. The argument cites that the requested factor is simple in the representatives. Its conclusion requires the divided expressions to agree as functions, including when the divided coordinate equals β_i. Mere functional equality and simplicity of the common factor do not imply that conclusion.

## A counterexample with a reduced concentrated function

Work over F_p for p≥5. Choose distinct α,β and a nonzero c such that 1+c(β−α) is nonzero. Define
```math
P_\alpha(x)=\prod_{a\in\mathbb F_p\setminus\{\alpha\}}(x-a),\qquad
G'(x)=P_\alpha(x),\qquad
G(x)=P_\alpha(x)\bigl(1+c(x-\alpha)\bigr).
```
Then G−G′=c(x^p−x), so G′ is exactly the canonical degree-at-most-p−1 representative of G as a function. The reduced function is concentrated at α, as in the root-isolation form used in the paper. Both polynomials are divisible by x−β exactly once. However,
```math
\left.\left(\frac{G(x)}{x-\beta}-\frac{G'(x)}{x-\beta}\right)\right|_{x=\beta}
=c(x^p-x)'|_{x=\beta}=-c\ne0 .
```
The quotient expressions are polynomials; the evaluation at x=β in this display is of those polynomials, not of an undefined fraction. Their difference vanishes at all other field elements. The unreduced degree is p, which is compatible with the upper bound p+Δ−2 recorded for the univariate factors when Δ≥2. Thus adding just the cited form of concentration, simplicity and degree bounds to the inference does not make it valid.

Equivalently, the ring of functions on F_p is the quotient by x^p−x. Multiplication by x−β has a kernel supported at β; functional equality after that multiplication loses exactly the information that division seeks to recover. To justify this step in the graph application one would need another property, for example equality of the appropriate derivative values at the newly freed field points, or an independent construction of a nonzero evaluation after the palette change. I did not find such a property in the argument around Lemma 3.3. This is a localized prior-art audit: it identifies a missing justification, not a complete analysis of every possible repair.

## Why the conjecture remains the ordinary target

[Zhu–Zhou–Xu, arXiv:2609.19503](https://arxiv.org/abs/2609.19503) treats ordinary TCC as open and proves a restricted planar result. [Henderschedt–McDonald–Shan, arXiv:2507.05548](https://arxiv.org/abs/2507.05548) proves the bound in a dense regime. [Noel, arXiv:2609.38417](https://arxiv.org/abs/2609.38417) disproves the separate list-total statement and does not contradict ordinary Δ+2. [Chen, Folz and Shan](https://arxiv.org/pdf/2612.22204v2#page=1) subsequently reported the ordinary $`\Delta+2`$ bound for sufficiently large maximum degree, including loopless multigraphs of multiplicity at most two. The finite-field example above concerns only the inference in Murthy’s argument.
