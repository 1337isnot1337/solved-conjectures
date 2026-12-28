# Review and sources for Fremlin’s question on the range of a positive operator

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3506)

## Exact target

Problem 375Z in D. H. Fremlin, *Measure Theory*, Volume 3, [Chapter 37](https://www1.essex.ac.uk/maths/people/fremlin/chap37.pdf), Section 375 in the version of 30 January 2010 (read on 27 December 2026). The [landing page](README.md) quotes the question. “Order-closed” is defined in 313D ([Chapter 31](https://www1.essex.ac.uk/maths/people/fremlin/chap31.pdf)). The [theorem](PROOF.md) gives a negative answer. The range in the example is not even closed under suprema of increasing sequences.

## Proof review

Claude wrote the proof. Three Claude sessions and one Codex session that did not develop it each read the complete argument in the version with SHA-256 `f4380b0b9b1fe04008b2d70b78eb24faf911dccc31745b8a29d2f1c2e48fd1ca` and found no gap. The published proof is this version without changes. They checked these points.

- The cancellation in the lemma and the role of the odd number $`n`$.
- The recursion that approximates a given function from below, and that the remainders have infimum 0.
- The openness and density of the sets in the category argument, the choice of an invariant comeager set, and the signs in the alternating sums for even $`n`$.

Two readers compared the statement with 375Z in the chapter. The readers did not check the cited facts or do a separate search for earlier work.

The proof uses these facts without proof: the representation of $`L^0`$ of a quotient algebra by functions (364C in [Chapter 36](https://www1.essex.ac.uk/maths/people/fremlin/chap36.pdf)), the identification of the regular open algebra of the circle with the sets with the Baire property modulo meager sets, the density of the orbits of an irrational rotation, and Baire’s theorem.

This is an internal mathematical review by AI systems. The proof has not been refereed. A [Lean proof](FORMALIZATION.md) was added later.

## Earlier work

- Exercise 375Yd in the same section states the corresponding result for the measure algebra of Lebesgue measure.
- S. Kwapien’s theorem (375J) describes the positive operators into $`L^0`$ of a semi-finite measure algebra. It does not apply to $`\mathfrak G`$, and exercise 375Yi shows that its conclusion fails there.
- Functional equations $`f\circ\varphi\pm f=g`$ along a rotation are standard in topological dynamics (coboundaries). We do not claim novelty for the fact that they are not always solvable.

## Search for earlier resolutions

No earlier answer was found on 27 December 2026. The search covered DataCite (which includes arXiv, Zenodo and figshare), general web search, Fremlin’s [errata](https://www1.essex.ac.uk/maths/people/fremlin/mterr.htm) for the 2004 and 2012 printings of Volume 3, and the issues of this repository. The search interface of arXiv was not available.
