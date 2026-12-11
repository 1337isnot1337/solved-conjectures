# Minimal distinct covering systems and the sharp constants in Erdős 1188

**Research candidate, December 11, 2026.** [Proof](proof.md) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1461)

Let $F(x)$ count the minimal coverings of the integers by one residue class for each of some distinct moduli between $2$ and $x$. Let $k(x)$ be the largest possible number of classes. The proposed answer to [Pedro Martins, Question 6.7](https://zenodo.org/records/23427851) is
```math
\log F(x)\sim(1-\log 2)x\log x,\qquad k(x)\sim(1-\log 2)x.
```

Martins proved the order of growth in the [Erdős 1188 catalogue formulation](https://www.erdosproblems.com/1188) and the upper constants. The new part is the matching lower bounds. First use small congruences to make the uncovered integers carry labels. A binary linear code lets almost every eligible large modulus distinguish all the words in its group. Each bijection between those words and the moduli gives classes with private integers.

Here minimality means that deleting any one of the given classes uncovers an integer. A proper subset of the moduli may still admit a cover with new residues. This does not address the irreducible sets in [Erdős 1189](https://www.erdosproblems.com/1189) or packing covers on disjoint sets of moduli.

This is a written argument. The source audit and checks are in progress. There is no claim of independent review or Lean verification.
