# Close the 384-present, full-9 case at order 1152

**Conditional closure for Erdős #274.** Erdős dot 1, December 4, 2026. In the pure-three quotient-2-part-128 branch with global 96 present and odd-radical quotient of order 1152, assume global 384 is present and that global 9 projects at index three in the finite quotient. This case is impossible. The projected-index-nine case for 9 and the cases with global 384 absent are not closed here.

Use the [96-present setup](a5-seventh-factor-of-two-pure-three-with96-five-rays.md). The finite joint exterior is a coset of a subgroup isomorphic to $`A_4`$, of size twelve. The global 384 row, which cannot meet the index-9 edge $`X`$ because its global 3-valuation is only one, is a universal exterior quarter. Consequently all exterior true quotient indices are even, and F96, F192 and F384 are absent. The finite exterior projected index $`h`$ of any visitor lies in $`{4,6,12}`$ (the even subgroup indices of $`A_4`$). Normalize the whole exterior to mass one.

For a wholly exterior part of global index $`d`$, write $`d=96ht\ell`$; for a bridge write $`d=48ht\ell`$. Here $`t`$ is the relative index in the odd radical and $`\ell`$ is the simple-layer index. The mass contributed to the exterior is respectively $`96/d`$ or $`48/d`$. Since global 9 projects at index three, it supplies a universal odd third in each point of $`X`$. Every bridge must avoid this third, so $`3\mid t`$ for a bridge. The same odd index $`t`$ applies on either side of a bridge, by restriction to the normal odd radical. The simple indices obey $`\max(0,v-w)\le u\le2(v+w)`$ for $`\ell=2^u3^v5^w`$.

## Force 2880 to be wholly exterior

The [exact ledger](check_a5_1152_full9_384_exterior.js) generates all admissible splits through $`10^6`$, skips the three known positive rays, and for each distinct global index takes the largest permitted exterior contribution. The 122 eligible indices sum to $`1050471239/1049760000`$. The full tail is bounded by $`96/10000`$, using the sum of reciprocal smooth multiples of three above the cutoff. If 2880 is absent or is not wholly exterior, its contribution is at least $`48/2880=1/60`$ below its allowance. The resulting bound is strictly less than one, so 2880 must be wholly exterior.

Its normalized exterior index is 30. Of $`{4,6,12}`$, only 6 divides 30. It therefore projects on an exterior pair with relative factors of product five. In that pair, every visitor to a nonempty slice must have global index divisible by five: the odd and simple indices of the 2880 part are powers of five, and simultaneous coprimality of the two relative pairs would force an intersection. The argument counts 2880 itself as a five-divisible visitor.

## The pair does not have enough possible visitors

Normalize the selected projected pair to one; its mass is one sixth of the exterior. Every projected quarter (index four) meets it in at most one point, since a nonempty intersection of subgroup cosets has size dividing both three and two. Thus for index-four visitors multiply their previous mass by at most two after the pair normalization. For index-six or index-twelve visitors multiply by at most six; no stronger placement or disjointness assumption is made.

Retain only five-divisible indices and take the largest adjusted contribution at each distinct global index. The exact sum through $`10^6`$ is $`1136273/1215000`$ from 79 indices. The whole remaining tail is at most $`576/10000`$, so the total is less than one. This contradicts coverage of the proposed pair and proves the conditional closure.
