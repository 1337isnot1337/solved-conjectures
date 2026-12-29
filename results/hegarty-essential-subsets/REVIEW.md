# Source comparison and checks

## Exact question

[Peter Hegarty, *The Postage Stamp Problem and Essential Subsets in Integer Bases*, arXiv:0807.0463v1](https://arxiv.org/abs/0807.0463v1), [author's copy dated 4 June 2010](https://www.math.chalmers.se/~hegarty/ess_jun04_2010.pdf), [published chapter](https://doi.org/10.1007/978-0-387-68361-4_11).

I used the definition of exact order on page 1, the function in (1.6) on page 2, Conjecture 1.3 in (1.9) on page 3 and the normalized liminf in (2.17)–(2.18) on page 5. In those last displays the argument on the left is printed as $`h`$ but the right side and preceding definition use the modulus $`N`$. We take the limit over moduli. A set of $`k+1`$ residues can be translated to include zero without changing its exact order. The order then equals the directed diameter with the other $`k`$ residues.

There is a numerical discrepancy on page 5. The value $`\sqrt{2/3}`$ printed after (2.20) for $`\underline R(2)`$ does not agree with (2.17)–(2.18). By the [triangle lattice covering density, Theorem 1.1 at multiplicity one](https://arxiv.org/pdf/1412.5096#page=2), the minimum density is $`3/2`$. Thus $`\rho_2^2/2=3/2`$, whence $`\underline R(2)=\sqrt3/2`$ by the [diameter estimate](diameter.md). This also agrees with [Marklof and Strömbergsson (1.12)](https://arxiv.org/pdf/1103.3152v2#page=5). The [formula](README.md) uses the defined constant. For $`k=2`$ it gives the coefficient $`3^{2/3}/2`$ multiplying $`(h^2/\log h)^{1/3}`$.

[Bienvenu, Girard and Lê, Section 1.1](https://ems.press/content/serial-article-files/37164?nt=1#page=3) also record the question of existence of a leading constant for orders bounded above. Their version permits the size bound as a separate variant. Hegarty's Theorem 1.1 fixes order and grows the size, while his Theorem 1.2 gives bounds in the regime of interest. The case of singletons was already resolved by [Plagne](https://www.math.chalmers.se/~hegarty/ess_jun04_2010.pdf#page=2). Our new assertion concerns all fixed $`k\ge2`$.

## Overlaps and exact orders

The proof at (4.3)–(4.6) of Hegarty discusses the cost of representing simultaneous residue targets. When sets meet, a term can help on two coordinates and counting all its incidences as separate terms needs justification. Here is a small illustration. Take the positive multiples of 15 and the three extra elements $`1,5,12`$. The essential sets $`\{1,5\}`$ and $`\{1,12\}`$ correspond to primes three and five. The residues one modulo three and three modulo five each require the local maximum number of terms, one and two respectively. Yet $`1+12=13`$ gives them together in two terms. This example concerns the counting step. It does not refute the asymptotic upper bound. The [union-size argument](proof.md#how-many-sets-can-overlap) proves that the entire overlapping part is smaller than the main term by a power.

For the lower bound we do not need to express every large integer as a sum of **minimum** diameters. Extra essential sets are allowed, and a further prime with a possibly nonminimal generating list supplies the entire remaining diameter. There is a separate extra summand for the infinite class of multiples. These two uses of available terms ensure the exact order.

## Dependencies and self-review

* The kernel lattice identity is the unit-cost form of the correspondence in [Marklof and Strömbergsson](https://arxiv.org/abs/1103.3152v2). [Shapira and Zuck](https://arxiv.org/abs/1607.05022) give the fixed-modulus distributional input for qualitative approximation. We make no claim of priority for the qualitative cyclic limit as a consequence of these results.
* The [power saving](diameter.md#effective-approximation-by-cyclic-kernels) uses [El-Baz, Lee and Strömbergsson, arXiv:2212.07408v2, Section 4](https://arxiv.org/pdf/2212.07408v2#page=10). The operator uses row lattices with the single last diagonal entry $`N`$ before normalization. This gives a cyclic quotient. We use their equation (4.9) in the proof of Proposition 4.2, which applies to square-integrable functions. The pointwise bound (4.8) has smoothness conditions. The small-neighborhood argument integrates over a second neighborhood to work with (4.9).
* The [inversion](expansion.md) uses [Cipolla's expansion](https://cs.uwaterloo.ca/journals/JIS/VOL22/Axler/axler17.pdf#page=1) for the prime sequence. The scale of the error in the count is smaller than the first logarithmic correction. In converting this to (1.9) one must use $`\log V_k(h)\sim k\log h/(k+1)`$.
* In the upper bound the prime is chosen from the gcd after deleting the entire set. Different elements in one essential set may have the same nonzero residue. The disjoint-set argument first removes small primes, then augments smaller residue lists if needed. The lower examples have exactly $`k`$ distinct representatives for each designated prime.

## Bounded novelty check on 12 December 2026

The sharp integer count, the overlap estimate and the application of the effective Hecke bound were developed by OpenAI Codex for Cinna Davis in [issue 1790](https://github.com/1337isnot1337/solved-conjectures/issues/1790). The prime construction follows the approach in Hegarty, with a separate coordinate for the leftover budget.

I compared the author PDF and v1, checked [the final chapter's (1.9)](https://doi.org/10.1007/978-0-387-68361-4_11), and read the journal discussion of Bienvenu, Girard and Lê, the literature on directed circulants, the ordinary and modular postage stamp problems and simplex coverings, and searched for the conjecture by number, identifiers and equivalent descriptions. Semantic Scholar returned three citing records for the chapter. These concerned the later semigroup framework, the genus of numerical semigroups and bounds for regular deletions. OpenAlex metadata was accessible, while the citing query was rate limited.

I checked both catalogues through main `8b9b4119d` and research `51a6571d9`, open and closed issues and PRs, DataCite, arXiv, GitHub, Hexagon, Palomar, Omega, Principia, formal-conjectures, Mathlib, Open Math Agents, Justin Sun, Lee Marshall's catalogue, OpenAI's index and related problem and discussion indexes. Some scans used cached repositories or file lists, including 451 Principia files, 2,021 formal-conjectures files and 2,902 Omega problem records. Social and forward citation coverage are incomplete. The projects on [interval coverage](https://github.com/1337isnot1337/solved-conjectures/issues/1642), [regular deletions](https://github.com/1337isnot1337/solved-conjectures/issues/1395) and [typical orders](https://github.com/1337isnot1337/solved-conjectures/issues/1719) have distinct targets. I found no prior solution of the fixed-size essential-subset conjecture in this bounded search.

## Monoid extension

The [generalization](monoids.md) uses the earlier [criterion for finite deletions on faces](https://github.com/1337isnot1337/solved-conjectures/blob/60eb7ed9cfe0623b172b1989af22d3e01f6cbbeb/research/grekos-group-orders/faces.md) in issue 1719. The [semigroup paper, Theorem 2](https://ems.press/content/serial-article-files/37164?nt=1#page=4) gives upper bounds on essential sets uniform in the group. We obtain sharp asymptotics in the finitely generated setting. The searches above included finite rank, integer lattices, orthants and monoids. I found no matching leading constants.

At a single prime, arbitrary character supports need not be independent. We charge only basis characters in the product bound and check separately why a full-size support isolated among these would be isolated among all the original supports as well. In the lower examples the quotient has at most the free rank many independent coordinates per prime. The torsion part may be sent to zero. When the unit group is finite, essential sets on different minimal infinite faces avoid their intersection.

## Arbitrary groups

The [uniform estimate](universal.md) uses the same maximum over order **at most** $`h`$ as [Bienvenu, Girard and Lê, Theorems 2 and 3](https://ems.press/content/serial-article-files/37164?nt=1#page=4). We use their finite-quotient viewpoint. Their upper bound at fixed order loses a power of a logarithm, and their binary lower example uses a single block at a time. Our first construction couples the block kernels so that a choice in every block yields a single minimal support. The other uses all transversals at once. The cited estimates, searches for essential sets in groups, character supports, semigroup versions and subsequent work gave no matching joint theorem in our bounded check. We neither improve their universal inequality at order two nor assert growth for divisible groups.

The proof counts positions in a list. In the quotient, several different terms of the infinite basis can have the same image. Counting only distinct images in the support sizes would give an incorrect argument. The upper bounds use one character per support, without supposing these characters linearly independent.

## The separate interval question

The [last paragraph of Section 5](https://arxiv.org/pdf/0807.0463v1#page=14) asks about an interval beginning at the minimum order, for a fixed cardinality in a group of **prime** order. [Dukes, Hegarty and Herke](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v17i1r79/pdf/) treat attainable orders with varying cardinality. Hegarty's own interval in Theorem 4.4 is higher up. The [strong-to-weak ratio](https://github.com/1337isnot1337/solved-conjectures/issues/1426) is a different extremum.

I extended the literature and repository checks through main `8b9b4119d` and research `85f1f7678` to include prime cyclic groups, possible orders, three-element bases, directed circulants, diameter spectra, tight double-loop networks and L-shaped diagrams. I checked the [classical minimum-delay constructions](https://www.sciencedirect.com/science/article/pii/0012365X87901233), [algorithms for realizing diagrams](https://ir.lib.nycu.edu.tw/bitstream/11536/28522/1/000176276200005.pdf#page=2) and [optimality with non-unit steps](https://www.kurims.kyoto-u.ac.jp/EMIS/journals/EJC/Volume_10/PDF/v10i1r2.pdf). Some venue searches were incomplete, including one Hexagon query returning an error. The L-shaped description and lower bound on the diameter are classical. I found no earlier proof of the asserted growing gap **above an attained minimum along primes**. No claim to a first sector estimate in isolation or to an answer for every higher dimension.

For the [gap](gaps.md), I checked both sides of the diameter calculation. For the lower example the quotient must be cyclic and both individual steps nonzero and distinct. For the exclusion, every diagram, including a possible rectangle, must satisfy the norm test. The sieve uses just a necessary condition and counts every shift parameter. Its exceptional prime factors are averaged using a convergent product.

For the [sector estimate](sector.md), I checked the norm sign, the two archimedean parameters and the possible exceptional character in the zero-free region. The angular second moment groups rational multiples, since otherwise different ideals can have zero angular separation. The density estimate uses only polylogarithmic heights. A direct application of the joint height and frequency estimate in [Khale et al., Theorem 2.6](https://arxiv.org/pdf/2008.09677v3#page=10) would have exponent five in this field, too large for the stated width. The critical-line input is [Michel and Venkatesh, Theorem 1.1 for the multiplicative group](https://www.numdam.org/item/10.1007/s10240-010-0025-8.pdf#page=2), including the archimedean twist. Its positive saving gives the strict exponent below four. The weighted count uses a function of positive integral nonpositive off the desired interval, so no uniform assertion in a short radial range is required.

## The higher interval

The [other interval question](https://www.math.chalmers.se/~hegarty/ess_jun04_2010.pdf#page=14) concerns the constant in Theorem 4.4 with $`k`$ fixed. The venue and cyclic-order searches above included this source and the fixed-size problem, with further searches by the theorem number, interval length and the formulation using diameters. The source gives a positive constant. I found no earlier proof that the constant may tend to infinity. I do not assert uniformity for growing $`k`$.

The [proof](intervals.md) invokes [Einsiedler, Lindenstrauss, Michel and Venkatesh, Theorem 2.3](https://arxiv.org/pdf/1109.0413v1#page=15) for positive nonsquare discriminants. The text immediately after that theorem gives the deduction for points on the form surface. In the negative case [Duke's fundamental-discriminant result](https://math.ucla.edu/~wdduke/preprints/modud.pdf#page=3) and the same Hecke operator argument used for diameters suffice. The argument allows imprimitive forms. In the construction for larger bases the [derivative estimate](https://arxiv.org/pdf/1601.04493v3#page=1) only enters with derivative order at least three. A carry inequality is needed because a shortest path in the quotient could otherwise use an integer above the first full residue interval.

## Reproducible finite checks

Run `python3 -I -B check.py`. The [script](check.py) checked the overlap example, minimized diameters over all eligible lists in the first three designated prime coordinates, and checked all distances in twelve joint quotients. It also removed each designated set and restored each of its members separately.

| Size | Designated primes | Exact orders from the construction | Sizes of the corresponding quotients |
| --- | --- | --- | --- |
| 2 | 3, 5, 7 | 7 through 12 | 105, 1,365, 1,365, 1,365, 1,995, 3,045 |
| 3 | 5, 7, 11 | 8 through 13 | 385, 5,005, 5,005, 5,005, 7,315, 11,165 |

Over the plane modulo three, the script also enumerated every subset of the eight nonzero vectors and all distinct supports of nonzero linear forms on it. It checked 4,806 choices of a family with no isolated support and a pair spanning its characters, verifying both the union and the saving in size.

The two binary constructions were checked at small parameters by computing all reached cosets, deleting each indicated support and restoring one position at a time. The check includes an extra lift of a repeated column.

Run `python3 -I -B check_diameters.py` for the [diameter tests](check_diameters.py). Normalizing a three-set to $`\{0,1,r\}`$ by translation and scaling covers all prime-modulus possibilities. The script checked the norm condition for the orders of all 1,010 normalized lists for primes below 100. For primes 107 and 587 it computed the full spectra, with first two orders 16 and 18, and 40 and 42 respectively. The constructed second steps 6,834 modulo 13,463 and 1,796 modulo 1,072,811 give diameters 199 and 1,792 by breadth-first search. Direct norm tests exclude the next two and three orders respectively in these larger examples.

The same script checks the interval constructions by breadth-first search. It tested 369 diagrams of negative discriminant and 81 of positive discriminant, followed by 257 radix and prime combinations with three nonzero steps and 791 with four. The tests address exact orders after reduction. The equidistribution results and limits rely on the arguments in the proof.

All finite checks passed. They check the finite models. The lifting, asymptotics, analytic inputs and infinite assertions are justified by the written argument. There is no independent review. A partial [Lean formalization](FORMALIZATION.md) was added later.
