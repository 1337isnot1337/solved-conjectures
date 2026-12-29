# Quantum Laurent positivity for skew-symmetrizable cluster algebras

[Issue 3042](https://github.com/1337isnot1337/solved-conjectures/issues/3042) tracks [ProofAtlas 394 in the 23 December 2026 edition](https://www.proofatlas.ai/open-problems/#problem.positivity-of-quantum-cluster-characters-and-canonical-bases). These are partial results. The general conjecture remains open.

For any integral compatible quantum seed, expand a cluster monomial in the normalized Laurent basis of any other seed. Must each coefficient lie in $\mathbb N[v^{\pm1}]$, where $v=q^{1/2}$? This is the quantum version of the classical question. See [Berenstein and Zelevinsky, §§3–5](https://doi.org/10.1016/j.aim.2004.08.003) for the definitions and [Davison, §1.1](https://arxiv.org/abs/1601.07918) for the positivity question and the scope of the skew-symmetric theorem.

**Cases already treated, checked 29 December 2026.** With integral compatible quantizations and invertible frozen variables, Qiyue Tang reports quantum Laurent positivity for [mutation-acyclic skew-symmetrizable seeds](https://hexagonmath.org/pdf/2609.00124v4#page=1) and [rank three](https://arxiv.org/abs/2609.30387v1). [Junyuan Huang](https://hexagonmath.org/pdf/2612.10535v4#page=1) gives another proof in the mutation-acyclic case using strongly positive bases. Tang’s [first](https://hexagonmath.org/pdf/2611.00239v3#page=1) and [second](https://hexagonmath.org/pdf/2611.00279v3#page=1) alternative proofs concern the skew-symmetric case.

**Bases and coefficients.** [Tang’s finite quantum theta functions](https://hexagonmath.org/pdf/2610.00201v4#page=1) and [Jiarui Fei’s global basis](https://hexagonmath.org/pdf/2612.07794v2#page=1) come with their own hypotheses. Fei’s positivity result concerns structure constants for skew-symmetric seeds admitting a reddening sequence. [Tang’s examples without strongly positive bases](https://hexagonmath.org/pdf/2612.05008v2#page=1) show why one must distinguish existence of such a basis from nonnegativity of Laurent coefficients of individual cluster monomials.

## What the reductions give

The [common divisor theorem](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/quantum-laurent-positivity/large-pairings.md) covers all cluster monomials in every seed when the compatibility integers, up to a common scaling, are contained in $`\{1,2,6\}`$ or $`\{1,3,6\}`$ and the normalized exchange pairings have a sufficiently large common divisor. It uses the geometric and scattering inputs specified there. The theorem includes mutation-cyclic examples of rank four with the divisor prime to six.

- [Repeated mutations](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/quantum-laurent-positivity/returns.md). Positivity for an inside word in the smaller rank implies positivity after surrounding it by two mutations at the same unused label. Together with disjoint concatenation this proves positivity for any number of nested pairs without interlacing.
- [Coefficients near an extreme exponent](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/quantum-laurent-positivity/slices.md). A monomial substitution identifies a specified number of entire coefficient layers. The number is the absolute exchange entry between two directions. This also handles interlacing words $i k U i k$ when the final coupling vanishes or is at least the starting coupling and the intervening path is positive with the two labels frozen.
- [One step past a return](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/quantum-laurent-positivity/peeling.md). The word $i U i k$ with $U$ avoiding $i$ and $k\ne i$ is positive provided $U$ and $Uk$ are positive after the first mutation with $i$ frozen. This removes the exchange-entry comparison in the previous example. The proof separates two positive sums on a chain of five seeds before transferring the extreme layers.
- [Two simultaneous pole conditions](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/quantum-laurent-positivity/two-poles.md). Starting at a middle seed, assume positivity at both single mutations. A pole bound in either direction then gives positivity in both orders of the two mutations. The argument passes from degree zero to all positive degrees by induction on the largest possible exponent.

In a shortest failure ending in two noncommuting directions $i,k$, the starting variable exhibiting a negative coefficient must already have poles at both labels before those last two steps. Their orders must strictly exceed $|b_{ik}|$ at $i$ and $|b_{ki}|$ at $k$. The proofs leave open the case of two larger poles.

## An arithmetic case for all words

The [criterion on the compatibility integers](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/quantum-laurent-positivity/widths.md) combines the prime-power theorem in Mıhcı's December manuscript with the accompanying folding argument. It applies when the least common multiple of the compatibility integers, divided by its gcd with all entries of $DB$, is one or a prime power. For example, when $D=\mathop{\mathrm{diag}}(2,2,3,3)$, it suffices that $b_{34}$ be even or $b_{12}$ be divisible by three. This implication depends on the external prime-power theorem, which has not been independently verified here.

## A rank-two remainder

The [imaginary component](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/quantum-laurent-positivity/imaginary.md) in Section 16 of Mıhcı's manuscript lies outside the span of all cluster monomials along the chain. The proof identifies its coefficient-free image in the quantum greedy basis. Nevertheless the component is positive in every seed of the chain if one uses Tang's mutation-acyclic positivity theorem. The construction also treats denominators $(r,s)$ with $r\mid b$ and $s\mid c$ in the rank-two pattern with parameters $b,c$. It isolates a single coset of the full columns in an acyclic rank-three example.

## A coefficient layer on long paths

With principal coefficients at the starting seed, expand its variable at label $j$. The [layer of frozen degree one](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/quantum-laurent-positivity/first-layer.md) in direction $j$ is positive whenever the active $c$-vectors with zero $j$-th entry are all collinear. The proof uses classical positivity, two support constraints and a degree bound for exact division by a quantum binomial string.

## Squarefree frozen degrees

With principal coefficients at the starting seed, [a tree calculation](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/quantum-laurent-positivity/squarefree.md) gives positivity of every squarefree coefficient of every cluster monomial when the compatibility integers form a chain under divisibility. For example, $1,2,6,30$ may all occur together. A local condition on the support and a finite matching test also cover some incomparable integers. The proof uses the classical cluster chambers and identifies their squarefree changes with quantum mutation directly.

## Repeated exponents for divisors of six

With principal coefficients at the expansion seed, [a different argument](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/quantum-laurent-positivity/six.md) keeps certain alphabets together when two walls cross. It gives four explicit lower bounds, one of which any negative coefficient would have to meet, if the compatibility integers divide six. For entries 1 and 6 alone this gives positivity through total degree 21 and in two unbounded regions. This result assumes the two-alphabet theorem and the scattering and transport results specified in the note.

The [quiver calculation with three sinks](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/quantum-laurent-positivity/three-sinks.md) raises the bound for 1 and 6 to total degree 36. It also covers every coefficient with first degree at most 28 or sixth degree at most 7, counting the total for each compatibility integer. It uses the description of the two-alphabet coefficients by permutation representations on the cohomology of quiver moduli. In this calculation the two vertex counts are coprime.

Four more steps give a bound of **46** for total degree when only 1 and 6 occur. More precisely a negative coefficient would need at least 37 in the width-one directions and at least 10 in the width-six directions. The local calculations concern the two alphabets of lengths two and three, taken with their own multiplicities.

* [Current algebra operators](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/quantum-laurent-positivity/currents.md) compare two Specht multiplicities in any graded quotient of a polynomial ring with the indicated permutation action. This handles coprime counts if at least one input has type zero.
* [The diagonal class in a monomial quotient](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/quantum-laurent-positivity/diagonal.md) pairs only monomials that saturate all the stability bounds. This supplies missing Schur terms in an adjacent degree even with both sign twists.
* [Two sinks at width three](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/quantum-laurent-positivity/two-sinks.md) uses hard Lefschetz and changes one exponent in a monomial orbit. Together the coprime results give the bound 44.
* [Two sinks at equal slopes](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/quantum-laurent-positivity/equal-slopes.md) removes the coprimality restriction for that side. The proof constructs a polynomial quotient with the intersection cohomology character. It assumes the semistable stack decomposition of Section 5 of Mıhcı's manuscript, including the action interchanging equal blocks. This gives the bound 46.

## A quotient for arbitrary vertex counts

The [cyclic resolution](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/quantum-laurent-positivity/cyclic-quotient.md) constructs a graded polynomial quotient for all positive source and sink counts. It uses a primitive root of unity of order their greatest common divisor. The sign in the cyclic relation cancels the sign for interchanging equal blocks in the stack character. With that character formula as input this gives the intersection cohomology character, extending the type-zero argument above to all multiplicities.

The [companion algebraic proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/quantum-laurent-positivity/shuffle.md) of Tang’s two-alphabet formula uses the exactness part of the cyclic argument and a filtration of a polynomial ring. It obtains the Schur coefficients directly from the quotient without assuming the stack character formula. The comparisons using hard Lefschetz still use the geometric input.

For three sinks there is also a [direct calculation of the relations](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/quantum-laurent-positivity/three-blocks.md). The [calculation on monomial orbits](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/quantum-laurent-positivity/three-buckets.md) covers both sign twists even at equal slopes. Together these arguments leave a specific obstacle to the local rule at widths two and three. Both inputs have type one, with at least four copies of the alphabet of length two and at least six copies of the alphabet of length three.

The [hook-length comparison](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/quantum-laurent-positivity/hooks.md) gives positivity in this remaining local case for every sufficiently large number of arrows per pair, at each fixed pair of vertex counts. The current operators leave a quotient controlled by symmetric polynomials on two sets of variables. A neighboring representation occurs with a known multiplicity in low degrees. Its contribution there bounds the quotient in all degrees once a finite inequality holds. The threshold depends on the two counts.

The [extension of the comparison](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/quantum-laurent-positivity/hook-extension.md) gives an explicit cutoff, a bound after the first relation enters, and two reflections that reduce some larger pairs to smaller ones. The comparison can be inconclusive at small arrow counts.

For [three pairs of vertex counts](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/quantum-laurent-positivity/small-hooks.md) the comparison works for every positive number of arrows. This raises the conditional bound for 1 and 6 to **total frozen degree 58**. A negative coefficient would need at least 49 in the width-one directions and at least 10 in the width-six directions.

The [marked vertex proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/quantum-laurent-positivity/regular.md) removes the geometric assumptions from the large-arrow conclusion at fixed counts. It compares traces at all permutations to the dimension in the middle degrees. Its estimate does not supply the explicit cutoff in the preceding calculation.

The [one-sided estimate](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/quantum-laurent-positivity/one-side.md) allows one multiplicity to vary without bound. With the geometric inputs, fixing either multiplicity leaves at most finitely many exceptional pairs of the other multiplicity and the number of arrows. The [linear estimate](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/quantum-laurent-positivity/uniform.md) allows both to vary. It suffices that the number of arrows be at least an absolute constant times the smaller multiplicity. Neither proof gives a numerical constant.

The [absolute threshold](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/quantum-laurent-positivity/absolute.md) removes even the dependence on the smaller multiplicity. Alternation within each selected part of a cut bounds how much of the cut product can occur at the lowest exponents. This gives simultaneous freedom in five partitions in the lower degrees. At larger degrees a prefix count on one side and a fixed Specht polynomial on the other suffice.

For two arbitrary distinct primes $`p,q`$, an [interval decomposition and coefficient estimate](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/quantum-laurent-positivity/two-primes.md) use Hall's theorem on steps of lengths $`p,q`$. With compatibility integers 1 and $`pq`$ this proves nonnegativity through degree $`2(pq+p+q)-1`$, assuming the scattering and two-alphabet inputs. The preceding results give a stronger bound for six.

## Through total frozen degree 100

For compatibility integers 1 and 6, or a common positive scaling of them, the [finite comparison](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/quantum-laurent-positivity/hundred.md) gives **nonnegative Laurent coefficients through total frozen degree 100** under the stated transport, character, duality and numerical hard Lefschetz inputs. This bound applies in every rank, without a bound on the mutation path or a common divisor condition on the pairings. The degree refers to the increase of the principal frozen exponents from the leading term at the expansion seed.

The two intermediate single letters that can invalidate the local sorting rule must cost at least 46 and 55 respectively. There are 28 triples of two multiplicities and one width below those cutoffs after the earlier boundary cases. The hook inequality handles the infinite tails in the arrow count. Of 1,093 cases below those thresholds, reflection and the other inequalities leave 15 distinct reduced cases for exact coefficient calculations. All 15 passed.

To reproduce, put [hn.py](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/quantum-laurent-positivity/hn.py) and [hundred.py](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/quantum-laurent-positivity/hundred.py) in the same directory. Run the following there with assertions enabled.

```sh
python3 -B hn.py > hn.log
python3 -B hundred.py > hundred.log
sha256sum hn.log hundred.log
```

On 27 December 2026 the first command compared the full and truncated calculations in 30 cases. It produced identical output with Python integers and with GMP integers. The second command used Python 3.12.3 with the optional gmpy2 2.2.1 acceleration. The SHA-256 hashes of the two outputs in the displayed order were

```text
057a0c8f48365ddfe5efa249c376bb741145591aa2cc82e5ecf1f09b800ceea3
86a428e77b2671ff1ad61abf2e45662bb75895af7bbe6819f695032a34281ddc
```

## Ordered copies and a quadratic shift

The [ordered projection](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/quantum-laurent-positivity/ordered-copies.md) allows different entries within a block of copies. Each compatibility integer stays unchanged. A quadratic shift of the Laurent coefficients concatenates quantum binomial strings of varying lengths. This transfers positivity from sufficiently large finite lifts provided the blocks incident to each mutation pass a sign test. The last section shows why choosing all arrows to decrease the copy number can fail.

## Scope of the checks

OpenAI Codex derived these reductions for Cinna Davis's project. Independent Codex sessions checked the written arguments on 27 December 2026. None found a blocking error. These checks concern the implications in the notes. They do not certify novelty or settle general positivity. No Lean verification is claimed.

| Note | Scope of the independent reading | SHA-256 of the reviewed text |
| --- | --- | --- |
| Repeated mutations | Signed matrix mutation, injectivity of the leading substitution, order of the quantum factors and disjoint concatenation | `f4bfa762600df2333b22aad57b0f0e530bdf92f476b9b469d28be7cf704c547f` |
| Coefficient layers | Strict cutoff, negative powers, monomial isomorphism after exchange and interlacing corollary | `3a6e7dc338ec856f57863fd315cb02beba41c00b7e48a54403a1b69a261564fc` |
| One further step | Degree reversal, removal of positive sums, the resulting bound and shorter frozen paths, taking the two preceding notes as inputs | `c84165ceade3c8e382495d16c82592e2dc03205c5971a94634358f313dc25fd7` |
| Two pole conditions | Degree-zero comparison including the equality case, induction with negative powers, homogeneous split and minimality | `4758ea4573c4cbaeb7d7291c31adcb9cc5e392138f20ce4b7fc9e82203dcd90a` |
| Arithmetic criterion | Uniform row divisibility and its converse for the indicated method, the lift, distinguished copy and shift identities. Assumes the prime-power theorem | `07773081c20a4d802bd2710b4b03552d2a57b0aca9af24bcac43e4b68175f3d8` |
| Imaginary component | Coset transfer, acyclic realization, full column signs, greedy recurrence and exclusion from the span. Assumes Tang's theorem for positivity and the quantum greedy basis theorem for the span | `c420e654a89486848467e5d21e03c8f77ad827147c34da16e1573f5195a87009` |
| First frozen degree | Promoted matrix and opposite support, row signs, insertion and removal, exact division and classical specialization. Assumes the cited separation, sign and duality results | `15a781a4319e3c53a9c6f1e104d6f0f4f08d606feb0683967f931f804539cdd6` |
| Squarefree frozen degrees | Arrangement, signs at joints, identification with classical walls, principal grading, matching and quantum recurrence. Two readings, followed by a check of the clarifications on disjoint inputs and the principal map | `f6bb8510cbd9b192262dc5bf33ab5a985136730c3e2faccedd0785c0d2719dce` |
| Divisors of six | Two readers checked the positive quotients, regrouping, all six sorting cases, charge bounds, truncated induction and final action. The stated external inputs are assumed | `6e2f2e01a0d4e2d6c4b2592074df26e35af5f55f216a0e20609b13e486f98c7e` |
| Three sinks | Two readers checked the standard representation, comparison of multiplicities, monomial quotient, injection of orbits and revised cutoffs. Assumes the moduli formula, presentation and previous sorting result | `3b0f1ed0e69fba5c5f95c5e9f594ff6a7eabe4d4f89e29ca4834ee8714830222` |
| Ordered projection | Two readers checked the retained windows, stabilization, signed lengths, transposes and quadratic shift. Assumes the cited finite cluster formulas and sign coherence | `05a2facd4d85d5b226eb1e52e5d1b2d33fdeb83ed5459f22c8b3346e7319e9fa` |
| Current algebra | Two readers checked the polynomial quotient, the block power sums and constant action, the adjoint partition, Lefschetz comparison and local application | `ce854f5b8d871e3d62fefdb763181c0e15a6aba13f9f00eb4880f83cdbfb0f4d` |
| Diagonal | Two readers checked the projective bundle calculation, saturation, dual injection and use of distinct neighboring degrees | `c27c8d9be2d57d6a8d610da781ea5835d5de7bd5c998cfe6287c98977053c7b6` |
| Two sinks | Two readers checked the lower half by hard Lefschetz, both changes of occupancy, the two shifts and the bound 44 | `bd98bab2b5c0395e1feff00c83877ed497aaa340f5035daf21577a9e923e0ffd` |
| Equal slopes | Two readers checked the ideal and localization, block sign, multiset interchanges and the bounds, assuming the stack decomposition and preceding inputs | `d3b0af8509c309a7d22405e70753a902eb50467de48be37ec4cf29625075291d` |
| Three equal blocks | Two readers checked the tensor restrictions, two relations on the generators, localization, nilpotent lifting, degree shifts and the action on the kernel | `5b682d4de1ecde594b8c8831dc3fc89756e9d0597ff20a72242c1f09fa44da1b` |
| Occupancies for three sinks | Two readers checked the cyclic relation on exponents, the stabilizer eigenspaces, the three changes of occupancy and the preimage counts | `73b9a077f0ea5d8099b447c7d44dd5409c32737c1d67882c421801f52d62ba87` |
| Cyclic quotient | Three readers checked the chain identities and contraction, the change of basis after localization, depth and the signs in the equivariant Euler characteristic. Assumes the stated stack, cycle and Eilenberg–Zilber inputs | `3e7c01d62b464ca7694024c553b9136c1054a6fc36b4ae4879d5f65ad872668a` |
| Algebraic two-alphabet formula | Two readers checked the induction without the stack character, the slope filtration, normalizations and signs, assuming the cyclic exactness and grouping argument | `d022b7520e3bd1c1d82e190747779db3b1d2d39a0734d6919f008754e3288c53` |
| Hook-length comparison | Two readers checked the block Vandermondes, the inclusive cut threshold, the hooks at the smallest sizes and the use of neighboring degrees, assuming the character and Lefschetz inputs | `e09f3d40102397c94043434cfa1001438bb175c7683eeedba38f24ad8a66ab11` |
| Extension and reflection | Two readers checked the conjugation, parity, ten-block estimate and simplex bounds, assuming the preceding estimates and two-alphabet formula | `2061174e4d0d79b6654b98bc685fd339940f598d48cc622785ffe51af04778d3` |
| Three small pairs | Independent hand check of the cost minima, coefficients, polynomial comparisons, reflections and degree 58. A separate exact integer calculation checked the listed small coefficients | `6944d8f3a07e27e85cc81e92d6ca1f56075c9087180eca4255fe649f6c3236cb` |
| Marked vertex | Two readers checked the filtration, independent monomials, nonidentity traces, dimension ratio and low degrees, taking the algebraic formulas as inputs | `ad837466393e666b7fcdc0380a6fb460ddb18fe61f3abad4725a2df99cb59cd8` |
| One fixed multiplicity | Two readers checked the residual contribution, cut losses, monomial injection, subset count and all logarithmic comparisons under the preceding inputs | `0ec344c80ed93f332cce7b9e20a447d8b0c80bf379abb032c966e29a8d549611` |
| Linear threshold | Two readers checked the reduction, minimal sink degree projection, prefix rotation and uniform entropy estimates under the preceding inputs | `6c0e1779ff3a585ed8d64b0e2203b3b6d4fd37f2638154a03461647d8d911966` |
| Absolute threshold | Two readers checked subgroup alternation, the cut inequalities, deletion and reconstruction, the designated weight and both entropy comparisons under the preceding inputs | `ff2ecbcc9ed1d608105ba6640c0ec0deec198f90e8284e25e08efab745886553` |
| Common divisor theorem | Two readers checked closure, rescaling, compatibility and the mutation-cyclic example, assuming the earlier results, heredity and the stated reddening theorem | `63702c8ba81cb2e8b1434d419ac68f73bf58c81fd862ebcaf183b2ec4b1a7329` |
| Two primes | Two readers checked the Hall condition and reflected ideal, the two Schur factorizations and all six sorting cases under the stated inputs | `d2cd1fba6595f277658dc0fea6bae26efd050f21634b23f89fd7d8e0e51d1263` |
| Degree 100 | Two readers checked the degree reductions, slope inversion, cycle formula, integer packing and the extended cutoff, under the earlier inputs | `5f505984c75e78450c73503ead82b0d51a933c88d81fee30cc78e41f154c8527` |
| Coefficient code | The same two readers checked the recurrence, truncation, shifts, integer operations and optional GMP path | `cbb9f7773ba25c4d0119a303bfe99c4a734faee5edbb18a4c0541759b6b6401c` |
| Case enumeration | The same two readers checked the screen, reflections, bounds and final comparisons | `6255f5faec4386f514936065f03b6baac2765d10067f1cff2f24c2181d96f675` |

The note on one further step received two typesetting corrections after review. They affect the less-than sign and two inline formulas in the paragraph on negative degrees.

The arithmetic, imaginary-component and first-degree notes received typesetting changes to named operators after review. Two displays in the arithmetic note also had their line breaks moved for GitHub.

The arithmetic, imaginary-component, first-degree, divisors-of-six, ordered-projection, current algebra, diagonal, two-sink, equal-slope, three-block, occupancy, cyclic quotient and algebraic formula notes also received inline math delimiters for GitHub rendering after review. The current algebra note explicitly states that the group action respects the grading, as suggested in review. The last two notes also clarify the terminology for characters of products of symmetric groups and use GitHub-compatible symbols for less-than signs and named operators.

The [initial literature screen](https://github.com/1337isnot1337/solved-conjectures/issues/3042) distinguishes positive Laurent coefficients of cluster monomials from structure constants and general wall factors. For instance [Nakanishi's negative wall exponents](https://arxiv.org/abs/2202.01588) do not supply a counterexample to this target.
