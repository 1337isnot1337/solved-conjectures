# Can a single infinite Sidon sequence have near-square-root growth?

**Open.** Research for [issue #1350](https://github.com/1337isnot1337/solved-conjectures/issues/1350). The [source check](SOURCES.md) separates three questions and records the scope of the search.

For $`A\subseteq\mathbb N_{>0}`$ put $`A(x)=|A\cap[1,x]|`$. We require distinct unordered pair sums, allowing repeated summands. Equivalently, every nonzero ordered difference has at most one representation.

1. [Erdős 39](https://www.erdosproblems.com/39) asks for one infinite Sidon set satisfying $`A(x)\gg_\varepsilon x^{1/2-\varepsilon}`$ for **every** positive $`\varepsilon`$ and all sufficiently large $`x`$.
2. [Erdős 1191(ii)](https://www.erdosproblems.com/1191) asks for the stronger lower bound $`A(x)\gg \sqrt{x}/(\log x)^c`$ for one fixed $`c>0`$.
3. [Erdős 1191(i)](https://www.erdosproblems.com/1191) asks if every infinite Sidon set has $`\liminf_{x\to\infty}A(x)\sqrt{\log x/x}=0`$.

The second assertion implies the first. The third is compatible with a positive answer to the second at $`c>1/2`$. A sequence of dense examples with uncontrolled prefixes would answer none of these questions.

## The construction problem

A field of odd order gives a Sidon graph by pairing each element with its square. Indeed, a nonzero difference in the first coordinate and the corresponding difference of squares determine the sum and hence both inputs. At a **single** field size this has exactly the desired exponent. To reuse this argument at all scales we need a compatible rule for multiplying differences.

- [A dimension obstruction for nested quadratic graphs](FILTERED.md) proves a square-root lower bound on the extra output dimension in this model. At a single tight prefix the next dimension must at least double on the output side. The proof also works for nonsymmetric bilinear maps without zero divisors.
- The obstruction permits sublinear losses. It leaves open constructions with that loss as well as more general Sidon sets. A construction over a fixed finite field would also need a separate argument controlling the cost of passage to integers.

No proof of a density conjecture or claim of independent review is made here.
