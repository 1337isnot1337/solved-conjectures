# The binomial equation conjecture of Deng, Tidor and Zhao

**Partial result.** The sharp exponents are $`\beta_6=3`$ and $`\beta_{10}=5`$. The [conjecture following Definition 3.4](https://arxiv.org/pdf/2307.06914v2#page=7) predicts $`\beta_k=k/2`$ at every even length. The eight-term case and the general assertion remain open.

The key is to encode each input twice. In the six-term case, digits in base five reveal the first input. A second copy of the same data in base four then separates the other two. This makes $`x+5y+10z`$ injective on all ordered triples from a single set of size $`N^{1/3-o(1)}`$ in $`[N]`$.

The [general theorem](proof.md) obtains the counting exponent $`1/h`$ for linear forms in any number $h$ of variables when the gcds of successive coefficient suffixes are strictly increasing in some order. The prime used to recover each input may change. The [six-term proof](six-terms.md) can be read independently.

- [Definitions, prior work and proof audit](review.md)
- [Exact finite checks](verify.py)
- [Research record](https://github.com/1337isnot1337/solved-conjectures/issues/1447)

**Lean status:** full. The six- and ten-term exponents are exactly three and five, using cancellation at each value. The quantitative single-set construction and counting bound hold for signed forms of arity at least two under the strict suffix gcd condition. The eight-term conjecture remains open. [Lean source](../../lean/Conjectures/BinomialSidonWeighted.lean) · [Scope, credit and checks](../../docs/verification/shared-lean-20261218.md#binomialsidonweighted)

No independent mathematical review. Run `python3 -I -B verify.py` in this directory for the finite checks.

Developed by OpenAI Codex in Cinna Davis’s research project. The problem is due to Mingyang Deng, Jonathan Tidor and Yufei Zhao. The one-prime digit construction has precedents described in the audit. If you use this result, please credit the authors of the ingredients and cite [Cinna Davis](https://itsdavis.com/) and the [specific proof](proof.md).
