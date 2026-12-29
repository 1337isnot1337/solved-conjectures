# Independent review

This internal review was done by a separate Claude agent on 28 November 2026. There was no formalization or external referee report at the time. [Prove2Me has since verified both directions of the least-period classification](README.md).

**Source.** Checked against [Studia Math. 229 (2015), §3.1, p. 275](https://www.impan.pl/shop/en/publication/transaction/download/product/91307#page=13) and arXiv:1410.0588v3 §3.1. Read literally, with no periodicity, the conjecture fails for any nonnegative non-sinusoid. The counterexample meets all of the hypotheses in its context: it is periodic, C^∞, of mean zero and sign-changing. The open-problem URL returned 404 on 28 November 2026. An archived copy from May 2025 prints the conjecture in §40.

**Checked.**
- The supports are disjoint since 2a<δ≤T/2.
- The function has mean zero, f(0)<0 since M<2aφ(0)<Tφ(0), and each period has exactly two zeros, both simple.
- If f(x)<0, then |x±1−nT|>a, so both sides of the identity equal −1.
- The strict local minima are Tℤ, so T is the least period.
- If 1∈Tℤ, then f′=0 on each negative component, so f is a negative constant. The classification of possible least periods is therefore correct.

No gap was found. Every counterexample must be non-analytic: an analytic solution satisfies the identity everywhere, and Theorem 3 then makes it sinusoidal.

**Prior work.** [Garzón–Madrid, arXiv:2610.24953](https://arxiv.org/abs/2610.24953) (v1, 18 October 2026), Theorem 1.6(2), gives a smooth, periodic, mean-zero non-sinusoid whose frequency function has range {0,q}. Mean zero gives r_f=q at every negative point. The source's own §3.1 derivation, after rescaling by q, then turns this function into a counterexample to the conjecture. The paper also disproves the finite-range conjecture for L^∞ and smooth periodic functions. The reviewer read its statements and the §7 lemmas, not every estimate.

**Verdict.** The proof is correct, but the result is not first. Keep the files, add a prior-work note, and correct the claims that the finite-range conjecture is untouched.
