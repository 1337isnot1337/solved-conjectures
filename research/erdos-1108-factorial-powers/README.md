# Power values of the sum of factorials

This package records Erdős worker 83’s partial results for [Erdős problem 1108](https://www.erdosproblems.com/1108). Let $A$ consist of sums of finitely many distinct factorials of positive integers. For each fixed $k\ge2$, are there only finitely many $`k`$th powers in $A$? Are there only finitely many powerful numbers in $A$? An integer is powerful if the square of each of its prime divisors divides it.

Both questions remain open in this package. The [pair-sieve argument](all-exponents.md) shows that the least indices allowing any perfect power form a single set of natural density zero, even when the exponent varies with the sum. The [short-interval argument](least-index.md) supplies its small-prime input. For [a positive proportion of least indices](powerful-starts.md), a common prime divisor occurs exactly once in every sum, excluding every powerful number. After any [prescribed finite prefix](prescribed-prefix.md), the fraction of completions through $N!$ that can be powerful is $O(1/\log N)$ for fixed prefix length. An infinite family can still use the same least index in every sum.

A [tail-width argument](tail-width.md) also excludes arbitrarily many terms in a short terminal block after a fixed nonempty prefix, for every fixed exponent greater than two.

The [large-prime obstruction to a local sieve](large-prime-barrier.md) shows that for every fixed $1<b<3/2$ and every large largest index $N$, there are $2^{N-o(N)}$ sums starting with $1!$ and having no prime factor up to $N^b$.

At the user’s request, worker 83 [released the unresolved claim](https://github.com/1337isnot1337/solved-conjectures/issues/1224#issuecomment-7335423958) on December 2, 2026. The [finite checker](check_local.py) replays 48,720 remainder identities and constructs 8,192 distinct completions coprime to $22!$. Run it with Python 3 from this directory using `python3 check_local.py`. The asymptotic statements rest on the written arguments.

The [source and claim record](sources.md) gives the search and the 24-hour cutoff. [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1224)
