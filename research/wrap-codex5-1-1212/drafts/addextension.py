from pathlib import Path
import os
d = Path(os.environ['d'])
p = Path('research/erdos-primitive-sequence')
s=(d/'translated.md').read_text()
s=s.replace("Otherwise there are examples","If (1) is false, there are examples").replace("the sum over $`k=1`$ of $`(\\log_2 p)/p`$ lies in a multiplicative interval of ratio at most $`2^{U+L}`$ and is","the primes contributing with $`k=1`$ lie in a multiplicative interval of ratio at most $`2^{U+L}`$, so the sum of $`(\\log_2 p)/p`$ is")
s=s.replace("Some single primitive set has","There exist a primitive set $`A`$ and a constant $`\\delta>0`$ such that there are").replace("large $`H`$, for some fixed $`\\delta>0`$.","large $`H`$.")
s=s.replace("For the proof put", "For the proof put").replace("giving the Lyapunov central limit theorem","so the Lyapunov central limit theorem applies")
(p/'intervals.md').write_text(s)
(p/'check_intervals.py').write_text((d/'check_intervals.py').read_text())
a=p/'README.md'
s=a.read_text()
assert '## Frequency without prescribed locations' not in s
s=s.replace('## A sharp counting test',r'''## Frequency without prescribed locations

For arbitrary primitive $`A`$ and fixed $`\delta>0`$, the [interval theorem](intervals.md) bounds the number of exponents $`m`$ with $`A(2^m)\ge\delta 2^m`$ in **every** interval of $`H`$ consecutive exponents by

```math
 H\exp\big(-c_\delta\sqrt{\log H}\,\log\log H\big)
```

for all large $`H`$. A matching construction gives every positive leading coefficient in the logarithmic deficit for a selected set of peaks, even counting from the origin. This characterizes all eventual lower bounds on the number of peaks. No spacing condition is needed. The [finite checks](check_intervals.py) cover sliding intervals, multiplier collisions and the weighted divisor expansion.

## A sharp counting test''')
a.write_text(s)
a=p/'REVIEW.md'
s=a.read_text()
s+=r'''
## Unrestricted frequency

The [interval theorem](intervals.md) takes a different quantifier from the counting test. It determines how many peaks are possible when the locations can be chosen. It also bounds the count uniformly over translations, without knowing the gaps. The construction attains the stated asymptotic for a designated set of peaks. There may be additional qualifying exponents.

The same source and duplicate search was extended to the short-interval bound in Erdős–Sárközy–Szemerédi, the [survey on primitive and cross-primitive sequences](https://www.math.uni-bielefeld.de/ahlswede/homepage/public/116.pdf), [McNew's gap result](https://arxiv.org/abs/1809.08355) and [Ford's divisor interval theorem](https://arxiv.org/abs/math/0401223). Ford's estimate concerns the frequency of having at least one divisor in a given interval. It can be used for the cost of an earlier group. McNew treats gaps between integers in the primitive set itself. The harmonic-sum bound gives the weaker order recorded in the introduction of the new proof. The search found no prior matching estimate for counts of positive-density cutoffs. The same limits on priority checking apply.

* In the upper bound the selected maximal density is over all translated windows. The endpoint of the maximizing interval can be arbitrarily large. Its position does not enter (3). Both the row and column bounds and near-full total mass are needed to compare the two marginals.
* For each terminal prime the allowable difference has width less than one only because the multiplicative width was fixed with $`\xi<1/2`$. The prime number theorem is applied at that fixed width before passing to the limit. All small bands lie below all terminal bands. The diagonal and the first different band are bounded separately, with the mismatched gcd factor removed before relaxing its constraint.
* In the lower bound the number of parts for the narrow strip remains fixed as the cutoff grows. The transfer counts the odd integers in an upper half interval and needs both Bonferroni bounds. The cost of deleting the multiples for a whole earlier group is charged only once. The large-prime count in (12) uses multiplicity. The prime-power expansion in (13) includes every repeated factor.

Run `python3 check_intervals.py` with assertions enabled. The exact checks cover 3,550 sliding-window identities, 324 multiplier pairs covering every match pattern in three bands, and 36 weighted prime-power expansions. They do not certify the asymptotic assertions. This extension has the same self-review status as the other results.
'''
a.write_text(s)
