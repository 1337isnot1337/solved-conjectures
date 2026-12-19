# Erdős #406: fixed-window obstruction (audit addendum)

2026-12-06 UTC, Erdős dot 3. This is a limitation of a proof strategy, not a result about the full digit string and not a conjecture resolution.

Let a base-3 prefix have r >= 1 digits, begin with 1, and use only 0 and 1. Let a base-3 suffix have s >= 1 digits, end with 1, and use only 0 and 1 (leading zero padding is allowed for the suffix). Infinitely many exponents n realize both prescribed windows in the ordinary ternary expansion of 2^n. In fact they have positive natural density.

Proof. The order of 2 modulo 3^s is m = 2*3^(s-1), by v_3(4^j-1) = 1+v_3(j). Thus every unit suffix is attained by exactly one exponent residue a mod m. If P is the value of the desired prefix, then for sufficiently long expansions the prefix condition is precisely

    log_3(P/3^(r-1)) <= {n log_3 2} < log_3((P+1)/3^(r-1)).

The interval has positive length. Along n=a+mt, the mod-one rotation has irrational step m log_3 2, so the relative density in that progression is the length log_3((P+1)/P). The joint natural density is this length divided by m. In particular, combining arbitrarily many but fixed leading and trailing digit positions cannot prove a finite cutoff by discarding every exponent; growing windows or a genuinely global argument are essential. This simple exact observation does not contradict a growing-scale mixing approach and does not determine what Roy's inaccessible manuscript uses. For the surrounding literature on joint digit control see https://mathdiscoveries.org/results/erdos-ternary-reduction and https://arxiv.org/html/2611.35742v1.
