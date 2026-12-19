# Self-review and scope limits

**11 December 2026.** The [argument](proof.md) and [geometric input](sparse-pairs.md) are research candidates. No independent referee or theorem prover has checked the combined proof. See the [source boundary](sources.md). The claim concerns a quantitative **lower bound**, with a remaining iterated logarithm loss, and does not settle the order of any of these Ramsey numbers.

## Review of scales

Writing $\sigma=\log q$, $Y=\log\sigma$, $k\sim q\sigma Y^2\lambda^8$, the following are the normalized worst-case terms in the proof. In the table $T$ and $m$ are the exposure count and window length in the indicated class. Floors and ceilings change only absolute constants.

| Quantity | Upper bound up to a fixed factor |
| --- | --- |
| Expensive count divided by $k$ | $1/(Y^2\lambda^8)$ |
| Open endpoint loss from incomplete windows, $m/k$ | $D/(\sigma\lambda^4)\le C/(Y^2\lambda^{12})$ |
| Open exposure fraction $T/m$ | $1/\lambda$ |
| Integer exposure fraction $T/m$ | $DY/(\sigma\lambda^5)$ |
| High exposure fraction $T/m$ | $DY^2/(\sigma\lambda^6)$ |
| Common endpoint errors from entropy | $D/K=1/Y$ |
| Open maximum trim | $q\lambda D/T=1/(Y^2\lambda^2)$ |
| Open large drops | $m\sigma/(Kk)=1/(Y\lambda^4)$ |
| Integer guard discards from dependence | $q\lambda^2 D/T=1/(Y^2\lambda)$ |
| Integer guard discards from rectangles | $q\lambda^2\sigma/m=1/(Y\lambda^6)$ |
| High row conflicts | $qYD/T=1/(Y^2\lambda^2)$ |
| Tree root costs over all depths, divided by $kD$ | $qP\sigma Y/(kD)=O(\lambda^{-7})$ |
| Tree node errors divided by $kD$ | $qPK/(mD)=O(\lambda^{-3})$ |
| Integer descriptions divided by $kD$ | $YqP\sigma/(kD)=O(\lambda^{-7})$ |
| High descriptions divided by $kD$ | $qY^2\sigma/(kD)=O(1/(D\lambda^8))$ |

I checked these at both ends $1\le D\le C\sigma/(Y^2\lambda^8)$. In particular, the product of the per-step loss and the number of steps is $o(1)$ as a fraction of $k$. A mere contraction by a fixed constant would give $O(Y)$ steps and would not justify the argument with those loss bounds.

## Checks of logical dependencies

1. **Length and conditioning.** The occupancy condition is imposed once, with probability at least a half. The selection bound is unconditional after that, including all outcomes of the auxiliary choices. Sending a random mask costs $O(k)$ even for very nonuniform distributions. The rank and type scans specify every transmitted location. Variable-length entropies include the length.
2. **Freshness.** Within a pass fresh guard choices use no still-hidden flags. Removing a guard's own draw from the vector is necessary to control a selected index's information. For a target, information against the full vector controls the event of at least one conflict. The maximizing index in (9) depends on the fixed endpoint and the laws, never on the representative values.
3. **Orientation.** Reversing order and swapping the endpoint systems preserves the forbidden event. Each class uses one orientation. The pre-round history in one pass never incorporates exposures in a different pass. Recovery needs the new descriptions and masks only.
4. **Rectangle count.** Counting all pairs belonging to some common rectangle by summing occupancies over all subspaces could overcount. The charge fixes a single subspace for each realized earlier slot, determined by its first point and the pre-round history. The bound survives conditioning since it holds for each allowed stream.
5. **Open windows.** Open bands stop $10K$ short of both adjacent integers. This both forces a dimension gap and gives enough points for simultaneous tail bounds on the subset construction, even when $D=1$. A child inherits only the side tested in the right temporal direction. Abort estimates are unconditional on future successes. The sum of potentials at depth $v$ has error $O(2^vK)$, so summing it gives $O(wK)$.
6. **Integer windows.** The support pair uses independent mixture draws before conditioning. Conditioning is affordable since a good window has expected density $O(1/(q\lambda^2))$. The two-guard charge samples two indices, whereas a target-to-guard charge samples one. Interchanging the two probabilities would break the estimate.
7. **Low-dimensional input.** The most delicate dependency is the use of the moment proof of OpenAI at a new scale. I compared its parameter inequalities, the residual root selection and the event ledger with the pinned source. Repairing the roots is an existence argument for each static witness system. It does not add random events to the moment expansion. The rest of that proof is imported as detailed in [the audit](sparse-pairs.md), so validity remains contingent on the cited arguments. An independent check of this uniformity and of the conditional laws would be particularly valuable.
8. **No uniform threshold assumed.** The last contradiction permits arbitrary slowly diverging $\lambda$ and arbitrary prime subsequences. It proves boundedness of the ratio by a subsequence argument. It supplies no explicit optimized constant or effective numerical threshold.

No enumeration or simulation is used as evidence for an asymptotic inequality.
