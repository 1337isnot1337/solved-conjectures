# Author audit of the eventual uniqueness argument

**11 December 2026.** [Proof](proof.md) · [Source comparison](screening.md) · [Finite checks](checks.py). I checked the argument under the [temporary review exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264). This is an author audit. No independent mathematical review, external refereeing or Lean verification is claimed.

## Scope and prior work

The question permits both omission and repetition among finitely many initial sums. The proof uses no almost-perfect subsequence, relative gap size, balance of the two summands, or restriction on the limsup. In particular the proof does not assume the hypothesis in [sadougu's classification](https://github.com/sadougu/almost-perfect-additive-complements/blob/4be0b72c11e923e9438f3474358cd5fcd930d710/structure_of_almost_perfect_additive_complements.pdf).

The finite-difference obstruction is [Zhang, Lemma 2.2](https://arxiv.org/pdf/2610.29963). His Lemmas 4.1 and 4.2 handle a gap from $x$ to $y$ with $y\ge3x+n_0$ and large $x$. See also the reflected convolution in [Yang and Zhao, Lemma 3.1](https://arxiv.org/pdf/2609.13900). The present estimate uses the **length** of a gap. It applies even when the length is small relative to its position. The two freely varying entries of a triple force an interval where even one crossing would exhaust the entire allowance for repeated differences. Record lengths then yield the needed subsequence.

Before promotion I searched both branches and all-state issue and pull-request records again. I checked later sources and registry hits using the authors, both arXiv numbers, the statement number, eventual uniqueness, finite exceptions, cofinite sums, convolution, and additive systems. The two November classification repositories still had the recorded tips. The target paper and Zhang's paper were byte-identical on refresh. No earlier proof with these quantifiers turned up. The limits in the source comparison apply to this recheck as well.

## Checking the implications

1. **Translation.** Only $B$ is translated. Its new counting function through $n$ equals the old one through $n+\min B$. A bound for the translated product therefore bounds the original product at the very same $n$. Eventual coverage supplies a uniform lower bound for the original excess. This handles the sign of the comparison without any smoothness of the counting functions.
2. **Triple count.** With $s$ and an old $b$ fixed, the possible pairs $(a,c)$ solve $a-c=s-b$. When $c$ is old instead, exactly one pair $(a,b)$ occurs because $m\le s+c\lt y$. Thus subtracting the old outputs costs exactly $B(x)$, even when the map from old $c$ to old $b$ fails to be injective. The sum of the positive parts bounds the remainder. A single $b$ costs at most $M$ over **all** shifts, since the integer $s-b$ determines $s$. This avoids a loss proportional to the full gap length.
3. **Uniform neighborhoods.** In (3) the error relative to $L$ tends to zero independently of the gap. The lower bound tends to infinity because $A(L)=o(L)$. The use of the last gap larger than $L$ in (4) only requires $P$ consecutive elements ending at $b$. If there is no such gap they already lie within the chosen radius. If there is one, its right endpoint and the following length-$`L`$ interval are in the window. The early members of $B$ are covered by the same fixed radius.
4. **Order of choices.** The constants $m,E,M$ depend on the sets. Next choose $P$, then the radius $h$ using (4), then $K$. In particular $K$ may enforce $t\ge12$, the threshold in (3) at $\lfloor t/3\rfloor$, and $2t/3\ge m+1+E$. None of these choices uses the gap under consideration. In the amplification step $g\ge2K$ ensures no $b_1$ can cross to the new part. Different pairs $(b_1,c)$ give different triples even for equal shifts. Multiplication by $A(L)$ and (1) give $Pt/8\le 3Mt$. This also excludes the putative crossing when $M=0$.
5. **Record selection.** The infinitely many strictly increasing records follow from zero asymptotic density and infinitude of $B$. If two adjacent records are $G,g$ and $g\le G+2K$, then $g+K\le G+3K\le2G-K$ as soon as $G\ge4K$. Hence eventual increments at most $2K$ would put all large integers in the excluded intervals. At a larger jump, the first $b$ reaching $y+K$ with the chosen $a$ is at most $x$, so its preceding gap is at most the **previous** record. The endpoint $y$ itself is excluded from both final prefixes. Their sums lie among exactly $y+K$ possible nonnegative values, and initial repetitions contribute at most $E$ more pairs.

## Finite checks

Run `python3 -I -B checks.py` from this directory. It enumerates labelled pairs containing zero with unique sums from $m$ through 24. Only elements through 12 are used in the finite difference argument, so no pair exchange needs uniqueness beyond 24. This is an auxiliary test of (2) and the counting step before (3), without any claim that the prefixes extend to infinite examples.

| First required unique sum | Prefix pairs | With an initial repetition | Tested shifts | Tested windows |
| --- | --- | --- | --- | --- |
| 3 | 932 | 52 | 1,509 | 497 |
| 5 | 3,836 | 514 | 2,241 | 344 |

The two exhaustive tests produced no crossing triples. To exercise a positive count the script also checks $`A=\{0,2,3,7,14\}`$, $`B=\{0,1,3,9\}`$, with unique sums required only from 4 through 8 and no further repeated sums. At the gap from 3 to 9 it detects the triple $14+0=5+9$. Thus exact zero at every finite shift cannot be presumed in the counting argument.
