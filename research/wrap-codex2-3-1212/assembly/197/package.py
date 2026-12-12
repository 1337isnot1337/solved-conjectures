from pathlib import Path
import os, re, subprocess as sp, sys, shutil, json
here=Path(__file__).resolve().parent
src=Path.cwd()/'research/erdos-197-two-set-permutations'
assert (src/'phase/SELECTION.md').exists()
out=here/'out'
out.mkdir(exist_ok=True)
def save(n,t):
 p=out/n
 p.parent.mkdir(exist_ok=True,parents=True)
 p.write_text(t.strip()+'\n')
def prior(p):
 return (src/p).read_text()
def excerpt(t,a,b=None):
 i=t.index(a)
 return t[i:t.index(b,i+len(a))] if b else t[i:]
S='https://github.com/1337isnot1337/solved-conjectures/'
base=S+'tree/59f510494/research/erdos-197-two-set-permutations'
for p in sorted((src/'phase').glob('*')):
 if not p.is_file():continue
 t=p.read_text()
 if p.name.endswith('.md'):
  t=t.replace('](../','](background/')
  t=t.replace('background/oscillation/orders.md#1-which-frequencies-are-needed','MODEL.md#1-coordinates-and-scores')
  t=t.replace('background/oscillation/README.md','background/README.md')
 if p.name=='README.md':
  t=t.replace('**Research candidate for [Erdős problem 197](https://www.erdosproblems.com/197).**\nThe following argument aims to settle the original two-set question.\nIt incorporates the earlier results in this directory. See the\n[audit and sources](AUDIT.md) for the current checks and limitations.', '''**Negative answer to [Erdős problem 197](https://www.erdosproblems.com/197).**
Three lists are necessary and sufficient. This is a written proof
with an [author audit and finite checks](AUDIT.md). It has no
independent review, external refereeing or Lean verification.''')
  t=t.replace('**Statement.**','**Theorem.**').replace('would therefore be three','is therefore three').replace('would hold for two lists','holds for two lists')
  t=t.replace('## The argument','## Proof')
  t=t.replace('The [finite checks]', '''These two contradictions exhaust the alternatives in step 3 and
prove the theorem. The [supporting arguments](background/README.md)
are included here with their research history.

The [finite checks]''')
 if p.name=='AUDIT.md':
  t=t.replace('Research record for','Source and author review for').replace('The proposed argument is written mathematics.\nNo independent review or Lean verification is claimed.', '''The proof builds on
the earlier repository research and Codex contributions to the
same problem. The phase and packing argument was developed by
Astra25 codex2-3 in that thread. This is an author audit. There is
no independent review, external refereeing or Lean verification.
The [temporary owner instruction](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264)
allows publication with that limitation stated.''')
  t=t.replace('The present step aims to remove','The present step removes')
  t=t.replace('The exceptional set is\n  crucial','[Kumar](https://doi.org/10.5281/zenodo.25132783) gives density\n  and structural barriers and explicitly leaves the full question\n  open. The exceptional set in Peng’s construction is\n  crucial')
  t=t.replace('Searches on 12 December 2026 used','The initial search and a repeat before publication on 12 December 2026 used')
  t=t.replace('## Proof checks to distinguish','## Author audit of the transitions')
 if p.name=='MODEL.md':
  t=t.replace('As in [the frequency extraction](MODEL.md#1-coordinates-and-scores),','In the frequency extraction,')
 if p.name=='BLOCKS.md':
  t=t.replace('For each such anchor\n$`e`$, $`v=2y-e`$ must precede $`y`$. **To compare opposite parities\nto the middle**, use two consecutive choices of the middle,\n$`y,y+1`$, and for each choice $`w`$ choose the anchor $`e`$ of\nparity opposite to $`w`$. Thus $`v=2w-e`$ runs through both parities,\nand $`b\'=v-w`$ is odd.', '''Use both $`w=y`$ and $`w=y+1`$.
For each choose the anchor $`e`$ of parity opposite to $`w`$.
The number $`v=2w-e`$ must precede $`w`$. Thus $`v`$ runs through
both parities, and $`b'=v-w`$ is odd.''')
  t=t.replace('We do **not** presume this anchor\nprecedes the window.', 'Its rank may be anywhere in the list.')
  t=t.replace('with $`h=0`$,','with $`h=0`$,')
 save(p.name,t)
# Related geometric proof, restricted to the parts actually invoked.
t=prior('DOUBLING-RIGIDITY.md')
t=t.replace('This geometric lemma is used in the [nonperiodic run theorem](RUNS.md)\nfor Erdős 197. It builds on the [interval descent](INTERVAL-DESCENT.md).','The [selection step](../SELECTION.md) uses this geometric lemma.\nIt builds on the [interval descent](INTERVAL-DESCENT.md).')
save('background/DOUBLING-RIGIDITY.md',t)
t=prior('INTERVAL-DESCENT.md')
save('background/INTERVAL-DESCENT.md','# The interval descent used in doubling rigidity\n\nThese are the preliminary arguments of the interval descent. The\n[doubling lemma](DOUBLING-RIGIDITY.md) specifies how to use them with\nempty sides and enlargement. Intervals are open and null sets ignored.\n\n'+excerpt(t,'## Two intervals','## What persists').replace('By condition 2','By the reflection hypothesis (condition 1 in doubling rigidity),').replace('condition 1.','the assumption of multiple labels in every tail.').replace('By condition 1 they exist and','If foreign points occur on both sides, then').replace('The probability\nof following the specified branch to a descendant is $`h\'/(2^j h_n)`$,\nwhich proves the assertion.', '''The probability
of following the specified branch without enlargement is $`h'/(2^j h_n)`$,
which proves the assertion. With enlargement the same reasoning works
whenever the conditional probability of that branch is bounded below.
Indeed a descendant whose ratio differs from the current one by more
than $`\\epsilon`$ would make the conditional probability of $`B_n`$
at least that branch probability.'''))
t=prior('ANCHOR-RECURRENCE.md')
t=excerpt(t,'## 2. Two facts','**Spectral facts')
t=t.replace('the same infinite descent as in\nSection 1.', 'an infinite descent of ranks. Each reflected point\nis larger in value and has to precede the current point because the\nanchor precedes both.')
save('background/ANCHOR-RECURRENCE.md',r'''# Early anchors from returns to rotations

A set is called admissible here if it can be enumerated in a one-sided
list avoiding increasing three-term progressions. We only apply this
argument to lists avoiding both directions. The notation $`d^*(E)=0`$
means that the proportion in any interval of length $`L`$ tends to
zero uniformly as $`L\\to\\infty`$. In the application the omissions
are finite. For any nonempty relatively open subset of the rotation
group, each colour must occur among the return times infinitely often.
Otherwise the following argument applies to the other colour.

'''.replace('\\\\','\\')+t)
t=prior('FOURIER-LIMIT.md')
save('background/FOURIER-LIMIT.md',t.replace('This lemma is used twice in the [bounded lag argument](BOUNDED-LAG.md).','This lemma is used at both lattice scales and in the proof of\n[real atomicity](BOUNDED-LAG.md).'))
t=prior('BOUNDED-LAG.md')
t=excerpt(t,'## 3. Why real','## 4. Conclusion')
t=t.replace('Strictly\nmonotone triples are forbidden as in Section 1, and Section 2 applies.', '''Strictly
monotone triples are forbidden by the Fourier count on separated
rational bins and translation continuity. The crossing argument of
[the limit model](../MODEL.md#2-two-progression-rules-including-arbitrary-directions)
then gives the adjacent tie rule. Its proof uses only the strict
rule for every fixed step and the atomless overall score law, both
of which have just been obtained for this new limit.''')
save('background/BOUNDED-LAG.md','# Real atomicity\n\nThis is the real-variable lemma from the bounded-lag argument.\nThe proof applies to an arbitrary measurable set of real times.\n\n'+t)
t=prior('oscillation/orders.md')
t=excerpt(t,'The distribution of $`f_C`$')
t=t.replace('the weighted law was\ncomputed in Section 1.', 'the weighted law was\ncomputed in [the limit model](../../MODEL.md#1-coordinates-and-scores).')
t=t.replace('We show that $`F_C`$ is a binary order.', 'We show that $`F_C`$ is a binary order.')
t=t.replace('The character','The character')
t=t.replace('We may choose a generic step','We may choose a generic step')
t=t.replace('or at least $`1-6/M`$. We conclude','''or at least $`1-6/M`$. For a self-contained alternative, take
the central $`2M`$ positions of a row three times as long. The
odd ladder argument of [real atomicity](../BOUNDED-LAG.md) compares
any two central indices at odd distance by the same sign as the
first index and its right neighbor. Indeed there is room for the
whole reflected ladder on both sides of that first index. Signs
alternate on the row, so one parity precedes the other on the
central indices. Their averages admit exactly the same approximation
since moving the initial point preserves Haar measure. Either
argument gives''')
t=t.replace('A nonzero character','A nonzero character')
save('background/oscillation/orders.md',r'''# Binary orders on profinite residues

Here $`K=\\widehat{\\mathbb Z}`$ is the profinite group and $`\\omega=1`$.
The [selection argument](../../SELECTION.md#4-rigidity-and-passage-to-orders)
gives a score $`f_C`$ on this group for each colour with positive
integrated weight at almost every residue and with the strict
progression prohibition. The part of this proof from a uniform
score to a binary order applies also to the uniform rank in
[the index order lemma](../../ORDERS.md), independently of selection.

## 4. The group order

'''.replace('\\\\','\\')+t)
t=prior('oscillation/density.md')
t=t.replace('[Statement](README.md)','[Statement](../../README.md)')
t=t.replace('For the [second conclusion](remaining.md) we allow the full\ngroup $`K_*`$ as $`K`$, with $`\\omega=\\omega_*`$, assuming we have\nobtained binary orders for both colours with the','''Use the full group $`K`$ of [the limit model](../../MODEL.md)
and the phase $`\\omega`$ of one integer step. Assume we have
obtained binary orders on its residue factor for both colours with the''')
t=t.replace('In the main proof $`G`$ is trivial.\nIn either case $`G`$ is connected', 'Here $`G`$ is connected')
t=t.replace('[Section 1](orders.md#1-which-frequencies-are-needed)','[the limit model](../../MODEL.md#1-coordinates-and-scores)')
t=t.replace('Use the [two comparisons from the earlier proof](../LIMITS.md#7-two-possible-relations-between-the-orders).', 'There are two comparisons to consider.')
t=t.replace('$`K_*`$', '$`K`$')
save('background/oscillation/density.md',t)
t=prior('oscillation/balanced.md')
t=t.replace('[Statement](README.md)','[Statement](../../README.md)').replace('This completes the [Fourier obstruction](README.md).','This excludes the last possibility when both binary orders exist.')
t=t.replace('Write $`g(n)=c(n)-1/2`$.','Write $`g(n)=c(n)-1/2`$ for the red indicator minus one half.')
t=t.replace('and a bounded changed score $`s`$ with','and a limiting changed score $`s\\in[0,1]`$ with')
t=t.replace('finite subcover. At an actual bad point', '''finite subcover. The corresponding open neighborhoods also cover
all actual bad triples for large scales, since the changed finite
scores have distance tending uniformly to zero from $`[0,1]`$ and
the badness inequality is closed. At an actual bad point''')
save('background/oscillation/balanced.md',t)
save('background/README.md',f'''# Supporting arguments from the research record

The [proof](../README.md) uses several lemmas from the earlier
[research files]({base}). This collection retains the arguments it
needs, with links and notation adjusted to the present hypotheses.
The numbers on extracted sections match those in their sources.

* [The Fourier limit](FOURIER-LIMIT.md) preserves progression counts.
  [Real atomicity](BOUNDED-LAG.md) uses the continuous version of the
  same lemma. Both originated in the bounded-lag argument.
* [Returns to rotations](ANCHOR-RECURRENCE.md) supply early entries
  of either colour in every nonempty relatively open region of the
  closure of the integer orbit.
* [Interval descent](INTERVAL-DESCENT.md) gives the expansion and
  conditional convergence arguments used in
  [doubling rigidity](DOUBLING-RIGIDITY.md).
* [The group order](oscillation/orders.md) puts scores in binary
  order on residues. [Colour probabilities](oscillation/density.md)
  then give a contradiction for varying profiles. The [balanced
  case](oscillation/balanced.md) uses the Fourier centres captured
  by the full group to exclude constant probabilities as well.

The first application of the group order in [the index lemma](../ORDERS.md)
uses only the proof for a uniform rank on the profinite integers.
The density contradiction is used later in [selection](../SELECTION.md),
after the real labels have been shown to be rigid.''')
# Print unresolved local paths.
missing=[]
for p in sorted(out.rglob('*.md')):
 t=p.read_text()
 for url in re.findall(r'\]\((?!http)([^)]+)\)',t):
  if not (p.parent/url.split('#')[0]).exists():missing.append((p.name,url))
 for token in ['\x07','\x08','\x0c','\x0b','\r','\t']:
  if token in t:print('control char',p,repr(token))
print(len(list(out.rglob('*.md'))),'documents',sum(len(p.read_text().split()) for p in out.rglob('*.md')),'words')
print('Unresolved links',missing)
assert not missing
