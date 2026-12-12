from pathlib import Path
import shutil
p=Path('packet')
if not Path('first').exists():shutil.copytree(p,'first')
def old(f):return (Path('first')/f).read_text()
def save(f,s): (p/f).write_text(s.strip()+'\n')
a=old('MATRICES.md')
norm=a[a.index('The $`T_u`$ are linear'):a.index('## 3. Commutators')].replace('O(h)','o(m)').replace('expanding (1)','expanding the preceding square estimate').replace(r'\tag{1}'+'\n','')
norm=norm.replace('We do not assume that (2) holds on the span.','We use it only there.')
extra=a[a.index('**Dense sums.**'):a.index('## 2. Normalize')]
extra=extra[:extra.index(' Every element of the span of')]+extra[extra.index('\n\nTo see this,'):]
extra=extra[:extra.index(' Complete a basis')]+extra[extra.index('\n\n**A space'):]
extra=extra.replace('sums of $`O(C)`$ elements of $`B`$','sums of $`O(C)`$ elements of $`B`$')
alt=r"""
## 5. A weaker bound with an elementary matrix step

For comparison, one can still get $`|N_F|\ge c' 2^m m/\log(2m)`$ without the recent theorem of Chen and Ye. The rest of the [main proof](PROOF.md), including its additive combinatorics inputs, stays the same. Suppose $`C=|E_{\rm masks}|/2^m`$ satisfies $`C\log(2m)=o(m)`$, where $`E_{\rm masks}`$ is the full mask set including zero from that proof. The flat has dimension $`m+O(C)`$, the density is at least $`2^{-O(C)}`$ and the nullities are $`m+O(h)`$ with $`h=\log_2(2C)`$. Every rank error in Section 1 is $`O(h)`$. For a given $`v\in B`$, a proportion $`2^{-O(C)}`$ or more of the $`w\in H`$ satisfy $`\mathop{\mathrm{rank}}\beta(v,w)=O(h)`$. Use the following two facts.

""".replace(r'{\rm masks}',r'{\mathrm{masks}}')+extra+r"""
Apply the dense sums fact to those $`w`$ of small commutator rank, using linearity in $`w`$. This gives $`W_v`$ of codimension $`O(C)`$ on which that rank is $`O(Ch)=o(m)`$. Apply the bounded rank fact to the linear space of forms $`(y,x)\mapsto R_v(w,y,x)`$ for $`w\in W_v`$. We recover (3) with codimensions $`o(m)`$, so Sections 3 and 4 give the same contradiction.
"""
save('MATRICES.md',Path('matrix-intro').read_text()+'\n'+norm+Path('matrix-body').read_text()+alt)
for f in ('README.md','PROOF.md'):
 s=old(f).replace(r'c\,2^m\sqrt{\frac{m}{\log(2m)}}',r'c\,m2^m').replace(r'C^2\log(2m)=o(m)',r'C=o(m)')
 s=s.replace('Matrix lemma, including the extension from a dense set to its span','Matrix lemma and a variant with an elementary matrix step').replace('Their products give incompatible estimates for the rank of an alternating form.','Counting equal images along edges of a graph gives incompatible estimates for the rank of an alternating form. The linear factor in the bound uses [Chen and Ye, Theorem 1.1](https://arxiv.org/pdf/2611.30721v1#page=2). Section 5 of the matrix argument gives a factor of $`m/\\log(2m)`$ using an elementary substitute for this step.')
 s=s.replace('We use real arithmetic for counting, entropy and Fourier estimates.', 'We use real arithmetic for counting, entropy and Fourier estimates.')
 save(f,s)
v=old('REVIEW.md').replace(r'$\ZZ',r'$\ZZ').replace(r'\sqrt{m/\log(2m)}',r'm')
v=v.replace('the large spectrum argument of Chang followed by Fourier inversion.','the large spectrum argument of Chang followed by Fourier inversion. It is used only for the weaker variant.')
v=v.replace('The entropy argument in the matrix lemma is','For the alternative estimate, the entropy argument in the matrix lemma is')
v=v.replace('\nThe intended new steps',r'''
* For the full factor of $`m`$ we use [Qiyuan Chen and Ke Ye, Theorem 1.1](https://arxiv.org/pdf/2611.30721v1#page=2), preprint version 1 of 23 November 2026. At order three over the binary field, it bounds partition rank by an absolute constant times the negative binary logarithm of the bias. The [elementary alternative](MATRICES.md) in Section 5 gives the factor $`m/\log(2m)`$ without this dependency.

The intended new steps''').replace('weaker variant.\n\n* For','weaker variant.\n* For')
v=v.replace('`c8ad9dba4` on research','`c9ef3d332` on research')
v=v[:v.index('* In [Sections 3–5]')]+r'''* The [matrix argument](MATRICES.md) applies the trilinear theorem separately to each popular shift, with the shift held fixed. Codimensions are uniform. The shift lies in its own subspace because the commutator is alternating. The degree bound for the indicators uses the entropy estimate for the binomial sum, valid even when $`l\log m`$ is large.
* On an edge we use the difference of two indices in the original large-radical set. This gives small nullity by (1) even when the difference does not itself index a large radical. Counting ordered pairs includes diagonal pairs and hence covers singleton fibers.
* In the last comparison the subspaces can depend on the shift. We average over the same independent uniform pair for the upper and lower estimates.

## Development and credit

The [first proof](https://github.com/1337isnot1337/solved-conjectures/tree/073d2d32203f3039637529c412f74872096fc3fa/research/quadratic-apn-mask-bound) gave a factor of $`\sqrt{m/\log(2m)}`$ using an approximation argument on the span of the shifts. Codex worker c5-03, working on [#1753](https://github.com/1337isnot1337/solved-conjectures/issues/1753), contributed the shorter count of equal images in Section 3. Workers c2-04 and c5-03 independently observed the same application of Chen and Ye to the commutators. These contributions are part of the proof, with no independent audit of the final result.

'''+v[v.index('## Finite checks'):]
v=v.replace('a factor of order at least $`m`$','a factor of at least a positive constant times $`m`$')
save('REVIEW.md',v)
