from pathlib import Path
import os
from scripts.check_lean_docs import ROOT,check_document,repair_document
base=Path(os.environ['D'])/'apn'
sub=Path(os.environ['T'])
for n in ('README','PROOF','MATRICES','REVIEW'):
 p=sub/(n+'.md')
 s=p.read_text()
 assert 'Lampert' not in s
 if n=='PROOF':
  s=s.replace('There is an absolute constant $`c>0`$ such that',r'With the absolute constant $`c=2^{-21}`$,')
  s=s.replace('It suffices to rule out a sequence with','First, to prove the bound with some absolute positive constant, it suffices to rule out a sequence with').replace('This proves the theorem.','This proves the theorem up to the explicit choice of constant.')
  s=s.replace('the right side with $`c=1`$', 'the right side with $`c=1`$')
  s=s.rstrip()+'\n\n'+(base/'constant').read_text()
 elif n=='MATRICES':
  s=s.replace('By [Chen and Ye, Theorem 1.1](https://arxiv.org/pdf/2611.30721v1#page=2), its partition rank is', 'By [Lampert, Theorem 1.2](https://arxiv.org/pdf/2404.19704v2#page=2), or [Chen and Ye, Theorem 1.1](https://arxiv.org/pdf/2611.30721v1#page=2), its partition rank is')
  s=s.replace('without the recent theorem of Chen and Ye.','without invoking a trilinear rank theorem.')
 elif n=='README':
  s=s.replace('with an absolute $`c>0`$', 'with $`c=2^{-21}`$')
  s=s.replace('The linear factor in the bound uses [Chen and Ye, Theorem 1.1](https://arxiv.org/pdf/2611.30721v1#page=2).','The explicit constant uses [Lampert’s quantitative estimate for trilinear forms](https://arxiv.org/pdf/2404.19704v2#page=2).')
 elif n=='REVIEW':
  s=s.replace('It gives no practical crossover dimension or explicit optimal constant.',r'Section 4 gives the explicit constant $`2^{-21}`$. Neither the value nor the order of the bound is claimed to be optimal.')
  s=s.replace('For the full factor of $`m`$ we use [Qiyuan Chen and Ke Ye, Theorem 1.1]', 'For the explicit estimate we use [Amichai Lampert, Theorem 1.2](https://arxiv.org/pdf/2404.19704v2#page=2) in [Discrete Analysis (2025)](https://doi.org/10.19086/da.145198). The asymptotic argument also works using [Qiyuan Chen and Ke Ye, Theorem 1.1]')
  s=s.replace('It is used only for the weaker variant.', 'It is used only for the weaker variant.')
  s=s.replace('## Development and credit',r'''The numerical calculation in Section 4 of the component proof uses the $`2K^{12}`$ coset count, the $`2^{33}\varepsilon^{-9} L^4`$ doubling bound at $`\varepsilon=1/4`$, and Lampert's explicit three-variable bound. The last comparison uses $`2^{-\mathop{\mathrm{rank}}g_x}\le 2^{\dim V_1/2-r_x}`$ directly. It needs no choice of a limiting subsequence.

## Development and credit''')
 s=repair_document(s)
 p.write_text(s)
 assert not list(check_document(ROOT,ROOT/p,s)),list(check_document(ROOT,ROOT/p,s))[:3]
