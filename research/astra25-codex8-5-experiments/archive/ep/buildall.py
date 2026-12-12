from pathlib import Path
import difflib as dl,sys,os,subprocess as sp,collections
def git(*args,**kw):return sp.check_output(['git',*args],**kw)
old='830dca49cbc4ed0c1908702b8ac194e28962661e'
patches=['156ac1dca389d3ce500ccd690463237dfa303452','9989822ef83c5e992d672865024e9aa5b9ed02f5','21a72ac3749865caee61c4dff1802dbacd139b91']
base=git('rev-parse',sys.argv[1]).strip().decode()
p=Path(os.environ['W'])/'ep'
def runbatch(exprs):
 ps=sp.Popen(['git','cat-file','--batch'],stdin=sp.PIPE,stdout=sp.PIPE)
 data=ps.communicate(('\n'.join(exprs)+'\n').encode())[0];offset=0
 for t in exprs:
  last=data.index(b'\n',offset);a=data[offset:last];offset=last+1
  if a.endswith(b' missing'):yield None;continue
  n=int(a.split()[-1]);b=data[offset:offset+n];offset+=n+1
  yield b
 assert len(data)==offset
sets={t:git('diff','--name-only',old,t).decode().splitlines() for t in patches}
files=sorted(set(sum(sets.values(),[])))
assert len(files)==21,files
names=[(h,f) for h in [base,old]+patches for f in files]
raw=dict(zip(names,runbatch([h+':'+f for h,f in names])))
out={f:raw[base,f] for f in files}
for t in patches:
 for f in sets[t]:
  a,b,c=out[f],raw[old,f],raw[t,f]
  if a==b:
   out[f]=c
   print('exact',f);continue
  assert b and a and c, f
  a,b,c=[s.splitlines(keepends=True) for s in (a,b,c)]
  v=a.copy()
  for op,i,j,r,s in reversed(dl.SequenceMatcher(None,b,c,autojunk=True).get_opcodes()):
   if op=='equal':continue
   if op=='replace':
    assert j-i==s-r==1 and v.count(b[i])==1,(f,b[i][:120])
    k=v.index(b[i]);v[k]=c[r]
   else:
    assert op=='insert'
    if f=='.github/workflows/verify.yml' and b'check_cone_expansion' in b''.join(c[r:s]):
     assert v.count(b[i-1])==1 and b'check_radial_profiles.py' in b[i-1]
     k=v.index(b[i-1])+1
    elif f=='README.md' and '813' in b''.join(c[r:s]).decode():
     assert v.count(b[i-1])==1
     k=v.index(b[i-1])+1
    elif i<len(b) and v.count(b[i])==1 and b[i].strip():k=v.index(b[i])
    else:
     assert v.count(b[i-1])==1,(f,i,b[i-1][:68])
     k=v.index(b[i-1])+1
    v[k:k]=c[r:s]
   print(f,op,i,k,v[k].decode().strip()[:42])
  assert collections.Counter(a+c)==collections.Counter(v+b)
  out[f]=b''.join(v)
for f in files:
 if f.startswith(('docs/research-results/','results/')) or f=='docs/erdos-sauer-research.md':
  assert len([t for t in patches if f in sets[t] and raw[t,f]==out[f]])==1
assert raw[base,'README.md'].split(b'\n## Results\n')[1].split(b'\n## ')[0]==out['README.md'].split(b'\n## Results\n')[1].split(b'\n## ')[0]
f='docs/lean-status.md'
txt=out[f].decode()
for first,new in [
 ('[The clique lower bound for Erdős 813]', '[Erdős 813](../results/erdos-813-local-triangle/) has a written partial proof with finite checks and no Lean verification.'),
 ('The [multiplicity bounds](research-results/erdos-sauer-multiplicity/', '[Bounded multiplicity](research-results/erdos-sauer-multiplicity/MULTIPLICITY.md) has a written partial proof with finite checks and no Lean verification.')]:
 line,=[l for l in txt.splitlines() if l.startswith(first)]
 txt=txt.replace(line,new)
line,=[l for l in txt.splitlines() if l.startswith('| Erdős’s one-third pinned-distance conjecture |')]
reviewpart=line.split(' also have written proofs')[1].split(' The [active bisector')[0]
import re
refs=re.findall(r'/([A-Z-]+-REVIEW\.md)',reviewpart)
page=out['results/erdos-general-position-pinned-distances/README.md'].decode()
assert len(refs)==6 and all(name in page for name in refs),refs
brief=line.split(' also have written proofs')[0]+" include [active bisector concentration and a rate for the sampled hull](../results/erdos-general-position-pinned-distances/CONE-EXPANSION.md). The linked page gives the written arguments, reviews and finite checks. These site-centered results have no Lean verification. |"
txt=txt.replace(line,brief)
out[f]=txt.encode()
slug='erdos-951-shapiro'
title='Shapiro’s separated generators'
pub='results/'+slug+'/'
src='research/erdos-951-separated-generators/'
pin='f0e567c0df7bf7c532560e8c2db54d2b538bb6cd'
link='https://github.com/1337isnot1337/solved-conjectures/blob/'+pin+'/'+src
assert not git('ls-tree',base,'--',pub)
for name in ['SIGNED.md','UNIFORM.md','UNIFORM-AUDIT.md','check_uniform.py']:
 body=git('show',pin+':'+src+name).decode()
 if name.endswith('.md'):
  for q in ('number-field-extremum.md','density-rigidity.md'):
   body=body.replace('('+q+')','('+link+q+')')
  body=body.replace('research/erdos-951-separated-generators/check_uniform.py',pub+'check_uniform.py')
 if name=='UNIFORM.md':
  assert 'Both lower bounds exceed' in body
  body=body.replace('Both lower bounds exceed',r"""Here is the positive calculation for completeness. By the Minkowski bound and the unit $`\phi`$ of norm minus one, every prime ideal has a totally positive generator. The positive unit period is $`2a`$. Normalize the second coordinate into $`(\phi^{-2},1]`$. This minimizes the first coordinate among totally positive generators in the box. If the prime ideal occurs with an extra nontrivial ideal factor, that factor has norm at least three because two is inert. Thus any such occurrence below $`X`$ already forces the normalized prime element below $`X`$, since $`\phi^2\lt3`$. The normalized prime elements are independent, and valuation rank bounds the excess by at most one. Apply the strip calculation of [the signed note](SIGNED.md) to this one positive strip of width $`1-\phi^{-2}`$ to get the stated coefficient.

Both lower bounds exceed""")
 out[pub+name]=body.encode()
out[pub+'README.md']=r"""# Shapiro’s separated generators

**Partial result for [Erdős 951](https://www.erdosproblems.com/951).** Suppose products of distinct finite nonnegative exponent vectors in an increasing sequence of real generators above one are at least one apart. Must the generator count eventually be at most the prime count $`\pi(X)`$? The question for arbitrary reals remains open.

**Lean status:** none.

## A common cutoff for all totally real fields

Consider algebraic integers in one totally real field of degree at least two, with the absolute values in every other embedding at most one. The field and the family can change with $`X`$. Above a cutoff depending only on $`\epsilon>0`$, only finitely many fields can supply $`\epsilon\pi(X)`$ multiplicatively independent generators. The golden-ratio field uniquely maximizes the count at all sufficiently large cutoffs.

For $`\phi=(1+\sqrt 5)/2`$ the sharp leading coefficients relative to $`\pi(X)`$ are

- $`(1-\phi^{-2})/(2\log\phi)`$, about 0.642, with positive conjugates and separation.
- $`(1-\phi^{-1})/\log\phi`$, about 0.794, allowing both signs and requiring only independence.

With both signs **and** separation, one infinite sequence gives coefficient $`\sqrt{\phi/2}(1-\phi^{-1})/\log\phi`$, about 0.714. Its generators are prime elements selected so that their two potentially dangerous translates are divisible by omitted prime ideals. The sharp signed coefficient with separation is unknown.

## Proofs and checks

[Uniform theorem](UNIFORM.md) · [Signed construction](SIGNED.md) · [Source and proof audit](UNIFORM-AUDIT.md) · [Earlier ordinary-prime and fixed-field results](../../docs/shapiro-research.md)

The arguments are author-checked written proofs. There has been no independent review, external refereeing or Lean verification. Run `python3 results/erdos-951-shapiro/check_uniform.py` for the [finite arithmetic checks](check_uniform.py).
""".encode()
out['docs/shapiro-research.md']=git('show',base+':docs/shapiro-research.md')
def insert_before(path,key,insert):
 text=out[path].decode()
 lines=text.splitlines(keepends=True)
 match,=[i for i,s in enumerate(lines) if s.startswith(key)]
 lines.insert(match,insert)
 out[path]=''.join(lines).encode()
insert_before('README.md','- [Erdős–Graham on approximation by unit fractions]',r"""- [Shapiro’s separated generators](results/erdos-951-shapiro/). One signed quadratic sequence gives about $`0.714\pi(X)`$ generators. A uniform upper bound below $`0.794\pi(X)`$ holds eventually across totally real fields of degree at least two when all other conjugates have absolute value at most one. Unrestricted real generators remain open.
""")
insert_before('CONTENTS.md','- **Erdős–Graham on approximation by unit fractions.',r"""- **Shapiro’s separated generators (partial).** For totally real fields of degree at least two with every other embedding bounded in absolute value by one, the uniform independence extremum is asymptotic to $`(1-\phi^{-1})\pi(X)/\log\phi`$ with $`\phi`$ the golden ratio. One infinite system with full product separation attains $`\sqrt{\phi/2}`$ times that leading term. The general question is open. [Statement and proofs](results/erdos-951-shapiro/) · [Audit](results/erdos-951-shapiro/UNIFORM-AUDIT.md) · [Finite checks](results/erdos-951-shapiro/check_uniform.py)

""")
insert_before('docs/lean-status.md','## Erdős–Hajnal local triangles and global cliques',"""## Shapiro’s separated generators

The [uniform bound and signed construction](../results/erdos-951-shapiro/) have written partial proofs and arithmetic checks. Neither has Lean verification.

""")
insert_before('docs/verification.md','## Erdős–Hajnal local triangles and global cliques',"""## Shapiro’s separated generators

Read the [uniform theorem](../results/erdos-951-shapiro/UNIFORM.md) and [signed construction](../results/erdos-951-shapiro/SIGNED.md). Run `python3 results/erdos-951-shapiro/check_uniform.py` for the constant enclosures, finite sieve identities and exact golden-ratio arithmetic. The [audit](../results/erdos-951-shapiro/UNIFORM-AUDIT.md) separates these tests from the infinite arguments.

""")
insert_before('HISTORY.md','## 12 December 2026 — Local triangles and the Erdős–Hajnal clique bound',"""## 12 December 2026 — Shapiro’s separated generators

The [totally real extremum](results/erdos-951-shapiro/) is uniform in degree and field. A signed quadratic construction exceeds the positive-conjugate extremum while preserving separation. The eventual inequality for arbitrary reals stays open.

""")
insert_before('docs/shapiro-research.md','## Open step',"""## Uniformity over totally real fields

[The uniform bound and signed construction](../results/erdos-951-shapiro/) give one cutoff across all totally real fields of degree at least two in the absolute conjugate window. The construction has asymptotically about 71 percent as many generators as ordinary primes.

""")
insert_before('.github/workflows/verify.yml','      - name: Check the seven-vertex reduction and weighted counts for Erdős 813',"""      - name: Check the finite arithmetic for Shapiro’s separated generators
        run: python3 results/erdos-951-shapiro/check_uniform.py
""")
insert_before('scripts/build_site.py','    "erdos-312-unit-fractions": "Number theory',"""    "erdos-951-shapiro": "Number theory, packing and partitions",
""")
insert_before('scripts/build_site.py','    "Erdős–Graham on approximation by unit fractions":',"""    "Shapiro’s separated generators": "erdos-951-shapiro",
""")
insert_before('site/search-aliases.json','  "erdos-813-local-triangle":',"""  "erdos-951-shapiro": ["Erdős problem 951", "Erdos 951", "Shapiro conjecture", "Beurling generalized primes", "Pisot generators", "golden ratio"],
""")
# Consolidate the four new unranked entries in the existing dated history,
# together with the correction to the existing unranked November archive.
prior='e0a803b9dce0bd699866451ecf85db3128c32814'
order='docs/research-results/alexandersson-ordered-set-partitions/'
assert git('diff','--name-only',prior+'^',base,'--',order)==b''
for n in ('PROGRESS.md','edge.md','left-edge.md'):
 out[order+n]=git('show',prior+':'+order+n)
def receipt(txt,title):
 heading='## 12 December 2026 — '+title+'\n\n'
 assert txt.count(heading)==1
 idx=txt.index(heading)
 end=txt.index('\n',idx+len(heading))+1
 return txt[idx:end]
h=out['HISTORY.md'].decode()
entries=[receipt(h,k) for k in ['Local triangles and the Erdős–Hajnal clique bound','Erdős–Sauer decomposition at bounded multiplicity','Active bisectors in Erdős’s site-centered question','Shapiro’s separated generators']]
for item in entries:h=h.replace(item,'')
clean=raw[base,'HISTORY.md'].decode()
assert [z for z in h.splitlines() if z.strip()]==[z for z in clean.splitlines() if z.strip()]
h=clean
entries.append(receipt(git('show',prior+':HISTORY.md').decode(),'Ordered set partitions'))
dated='docs/history-2026-12-12.md'
arch=git('show',base+':'+dated).decode()
pos=arch.index('## 12 December 2026 — Planar path-pairability bounds')
newhist=('\n'.join(entries)+'\n').replace('](results/','](../results/').replace('](docs/','](')
out[dated]=(arch[:pos]+newhist+arch[pos:]).encode()
before,=[t for t in h.splitlines() if t.startswith("The [December 12 research record](docs/history-2026-12-12.md)")]
after=before.replace('The [December 12 research record]', 'The [record]').replace('includes the Chen diameter supplement,','covers Chen’s supplement,').replace('two results on exponential functionals','exponential functionals').replace('the [fast Johnson–Lindenstrauss embedding]', '[fast Johnson–Lindenstrauss]').replace('and the [one-intersection counterexample]', 'and the [one-intersection counterexample]').replace('). See [partial results]', '), plus four Erdős partials and Fang’s theorem. See [partial results]')
assert after.count('four Erdős partials')==1,after
assert re.findall(r'\]\(([^)]*)\)',before)==re.findall(r'\]\(([^)]*)\)',after)
out['HISTORY.md']=h.replace(before,after).encode()
print(after)
build='scripts/build_site.py'
txt=out[build].decode()
line,=[t for t in txt.splitlines() if 'status = f' in t and 'article-meta' in t and 'result.status' in t]
extra="""            # The ranked entry verifies two global hypotheses. Its new site-centered notes use neither.
            page_status = result.status
            if document.source in {
                "results/erdos-general-position-pinned-distances/CONE-EXPANSION.md",
                "results/erdos-general-position-pinned-distances/CONE-EXPANSION-AUDIT.md",
            }:
                page_status = "none"
"""
txt=txt.replace(line,extra+line.replace('result.status','page_status'))
out[build]=txt.encode()
print('history bytes',len(out['HISTORY.md']),len(out[dated]))
assert len(out['HISTORY.md'])<400000

files=sorted(out)
print('status bytes',len(out[f]))
assert len(out[f])<204800
texts=[(p/'staged'/f) for f in files]
for q,f in zip(texts,files):
 q.parent.mkdir(exist_ok=True,parents=True)
 q.write_bytes(out[f])
hashes=git('hash-object','-w',*map(str,texts)).decode().splitlines()
env=dict(os.environ,GIT_INDEX_FILE=str(p/'candidate-index'))
git('read-tree',base,env=env)
idx=''.join(f'100644 {h}\t{f}\n' for h,f in zip(hashes,files))
git('update-index','--index-info',input=idx.encode(),env=env)
tree=git('write-tree',env=env).strip().decode()
print(base,tree,flush=True)
assert git('diff','--name-only',base,tree).decode().splitlines()==files
print(git('diff','--stat',base,tree).decode());git('diff','--check',base,tree)
if len(sys.argv)>2:
 prev=sys.argv[2]
 assert prev=='first' or git('merge-base','--is-ancestor','10c858c2d',prev)==b''
 if prev=='first':
  parents=['-p','10c858c2d','-p',base,'-p',patches[1],'-p',patches[2],'-p',prior]
 else:
  parents=['-p',prev,'-p',base]
 msg='Combine the unranked Erdős partial results on local triangles, active bisectors, bounded multiplicities and separated generators'
 rev=git('commit-tree',tree,*parents,'-m',msg,'-m','Preserve the checked packages of #1826, #1866 and #1877 with the latest catalogue. Shapiro partial at f0e567c0d and external correction from #1901. All four problems remain open.').decode().strip()
 (p/'candidate').write_text(rev+'\n')
 (p/'base').write_text(base+'\n')
 print(rev)
